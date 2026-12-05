package lean

import (
	"container/list"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"unicode/utf8"
)

var byAssignRe = regexp.MustCompile(`:=\s*by\b`)

type declBlock struct {
	kind      string
	name      string
	nsPrefix  string
	header    string
	startLine int
	endLine   int
	isPrivate bool
	scopeKey  string
	ctorNames []string
}

func (d declBlock) qualName() string {
	if d.nsPrefix == "" || d.name == "" || strings.HasPrefix(d.name, "example_") {
		return d.name
	}
	return d.nsPrefix + "." + d.name
}

// ComputeSourceHash returns the hex SHA-256 digest of normalized clean source.
func ComputeSourceHash(cleanSource string) string {
	sum := sha256.Sum256([]byte(cleanSource))
	return hex.EncodeToString(sum[:16])
}

// ExtractEmbeddedLayout extracts optional `/-! @proof-forest { ... } -/` metadata from a .lean file.
func ExtractEmbeddedLayout(source string) *SidecarLayout {
	return leanLayoutCodec.extract(source)
}

// StripEmbeddedLayout returns pure LF-normalized .lean code without any @proof-forest layout block.
func StripEmbeddedLayout(source string) string {
	return leanLayoutCodec.strip(source)
}

// EmbedLayoutComment embeds layout JSON inside a valid Lean 4 doc-comment block.
func EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return leanLayoutCodec.embed(source, layout)
}

const (
	defaultForestCacheMaxEntries = 256
	defaultForestCacheMaxBytes   = 32 << 20 // 32 MiB serialized ProofForest budget
)

type forestCacheEntry struct {
	key  string
	json []byte
}

type forestCache struct {
	mu         sync.Mutex
	maxEntries int
	maxBytes   int
	curBytes   int
	ll         *list.List
	byKey      map[string]*list.Element
}

func newForestCache(maxEntries, maxBytes int) *forestCache {
	return &forestCache{
		maxEntries: maxEntries,
		maxBytes:   maxBytes,
		ll:         list.New(),
		byKey:      make(map[string]*list.Element, maxEntries),
	}
}

var globalForestLRU = newForestCache(defaultForestCacheMaxEntries, defaultForestCacheMaxBytes)

func (c *forestCache) get(key string) *ProofForest {
	if key == "" {
		return nil
	}
	c.mu.Lock()
	elem, ok := c.byKey[key]
	if !ok {
		c.mu.Unlock()
		return nil
	}
	c.ll.MoveToFront(elem)
	raw := elem.Value.(forestCacheEntry).json
	c.mu.Unlock()

	var out ProofForest
	if json.Unmarshal(raw, &out) == nil {
		return &out
	}
	return nil
}

func (c *forestCache) put(key string, forest *ProofForest) {
	if forest == nil || key == "" {
		return
	}
	raw, err := json.Marshal(forest)
	if err != nil {
		return
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	if elem, ok := c.byKey[key]; ok {
		prev := elem.Value.(forestCacheEntry)
		c.curBytes -= len(prev.json)
		elem.Value = forestCacheEntry{key: key, json: raw}
		c.curBytes += len(raw)
		c.ll.MoveToFront(elem)
	} else {
		elem := c.ll.PushFront(forestCacheEntry{key: key, json: raw})
		c.byKey[key] = elem
		c.curBytes += len(raw)
	}

	for c.ll.Len() > c.maxEntries || (c.curBytes > c.maxBytes && c.ll.Len() > 1) {
		back := c.ll.Back()
		if back == nil {
			break
		}
		evicted := c.ll.Remove(back).(forestCacheEntry)
		delete(c.byKey, evicted.key)
		c.curBytes -= len(evicted.json)
	}
}

func buildForestCacheKey(backendKey, filename, cleanSource string, res WorkspaceResolution) string {
	var b strings.Builder
	b.WriteString(backendKey)
	b.WriteByte(0)
	b.WriteString(filename)
	b.WriteByte(0)
	b.WriteString(cleanSource)
	for _, dep := range res.Deps {
		b.WriteByte(0)
		b.WriteString(dep.Module)
		b.WriteByte('=')
		b.WriteString(dep.Hash)
	}
	for _, cd := range res.CycleDiagnostics {
		b.WriteByte(0)
		b.WriteString(cd.Message)
	}
	sum := sha256.Sum256([]byte(b.String()))
	return hex.EncodeToString(sum[:])
}

// NewDiagnosticForest constructs a non-cached ProofForest carrying a single top-level error diagnostic
// (used when queue admission fails on post-save workspace endpoints or standalone callers).
func NewDiagnosticForest(filename, source, message string) *ProofForest {
	drv := DriverForFilename(filename)
	clean := drv.StripEmbeddedLayout(source)
	ext := strings.ToLower(filepath.Ext(strings.TrimSpace(filename)))
	if ext == "" {
		ext = ".lean"
	}
	lang := "lean4"
	engineMode := EngineModeForLeanMode(GetLeanMode())
	if ext == ".v" {
		lang = "rocq"
		engineMode = "no-kernel"
	}
	return &ProofForest{
		Language:   lang,
		FileExt:    ext,
		Filename:   filename,
		Source:     clean,
		SourceHash: ComputeSourceHash(clean),
		EngineMode: engineMode,
		Trees:      []DerivationTree{},
		LemmaLinks: []LemmaLink{},
		MetaLinks:  []MetaLink{},
		Diagnostics: []Diagnostic{{
			Line:     1,
			Column:   1,
			Severity: "error",
			Message:  message,
		}},
	}
}

// ElaborateLeanSourceWithWorkspace elaborates a .lean file exclusively through the active Lean 4 kernel
// using the default worker dispatcher.
func ElaborateLeanSourceWithWorkspace(filename, source string, workspaceFiles map[string]string) *ProofForest {
	forest, err := ElaborateLeanSourceWithDispatcher(context.Background(), DispatchContext{}, DefaultWorkerDispatcher(), filename, source, workspaceFiles)
	if err != nil {
		return NewDiagnosticForest(filename, source, err.Error())
	}
	return forest
}

// ElaborateLeanSourceWithDispatcher elaborates a .lean file through `dispatcher`
// (supporting fair queueing, waiting cancellation, and workspace soft affinity).
// Cache hits and workspace import-cycle diagnostics return immediately without entering the worker queue.
func ElaborateLeanSourceWithDispatcher(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, filename, source string, workspaceFiles map[string]string) (*ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if dispatcher == nil {
		dispatcher = DefaultWorkerDispatcher()
	}

	clean := StripEmbeddedLayout(source)
	sourceHash := ComputeSourceHash(clean)
	res := ResolveWorkspaceImports(filename, clean, workspaceFiles)

	workerURL := GetRemoteWorkerURL()
	activeMode := GetLeanMode()
	backendTag := "local:" + activeMode
	if workerURL != "" {
		backendTag = "remote:" + workerURL + ":" + activeMode
	}
	cacheKey := buildForestCacheKey(backendTag, filename, clean, res)
	if cached := globalForestLRU.get(cacheKey); cached != nil {
		return cached, nil
	}

	if err := ctx.Err(); err != nil {
		return nil, err
	}

	finalize := func(forest *ProofForest, cacheable bool) *ProofForest {
		forest.Language = "lean4"
		forest.FileExt = ".lean"
		forest.Filename = filename
		forest.Source = clean
		forest.SourceHash = sourceHash
		forest.ExternalTheorems = res.ExternalRefs
		if len(res.CycleDiagnostics) > 0 {
			forest.Diagnostics = append(append([]Diagnostic{}, res.CycleDiagnostics...), forest.Diagnostics...)
		}
		if forest.Trees == nil {
			forest.Trees = []DerivationTree{}
		}
		if forest.LemmaLinks == nil {
			forest.LemmaLinks = []LemmaLink{}
		}
		if forest.MetaLinks == nil {
			forest.MetaLinks = []MetaLink{}
		}
		EnrichForestForEditingWithImports(forest, res.ImportedTheorems)
		if cacheable {
			globalForestLRU.put(cacheKey, forest)
		}
		return forest
	}

	mkErrorForest := func(engineMode, leanVer, msg string) *ProofForest {
		return finalize(&ProofForest{
			EngineMode:  engineMode,
			LeanVersion: leanVer,
			Diagnostics: []Diagnostic{{
				Line:     1,
				Column:   1,
				Severity: "error",
				Message:  msg,
			}},
		}, false)
	}

	// If workspace import graph itself has a cycle, report immediately without invoking Lean on cyclic deps.
	activeEngineMode := EngineModeForLeanMode(activeMode)
	if len(res.CycleDiagnostics) > 0 {
		engineMode := activeEngineMode
		leanVer := ""
		if workerURL == "" {
			if rt := DetectLocalLeanToolchain(); rt.LeanDetected {
				leanVer = rt.LeanVersion
				engineMode = rt.EngineMode
			} else {
				engineMode = "no-kernel"
			}
		}
		return finalize(&ProofForest{
			EngineMode:  engineMode,
			LeanVersion: leanVer,
		}, true), nil
	}

	if workerURL == "" {
		rt := DetectLocalLeanToolchain()
		if !rt.LeanDetected || rt.LeanPath == "" {
			return mkErrorForest("no-kernel", "", "Lean 4 toolchain not found; install Lean 4 or configure -lean-worker to elaborate proofs."), nil
		}
	}

	forest, err := dispatcher.Dispatch(ctx, meta, filename, clean, res)
	if err != nil {
		var rej DispatchRejection
		if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) || errors.As(err, &rej) {
			return nil, err
		}
		if workerURL != "" {
			return mkErrorForest(activeEngineMode, "", "Lean worker error: "+err.Error()), nil
		}
		rt := DetectLocalLeanToolchain()
		return mkErrorForest(rt.EngineMode, rt.LeanVersion, "Lean kernel error: "+err.Error()), nil
	}
	return finalize(forest, true), nil
}

// stripLineComments strips nested `/- ... -/` block comments and `--` line comments from rawLine,
// updating *blockDepth across lines while preserving leading indentation outside comments.
func stripLineComments(rawLine string, blockDepth *int) string {
	var b strings.Builder
	for i := 0; i < len(rawLine); {
		if *blockDepth > 0 {
			if i+1 < len(rawLine) && rawLine[i] == '/' && rawLine[i+1] == '-' {
				*blockDepth++
				i += 2
				continue
			}
			if i+1 < len(rawLine) && rawLine[i] == '-' && rawLine[i+1] == '/' {
				*blockDepth--
				i += 2
				continue
			}
			i++
			continue
		}
		if i+1 < len(rawLine) && rawLine[i] == '/' && rawLine[i+1] == '-' {
			*blockDepth++
			i += 2
			continue
		}
		if i+1 < len(rawLine) && rawLine[i] == '-' && rawLine[i+1] == '-' {
			break
		}
		b.WriteByte(rawLine[i])
		i++
	}
	return b.String()
}

func peelDeclModifiers(trimmed string) (rest string, isPrivate bool, hadAttrOnly bool) {
	s := strings.TrimSpace(trimmed)
	for strings.HasPrefix(s, "@[") {
		closeIdx := strings.IndexByte(s, ']')
		if closeIdx < 0 {
			return "", isPrivate, true
		}
		s = strings.TrimSpace(s[closeIdx+1:])
		if s == "" {
			return "", isPrivate, true
		}
	}
	for {
		advanced := false
		for _, mod := range []string{"private ", "protected ", "noncomputable ", "partial ", "unsafe ", "scoped ", "local "} {
			if strings.HasPrefix(s, mod) {
				if mod == "private " {
					isPrivate = true
				}
				s = strings.TrimSpace(s[len(mod):])
				advanced = true
			}
		}
		if !advanced {
			break
		}
	}
	return s, isPrivate, false
}

func isNonTheoremTopCommand(s string) bool {
	if strings.HasPrefix(s, "#") {
		return true
	}
	for _, kw := range []string{
		"import", "open", "variable", "namespace", "section", "end",
		"universe", "set_option", "mutual", "def", "abbrev", "structure",
		"inductive", "class", "instance", "axiom", "opaque", "syntax", "macro", "elab",
		"notation", "prefix", "postfix", "infixl", "infixr", "infix",
		"deriving", "attribute", "include", "omit",
	} {
		if len(s) >= len(kw) && s[:len(kw)] == kw {
			if len(s) == len(kw) {
				return true
			}
			next := s[len(kw)]
			if next == ' ' || next == '\t' || (next == ':' && (kw == "notation" || kw == "prefix" || kw == "postfix" || kw == "infixl" || kw == "infixr" || kw == "infix")) {
				return true
			}
		}
	}
	return false
}

func readLeanDeclIdent(s string) (ident, rest string) {
	runes := []rune(s)
	if len(runes) == 0 || !isLeanIdentStart(runes[0]) {
		return "", s
	}
	i := 1
	for i < len(runes) {
		if isLeanIdentPart(runes[i]) {
			i++
		} else if runes[i] == '.' && i+1 < len(runes) && isLeanIdentStart(runes[i+1]) {
			i++
		} else {
			break
		}
	}
	ident = string(runes[:i])
	rest = strings.TrimSpace(string(runes[i:]))
	return ident, rest
}

func parseDeclKeywordAndName(unmod string, includeNonTheorems bool) (kind, name, rest string, ok bool) {
	keywords := []string{"theorem", "lemma", "example"}
	if includeNonTheorems {
		keywords = append(keywords, "def", "abbrev", "inductive", "structure", "class", "axiom", "opaque")
	}
	for _, kw := range keywords {
		if !strings.HasPrefix(unmod, kw) {
			continue
		}
		if len(unmod) > len(kw) && unmod[len(kw)] != ' ' && unmod[len(kw)] != '\t' {
			continue
		}
		rem := strings.TrimSpace(unmod[len(kw):])
		if kw == "example" {
			return kw, "", rem, true
		}
		nm, after := readLeanDeclIdent(rem)
		if nm == "" {
			return "", "", "", false
		}
		return kw, nm, after, true
	}
	return "", "", "", false
}

func scanDeclarationsWithOptions(cleanSource string, includeIndented bool) []declBlock {
	return scanScopedDeclarations(cleanSource, includeIndented, false)
}

func scanScopedDeclarations(cleanSource string, includeIndented, includeNonTheorems bool) []declBlock {
	rawLines := strings.Split(cleanSource, "\n")
	var decls []declBlock

	blockDepth := 0
	var cur *declBlock
	inByBody := false
	pendingStartLine := 0
	var scopeStack []string
	scopeSeq := 0

	curScopeKey := func() string {
		return strings.Join(scopeStack, "/")
	}

	curNsPrefix := func() string {
		var parts []string
		for _, entry := range scopeStack {
			if strings.HasPrefix(entry, "ns:") {
				parts = append(parts, entry[3:])
			}
		}
		return strings.Join(parts, ".")
	}

	flushCur := func() {
		if cur != nil {
			decls = append(decls, *cur)
			cur = nil
			inByBody = false
		}
	}

	for idx, raw := range rawLines {
		lineNo := idx + 1
		uncommented := stripLineComments(raw, &blockDepth)
		trimmed := strings.TrimSpace(uncommented)
		if trimmed == "" {
			continue
		}

		atDeclIndent := includeIndented || countIndent(uncommented) == 0
		unmod, isPriv, attrOnly := peelDeclModifiers(trimmed)
		if attrOnly && atDeclIndent {
			flushCur()
			if pendingStartLine == 0 {
				pendingStartLine = lineNo
			}
			continue
		}

		if atDeclIndent {
			fields := strings.Fields(unmod)
			if len(fields) > 0 {
				switch fields[0] {
				case "namespace":
					flushCur()
					pendingStartLine = 0
					if len(fields) >= 2 {
						for _, seg := range strings.Split(fields[1], ".") {
							if seg != "" {
								scopeStack = append(scopeStack, "ns:"+seg)
							}
						}
					}
					continue
				case "section":
					flushCur()
					pendingStartLine = 0
					scopeSeq++
					secName := ""
					if len(fields) >= 2 {
						secName = fields[1]
					}
					scopeStack = append(scopeStack, fmt.Sprintf("sec#%d:%s", scopeSeq, secName))
					continue
				case "mutual":
					flushCur()
					pendingStartLine = 0
					scopeSeq++
					scopeStack = append(scopeStack, fmt.Sprintf("mut#%d", scopeSeq))
					continue
				case "end":
					flushCur()
					pendingStartLine = 0
					popCount := 1
					if len(fields) >= 2 {
						popCount = len(strings.Split(fields[1], "."))
					}
					for k := 0; k < popCount && len(scopeStack) > 0; k++ {
						scopeStack = scopeStack[:len(scopeStack)-1]
					}
					continue
				}
			}

			if kind, name, rest, ok := parseDeclKeywordAndName(unmod, includeNonTheorems); ok {
				flushCur()
				if name == "" {
					name = fmt.Sprintf("example_%d", len(decls)+1)
				}
				inByBody = false
				if byIdx := findByAssign(rest); byIdx >= 0 {
					rest = strings.TrimSpace(rest[:byIdx])
					inByBody = true
				} else if assignIdx := strings.Index(rest, ":="); assignIdx >= 0 {
					rest = strings.TrimSpace(rest[:assignIdx])
					inByBody = true
				}
				startLn := lineNo
				if pendingStartLine > 0 {
					startLn = pendingStartLine
					pendingStartLine = 0
				}
				cur = &declBlock{
					kind:      kind,
					name:      name,
					nsPrefix:  curNsPrefix(),
					header:    rest,
					startLine: startLn,
					endLine:   lineNo,
					isPrivate: isPriv,
					scopeKey:  curScopeKey(),
				}
				continue
			}

			if isNonTheoremTopCommand(unmod) {
				flushCur()
				pendingStartLine = 0
				continue
			}
		}
		pendingStartLine = 0

		if cur != nil {
			cur.endLine = lineNo
			if cur.kind == "inductive" && strings.HasPrefix(trimmed, "|") {
				if ctor, _ := readLeanDeclIdent(strings.TrimSpace(trimmed[1:])); ctor != "" {
					cur.ctorNames = appendUnique(cur.ctorNames, ctor)
					if cur.name != "" {
						cur.ctorNames = appendUnique(cur.ctorNames, cur.name+"."+ctor)
					}
				}
			}
			if !inByBody {
				if byIdx := findByAssign(trimmed); byIdx >= 0 {
					before := strings.TrimSpace(trimmed[:byIdx])
					if before != "" {
						cur.header += " " + before
					}
					inByBody = true
				} else if assignIdx := strings.Index(trimmed, ":="); assignIdx >= 0 {
					before := strings.TrimSpace(trimmed[:assignIdx])
					if before != "" {
						cur.header += " " + before
					}
					inByBody = true
				} else if trimmed == "by" {
					inByBody = true
				} else {
					cur.header += " " + trimmed
				}
			}
		}
	}

	flushCur()
	return decls
}

func findByAssign(s string) int {
	loc := byAssignRe.FindStringIndex(s)
	if loc == nil {
		return -1
	}
	return loc[0]
}

func countIndent(s string) int {
	n := 0
	for _, r := range s {
		if r == ' ' {
			n++
		} else if r == '\t' {
			n += 2
		} else {
			break
		}
	}
	return n
}

func parseSignature(header string) (params []Hypothesis, hyps []Hypothesis, goal string) {
	s := strings.TrimSpace(header)
	i := 0
	for i < len(s) {
		for i < len(s) && s[i] == ' ' {
			i++
		}
		if i >= len(s) {
			break
		}
		if s[i] == '(' || s[i] == '{' || s[i] == '[' {
			open := s[i]
			closeCh := byte(')')
			if open == '{' {
				closeCh = '}'
			} else if open == '[' {
				closeCh = ']'
			}
			depth := 1
			start := i + 1
			i++
			for i < len(s) && depth > 0 {
				if s[i] == open {
					depth++
				} else if s[i] == closeCh {
					depth--
				}
				i++
			}
			endIdx := i - 1
			if depth > 0 {
				endIdx = i
			}
			group := strings.TrimSpace(s[start:endIdx])
			if colon := strings.Index(group, ":"); colon > 0 {
				names := strings.Fields(strings.TrimSpace(group[:colon]))
				typ := normalizeLogicalOps(strings.TrimSpace(group[colon+1:]))
				isSort := typ == "Prop" || typ == "Type" || strings.HasPrefix(typ, "Type ") || (strings.HasPrefix(typ, "Set ") && open == '{')
				for _, nm := range names {
					h := Hypothesis{Name: nm, Type: typ}
					if isSort || open == '{' || open == '[' {
						params = append(params, h)
					} else {
						hyps = append(hyps, h)
					}
				}
			}
		} else if s[i] == ':' {
			goal = normalizeLogicalOps(strings.TrimSpace(s[i+1:]))
			return params, hyps, goal
		} else {
			i++
		}
	}
	if goal == "" {
		goal = normalizeLogicalOps(s)
	}
	return params, hyps, goal
}

func peelExists(goal string) (varName, body string, ok bool) {
	g := stripOuterParens(strings.TrimSpace(goal))
	if !strings.HasPrefix(g, "∃") {
		return "", "", false
	}
	comma := strings.Index(g, ",")
	if comma < 0 {
		return "", "", false
	}
	head := strings.TrimSpace(strings.TrimPrefix(g[:comma], "∃"))
	head = strings.Trim(head, "(){}")
	v := head
	if colon := strings.Index(head, ":"); colon > 0 {
		v = strings.TrimSpace(head[:colon])
	}
	fields := strings.Fields(v)
	if len(fields) > 0 {
		v = fields[0]
	} else {
		v = "w"
	}
	return v, strings.TrimSpace(g[comma+1:]), true
}

func splitTopLevelArrows(s string) []string {
	var parts []string
	depth := 0
	last := 0
	for i, r := range s {
		switch r {
		case '(', '{', '[', '⟨':
			depth++
		case ')', '}', ']', '⟩':
			if depth > 0 {
				depth--
			}
		case '→':
			if depth == 0 {
				parts = append(parts, strings.TrimSpace(s[last:i]))
				last = i + len("→")
			}
		}
	}
	parts = append(parts, strings.TrimSpace(s[last:]))
	return parts
}

func splitBinaryOp(s, op string) (string, string) {
	g := stripOuterParens(strings.TrimSpace(s))
	depth := 0
	for i := 0; i < len(g); i++ {
		switch g[i] {
		case '(', '{', '[':
			depth++
		case ')', '}', ']':
			if depth > 0 {
				depth--
			}
		}
		if depth == 0 && strings.HasPrefix(g[i:], op) {
			if op == "=" {
				if i > 0 && (g[i-1] == ':' || g[i-1] == '=' || g[i-1] == '!' || g[i-1] == '<' || g[i-1] == '>') {
					continue
				}
				if i+1 < len(g) && (g[i+1] == '=' || g[i+1] == '>') {
					continue
				}
			}
			left := strings.TrimSpace(g[:i])
			right := strings.TrimSpace(g[i+len(op):])
			if left != "" && right != "" {
				return left, right
			}
		}
	}
	return "", ""
}

// normalizeLogicalOps normalizes ASCII logical connectives into Unicode symbols
// without touching alphanumeric identifiers (avoiding `Natural` -> `ℕural` corruption).
func normalizeLogicalOps(s string) string {
	r := strings.NewReplacer(
		"<->", "↔",
		"->", "→",
		"<-", "←",
		`/\\`, "∧",
		`/\`, "∧",
		`\/`, "∨",
		"!=", "≠",
		"<=", "≤",
		">=", "≥",
	)
	out := r.Replace(s)
	return strings.Join(strings.Fields(out), " ")
}

func stripOuterParens(s string) string {
	for strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") {
		depth := 0
		valid := true
		for i := 0; i < len(s)-1; i++ {
			if s[i] == '(' {
				depth++
			} else if s[i] == ')' {
				depth--
				if depth == 0 {
					valid = false
					break
				}
			}
		}
		if valid && depth == 1 {
			s = strings.TrimSpace(s[1 : len(s)-1])
		} else {
			break
		}
	}
	return s
}

var leanReservedKeywords = map[string]bool{
	"by": true, "have": true, "suffices": true, "show": true, "from": true,
	"let": true, "in": true, "fun": true, "match": true, "with": true,
	"if": true, "then": true, "else": true, "do": true, "return": true,
	"for": true, "unless": true, "try": true, "catch": true, "finally": true,
	"theorem": true, "lemma": true, "def": true, "abbrev": true, "example": true,
	"structure": true, "inductive": true, "class": true, "instance": true,
	"axiom": true, "opaque": true, "where": true, "end": true, "namespace": true,
	"section": true, "open": true, "import": true, "variable": true, "universe": true,
	"mutual": true, "private": true, "protected": true, "noncomputable": true,
	"partial": true, "unsafe": true, "scoped": true, "local": true,
	"sorry": true, "admit": true, "Prop": true, "Type": true, "Sort": true,
}

func isLeanIdentStart(r rune) bool {
	return (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' || (r >= 0x0370 && r <= 0x03FF)
}

func isLeanIdentPart(r rune) bool {
	return isLeanIdentStart(r) ||
		(r >= '0' && r <= '9') ||
		r == '\'' || r == '?' || r == '!' ||
		(r >= '₀' && r <= '₉') ||
		(r >= 'ₐ' && r <= 'ₜ') ||
		(r >= '⁰' && r <= '⁹')
}

func isValidLeanIdent(s string) bool {
	if s == "" || leanReservedKeywords[s] {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if !isLeanIdentStart(r) {
				return false
			}
		} else if !isLeanIdentPart(r) {
			return false
		}
	}
	return true
}

func shortDeclName(name string) string {
	if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
		return name[dot+1:]
	}
	return name
}

func containsIdentifier(haystack, ident string) bool {
	if ident == "" {
		return false
	}
	idx := 0
	for {
		pos := strings.Index(haystack[idx:], ident)
		if pos < 0 {
			return false
		}
		abs := idx + pos
		beforeOK := true
		if abs > 0 {
			prevRune, _ := utf8.DecodeLastRuneInString(haystack[:abs])
			beforeOK = !isLeanIdentPart(prevRune)
		}
		afterPos := abs + len(ident)
		afterOK := true
		if afterPos < len(haystack) {
			nextRune, _ := utf8.DecodeRuneInString(haystack[afterPos:])
			afterOK = !isLeanIdentPart(nextRune)
		}
		if beforeOK && afterOK {
			return true
		}
		idx = abs + len(ident)
	}
}

// sanitizeTreeID mirrors `ProofForestExtractor.lean` and `web/js/history.js` (`sanitizeTreeIdent`)
// so tree IDs stay identical across Lean, Go, and JS even for Unicode math identifiers like `step₁`.
func sanitizeTreeID(s string) string {
	var b strings.Builder
	for _, r := range strings.TrimSpace(s) {
		if r == '.' || r == '\'' || r == ' ' || r == '\t' || r == '\n' || r == '\r' {
			b.WriteByte('_')
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

// sanitizeLeanIdentFragment produces a valid Lean 4 identifier prefix (e.g. `Ns.step₁` -> `Ns_step₁`).
func sanitizeLeanIdentFragment(s string) string {
	var b strings.Builder
	for _, r := range strings.TrimSpace(s) {
		if isLeanIdentPart(r) && r != '\'' && r != '?' && r != '!' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	out := strings.Trim(b.String(), "_")
	if out == "" || !isLeanIdentStart([]rune(out)[0]) {
		return "lemma_" + out
	}
	return out
}

func appendUnique(slice []string, item string) []string {
	for _, x := range slice {
		if x == item {
			return slice
		}
	}
	return append(slice, item)
}

func truncateStr(s string, maxLen int) string {
	runes := []rune(s)
	if len(runes) <= maxLen {
		return s
	}
	return string(runes[:maxLen-1]) + "…"
}
