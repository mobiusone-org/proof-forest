package lean

import (
	"container/list"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"strings"
	"sync"
	"unicode/utf8"
)

// ComputeSourceHash returns the hex SHA-256 digest of normalized clean source.
func ComputeSourceHash(cleanSource string) string {
	sum := sha256.Sum256([]byte(cleanSource))
	return hex.EncodeToString(sum[:16])
}

// StripEmbeddedLayout returns pure LF-normalized .lean code without any @proof-forest layout block.
func StripEmbeddedLayout(source string) string {
	return leanLayoutCodec.strip(source)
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

func usesKernelBackend(d WorkerDispatcher) bool {
	for d != nil {
		if u, ok := d.(interface{ UnwrapWorkerDispatcher() WorkerDispatcher }); ok {
			d = u.UnwrapWorkerDispatcher()
			continue
		}
		break
	}
	_, isDefault := d.(defaultBackendDispatcher)
	return isDefault
}

// ElaborateLeanSource elaborates a .lean file through `dispatcher`
// (supporting fair queueing, waiting cancellation, and workspace soft affinity).
// Cache hits and workspace import-cycle diagnostics return immediately without entering the worker queue.
func ElaborateLeanSource(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, filename, source string, workspaceFiles map[string]string) (*ProofForest, error) {
	return elaborateLeanSource(ctx, meta, dispatcher, filename, source, workspaceFiles, false)
}

// elaborateLeanSourceStrict elaborates a .lean file for interactive proof mutations, propagating
// all worker/infrastructure failures (`ErrWorkerTimeout`, `ErrWorkerMemoryLimit`, `ErrLeanToolchainNotFound`,
// `ErrWorkerUnavailable`) as `err != nil` rather than converting them into a 0-tree diagnostic forest.
func elaborateLeanSourceStrict(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, filename, source string, workspaceFiles map[string]string) (*ProofForest, error) {
	return elaborateLeanSource(ctx, meta, dispatcher, filename, source, workspaceFiles, true)
}

func elaborateLeanSource(ctx context.Context, meta DispatchContext, dispatcher WorkerDispatcher, filename, source string, workspaceFiles map[string]string, strict bool) (*ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if dispatcher == nil {
		dispatcher = DefaultWorkerDispatcher()
	}

	clean := StripEmbeddedLayout(source)
	sourceHash := ComputeSourceHash(clean)
	res := ResolveWorkspaceImports(filename, clean, workspaceFiles)

	workerURL := strings.Join(GetRemoteWorkerURLs(), ",")
	activeMode := GetLeanMode()
	backendTag := "local:" + activeMode
	if workerURL != "" {
		backendTag = "remote:" + workerURL + ":" + activeMode
	}
	useCache := usesKernelBackend(dispatcher)
	cacheKey := buildForestCacheKey(backendTag, filename, clean, res)
	if useCache {
		if cached := globalForestLRU.get(cacheKey); cached != nil {
			return cached, nil
		}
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
		if len(forest.ImportedTheorems) > 0 && len(forest.ExternalTheorems) == 0 {
			seenExt := make(map[string]bool, len(forest.ImportedTheorems))
			for _, thm := range forest.ImportedTheorems {
				if seenExt[thm.Name] {
					continue
				}
				seenExt[thm.Name] = true
				forest.ExternalTheorems = append(forest.ExternalTheorems, ExternalTheoremRef{
					Name:      thm.Name,
					ShortName: shortDeclName(thm.Name),
					Module:    thm.OriginModule,
					FilePath:  thm.OriginFile,
					DeclKind:  thm.DeclKind,
					Statement: thm.Statement,
					StartLine: thm.StartLine,
					EndLine:   thm.EndLine,
				})
			}
		}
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
		enrichForestForEditing(forest)
		if useCache && cacheable {
			globalForestLRU.put(cacheKey, forest)
		}
		return forest
	}

	mkErrorForest := func(cause error, engineMode, leanVer, msg string) *ProofForest {
		if engineMode == "" || errors.Is(cause, ErrLeanToolchainNotFound) {
			engineMode = "no-kernel"
		}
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

	forest, err := dispatcher.Dispatch(ctx, meta, filename, clean, res)
	if err != nil {
		if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) || IsDispatchRejection(err) {
			return nil, err
		}
		if strict {
			if errors.Is(err, ErrWorkerTimeout) ||
				errors.Is(err, ErrWorkerMemoryLimit) ||
				errors.Is(err, ErrLeanToolchainNotFound) ||
				errors.Is(err, ErrWorkerUnavailable) {
				return nil, err
			}
			return nil, fmt.Errorf("%w: %w", ErrWorkerUnavailable, err)
		}
		if errors.Is(err, ErrLeanToolchainNotFound) {
			return mkErrorForest(err, "no-kernel", "", err.Error()), nil
		}
		if workerURL != "" {
			return mkErrorForest(err, activeEngineMode, "", "Lean worker error: "+err.Error()), nil
		}
		rt := DetectLocalLeanToolchain()
		return mkErrorForest(err, rt.EngineMode, rt.LeanVersion, "Lean kernel error: "+err.Error()), nil
	}
	return finalize(forest, true), nil
}

// stripLineComments strips nested `/- ... -/` block comments and `--` line comments from rawLine,
// updating *blockDepth across lines while emitting a separating space when a block comment closes.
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
				if *blockDepth == 0 {
					b.WriteByte(' ')
				}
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

func stepBracketDepth(r rune, depth int) (int, bool) {
	switch r {
	case '(', '{', '[', '⟨':
		return depth + 1, false
	case ')', '}', ']', '⟩':
		if depth == 0 {
			return 0, true
		}
		return depth - 1, false
	default:
		return depth, false
	}
}

func indexTopLevelComma(s string) int {
	depth := 0
	for i, r := range s {
		if r == ',' && depth == 0 {
			return i
		}
		depth, _ = stepBracketDepth(r, depth)
	}
	return -1
}

func peelForall(formula string) (binderHead, body string, ok bool) {
	g := stripOuterParens(strings.TrimSpace(formula))
	if !strings.HasPrefix(g, "∀") {
		return "", "", false
	}
	comma := indexTopLevelComma(g)
	if comma < 0 {
		return "", "", false
	}
	head := strings.TrimSpace(strings.TrimPrefix(g[:comma], "∀"))
	rest := strings.TrimSpace(g[comma+1:])
	if head == "" || rest == "" {
		return "", "", false
	}
	return head, rest, true
}

func peelExists(goal string) (varName, body string, ok bool) {
	g := stripOuterParens(strings.TrimSpace(goal))
	if !strings.HasPrefix(g, "∃") {
		return "", "", false
	}
	comma := indexTopLevelComma(g)
	if comma < 0 {
		return "", "", false
	}
	head := strings.TrimSpace(strings.TrimPrefix(g[:comma], "∃"))
	head = strings.TrimLeft(head, "({[ ")
	v := head
	if colon := strings.Index(head, ":"); colon > 0 {
		v = strings.TrimSpace(head[:colon])
	}
	v = strings.Trim(v, "(){}[]")
	fields := strings.Fields(v)
	if len(fields) > 0 && isValidLeanIdent(fields[0]) {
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
		if r == '→' && depth == 0 {
			parts = append(parts, strings.TrimSpace(s[last:i]))
			last = i + len("→")
			continue
		}
		depth, _ = stepBracketDepth(r, depth)
	}
	parts = append(parts, strings.TrimSpace(s[last:]))
	return parts
}

func splitBinaryOp(s, op string) (string, string) {
	g := stripOuterParens(strings.TrimSpace(s))
	depth := 0
	for i, r := range g {
		depth, _ = stepBracketDepth(r, depth)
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
// without touching alphanumeric identifiers, Boolean `!=` (`BEq.bne`), or monadic `>>=` / `<=<`.
func normalizeLogicalOps(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], "<->"):
			b.WriteString("↔")
			i += 3
		case strings.HasPrefix(s[i:], "->"):
			b.WriteString("→")
			i += 2
		case strings.HasPrefix(s[i:], "<-"):
			b.WriteString("←")
			i += 2
		case strings.HasPrefix(s[i:], `/\\`):
			b.WriteString("∧")
			i += 3
		case strings.HasPrefix(s[i:], `/\`):
			b.WriteString("∧")
			i += 2
		case strings.HasPrefix(s[i:], `\/`):
			b.WriteString("∨")
			i += 2
		case strings.HasPrefix(s[i:], "<="):
			if (i > 0 && (s[i-1] == '<' || s[i-1] == '=')) || (i+2 < len(s) && (s[i+2] == '<' || s[i+2] == '>')) {
				b.WriteByte(s[i])
				i++
			} else {
				b.WriteString("≤")
				i += 2
			}
		case strings.HasPrefix(s[i:], ">="):
			if (i > 0 && (s[i-1] == '>' || s[i-1] == '=')) || (i+2 < len(s) && s[i+2] == '>') {
				b.WriteByte(s[i])
				i++
			} else {
				b.WriteString("≥")
				i += 2
			}
		default:
			b.WriteByte(s[i])
			i++
		}
	}
	return strings.Join(strings.Fields(b.String()), " ")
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
