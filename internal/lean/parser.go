package lean

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"regexp"
	"runtime"
	"strings"
	"sync"
)

var (
	declHeaderRe  = regexp.MustCompile(`^(theorem|lemma|example)\s+([A-Za-z0-9_'.]+)?\s*(.*)$`)
	layoutBlockRe = regexp.MustCompile(`(?s)/-!\s*@prfrst\s*(\{.*?\})\s*-/`)
	byAssignRe    = regexp.MustCompile(`:=\s*by\b`)
)

type declBlock struct {
	kind      string
	name      string
	header    string
	startLine int
	endLine   int
}

// ComputeSourceHash returns the hex SHA-256 digest of normalized clean source.
func ComputeSourceHash(cleanSource string) string {
	sum := sha256.Sum256([]byte(cleanSource))
	return hex.EncodeToString(sum[:16])
}

// ExtractEmbeddedLayout extracts optional `/-! @prfrst { ... } -/` metadata from a .lean file.
func ExtractEmbeddedLayout(source string) *SidecarLayout {
	m := layoutBlockRe.FindStringSubmatch(source)
	if len(m) < 2 {
		return nil
	}
	var layout SidecarLayout
	if err := json.Unmarshal([]byte(m[1]), &layout); err != nil {
		return nil
	}
	return &layout
}

// StripEmbeddedLayout returns pure LF-normalized .lean code without any @prfrst layout block.
func StripEmbeddedLayout(source string) string {
	norm := strings.ReplaceAll(source, "\r\n", "\n")
	cleaned := layoutBlockRe.ReplaceAllString(norm, "")
	return strings.TrimRight(cleaned, " \t\r\n") + "\n"
}

// EmbedLayoutComment embeds layout JSON inside a valid Lean 4 doc-comment block.
func EmbedLayoutComment(source string, layout *SidecarLayout) string {
	clean := StripEmbeddedLayout(source)
	if layout == nil {
		return clean
	}
	b, err := json.MarshalIndent(layout, "", "  ")
	if err != nil {
		return clean
	}
	return clean + "\n/-! @prfrst\n" + string(b) + "\n-/\n"
}

type forestCacheEntry struct {
	key  string
	json []byte
}

type forestCache struct {
	mu      sync.Mutex
	entries []forestCacheEntry
}

var globalForestLRU = &forestCache{}

func (c *forestCache) get(key string) *ProofForest {
	c.mu.Lock()
	defer c.mu.Unlock()
	for idx, ent := range c.entries {
		if ent.key == key {
			if idx > 0 {
				c.entries = append([]forestCacheEntry{ent}, append(c.entries[:idx], c.entries[idx+1:]...)...)
			}
			var out ProofForest
			if json.Unmarshal(ent.json, &out) == nil {
				return &out
			}
			return nil
		}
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
	next := make([]forestCacheEntry, 0, 32)
	next = append(next, forestCacheEntry{key: key, json: raw})
	for _, ent := range c.entries {
		if ent.key != key && len(next) < 32 {
			next = append(next, ent)
		}
	}
	c.entries = next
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

// ElaborateLeanSource elaborates a standalone .lean file without sibling workspace imports.
func ElaborateLeanSource(filename, source string) *ProofForest {
	return ElaborateLeanSourceWithWorkspace(filename, source, nil)
}

// ElaborateLeanSourceWithWorkspace elaborates a .lean file exclusively through the active Lean 4 kernel
// (remote `lean-worker` container if configured, otherwise local `lean` subprocess).
// It never silently switches to a regex/AST fallback: if the kernel fails or is unavailable,
// it returns an explicit error diagnostic in the ProofForest.
func ElaborateLeanSourceWithWorkspace(filename, source string, workspaceFiles map[string]string) *ProofForest {
	clean := StripEmbeddedLayout(source)
	sourceHash := ComputeSourceHash(clean)
	res := ResolveWorkspaceImports(filename, clean, workspaceFiles)

	workerURL := getRemoteWorkerURL()
	backendTag := "local"
	if workerURL != "" {
		backendTag = "remote:" + workerURL
	}
	cacheKey := buildForestCacheKey(backendTag, filename, clean, res)
	if cached := globalForestLRU.get(cacheKey); cached != nil {
		return cached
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
	if len(res.CycleDiagnostics) > 0 {
		engineMode := "lean4-kernel"
		leanVer := ""
		if workerURL == "" {
			if rt := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH); rt.LeanDetected {
				leanVer = rt.LeanVersion
			} else {
				engineMode = "no-kernel"
			}
		}
		return finalize(&ProofForest{
			EngineMode:  engineMode,
			LeanVersion: leanVer,
		}, true)
	}

	if workerURL != "" {
		forest, err := ElaborateViaRemoteWorkerWithDeps(workerURL, filename, clean, res)
		if err != nil {
			return mkErrorForest("lean4-kernel", "", "Lean worker error: "+err.Error())
		}
		return finalize(forest, true)
	}

	rt := DetectLocalLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	if rt.LeanDetected && rt.LeanPath != "" {
		forest, err := globalWorker.elaborateWithDeps(rt.LeanPath, filename, clean, res)
		if err != nil {
			return mkErrorForest("lean4-kernel", rt.LeanVersion, "Lean kernel error: "+err.Error())
		}
		return finalize(forest, true)
	}

	return mkErrorForest("no-kernel", "", "Lean 4 toolchain not found; install Lean 4 or configure -lean-worker to elaborate proofs.")
}

func scanDeclarations(source string) []declBlock {
	clean := StripEmbeddedLayout(source)
	rawLines := strings.Split(clean, "\n")
	var decls []declBlock

	inBlockComment := 0
	var cur *declBlock
	inByBody := false

	for idx, raw := range rawLines {
		lineNo := idx + 1
		trimmed := strings.TrimSpace(raw)

		if strings.Contains(trimmed, "/-") {
			inBlockComment += strings.Count(trimmed, "/-")
		}
		if inBlockComment > 0 {
			if strings.Contains(trimmed, "-/") {
				inBlockComment -= strings.Count(trimmed, "-/")
				if inBlockComment < 0 {
					inBlockComment = 0
				}
			}
			continue
		}

		if cIdx := strings.Index(raw, "--"); cIdx >= 0 {
			raw = raw[:cIdx]
			trimmed = strings.TrimSpace(raw)
		}
		if trimmed == "" {
			continue
		}

		if countIndent(raw) == 0 && (strings.HasPrefix(trimmed, "import ") ||
			strings.HasPrefix(trimmed, "open ") ||
			strings.HasPrefix(trimmed, "variable ") ||
			strings.HasPrefix(trimmed, "namespace ") ||
			strings.HasPrefix(trimmed, "section ") ||
			strings.HasPrefix(trimmed, "end ") ||
			strings.HasPrefix(trimmed, "universe ") ||
			strings.HasPrefix(trimmed, "set_option ") ||
			strings.HasPrefix(trimmed, "def ") ||
			strings.HasPrefix(trimmed, "abbrev ") ||
			strings.HasPrefix(trimmed, "structure ") ||
			strings.HasPrefix(trimmed, "inductive ") ||
			strings.HasPrefix(trimmed, "class ") ||
			strings.HasPrefix(trimmed, "instance ") ||
			strings.HasPrefix(trimmed, "axiom ") ||
			strings.HasPrefix(trimmed, "opaque ") ||
			strings.HasPrefix(trimmed, "#")) {
			if cur != nil {
				decls = append(decls, *cur)
				cur = nil
				inByBody = false
			}
			continue
		}

		if m := declHeaderRe.FindStringSubmatch(trimmed); m != nil && countIndent(raw) == 0 {
			if cur != nil {
				decls = append(decls, *cur)
			}
			name := m[2]
			if name == "" {
				name = fmt.Sprintf("example_%d", len(decls)+1)
			}
			rest := m[3]
			inByBody = false
			if byIdx := findByAssign(rest); byIdx >= 0 {
				rest = strings.TrimSpace(rest[:byIdx])
				inByBody = true
			} else if strings.HasSuffix(rest, ":=") {
				rest = strings.TrimSpace(strings.TrimSuffix(rest, ":="))
				inByBody = true
			}
			cur = &declBlock{
				kind:      m[1],
				name:      name,
				header:    rest,
				startLine: lineNo,
				endLine:   lineNo,
			}
			continue
		}

		if cur != nil {
			cur.endLine = lineNo
			if !inByBody {
				if byIdx := findByAssign(trimmed); byIdx >= 0 {
					before := strings.TrimSpace(trimmed[:byIdx])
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

	if cur != nil {
		decls = append(decls, *cur)
	}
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
			group := strings.TrimSpace(s[start : i-1])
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
		beforeOK := abs == 0 || !isIdentByte(haystack[abs-1])
		afterPos := abs + len(ident)
		afterOK := afterPos >= len(haystack) || !isIdentByte(haystack[afterPos])
		if beforeOK && afterOK {
			return true
		}
		idx = abs + len(ident)
	}
}

func isIdentByte(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_' || b == '\''
}

func sanitizeID(s string) string {
	var b strings.Builder
	for _, r := range s {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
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
