package lean

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"path"
	"sort"
	"strings"
)

// WorkspaceResolution holds the resolved dependency graph, stdlib header imports,
// cycle diagnostics, and imported theorem signatures for a file inside a workspace.
type WorkspaceResolution struct {
	MainModule       string
	StdlibImports    []StdlibImport
	Deps             []WorkspaceDep
	CycleDiagnostics []Diagnostic
	ImportedTheorems []DerivationTree
	ExternalRefs     []ExternalTheoremRef
}

// NormalizeWorkspacePath validates and normalizes a workspace-relative POSIX file path.
func NormalizeWorkspacePath(raw string) (string, error) {
	s := strings.TrimSpace(strings.ReplaceAll(raw, "\\", "/"))
	s = strings.TrimLeft(s, "/")
	if s == "" {
		return "", errors.New("empty file path")
	}
	if strings.ContainsRune(s, 0) || strings.Contains(s, ":") {
		return "", errors.New("invalid characters in file path")
	}
	parts := strings.Split(s, "/")
	cleanParts := make([]string, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p == "" || p == "." {
			continue
		}
		if p == ".." {
			return "", errors.New("path traversal '..' is not allowed")
		}
		if strings.HasPrefix(p, ".") {
			return "", fmt.Errorf("hidden path segment %q is not allowed", p)
		}
		lower := strings.ToLower(p)
		if lower == "build" || lower == "node_modules" {
			return "", fmt.Errorf("reserved build directory %q is ignored", p)
		}
		cleanParts = append(cleanParts, p)
	}
	if len(cleanParts) == 0 {
		return "", errors.New("empty normalized file path")
	}
	joined := path.Clean(strings.Join(cleanParts, "/"))
	if joined == "." || joined == "/" || strings.HasPrefix(joined, "../") {
		return "", errors.New("invalid normalized file path")
	}
	baseLower := strings.ToLower(path.Base(joined))
	if baseLower == "lakefile.lean" || baseLower == "_coqproject" || baseLower == "_rocqproject" {
		return "", fmt.Errorf("%s is excluded from proof forest workspace", path.Base(joined))
	}
	return joined, nil
}

// NormalizeSourceWorkspacePath validates a workspace-relative source file path across all
// registered ProverDrivers (e.g. `.lean`, `.v`), defaulting to `.lean` only when no extension is given.
func NormalizeSourceWorkspacePath(raw string) (string, error) {
	norm, err := NormalizeWorkspacePath(raw)
	if err != nil {
		return "", err
	}
	if !HasSupportedExtension(norm) {
		norm += ".lean"
	}
	return norm, nil
}

// NormalizeLeanWorkspacePath validates a workspace-relative `.lean` source file path.
func NormalizeLeanWorkspacePath(raw string) (string, error) {
	norm, err := NormalizeWorkspacePath(raw)
	if err != nil {
		return "", err
	}
	if !strings.HasSuffix(strings.ToLower(norm), ".lean") {
		norm += ".lean"
	}
	return norm, nil
}

// PathToModuleName converts a workspace-relative `.lean` path (e.g. `Modular/Basic.lean`)
// into its hierarchical Lean 4 module name (`Modular.Basic`).
func PathToModuleName(relPath string) string {
	s := strings.TrimSpace(strings.ReplaceAll(relPath, "\\", "/"))
	s = strings.TrimLeft(s, "/")
	if strings.HasSuffix(strings.ToLower(s), ".lean") {
		s = s[:len(s)-len(".lean")]
	}
	segs := strings.Split(s, "/")
	out := make([]string, 0, len(segs))
	for _, seg := range segs {
		seg = strings.TrimSpace(seg)
		if seg != "" && seg != "." {
			out = append(out, seg)
		}
	}
	if len(out) == 0 {
		return "Scratchpad"
	}
	return strings.Join(out, ".")
}

// ModuleNameToPath converts a Lean 4 module name (`Modular.Basic`) into `Modular/Basic.lean`.
func ModuleNameToPath(modName string) string {
	s := strings.TrimSpace(modName)
	if s == "" {
		return "Scratchpad.lean"
	}
	return strings.ReplaceAll(s, ".", "/") + ".lean"
}

// ParseLeanImportHeader extracts top-level `import` declarations from the Lean file header,
// accurately skipping `--` line comments and nested `/- ... -/` block comments and stopping
// at the first non-header command.
func ParseLeanImportHeader(cleanSource string) []StdlibImport {
	lines := strings.Split(cleanSource, "\n")
	var imports []StdlibImport
	blockDepth := 0

	for idx, rawLine := range lines {
		lineNo := idx + 1
		i := 0
		var codeBuf strings.Builder

		for i < len(rawLine) {
			if blockDepth > 0 {
				if i+1 < len(rawLine) && rawLine[i] == '/' && rawLine[i+1] == '-' {
					blockDepth++
					i += 2
					continue
				}
				if i+1 < len(rawLine) && rawLine[i] == '-' && rawLine[i+1] == '/' {
					blockDepth--
					i += 2
					continue
				}
				i++
				continue
			}
			if i+1 < len(rawLine) && rawLine[i] == '/' && rawLine[i+1] == '-' {
				blockDepth++
				i += 2
				continue
			}
			if i+1 < len(rawLine) && rawLine[i] == '-' && rawLine[i+1] == '-' {
				break
			}
			codeBuf.WriteByte(rawLine[i])
			i++
		}

		trimmed := strings.TrimSpace(codeBuf.String())
		if trimmed == "" {
			continue
		}

		fields := strings.Fields(trimmed)
		if len(fields) == 0 {
			continue
		}

		// Skip optional header modifiers (`prelude`, `public`, `meta`, `all`)
		pos := 0
		if fields[pos] == "prelude" {
			pos++
			if pos >= len(fields) {
				continue
			}
		}
		for pos < len(fields) && (fields[pos] == "public" || fields[pos] == "meta") {
			pos++
		}
		if pos < len(fields) && fields[pos] == "import" {
			pos++
			if pos < len(fields) && fields[pos] == "all" {
				pos++
			}
			for ; pos < len(fields); pos++ {
				mod := strings.TrimSpace(fields[pos])
				if mod != "" {
					imports = append(imports, StdlibImport{
						Module: mod,
						Line:   lineNo,
					})
				}
			}
			continue
		}

		// Reached the first non-header command (`def`, `theorem`, `open`, `namespace`, etc.)
		break
	}

	return imports
}

type wsModEntry struct {
	module      string
	relPath     string
	cleanSource string
	imports     []StdlibImport
}

// ResolveWorkspaceImports resolves transitive intra-workspace `import` dependencies in topological
// order, detects circular import cycles, collects stdlib imports, and extracts callable theorems
// from imported sibling files.
func ResolveWorkspaceImports(filename, cleanSource string, workspaceFiles map[string]string) WorkspaceResolution {
	normMain, err := NormalizeLeanWorkspacePath(filename)
	if err != nil {
		normMain = "Scratchpad.lean"
	}
	mainMod := PathToModuleName(normMain)
	mainImports := ParseLeanImportHeader(cleanSource)

	res := WorkspaceResolution{
		MainModule: mainMod,
	}

	if len(workspaceFiles) == 0 {
		res.StdlibImports = dedupStdlibImports(mainImports)
		return res
	}

	// Index normalized workspace files by canonical module name
	modMap := make(map[string]*wsModEntry, len(workspaceFiles))
	pathsSorted := make([]string, 0, len(workspaceFiles))
	for k := range workspaceFiles {
		pathsSorted = append(pathsSorted, k)
	}
	sort.Strings(pathsSorted)

	for _, rawPath := range pathsSorted {
		if !strings.HasSuffix(strings.ToLower(strings.TrimSpace(rawPath)), ".lean") {
			continue
		}
		normPath, pErr := NormalizeLeanWorkspacePath(rawPath)
		if pErr != nil {
			continue
		}
		modName := PathToModuleName(normPath)
		if modName == mainMod {
			continue
		}
		cleanDep := StripEmbeddedLayout(workspaceFiles[rawPath])
		modMap[modName] = &wsModEntry{
			module:      modName,
			relPath:     normPath,
			cleanSource: cleanDep,
			imports:     ParseLeanImportHeader(cleanDep),
		}
	}

	var stdlibCollected []StdlibImport
	var topoDeps []WorkspaceDep
	depHashByMod := map[string]string{}

	const (
		unvisited = 0
		visiting  = 1
		visited   = 2
	)
	visitState := map[string]int{
		mainMod: visiting,
	}
	stack := []string{mainMod}

	var visitMod func(entry *wsModEntry, importLineInMain int)
	visitMod = func(entry *wsModEntry, importLineInMain int) {
		visitState[entry.module] = visiting
		stack = append(stack, entry.module)

		var childHashes []string
		for _, imp := range entry.imports {
			if imp.Module == mainMod || visitState[imp.Module] == visiting {
				cycleChain := append(append([]string{}, stack...), imp.Module)
				res.CycleDiagnostics = append(res.CycleDiagnostics, Diagnostic{
					Line:     importLineInMain,
					Column:   1,
					Severity: "error",
					Message:  fmt.Sprintf("circular workspace import detected: %s", strings.Join(cycleChain, " → ")),
				})
				continue
			}
			if depEntry, isWS := modMap[imp.Module]; isWS {
				if visitState[imp.Module] == unvisited {
					visitMod(depEntry, importLineInMain)
				}
				if h, ok := depHashByMod[imp.Module]; ok {
					childHashes = append(childHashes, imp.Module+"="+h)
				}
			} else {
				stdlibCollected = append(stdlibCollected, StdlibImport{
					Module: imp.Module,
					Line:   importLineInMain,
				})
			}
		}

		stack = stack[:len(stack)-1]
		visitState[entry.module] = visited

		sum := sha256.Sum256([]byte(entry.module + "\x00" + entry.cleanSource + "\x00" + strings.Join(childHashes, ",")))
		shortHash := hex.EncodeToString(sum[:12])
		depHashByMod[entry.module] = shortHash

		topoDeps = append(topoDeps, WorkspaceDep{
			Module:   entry.module,
			Filename: entry.relPath,
			Source:   entry.cleanSource,
			Hash:     shortHash,
		})
	}

	for _, imp := range mainImports {
		if imp.Module == mainMod {
			res.CycleDiagnostics = append(res.CycleDiagnostics, Diagnostic{
				Line:     imp.Line,
				Column:   1,
				Severity: "error",
				Message:  fmt.Sprintf("module %q cannot import itself", mainMod),
			})
			continue
		}
		if depEntry, isWS := modMap[imp.Module]; isWS {
			if visitState[imp.Module] == unvisited {
				visitMod(depEntry, imp.Line)
			}
		} else {
			stdlibCollected = append(stdlibCollected, imp)
		}
	}

	res.StdlibImports = dedupStdlibImports(stdlibCollected)
	res.Deps = topoDeps

	// Extract callable theorem signatures from all transitive workspace dependencies
	seenThm := map[string]bool{}
	for _, dep := range topoDeps {
		for _, thm := range extractImportedTheoremsFromSource(dep.Module, dep.Filename, dep.Source) {
			if !seenThm[thm.Name] {
				seenThm[thm.Name] = true
				res.ImportedTheorems = append(res.ImportedTheorems, thm)
				shortName := thm.Name
				if dotIdx := strings.LastIndex(thm.Name, "."); dotIdx >= 0 {
					shortName = thm.Name[dotIdx+1:]
				}
				res.ExternalRefs = append(res.ExternalRefs, ExternalTheoremRef{
					Name:      thm.Name,
					ShortName: shortName,
					Module:    dep.Module,
					FilePath:  dep.Filename,
					DeclKind:  thm.DeclKind,
					Statement: thm.Statement,
					StartLine: thm.StartLine,
					EndLine:   thm.EndLine,
				})
			}
		}
	}

	return res
}

func dedupStdlibImports(in []StdlibImport) []StdlibImport {
	if len(in) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(in))
	out := make([]StdlibImport, 0, len(in))
	for _, it := range in {
		if it.Module == "" || seen[it.Module] {
			continue
		}
		seen[it.Module] = true
		out = append(out, it)
	}
	return out
}

// extractImportedTheoremsFromSource scans top-level and namespaced `theorem`/`lemma` declarations
// in an imported sibling `.lean` file so rule suggestions and the portable AST fallback can reference them.
func extractImportedTheoremsFromSource(moduleName, filePath, cleanSource string) []DerivationTree {
	nsByLine := scanNamespacePrefixesByLine(cleanSource)
	decls := scanDeclarationsForImports(cleanSource)
	out := make([]DerivationTree, 0, len(decls))

	for _, d := range decls {
		if d.kind == "example" || d.name == "" || strings.HasPrefix(d.name, "example_") {
			continue
		}
		_, initHyps, goal := parseSignature(d.header)
		qualName := d.name
		if d.startLine > 0 && d.startLine <= len(nsByLine) && nsByLine[d.startLine-1] != "" {
			qualName = nsByLine[d.startLine-1] + "." + d.name
		}
		treeID := "import_" + sanitizeID(moduleName) + "_" + sanitizeID(qualName)
		rootID := treeID + "_r"
		rootNode := &DerivationNode{
			ID:         rootID,
			TreeID:     treeID,
			Goal:       goal,
			Hypotheses: initHyps,
			Status:     "closed",
		}
		out = append(out, DerivationTree{
			ID:           treeID,
			Name:         qualName,
			OriginModule: moduleName,
			OriginFile:   filePath,
			DeclKind:     d.kind,
			Statement:    goal,
			Verdict:      "verified",
			StartLine:    d.startLine,
			EndLine:      d.endLine,
			RootID:       rootID,
			Nodes:        []*DerivationNode{rootNode},
		})
	}
	return out
}

func scanNamespacePrefixesByLine(cleanSource string) []string {
	lines := strings.Split(cleanSource, "\n")
	out := make([]string, len(lines))
	type scopeFrame struct {
		kind string // "namespace" | "section"
		name string
	}
	var stack []scopeFrame
	inBlock := 0

	currentNS := func() string {
		var parts []string
		for _, f := range stack {
			if f.kind == "namespace" && f.name != "" {
				parts = append(parts, f.name)
			}
		}
		return strings.Join(parts, ".")
	}

	for idx, raw := range lines {
		trimmed := strings.TrimSpace(raw)
		if strings.Contains(trimmed, "/-") {
			inBlock += strings.Count(trimmed, "/-")
		}
		if inBlock > 0 {
			if strings.Contains(trimmed, "-/") {
				inBlock -= strings.Count(trimmed, "-/")
				if inBlock < 0 {
					inBlock = 0
				}
			}
			out[idx] = currentNS()
			continue
		}
		if cIdx := strings.Index(trimmed, "--"); cIdx >= 0 {
			trimmed = strings.TrimSpace(trimmed[:cIdx])
		}
		out[idx] = currentNS()

		fields := strings.Fields(trimmed)
		if len(fields) == 0 {
			continue
		}
		switch fields[0] {
		case "namespace":
			if len(fields) >= 2 {
				for _, seg := range strings.Split(fields[1], ".") {
					if seg != "" {
						stack = append(stack, scopeFrame{kind: "namespace", name: seg})
					}
				}
			}
		case "section":
			secName := ""
			if len(fields) >= 2 {
				secName = fields[1]
			}
			stack = append(stack, scopeFrame{kind: "section", name: secName})
		case "end":
			if len(fields) == 1 {
				if len(stack) > 0 {
					stack = stack[:len(stack)-1]
				}
			} else {
				segs := strings.Split(fields[1], ".")
				for i := len(segs) - 1; i >= 0 && len(stack) > 0; i-- {
					stack = stack[:len(stack)-1]
				}
			}
		}
	}
	return out
}

// scanDeclarationsForImports scans declarations even when indented inside a `namespace` block.
func scanDeclarationsForImports(cleanSource string) []declBlock {
	rawLines := strings.Split(cleanSource, "\n")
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

		if strings.HasPrefix(trimmed, "private ") {
			if cur != nil {
				decls = append(decls, *cur)
				cur = nil
				inByBody = false
			}
			continue
		}

		candDecl := strings.TrimSpace(strings.TrimPrefix(trimmed, "protected "))
		if m := declHeaderRe.FindStringSubmatch(candDecl); m != nil {
			if cur != nil {
				decls = append(decls, *cur)
			}
			name := m[2]
			rest := m[3]
			inByBody = false
			if byIdx := findByAssign(rest); byIdx >= 0 {
				rest = strings.TrimSpace(rest[:byIdx])
				inByBody = true
			} else if assignIdx := strings.Index(rest, ":="); assignIdx >= 0 {
				rest = strings.TrimSpace(rest[:assignIdx])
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

		if cur != nil && !inByBody {
			cur.endLine = lineNo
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
			} else {
				cur.header += " " + trimmed
			}
		}
	}

	if cur != nil {
		decls = append(decls, *cur)
	}
	return decls
}
