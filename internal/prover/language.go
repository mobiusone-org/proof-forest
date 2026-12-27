// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"encoding/json"
	"errors"
	"fmt"
	"path"
	"path/filepath"
	"strings"
)

const layoutDirectiveTag = "@proof-forest"

// LayoutCommentCodec extracts, strips, and embeds `@proof-forest { ... }` JSON blocks inside
// language-appropriate block comments without invoking external worker processes.
type LayoutCommentCodec struct {
	OpenToken    string
	OpenComment  string
	CloseComment string
	JSONEscaper  *strings.Replacer
}

// LanguageSpec holds lightweight, purely declarative file-format metadata needed by workspace storage
// (extensions, starter template, embedded layout comment delimiters, and module folder prefix check).
type LanguageSpec struct {
	ID              string
	DisplayName     string
	Extensions      []string
	DefaultFilename string
	StarterSource   string
	LineComment     string
	BlockOpen       string
	BlockClose      string
	Codec           LayoutCommentCodec
}

var (
	Lean4Spec = LanguageSpec{
		ID:              "lean4",
		DisplayName:     "Lean 4",
		Extensions:      []string{".lean"},
		DefaultFilename: "Scratchpad.lean",
		StarterSource:   "-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n",
		LineComment:     "--",
		BlockOpen:       "/-",
		BlockClose:      "-/",
		Codec: LayoutCommentCodec{
			OpenToken:    "/-!",
			OpenComment:  "/-! @proof-forest",
			CloseComment: "-/",
			JSONEscaper:  strings.NewReplacer("/-/", `/\u002d\/`, "-/", `-\/`, "/-", `/\u002d`),
		},
	}

	RocqSpec = LanguageSpec{
		ID:              "rocq",
		DisplayName:     "Rocq",
		Extensions:      []string{".v"},
		DefaultFilename: "Scratchpad.v",
		StarterSource:   "(* Rocq Proof Forest Workspace *)\n\nTheorem starter_goal : forall P Q : Prop, P -> (P -> Q) -> Q.\nProof.\n  admit.\nAdmitted.\n",
		BlockOpen:       "(*",
		BlockClose:      "*)",
		Codec: LayoutCommentCodec{
			OpenToken:    "(*",
			OpenComment:  "(* @proof-forest",
			CloseComment: "*)",
			JSONEscaper:  strings.NewReplacer("(*)", `\u0028*\u0029`, "*)", `*\u0029`, "(*", `\u0028*`),
		},
	}

	IsabelleSpec = LanguageSpec{
		ID:              "isabelle",
		DisplayName:     "Isabelle",
		Extensions:      []string{".thy"},
		DefaultFilename: "Scratchpad.thy",
		StarterSource:   "(* Isabelle Proof Forest Workspace *)\ntheory Scratchpad\n  imports Main\nbegin\n\nlemma starter_goal: \"P \\<Longrightarrow> (P \\<Longrightarrow> Q) \\<Longrightarrow> Q\"\n  oops\n\nend\n",
		BlockOpen:       "(*",
		BlockClose:      "*)",
		Codec: LayoutCommentCodec{
			OpenToken:    "(*",
			OpenComment:  "(* @proof-forest",
			CloseComment: "*)",
			JSONEscaper:  strings.NewReplacer("(*)", `\u0028*\u0029`, "*)", `*\u0029`, "(*", `\u0028*`),
		},
	}

	builtinLanguages = []LanguageSpec{
		Lean4Spec,
		RocqSpec,
		IsabelleSpec,
	}

	reservedProjectBasenames = map[string]bool{
		"lakefile.lean": true,
		"lakefile.toml": true,
		"_coqproject":   true,
		"_rocqproject":  true,
	}
)

// RegisteredLanguages returns all built-in LanguageSpecs.
func RegisteredLanguages() []LanguageSpec {
	out := make([]LanguageSpec, len(builtinLanguages))
	copy(out, builtinLanguages)
	return out
}

// LanguageByID looks up a LanguageSpec by language ID (e.g. "lean4", "rocq", "isabelle").
func LanguageByID(id string) (LanguageSpec, bool) {
	norm := strings.ToLower(strings.TrimSpace(id))
	for _, spec := range builtinLanguages {
		if strings.ToLower(spec.ID) == norm {
			return spec, true
		}
	}
	return LanguageSpec{}, false
}

// LanguageForFilename resolves the LanguageSpec matching filename's extension, defaulting to Lean4Spec.
func LanguageForFilename(filename string) LanguageSpec {
	ext := strings.ToLower(filepath.Ext(strings.TrimSpace(filename)))
	for _, spec := range builtinLanguages {
		for _, cand := range spec.Extensions {
			if strings.EqualFold(ext, cand) {
				return spec
			}
		}
	}
	return Lean4Spec
}

// SupportedExtensions returns all registered proof file extensions (e.g. `.lean`, `.v`, `.thy`).
func SupportedExtensions() []string {
	var out []string
	for _, spec := range builtinLanguages {
		out = append(out, spec.Extensions...)
	}
	return out
}

// HasSupportedExtension reports whether filename ends with a registered proof source extension.
func HasSupportedExtension(filename string) bool {
	ext := strings.ToLower(filepath.Ext(strings.TrimSpace(filename)))
	if ext == "" {
		return false
	}
	for _, cand := range SupportedExtensions() {
		if strings.EqualFold(ext, cand) {
			return true
		}
	}
	return false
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
		if lower == "build" || lower == "node_modules" || lower == "__macosx" {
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
	if reservedProjectBasenames[baseLower] {
		return "", fmt.Errorf("%s is excluded from proof forest workspace", path.Base(joined))
	}
	return joined, nil
}

// NormalizeSourceWorkspacePath validates a workspace-relative source file path across all
// supported proof languages, appending `.lean` only when no supported extension is present.
func NormalizeSourceWorkspacePath(raw string) (string, error) {
	return NormalizeSourceWorkspacePathWithDefaultExt(raw, ".lean")
}

// NormalizeSourceWorkspacePathWithDefaultExt validates a workspace-relative source file path,
// appending defaultExt (fallback `.lean`) when no supported extension is given.
func NormalizeSourceWorkspacePathWithDefaultExt(raw, defaultExt string) (string, error) {
	norm, err := NormalizeWorkspacePath(raw)
	if err != nil {
		return "", err
	}
	if !HasSupportedExtension(norm) {
		ext := strings.TrimSpace(defaultExt)
		if ext == "" || !strings.HasPrefix(ext, ".") {
			ext = ".lean"
		}
		norm += ext
	}
	return norm, nil
}

// ExtractEmbeddedLayout parses any `@proof-forest { ... }` layout block embedded in source.
func ExtractEmbeddedLayout(filename, source string) *SidecarLayout {
	return LanguageForFilename(filename).Codec.Extract(source)
}

// StripEmbeddedLayout strips any `@proof-forest { ... }` layout block and normalizes line endings to LF.
func StripEmbeddedLayout(filename, source string) string {
	return LanguageForFilename(filename).Codec.Strip(source)
}

// EmbedLayoutComment appends a language-appropriate `@proof-forest { ... }` comment block when layout is non-empty.
func EmbedLayoutComment(filename, source string, layout *SidecarLayout) string {
	return LanguageForFilename(filename).Codec.Embed(source, layout)
}

// SourceReferencesRootModule reports whether source (ignoring comments) references `rootName.<Submodule>`
// in module import headers (e.g. `import Foo.Bar`, `From Foo Require`, `Require Import Foo.Bar`),
// allowing folder/ZIP upload pairing to distinguish module root packages from wrapper archive folders.
func SourceReferencesRootModule(filename, source, rootName string) bool {
	rootName = strings.TrimSpace(rootName)
	if rootName == "" || source == "" {
		return false
	}
	spec := LanguageForFilename(filename)
	stripped := stripCommentsForScan(source, spec.LineComment, spec.BlockOpen, spec.BlockClose)
	needleDot := rootName + "."
	fields := strings.Fields(stripped)

	switch spec.ID {
	case "lean4":
		for i := 0; i < len(fields); i++ {
			tok := fields[i]
			switch tok {
			case "module", "prelude", "public", "meta", "all":
				continue
			case "import":
				if i+1 < len(fields) && fields[i+1] == "all" {
					i++
				}
				if i+1 >= len(fields) {
					return false
				}
				modTok := fields[i+1]
				i++
				if strings.ContainsAny(modTok, ":()[]{}=;#@") {
					return false
				}
				if strings.HasPrefix(modTok, needleDot) && len(modTok) > len(needleDot) {
					return true
				}
			default:
				return false
			}
		}
		return false

	case "rocq":
		for i := 0; i < len(fields); i++ {
			if fields[i] == "From" && i+2 < len(fields) && fields[i+1] == rootName && strings.HasPrefix(fields[i+2], "Require") {
				return true
			}
			if fields[i] == "Require" {
				for j := i + 1; j < len(fields); j++ {
					cleanTok := strings.Trim(fields[j], ".;")
					if strings.HasPrefix(cleanTok, needleDot) && len(cleanTok) > len(needleDot) {
						return true
					}
					if strings.HasSuffix(fields[j], ".") {
						break
					}
				}
			}
		}
		return false

	default:
		for _, tok := range fields {
			cleanTok := strings.Trim(tok, ".;,()[]{}\"'")
			if strings.HasPrefix(cleanTok, needleDot) && len(cleanTok) > len(needleDot) {
				return true
			}
		}
		return false
	}
}

// StripCommentsForScan removes line and nested block comments while replacing double-quoted string
// literal contents (and escaped characters) with spaces (preserving newlines) so comment delimiters
// or keywords inside string literals (e.g. `"/-"`, `"end"`, `"import"`) never corrupt header/scope scanners.
func StripCommentsForScan(filename, source string) string {
	spec := LanguageForFilename(filename)
	return stripCommentsForScan(source, spec.LineComment, spec.BlockOpen, spec.BlockClose)
}

func stripCommentsForScan(source, lineComment, blockOpen, blockClose string) string {
	var b strings.Builder
	b.Grow(len(source))
	depth := 0
	for i := 0; i < len(source); {
		if depth > 0 {
			if blockOpen != "" && strings.HasPrefix(source[i:], blockOpen) {
				depth++
				i += len(blockOpen)
				continue
			}
			if blockClose != "" && strings.HasPrefix(source[i:], blockClose) {
				depth--
				i += len(blockClose)
				if depth == 0 {
					b.WriteByte(' ')
				}
				continue
			}
			if source[i] == '\n' {
				b.WriteByte('\n')
			}
			i++
			continue
		}
		if source[i] == '"' {
			b.WriteByte('"')
			i++
			escaped := false
			for i < len(source) {
				ch := source[i]
				i++
				if ch == '\n' {
					b.WriteByte('\n')
					escaped = false
					continue
				}
				if escaped {
					b.WriteByte(' ')
					escaped = false
					continue
				}
				if ch == '\\' {
					b.WriteByte(' ')
					escaped = true
					continue
				}
				if ch == '"' {
					b.WriteByte('"')
					break
				}
				b.WriteByte(' ')
			}
			continue
		}
		if blockOpen != "" && strings.HasPrefix(source[i:], blockOpen) {
			depth++
			i += len(blockOpen)
			continue
		}
		if lineComment != "" && strings.HasPrefix(source[i:], lineComment) {
			for i < len(source) && source[i] != '\n' {
				i++
			}
			continue
		}
		b.WriteByte(source[i])
		i++
	}
	return b.String()
}

func isASCIIWhitespace(b byte) bool {
	return b == ' ' || b == '\t' || b == '\r' || b == '\n'
}

func skipASCIIWhitespace(s string, pos int) int {
	for pos < len(s) && isASCIIWhitespace(s[pos]) {
		pos++
	}
	return pos
}

func scanBalancedJSONObject(s string, start int) (int, bool) {
	if start < 0 || start >= len(s) || s[start] != '{' {
		return -1, false
	}
	depth := 0
	inStr := false
	escaped := false
	for i := start; i < len(s); i++ {
		ch := s[i]
		if inStr {
			if escaped {
				escaped = false
				continue
			}
			if ch == '\\' {
				escaped = true
				continue
			}
			if ch == '"' {
				inStr = false
			}
			continue
		}
		switch ch {
		case '"':
			inStr = true
		case '{':
			depth++
		case '}':
			depth--
			if depth == 0 {
				return i + 1, true
			}
		}
	}
	return -1, false
}

func (c LayoutCommentCodec) findNextLayoutBlock(s string, from int) (blockStart, blockEnd, jsonStart, jsonEnd int, ok bool) {
	if c.OpenToken == "" || c.CloseComment == "" {
		return 0, 0, 0, 0, false
	}
	pos := from
	for pos < len(s) {
		rel := strings.Index(s[pos:], c.OpenToken)
		if rel < 0 {
			return 0, 0, 0, 0, false
		}
		candStart := pos + rel
		nextPos := candStart + len(c.OpenToken)

		p := skipASCIIWhitespace(s, nextPos)
		if !strings.HasPrefix(s[p:], layoutDirectiveTag) {
			pos = nextPos
			continue
		}
		p = skipASCIIWhitespace(s, p+len(layoutDirectiveTag))
		if p >= len(s) || s[p] != '{' {
			pos = nextPos
			continue
		}
		jEnd, balanced := scanBalancedJSONObject(s, p)
		if !balanced {
			pos = nextPos
			continue
		}
		q := skipASCIIWhitespace(s, jEnd)
		if !strings.HasPrefix(s[q:], c.CloseComment) {
			pos = nextPos
			continue
		}
		return candStart, q + len(c.CloseComment), p, jEnd, true
	}
	return 0, 0, 0, 0, false
}

func (c LayoutCommentCodec) Extract(source string) *SidecarLayout {
	pos := 0
	for pos < len(source) {
		_, bEnd, jStart, jEnd, ok := c.findNextLayoutBlock(source, pos)
		if !ok {
			return nil
		}
		var layout SidecarLayout
		if json.Unmarshal([]byte(source[jStart:jEnd]), &layout) == nil {
			return &layout
		}
		pos = bEnd
	}
	return nil
}

func (c LayoutCommentCodec) Strip(source string) string {
	norm := strings.ReplaceAll(source, "\r\n", "\n")
	bStart, bEnd, _, _, ok := c.findNextLayoutBlock(norm, 0)
	if !ok {
		return strings.TrimRight(norm, " \t\r\n") + "\n"
	}
	var b strings.Builder
	b.Grow(len(norm))
	last := 0
	for ok {
		b.WriteString(norm[last:bStart])
		last = bEnd
		bStart, bEnd, _, _, ok = c.findNextLayoutBlock(norm, last)
	}
	b.WriteString(norm[last:])
	return strings.TrimRight(b.String(), " \t\r\n") + "\n"
}

func (c LayoutCommentCodec) Embed(source string, layout *SidecarLayout) string {
	clean := c.Strip(source)
	if !layout.HasContent() {
		return clean
	}
	b, err := json.MarshalIndent(layout, "", "  ")
	if err != nil {
		return clean
	}
	jsonStr := string(b)
	if c.JSONEscaper != nil {
		jsonStr = c.JSONEscaper.Replace(jsonStr)
	}
	return clean + "\n" + c.OpenComment + "\n" + jsonStr + "\n" + c.CloseComment + "\n"
}
