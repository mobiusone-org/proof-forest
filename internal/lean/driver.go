package lean

import (
	"context"
	"encoding/json"
	"errors"
	"path/filepath"
	"strings"
)

// ProverDriver abstracts prover-specific elaboration, interactive proof patching,
// and embedded layout comments so the HTTP workspace layer and whiteboard stay prover-agnostic.
type ProverDriver interface {
	FileExtensions() []string
	Elaborate(ctx context.Context, meta DispatchContext, filename, source string, workspaceFiles map[string]string) (*ProofForest, error)
	Mutate(ctx context.Context, meta DispatchContext, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error)
	ExtractEmbeddedLayout(source string) *SidecarLayout
	StripEmbeddedLayout(source string) string
	EmbedLayoutComment(source string, layout *SidecarLayout) string
}

type LeanDriver struct {
	Dispatcher WorkerDispatcher
}

const layoutDirectiveTag = "@proof-forest"

type layoutCommentCodec struct {
	openToken    string
	openComment  string
	closeComment string
	jsonEscaper  *strings.Replacer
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

// findNextLayoutBlock locates the next `<openToken> @proof-forest { ... } <closeComment>` block
// at or after `from`, tracking JSON string literals and escapes so `-/` or `} -/` inside strings
// never truncates extraction or leaves JSON fragments behind during stripping.
func (c layoutCommentCodec) findNextLayoutBlock(s string, from int) (blockStart, blockEnd, jsonStart, jsonEnd int, ok bool) {
	pos := from
	for pos < len(s) {
		rel := strings.Index(s[pos:], c.openToken)
		if rel < 0 {
			return 0, 0, 0, 0, false
		}
		candStart := pos + rel
		nextPos := candStart + len(c.openToken)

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
		if !strings.HasPrefix(s[q:], c.closeComment) {
			pos = nextPos
			continue
		}
		return candStart, q + len(c.closeComment), p, jEnd, true
	}
	return 0, 0, 0, 0, false
}

func (c layoutCommentCodec) extract(source string) *SidecarLayout {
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

func (c layoutCommentCodec) strip(source string) string {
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

func (c layoutCommentCodec) embed(source string, layout *SidecarLayout) string {
	clean := c.strip(source)
	if !layout.HasContent() {
		return clean
	}
	b, err := json.MarshalIndent(layout, "", "  ")
	if err != nil {
		return clean
	}
	jsonStr := string(b)
	if c.jsonEscaper != nil {
		jsonStr = c.jsonEscaper.Replace(jsonStr)
	}
	return clean + "\n" + c.openComment + "\n" + jsonStr + "\n" + c.closeComment + "\n"
}

type stubProverDriver struct {
	id          string
	displayName string
	exts        []string
	codec       layoutCommentCodec
}

var (
	leanLayoutCodec = layoutCommentCodec{
		openToken:    "/-!",
		openComment:  "/-! @proof-forest",
		closeComment: "-/",
		jsonEscaper:  strings.NewReplacer("/-/", `/\u002d\/`, "-/", `-\/`, "/-", `/\u002d`),
	}

	defaultLeanDriver ProverDriver = &LeanDriver{}
	rocqStubDriver    ProverDriver = &stubProverDriver{
		id:          "rocq",
		displayName: "Rocq",
		exts:        []string{".v"},
		codec: layoutCommentCodec{
			openToken:    "(*",
			openComment:  "(* @proof-forest",
			closeComment: "*)",
			jsonEscaper:  strings.NewReplacer("(*)", `\u0028*\u0029`, "*)", `*\u0029`, "(*", `\u0028*`),
		},
	}

	registeredDrivers = []ProverDriver{
		defaultLeanDriver,
		rocqStubDriver,
	}
)

// SupportedExtensions returns all file extensions handled by registered ProverDrivers.
func SupportedExtensions() []string {
	var out []string
	for _, drv := range registeredDrivers {
		out = append(out, drv.FileExtensions()...)
	}
	return out
}

// HasSupportedExtension reports whether filename ends with a registered prover extension.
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

// DriverForFilename selects the appropriate ProverDriver based on file extension.
func DriverForFilename(filename string) ProverDriver {
	ext := strings.ToLower(filepath.Ext(strings.TrimSpace(filename)))
	for _, drv := range registeredDrivers {
		for _, candidate := range drv.FileExtensions() {
			if strings.EqualFold(ext, candidate) {
				return drv
			}
		}
	}
	return defaultLeanDriver
}

func (d *LeanDriver) dispatcherOrDefault() WorkerDispatcher {
	if d != nil && d.Dispatcher != nil {
		return d.Dispatcher
	}
	return DefaultWorkerDispatcher()
}

func (d *LeanDriver) FileExtensions() []string { return []string{".lean"} }

func (d *LeanDriver) Elaborate(ctx context.Context, meta DispatchContext, filename, source string, workspaceFiles map[string]string) (*ProofForest, error) {
	return ElaborateLeanSource(ctx, meta, d.dispatcherOrDefault(), filename, source, workspaceFiles)
}

func (d *LeanDriver) Mutate(ctx context.Context, meta DispatchContext, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	return MutateLeanProof(ctx, meta, d.dispatcherOrDefault(), req, workspaceFiles)
}

func (d *LeanDriver) ExtractEmbeddedLayout(source string) *SidecarLayout {
	return leanLayoutCodec.extract(source)
}

func (d *LeanDriver) StripEmbeddedLayout(source string) string {
	return leanLayoutCodec.strip(source)
}

func (d *LeanDriver) EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return leanLayoutCodec.embed(source, layout)
}

func (s *stubProverDriver) FileExtensions() []string { return s.exts }

func (s *stubProverDriver) Elaborate(ctx context.Context, _ DispatchContext, filename, source string, _ map[string]string) (*ProofForest, error) {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
	}
	clean := s.StripEmbeddedLayout(source)
	return &ProofForest{
		Language:   s.id,
		FileExt:    s.exts[0],
		Filename:   filename,
		Source:     clean,
		SourceHash: ComputeSourceHash(clean),
		EngineMode: "no-kernel",
		Trees:      []DerivationTree{},
		LemmaLinks: []LemmaLink{},
		MetaLinks:  []MetaLink{},
		Diagnostics: []Diagnostic{{
			Line:     1,
			Column:   1,
			Severity: "info",
			Message:  s.displayName + " kernel integration is planned for a future release; Source Studio editing and workspace storage are active.",
		}},
	}, nil
}

func (s *stubProverDriver) Mutate(_ context.Context, _ DispatchContext, _ MutateRequest, _ map[string]string) (*MutateResponse, error) {
	return nil, errors.New(s.displayName + " kernel integration is planned for a future release; interactive whiteboard edits are not available yet")
}

func (s *stubProverDriver) ExtractEmbeddedLayout(source string) *SidecarLayout {
	return s.codec.extract(source)
}

func (s *stubProverDriver) StripEmbeddedLayout(source string) string {
	return s.codec.strip(source)
}

func (s *stubProverDriver) EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return s.codec.embed(source, layout)
}
