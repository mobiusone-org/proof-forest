package lean

import (
	"context"
	"encoding/json"
	"errors"
	"path/filepath"
	"regexp"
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

type layoutCommentCodec struct {
	openComment  string
	closeComment string
	blockRe      *regexp.Regexp
}

func (c layoutCommentCodec) extract(source string) *SidecarLayout {
	m := c.blockRe.FindStringSubmatch(source)
	if len(m) < 2 {
		return nil
	}
	var layout SidecarLayout
	if json.Unmarshal([]byte(m[1]), &layout) != nil {
		return nil
	}
	return &layout
}

func (c layoutCommentCodec) strip(source string) string {
	norm := strings.ReplaceAll(source, "\r\n", "\n")
	cleaned := c.blockRe.ReplaceAllString(norm, "")
	return strings.TrimRight(cleaned, " \t\r\n") + "\n"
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
	return clean + "\n" + c.openComment + "\n" + string(b) + "\n" + c.closeComment + "\n"
}

type stubProverDriver struct {
	id          string
	displayName string
	exts        []string
	codec       layoutCommentCodec
}

var (
	leanLayoutCodec = layoutCommentCodec{
		openComment:  "/-! @proof-forest",
		closeComment: "-/",
		blockRe:      regexp.MustCompile(`(?s)/-!\s*@proof-forest\s*(\{.*?\})\s*-/`),
	}

	defaultLeanDriver ProverDriver = &LeanDriver{}
	rocqStubDriver    ProverDriver = &stubProverDriver{
		id:          "rocq",
		displayName: "Rocq",
		exts:        []string{".v"},
		codec: layoutCommentCodec{
			openComment:  "(* @proof-forest",
			closeComment: "*)",
			blockRe:      regexp.MustCompile(`(?s)\(\*\s*@proof-forest\s*(\{.*?\})\s*\*\)`),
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
	return ElaborateLeanSourceWithDispatcher(ctx, meta, d.dispatcherOrDefault(), filename, source, workspaceFiles)
}

func (d *LeanDriver) Mutate(ctx context.Context, meta DispatchContext, req MutateRequest, workspaceFiles map[string]string) (*MutateResponse, error) {
	return MutateLeanProofWithDispatcher(ctx, meta, d.dispatcherOrDefault(), req, workspaceFiles)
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
			Message:  s.displayName + " kernel worker is not configured yet; Source Studio editing and workspace storage are active.",
		}},
	}, nil
}

func (s *stubProverDriver) Mutate(_ context.Context, _ DispatchContext, _ MutateRequest, _ map[string]string) (*MutateResponse, error) {
	return nil, errors.New(s.displayName + " kernel worker is not configured for interactive whiteboard edits")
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
