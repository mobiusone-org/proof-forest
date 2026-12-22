package lean

import (
	"context"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

// ProverDriver is retained inside `internal/lean` for backward compatibility with existing lean package tests;
// `internal/server` routes directly through `prover.Registry` and `prover.Adapter` without importing `internal/lean`.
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

type stubDriverAdapter struct {
	spec prover.LanguageSpec
	stub *prover.StubAdapter
}

var (
	defaultLeanDriver ProverDriver = &LeanDriver{}
	rocqStubDriver    ProverDriver = &stubDriverAdapter{
		spec: prover.RocqSpec,
		stub: prover.NewStubAdapter(prover.RocqSpec),
	}
	registeredDrivers = []ProverDriver{
		defaultLeanDriver,
		rocqStubDriver,
	}
)

func isASCIIWhitespace(b byte) bool {
	return b == ' ' || b == '\t' || b == '\r' || b == '\n'
}

func SupportedExtensions() []string             { return prover.SupportedExtensions() }
func HasSupportedExtension(filename string) bool { return prover.HasSupportedExtension(filename) }

func DriverForFilename(filename string) ProverDriver {
	spec := prover.LanguageForFilename(filename)
	if spec.ID == "rocq" {
		return rocqStubDriver
	}
	if spec.ID != "lean4" {
		return &stubDriverAdapter{spec: spec, stub: prover.NewStubAdapter(spec)}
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
	return prover.Lean4Spec.Codec.Extract(source)
}

func (d *LeanDriver) StripEmbeddedLayout(source string) string {
	return prover.Lean4Spec.Codec.Strip(source)
}

func (d *LeanDriver) EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return prover.Lean4Spec.Codec.Embed(source, layout)
}

func (s *stubDriverAdapter) FileExtensions() []string { return s.spec.Extensions }

func (s *stubDriverAdapter) Elaborate(ctx context.Context, meta DispatchContext, filename, source string, files map[string]string) (*ProofForest, error) {
	return s.stub.Elaborate(ctx, meta, prover.ElaborateInput{Filename: filename, Source: source, Files: files})
}

func (s *stubDriverAdapter) Mutate(ctx context.Context, meta DispatchContext, req MutateRequest, files map[string]string) (*MutateResponse, error) {
	return s.stub.Mutate(ctx, meta, prover.MutateInput{Request: req, Files: files})
}

func (s *stubDriverAdapter) ExtractEmbeddedLayout(source string) *SidecarLayout {
	return s.spec.Codec.Extract(source)
}

func (s *stubDriverAdapter) StripEmbeddedLayout(source string) string {
	return s.spec.Codec.Strip(source)
}

func (s *stubDriverAdapter) EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return s.spec.Codec.Embed(source, layout)
}
