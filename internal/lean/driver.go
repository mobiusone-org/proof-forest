package lean

import (
	"path/filepath"
	"strings"
)

// ProverDriver abstracts prover-specific elaboration, tactic synthesis, CST code patching,
// and embedded layout comments so the frontend whiteboard and HTTP layer stay prover-agnostic.
// Each file/project routes to its own ProverDriver (e.g. Lean 4 `.lean` today, Rocq `.v` in future)
// without attempting cross-prover tactic translation.
type ProverDriver interface {
	LanguageID() string
	DisplayName() string
	FileExtensions() []string
	Elaborate(filename, source string, layout *SidecarLayout, workspaceFiles map[string]string) *ProofForest
	Mutate(req MutateRequest) (*MutateResponse, error)
	ExtractEmbeddedLayout(source string) *SidecarLayout
	StripEmbeddedLayout(source string) string
	EmbedLayoutComment(source string, layout *SidecarLayout) string
}

type LeanDriver struct{}

var defaultLeanDriver ProverDriver = &LeanDriver{}

var registeredDrivers = []ProverDriver{
	defaultLeanDriver,
}

// SupportedExtensions returns all file extensions handled by registered ProverDrivers.
func SupportedExtensions() []string {
	var out []string
	for _, drv := range registeredDrivers {
		out = append(out, drv.FileExtensions()...)
	}
	return out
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
	// Default to Lean 4 driver until additional worker drivers (e.g. Rocq `.v`) are registered.
	return defaultLeanDriver
}

func (d *LeanDriver) LanguageID() string {
	return "lean4"
}

func (d *LeanDriver) DisplayName() string {
	return "Lean 4"
}

func (d *LeanDriver) FileExtensions() []string {
	return []string{".lean"}
}

func (d *LeanDriver) Elaborate(filename, source string, layout *SidecarLayout, workspaceFiles map[string]string) *ProofForest {
	return ElaborateLeanSourceWithWorkspace(filename, source, layout, workspaceFiles)
}

func (d *LeanDriver) Mutate(req MutateRequest) (*MutateResponse, error) {
	return MutateLeanProof(req)
}

func (d *LeanDriver) ExtractEmbeddedLayout(source string) *SidecarLayout {
	return ExtractEmbeddedLayout(source)
}

func (d *LeanDriver) StripEmbeddedLayout(source string) string {
	return StripEmbeddedLayout(source)
}

func (d *LeanDriver) EmbedLayoutComment(source string, layout *SidecarLayout) string {
	return EmbedLayoutComment(source, layout)
}
