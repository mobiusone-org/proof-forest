package server

import (
	"embed"
	"encoding/json"
	"io/fs"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"

	"prfrst/internal/lean"
)

type PresetMeta struct {
	ID          string `json:"id"`
	Title       string `json:"title"`
	Subtitle    string `json:"subtitle"`
	Filename    string `json:"filename"`
	Description string `json:"description"`
}

type Server struct {
	examplesFS embed.FS
	workDir    string
	presets    []PresetMeta
}

func New(examplesFS embed.FS, workDir string) *Server {
	return &Server{
		examplesFS: examplesFS,
		workDir:    workDir,
		presets: []PresetMeta{
			{
				ID:          "logic",
				Title:       "01 // Constructive Logic & Coupled ?m",
				Subtitle:    "Natural Deduction Forest",
				Filename:    "LogicForest.lean",
				Description: "Forward `have` cuts, modus ponens lemma reuse, coupled existential witness `?w`, and an open `sorry` frontier.",
			},
			{
				ID:          "nat",
				Title:       "02 // Peano Arithmetic & Macro Folding",
				Subtitle:    "Induction + Rewrite + omega",
				Filename:    "NatArithmetic.lean",
				Description: "Structural `induction` with `zero`/`succ` scopes, equational `rw` chains, and collapsed `omega`/`simp` macro leaves.",
			},
			{
				ID:          "topology",
				Title:       "03 // Continuity & Preimage Forest",
				Subtitle:    "Set & Filter Reasoning",
				Filename:    "TopologySets.lean",
				Description: "Multi-lemma topological proof forest linking open-set intersection preservation to continuous composition.",
			},
			{
				ID:          "stress",
				Title:       "04 // Large-Scale Benchmark (~1,400 Nodes)",
				Subtitle:    "1,400-Node Stress Forest",
				Filename:    "StressBenchmark.lean",
				Description: "Auto-generated 29-theorem valid Lean 4 file (~1,400 derivation nodes) parsed through the standard pipeline.",
			},
		},
	}
}

func (s *Server) RegisterRoutes(mux *http.ServeMux, webFS fs.FS) {
	mux.HandleFunc("GET /api/status", s.handleStatus)
	mux.HandleFunc("GET /api/presets", s.handlePresets)
	mux.HandleFunc("GET /api/preset/{id}", s.handleLoadPreset)
	mux.HandleFunc("POST /api/elaborate", s.handleElaborate)
	mux.HandleFunc("POST /api/mutate", s.handleMutate)
	mux.HandleFunc("GET /api/stress", s.handleStress)
	mux.HandleFunc("POST /api/export", s.handleExport)

	mux.Handle("/", http.FileServer(http.FS(webFS)))
}

func (s *Server) handleStatus(w http.ResponseWriter, r *http.Request) {
	st := lean.DetectLeanToolchain(runtime.GOOS + "/" + runtime.GOARCH)
	writeJSON(w, http.StatusOK, st)
}

func (s *Server) handlePresets(w http.ResponseWriter, r *http.Request) {
	writeJSON(w, http.StatusOK, map[string]any{
		"presets": s.presets,
	})
}

func (s *Server) handleLoadPreset(w http.ResponseWriter, r *http.Request) {
	id := r.PathValue("id")
	var chosen *PresetMeta
	for i := range s.presets {
		if s.presets[i].ID == id {
			chosen = &s.presets[i]
			break
		}
	}
	if chosen == nil {
		writeError(w, http.StatusNotFound, "unknown preset id")
		return
	}

	source, layout := s.readExampleWithSidecar(chosen.Filename)
	forest := lean.ElaborateLeanSource(chosen.Filename, source, layout)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleElaborate(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Filename string              `json:"filename"`
		Source   string              `json:"source"`
		Layout   *lean.SidecarLayout `json:"layout,omitempty"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON payload")
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = "Scratchpad.lean"
	}
	drv := lean.DriverForFilename(req.Filename)
	forest := drv.Elaborate(req.Filename, req.Source, req.Layout)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleMutate(w http.ResponseWriter, r *http.Request) {
	var req lean.MutateRequest
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid JSON mutation payload")
		return
	}
	if strings.TrimSpace(req.Filename) == "" {
		req.Filename = "Scratchpad.lean"
	}
	drv := lean.DriverForFilename(req.Filename)
	res, err := drv.Mutate(req)
	if err != nil {
		writeError(w, http.StatusBadRequest, err.Error())
		return
	}
	writeJSON(w, http.StatusOK, res)
}

func (s *Server) handleStress(w http.ResponseWriter, r *http.Request) {
	nodes := 1400
	if raw := r.URL.Query().Get("nodes"); raw != "" {
		if parsed, err := strconv.Atoi(raw); err == nil {
			nodes = parsed
		}
	}
	forest := lean.GenerateStressForest(nodes)
	writeJSON(w, http.StatusOK, forest)
}

func (s *Server) handleExport(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Filename    string              `json:"filename"`
		Source      string              `json:"source"`
		Mode        string              `json:"mode"` // sidecar | embedded
		PersistDisk bool                `json:"persistDisk"`
		Layout      *lean.SidecarLayout `json:"layout"`
	}
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		writeError(w, http.StatusBadRequest, "invalid export payload")
		return
	}

	baseName := filepath.Base(req.Filename)
	if baseName == "." || baseName == "/" || baseName == "" {
		baseName = "ExportedProof.lean"
	}
	if !strings.HasSuffix(baseName, ".lean") {
		baseName += ".lean"
	}

	drv := lean.DriverForFilename(baseName)
	cleanLean := drv.StripEmbeddedLayout(req.Source)
	sidecarName := strings.TrimSuffix(baseName, filepath.Ext(baseName)) + ".prfrst.json"
	sidecarBytes, _ := json.MarshalIndent(req.Layout, "", "  ")

	outLean := cleanLean
	if req.Mode == "embedded" {
		outLean = drv.EmbedLayoutComment(cleanLean, req.Layout)
	}

	savedPaths := []string{}
	if req.PersistDisk && s.workDir != "" {
		outDir := filepath.Join(s.workDir, "examples")
		_ = os.MkdirAll(outDir, 0o755)
		leanPath := filepath.Join(outDir, baseName)
		if err := os.WriteFile(leanPath, []byte(outLean), 0o644); err == nil {
			savedPaths = append(savedPaths, leanPath)
		}
		if req.Mode != "embedded" && req.Layout != nil {
			scPath := filepath.Join(outDir, sidecarName)
			if err := os.WriteFile(scPath, sidecarBytes, 0o644); err == nil {
				savedPaths = append(savedPaths, scPath)
			}
		}
	}

	writeJSON(w, http.StatusOK, map[string]any{
		"filename":    baseName,
		"sidecarName": sidecarName,
		"leanContent": outLean,
		"sidecarJson": string(sidecarBytes),
		"savedPaths":  savedPaths,
	})
}

func (s *Server) readExampleWithSidecar(filename string) (string, *lean.SidecarLayout) {
	// Prefer local workspace file if modified by user, else embedded example
	var sourceBytes []byte
	if s.workDir != "" {
		diskPath := filepath.Join(s.workDir, "examples", filename)
		if b, err := os.ReadFile(diskPath); err == nil {
			sourceBytes = b
		}
	}
	if len(sourceBytes) == 0 {
		b, _ := s.examplesFS.ReadFile("examples/" + filename)
		sourceBytes = b
	}

	var layout *lean.SidecarLayout
	if s.workDir != "" {
		scName := strings.TrimSuffix(filename, ".lean") + ".prfrst.json"
		scPath := filepath.Join(s.workDir, "examples", scName)
		if b, err := os.ReadFile(scPath); err == nil {
			var parsed lean.SidecarLayout
			if json.Unmarshal(b, &parsed) == nil {
				layout = &parsed
			}
		}
	}
	return string(sourceBytes), layout
}

func writeJSON(w http.ResponseWriter, status int, payload any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(payload)
}

func writeError(w http.ResponseWriter, status int, msg string) {
	writeJSON(w, status, map[string]string{"error": msg})
}
