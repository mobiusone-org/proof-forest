// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"bytes"
	"container/list"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"hash/fnv"
	"io"
	"net/http"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode/utf8"
)

var (
	// ErrWorkerTimeout indicates a single elaboration or mutation exceeded the active worker timeout.
	ErrWorkerTimeout = errors.New("prover worker elaboration timed out")

	// ErrWorkerMemoryLimit indicates a worker subprocess exceeded its configured memory limit.
	ErrWorkerMemoryLimit = errors.New("prover worker exceeded subprocess memory limit")

	// ErrWorkerBusy indicates all slots on a worker instance are occupied (HTTP 503).
	ErrWorkerBusy = errors.New("all prover worker slots are busy")

	// ErrToolchainNotFound indicates the requested prover toolchain is not installed or available.
	ErrToolchainNotFound = errors.New("prover toolchain not found")

	// ErrWorkerUnavailable indicates the worker process or remote endpoint failed unexpectedly.
	ErrWorkerUnavailable = errors.New("prover worker unavailable")

	// ErrStaleSourceHash indicates the client attempted to mutate an outdated ProofForest.
	ErrStaleSourceHash = errors.New("proof board is out of sync with un-elaborated source edits; press Elaborate (⌘↵) first")

	// ErrMutateUnsupported indicates the selected prover environment does not support interactive board mutations.
	ErrMutateUnsupported = errors.New("interactive whiteboard edits are not supported by this prover environment")

	// ErrEnvironmentNotFound indicates the workspace requested an environment ID not registered on this server.
	ErrEnvironmentNotFound = errors.New("requested prover environment is not available on this server")
)

// DispatchRejection marks queue-admission, rate-limit, or worker-busy errors that must propagate
// out of `Elaborate` / `Mutate` as HTTP status errors rather than in-band diagnostics.
type DispatchRejection interface {
	error
	IsDispatchRejection() bool
}

// IsDispatchRejection reports whether `err` represents a queue-admission, rate-limit, or worker-busy rejection.
func IsDispatchRejection(err error) bool {
	if err == nil {
		return false
	}
	var rej DispatchRejection
	return errors.As(err, &rej) || errors.Is(err, ErrWorkerBusy)
}

// Capabilities declares the feature depth supported by a prover worker environment.
type Capabilities struct {
	Diagnostics bool `json:"diagnostics"` // Tier 1: Source verification & diagnostics
	Forest      bool `json:"forest"`      // Tier 2: Derivation forest extraction & visualization
	Mutate      bool `json:"mutate"`      // Tier 3: Interactive whiteboard proof construction
}

// EnvironmentInfo describes a selectable prover runtime environment (engine, version, variant, policy, capabilities).
// Safe to expose directly in `/api/status` (contains no internal URLs, filesystem paths, or slot counts).
//
// `DisplayName` carries ONLY the base prover toolchain name (and version when known), e.g. `"Lean 4.37.1"`,
// `"Rocq 9.0"`, or `"Isabelle"`. Execution policy (`Proof-Only`, `Full`), library profile (`Mathlib`), and
// availability/restriction state (`Offline`, `Source Only`, `Restricted`) MUST NOT be embedded in `DisplayName`;
// they are represented by `ExecutionPolicy`, `ID`, `Available`, `EngineMode`, and `Restricted` / `RestrictionBadge`,
// and composed deterministically via `VariantLabel()` and `QualifiedDisplayName()`.
type EnvironmentInfo struct {
	ID                 string       `json:"id"`
	Language           string       `json:"language"`
	DisplayName        string       `json:"displayName"`
	EngineVersion      string       `json:"engineVersion,omitempty"`
	EngineMode         string       `json:"engineMode"`
	Extensions         []string     `json:"extensions"`
	ExecutionPolicy    string       `json:"executionPolicy"` // "proof-only" | "unrestricted"
	Capabilities       Capabilities `json:"capabilities"`
	Available          bool         `json:"available"`
	Restricted         bool         `json:"restricted,omitempty"`
	RestrictionBadge   string       `json:"restrictionBadge,omitempty"`
	RestrictionMessage string       `json:"restrictionMessage,omitempty"`
}

func hasEnvIDToken(id, want string) bool {
	for _, tok := range strings.FieldsFunc(strings.ToLower(id), func(r rune) bool {
		return (r < 'a' || r > 'z') && (r < '0' || r > '9')
	}) {
		if tok == want {
			return true
		}
	}
	return false
}

// BaseDisplayName returns the canonical base toolchain label (`<Prover> [Version]`, e.g. `"Lean 4.37.1"`, `"Rocq 9.0"`),
// falling back to `EngineVersion`, language `DisplayName`, or `ID` when `DisplayName` is empty.
func (e EnvironmentInfo) BaseDisplayName() string {
	if name := strings.TrimSpace(e.DisplayName); name != "" {
		return name
	}
	if strings.EqualFold(e.Language, "lean4") && strings.TrimSpace(e.EngineVersion) != "" {
		return FormatShortLeanDisplayName(e.EngineVersion)
	}
	if ver := strings.TrimSpace(e.EngineVersion); ver != "" {
		return ver
	}
	if spec, ok := LanguageByID(e.Language); ok && spec.DisplayName != "" {
		return spec.DisplayName
	}
	if id := strings.TrimSpace(e.ID); id != "" {
		return id
	}
	return "Prover"
}

// VariantLabel returns the profile or execution-tier qualifier (`"Mathlib"`, `"Full"`, or `""`) derived strictly
// from structured fields (`ID`, `Language`, `ExecutionPolicy`) without inspecting `DisplayName`.
func (e EnvironmentInfo) VariantLabel() string {
	if hasEnvIDToken(e.ID, "mathlib") {
		return "Mathlib"
	}
	if hasEnvIDToken(e.ID, "full") || (e.ExecutionPolicy == PolicyUnrestricted && strings.EqualFold(e.Language, "lean4")) {
		return "Full"
	}
	return ""
}

// QualifiedDisplayName composes `BaseDisplayName()` with `VariantLabel()` (e.g. `"Lean 4.37.1 · Mathlib"`,
// `"Lean 4.37.1 · Full"`, `"Lean 4.37.1"`, `"Rocq 9.0"`) for contexts without a separate policy badge pill.
func (e EnvironmentInfo) QualifiedDisplayName() string {
	base := e.BaseDisplayName()
	if strings.TrimSpace(e.DisplayName) == "" && strings.TrimSpace(e.EngineVersion) == "" && strings.TrimSpace(e.Language) == "" {
		return base
	}
	if v := e.VariantLabel(); v != "" {
		return base + " · " + v
	}
	return base
}

// ValidateEnvironmentDisplayName verifies that `DisplayName` follows the canonical base-toolchain contract
// (non-empty and free of execution-policy, library-profile, or runtime-state suffixes).
func ValidateEnvironmentDisplayName(raw string) error {
	clean := strings.TrimSpace(raw)
	if clean == "" {
		return errors.New("EnvironmentInfo.DisplayName must not be empty")
	}
	lower := strings.ToLower(clean)
	for _, forbidden := range []string{
		"proof-only",
		"proof only",
		"unrestricted",
		"mathlib",
		"(std)",
		"(full",
		"· full",
		"+ full",
		" full",
		"source only",
		"source-only",
		"(offline)",
		"· offline",
		"(restricted)",
	} {
		if strings.Contains(lower, forbidden) {
			return fmt.Errorf("EnvironmentInfo.DisplayName %q must contain only base engine/version (found %q)", raw, forbidden)
		}
	}
	return nil
}

// WorkerInfoResponse is the wire payload returned by `GET /v1/info` and `GET /healthz`.
type WorkerInfoResponse struct {
	OK              bool            `json:"ok"`
	ProtocolVersion string          `json:"protocolVersion"`
	Environment     EnvironmentInfo `json:"environment"`
	WorkerActive    bool            `json:"workerActive"`
	WorkerSlots     int             `json:"workerSlots"`
	BusySlots       int             `json:"busySlots"`
	GoArch          string          `json:"goArch,omitempty"`

	// Backward-compatible status fields
	EngineMode  string `json:"engineMode,omitempty"`
	LeanMode    string `json:"leanMode,omitempty"`
	LeanVersion string `json:"leanVersion,omitempty"`
}

// ElaborateInput is the wire request sent to `POST /v1/elaborate`.
type ElaborateInput struct {
	AffinityKey string            `json:"affinityKey,omitempty"`
	Filename    string            `json:"filename"`
	Source      string            `json:"source"`
	Files       map[string]string `json:"files,omitempty"`
	LeanOptions []LakeOptionEntry `json:"leanOptions,omitempty"`
}

// WorkerElaborateResponse is the wire response returned by `POST /v1/elaborate`.
type WorkerElaborateResponse struct {
	Error       string       `json:"error,omitempty"`
	ErrorCode   string       `json:"errorCode,omitempty"`
	Busy        bool         `json:"busy,omitempty"`
	TimedOut    bool         `json:"timedOut,omitempty"`
	MemoryLimit bool         `json:"memoryLimit,omitempty"`
	Forest      *ProofForest `json:"forest,omitempty"`
}

// MutateInput is the wire request sent to `POST /v1/mutate`.
type MutateInput struct {
	AffinityKey string            `json:"affinityKey,omitempty"`
	Request     MutateRequest     `json:"request"`
	Files       map[string]string `json:"files,omitempty"`
	LeanOptions []LakeOptionEntry `json:"leanOptions,omitempty"`
}

// WorkerMutateResponse is the wire response returned by `POST /v1/mutate`.
type WorkerMutateResponse struct {
	Error       string          `json:"error,omitempty"`
	ErrorCode   string          `json:"errorCode,omitempty"`
	Busy        bool            `json:"busy,omitempty"`
	TimedOut    bool            `json:"timedOut,omitempty"`
	MemoryLimit bool            `json:"memoryLimit,omitempty"`
	Result      *MutateResponse `json:"result,omitempty"`
}

// DispatchContext carries request-scoped scheduling and routing metadata.
type DispatchContext struct {
	ActorKey      string
	WorkspaceID   string
	EnvironmentID string
}

// Adapter is the unified prover backend contract implemented equally by in-process adapters,
// remote HTTP worker pools, and no-kernel language stubs.
type Adapter interface {
	Info(ctx context.Context) WorkerInfoResponse
	Elaborate(ctx context.Context, meta DispatchContext, in ElaborateInput) (*ProofForest, error)
	Mutate(ctx context.Context, meta DispatchContext, in MutateInput) (*MutateResponse, error)
}

// StubAdapter provides source-only storage and informative roadmap diagnostics for languages
// that have no active worker connected.
type StubAdapter struct {
	Spec LanguageSpec
}

func NewStubAdapter(spec LanguageSpec) *StubAdapter {
	return &StubAdapter{Spec: spec}
}

func (s *StubAdapter) Info(_ context.Context) WorkerInfoResponse {
	ext := ".lean"
	if len(s.Spec.Extensions) > 0 {
		ext = s.Spec.Extensions[0]
	}
	return WorkerInfoResponse{
		OK:              false,
		ProtocolVersion: ProtocolVersion,
		Environment: EnvironmentInfo{
			ID:              s.Spec.ID + "-stub",
			Language:        s.Spec.ID,
			DisplayName:     s.Spec.DisplayName,
			EngineMode:      "no-kernel",
			Extensions:      []string{ext},
			ExecutionPolicy: PolicyProofOnly,
			Capabilities:    Capabilities{},
			Available:       false,
		},
		EngineMode: "no-kernel",
	}
}

func (s *StubAdapter) Elaborate(ctx context.Context, _ DispatchContext, in ElaborateInput) (*ProofForest, error) {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
	}
	ext := ".lean"
	if len(s.Spec.Extensions) > 0 {
		ext = s.Spec.Extensions[0]
	}
	clean := s.Spec.Codec.Strip(in.Source)
	return &ProofForest{
		Language:   s.Spec.ID,
		FileExt:    ext,
		Filename:   in.Filename,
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
			Message:  s.Spec.DisplayName + " kernel integration is planned for a future release; Source Studio editing and workspace storage are active.",
		}},
	}, nil
}

func (s *StubAdapter) Mutate(_ context.Context, _ DispatchContext, _ MutateInput) (*MutateResponse, error) {
	return nil, fmt.Errorf("%w: %s kernel integration is planned for a future release; interactive whiteboard edits are not available yet", ErrMutateUnsupported, s.Spec.DisplayName)
}

// HeaderProofForestActor optionally propagates `DispatchContext.ActorKey` across internal Worker API v1 HTTP calls.
const HeaderProofForestActor = "X-Proof-Forest-Actor"

var configuredMaxWorkerReqBytes atomic.Int64

// SetMaxWorkerRequestBytes configures the maximum JSON request body size accepted by Worker API v1
// HTTP handlers (`0` restores the 40 MiB default; `< 0` disables the request byte cap).
func SetMaxWorkerRequestBytes(n int64) {
	configuredMaxWorkerReqBytes.Store(n)
}

// GetMaxWorkerRequestBytes returns the effective Worker API v1 JSON request cap (`< 0` means unlimited).
func GetMaxWorkerRequestBytes() int64 {
	v := configuredMaxWorkerReqBytes.Load()
	if v == 0 {
		return MaxWorkerRequestBytes
	}
	return v
}

// ConfigureWorkerRequestLimitFromEnv scales the Worker API v1 JSON request cap from
// `PROOF_FOREST_MAX_WORKSPACE_MB` when set (`0` or `"unlimited"` disables the cap).
func ConfigureWorkerRequestLimitFromEnv() error {
	mb, unlimited, set, err := ParseOptionalLimitEnv("PROOF_FOREST_MAX_WORKSPACE_MB")
	if err != nil {
		return err
	}
	if !set {
		return nil
	}
	if unlimited {
		SetMaxWorkerRequestBytes(-1)
		return nil
	}
	wireBytes := (int64(mb) << 20) + (8 << 20)
	if wireBytes < MaxWorkerRequestBytes {
		wireBytes = MaxWorkerRequestBytes
	}
	SetMaxWorkerRequestBytes(wireBytes)
	return nil
}

func sanitizeDispatchHeaderToken(raw string) string {
	s := strings.TrimSpace(raw)
	if s == "" || !utf8.ValidString(s) {
		return ""
	}
	nonASCII := false
	for _, r := range s {
		if r < 0x20 || r == 0x7f {
			return ""
		}
		if r > 0x7e {
			nonASCII = true
		}
	}
	if !nonASCII && len(s) <= 192 {
		return s
	}
	sum := sha256.Sum256([]byte(s))
	return "sha256:" + hex.EncodeToString(sum[:])
}

func decodeWorkerJSONBody(w http.ResponseWriter, r *http.Request, dst any, maxBytesMsg, invalidMsg string) (errMsg, errCode string, status int) {
	if limit := GetMaxWorkerRequestBytes(); limit > 0 {
		r.Body = http.MaxBytesReader(w, r.Body, limit)
	}
	dec := json.NewDecoder(r.Body)
	if err := dec.Decode(dst); err != nil {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			return maxBytesMsg, "payload_too_large", http.StatusRequestEntityTooLarge
		}
		return invalidMsg, "bad_request", http.StatusBadRequest
	}
	var trailing any
	if err := dec.Decode(&trailing); !errors.Is(err, io.EOF) {
		var maxErr *http.MaxBytesError
		if errors.As(err, &maxErr) {
			return maxBytesMsg, "payload_too_large", http.StatusRequestEntityTooLarge
		}
		return invalidMsg, "bad_request", http.StatusBadRequest
	}
	return "", "", 0
}

// NewWorkerHTTPHandler exposes any `Adapter` over the standard Worker API v1 HTTP endpoints:
//   - `GET /v1/info` (and `GET /healthz`)
//   - `POST /v1/elaborate` (and `POST /elaborate` backward compatibility)
//   - `POST /v1/mutate`
func NewWorkerHTTPHandler(adapter Adapter) http.Handler {
	mux := http.NewServeMux()

	handleInfo := func(w http.ResponseWriter, r *http.Request) {
		resp := adapter.Info(r.Context())
		if resp.ProtocolVersion == "" {
			resp.ProtocolVersion = ProtocolVersion
		}
		if resp.EngineMode == "" {
			resp.EngineMode = resp.Environment.EngineMode
		}
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		if !resp.OK {
			w.WriteHeader(http.StatusServiceUnavailable)
		}
		_ = json.NewEncoder(w).Encode(resp)
	}

	handleElaborate := func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		var req ElaborateInput
		if errMsg, errCode, status := decodeWorkerJSONBody(
			w, r, &req,
			"elaboration request exceeds worker size limit",
			"invalid JSON request",
		); status != 0 {
			w.WriteHeader(status)
			_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
				Error:     errMsg,
				ErrorCode: errCode,
			})
			return
		}

		meta := DispatchContext{
			ActorKey:    sanitizeDispatchHeaderToken(r.Header.Get(HeaderProofForestActor)),
			WorkspaceID: req.AffinityKey,
		}
		forest, err := adapter.Elaborate(r.Context(), meta, req)
		if err != nil {
			writeWorkerElaborateError(w, err)
			return
		}
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{Forest: forest})
	}

	handleMutate := func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json; charset=utf-8")
		var req MutateInput
		if errMsg, errCode, status := decodeWorkerJSONBody(
			w, r, &req,
			"mutation request exceeds worker size limit",
			"invalid JSON mutation request",
		); status != 0 {
			w.WriteHeader(status)
			_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
				Error:     errMsg,
				ErrorCode: errCode,
			})
			return
		}

		info := adapter.Info(r.Context())
		if !info.Environment.Capabilities.Mutate {
			w.WriteHeader(http.StatusNotImplemented)
			_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
				Error:     ErrMutateUnsupported.Error(),
				ErrorCode: "unsupported",
			})
			return
		}

		affinity := req.AffinityKey
		if affinity == "" {
			affinity = req.Request.WorkspaceID
		}
		meta := DispatchContext{
			ActorKey:    sanitizeDispatchHeaderToken(r.Header.Get(HeaderProofForestActor)),
			WorkspaceID: affinity,
		}
		res, err := adapter.Mutate(r.Context(), meta, req)
		if err != nil {
			writeWorkerMutateError(w, err)
			return
		}
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{Result: res})
	}

	mux.HandleFunc("GET /v1/info", handleInfo)
	mux.HandleFunc("GET /healthz", handleInfo)
	mux.HandleFunc("POST /v1/elaborate", handleElaborate)
	mux.HandleFunc("POST /elaborate", handleElaborate)
	mux.HandleFunc("POST /v1/mutate", handleMutate)
	return mux
}

func writeWorkerElaborateError(w http.ResponseWriter, err error) {
	switch {
	case errors.Is(err, ErrWorkerBusy) || IsDispatchRejection(err):
		w.Header().Set("Retry-After", "1")
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:     err.Error(),
			ErrorCode: "busy",
			Busy:      true,
		})
	case errors.Is(err, ErrWorkerTimeout):
		w.WriteHeader(http.StatusGatewayTimeout)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:     err.Error(),
			ErrorCode: "timeout",
			TimedOut:  true,
		})
	case errors.Is(err, ErrWorkerMemoryLimit):
		w.WriteHeader(http.StatusUnprocessableEntity)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:       err.Error(),
			ErrorCode:   "memory_limit",
			MemoryLimit: true,
		})
	case errors.Is(err, ErrToolchainNotFound):
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:     err.Error(),
			ErrorCode: "toolchain_missing",
		})
	case errors.Is(err, ErrWorkerUnavailable):
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:     err.Error(),
			ErrorCode: "worker_unavailable",
		})
	default:
		w.WriteHeader(http.StatusInternalServerError)
		_ = json.NewEncoder(w).Encode(WorkerElaborateResponse{
			Error:     err.Error(),
			ErrorCode: "internal_error",
		})
	}
}

func writeWorkerMutateError(w http.ResponseWriter, err error) {
	switch {
	case errors.Is(err, ErrStaleSourceHash):
		w.WriteHeader(http.StatusConflict)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "stale_source",
		})
	case errors.Is(err, ErrMutateUnsupported):
		w.WriteHeader(http.StatusNotImplemented)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "unsupported",
		})
	case errors.Is(err, ErrWorkerBusy) || IsDispatchRejection(err):
		w.Header().Set("Retry-After", "1")
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "busy",
			Busy:      true,
		})
	case errors.Is(err, ErrWorkerTimeout):
		w.WriteHeader(http.StatusGatewayTimeout)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "timeout",
			TimedOut:  true,
		})
	case errors.Is(err, ErrWorkerMemoryLimit):
		w.WriteHeader(http.StatusUnprocessableEntity)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:       err.Error(),
			ErrorCode:   "memory_limit",
			MemoryLimit: true,
		})
	case errors.Is(err, ErrToolchainNotFound):
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "toolchain_missing",
		})
	case errors.Is(err, ErrWorkerUnavailable):
		w.WriteHeader(http.StatusServiceUnavailable)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "worker_unavailable",
		})
	default:
		w.WriteHeader(http.StatusBadRequest)
		_ = json.NewEncoder(w).Encode(WorkerMutateResponse{
			Error:     err.Error(),
			ErrorCode: "bad_request",
		})
	}
}

// ─── Remote HTTP Worker Client & Replica Pool ───

var (
	defaultHealthHTTPClient = &http.Client{Timeout: 2 * time.Second}
	defaultWorkerHTTPClient = &http.Client{Timeout: 65 * time.Second}
)

// NormalizeLegacyWorkerInfo populates `Environment` when probing an older `/healthz` response
// that only emitted legacy Lean fields (`engineMode`, `leanMode`, `leanVersion`).
func NormalizeLegacyWorkerInfo(info WorkerInfoResponse) WorkerInfoResponse {
	if info.ProtocolVersion == "" {
		info.ProtocolVersion = ProtocolVersion
	}
	if info.Environment.ID != "" {
		info.Environment.Available = info.OK
		if info.EngineMode == "" {
			info.EngineMode = info.Environment.EngineMode
		}
		if info.LeanVersion == "" && info.Environment.Language == "lean4" {
			info.LeanVersion = info.Environment.EngineVersion
		}
		return info
	}

	mode := strings.TrimSpace(info.LeanMode)
	if mode == "" {
		if info.EngineMode == "lean4-kernel" {
			mode = "full"
		} else {
			mode = PolicyProofOnly
		}
	}
	engMode := strings.TrimSpace(info.EngineMode)
	if engMode == "" {
		if mode == "full" {
			engMode = "lean4-kernel"
		} else {
			engMode = "lean4-proof-only"
		}
	}
	policy := PolicyProofOnly
	if mode == "full" || engMode == "lean4-kernel" {
		policy = PolicyUnrestricted
	}
	dispVer := strings.TrimSpace(info.LeanVersion)
	dispName := FormatShortLeanDisplayName(dispVer)
	envID := "lean4-" + mode
	info.EngineMode = engMode
	info.LeanMode = mode
	info.Environment = EnvironmentInfo{
		ID:              envID,
		Language:        "lean4",
		DisplayName:     dispName,
		EngineVersion:   dispVer,
		EngineMode:      engMode,
		Extensions:      []string{".lean"},
		ExecutionPolicy: policy,
		Capabilities: Capabilities{
			Diagnostics: true,
			Forest:      true,
			Mutate:      true,
		},
		Available: info.OK,
	}
	return info
}

// FormatShortLeanDisplayName normalizes a raw `lean --version` string or version number
// into a clean `"Lean X.Y.Z"` display name without redundant execution-policy suffixes.
func FormatShortLeanDisplayName(rawVer string) string {
	v := strings.TrimSpace(rawVer)
	if v == "" {
		return "Lean 4"
	}
	lower := strings.ToLower(v)
	if idx := strings.Index(lower, "version "); idx >= 0 {
		rest := strings.TrimSpace(v[idx+len("version "):])
		end := strings.IndexAny(rest, ",) \t\r\n")
		if end > 0 {
			rest = rest[:end]
		}
		if rest != "" {
			return "Lean " + rest
		}
	}
	if idx := strings.Index(v, "("); idx > 0 {
		v = strings.TrimSpace(v[:idx])
	}
	if v == "" || strings.EqualFold(v, "lean") {
		return "Lean 4"
	}
	if strings.HasPrefix(strings.ToLower(v), "lean") {
		return v
	}
	return "Lean " + v
}

// ProbeWorkerInfo queries `<baseURL>/v1/info` (falling back to `<baseURL>/healthz` when
// `/v1/info` is unsupported) and returns `(info, true)` when the worker responds HTTP 200 with `ok: true`.
func ProbeWorkerInfo(baseURL string) (WorkerInfoResponse, bool) {
	return ProbeWorkerEndpoints(baseURL, "/v1/info", "/healthz")
}

// ProbeWorkerEndpoints probes `endpoints` in order against `baseURL` and returns the normalized
// `WorkerInfoResponse` from the first endpoint responding HTTP 200 with `ok: true`.
func ProbeWorkerEndpoints(baseURL string, endpoints ...string) (WorkerInfoResponse, bool) {
	u := strings.TrimRight(strings.TrimSpace(baseURL), "/")
	if u == "" || len(endpoints) == 0 {
		return WorkerInfoResponse{}, false
	}
	for i, endpoint := range endpoints {
		isLast := i == len(endpoints)-1
		resp, err := defaultHealthHTTPClient.Get(u + endpoint)
		if err != nil {
			return WorkerInfoResponse{}, false
		}
		if resp.StatusCode != http.StatusOK {
			_ = resp.Body.Close()
			if !isLast {
				continue
			}
			return WorkerInfoResponse{}, false
		}
		var body WorkerInfoResponse
		decErr := json.NewDecoder(resp.Body).Decode(&body)
		_ = resp.Body.Close()
		if decErr != nil || !body.OK {
			if !isLast && (decErr != nil || strings.TrimSpace(body.ProtocolVersion) == "") {
				continue
			}
			return WorkerInfoResponse{}, false
		}
		return NormalizeLegacyWorkerInfo(body), true
	}
	return WorkerInfoResponse{}, false
}

// HashAffinityIndex deterministically maps an affinity key (e.g. workspace ID) onto `[0, count)`.
func HashAffinityIndex(key string, count int) int {
	if count <= 1 || key == "" {
		return 0
	}
	h := fnv.New32a()
	_, _ = h.Write([]byte(key))
	return int(h.Sum32() % uint32(count))
}

// RemotePoolAdapter dispatches `Elaborate` and `Mutate` requests across one or more remote HTTP
// worker replicas sharing the same environment, with workspace soft affinity and HTTP 503 Busy failover.
type RemotePoolAdapter struct {
	urls                 []string
	clientTimeout        func() time.Duration
	expectedEnv          EnvironmentInfo
	disallowUnrestricted bool
	probeFn              func(string) (WorkerInfoResponse, bool)
	calls                atomic.Int64
}

func NewRemotePoolAdapter(urls []string, expectedEnv EnvironmentInfo, timeoutFn func() time.Duration) *RemotePoolAdapter {
	return newGuardedRemotePoolAdapter(urls, expectedEnv, timeoutFn, false, nil)
}

func newGuardedRemotePoolAdapter(
	urls []string,
	expectedEnv EnvironmentInfo,
	timeoutFn func() time.Duration,
	disallowUnrestricted bool,
	probeFn func(string) (WorkerInfoResponse, bool),
) *RemotePoolAdapter {
	clean := make([]string, 0, len(urls))
	seen := map[string]bool{}
	for _, raw := range urls {
		u := strings.TrimRight(strings.TrimSpace(raw), "/")
		if u != "" && !seen[u] {
			seen[u] = true
			clean = append(clean, u)
		}
	}
	return &RemotePoolAdapter{
		urls:                 clean,
		expectedEnv:          expectedEnv,
		clientTimeout:        timeoutFn,
		disallowUnrestricted: disallowUnrestricted,
		probeFn:              probeFn,
	}
}

func (p *RemotePoolAdapter) URLs() []string {
	out := make([]string, len(p.urls))
	copy(out, p.urls)
	return out
}

// Calls returns the number of non-503 requests dispatched by this pool adapter.
func (p *RemotePoolAdapter) Calls() int64 {
	return p.calls.Load()
}

func (p *RemotePoolAdapter) httpTimeout() time.Duration {
	if p.clientTimeout != nil {
		if d := p.clientTimeout(); d > 0 {
			return d
		}
	}
	return 65 * time.Second
}

func (p *RemotePoolAdapter) Info(_ context.Context) WorkerInfoResponse {
	var agg WorkerInfoResponse
	agg.ProtocolVersion = ProtocolVersion
	agg.Environment = p.expectedEnv
	anyOK := false
	for _, u := range p.urls {
		info, ok := ProbeWorkerInfo(u)
		if !ok {
			continue
		}
		if !anyOK {
			agg = info
			anyOK = true
		} else {
			slots := info.WorkerSlots
			if slots <= 0 {
				slots = 1
			}
			agg.WorkerSlots += slots
			agg.BusySlots += info.BusySlots
			if info.WorkerActive {
				agg.WorkerActive = true
			}
		}
		if agg.WorkerSlots <= 0 {
			agg.WorkerSlots = 1
		}
	}
	agg.OK = anyOK
	agg.Environment.Available = anyOK
	return agg
}

func (p *RemotePoolAdapter) resolveDispatchRouting(affinityKey, rawActorKey string) (actorHeader string, startIdx int) {
	actorHeader = sanitizeDispatchHeaderToken(rawActorKey)
	hashKey := affinityKey
	if hashKey == "" {
		hashKey = actorHeader
	}
	return actorHeader, HashAffinityIndex(hashKey, len(p.urls))
}

func (p *RemotePoolAdapter) Elaborate(ctx context.Context, meta DispatchContext, in ElaborateInput) (*ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if len(p.urls) == 0 {
		return nil, ErrWorkerUnavailable
	}
	if in.AffinityKey == "" {
		in.AffinityKey = meta.WorkspaceID
	}
	bodyBytes, err := json.Marshal(in)
	if err != nil {
		return nil, err
	}

	actorHeader, startIdx := p.resolveDispatchRouting(in.AffinityKey, meta.ActorKey)
	deadline := time.Now().Add(p.httpTimeout())

	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		var lastErr error
		sawBusy := false
		for k := 0; k < len(p.urls); k++ {
			targetURL := p.urls[(startIdx+k)%len(p.urls)]
			forest, callErr := p.callSingleElaborate(ctx, targetURL, actorHeader, bodyBytes)
			if callErr == nil {
				return forest, nil
			}
			lastErr = callErr
			if errors.Is(callErr, ErrWorkerBusy) {
				sawBusy = true
				continue
			}
			if errors.Is(callErr, ErrWorkerUnavailable) {
				continue
			}
			return nil, callErr
		}
		if !sawBusy || time.Now().After(deadline) {
			return nil, lastErr
		}
		timer := time.NewTimer(20 * time.Millisecond)
		select {
		case <-ctx.Done():
			timer.Stop()
			return nil, ctx.Err()
		case <-timer.C:
		}
	}
}

func (p *RemotePoolAdapter) verifyWorkerExecutionPolicy(workerURL string) error {
	if !p.disallowUnrestricted {
		return nil
	}
	if p.expectedEnv.ExecutionPolicy == PolicyUnrestricted {
		return fmt.Errorf("%w: unrestricted execution policy is disallowed", ErrEnvironmentNotFound)
	}
	if p.expectedEnv.EngineMode == "" || p.expectedEnv.EngineMode == "no-kernel" {
		probe := p.probeFn
		if probe == nil {
			probe = ProbeWorkerInfo
		}
		info, ok := probe(workerURL)
		if !ok {
			return fmt.Errorf("%w: %s", ErrWorkerUnavailable, workerURL)
		}
		if info.Environment.ExecutionPolicy == PolicyUnrestricted {
			return fmt.Errorf("%w: worker %s requires unrestricted execution policy", ErrEnvironmentNotFound, workerURL)
		}
	}
	return nil
}

func wrapSentinelOnce(sentinel error, detail string) error {
	detail = strings.TrimSpace(detail)
	if detail == "" || detail == sentinel.Error() {
		return sentinel
	}
	base := sentinel.Error()
	if strings.HasPrefix(detail, base) {
		suffix := detail[len(base):]
		if strings.HasPrefix(suffix, ":") {
			rest := strings.TrimSpace(suffix[1:])
			if rest == "" {
				return sentinel
			}
			return fmt.Errorf("%w: %s", sentinel, rest)
		}
		if strings.HasPrefix(suffix, " ") {
			return fmt.Errorf("%w %s", sentinel, strings.TrimSpace(suffix))
		}
	}
	return fmt.Errorf("%w: %s", sentinel, detail)
}

func (p *RemotePoolAdapter) callSingleElaborate(ctx context.Context, workerURL, actorHeader string, bodyBytes []byte) (*ProofForest, error) {
	if policyErr := p.verifyWorkerExecutionPolicy(workerURL); policyErr != nil {
		return nil, policyErr
	}
	// Detach request cancellation once dispatched so client HTTP disconnects do not tear down an in-flight
	// worker slot mid-IPC (preserving warm subprocess caches inside the worker, bounded by `client.Timeout`).
	reqCtx := context.WithoutCancel(ctx)
	client := &http.Client{
		Transport: defaultWorkerHTTPClient.Transport,
		Timeout:   p.httpTimeout(),
	}

	var resp *http.Response
	for _, endpoint := range []string{"/v1/elaborate", "/elaborate"} {
		httpReq, err := http.NewRequestWithContext(reqCtx, http.MethodPost, workerURL+endpoint, bytes.NewReader(bodyBytes))
		if err != nil {
			return nil, err
		}
		httpReq.Header.Set("Content-Type", "application/json")
		if actorHeader != "" {
			httpReq.Header.Set(HeaderProofForestActor, actorHeader)
		}
		r, doErr := client.Do(httpReq)
		if doErr != nil {
			return nil, fmt.Errorf("%w: %w", ErrWorkerUnavailable, doErr)
		}
		if r.StatusCode == http.StatusNotFound && endpoint == "/v1/elaborate" {
			_ = r.Body.Close()
			continue
		}
		resp = r
		break
	}
	if resp == nil {
		return nil, ErrWorkerUnavailable
	}
	defer resp.Body.Close()

	if resp.StatusCode != http.StatusServiceUnavailable {
		p.calls.Add(1)
	}

	var env WorkerElaborateResponse
	decodeErr := json.NewDecoder(resp.Body).Decode(&env)

	if resp.StatusCode == http.StatusServiceUnavailable && (env.Busy || env.ErrorCode == "busy") || env.Busy {
		return nil, wrapSentinelOnce(ErrWorkerBusy, env.Error)
	}
	if env.ErrorCode == "toolchain_missing" {
		return nil, wrapSentinelOnce(ErrToolchainNotFound, env.Error)
	}
	if env.ErrorCode == "worker_unavailable" {
		return nil, wrapSentinelOnce(ErrWorkerUnavailable, env.Error)
	}
	if resp.StatusCode == http.StatusGatewayTimeout || env.TimedOut || env.ErrorCode == "timeout" {
		return nil, wrapSentinelOnce(ErrWorkerTimeout, env.Error)
	}
	if env.MemoryLimit || env.ErrorCode == "memory_limit" {
		return nil, wrapSentinelOnce(ErrWorkerMemoryLimit, env.Error)
	}
	if resp.StatusCode >= http.StatusInternalServerError && env.ErrorCode == "" {
		return nil, wrapSentinelOnce(ErrWorkerUnavailable, env.Error)
	}
	if env.Error != "" {
		return nil, errors.New(env.Error)
	}
	if resp.StatusCode >= http.StatusBadRequest {
		return nil, fmt.Errorf("%w: remote worker returned HTTP %d", ErrWorkerUnavailable, resp.StatusCode)
	}
	if decodeErr != nil {
		return nil, decodeErr
	}
	if env.Forest == nil {
		return nil, fmt.Errorf("%w: empty forest from remote worker", ErrWorkerUnavailable)
	}
	if p.disallowUnrestricted && env.Forest.EngineMode == "lean4-kernel" {
		return nil, fmt.Errorf("%w: remote worker reported unrestricted engineMode %q", ErrEnvironmentNotFound, env.Forest.EngineMode)
	}
	if p.expectedEnv.EngineMode != "" && p.expectedEnv.EngineMode != "no-kernel" {
		if env.Forest.EngineMode == "" {
			env.Forest.EngineMode = p.expectedEnv.EngineMode
		} else if env.Forest.EngineMode != p.expectedEnv.EngineMode {
			return nil, fmt.Errorf("remote worker engineMode %q does not match expected %q", env.Forest.EngineMode, p.expectedEnv.EngineMode)
		}
	}
	return env.Forest, nil
}

func (p *RemotePoolAdapter) Mutate(ctx context.Context, meta DispatchContext, in MutateInput) (*MutateResponse, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if len(p.urls) == 0 {
		return nil, ErrWorkerUnavailable
	}
	if in.AffinityKey == "" {
		if meta.WorkspaceID != "" {
			in.AffinityKey = meta.WorkspaceID
		} else {
			in.AffinityKey = in.Request.WorkspaceID
		}
	}
	bodyBytes, err := json.Marshal(in)
	if err != nil {
		return nil, err
	}

	actorHeader, startIdx := p.resolveDispatchRouting(in.AffinityKey, meta.ActorKey)
	deadline := time.Now().Add(p.httpTimeout())

	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		var lastErr error
		sawBusy := false
		for k := 0; k < len(p.urls); k++ {
			targetURL := p.urls[(startIdx+k)%len(p.urls)]
			res, callErr := p.callSingleMutate(ctx, targetURL, actorHeader, bodyBytes)
			if callErr == nil {
				return res, nil
			}
			lastErr = callErr
			if errors.Is(callErr, ErrWorkerBusy) {
				sawBusy = true
				continue
			}
			if errors.Is(callErr, ErrWorkerUnavailable) {
				continue
			}
			return nil, callErr
		}
		if !sawBusy || time.Now().After(deadline) {
			return nil, lastErr
		}
		timer := time.NewTimer(20 * time.Millisecond)
		select {
		case <-ctx.Done():
			timer.Stop()
			return nil, ctx.Err()
		case <-timer.C:
		}
	}
}

func (p *RemotePoolAdapter) callSingleMutate(ctx context.Context, workerURL, actorHeader string, bodyBytes []byte) (*MutateResponse, error) {
	if policyErr := p.verifyWorkerExecutionPolicy(workerURL); policyErr != nil {
		return nil, policyErr
	}
	// Detach request cancellation once dispatched so client HTTP disconnects do not tear down an in-flight
	// worker slot mid-IPC (bounded by `client.Timeout`).
	reqCtx := context.WithoutCancel(ctx)
	httpReq, err := http.NewRequestWithContext(reqCtx, http.MethodPost, workerURL+"/v1/mutate", bytes.NewReader(bodyBytes))
	if err != nil {
		return nil, err
	}
	httpReq.Header.Set("Content-Type", "application/json")
	if actorHeader != "" {
		httpReq.Header.Set(HeaderProofForestActor, actorHeader)
	}

	client := &http.Client{
		Transport: defaultWorkerHTTPClient.Transport,
		Timeout:   p.httpTimeout(),
	}
	resp, err := client.Do(httpReq)
	if err != nil {
		return nil, fmt.Errorf("%w: %w", ErrWorkerUnavailable, err)
	}
	defer resp.Body.Close()

	if resp.StatusCode != http.StatusServiceUnavailable {
		p.calls.Add(1)
	}

	var env WorkerMutateResponse
	decodeErr := json.NewDecoder(resp.Body).Decode(&env)

	switch {
	case resp.StatusCode == http.StatusConflict || env.ErrorCode == "stale_source":
		return nil, ErrStaleSourceHash
	case resp.StatusCode == http.StatusNotImplemented || env.ErrorCode == "unsupported":
		return nil, wrapSentinelOnce(ErrMutateUnsupported, env.Error)
	case (resp.StatusCode == http.StatusServiceUnavailable && (env.Busy || env.ErrorCode == "busy")) || env.Busy:
		return nil, wrapSentinelOnce(ErrWorkerBusy, env.Error)
	case resp.StatusCode == http.StatusGatewayTimeout || env.TimedOut || env.ErrorCode == "timeout":
		return nil, wrapSentinelOnce(ErrWorkerTimeout, env.Error)
	case env.MemoryLimit || env.ErrorCode == "memory_limit":
		return nil, wrapSentinelOnce(ErrWorkerMemoryLimit, env.Error)
	case env.ErrorCode == "toolchain_missing":
		return nil, wrapSentinelOnce(ErrToolchainNotFound, env.Error)
	case resp.StatusCode == http.StatusServiceUnavailable || env.ErrorCode == "worker_unavailable":
		return nil, wrapSentinelOnce(ErrWorkerUnavailable, env.Error)
	}
	if env.Error != "" {
		return nil, errors.New(env.Error)
	}
	if resp.StatusCode >= http.StatusBadRequest {
		return nil, fmt.Errorf("%w: remote worker returned HTTP %d", ErrWorkerUnavailable, resp.StatusCode)
	}
	if decodeErr != nil {
		return nil, decodeErr
	}
	if env.Result == nil || env.Result.Forest == nil {
		return nil, fmt.Errorf("%w: empty mutation result from remote worker", ErrWorkerUnavailable)
	}
	if p.disallowUnrestricted && env.Result.Forest.EngineMode == "lean4-kernel" {
		return nil, fmt.Errorf("%w: remote worker reported unrestricted engineMode %q", ErrEnvironmentNotFound, env.Result.Forest.EngineMode)
	}
	return env.Result, nil
}

// ─── Prover-Agnostic Bounded ProofForest LRU Cache ───

const (
	DefaultForestCacheMaxEntries = 256
	DefaultForestCacheMaxBytes   = 32 << 20 // 32 MiB serialized ProofForest budget
)

type forestCacheEntry struct {
	key  string
	json []byte
}

type ForestCache struct {
	mu         sync.Mutex
	maxEntries int
	maxBytes   int
	curBytes   int
	ll         *list.List
	byKey      map[string]*list.Element
}

func NewForestCache(maxEntries, maxBytes int) *ForestCache {
	if maxEntries <= 0 {
		maxEntries = DefaultForestCacheMaxEntries
	}
	if maxBytes <= 0 {
		maxBytes = DefaultForestCacheMaxBytes
	}
	return &ForestCache{
		maxEntries: maxEntries,
		maxBytes:   maxBytes,
		ll:         list.New(),
		byKey:      make(map[string]*list.Element, maxEntries),
	}
}

func (c *ForestCache) Get(key string) *ProofForest {
	if c == nil || key == "" {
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

func (c *ForestCache) Put(key string, forest *ProofForest) {
	if c == nil || forest == nil || key == "" {
		return
	}
	raw, err := json.Marshal(forest)
	if err != nil {
		return
	}
	c.PutJSON(key, raw)
}

// PutJSON stores pre-marshaled ProofForest JSON bytes directly under `key` without re-serializing.
func (c *ForestCache) PutJSON(key string, rawJSON []byte) {
	if c == nil || len(rawJSON) == 0 || key == "" {
		return
	}
	raw := make([]byte, len(rawJSON))
	copy(raw, rawJSON)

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

func writeLenPrefixedHashField(h interface{ Write([]byte) (int, error) }, s string) {
	var lenBuf [32]byte
	prefix := strconv.AppendInt(lenBuf[:0], int64(len(s)), 10)
	prefix = append(prefix, ':')
	_, _ = h.Write(prefix)
	_, _ = h.Write([]byte(s))
	_, _ = h.Write([]byte{0})
}

// BuildWorkspaceForestCacheKey computes an injective, collision-resistant SHA-256 cache key across
// `(envTag, normalizedFilename, cleanSource)` and all clean sibling workspace files so crafted
// NUL/delimiter sequences or cross-file edits can never collide across distinct workspace states.
func BuildWorkspaceForestCacheKey(envTag, filename, cleanSource string, files map[string]string) string {
	normTarget := filename
	if norm, err := NormalizeSourceWorkspacePath(filename); err == nil {
		normTarget = norm
	}
	h := sha256.New()
	writeLenPrefixedHashField(h, "pf-key-v2")
	writeLenPrefixedHashField(h, envTag)
	writeLenPrefixedHashField(h, normTarget)
	srcSum := sha256.Sum256([]byte(cleanSource))
	_, _ = h.Write(srcSum[:])

	if len(files) > 0 {
		type siblingDigest struct {
			path string
			sum  [32]byte
		}
		var siblings []siblingDigest
		for k, raw := range files {
			normKey := k
			if nk, err := NormalizeSourceWorkspacePath(k); err == nil {
				normKey = nk
			}
			if normKey == normTarget {
				continue
			}
			cleanDep := StripEmbeddedLayout(normKey, raw)
			siblings = append(siblings, siblingDigest{
				path: normKey,
				sum:  sha256.Sum256([]byte(cleanDep)),
			})
		}
		sort.Slice(siblings, func(i, j int) bool {
			return siblings[i].path < siblings[j].path
		})
		var cntBuf [32]byte
		cntBytes := strconv.AppendInt(cntBuf[:0], int64(len(siblings)), 10)
		cntBytes = append(cntBytes, ':')
		_, _ = h.Write(cntBytes)
		for _, sib := range siblings {
			writeLenPrefixedHashField(h, sib.path)
			_, _ = h.Write(sib.sum[:])
		}
	} else {
		_, _ = h.Write([]byte("0:"))
	}
	return hex.EncodeToString(h.Sum(nil))
}
