// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

const (
	forestCacheSchemaVersion = "pf-forest-v4"
	maxCachedForestFileBytes = 8 << 20  // 8 MiB per single file ProofForest JSON
	maxCachedForestWsBytes   = 32 << 20 // 32 MiB total cached forests per workspace

	DefaultForestCacheFlushInterval = 15 * time.Second
	maxPendingForestCacheBytes      = 32 << 20 // 32 MiB bounded in-memory write-behind buffer
	maxPendingForestCacheEntries    = 128
)

// ForestCacheEntry carries a kernel-verified ProofForest JSON payload bound to both the workspace's
// persisted source file map (`FilesSignature`) and the exact prover environment (`EnvSignature`).
type ForestCacheEntry struct {
	Path            string          `json:"path"`
	FilesSignature  string          `json:"filesSignature"`
	EnvSignature    string          `json:"envSignature,omitempty"`
	ExecutionPolicy string          `json:"executionPolicy,omitempty"`
	Forest          json.RawMessage `json:"forest"`
}

// ForestCacheStore is an optional extension interface that a `Store` may implement to persist
// L2 `ProofForest` snapshots across server restarts and multi-replica deployments.
type ForestCacheStore interface {
	ReadCachedWorkspaceForest(ctx context.Context, wsID, relPath, wantFilesSig, wantEnvSig string) (json.RawMessage, bool, error)
	WriteCachedWorkspaceForest(ctx context.Context, wsID string, entry ForestCacheEntry) error
}

var _ ForestCacheStore = (*WorkspaceStore)(nil)

type diskForestCacheEnvelope struct {
	Schema          string          `json:"schema"`
	Path            string          `json:"path"`
	FilesSignature  string          `json:"filesSignature"`
	EnvSignature    string          `json:"envSignature,omitempty"`
	ExecutionPolicy string          `json:"executionPolicy,omitempty"`
	Forest          json.RawMessage `json:"forest"`
}

// ComputeWorkspaceForestSignature computes a deterministic SHA-256 signature binding the cache schema version,
// persisted workspace `environmentId`, normalized relative file path, and clean source content of both the target
// file and all sibling files in the workspace.
func ComputeWorkspaceForestSignature(requestedEnvID, relPath, cleanSource string, cleanFiles map[string]string) string {
	envTag := forestCacheSchemaVersion + ":" + strings.TrimSpace(requestedEnvID)
	return prover.BuildWorkspaceForestCacheKey(envTag, relPath, cleanSource, cleanFiles)
}

// ComputeWorkspaceForestEnvSignature cryptographically binds a workspace file signature to the concrete
// resolved prover environment (`ID`, `EngineMode`, `EngineVersion`, and `ExecutionPolicy`) so toolchain
// upgrades, `PROOF_FOREST_DEFAULT_ENV` changes, or policy switches automatically invalidate stale L2 entries.
func ComputeWorkspaceForestEnvSignature(filesSig string, env prover.EnvironmentInfo) string {
	h := sha256.New()
	writeField := func(s string) {
		var buf [32]byte
		b := strconv.AppendInt(buf[:0], int64(len(s)), 10)
		b = append(b, ':')
		_, _ = h.Write(b)
		_, _ = h.Write([]byte(s))
		_, _ = h.Write([]byte{0})
	}
	writeField(forestCacheSchemaVersion)
	writeField(filesSig)
	writeField(strings.TrimSpace(env.ID))
	writeField(strings.TrimSpace(env.EngineMode))
	writeField(strings.TrimSpace(env.EngineVersion))
	writeField(strings.TrimSpace(env.ExecutionPolicy))
	return hex.EncodeToString(h.Sum(nil))
}

func isCacheableForestPayload(forest *prover.ProofForest) bool {
	if forest == nil {
		return false
	}
	mode := strings.TrimSpace(forest.EngineMode)
	return mode != "" && mode != "no-kernel" && mode != "stub"
}

func marshalValidatedCacheForest(forest *prover.ProofForest) (json.RawMessage, bool) {
	if !isCacheableForestPayload(forest) {
		return nil, false
	}
	raw, err := json.Marshal(forest)
	if err != nil || len(raw) == 0 || len(raw) > maxCachedForestFileBytes {
		return nil, false
	}
	return json.RawMessage(raw), true
}

func forestCacheEntryFilename(normRelPath string) string {
	sum := sha256.Sum256([]byte(normRelPath))
	return hex.EncodeToString(sum[:]) + ".json"
}

func (s *WorkspaceStore) workspaceForestCacheDir(wsID string) (string, error) {
	if s == nil || s.rootDir == "" {
		return "", errors.New("workspace root directory not configured")
	}
	if err := ValidateWorkspaceID(wsID); err != nil {
		return "", err
	}
	base := filepath.Join(s.rootDir, ".forest-cache")
	target := filepath.Join(base, wsID)
	rel, err := filepath.Rel(base, target)
	if err != nil || strings.HasPrefix(rel, "..") || filepath.IsAbs(rel) {
		return "", errors.New("invalid forest cache directory")
	}
	return target, nil
}

func (s *WorkspaceStore) removeWorkspaceForestCacheDir(wsID string) error {
	dir, err := s.workspaceForestCacheDir(wsID)
	if err != nil {
		return err
	}
	return os.RemoveAll(dir)
}

// ReadCachedWorkspaceForest returns the pre-elaborated ProofForest JSON for `relPath` if and only if
// an uncorrupted cache entry exists on disk and matches `wantFilesSig` (and `wantEnvSig` when non-empty).
// When `wantFilesSig` is already supplied by the caller from an in-memory snapshot, zero directory walks occur.
func (s *WorkspaceStore) ReadCachedWorkspaceForest(ctx context.Context, wsID, relPath, wantFilesSig, wantEnvSig string) (json.RawMessage, bool, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, false, err
	}
	if s == nil || s.rootDir == "" {
		return nil, false, nil
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		return nil, false, nil
	}
	normPath, err := prover.NormalizeSourceWorkspacePath(relPath)
	if err != nil {
		return nil, false, nil
	}
	cacheDir, err := s.workspaceForestCacheDir(wsID)
	if err != nil {
		return nil, false, nil
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, false)
	if err != nil {
		return nil, false, nil
	}
	defer unlock()

	if wantFilesSig == "" {
		meta := readProjectMetaFile(wsDir, wsID)
		cleanFiles, rErr := s.readWorkspaceSourcesOnly(wsDir)
		if rErr != nil {
			return nil, false, nil
		}
		cleanSrc, exists := cleanFiles[normPath]
		if !exists {
			return nil, false, nil
		}
		wantFilesSig = ComputeWorkspaceForestSignature(meta.EnvironmentID, normPath, cleanSrc, cleanFiles)
	}

	baseDir := filepath.Dir(cacheDir)
	if bInfo, lErr := os.Lstat(baseDir); lErr != nil || !bInfo.IsDir() || bInfo.Mode()&os.ModeSymlink != 0 {
		return nil, false, nil
	}
	if cInfo, lErr := os.Lstat(cacheDir); lErr != nil || !cInfo.IsDir() || cInfo.Mode()&os.ModeSymlink != 0 {
		return nil, false, nil
	}

	entryPath := filepath.Join(cacheDir, forestCacheEntryFilename(normPath))
	info, err := os.Lstat(entryPath)
	if err != nil || info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
		return nil, false, nil
	}
	if info.Size() <= 0 || info.Size() > maxCachedForestFileBytes+4096 {
		return nil, false, nil
	}
	rawBytes, err := os.ReadFile(entryPath)
	if err != nil {
		return nil, false, nil
	}
	var env diskForestCacheEnvelope
	if err := json.Unmarshal(rawBytes, &env); err != nil {
		return nil, false, nil
	}
	if env.Schema != forestCacheSchemaVersion || env.Path != normPath || env.FilesSignature != wantFilesSig {
		return nil, false, nil
	}
	if wantEnvSig != "" && env.EnvSignature != wantEnvSig {
		return nil, false, nil
	}
	if len(env.Forest) == 0 || len(env.Forest) > maxCachedForestFileBytes || !json.Valid(env.Forest) {
		return nil, false, nil
	}
	return env.Forest, true, nil
}

// WriteCachedWorkspaceForest atomically persists a kernel-verified ProofForest to `.forest-cache/<wsID>/`
// only when `entry.FilesSignature` still matches the workspace's persisted files and environment on disk.
func (s *WorkspaceStore) WriteCachedWorkspaceForest(ctx context.Context, wsID string, entry ForestCacheEntry) error {
	if err := checkStoreContext(ctx); err != nil {
		return err
	}
	if s == nil || s.rootDir == "" || s.readOnlyDisk {
		return nil
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		return nil
	}
	if entry.FilesSignature == "" || len(entry.Forest) == 0 || len(entry.Forest) > maxCachedForestFileBytes || !json.Valid(entry.Forest) {
		return nil
	}
	var hdr struct {
		EngineMode string `json:"engineMode"`
	}
	if json.Unmarshal(entry.Forest, &hdr) != nil || hdr.EngineMode == "" || hdr.EngineMode == "no-kernel" || hdr.EngineMode == "stub" {
		return nil
	}

	normPath, err := prover.NormalizeSourceWorkspacePath(entry.Path)
	if err != nil {
		return nil
	}
	cacheDir, err := s.workspaceForestCacheDir(wsID)
	if err != nil {
		return nil
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	cleanFiles, err := s.readWorkspaceSourcesOnly(wsDir)
	if err != nil {
		return nil
	}
	cleanSrc, exists := cleanFiles[normPath]
	if !exists {
		return nil
	}
	curFilesSig := ComputeWorkspaceForestSignature(meta.EnvironmentID, normPath, cleanSrc, cleanFiles)
	if curFilesSig != entry.FilesSignature {
		// Stale write-behind entry: workspace files or environment changed since elaboration.
		return nil
	}

	baseDir := filepath.Dir(cacheDir)
	if info, lErr := os.Lstat(baseDir); lErr == nil && info.Mode()&os.ModeSymlink != 0 {
		return errors.New("forest cache base directory cannot be a symlink")
	}
	if err := os.MkdirAll(cacheDir, 0o755); err != nil {
		return err
	}
	if info, lErr := os.Lstat(cacheDir); lErr != nil || !info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
		return errors.New("forest cache workspace directory is invalid")
	}

	validNames := make(map[string]bool, len(cleanFiles))
	for p := range cleanFiles {
		validNames[forestCacheEntryFilename(p)] = true
	}
	targetName := forestCacheEntryFilename(normPath)
	var otherBytes int64
	if entries, rErr := os.ReadDir(cacheDir); rErr == nil {
		for _, ent := range entries {
			name := ent.Name()
			full := filepath.Join(cacheDir, name)
			if !validNames[name] {
				_ = os.RemoveAll(full)
				continue
			}
			if name == targetName {
				continue
			}
			if info, iErr := ent.Info(); iErr == nil {
				otherBytes += info.Size()
			}
		}
	}

	envBytes, err := json.Marshal(diskForestCacheEnvelope{
		Schema:          forestCacheSchemaVersion,
		Path:            normPath,
		FilesSignature:  curFilesSig,
		EnvSignature:    entry.EnvSignature,
		ExecutionPolicy: entry.ExecutionPolicy,
		Forest:          entry.Forest,
	})
	if err != nil {
		return nil
	}
	if otherBytes+int64(len(envBytes)) > maxCachedForestWsBytes {
		return nil
	}

	return atomicWriteFile(filepath.Join(cacheDir, targetName), envBytes)
}

// ─── Bounded Coalescing Write-Behind L2 Cache Coordinator ────────────────────

type stagedForestEntry struct {
	wsID     string
	epoch    uint64
	stagedAt uint64
	entry    ForestCacheEntry
}

type forestWriteBehind struct {
	store    ForestCacheStore
	interval time.Duration

	mu           sync.Mutex
	closed       bool
	seq          uint64
	wsEpoch      map[string]uint64
	pending      map[string]map[string]stagedForestEntry
	pendingBytes int64
	pendingCount int

	workerRunning bool
	wakeCh        chan struct{}
	doneCh        chan struct{}
}

func newForestWriteBehind(store Store, interval time.Duration) *forestWriteBehind {
	cs, ok := store.(ForestCacheStore)
	if !ok || cs == nil {
		return nil
	}
	if interval <= 0 {
		interval = DefaultForestCacheFlushInterval
	}
	return &forestWriteBehind{
		store:    cs,
		interval: interval,
		wsEpoch:  make(map[string]uint64),
		pending:  make(map[string]map[string]stagedForestEntry),
		wakeCh:   make(chan struct{}, 1),
	}
}

func (wb *forestWriteBehind) Lookup(wsID, normPath, wantFilesSig, wantEnvSig string) (json.RawMessage, bool) {
	if wb == nil || wsID == "" || normPath == "" || wantFilesSig == "" {
		return nil, false
	}
	wb.mu.Lock()
	defer wb.mu.Unlock()
	byPath := wb.pending[wsID]
	if len(byPath) == 0 {
		return nil, false
	}
	st, ok := byPath[normPath]
	if !ok || st.epoch != wb.wsEpoch[wsID] {
		return nil, false
	}
	if st.entry.FilesSignature != wantFilesSig {
		return nil, false
	}
	if wantEnvSig != "" && st.entry.EnvSignature != wantEnvSig {
		return nil, false
	}
	cp := make(json.RawMessage, len(st.entry.Forest))
	copy(cp, st.entry.Forest)
	return cp, true
}

func (wb *forestWriteBehind) ReadThrough(ctx context.Context, wsID, relPath, wantFilesSig, wantEnvSig string) (json.RawMessage, bool, error) {
	if wb == nil {
		return nil, false, nil
	}
	normPath, err := prover.NormalizeSourceWorkspacePath(relPath)
	if err != nil {
		return nil, false, nil
	}
	if raw, ok := wb.Lookup(wsID, normPath, wantFilesSig, wantEnvSig); ok {
		return raw, true, nil
	}
	return wb.store.ReadCachedWorkspaceForest(ctx, wsID, normPath, wantFilesSig, wantEnvSig)
}

func (wb *forestWriteBehind) Stage(wsID string, entry ForestCacheEntry) {
	if wb == nil || wsID == "" || entry.FilesSignature == "" || len(entry.Forest) == 0 || len(entry.Forest) > maxCachedForestFileBytes {
		return
	}
	normPath, err := prover.NormalizeSourceWorkspacePath(entry.Path)
	if err != nil {
		return
	}
	entry.Path = normPath

	wb.mu.Lock()
	if wb.closed {
		wb.mu.Unlock()
		return
	}
	byPath := wb.pending[wsID]
	if byPath == nil {
		byPath = make(map[string]stagedForestEntry)
		wb.pending[wsID] = byPath
	}
	if prev, exists := byPath[normPath]; exists {
		wb.pendingBytes -= int64(len(prev.entry.Forest))
	} else {
		wb.pendingCount++
	}
	wb.seq++
	byPath[normPath] = stagedForestEntry{
		wsID:     wsID,
		epoch:    wb.wsEpoch[wsID],
		stagedAt: wb.seq,
		entry:    entry,
	}
	wb.pendingBytes += int64(len(entry.Forest))

	// Hard cap defense against memory exhaustion bursts before background flush drains.
	for wb.pendingBytes > 2*maxPendingForestCacheBytes || wb.pendingCount > 2*maxPendingForestCacheEntries {
		wb.evictOldestLocked()
	}

	urgent := wb.pendingBytes >= maxPendingForestCacheBytes || wb.pendingCount >= maxPendingForestCacheEntries
	wb.ensureWorkerLocked()
	wb.mu.Unlock()

	if urgent {
		wb.signalWake()
	}
}

func (wb *forestWriteBehind) evictOldestLocked() {
	var oldestWs, oldestPath string
	var oldestSeq uint64
	found := false
	for wsID, byPath := range wb.pending {
		for p, st := range byPath {
			if !found || st.stagedAt < oldestSeq {
				found = true
				oldestSeq = st.stagedAt
				oldestWs = wsID
				oldestPath = p
			}
		}
	}
	if !found {
		return
	}
	wb.removeEntryLocked(oldestWs, oldestPath)
}

func (wb *forestWriteBehind) removeEntryLocked(wsID, normPath string) {
	byPath := wb.pending[wsID]
	if byPath == nil {
		return
	}
	if prev, exists := byPath[normPath]; exists {
		wb.pendingBytes -= int64(len(prev.entry.Forest))
		if wb.pendingBytes < 0 {
			wb.pendingBytes = 0
		}
		wb.pendingCount--
		if wb.pendingCount < 0 {
			wb.pendingCount = 0
		}
		delete(byPath, normPath)
		if len(byPath) == 0 {
			delete(wb.pending, wsID)
		}
	}
}

// InvalidateWorkspace bumps the workspace generation epoch and discards any un-flushed stale entries
// whenever workspace files, branches, or environment settings are mutated.
func (wb *forestWriteBehind) InvalidateWorkspace(wsID string) {
	if wb == nil || wsID == "" {
		return
	}
	wb.mu.Lock()
	wb.wsEpoch[wsID]++
	if byPath, exists := wb.pending[wsID]; exists {
		for p := range byPath {
			wb.removeEntryLocked(wsID, p)
		}
	}
	wb.mu.Unlock()
}

func (wb *forestWriteBehind) signalWake() {
	select {
	case wb.wakeCh <- struct{}{}:
	default:
	}
}

func (wb *forestWriteBehind) ensureWorkerLocked() {
	if wb.workerRunning || wb.closed || wb.pendingCount == 0 {
		return
	}
	wb.workerRunning = true
	done := make(chan struct{})
	wb.doneCh = done
	go wb.runLoop(done)
}

func (wb *forestWriteBehind) runLoop(done chan struct{}) {
	defer close(done)
	timer := time.NewTimer(wb.interval)
	defer timer.Stop()

	for {
		select {
		case <-timer.C:
		case <-wb.wakeCh:
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
		}

		_ = wb.FlushAll(context.Background())

		wb.mu.Lock()
		if wb.closed || wb.pendingCount == 0 {
			wb.workerRunning = false
			wb.mu.Unlock()
			return
		}
		wb.mu.Unlock()
		timer.Reset(wb.interval)
	}
}

// FlushWorkspace immediately flushes any staged entries for `wsID` to the backing `ForestCacheStore`.
func (wb *forestWriteBehind) FlushWorkspace(ctx context.Context, wsID string) error {
	if wb == nil || wsID == "" {
		return nil
	}
	wb.mu.Lock()
	byPath := wb.pending[wsID]
	if len(byPath) == 0 {
		wb.mu.Unlock()
		return nil
	}
	batch := make([]stagedForestEntry, 0, len(byPath))
	for _, st := range byPath {
		batch = append(batch, st)
	}
	wb.mu.Unlock()

	return wb.writeBatch(ctx, batch)
}

// FlushAll flushes all currently staged L2 cache entries to the backing `ForestCacheStore`.
func (wb *forestWriteBehind) FlushAll(ctx context.Context) error {
	if wb == nil {
		return nil
	}
	wb.mu.Lock()
	if wb.pendingCount == 0 {
		wb.mu.Unlock()
		return nil
	}
	batch := make([]stagedForestEntry, 0, wb.pendingCount)
	for _, byPath := range wb.pending {
		for _, st := range byPath {
			batch = append(batch, st)
		}
	}
	wb.mu.Unlock()

	return wb.writeBatch(ctx, batch)
}

func (wb *forestWriteBehind) writeBatch(ctx context.Context, batch []stagedForestEntry) error {
	var firstErr error
	for _, item := range batch {
		if ctx != nil && ctx.Err() != nil {
			return ctx.Err()
		}
		wb.mu.Lock()
		stillValid := wb.wsEpoch[item.wsID] == item.epoch
		wb.mu.Unlock()
		if !stillValid {
			continue
		}

		err := wb.store.WriteCachedWorkspaceForest(ctx, item.wsID, item.entry)
		if err != nil && firstErr == nil {
			firstErr = err
		}

		wb.mu.Lock()
		if byPath := wb.pending[item.wsID]; byPath != nil {
			if cur, ok := byPath[item.entry.Path]; ok && cur.stagedAt == item.stagedAt {
				// Remove if write succeeded or if the entry is no longer valid; retain on transient I/O error unless shutting down.
				if err == nil || wb.closed {
					wb.removeEntryLocked(item.wsID, item.entry.Path)
				}
			}
		}
		wb.mu.Unlock()
	}
	return firstErr
}

// Shutdown stops background periodic flushing and synchronously flushes all remaining staged entries
// within `ctx` so node termination never drops buffered `.forest-cache` state.
func (wb *forestWriteBehind) Shutdown(ctx context.Context) error {
	if wb == nil {
		return nil
	}
	wb.mu.Lock()
	wb.closed = true
	running := wb.workerRunning
	done := wb.doneCh
	wb.mu.Unlock()

	if running && done != nil {
		wb.signalWake()
		select {
		case <-done:
		case <-ctxDoneOrNever(ctx):
		}
	}
	return wb.FlushAll(ctx)
}

func ctxDoneOrNever(ctx context.Context) <-chan struct{} {
	if ctx == nil {
		return nil
	}
	return ctx.Done()
}
