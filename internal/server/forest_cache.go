package server

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

const (
	forestCacheSchemaVersion = "pf-forest-v3"
	maxCachedForestFileBytes = 8 << 20  // 8 MiB per single file ProofForest JSON
	maxCachedForestWsBytes   = 32 << 20 // 32 MiB total cached forests per workspace
)

type diskForestCacheEnvelope struct {
	Schema    string          `json:"schema"`
	Path      string          `json:"path"`
	Signature string          `json:"signature"`
	Forest    json.RawMessage `json:"forest"`
}

// ComputeWorkspaceForestSignature computes a deterministic SHA-256 signature binding the cache schema version,
// persisted workspace `environmentId`, normalized relative file path, and clean source content of both the target
// file and all sibling files in the workspace.
func ComputeWorkspaceForestSignature(requestedEnvID, relPath, cleanSource string, cleanFiles map[string]string) string {
	envTag := forestCacheSchemaVersion + ":" + strings.TrimSpace(requestedEnvID)
	return prover.BuildWorkspaceForestCacheKey(envTag, relPath, cleanSource, cleanFiles)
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
// an uncorrupted cache entry exists on disk and its signature matches the workspace's current saved files.
func (s *WorkspaceStore) ReadCachedWorkspaceForest(ctx context.Context, wsID, relPath string) (json.RawMessage, bool, error) {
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

	meta := readProjectMetaFile(wsDir, wsID)
	cleanFiles, err := s.readWorkspaceSourcesOnly(wsDir)
	if err != nil {
		return nil, false, nil
	}
	cleanSrc, exists := cleanFiles[normPath]
	if !exists {
		return nil, false, nil
	}
	wantSig := ComputeWorkspaceForestSignature(meta.EnvironmentID, normPath, cleanSrc, cleanFiles)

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
	if env.Schema != forestCacheSchemaVersion || env.Path != normPath || env.Signature != wantSig {
		return nil, false, nil
	}
	if len(env.Forest) == 0 || len(env.Forest) > maxCachedForestFileBytes || !json.Valid(env.Forest) {
		return nil, false, nil
	}
	return env.Forest, true, nil
}

// WriteCachedWorkspaceForest atomically persists a kernel-verified ProofForest to `.forest-cache/<wsID>/`
// only when the elaborated inputs still match the workspace's persisted files and environment on disk.
func (s *WorkspaceStore) WriteCachedWorkspaceForest(ctx context.Context, wsID, requestedEnvID, relPath, inputSignature string, forest *prover.ProofForest) error {
	if err := checkStoreContext(ctx); err != nil {
		return err
	}
	if s == nil || s.rootDir == "" || s.readOnlyDisk || forest == nil {
		return nil
	}
	if _, isSys := s.systemSnaps[wsID]; isSys {
		return nil
	}
	// Never overwrite a valid cached forest with transient worker-outage or stub diagnostics.
	mode := strings.TrimSpace(forest.EngineMode)
	if mode == "" || mode == "no-kernel" || mode == "stub" {
		return nil
	}
	normPath, err := prover.NormalizeSourceWorkspacePath(relPath)
	if err != nil {
		return nil
	}
	cacheDir, err := s.workspaceForestCacheDir(wsID)
	if err != nil {
		return nil
	}
	rawForest, err := json.Marshal(forest)
	if err != nil || len(rawForest) == 0 || len(rawForest) > maxCachedForestFileBytes {
		return nil
	}

	wsDir, unlock, err := s.acquireExistingWorkspaceLock(wsID, true)
	if err != nil {
		return nil
	}
	defer unlock()

	meta := readProjectMetaFile(wsDir, wsID)
	if strings.TrimSpace(requestedEnvID) != strings.TrimSpace(meta.EnvironmentID) {
		return nil
	}
	cleanFiles, err := s.readWorkspaceSourcesOnly(wsDir)
	if err != nil {
		return nil
	}
	cleanSrc, exists := cleanFiles[normPath]
	if !exists {
		return nil
	}
	curSig := ComputeWorkspaceForestSignature(meta.EnvironmentID, normPath, cleanSrc, cleanFiles)
	if inputSignature != "" && curSig != inputSignature {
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
		Schema:    forestCacheSchemaVersion,
		Path:      normPath,
		Signature: curSig,
		Forest:    rawForest,
	})
	if err != nil {
		return nil
	}
	if otherBytes+int64(len(envBytes)) > maxCachedForestWsBytes {
		return nil
	}

	return atomicWriteFile(filepath.Join(cacheDir, targetName), envBytes)
}
