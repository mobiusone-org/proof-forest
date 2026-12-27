// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

const (
	DefaultMaxGitWorkspaceBytes   int64 = 128 << 20 // 128 MiB working tree + .git pack limit
	DefaultMaxGitProofSourceBytes int64 = 32 << 20  // 32 MiB proof source + sidecar limit (matches WorkspaceStore save cap)
	DefaultMaxGitProofFiles       int   = 250
	sidecarExcludeMarker                = "# proof-forest:ignore-sidecars"
	sidecarExcludePattern               = "*.proof-forest.json"
)

var (
	detectGitOnce      sync.Once
	cachedGitBin       string
	sharedHomeOnce     sync.Once
	cachedEmptyHomeDir string
)

func sharedIsolatedHomeDir() string {
	sharedHomeOnce.Do(func() {
		if d, err := os.MkdirTemp("", "pf-git-empty-home-*"); err == nil {
			_ = os.Chmod(d, 0o700)
			cachedEmptyHomeDir = d
		}
	})
	if cachedEmptyHomeDir != "" {
		return cachedEmptyHomeDir
	}
	return os.TempDir()
}

// NormalizeSyncMode validates and normalizes a Git synchronization mode.
func NormalizeSyncMode(raw SyncMode) (SyncMode, error) {
	trimmed := SyncMode(strings.ToLower(strings.TrimSpace(string(raw))))
	switch trimmed {
	case "":
		return SyncFF, nil
	case SyncFetch, SyncPullFF, SyncPullRebase, SyncPush, SyncFF, SyncRebase:
		return trimmed, nil
	default:
		return "", fmt.Errorf("unsupported Git sync mode %q", raw)
	}
}

// DetectGit reports whether a usable `git` binary is available on `PATH`.
func DetectGit() bool {
	return gitBinaryPath() != ""
}

func gitBinaryPath() string {
	detectGitOnce.Do(func() {
		if p, err := exec.LookPath("git"); err == nil && p != "" {
			cachedGitBin = p
		}
	})
	return cachedGitBin
}

// Engine executes hardened `git` CLI operations on workspace directories.
type Engine struct {
	Guard                *NetGuard
	AllowAmbientAuth     bool
	MaxWorkspaceBytes    int64 // 0 = default (128 MiB), >0 = custom cap, <0 = unlimited
	MaxProofSourceBytes  int64 // 0 = default (32 MiB), >0 = custom cap, <0 = unlimited
	MaxProofFiles        int   // 0 = default (250), >0 = custom cap, <0 = unlimited
	SupportedProofExts   []string
	DefaultOperationTime time.Duration
}

func NewEngine(guard *NetGuard, allowAmbient bool, supportedExts []string) *Engine {
	if guard == nil {
		guard = DefaultNetGuard("")
	}
	if len(supportedExts) == 0 {
		supportedExts = []string{".lean", ".v", ".thy"}
	}
	return &Engine{
		Guard:                guard,
		AllowAmbientAuth:     allowAmbient,
		MaxWorkspaceBytes:    DefaultMaxGitWorkspaceBytes,
		MaxProofSourceBytes:  DefaultMaxGitProofSourceBytes,
		MaxProofFiles:        DefaultMaxGitProofFiles,
		SupportedProofExts:   supportedExts,
		DefaultOperationTime: 45 * time.Second,
	}
}

func IsGitWorktree(wsDir string) bool {
	if strings.TrimSpace(wsDir) == "" {
		return false
	}
	info, err := os.Lstat(filepath.Join(wsDir, ".git"))
	if err != nil {
		return false
	}
	return info.IsDir() && (info.Mode()&os.ModeSymlink == 0)
}

type gitExecResult struct {
	stdout string
	stderr string
}

func (e *Engine) runGit(ctx context.Context, workDir string, cred ResolvedCredential, extraEnv []string, args ...string) (gitExecResult, error) {
	gitBin := gitBinaryPath()
	if gitBin == "" {
		return gitExecResult{}, ErrGitUnavailable
	}

	timeout := 45 * time.Second
	if e != nil && e.DefaultOperationTime > 0 {
		timeout = e.DefaultOperationTime
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	allowFile := e != nil && e.Guard != nil && e.Guard.AllowFileProtocol

	fullArgs := []string{
		"--literal-pathspecs",
		"-c", "core.hooksPath=/dev/null",
		"-c", "core.symlinks=false",
		"-c", "submodule.recurse=false",
		"-c", "http.followRedirects=false",
		"-c", "protocol.allow=never",
		"-c", "protocol.https.allow=always",
		"-c", "protocol.ssh.allow=always",
	}
	if e != nil && e.Guard != nil && e.Guard.AllowInsecureHTTP {
		fullArgs = append(fullArgs, "-c", "protocol.http.allow=always")
	}
	if allowFile {
		fullArgs = append(fullArgs, "-c", "protocol.file.allow=always")
	}

	useAmbient := cred.Kind == AuthAmbient && e != nil && e.AllowAmbientAuth
	if !useAmbient {
		// Disable any OS/global credential helper so non-ambient runs never fall back to host secrets.
		fullArgs = append(fullArgs, "-c", "credential.helper=")
	}
	fullArgs = append(fullArgs, args...)

	var env []string
	pathEnv := os.Getenv("PATH")
	if pathEnv == "" {
		pathEnv = "/usr/local/bin:/usr/bin:/bin"
	}

	if useAmbient {
		env = append(env,
			"PATH="+pathEnv,
			"LANG=C.UTF-8",
			"LC_ALL=C.UTF-8",
			"GIT_TERMINAL_PROMPT=0",
		)
		for _, passthrough := range []string{"HOME", "USER", "LOGNAME", "SSH_AUTH_SOCK", "GIT_SSH", "GIT_SSH_COMMAND", "XDG_CONFIG_HOME", "SYSTEMROOT"} {
			if v := os.Getenv(passthrough); v != "" {
				env = append(env, passthrough+"="+v)
			}
		}
	} else {
		needsSecretScratch := (cred.Kind == AuthPAT && cred.Token != "") ||
			((cred.Kind == AuthSSHKey || cred.Kind == AuthDeployKey) && len(cred.SSHPrivateKey) > 0)

		var scratchDir string
		isolatedHome := sharedIsolatedHomeDir()
		if needsSecretScratch {
			var sErr error
			scratchDir, sErr = os.MkdirTemp("", "pf-git-env-*")
			if sErr != nil {
				return gitExecResult{}, fmt.Errorf("failed to allocate git execution environment: %w", sErr)
			}
			defer func() { _ = os.RemoveAll(scratchDir) }()
			_ = os.Chmod(scratchDir, 0o700)
			isolatedHome = filepath.Join(scratchDir, "home")
			_ = os.MkdirAll(isolatedHome, 0o700)
		}

		env = append(env,
			"PATH="+pathEnv,
			"HOME="+isolatedHome,
			"LANG=C.UTF-8",
			"LC_ALL=C.UTF-8",
			"GIT_TERMINAL_PROMPT=0",
			"GIT_CONFIG_NOSYSTEM=1",
			"GIT_CONFIG_GLOBAL=/dev/null",
			"GIT_ATTR_NOSYSTEM=1",
		)

		switch {
		case cred.Kind == AuthPAT && cred.Token != "":
			askpassPath := filepath.Join(scratchDir, "askpass.sh")
			script := "#!/bin/sh\n" +
				"if [ -n \"$PF_GIT_TARGET_HOST\" ]; then\n" +
				"  case \"$1\" in\n" +
				"    *\"@$PF_GIT_TARGET_HOST'\"*|*\"@$PF_GIT_TARGET_HOST:\"*|*\"://$PF_GIT_TARGET_HOST'\"*|*\"://$PF_GIT_TARGET_HOST:\"*) ;;\n" +
				"    *\"://\"*) exit 1 ;;\n" +
				"  esac\n" +
				"fi\n" +
				"case \"$1\" in\n" +
				"  *Username*) printf '%s\\n' \"$PF_GIT_HTTP_USER\" ;;\n" +
				"  *) printf '%s\\n' \"$PF_GIT_HTTP_PASS\" ;;\n" +
				"esac\n"
			if wErr := os.WriteFile(askpassPath, []byte(script), 0o700); wErr != nil {
				return gitExecResult{}, fmt.Errorf("failed to prepare askpass helper: %w", wErr)
			}
			httpUser := firstNonBlank(cred.HTTPSUsername, "oauth2")
			env = append(env,
				"GIT_ASKPASS="+askpassPath,
				"SSH_ASKPASS="+askpassPath,
				"PF_GIT_HTTP_USER="+httpUser,
				"PF_GIT_HTTP_PASS="+cred.Token,
				"PF_GIT_TARGET_HOST="+strings.ToLower(strings.Trim(cred.Host, "[]")),
			)
		case (cred.Kind == AuthSSHKey || cred.Kind == AuthDeployKey) && len(cred.SSHPrivateKey) > 0:
			keyPath := filepath.Join(scratchDir, "id_key")
			keyBytes := cred.SSHPrivateKey
			if keyBytes[len(keyBytes)-1] != '\n' {
				keyBytes = append(append([]byte{}, keyBytes...), '\n')
			}
			if wErr := os.WriteFile(keyPath, keyBytes, 0o600); wErr != nil {
				return gitExecResult{}, fmt.Errorf("failed to stage ephemeral SSH key: %w", wErr)
			}
			knownHosts := filepath.Join(scratchDir, "known_hosts")
			_ = os.WriteFile(knownHosts, []byte(""), 0o600)
			sshCmd := fmt.Sprintf("ssh -i %q -o IdentitiesOnly=yes -o BatchMode=yes -o StrictHostKeyChecking=accept-new -o UserKnownHostsFile=%q", keyPath, knownHosts)
			env = append(env, "GIT_SSH_COMMAND="+sshCmd)
		default:
			// Explicitly fail fast on SSH remotes when no key/ambient agent is active.
			env = append(env, "GIT_SSH_COMMAND=ssh -o BatchMode=yes -o IdentitiesOnly=yes")
		}
	}

	env = append(env, extraEnv...)

	cmd := exec.CommandContext(runCtx, gitBin, fullArgs...)
	if workDir != "" {
		cmd.Dir = workDir
	}
	cmd.Env = env

	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	runErr := cmd.Run()
	res := gitExecResult{
		stdout: stdout.String(),
		stderr: sanitizeGitOutput(stderr.String(), workDir, cred.Token),
	}
	if runErr != nil {
		if errors.Is(runCtx.Err(), context.DeadlineExceeded) {
			return res, fmt.Errorf("git operation timed out: %w", context.DeadlineExceeded)
		}
		return res, classifyGitError(res.stderr, res.stdout, runErr)
	}
	return res, nil
}

func sanitizeGitOutput(raw, workDir, secretToken string) string {
	out := strings.TrimSpace(raw)
	if secretToken != "" && len(secretToken) >= 4 {
		out = strings.ReplaceAll(out, secretToken, "[REDACTED]")
	}
	if workDir != "" {
		cleanDir := filepath.Clean(workDir)
		out = strings.ReplaceAll(out, cleanDir+string(filepath.Separator), "")
		out = strings.ReplaceAll(out, cleanDir, ".")
	}
	// Strip transient scratch dir paths if ssh/askpass mentions them
	lines := strings.Split(out, "\n")
	cleaned := make([]string, 0, len(lines))
	for _, ln := range lines {
		t := strings.TrimSpace(ln)
		if t == "" || strings.HasPrefix(t, "Warning: Permanently added ") {
			continue
		}
		cleaned = append(cleaned, t)
	}
	return strings.Join(cleaned, "\n")
}

func classifyGitError(stderr, stdout string, fallback error) error {
	combined := strings.ToLower(stderr + "\n" + stdout)
	switch {
	case strings.Contains(combined, "authentication failed"),
		strings.Contains(combined, "could not read username"),
		strings.Contains(combined, "terminal prompts disabled"),
		strings.Contains(combined, "permission denied (publickey"),
		strings.Contains(combined, "access denied"),
		strings.Contains(combined, "http basic: access denied"),
		strings.Contains(combined, "the requested url returned error: 401"),
		strings.Contains(combined, "the requested url returned error: 403"):
		return ErrAuthFailed
	case strings.Contains(combined, "would be overwritten by checkout"),
		strings.Contains(combined, "would be overwritten by merge"),
		strings.Contains(combined, "please commit your changes or stash them"):
		return ErrDirtyWorktree
	case strings.Contains(combined, "not possible to fast-forward"),
		strings.Contains(combined, "non-fast-forward"),
		strings.Contains(combined, "[rejected]") && strings.Contains(combined, "fetch first"):
		return ErrNonFastForward
	case strings.Contains(combined, "conflict ("),
		strings.Contains(combined, "could not apply "):
		return ErrSyncConflict
	}
	msg := strings.TrimSpace(stderr)
	if msg == "" {
		msg = strings.TrimSpace(stdout)
	}
	if msg == "" {
		return fallback
	}
	if len(msg) > 420 {
		msg = msg[:420] + "…"
	}
	return errors.New(msg)
}

// VerifyWorktreeSafety enforces that a cloned or updated Git worktree contains zero symlinks
// outside `.git` and fits within workspace byte and proof-file limits (`< 0` disables a limit).
func (e *Engine) VerifyWorktreeSafety(wsDir string, maxBytes int64, maxProofFiles int) error {
	if maxBytes == 0 {
		if e != nil && e.MaxWorkspaceBytes != 0 {
			maxBytes = e.MaxWorkspaceBytes
		} else {
			maxBytes = DefaultMaxGitWorkspaceBytes
		}
	}
	if maxProofFiles == 0 {
		if e != nil && e.MaxProofFiles != 0 {
			maxProofFiles = e.MaxProofFiles
		} else {
			maxProofFiles = DefaultMaxGitProofFiles
		}
	}

	var totalBytes int64
	var proofSourceBytes int64
	maxProofBytes := DefaultMaxGitProofSourceBytes
	if e != nil && e.MaxProofSourceBytes != 0 {
		maxProofBytes = e.MaxProofSourceBytes
	}
	if maxBytes > 0 && maxProofBytes > 0 && maxBytes < maxProofBytes {
		maxProofBytes = maxBytes
	}
	var perFileCap int64 = 4 << 20
	if maxProofBytes < 0 {
		perFileCap = -1
	} else if maxProofBytes > DefaultMaxGitProofSourceBytes {
		if scaled := maxProofBytes / 4; scaled > perFileCap {
			perFileCap = scaled
		}
	}
	proofCount := 0

	err := filepath.WalkDir(wsDir, func(cur string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if cur == wsDir {
			return nil
		}
		rel, rErr := filepath.Rel(wsDir, cur)
		if rErr != nil {
			return rErr
		}
		inGitInternal := rel == ".git" || strings.HasPrefix(rel, ".git"+string(filepath.Separator))

		if d.Type()&os.ModeSymlink != 0 {
			if !inGitInternal {
				return fmt.Errorf("%w: symlink %q is disallowed", ErrUnsafeWorktree, filepath.ToSlash(rel))
			}
			return nil
		}
		if d.IsDir() {
			return nil
		}
		info, iErr := d.Info()
		if iErr != nil {
			return iErr
		}
		if !info.Mode().IsRegular() {
			if !inGitInternal {
				return fmt.Errorf("%w: non-regular file %q is disallowed", ErrUnsafeWorktree, filepath.ToSlash(rel))
			}
			return nil
		}
		totalBytes += info.Size()
		if maxBytes > 0 && totalBytes > maxBytes {
			return fmt.Errorf("%w: repository exceeds %d MiB limit", ErrUnsafeWorktree, maxBytes>>20)
		}
		if !inGitInternal && e.hasProofExt(d.Name()) {
			if perFileCap > 0 && info.Size() > perFileCap {
				return fmt.Errorf("%w: proof file %q exceeds %d MiB per-file limit", ErrUnsafeWorktree, filepath.ToSlash(rel), perFileCap>>20)
			}
			proofSourceBytes += info.Size()
			if maxProofBytes > 0 && proofSourceBytes > maxProofBytes {
				return fmt.Errorf("%w: proof sources exceed %d MiB workspace limit", ErrUnsafeWorktree, maxProofBytes>>20)
			}
			proofCount++
			if maxProofFiles > 0 && proofCount > maxProofFiles {
				return fmt.Errorf("%w: repository exceeds maximum of %d proof files", ErrUnsafeWorktree, maxProofFiles)
			}
		} else if !inGitInternal && strings.HasSuffix(strings.ToLower(d.Name()), ".proof-forest.json") {
			proofSourceBytes += info.Size()
			if maxProofBytes > 0 && proofSourceBytes > maxProofBytes {
				return fmt.Errorf("%w: proof sources exceed %d MiB workspace limit", ErrUnsafeWorktree, maxProofBytes>>20)
			}
		}
		return nil
	})
	return err
}

func (e *Engine) hasProofExt(name string) bool {
	lower := strings.ToLower(name)
	exts := []string{".lean", ".v", ".thy"}
	if e != nil && len(e.SupportedProofExts) > 0 {
		exts = e.SupportedProofExts
	}
	for _, ext := range exts {
		if strings.HasSuffix(lower, strings.ToLower(ext)) {
			return true
		}
	}
	return false
}

// SetSidecarTracking toggles whether `*.proof-forest.json` layout sidecars are tracked by Git (default true)
// or ignored locally via `.git/info/exclude` without touching the repository's `.gitignore`.
func SetSidecarTracking(wsDir string, tracked bool) error {
	if !IsGitWorktree(wsDir) {
		return ErrNotGitRepo
	}
	infoDir := filepath.Join(wsDir, ".git", "info")
	if err := os.MkdirAll(infoDir, 0o755); err != nil {
		return err
	}
	excludePath := filepath.Join(infoDir, "exclude")
	raw, _ := os.ReadFile(excludePath)
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")

	filtered := make([]string, 0, len(lines)+2)
	skipNextPattern := false
	for _, ln := range lines {
		trimmed := strings.TrimSpace(ln)
		if trimmed == sidecarExcludeMarker {
			skipNextPattern = true
			continue
		}
		if skipNextPattern && trimmed == sidecarExcludePattern {
			skipNextPattern = false
			continue
		}
		skipNextPattern = false
		filtered = append(filtered, ln)
	}
	for len(filtered) > 0 && strings.TrimSpace(filtered[len(filtered)-1]) == "" {
		filtered = filtered[:len(filtered)-1]
	}
	if !tracked {
		filtered = append(filtered, sidecarExcludeMarker, sidecarExcludePattern)
	}
	content := strings.Join(filtered, "\n")
	if content != "" {
		content += "\n"
	}
	return os.WriteFile(excludePath, []byte(content), 0o644)
}

// IsSidecarTracked inspects `.git/info/exclude` and returns true unless sidecars were explicitly excluded.
func IsSidecarTracked(wsDir string) bool {
	excludePath := filepath.Join(wsDir, ".git", "info", "exclude")
	raw, err := os.ReadFile(excludePath)
	if err != nil {
		return true
	}
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	sawMarker := false
	for _, ln := range lines {
		trimmed := strings.TrimSpace(ln)
		if trimmed == sidecarExcludeMarker {
			sawMarker = true
			continue
		}
		if sawMarker && trimmed == sidecarExcludePattern {
			return false
		}
	}
	return true
}

// Clone clones a remote Git repository into `wsDir` using partial blob filtering and verifies worktree safety.
func (e *Engine) Clone(ctx context.Context, wsDir string, opts CloneOptions) (ParsedRemote, error) {
	parsed, err := e.Guard.ValidateRemote(ctx, opts.RemoteURL)
	if err != nil {
		return ParsedRemote{}, err
	}
	var branch string
	if strings.TrimSpace(opts.Branch) != "" {
		b, bErr := ValidateBranchName(opts.Branch)
		if bErr != nil {
			return ParsedRemote{}, bErr
		}
		branch = b
	}

	args := []string{"clone", "--no-tags"}
	if parsed.Scheme != "file" {
		args = append(args, "--filter=blob:none")
	}
	if branch != "" {
		args = append(args, "--branch", branch)
	}
	args = append(args, "--", parsed.CanonicalURL, wsDir)

	if _, err := e.runGit(ctx, "", opts.Cred, nil, args...); err != nil {
		_ = os.RemoveAll(wsDir)
		return ParsedRemote{}, err
	}
	if err := e.VerifyWorktreeSafety(wsDir, opts.MaxBytes, opts.MaxProofFiles); err != nil {
		_ = os.RemoveAll(wsDir)
		return ParsedRemote{}, err
	}
	if err := SetSidecarTracking(wsDir, opts.SidecarTracked); err != nil {
		_ = os.RemoveAll(wsDir)
		return ParsedRemote{}, err
	}
	return parsed, nil
}

// Init initializes an existing workspace directory as a Git repository.
func (e *Engine) Init(ctx context.Context, wsDir string, opts InitOptions) error {
	if IsGitWorktree(wsDir) {
		return ErrAlreadyGitRepo
	}
	branch := strings.TrimSpace(opts.DefaultBranch)
	if branch == "" {
		branch = "main"
	}
	validBranch, err := ValidateBranchName(branch)
	if err != nil {
		return err
	}

	var parsedRemote *ParsedRemote
	if strings.TrimSpace(opts.RemoteURL) != "" {
		pr, rErr := e.Guard.ValidateRemote(ctx, opts.RemoteURL)
		if rErr != nil {
			return rErr
		}
		parsedRemote = &pr
	}

	if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "init", "-b", validBranch); err != nil {
		// Fallback for older Git versions (< 2.28) lacking `git init -b`
		if _, err2 := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "init"); err2 != nil {
			return err2
		}
		_, _ = e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "symbolic-ref", "HEAD", "refs/heads/"+validBranch)
	}

	if parsedRemote != nil {
		if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "add", "origin", parsedRemote.CanonicalURL); err != nil {
			return err
		}
	}
	return SetSidecarTracking(wsDir, opts.SidecarTracked)
}

// SetRemote configures or removes `origin` on an existing Git worktree.
func (e *Engine) SetRemote(ctx context.Context, wsDir, rawRemoteURL string) (string, error) {
	if !IsGitWorktree(wsDir) {
		return "", ErrNotGitRepo
	}
	trimmed := strings.TrimSpace(rawRemoteURL)
	if trimmed == "" {
		_, _ = e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "remove", "origin")
		return "", nil
	}
	parsed, err := e.Guard.ValidateRemote(ctx, trimmed)
	if err != nil {
		return "", err
	}
	if _, sErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "set-url", "origin", parsed.CanonicalURL); sErr != nil {
		if _, aErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "add", "origin", parsed.CanonicalURL); aErr != nil {
			return "", aErr
		}
	}
	return parsed.CanonicalURL, nil
}

// RemoteURL returns the sanitized `origin` remote URL configured on `wsDir` (or `""` if unset).
func (e *Engine) RemoteURL(ctx context.Context, wsDir string) string {
	if !IsGitWorktree(wsDir) {
		return ""
	}
	remRes, rErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "get-url", "origin")
	if rErr != nil {
		return ""
	}
	rawRem := strings.TrimSpace(remRes.stdout)
	if parsed, pErr := ParseRemoteURL(rawRem); pErr == nil {
		return parsed.CanonicalURL
	}
	return rawRem
}

// Status inspects branch, commit, ahead/behind, remote URL, local branches, and modified files.
func (e *Engine) Status(ctx context.Context, wsDir string) (*WorktreeStatus, error) {
	if !IsGitWorktree(wsDir) {
		return &WorktreeStatus{
			Initialized:    false,
			Clean:          true,
			SidecarTracked: true,
		}, nil
	}

	st := &WorktreeStatus{
		Initialized:    true,
		Clean:          true,
		SidecarTracked: IsSidecarTracked(wsDir),
	}

	res, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "status", "--porcelain=v2", "--branch")
	if err != nil {
		return nil, err
	}
	parsePorcelainV2Status(res.stdout, st)
	st.RemoteURL = e.RemoteURL(ctx, wsDir)

	if defRes, dErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "symbolic-ref", "--short", "refs/remotes/origin/HEAD"); dErr == nil {
		ref := strings.TrimSpace(defRes.stdout)
		st.DefaultBranch = strings.TrimPrefix(ref, "origin/")
	}

	if logRes, lErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "log", "-1", "--format=%h%x00%s"); lErr == nil {
		parts := strings.SplitN(strings.TrimSpace(logRes.stdout), "\x00", 2)
		if len(parts) >= 1 && parts[0] != "" {
			st.HeadCommit = parts[0]
		}
		if len(parts) == 2 {
			st.HeadSubject = parts[1]
		}
	}

	if brRes, bErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "for-each-ref", "--format=%(refname:short)", "refs/heads/"); bErr == nil {
		var branches []string
		seen := map[string]bool{}
		for _, ln := range strings.Split(brRes.stdout, "\n") {
			b := strings.TrimSpace(ln)
			if b != "" && !seen[b] {
				seen[b] = true
				branches = append(branches, b)
			}
		}
		if st.Branch != "" && !st.Detached && !seen[st.Branch] {
			branches = append(branches, st.Branch)
		}
		sort.Strings(branches)
		st.Branches = branches
	}

	if st.DefaultBranch == "" {
		for _, cand := range []string{"main", "master"} {
			for _, b := range st.Branches {
				if b == cand {
					st.DefaultBranch = cand
					break
				}
			}
			if st.DefaultBranch != "" {
				break
			}
		}
		if st.DefaultBranch == "" {
			st.DefaultBranch = "main"
		}
	}

	forge := DetectForge(st.RemoteURL, "")
	st.Forge = forge.ID()
	if st.RemoteURL != "" && !st.Detached && st.Branch != "" && st.Branch != st.DefaultBranch {
		if parsed, pErr := ParseRemoteURL(st.RemoteURL); pErr == nil && parsed.WebBaseURL != "" {
			st.ChangeRequestURL = forge.BuildChangeRequestURL(parsed.WebBaseURL, st.DefaultBranch, st.Branch)
			st.ChangeRequestLabel = forge.ChangeRequestLabel()
		}
	}

	return st, nil
}

func parsePorcelainV2Status(raw string, st *WorktreeStatus) {
	lines := strings.Split(strings.ReplaceAll(raw, "\r\n", "\n"), "\n")
	for _, ln := range lines {
		if ln == "" {
			continue
		}
		if strings.HasPrefix(ln, "# ") {
			hdr := strings.TrimPrefix(ln, "# ")
			switch {
			case strings.HasPrefix(hdr, "branch.head "):
				head := strings.TrimSpace(strings.TrimPrefix(hdr, "branch.head "))
				if head == "(detached)" {
					st.Detached = true
				} else {
					st.Branch = head
				}
			case strings.HasPrefix(hdr, "branch.oid "):
				oid := strings.TrimSpace(strings.TrimPrefix(hdr, "branch.oid "))
				if oid != "(initial)" && len(oid) >= 7 {
					st.HeadCommit = oid[:7]
				}
			case strings.HasPrefix(hdr, "branch.ab "):
				fields := strings.Fields(strings.TrimPrefix(hdr, "branch.ab "))
				for _, f := range fields {
					if strings.HasPrefix(f, "+") {
						st.Ahead, _ = strconv.Atoi(f[1:])
					} else if strings.HasPrefix(f, "-") {
						st.Behind, _ = strconv.Atoi(f[1:])
					}
				}
			}
			continue
		}

		switch ln[0] {
		case '?':
			// `? <path>`
			p := strings.TrimSpace(ln[1:])
			st.Files = append(st.Files, FileStatus{
				Path:     unquoteGitPath(p),
				Kind:     "untracked",
				Unstaged: true,
			})
		case 'u':
			// `u <XY> <sub> <m1> <m2> <m3> <mW> <h1> <h2> <h3> <path>`
			fields := strings.SplitN(ln, " ", 11)
			if len(fields) == 11 {
				st.HasConflicts = true
				st.Files = append(st.Files, FileStatus{
					Path:     unquoteGitPath(fields[10]),
					Kind:     "conflicted",
					Staged:   true,
					Unstaged: true,
				})
			}
		case '1':
			// `1 <XY> <sub> <mH> <mI> <mW> <hH> <hI> <path>`
			fields := strings.SplitN(ln, " ", 9)
			if len(fields) == 9 {
				xy := fields[1]
				st.Files = append(st.Files, classifyXYEntry(xy, unquoteGitPath(fields[8]), ""))
			}
		case '2':
			// `2 <XY> <sub> <mH> <mI> <mW> <hH> <hI> <X><score> <path>\t<origPath>`
			fields := strings.SplitN(ln, " ", 10)
			if len(fields) == 10 {
				xy := fields[1]
				paths := strings.SplitN(fields[9], "\t", 2)
				curPath := unquoteGitPath(paths[0])
				origPath := ""
				if len(paths) == 2 {
					origPath = unquoteGitPath(paths[1])
				}
				st.Files = append(st.Files, classifyXYEntry(xy, curPath, origPath))
			}
		}
	}
	if !st.SidecarTracked && len(st.Files) > 0 {
		filtered := st.Files[:0]
		for _, f := range st.Files {
			if f.Kind != "conflicted" && strings.HasSuffix(strings.ToLower(f.Path), ".proof-forest.json") {
				continue
			}
			filtered = append(filtered, f)
		}
		st.Files = filtered
	}
	sort.Slice(st.Files, func(i, j int) bool {
		return st.Files[i].Path < st.Files[j].Path
	})
	st.Clean = len(st.Files) == 0
}

func classifyXYEntry(xy, curPath, origPath string) FileStatus {
	var x, y byte = '.', '.'
	if len(xy) >= 1 {
		x = xy[0]
	}
	if len(xy) >= 2 {
		y = xy[1]
	}
	staged := x != '.'
	unstaged := y != '.'
	kind := "modified"
	switch {
	case x == 'R' || y == 'R':
		kind = "renamed"
	case x == 'A':
		kind = "added"
	case x == 'D' || y == 'D':
		kind = "deleted"
	}
	return FileStatus{
		Path:     curPath,
		OrigPath: origPath,
		Kind:     kind,
		Staged:   staged,
		Unstaged: unstaged,
	}
}

func unquoteGitPath(raw string) string {
	s := strings.TrimSpace(raw)
	if len(s) >= 2 && s[0] == '"' && s[len(s)-1] == '"' {
		if unq, err := strconv.Unquote(s); err == nil {
			return filepath.ToSlash(unq)
		}
	}
	return filepath.ToSlash(s)
}

// SwitchBranch switches to an existing branch (or remote-tracking branch) or creates a new branch.
func (e *Engine) SwitchBranch(ctx context.Context, wsDir, branch string, create bool) error {
	if !IsGitWorktree(wsDir) {
		return ErrNotGitRepo
	}
	validBranch, err := ValidateBranchName(branch)
	if err != nil {
		return err
	}

	if create {
		if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "switch", "-c", validBranch); err != nil {
			if _, err2 := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "checkout", "-b", validBranch); err2 != nil {
				return err
			}
		}
		return e.VerifyWorktreeSafety(wsDir, 0, 0)
	}

	// Check if local branch already exists
	if _, lErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "show-ref", "--verify", "--quiet", "refs/heads/"+validBranch); lErr == nil {
		if _, sErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "switch", validBranch); sErr != nil {
			return sErr
		}
		return e.VerifyWorktreeSafety(wsDir, 0, 0)
	}

	// Check if remote tracking branch exists (`origin/<validBranch>`)
	if _, rErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "show-ref", "--verify", "--quiet", "refs/remotes/origin/"+validBranch); rErr == nil {
		if _, sErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "switch", "--track", "origin/"+validBranch); sErr != nil {
			return sErr
		}
		return e.VerifyWorktreeSafety(wsDir, 0, 0)
	}

	return fmt.Errorf("branch %q does not exist locally or on origin", validBranch)
}

// Commit stages workspace changes (respecting `.gitignore` and `.git/info/exclude`) and creates a commit.
func (e *Engine) Commit(ctx context.Context, wsDir string, opts CommitOptions) (*CommitResult, error) {
	if !IsGitWorktree(wsDir) {
		return nil, ErrNotGitRepo
	}
	msg := strings.TrimSpace(opts.Message)
	if msg == "" {
		return nil, errors.New("commit message is required")
	}
	if len(msg) > 4096 {
		return nil, errors.New("commit message exceeds 4096 characters")
	}

	if _, err := e.runGit(ctx, wsDir, opts.Cred, nil, "add", "-A"); err != nil {
		return nil, err
	}

	// Check whether staging produced any diff relative to HEAD (excluding sidecars if locally untracked)
	hasHead := false
	if _, hErr := e.runGit(ctx, wsDir, opts.Cred, nil, "rev-parse", "--verify", "--quiet", "HEAD"); hErr == nil {
		hasHead = true
	}
	if !IsSidecarTracked(wsDir) {
		if hasHead {
			_, _ = e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "reset", "-q", "HEAD", "--", ":(glob)**/*.proof-forest.json")
		} else {
			_, _ = e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rm", "-q", "--cached", "--ignore-unmatch", "--", ":(glob)**/*.proof-forest.json")
		}
	}
	if hasHead {
		if _, dErr := e.runGit(ctx, wsDir, opts.Cred, nil, "diff", "--cached", "--quiet"); dErr == nil {
			return nil, ErrNothingToCommit
		}
	} else {
		lsRes, lErr := e.runGit(ctx, wsDir, opts.Cred, nil, "ls-files", "--cached")
		if lErr == nil && strings.TrimSpace(lsRes.stdout) == "" {
			return nil, ErrNothingToCommit
		}
	}

	authorName, authorMail, committerName, committerMail := e.resolveCommitIdentities(ctx, wsDir, opts)
	idEnv := []string{
		"GIT_AUTHOR_NAME=" + authorName,
		"GIT_AUTHOR_EMAIL=" + authorMail,
		"GIT_COMMITTER_NAME=" + committerName,
		"GIT_COMMITTER_EMAIL=" + committerMail,
	}

	if _, err := e.runGit(ctx, wsDir, opts.Cred, idEnv, "commit", "--no-gpg-sign", "-m", msg); err != nil {
		return nil, err
	}

	st, err := e.Status(ctx, wsDir)
	if err != nil {
		return nil, err
	}
	return &CommitResult{
		CommitHash: st.HeadCommit,
		Subject:    st.HeadSubject,
		Status:     st,
	}, nil
}

func (e *Engine) resolveCommitIdentities(ctx context.Context, wsDir string, opts CommitOptions) (authorName, authorMail, committerName, committerMail string) {
	authorName = sanitizeGitIdentField(opts.AuthorName)
	authorMail = sanitizeGitIdentField(opts.AuthorMail)

	if authorName == "" {
		authorName = sanitizeGitIdentField(opts.Cred.Author.Name)
	}
	if authorMail == "" {
		authorMail = sanitizeGitIdentField(opts.Cred.Author.Email)
	}

	// In HostAmbient mode, inspect local repo / user `~/.gitconfig` if not overridden
	if (authorName == "" || authorMail == "") && opts.Cred.Kind == AuthAmbient && e != nil && e.AllowAmbientAuth {
		if authorName == "" {
			if r, err := e.runGit(ctx, wsDir, opts.Cred, nil, "config", "--get", "user.name"); err == nil {
				authorName = sanitizeGitIdentField(r.stdout)
			}
		}
		if authorMail == "" {
			if r, err := e.runGit(ctx, wsDir, opts.Cred, nil, "config", "--get", "user.email"); err == nil {
				authorMail = sanitizeGitIdentField(r.stdout)
			}
		}
	}

	actor := sanitizeGitIdentField(opts.ActorID)
	if authorName == "" {
		if actor != "" && actor != "local" {
			authorName = actor
		} else {
			authorName = "Proof Forest User"
		}
	}
	if authorMail == "" {
		if strings.Contains(actor, "@") {
			authorMail = actor
		} else if actor != "" && actor != "local" {
			authorMail = actor + "@users.proof-forest.local"
		} else {
			authorMail = "local@proof-forest.local"
		}
	}

	committerName = sanitizeGitIdentField(opts.Cred.Committer.Name)
	committerMail = sanitizeGitIdentField(opts.Cred.Committer.Email)
	if committerName == "" {
		committerName = authorName
	}
	if committerMail == "" {
		committerMail = authorMail
	}
	return authorName, authorMail, committerName, committerMail
}

func sanitizeGitIdentField(raw string) string {
	s := strings.TrimSpace(raw)
	s = strings.Map(func(r rune) rune {
		if r < 0x20 || r == 0x7f || r == '<' || r == '>' {
			return -1
		}
		return r
	}, s)
	return strings.TrimSpace(s)
}

// Sync fetches, pulls (fast-forward or rebase), and/or pushes against `origin` safely.
func (e *Engine) Sync(ctx context.Context, wsDir string, opts SyncOptions) (*SyncResult, error) {
	if !IsGitWorktree(wsDir) {
		return nil, ErrNotGitRepo
	}

	mode, mErr := NormalizeSyncMode(opts.Mode)
	if mErr != nil {
		return nil, mErr
	}

	// Ensure `origin` matches any caller-supplied `opts.RemoteURL` override (preventing cross-host
	// credential confusion and applying HTTPS->SSH deploy-key switches) and passes SSRF validation.
	overrideRemote := strings.TrimSpace(opts.RemoteURL)
	remRes, rErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "remote", "get-url", "origin")
	curOrigin := strings.TrimSpace(remRes.stdout)
	if overrideRemote != "" {
		canonical, sErr := e.SetRemote(ctx, wsDir, overrideRemote)
		if sErr != nil {
			return nil, sErr
		}
		curOrigin = canonical
	} else if rErr != nil || curOrigin == "" {
		return nil, errors.New("no remote 'origin' configured for this workspace")
	} else {
		if _, vErr := e.Guard.ValidateRemote(ctx, curOrigin); vErr != nil {
			return nil, vErr
		}
	}
	if opts.Cred.Kind == AuthPAT && opts.Cred.Token != "" && opts.Cred.Host != "" {
		if parsedOrigin, pErr := ParseRemoteURL(curOrigin); pErr != nil || !strings.EqualFold(parsedOrigin.Host, opts.Cred.Host) {
			return nil, fmt.Errorf("%w: resolved credential host does not match origin remote", ErrDisallowedRemote)
		}
	}

	stBefore, err := e.Status(ctx, wsDir)
	if err != nil {
		return nil, err
	}
	if stBefore.Detached || stBefore.Branch == "" {
		return nil, errors.New("cannot sync a detached HEAD; switch to a branch first")
	}
	branch := stBefore.Branch

	// Always fetch origin first so remote tracking refs and ahead/behind are current
	if _, fErr := e.runGit(ctx, wsDir, opts.Cred, nil, "fetch", "--prune", "origin"); fErr != nil {
		return nil, fErr
	}
	if mode == SyncFetch {
		st, sErr := e.Status(ctx, wsDir)
		return &SyncResult{Mode: mode, Summary: "Fetched latest remote refs", Status: st}, sErr
	}

	remoteBranchExists := false
	if _, refErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "show-ref", "--verify", "--quiet", "refs/remotes/origin/"+branch); refErr == nil {
		remoteBranchExists = true
	}

	hasHead := false
	if _, hErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rev-parse", "--verify", "--quiet", "HEAD"); hErr == nil {
		hasHead = true
	}

	doPull := mode == SyncPullFF || mode == SyncPullRebase || mode == SyncFF || mode == SyncRebase
	doPush := mode == SyncPush || mode == SyncFF || mode == SyncRebase

	var summaryParts []string

	// Special case: freshly `git init`ed workspace with 0 local commits pulling an existing remote repository
	// (e.g. private repo onboarding after generating a Workspace Deploy Key).
	if doPull && !hasHead {
		targetBranch := branch
		if !remoteBranchExists {
			if brOut, bErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "for-each-ref", "--format=%(refname:short)", "refs/remotes/origin/"); bErr == nil {
				for _, ln := range strings.Split(brOut.stdout, "\n") {
					cand := strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(ln), "origin/"))
					if cand != "" && cand != "HEAD" {
						targetBranch = cand
						remoteBranchExists = true
						break
					}
				}
			}
		}
		if remoteBranchExists {
			removeUntouchedStarterBeforeInitialPull(wsDir)
			if _, coErr := e.runGit(ctx, wsDir, opts.Cred, nil, "checkout", "-B", targetBranch, "--track", "refs/remotes/origin/"+targetBranch); coErr != nil {
				return nil, coErr
			}
			if err := e.VerifyWorktreeSafety(wsDir, opts.MaxBytes, opts.MaxProofFiles); err != nil {
				return nil, err
			}
			stAfter, sErr := e.Status(ctx, wsDir)
			return &SyncResult{
				Mode:    mode,
				Summary: "checked out origin/" + targetBranch,
				Status:  stAfter,
			}, sErr
		}
	}

	if doPull && remoteBranchExists {
		if !stBefore.Clean {
			// Check whether remote actually has new commits (`HEAD..origin/<branch>`)
			revRes, revErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rev-list", "--count", "HEAD..refs/remotes/origin/"+branch)
			if revErr == nil && strings.TrimSpace(revRes.stdout) != "0" {
				return nil, ErrDirtyWorktree
			}
		}

		if mode == SyncPullRebase || mode == SyncRebase {
			if _, rbErr := e.runGit(ctx, wsDir, opts.Cred, nil, "rebase", "refs/remotes/origin/"+branch); rbErr != nil {
				_, _ = e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rebase", "--abort")
				return nil, rbErr
			}
			summaryParts = append(summaryParts, "rebased onto origin/"+branch)
		} else {
			if _, mgErr := e.runGit(ctx, wsDir, opts.Cred, nil, "merge", "--ff-only", "refs/remotes/origin/"+branch); mgErr != nil {
				return nil, mgErr
			}
			summaryParts = append(summaryParts, "pulled origin/"+branch)
		}

		if err := e.VerifyWorktreeSafety(wsDir, opts.MaxBytes, opts.MaxProofFiles); err != nil {
			return nil, err
		}
	}

	if doPush {
		if _, pErr := e.runGit(ctx, wsDir, opts.Cred, nil, "push", "--set-upstream", "origin", branch); pErr != nil {
			return nil, pErr
		}
		summaryParts = append(summaryParts, "pushed "+branch)
	}

	if len(summaryParts) == 0 {
		summaryParts = append(summaryParts, "already up to date")
	}

	stAfter, err := e.Status(ctx, wsDir)
	if err != nil {
		return nil, err
	}
	return &SyncResult{
		Mode:    mode,
		Summary: strings.Join(summaryParts, " & "),
		Status:  stAfter,
	}, nil
}

// Discard reverts uncommitted modifications and removes untracked files (excluding ignored files).
func (e *Engine) Discard(ctx context.Context, wsDir string, paths []string) (*WorktreeStatus, error) {
	if !IsGitWorktree(wsDir) {
		return nil, ErrNotGitRepo
	}

	hasHead := false
	if _, hErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rev-parse", "--verify", "--quiet", "HEAD"); hErr == nil {
		hasHead = true
	}

	if len(paths) == 0 {
		if hasHead {
			if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "reset", "--hard", "HEAD"); err != nil {
				return nil, err
			}
		} else {
			if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rm", "-rf", "--cached", "--ignore-unmatch", "--", "."); err != nil {
				return nil, err
			}
		}
		if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "clean", "-fd"); err != nil {
			return nil, err
		}
		return e.Status(ctx, wsDir)
	}

	cleanPaths := make([]string, 0, len(paths))
	for _, p := range paths {
		t := strings.TrimSpace(strings.TrimLeft(filepath.ToSlash(p), "/"))
		if t == "" || strings.HasPrefix(t, "-") || strings.ContainsRune(t, 0) || strings.Contains(t, "..") || t == ".git" || strings.HasPrefix(t, ".git/") {
			return nil, fmt.Errorf("invalid discard target path %q", p)
		}
		for _, seg := range strings.Split(t, "/") {
			if seg == "" || seg == "." || seg == ".." || seg == ".git" {
				return nil, fmt.Errorf("invalid discard target path %q", p)
			}
		}
		cleanPaths = append(cleanPaths, t)
	}

	if hasHead {
		resetArgs := append([]string{"reset", "-q", "HEAD", "--"}, cleanPaths...)
		if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, resetArgs...); err != nil {
			return nil, err
		}
		for _, cp := range cleanPaths {
			if _, catErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "cat-file", "-e", "HEAD:"+cp); catErr == nil {
				if _, coErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "checkout", "HEAD", "--", cp); coErr != nil {
					return nil, coErr
				}
			}
		}
	} else {
		rmArgs := append([]string{"rm", "-rf", "--cached", "--ignore-unmatch", "--"}, cleanPaths...)
		if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, rmArgs...); err != nil {
			return nil, err
		}
	}
	cleanArgs := append([]string{"clean", "-fd", "--"}, cleanPaths...)
	if _, err := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, cleanArgs...); err != nil {
		return nil, err
	}

	return e.Status(ctx, wsDir)
}

const untouchedStarterPrefix = "-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry"

func removeUntouchedStarterBeforeInitialPull(wsDir string) {
	entries, err := os.ReadDir(wsDir)
	if err != nil {
		return
	}
	nonGitCount := 0
	hasMainLean := false
	for _, ent := range entries {
		if strings.HasPrefix(ent.Name(), ".") {
			continue
		}
		nonGitCount++
		if ent.Name() == "Main.lean" && !ent.IsDir() {
			hasMainLean = true
		}
	}
	if nonGitCount != 1 || !hasMainLean {
		return
	}
	mainPath := filepath.Join(wsDir, "Main.lean")
	raw, rErr := os.ReadFile(mainPath)
	if rErr != nil {
		return
	}
	if strings.TrimSpace(string(raw)) == untouchedStarterPrefix {
		_ = os.Remove(mainPath)
	}
}

// ReadHeadFile reads the clean UTF-8 content of a tracked proof source file at `HEAD` without touching
// the working tree, enforcing proof-extension filtering and `DefaultMaxGitProofSourceBytes` size bounds.
func (e *Engine) ReadHeadFile(ctx context.Context, wsDir, rawPath string, maxBytes int64) (*HeadFileResult, error) {
	t := strings.TrimSpace(strings.TrimLeft(filepath.ToSlash(rawPath), "/"))
	if t == "" || strings.HasPrefix(t, "-") || strings.ContainsRune(t, 0) || strings.Contains(t, "..") || t == ".git" || strings.HasPrefix(t, ".git/") {
		return nil, fmt.Errorf("invalid proof source path %q", rawPath)
	}
	for _, seg := range strings.Split(t, "/") {
		if seg == "" || seg == "." || seg == ".." || seg == ".git" {
			return nil, fmt.Errorf("invalid proof source path %q", rawPath)
		}
	}
	if !e.hasProofExt(t) {
		return nil, fmt.Errorf("unsupported proof source extension for %q", rawPath)
	}

	if !IsGitWorktree(wsDir) {
		return &HeadFileResult{
			Initialized: false,
			Path:        t,
			Exists:      false,
		}, nil
	}

	headRes, hErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "rev-parse", "--verify", "--quiet", "--short=12", "HEAD")
	if hErr != nil {
		// Unborn HEAD (repository initialized with zero commits yet)
		return &HeadFileResult{
			Initialized: true,
			Path:        t,
			Exists:      false,
		}, nil
	}
	headHash := strings.TrimSpace(headRes.stdout)

	// Inspect mode, type, OID, and byte size in a single `ls-tree` call (rejecting symlinks `120000`, submodules, and trees).
	lsRes, lErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "ls-tree", "-z", "-l", "--full-tree", "HEAD", "--", t)
	if lErr != nil {
		return &HeadFileResult{
			Initialized: true,
			HeadCommit:  headHash,
			Path:        t,
			Exists:      false,
		}, nil
	}
	entry := strings.TrimSuffix(lsRes.stdout, "\x00")
	if idx := strings.IndexByte(entry, 0); idx >= 0 {
		entry = entry[:idx]
	}
	metaPart, entryPath, hasTab := strings.Cut(entry, "\t")
	metaFields := strings.Fields(metaPart)
	if !hasTab || entryPath != t || len(metaFields) != 4 {
		return &HeadFileResult{
			Initialized: true,
			HeadCommit:  headHash,
			Path:        t,
			Exists:      false,
		}, nil
	}
	mode, objType, blobOID, sizeStr := metaFields[0], metaFields[1], metaFields[2], metaFields[3]
	if objType != "blob" || (mode != "100644" && mode != "100755") {
		return &HeadFileResult{
			Initialized: true,
			HeadCommit:  headHash,
			Path:        t,
			Exists:      false,
		}, nil
	}
	blobBytes, pErr := strconv.ParseInt(sizeStr, 10, 64)
	if pErr != nil || blobBytes < 0 {
		return nil, fmt.Errorf("invalid git blob size for %q", t)
	}
	limit := DefaultMaxGitProofSourceBytes
	if maxBytes > 0 && maxBytes < limit {
		limit = maxBytes
	}
	if blobBytes > limit {
		return nil, ErrUnsafeWorktree
	}

	blobRes, bErr := e.runGit(ctx, wsDir, ResolvedCredential{}, nil, "cat-file", "blob", blobOID)
	if bErr != nil {
		return &HeadFileResult{
			Initialized: true,
			HeadCommit:  headHash,
			Path:        t,
			Exists:      false,
		}, nil
	}
	if !utf8.ValidString(blobRes.stdout) {
		return &HeadFileResult{
			Initialized: true,
			HeadCommit:  headHash,
			Path:        t,
			Exists:      false,
		}, nil
	}

	return &HeadFileResult{
		Initialized: true,
		HeadCommit:  headHash,
		Path:        t,
		Exists:      true,
		Content:     blobRes.stdout,
	}, nil
}
