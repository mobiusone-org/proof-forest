// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Package verify implements headless batch Lean 4 proof verification (`proof-forest verify`)
// for CI quality gates, automated course grading, and pre-verified ProofForest bundle generation.
package verify

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"

	"github.com/mobiusone-org/proof-forest/internal/lean"
	"github.com/mobiusone-org/proof-forest/internal/prover"
)

const (
	// ReportSchemaVersion identifies the JSON bundle/report contract emitted by `proof-forest verify`.
	ReportSchemaVersion = "pf-verify-v1"

	StatusPassed               = "passed"
	StatusFailed               = "failed"
	StatusUnsupportedToolchain = "unsupported_toolchain"

	ExitOK                   = 0
	ExitFailed               = 1
	ExitUsageError           = 2
	ExitUnsupportedToolchain = 3

	DefaultPerFileTimeout = 60 * time.Second
)

// Options configures a headless batch verification run over a Lean 4 project or directory.
type Options struct {
	ProjectDir         string
	Subdir             string
	OutPath            string
	Repo               string
	Commit             string
	FailOnSorry        bool
	FailOnCustomAxioms bool
	AllowedAxioms      []string
	PerFileTimeout     time.Duration
	IncludeForests     bool
}

// DeclSummary records the kernel verdict and non-standard axiom dependencies of a single declaration.
type DeclSummary struct {
	Name          string   `json:"name"`
	QualifiedName string   `json:"qualifiedName,omitempty"`
	DeclKind      string   `json:"declKind"`
	Verdict       string   `json:"verdict"`
	UsedAxioms    []string `json:"usedAxioms,omitempty"`
	StartLine     int      `json:"startLine,omitempty"`
	EndLine       int      `json:"endLine,omitempty"`
}

// FileRecord summarizes verification results and optionally carries (or points to) the ProofForest for one `.lean` file.
type FileRecord struct {
	Path         string              `json:"path"`
	Module       string              `json:"module"`
	SourceHash   string              `json:"sourceHash"`
	Verdict      string              `json:"verdict"`
	ErrorCount   int                 `json:"errorCount,omitempty"`
	Declarations []DeclSummary       `json:"declarations,omitempty"`
	UsedAxioms   []string            `json:"usedAxioms,omitempty"`
	ForestFile   string              `json:"forestFile,omitempty"`
	Forest       *prover.ProofForest `json:"forest,omitempty"`
}

// SummaryCounts aggregates declaration verdicts and custom axioms across all verified files.
type SummaryCounts struct {
	TotalFiles         int      `json:"totalFiles"`
	TotalDeclarations  int      `json:"totalDeclarations"`
	VerifiedCount      int      `json:"verifiedCount"`
	AxiomaticCount     int      `json:"axiomaticCount"`
	IncompleteCount    int      `json:"incompleteCount"`
	ErrorDeclCount     int      `json:"errorDeclCount"`
	FilesWithErrors    int      `json:"filesWithErrors"`
	DistinctUsedAxioms []string `json:"distinctUsedAxioms,omitempty"`
}

// Report is the structured verification report and optional pre-verified ProofForest bundle manifest.
type Report struct {
	Schema        string        `json:"schema"`
	Status        string        `json:"status"`
	Verdict       string        `json:"verdict,omitempty"`
	Message       string        `json:"message,omitempty"`
	Repo          string        `json:"repo,omitempty"`
	Commit        string        `json:"commit,omitempty"`
	Subdir        string        `json:"subdir,omitempty"`
	SrcDir        string        `json:"srcDir,omitempty"`
	LeanToolchain string        `json:"leanToolchain,omitempty"`
	LeanVersion   string        `json:"leanVersion,omitempty"`
	FilesDigest   string        `json:"filesDigest,omitempty"`
	VerifiedAt    string        `json:"verifiedAt"`
	ElapsedMs     int64         `json:"elapsedMs"`
	Summary       SummaryCounts `json:"summary"`
	Files         []FileRecord  `json:"files,omitempty"`
}

func readSmallTextIfRegular(path string, maxBytes int64) string {
	info, err := os.Lstat(path)
	if err != nil || !info.Mode().IsRegular() {
		return ""
	}
	f, err := os.Open(path)
	if err != nil {
		return ""
	}
	defer f.Close()
	b, _ := io.ReadAll(io.LimitReader(f, maxBytes))
	return strings.TrimSpace(string(b))
}

type discoveredProject struct {
	RootDir       string
	LakeDir       string
	CleanSubdir   string
	DetectedSrc   string
	LeanToolchain string
	LeanOptions   []prover.LakeOptionEntry
	CleanFiles    map[string]string
	SortedPaths   []string
	FilesDigest   string
}

func isLeanProofFilename(name string) bool {
	base := strings.ToLower(strings.TrimSpace(filepath.Base(name)))
	if !strings.HasSuffix(base, ".lean") || base == "lakefile.lean" {
		return false
	}
	_, err := prover.NormalizeSourceWorkspacePath(base)
	return err == nil
}

func discoverProjectFiles(projectDir, subdir string) (*discoveredProject, error) {
	if strings.TrimSpace(projectDir) == "" {
		projectDir = "."
	}
	absRoot, err := filepath.Abs(projectDir)
	if err != nil {
		return nil, err
	}
	rootInfo, err := os.Stat(absRoot)
	if err != nil {
		return nil, err
	}

	cleanSubdir, err := prover.CleanRelativeSubdir(subdir)
	if err != nil {
		return nil, err
	}

	// Single `.lean` file target mode (`proof-forest verify MyProof.lean`).
	if !rootInfo.IsDir() {
		if cleanSubdir != "" {
			return nil, errors.New("-dir cannot be combined with a single file target")
		}
		if !isLeanProofFilename(absRoot) {
			return nil, fmt.Errorf("expected a Lean 4 (.lean) proof file or directory, got %q", projectDir)
		}
		rawBytes, rErr := os.ReadFile(absRoot)
		if rErr != nil {
			return nil, rErr
		}
		baseName := filepath.Base(absRoot)
		normPath, nErr := prover.NormalizeSourceWorkspacePath(baseName)
		if nErr != nil {
			return nil, nErr
		}
		parentDir := filepath.Dir(absRoot)
		rootToml := readSmallTextIfRegular(filepath.Join(parentDir, "lakefile.toml"), 64<<10)
		rootLean := readSmallTextIfRegular(filepath.Join(parentDir, "lakefile.lean"), 64<<10)
		tc := readSmallTextIfRegular(filepath.Join(parentDir, "lean-toolchain"), 256)
		meta := prover.ParseLakeProjectMetadata(rootToml, rootLean)
		cleanSrc := prover.StripEmbeddedLayout(normPath, string(rawBytes))
		cleanMap := map[string]string{normPath: cleanSrc}
		return &discoveredProject{
			RootDir:       parentDir,
			LakeDir:       parentDir,
			DetectedSrc:   meta.SrcDir,
			LeanToolchain: tc,
			LeanOptions:   meta.LeanOptions,
			CleanFiles:    cleanMap,
			SortedPaths:   []string{normPath},
			FilesDigest:   prover.ComputeSourceMapFilesDigest(cleanMap),
		}, nil
	}

	rootToml := readSmallTextIfRegular(filepath.Join(absRoot, "lakefile.toml"), 64<<10)
	rootLean := readSmallTextIfRegular(filepath.Join(absRoot, "lakefile.lean"), 64<<10)
	rootTC := readSmallTextIfRegular(filepath.Join(absRoot, "lean-toolchain"), 256)
	rootMeta := prover.ParseLakeProjectMetadata(rootToml, rootLean)

	detectedSrc := rootMeta.SrcDir
	leanOptions := rootMeta.LeanOptions
	leanToolchain := rootTC
	lakeDir := absRoot

	hasLeanFilesUnder := func(relPrefix string) bool {
		checkDir := filepath.Join(absRoot, filepath.FromSlash(strings.TrimSuffix(relPrefix, "/")))
		found := false
		_ = filepath.WalkDir(checkDir, func(p string, d fs.DirEntry, wErr error) error {
			if wErr != nil {
				return nil
			}
			name := d.Name()
			if d.IsDir() {
				if p != checkDir && (strings.HasPrefix(name, ".") || name == "build" || name == "node_modules" || name == "lake-packages") {
					return filepath.SkipDir
				}
				return nil
			}
			if isLeanProofFilename(name) {
				found = true
				return fs.SkipAll
			}
			return nil
		})
		return found
	}

	selectedPrefix := ""
	if cleanSubdir != "" {
		primaryPfx := cleanSubdir + "/"
		altPfx := ""
		if rootMeta.SrcDir != "" && cleanSubdir != rootMeta.SrcDir && !strings.HasPrefix(cleanSubdir, rootMeta.SrcDir+"/") {
			altPfx = rootMeta.SrcDir + "/" + cleanSubdir + "/"
		}
		selectedPrefix = primaryPfx
		if altPfx != "" && !hasLeanFilesUnder(primaryPfx) && hasLeanFilesUnder(altPfx) {
			selectedPrefix = altPfx
		}
	}

	var subDetectedSrc string
	hasSubProjectMeta := false
	if selectedPrefix != "" {
		subDirFS := filepath.Join(absRoot, filepath.FromSlash(strings.TrimSuffix(selectedPrefix, "/")))
		subToml := readSmallTextIfRegular(filepath.Join(subDirFS, "lakefile.toml"), 64<<10)
		subLean := readSmallTextIfRegular(filepath.Join(subDirFS, "lakefile.lean"), 64<<10)
		subTC := readSmallTextIfRegular(filepath.Join(subDirFS, "lean-toolchain"), 256)
		if subToml != "" || subLean != "" || subTC != "" {
			hasSubProjectMeta = true
		}
		if subTC != "" {
			leanToolchain = subTC
		}
		subMeta := prover.ParseLakeProjectMetadata(subToml, subLean)
		subDetectedSrc = subMeta.SrcDir
		if subToml != "" || subLean != "" {
			leanOptions = subMeta.LeanOptions
			lakeDir = subDirFS
		}
	}

	walkRoot := absRoot
	if selectedPrefix != "" {
		walkRoot = filepath.Join(absRoot, filepath.FromSlash(strings.TrimSuffix(selectedPrefix, "/")))
		if _, sErr := os.Stat(walkRoot); sErr != nil {
			return nil, fmt.Errorf("subdirectory %q not found under %s", cleanSubdir, absRoot)
		}
	}

	var rawFiles []prover.ScopedSourceFile
	walkErr := filepath.WalkDir(walkRoot, func(fullPath string, d fs.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		name := d.Name()
		if d.Type()&os.ModeSymlink != 0 {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.IsDir() {
			if fullPath != walkRoot {
				lowerSeg := strings.ToLower(name)
				if strings.HasPrefix(name, ".") || lowerSeg == "build" || lowerSeg == "node_modules" || lowerSeg == "lake-packages" {
					return filepath.SkipDir
				}
			}
			return nil
		}
		if !isLeanProofFilename(name) {
			return nil
		}
		relToRoot, rErr := filepath.Rel(absRoot, fullPath)
		if rErr != nil {
			return rErr
		}
		slashRel := filepath.ToSlash(relToRoot)
		data, readErr := os.ReadFile(fullPath)
		if readErr != nil {
			return readErr
		}
		rawFiles = append(rawFiles, prover.ScopedSourceFile{
			Path:    slashRel,
			Content: string(data),
		})
		return nil
	})
	if walkErr != nil {
		return nil, walkErr
	}
	if len(rawFiles) == 0 {
		if cleanSubdir != "" {
			return nil, fmt.Errorf("no Lean 4 (.lean) proof files found under subdirectory %q", cleanSubdir)
		}
		return nil, fmt.Errorf("no Lean 4 (.lean) proof files found in %s", absRoot)
	}

	// Apply shared Lake `srcDir` and `subdir` normalization so module names and `FilesDigest` match `?gh=`.
	rawFiles, detectedSrc = prover.NormalizeScopedLakePaths(
		rawFiles,
		selectedPrefix,
		cleanSubdir,
		rootMeta.SrcDir,
		subDetectedSrc,
		hasSubProjectMeta,
	)

	cleanMap := make(map[string]string, len(rawFiles))
	sortedPaths := make([]string, 0, len(rawFiles))
	for _, rf := range rawFiles {
		normPath, nErr := prover.NormalizeSourceWorkspacePath(rf.Path)
		if nErr != nil {
			continue
		}
		if _, exists := cleanMap[normPath]; !exists {
			sortedPaths = append(sortedPaths, normPath)
		}
		cleanMap[normPath] = prover.StripEmbeddedLayout(normPath, rf.Content)
	}
	sort.Strings(sortedPaths)
	if len(sortedPaths) == 0 {
		return nil, errors.New("no valid Lean 4 source files remained after path normalization")
	}

	return &discoveredProject{
		RootDir:       absRoot,
		LakeDir:       lakeDir,
		CleanSubdir:   cleanSubdir,
		DetectedSrc:   detectedSrc,
		LeanToolchain: leanToolchain,
		LeanOptions:   leanOptions,
		CleanFiles:    cleanMap,
		SortedPaths:   sortedPaths,
		FilesDigest:   prover.ComputeSourceMapFilesDigest(cleanMap),
	}, nil
}

func resolveToolchainBinary(envVar, binName string) string {
	if override := prover.EnvString(envVar); override != "" {
		if info, err := os.Stat(override); err == nil && !info.IsDir() {
			return override
		}
	}
	if p, err := exec.LookPath(binName); err == nil {
		return p
	}
	for _, fixed := range []string{"/opt/homebrew/bin/" + binName, "/usr/local/bin/" + binName} {
		if info, err := os.Stat(fixed); err == nil && !info.IsDir() {
			return fixed
		}
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		elanBin := filepath.Join(home, ".elan", "bin", binName)
		if info, err := os.Stat(elanBin); err == nil && !info.IsDir() {
			return elanBin
		}
	}
	return ""
}

func hasLakeArtifactsDir(dir string) bool {
	if !hasLakeConfig(dir) {
		return false
	}
	for _, sub := range []string{".lake", "lake-packages"} {
		if info, err := os.Stat(filepath.Join(dir, sub)); err == nil && info.IsDir() {
			return true
		}
	}
	return false
}

// resolveProjectLeanEnv resolves the exact `lean` executable (honoring `lean-toolchain` via `elan`
// when available) and, when `.lake/` exists, queries `lake env` once to capture `LEAN_PATH` without
// mutating unbuilt repositories or losing extra IPC file descriptors (`fd 3`) across `lake` exec.
func resolveProjectLeanEnv(ctx context.Context, lakeDir, lakeBin, fallbackLeanBin string) (leanExe string, extraEnv []string) {
	leanExe = fallbackLeanBin
	basePath := os.Getenv("PATH")
	if fallbackLeanBin != "" {
		leanDir := filepath.Dir(fallbackLeanBin)
		if !strings.Contains(basePath, leanDir) {
			basePath = leanDir + string(os.PathListSeparator) + basePath
		}
	}

	if prover.EnvString("LEAN_BIN") == "" {
		if elanBin := resolveToolchainBinary("ELAN_BIN", "elan"); elanBin != "" {
			qCtx, cancel := context.WithTimeout(ctx, 5*time.Second)
			cmd := exec.CommandContext(qCtx, elanBin, "which", "lean")
			cmd.Dir = lakeDir
			cmd.Env = append(os.Environ(), "PATH="+basePath)
			if out, err := cmd.Output(); err == nil {
				if resolved := strings.TrimSpace(string(out)); resolved != "" {
					if info, sErr := os.Stat(resolved); sErr == nil && !info.IsDir() {
						leanExe = resolved
					}
				}
			}
			cancel()
		}
	}

	if lakeBin != "" && hasLakeArtifactsDir(lakeDir) {
		qCtx, cancel := context.WithTimeout(ctx, 15*time.Second)
		cmd := exec.CommandContext(qCtx, lakeBin, "env", "printenv", "LEAN_PATH")
		cmd.Dir = lakeDir
		cmd.Env = append(os.Environ(), "PATH="+basePath)
		if out, err := cmd.Output(); err == nil {
			if lp := strings.TrimSpace(string(out)); lp != "" {
				extraEnv = append(extraEnv, "LEAN_PATH="+lp)
			}
		}
		cancel()
	}

	if basePath != os.Getenv("PATH") {
		extraEnv = append(extraEnv, "PATH="+basePath)
	}
	return leanExe, extraEnv
}

func hasLakeConfig(dir string) bool {
	for _, name := range []string{"lakefile.toml", "lakefile.lean"} {
		if info, err := os.Stat(filepath.Join(dir, name)); err == nil && !info.IsDir() {
			return true
		}
	}
	return false
}

func hasPrebuiltOleans(lakeDir string, deps []lean.WorkspaceDep) bool {
	if len(deps) == 0 {
		return true
	}
	buildLibDir := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
	if info, err := os.Stat(buildLibDir); err != nil || !info.IsDir() {
		return false
	}
	for _, dep := range deps {
		modRel := filepath.FromSlash(strings.ReplaceAll(dep.Module, ".", "/")) + ".olean"
		if info, err := os.Stat(filepath.Join(buildLibDir, modRel)); err != nil || info.IsDir() {
			return false
		}
	}
	return true
}

func detectGitHeadCommit(dir string) string {
	gitBin := resolveToolchainBinary("GIT_BIN", "git")
	if gitBin == "" {
		return ""
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, gitBin, "-C", dir, "rev-parse", "HEAD")
	out, err := cmd.Output()
	if err != nil {
		return ""
	}
	sha := strings.ToLower(strings.TrimSpace(string(out)))
	if len(sha) == 40 {
		for _, r := range sha {
			if !((r >= '0' && r <= '9') || (r >= 'a' && r <= 'f')) {
				return ""
			}
		}
		return sha
	}
	return ""
}

type batchExtractorProc struct {
	lakeDir    string
	leanBin    string
	extBin     string
	scriptPath string
	extraEnv   []string

	cmd         *exec.Cmd
	stdin       io.WriteCloser
	stdoutPipe  io.Closer
	stdout      *bufio.Reader
	stderr      bytes.Buffer
	leanVersion string
	reqSeq      int
}

type errUnsupportedToolchain struct {
	msg string
}

func (e *errUnsupportedToolchain) Error() string { return e.msg }

func (p *batchExtractorProc) close() {
	if p.stdin != nil {
		_ = p.stdin.Close()
		p.stdin = nil
	}
	if p.stdoutPipe != nil {
		_ = p.stdoutPipe.Close()
		p.stdoutPipe = nil
	}
	if p.cmd != nil && p.cmd.Process != nil {
		_ = p.cmd.Process.Kill()
		_ = p.cmd.Wait()
	}
	p.cmd = nil
	p.stdout = nil
}

func (p *batchExtractorProc) ensureStarted(ctx context.Context) error {
	if p.cmd != nil && p.stdin != nil && p.stdout != nil {
		return nil
	}
	p.stderr.Reset()

	useDedicatedFD := runtime.GOOS != "windows"
	ipcOutArg := ""
	if useDedicatedFD {
		if runtime.GOOS == "linux" {
			ipcOutArg = "--ipc-out=/proc/self/fd/3"
		} else {
			ipcOutArg = "--ipc-out=/dev/fd/3"
		}
	}

	var cmd *exec.Cmd
	if p.extBin != "" {
		args := []string{"--mode=full"}
		if ipcOutArg != "" {
			args = append(args, ipcOutArg)
		}
		cmd = exec.CommandContext(ctx, p.extBin, args...)
		cmd.Dir = p.lakeDir
	} else {
		args := []string{"--run", p.scriptPath, "--mode=full"}
		if ipcOutArg != "" {
			args = append(args, ipcOutArg)
		}
		cmd = exec.CommandContext(ctx, p.leanBin, args...)
		cmd.Dir = p.lakeDir
	}

	if len(p.extraEnv) > 0 {
		cmd.Env = append(os.Environ(), p.extraEnv...)
	}

	stdinPipe, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	var stdoutPipe io.ReadCloser
	var ipcWrite *os.File
	if useDedicatedFD {
		rPipe, wPipe, pErr := os.Pipe()
		if pErr != nil {
			_ = stdinPipe.Close()
			return pErr
		}
		stdoutPipe = rPipe
		ipcWrite = wPipe
		cmd.ExtraFiles = []*os.File{ipcWrite}
		cmd.Stdout = &p.stderr
	} else {
		sPipe, sErr := cmd.StdoutPipe()
		if sErr != nil {
			_ = stdinPipe.Close()
			return sErr
		}
		stdoutPipe = sPipe
	}
	cmd.Stderr = &p.stderr

	if err := cmd.Start(); err != nil {
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		if ipcWrite != nil {
			_ = ipcWrite.Close()
		}
		return err
	}
	if ipcWrite != nil {
		_ = ipcWrite.Close()
	}

	reader := bufio.NewReaderSize(stdoutPipe, 8*1024*1024)
	type hsRes struct {
		ver string
		err error
	}
	hsCh := make(chan hsRes, 1)
	go func() {
		line, rErr := reader.ReadString('\n')
		if rErr != nil {
			hsCh <- hsRes{err: rErr}
			return
		}
		var hs struct {
			Ready       bool   `json:"ready"`
			LeanVersion string `json:"leanVersion"`
		}
		if uErr := json.Unmarshal([]byte(strings.TrimSpace(line)), &hs); uErr != nil || !hs.Ready {
			hsCh <- hsRes{err: fmt.Errorf("unexpected extractor handshake %q", strings.TrimSpace(line))}
			return
		}
		hsCh <- hsRes{ver: hs.LeanVersion}
	}()

	startTimeout := 45 * time.Second
	timer := time.NewTimer(startTimeout)
	defer timer.Stop()

	select {
	case res := <-hsCh:
		if res.err != nil {
			_ = stdinPipe.Close()
			_ = stdoutPipe.Close()
			_ = cmd.Process.Kill()
			_ = cmd.Wait()
			errText := strings.TrimSpace(p.stderr.String())
			if strings.Contains(errText, "ProofForestExtractor.lean:") && strings.Contains(errText, "error:") {
				return &errUnsupportedToolchain{
					msg: fmt.Sprintf("active Lean toolchain is incompatible with ProofForestExtractor.lean: %s", firstErrorLine(errText)),
				}
			}
			if errText != "" {
				return fmt.Errorf("failed to start Lean extractor: %w (%s)", res.err, firstErrorLine(errText))
			}
			return fmt.Errorf("failed to start Lean extractor: %w", res.err)
		}
		p.cmd = cmd
		p.stdin = stdinPipe
		p.stdoutPipe = stdoutPipe
		p.stdout = reader
		if res.ver != "" {
			p.leanVersion = res.ver
		}
		return nil
	case <-ctx.Done():
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return ctx.Err()
	case <-timer.C:
		_ = stdinPipe.Close()
		_ = stdoutPipe.Close()
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return errors.New("timed out waiting for Lean extractor handshake")
	}
}

func firstErrorLine(s string) string {
	for _, ln := range strings.Split(s, "\n") {
		trimmed := strings.TrimSpace(ln)
		if trimmed != "" {
			return trimmed
		}
	}
	return s
}

func (p *batchExtractorProc) elaborateFile(
	ctx context.Context,
	relPath string,
	cleanSrc string,
	res lean.WorkspaceResolution,
	usePrebuiltOleans bool,
	perFileTimeout time.Duration,
) (*prover.ProofForest, error) {
	for attempt := 0; attempt < 2; attempt++ {
		if err := p.ensureStarted(ctx); err != nil {
			return nil, err
		}
		p.reqSeq++
		reqID := p.reqSeq
		stdImps := res.StdlibImports
		deps := res.Deps
		if usePrebuiltOleans {
			stdImps = []lean.StdlibImport{}
			deps = []lean.WorkspaceDep{}
		} else {
			if stdImps == nil {
				stdImps = []lean.StdlibImport{}
			}
			if deps == nil {
				deps = []lean.WorkspaceDep{}
			}
		}
		reqObj := map[string]any{
			"id":            reqID,
			"module":        res.MainModule,
			"filename":      relPath,
			"source":        cleanSrc,
			"stdlibImports": stdImps,
			"deps":          deps,
		}
		if len(res.LeanOptions) > 0 {
			reqObj["leanOptions"] = res.LeanOptions
		}
		payload, err := json.Marshal(reqObj)
		if err != nil {
			return nil, err
		}
		payload = append(payload, '\n')

		if _, wErr := p.stdin.Write(payload); wErr != nil {
			p.close()
			if attempt == 0 && ctx.Err() == nil {
				continue
			}
			return nil, wErr
		}

		type readRes struct {
			line []byte
			err  error
		}
		ch := make(chan readRes, 1)
		rdr := p.stdout
		go func() {
			ln, rErr := rdr.ReadBytes('\n')
			ch <- readRes{line: ln, err: rErr}
		}()

		timeout := perFileTimeout
		if timeout <= 0 {
			timeout = DefaultPerFileTimeout
		}
		timer := time.NewTimer(timeout)
		select {
		case out := <-ch:
			timer.Stop()
			if out.err != nil {
				p.close()
				// `ProofForestExtractor.lean` exits cleanly with code 0 before an uncached header load once >=800 modules were pinned;
				// respawn once transparently on EOF so large multi-file repositories complete seamlessly.
				if attempt == 0 && errors.Is(out.err, io.EOF) && ctx.Err() == nil {
					continue
				}
				return nil, fmt.Errorf("extractor read failed on %s: %w", relPath, out.err)
			}
			var wire struct {
				ID     int                 `json:"id"`
				Error  string              `json:"error"`
				Forest *prover.ProofForest `json:"forest"`
			}
			if uErr := json.Unmarshal(bytes.TrimSpace(out.line), &wire); uErr != nil {
				return nil, fmt.Errorf("invalid extractor JSON on %s: %w", relPath, uErr)
			}
			if wire.Error != "" {
				return nil, fmt.Errorf("extractor error on %s: %s", relPath, wire.Error)
			}
			if wire.Forest == nil {
				return nil, fmt.Errorf("extractor returned empty forest on %s", relPath)
			}
			return lean.FinalizeRawLeanForest(relPath, cleanSrc, res.CycleDiagnostics, wire.Forest), nil
		case <-ctx.Done():
			timer.Stop()
			p.close()
			return nil, ctx.Err()
		case <-timer.C:
			p.close()
			return nil, fmt.Errorf("%w on %s (exceeded %s)", prover.ErrWorkerTimeout, relPath, timeout)
		}
	}
	return nil, fmt.Errorf("extractor subprocess terminated unexpectedly on %s", relPath)
}

func verdictSeverityRank(v string) int {
	switch v {
	case "error":
		return 4
	case "incomplete":
		return 3
	case "axiomatic":
		return 2
	case "verified":
		return 1
	default:
		return 0
	}
}

func worseVerdict(a, b string) string {
	if verdictSeverityRank(b) > verdictSeverityRank(a) {
		return b
	}
	return a
}

// Run executes headless batch Lean 4 verification according to `opts`, optionally writing the
// resulting pre-verified bundle to `opts.OutPath`, and returns the structured `Report`, process
// exit code (`ExitOK`, `ExitFailed`, `ExitUsageError`, or `ExitUnsupportedToolchain`), and any fatal I/O error.
func Run(ctx context.Context, opts Options) (*Report, int, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	t0 := time.Now()
	nowRFC3339 := t0.UTC().Format(time.RFC3339)

	proj, err := discoverProjectFiles(opts.ProjectDir, opts.Subdir)
	if err != nil {
		return nil, ExitUsageError, err
	}

	commit := strings.ToLower(strings.TrimSpace(opts.Commit))
	if commit == "" {
		commit = detectGitHeadCommit(proj.LakeDir)
	}
	repo := strings.TrimSpace(opts.Repo)

	report := &Report{
		Schema:        ReportSchemaVersion,
		Repo:          repo,
		Commit:        commit,
		Subdir:        proj.CleanSubdir,
		SrcDir:        proj.DetectedSrc,
		LeanToolchain: proj.LeanToolchain,
		FilesDigest:   proj.FilesDigest,
		VerifiedAt:    nowRFC3339,
	}

	if _, supported, reason := prover.CheckSupportedLeanToolchain(proj.LeanToolchain); !supported {
		report.Status = StatusUnsupportedToolchain
		report.Message = reason
		report.ElapsedMs = time.Since(t0).Milliseconds()
		if opts.OutPath != "" {
			if wErr := writeReportOutput(opts.OutPath, report, false); wErr != nil {
				return report, ExitUsageError, wErr
			}
		}
		return report, ExitUnsupportedToolchain, nil
	}

	extBin := prover.EnvString("PROOF_FOREST_EXTRACTOR_BIN")
	rawLeanBin := resolveToolchainBinary("LEAN_BIN", "lean")
	lakeBin := resolveToolchainBinary("LAKE_BIN", "lake")
	hasLakeArtifacts := hasLakeArtifactsDir(proj.LakeDir)

	resolvedLeanBin, extraEnv := resolveProjectLeanEnv(ctx, proj.LakeDir, lakeBin, rawLeanBin)
	// When `.lake` artifacts or an explicit `lean-toolchain` exist, run via `resolvedLeanBin` so `.olean` ABI matches the project toolchain.
	if hasLakeArtifacts || proj.LeanToolchain != "" {
		if resolvedLeanBin != "" {
			extBin = ""
		}
	}
	if extBin == "" && resolvedLeanBin == "" {
		return nil, ExitUsageError, errors.New("Lean 4 toolchain (`lean`) not found on PATH or ~/.elan/bin")
	}

	var scriptPath string
	if extBin == "" {
		var sErr error
		scriptPath, sErr = lean.EnsureVerifiedExtractorScript()
		if sErr != nil {
			return nil, ExitUsageError, fmt.Errorf("failed to prepare embedded extractor: %w", sErr)
		}
	}

	proc := &batchExtractorProc{
		lakeDir:    proj.LakeDir,
		leanBin:    resolvedLeanBin,
		extBin:     extBin,
		scriptPath: scriptPath,
		extraEnv:   extraEnv,
	}
	defer proc.close()

	if err := proc.ensureStarted(ctx); err != nil {
		var unsup *errUnsupportedToolchain
		if errors.As(err, &unsup) {
			report.Status = StatusUnsupportedToolchain
			report.Message = unsup.Error()
			report.ElapsedMs = time.Since(t0).Milliseconds()
			if opts.OutPath != "" {
				if wErr := writeReportOutput(opts.OutPath, report, false); wErr != nil {
					return report, ExitUsageError, wErr
				}
			}
			return report, ExitUnsupportedToolchain, nil
		}
		return nil, ExitUsageError, err
	}
	report.LeanVersion = proc.leanVersion
	// Also guard active Lean binary version when `lean-toolchain` file was absent.
	if proj.LeanToolchain == "" && proc.leanVersion != "" {
		if _, supported, reason := prover.CheckSupportedLeanToolchain(proc.leanVersion); !supported {
			report.Status = StatusUnsupportedToolchain
			report.Message = reason
			report.ElapsedMs = time.Since(t0).Milliseconds()
			if opts.OutPath != "" {
				if wErr := writeReportOutput(opts.OutPath, report, false); wErr != nil {
					return report, ExitUsageError, wErr
				}
			}
			return report, ExitUnsupportedToolchain, nil
		}
	}

	allowedAxSet := make(map[string]bool, len(opts.AllowedAxioms))
	for _, ax := range opts.AllowedAxioms {
		if cleanAx := strings.TrimSpace(ax); cleanAx != "" {
			allowedAxSet[cleanAx] = true
		}
	}

	keepForests := opts.IncludeForests || strings.TrimSpace(opts.OutPath) != ""
	overallVerdict := "verified"
	distinctAxiomsSet := map[string]bool{}
	hasDisallowedCustomAxiom := false

	report.Files = make([]FileRecord, 0, len(proj.SortedPaths))
	for _, relPath := range proj.SortedPaths {
		cleanSrc := proj.CleanFiles[relPath]
		res := lean.ResolveWorkspaceImports(relPath, cleanSrc, proj.CleanFiles)
		res.LeanOptions = proj.LeanOptions

		var forest *prover.ProofForest
		if len(res.CycleDiagnostics) > 0 {
			forest = lean.FinalizeRawLeanForest(relPath, cleanSrc, res.CycleDiagnostics, &prover.ProofForest{
				EngineMode:  "lean4-kernel",
				LeanVersion: proc.leanVersion,
			})
		} else {
			useOleans := hasLakeArtifacts && len(extraEnv) > 0 && hasPrebuiltOleans(proj.LakeDir, res.Deps)
			var elabErr error
			forest, elabErr = proc.elaborateFile(ctx, relPath, cleanSrc, res, useOleans, opts.PerFileTimeout)
			if elabErr != nil {
				if ctx.Err() != nil {
					return nil, ExitFailed, ctx.Err()
				}
				forest = lean.FinalizeRawLeanForest(relPath, cleanSrc, nil, &prover.ProofForest{
					EngineMode:  "lean4-kernel",
					LeanVersion: proc.leanVersion,
					Diagnostics: []prover.Diagnostic{{
						Line:     1,
						Column:   1,
						Severity: "error",
						Message:  elabErr.Error(),
					}},
				})
			}
		}
		if forest.EngineVersion == "" && forest.LeanVersion != "" {
			forest.EngineVersion = forest.LeanVersion
		}

		fileErrCount := 0
		for _, d := range forest.Diagnostics {
			if d.Severity == "error" {
				fileErrCount++
			}
		}
		fileVerdict := "verified"
		if fileErrCount > 0 {
			fileVerdict = "error"
		}

		decls := make([]DeclSummary, 0, len(forest.Trees))
		fileAxSet := map[string]bool{}
		for _, tr := range forest.Trees {
			report.Summary.TotalDeclarations++
			switch tr.Verdict {
			case "verified":
				report.Summary.VerifiedCount++
			case "axiomatic":
				report.Summary.AxiomaticCount++
			case "incomplete":
				report.Summary.IncompleteCount++
			case "error":
				report.Summary.ErrorDeclCount++
			}
			fileVerdict = worseVerdict(fileVerdict, tr.Verdict)
			for _, ax := range tr.UsedAxioms {
				fileAxSet[ax] = true
				distinctAxiomsSet[ax] = true
				if !allowedAxSet[ax] {
					hasDisallowedCustomAxiom = true
				}
			}
			decls = append(decls, DeclSummary{
				Name:          tr.Name,
				QualifiedName: tr.QualifiedName,
				DeclKind:      tr.DeclKind,
				Verdict:       tr.Verdict,
				UsedAxioms:    tr.UsedAxioms,
				StartLine:     tr.StartLine,
				EndLine:       tr.EndLine,
			})
		}

		if fileErrCount > 0 || fileVerdict == "error" {
			report.Summary.FilesWithErrors++
		}
		overallVerdict = worseVerdict(overallVerdict, fileVerdict)

		var fileAxioms []string
		if len(fileAxSet) > 0 {
			fileAxioms = make([]string, 0, len(fileAxSet))
			for ax := range fileAxSet {
				fileAxioms = append(fileAxioms, ax)
			}
			sort.Strings(fileAxioms)
		}

		rec := FileRecord{
			Path:         relPath,
			Module:       res.MainModule,
			SourceHash:   prover.ComputeSourceHash(cleanSrc),
			Verdict:      fileVerdict,
			ErrorCount:   fileErrCount,
			Declarations: decls,
			UsedAxioms:   fileAxioms,
		}
		if keepForests {
			rec.Forest = forest
		}
		report.Files = append(report.Files, rec)
	}

	report.Summary.TotalFiles = len(report.Files)
	if len(distinctAxiomsSet) > 0 {
		axs := make([]string, 0, len(distinctAxiomsSet))
		for ax := range distinctAxiomsSet {
			axs = append(axs, ax)
		}
		sort.Strings(axs)
		report.Summary.DistinctUsedAxioms = axs
	}

	report.Verdict = overallVerdict
	report.ElapsedMs = time.Since(t0).Milliseconds()

	var failReasons []string
	if report.Summary.FilesWithErrors > 0 || report.Summary.ErrorDeclCount > 0 {
		failReasons = append(failReasons, fmt.Sprintf("%d file(s) with kernel/elaboration errors", report.Summary.FilesWithErrors))
	}
	if opts.FailOnSorry && report.Summary.IncompleteCount > 0 {
		failReasons = append(failReasons, fmt.Sprintf("%d incomplete declaration(s) using sorry/open goals (--fail-on-sorry)", report.Summary.IncompleteCount))
	}
	if opts.FailOnCustomAxioms && hasDisallowedCustomAxiom {
		failReasons = append(failReasons, fmt.Sprintf("custom axioms detected (%s) (--fail-on-custom-axioms)", strings.Join(report.Summary.DistinctUsedAxioms, ", ")))
	}

	exitCode := ExitOK
	if len(failReasons) > 0 {
		report.Status = StatusFailed
		report.Message = strings.Join(failReasons, "; ")
		exitCode = ExitFailed
	} else {
		report.Status = StatusPassed
	}

	if opts.OutPath != "" {
		if wErr := writeReportOutput(opts.OutPath, report, opts.IncludeForests); wErr != nil {
			return report, ExitUsageError, wErr
		}
	}

	return report, exitCode, nil
}

func forestArtifactRelPath(normRelPath string) string {
	sum := sha256.Sum256([]byte(normRelPath))
	return "forests/" + hex.EncodeToString(sum[:]) + ".json"
}

func atomicWriteBytes(destPath string, data []byte) error {
	dir := filepath.Dir(destPath)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	tmp, err := os.CreateTemp(dir, ".pf-verify-*.tmp")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		_ = os.Remove(tmpName)
		return err
	}
	if err := tmp.Close(); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	if err := os.Chmod(tmpName, 0o644); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	if err := os.Rename(tmpName, destPath); err != nil {
		_ = os.Remove(tmpName)
		return err
	}
	return nil
}

func writeReportOutput(outPath string, report *Report, retainInlineForests bool) error {
	cleanOut := strings.TrimSpace(outPath)
	if cleanOut == "" {
		return nil
	}
	if strings.HasSuffix(strings.ToLower(cleanOut), ".json") {
		raw, err := json.MarshalIndent(report, "", "  ")
		if err != nil {
			return err
		}
		raw = append(raw, '\n')
		return atomicWriteBytes(cleanOut, raw)
	}

	// Directory bundle output: `<outDir>/manifest.json` + `<outDir>/forests/<sha256(path)>.json`.
	if err := os.MkdirAll(filepath.Join(cleanOut, "forests"), 0o755); err != nil {
		return err
	}
	manifestCopy := *report
	manifestFiles := make([]FileRecord, len(report.Files))
	copy(manifestFiles, report.Files)
	for i := range manifestFiles {
		if manifestFiles[i].Forest != nil {
			relArt := forestArtifactRelPath(manifestFiles[i].Path)
			fBytes, mErr := json.Marshal(manifestFiles[i].Forest)
			if mErr != nil {
				return mErr
			}
			if wErr := atomicWriteBytes(filepath.Join(cleanOut, filepath.FromSlash(relArt)), fBytes); wErr != nil {
				return wErr
			}
			manifestFiles[i].ForestFile = relArt
			report.Files[i].ForestFile = relArt
			manifestFiles[i].Forest = nil
			if !retainInlineForests {
				report.Files[i].Forest = nil
			}
		}
	}
	manifestCopy.Files = manifestFiles
	mBytes, err := json.MarshalIndent(&manifestCopy, "", "  ")
	if err != nil {
		return err
	}
	mBytes = append(mBytes, '\n')
	return atomicWriteBytes(filepath.Join(cleanOut, "manifest.json"), mBytes)
}

// RunCLI parses `proof-forest verify` flags from `args`, executes batch verification, writes human
// or JSON output to `stdout`/`stderr`, and returns the process exit code.
func RunCLI(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("proof-forest verify", flag.ContinueOnError)
	fs.SetOutput(stderr)

	dirFlag := fs.String("dir", "", "Optional subdirectory scope within the project (mirrors ?gh=owner/repo&dir=...)")
	outFlag := fs.String("out", "", "Write verification bundle to a directory (manifest.json + forests/) or .json file")
	jsonFlag := fs.Bool("json", false, "Print machine-readable JSON verification report to stdout")
	failSorry := fs.Bool("fail-on-sorry", false, "Exit with code 1 if any theorem/lemma/example uses sorry or leaves open goals")
	failAxioms := fs.Bool("fail-on-custom-axioms", false, "Exit with code 1 if any theorem/lemma/example depends on non-standard custom axioms")
	allowAxioms := fs.String("allow-axioms", "", "Comma-separated custom axiom names permitted with -fail-on-custom-axioms")
	repoFlag := fs.String("repo", "", "Optional repository identifier (e.g. owner/repo) recorded in bundle metadata")
	commitFlag := fs.String("commit", "", "Optional 40-char Git commit SHA recorded in bundle metadata (auto-detected from Git HEAD when omitted)")
	timeoutFlag := fs.Duration("timeout", DefaultPerFileTimeout, "Per-file Lean 4 kernel verification timeout")
	includeForests := fs.Bool("include-forests", false, "Include full ProofForest payloads in -json stdout output")

	fs.Usage = func() {
		fmt.Fprintf(stderr, "Usage: proof-forest verify [options] [project-dir-or-file]\n\n")
		fmt.Fprintf(stderr, "Headless Lean 4 kernel proof verifier & derivation-forest bundle generator.\n")
		fmt.Fprintf(stderr, "Exit codes: 0 = passed, 1 = verification failed, 2 = usage/IO error, 3 = unsupported_toolchain (requires Lean %d.%d+).\n\n",
			prover.MinSupportedLeanMajor, prover.MinSupportedLeanMinor)
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return ExitOK
		}
		return ExitUsageError
	}
	if fs.NArg() > 1 {
		fmt.Fprintf(stderr, "error: expected at most 1 project directory or .lean file argument, got %d\n", fs.NArg())
		return ExitUsageError
	}
	projectTarget := "."
	if fs.NArg() == 1 {
		projectTarget = fs.Arg(0)
	}

	var allowedList []string
	for _, item := range strings.Split(*allowAxioms, ",") {
		if trimmed := strings.TrimSpace(item); trimmed != "" {
			allowedList = append(allowedList, trimmed)
		}
	}

	rep, code, err := Run(ctx, Options{
		ProjectDir:         projectTarget,
		Subdir:             *dirFlag,
		OutPath:            *outFlag,
		Repo:               *repoFlag,
		Commit:             *commitFlag,
		FailOnSorry:        *failSorry,
		FailOnCustomAxioms: *failAxioms,
		AllowedAxioms:      allowedList,
		PerFileTimeout:     *timeoutFlag,
		IncludeForests:     *includeForests,
	})
	if err != nil {
		if *jsonFlag {
			errObj := map[string]any{
				"schema":  ReportSchemaVersion,
				"status":  "error",
				"message": err.Error(),
			}
			enc := json.NewEncoder(stdout)
			enc.SetIndent("", "  ")
			_ = enc.Encode(errObj)
		} else {
			fmt.Fprintf(stderr, "proof-forest verify: %v\n", err)
		}
		return code
	}

	if *jsonFlag {
		outRep := *rep
		if !*includeForests && len(outRep.Files) > 0 {
			stripped := make([]FileRecord, len(outRep.Files))
			copy(stripped, outRep.Files)
			for i := range stripped {
				stripped[i].Forest = nil
			}
			outRep.Files = stripped
		}
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(&outRep)
		return code
	}

	printHumanSummary(stdout, rep, *outFlag)
	return code
}

func printHumanSummary(w io.Writer, rep *Report, outPath string) {
	if rep.Status == StatusUnsupportedToolchain {
		fmt.Fprintf(w, "SKIP [unsupported_toolchain] %s\n", rep.Message)
		return
	}
	toolchainLabel := rep.LeanVersion
	if rep.LeanToolchain != "" {
		if toolchainLabel != "" {
			toolchainLabel = fmt.Sprintf("%s (%s)", toolchainLabel, rep.LeanToolchain)
		} else {
			toolchainLabel = rep.LeanToolchain
		}
	}
	fmt.Fprintf(w, "Proof Forest Verify — %s [%s] (%dms)\n", strings.ToUpper(rep.Status), rep.Verdict, rep.ElapsedMs)
	if toolchainLabel != "" {
		fmt.Fprintf(w, "  Toolchain    : %s\n", toolchainLabel)
	}
	fmt.Fprintf(w, "  Files Digest : %s\n", rep.FilesDigest)
	fmt.Fprintf(w, "  Declarations : %d total (%d verified, %d axiomatic, %d incomplete, %d error) across %d file(s)\n",
		rep.Summary.TotalDeclarations,
		rep.Summary.VerifiedCount,
		rep.Summary.AxiomaticCount,
		rep.Summary.IncompleteCount,
		rep.Summary.ErrorDeclCount,
		rep.Summary.TotalFiles,
	)
	if len(rep.Summary.DistinctUsedAxioms) > 0 {
		fmt.Fprintf(w, "  Used Axioms  : %s\n", strings.Join(rep.Summary.DistinctUsedAxioms, ", "))
	}
	for _, f := range rep.Files {
		fmt.Fprintf(w, "  - %-36s  [%s] (%d decls)\n", f.Path, f.Verdict, len(f.Declarations))
	}
	if strings.TrimSpace(outPath) != "" {
		fmt.Fprintf(w, "  Bundle Out   : %s\n", outPath)
	}
	if rep.Message != "" {
		fmt.Fprintf(w, "  Gate Failure : %s\n", rep.Message)
	}
}
