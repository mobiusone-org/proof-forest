// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package prover

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"
)

const (
	// MinSupportedLeanMajor and MinSupportedLeanMinor define the forward-tracking Lean 4 generation
	// supported by the embedded ProofForestExtractor.lean InfoTree kernel interface (`Lean 4.36.0+`).
	MinSupportedLeanMajor = 4
	MinSupportedLeanMinor = 36
)

var (
	lakeTomlSrcDirPattern = regexp.MustCompile(`(?m)^\s*srcDir\s*=\s*"([^"\r\n]+)"`)
	lakeLeanSrcDirPattern = regexp.MustCompile(`(?m)\bsrcDir\s*:=\s*(?:⟨\s*)?"([^"\r\n]+)"`)
	lakeLeanOptPairRe     = regexp.MustCompile("⟨\\s*`([A-Za-z0-9_.]+)\\s*,\\s*(?:\\.ofBool\\s+|\\.ofNat\\s+|\\.ofString\\s+)?(true|false|[0-9]+|\"[^\"\\r\\n]*\")\\s*⟩")
	leanToolchainSemverRe = regexp.MustCompile(`(?:^|[^0-9.])v?(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?(?:$|[^0-9.])`)
)

// LakeOptionEntry represents a single static `leanOptions` key-value override parsed from `lakefile.toml`
// or `lakefile.lean` without executing arbitrary Lake configuration code.
type LakeOptionEntry struct {
	Name    string  `json:"name"`
	BoolVal *bool   `json:"boolVal,omitempty"`
	NatVal  *uint64 `json:"natVal,omitempty"`
	StrVal  *string `json:"strVal,omitempty"`
}

// LakeProjectMetadata holds static project settings extracted from `lakefile.toml` / `lakefile.lean`.
type LakeProjectMetadata struct {
	SrcDir      string
	LeanOptions []LakeOptionEntry
}

// ScopedSourceFile represents a relative source/sidecar path and content entry prior to Lake `srcDir` / `subdir` stripping.
type ScopedSourceFile struct {
	Path    string
	Content string
}

// CleanRelativeSubdir validates and normalizes a relative subdirectory path (rejecting `..`, hidden
// dot-prefixed segments, control characters, and colons), returning `""` for root / `"."`.
func CleanRelativeSubdir(raw string) (string, error) {
	trimmed := strings.TrimSpace(strings.ReplaceAll(raw, "\\", "/"))
	trimmed = strings.Trim(trimmed, "/")
	if trimmed == "" || trimmed == "." {
		return "", nil
	}
	parts := strings.Split(trimmed, "/")
	out := make([]string, 0, len(parts))
	for _, seg := range parts {
		seg = strings.TrimSpace(seg)
		if seg == "" || seg == "." {
			continue
		}
		if seg == ".." || strings.HasPrefix(seg, ".") {
			return "", fmt.Errorf("invalid subdirectory path %q", raw)
		}
		for _, r := range seg {
			if r < 0x20 || r == 0x7f || r == ':' {
				return "", fmt.Errorf("invalid character in subdirectory path %q", raw)
			}
		}
		out = append(out, seg)
	}
	return strings.Join(out, "/"), nil
}

func cleanLakeRelativeSubdir(raw string) string {
	clean, err := CleanRelativeSubdir(raw)
	if err != nil {
		return ""
	}
	return clean
}

// LeanPathToModuleName converts a workspace-relative `.lean` path (e.g. `TypeSafety/Syntax.lean`)
// into its hierarchical Lean 4 module name (`TypeSafety.Syntax`), returning `"Scratchpad"` when empty.
func LeanPathToModuleName(relPath string) string {
	s := strings.TrimSpace(strings.ReplaceAll(relPath, "\\", "/"))
	s = strings.TrimLeft(s, "/")
	if strings.HasSuffix(strings.ToLower(s), ".lean") {
		s = s[:len(s)-len(".lean")]
	}
	segs := strings.Split(s, "/")
	out := make([]string, 0, len(segs))
	for _, seg := range segs {
		seg = strings.TrimSpace(seg)
		if seg != "" && seg != "." {
			out = append(out, seg)
		}
	}
	if len(out) == 0 {
		return "Scratchpad"
	}
	return strings.Join(out, ".")
}

func stripUnreferencedSrcDirFiles(files []ScopedSourceFile, srcDir string) []ScopedSourceFile {
	if srcDir == "" || len(files) == 0 {
		return files
	}
	srcPfx := srcDir + "/"
	topSrcSeg := strings.SplitN(srcDir, "/", 2)[0]
	for _, rf := range files {
		if !strings.HasPrefix(rf.Path, srcPfx) {
			return files
		}
		if SourceReferencesRootModule(rf.Path, rf.Content, topSrcSeg) {
			return files
		}
	}
	for i := range files {
		files[i].Path = strings.TrimPrefix(files[i].Path, srcPfx)
	}
	return files
}

// NormalizeScopedLakePaths applies the canonical Lake `srcDir` and subdirectory prefix stripping rules
// shared by `?gh=owner/repo` snapshot extraction and `proof-forest verify` so module names and
// `ComputeSourceMapFilesDigest` stay byte-for-byte identical across CLI and server paths.
func NormalizeScopedLakePaths(
	files []ScopedSourceFile,
	selectedPrefix string,
	cleanSubdir string,
	rootSrcDir string,
	subSrcDir string,
	hasSubProjectMeta bool,
) ([]ScopedSourceFile, string) {
	detectedSrc := rootSrcDir
	if hasSubProjectMeta && selectedPrefix != "" {
		detectedSrc = subSrcDir
		for i := range files {
			files[i].Path = strings.TrimPrefix(files[i].Path, selectedPrefix)
		}
	} else {
		files = stripUnreferencedSrcDirFiles(files, detectedSrc)
		if cleanSubdir != "" {
			remSubdir := cleanSubdir
			if detectedSrc != "" && strings.HasPrefix(remSubdir, detectedSrc+"/") {
				remSubdir = strings.TrimPrefix(remSubdir, detectedSrc+"/")
			} else if remSubdir == detectedSrc {
				remSubdir = ""
			}
			for remSubdir != "" {
				segs := strings.SplitN(remSubdir, "/", 2)
				head := segs[0]
				headPfx := head + "/"
				allHaveHead := true
				refsHead := false
				for _, rf := range files {
					if !strings.HasPrefix(rf.Path, headPfx) {
						allHaveHead = false
						break
					}
					if SourceReferencesRootModule(rf.Path, rf.Content, head) {
						refsHead = true
						break
					}
				}
				if !allHaveHead || refsHead {
					break
				}
				for i := range files {
					files[i].Path = strings.TrimPrefix(files[i].Path, headPfx)
				}
				if len(segs) == 2 {
					remSubdir = segs[1]
				} else {
					remSubdir = ""
				}
			}
		}
	}
	if subSrcDir != "" {
		detectedSrc = subSrcDir
		files = stripUnreferencedSrcDirFiles(files, subSrcDir)
	}
	return files, detectedSrc
}

// SanitizeLakeOptions validates, deduplicates, and bounds client- or disk-supplied `LakeOptionEntry` items.
func SanitizeLakeOptions(in []LakeOptionEntry) []LakeOptionEntry {
	if len(in) == 0 {
		return nil
	}
	const maxLakeOptions = 64
	const maxStrOptionBytes = 256
	out := make([]LakeOptionEntry, 0, len(in))
	idxByName := make(map[string]int, len(in))
	for _, raw := range in {
		normName := normalizeLeanOptionKey(raw.Name)
		if normName == "" {
			continue
		}
		var clean LakeOptionEntry
		clean.Name = normName
		switch {
		case raw.BoolVal != nil:
			v := *raw.BoolVal
			clean.BoolVal = &v
		case raw.NatVal != nil:
			v := *raw.NatVal
			clean.NatVal = &v
		case raw.StrVal != nil:
			s := strings.TrimSpace(*raw.StrVal)
			if len(s) > maxStrOptionBytes {
				continue
			}
			clean.StrVal = &s
		default:
			continue
		}
		if prev, exists := idxByName[normName]; exists {
			out[prev] = clean
			continue
		}
		if len(out) >= maxLakeOptions {
			break
		}
		idxByName[normName] = len(out)
		out = append(out, clean)
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

func stripTomlLineComment(line string) string {
	inQuotes := false
	escaped := false
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if escaped {
			escaped = false
			continue
		}
		if ch == '\\' && inQuotes {
			escaped = true
			continue
		}
		if ch == '"' {
			inQuotes = !inQuotes
			continue
		}
		if ch == '#' && !inQuotes {
			return line[:i]
		}
	}
	return line
}

func normalizeLeanOptionKey(raw string) string {
	k := strings.TrimSpace(raw)
	if len(k) >= 2 && ((k[0] == '"' && k[len(k)-1] == '"') || (k[0] == '\'' && k[len(k)-1] == '\'')) {
		k = strings.TrimSpace(k[1 : len(k)-1])
	}
	// Lake supports `weak.<opt>` prefix for options that may not be registered yet; Lean's option map
	// accepts either or the underlying option name, but stripping `weak.` ensures built-in options like
	// `weak.autoImplicit` or `weak.linter.*` apply cleanly before linter registration.
	k = strings.TrimPrefix(k, "weak.")
	if k == "" {
		return ""
	}
	for _, r := range k {
		if !((r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' || r == '.') {
			return ""
		}
	}
	return k
}

func parseLakeOptionScalar(key, rawVal string) (LakeOptionEntry, bool) {
	normKey := normalizeLeanOptionKey(key)
	if normKey == "" {
		return LakeOptionEntry{}, false
	}
	val := strings.TrimSpace(rawVal)
	if val == "true" || val == "false" {
		b := val == "true"
		return LakeOptionEntry{Name: normKey, BoolVal: &b}, true
	}
	if len(val) >= 2 && val[0] == '"' && val[len(val)-1] == '"' {
		s, err := strconv.Unquote(val)
		if err != nil {
			s = val[1 : len(val)-1]
		}
		return LakeOptionEntry{Name: normKey, StrVal: &s}, true
	}
	if n, err := strconv.ParseUint(val, 10, 64); err == nil {
		return LakeOptionEntry{Name: normKey, NatVal: &n}, true
	}
	return LakeOptionEntry{}, false
}

func splitInlineTomlAssignments(inner string) []string {
	var parts []string
	start := 0
	inQuotes := false
	escaped := false
	for i := 0; i < len(inner); i++ {
		ch := inner[i]
		if escaped {
			escaped = false
			continue
		}
		if ch == '\\' && inQuotes {
			escaped = true
			continue
		}
		if ch == '"' {
			inQuotes = !inQuotes
			continue
		}
		if ch == ',' && !inQuotes {
			parts = append(parts, inner[start:i])
			start = i + 1
		}
	}
	if start <= len(inner) {
		parts = append(parts, inner[start:])
	}
	return parts
}

func parseTomlLeanOptions(lakeToml string, upsert func(LakeOptionEntry)) {
	if strings.TrimSpace(lakeToml) == "" {
		return
	}
	inLeanOptionsSection := false
	sectionKeyPrefix := ""

	for _, rawLine := range strings.Split(lakeToml, "\n") {
		line := strings.TrimSpace(stripTomlLineComment(rawLine))
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "[") && strings.HasSuffix(line, "]") {
			hdr := strings.TrimSpace(strings.Trim(line, "[]"))
			switch {
			case hdr == "leanOptions":
				inLeanOptionsSection = true
				sectionKeyPrefix = ""
			case strings.HasPrefix(hdr, "leanOptions."):
				inLeanOptionsSection = true
				sectionKeyPrefix = strings.TrimSpace(strings.TrimPrefix(hdr, "leanOptions."))
			default:
				inLeanOptionsSection = false
				sectionKeyPrefix = ""
			}
			continue
		}

		eq := strings.IndexByte(line, '=')
		if eq <= 0 {
			continue
		}
		lhs := strings.TrimSpace(line[:eq])
		rhs := strings.TrimSpace(line[eq+1:])

		if !inLeanOptionsSection && lhs == "leanOptions" && strings.HasPrefix(rhs, "{") && strings.HasSuffix(rhs, "}") {
			inner := strings.TrimSpace(rhs[1 : len(rhs)-1])
			for _, item := range splitInlineTomlAssignments(inner) {
				subEq := strings.IndexByte(item, '=')
				if subEq <= 0 {
					continue
				}
				if ent, ok := parseLakeOptionScalar(item[:subEq], item[subEq+1:]); ok {
					upsert(ent)
				}
			}
			continue
		}

		if inLeanOptionsSection {
			fullKey := lhs
			if sectionKeyPrefix != "" {
				fullKey = sectionKeyPrefix + "." + normalizeLeanOptionKey(lhs)
			}
			if ent, ok := parseLakeOptionScalar(fullKey, rhs); ok {
				upsert(ent)
			}
		}
	}
}

func parseLeanDslOptions(lakeLean string, upsert func(LakeOptionEntry)) {
	if strings.TrimSpace(lakeLean) == "" {
		return
	}
	stripped := StripCommentsForScan("lakefile.lean", lakeLean)
	for _, m := range lakeLeanOptPairRe.FindAllStringSubmatch(stripped, -1) {
		if len(m) == 3 {
			if ent, ok := parseLakeOptionScalar(m[1], m[2]); ok {
				upsert(ent)
			}
		}
	}
}

// ParseLakeProjectMetadata statically extracts `srcDir` and `leanOptions` from `lakefile.toml` and/or
// `lakefile.lean` (giving `lakefile.toml` precedence for `srcDir` when both are provided).
func ParseLakeProjectMetadata(lakeToml, lakeLean string) LakeProjectMetadata {
	var meta LakeProjectMetadata
	for _, match := range [][]string{
		lakeTomlSrcDirPattern.FindStringSubmatch(lakeToml),
		lakeLeanSrcDirPattern.FindStringSubmatch(lakeLean),
	} {
		if len(match) == 2 {
			if clean := cleanLakeRelativeSubdir(match[1]); clean != "" {
				meta.SrcDir = clean
				break
			}
		}
	}

	idxByName := map[string]int{}
	upsert := func(ent LakeOptionEntry) {
		if prevIdx, exists := idxByName[ent.Name]; exists {
			meta.LeanOptions[prevIdx] = ent
			return
		}
		idxByName[ent.Name] = len(meta.LeanOptions)
		meta.LeanOptions = append(meta.LeanOptions, ent)
	}
	parseLeanDslOptions(lakeLean, upsert)
	parseTomlLeanOptions(lakeToml, upsert)
	return meta
}

// CheckSupportedLeanToolchain checks whether a `lean-toolchain` string falls within the forward-tracking
// Lean 4 generation supported by Proof Forest's headless InfoTree kernel extractor (`Lean 4.36.0+`).
// An empty `rawToolchain` returns `supported == true` (deferring to the active local Lean binary).
func CheckSupportedLeanToolchain(rawToolchain string) (versionTag string, supported bool, reason string) {
	trimmed := strings.TrimSpace(rawToolchain)
	if trimmed == "" {
		return "", true, ""
	}
	lower := strings.ToLower(trimmed)
	if strings.Contains(lower, "lean:3.") || strings.HasPrefix(lower, "3.") || strings.HasPrefix(lower, "v3.") {
		return trimmed, false, fmt.Sprintf("lean-toolchain %q targets Lean 3; Lean %d.%d.0 or newer is required", trimmed, MinSupportedLeanMajor, MinSupportedLeanMinor)
	}
	m := leanToolchainSemverRe.FindStringSubmatch(trimmed)
	if len(m) < 4 {
		// Non-SemVer channel (e.g. `leanprover/lean4:nightly-2026-12-01` or `leanprover/lean4:stable`):
		// allow attempting verification and classify handshake failures dynamically if incompatible.
		return trimmed, true, ""
	}
	maj, err1 := strconv.Atoi(m[1])
	min, err2 := strconv.Atoi(m[2])
	pat, err3 := strconv.Atoi(m[3])
	if err1 != nil || err2 != nil || err3 != nil {
		return trimmed, true, ""
	}
	tag := fmt.Sprintf("%d.%d.%d", maj, min, pat)
	if len(m) >= 5 && m[4] != "" {
		tag += "-rc" + m[4]
	}
	if maj != MinSupportedLeanMajor || min < MinSupportedLeanMinor {
		return tag, false, fmt.Sprintf("lean-toolchain %q targets Lean %s; Proof Forest requires Lean %d.%d.0 or newer", trimmed, tag, MinSupportedLeanMajor, MinSupportedLeanMinor)
	}
	return tag, true, ""
}
