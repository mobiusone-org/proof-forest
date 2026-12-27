// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Package buildinfo exposes Proof Forest version, VCS revision, license, and
// AGPL-3.0 Section 13 source-repository metadata injected at build time or
// discovered from Go's embedded runtime/debug.BuildInfo.
package buildinfo

import (
	"errors"
	"fmt"
	"net/url"
	"regexp"
	"runtime/debug"
	"strings"
)

const (
	// DefaultRepositoryURL is the canonical upstream Proof Forest source repository.
	DefaultRepositoryURL = "https://github.com/mobiusone-org/proof-forest"

	// License is the SPDX license expression covering Proof Forest binaries and web application.
	License = "AGPL-3.0-or-later"
)

// Linker-injectable build metadata (`go build -ldflags "-X github.com/mobiusone-org/proof-forest/internal/buildinfo.Version=..."`).
var (
	Version   string
	Revision  string
	SourceURL string
)

var (
	// Matches Go module pseudo-versions such as v0.0.0-20261227030910-e64a98e28253 or v0.1.1-0.20261227030910-e64a98e28253.
	pseudoVersionRe = regexp.MustCompile(`^v\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?-\d{14}-[0-9a-fA-F]{12,64}(?:\+incompatible)?$`)
	// Matches git-describe intermediate outputs such as v0.1.0-3-gf477284.
	gitDescribeStepRe = regexp.MustCompile(`-\d+-g[0-9a-fA-F]{7,64}$`)
	// Matches clean SHA-1 (40-char), SHA-256 (64-char), or abbreviated (>=7-char) hex commit hashes.
	hexRevisionRe = regexp.MustCompile(`^[0-9a-fA-F]{7,64}$`)
	// Matches safe SemVer release tags suitable for `/tree/<tag>` links (e.g., v0.1.0, v0.1.0-rc.1).
	releaseTagRe = regexp.MustCompile(`^v\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$`)
)

// Info represents resolved build and source-distribution metadata.
type Info struct {
	Version   string
	Revision  string
	Modified  bool
	SourceURL string
	License   string
}

// ValidateSourceURL validates an optional operator-configured source repository URL
// (from `-source-url`, `PROOF_FOREST_SOURCE_URL`, or `proofforest.WithSourceURL`).
// Empty input returns ("", nil) so callers fall back to DefaultRepositoryURL resolution.
func ValidateSourceURL(raw string) (string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return "", nil
	}
	if len(trimmed) > 2048 {
		return "", errors.New("source URL exceeds 2048 characters")
	}
	for _, r := range trimmed {
		if r <= 0x20 || r == 0x7f {
			return "", errors.New("source URL must not contain whitespace or control characters")
		}
	}
	u, err := url.Parse(trimmed)
	if err != nil {
		return "", fmt.Errorf("invalid source URL: %w", err)
	}
	scheme := strings.ToLower(u.Scheme)
	if scheme != "https" && scheme != "http" {
		return "", fmt.Errorf("source URL must use https:// or http:// scheme, got %q", u.Scheme)
	}
	if u.Host == "" {
		return "", errors.New("source URL must include a host")
	}
	if u.User != nil {
		return "", errors.New("source URL must not embed user credentials")
	}
	return trimmed, nil
}

// Current resolves build metadata using linker-injected variables, Go runtime BuildInfo,
// and an optional runtime source URL override.
func Current(runtimeSourceOverride string) Info {
	var biMainVer string
	var vcsRev string
	var vcsMod bool
	if bi, ok := debug.ReadBuildInfo(); ok && bi != nil {
		biMainVer = bi.Main.Version
		for _, s := range bi.Settings {
			switch s.Key {
			case "vcs.revision":
				vcsRev = s.Value
			case "vcs.modified":
				vcsMod = s.Value == "true"
			}
		}
	}
	return Resolve(Inputs{
		LdVersion:             Version,
		LdRevision:            Revision,
		LdSourceURL:           SourceURL,
		RuntimeSourceOverride: runtimeSourceOverride,
		ModuleVersion:         biMainVer,
		VCSRevision:           vcsRev,
		VCSModified:           vcsMod,
	})
}

// Inputs groups raw build metadata sources for deterministic testing via Resolve.
type Inputs struct {
	LdVersion             string
	LdRevision            string
	LdSourceURL           string
	RuntimeSourceOverride string
	ModuleVersion         string
	VCSRevision           string
	VCSModified           bool
}

// Resolve computes canonical Info from explicit linker, runtime, and VCS inputs.
func Resolve(in Inputs) Info {
	ver := normalizeVersion(in.LdVersion, in.ModuleVersion)
	rev, mod := normalizeRevision(in.LdRevision, in.VCSRevision, in.VCSModified)
	if mod && strings.HasSuffix(ver, "-dirty") && rev != "" {
		// Avoid duplicating `-dirty` in both Version and Revision when git describe --dirty was passed without a tag.
		baseVer := strings.TrimSuffix(ver, "-dirty")
		if hexRevisionRe.MatchString(baseVer) {
			ver = "dev"
		}
	}

	explicitURL := ""
	if v, err := ValidateSourceURL(in.RuntimeSourceOverride); err == nil && v != "" {
		explicitURL = v
	} else if v, err := ValidateSourceURL(in.LdSourceURL); err == nil && v != "" {
		explicitURL = v
	}

	srcURL := ResolveSourceURL(explicitURL, ver, rev, mod)
	displayRev := rev
	if mod && displayRev != "" && !strings.HasSuffix(displayRev, "-dirty") {
		displayRev += "-dirty"
	}

	return Info{
		Version:   ver,
		Revision:  displayRev,
		Modified:  mod,
		SourceURL: srcURL,
		License:   License,
	}
}

func normalizeVersion(ldVer, modVer string) string {
	v := strings.TrimSpace(ldVer)
	if v != "" && v != "dev" && v != "(devel)" {
		vClean := strings.TrimSuffix(strings.TrimSuffix(v, "-dirty"), "+dirty")
		if hexRevisionRe.MatchString(vClean) {
			// `git describe --tags --always` on an untagged repo returns a raw commit hash; keep Version="dev".
			return "dev"
		}
		return v
	}
	mv := strings.TrimSpace(modVer)
	if mv != "" && mv != "(devel)" && !pseudoVersionRe.MatchString(mv) {
		mvClean := strings.TrimSuffix(mv, "+dirty")
		if !pseudoVersionRe.MatchString(mvClean) {
			return mvClean
		}
	}
	return "dev"
}

func normalizeRevision(ldRev, vcsRev string, vcsMod bool) (cleanRev string, modified bool) {
	raw := strings.TrimSpace(ldRev)
	mod := false
	if raw == "" {
		raw = strings.TrimSpace(vcsRev)
		mod = vcsMod
	}
	for _, suffix := range []string{"-dirty", "+dirty"} {
		if strings.HasSuffix(raw, suffix) {
			raw = strings.TrimSpace(strings.TrimSuffix(raw, suffix))
			mod = true
		}
	}
	if hexRevisionRe.MatchString(raw) {
		raw = strings.ToLower(raw)
	}
	return raw, mod
}

// ResolveSourceURL determines the public source URL advertised in `/api/status`, `-version`, and the UI.
// When no explicit override URL is configured, clean tagged releases point to `/tree/<tag>`, clean untagged
// commits point to `/tree/<revision>` (supporting both 40-char SHA-1 and 64-char SHA-256 commits), and dirty
// or unknown builds point to DefaultRepositoryURL rather than a broken commit link.
func ResolveSourceURL(explicitURL, version, cleanRevision string, modified bool) string {
	if trimmed := strings.TrimSpace(explicitURL); trimmed != "" {
		return trimmed
	}
	base := strings.TrimRight(DefaultRepositoryURL, "/")
	if modified {
		return base
	}
	if releaseTagRe.MatchString(version) && !gitDescribeStepRe.MatchString(version) && !strings.Contains(version, "..") {
		return base + "/tree/" + version
	}
	if hexRevisionRe.MatchString(cleanRevision) {
		return base + "/tree/" + strings.ToLower(cleanRevision)
	}
	return base
}

// ShortRevision formats a revision identifier for compact CLI/UI display (12 hex characters plus `-dirty` if modified).
func ShortRevision(revision string) string {
	trimmed := strings.TrimSpace(revision)
	if trimmed == "" {
		return ""
	}
	dirty := false
	base := trimmed
	if strings.HasSuffix(base, "-dirty") {
		dirty = true
		base = strings.TrimSuffix(base, "-dirty")
	}
	if len(base) > 12 && hexRevisionRe.MatchString(base) {
		base = base[:12]
	}
	if dirty {
		return base + "-dirty"
	}
	return base
}

// FormatCLI returns a single-line human-readable version, revision, license, and source summary for `-version`.
func (i Info) FormatCLI(program string) string {
	prog := strings.TrimSpace(program)
	if prog == "" {
		prog = "proof-forest"
	}
	ver := i.Version
	if ver == "" {
		ver = "dev"
	}
	lic := i.License
	if lic == "" {
		lic = License
	}
	src := i.SourceURL
	if src == "" {
		src = DefaultRepositoryURL
	}
	if shortRev := ShortRevision(i.Revision); shortRev != "" {
		return fmt.Sprintf("%s %s (%s) [%s] %s", prog, ver, shortRev, lic, src)
	}
	return fmt.Sprintf("%s %s [%s] %s", prog, ver, lic, src)
}
