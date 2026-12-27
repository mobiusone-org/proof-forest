// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package buildinfo

import (
	"strings"
	"testing"
)

func TestResolveBuildInfoAndSourceURLs(t *testing.T) {
	sha256Rev := "f4772840123456789abcdef0123456789abcdef0123456789abcdef012345678"

	// 1. Clean tagged release resolves `/tree/<version>` and retains full 64-char SHA-256 revision
	//    even if Go's vcs.modified is true due to release output directories (e.g. `dist/`).
	tagged := Resolve(Inputs{
		LdVersion:   "v0.1.0",
		LdRevision:  sha256Rev,
		VCSModified: true,
	})
	if tagged.Version != "v0.1.0" || tagged.Revision != sha256Rev || tagged.Modified {
		t.Fatalf("unexpected tagged Info: %+v", tagged)
	}
	if tagged.SourceURL != DefaultRepositoryURL+"/tree/v0.1.0" {
		t.Fatalf("expected /tree/v0.1.0 source URL, got %q", tagged.SourceURL)
	}
	if tagged.License != License {
		t.Fatalf("expected license %q, got %q", License, tagged.License)
	}
	cli := tagged.FormatCLI("proof-forest")
	if !strings.Contains(cli, "proof-forest v0.1.0 (f47728401234) [AGPL-3.0-or-later] https://github.com/mobiusone-org/proof-forest/tree/v0.1.0") {
		t.Fatalf("unexpected FormatCLI output: %q", cli)
	}

	// 2. Clean untagged commit (`dev` or pseudo-version from Go BuildInfo) resolves `/tree/<sha256>`.
	untagged := Resolve(Inputs{
		ModuleVersion: "v0.0.0-20261227052000-f47728401234",
		VCSRevision:   sha256Rev,
		VCSModified:   false,
	})
	if untagged.Version != "dev" || untagged.Revision != sha256Rev {
		t.Fatalf("expected Version=dev with SHA-256 revision, got %+v", untagged)
	}
	if untagged.SourceURL != DefaultRepositoryURL+"/tree/"+sha256Rev {
		t.Fatalf("expected commit tree URL, got %q", untagged.SourceURL)
	}

	// 3. Modified (dirty) working tree marks `-dirty` on revision and avoids pointing to a nonexistent upstream commit tree.
	dirty := Resolve(Inputs{
		LdVersion:   "f47728401234-dirty",
		VCSRevision: sha256Rev,
		VCSModified: true,
	})
	if dirty.Version != "dev" || !dirty.Modified || dirty.Revision != sha256Rev+"-dirty" {
		t.Fatalf("expected dirty revision marker and dev version, got %+v", dirty)
	}
	if dirty.SourceURL != DefaultRepositoryURL {
		t.Fatalf("expected dirty build to fall back to repository root %q, got %q", DefaultRepositoryURL, dirty.SourceURL)
	}

	// 4. Operator runtime override (`-source-url` / `PROOF_FOREST_SOURCE_URL` / `WithSourceURL`) takes precedence.
	forkURL := "https://git.example.edu/formal-lab/proof-forest-fork"
	overridden := Resolve(Inputs{
		LdVersion:             "v0.1.0",
		LdRevision:            sha256Rev,
		LdSourceURL:           "https://github.com/example/build-time-url",
		RuntimeSourceOverride: forkURL,
	})
	if overridden.SourceURL != forkURL {
		t.Fatalf("expected runtime override %q to win, got %q", forkURL, overridden.SourceURL)
	}

	// 5. `git describe` intermediate version (`v0.1.0-4-gf477284`) uses exact commit revision in `/tree/<rev>` rather than nonexistent tag.
	described := Resolve(Inputs{
		LdVersion:  "v0.1.0-4-gf47728401234",
		LdRevision: sha256Rev,
	})
	if described.Version != "v0.1.0-4-gf47728401234" || described.SourceURL != DefaultRepositoryURL+"/tree/"+sha256Rev {
		t.Fatalf("expected intermediate git-describe build to link to commit tree, got %+v", described)
	}
}

func TestValidateSourceURLRejectsUnsafeInputs(t *testing.T) {
	if got, err := ValidateSourceURL("   "); err != nil || got != "" {
		t.Fatalf("expected empty input to return (\"\", nil), got (%q, %v)", got, err)
	}
	for _, valid := range []string{
		"https://github.com/mobiusone-org/proof-forest",
		"https://git.example.edu/lab/proof-forest/tree/custom-branch",
		"http://git.lan.internal:3000/org/proof-forest",
	} {
		got, err := ValidateSourceURL(valid)
		if err != nil || got != valid {
			t.Fatalf("expected valid URL %q, got (%q, %v)", valid, got, err)
		}
	}
	for _, bad := range []string{
		"javascript:alert(1)",
		"data:text/html,<script>alert(1)</script>",
		"//evil.example.com/repo",
		"/relative/path",
		"ftp://files.example.com/src.tar.gz",
		"https://user:secret@git.example.com/repo",
		"https://git.example.com/repo with spaces",
		"https://git.example.com/repo\nheader:injected",
	} {
		if got, err := ValidateSourceURL(bad); err == nil {
			t.Fatalf("expected ValidateSourceURL(%q) to fail, got %q", bad, got)
		}
	}
}
