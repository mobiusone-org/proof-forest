// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package web_test

import (
	"bytes"
	"errors"
	"io/fs"
	"os/exec"
	"testing"

	"github.com/mobiusone-org/proof-forest/web"
)

func TestEmbeddedFSExcludesTestdata(t *testing.T) {
	if _, err := fs.Stat(web.FS(), "testdata"); !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("expected web.FS() not to embed testdata directory, got err=%v", err)
	}
	if _, err := fs.Stat(web.FS(), "frontend_test.go"); !errors.Is(err, fs.ErrNotExist) {
		t.Fatalf("expected web.FS() not to embed frontend_test.go, got err=%v", err)
	}
}

func TestFrontendESModulesUnitSuite(t *testing.T) {
	nodeBin, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node binary not found in PATH; skipping ES module unit tests")
	}

	cmd := exec.Command(nodeBin, "--test", "testdata/frontend_unit.test.mjs")
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	if err := cmd.Run(); err != nil {
		t.Fatalf("frontend ES module unit suite failed: %v\n%s", err, out.String())
	}
}
