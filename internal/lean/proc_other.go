// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

//go:build !unix

package lean

import "os/exec"

func configureWorkerProcessGroup(_ *exec.Cmd) {}

func killWorkerProcessGroup(cmd *exec.Cmd) {
	if cmd != nil && cmd.Process != nil {
		_ = cmd.Process.Kill()
	}
}
