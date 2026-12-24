//go:build !unix

package lean

import "os/exec"

func configureWorkerProcessGroup(_ *exec.Cmd) {}

func killWorkerProcessGroup(cmd *exec.Cmd) {
	if cmd != nil && cmd.Process != nil {
		_ = cmd.Process.Kill()
	}
}
