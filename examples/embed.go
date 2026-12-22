package examples

import (
	"embed"
	"io/fs"
)

//go:embed *.lean TypeSafety/*.lean
var assets embed.FS

// FS returns the embedded built-in Proof Forest sample files.
func FS() fs.FS {
	return assets
}
