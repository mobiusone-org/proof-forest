package web

import (
	"embed"
	"io/fs"
)

//go:embed index.html styles.css js
var assets embed.FS

// FS returns the embedded Proof Forest frontend web assets (rooted at index.html).
func FS() fs.FS {
	return assets
}
