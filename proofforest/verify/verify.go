// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Package verify exposes headless batch Lean 4 kernel verification (`proof-forest verify`)
// as an optional Go subpackage while keeping the root `proofforest` HTTP embedding package
// strictly prover-agnostic (zero direct or transitive `internal/lean` linkage).
package verify

import "github.com/mobiusone-org/proof-forest/internal/verify"

type (
	Options       = verify.Options
	Report        = verify.Report
	FileRecord    = verify.FileRecord
	DeclSummary   = verify.DeclSummary
	SummaryCounts = verify.SummaryCounts
)

const (
	ReportSchemaVersion        = verify.ReportSchemaVersion
	StatusPassed               = verify.StatusPassed
	StatusFailed               = verify.StatusFailed
	StatusUnsupportedToolchain = verify.StatusUnsupportedToolchain
	ExitOK                     = verify.ExitOK
	ExitFailed                 = verify.ExitFailed
	ExitUsageError             = verify.ExitUsageError
	ExitUnsupportedToolchain   = verify.ExitUnsupportedToolchain
	DefaultPerFileTimeout      = verify.DefaultPerFileTimeout
)

var (
	Run    = verify.Run
	RunCLI = verify.RunCLI
)
