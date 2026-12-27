// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import "errors"

type ForgeKind string

const (
	ForgeGitHub  ForgeKind = "github"
	ForgeGitLab  ForgeKind = "gitlab"
	ForgeGeneric ForgeKind = "generic"
)

type AuthKind string

const (
	AuthNone      AuthKind = "none"
	AuthAmbient   AuthKind = "ambient"
	AuthPAT       AuthKind = "pat"
	AuthSSHKey    AuthKind = "ssh_key"
	AuthDeployKey AuthKind = "deploy_key"
)

type SyncMode string

const (
	SyncFetch      SyncMode = "fetch"
	SyncPullFF     SyncMode = "pull_ff"
	SyncPullRebase SyncMode = "pull_rebase"
	SyncPush       SyncMode = "push"
	SyncFF         SyncMode = "sync_ff"
	SyncRebase     SyncMode = "sync_rebase"
)

const (
	AuthSourceNone      = "none"
	AuthSourceAmbient   = "ambient"
	AuthSourceShared    = "shared"
	AuthSourceUser      = "user"
	AuthSourceDeployKey = "deploy_key"
)

var (
	ErrGitUnavailable     = errors.New("git toolchain is not installed on server")
	ErrNotGitRepo         = errors.New("workspace is not initialized as a Git repository")
	ErrAlreadyGitRepo     = errors.New("workspace is already a Git repository")
	ErrDisallowedRemote   = errors.New("remote Git URL is disallowed by server security policy")
	ErrInvalidBranch      = errors.New("invalid Git branch name")
	ErrNothingToCommit    = errors.New("no modified or untracked files to commit")
	ErrDirtyWorktree      = errors.New("uncommitted changes would be overwritten; commit or discard changes first")
	ErrSyncConflict       = errors.New("remote changes conflict with local commits; operation aborted safely to preserve working tree")
	ErrNonFastForward     = errors.New("remote has diverged; use Rebase Sync or create a new branch")
	ErrUnsafeWorktree     = errors.New("repository contains disallowed symlinks or exceeds workspace disk limits")
	ErrCredentialNotFound = errors.New("git credential not found")
	ErrAuthFailed         = errors.New("git remote authentication failed; verify your token, deploy key, or repository permissions")
)

type GitIdentity struct {
	Name     string `json:"name,omitempty"`
	Email    string `json:"email,omitempty"`
	Username string `json:"username,omitempty"`
}

type FileStatus struct {
	Path     string `json:"path"`
	OrigPath string `json:"origPath,omitempty"`
	Kind     string `json:"kind"` // modified | added | deleted | renamed | untracked | conflicted
	Staged   bool   `json:"staged"`
	Unstaged bool   `json:"unstaged"`
}

type WorktreeStatus struct {
	Initialized        bool         `json:"initialized"`
	Branch             string       `json:"branch,omitempty"`
	Detached           bool         `json:"detached,omitempty"`
	HeadCommit         string       `json:"headCommit,omitempty"`
	HeadSubject        string       `json:"headSubject,omitempty"`
	RemoteURL          string       `json:"remoteUrl,omitempty"`
	DefaultBranch      string       `json:"defaultBranch,omitempty"`
	Forge              ForgeKind    `json:"forge,omitempty"`
	Ahead              int          `json:"ahead"`
	Behind             int          `json:"behind"`
	Clean              bool         `json:"clean"`
	HasConflicts       bool         `json:"hasConflicts,omitempty"`
	SidecarTracked     bool         `json:"sidecarTracked"`
	ChangeRequestURL   string       `json:"changeRequestUrl,omitempty"`
	ChangeRequestLabel string       `json:"changeRequestLabel,omitempty"`
	AuthSource         string       `json:"authSource,omitempty"`
	DeployPublicKey    string       `json:"deployPublicKey,omitempty"`
	Branches           []string     `json:"branches,omitempty"`
	Files              []FileStatus `json:"files,omitempty"`
}

type ResolvedCredential struct {
	Source        string
	Kind          AuthKind
	Forge         ForgeKind
	Host          string
	HTTPSUsername string
	Token         string
	SSHPrivateKey []byte
	Author        GitIdentity
	Committer     GitIdentity
}

type CloneOptions struct {
	RemoteURL      string
	Branch         string
	SidecarTracked bool
	MaxBytes       int64
	MaxProofFiles  int
	Cred           ResolvedCredential
}

type InitOptions struct {
	DefaultBranch  string
	RemoteURL      string
	SidecarTracked bool
}

type CommitOptions struct {
	Message    string
	AuthorName string
	AuthorMail string
	Cred       ResolvedCredential
	ActorID    string
}

type CommitResult struct {
	CommitHash string          `json:"commitHash"`
	Subject    string          `json:"subject"`
	Status     *WorktreeStatus `json:"status,omitempty"`
}

type SyncOptions struct {
	Mode          SyncMode
	RemoteURL     string
	MaxBytes      int64
	MaxProofFiles int
	Cred          ResolvedCredential
}

type SyncResult struct {
	Mode    SyncMode        `json:"mode"`
	Summary string          `json:"summary"`
	Status  *WorktreeStatus `json:"status,omitempty"`
}

type HeadFileResult struct {
	Initialized bool   `json:"initialized"`
	HeadCommit  string `json:"headCommit,omitempty"`
	Path        string `json:"path"`
	Exists      bool   `json:"exists"`
	Content     string `json:"content,omitempty"`
}
