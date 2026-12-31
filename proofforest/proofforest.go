// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Package proofforest provides the supported zero-dependency public Go API for embedding
// the Proof Forest HTTP server, web assets, built-in Lean 4 sample suites, and pluggable
// `Store`, `Vault`, `Authenticator`, and Worker API v1 `Registry` contracts in external Go modules.
package proofforest

import (
	"io/fs"
	"net/http"
	"time"

	"github.com/mobiusone-org/proof-forest/examples"
	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/server"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
	"github.com/mobiusone-org/proof-forest/web"
)

// WebFS returns the embedded Proof Forest frontend web assets (rooted at `index.html`).
func WebFS() fs.FS {
	return web.FS()
}

// ExamplesFS returns the embedded built-in Lean 4 sample workspace files.
func ExamplesFS() fs.FS {
	return examples.FS()
}

// ─── Server Construction & Options ───────────────────────────────────────────

type (
	Server                 = server.Server
	ServerOption           = server.ServerOption
	RouteAuthPolicy        = server.RouteAuthPolicy
	StatusResponse         = server.StatusResponse
	UIPolicy               = server.UIPolicy
	StatusDecoratorFunc    = server.StatusDecoratorFunc
	EnvironmentRestriction = server.EnvironmentRestriction
	EnvironmentPolicyFunc  = server.EnvironmentPolicyFunc
	QueueConfig            = server.QueueConfig
	CooldownError          = server.CooldownError
)

const (
	PolicyPublicStatus         = server.PolicyPublicStatus
	PolicyExecute              = server.PolicyExecute
	PolicyPersist              = server.PolicyPersist
	PolicyWorkspaceRead        = server.PolicyWorkspaceRead
	PolicyWorkspaceExecuteRead = server.PolicyWorkspaceExecuteRead
	PolicyWorkspaceFork        = server.PolicyWorkspaceFork
	PolicyWorkspaceOwner       = server.PolicyWorkspaceOwner
)

// NewServer constructs a Proof Forest `Server` backed by the embedded built-in `ExamplesFS()`.
// Custom `Store`, `ForestCacheStore`, `GitWorkspaceStore`, `Vault`, `Authenticator`, `Registry`,
// `EnvironmentPolicyFunc`, and `StatusDecoratorFunc` implementations can be injected via `ServerOption`s;
// when `WithStore` is omitted, pass `WithWorkspacesDir` to select the local filesystem persistence directory.
// Call `Server.Shutdown(ctx)` during process termination to flush coalesced write-behind
// `.forest-cache` entries and release any server-owned temporary directories.
func NewServer(opts ...ServerOption) (*Server, error) {
	return server.NewWithWorkspaces(examples.FS(), "", opts...)
}

// NewServerWithWorkspaces constructs a Proof Forest `Server` with an explicit `examplesFS`
// (defaulting to `ExamplesFS()` when nil) and local `workspacesDir`.
func NewServerWithWorkspaces(examplesFS fs.FS, workspacesDir string, opts ...ServerOption) (*Server, error) {
	if examplesFS == nil {
		examplesFS = examples.FS()
	}
	return server.NewWithWorkspaces(examplesFS, workspacesDir, opts...)
}

// RegisterDefaultRoutes mounts all `/api/*` endpoints and the embedded `WebFS()` frontend onto `mux`.
func RegisterDefaultRoutes(mux *http.ServeMux, srv *Server) {
	srv.RegisterRoutes(mux, web.FS())
}

var (
	WithWorkspacesDir            = server.WithWorkspacesDir
	WithStore                    = server.WithStore
	WithStoreConfig              = server.WithStoreConfig
	WithAuthenticator            = server.WithAuthenticator
	WithProverRegistry           = server.WithProverRegistry
	WithProverAdapter            = server.WithProverAdapter
	WithEnableForestCache        = server.WithEnableForestCache
	WithForestCacheFlushInterval = server.WithForestCacheFlushInterval
	WithQueueConfig              = server.WithQueueConfig
	WithVCSConfig                = server.WithVCSConfig
	WithVCSVault                 = server.WithVCSVault
	WithGitHubConfig             = server.WithGitHubConfig
	WithVerificationStore        = server.WithVerificationStore
	WithUIExtensionURL           = server.WithUIExtensionURL
	WithSourceURL                = server.WithSourceURL
	WithStatusDecorator          = server.WithStatusDecorator
	WithEnvironmentPolicy        = server.WithEnvironmentPolicy
)

// ─── Authentication & Authorization ──────────────────────────────────────────

type (
	Principal            = server.Principal
	RequestActor         = server.RequestActor
	ActorResolver        = server.ActorResolver
	Authenticator        = server.Authenticator
	AuthEndpointProvider = server.AuthEndpointProvider
	AuthConfig           = server.AuthConfig
)

const (
	AuthModeNone   = server.AuthModeNone
	AuthModePublic = server.AuthModePublic
	AuthModeProxy  = server.AuthModeProxy

	OwnerSystem = server.OwnerSystem
	OwnerLocal  = server.OwnerLocal

	VisibilityPrivate = server.VisibilityPrivate
	VisibilityMembers = server.VisibilityMembers
	VisibilityPublic  = server.VisibilityPublic
)

var (
	NewAuthenticator             = server.NewAuthenticator
	NormalizeAuthMode            = server.NormalizeAuthMode
	NormalizeVisibility          = server.NormalizeVisibility
	ValidateStartupConfig        = server.ValidateStartupConfig
	ValidateAuthNavigationURL    = server.ValidateAuthNavigationURL
	ValidateUIExtensionURL       = server.ValidateUIExtensionURL
	ValidateSourceURL            = server.ValidateSourceURL
	SanitizeDisplayLabel         = server.SanitizeDisplayLabel
	CanWriteWorkspace            = server.CanWriteWorkspace
	CanReadWorkspace             = server.CanReadWorkspace
	CanStaticPublicReadWorkspace = server.CanStaticPublicReadWorkspace
	AnnotateMetaForPrincipal     = server.AnnotateMetaForPrincipal
	AnnotateSnapshotForPrincipal = server.AnnotateSnapshotForPrincipal
)

// ─── Workspace Store & Structured Error Contracts ────────────────────────────

type (
	Store                    = server.Store
	ForestCacheStore         = server.ForestCacheStore
	ForestCacheEntry         = server.ForestCacheEntry
	GitWorkspaceStore        = server.GitWorkspaceStore
	WorkspaceStore           = server.WorkspaceStore
	StoreConfig              = server.StoreConfig
	WorkspaceTemplate        = server.WorkspaceTemplate
	WorkspaceMeta            = server.WorkspaceMeta
	WorkspaceFileEntry       = server.WorkspaceFileEntry
	WorkspaceSnapshot        = server.WorkspaceSnapshot
	GitHubConfig             = server.GitHubConfig
	GitHubSnapshotMeta       = server.GitHubSnapshotMeta
	GitHubRepoRequest        = server.GitHubRepoRequest
	GitHubOriginHint         = server.GitHubOriginHint
	VerificationMeta         = server.VerificationMeta
	VerificationLookupQuery  = server.VerificationLookupQuery
	VerificationLookupResult = server.VerificationLookupResult
	VerificationStore        = server.VerificationStore
	BatchFileUpdate          = server.BatchFileUpdate
	RawUploadFile            = server.RawUploadFile
	RecentWorkspaceRef       = server.RecentWorkspaceRef
	UserWorkspacePrefs       = server.UserWorkspacePrefs
	UserWorkspacePrefsUpdate = server.UserWorkspacePrefsUpdate
	WorkspaceQueryOptions    = server.WorkspaceQueryOptions
	WorkspaceQueryResult     = server.WorkspaceQueryResult
	APIError                 = server.APIError
	APIErrorResponse         = server.APIErrorResponse
)

const (
	SidecarExt                      = server.SidecarExt
	DefaultForestCacheFlushInterval = server.DefaultForestCacheFlushInterval
)

var (
	NewWorkspaceStore                  = server.NewWorkspaceStore
	DefaultStoreConfig                 = server.DefaultStoreConfig
	DefaultTemplates                   = server.DefaultTemplates
	BuildSystemSampleSnapshots         = server.BuildSystemSampleSnapshots
	ValidateWorkspaceID                = server.ValidateWorkspaceID
	ComputeWorkspaceForestSignature    = server.ComputeWorkspaceForestSignature
	ComputeWorkspaceForestEnvSignature = server.ComputeWorkspaceForestEnvSignature
	ComputeSnapshotFilesDigest         = server.ComputeSnapshotFilesDigest
	NewBundleVerificationStore         = server.NewBundleVerificationStore
	SourceMapFromEntries               = server.SourceMapFromEntries
	SidecarRelPathForSource            = server.SidecarRelPathForSource
	PairRawUploadFiles                 = server.PairRawUploadFiles
	PairRawUploadFilesWithOptions      = server.PairRawUploadFilesWithOptions
	BuildZipArchive                    = server.BuildZipArchive
	ParseZipArchive                    = server.ParseZipArchive
	ParseZipArchiveWithLimits          = server.ParseZipArchiveWithLimits
	ParseGitHubRepoRequest             = server.ParseGitHubRepoRequest
	BuildCanonicalGitHubSpec           = server.BuildCanonicalGitHubSpec
	SanitizeActionURL                  = server.SanitizeActionURL
)

var (
	ErrAuthRequired           = server.ErrAuthRequired
	ErrUntrustedProxy         = server.ErrUntrustedProxy
	ErrHTTPSRequired          = server.ErrHTTPSRequired
	ErrInvalidPrincipal       = server.ErrInvalidPrincipal
	ErrWorkspaceNotFound      = server.ErrWorkspaceNotFound
	ErrWorkspaceReadOnly      = server.ErrWorkspaceReadOnly
	ErrWorkspaceQuotaExceeded = server.ErrWorkspaceQuotaExceeded
	ErrPublicListingDisabled  = server.ErrPublicListingDisabled
	ErrWorkspaceConflict      = server.ErrWorkspaceConflict
	ErrWorkspaceSizeLimit     = server.ErrWorkspaceSizeLimit
	ErrStoreUnavailable       = server.ErrStoreUnavailable
	ErrQueueFull              = server.ErrQueueFull
	ErrActorQueueLimit        = server.ErrActorQueueLimit
	ErrActorCooldown          = server.ErrActorCooldown
)

// ─── VCS & Pluggable Vault Contracts ─────────────────────────────────────────

type (
	VCSConfig             = server.VCSConfig
	Vault                 = vcs.Vault
	FileVault             = vcs.FileVault
	CredentialBroker      = vcs.CredentialBroker
	BrokerConfig          = vcs.BrokerConfig
	CredentialSummary     = vcs.CredentialSummary
	UpsertCredentialInput = vcs.UpsertCredentialInput
	SharedCredentialRule  = vcs.SharedCredentialRule
	StoredUserCredential  = vcs.StoredUserCredential
	StoredDeployKey       = vcs.StoredDeployKey
	ForgeKind             = vcs.ForgeKind
	AuthKind              = vcs.AuthKind
	SyncMode              = vcs.SyncMode
	GitIdentity           = vcs.GitIdentity
	FileStatus            = vcs.FileStatus
	WorktreeStatus        = vcs.WorktreeStatus
	ResolvedCredential    = vcs.ResolvedCredential
	CloneOptions          = vcs.CloneOptions
	InitOptions           = vcs.InitOptions
	CommitOptions         = vcs.CommitOptions
	CommitResult          = vcs.CommitResult
	SyncOptions           = vcs.SyncOptions
	SyncResult            = vcs.SyncResult
	VCSEngine             = vcs.Engine
	NetGuard              = vcs.NetGuard
)

const (
	ForgeGitHub  = vcs.ForgeGitHub
	ForgeGitLab  = vcs.ForgeGitLab
	ForgeGeneric = vcs.ForgeGeneric

	AuthNone      = vcs.AuthNone
	AuthAmbient   = vcs.AuthAmbient
	AuthPAT       = vcs.AuthPAT
	AuthSSHKey    = vcs.AuthSSHKey
	AuthDeployKey = vcs.AuthDeployKey

	AuthSourceNone      = vcs.AuthSourceNone
	AuthSourceAmbient   = vcs.AuthSourceAmbient
	AuthSourceShared    = vcs.AuthSourceShared
	AuthSourceUser      = vcs.AuthSourceUser
	AuthSourceDeployKey = vcs.AuthSourceDeployKey

	SyncFetch      = vcs.SyncFetch
	SyncPullFF     = vcs.SyncPullFF
	SyncPullRebase = vcs.SyncPullRebase
	SyncPush       = vcs.SyncPush
	SyncFF         = vcs.SyncFF
	SyncRebase     = vcs.SyncRebase

	DefaultMaxGitProofSourceBytes = vcs.DefaultMaxGitProofSourceBytes
)

var (
	NewFileVault             = vcs.NewFileVault
	NewCredentialBroker      = vcs.NewCredentialBroker
	LoadSharedRulesFromJSON  = vcs.LoadSharedRulesFromJSON
	NormalizeCredentialHost  = vcs.NormalizeCredentialHost
	NormalizeHostPattern     = vcs.NormalizeHostPattern
	MatchHostPatterns        = vcs.MatchHostPatterns
	GenerateEd25519DeployKey = vcs.GenerateEd25519DeployKey
)

var (
	ErrGitUnavailable     = vcs.ErrGitUnavailable
	ErrNotGitRepo         = vcs.ErrNotGitRepo
	ErrAlreadyGitRepo     = vcs.ErrAlreadyGitRepo
	ErrDisallowedRemote   = vcs.ErrDisallowedRemote
	ErrInvalidBranch      = vcs.ErrInvalidBranch
	ErrNothingToCommit    = vcs.ErrNothingToCommit
	ErrDirtyWorktree      = vcs.ErrDirtyWorktree
	ErrSyncConflict       = vcs.ErrSyncConflict
	ErrNonFastForward     = vcs.ErrNonFastForward
	ErrUnsafeWorktree     = vcs.ErrUnsafeWorktree
	ErrCredentialNotFound = vcs.ErrCredentialNotFound
	ErrAuthFailed         = vcs.ErrAuthFailed
)

// ─── Prover Registry & Worker API v1 Contracts ───────────────────────────────

type (
	Registry            = prover.Registry
	RegistrySnapshot    = prover.RegistrySnapshot
	Adapter             = prover.Adapter
	DispatchContext     = prover.DispatchContext
	Capabilities        = prover.Capabilities
	EnvironmentInfo     = prover.EnvironmentInfo
	WorkerInfoResponse  = prover.WorkerInfoResponse
	ElaborateInput      = prover.ElaborateInput
	MutateInput         = prover.MutateInput
	MutateRequest       = prover.MutateRequest
	MutateResponse      = prover.MutateResponse
	ProofForest         = prover.ProofForest
	DerivationTree      = prover.DerivationTree
	DerivationNode      = prover.DerivationNode
	Hypothesis          = prover.Hypothesis
	Diagnostic          = prover.Diagnostic
	ForestStats         = prover.ForestStats
	SidecarLayout       = prover.SidecarLayout
	BoardNote           = prover.BoardNote
	Vec2                = prover.Vec2
	LanguageSpec        = prover.LanguageSpec
	LakeOptionEntry     = prover.LakeOptionEntry
	LakeProjectMetadata = prover.LakeProjectMetadata
)

const (
	ProtocolVersion        = prover.ProtocolVersion
	PolicyProofOnly        = prover.PolicyProofOnly
	PolicyUnrestricted     = prover.PolicyUnrestricted
	HeaderProofForestActor = prover.HeaderProofForestActor
)

var (
	NewRegistry                    = prover.NewRegistry
	ProbeWorkerInfo                = prover.ProbeWorkerInfo
	ParseWorkerURLList             = prover.ParseWorkerURLList
	NewWorkerHTTPHandler           = prover.NewWorkerHTTPHandler
	NewRemotePoolAdapter           = prover.NewRemotePoolAdapter
	ValidateEnvironmentDisplayName = prover.ValidateEnvironmentDisplayName
	RegisteredLanguages            = prover.RegisteredLanguages
	LanguageByID                   = prover.LanguageByID
	LanguageForFilename            = prover.LanguageForFilename
	ComputeSourceHash              = prover.ComputeSourceHash
	ComputeSourceMapFilesDigest    = prover.ComputeSourceMapFilesDigest
	BuildWorkspaceForestCacheKey   = prover.BuildWorkspaceForestCacheKey
	ParseLakeProjectMetadata       = prover.ParseLakeProjectMetadata
	CheckSupportedLeanToolchain    = prover.CheckSupportedLeanToolchain
	StripCommentsForScan           = prover.StripCommentsForScan
	NormalizeWorkspacePath         = prover.NormalizeWorkspacePath
	NormalizeSourceWorkspacePath   = prover.NormalizeSourceWorkspacePath
	StripEmbeddedLayout            = prover.StripEmbeddedLayout
	ExtractEmbeddedLayout          = prover.ExtractEmbeddedLayout
	EmbedLayoutComment             = prover.EmbedLayoutComment
)

var (
	ErrWorkerTimeout       = prover.ErrWorkerTimeout
	ErrWorkerMemoryLimit   = prover.ErrWorkerMemoryLimit
	ErrWorkerBusy          = prover.ErrWorkerBusy
	ErrToolchainNotFound   = prover.ErrToolchainNotFound
	ErrWorkerUnavailable   = prover.ErrWorkerUnavailable
	ErrStaleSourceHash     = prover.ErrStaleSourceHash
	ErrMutateUnsupported   = prover.ErrMutateUnsupported
	ErrEnvironmentNotFound = prover.ErrEnvironmentNotFound
)

// NewRemoteRegistry constructs a `Registry` preconfigured for remote Worker API v1 endpoints.
func NewRemoteRegistry(workersCSV, defaultEnvID string, allowUnrestricted bool, httpTimeout time.Duration) *Registry {
	reg := prover.NewRegistry()
	reg.SetAllowUnrestricted(allowUnrestricted)
	reg.SetDefaultEnvironmentID(defaultEnvID)
	if httpTimeout > 0 {
		reg.SetRemoteHTTPTimeoutFunc(func() time.Duration { return httpTimeout })
	}
	if workersCSV != "" {
		reg.SetRemoteWorkerURLs(workersCSV)
	}
	return reg
}
