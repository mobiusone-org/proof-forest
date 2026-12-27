// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"errors"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"strings"

	"github.com/mobiusone-org/proof-forest/internal/prover"
	"github.com/mobiusone-org/proof-forest/internal/vcs"
)

// VCSConfig configures Git execution, SSRF protections, and the 4-tier credential vault on `Server`.
// For `MaxGitWorkspaceBytes`, `MaxGitProofSourceBytes`, and `MaxGitProofFiles`, `0` selects defaults,
// a positive value sets an explicit cap, and `< 0` disables the cap (unlimited).
type VCSConfig struct {
	Vault                  vcs.Vault
	SecretsDir             string
	MasterKeyRaw           string
	AllowedGitHostsCSV     string
	RestrictGitHostsCSV    string
	AllowPrivateNetworks   bool
	AllowInsecureHTTP      bool
	AllowFileProtocol      bool // Strictly for isolated local bare-repo tests
	AllowAmbient           *bool
	MaxGitWorkspaceBytes   int64
	MaxGitProofSourceBytes int64
	MaxGitProofFiles       int
	SharedRules            []vcs.SharedCredentialRule
}

// WithVCSConfig customizes the server's Git / VCS engine and credential broker.
func WithVCSConfig(cfg VCSConfig) ServerOption {
	return func(o *serverBuildOptions) { o.vcsCfg = &cfg }
}

// WithVCSVault overrides the persistence backend used for Git user credentials and workspace SSH deploy keys.
// When unconfigured, the server defaults to the AES-256-GCM encrypted `vault.json` (`vcs.FileVault`).
func WithVCSVault(vault vcs.Vault) ServerOption {
	return func(o *serverBuildOptions) { o.vcsVault = vault }
}

func initServerVCS(workspacesDir string, authMode string, readOnlyDisk bool, opt *VCSConfig, vaultOverride vcs.Vault, reg *prover.Registry) (*vcs.Engine, *vcs.CredentialBroker, error) {
	var cfg VCSConfig
	if opt != nil {
		cfg = *opt
	}
	vault := cfg.Vault
	if vaultOverride != nil {
		vault = vaultOverride
	}

	allowAmbient := authMode == AuthModeNone && !readOnlyDisk
	if cfg.AllowAmbient != nil {
		if *cfg.AllowAmbient && authMode != AuthModeNone {
			return nil, nil, errors.New("ambient host Git credentials cannot be enabled outside AUTH_MODE=none")
		}
		allowAmbient = *cfg.AllowAmbient && authMode == AuthModeNone
	}

	guard := vcs.DefaultNetGuard(cfg.AllowedGitHostsCSV)
	if err := guard.SetRestrictHostsCSV(cfg.RestrictGitHostsCSV); err != nil {
		return nil, nil, err
	}
	guard.AllowPrivateNetworks = cfg.AllowPrivateNetworks
	guard.AllowInsecureHTTP = cfg.AllowInsecureHTTP
	guard.AllowFileProtocol = cfg.AllowFileProtocol

	// Always block all configured internal prover worker hosts in Git SSRF checks.
	if reg != nil {
		for _, wURL := range reg.RemoteWorkerURLs() {
			if u, err := url.Parse(wURL); err == nil && u.Hostname() != "" {
				guard.AddBlockedHosts(u.Hostname())
			}
		}
	}

	engine := vcs.NewEngine(guard, allowAmbient, prover.SupportedExtensions())
	if cfg.MaxGitWorkspaceBytes != 0 {
		engine.MaxWorkspaceBytes = cfg.MaxGitWorkspaceBytes
	}
	if cfg.MaxGitProofSourceBytes != 0 {
		engine.MaxProofSourceBytes = cfg.MaxGitProofSourceBytes
		if cfg.MaxGitWorkspaceBytes == 0 {
			if cfg.MaxGitProofSourceBytes < 0 {
				engine.MaxWorkspaceBytes = -1
			} else if cfg.MaxGitProofSourceBytes*2 > engine.MaxWorkspaceBytes {
				engine.MaxWorkspaceBytes = cfg.MaxGitProofSourceBytes * 2
			}
		}
	}
	if cfg.MaxGitProofFiles != 0 {
		engine.MaxProofFiles = cfg.MaxGitProofFiles
	}

	vaultDir := strings.TrimSpace(cfg.SecretsDir)
	if vaultDir == "" && strings.TrimSpace(workspacesDir) != "" && !readOnlyDisk {
		vaultDir = filepath.Join(workspacesDir, ".vcs-vault")
	}

	broker, err := vcs.NewCredentialBroker(vcs.BrokerConfig{
		Vault:        vault,
		VaultDir:     vaultDir,
		MasterKeyRaw: cfg.MasterKeyRaw,
		AllowAmbient: allowAmbient,
		SharedRules:  cfg.SharedRules,
	})
	if err != nil {
		return nil, nil, err
	}
	return engine, broker, nil
}

func (s *Server) syncDynamicWorkerBlockedHosts() {
	if s == nil || s.vcsEngine == nil || s.vcsEngine.Guard == nil || s.registry == nil {
		return
	}
	for _, wURL := range s.registry.RemoteWorkerURLs() {
		if u, err := url.Parse(wURL); err == nil && u.Hostname() != "" {
			s.vcsEngine.Guard.AddBlockedHosts(u.Hostname())
		}
	}
}

func (s *Server) gitStore() (GitWorkspaceStore, bool) {
	if s == nil || s.store == nil {
		return nil, false
	}
	gs, ok := s.store.(GitWorkspaceStore)
	return gs, ok
}

func writeVCSError(w http.ResponseWriter, err error) {
	switch {
	case errors.Is(err, vcs.ErrDisallowedRemote):
		writeError(w, http.StatusForbidden, err.Error())
	case errors.Is(err, vcs.ErrUnsafeWorktree):
		writeError(w, http.StatusRequestEntityTooLarge, err.Error())
	case errors.Is(err, vcs.ErrGitUnavailable):
		writeError(w, http.StatusServiceUnavailable, err.Error())
	case errors.Is(err, vcs.ErrCredentialNotFound):
		writeError(w, http.StatusNotFound, err.Error())
	case errors.Is(err, vcs.ErrAuthFailed):
		writeError(w, http.StatusBadGateway, err.Error())
	case errors.Is(err, vcs.ErrDirtyWorktree), errors.Is(err, vcs.ErrSyncConflict), errors.Is(err, vcs.ErrNonFastForward), errors.Is(err, vcs.ErrAlreadyGitRepo):
		writeError(w, http.StatusConflict, err.Error())
	default:
		writeStoreError(w, err)
	}
}

func (s *Server) decorateGitStatusForPrincipal(ctx context.Context, wsID, ownerID string, canWrite bool, st *vcs.WorktreeStatus) *vcs.WorktreeStatus {
	if st == nil {
		return nil
	}
	if !canWrite {
		// Redact remote URLs, deploy keys, and file modification details on read-only shared views.
		return &vcs.WorktreeStatus{
			Initialized:    st.Initialized,
			Branch:         st.Branch,
			Detached:       st.Detached,
			HeadCommit:     st.HeadCommit,
			HeadSubject:    st.HeadSubject,
			Clean:          st.Clean,
			SidecarTracked: st.SidecarTracked,
		}
	}
	if s.vcsBroker != nil {
		if pub, kErr := s.vcsBroker.GetWorkspaceDeployPublicKey(ctx, wsID); kErr == nil {
			st.DeployPublicKey = pub
		}
		if st.RemoteURL != "" {
			if cred, rErr := s.vcsBroker.Resolve(ctx, ownerID, wsID, st.RemoteURL); rErr == nil {
				st.AuthSource = cred.Source
				if cred.Forge != "" && st.Forge == vcs.ForgeGeneric {
					forge := vcs.ForgeForKind(cred.Forge)
					st.Forge = forge.ID()
					if !st.Detached && st.Branch != "" && st.Branch != st.DefaultBranch {
						if parsed, pErr := vcs.ParseRemoteURL(st.RemoteURL); pErr == nil && parsed.WebBaseURL != "" {
							st.ChangeRequestURL = forge.BuildChangeRequestURL(parsed.WebBaseURL, st.DefaultBranch, st.Branch)
							st.ChangeRequestLabel = forge.ChangeRequestLabel()
						}
					}
				}
			}
		} else if s.vcsBroker.AllowAmbient() {
			st.AuthSource = vcs.AuthSourceAmbient
		} else {
			st.AuthSource = vcs.AuthSourceNone
		}
	}
	return st
}

func (s *Server) handleCloneWorkspace(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	s.syncDynamicWorkerBlockedHosts()
	p := principalFromContext(r.Context())
	var req struct {
		RemoteURL      string `json:"remoteUrl"`
		Branch         string `json:"branch,omitempty"`
		Title          string `json:"title,omitempty"`
		SidecarTracked *bool  `json:"sidecarTracked,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid Git clone payload") {
		return
	}
	trackSidecars := true
	if req.SidecarTracked != nil {
		trackSidecars = *req.SidecarTracked
	}

	var cred vcs.ResolvedCredential
	if s.vcsBroker != nil {
		resolved, rErr := s.vcsBroker.Resolve(r.Context(), p.UserID, "", req.RemoteURL)
		if rErr != nil {
			writeVCSError(w, rErr)
			return
		}
		cred = resolved
	}

	snap, gitStatus, err := gs.CloneGitWorkspace(r.Context(), s.vcsEngine, p.UserID, req.Title, vcs.CloneOptions{
		RemoteURL:      req.RemoteURL,
		Branch:         req.Branch,
		SidecarTracked: trackSidecars,
		Cred:           cred,
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	var clonedToolchain string
	_, _ = gs.InspectWorkspaceGit(r.Context(), snap.ID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		if raw, rErr := os.ReadFile(filepath.Join(wsDir, "lean-toolchain")); rErr == nil {
			clonedToolchain = strings.TrimSpace(string(raw))
		}
		return nil, nil
	})
	snap = s.applyInitialWorkspaceDefaults(r.Context(), p, snap, "", nil, clonedToolchain, true)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	gitStatus = s.decorateGitStatusForPrincipal(r.Context(), snap.ID, p.UserID, snap.CanWrite, gitStatus)
	writeJSON(w, http.StatusCreated, map[string]any{
		"workspace": snap,
		"git":       gitStatus,
	})
}

func (s *Server) handleWorkspaceGitStatus(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeJSON(w, http.StatusOK, &vcs.WorktreeStatus{Initialized: false, Clean: true, SidecarTracked: true})
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	meta, metaOK, mErr := s.store.GetWorkspaceMeta(r.Context(), wsID)
	if mErr != nil {
		writeVCSError(w, mErr)
		return
	}
	if !metaOK {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return
	}
	canWrite := CanWriteWorkspace(meta, p)

	st, err := gs.InspectWorkspaceGit(r.Context(), wsID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, canWrite, st))
}

func (s *Server) handleWorkspaceGitHeadFile(w http.ResponseWriter, r *http.Request) {
	rawPath := strings.TrimSpace(r.URL.Query().Get("path"))
	normPath, pErr := prover.NormalizeSourceWorkspacePath(rawPath)
	if pErr != nil {
		writeError(w, http.StatusBadRequest, pErr.Error())
		return
	}
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeJSON(w, http.StatusOK, &vcs.HeadFileResult{
			Initialized: false,
			Path:        normPath,
			Exists:      false,
		})
		return
	}
	wsID := r.PathValue("ws")
	var headFile *vcs.HeadFileResult
	_, err := gs.InspectWorkspaceGit(r.Context(), wsID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		res, rErr := s.vcsEngine.ReadHeadFile(r.Context(), wsDir, normPath, s.vcsEngine.MaxWorkspaceBytes)
		if rErr != nil {
			return nil, rErr
		}
		if res != nil && res.Exists && res.Content != "" {
			res.Content = prover.StripEmbeddedLayout(normPath, res.Content)
		}
		headFile = res
		return &vcs.WorktreeStatus{}, nil
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	if headFile == nil {
		headFile = &vcs.HeadFileResult{Initialized: false, Path: normPath, Exists: false}
	}
	writeJSON(w, http.StatusOK, headFile)
}

func (s *Server) handleWorkspaceGitInit(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	s.syncDynamicWorkerBlockedHosts()
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		DefaultBranch  string `json:"defaultBranch,omitempty"`
		RemoteURL      string `json:"remoteUrl,omitempty"`
		SidecarTracked *bool  `json:"sidecarTracked,omitempty"`
		UseDeployKey   bool   `json:"useDeployKey,omitempty"`
	}
	if !decodeOptionalJSONBody(w, r, &req, "invalid Git init payload") {
		return
	}
	trackSidecars := true
	if req.SidecarTracked != nil {
		trackSidecars = *req.SidecarTracked
	}
	remoteURL := strings.TrimSpace(req.RemoteURL)
	if req.UseDeployKey && remoteURL != "" {
		if sshURL, err := vcs.ConvertRemoteToSSH(remoteURL); err == nil {
			remoteURL = sshURL
		}
	}

	var deployPub string
	if req.UseDeployKey && s.vcsBroker != nil {
		pub, err := s.vcsBroker.EnsureWorkspaceDeployKey(r.Context(), wsID, false)
		if err != nil {
			writeVCSError(w, err)
			return
		}
		deployPub = pub
	}

	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		if err := s.vcsEngine.Init(r.Context(), wsDir, vcs.InitOptions{
			DefaultBranch:  req.DefaultBranch,
			RemoteURL:      remoteURL,
			SidecarTracked: trackSidecars,
		}); err != nil {
			return nil, err
		}
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	st = s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st)
	if deployPub != "" && st != nil {
		st.DeployPublicKey = deployPub
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"git":       st,
		"workspace": snap.WorkspaceMeta,
	})
}

func (s *Server) handleWorkspaceGitConfig(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	s.syncDynamicWorkerBlockedHosts()
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		RemoteURL      *string `json:"remoteUrl,omitempty"`
		SidecarTracked *bool   `json:"sidecarTracked,omitempty"`
		UseDeployKey   bool    `json:"useDeployKey,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid Git config payload") {
		return
	}

	if req.UseDeployKey && s.vcsBroker != nil {
		if _, err := s.vcsBroker.EnsureWorkspaceDeployKey(r.Context(), wsID, false); err != nil {
			writeVCSError(w, err)
			return
		}
	}

	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		if req.RemoteURL != nil {
			rem := strings.TrimSpace(*req.RemoteURL)
			if req.UseDeployKey && rem != "" {
				if sshURL, cErr := vcs.ConvertRemoteToSSH(rem); cErr == nil {
					rem = sshURL
				}
			}
			if _, err := s.vcsEngine.SetRemote(r.Context(), wsDir, rem); err != nil {
				return nil, err
			}
		} else if req.UseDeployKey {
			curRem := s.vcsEngine.RemoteURL(r.Context(), wsDir)
			if curRem == "" && meta != nil {
				curRem = meta.GitRemoteURL
			}
			if curRem != "" {
				if sshURL, cErr := vcs.ConvertRemoteToSSH(curRem); cErr == nil && sshURL != curRem {
					if _, err := s.vcsEngine.SetRemote(r.Context(), wsDir, sshURL); err != nil {
						return nil, err
					}
				}
			}
		}
		if req.SidecarTracked != nil {
			if err := vcs.SetSidecarTracking(wsDir, *req.SidecarTracked); err != nil {
				return nil, err
			}
		}
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	writeJSON(w, http.StatusOK, map[string]any{
		"git":       s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st),
		"workspace": snap.WorkspaceMeta,
	})
}

func (s *Server) handleWorkspaceGitDeployKey(w http.ResponseWriter, r *http.Request) {
	if s.vcsBroker == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Regenerate bool `json:"regenerate,omitempty"`
	}
	if !decodeOptionalJSONBody(w, r, &req, "invalid deploy key request") {
		return
	}
	pub, err := s.vcsBroker.EnsureWorkspaceDeployKey(r.Context(), wsID, req.Regenerate)
	if err != nil {
		writeVCSError(w, err)
		return
	}
	var st *vcs.WorktreeStatus
	if gs, ok := s.gitStore(); ok && s.vcsEngine != nil {
		st, _ = gs.InspectWorkspaceGit(r.Context(), wsID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
			return s.vcsEngine.Status(r.Context(), wsDir)
		})
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"publicKey": pub,
		"git":       s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st),
	})
}

func (s *Server) handleWorkspaceGitBranch(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Branch string `json:"branch"`
		Create bool   `json:"create,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid branch switch payload") {
		return
	}

	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, true, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		if err := s.vcsEngine.SwitchBranch(r.Context(), wsDir, req.Branch, req.Create); err != nil {
			return nil, err
		}
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.forestWB.InvalidateWorkspace(wsID)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.scheduleAsyncPublicWarmup(r, snap, p)
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"workspace": snap,
		"git":       s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st),
	})
}

func (s *Server) handleWorkspaceGitCommit(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Message     string `json:"message"`
		AuthorName  string `json:"authorName,omitempty"`
		AuthorEmail string `json:"authorEmail,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid commit payload") {
		return
	}

	var res *vcs.CommitResult
	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		var cred vcs.ResolvedCredential
		if s.vcsBroker != nil {
			rem := s.vcsEngine.RemoteURL(r.Context(), wsDir)
			if rem == "" {
				rem = meta.GitRemoteURL
			}
			resolved, rErr := s.vcsBroker.Resolve(r.Context(), p.UserID, wsID, rem)
			if rErr != nil {
				return nil, rErr
			}
			cred = resolved
		}
		var cErr error
		res, cErr = s.vcsEngine.Commit(r.Context(), wsDir, vcs.CommitOptions{
			Message:    req.Message,
			AuthorName: req.AuthorName,
			AuthorMail: req.AuthorEmail,
			Cred:       cred,
			ActorID:    p.UserID,
		})
		if cErr != nil {
			return nil, cErr
		}
		return res.Status, nil
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	st = s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st)
	writeJSON(w, http.StatusOK, map[string]any{
		"commitHash": res.CommitHash,
		"subject":    res.Subject,
		"git":        st,
		"workspace":  snap.WorkspaceMeta,
	})
}

func (s *Server) handleWorkspaceGitSync(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	s.syncDynamicWorkerBlockedHosts()
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Mode         vcs.SyncMode `json:"mode,omitempty"`
		RemoteURL    string       `json:"remoteUrl,omitempty"`
		UseDeployKey bool         `json:"useDeployKey,omitempty"`
	}
	if !decodeOptionalJSONBody(w, r, &req, "invalid Git sync payload") {
		return
	}
	normMode, mErr := vcs.NormalizeSyncMode(req.Mode)
	if mErr != nil {
		writeError(w, http.StatusBadRequest, mErr.Error())
		return
	}
	req.Mode = normMode
	remoteOverride := strings.TrimSpace(req.RemoteURL)
	if req.UseDeployKey {
		if remoteOverride != "" {
			if sshURL, cErr := vcs.ConvertRemoteToSSH(remoteOverride); cErr == nil {
				remoteOverride = sshURL
			}
		}
		if s.vcsBroker != nil {
			if _, kErr := s.vcsBroker.EnsureWorkspaceDeployKey(r.Context(), wsID, false); kErr != nil {
				writeVCSError(w, kErr)
				return
			}
		}
	}

	needsReload := req.Mode == vcs.SyncPullFF || req.Mode == vcs.SyncPullRebase || req.Mode == vcs.SyncFF || req.Mode == vcs.SyncRebase
	var syncRes *vcs.SyncResult
	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, needsReload, func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		effectiveRemote := remoteOverride
		if effectiveRemote == "" {
			if rem := s.vcsEngine.RemoteURL(r.Context(), wsDir); rem != "" {
				effectiveRemote = rem
			} else if meta != nil {
				effectiveRemote = meta.GitRemoteURL
			}
			if req.UseDeployKey && effectiveRemote != "" {
				if sshURL, cErr := vcs.ConvertRemoteToSSH(effectiveRemote); cErr == nil {
					effectiveRemote = sshURL
					remoteOverride = sshURL
				}
			}
		}
		var cred vcs.ResolvedCredential
		if s.vcsBroker != nil {
			resolved, rErr := s.vcsBroker.Resolve(r.Context(), p.UserID, wsID, effectiveRemote)
			if rErr != nil {
				return nil, rErr
			}
			cred = resolved
		}
		var sErr error
		syncRes, sErr = s.vcsEngine.Sync(r.Context(), wsDir, vcs.SyncOptions{
			Mode:      req.Mode,
			RemoteURL: remoteOverride,
			Cred:      cred,
		})
		if sErr != nil {
			return nil, sErr
		}
		return syncRes.Status, nil
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.annotateWriteSnapshot(r.Context(), snap, p)
	if needsReload {
		s.forestWB.InvalidateWorkspace(wsID)
		s.elaborateActiveSnapshot(r, snap)
		if snap.Visibility == VisibilityPublic {
			s.scheduleAsyncPublicWarmup(r, snap, p)
		}
	}
	st = s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st)
	resp := map[string]any{
		"mode":    syncRes.Mode,
		"summary": syncRes.Summary,
		"git":     st,
	}
	if needsReload {
		resp["workspace"] = snap
	} else {
		resp["workspaceMeta"] = snap.WorkspaceMeta
	}
	writeJSON(w, http.StatusOK, resp)
}

func (s *Server) handleWorkspaceGitDiscard(w http.ResponseWriter, r *http.Request) {
	gs, ok := s.gitStore()
	if s.vcsEngine == nil || !ok {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	var req struct {
		Paths []string `json:"paths,omitempty"`
	}
	if !decodeOptionalJSONBody(w, r, &req, "invalid Git discard payload") {
		return
	}

	snap, st, err := gs.MutateWorkspaceGit(r.Context(), wsID, true, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		return s.vcsEngine.Discard(r.Context(), wsDir, req.Paths)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	s.forestWB.InvalidateWorkspace(wsID)
	s.annotateWriteSnapshot(r.Context(), snap, p)
	s.touchUserRecentWorkspace(r.Context(), p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.scheduleAsyncPublicWarmup(r, snap, p)
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"workspace": snap,
		"git":       s.decorateGitStatusForPrincipal(r.Context(), wsID, p.UserID, true, st),
	})
}

func (s *Server) handleListGitCredentials(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var creds []vcs.CredentialSummary
	ambient := false
	shared := false
	if s.vcsBroker != nil {
		listed, lErr := s.vcsBroker.ListUserCredentials(r.Context(), p.UserID)
		if lErr != nil {
			writeVCSError(w, lErr)
			return
		}
		creds = listed
		ambient = s.vcsBroker.AllowAmbient()
		shared = s.vcsBroker.HasSharedRules()
	}
	if creds == nil {
		creds = []vcs.CredentialSummary{}
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"credentials":      creds,
		"ambientEnabled":   ambient,
		"sharedConfigured": shared,
	})
}

func (s *Server) handleUpsertGitCredential(w http.ResponseWriter, r *http.Request) {
	if s.vcsBroker == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	var req struct {
		vcs.UpsertCredentialInput
		Verify bool `json:"verify,omitempty"`
	}
	if !decodeJSONBody(w, r, &req, "invalid Git credential payload") {
		return
	}

	// Optional token verification & automatic author name/email discovery for GitHub / GitLab PATs
	normHost := vcs.NormalizeCredentialHost(req.Host)
	if normHost != "" {
		req.Host = normHost
		if s.vcsEngine != nil && s.vcsEngine.Guard != nil {
			if err := s.vcsEngine.Guard.ValidateHostPolicy(req.Host); err != nil {
				writeVCSError(w, err)
				return
			}
		}
	}
	if req.Verify && (req.Kind == "" || req.Kind == vcs.AuthPAT) {
		forge := vcs.DetectForge(req.Host, vcs.NormalizeForgeKind(string(req.Forge)))
		var guard *vcs.NetGuard
		if s.vcsEngine != nil {
			guard = s.vcsEngine.Guard
		}
		ident, err := forge.FetchUserIdentity(r.Context(), req.Host, req.Secret, guard)
		if err != nil {
			writeVCSError(w, err)
			return
		}
		if ident != nil {
			if strings.TrimSpace(req.AuthorName) == "" {
				req.AuthorName = ident.Name
			}
			if strings.TrimSpace(req.AuthorEmail) == "" {
				req.AuthorEmail = ident.Email
			}
		}
	}

	summary, err := s.vcsBroker.UpsertUserCredential(r.Context(), p.UserID, req.UpsertCredentialInput)
	if err != nil {
		writeVCSError(w, err)
		return
	}
	listed, lErr := s.vcsBroker.ListUserCredentials(r.Context(), p.UserID)
	if lErr != nil {
		writeVCSError(w, lErr)
		return
	}
	if listed == nil {
		listed = []vcs.CredentialSummary{}
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"credential":  summary,
		"credentials": listed,
	})
}

func (s *Server) handleDeleteGitCredential(w http.ResponseWriter, r *http.Request) {
	if s.vcsBroker == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
	p := principalFromContext(r.Context())
	credID := strings.TrimSpace(r.URL.Query().Get("id"))
	if credID == "" {
		writeError(w, http.StatusBadRequest, "credential id query parameter is required")
		return
	}
	if err := s.vcsBroker.DeleteUserCredential(r.Context(), p.UserID, credID); err != nil {
		writeVCSError(w, err)
		return
	}
	listed, lErr := s.vcsBroker.ListUserCredentials(r.Context(), p.UserID)
	if lErr != nil {
		writeVCSError(w, lErr)
		return
	}
	if listed == nil {
		listed = []vcs.CredentialSummary{}
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"deleted":     credID,
		"credentials": listed,
	})
}
