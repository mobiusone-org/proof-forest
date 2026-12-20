package server

import (
	"errors"
	"net/http"
	"net/url"
	"path/filepath"
	"strings"

	"proof-forest/internal/prover"
	"proof-forest/internal/vcs"
)

// VCSConfig configures Git execution, SSRF protections, and the 4-tier credential vault on `Server`.
type VCSConfig struct {
	SecretsDir           string
	MasterKeyRaw         string
	AllowedGitHostsCSV   string
	RestrictGitHostsCSV  string
	AllowPrivateNetworks bool
	AllowInsecureHTTP    bool
	AllowFileProtocol    bool // Strictly for isolated local bare-repo tests
	AllowAmbient         *bool
	MaxGitWorkspaceBytes int64
	SharedRules          []vcs.SharedCredentialRule
}

// WithVCSConfig customizes the server's Git / VCS engine and credential broker.
func WithVCSConfig(cfg VCSConfig) ServerOption {
	return func(o *serverBuildOptions) { o.vcsCfg = &cfg }
}

func initServerVCS(workspacesDir string, authMode string, readOnlyDisk bool, opt *VCSConfig, workerURLs []string) (*vcs.Engine, *vcs.CredentialBroker, error) {
	var cfg VCSConfig
	if opt != nil {
		cfg = *opt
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
	for _, wURL := range workerURLs {
		if u, err := url.Parse(wURL); err == nil && u.Hostname() != "" {
			guard.AddBlockedHosts(u.Hostname())
		}
	}

	engine := vcs.NewEngine(guard, allowAmbient, prover.SupportedExtensions())
	if cfg.MaxGitWorkspaceBytes > 0 {
		engine.MaxWorkspaceBytes = cfg.MaxGitWorkspaceBytes
	}

	vaultDir := strings.TrimSpace(cfg.SecretsDir)
	if vaultDir == "" && strings.TrimSpace(workspacesDir) != "" && !readOnlyDisk {
		vaultDir = filepath.Join(workspacesDir, ".vcs-vault")
	}

	broker, err := vcs.NewCredentialBroker(vcs.BrokerConfig{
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

func writeVCSError(w http.ResponseWriter, err error) {
	switch {
	case errors.Is(err, ErrWorkspaceNotFound):
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
	case errors.Is(err, ErrWorkspaceReadOnly), errors.Is(err, ErrWorkspaceQuotaExceeded), errors.Is(err, vcs.ErrDisallowedRemote):
		writeError(w, http.StatusForbidden, err.Error())
	case errors.Is(err, ErrWorkspaceSizeLimit), errors.Is(err, vcs.ErrUnsafeWorktree):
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
		writeError(w, http.StatusBadRequest, sanitizeStoreErrorMessage(err))
	}
}

func (s *Server) decorateGitStatusForPrincipal(wsID, ownerID string, canWrite bool, st *vcs.WorktreeStatus) *vcs.WorktreeStatus {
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
		st.DeployPublicKey = s.vcsBroker.GetWorkspaceDeployPublicKey(wsID)
		if st.RemoteURL != "" {
			cred := s.vcsBroker.Resolve(ownerID, wsID, st.RemoteURL)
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
		} else if s.vcsBroker.AllowAmbient() {
			st.AuthSource = vcs.AuthSourceAmbient
		} else {
			st.AuthSource = vcs.AuthSourceNone
		}
	}
	return st
}

func (s *Server) handleCloneWorkspace(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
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
		cred = s.vcsBroker.Resolve(p.UserID, "", req.RemoteURL)
	}

	snap, gitStatus, err := s.store.CloneGitWorkspace(r.Context(), s.vcsEngine, p.UserID, req.Title, vcs.CloneOptions{
		RemoteURL:      req.RemoteURL,
		Branch:         req.Branch,
		SidecarTracked: trackSidecars,
		Cred:           cred,
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.touchUserRecentWorkspace(p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	gitStatus = s.decorateGitStatusForPrincipal(snap.ID, p.UserID, snap.CanWrite, gitStatus)
	writeJSON(w, http.StatusCreated, map[string]any{
		"workspace": snap,
		"git":       gitStatus,
	})
}

func (s *Server) handleWorkspaceGitStatus(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
		writeJSON(w, http.StatusOK, &vcs.WorktreeStatus{Initialized: false, Clean: true, SidecarTracked: true})
		return
	}
	p := principalFromContext(r.Context())
	wsID := r.PathValue("ws")
	meta, ok := s.store.GetWorkspaceMeta(wsID)
	if !ok {
		writeError(w, http.StatusNotFound, ErrWorkspaceNotFound.Error())
		return
	}
	canWrite := CanWriteWorkspace(meta, p)

	st, err := s.store.InspectWorkspaceGit(r.Context(), wsID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, s.decorateGitStatusForPrincipal(wsID, p.UserID, canWrite, st))
}

func (s *Server) handleWorkspaceGitInit(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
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
		pub, err := s.vcsBroker.EnsureWorkspaceDeployKey(wsID, false)
		if err != nil {
			writeVCSError(w, err)
			return
		}
		deployPub = pub
	}

	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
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
	AnnotateSnapshotForPrincipal(snap, p)
	st = s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st)
	if deployPub != "" && st != nil {
		st.DeployPublicKey = deployPub
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"git":       st,
		"workspace": snap.WorkspaceMeta,
	})
}

func (s *Server) handleWorkspaceGitConfig(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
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
		if _, err := s.vcsBroker.EnsureWorkspaceDeployKey(wsID, false); err != nil {
			writeVCSError(w, err)
			return
		}
	}

	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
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
	AnnotateSnapshotForPrincipal(snap, p)
	writeJSON(w, http.StatusOK, map[string]any{
		"git":       s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st),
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
	pub, err := s.vcsBroker.EnsureWorkspaceDeployKey(wsID, req.Regenerate)
	if err != nil {
		writeVCSError(w, err)
		return
	}
	var st *vcs.WorktreeStatus
	if s.vcsEngine != nil {
		st, _ = s.store.InspectWorkspaceGit(r.Context(), wsID, func(wsDir string, _ WorkspaceMeta) (*vcs.WorktreeStatus, error) {
			return s.vcsEngine.Status(r.Context(), wsDir)
		})
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"publicKey": pub,
		"git":       s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st),
	})
}

func (s *Server) handleWorkspaceGitBranch(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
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

	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, true, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		if err := s.vcsEngine.SwitchBranch(r.Context(), wsDir, req.Branch, req.Create); err != nil {
			return nil, err
		}
		return s.vcsEngine.Status(r.Context(), wsDir)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.touchUserRecentWorkspace(p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"workspace": snap,
		"git":       s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st),
	})
}

func (s *Server) handleWorkspaceGitCommit(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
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
	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, false, func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		var cred vcs.ResolvedCredential
		if s.vcsBroker != nil {
			rem := s.vcsEngine.RemoteURL(r.Context(), wsDir)
			if rem == "" {
				rem = meta.GitRemoteURL
			}
			cred = s.vcsBroker.Resolve(p.UserID, wsID, rem)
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
	AnnotateSnapshotForPrincipal(snap, p)
	st = s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st)
	writeJSON(w, http.StatusOK, map[string]any{
		"commitHash": res.CommitHash,
		"subject":    res.Subject,
		"git":        st,
		"workspace":  snap.WorkspaceMeta,
	})
}

func (s *Server) handleWorkspaceGitSync(w http.ResponseWriter, r *http.Request) {
	if s.vcsEngine == nil {
		writeVCSError(w, vcs.ErrGitUnavailable)
		return
	}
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
	if req.UseDeployKey && remoteOverride != "" {
		if sshURL, cErr := vcs.ConvertRemoteToSSH(remoteOverride); cErr == nil {
			remoteOverride = sshURL
		}
		if s.vcsBroker != nil {
			if _, kErr := s.vcsBroker.EnsureWorkspaceDeployKey(wsID, false); kErr != nil {
				writeVCSError(w, kErr)
				return
			}
		}
	}

	needsReload := req.Mode == vcs.SyncPullFF || req.Mode == vcs.SyncPullRebase || req.Mode == vcs.SyncFF || req.Mode == vcs.SyncRebase
	var syncRes *vcs.SyncResult
	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, needsReload, func(wsDir string, meta *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		effectiveRemote := remoteOverride
		if effectiveRemote == "" {
			if rem := s.vcsEngine.RemoteURL(r.Context(), wsDir); rem != "" {
				effectiveRemote = rem
			} else {
				effectiveRemote = meta.GitRemoteURL
			}
		}
		var cred vcs.ResolvedCredential
		if s.vcsBroker != nil {
			cred = s.vcsBroker.Resolve(p.UserID, wsID, effectiveRemote)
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
	AnnotateSnapshotForPrincipal(snap, p)
	if needsReload {
		s.elaborateActiveSnapshot(r, snap)
		if snap.Visibility == VisibilityPublic {
			s.warmPublicWorkspaceCache(r, snap)
		}
	}
	st = s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st)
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
	if s.vcsEngine == nil {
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

	snap, st, err := s.store.MutateWorkspaceGit(r.Context(), wsID, true, func(wsDir string, _ *WorkspaceMeta) (*vcs.WorktreeStatus, error) {
		return s.vcsEngine.Discard(r.Context(), wsDir, req.Paths)
	})
	if err != nil {
		writeVCSError(w, err)
		return
	}
	AnnotateSnapshotForPrincipal(snap, p)
	s.touchUserRecentWorkspace(p, snap.ID)
	s.elaborateActiveSnapshot(r, snap)
	if snap.Visibility == VisibilityPublic {
		s.warmPublicWorkspaceCache(r, snap)
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"workspace": snap,
		"git":       s.decorateGitStatusForPrincipal(wsID, p.UserID, true, st),
	})
}

func (s *Server) handleListGitCredentials(w http.ResponseWriter, r *http.Request) {
	p := principalFromContext(r.Context())
	var creds []vcs.CredentialSummary
	ambient := false
	shared := false
	if s.vcsBroker != nil {
		creds = s.vcsBroker.ListUserCredentials(p.UserID)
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

	summary, err := s.vcsBroker.UpsertUserCredential(p.UserID, req.UpsertCredentialInput)
	if err != nil {
		writeVCSError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"credential":  summary,
		"credentials": s.vcsBroker.ListUserCredentials(p.UserID),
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
	if err := s.vcsBroker.DeleteUserCredential(p.UserID, credID); err != nil {
		writeVCSError(w, err)
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{
		"deleted":     credID,
		"credentials": s.vcsBroker.ListUserCredentials(p.UserID),
	})
}
