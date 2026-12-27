// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Git / VCS Source Control UI Controller
// Integrates local & remote Git workflows (GitHub, GitLab, Generic SSH/HTTPS) directly below the Files explorer.

import { api, createActionableErrorLink, renderActionableErrorBanner, sanitizeActionUrl } from './api.js';
import { escapeHTML } from './math.js';
import { SIDECAR_EXT, sidecarPathForSource } from './languages/index.js';

const KIND_BADGE = {
  modified: { code: 'M', tone: 'modified', label: 'Modified' },
  added: { code: 'A', tone: 'added', label: 'Added' },
  deleted: { code: 'D', tone: 'deleted', label: 'Deleted' },
  renamed: { code: 'R', tone: 'modified', label: 'Renamed' },
  untracked: { code: 'U', tone: 'added', label: 'Untracked' },
  conflicted: { code: '!', tone: 'danger', label: 'Conflict' },
};

export class GitController {
  constructor({
    ws,
    announceStatus,
    askConfirmation,
    hideWorkspacePopover,
    onFileBadgesChanged,
    onGitStatusChanged,
    onViewFileDiff,
    onBeforeNavigate,
  }) {
    this.ws = ws;
    this.announce = announceStatus || (() => {});
    this.askConfirmation = askConfirmation;
    this.hideWorkspacePopover = hideWorkspacePopover || (() => {});
    this.onFileBadgesChanged = onFileBadgesChanged || (() => {});
    this.onGitStatusChanged = onGitStatusChanged || (() => {});
    this.onViewFileDiff = onViewFileDiff || null;
    this.onBeforeNavigate = onBeforeNavigate || null;

    this.status = null;
    this.fileStatusByPath = new Map();
    this.credentials = [];
    this.ambientEnabled = false;
    this.sharedConfigured = false;
    this.busy = false;
    this._activeWsId = '';
    this._refreshTimer = null;
    this._refreshSeq = 0;

    this._bindDOM();
  }

  _bindDOM() {
    this.panel = document.getElementById('git-drawer-panel');
    this.details = document.getElementById('git-drawer-details');
    this.summaryBadge = document.getElementById('git-summary-badge');
    this.readonlyView = document.getElementById('git-readonly-view');
    this.readonlyText = document.getElementById('git-readonly-text');
    this.unavailableHint = document.getElementById('git-unavailable-hint');
    this.uninitView = document.getElementById('git-uninit-view');
    this.activeView = document.getElementById('git-active-view');

    this.branchSelect = document.getElementById('git-branch-select');
    this.branchForm = document.getElementById('git-branch-form');
    this.branchInput = document.getElementById('git-branch-input');

    this.remoteLabel = document.getElementById('git-remote-label');
    this.btnSetRemote = document.getElementById('btn-git-set-remote');
    this.prLink = document.getElementById('git-pr-link');

    this.changesBox = document.getElementById('git-changes-box');
    this.changesCount = document.getElementById('git-changes-count');
    this.changesList = document.getElementById('git-changes-list');

    this.commitForm = document.getElementById('git-commit-form');
    this.commitInput = document.getElementById('git-commit-input');
    this.btnCommit = document.getElementById('btn-git-commit');
    this.btnPull = document.getElementById('btn-git-pull');
    this.btnPush = document.getElementById('btn-git-push');
    this.btnSync = document.getElementById('btn-git-sync');

    this.panelFeedback = document.getElementById('git-panel-feedback');
    this.panelFeedbackText = document.getElementById('git-panel-feedback-text');
    this.btnFeedbackAuth = document.getElementById('btn-git-feedback-auth');
    this.btnUninitAuth = document.getElementById('btn-git-uninit-auth');

    // Modals
    this.cloneDialog = document.getElementById('git-clone-dialog');
    this.cloneForm = document.getElementById('git-clone-form');
    this.cloneUrlInput = document.getElementById('git-clone-url');
    this.cloneBranchInput = document.getElementById('git-clone-branch');
    this.cloneTitleInput = document.getElementById('git-clone-title');
    this.cloneTrackSidecar = document.getElementById('git-clone-track-sidecar');
    this.cloneAuthCallout = document.getElementById('git-clone-auth-callout');
    this.cloneAuthHint = document.getElementById('git-clone-auth-hint');
    this.cloneDeployNote = document.getElementById('git-clone-deploy-note');
    this.cloneError = document.getElementById('git-clone-error');
    this.btnCloneSubmit = document.getElementById('btn-git-clone-submit');

    this.settingsDialog = document.getElementById('git-settings-dialog');
    this.settingsDesc = document.getElementById('git-settings-desc');
    this.wsConfigSection = document.getElementById('git-ws-config-section');
    this.wsAuthPill = document.getElementById('git-ws-auth-pill');
    this.remoteForm = document.getElementById('git-remote-form');
    this.remoteUrlInput = document.getElementById('git-remote-url-input');
    this.wsTrackSidecar = document.getElementById('git-ws-track-sidecar');
    this.deployKeyBox = document.getElementById('git-deploy-key-box');
    this.btnUseSSHRemote = document.getElementById('btn-use-ssh-remote');
    this.btnGenDeployKey = document.getElementById('btn-gen-deploy-key');
    this.deployKeyRow = document.getElementById('git-deploy-key-row');
    this.deployKeyOutput = document.getElementById('git-deploy-key-output');
    this.btnCopyDeployKey = document.getElementById('btn-copy-deploy-key');

    this.hostCredsSection = document.getElementById('git-host-creds-section');

    this.ambientPill = document.getElementById('git-ambient-pill');
    this.credsList = document.getElementById('git-creds-list');
    this.credForm = document.getElementById('git-cred-form');
    this.credHost = document.getElementById('git-cred-host');
    this.credForge = document.getElementById('git-cred-forge');
    this.credKind = document.getElementById('git-cred-kind');
    this.credPatGroup = document.getElementById('git-cred-pat-group');
    this.credToken = document.getElementById('git-cred-token');
    this.credSshGroup = document.getElementById('git-cred-ssh-group');
    this.credSsh = document.getElementById('git-cred-ssh');
    this.credAuthorName = document.getElementById('git-cred-author-name');
    this.credAuthorEmail = document.getElementById('git-cred-author-email');
    this.credVerify = document.getElementById('git-cred-verify');
    this.credVerifyWrap = document.getElementById('git-cred-verify-wrap');
    this.settingsFeedback = document.getElementById('git-settings-feedback');

    this._wireEvents();
  }

  _wireEvents() {
    document.getElementById('btn-ws-clone-git')?.addEventListener('click', () => {
      this.hideWorkspacePopover();
      this.openCloneDialog();
    });
    document.getElementById('btn-git-panel-clone')?.addEventListener('click', () => {
      this.openCloneDialog();
    });
    document.getElementById('btn-git-uninit-auth')?.addEventListener('click', () => {
      this.openSettingsDialog();
    });
    document.getElementById('btn-git-settings')?.addEventListener('click', () => {
      this.openSettingsDialog();
    });
    this.btnSetRemote?.addEventListener('click', () => {
      this.openSettingsDialog({ focusRemote: true });
    });
    this.btnFeedbackAuth?.addEventListener('click', () => {
      this.openSettingsDialog();
    });
    document.getElementById('btn-clone-manage-creds')?.addEventListener('click', () => {
      this.cloneDialog?.close();
      this.openSettingsDialog();
    });
    document.getElementById('btn-git-clone-cancel')?.addEventListener('click', () => {
      this.cloneDialog?.close();
    });

    document.getElementById('btn-git-init')?.addEventListener('click', () => {
      this.handleInitGit();
    });

    document.getElementById('btn-git-refresh')?.addEventListener('click', () => {
      this.handleManualRefresh();
    });

    document.getElementById('btn-git-new-branch')?.addEventListener('click', () => {
      if (!this.branchForm) return;
      const nextHidden = !this.branchForm.hidden;
      this.branchForm.hidden = nextHidden;
      if (!nextHidden) {
        this.branchInput.value = '';
        this.branchInput.focus();
      }
    });
    document.getElementById('btn-git-branch-cancel')?.addEventListener('click', () => {
      if (this.branchForm) this.branchForm.hidden = true;
    });

    this.branchForm?.addEventListener('submit', async (e) => {
      e.preventDefault();
      const name = this.branchInput?.value.trim() || '';
      if (!name) return;
      await this.handleSwitchBranch(name, true);
    });

    this.branchSelect?.addEventListener('change', async () => {
      const target = this.branchSelect.value;
      if (!target || target === this.status?.branch) return;
      await this.handleSwitchBranch(target, false);
    });

    this.commitForm?.addEventListener('submit', async (e) => {
      e.preventDefault();
      await this.handleCommit();
    });

    this.btnPull?.addEventListener('click', () => this.handleSync('pull_rebase'));
    this.btnPush?.addEventListener('click', () => this.handleSync('push'));
    this.btnSync?.addEventListener('click', () => this.handleSync('sync_rebase'));

    document.getElementById('btn-git-discard-all')?.addEventListener('click', () => {
      this.handleDiscardAll();
    });

    this.changesList?.addEventListener('click', (e) => {
      const diffBtn = e.target.closest('[data-git-diff-file]');
      if (diffBtn) {
        const diffPath = diffBtn.dataset.gitDiffFile;
        if (diffPath && typeof this.onViewFileDiff === 'function') {
          this.onViewFileDiff(diffPath);
        }
        return;
      }
      const btn = e.target.closest('[data-git-open-file]');
      if (!btn) return;
      const targetPath = btn.dataset.gitOpenFile;
      if (targetPath && this.ws.current.files.has(targetPath)) {
        this.ws.switchFile(targetPath).catch((err) => this.announce(err.message));
      }
    });

    // Clone form submit
    this.cloneForm?.addEventListener('submit', async (e) => {
      e.preventDefault();
      await this.handleCloneSubmit();
    });

    // Settings dialog events
    this.remoteForm?.addEventListener('submit', async (e) => {
      e.preventDefault();
      await this.handleSaveRemote();
    });
    this.remoteUrlInput?.addEventListener('input', () => {
      this._renderDeployKeyState(this.status?.deployPublicKey || '');
    });

    this.wsTrackSidecar?.addEventListener('change', async () => {
      await this.handleToggleSidecarTracking(this.wsTrackSidecar.checked);
    });

    this.btnGenDeployKey?.addEventListener('click', async () => {
      await this.handleGenerateDeployKey(Boolean(this.status?.deployPublicKey));
    });

    this.btnUseSSHRemote?.addEventListener('click', async () => {
      const cur = this.remoteUrlInput?.value.trim() || '';
      const sshUrl = toSSHUrlClient(cur);
      if (sshUrl && this.remoteUrlInput) {
        this.remoteUrlInput.value = sshUrl;
        await this.handleSaveRemote({ useDeployKey: true });
      }
    });

    this.btnCopyDeployKey?.addEventListener('click', async () => {
      const val = this.deployKeyOutput?.value || '';
      if (!val) return;
      try {
        await navigator.clipboard.writeText(val);
        this.btnCopyDeployKey.textContent = 'Copied';
        setTimeout(() => {
          if (this.btnCopyDeployKey) this.btnCopyDeployKey.textContent = 'Copy';
        }, 1600);
      } catch {
        this.deployKeyOutput?.select();
      }
    });

    this.credKind?.addEventListener('change', () => {
      const isSSH = this.credKind.value === 'ssh_key';
      if (this.credPatGroup) this.credPatGroup.hidden = isSSH;
      if (this.credSshGroup) this.credSshGroup.hidden = !isSSH;
      if (this.credVerifyWrap) this.credVerifyWrap.hidden = isSSH;
    });

    this.credForm?.addEventListener('click', (e) => {
      const preset = e.target.closest('[data-host-preset]');
      if (!preset) return;
      if (this.credHost) this.credHost.value = preset.dataset.hostPreset || '';
      if (this.credForge && preset.dataset.forgePreset) {
        this.credForge.value = preset.dataset.forgePreset;
      }
      this.credToken?.focus();
    });

    this.credForm?.addEventListener('submit', async (e) => {
      e.preventDefault();
      await this.handleSaveCredential();
    });

    this.credsList?.addEventListener('click', async (e) => {
      const delBtn = e.target.closest('[data-cred-delete]');
      if (!delBtn) return;
      const id = delBtn.dataset.credDelete;
      const host = delBtn.dataset.credHost || id;
      await this.handleDeleteCredential(id, host);
    });
  }

  getFileBadge(relPath) {
    const direct = this.fileStatusByPath.get(relPath);
    if (direct) return direct;
    const scCanon = sidecarPathForSource(relPath);
    const scQual = `${relPath}${SIDECAR_EXT}`;
    const scBadge = this.fileStatusByPath.get(scCanon) || this.fileStatusByPath.get(scQual);
    if (scBadge) {
      return { ...scBadge, label: `${scBadge.label} (layout sidecar)` };
    }
    return null;
  }

  _resolveWorkspaceTargetForChangedPath(changedPath) {
    if (this.ws.current.files.has(changedPath)) return changedPath;
    if (changedPath.toLowerCase().endsWith(SIDECAR_EXT)) {
      const prefix = changedPath.slice(0, changedPath.length - SIDECAR_EXT.length);
      if (this.ws.current.files.has(prefix)) return prefix;
      for (const p of this.ws.current.files.keys()) {
        if (sidecarPathForSource(p) === changedPath) return p;
      }
    }
    return '';
  }

  syncLiveEditorDirtyState() {
    if (!this.status?.initialized || !this.ws.canWriteCurrent) return;
    const diskCount = this.status.files?.length || 0;
    const hasUnsaved = this.ws.hasAnyUnsaved();
    if (this.btnCommit) {
      this.btnCommit.disabled = this.busy || (diskCount === 0 && !hasUnsaved);
    }
    if (this.summaryBadge) {
      const branchName = this.status.detached
        ? `HEAD (${this.status.headCommit || 'detached'})`
        : (this.status.branch || 'main');
      const syncBits = [];
      if (this.status.ahead > 0) syncBits.push(`↑${this.status.ahead}`);
      if (this.status.behind > 0) syncBits.push(`↓${this.status.behind}`);
      if (diskCount > 0) syncBits.push(`${diskCount}*`);
      else if (hasUnsaved) syncBits.push('edit*');
      this.summaryBadge.textContent = syncBits.length > 0
        ? `${branchName} · ${syncBits.join(' ')}`
        : branchName;
      this.summaryBadge.dataset.tone = (diskCount > 0 || hasUnsaved) ? 'dirty' : 'clean';
    }
  }

  get allowManualCredentials() {
    return this.ws.session.policy?.allowManualGitCredentials !== false;
  }

  syncCredentialPolicyUI() {
    const allowCreds = this.allowManualCredentials;
    if (this.btnUninitAuth) this.btnUninitAuth.hidden = !allowCreds;
    if (this.cloneAuthCallout) this.cloneAuthCallout.hidden = !allowCreds;
    if (this.cloneDeployNote) this.cloneDeployNote.hidden = !allowCreds;
    if (this.deployKeyBox) this.deployKeyBox.hidden = !allowCreds;
    if (this.hostCredsSection) this.hostCredsSection.hidden = !allowCreds;
    if (this.settingsDesc) {
      this.settingsDesc.textContent = allowCreds
        ? 'Configure workspace remote & sidecar tracking, repo-scoped SSH Deploy Keys, or saved GitHub / GitLab tokens.'
        : 'Configure workspace remote URL and layout sidecar tracking.';
    }
    const btnSettings = document.getElementById('btn-git-settings');
    if (btnSettings) {
      btnSettings.title = allowCreds
        ? 'Remote URL, Deploy Key, Sidecar tracking & Credentials'
        : 'Remote URL & Sidecar tracking';
    }
    if (!allowCreds && this.btnFeedbackAuth) {
      this.btnFeedbackAuth.hidden = true;
    }
  }

  async fillCloneForm({ remoteUrl, branch, title, openDialog = false } = {}) {
    if (openDialog && this.cloneDialog && !this.cloneDialog.open) {
      await this.openCloneDialog();
    }
    renderActionableErrorBanner(this.cloneError, '');
    if (typeof remoteUrl === 'string' && this.cloneUrlInput) {
      this.cloneUrlInput.value = remoteUrl;
      this.cloneUrlInput.dispatchEvent(new Event('input', { bubbles: true }));
    }
    if (typeof branch === 'string' && this.cloneBranchInput) {
      this.cloneBranchInput.value = branch;
      this.cloneBranchInput.dispatchEvent(new Event('input', { bubbles: true }));
    }
    if (typeof title === 'string' && this.cloneTitleInput) {
      this.cloneTitleInput.value = title;
      this.cloneTitleInput.dispatchEvent(new Event('input', { bubbles: true }));
    }
  }

  syncTopbarAvailability() {
    const cloneBtn = document.getElementById('btn-ws-clone-git');
    if (cloneBtn) {
      cloneBtn.hidden = !(this.ws.session.canPersist && this.ws.session.gitDetected);
    }
    this.syncCredentialPolicyUI();
  }

  scheduleStatusRefresh(delayMs = 260) {
    if (this._refreshTimer) clearTimeout(this._refreshTimer);
    this._refreshTimer = setTimeout(() => {
      this._refreshTimer = null;
      this.refreshStatus();
    }, delayMs);
  }

  async refreshStatus() {
    this.syncTopbarAvailability();
    if (!this.panel) return;

    const wsId = this.ws.current.id;
    if (wsId !== this._activeWsId) {
      this._activeWsId = wsId;
      this._setFeedback('');
      if (this.branchForm) this.branchForm.hidden = true;
    }
    if (!wsId || !this.ws.session.canExecute || !this.ws.session.gitDetected) {
      this.status = null;
      this.fileStatusByPath.clear();
      this._renderDrawerPanel();
      this.onFileBadgesChanged();
      this.onGitStatusChanged(this.status);
      return;
    }

    const seq = ++this._refreshSeq;
    try {
      const st = await api.getWorkspaceGitStatus(wsId, { silent: true });
      if (seq !== this._refreshSeq || wsId !== this.ws.current.id) return;
      this._applyStatus(st);
    } catch {
      if (seq !== this._refreshSeq) return;
      this.status = null;
      this.fileStatusByPath.clear();
      this._renderDrawerPanel();
      this.onFileBadgesChanged();
      this.onGitStatusChanged(this.status);
    }
  }

  _applyStatus(st) {
    if (this._refreshTimer) {
      clearTimeout(this._refreshTimer);
      this._refreshTimer = null;
    }
    this._refreshSeq++;
    if (this.ws.current.id !== this._activeWsId) {
      this._activeWsId = this.ws.current.id;
      this._setFeedback('');
      if (this.branchForm) this.branchForm.hidden = true;
    }
    this.status = st;
    this.fileStatusByPath.clear();
    if (st?.initialized && Array.isArray(st.files)) {
      for (const f of st.files) {
        const meta = KIND_BADGE[f.kind] || KIND_BADGE.modified;
        this.fileStatusByPath.set(f.path, {
          ...meta,
          kind: f.kind || 'modified',
          origPath: f.origPath || '',
        });
      }
    }
    this._renderDrawerPanel();
    this.onFileBadgesChanged();
    this.onGitStatusChanged(this.status);
  }

  _setFeedback(msgOrErr = '', { isError = false, offerAuth = false } = {}) {
    if (!this.panelFeedback || !this.panelFeedbackText) return;
    if (msgOrErr && typeof msgOrErr === 'object' && msgOrErr.handled) return;
    const msg = typeof msgOrErr === 'string' ? msgOrErr : (msgOrErr?.message || '');
    this.panelFeedback.querySelector('[data-git-feedback-action]')?.remove();
    if (!msg) {
      this.panelFeedback.hidden = true;
      this.panelFeedbackText.textContent = '';
      if (this.btnFeedbackAuth) this.btnFeedbackAuth.hidden = true;
      return;
    }
    this.panelFeedback.hidden = false;
    this.panelFeedback.classList.toggle('is-error', isError);
    this.panelFeedbackText.textContent = msg;

    const link = isError
      ? createActionableErrorLink(msgOrErr, {
          className: 'git-link-btn',
          onBeforeNavigate: this.onBeforeNavigate,
        })
      : null;
    if (link) {
      if (this.btnFeedbackAuth) this.btnFeedbackAuth.hidden = true;
      link.dataset.gitFeedbackAction = '1';
      this.panelFeedback.appendChild(link);
    } else if (this.btnFeedbackAuth) {
      this.btnFeedbackAuth.hidden = !(offerAuth && this.allowManualCredentials);
    }
  }

  _describeUnavailableReason({ hasReadOnlyRepo = false } = {}) {
    const sess = this.ws.session;
    if (!sess.canExecute) {
      return 'Sign in to use Git.';
    }
    if (!sess.gitDetected) {
      return 'Not available on this server.';
    }
    if (sess.authMode === 'public' && !sess.canPersist) {
      return hasReadOnlyRepo
        ? 'Read-only in Playground.'
        : 'Not available in Playground.';
    }
    if (!sess.canPersist) {
      return hasReadOnlyRepo
        ? 'Read-only · sign in and fork to edit.'
        : 'Sign in to use Git.';
    }
    if (!this.ws.current.id) {
      return 'Save to My Workspaces to use Git.';
    }
    if (this.ws.current.ownerId === 'system') {
      return 'Fork this sample to use Git.';
    }
    return hasReadOnlyRepo
      ? 'Read-only · fork to commit or push.'
      : 'Fork this workspace to use Git.';
  }

  _renderDrawerPanel() {
    if (!this.panel) return;
    const st = this.status;
    const writable = Boolean(this.ws.canWriteCurrent && this.ws.session.gitDetected);
    this.panel.hidden = false;

    if (!writable) {
      this.readonlyView.hidden = false;
      this.uninitView.hidden = true;
      this.activeView.hidden = true;

      const gh = !this.ws.current.id ? this.ws.current.github : null;
      if (gh) {
        const shortSha = gh.commit ? gh.commit.slice(0, 7) : '';
        const badgeLabel = gh.ref || shortSha || 'GitHub';
        this.summaryBadge.textContent = badgeLabel;
        this.summaryBadge.dataset.tone = 'muted';
        if (this.readonlyText) {
          this.readonlyText.hidden = false;
          const parts = [`GitHub · ${gh.owner}/${gh.repo}`];
          if (gh.ref && shortSha && gh.ref !== gh.commit) {
            parts.push(shortSha);
          }
          this.readonlyText.textContent = parts.join(' · ');
        }
        if (this.unavailableHint) {
          this.unavailableHint.hidden = false;
          this.unavailableHint.textContent = this.ws.session.canPersist
            ? 'Read-only snapshot · fork to save changes.'
            : 'Read-only GitHub snapshot in Playground.';
        }
        return;
      }

      if (st?.initialized) {
        const br = st.branch || 'HEAD';
        this.summaryBadge.textContent = br;
        this.summaryBadge.dataset.tone = 'muted';
        if (this.readonlyText) {
          this.readonlyText.hidden = false;
          this.readonlyText.textContent = st.headCommit
            ? `Branch ${br} · ${st.headCommit}`
            : `Branch ${br}`;
        }
        if (this.unavailableHint) {
          this.unavailableHint.hidden = false;
          this.unavailableHint.textContent = this._describeUnavailableReason({ hasReadOnlyRepo: true });
        }
      } else {
        this.summaryBadge.textContent = 'Unavailable';
        this.summaryBadge.dataset.tone = 'unavailable';
        if (this.readonlyText) {
          this.readonlyText.hidden = true;
          this.readonlyText.textContent = '';
        }
        if (this.unavailableHint) {
          this.unavailableHint.hidden = false;
          this.unavailableHint.textContent = this._describeUnavailableReason({ hasReadOnlyRepo: false });
        }
      }
      return;
    }

    this.readonlyView.hidden = true;

    if (!st?.initialized) {
      this.uninitView.hidden = false;
      this.activeView.hidden = true;
      this.summaryBadge.textContent = 'Local';
      this.summaryBadge.dataset.tone = 'muted';
      return;
    }

    this.uninitView.hidden = true;
    this.activeView.hidden = false;

    const branchName = st.detached ? `HEAD (${st.headCommit || 'detached'})` : (st.branch || 'main');
    const changeCount = st.files?.length || 0;
    const syncBits = [];
    if (st.ahead > 0) syncBits.push(`↑${st.ahead}`);
    if (st.behind > 0) syncBits.push(`↓${st.behind}`);
    if (changeCount > 0) syncBits.push(`${changeCount}*`);

    this.summaryBadge.textContent = syncBits.length > 0
      ? `${branchName} · ${syncBits.join(' ')}`
      : branchName;
    this.summaryBadge.dataset.tone = changeCount > 0 ? 'dirty' : 'clean';

    // Branch selector options
    if (this.branchSelect) {
      const branches = Array.isArray(st.branches) && st.branches.length > 0
        ? st.branches
        : [st.branch || 'main'];
      this.branchSelect.innerHTML = branches.map((b) => (
        `<option value="${escapeHTML(b)}"${b === st.branch ? ' selected' : ''}>${escapeHTML(b)}</option>`
      )).join('');
      this.branchSelect.disabled = this.busy || st.detached;
    }

    // Remote status & PR/MR link
    if (st.remoteUrl) {
      const forgeLabel = st.forge === 'github' ? 'GitHub' : (st.forge === 'gitlab' ? 'GitLab' : 'origin');
      const ab = (st.ahead || st.behind) ? ` · ↑${st.ahead || 0} ↓${st.behind || 0}` : '';
      const scNote = st.sidecarTracked ? '' : ' · sidecars local';
      this.remoteLabel.textContent = `${forgeLabel}${ab}${scNote}`;
      this.remoteLabel.title = st.remoteUrl;
      this.btnSetRemote.hidden = true;
    } else {
      this.remoteLabel.textContent = st.sidecarTracked ? 'Local Git (no remote)' : 'Local Git (sidecars excluded)';
      this.remoteLabel.title = '';
      this.btnSetRemote.hidden = false;
    }

    if (this.prLink) {
      const safePrUrl = st.changeRequestUrl ? sanitizeActionUrl(st.changeRequestUrl) : '';
      if (safePrUrl) {
        this.prLink.href = safePrUrl;
        this.prLink.textContent = `${st.changeRequestLabel || 'Open PR'} ↗`;
        this.prLink.hidden = false;
      } else {
        this.prLink.removeAttribute('href');
        this.prLink.hidden = true;
      }
    }

    // Changed files box
    if (changeCount > 0) {
      this.changesBox.hidden = false;
      this.changesCount.textContent = `${changeCount} uncommitted ${changeCount === 1 ? 'file' : 'files'}`;
      this.changesList.innerHTML = st.files.slice(0, 40).map((f) => {
        const badge = KIND_BADGE[f.kind] || KIND_BADGE.modified;
        const jumpTarget = this._resolveWorkspaceTargetForChangedPath(f.path);
        const nameEl = jumpTarget
          ? `<button type="button" class="git-change-file-btn" data-git-open-file="${escapeHTML(jumpTarget)}" title="Open ${escapeHTML(jumpTarget)}">${escapeHTML(f.path)}</button>`
          : `<span class="git-change-file-static" title="${escapeHTML(f.path)}">${escapeHTML(f.path)}</span>`;
        const canDiff = Boolean(jumpTarget && f.kind !== 'deleted' && this.ws.current.files.has(jumpTarget));
        const diffBtnEl = canDiff
          ? `<button type="button" class="git-change-diff-btn" data-git-diff-file="${escapeHTML(jumpTarget)}" aria-label="View Git diff for ${escapeHTML(jumpTarget)}" title="View diff against HEAD">Diff</button>`
          : '';
        return `
          <li class="git-change-item">
            <span class="git-status-pill" data-tone="${badge.tone}" title="${badge.label}">${badge.code}</span>
            ${nameEl}
            ${diffBtnEl}
          </li>
        `;
      }).join('');
    } else {
      this.changesBox.hidden = true;
      this.changesList.innerHTML = '';
    }

    const hasRemote = Boolean(st.remoteUrl);
    const hasUnsaved = this.ws.hasAnyUnsaved();
    if (this.btnCommit) this.btnCommit.disabled = this.busy || (changeCount === 0 && !hasUnsaved);
    if (this.btnPull) this.btnPull.disabled = this.busy || !hasRemote;
    if (this.btnPush) this.btnPush.disabled = this.busy || !hasRemote;
    if (this.btnSync) this.btnSync.disabled = this.busy || !hasRemote;
    if (changeCount === 0 && hasUnsaved) {
      this.syncLiveEditorDirtyState();
    }
  }

  _setBusy(flag) {
    this.busy = flag;
    this._renderDrawerPanel();
  }

  async handleInitGit() {
    if (!this.ws.canWriteCurrent || this.busy) return;
    this._setFeedback('');
    this._setBusy(true);
    try {
      await this.ws.flushPendingSave();
      const res = await api.initWorkspaceGit(this.ws.current.id, {
        defaultBranch: 'main',
        sidecarTracked: true,
      });
      this.ws.current.vcsMode = 'git';
      this._applyStatus(res.git);
      await this.ws.refreshWorkspaceList();
      this._setFeedback('Initialized Git repository (tracking .proof-forest.json sidecars).');
      this.announce('Initialized Git repository');
    } catch (err) {
      this._setFeedback(err, { isError: true });
    } finally {
      this._setBusy(false);
    }
  }

  async handleManualRefresh() {
    if (!this.ws.current.id || this.busy) return;
    this._setFeedback('');
    this._setBusy(true);
    try {
      await this.ws.flushPendingSave();
      // Reload disk workspace (which also refreshes Git status) so external CLI edits reflect immediately
      await this.ws.openWorkspace(this.ws.current.id, this.ws.current.activePath);
      this.announce('Refreshed workspace files and Git status from disk');
    } catch (err) {
      this._setFeedback(err, { isError: true });
    } finally {
      this._setBusy(false);
    }
  }

  async handleSwitchBranch(branch, create) {
    if (!this.ws.canWriteCurrent || this.busy) return;
    this._setFeedback('');
    this._setBusy(true);
    try {
      await this.ws.flushPendingSave();
      const res = await api.switchWorkspaceGitBranch(this.ws.current.id, { branch, create });
      if (this.branchForm) this.branchForm.hidden = true;
      if (res.workspace) {
        await this.ws.applyGitSnapshot(res.workspace, { fitAfter: false, clearFiles: true, refreshList: true });
      }
      this._applyStatus(res.git);
      this.announce(`Switched to branch ${branch}`);
    } catch (err) {
      this._setFeedback(err, { isError: true });
      if (this.branchSelect && this.status?.branch) {
        this.branchSelect.value = this.status.branch;
      }
    } finally {
      this._setBusy(false);
    }
  }

  async handleCommit() {
    if (!this.ws.canWriteCurrent || this.busy) return;
    const message = this.commitInput?.value.trim() || '';
    if (!message) {
      this.commitInput?.focus();
      this._setFeedback('Enter a commit message before committing.', { isError: true });
      return;
    }
    this._setFeedback('');
    this._setBusy(true);
    try {
      await this.ws.flushPendingSave();
      const res = await api.commitWorkspaceGit(this.ws.current.id, { message });
      if (this.commitInput) this.commitInput.value = '';
      this._applyStatus(res.git);
      await this.ws.refreshWorkspaceList();
      this._setFeedback(`Committed ${res.commitHash || ''}: ${res.subject || message}`);
      this.announce(`Committed ${res.commitHash || ''}`);
    } catch (err) {
      this._setFeedback(err, { isError: true });
    } finally {
      this._setBusy(false);
    }
  }

  async handleSync(mode) {
    if (!this.ws.canWriteCurrent || this.busy) return;
    if (!this.status?.remoteUrl) {
      this.openSettingsDialog({ focusRemote: true });
      return;
    }
    this._setFeedback('');
    this._setBusy(true);
    try {
      await this.ws.flushPendingSave();
      const res = await api.syncWorkspaceGit(this.ws.current.id, { mode });
      if (res.workspace) {
        await this.ws.applyGitSnapshot(res.workspace, { fitAfter: false, clearFiles: false, refreshList: true });
      } else {
        await this.ws.refreshWorkspaceList();
      }
      this._applyStatus(res.git);
      this._setFeedback(`Git ${res.summary || 'sync completed'}.`);
      this.announce(`Git ${res.summary || 'sync completed'}`);
    } catch (err) {
      const isAuthErr = err.status === 502 || /authentication|token|deploy key|permission/i.test(err.message || '');
      this._setFeedback(err, { isError: true, offerAuth: isAuthErr });
    } finally {
      this._setBusy(false);
    }
  }

  async handleDiscardAll() {
    if (!this.ws.canWriteCurrent || this.busy || !this.status?.files?.length) return;
    const count = this.status.files.length;
    if (this.askConfirmation) {
      const ok = await this.askConfirmation({
        title: 'Discard Uncommitted Git Changes?',
        desc: `Revert ${count} modified or untracked ${count === 1 ? 'file' : 'files'} back to HEAD?`,
        note: 'This cannot be undone.',
        confirmLabel: 'Discard Changes',
      });
      if (!ok) return;
    }
    this._setFeedback('');
    this._setBusy(true);
    try {
      this.ws._clearAutoSaveTimer?.({ resetWindow: true });
      await this.ws.waitForInFlightSaves?.();
      const res = await api.discardWorkspaceGit(this.ws.current.id, {});
      if (res.workspace) {
        await this.ws.applyGitSnapshot(res.workspace, { fitAfter: false, clearFiles: true, refreshList: true });
      }
      this._applyStatus(res.git);
      this.announce('Discarded uncommitted changes');
    } catch (err) {
      this._setFeedback(err, { isError: true });
    } finally {
      this._setBusy(false);
    }
  }

  async openCloneDialog() {
    if (!this.cloneDialog) return;
    this.syncCredentialPolicyUI();
    renderActionableErrorBanner(this.cloneError, '');
    if (this.cloneTrackSidecar) this.cloneTrackSidecar.checked = true;
    if (this.allowManualCredentials) {
      await this._loadCredentialsQuiet();
      this._updateCloneAuthHint();
    }
    this.cloneDialog.showModal();
    this.cloneUrlInput?.focus();
  }

  _updateCloneAuthHint() {
    if (!this.cloneAuthHint) return;
    const parts = [];
    if (this.ambientEnabled || this.ws.session.gitAmbientEnabled) {
      parts.push('Local OS Git / SSH credentials active');
    }
    if (this.credentials.length > 0) {
      parts.push(`${this.credentials.length} saved host ${this.credentials.length === 1 ? 'credential' : 'credentials'}`);
    }
    if (this.sharedConfigured) {
      parts.push('Server shared credentials available');
    }
    this.cloneAuthHint.textContent = parts.length > 0
      ? parts.join(' · ')
      : 'Public HTTPS repos clone directly; add a token or SSH key for private repos.';
  }

  async handleCloneSubmit() {
    const remoteUrl = this.cloneUrlInput?.value.trim() || '';
    if (!remoteUrl) return;
    const branch = this.cloneBranchInput?.value.trim() || '';
    const title = this.cloneTitleInput?.value.trim() || '';
    const sidecarTracked = this.cloneTrackSidecar ? this.cloneTrackSidecar.checked : true;

    renderActionableErrorBanner(this.cloneError, '');
    if (this.btnCloneSubmit) {
      this.btnCloneSubmit.disabled = true;
      this.btnCloneSubmit.textContent = 'Cloning…';
    }
    try {
      const res = await this.ws.cloneGitRepository({ remoteUrl, branch, title, sidecarTracked });
      if (res?.git) {
        this._applyStatus(res.git);
      }
      this.cloneForm?.reset();
      if (this.cloneTrackSidecar) this.cloneTrackSidecar.checked = true;
      this.cloneDialog?.close();
      this.announce(`Cloned repository into workspace "${res.workspace?.title || ''}"`);
    } catch (err) {
      renderActionableErrorBanner(this.cloneError, err, { onBeforeNavigate: this.onBeforeNavigate });
    } finally {
      if (this.btnCloneSubmit) {
        this.btnCloneSubmit.disabled = false;
        this.btnCloneSubmit.textContent = 'Clone Workspace';
      }
    }
  }

  async openSettingsDialog({ focusRemote = false } = {}) {
    if (!this.settingsDialog) return;
    this.syncCredentialPolicyUI();
    this._setSettingsFeedback('');
    if (this.allowManualCredentials) {
      await this._loadCredentialsQuiet();
    } else {
      this.credentials = [];
    }

    const writableGit = Boolean(this.ws.canWriteCurrent && this.status?.initialized);
    if (this.wsConfigSection) {
      this.wsConfigSection.hidden = !writableGit;
    }
    if (writableGit) {
      if (this.remoteUrlInput) this.remoteUrlInput.value = this.status.remoteUrl || '';
      if (this.wsTrackSidecar) this.wsTrackSidecar.checked = this.status.sidecarTracked !== false;
      if (this.wsAuthPill) {
        this.wsAuthPill.textContent = `auth: ${this.status.authSource || 'none'}`;
      }
      if (this.allowManualCredentials) {
        this._renderDeployKeyState(this.status.deployPublicKey || '');
      }
    }

    if (this.ambientPill) {
      this.ambientPill.hidden = !(this.ambientEnabled || this.ws.session.gitAmbientEnabled);
    }
    if (this.allowManualCredentials) {
      this._renderCredentialsList();
    }
    this.settingsDialog.showModal();
    if (focusRemote && writableGit) {
      this.remoteUrlInput?.focus();
    }
  }

  _renderDeployKeyState(pubKey) {
    const hasKey = Boolean(pubKey);
    if (this.deployKeyRow) this.deployKeyRow.hidden = !hasKey;
    if (this.deployKeyOutput) this.deployKeyOutput.value = pubKey || '';
    if (this.btnGenDeployKey) {
      this.btnGenDeployKey.textContent = hasKey ? 'Rotate Key' : 'Generate Deploy Key';
    }
    const curRem = this.remoteUrlInput?.value.trim() || this.status?.remoteUrl || '';
    if (this.btnUseSSHRemote) {
      this.btnUseSSHRemote.hidden = !(hasKey && curRem.startsWith('https://'));
    }
  }

  _setSettingsFeedback(msgOrErr = '', isError = false) {
    renderActionableErrorBanner(this.settingsFeedback, msgOrErr, {
      isSuccess: Boolean(msgOrErr && !isError),
      onBeforeNavigate: this.onBeforeNavigate,
    });
  }

  async handleSaveRemote({ useDeployKey = false } = {}) {
    if (!this.ws.canWriteCurrent) return;
    const remoteUrl = this.remoteUrlInput?.value.trim() || '';
    this._setSettingsFeedback('');
    try {
      const res = await api.updateWorkspaceGitConfig(this.ws.current.id, {
        remoteUrl,
        useDeployKey,
      });
      this._applyStatus(res.git);
      if (this.remoteUrlInput && res.git?.remoteUrl !== undefined) {
        this.remoteUrlInput.value = res.git.remoteUrl;
      }
      if (this.wsAuthPill && res.git) {
        this.wsAuthPill.textContent = `auth: ${res.git.authSource || 'none'}`;
      }
      this._renderDeployKeyState(res.git?.deployPublicKey || '');
      this._setSettingsFeedback(remoteUrl ? 'Saved remote origin URL.' : 'Removed remote origin.');
    } catch (err) {
      this._setSettingsFeedback(err, true);
    }
  }

  async handleToggleSidecarTracking(tracked) {
    if (!this.ws.canWriteCurrent) return;
    this._setSettingsFeedback('');
    try {
      const res = await api.updateWorkspaceGitConfig(this.ws.current.id, {
        sidecarTracked: Boolean(tracked),
      });
      this._applyStatus(res.git);
      this._setSettingsFeedback(
        tracked
          ? 'Sidecar .proof-forest.json files are now tracked in Git.'
          : 'Sidecar .proof-forest.json files are now ignored locally via .git/info/exclude.',
      );
    } catch (err) {
      if (this.wsTrackSidecar) this.wsTrackSidecar.checked = !tracked;
      this._setSettingsFeedback(err, true);
    }
  }

  async handleGenerateDeployKey(regenerate = false) {
    if (!this.ws.canWriteCurrent) return;
    if (regenerate && this.askConfirmation) {
      const ok = await this.askConfirmation({
        title: 'Rotate Workspace Deploy Key?',
        desc: 'Generate a new Ed25519 SSH keypair for this workspace? Any previous public key registered on GitHub or GitLab will stop working.',
        confirmLabel: 'Rotate Key',
      });
      if (!ok) return;
    }
    this._setSettingsFeedback('');
    try {
      const res = await api.ensureWorkspaceDeployKey(this.ws.current.id, { regenerate });
      if (res.git) this._applyStatus(res.git);
      this._renderDeployKeyState(res.publicKey || '');
      if (this.wsAuthPill && res.git) {
        this.wsAuthPill.textContent = `auth: ${res.git.authSource || 'deploy_key'}`;
      }
      this._setSettingsFeedback('Generated workspace Ed25519 SSH deploy key. Copy and add it to your repository Deploy Keys.');
    } catch (err) {
      this._setSettingsFeedback(err, true);
    }
  }

  async _loadCredentialsQuiet() {
    if (!this.ws.session.canPersist || !this.allowManualCredentials) return;
    try {
      const data = await api.listGitCredentials({ silent: true });
      this.credentials = data.credentials || [];
      this.ambientEnabled = Boolean(data.ambientEnabled);
      this.sharedConfigured = Boolean(data.sharedConfigured);
    } catch {
      this.credentials = [];
    }
  }

  _renderCredentialsList() {
    if (!this.credsList) return;
    if (this.credentials.length === 0) {
      this.credsList.innerHTML = `<li class="git-cred-empty">No saved per-host tokens or SSH keys yet.</li>`;
      return;
    }
    this.credsList.innerHTML = this.credentials.map((c) => {
      const kindLabel = c.kind === 'ssh_key' ? 'SSH Key' : 'PAT';
      const forgeTag = c.forge && c.forge !== 'generic' ? ` · ${c.forge}` : '';
      const authorTag = c.authorName ? ` · ${c.authorName}` : '';
      return `
        <li class="git-cred-item">
          <div class="git-cred-info">
            <span class="git-cred-host">${escapeHTML(c.host)}</span>
            <span class="git-meta-text">${escapeHTML(kindLabel + forgeTag)} · <code>${escapeHTML(c.secretHint)}</code>${escapeHTML(authorTag)}</span>
          </div>
          <button
            type="button"
            class="flat-btn compact is-danger"
            data-cred-delete="${escapeHTML(c.id)}"
            data-cred-host="${escapeHTML(c.host)}"
            aria-label="Remove credential for ${escapeHTML(c.host)}"
          >Remove</button>
        </li>
      `;
    }).join('');
  }

  async handleSaveCredential() {
    const host = this.credHost?.value.trim() || '';
    const forge = this.credForge?.value || 'generic';
    const kind = this.credKind?.value || 'pat';
    const secret = kind === 'ssh_key'
      ? (this.credSsh?.value.trim() || '')
      : (this.credToken?.value.trim() || '');
    if (!host || !secret) {
      this._setSettingsFeedback('Enter both the Git host and the token / private key.', true);
      return;
    }

    this._setSettingsFeedback('');
    const submitBtn = document.getElementById('btn-save-git-cred');
    if (submitBtn) submitBtn.disabled = true;
    try {
      const data = await api.upsertGitCredential({
        host,
        forge,
        kind,
        secret,
        authorName: this.credAuthorName?.value.trim() || undefined,
        authorEmail: this.credAuthorEmail?.value.trim() || undefined,
        verify: Boolean(kind === 'pat' && this.credVerify?.checked),
      });
      this.credentials = data.credentials || [];
      if (this.credToken) this.credToken.value = '';
      if (this.credSsh) this.credSsh.value = '';
      this._renderCredentialsList();
      if (this.status?.initialized) {
        await this.refreshStatus();
        if (this.wsAuthPill && this.status) {
          this.wsAuthPill.textContent = `auth: ${this.status.authSource || 'user'}`;
        }
      }
      this._setSettingsFeedback(`Saved ${kind === 'ssh_key' ? 'SSH key' : 'access token'} for ${data.credential?.host || host}.`);
    } catch (err) {
      this._setSettingsFeedback(err, true);
    } finally {
      if (submitBtn) submitBtn.disabled = false;
    }
  }

  async handleDeleteCredential(id, host) {
    if (!id) return;
    this._setSettingsFeedback('');
    try {
      const data = await api.deleteGitCredential(id);
      this.credentials = data.credentials || [];
      this._renderCredentialsList();
      if (this.status?.initialized) {
        await this.refreshStatus();
        if (this.wsAuthPill && this.status) {
          this.wsAuthPill.textContent = `auth: ${this.status.authSource || 'none'}`;
        }
      }
      this._setSettingsFeedback(`Removed credential for ${host}.`);
    } catch (err) {
      this._setSettingsFeedback(err, true);
    }
  }
}

function toSSHUrlClient(rawUrl) {
  try {
    const u = new URL(rawUrl);
    if (u.protocol !== 'https:' && u.protocol !== 'http:') return '';
    const repoPath = u.pathname.replace(/^\/+|\/+$/g, '').replace(/\.git$/i, '');
    if (!u.hostname || !repoPath) return '';
    if (u.port) {
      return `ssh://git@${u.hostname}:${u.port}/${repoPath}.git`;
    }
    return `git@${u.hostname}:${repoPath}.git`;
  } catch {
    return '';
  }
}
