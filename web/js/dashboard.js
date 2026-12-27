// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Workspace Portal & Manager Modal Controller
// Provides deterministic personal workspace management, server-wide `Members` / `Public` portal search,
// environment filtering, and 1-click Quick Switcher pinning without perturbing active workspace state.

import { isAbortError } from './api.js';
import { createSvgSpriteIcon as createSpriteIcon } from './math.js';

const PAGE_LIMIT = 50;

function formatShortDate(iso) {
  if (!iso) return '';
  const d = new Date(iso);
  if (Number.isNaN(d.getTime())) return '';
  try {
    return new Intl.DateTimeFormat(undefined, {
      year: 'numeric',
      month: 'short',
      day: 'numeric',
    }).format(d);
  } catch {
    return iso.slice(0, 10);
  }
}

export class WorkspaceDashboardController {
  constructor({
    ws,
    api,
    announceStatus,
    describeEnv,
    onOpenWorkspace,
    onForkWorkspace,
    onDeleteWorkspace,
    onCreateBlank,
    onImportFiles,
    onCloneGit,
    onOpenGitHub,
  }) {
    this.ws = ws;
    this.api = api;
    this.announceStatus = announceStatus;
    this.describeEnv = describeEnv;
    this.onOpenWorkspace = onOpenWorkspace;
    this.onForkWorkspace = onForkWorkspace;
    this.onDeleteWorkspace = onDeleteWorkspace;
    this.onCreateBlank = onCreateBlank;
    this.onImportFiles = onImportFiles;
    this.onCloneGit = onCloneGit;
    this.onOpenGitHub = onOpenGitHub;

    this.dialog = document.getElementById('ws-browser-dialog');
    this.dialogTitle = document.getElementById('ws-browser-dialog-title');
    this.dialogDesc = document.getElementById('ws-browser-dialog-desc');
    this.tabMineBtn = document.getElementById('ws-tab-mine');
    this.tabPortalBtn = document.getElementById('ws-tab-portal');
    this.tabSamplesBtn = document.getElementById('ws-tab-samples');
    this.tabMineCount = document.getElementById('ws-tab-mine-count');
    this.tabPortalCount = document.getElementById('ws-tab-portal-count');
    this.tabSamplesCount = document.getElementById('ws-tab-samples-count');
    this.createBar = document.getElementById('ws-browser-create-bar');
    this.btnNewBlank = document.getElementById('btn-dash-new-blank');
    this.btnImport = document.getElementById('btn-dash-import');
    this.btnGithub = document.getElementById('btn-dash-github');
    this.btnClone = document.getElementById('btn-dash-clone');
    this.searchInput = document.getElementById('ws-browser-search');
    this.envSelect = document.getElementById('ws-browser-env-filter');
    this.sortSelect = document.getElementById('ws-browser-sort');
    this.listEl = document.getElementById('ws-browser-list');
    this.emptyEl = document.getElementById('ws-browser-empty');
    this.summaryEl = document.getElementById('ws-browser-summary');
    this.moreBtn = document.getElementById('btn-ws-browser-more');

    this.activeTab = 'mine';
    this.items = [];
    this.total = 0;
    this.offset = 0;
    this.renamingId = '';
    this._searchTimer = null;
    this._reqSeq = 0;

    this._bindEvents();
  }

  get isOpen() {
    return Boolean(this.dialog?.open);
  }

  close() {
    if (this.dialog?.open) {
      this.dialog.close();
    }
  }

  _availableTabs() {
    const sess = this.ws.session;
    const canMine = Boolean(sess.canPersist);
    const canPortal = Boolean(
      this.ws.isSharedAuthMode &&
      sess.authenticated &&
      sess.allowPublicListing !== false,
    );
    const canSamples = Boolean(sess.canExecute);
    return { canMine, canPortal, canSamples };
  }

  _syncTabControls(preferredTab = '') {
    const { canMine, canPortal, canSamples } = this._availableTabs();
    if (this.tabMineBtn) this.tabMineBtn.hidden = !canMine;
    if (this.tabPortalBtn) this.tabPortalBtn.hidden = !canPortal;
    if (this.tabSamplesBtn) this.tabSamplesBtn.hidden = !canSamples;

    let next = preferredTab || this.activeTab;
    const isAllowed = (t) =>
      (t === 'mine' && canMine) ||
      (t === 'portal' && canPortal) ||
      (t === 'samples' && canSamples);

    if (!isAllowed(next)) {
      if (canMine) next = 'mine';
      else if (canPortal) next = 'portal';
      else next = 'samples';
    }
    this.activeTab = next;

    for (const [btn, tab] of [
      [this.tabMineBtn, 'mine'],
      [this.tabPortalBtn, 'portal'],
      [this.tabSamplesBtn, 'samples'],
    ]) {
      if (btn) {
        btn.setAttribute('aria-pressed', String(this.activeTab === tab));
      }
    }

    if (this.dialogTitle) {
      this.dialogTitle.textContent = canPortal
        ? 'Workspaces & Server Portal'
        : 'Manage Workspaces';
    }
    if (this.dialogDesc) {
      this.dialogDesc.textContent = canPortal
        ? 'Manage your projects, search workspaces shared on this server, and pin items to your Quick Switcher.'
        : 'Search your projects, filter by prover environment, and pin items to your Quick Switcher.';
    }
    if (this.searchInput) {
      this.searchInput.placeholder = this.activeTab === 'portal'
        ? 'Search by title, description, or @author…'
        : 'Search by title or description…';
    }

    const canGitHub = Boolean(this.ws.canOpenGitHub);
    if (this.createBar) {
      this.createBar.hidden = !(canMine || canGitHub);
    }
    if (this.btnNewBlank) {
      this.btnNewBlank.hidden = !canMine;
    }
    if (this.btnImport) {
      this.btnImport.hidden = !canMine;
    }
    if (this.btnGithub) {
      this.btnGithub.hidden = !canGitHub;
    }
    if (this.btnClone) {
      this.btnClone.hidden = !(canMine && this.ws.session.gitDetected);
    }

    this._syncSortOptions();
    this._syncCountBadges(
      this.ws.ownedTotal,
      this.ws.portalTotal,
      this.ws.samplesTotal || this.ws.sampleWorkspaces?.length || 0,
    );
  }

  _syncCountBadges(ownedTotal, portalTotal, samplesTotal) {
    if (this.tabMineCount) {
      this.tabMineCount.textContent = String(Math.max(0, Number(ownedTotal || 0)));
    }
    if (this.tabPortalCount) {
      this.tabPortalCount.textContent = String(Math.max(0, Number(portalTotal || 0)));
    }
    if (this.tabSamplesCount) {
      this.tabSamplesCount.textContent = String(Math.max(0, Number(samplesTotal || 0)));
    }
  }

  _syncEnvironmentFilterOptions() {
    if (!this.envSelect) return;
    const prev = this.envSelect.value || '';
    const envs = Array.isArray(this.ws.session.environments) ? this.ws.session.environments : [];
    const opts = [];

    const allOpt = document.createElement('option');
    allOpt.value = '';
    allOpt.textContent = 'All Environments';
    opts.push(allOpt);

    for (const env of envs) {
      if (!env?.id) continue;
      const opt = document.createElement('option');
      opt.value = env.id;
      const info = typeof this.describeEnv === 'function'
        ? this.describeEnv(env, { includeProofOnlySuffix: envs.length > 1 })
        : { label: env.displayName || env.id };
      opt.textContent = info.label;
      opts.push(opt);
    }

    this.envSelect.replaceChildren(...opts);
    this.envSelect.hidden = envs.length <= 1;
    if (opts.some((o) => o.value === prev)) {
      this.envSelect.value = prev;
    }
  }

  _syncSortOptions() {
    if (!this.sortSelect) return;
    if (this.activeTab === 'samples') {
      this.sortSelect.hidden = true;
      return;
    }
    this.sortSelect.hidden = false;
    const prev = this.sortSelect.value;
    const defs = this.activeTab === 'mine'
      ? [
          { value: 'recent', label: 'Sort: Last Opened' },
          { value: 'updated', label: 'Sort: Last Updated' },
          { value: 'title', label: 'Sort: Title A–Z' },
        ]
      : [
          { value: 'updated', label: 'Sort: Last Updated' },
          { value: 'title', label: 'Sort: Title A–Z' },
        ];

    const opts = defs.map((d) => {
      const o = document.createElement('option');
      o.value = d.value;
      o.textContent = d.label;
      return o;
    });
    this.sortSelect.replaceChildren(...opts);
    if (defs.some((d) => d.value === prev)) {
      this.sortSelect.value = prev;
    } else {
      this.sortSelect.value = defs[0].value;
    }
  }

  async open(preferredTab = '') {
    if (!this.dialog || !this.ws.session.canExecute) return;
    this.renamingId = '';
    this._syncEnvironmentFilterOptions();
    this._syncTabControls(preferredTab);
    if (!this.dialog.open) {
      this.dialog.showModal();
    }
    queueMicrotask(() => {
      this.searchInput?.focus();
    });
    await this.refresh({ resetOffset: true });
  }

  async refresh({ resetOffset = true } = {}) {
    if (!this.dialog || !this.ws.session.canExecute) return;
    if (resetOffset) {
      this.offset = 0;
      this.items = [];
    }
    const seq = ++this._reqSeq;
    const q = (this.searchInput?.value || '').trim();
    const env = (this.envSelect?.value || '').trim();
    const sort = this.activeTab === 'samples' ? '' : (this.sortSelect?.value || '');

    try {
      const res = await this.api.listWorkspaces({
        scope: this.activeTab,
        q,
        env,
        sort,
        limit: PAGE_LIMIT,
        offset: this.offset,
      });
      if (seq !== this._reqSeq) return;

      if (Array.isArray(res.pinnedIds)) {
        this.ws.pinnedIds = new Set(res.pinnedIds);
      }
      if (res.ownedTotal !== undefined) this.ws.ownedTotal = Number(res.ownedTotal || 0);
      if (res.portalTotal !== undefined) this.ws.portalTotal = Number(res.portalTotal || 0);
      if (res.samplesTotal !== undefined) this.ws.samplesTotal = Number(res.samplesTotal || 0);
      this._syncCountBadges(
        this.ws.ownedTotal,
        this.ws.portalTotal,
        this.ws.samplesTotal || this.ws.sampleWorkspaces?.length || 0,
      );

      const batch = Array.isArray(res.workspaces) ? res.workspaces : [];
      this.items = resetOffset ? batch : [...this.items, ...batch];
      this.total = Number(res.total ?? this.items.length);
      this._renderRows();
    } catch (err) {
      if (isAbortError(err) || seq !== this._reqSeq) return;
      this.announceStatus?.(`Failed to load workspaces: ${err.message}`);
    }
  }

  _renderRows() {
    if (!this.listEl) return;

    if (this.items.length === 0) {
      this.listEl.replaceChildren();
      if (this.emptyEl) {
        const hasQuery = Boolean((this.searchInput?.value || '').trim() || (this.envSelect?.value || '').trim());
        this.emptyEl.hidden = false;
        this.emptyEl.textContent = hasQuery
          ? 'No workspaces match the current search or environment filter.'
          : this.activeTab === 'portal'
            ? 'No shared workspaces have been published to the server portal yet.'
            : this.activeTab === 'mine'
              ? 'You do not have any saved workspaces yet. Create a blank project or fork a sample.'
              : 'No built-in samples available.';
      }
    } else {
      if (this.emptyEl) this.emptyEl.hidden = true;
      this.listEl.replaceChildren(...this.items.map((item) => this._buildRowEl(item)));
    }

    if (this.summaryEl) {
      this.summaryEl.textContent = this.total > 0
        ? `Showing ${this.items.length} of ${this.total}`
        : '0 workspaces';
    }
    if (this.moreBtn) {
      this.moreBtn.hidden = this.items.length >= this.total;
    }
  }

  _buildRowEl(item) {
    const li = document.createElement('li');
    li.className = 'ws-browser-row';
    const isCurrent = item.id === this.ws.current.id;
    if (isCurrent) {
      li.dataset.current = 'true';
    }

    const sess = this.ws.session;
    const writable = Boolean(item.canWrite && sess.canPersist);
    const canPin = Boolean(sess.canPersist && item.id && item.ownerId !== 'system');
    const isPinned = this.ws.isPinned(item.id);
    const canFork = Boolean(!writable && sess.canPersist && item.id);

    if (this.renamingId === item.id && writable) {
      const form = document.createElement('form');
      form.className = 'ws-browser-rename-form';
      form.dataset.dashRenameForm = item.id;

      const input = document.createElement('input');
      input.type = 'text';
      input.className = 'flat-input compact-input';
      input.required = true;
      input.value = item.title || item.id;
      input.setAttribute('aria-label', 'Workspace title');

      const saveBtn = document.createElement('button');
      saveBtn.type = 'submit';
      saveBtn.className = 'flat-btn primary compact';
      saveBtn.textContent = 'Save';

      const cancelBtn = document.createElement('button');
      cancelBtn.type = 'button';
      cancelBtn.className = 'flat-btn compact';
      cancelBtn.dataset.dashRenameCancel = '1';
      cancelBtn.textContent = 'Cancel';

      form.append(input, saveBtn, cancelBtn);
      li.appendChild(form);
      queueMicrotask(() => {
        input.focus();
        input.select();
      });
      return li;
    }

    const openBtn = document.createElement('button');
    openBtn.type = 'button';
    openBtn.className = 'ws-browser-main';
    openBtn.dataset.dashOpen = item.id;
    openBtn.setAttribute('aria-current', isCurrent ? 'true' : 'false');

    const titleLine = document.createElement('div');
    titleLine.className = 'ws-browser-title-row';

    const titleSpan = document.createElement('span');
    titleSpan.className = 'ws-browser-title';
    titleSpan.textContent = item.title || item.id;
    titleLine.appendChild(titleSpan);

    if (isCurrent) {
      const curChip = document.createElement('span');
      curChip.className = 'ws-chip';
      curChip.dataset.tone = 'outline';
      curChip.textContent = 'active';
      titleLine.appendChild(curChip);
    }

    const metaLine = document.createElement('div');
    metaLine.className = 'ws-browser-meta-row';

    if (item.ownerId === 'system') {
      const chip = document.createElement('span');
      chip.className = 'ws-chip';
      chip.textContent = 'sample';
      metaLine.appendChild(chip);
    } else if (!writable && item.ownerLabel) {
      const ownerChip = document.createElement('span');
      ownerChip.className = 'ws-chip';
      ownerChip.textContent = `@${item.ownerLabel}`;
      metaLine.appendChild(ownerChip);
    }

    if (this.ws.isSharedAuthMode && item.ownerId !== 'system') {
      const visChip = document.createElement('span');
      visChip.className = 'ws-chip';
      if (item.visibility === 'public') {
        visChip.textContent = 'public link';
        visChip.dataset.tone = 'mint';
      } else if (item.visibility === 'members') {
        visChip.textContent = 'members';
        visChip.dataset.tone = 'sky';
      } else {
        visChip.textContent = 'private';
        visChip.dataset.tone = 'muted';
      }
      metaLine.appendChild(visChip);
    }

    if (item.environmentId) {
      const envObj = this.ws.getEnvironmentById(item.environmentId);
      const envChip = document.createElement('span');
      envChip.className = 'ws-chip';
      const info = envObj && typeof this.describeEnv === 'function'
        ? this.describeEnv(envObj)
        : { label: item.environmentId, tone: '' };
      envChip.textContent = info.label;
      if (info.tone) {
        envChip.dataset.tone = info.tone;
      }
      metaLine.appendChild(envChip);
    }

    if (item.vcsMode === 'git') {
      const gitChip = document.createElement('span');
      gitChip.className = 'ws-chip';
      gitChip.textContent = `git · ${item.gitBranch || 'HEAD'}`;
      metaLine.appendChild(gitChip);
    }

    const filesSpan = document.createElement('span');
    filesSpan.className = 'ws-browser-subtext';
    const fileLabel = `${item.fileCount || 1} ${(item.fileCount || 1) === 1 ? 'file' : 'files'}`;
    const dateStr = item.ownerId === 'system' ? '' : formatShortDate(item.updatedAt);
    filesSpan.textContent = dateStr ? `${fileLabel} · ${dateStr}` : fileLabel;
    metaLine.appendChild(filesSpan);

    openBtn.append(titleLine, metaLine);

    if (item.description) {
      const descP = document.createElement('span');
      descP.className = 'ws-browser-desc';
      descP.textContent = item.description;
      openBtn.appendChild(descP);
    }

    li.appendChild(openBtn);

    const actions = document.createElement('div');
    actions.className = 'ws-browser-actions';

    if (canPin) {
      const pinBtn = document.createElement('button');
      pinBtn.type = 'button';
      pinBtn.className = 'flat-btn compact ws-pin-btn';
      pinBtn.dataset.dashPin = item.id;
      pinBtn.dataset.dashTitle = item.title || item.id;
      pinBtn.setAttribute('aria-pressed', String(isPinned));
      pinBtn.title = isPinned
        ? 'Unpin from Quick Switcher'
        : 'Pin to Quick Switcher';
      pinBtn.setAttribute(
        'aria-label',
        `${isPinned ? 'Unpin' : 'Pin'} ${item.title || item.id}`,
      );
      pinBtn.appendChild(createSpriteIcon('#ico-pin', 12));
      const lbl = document.createElement('span');
      lbl.textContent = isPinned ? 'Pinned' : 'Pin';
      pinBtn.appendChild(lbl);
      actions.appendChild(pinBtn);
    }

    if (canFork) {
      const forkBtn = document.createElement('button');
      forkBtn.type = 'button';
      forkBtn.className = 'flat-btn compact';
      forkBtn.dataset.dashFork = item.id;
      forkBtn.title = 'Fork writable copy into My Workspaces';
      forkBtn.setAttribute('aria-label', `Fork ${item.title || item.id}`);
      forkBtn.appendChild(createSpriteIcon('#ico-fork', 12));
      const lbl = document.createElement('span');
      lbl.textContent = 'Fork';
      forkBtn.appendChild(lbl);
      actions.appendChild(forkBtn);
    }

    if (writable) {
      const renBtn = document.createElement('button');
      renBtn.type = 'button';
      renBtn.className = 'ws-pop-icon-btn';
      renBtn.dataset.dashRename = item.id;
      renBtn.title = 'Rename workspace';
      renBtn.setAttribute('aria-label', `Rename ${item.title || item.id}`);
      renBtn.appendChild(createSpriteIcon('#ico-edit', 12));
      actions.appendChild(renBtn);

      const delBtn = document.createElement('button');
      delBtn.type = 'button';
      delBtn.className = 'ws-pop-icon-btn is-danger';
      delBtn.dataset.dashDel = item.id;
      delBtn.dataset.dashTitle = item.title || item.id;
      delBtn.title = 'Delete workspace';
      delBtn.setAttribute('aria-label', `Delete ${item.title || item.id}`);
      delBtn.appendChild(createSpriteIcon('#ico-trash', 13));
      actions.appendChild(delBtn);
    }

    li.appendChild(actions);
    return li;
  }

  _bindEvents() {
    if (!this.dialog) return;

    this.dialog.addEventListener('close', () => {
      this.dialog.returnValue = '';
      this.renamingId = '';
    });

    for (const [btn, tab] of [
      [this.tabMineBtn, 'mine'],
      [this.tabPortalBtn, 'portal'],
      [this.tabSamplesBtn, 'samples'],
    ]) {
      btn?.addEventListener('click', () => {
        if (this.activeTab === tab) return;
        this.renamingId = '';
        this._syncTabControls(tab);
        this.refresh({ resetOffset: true });
      });
    }

    this.searchInput?.addEventListener('input', () => {
      if (this._searchTimer) clearTimeout(this._searchTimer);
      this._searchTimer = setTimeout(() => {
        this._searchTimer = null;
        this.refresh({ resetOffset: true });
      }, 150);
    });

    this.envSelect?.addEventListener('change', () => {
      this.refresh({ resetOffset: true });
    });

    this.sortSelect?.addEventListener('change', () => {
      this.refresh({ resetOffset: true });
    });

    this.moreBtn?.addEventListener('click', () => {
      this.offset = this.items.length;
      this.refresh({ resetOffset: false });
    });

    this.btnNewBlank?.addEventListener('click', async () => {
      this.close();
      await this.onCreateBlank?.();
    });

    this.btnImport?.addEventListener('click', () => {
      this.close();
      this.onImportFiles?.();
    });

    this.btnClone?.addEventListener('click', () => {
      this.close();
      this.onCloneGit?.();
    });

    this.btnGithub?.addEventListener('click', () => {
      this.close();
      this.onOpenGitHub?.();
    });

    this.listEl?.addEventListener('submit', async (e) => {
      const form = e.target.closest('[data-dash-rename-form]');
      if (!form) return;
      e.preventDefault();
      const wsId = form.dataset.dashRenameForm;
      const input = form.querySelector('input');
      const nextTitle = (input?.value || '').trim();
      if (!wsId || !nextTitle) return;
      try {
        await this.ws.renameWorkspace(nextTitle, wsId);
        this.renamingId = '';
        this.announceStatus?.(`Renamed workspace to "${nextTitle}"`);
        await this.refresh({ resetOffset: true });
      } catch (err) {
        this.announceStatus?.(`Rename failed: ${err.message}`);
      }
    });

    this.listEl?.addEventListener('click', async (e) => {
      const cancelBtn = e.target.closest('[data-dash-rename-cancel]');
      if (cancelBtn) {
        this.renamingId = '';
        this._renderRows();
        return;
      }

      const pinBtn = e.target.closest('[data-dash-pin]');
      if (pinBtn) {
        const wsId = pinBtn.dataset.dashPin;
        const title = pinBtn.dataset.dashTitle || wsId;
        try {
          const pinned = await this.ws.togglePin(wsId);
          this._renderRows();
          this.announceStatus?.(
            pinned
              ? `Pinned "${title}" to Quick Switcher`
              : `Unpinned "${title}" from Quick Switcher`,
          );
        } catch (err) {
          this.announceStatus?.(`Pin update failed: ${err.message}`);
        }
        return;
      }

      const forkBtn = e.target.closest('[data-dash-fork]');
      if (forkBtn) {
        const wsId = forkBtn.dataset.dashFork;
        this.close();
        await this.onForkWorkspace?.(wsId);
        return;
      }

      const renBtn = e.target.closest('[data-dash-rename]');
      if (renBtn) {
        this.renamingId = renBtn.dataset.dashRename || '';
        this._renderRows();
        return;
      }

      const delBtn = e.target.closest('[data-dash-del]');
      if (delBtn) {
        const wsId = delBtn.dataset.dashDel;
        const title = delBtn.dataset.dashTitle || wsId;
        const deleted = await this.onDeleteWorkspace?.(wsId, title);
        if (deleted && this.isOpen) {
          await this.refresh({ resetOffset: true });
        }
        return;
      }

      const openBtn = e.target.closest('[data-dash-open]');
      if (openBtn) {
        const wsId = openBtn.dataset.dashOpen;
        this.close();
        await this.onOpenWorkspace?.(wsId);
      }
    });
  }
}
