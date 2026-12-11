// Proof Forest — Multi-File Workspace & File Tree Controller
// Disk is the single source of truth for workspace files; layout lives strictly in SidecarLayout.

import { api, isAbortError } from './api.js';
import { normalizeLayout, normalizeNoteColor } from './history.js';
import {
  resolveLanguageProfile,
  getRegisteredProfiles,
  isSupportedSourcePath,
  isReservedProjectFile,
  SIDECAR_EXT,
} from './languages/index.js';

export function hasModuleImports(source, filename = '') {
  if (!source) return false;
  const profile = resolveLanguageProfile({ filename });
  return profile.hasImports(source);
}

export function canonicalLayoutSig(layout) {
  if (!layout) return '';
  const norm = {
    o: layout.orientation || 'gentzen',
    t: layout.title || '',
    trees: sortMapEntries(layout.treeOffsets),
    nodes: sortMapEntries(layout.nodeOffsets),
    folds: Object.keys(layout.foldedNodes || {}).filter((k) => layout.foldedNodes[k]).toSorted(),
    notes: (layout.notes || []).map((n) => {
      const anchor = typeof n.anchorNodeId === 'string' ? n.anchorNodeId.trim() : '';
      const color = normalizeNoteColor(n.color);
      if (anchor) {
        return {
          id: n.id,
          b: n.body || '',
          c: color,
          a: anchor,
          ox: Math.round(n.offsetX || 0),
          oy: Math.round(n.offsetY || 0),
        };
      }
      return {
        id: n.id,
        b: n.body || '',
        c: color,
        x: Math.round(n.x || 0),
        y: Math.round(n.y || 0),
      };
    }),
  };
  return JSON.stringify(norm);
}

function sortMapEntries(obj) {
  if (!obj) return [];
  return Object.keys(obj)
    .toSorted()
    .map((k) => [k, Math.round(obj[k]?.x || 0), Math.round(obj[k]?.y || 0)]);
}

export function normalizeClientSourcePath(raw, defaultExt = '.lean') {
  let s = String(raw || '').replace(/\\/g, '/').trim().replace(/^\/+/, '');
  if (!s) throw new Error(`Enter a file name (e.g. Helper${defaultExt} or TypeSafety/Helper${defaultExt}).`);
  if (s.includes('..') || s.includes(':')) {
    throw new Error('Relative parent traversal ("..") is not allowed.');
  }
  const parts = s.split('/').map((p) => p.trim()).filter(Boolean);
  if (parts.length === 0) throw new Error('File path cannot be empty.');
  for (const seg of parts) {
    if (seg === '.' || seg === '..' || seg.startsWith('.')) {
      throw new Error(`Invalid path segment "${seg}".`);
    }
  }
  let joined = parts.join('/');
  const knownExts = getRegisteredProfiles().flatMap((p) => p.extensions);
  const lower = joined.toLowerCase();
  if (!knownExts.some((ext) => lower.endsWith(ext))) {
    joined += defaultExt;
  }
  if (isReservedProjectFile(joined)) {
    throw new Error(`${parts[parts.length - 1]} is reserved; choose a module file name.`);
  }
  return joined;
}

export function buildFolderTree(fileRecords) {
  const root = { name: '', path: '', folders: new Map(), files: [] };
  const sorted = Array.from(fileRecords).toSorted((a, b) => a.path.localeCompare(b.path));
  for (const rec of sorted) {
    const segs = rec.path.split('/');
    let cur = root;
    let prefix = '';
    for (let i = 0; i < segs.length - 1; i++) {
      const dirName = segs[i];
      prefix = prefix ? `${prefix}/${dirName}` : dirName;
      if (!cur.folders.has(dirName)) {
        cur.folders.set(dirName, { name: dirName, path: prefix, folders: new Map(), files: [] });
      }
      cur = cur.folders.get(dirName);
    }
    cur.files.push(rec);
  }
  return root;
}

export class WorkspaceController {
  constructor(callbacks) {
    this.cb = callbacks;
    this.workspaces = [];
    this.templates = [];
    this.collapsedFolders = new Set();
    this.session = {
      authMode: 'none',
      authenticated: true,
      userId: '',
      canPersist: true,
      canExecute: true,
      gitDetected: false,
      gitAmbientEnabled: false,
    };
    this.current = {
      id: '',
      title: 'Proof Forest',
      description: '',
      templateId: '',
      ownerId: '',
      visibility: 'private',
      canWrite: true,
      activePath: '',
      vcsMode: '',
      gitBranch: '',
      gitRemoteUrl: '',
      sidecarTracked: true,
      sourceRev: 1,
      files: new Map(),
    };
    this._saveTimer = null;
    this._inFlightSaves = 0;
    this._elabAbort = null;
  }

  setSessionStatus(status = {}) {
    this.session = {
      authMode: status.authMode || 'none',
      authenticated: status.authenticated !== undefined ? Boolean(status.authenticated) : true,
      userId: status.userId || '',
      canPersist: status.canPersist !== undefined ? Boolean(status.canPersist) : true,
      canExecute: status.canExecute !== undefined ? Boolean(status.canExecute) : true,
      gitDetected: Boolean(status.gitDetected),
      gitAmbientEnabled: Boolean(status.gitAmbientEnabled),
    };
  }

  get isSharedAuthMode() {
    return this.session.authMode !== 'none';
  }

  get canWriteCurrent() {
    return Boolean(this.session.canPersist && this.current.id && this.current.canWrite);
  }

  /**
   * Returns in-memory sibling sources modified during a read-only playground session (or imported
   * locally without a server workspace ID) so cross-module `import` elaborations resolve cleanly.
   */
  getPlaygroundOverlayFiles(excludePath = '') {
    if (this.canWriteCurrent) return undefined;
    let overlay = null;
    for (const [p, rec] of this.current.files.entries()) {
      if (p === excludePath) continue;
      if (!this.current.id || rec.source !== rec.savedSource) {
        if (!overlay) overlay = {};
        overlay[p] = rec.source;
      }
    }
    return overlay || undefined;
  }

  get activeFile() {
    return this.current.files.get(this.current.activePath) || null;
  }

  get fileList() {
    return [...this.current.files.values()].toSorted((a, b) => a.path.localeCompare(b.path));
  }

  hasAnyUnsaved() {
    if (this._inFlightSaves > 0 || this._saveTimer !== null) return true;
    for (const f of this.current.files.values()) {
      if (f.dirty) return true;
    }
    return false;
  }

  async bootstrap(preferredWsId = '', { urlWsId = '' } = {}) {
    if (!this.session.canExecute) {
      this.workspaces = [];
      this.templates = [];
      this.cb.onWorkspaceListChanged?.();
      return;
    }

    const listData = await api.listWorkspaces();
    this.workspaces = listData.workspaces || [];
    this.templates = listData.templates || [];

    const trimmedUrlWs = String(urlWsId || '').trim();
    if (trimmedUrlWs) {
      try {
        await this.openWorkspace(trimmedUrlWs);
        return;
      } catch (err) {
        this.cb.onUrlWorkspaceRejected?.(trimmedUrlWs, err);
      }
    }

    let targetId = preferredWsId;
    if (!targetId || !this.workspaces.some((w) => w.id === targetId)) {
      const logicWs = this.workspaces.find((w) => w.id === '01-logic');
      targetId = logicWs ? logicWs.id : (this.workspaces[0]?.id || '');
    }
    if (targetId) {
      await this.openWorkspace(targetId);
    } else {
      this.cb.onWorkspaceListChanged?.();
    }
  }

  async refreshWorkspaceList() {
    const listData = await api.listWorkspaces();
    this.workspaces = listData.workspaces || [];
    if (listData.templates) this.templates = listData.templates;
    this.cb.onWorkspaceListChanged?.();
  }

  _hydrateSnapshot(snap) {
    const nextFiles = new Map();
    for (const entry of snap.files || []) {
      const prev = this.current.id === snap.id ? this.current.files.get(entry.path) : null;
      const layout = normalizeLayout(entry.layout);
      const layoutSig = canonicalLayoutSig(layout);
      nextFiles.set(entry.path, {
        path: entry.path,
        source: entry.source || '',
        savedSource: entry.source || '',
        layout,
        savedLayoutSig: layoutSig,
        dirty: false,
        saving: false,
        forest: prev?.elaboratedSource === entry.source ? prev.forest : null,
        elaboratedSource: prev?.elaboratedSource === entry.source ? prev.elaboratedSource : null,
        elaboratedAtRev: prev?.elaboratedAtRev || 0,
        camera: prev?.camera || null,
        selectedNodeId: prev?.selectedNodeId || null,
        undoStack: prev?.undoStack || [],
        redoStack: prev?.redoStack || [],
        pendingLayoutMigrations: prev?.pendingLayoutMigrations || [],
      });
    }

    this.current = {
      id: snap.id || '',
      title: snap.title || snap.id || 'Scratch Playground',
      description: snap.description || '',
      templateId: snap.templateId || '',
      ownerId: snap.ownerId || '',
      visibility: snap.visibility || 'private',
      canWrite: snap.canWrite !== undefined ? Boolean(snap.canWrite && this.session.canPersist) : Boolean(this.session.canPersist && snap.id),
      activePath: snap.activeFile || snap.files?.[0]?.path || '',
      vcsMode: snap.vcsMode || '',
      gitBranch: snap.gitBranch || '',
      gitRemoteUrl: snap.gitRemoteUrl || '',
      sidecarTracked: snap.sidecarTracked !== undefined ? Boolean(snap.sidecarTracked) : true,
      sourceRev: (this.current.sourceRev || 0) + 1,
      files: nextFiles,
    };

    if (snap.forest && this.current.activePath) {
      const active = this.current.files.get(this.current.activePath);
      if (active) {
        active.forest = snap.forest;
        active.elaboratedSource = active.source;
        active.elaboratedAtRev = this.current.sourceRev;
      }
    }
  }

  async _applySnapshot(snap, { fitAfter = true, clearFiles = false, refreshList = true, skipGitRefresh = false } = {}) {
    this._abortPendingElaboration();
    if (clearFiles) {
      this.current.files.clear();
    }
    this._hydrateSnapshot(snap);
    if (refreshList) {
      await this.refreshWorkspaceList();
    }
    const active = this.activeFile;
    if (active?.forest) {
      const shouldFit = typeof fitAfter === 'function' ? fitAfter(active) : fitAfter;
      this.cb.onActivateFile(active, { fitAfter: shouldFit });
    } else if (active && snap.elaborationSkipped) {
      this.cb.onActivateFile(active, { fitAfter: false, elaborationSkipped: snap.elaborationSkipped });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    if (!skipGitRefresh) {
      this.cb.onWorkspaceGitChanged?.(this.current.id);
    }
    return snap;
  }

  async applyGitSnapshot(snap, { fitAfter = false, clearFiles = false, refreshList = true } = {}) {
    if (!snap) return null;
    return this._applySnapshot(snap, { fitAfter, clearFiles, refreshList, skipGitRefresh: true });
  }

  async cloneGitRepository({ remoteUrl, branch = '', title = '', sidecarTracked = true }) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const res = await api.cloneGitWorkspace({
      remoteUrl,
      branch: branch || undefined,
      title: title || undefined,
      sidecarTracked,
    });
    await this._applySnapshot(res.workspace, { fitAfter: true, clearFiles: true, refreshList: true, skipGitRefresh: true });
    return res;
  }

  async openWorkspace(wsId, preferredFile = '') {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const snap = await api.openWorkspace(wsId, preferredFile);
    await this._applySnapshot(snap, { fitAfter: true, clearFiles: true, refreshList: true });
  }

  async createWorkspace({ title = '', templateId = '' } = {}) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const snap = await api.createWorkspace({ title, templateId });
    return this._applySnapshot(snap, { fitAfter: true, clearFiles: true, refreshList: true });
  }

  async forkCurrentWorkspace({ title = '' } = {}) {
    if (!this.current.id) {
      throw new Error('Cannot fork a local scratch buffer without a source workspace.');
    }
    this._abortPendingElaboration();
    this.captureOutgoingState();

    const files = [];
    for (const rec of this.current.files.values()) {
      files.push({
        path: rec.path,
        source: rec.source,
        layout: normalizeLayout(rec.layout),
        updateLayout: true,
      });
    }
    const snap = await api.forkWorkspace(this.current.id, {
      title: String(title || '').trim() || undefined,
      activeFile: this.current.activePath || undefined,
      files,
    });
    return this._applySnapshot(snap, { fitAfter: false, clearFiles: true, refreshList: true });
  }

  async setVisibility(nextVisibility) {
    if (!this.canWriteCurrent || !this.current.id) return null;
    const snap = await api.updateWorkspace(this.current.id, { visibility: nextVisibility });
    this.current.visibility = snap.visibility || nextVisibility;
    await this.refreshWorkspaceList();
    this.cb.onTreeChanged?.();
    return snap;
  }

  async renameWorkspace(newTitle, targetWsId = this.current.id) {
    const trimmed = String(newTitle || '').trim();
    const id = targetWsId || this.current.id;
    if (!trimmed || !id) return;
    const snap = await api.updateWorkspace(id, { title: trimmed });
    if (id === this.current.id) {
      this.current.title = snap.title || trimmed;
    }
    await this.refreshWorkspaceList();
    this.cb.onTreeChanged?.();
  }

  async deleteWorkspace(wsId) {
    this._abortPendingElaboration();
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    const deletingCurrent = this.current.id === wsId;
    if (this.current.id && !deletingCurrent) {
      await this.flushPendingSave();
    }
    const data = await api.deleteWorkspace(wsId);
    this.workspaces = data.workspaces || [];
    if (deletingCurrent) {
      this.current.id = '';
      this.current.activePath = '';
      this.current.files.clear();
      if (this.workspaces.length > 0) {
        await this.openWorkspace(this.workspaces[0].id);
      } else {
        this.current.title = 'Proof Forest';
        this.current.description = '';
        this.current.templateId = '';
        this.current.ownerId = '';
        this.current.visibility = 'private';
        this.current.canWrite = false;
        this.current.vcsMode = '';
        this.current.gitBranch = '';
        this.current.gitRemoteUrl = '';
        this.current.sidecarTracked = true;
        this.cb.onWorkspaceCleared?.();
        this.cb.onWorkspaceListChanged?.();
        this.cb.onTreeChanged?.();
      }
    } else {
      this.cb.onWorkspaceListChanged?.();
    }
  }

  captureOutgoingState() {
    const cur = this.activeFile;
    if (!cur) return;
    const live = this.cb.readLiveEditorAndBoardState?.();
    if (!live) return;

    if (live.source !== cur.source) {
      cur.source = live.source;
      this.current.sourceRev++;
    }
    cur.layout = normalizeLayout(live.layout);
    cur.camera = live.camera;
    cur.selectedNodeId = live.selectedNodeId;
    cur.undoStack = live.undoStack;
    cur.redoStack = live.redoStack;
    this._recomputeDirty(cur);
  }

  _recomputeDirty(rec) {
    const srcDiff = rec.source !== rec.savedSource;
    const layoutDiff = canonicalLayoutSig(rec.layout) !== rec.savedLayoutSig;
    rec.dirty = srcDiff || layoutDiff;
  }

  markEditorEdited(nextSource, currentLayout) {
    const cur = this.activeFile;
    if (!cur) return;
    cur.source = nextSource;
    if (currentLayout) cur.layout = normalizeLayout(currentLayout);
    const wasDirty = cur.dirty;
    this._recomputeDirty(cur);
    if (cur.dirty !== wasDirty) {
      this.cb.onTreeChanged?.();
    } else {
      this.cb.onSyncStatusChanged?.();
    }
  }

  scheduleLayoutAutoSave(layout) {
    const cur = this.activeFile;
    if (!cur) return;
    cur.layout = normalizeLayout(layout);
    this._recomputeDirty(cur);
    this.cb.onSyncStatusChanged?.();

    if (!this.canWriteCurrent) {
      return;
    }

    if (this._saveTimer) clearTimeout(this._saveTimer);
    this._saveTimer = setTimeout(() => {
      this._saveTimer = null;
      this.persistFileRecord(cur, { elaborate: false }).catch((err) => {
        this.cb.onSaveError?.(err);
      });
    }, 800);
  }

  async flushPendingSave() {
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    this.captureOutgoingState();
    if (!this.canWriteCurrent) {
      return;
    }
    const cur = this.activeFile;
    if (cur && cur.dirty) {
      await this.persistFileRecord(cur, { elaborate: false });
    }
  }

  async persistFileRecord(rec, { elaborate = false, setActive = false } = {}) {
    if (!rec) return null;
    return this.saveBatchFiles({
      files: [{
        path: rec.path,
        source: rec.source,
        layout: rec.layout,
        updateLayout: true,
      }],
      activePath: rec.path,
      elaborate,
      setActive,
    });
  }

  /**
   * Atomically persists one or more workspace files (single save, layout auto-save, symbol rename,
   * or multi-file Undo/Redo) when writable, or updates browser-memory playground state when read-only,
   * and optionally re-elaborates `activePath` on the server.
   */
  async saveBatchFiles({ files, activePath = this.current.activePath, elaborate = true, setActive = false }) {
    if (!Array.isArray(files) || files.length === 0) return null;
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }

    if (!this.canWriteCurrent) {
      let anySourceChanged = false;
      const savedPaths = [];
      for (const f of files) {
        const rec = this.current.files.get(f.path);
        const nextLayout = (f.updateLayout || f.layout) ? normalizeLayout(f.layout) : rec?.layout;
        if (rec) {
          if (rec.source !== f.source) {
            rec.source = f.source;
            anySourceChanged = true;
          }
          if (nextLayout) {
            rec.layout = nextLayout;
          }
          if (f.path !== activePath) {
            rec.forest = null;
            rec.elaboratedSource = null;
            rec.elaboratedAtRev = 0;
          }
          this._recomputeDirty(rec);
        }
        savedPaths.push(f.path);
      }
      if (anySourceChanged) {
        this.current.sourceRev++;
      }
      if (setActive && activePath && this.current.files.has(activePath)) {
        this.current.activePath = activePath;
      }
      let forest = null;
      if (elaborate && activePath) {
        const activeRec = this.current.files.get(activePath);
        if (activeRec) {
          const sendingSource = activeRec.source;
          forest = await api.elaborate({
            workspaceId: this.current.id || undefined,
            workspaceFiles: this.getPlaygroundOverlayFiles(activePath),
            filename: activePath,
            source: sendingSource,
          });
          if (activeRec.source === sendingSource) {
            activeRec.forest = forest;
            activeRec.elaboratedSource = forest.source || sendingSource;
            activeRec.elaboratedAtRev = this.current.sourceRev;
          }
        }
      }
      this.cb.onTreeChanged?.();
      return { savedPaths, forest, persisted: false };
    }

    const touchedRecs = [];
    for (const f of files) {
      const rec = this.current.files.get(f.path);
      if (rec) {
        rec.saving = true;
        touchedRecs.push(rec);
      }
    }
    this._inFlightSaves++;
    this.cb.onSyncStatusChanged?.();

    try {
      let anySourceChanged = false;
      const sentEntries = files.map((f) => {
        const rec = this.current.files.get(f.path);
        const sendingSource = f.source;
        const updateLayout = Boolean(f.updateLayout || f.layout);
        const sendingLayout = updateLayout ? normalizeLayout(f.layout) : undefined;
        const sendingLayoutSig = sendingLayout ? canonicalLayoutSig(sendingLayout) : '';

        if (!rec || sendingSource !== rec.savedSource) {
          anySourceChanged = true;
        }
        // Apply caller-supplied source/layout synchronously before yielding to `await` so
        // concurrent user edits during network flight are never overwritten on completion.
        if (rec) {
          if (rec.source !== sendingSource) {
            rec.source = sendingSource;
          }
          if (updateLayout && sendingLayout && canonicalLayoutSig(rec.layout) !== sendingLayoutSig) {
            rec.layout = sendingLayout;
          }
        }
        return {
          payload: {
            path: f.path,
            source: sendingSource,
            layout: sendingLayout,
            updateLayout,
          },
          sendingSource,
          sendingLayoutSig,
        };
      });

      const payloadFiles = sentEntries.map((e) => e.payload);
      const data = await api.saveWorkspaceFiles(this.current.id, {
        files: payloadFiles,
        activeFile: activePath || undefined,
        elaborate,
        setActive,
      });

      if (anySourceChanged) {
        this.current.sourceRev++;
      }
      let activeSendingSource = null;
      for (const entry of sentEntries) {
        const { payload, sendingSource, sendingLayoutSig } = entry;
        if (payload.path === activePath) {
          activeSendingSource = sendingSource;
        }
        const rec = this.current.files.get(payload.path);
        if (!rec) continue;
        rec.savedSource = sendingSource;
        if (payload.updateLayout && payload.layout) {
          rec.savedLayoutSig = sendingLayoutSig;
        }
        if (payload.path !== activePath) {
          // Sibling source changed on disk; invalidate cached forest so switching to it re-elaborates cleanly
          rec.forest = null;
          rec.elaboratedSource = null;
          rec.elaboratedAtRev = 0;
        }
        this._recomputeDirty(rec);
      }

      if (data.forest && activePath) {
        const activeRec = this.current.files.get(activePath);
        if (activeRec && (activeSendingSource === null || activeRec.source === activeSendingSource)) {
          activeRec.forest = data.forest;
          activeRec.elaboratedSource = data.forest.source || activeRec.source;
          activeRec.elaboratedAtRev = this.current.sourceRev;
        }
      }

      return data;
    } finally {
      for (const rec of touchedRecs) {
        rec.saving = false;
      }
      this._inFlightSaves = Math.max(0, this._inFlightSaves - 1);
      this.cb.onTreeChanged?.();
      this.cb.onWorkspaceGitDirtyChanged?.();
    }
  }

  recordServerMutatedResult(
    forest,
    layout,
    { persisted = true, targetWsId = this.current.id, targetPath = this.current.activePath } = {},
  ) {
    if (!forest) return false;
    if (targetWsId !== undefined && targetWsId !== this.current.id) {
      return false;
    }
    const rec = targetPath ? this.current.files.get(targetPath) : this.activeFile;
    if (!rec) return false;
    rec.source = forest.source || rec.source;
    if (persisted && this.canWriteCurrent) {
      rec.savedSource = rec.source;
    }
    if (layout) {
      rec.layout = normalizeLayout(layout);
    }
    this.current.sourceRev++;
    rec.forest = forest;
    rec.elaboratedSource = rec.source;
    rec.elaboratedAtRev = this.current.sourceRev;
    this._recomputeDirty(rec);
    if (rec.dirty && this.canWriteCurrent) {
      if (rec === this.activeFile) {
        // If client-side layout also changed (e.g. positioning a newly created/extracted theorem), persist sidecar.
        this.scheduleLayoutAutoSave(rec.layout);
      } else {
        this.persistFileRecord(rec, { elaborate: false }).catch((err) => {
          this.cb.onSaveError?.(err);
        });
      }
    }
    this.cb.onTreeChanged?.();
    if (persisted && this.canWriteCurrent) {
      this.cb.onWorkspaceGitDirtyChanged?.();
    }
    return rec === this.activeFile;
  }

  async switchFile(targetPath) {
    if (!this.current.files.has(targetPath)) return;
    if (targetPath === this.current.activePath && this.activeFile?.forest) return;
    this._abortPendingElaboration();

    // Wait for any dirty outgoing file to persist on disk BEFORE elaborating the next file
    // so server-side import resolution always reads up-to-date sibling files from disk.
    await this.flushPendingSave();

    this.current.activePath = targetPath;
    const next = this.activeFile;
    this.cb.onTreeChanged?.();

    if (this.canWriteCurrent && this.current.id) {
      api.updateWorkspace(this.current.id, { activeFile: targetPath }).catch(() => {});
    }

    const canReuseCached =
      next.forest &&
      next.elaboratedSource === next.source &&
      (!hasModuleImports(next.source, next.path) || next.elaboratedAtRev === this.current.sourceRev);

    if (canReuseCached) {
      this.cb.onActivateFile(next, { fitAfter: !next.camera });
      return;
    }

    await this._elaborateAndActivate(next, { fitAfter: !next.camera });
  }

  _abortPendingElaboration() {
    if (this._elabAbort) {
      this._elabAbort.abort();
      this._elabAbort = null;
    }
  }

  async _elaborateAndActivate(rec, { fitAfter = false } = {}) {
    this._abortPendingElaboration();
    const targetWsId = this.current.id;
    const ctl = new AbortController();
    this._elabAbort = ctl;
    try {
      const forest = await api.elaborate(
        {
          workspaceId: targetWsId,
          workspaceFiles: this.getPlaygroundOverlayFiles(rec.path),
          filename: rec.path,
          source: rec.source,
        },
        { signal: ctl.signal },
      );
      if (this._elabAbort !== ctl || this.current.id !== targetWsId) return;
      rec.forest = forest;
      rec.elaboratedSource = forest.source || rec.source;
      rec.elaboratedAtRev = this.current.sourceRev;
      if (!this.current.activePath || this.current.activePath === rec.path) {
        this.cb.onActivateFile(rec, { fitAfter });
      }
    } catch (err) {
      if (isAbortError(err)) return;
      throw err;
    } finally {
      if (this._elabAbort === ctl) {
        this._elabAbort = null;
      }
    }
  }

  async createFile(rawRelPath) {
    const normPath = normalizeClientSourcePath(rawRelPath);
    if (this.current.files.has(normPath)) {
      throw new Error(`File "${normPath}" already exists in this workspace.`);
    }
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const prof = resolveLanguageProfile({ filename: normPath });
    const baseName = normPath.split('/').pop() || 'Goal.lean';
    const ext = prof.extensions?.[0] || '.lean';
    const stem = baseName.slice(0, Math.max(1, baseName.length - ext.length));
    const safeIdent = stem.replace(/[^A-Za-z0-9_]/g, '_').replace(/^([0-9])/, 'thm_$1').toLowerCase() || 'new_goal';
    const starter = typeof prof.starterTemplate === 'function'
      ? prof.starterTemplate(safeIdent)
      : `-- ${normPath}\n`;

    const data = await api.saveWorkspaceFiles(this.current.id, {
      files: [{ path: normPath, source: starter, updateLayout: false }],
      activeFile: normPath,
      elaborate: true,
      setActive: true,
    });

    this.current.sourceRev++;
    const savedPath = data.savedPaths?.[0] || normPath;
    const emptyLayout = normalizeLayout(null);
    const rec = {
      path: savedPath,
      source: data.forest?.source || starter,
      savedSource: data.forest?.source || starter,
      layout: emptyLayout,
      savedLayoutSig: canonicalLayoutSig(emptyLayout),
      dirty: false,
      saving: false,
      forest: data.forest || null,
      elaboratedSource: data.forest ? (data.forest.source || starter) : null,
      elaboratedAtRev: data.forest ? this.current.sourceRev : 0,
      camera: null,
      selectedNodeId: null,
      undoStack: [],
      redoStack: [],
    };
    this.current.files.set(savedPath, rec);
    this.current.activePath = savedPath;
    await this.refreshWorkspaceList();

    if (rec.forest) {
      this.cb.onActivateFile(rec, { fitAfter: true });
    } else if (data.elaborationSkipped) {
      this.cb.onActivateFile(rec, { fitAfter: false, elaborationSkipped: data.elaborationSkipped });
    } else {
      await this._elaborateAndActivate(rec, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    this.cb.onWorkspaceGitDirtyChanged?.();
    return savedPath;
  }

  async renameEntry(oldPath, rawNewPath) {
    const oldProf = resolveLanguageProfile({ filename: oldPath });
    const defaultExt = oldProf.extensions?.[0] || '.lean';
    const normNew = normalizeClientSourcePath(rawNewPath, defaultExt);
    if (normNew === oldPath) return oldPath;
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const oldRec = this.current.files.get(oldPath);
    const data = await api.renameWorkspaceEntry(this.current.id, { oldPath, newPath: normNew });
    const snap = data.workspace;
    const newPath = data.newPath || normNew;
    this._hydrateSnapshot(snap);

    if (oldRec && this.current.files.has(newPath)) {
      const migrated = this.current.files.get(newPath);
      migrated.camera = oldRec.camera;
      migrated.selectedNodeId = oldRec.selectedNodeId;
      migrated.undoStack = (oldRec.undoStack || []).map((s) => ({ ...s, filename: newPath }));
      migrated.redoStack = (oldRec.redoStack || []).map((s) => ({ ...s, filename: newPath }));
      migrated.pendingLayoutMigrations = oldRec.pendingLayoutMigrations || [];
    }

    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: false });
    } else if (active && snap.elaborationSkipped) {
      this.cb.onActivateFile(active, { fitAfter: false, elaborationSkipped: snap.elaborationSkipped });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: false });
    }
    this.cb.onTreeChanged?.();
    this.cb.onWorkspaceGitDirtyChanged?.();
    return newPath;
  }

  async deleteEntry(targetPath) {
    this._abortPendingElaboration();
    const deletingActive = targetPath === this.current.activePath || this.current.activePath.startsWith(`${targetPath}/`);
    if (deletingActive && this.activeFile) {
      this.activeFile.dirty = false;
    }
    await this.flushPendingSave();
    const snap = await api.deleteWorkspaceEntry(this.current.id, targetPath);
    await this._applySnapshot(snap, {
      fitAfter: (active) => !active.camera,
      clearFiles: false,
      refreshList: true,
    });
  }

  async importBrowserFiles(fileList, { intoCurrent = false, customTitle = '' } = {}) {
    const arr = Array.from(fileList || []);
    if (arr.length === 0) return null;
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const mergeIntoCurrent = Boolean(intoCurrent && this.canWriteCurrent && this.current.id);

    if (arr.length === 1 && arr[0].name.toLowerCase().endsWith('.zip')) {
      if (!this.session.canPersist) {
        throw new Error('Sign in to import .zip archives onto the server, or open .lean files/folders directly in Playground mode.');
      }
      const zipFile = arr[0];
      const qs = new URLSearchParams();
      if (mergeIntoCurrent) qs.set('targetWs', this.current.id);
      if (customTitle) qs.set('title', customTitle);
      else if (!mergeIntoCurrent) qs.set('title', zipFile.name.replace(/\.zip$/i, ''));

      const snap = await api.importWorkspaceZip(qs.toString(), await zipFile.arrayBuffer());
      return this._applySnapshot(snap, {
        fitAfter: mergeIntoCurrent ? (active) => !active.camera : true,
        clearFiles: !mergeIntoCurrent,
        refreshList: true,
      });
    }

    const rawUploads = [];
    for (const f of arr) {
      const rel = (f.webkitRelativePath || f._droppedRelativePath || f.name).replace(/\\/g, '/').replace(/^\/+/, '');
      const lower = rel.toLowerCase();
      if (!isSupportedSourcePath(lower) && !lower.endsWith(SIDECAR_EXT)) continue;
      if (isReservedProjectFile(lower)) continue;
      rawUploads.push({ path: rel, content: await f.text() });
    }
    if (rawUploads.length === 0) {
      throw new Error(`No supported proof source (.lean, .v) or ${SIDECAR_EXT} files found in selection.`);
    }

    if (!this.session.canPersist) {
      const { suggestedTitle, stripped } = stripSharedUploadRootPrefix(rawUploads);
      const sidecarsByExactPath = new Map();
      const sidecarsByStem = new Map();
      const sources = [];
      for (const item of stripped) {
        if (item.path.toLowerCase().endsWith(SIDECAR_EXT)) {
          const prefix = item.path
            .slice(0, item.path.length - SIDECAR_EXT.length)
            .replace(/\\/g, '/')
            .split('/')
            .map((p) => p.trim())
            .filter(Boolean)
            .join('/');
          if (!prefix) continue;
          try {
            const parsed = JSON.parse(item.content);
            if (isSupportedSourcePath(prefix)) {
              sidecarsByExactPath.set(prefix, parsed);
            } else {
              sidecarsByStem.set(prefix, parsed);
            }
          } catch {}
        } else {
          sources.push(item);
        }
      }
      if (sources.length === 0) {
        throw new Error('No valid proof source files found in selection.');
      }
      const normSources = sources.map((s) => {
        const norm = normalizeClientSourcePath(s.path);
        const dot = norm.lastIndexOf('.');
        const stem = dot > 0 ? norm.slice(0, dot) : norm;
        return { norm, stem, content: s.content };
      });
      const stemCounts = new Map();
      for (const s of normSources) {
        stemCounts.set(s.stem, (stemCounts.get(s.stem) || 0) + 1);
      }
      const entries = normSources
        .map((s) => ({
          path: s.norm,
          source: s.content,
          layout:
            sidecarsByExactPath.get(s.norm) ||
            (stemCounts.get(s.stem) === 1 ? sidecarsByStem.get(s.stem) : null) ||
            null,
        }))
        .toSorted((a, b) => a.path.localeCompare(b.path));
      const localSnap = {
        id: '',
        title: customTitle || suggestedTitle || entries[0].path.replace(/\.[^./]+$/, ''),
        fileCount: entries.length,
        canWrite: false,
        visibility: 'private',
        activeFile: entries[0].path,
        files: entries,
      };
      return this._applySnapshot(localSnap, { fitAfter: true, clearFiles: true, refreshList: false });
    }

    const snap = await api.importWorkspaceJson({
      title: customTitle,
      targetWorkspaceId: mergeIntoCurrent ? this.current.id : '',
      files: rawUploads,
    });
    return this._applySnapshot(snap, {
      fitAfter: mergeIntoCurrent ? (active) => !active.camera : true,
      clearFiles: !mergeIntoCurrent,
      refreshList: true,
    });
  }

  async importDataTransfer(dataTransfer, { intoCurrent = false } = {}) {
    if (!dataTransfer) return null;

    if (dataTransfer.items && dataTransfer.items.length > 0) {
      const entries = [];
      for (const item of dataTransfer.items) {
        if (item.kind === 'file' && typeof item.webkitGetAsEntry === 'function') {
          const entry = item.webkitGetAsEntry();
          if (entry) entries.push(entry);
        }
      }
      if (entries.some((e) => e.isDirectory)) {
        const collected = [];
        for (const ent of entries) {
          await readEntryRecursive(ent, '', collected);
        }
        return this.importBrowserFiles(collected, { intoCurrent });
      }
    }

    return this.importBrowserFiles(dataTransfer.files, { intoCurrent });
  }
}

function stripSharedUploadRootPrefix(rawUploads) {
  if (!Array.isArray(rawUploads) || rawUploads.length === 0) {
    return { suggestedTitle: '', stripped: rawUploads || [] };
  }
  const splitItems = rawUploads.map((item) => ({
    segs: String(item.path || '').split('/').filter(Boolean),
    content: item.content,
  }));
  if (splitItems[0].segs.length < 2) {
    return { suggestedTitle: '', stripped: rawUploads };
  }
  const candRoot = splitItems[0].segs[0];
  let allShareRoot = true;
  let usesRootAsModulePrefix = false;
  for (const it of splitItems) {
    if (it.segs.length < 2 || it.segs[0] !== candRoot) {
      allShareRoot = false;
      break;
    }
    const base = it.segs[it.segs.length - 1];
    if (isSupportedSourcePath(base)) {
      const prof = resolveLanguageProfile({ filename: base });
      for (const imp of prof.parseImports(it.content, null)) {
        if (imp.moduleName?.startsWith(`${candRoot}.`)) {
          usesRootAsModulePrefix = true;
          break;
        }
      }
    }
  }
  if (!allShareRoot || usesRootAsModulePrefix) {
    return { suggestedTitle: '', stripped: rawUploads };
  }
  return {
    suggestedTitle: candRoot,
    stripped: splitItems.map((it) => ({
      path: it.segs.slice(1).join('/'),
      content: it.content,
    })),
  };
}

async function readEntryRecursive(entry, parentPath, outFiles) {
  const curPath = parentPath ? `${parentPath}/${entry.name}` : entry.name;
  if (entry.name.startsWith('.')) return;
  const lower = entry.name.toLowerCase();
  if (entry.isDirectory) {
    if (lower === 'build' || lower === 'node_modules' || lower === '__macosx') return;
    const reader = entry.createReader();
    const allChildren = [];
    while (true) {
      const batch = await new Promise((resolve, reject) => reader.readEntries(resolve, reject));
      if (!batch || batch.length === 0) break;
      allChildren.push(...batch);
    }
    for (const ch of allChildren) {
      await readEntryRecursive(ch, curPath, outFiles);
    }
  } else if (entry.isFile) {
    if ((!isSupportedSourcePath(lower) && !lower.endsWith(SIDECAR_EXT)) || isReservedProjectFile(lower)) return;
    const file = await new Promise((resolve, reject) => entry.file(resolve, reject));
    Object.defineProperty(file, '_droppedRelativePath', { value: curPath, configurable: true });
    outFiles.push(file);
  }
}
