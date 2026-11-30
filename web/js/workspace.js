// Proof Forest — Cloud Multi-File Workspace & File Tree Controller
// Manages server-persisted workspace directories (`./workspaces/<id>/`), per-file camera &
// Undo/Redo stacks, cross-file import invalidation, debounced cloud auto-save, and ZIP/folder I/O.

import { resolveLanguageProfile, getRegisteredProfiles } from './languages/index.js';

export function hasModuleImports(source, filename = '') {
  if (!source) return false;
  const profile = resolveLanguageProfile({ filename });
  return profile.hasImports(source);
}

export const hasLeanImports = hasModuleImports;

export function canonicalLayoutSig(layout) {
  if (!layout) return '';
  const norm = {
    o: layout.orientation || 'gentzen',
    t: layout.title || '',
    trees: sortMapEntries(layout.treeOffsets),
    nodes: sortMapEntries(layout.nodeOffsets),
    folds: Object.keys(layout.foldedNodes || {}).filter((k) => layout.foldedNodes[k]).sort(),
    notes: (layout.notes || []).map((n) => ({
      id: n.id,
      b: n.body || '',
      c: n.color || 'mint',
      x: Math.round(n.x || 0),
      y: Math.round(n.y || 0),
    })),
  };
  return JSON.stringify(norm);
}

function sortMapEntries(obj) {
  if (!obj) return [];
  return Object.keys(obj)
    .sort()
    .map((k) => [k, Math.round(obj[k]?.x || 0), Math.round(obj[k]?.y || 0)]);
}

export function normalizeClientSourcePath(raw, defaultExt = '.lean') {
  let s = String(raw || '').replace(/\\/g, '/').trim().replace(/^\/+/, '');
  if (!s) throw new Error(`Enter a file name (e.g. Helper${defaultExt} or Modular/Helper${defaultExt}).`);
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
  const hasKnownExt = knownExts.some((ext) => lower.endsWith(ext));
  if (!hasKnownExt) {
    joined += defaultExt;
  }
  const prof = resolveLanguageProfile({ filename: joined });
  const baseLower = parts[parts.length - 1].toLowerCase();
  if (prof.reservedBasenames?.includes(baseLower) || (joined.toLowerCase().endsWith('lakefile.lean') && parts.length === 1)) {
    throw new Error(`${parts[parts.length - 1]} is reserved; choose a module file name.`);
  }
  return joined;
}

export const normalizeClientLeanPath = normalizeClientSourcePath;

export function buildFolderTree(fileRecords) {
  const root = { name: '', path: '', folders: new Map(), files: [] };
  const sorted = [...fileRecords].sort((a, b) => a.path.localeCompare(b.path));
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
    this.current = {
      id: '',
      title: 'Proof Forest',
      description: '',
      templateId: '',
      activePath: '',
      sourceRev: 1,
      files: new Map(),
    };
    this._saveTimer = null;
    this._inFlightSaves = 0;
  }

  get activeFile() {
    return this.current.files.get(this.current.activePath) || null;
  }

  get fileList() {
    return [...this.current.files.values()].sort((a, b) => a.path.localeCompare(b.path));
  }

  hasAnyUnsaved() {
    if (this._inFlightSaves > 0 || this._saveTimer !== null) return true;
    for (const f of this.current.files.values()) {
      if (f.dirty) return true;
    }
    return false;
  }

  buildSourceMap(overridePath = '', overrideSource = null) {
    const map = {};
    for (const [p, rec] of this.current.files.entries()) {
      map[p] = rec.source;
    }
    if (overridePath && overrideSource !== null) {
      map[overridePath] = overrideSource;
    }
    return map;
  }

  async bootstrap(preferredWsId = '') {
    const listData = await fetch('/api/workspaces').then((r) => r.json());
    this.workspaces = listData.workspaces || [];
    this.templates = listData.templates || [];

    let targetId = preferredWsId;
    if (!targetId || !this.workspaces.some((w) => w.id === targetId)) {
      const logicWs = this.workspaces.find((w) => w.id === '01-logic');
      targetId = logicWs ? logicWs.id : (this.workspaces[0]?.id || '');
    }
    if (targetId) {
      await this.openWorkspace(targetId);
    }
  }

  async refreshWorkspaceList() {
    const listData = await fetch('/api/workspaces').then((r) => r.json());
    this.workspaces = listData.workspaces || [];
    if (listData.templates) this.templates = listData.templates;
    this.cb.onWorkspaceListChanged?.();
  }

  _hydrateSnapshot(snap) {
    const nextFiles = new Map();
    for (const entry of snap.files || []) {
      const prev = this.current.id === snap.id ? this.current.files.get(entry.path) : null;
      const layout = entry.layout || null;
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
      });
    }

    this.current = {
      id: snap.id,
      title: snap.title || snap.id,
      description: snap.description || '',
      templateId: snap.templateId || '',
      activePath: snap.activeFile || snap.files?.[0]?.path || '',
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

  async openWorkspace(wsId, preferredFile = '') {
    await this.flushPendingSave();
    const qs = preferredFile ? `?file=${encodeURIComponent(preferredFile)}` : '';
    const resp = await fetch(`/api/workspaces/${encodeURIComponent(wsId)}${qs}`);
    const snap = await resp.json();
    if (!resp.ok || snap.error) {
      throw new Error(snap.error || `Failed to open workspace ${wsId}`);
    }

    this.current.files.clear();
    this._hydrateSnapshot(snap);
    await this.refreshWorkspaceList();

    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: true });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
  }

  async createWorkspace({ title = '', templateId = '' } = {}) {
    await this.flushPendingSave();
    const resp = await fetch('/api/workspaces', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ title, templateId }),
    });
    const snap = await resp.json();
    if (!resp.ok || snap.error) {
      throw new Error(snap.error || 'Failed to create workspace');
    }
    this.current.files.clear();
    this._hydrateSnapshot(snap);
    await this.refreshWorkspaceList();
    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: true });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    return snap;
  }

  async renameWorkspace(newTitle, targetWsId = this.current.id) {
    const trimmed = String(newTitle || '').trim();
    const id = targetWsId || this.current.id;
    if (!trimmed || !id) return;
    const resp = await fetch(`/api/workspaces/${encodeURIComponent(id)}`, {
      method: 'PATCH',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ title: trimmed }),
    });
    const snap = await resp.json();
    if (!resp.ok || snap.error) {
      throw new Error(snap.error || 'Failed to rename workspace');
    }
    if (id === this.current.id) {
      this.current.title = snap.title || trimmed;
    }
    await this.refreshWorkspaceList();
    this.cb.onTreeChanged?.();
  }

  async deleteWorkspace(wsId) {
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    if (this.current.id && this.current.id !== wsId) {
      await this.flushPendingSave();
    }
    const resp = await fetch(`/api/workspaces/${encodeURIComponent(wsId)}`, {
      method: 'DELETE',
    });
    const data = await resp.json();
    if (!resp.ok || data.error) {
      throw new Error(data.error || 'Failed to delete workspace');
    }
    this.workspaces = data.workspaces || [];
    if (this.current.id === wsId && this.workspaces.length > 0) {
      await this.openWorkspace(this.workspaces[0].id);
    } else {
      this.cb.onWorkspaceListChanged?.();
    }
  }

  captureOutgoingState() {
    const cur = this.activeFile;
    if (!cur) return;
    const live = this.cb.readLiveEditorAndBoardState();
    if (!live) return;

    if (live.source !== cur.source) {
      cur.source = live.source;
      this.current.sourceRev++;
    }
    cur.layout = live.layout;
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
    if (currentLayout) cur.layout = currentLayout;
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
    cur.layout = layout;
    this._recomputeDirty(cur);
    this.cb.onSyncStatusChanged?.();

    if (this._saveTimer) clearTimeout(this._saveTimer);
    this._saveTimer = setTimeout(() => {
      this._saveTimer = null;
      this.persistFileRecord(cur, { elaborate: false }).catch(() => {});
    }, 800);
  }

  async flushPendingSave() {
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    this.captureOutgoingState();
    const cur = this.activeFile;
    if (cur && cur.dirty) {
      await this.persistFileRecord(cur, { elaborate: false }).catch(() => {});
    }
  }

  async persistFileRecord(rec, { elaborate = false, setActive = false } = {}) {
    if (!rec || !this.current.id) return null;
    rec.saving = true;
    this._inFlightSaves++;
    this.cb.onSyncStatusChanged?.();

    try {
      const sendingSource = rec.source;
      const sendingLayout = structuredClone(rec.layout);
      const sendingSig = canonicalLayoutSig(sendingLayout);
      const sourceChanged = sendingSource !== rec.savedSource;

      const resp = await fetch(`/api/workspaces/${encodeURIComponent(this.current.id)}/file`, {
        method: 'PUT',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          path: rec.path,
          source: sendingSource,
          layout: sendingLayout,
          elaborate,
          setActive,
        }),
      });
      const data = await resp.json();
      if (!resp.ok || data.error) {
        throw new Error(data.error || 'Failed to save file');
      }

      rec.savedSource = sendingSource;
      rec.savedLayoutSig = sendingSig;
      if (sourceChanged) {
        this.current.sourceRev++;
      }
      this._recomputeDirty(rec);

      if (data.forest) {
        rec.forest = data.forest;
        rec.elaboratedSource = sendingSource;
        rec.elaboratedAtRev = this.current.sourceRev;
      }
      return data;
    } finally {
      rec.saving = false;
      this._inFlightSaves = Math.max(0, this._inFlightSaves - 1);
      this.cb.onTreeChanged?.();
    }
  }

  recordServerMutatedResult(forest, layout) {
    const cur = this.activeFile;
    if (!cur || !forest) return;
    cur.source = forest.source || cur.source;
    cur.savedSource = cur.source;
    cur.layout = layout;
    cur.savedLayoutSig = canonicalLayoutSig(layout);
    cur.dirty = false;
    this.current.sourceRev++;
    cur.forest = forest;
    cur.elaboratedSource = cur.source;
    cur.elaboratedAtRev = this.current.sourceRev;
    this.cb.onTreeChanged?.();
  }

  async switchFile(targetPath) {
    if (!this.current.files.has(targetPath)) return;
    if (targetPath === this.current.activePath && this.activeFile?.forest) return;

    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    const prev = this.activeFile;
    this.captureOutgoingState();
    if (prev && prev.dirty) {
      this.persistFileRecord(prev, { elaborate: false }).catch(() => {});
    }

    this.current.activePath = targetPath;
    const next = this.activeFile;
    this.cb.onTreeChanged?.();

    // Update server's remembered active file in background
    fetch(`/api/workspaces/${encodeURIComponent(this.current.id)}`, {
      method: 'PATCH',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ activeFile: targetPath }),
    }).catch(() => {});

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

  async _elaborateAndActivate(rec, { fitAfter = false } = {}) {
    const resp = await fetch('/api/elaborate', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        workspaceId: this.current.id,
        workspaceFiles: this.buildSourceMap(rec.path, rec.source),
        filename: rec.path,
        source: rec.source,
        layout: rec.layout,
      }),
    });
    const forest = await resp.json();
    rec.forest = forest;
    rec.elaboratedSource = rec.source;
    rec.elaboratedAtRev = this.current.sourceRev;
    this.cb.onActivateFile(rec, { fitAfter });
  }

  async createFile(rawRelPath) {
    const normPath = normalizeClientLeanPath(rawRelPath);
    if (this.current.files.has(normPath)) {
      throw new Error(`File "${normPath}" already exists in this workspace.`);
    }
    await this.flushPendingSave();

    const modStem = normPath.replace(/\.lean$/i, '').split('/').pop() || 'goal';
    const safeThm = modStem.replace(/[^A-Za-z0-9_]/g, '_').replace(/^([0-9])/, 'thm_$1').toLowerCase() || 'new_goal';
    const starter = `-- ${normPath}\n\ntheorem ${safeThm}_step (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n`;

    const resp = await fetch(`/api/workspaces/${encodeURIComponent(this.current.id)}/file`, {
      method: 'PUT',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        path: normPath,
        source: starter,
        elaborate: true,
        setActive: true,
      }),
    });
    const data = await resp.json();
    if (!resp.ok || data.error) {
      throw new Error(data.error || 'Failed to create file');
    }

    this.current.sourceRev++;
    const savedPath = data.savedPath || normPath;
    const rec = {
      path: savedPath,
      source: starter,
      savedSource: starter,
      layout: null,
      savedLayoutSig: canonicalLayoutSig(null),
      dirty: false,
      saving: false,
      forest: data.forest || null,
      elaboratedSource: data.forest ? starter : null,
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
    } else {
      await this._elaborateAndActivate(rec, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    return savedPath;
  }

  async renameEntry(oldPath, rawNewPath) {
    const normNew = normalizeClientLeanPath(rawNewPath);
    if (normNew === oldPath) return oldPath;
    await this.flushPendingSave();

    const oldRec = this.current.files.get(oldPath);
    const resp = await fetch(`/api/workspaces/${encodeURIComponent(this.current.id)}/rename`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ oldPath, newPath: normNew }),
    });
    const data = await resp.json();
    if (!resp.ok || data.error) {
      throw new Error(data.error || 'Rename failed');
    }

    const snap = data.workspace;
    const newPath = data.newPath || normNew;
    this._hydrateSnapshot(snap);

    // Preserve camera & Undo/Redo stacks across file rename
    if (oldRec && this.current.files.has(newPath)) {
      const migrated = this.current.files.get(newPath);
      migrated.camera = oldRec.camera;
      migrated.selectedNodeId = oldRec.selectedNodeId;
      migrated.undoStack = oldRec.undoStack;
      migrated.redoStack = oldRec.redoStack;
    }

    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: false });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: false });
    }
    this.cb.onTreeChanged?.();
    return newPath;
  }

  async deleteEntry(targetPath) {
    await this.flushPendingSave();
    const resp = await fetch(
      `/api/workspaces/${encodeURIComponent(this.current.id)}/file?path=${encodeURIComponent(targetPath)}`,
      { method: 'DELETE' }
    );
    const snap = await resp.json();
    if (!resp.ok || snap.error) {
      throw new Error(snap.error || 'Delete failed');
    }
    this._hydrateSnapshot(snap);
    await this.refreshWorkspaceList();

    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: !active.camera });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
  }

  async importBrowserFiles(fileList, { intoCurrent = false, customTitle = '' } = {}) {
    const arr = Array.from(fileList || []);
    if (arr.length === 0) return null;
    await this.flushPendingSave();

    // Case 1: Single `.zip` archive upload
    if (arr.length === 1 && arr[0].name.toLowerCase().endsWith('.zip')) {
      const zipFile = arr[0];
      const qs = new URLSearchParams();
      if (intoCurrent && this.current.id) qs.set('targetWs', this.current.id);
      if (customTitle) qs.set('title', customTitle);
      else if (!intoCurrent) qs.set('title', zipFile.name.replace(/\.zip$/i, ''));

      const resp = await fetch(`/api/workspaces/import?${qs.toString()}`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/zip' },
        body: await zipFile.arrayBuffer(),
      });
      const snap = await resp.json();
      if (!resp.ok || snap.error) {
        throw new Error(snap.error || 'ZIP import failed');
      }
      return this._activateImportedSnapshot(snap);
    }

    // Case 2: Multiple `.lean` / `.prfrst.json` or `webkitdirectory` files
    const rawUploads = [];
    for (const f of arr) {
      const rel = f.webkitRelativePath || f._droppedRelativePath || f.name;
      const lower = rel.toLowerCase();
      if (!lower.endsWith('.lean') && !lower.endsWith('.prfrst.json')) continue;
      if (lower.endsWith('lakefile.lean')) continue;
      const text = await f.text();
      rawUploads.push({ path: rel, content: text });
    }
    if (rawUploads.length === 0) {
      throw new Error('No .lean or .prfrst.json files found in selection.');
    }

    const resp = await fetch('/api/workspaces/import', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        title: customTitle,
        targetWorkspaceId: intoCurrent ? this.current.id : '',
        files: rawUploads,
      }),
    });
    const snap = await resp.json();
    if (!resp.ok || snap.error) {
      throw new Error(snap.error || 'Import failed');
    }
    return this._activateImportedSnapshot(snap);
  }

  async importDataTransfer(dataTransfer, { intoCurrent = false } = {}) {
    if (!dataTransfer) return null;

    // Attempt recursive folder traversal via webkitGetAsEntry when directories are dropped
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

  async _activateImportedSnapshot(snap) {
    this.current.files.clear();
    this._hydrateSnapshot(snap);
    await this.refreshWorkspaceList();
    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: true });
    } else if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    return snap;
  }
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
    if (!lower.endsWith('.lean') && !lower.endsWith('.prfrst.json')) return;
    const file = await new Promise((resolve, reject) => entry.file(resolve, reject));
    Object.defineProperty(file, '_droppedRelativePath', { value: curPath, configurable: true });
    outFiles.push(file);
  }
}
