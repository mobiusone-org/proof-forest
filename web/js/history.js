// Proof Forest — Single-Path Undo / Redo History Controller
// Stores only `(source, layout, selectedNodeId)` snapshots; ProofForest is always derived from source.

export function createEmptyLayout(orientation = 'gentzen') {
  return {
    version: 1,
    orientation,
    treeOffsets: {},
    nodeOffsets: {},
    foldedNodes: {},
    notes: [],
  };
}

export function normalizeLayout(raw, fallbackOrientation = 'gentzen') {
  if (!raw || typeof raw !== 'object') {
    return createEmptyLayout(fallbackOrientation);
  }
  const copy = structuredClone(raw);
  return {
    version: 1,
    title: copy.title || undefined,
    orientation: copy.orientation === 'topdown' ? 'topdown' : (copy.orientation || fallbackOrientation),
    treeOffsets: copy.treeOffsets && typeof copy.treeOffsets === 'object' ? copy.treeOffsets : {},
    nodeOffsets: copy.nodeOffsets && typeof copy.nodeOffsets === 'object' ? copy.nodeOffsets : {},
    foldedNodes: copy.foldedNodes && typeof copy.foldedNodes === 'object' ? copy.foldedNodes : {},
    notes: Array.isArray(copy.notes) ? copy.notes : [],
  };
}

export function hasMeaningfulLayout(layout) {
  if (!layout || typeof layout !== 'object') return false;
  return (
    Object.keys(layout.treeOffsets || {}).length > 0 ||
    Object.keys(layout.nodeOffsets || {}).length > 0 ||
    Object.keys(layout.foldedNodes || {}).length > 0 ||
    (Array.isArray(layout.notes) && layout.notes.length > 0) ||
    Boolean(String(layout.title || '').trim()) ||
    Boolean(layout.orientation && layout.orientation !== 'gentzen')
  );
}

export function getTreeOffset(layout, tree) {
  const map = layout?.treeOffsets;
  if (!map || !tree) return null;
  return map[tree.id] || map[tree.name] || null;
}

export function setTreeOffset(layout, tree, pos) {
  if (!layout?.treeOffsets || !tree) return;
  const key = tree.id || tree.name;
  if (!key) return;
  if (tree.id && tree.name && tree.id !== tree.name) {
    delete layout.treeOffsets[tree.name];
  }
  layout.treeOffsets[key] = pos;
}

export function hasAnyTreeOffsets(layout, trees = []) {
  if (!layout?.treeOffsets || !Array.isArray(trees)) return false;
  return trees.some((t) => Boolean(getTreeOffset(layout, t)));
}

function isNodeKeyForTreeId(key, treeId) {
  if (key === treeId) return true;
  if (!key.startsWith(treeId)) return false;
  return /^_r(?:_\d+)*$/.test(key.slice(treeId.length));
}

export function findTreeForDeclaration(forest, { declLine = 0, qualifiedName = '', shortName = '' } = {}) {
  const trees = forest?.trees;
  if (!Array.isArray(trees) || trees.length === 0) return null;
  if (declLine > 0) {
    const covering = trees.filter((t) => {
      const s = t.startLine || 0;
      const e = t.endLine || s;
      return s > 0 && declLine >= s && declLine <= e;
    });
    if (covering.length === 1) return covering[0];
    if (covering.length > 1) {
      return covering.find((t) => t.name === qualifiedName || t.name === shortName) || covering[0];
    }
  }
  if (qualifiedName) {
    const exactQual = trees.filter((t) => t.name === qualifiedName);
    if (exactQual.length === 1) return exactQual[0];
  }
  if (shortName) {
    const exactShort = trees.filter((t) => t.name === shortName);
    if (exactShort.length === 1) return exactShort[0];
  }
  return null;
}

/**
 * Migrates `treeOffsets`, `nodeOffsets`, and `foldedNodes` inside `layout` using the kernel-assigned
 * `oldTreeId` and `newTreeId` from before and after elaboration, so only the Lean extractor knows the
 * `tree_` rule and namespaced declarations (`Ns.foo`) never clobber top-level declarations (`foo`).
 */
export function migrateLayoutByTreeId(layout, oldTreeId, newTreeId, { legacyNameKey = '' } = {}) {
  if (!layout || typeof layout !== 'object' || !oldTreeId || !newTreeId || oldTreeId === newTreeId) {
    return false;
  }
  let changed = false;

  if (layout.treeOffsets && typeof layout.treeOffsets === 'object') {
    const fromKeys = [oldTreeId];
    if (legacyNameKey && legacyNameKey !== oldTreeId) {
      fromKeys.push(legacyNameKey);
    }
    for (const fromKey of fromKeys) {
      if (fromKey !== newTreeId && Object.hasOwn(layout.treeOffsets, fromKey)) {
        const pos = layout.treeOffsets[fromKey];
        delete layout.treeOffsets[fromKey];
        layout.treeOffsets[newTreeId] = pos;
        changed = true;
      }
    }
  }

  const migratePrefixedMap = (obj) => {
    if (!obj || typeof obj !== 'object') return;
    for (const key of Object.keys(obj)) {
      if (isNodeKeyForTreeId(key, oldTreeId)) {
        const val = obj[key];
        delete obj[key];
        obj[`${newTreeId}${key.slice(oldTreeId.length)}`] = val;
        changed = true;
      }
    }
  };

  migratePrefixedMap(layout.nodeOffsets);
  migratePrefixedMap(layout.foldedNodes);
  return changed;
}

/**
 * Queues or chains a pending layout migration for a theorem rename performed while elaboration
 * is skipped under server load, preserving the original `oldTreeId` across consecutive renames.
 */
export function enqueuePendingLayoutMigration(
  pendingMigrations,
  {
    oldTreeId = '',
    declLine = 0,
    oldQualifiedName = '',
    oldName = '',
    newQualifiedName = '',
    newName = '',
    legacyNameKey = '',
  } = {},
) {
  const list = Array.isArray(pendingMigrations) ? pendingMigrations.map((m) => ({ ...m })) : [];
  const existingIdx = list.findIndex(
    (m) =>
      (declLine > 0 && m.declLine === declLine) ||
      (oldQualifiedName && m.newQualifiedName === oldQualifiedName) ||
      (oldName && m.newName === oldName),
  );
  if (existingIdx >= 0) {
    list[existingIdx] = {
      ...list[existingIdx],
      declLine: declLine || list[existingIdx].declLine,
      newQualifiedName: newQualifiedName || newName,
      newName,
    };
    return list;
  }
  if (!oldTreeId) return list;
  list.push({
    oldTreeId,
    declLine,
    newQualifiedName: newQualifiedName || newName,
    newName,
    legacyNameKey,
  });
  return list;
}

/**
 * Applies any queued layout migrations (recorded when a theorem rename occurred while elaboration
 * was skipped under server load) once the next `ProofForest` for that file arrives.
 */
export function drainPendingLayoutMigrations(layout, pendingMigrations, forest) {
  if (!Array.isArray(pendingMigrations) || pendingMigrations.length === 0 || !Array.isArray(forest?.trees)) {
    return { changed: false, remaining: Array.isArray(pendingMigrations) ? pendingMigrations : [] };
  }
  let changed = false;
  const remaining = [];
  for (const item of pendingMigrations) {
    const newTree = findTreeForDeclaration(forest, {
      declLine: item.declLine,
      qualifiedName: item.newQualifiedName,
      shortName: item.newName,
    });
    if (newTree?.id) {
      if (migrateLayoutByTreeId(layout, item.oldTreeId, newTree.id, { legacyNameKey: item.legacyNameKey || '' })) {
        changed = true;
      }
    } else {
      remaining.push(item);
    }
  }
  return { changed, remaining };
}

export class HistoryController {
  constructor(maxDepth = 50) {
    this.undoStack = [];
    this.redoStack = [];
    this.maxDepth = maxDepth;
  }

  get canUndo() {
    return this.undoStack.length > 0;
  }

  get canRedo() {
    return this.redoStack.length > 0;
  }

  loadStacks(undoStack = [], redoStack = []) {
    this.undoStack = Array.isArray(undoStack) ? undoStack : [];
    this.redoStack = Array.isArray(redoStack) ? redoStack : [];
  }

  capture({
    label = 'Proof edit',
    filename = 'Main.lean',
    source = '',
    layout = null,
    selectedNodeId = null,
    extraFiles = null,
  }) {
    const snap = {
      label,
      filename,
      source,
      layout: normalizeLayout(layout),
      selectedNodeId,
    };
    if (Array.isArray(extraFiles) && extraFiles.length > 0) {
      snap.extraFiles = extraFiles.map((ef) => ({
        path: ef.path,
        source: ef.source,
        layout: ef.layout ? normalizeLayout(ef.layout) : null,
        updateLayout: Boolean(ef.updateLayout || ef.layout),
      }));
    }
    return snap;
  }

  commit(snap) {
    if (!snap) return;
    this.undoStack.push(snap);
    if (this.undoStack.length > this.maxDepth) {
      this.undoStack.shift();
    }
    this.redoStack.length = 0;
  }

  popUndo(currentSnap) {
    if (this.undoStack.length === 0) return null;
    const prev = this.undoStack.pop();
    if (currentSnap) this.redoStack.push(currentSnap);
    return prev;
  }

  popRedo(currentSnap) {
    if (this.redoStack.length === 0) return null;
    const next = this.redoStack.pop();
    if (currentSnap) this.undoStack.push(currentSnap);
    return next;
  }
}
