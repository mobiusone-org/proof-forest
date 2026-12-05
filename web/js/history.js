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

export function sanitizeTreeIdent(s) {
  return String(s || '').trim().replace(/[.'\s]/g, '_');
}

function isNodeKeyForTreeId(key, treeId) {
  if (key === treeId) return true;
  if (!key.startsWith(treeId)) return false;
  return /^_r(?:_\d+)*$/.test(key.slice(treeId.length));
}

/**
 * Migrates `treeOffsets`, `nodeOffsets`, and `foldedNodes` inside `layout` when a top-level
 * theorem/lemma is renamed from `oldName` to `newName`, preserving whiteboard positions,
 * detached premise subtrees, and collapsed subtree states without touching sibling theorems
 * whose names share a prefix (such as `foo` vs `foo_lem`).
 */
export function migrateLayoutForRenamedTree(layout, oldName, newName) {
  if (!layout || typeof layout !== 'object' || !oldName || !newName || oldName === newName) {
    return false;
  }
  const oldShort = oldName.includes('.') ? oldName.slice(oldName.lastIndexOf('.') + 1) : oldName;
  const newShort = newName.includes('.') ? newName.slice(newName.lastIndexOf('.') + 1) : newName;
  const oldFullTreeId = `tree_${sanitizeTreeIdent(oldName)}`;
  const oldShortTreeId = `tree_${sanitizeTreeIdent(oldShort)}`;
  const newFullTreeId = `tree_${sanitizeTreeIdent(newName)}`;
  const newShortTreeId = `tree_${sanitizeTreeIdent(newShort)}`;

  const treeIdPairs = [[oldFullTreeId, newFullTreeId]];
  if (oldShortTreeId !== oldFullTreeId) {
    treeIdPairs.push([oldShortTreeId, newShortTreeId]);
  }
  let changed = false;

  if (layout.treeOffsets && typeof layout.treeOffsets === 'object') {
    const offsetPairs = [
      [oldFullTreeId, newFullTreeId],
      [oldShortTreeId, newShortTreeId],
      [oldName, newFullTreeId],
      [oldShort, newShortTreeId],
    ];
    for (const [fromKey, toKey] of offsetPairs) {
      if (fromKey !== toKey && Object.hasOwn(layout.treeOffsets, fromKey)) {
        const pos = layout.treeOffsets[fromKey];
        delete layout.treeOffsets[fromKey];
        layout.treeOffsets[toKey] = pos;
        changed = true;
      }
    }
  }

  const migratePrefixedMap = (obj) => {
    if (!obj || typeof obj !== 'object') return;
    for (const key of Object.keys(obj)) {
      for (const [fromPrefix, toPrefix] of treeIdPairs) {
        if (fromPrefix !== toPrefix && isNodeKeyForTreeId(key, fromPrefix)) {
          const val = obj[key];
          delete obj[key];
          const nextKey = `${toPrefix}${key.slice(fromPrefix.length)}`;
          obj[nextKey] = val;
          changed = true;
          break;
        }
      }
    }
  };

  migratePrefixedMap(layout.nodeOffsets);
  migratePrefixedMap(layout.foldedNodes);
  return changed;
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
