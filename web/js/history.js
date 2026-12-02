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

export function setTreeOffset(layout, tree, pos, allTrees = []) {
  if (!layout?.treeOffsets || !tree) return;
  const dupCount = Array.isArray(allTrees)
    ? allTrees.filter((t) => t.name === tree.name).length
    : 0;
  if (dupCount > 1 && tree.id) {
    delete layout.treeOffsets[tree.name];
    layout.treeOffsets[tree.id] = pos;
  } else {
    if (tree.id && tree.id !== tree.name) delete layout.treeOffsets[tree.id];
    layout.treeOffsets[tree.name] = pos;
  }
}

export function hasAnyTreeOffsets(layout, trees = []) {
  if (!layout?.treeOffsets || !Array.isArray(trees)) return false;
  return trees.some((t) => Boolean(getTreeOffset(layout, t)));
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

  capture({ label = 'Proof edit', filename = 'Scratchpad.lean', source = '', layout = null, selectedNodeId = null }) {
    return {
      label,
      filename,
      source,
      layout: normalizeLayout(layout),
      selectedNodeId,
    };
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
