// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Single-Path Undo / Redo History Controller
// Stores only `(source, layout, selectedNodeId)` snapshots; ProofForest is always derived from source.

export const NOTE_BASE_WIDTH = 256;
export const NOTE_BASE_MIN_HEIGHT = 96;

export const NOTE_COLOR_OPTIONS = Object.freeze([
  Object.freeze({ id: 'slate', label: 'Slate' }),
  Object.freeze({ id: 'mint', label: 'Mint' }),
  Object.freeze({ id: 'amber', label: 'Amber' }),
  Object.freeze({ id: 'sky', label: 'Sky' }),
  Object.freeze({ id: 'violet', label: 'Violet' }),
]);

export function normalizeNoteColor(rawColor) {
  const c = String(rawColor || 'slate');
  return c === 'cyan' ? 'sky' : c;
}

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

function normalizeBoardNote(rawNote) {
  if (!rawNote || typeof rawNote !== 'object') return null;
  const anchorNodeId = typeof rawNote.anchorNodeId === 'string' ? rawNote.anchorNodeId.trim() : '';
  const norm = {
    id: String(rawNote.id || ''),
    body: String(rawNote.body ?? ''),
    color: normalizeNoteColor(rawNote.color),
    x: Number.isFinite(Number(rawNote.x)) ? Math.round(Number(rawNote.x)) : 0,
    y: Number.isFinite(Number(rawNote.y)) ? Math.round(Number(rawNote.y)) : 0,
  };
  if (rawNote.title) norm.title = String(rawNote.title);
  if (anchorNodeId) {
    norm.anchorNodeId = anchorNodeId;
    norm.offsetX = Number.isFinite(Number(rawNote.offsetX)) ? Math.round(Number(rawNote.offsetX)) : 0;
    norm.offsetY = Number.isFinite(Number(rawNote.offsetY)) ? Math.round(Number(rawNote.offsetY)) : 0;
  }
  return norm;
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
    notes: Array.isArray(copy.notes) ? copy.notes.map(normalizeBoardNote).filter(Boolean) : [],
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

function treeMatchesQualifiedName(t, qualifiedName) {
  if (!t || !qualifiedName) return false;
  if (t.qualifiedName) return t.qualifiedName === qualifiedName;
  return t.name === qualifiedName;
}

function treeMatchesShortName(t, { qualifiedName = '', shortName = '' } = {}) {
  if (!t || !shortName) return false;
  if (qualifiedName && t.qualifiedName && t.qualifiedName !== qualifiedName) return false;
  return t.name === shortName;
}

export function treeMatchesDeclarationName(t, { qualifiedName = '', shortName = '' } = {}) {
  return treeMatchesQualifiedName(t, qualifiedName) || treeMatchesShortName(t, { qualifiedName, shortName });
}

export function findTreeForDeclaration(forest, { declLine = 0, qualifiedName = '', shortName = '' } = {}) {
  const trees = forest?.trees;
  if (!Array.isArray(trees) || trees.length === 0) return null;
  const hasNameFilter = Boolean(qualifiedName || shortName);
  if (declLine > 0) {
    const covering = trees.filter((t) => {
      const s = t.startLine || 0;
      const e = t.endLine || s;
      return s > 0 && declLine >= s && declLine <= e;
    });
    if (!hasNameFilter) {
      return covering.length > 0 ? covering[0] : null;
    }
    const byQual = covering.find((t) => treeMatchesQualifiedName(t, qualifiedName));
    if (byQual) return byQual;
    const byShort = covering.find((t) => treeMatchesShortName(t, { qualifiedName, shortName }));
    if (byShort) return byShort;
  }
  if (qualifiedName) {
    const exactQual = trees.filter((t) => treeMatchesQualifiedName(t, qualifiedName));
    if (exactQual.length === 1) return exactQual[0];
    if (exactQual.length > 1) return null;
  }
  if (shortName) {
    const exactShort = trees.filter((t) => treeMatchesShortName(t, { qualifiedName, shortName }));
    if (exactShort.length === 1) return exactShort[0];
  }
  return null;
}

function applyBatchTreeIdMigrations(layout, moves) {
  if (!layout || typeof layout !== 'object' || !Array.isArray(moves) || moves.length === 0) {
    return false;
  }
  let changed = false;

  if (layout.treeOffsets && typeof layout.treeOffsets === 'object') {
    const planned = [];
    for (const { oldTreeId, newTreeId, fallbackNameKey = '' } of moves) {
      if (!oldTreeId || !newTreeId) continue;
      const fromKeys = [oldTreeId];
      if (fallbackNameKey && fallbackNameKey !== oldTreeId) {
        fromKeys.push(fallbackNameKey);
      }
      for (const fromKey of fromKeys) {
        if (fromKey !== newTreeId && Object.hasOwn(layout.treeOffsets, fromKey)) {
          planned.push({ fromKey, toKey: newTreeId, val: layout.treeOffsets[fromKey] });
        }
      }
    }
    if (planned.length > 0) {
      for (const { fromKey } of planned) {
        delete layout.treeOffsets[fromKey];
      }
      for (const { toKey, val } of planned) {
        layout.treeOffsets[toKey] = val;
      }
      changed = true;
    }
  }

  const migratePrefixedMap = (obj) => {
    if (!obj || typeof obj !== 'object') return;
    const planned = [];
    for (const key of Object.keys(obj)) {
      for (const { oldTreeId, newTreeId } of moves) {
        if (oldTreeId && newTreeId && oldTreeId !== newTreeId && isNodeKeyForTreeId(key, oldTreeId)) {
          planned.push({
            fromKey: key,
            toKey: `${newTreeId}${key.slice(oldTreeId.length)}`,
            val: obj[key],
          });
          break;
        }
      }
    }
    if (planned.length > 0) {
      for (const { fromKey } of planned) {
        delete obj[fromKey];
      }
      for (const { toKey, val } of planned) {
        obj[toKey] = val;
      }
      changed = true;
    }
  };

  migratePrefixedMap(layout.nodeOffsets);
  migratePrefixedMap(layout.foldedNodes);

  if (Array.isArray(layout.notes)) {
    for (const nt of layout.notes) {
      if (!nt || typeof nt.anchorNodeId !== 'string' || !nt.anchorNodeId) continue;
      for (const { oldTreeId, newTreeId } of moves) {
        if (oldTreeId && newTreeId && oldTreeId !== newTreeId && isNodeKeyForTreeId(nt.anchorNodeId, oldTreeId)) {
          nt.anchorNodeId = `${newTreeId}${nt.anchorNodeId.slice(oldTreeId.length)}`;
          changed = true;
          break;
        }
      }
    }
  }

  return changed;
}

function findChainedMigrationIndex(list, { declLine = 0, oldQualifiedName = '', oldName = '' }) {
  if (oldQualifiedName) {
    const qualIdxs = [];
    for (let i = 0; i < list.length; i++) {
      if (list[i].newQualifiedName === oldQualifiedName) qualIdxs.push(i);
    }
    if (qualIdxs.length === 1) return qualIdxs[0];
    if (qualIdxs.length > 1 && declLine > 0) {
      const byLine = qualIdxs.find((i) => list[i].declLine === declLine);
      if (byLine !== undefined) return byLine;
    }
    for (let i = 0; i < list.length; i++) {
      if (!list[i].newQualifiedName && oldName && list[i].newName === oldName) return i;
    }
    return -1;
  }
  if (oldName) {
    const shortIdxs = [];
    for (let i = 0; i < list.length; i++) {
      if (list[i].newName === oldName) shortIdxs.push(i);
    }
    if (shortIdxs.length === 1) return shortIdxs[0];
    if (shortIdxs.length > 1 && declLine > 0) {
      const byLine = shortIdxs.find((i) => list[i].declLine === declLine);
      if (byLine !== undefined) return byLine;
    }
  }
  return -1;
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
    fallbackNameKey = '',
  } = {},
) {
  const list = Array.isArray(pendingMigrations) ? pendingMigrations.map((m) => ({ ...m })) : [];
  const existingIdx = findChainedMigrationIndex(list, { declLine, oldQualifiedName, oldName });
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
    fallbackNameKey,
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
  const resolved = [];
  const remaining = [];
  for (const item of pendingMigrations) {
    const names = { qualifiedName: item.newQualifiedName, shortName: item.newName };
    let newTree = findTreeForDeclaration(forest, { declLine: item.declLine, ...names });
    if (!treeMatchesDeclarationName(newTree, names)) {
      newTree = findTreeForDeclaration(forest, names);
    }
    if (newTree?.id && treeMatchesDeclarationName(newTree, names)) {
      resolved.push({ item, newTreeId: newTree.id });
    } else {
      remaining.push(item);
    }
  }
  if (resolved.length === 0) {
    return { changed: false, remaining };
  }
  const changed = applyBatchTreeIdMigrations(
    layout,
    resolved.map(({ item, newTreeId }) => ({
      oldTreeId: item.oldTreeId,
      newTreeId,
      fallbackNameKey: item.fallbackNameKey || '',
    })),
  );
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

  rollbackPopUndo(poppedPrev, pushedCurrent) {
    if (pushedCurrent && this.redoStack[this.redoStack.length - 1] === pushedCurrent) {
      this.redoStack.pop();
    }
    if (poppedPrev) {
      this.undoStack.push(poppedPrev);
    }
  }

  rollbackPopRedo(poppedNext, pushedCurrent) {
    if (pushedCurrent && this.undoStack[this.undoStack.length - 1] === pushedCurrent) {
      this.undoStack.pop();
    }
    if (poppedNext) {
      this.redoStack.push(poppedNext);
    }
  }
}
