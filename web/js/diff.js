// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Zero-Dependency Line Diff & Unified Hunk Builder
// Provides sub-millisecond Myers O(ND) line diffing over 32-bit FNV-1a line hashes
// with common prefix/suffix trimming and bounded fallback, shared by SourceStudio's
// subtle 2px gutter change indicators and the read-only Git Unified Diff preview.

const MAX_MYERS_EDIT_DISTANCE = 1_200;

/**
 * Splits text into POSIX logical lines (normalizing CRLF -> LF and stripping at most
 * one trailing newline so `"a\n"` and `"a"` both represent 1 logical line `["a"]`,
 * matching `git diff` line numbering).
 */
export function splitLogicalLines(text) {
  if (text === null || text === undefined || text === '') return [];
  const norm = String(text).replace(/\r\n?/g, '\n');
  if (norm === '') return [];
  return norm.endsWith('\n') ? norm.slice(0, -1).split('\n') : norm.split('\n');
}

function hashLineFNV1a(str) {
  let h = 0x811c9dc5;
  for (let i = 0; i < str.length; i++) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 0x01000193);
  }
  return h | 0;
}

function runBoundedMyers(aLines, aStart, aLen, bLines, bStart, bLen) {
  if (aLen === 0 && bLen === 0) return [];
  if (aLen === 0) {
    return [{ type: 'insert', baseStart: aStart, baseCount: 0, curStart: bStart, curCount: bLen }];
  }
  if (bLen === 0) {
    return [{ type: 'delete', baseStart: aStart, baseCount: aLen, curStart: bStart, curCount: 0 }];
  }

  const aHashes = new Int32Array(aLen);
  const bHashes = new Int32Array(bLen);
  for (let i = 0; i < aLen; i++) aHashes[i] = hashLineFNV1a(aLines[aStart + i]);
  for (let j = 0; j < bLen; j++) bHashes[j] = hashLineFNV1a(bLines[bStart + j]);

  const linesEqual = (ai, bj) =>
    aHashes[ai] === bHashes[bj] && aLines[aStart + ai] === bLines[bStart + bj];

  const maxD = Math.min(aLen + bLen, MAX_MYERS_EDIT_DISTANCE);
  const offset = aLen + bLen + 1;
  const vSize = offset * 2 + 2;
  let v = new Int32Array(vSize);
  v.fill(-1);
  v[offset + 1] = 0;
  const trace = [];
  let solvedD = -1;

  for (let d = 0; d <= maxD; d++) {
    trace.push(v.slice());
    for (let k = -d; k <= d; k += 2) {
      const kIdx = offset + k;
      let x;
      if (k === -d || (k !== d && v[kIdx - 1] < v[kIdx + 1])) {
        x = v[kIdx + 1];
      } else {
        x = v[kIdx - 1] + 1;
      }
      let y = x - k;
      while (x < aLen && y < bLen && linesEqual(x, y)) {
        x++;
        y++;
      }
      v[kIdx] = x;
      if (x >= aLen && y >= bLen) {
        solvedD = d;
        break;
      }
    }
    if (solvedD >= 0) break;
  }

  // Safe O(1) fallback when two huge files diverge beyond MAX_MYERS_EDIT_DISTANCE
  if (solvedD < 0) {
    return [
      { type: 'delete', baseStart: aStart, baseCount: aLen, curStart: bStart, curCount: 0 },
      { type: 'insert', baseStart: aStart + aLen, baseCount: 0, curStart: bStart, curCount: bLen },
    ];
  }

  // Backtrack edit steps
  const revSteps = [];
  let x = aLen;
  let y = bLen;
  for (let d = solvedD; d > 0; d--) {
    const prevV = trace[d];
    const k = x - y;
    const kIdx = offset + k;
    let prevK;
    if (k === -d || (k !== d && prevV[kIdx - 1] < prevV[kIdx + 1])) {
      prevK = k + 1;
    } else {
      prevK = k - 1;
    }
    const prevX = prevV[offset + prevK];
    const prevY = prevX - prevK;

    while (x > prevX && y > prevY) {
      revSteps.push('equal');
      x--;
      y--;
    }
    if (x === prevX) {
      revSteps.push('insert');
      y--;
    } else {
      revSteps.push('delete');
      x--;
    }
  }
  while (x > 0 && y > 0) {
    revSteps.push('equal');
    x--;
    y--;
  }

  // Coalesce contiguous elementary steps into compact line runs
  const ops = [];
  let ai = aStart;
  let bj = bStart;
  for (let idx = revSteps.length - 1; idx >= 0; idx--) {
    const step = revSteps[idx];
    const last = ops[ops.length - 1];
    if (step === 'equal') {
      if (last && last.type === 'equal') {
        last.baseCount++;
        last.curCount++;
      } else {
        ops.push({ type: 'equal', baseStart: ai, baseCount: 1, curStart: bj, curCount: 1 });
      }
      ai++;
      bj++;
    } else if (step === 'delete') {
      if (last && last.type === 'delete') {
        last.baseCount++;
      } else {
        ops.push({ type: 'delete', baseStart: ai, baseCount: 1, curStart: bj, curCount: 0 });
      }
      ai++;
    } else {
      if (last && last.type === 'insert') {
        last.curCount++;
      } else {
        ops.push({ type: 'insert', baseStart: ai, baseCount: 0, curStart: bj, curCount: 1 });
      }
      bj++;
    }
  }
  return ops;
}

/**
 * Computes compact line-level diff operations (`equal` | `delete` | `insert`) between
 * `baseText` (`HEAD`) and `currentText` (live editor buffer).
 */
export function computeLineDiffOps(baseText, currentText) {
  if (baseText === currentText) {
    const lines = splitLogicalLines(currentText);
    return lines.length > 0
      ? [{ type: 'equal', baseStart: 0, baseCount: lines.length, curStart: 0, curCount: lines.length }]
      : [];
  }

  const aLines = splitLogicalLines(baseText);
  const bLines = splitLogicalLines(currentText);
  const aTotal = aLines.length;
  const bTotal = bLines.length;

  let prefix = 0;
  const minTotal = Math.min(aTotal, bTotal);
  while (prefix < minTotal && aLines[prefix] === bLines[prefix]) {
    prefix++;
  }

  let suffix = 0;
  while (
    suffix < minTotal - prefix &&
    aLines[aTotal - 1 - suffix] === bLines[bTotal - 1 - suffix]
  ) {
    suffix++;
  }

  const ops = [];
  if (prefix > 0) {
    ops.push({ type: 'equal', baseStart: 0, baseCount: prefix, curStart: 0, curCount: prefix });
  }
  const midOps = runBoundedMyers(
    aLines,
    prefix,
    aTotal - prefix - suffix,
    bLines,
    prefix,
    bTotal - prefix - suffix,
  );
  for (const op of midOps) {
    const last = ops[ops.length - 1];
    if (last && last.type === op.type) {
      last.baseCount += op.baseCount;
      last.curCount += op.curCount;
    } else {
      ops.push(op);
    }
  }
  if (suffix > 0) {
    const aSufStart = aTotal - suffix;
    const bSufStart = bTotal - suffix;
    const last = ops[ops.length - 1];
    if (last && last.type === 'equal') {
      last.baseCount += suffix;
      last.curCount += suffix;
    } else {
      ops.push({
        type: 'equal',
        baseStart: aSufStart,
        baseCount: suffix,
        curStart: bSufStart,
        curCount: suffix,
      });
    }
  }
  return ops;
}

/**
 * Maps diff operations onto 1-based current-file gutter markers:
 * - `'modified'`: replaced line(s) where old lines were deleted and new lines inserted at the same locus
 * - `'added'`: newly inserted line(s) beyond replaced line count
 * - `'deleted'`: pure line deletion marker anchored at the surviving adjacent 1-based line
 */
export function computeGutterDiffMarkers(baseText, currentText) {
  const markers = new Map();
  if (baseText === null || baseText === undefined || baseText === currentText) {
    return markers;
  }

  const curLines = splitLogicalLines(currentText);
  const maxCurLine = Math.max(1, curLines.length);
  const ops = computeLineDiffOps(baseText, currentText);

  let i = 0;
  while (i < ops.length) {
    const op = ops[i];
    if (op.type === 'equal') {
      i++;
      continue;
    }

    // Merge adjacent delete + insert runs into a single edit cluster
    let delCount = 0;
    let insCount = 0;
    let curStart0 = op.curStart;
    while (i < ops.length && ops[i].type !== 'equal') {
      if (ops[i].type === 'delete') {
        delCount += ops[i].baseCount;
      } else if (ops[i].type === 'insert') {
        if (insCount === 0) curStart0 = ops[i].curStart;
        insCount += ops[i].curCount;
      }
      i++;
    }

    if (delCount > 0 && insCount > 0) {
      const modLines = Math.min(delCount, insCount);
      for (let k = 0; k < modLines; k++) {
        markers.set(curStart0 + k + 1, 'modified');
      }
      for (let k = modLines; k < insCount; k++) {
        markers.set(curStart0 + k + 1, 'added');
      }
    } else if (insCount > 0) {
      for (let k = 0; k < insCount; k++) {
        markers.set(curStart0 + k + 1, 'added');
      }
    } else if (delCount > 0) {
      const anchorLine1 = Math.max(1, Math.min(maxCurLine, curStart0 + 1));
      if (!markers.has(anchorLine1)) {
        markers.set(anchorLine1, 'deleted');
      }
    }
  }

  return markers;
}

/**
 * Builds structured unified diff hunks (`@@ -oldStart,oldCount +newStart,newCount @@`)
 * for read-only inspection in the Git Diff preview dialog.
 */
export function buildUnifiedDiff(
  baseText,
  currentText,
  { contextLines = 3, maxHunks = 120 } = {},
) {
  const aLines = splitLogicalLines(baseText);
  const bLines = splitLogicalLines(currentText);
  const ops = computeLineDiffOps(baseText, currentText);

  let additions = 0;
  let deletions = 0;
  const changeIndices = [];
  for (let idx = 0; idx < ops.length; idx++) {
    if (ops[idx].type === 'insert') {
      additions += ops[idx].curCount;
      changeIndices.push(idx);
    } else if (ops[idx].type === 'delete') {
      deletions += ops[idx].baseCount;
      changeIndices.push(idx);
    }
  }

  if (changeIndices.length === 0) {
    return { additions: 0, deletions: 0, hunks: [], truncated: false };
  }

  // Group change runs separated by at most `2 * contextLines` equal lines
  const ctx = Math.max(0, contextLines | 0);
  const groups = [];
  let groupStart = changeIndices[0];
  let groupEnd = changeIndices[0];

  for (let c = 1; c < changeIndices.length; c++) {
    const nextIdx = changeIndices[c];
    let betweenEqual = 0;
    for (let k = groupEnd + 1; k < nextIdx; k++) {
      if (ops[k].type === 'equal') betweenEqual += ops[k].baseCount;
    }
    if (betweenEqual <= ctx * 2) {
      groupEnd = nextIdx;
    } else {
      groups.push([groupStart, groupEnd]);
      groupStart = nextIdx;
      groupEnd = nextIdx;
    }
  }
  groups.push([groupStart, groupEnd]);

  const truncated = groups.length > maxHunks;
  const activeGroups = truncated ? groups.slice(0, maxHunks) : groups;
  const hunks = [];

  for (const [firstIdx, lastIdx] of activeGroups) {
    const rows = [];
    let oldStart = ops[firstIdx].baseStart + 1;
    let newStart = ops[firstIdx].curStart + 1;

    // Leading context from preceding equal run
    if (firstIdx > 0 && ops[firstIdx - 1].type === 'equal' && ctx > 0) {
      const prevEq = ops[firstIdx - 1];
      const take = Math.min(ctx, prevEq.baseCount);
      const aOff = prevEq.baseStart + prevEq.baseCount - take;
      const bOff = prevEq.curStart + prevEq.curCount - take;
      oldStart = aOff + 1;
      newStart = bOff + 1;
      for (let k = 0; k < take; k++) {
        rows.push({
          kind: 'ctx',
          oldLine: aOff + k + 1,
          newLine: bOff + k + 1,
          text: aLines[aOff + k],
        });
      }
    }

    let oldLines = rows.length;
    let newLines = rows.length;

    for (let idx = firstIdx; idx <= lastIdx; idx++) {
      const op = ops[idx];
      if (op.type === 'equal') {
        for (let k = 0; k < op.baseCount; k++) {
          rows.push({
            kind: 'ctx',
            oldLine: op.baseStart + k + 1,
            newLine: op.curStart + k + 1,
            text: aLines[op.baseStart + k],
          });
        }
        oldLines += op.baseCount;
        newLines += op.curCount;
      } else if (op.type === 'delete') {
        for (let k = 0; k < op.baseCount; k++) {
          rows.push({
            kind: 'del',
            oldLine: op.baseStart + k + 1,
            newLine: 0,
            text: aLines[op.baseStart + k],
          });
        }
        oldLines += op.baseCount;
      } else if (op.type === 'insert') {
        for (let k = 0; k < op.curCount; k++) {
          rows.push({
            kind: 'add',
            oldLine: 0,
            newLine: op.curStart + k + 1,
            text: bLines[op.curStart + k],
          });
        }
        newLines += op.curCount;
      }
    }

    // Trailing context from following equal run
    if (lastIdx + 1 < ops.length && ops[lastIdx + 1].type === 'equal' && ctx > 0) {
      const nextEq = ops[lastIdx + 1];
      const take = Math.min(ctx, nextEq.baseCount);
      for (let k = 0; k < take; k++) {
        rows.push({
          kind: 'ctx',
          oldLine: nextEq.baseStart + k + 1,
          newLine: nextEq.curStart + k + 1,
          text: aLines[nextEq.baseStart + k],
        });
      }
      oldLines += take;
      newLines += take;
    }

    if (oldLines === 0) oldStart = Math.max(0, oldStart - 1);
    if (newLines === 0) newStart = Math.max(0, newStart - 1);

    hunks.push({
      header: `@@ -${oldStart},${oldLines} +${newStart},${newLines} @@`,
      oldStart,
      oldLines,
      newStart,
      newLines,
      rows,
    });
  }

  return { additions, deletions, hunks, truncated };
}
