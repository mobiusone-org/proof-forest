// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Authentic `bussproofs.sty` Derivation Forest Layout Engine
// 1. Frameless typographic sequents stacked directly across crisp horizontal inference lines.
// 2. Exact bounding-box + rule-label contour spacing so premises/labels NEVER collide.
// 3. Automatic 2D shelf packing with guaranteed clearance so separate trees NEVER overlap by default.

import { SpatialRTree } from './rtree.js';
import { getTreeOffset, setTreeOffset, NOTE_BASE_WIDTH, NOTE_BASE_MIN_HEIGHT } from './history.js';
import { buildSequentParts, layoutSequentRuns, measureStubPx, measureRulePx, getTypographyMetrics } from './math.js';

const RULE_GAP_X = 8;       // Gap between right end of inference bar and rule label
const BAR_PAD_X = 5;        // Slight overhang of horizontal fraction line past text

const TREE_GAP_X = 140;     // Horizontal breathing room between distinct theorem trees
const TREE_GAP_Y = 130;     // Vertical breathing room between theorem rows

let nextSceneLayoutId = 0;
let nextTreeGeomId = 0;
const forestIndexCache = new WeakMap();
const treeLocalLayoutCache = new WeakMap();

function populateTreeLocalMap(tree, rawNodesById, localMapsByTree) {
  const localMap = new Map();
  const tNodes = tree.nodes || [];
  for (let j = 0; j < tNodes.length; j++) {
    const n = tNodes[j];
    localMap.set(n.id, n);
    rawNodesById.set(n.id, n);
  }
  localMapsByTree.set(tree, localMap);
  return localMap;
}

function getOrBuildForestMaps(forest) {
  const trees = forest.trees || [];
  const firstTree = trees.length > 0 ? trees[0] : null;
  const lastTree = trees.length > 0 ? trees[trees.length - 1] : null;
  const cached = forestIndexCache.get(forest);
  if (
    cached &&
    cached.treeCount === trees.length &&
    cached.firstTree === firstTree &&
    cached.lastTree === lastTree
  ) {
    return cached;
  }

  const rawNodesById = new Map();
  const rawTreesById = new Map();
  const localMapsByTree = new WeakMap();

  for (let i = 0; i < trees.length; i++) {
    const tree = trees[i];
    rawTreesById.set(tree.id, tree);
    populateTreeLocalMap(tree, rawNodesById, localMapsByTree);
  }

  const entry = {
    treeCount: trees.length,
    firstTree,
    lastTree,
    rawNodesById,
    rawTreesById,
    localMapsByTree,
  };
  forestIndexCache.set(forest, entry);
  return entry;
}

function collectTreeMapSliceSig(treeNodes, localMap, keys, sep, formatVal) {
  if (keys.length === 0) return '';
  const matched = [];
  if (keys.length <= treeNodes.length) {
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (!localMap.has(k)) continue;
      const entry = formatVal(k);
      if (entry) matched.push(entry);
    }
    if (matched.length > 1) matched.sort();
  } else {
    for (let i = 0; i < treeNodes.length; i++) {
      const entry = formatVal(treeNodes[i].id);
      if (entry) matched.push(entry);
    }
  }
  return matched.join(sep);
}

function computeTreeLocalSig(tree, localMap, orientation, compactGamma, typoScaleKey, foldedNodes, foldedKeys, nodeOffsets, pinKeys, draggingPinnedId) {
  const treeNodes = tree.nodes || [];
  const foldPart = collectTreeMapSliceSig(treeNodes, localMap, foldedKeys, ',', (k) => (foldedNodes[k] ? k : ''));
  const pinPart = collectTreeMapSliceSig(treeNodes, localMap, pinKeys, ';', (k) => {
    const off = nodeOffsets[k];
    return off ? `${k}:${off.x},${off.y}` : '';
  });
  const dragPart = draggingPinnedId && localMap.has(draggingPinnedId) ? draggingPinnedId : '';
  return `${orientation}|${compactGamma ? 1 : 0}|${typoScaleKey}|${treeNodes.length}|${tree.verdict || ''}|${tree.declKind || ''}|${tree.name || ''}|${foldPart}|${pinPart}|${dragPart}`;
}

function formatStubText(goal) {
  const g = String(goal || '⊤').trim();
  const short = g.length > 30 ? `${g.slice(0, 29)}…` : g;
  return `⊢ ${short}`;
}

export function computeForestLayout(forest, layout = null, options = {}) {
  const orientation = options.orientation || layout?.orientation || 'gentzen'; // 'gentzen' | 'topdown'
  const compactGamma = options.compactGamma !== false;
  const draggingPinnedId = options.draggingPinnedId || null;
  const nodeOffsets = layout?.nodeOffsets || {};
  const foldedNodes = layout?.foldedNodes || {};
  const signY = orientation === 'gentzen' ? -1 : 1;
  const typo = getTypographyMetrics();
  const NODE_H = typo.nodeH;
  const LEVEL_STEP_Y = typo.levelStepY;
  const PREMISE_GAP_X = Math.round(34 * typo.scale);
  const CAPTION_SPACE_Y = Math.round(40 * typo.scale);
  const CAPTION_H = Math.round(25 * typo.scale);
  const ruleGapX = Math.round(RULE_GAP_X * typo.scale);
  const barPadX = Math.round(BAR_PAD_X * typo.scale);
  const barOffsetY = Math.round(6.5 * typo.scale);

  const nodesById = new Map();
  const barsByNodeId = new Map();
  const nodesBySourceLine = new Map();
  const treesById = new Map();
  const visibleNodes = [];
  const bars = [];
  const stubs = [];
  const connectors = [];
  const captions = [];
  const captionsByTreeId = new Map();
  const lemmaArcs = [];
  const metaArcs = [];
  const noteConnectors = [];

  if (!forest || !forest.trees) {
    return {
      layoutId: ++nextSceneLayoutId,
      nodesById,
      barsByNodeId,
      nodesBySourceLine,
      treesById,
      trees: [],
      visibleNodes,
      bars,
      stubs,
      connectors,
      captions,
      lemmaArcs,
      metaArcs,
      notes: [],
      notesById: new Map(),
      noteConnectors,
      bounds: { minX: -500, minY: -350, maxX: 500, maxY: 350 },
      rtree: new SpatialRTree(),
    };
  }

  // Pass 1: Build or reuse cached local relative `bussproofs` geometry for every tree around local origin (0, 0)
  const placedTrees = [];
  const { rawNodesById, rawTreesById, localMapsByTree } = getOrBuildForestMaps(forest);
  const foldedKeys = Object.keys(foldedNodes);
  const pinKeys = Object.keys(nodeOffsets);
  const typoScaleKey = typo.scale.toFixed(4);
  const capOffset = Math.round(22 * typo.scale);

  for (let tIdx = 0; tIdx < forest.trees.length; tIdx++) {
    const tree = forest.trees[tIdx];
    const localMap = localMapsByTree.get(tree) || populateTreeLocalMap(tree, rawNodesById, localMapsByTree);

    const rootRaw = localMap.get(tree.rootId) || tree.nodes?.[0];
    if (!rootRaw) continue;

    const sig = computeTreeLocalSig(
      tree,
      localMap,
      orientation,
      compactGamma,
      typoScaleKey,
      foldedNodes,
      foldedKeys,
      nodeOffsets,
      pinKeys,
      draggingPinnedId,
    );
    const cachedTree = treeLocalLayoutCache.get(tree);
    if (cachedTree && cachedTree.sig === sig) {
      placedTrees.push({ bt: cachedTree.bt, baseX: 0, baseY: 0 });
      continue;
    }

    const localNodes = [];
    const localBars = [];
    const localConns = [];

    function countHiddenDescendants(nodeId) {
      const n = localMap.get(nodeId);
      if (!n || !n.premiseIds) return 0;
      let total = 0;
      for (const cid of n.premiseIds) {
        total += 1 + countHiddenDescendants(cid);
      }
      return total;
    }

    // Recursively build subtree in local coordinates and return its exact [subMinX, subMaxX]
    function layoutSubtree(nodeId, depth) {
      const n = localMap.get(nodeId);
      if (!n) return null;

      const nodeStartIdx = localNodes.length;
      const seqParts = buildSequentParts(n, compactGamma);
      const seqLayout = layoutSequentRuns(seqParts);
      const textW = seqLayout.width;
      const cardW = Math.max(44, textW + 12);
      const cardH = NODE_H;

      const canFold = Boolean(n.premiseIds && n.premiseIds.length > 0);
      const isFolded = Boolean(foldedNodes[nodeId] && canFold);
      const hiddenCount = isFolded ? countHiddenDescendants(nodeId) : 0;

      let ruleLabel = n.ruleName || '';
      if (isFolded && hiddenCount > 0) {
        ruleLabel = `${ruleLabel} [+${hiddenCount}]`.trim();
      }
      const ruleW = measureRulePx(ruleLabel) + (isFolded ? 12 : 4);

      // Layout active premise subtrees left-to-right with zero-overlap bounding contours.
      // When a premise is detached (`isPinned`), collapse its wide upper subtree out of the parent's
      // horizontal contour while reserving a compact `⊢ φ` reference stub slot so N-ary inference bars
      // always preserve their true premise count!
      const childSubtrees = [];
      if (!isFolded && n.premiseIds && n.premiseIds.length > 0) {
        let cursorX = 0;
        for (let i = 0; i < n.premiseIds.length; i++) {
          const sub = layoutSubtree(n.premiseIds[i], depth + 1);
          if (!sub) continue;

          if (sub.root.isPinned) {
            const stubText = formatStubText(sub.root.goal);
            const stubW = Math.max(Math.round(44 * typo.scale), measureStubPx(stubText) + Math.round(22 * typo.scale));
            const slotLeft = childSubtrees.length > 0 ? cursorX + PREMISE_GAP_X : 0;
            const slotCx = slotLeft + stubW * 0.5;
            shiftSubtreeX(sub, slotCx - sub.root.localCx);
            sub.stubText = stubText;
            sub.stubW = stubW;
            cursorX = slotLeft + stubW;
          } else {
            if (childSubtrees.length > 0) {
              const shiftX = (cursorX + PREMISE_GAP_X) - sub.minX;
              shiftSubtreeX(sub, shiftX);
            } else {
              const shiftX = -sub.minX;
              shiftSubtreeX(sub, shiftX);
            }
            cursorX = sub.maxX;
          }
          childSubtrees.push(sub);
        }
      }

      // In `bussproofs.sty`, the conclusion is centered directly under the midpoint of its premises' conclusions/stubs
      let conclCx = 0;
      if (childSubtrees.length === 1) {
        conclCx = childSubtrees[0].root.localCx;
      } else if (childSubtrees.length > 1) {
        const firstRoot = childSubtrees[0].root;
        const lastRoot = childSubtrees[childSubtrees.length - 1].root;
        conclCx = (firstRoot.localCx + lastRoot.localCx) * 0.5;
      }

      const localY = depth * signY * LEVEL_STEP_Y;

      // Apply user's manual branch pinOffset from SidecarLayout if present
      const pinOff = nodeOffsets[nodeId] || null;
      const ownPinX = pinOff ? pinOff.x : 0;
      const ownPinY = pinOff ? pinOff.y : 0;
      const isPinned = Boolean(draggingPinnedId === nodeId || (pinOff && (Math.abs(ownPinX) > 1 || Math.abs(ownPinY) > 1)));

      const nodeObj = {
        ...n,
        folded: isFolded,
        pinOffset: pinOff,
        treeId: tree.id,
        treeName: tree.name,
        treeVerdict: tree.verdict || 'verified',
        treeUsedAxioms: Array.isArray(tree.usedAxioms) ? tree.usedAxioms : [],
        declKind: tree.declKind,
        sequentText: seqParts.fullText,
        seqLayout,
        localCx: conclCx,
        localCy: localY,
        pinAccumX: ownPinX,
        pinAccumY: ownPinY,
        w: cardW,
        h: cardH,
        hiddenCount,
        isRoot: nodeId === rootRaw.id,
        isPinned,
      };
      localNodes.push(nodeObj);
      const nodeEndIdx = localNodes.length;

      // Inference bar spans strictly across the conclusion AND all immediate premise slots
      // (both inline sequents and detached-premise `⊢ φ` reference stubs!)
      let barX1 = conclCx - cardW * 0.5 - barPadX;
      let barX2 = conclCx + cardW * 0.5 + barPadX;
      for (const ch of childSubtrees) {
        const slotHalfW = (ch.root.isPinned ? ch.stubW : ch.root.w) * 0.5;
        barX1 = Math.min(barX1, ch.root.localCx - slotHalfW - barPadX);
        barX2 = Math.max(barX2, ch.root.localCx + slotHalfW + barPadX);
      }

      const barObj = {
        id: `bar_${nodeObj.id}`,
        nodeRef: nodeObj,
        localX1: barX1,
        localX2: barX2,
        localY: orientation === 'gentzen'
          ? localY - cardH * 0.5 - barOffsetY
          : localY + cardH * 0.5 + barOffsetY,
        ruleName: ruleLabel,
        ruleW,
        ruleKind: n.ruleKind,
        status: n.status,
        hasError: Boolean(n.hasError),
        canFold,
        folded: isFolded,
        hiddenCount,
      };
      localBars.push(barObj);

      // Compute exact subtree horizontal & vertical bounds (including right-hand rule label!)
      let minX = Math.min(conclCx - cardW * 0.5, barX1);
      let maxX = Math.max(conclCx + cardW * 0.5, barX2 + (ruleLabel ? ruleGapX + ruleW : 0));
      let minY = Math.min(localY - cardH * 0.5, barObj.localY - 8);
      let maxY = Math.max(localY + cardH * 0.5, barObj.localY + 8);

      for (const ch of childSubtrees) {
        if (ch.root.isPinned) {
          const sMinX = ch.root.localCx - ch.stubW * 0.5;
          const sMaxX = ch.root.localCx + ch.stubW * 0.5;
          const sMinY = ch.root.localCy - cardH * 0.5;
          const sMaxY = ch.root.localCy + cardH * 0.5;
          if (sMinX < minX) minX = sMinX;
          if (sMaxX > maxX) maxX = sMaxX;
          if (sMinY < minY) minY = sMinY;
          if (sMaxY > maxY) maxY = sMaxY;

          localConns.push({
            parentRef: nodeObj,
            childRef: ch.root,
            stubText: ch.stubText || formatStubText(ch.root.goal),
            stubW: ch.stubW || ch.root.w,
          });
        } else {
          if (ch.minX < minX) minX = ch.minX;
          if (ch.maxX > maxX) maxX = ch.maxX;
          if (ch.minY < minY) minY = ch.minY;
          if (ch.maxY > maxY) maxY = ch.maxY;
        }
      }

      return {
        root: nodeObj,
        children: childSubtrees,
        nodeStartIdx,
        nodeEndIdx,
        minX,
        maxX,
        minY,
        maxY,
      };
    }

    function shiftSubtreeX(sub, dx) {
      if (dx === 0) return;
      for (let k = sub.nodeStartIdx; k < sub.nodeEndIdx; k++) {
        localNodes[k].localCx += dx;
        localBars[k].localX1 += dx;
        localBars[k].localX2 += dx;
      }
      sub.minX += dx;
      sub.maxX += dx;
    }

    // Propagate parent manual pin offsets down to descendants
    function propagatePins(sub, parentPinX, parentPinY) {
      const nodeObj = sub.root;
      const totalPinX = parentPinX + (nodeObj.pinOffset ? nodeObj.pinOffset.x : 0);
      const totalPinY = parentPinY + (nodeObj.pinOffset ? nodeObj.pinOffset.y : 0);
      nodeObj.pinAccumX = totalPinX;
      nodeObj.pinAccumY = totalPinY;
      for (let i = 0; i < sub.children.length; i++) {
        propagatePins(sub.children[i], totalPinX, totalPinY);
      }
    }

    const builtRoot = layoutSubtree(rootRaw.id, 0);
    if (!builtRoot) continue;

    // Re-center so the root conclusion sits cleanly at localCx = 0
    const rootShift = -builtRoot.root.localCx;
    shiftSubtreeX(builtRoot, rootShift);
    propagatePins(builtRoot, 0, 0);

    // Ensure caption width below root (+ link port when reusable) is respected in horizontal bounds!
    const captionText = tree.verdict === 'axiomatic'
      ? `${tree.declKind} ${tree.name} · axiom`
      : `${tree.declKind} ${tree.name}`;
    const canConnect = tree.declKind !== 'example' && Boolean(tree.name);
    const captionW = measureRulePx(captionText) + Math.round((canConnect ? 48 : 34) * typo.scale);
    const finalMinX = Math.min(builtRoot.minX, -captionW * 0.5);
    const finalMaxX = Math.max(builtRoot.maxX, captionW * 0.5);
    const finalMinY = orientation === 'gentzen' ? builtRoot.minY : builtRoot.minY - CAPTION_SPACE_Y;
    const finalMaxY = orientation === 'gentzen' ? builtRoot.maxY + CAPTION_SPACE_Y : builtRoot.maxY;

    // Precompute full local raster bounds (including detached branch pinAccumX/Y, rule labels, stubs & caption)
    let rMinX = Infinity, rMinY = Infinity, rMaxX = -Infinity, rMaxY = -Infinity;
    for (let i = 0; i < localNodes.length; i++) {
      const nd = localNodes[i];
      const cx = nd.localCx + nd.pinAccumX;
      const cy = nd.localCy + nd.pinAccumY;
      const leftExtra = (nd.status === 'open' || nd.hasError) ? Math.round(12 * typo.scale) : 0;
      const x0 = cx - nd.w * 0.5 - leftExtra;
      const x1 = cx + nd.w * 0.5;
      const y0 = cy - nd.h * 0.5;
      const y1 = cy + nd.h * 0.5;
      if (x0 < rMinX) rMinX = x0;
      if (x1 > rMaxX) rMaxX = x1;
      if (y0 < rMinY) rMinY = y0;
      if (y1 > rMaxY) rMaxY = y1;
    }
    for (let i = 0; i < localBars.length; i++) {
      const lb = localBars[i];
      const px = lb.nodeRef.pinAccumX;
      const py = lb.nodeRef.pinAccumY;
      const x0 = lb.localX1 + px;
      const x1 = lb.localX2 + px + ruleGapX + lb.ruleW;
      const y0 = lb.localY + py - 10;
      const y1 = lb.localY + py + 10;
      if (x0 < rMinX) rMinX = x0;
      if (x1 > rMaxX) rMaxX = x1;
      if (y0 < rMinY) rMinY = y0;
      if (y1 > rMaxY) rMaxY = y1;
    }
    for (let i = 0; i < localConns.length; i++) {
      const lc = localConns[i];
      if (!lc.childRef.isPinned) continue;
      const scx = lc.childRef.localCx + lc.parentRef.pinAccumX;
      const scy = lc.childRef.localCy + lc.parentRef.pinAccumY;
      if (scx - lc.stubW * 0.5 < rMinX) rMinX = scx - lc.stubW * 0.5;
      if (scx + lc.stubW * 0.5 > rMaxX) rMaxX = scx + lc.stubW * 0.5;
      if (scy - NODE_H * 0.5 < rMinY) rMinY = scy - NODE_H * 0.5;
      if (scy + NODE_H * 0.5 > rMaxY) rMaxY = scy + NODE_H * 0.5;
    }
    const rootNd = builtRoot.root;
    const rootRelCx = rootNd.localCx + rootNd.pinAccumX;
    const rootRelTop = rootNd.localCy + rootNd.pinAccumY - rootNd.h * 0.5;
    const capRelCy = orientation === 'gentzen'
      ? rootRelTop + rootNd.h + capOffset
      : rootRelTop - capOffset;
    if (rootRelCx - captionW * 0.5 < rMinX) rMinX = rootRelCx - captionW * 0.5;
    if (rootRelCx + captionW * 0.5 > rMaxX) rMaxX = rootRelCx + captionW * 0.5;
    if (capRelCy - CAPTION_H * 0.5 < rMinY) rMinY = capRelCy - CAPTION_H * 0.5;
    if (capRelCy + CAPTION_H * 0.5 > rMaxY) rMaxY = capRelCy + CAPTION_H * 0.5;

    const bt = {
      geomId: ++nextTreeGeomId,
      tree,
      rootId: rootNd.id,
      localNodes,
      localBars,
      localConns,
      captionText,
      captionW,
      canConnect,
      localMinX: finalMinX,
      localMaxX: finalMaxX,
      localMinY: finalMinY,
      localMaxY: finalMaxY,
      rasterRelMinX: Math.floor(rMinX) - 16,
      rasterRelMinY: Math.floor(rMinY) - 16,
      rasterRelMaxX: Math.ceil(rMaxX) + 16,
      rasterRelMaxY: Math.ceil(rMaxY) + 16,
      width: finalMaxX - finalMinX,
      height: finalMaxY - finalMinY,
    };
    treeLocalLayoutCache.set(tree, { sig, bt });
    placedTrees.push({ bt, baseX: 0, baseY: 0 });
  }

  // Pass 2: Guaranteed Non-Overlapping 2D Shelf Packing for all unpinned trees
  let maxSingleW = 600;
  let totalArea = 0;
  for (let i = 0; i < placedTrees.length; i++) {
    const bt = placedTrees[i].bt;
    if (bt.width > maxSingleW) maxSingleW = bt.width;
    totalArea += (bt.width + TREE_GAP_X) * (bt.height + TREE_GAP_Y);
  }
  // Choose balanced shelf width: single row for small 2-3 theorem presets, clean multi-row grid for larger forests
  const targetRowWidth = placedTrees.length <= 3
    ? Infinity
    : Math.max(maxSingleW + 100, Math.sqrt(totalArea) * 1.45);

  const rows = [];
  let curRow = [];
  let curRowW = 0;

  for (let i = 0; i < placedTrees.length; i++) {
    const pt = placedTrees[i];
    const bt = pt.bt;
    const manualOff = getTreeOffset(layout, bt.tree);
    if (manualOff && Number.isFinite(manualOff.x) && Number.isFinite(manualOff.y)) continue; // User-dragged trees keep their explicit world coordinates
    if (curRow.length > 0 && curRowW + TREE_GAP_X + bt.width > targetRowWidth) {
      rows.push(curRow);
      curRow = [pt];
      curRowW = bt.width;
    } else {
      if (curRow.length > 0) curRowW += TREE_GAP_X;
      curRow.push(pt);
      curRowW += bt.width;
    }
  }
  if (curRow.length > 0) rows.push(curRow);

  // Assign world anchors `(baseX, baseY)` row-by-row so conclusions in each shelf share a clean baseline
  let rowTopY = 0;
  for (const row of rows) {
    // In Gentzen mode, `localMinY` is negative (premises extend upward from root y=0).
    // Aligning all roots in a shelf at `rootY = rowTopY - min(localMinY)` aligns their conclusion baselines!
    let minLocalY = 0;
    let maxLocalBottom = 0;
    for (const pt of row) {
      if (pt.bt.localMinY < minLocalY) minLocalY = pt.bt.localMinY;
      if (pt.bt.localMaxY > maxLocalBottom) maxLocalBottom = pt.bt.localMaxY;
    }
    const baselineY = rowTopY - minLocalY;
    let cursorLeftX = 0;

    for (const pt of row) {
      pt.baseX = Math.round(cursorLeftX - pt.bt.localMinX);
      pt.baseY = Math.round(baselineY);
      cursorLeftX += pt.bt.width + TREE_GAP_X;
    }
    rowTopY = baselineY + maxLocalBottom + TREE_GAP_Y;
  }

  // Apply explicit rootOffset from SidecarLayout for any manually moved trees
  for (let i = 0; i < placedTrees.length; i++) {
    const pt = placedTrees[i];
    const manualOff = getTreeOffset(layout, pt.bt.tree);
    if (manualOff && Number.isFinite(manualOff.x) && Number.isFinite(manualOff.y)) {
      pt.baseX = manualOff.x;
      pt.baseY = manualOff.y;
    }
  }

  // Pass 3: Materialize world-space nodes, inference bars, detached-pin connectors, and captions
  const sceneTrees = [];
  for (let pIdx = 0; pIdx < placedTrees.length; pIdx++) {
    const { bt, baseX, baseY } = placedTrees[pIdx];
    let tMinX = Infinity, tMinY = Infinity, tMaxX = -Infinity, tMaxY = -Infinity;
    const treeNodes = [];
    const treeBars = [];
    const treeStubs = [];
    const treeConnectors = [];
    let treeCaption = null;

    for (let i = 0; i < bt.localNodes.length; i++) {
      const nd = bt.localNodes[i];
      const cx = baseX + nd.localCx + nd.pinAccumX;
      const cy = baseY + nd.localCy + nd.pinAccumY;
      const x = cx - nd.w * 0.5;
      const y = cy - nd.h * 0.5;

      const worldNode = {
        ...nd,
        cx,
        cy,
        x,
        y,
      };
      nodesById.set(worldNode.id, worldNode);
      visibleNodes.push(worldNode);
      treeNodes.push(worldNode);
      if (worldNode.sourceLine > 0) {
        let bucket = nodesBySourceLine.get(worldNode.sourceLine);
        if (!bucket) {
          bucket = [];
          nodesBySourceLine.set(worldNode.sourceLine, bucket);
        }
        bucket.push(worldNode);
      }

      if (x < tMinX) tMinX = x;
      if (y < tMinY) tMinY = y;
      if (x + nd.w > tMaxX) tMaxX = x + nd.w;
      if (y + nd.h > tMaxY) tMaxY = y + nd.h;
    }

    for (let i = 0; i < bt.localBars.length; i++) {
      const lb = bt.localBars[i];
      const owner = nodesById.get(lb.nodeRef.id);
      if (!owner) continue;

      // Recompute bar span in world space around owner & any unpinned visible premises
      const x1 = baseX + lb.localX1 + lb.nodeRef.pinAccumX;
      const x2 = baseX + lb.localX2 + lb.nodeRef.pinAccumX;
      const y = baseY + lb.localY + lb.nodeRef.pinAccumY;

      // Only draw an inference bar when the node is justified or folded or explicitly sorry;
      // in `bussproofs`, every tactic step (including `exact`, `rfl`, `omega`, `sorry`) has its rule line!
      const barWorld = {
        id: lb.id,
        nodeId: owner.id,
        treeId: bt.tree.id,
        x1,
        x2,
        ruleX: x2 + ruleGapX,
        y,
        ruleName: lb.ruleName,
        ruleW: lb.ruleW,
        ruleKind: lb.ruleKind,
        status: lb.status,
        hasError: lb.hasError,
        canFold: lb.canFold,
        folded: lb.folded,
        hiddenCount: lb.hiddenCount,
      };
      bars.push(barWorld);
      treeBars.push(barWorld);
      barsByNodeId.set(owner.id, barWorld);

      if (x1 < tMinX) tMinX = x1;
      if (x2 + ruleGapX + lb.ruleW > tMaxX) tMaxX = x2 + ruleGapX + lb.ruleW;
      if (y - 8 < tMinY) tMinY = y - 8;
      if (y + 8 > tMaxY) tMaxY = y + 8;
    }

    // Emit Reference Stubs (`⊢ φ`) above the inference bar + Bezier leader connectors
    // whenever a premise branch has been manually detached onto the whiteboard!
    for (let i = 0; i < bt.localConns.length; i++) {
      const lc = bt.localConns[i];
      const childW = nodesById.get(lc.childRef.id);
      const parentW = nodesById.get(lc.parentRef.id);
      if (!childW || !parentW) continue;
      if (!childW.isPinned) continue;

      const stubCx = baseX + lc.childRef.localCx + lc.parentRef.pinAccumX;
      const stubCy = baseY + lc.childRef.localCy + lc.parentRef.pinAccumY;
      const stubW = lc.stubW;
      const stubH = NODE_H;

      const stubObj = {
        id: `stub_${parentW.id}_${childW.id}`,
        parentNodeId: parentW.id,
        targetNodeId: childW.id,
        treeId: bt.tree.id,
        text: lc.stubText,
        status: childW.status,
        cx: stubCx,
        cy: stubCy,
        x: stubCx - stubW * 0.5,
        y: stubCy - stubH * 0.5,
        w: stubW,
        h: stubH,
      };
      stubs.push(stubObj);
      treeStubs.push(stubObj);
      if (stubObj.x < tMinX) tMinX = stubObj.x;
      if (stubObj.x + stubObj.w > tMaxX) tMaxX = stubObj.x + stubObj.w;
      if (stubObj.y < tMinY) tMinY = stubObj.y;
      if (stubObj.y + stubObj.h > tMaxY) tMaxY = stubObj.y + stubObj.h;

      // Route connector smoothly without cutting across the parent's horizontal inference bar
      const dx = childW.cx - stubCx;
      const dy = childW.cy - stubCy;
      let x1, y1, x2, y2, orient;

      if (orientation === 'gentzen' && dy <= -10) {
        x1 = stubCx;
        y1 = stubObj.y - 1;
        x2 = childW.cx;
        y2 = childW.y + childW.h + 2;
        orient = 'vertical';
      } else if (orientation === 'topdown' && dy >= 10) {
        x1 = stubCx;
        y1 = stubObj.y + stubObj.h + 1;
        x2 = childW.cx;
        y2 = childW.y - 2;
        orient = 'vertical';
      } else if (dx >= 0) {
        x1 = stubObj.x + stubObj.w + 2;
        y1 = stubCy;
        x2 = childW.x - 4;
        y2 = childW.cy;
        orient = 'horizontal';
      } else {
        x1 = stubObj.x - 2;
        y1 = stubCy;
        x2 = childW.x + childW.w + 4;
        y2 = childW.cy;
        orient = 'horizontal';
      }

      const connObj = {
        id: `pin_conn_${parentW.id}_${childW.id}`,
        fromId: parentW.id,
        toId: childW.id,
        x1,
        y1,
        x2,
        y2,
        orient,
        status: childW.status,
      };
      connectors.push(connObj);
      treeConnectors.push(connObj);
    }

    const rootPlaced = nodesById.get(bt.rootId);
    if (rootPlaced) {
      const capY = orientation === 'gentzen'
        ? rootPlaced.y + rootPlaced.h + capOffset
        : rootPlaced.y - capOffset;
      const capX = rootPlaced.cx - bt.captionW * 0.5;
      const capObj = {
        id: `cap_${bt.tree.id}`,
        treeId: bt.tree.id,
        treeName: bt.tree.name,
        declKind: bt.tree.declKind,
        verdict: bt.tree.verdict || 'verified',
        text: bt.captionText,
        canConnect: bt.canConnect,
        dotX: capX + Math.round(11 * typo.scale),
        textX: capX + Math.round(20 * typo.scale),
        portSepX: capX + bt.captionW - Math.round(22 * typo.scale),
        portX: capX + bt.captionW - Math.round(12 * typo.scale),
        portY: capY,
        cx: rootPlaced.cx,
        cy: capY,
        x: capX,
        y: capY - CAPTION_H * 0.5,
        w: bt.captionW,
        h: CAPTION_H,
      };
      captions.push(capObj);
      captionsByTreeId.set(bt.tree.id, capObj);
      treeCaption = capObj;
      tMinX = Math.min(tMinX, capObj.x);
      tMaxX = Math.max(tMaxX, capObj.x + capObj.w);
      tMinY = Math.min(tMinY, capObj.y);
      tMaxY = Math.max(tMaxY, capObj.y + capObj.h);
    }

    const treeSceneObj = {
      ...bt.tree,
      geomId: bt.geomId,
      rootPlaced,
      baseX,
      baseY,
      minX: tMinX,
      minY: tMinY,
      maxX: tMaxX,
      maxY: tMaxY,
      rasterRelMinX: bt.rasterRelMinX,
      rasterRelMinY: bt.rasterRelMinY,
      rasterRelMaxX: bt.rasterRelMaxX,
      rasterRelMaxY: bt.rasterRelMaxY,
      rasterMinX: baseX + bt.rasterRelMinX,
      rasterMinY: baseY + bt.rasterRelMinY,
      rasterMaxX: baseX + bt.rasterRelMaxX,
      rasterMaxY: baseY + bt.rasterRelMaxY,
      treeNodes,
      treeBars,
      treeStubs,
      treeConnectors,
      treeCaption,
    };
    treesById.set(bt.tree.id, treeSceneObj);
    sceneTrees.push(treeSceneObj);
  }

  function resolveSequentAnchor(anchorNodeId) {
    if (!anchorNodeId) return { status: 'unanchored', node: null, isFallback: false };
    if (rawNodesById.has(anchorNodeId)) {
      const vis = nodesById.get(anchorNodeId);
      return vis
        ? { status: 'resolved', node: vis, isFallback: false }
        : { status: 'folded', node: null, isFallback: false };
    }

    // Non-destructive ancestor fallback: walk up `<treeId>_r_0_1` -> `<treeId>_r_0` -> `<treeId>_r`
    let cand = anchorNodeId;
    while (/_r(?:_\d+)+$/.test(cand)) {
      cand = cand.replace(/_\d+$/, '');
      if (rawNodesById.has(cand)) {
        const vis = nodesById.get(cand);
        return vis
          ? { status: 'resolved', node: vis, isFallback: true }
          : { status: 'folded', node: null, isFallback: true };
      }
    }

    const m = anchorNodeId.match(/^(.*)_r(?:_\d+)*$/);
    const treeId = m ? m[1] : anchorNodeId;
    const rawTree = rawTreesById.get(treeId);
    if (rawTree?.rootId && rawNodesById.has(rawTree.rootId)) {
      const vis = nodesById.get(rawTree.rootId);
      return vis
        ? { status: 'resolved', node: vis, isFallback: true }
        : { status: 'folded', node: null, isFallback: true };
    }

    return { status: 'orphan', node: null, isFallback: false };
  }

  function resolveVisibleTargetNode(nodeId) {
    if (!nodeId) return null;
    const direct = nodesById.get(nodeId);
    if (direct) return direct;
    let cand = nodeId;
    while (/_r(?:_\d+)+$/.test(cand)) {
      cand = cand.replace(/_\d+$/, '');
      const vis = nodesById.get(cand);
      if (vis) return vis;
    }
    return null;
  }

  // Optional Cross-Theorem Lemma Links & Coupled Metavariables
  if (forest.lemmaLinks) {
    for (const link of forest.lemmaLinks) {
      const fromTree = treesById.get(link.fromTreeId);
      const toNode = resolveVisibleTargetNode(link.toNodeId);
      if (fromTree && fromTree.rootPlaced && toNode && toNode.treeId !== link.fromTreeId) {
        const fromCap = captionsByTreeId.get(link.fromTreeId) || null;
        const ep = computeLemmaLinkEndpoints(fromTree, fromCap, toNode, {
          typoScale: typo.scale,
        });
        if (ep) {
          lemmaArcs.push({
            ...link,
            resolvedToNodeId: toNode.id,
            fromRootId: fromTree.rootPlaced.id,
            x1: ep.x1,
            y1: ep.y1,
            cp1x: ep.cp1x,
            cp1y: ep.cp1y,
            cp2x: ep.cp2x,
            cp2y: ep.cp2y,
            x2: ep.x2,
            y2: ep.y2,
            minX: Math.min(ep.x1, ep.cp1x, ep.cp2x, ep.x2) - 10,
            minY: Math.min(ep.y1, ep.cp1y, ep.cp2y, ep.y2) - 10,
            maxX: Math.max(ep.x1, ep.cp1x, ep.cp2x, ep.x2) + 10,
            maxY: Math.max(ep.y1, ep.cp1y, ep.cp2y, ep.y2) + 10,
          });
        }
      }
    }
  }

  if (forest.metaLinks) {
    for (const ml of forest.metaLinks) {
      const a = resolveVisibleTargetNode(ml.fromNode);
      const b = resolveVisibleTargetNode(ml.toNode);
      if (a && b && a.id !== b.id) {
        const ep = computeMetaLinkEndpoints(a, b, {
          typoScale: typo.scale,
        });
        if (ep) {
          metaArcs.push({
            ...ml,
            resolvedFromId: a.id,
            resolvedToId: b.id,
            x1: ep.x1,
            y1: ep.y1,
            cp1x: ep.cp1x,
            cp1y: ep.cp1y,
            cp2x: ep.cp2x,
            cp2y: ep.cp2y,
            x2: ep.x2,
            y2: ep.y2,
            labelX: ep.labelX,
            labelY: ep.labelY,
            minX: Math.min(ep.x1, ep.cp1x, ep.cp2x, ep.x2, ep.labelX - 42) - 10,
            minY: Math.min(ep.y1, ep.cp1y, ep.cp2y, ep.y2, ep.labelY - 14) - 10,
            maxX: Math.max(ep.x1, ep.cp1x, ep.cp2x, ep.x2, ep.labelX + 42) + 10,
            maxY: Math.max(ep.y1, ep.cp1y, ep.cp2y, ep.y2, ep.labelY + 14) + 10,
          });
        }
      }
    }
  }

  function buildNoteConnector(noteObj, anchorNode) {
    const ep = computeNoteConnectorEndpoints(
      noteObj.x,
      noteObj.y,
      noteObj.w,
      noteObj.h,
      anchorNode,
      typo.scale,
    );
    if (!ep) return null;

    return {
      id: `note_conn_${noteObj.id}`,
      noteId: noteObj.id,
      anchorNodeId: anchorNode.id,
      treeId: anchorNode.treeId || '',
      color: noteObj.color || 'slate',
      noteRef: noteObj,
      anchorRef: anchorNode,
      x1: ep.x1,
      y1: ep.y1,
      x2: ep.x2,
      y2: ep.y2,
      orient: ep.orient,
    };
  }

  const baseNoteW = Math.round(NOTE_BASE_WIDTH * typo.scale);
  const baseNoteH = Math.round(NOTE_BASE_MIN_HEIGHT * typo.scale);
  const notes = [];
  const notesById = new Map();
  for (const nt of layout?.notes || []) {
    if (!nt) continue;
    const lineCount = Math.max(2, String(nt.body || '').split('\n').length);
    const estH = Math.round((58 + Math.min(lineCount, 14) * 19) * typo.scale);
    const w = baseNoteW;
    const h = Math.max(baseNoteH, nt._worldH || 0, estH);
    const rawAnchorId = typeof nt.anchorNodeId === 'string' ? nt.anchorNodeId.trim() : '';

    if (rawAnchorId) {
      const res = resolveSequentAnchor(rawAnchorId);
      if (res.status === 'folded') {
        continue; // Tuck note away cleanly while its owning subtree is folded
      }
      if (res.status === 'resolved' && res.node) {
        const ox = Number.isFinite(Number(nt.offsetX)) ? Number(nt.offsetX) : 0;
        const oy = Number.isFinite(Number(nt.offsetY)) ? Number(nt.offsetY) : 0;
        let wx = Math.round(res.node.cx + ox);
        let wy = Math.round(res.node.cy + oy);
        if (res.isFallback) {
          for (let step = 0; step < 8; step++) {
            const collided = notes.some(
              (existing) => Math.abs(existing.x - wx) < 18 && Math.abs(existing.y - wy) < 18,
            );
            if (!collided) break;
            wx += Math.round(20 * typo.scale);
            wy += Math.round(24 * typo.scale);
          }
        }
        if (!Object.isFrozen(nt)) {
          nt.x = wx;
          nt.y = wy;
        }
        const placedNote = {
          ...nt,
          x: wx,
          y: wy,
          w,
          h,
          resolvedAnchorId: res.node.id,
          resolvedAnchorGoal: res.node.goal || '⊤',
          resolvedTreeId: res.node.treeId || '',
          isFallbackAnchor: res.isFallback,
          isOrphanAnchor: false,
          connRef: null,
        };
        notes.push(placedNote);
        notesById.set(placedNote.id, placedNote);
        const nc = buildNoteConnector(placedNote, res.node);
        if (nc) {
          placedNote.connRef = nc;
          noteConnectors.push(nc);
        }
        continue;
      }
      const orphanNote = {
        ...nt,
        x: Math.round(Number(nt.x) || 0),
        y: Math.round(Number(nt.y) || 0),
        w,
        h,
        resolvedAnchorId: '',
        resolvedAnchorGoal: '',
        resolvedTreeId: '',
        isFallbackAnchor: false,
        isOrphanAnchor: true,
        connRef: null,
      };
      notes.push(orphanNote);
      notesById.set(orphanNote.id, orphanNote);
      continue;
    }

    const standaloneNote = {
      ...nt,
      x: Math.round(Number(nt.x) || 0),
      y: Math.round(Number(nt.y) || 0),
      w,
      h,
      resolvedAnchorId: '',
      resolvedAnchorGoal: '',
      resolvedTreeId: '',
      isFallbackAnchor: false,
      isOrphanAnchor: false,
      connRef: null,
    };
    notes.push(standaloneNote);
    notesById.set(standaloneNote.id, standaloneNote);
  }

  // Build Spatial R-Tree over all interactive & renderable elements
  const spatialItems = [];
  let gMinX = Infinity, gMinY = Infinity, gMaxX = -Infinity, gMaxY = -Infinity;
  const expandGlobal = (minX, minY, maxX, maxY) => {
    if (minX < gMinX) gMinX = minX;
    if (minY < gMinY) gMinY = minY;
    if (maxX > gMaxX) gMaxX = maxX;
    if (maxY > gMaxY) gMaxY = maxY;
  };

  for (const nc of noteConnectors) {
    spatialItems.push({
      minX: Math.min(nc.x1, nc.x2) - 16,
      minY: Math.min(nc.y1, nc.y2) - 16,
      maxX: Math.max(nc.x1, nc.x2) + 16,
      maxY: Math.max(nc.y1, nc.y2) + 16,
      kind: 'noteConnector',
      priority: 1,
      ref: nc,
    });
  }

  for (const conn of connectors) {
    spatialItems.push({
      minX: Math.min(conn.x1, conn.x2) - 16,
      minY: Math.min(conn.y1, conn.y2) - 16,
      maxX: Math.max(conn.x1, conn.x2) + 16,
      maxY: Math.max(conn.y1, conn.y2) + 16,
      kind: 'connector',
      priority: 2,
      ref: conn,
    });
  }

  for (const bar of bars) {
    const barRuleRight = (bar.ruleX ?? (bar.x2 + ruleGapX)) + bar.ruleW;
    spatialItems.push({
      minX: bar.x1 - 4,
      minY: bar.y - 10,
      maxX: barRuleRight + 8,
      maxY: bar.y + 10,
      kind: 'bar',
      priority: 8,
      ref: bar,
    });
    expandGlobal(bar.x1 - 12, bar.y - 14, barRuleRight + 12, bar.y + 14);
  }

  for (const stub of stubs) {
    spatialItems.push({
      minX: stub.x - 2,
      minY: stub.y - 2,
      maxX: stub.x + stub.w + 2,
      maxY: stub.y + stub.h + 2,
      kind: 'stub',
      priority: 9,
      ref: stub,
    });
    expandGlobal(stub.x - 10, stub.y - 10, stub.x + stub.w + 10, stub.y + stub.h + 10);
  }

  for (const cap of captions) {
    spatialItems.push({
      minX: cap.x,
      minY: cap.y,
      maxX: cap.x + cap.w,
      maxY: cap.y + cap.h,
      kind: 'caption',
      priority: 9,
      ref: cap,
    });
    expandGlobal(cap.x - 20, cap.y - 16, cap.x + cap.w + 20, cap.y + cap.h + 16);
  }

  for (const n of visibleNodes) {
    spatialItems.push({
      minX: n.x - 4,
      minY: n.y - 3,
      maxX: n.x + n.w + 4,
      maxY: n.y + n.h + 3,
      kind: 'node',
      priority: 10,
      ref: n,
    });
    expandGlobal(n.x - 20, n.y - 20, n.x + n.w + 20, n.y + n.h + 20);
  }

  for (const nt of notes) {
    spatialItems.push({
      minX: nt.x,
      minY: nt.y,
      maxX: nt.x + nt.w,
      maxY: nt.y + nt.h,
      kind: 'note',
      priority: 12,
      ref: nt,
    });
    expandGlobal(nt.x, nt.y, nt.x + nt.w, nt.y + nt.h);
  }

  if (!Number.isFinite(gMinX)) {
    gMinX = -400; gMinY = -300; gMaxX = 400; gMaxY = 300;
  }

  const rtree = new SpatialRTree(16);
  rtree.load(spatialItems);

  return {
    layoutId: ++nextSceneLayoutId,
    nodesById,
    barsByNodeId,
    nodesBySourceLine,
    treesById,
    trees: sceneTrees,
    visibleNodes,
    bars,
    stubs,
    connectors,
    captions,
    lemmaArcs,
    metaArcs,
    notes,
    notesById,
    noteConnectors,
    bounds: { minX: gMinX, minY: gMinY, maxX: gMaxX, maxY: gMaxY },
    rtree,
  };
}

/**
 * Computes continuous cubic Bezier control points between two points `(x1, y1)` and `(x2, y2)`
 * using a branch-free horizontal/vertical tangent blend (`w = (ux * |ux|, uy * |uy|)`), avoiding
 * 45-degree orientation flips when dragging trees across the board.
 */
export function computeSmoothWireCurve(x1, y1, x2, y2) {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const span = Math.hypot(dx, dy);
  if (span < 1e-3) {
    return { x1, y1, cp1x: x1, cp1y: y1, cp2x: x2, cp2y: y2, x2, y2 };
  }
  const ux = dx / span;
  const uy = dy / span;
  const wx = ux * Math.abs(ux);
  const wy = uy * Math.abs(uy);
  const wn = Math.hypot(wx, wy) || 1;
  const lead = span * 0.45;
  const ox = (wx / wn) * lead;
  const oy = (wy / wn) * lead;
  return {
    x1,
    y1,
    cp1x: x1 + ox,
    cp1y: y1 + oy,
    cp2x: x2 - ox,
    cp2y: y2 - oy,
    x2,
    y2,
  };
}

/**
 * Connects two boxes `A` and `B` using strictly 4 fixed cardinal edge-center anchors per box
 * (Top-Center, Right-Center, Bottom-Center, Left-Center — 1 invariant anchor per edge so multiple
 * links never sprout from different positions along the same edge).
 *
 * Within each of the 4 cardinal quadrants, endpoints stay locked to their box's edge midpoint
 * and move linearly (`C^∞`) with the box; horizontal vs vertical quadrant selection switches at
 * the aspect-balanced diagonal `horizGap * |dxCenter| >= vertGap * |dyCenter|` where both
 * monotonic S-curves have equal steepness and neither doubles back over a box.
 */
function computeCardinalLinkCurve(
  aMinX,
  aMinY,
  aMaxX,
  aMaxY,
  aCx,
  aCy,
  bMinX,
  bMinY,
  bMaxX,
  bMaxY,
  bCx,
  bCy,
  { bowSameRowPx = 0, sameRowBandPx = 16 } = {},
) {
  const gapRight = bMinX - aMaxX;
  const gapLeft = aMinX - bMaxX;
  const gapBelow = bMinY - aMaxY;
  const gapAbove = aMinY - bMaxY;

  const horizGap = Math.max(0, gapRight, gapLeft);
  const vertGap = Math.max(0, gapBelow, gapAbove);
  if (horizGap < 3 && vertGap < 3) return null;

  const dxCenter = Math.max(1, Math.abs(bCx - aCx));
  const dyCenter = Math.max(1, Math.abs(bCy - aCy));

  if (horizGap > 0 && (vertGap === 0 || horizGap * dxCenter >= vertGap * dyCenter)) {
    const x1 = gapRight >= gapLeft ? aMaxX : aMinX;
    const y1 = aCy;
    const x2 = gapRight >= gapLeft ? bMinX : bMaxX;
    const y2 = bCy;
    const midX = (x1 + x2) * 0.5;

    let bowY = 0;
    if (bowSameRowPx > 0 && sameRowBandPx > 0) {
      const rowAlign = Math.max(0, 1 - Math.abs(y2 - y1) / sameRowBandPx);
      bowY = -bowSameRowPx * (rowAlign * rowAlign);
    }

    const cp1x = midX;
    const cp1y = y1 + bowY;
    const cp2x = midX;
    const cp2y = y2 + bowY;
    return {
      x1,
      y1,
      cp1x,
      cp1y,
      cp2x,
      cp2y,
      x2,
      y2,
      orient: 'horizontal',
      midX,
      midY: 0.125 * (y1 + y2) + 0.375 * (cp1y + cp2y),
    };
  }

  const x1 = aCx;
  const y1 = gapBelow >= gapAbove ? aMaxY : aMinY;
  const x2 = bCx;
  const y2 = gapBelow >= gapAbove ? bMinY : bMaxY;
  const midY = (y1 + y2) * 0.5;
  return {
    x1,
    y1,
    cp1x: x1,
    cp1y: midY,
    cp2x: x2,
    cp2y: midY,
    x2,
    y2,
    orient: 'vertical',
    midX: (x1 + x2) * 0.5,
    midY,
  };
}

/**
 * Computes 4-anchor outer-edge attachment endpoints and Bezier control points for a cross-theorem
 * lemma application link (`fromTree` / `fromCap` -> `toNode`), matching note connector cardinal anchors.
 */
export function computeLemmaLinkEndpoints(
  fromTree,
  fromCap,
  toNode,
  { typoScale = 1 } = {},
) {
  const src = fromCap || fromTree?.rootPlaced;
  if (!src || !toNode) return null;

  const srcLeftPad = fromCap
    ? 3
    : ((src.status === 'open' || src.hasError) ? Math.round(9 * typoScale) : 4);
  const srcRightPad = fromCap ? 3 : 4;
  const toLeftPad = (toNode.status === 'open' || toNode.hasError)
    ? Math.round(9 * typoScale)
    : 4;

  return computeCardinalLinkCurve(
    src.x - srcLeftPad,
    src.y - 3,
    src.x + src.w + srcRightPad,
    src.y + src.h + 3,
    src.cx,
    src.cy,
    toNode.x - toLeftPad,
    toNode.y - 3,
    toNode.x + toNode.w + 4,
    toNode.y + toNode.h + 3,
    toNode.cx,
    toNode.cy,
  );
}

/**
 * Computes 4-anchor outer-edge attachment endpoints and Bezier control points between two sequents
 * sharing a coupled metavariable (`?w`).
 */
export function computeMetaLinkEndpoints(
  a,
  b,
  { typoScale = 1 } = {},
) {
  if (!a || !b) return null;

  const leftPadA = (a.status === 'open' || a.hasError) ? Math.round(9 * typoScale) : 4;
  const leftPadB = (b.status === 'open' || b.hasError) ? Math.round(9 * typoScale) : 4;

  const curve = computeCardinalLinkCurve(
    a.x - leftPadA,
    a.y - 3,
    a.x + a.w + 4,
    a.y + a.h + 3,
    a.cx,
    a.cy,
    b.x - leftPadB,
    b.y - 3,
    b.x + b.w + 4,
    b.y + b.h + 3,
    b.cx,
    b.cy,
    {
      bowSameRowPx: 11 * typoScale,
      sameRowBandPx: 18 * typoScale,
    },
  );
  if (!curve) return null;

  return {
    ...curve,
    labelX: curve.midX,
    labelY: curve.midY - Math.round(9 * typoScale),
  };
}

/**
 * Computes attachment endpoints for a note's Bezier tether without heap allocation when `out` is supplied.
 */
export function computeNoteConnectorEndpoints(noteX, noteY, noteW, noteH, anchorNode, typoScale = 1, out = null) {
  const portOffsetY = Math.min(noteH * 0.5, Math.round(19.5 * typoScale));
  const headY = noteY + portOffsetY;
  const portCenterX = noteX + Math.round(20 * typoScale);
  let x1, y1, x2, y2, orient;

  if (noteX >= anchorNode.x + anchorNode.w + 6) {
    x1 = anchorNode.x + anchorNode.w + 4;
    y1 = anchorNode.cy;
    x2 = noteX - 1;
    y2 = headY;
    orient = 'horizontal';
  } else if (noteX + noteW <= anchorNode.x - 6) {
    const leftPad = (anchorNode.status === 'open' || anchorNode.hasError)
      ? Math.round(9 * typoScale)
      : 4;
    x1 = anchorNode.x - leftPad;
    y1 = anchorNode.cy;
    x2 = noteX + noteW + 2;
    y2 = headY;
    orient = 'horizontal';
  } else if (noteY + noteH < anchorNode.y - 4) {
    x1 = anchorNode.cx;
    y1 = anchorNode.y - 3;
    x2 = Math.max(portCenterX, Math.min(noteX + noteW - 18, anchorNode.cx));
    y2 = noteY + noteH + 2;
    orient = 'vertical';
  } else if (noteY > anchorNode.y + anchorNode.h + 4) {
    x1 = anchorNode.cx;
    y1 = anchorNode.y + anchorNode.h + 3;
    x2 = Math.max(portCenterX, Math.min(noteX + noteW - 18, anchorNode.cx));
    y2 = noteY - 2;
    orient = 'vertical';
  } else {
    return null;
  }

  if (out) {
    out.x1 = x1;
    out.y1 = y1;
    out.x2 = x2;
    out.y2 = y2;
    out.orient = orient;
    return out;
  }
  return { x1, y1, x2, y2, orient };
}

const NOTE_SPRING_OMEGA = 21.0;
const NOTE_SPRING_ZETA = 0.76;
const NOTE_SPRING_OMEGA_SQ = NOTE_SPRING_OMEGA * NOTE_SPRING_OMEGA;
const NOTE_SPRING_ALPHA = NOTE_SPRING_ZETA * NOTE_SPRING_OMEGA;
const NOTE_SPRING_OMEGA_D = NOTE_SPRING_OMEGA * Math.sqrt(1 - NOTE_SPRING_ZETA * NOTE_SPRING_ZETA);
const NOTE_SPRING_MAX_LAG = 240;
const NOTE_SPRING_POS_EPS_SQ = 0.22 * 0.22;
const NOTE_SPRING_VEL_EPS_SQ = 2.5 * 2.5;

/**
 * Advances active 2nd-order damped note springs analytically (`O(k)` over moving notes, zero allocations).
 * Frame-rate invariant across 60Hz/120Hz displays and self-terminating to 0 entries once settled.
 * Returns `true` iff any visual coordinate changed in this step.
 */
export function stepNoteSpringsMap(springs, notesById, dtSec, keepActivePredicate = null) {
  if (!springs || springs.size === 0) return false;
  if (!notesById || notesById.size === 0) {
    springs.clear();
    return true;
  }

  const dt = Math.min(0.05, Math.max(0.0005, dtSec));
  const expTerm = Math.exp(-NOTE_SPRING_ALPHA * dt);
  const cosTerm = Math.cos(NOTE_SPRING_OMEGA_D * dt);
  const sinTerm = Math.sin(NOTE_SPRING_OMEGA_D * dt);

  let changed = false;
  for (const [noteId, sp] of springs) {
    const target = notesById.get(noteId);
    if (!target || !target.resolvedAnchorId) {
      springs.delete(noteId);
      changed = true;
      continue;
    }

    let e0x = sp.x - target.x;
    let e0y = sp.y - target.y;
    const keepAlive = Boolean(keepActivePredicate && keepActivePredicate(target));

    if (e0x === 0 && e0y === 0 && sp.vx === 0 && sp.vy === 0) {
      if (!keepAlive) {
        springs.delete(noteId);
      }
      continue;
    }

    const lagSq = e0x * e0x + e0y * e0y;
    if (lagSq > NOTE_SPRING_MAX_LAG * NOTE_SPRING_MAX_LAG) {
      const scale = NOTE_SPRING_MAX_LAG / Math.sqrt(lagSq);
      e0x *= scale;
      e0y *= scale;
    }

    const v0x = sp.vx;
    const v0y = sp.vy;
    const c2x = (v0x + NOTE_SPRING_ALPHA * e0x) / NOTE_SPRING_OMEGA_D;
    const c2y = (v0y + NOTE_SPRING_ALPHA * e0y) / NOTE_SPRING_OMEGA_D;

    const nextEx = expTerm * (e0x * cosTerm + c2x * sinTerm);
    const nextEy = expTerm * (e0y * cosTerm + c2y * sinTerm);
    const nextVx = expTerm * (v0x * cosTerm - ((NOTE_SPRING_OMEGA_SQ * e0x + NOTE_SPRING_ALPHA * v0x) / NOTE_SPRING_OMEGA_D) * sinTerm);
    const nextVy = expTerm * (v0y * cosTerm - ((NOTE_SPRING_OMEGA_SQ * e0y + NOTE_SPRING_ALPHA * v0y) / NOTE_SPRING_OMEGA_D) * sinTerm);

    if (
      nextEx * nextEx + nextEy * nextEy <= NOTE_SPRING_POS_EPS_SQ &&
      nextVx * nextVx + nextVy * nextVy <= NOTE_SPRING_VEL_EPS_SQ
    ) {
      sp.x = target.x;
      sp.y = target.y;
      sp.vx = 0;
      sp.vy = 0;
      if (!keepAlive) {
        springs.delete(noteId);
      }
      changed = true;
    } else {
      sp.x = target.x + nextEx;
      sp.y = target.y + nextEy;
      sp.vx = nextVx;
      sp.vy = nextVy;
      changed = true;
    }
  }

  return changed;
}

export function isNoteFollowingActiveDrag(ntOrConn, uiState) {
  const anchorId = ntOrConn?.resolvedAnchorId || ntOrConn?.anchorNodeId || '';
  if (!anchorId || !uiState) return false;
  const treeId = ntOrConn?.resolvedTreeId || ntOrConn?.treeId || '';
  if (treeId && uiState.passiveMoveTreeIds?.has?.(treeId)) {
    return true;
  }
  const br = uiState.passiveMoveBranchId;
  if (br && (anchorId === br || anchorId.startsWith(`${br}_`))) {
    return true;
  }
  return false;
}

export function snapWheelZoomToTarget(camera, viewWidth, viewHeight, targetZoom = undefined) {
  const wz = camera?.wheelZoom;
  if (!camera || !wz) return;
  const z = targetZoom ?? wz.targetZoom;
  camera.zoom = z;
  camera.x = wz.anchorWx - (wz.anchorSx - viewWidth * 0.5) / z;
  camera.y = wz.anchorWy - (wz.anchorSy - viewHeight * 0.5) / z;
  wz.active = false;
}

export const WHEEL_ZOOM_TAU_DISCRETE = 0.042;
export const WHEEL_ZOOM_TAU_PINCH = 0.014;
export const CAMERA_FLY_TAU = 0.055;
export const WHEEL_ZOOM_LOG_EPS = 0.00045;
const CAMERA_FLY_SCREEN_EPS_PX = 0.35;

/**
 * Advances cursor-pinned logarithmic wheel-zoom interpolation (`O(1)`, zero allocations).
 * Supports input-adaptive time constants (`wz.tau`: `14ms` for trackpad pinch/streams to absorb
 * VSync beat jitter with 1:1 finger feel; `42ms` for discrete notched mouse wheels).
 * Keeps `(wz.anchorWx, wz.anchorWy)` invariant at screen `(wz.anchorSx, wz.anchorSy)`
 * on every intermediate frame, and self-terminates (`wz.active = false`) once converged.
 * Returns `true` iff camera state changed.
 */
export function stepCursorPinnedWheelZoom(camera, wz, viewWidth, viewHeight, dtSec) {
  if (!wz || !wz.active) return false;

  const curZ = camera.zoom;
  const targetZ = wz.targetZoom;
  const logDiff = Math.log(targetZ / curZ);
  const ox = wz.anchorSx - viewWidth * 0.5;
  const oy = wz.anchorSy - viewHeight * 0.5;

  if (Math.abs(logDiff) <= WHEEL_ZOOM_LOG_EPS) {
    snapWheelZoomToTarget(camera, viewWidth, viewHeight, targetZ);
    return true;
  }

  const tau = Math.max(0.004, wz.tau || WHEEL_ZOOM_TAU_DISCRETE);
  const dt = Math.min(0.05, Math.max(0.0005, dtSec));
  const decay = Math.exp(-dt / tau);
  const nextZ = targetZ * Math.exp(-logDiff * decay);

  camera.zoom = nextZ;
  camera.x = wz.anchorWx - ox / nextZ;
  camera.y = wz.anchorWy - oy / nextZ;
  return true;
}

/**
 * Advances `dtSec`-normalized camera flight (`Fit`, theorem focus, Code-view step tracking)
 * using log-zoom interpolation so optical zoom rate is scale-invariant across 60Hz/120Hz displays.
 */
export function stepCameraFlight(camera, dtSec) {
  if (!camera || !camera.animating) return false;

  const dx = camera.targetX - camera.x;
  const dy = camera.targetY - camera.y;
  const curZ = Math.max(0.08, camera.zoom || 1);
  const targetZ = Math.max(0.08, camera.targetZoom || curZ);
  const logDiff = Math.log(targetZ / curZ);
  const errScreenSq = (dx * dx + dy * dy) * targetZ * targetZ;

  if (errScreenSq <= CAMERA_FLY_SCREEN_EPS_PX * CAMERA_FLY_SCREEN_EPS_PX && Math.abs(logDiff) <= WHEEL_ZOOM_LOG_EPS) {
    camera.x = camera.targetX;
    camera.y = camera.targetY;
    camera.zoom = targetZ;
    camera.animating = false;
    return true;
  }

  const dt = Math.min(0.05, Math.max(0.0005, dtSec));
  const decay = Math.exp(-dt / CAMERA_FLY_TAU);

  camera.x = camera.targetX - dx * decay;
  camera.y = camera.targetY - dy * decay;
  camera.zoom = Math.abs(logDiff) <= WHEEL_ZOOM_LOG_EPS
    ? targetZ
    : targetZ * Math.exp(-logDiff * decay);
  return true;
}

export const PAN_DRAG_TAU = 0.014;
export const PAN_GLIDE_TAU = 0.040;
const PAN_SETTLE_SCREEN_PX = 0.35;
const PAN_RELEASE_STOP_MS = 48;
const PAN_VEL_WINDOW_MAX_MS = 68;
const PAN_VEL_WINDOW_MIN_MS = 10;
const PAN_MIN_FLICK_DIST_PX = 8;
const PAN_MIN_FLICK_SPEED_PX = 180;
const PAN_MAX_FLICK_SPEED_PX = 1400;

export function createPanVelocityBuffer(capacity = 8) {
  const buf = [];
  for (let i = 0; i < capacity; i++) {
    buf.push({ sx: 0, sy: 0, t: 0 });
  }
  return { buf, head: 0, count: 0 };
}

export function resetPanVelocityBuffer(vb) {
  if (!vb) return;
  vb.head = 0;
  vb.count = 0;
}

export function recordPanSample(vb, sx, sy, tMs) {
  if (!vb) return;
  const cap = vb.buf.length;
  const slot = vb.buf[vb.head];
  slot.sx = sx;
  slot.sy = sy;
  slot.t = tMs;
  vb.head = (vb.head + 1) % cap;
  if (vb.count < cap) vb.count++;
}

/**
 * Estimates intentional pan release velocity in screen px/s while rejecting
 * stationary releases (>48ms pause), slow drags (<180px/s), and 1ms USB jitter spikes.
 */
export function computePanReleaseScreenVelocity(vb, nowMs, out = null) {
  const write = (vx, vy) => {
    if (out) {
      out.vx = vx;
      out.vy = vy;
      return out;
    }
    return { vx, vy };
  };

  if (!vb || vb.count < 2) return write(0, 0);
  const cap = vb.buf.length;
  const latest = vb.buf[(vb.head - 1 + cap) % cap];
  if (nowMs - latest.t > PAN_RELEASE_STOP_MS) {
    return write(0, 0);
  }

  let anchor = null;
  for (let k = 2; k <= vb.count; k++) {
    const cand = vb.buf[(vb.head - k + cap) % cap];
    const dtMs = latest.t - cand.t;
    if (dtMs <= 0) continue;
    if (dtMs <= PAN_VEL_WINDOW_MAX_MS) {
      anchor = cand;
    } else {
      if (!anchor && dtMs <= 110) anchor = cand;
      break;
    }
  }

  if (!anchor) return write(0, 0);
  const dtMs = latest.t - anchor.t;
  if (dtMs < PAN_VEL_WINDOW_MIN_MS) return write(0, 0);

  const dsx = latest.sx - anchor.sx;
  const dsy = latest.sy - anchor.sy;
  if (Math.hypot(dsx, dsy) < PAN_MIN_FLICK_DIST_PX) return write(0, 0);

  const invDt = 1000 / dtMs;
  let vx = dsx * invDt;
  let vy = dsy * invDt;
  const speed = Math.hypot(vx, vy);
  if (speed < PAN_MIN_FLICK_SPEED_PX) return write(0, 0);

  if (speed > PAN_MAX_FLICK_SPEED_PX) {
    const scale = PAN_MAX_FLICK_SPEED_PX / speed;
    vx *= scale;
    vy *= scale;
  }
  return write(vx, vy);
}

/**
 * Advances exponential pan smoothing / post-release micro-cushion (`O(1)`, zero allocations).
 * Self-terminates (`ps.active = false`) once within `0.35` screen pixels of `(ps.targetX, ps.targetY)`.
 * Returns `true` iff camera coordinates changed.
 */
export function stepExponentialPan(camera, ps, dtSec) {
  if (!ps || !ps.active) return false;

  const dx = ps.targetX - camera.x;
  const dy = ps.targetY - camera.y;
  const z = Math.max(0.08, camera.zoom || 1);
  const errScreenSq = (dx * dx + dy * dy) * z * z;

  if (errScreenSq <= PAN_SETTLE_SCREEN_PX * PAN_SETTLE_SCREEN_PX) {
    camera.x = ps.targetX;
    camera.y = ps.targetY;
    ps.active = false;
    return true;
  }

  const tau = Math.max(0.004, ps.tau || PAN_DRAG_TAU);
  const dt = Math.min(0.05, Math.max(0.0005, dtSec));
  const decay = Math.exp(-dt / tau);

  camera.x = ps.targetX - dx * decay;
  camera.y = ps.targetY - dy * decay;
  return true;
}

/**
 * Resolves the post-release (`pointerup` without drag) action for a primary click on the whiteboard.
 * Proof actions and rule menus use secondary click (`contextmenu`); primary click on a foldable
 * inference bar's right-hand rule label folds or unfolds its premise subtree.
 */
export function resolveStageClickTarget(hit, worldX) {
  if (!hit) return null;

  if (hit.kind === 'bar' && hit.ref.canFold && worldX >= hit.ref.x2 + 2) {
    return { kind: 'fold-bar', nodeId: hit.ref.nodeId };
  }

  return null;
}

/**
 * Normalizes two arbitrary world-space corners into `{ minX, minY, maxX, maxY }`.
 */
export function normalizeMarqueeBox(x1, y1, x2, y2, out = null) {
  const minX = Math.min(x1, x2);
  const minY = Math.min(y1, y2);
  const maxX = Math.max(x1, x2);
  const maxY = Math.max(y1, y2);
  if (out) {
    out.minX = minX;
    out.minY = minY;
    out.maxX = maxX;
    out.maxY = maxY;
    return out;
  }
  return { minX, minY, maxX, maxY };
}

/**
 * Queries the spatial R-Tree for all derivation trees and standalone notes intersecting `marqueeBox`.
 * - A derivation tree is selected only when at least one of its actual visual components
 *   (`node`, `bar`, `caption`, or `stub`) intersects `marqueeBox` (avoiding false hits in empty corners).
 * - Only standalone / unanchored notes (`!resolvedAnchorId`) are added to `noteIds`; sequent-anchored
 *   notes follow their owning tree automatically and are never independently bulk-translated.
 */
export function queryMarqueeSelection(
  scene,
  marqueeBox,
  { baseTreeIds = null, baseNoteIds = null, scratch = [] } = {},
) {
  const treeIds = new Set(baseTreeIds || []);
  const noteIds = new Set(baseNoteIds || []);
  if (!scene?.rtree || !marqueeBox) {
    return { treeIds, noteIds };
  }

  scratch.length = 0;
  scene.rtree.search(marqueeBox, scratch);

  for (let i = 0; i < scratch.length; i++) {
    const item = scratch[i];
    if (
      item.kind === 'node' ||
      item.kind === 'bar' ||
      item.kind === 'caption' ||
      item.kind === 'stub'
    ) {
      const tid =
        item.ref.treeId ||
        scene.nodesById?.get(item.ref.nodeId || item.ref.targetNodeId)?.treeId ||
        '';
      if (tid && scene.treesById?.has(tid)) {
        treeIds.add(tid);
      }
    } else if (item.kind === 'note') {
      if (item.ref?.id && !item.ref.resolvedAnchorId) {
        noteIds.add(item.ref.id);
      }
    }
  }

  return { treeIds, noteIds };
}

/**
 * Maps an R-Tree hit target to its selectable board-level entity (`tree` or standalone `note`).
 * Sequent-anchored notes resolve to their owning `tree` so `Shift+Click` maintains the invariant
 * that board multi-selection holds only trees and standalone notes.
 */
export function resolveHitBoardEntity(scene, hit) {
  if (!scene || !hit) return null;
  if (hit.kind === 'note') {
    if (hit.ref?.resolvedAnchorId && hit.ref?.resolvedTreeId) {
      return { kind: 'tree', treeId: hit.ref.resolvedTreeId };
    }
    return hit.ref?.id ? { kind: 'note', noteId: hit.ref.id } : null;
  }
  if (
    hit.kind === 'node' ||
    hit.kind === 'bar' ||
    hit.kind === 'caption' ||
    hit.kind === 'stub'
  ) {
    const tid =
      hit.ref?.treeId ||
      scene.nodesById?.get(hit.ref?.nodeId || hit.ref?.targetNodeId)?.treeId ||
      '';
    return tid ? { kind: 'tree', treeId: tid } : null;
  }
  return null;
}

/**
 * Materializes current shelf-packed `(baseX, baseY)` into `layout.treeOffsets` for all unpinned trees
 * so unselected trees remain stationary when a subset of trees or branches is moved.
 */
export function materializeAutoTreeOffsets(forest, scene, layout) {
  if (!forest || !scene || !layout || !Array.isArray(forest.trees)) return;
  if (!layout.treeOffsets || typeof layout.treeOffsets !== 'object') {
    layout.treeOffsets = {};
  }
  for (let i = 0; i < forest.trees.length; i++) {
    const t = forest.trees[i];
    if (!getTreeOffset(layout, t)) {
      const placed = scene.treesById?.get(t.id);
      if (placed && (t.name || t.id)) {
        setTreeOffset(layout, t, {
          x: Math.round(placed.baseX),
          y: Math.round(placed.baseY),
        });
      }
    }
  }
}

/**
 * Materializes all auto-placed tree coordinates in `layout.treeOffsets` so unselected trees stay stationary,
 * and captures the initial `(origX, origY)` of every selected tree and standalone note for a group drag.
 */
export function captureMultiMoveOrigins(forest, scene, layout, selectedTreeIds, selectedNoteIds) {
  const treeMoves = [];
  const noteMoves = [];
  if (!forest || !scene || !layout) return { treeMoves, noteMoves };

  if (!layout.treeOffsets || typeof layout.treeOffsets !== 'object') {
    layout.treeOffsets = {};
  }

  if (selectedTreeIds && selectedTreeIds.size > 0 && Array.isArray(forest.trees)) {
    materializeAutoTreeOffsets(forest, scene, layout);
    for (let i = 0; i < forest.trees.length; i++) {
      const t = forest.trees[i];
      if (!selectedTreeIds.has(t.id)) continue;
      const curOff = getTreeOffset(layout, t) || { x: 0, y: 0 };
      setTreeOffset(layout, t, { x: curOff.x, y: curOff.y });
      treeMoves.push({
        treeRef: t,
        origX: curOff.x,
        origY: curOff.y,
      });
    }
  }

  if (selectedNoteIds && selectedNoteIds.size > 0 && Array.isArray(layout.notes)) {
    for (let i = 0; i < layout.notes.length; i++) {
      const nt = layout.notes[i];
      if (!nt || !selectedNoteIds.has(nt.id)) continue;
      const sceneNt = scene.notesById?.get(nt.id);
      // Never directly translate a currently resolved sequent-anchored note (avoids double-offsetting)
      if (sceneNt?.resolvedAnchorId) continue;
      const ox = Number.isFinite(sceneNt?.x) ? sceneNt.x : (Number(nt.x) || 0);
      const oy = Number.isFinite(sceneNt?.y) ? sceneNt.y : (Number(nt.y) || 0);
      noteMoves.push({
        noteRef: nt,
        origX: ox,
        origY: oy,
      });
    }
  }

  return { treeMoves, noteMoves };
}

/**
 * Applies a world-space translation `(dxWorld, dyWorld)` to captured group-drag origins.
 */
export function applyMultiMoveDelta(layout, origins, dxWorld, dyWorld) {
  if (!layout || !origins) return;
  const { treeMoves, noteMoves } = origins;
  if (Array.isArray(treeMoves)) {
    for (let i = 0; i < treeMoves.length; i++) {
      const tm = treeMoves[i];
      setTreeOffset(layout, tm.treeRef, {
        x: Math.round(tm.origX + dxWorld),
        y: Math.round(tm.origY + dyWorld),
      });
    }
  }
  if (Array.isArray(noteMoves)) {
    for (let i = 0; i < noteMoves.length; i++) {
      const nm = noteMoves[i];
      nm.noteRef.x = Math.round(nm.origX + dxWorld);
      nm.noteRef.y = Math.round(nm.origY + dyWorld);
    }
  }
}
