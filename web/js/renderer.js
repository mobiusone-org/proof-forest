// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Flat Modern `bussproofs.sty` Unified Canvas2D + Tree Mip-Tile Cache Renderer
// Renders rich typographic proof trees (italic variables, upright operators, colored contexts,
// metavariables, and 1px fraction bars) uniformly in Canvas2D across all zoom levels with
// R-Tree culling and per-tree ceiling-mip offscreen chunk caching for locked 60-120 FPS at scale.

import {
  buildSequentParts,
  layoutSequentRuns,
  escapeHTML,
  getTypographyMetrics,
  clamp,
  MATH_FAMILY_STR as MATH_FAMILY,
  RULE_FAMILY_STR as RULE_FAMILY,
} from './math.js';
import { computeNoteConnectorEndpoints, isNoteFollowingActiveDrag } from './layout.js';
import { NOTE_COLOR_OPTIONS, normalizeNoteColor } from './history.js';

const SILHOUETTE_LOD_THRESHOLD = 0.28;
export const PURE_VECTOR_LOD_MAX_Z = 0.24;
const MIN_LEGIBLE_RULE_PX = 5.8;
export const DIRECT_VECTOR_NODE_CAP = 160;
const SMALL_CHUNK_DEV_PX = 512;
const CHUNK_DEV_PX = 1024;
const MIP_STEPS_PER_OCTAVE = 4;
const ZOOM_TILE_BUDGET_MS = 1.6;
const SETTLE_TILE_BUDGET_MS = 4.5;
const ZOOM_MAX_RASTER_NODES_PER_FRAME = 90;
const SETTLE_MAX_RASTER_NODES_PER_FRAME = 480;
const ZOOM_MAX_NEW_CHUNKS_PER_FRAME = 1;
const SETTLE_MAX_NEW_CHUNKS_PER_FRAME = 6;
const MAX_MIP_TREE_ENTRIES = 320;
const MAX_CACHED_CHUNK_CANVASES = 320;
const MAX_POOLED_SMALL_CANVASES = 64;
const MAX_POOLED_LARGE_CANVASES = 48;

const NEUTRAL_UI_STATE = Object.freeze({
  selectedNodeId: null,
  hoveredNodeId: null,
  hoveredBarNodeId: null,
  hoveredStubTargetId: null,
  hoveredCapPortTreeId: null,
  selectedTreeIds: null,
  activeConnectDrag: null,
});

export function quantizeZoomCeiling(z) {
  const safeZ = clamp(z, 0.08, 4.0);
  const bucket = Math.ceil(Math.log2(safeZ) * MIP_STEPS_PER_OCTAVE);
  return {
    bucket,
    zMip: clamp(Math.pow(2, bucket / MIP_STEPS_PER_OCTAVE), 0.08, 4.0),
  };
}

const PALETTES = {
  dark: {
    bg: '#090b0e',
    dot: 'rgba(255, 255, 255, 0.055)',
    ink: '#f3f5f8',
    inkCtx: '#8b949e',
    bar: '#d0d7de',
    barSelected: '#18e299',
    barOpen: '#eab308',
    rule: '#8b949e',
    ruleFolded: '#18e299',
    selectFill: 'rgba(24, 226, 153, 0.10)',
    treeSelectFill: 'rgba(24, 226, 153, 0.032)',
    treeSelectStroke: 'rgba(24, 226, 153, 0.48)',
    marqueeFill: 'rgba(24, 226, 153, 0.075)',
    marqueeStroke: 'rgba(24, 226, 153, 0.72)',
    hoverFill: 'rgba(255, 255, 255, 0.045)',
    captionBg: '#12161c',
    captionBorder: '#222831',
    captionText: '#9ca3af',
    mint: '#18e299',
    axiomatic: '#c084fc',
    amber: '#eab308',
    sky: '#38bdf8',
    error: '#f87171',
    errorFill: 'rgba(248, 113, 113, 0.14)',
    pinLine: 'rgba(139, 148, 158, 0.45)',
    lemmaLine: 'rgba(24, 226, 153, 0.35)',
    metaLine: 'rgba(56, 189, 248, 0.48)',
    miniBg: '#0d1015',
    miniNode: '#6e7781',
    miniRoot: '#18e299',
  },
  light: {
    bg: '#f8f9fb',
    dot: 'rgba(15, 23, 42, 0.075)',
    ink: '#111827',
    inkCtx: '#4b5563',
    bar: '#1f2937',
    barSelected: '#047857',
    barOpen: '#b45309',
    rule: '#475569',
    ruleFolded: '#047857',
    selectFill: 'rgba(4, 120, 87, 0.10)',
    treeSelectFill: 'rgba(4, 120, 87, 0.032)',
    treeSelectStroke: 'rgba(4, 120, 87, 0.45)',
    marqueeFill: 'rgba(4, 120, 87, 0.065)',
    marqueeStroke: 'rgba(4, 120, 87, 0.68)',
    hoverFill: 'rgba(15, 23, 42, 0.045)',
    captionBg: '#ffffff',
    captionBorder: '#e2e8f0',
    captionText: '#475569',
    mint: '#047857',
    axiomatic: '#7e22ce',
    amber: '#b45309',
    sky: '#0369a1',
    error: '#b91c1c',
    errorFill: 'rgba(185, 28, 28, 0.10)',
    pinLine: 'rgba(100, 116, 139, 0.45)',
    lemmaLine: 'rgba(5, 150, 105, 0.35)',
    metaLine: 'rgba(2, 132, 199, 0.45)',
    miniBg: '#f1f5f9',
    miniNode: '#94a3b8',
    miniRoot: '#059669',
  },
};

export class ForestRenderer {
  constructor(canvas, domOverlay, minimapCanvas) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d', { alpha: false });
    this.domOverlay = domOverlay;
    this.minimapCanvas = minimapCanvas;
    this.miniCtx = minimapCanvas.getContext('2d');

    this.dpr = Math.min(window.devicePixelRatio || 1, 3);
    this.width = 1;
    this.height = 1;
    this.stageVisible = false;
    this.minimapVisible = false;

    this.mountedNotes = new Map(); // noteId -> HTMLElement

    this.visibleScratch = [];
    this._noteConnsInViewScratch = [];
    this._connsInViewScratch = [];
    this._barsInViewScratch = [];
    this._stubsInViewScratch = [];
    this._capsInViewScratch = [];
    this._nodesInViewScratch = [];
    this._notesInViewScratch = [];
    this._visibleTreesScratch = [];
    this._domNotesScratch = [];
    this._noteIdSetScratch = new Set();
    this._highlightVisitedSet = new Set();
    this._metaArcsInViewScratch = [];
    this._metaUnderlineScratch = [];
    this._openBarsScratch = [];
    this._errBarsScratch = [];
    this._foldedBarsScratch = [];
    this._silMiniScratch = [];
    this._silMintScratch = [];
    this._silAmberScratch = [];
    this._silErrorScratch = [];
    this._openDotsScratch = [];
    this._errDotsScratch = [];
    this._chunkNodesScratch = [];
    this._chunkBarsScratch = [];
    this._chunkStubsScratch = [];
    this._chunkConnsScratch = [];
    this._chunkCapsScratch = [];

    this._dotPatternCache = new Map();
    this._dotMatrix = typeof DOMMatrix === 'function' ? new DOMMatrix() : null;
    this._minimapBaseCanvas = null;
    this._minimapBaseCtx = null;
    this._minimapBaseKey = '';
    this._minimapBaseTransform = null;

    // Per-tree ceiling-mip offscreen chunk cache & fixed-size `<canvas>` pools (zero IOSurface resize churn)
    this._mipTreeCache = new Map();         // cacheKey -> MipTreeEntry (LRU order)
    this._residentMipsByTreeId = new Map(); // treeId -> Set<MipTreeEntry>
    this._activeChunkCanvasCount = 0;
    this._smallCanvasPool = [];
    this._largeCanvasPool = [];
    this.hasPendingMipUpgrade = false;
    this._settlingFromZoom = false;
    this._exactBlittedTreeIds = new Set();
    this._protectedMipEntriesScratch = new Set();
    this._tiledRenderPlanScratch = [];
    this._treeViewBoxScratch = { minX: 0, minY: 0, maxX: 0, maxY: 0 };
    this._lastThemeKey = 'dark';
    this._lastTiledLayoutId = null;

    this._connScratch = { x1: 0, y1: 0, x2: 0, y2: 0, orient: 'horizontal' };
    this._chunkBoxScratch = { minX: 0, minY: 0, maxX: 0, maxY: 0 };
    this._screenPosScratch = { x: 0, y: 0 };
    this.resizeEpoch = 0;

    this.stats = {
      lodTier: 'LOD-2 CANVAS',
      culledVisible: 0,
      mountedDom: 0,
    };

    this._warmTypographyFonts();
  }

  _warmTypographyFonts() {
    if (!this.ctx) return;
    try {
      this.ctx.save();
      if ('textRendering' in this.ctx) {
        this.ctx.textRendering = 'geometricPrecision';
      }
      this.ctx.font = `16px ${MATH_FAMILY}`;
      this.ctx.measureText('⊢P');
      this.ctx.font = `italic 16px ${MATH_FAMILY}`;
      this.ctx.measureText('xy');
      this.ctx.font = `500 11.2px ${RULE_FAMILY}`;
      this.ctx.measureText('And.intro');
      this.ctx.restore();
    } catch {}
  }

  resize() {
    const rect = this.canvas.parentElement?.getBoundingClientRect();
    if (!rect || rect.width <= 0 || rect.height <= 0) {
      this.stageVisible = false;
      return false;
    }

    const dpr = Math.min(window.devicePixelRatio || 1, 3);
    const nextW = Math.max(1, Math.floor(rect.width));
    const nextH = Math.max(1, Math.floor(rect.height));
    const targetBufW = Math.max(1, Math.floor(nextW * dpr));
    const targetBufH = Math.max(1, Math.floor(nextH * dpr));

    let changed = false;
    if (!this.stageVisible) {
      this.stageVisible = true;
      changed = true;
    }
    if (this.dpr !== dpr || this.width !== nextW || this.height !== nextH) {
      this.dpr = dpr;
      this.width = nextW;
      this.height = nextH;
      changed = true;
    }
    if (this.canvas.width !== targetBufW || this.canvas.height !== targetBufH) {
      this.canvas.width = targetBufW;
      this.canvas.height = targetBufH;
      changed = true;
    }

    const detailsEl = this.minimapCanvas.closest?.('details');
    const isDetailsOpen = !detailsEl || detailsEl.open;
    const mRect = isDetailsOpen ? this.minimapCanvas.getBoundingClientRect() : null;
    const miniVis = Boolean(mRect && mRect.width > 0 && mRect.height > 0);
    if (this.minimapVisible !== miniVis) {
      this.minimapVisible = miniVis;
      changed = true;
    }
    if (miniVis) {
      const mBufW = Math.floor(mRect.width * dpr);
      const mBufH = Math.floor(mRect.height * dpr);
      if (this.minimapCanvas.width !== mBufW || this.minimapCanvas.height !== mBufH) {
        this.minimapCanvas.width = mBufW;
        this.minimapCanvas.height = mBufH;
        changed = true;
      }
    }

    if (changed) {
      this.resizeEpoch++;
    }
    return changed;
  }

  screenToWorld(sx, sy, camera) {
    return {
      x: (sx - this.width * 0.5) / camera.zoom + camera.x,
      y: (sy - this.height * 0.5) / camera.zoom + camera.y,
    };
  }

  worldToScreen(wx, wy, camera) {
    return {
      x: (wx - camera.x) * camera.zoom + this.width * 0.5,
      y: (wy - camera.y) * camera.zoom + this.height * 0.5,
    };
  }

  _worldToScreenScratch(wx, wy, camera) {
    const out = this._screenPosScratch;
    out.x = (wx - camera.x) * camera.zoom + this.width * 0.5;
    out.y = (wy - camera.y) * camera.zoom + this.height * 0.5;
    return out;
  }

  getViewportWorldBox(camera, marginPx = 90) {
    const halfW = (this.width * 0.5 + marginPx) / camera.zoom;
    const halfH = (this.height * 0.5 + marginPx) / camera.zoom;
    return {
      minX: camera.x - halfW,
      minY: camera.y - halfH,
      maxX: camera.x + halfW,
      maxY: camera.y + halfH,
    };
  }

  hasExactMipCoverage(scene, camera, uiState) {
    if (!scene || !Array.isArray(scene.trees) || scene.trees.length === 0 || !camera) return false;
    if (camera.zoom < PURE_VECTOR_LOD_MAX_Z) return true;
    const viewBox = this.getViewportWorldBox(camera, 100);
    const themeKey = uiState?.theme || 'dark';
    const dpr = this.dpr;
    const zKey = `exact:${camera.zoom.toFixed(4)}`;
    const trees = scene.trees;
    for (let i = 0; i < trees.length; i++) {
      const tree = trees[i];
      if (
        tree.rasterMaxX < viewBox.minX ||
        tree.rasterMinX > viewBox.maxX ||
        tree.rasterMaxY < viewBox.minY ||
        tree.rasterMinY > viewBox.maxY
      ) {
        continue;
      }
      const entry = this._mipTreeCache.get(`${tree.id}|${tree.geomId}|${themeKey}|${dpr}|${zKey}`);
      if (!entry || !this._entryCoversView(entry, tree, viewBox)) {
        return false;
      }
    }
    return true;
  }

  render(scene, camera, uiState) {
    const ctx = this.ctx;
    const dpr = this.dpr;
    const z = camera.zoom;
    const pal = PALETTES[uiState.theme || 'dark'] || PALETTES.dark;
    this._exactBlittedTreeIds.clear();
    this._lastThemeKey = uiState.theme || 'dark';

    ctx.save();
    ctx.scale(dpr, dpr);

    // 1. Matte Minimal Background + Subtle Dot Grid
    this._drawBackground(ctx, camera, pal);

    if (!scene) {
      for (const el of this.mountedNotes.values()) {
        if (typeof document !== 'undefined' && el.contains(document.activeElement)) {
          document.activeElement.blur?.();
        }
        el.remove();
      }
      this.mountedNotes.clear();
      this._clearMipTreeCache();
      this._lastTiledLayoutId = null;
      this.hasPendingMipUpgrade = false;
      this._settlingFromZoom = false;
      this._minimapBaseKey = '';
      this.minimapTransform = null;
      if (uiState.minimapOpen !== false && this.minimapVisible) {
        const mw = this.minimapCanvas.width;
        const mh = this.minimapCanvas.height;
        if (mw > 0 && mh > 0) {
          this.miniCtx.clearRect(0, 0, mw, mh);
          this.miniCtx.fillStyle = pal.miniBg;
          this.miniCtx.fillRect(0, 0, mw, mh);
        }
      }
      this.stats.lodTier = 'IDLE';
      this.stats.culledVisible = 0;
      this.stats.mountedDom = 0;
      ctx.restore();
      return;
    }

    // 2. Fast Two-Tier Spatial Culling:
    // Count visible nodes directly from `scene.trees` (O(1) for fully contained trees!) so wide 1,500-node
    // tiled frames completely bypass the 3,300-item R-Tree search & string-switch loop.
    const viewBox = this.getViewportWorldBox(camera, 100);
    const noteConnsInView = this._noteConnsInViewScratch;
    const connsInView = this._connsInViewScratch;
    const barsInView = this._barsInViewScratch;
    const stubsInView = this._stubsInViewScratch;
    const capsInView = this._capsInViewScratch;
    const nodesInView = this._nodesInViewScratch;
    const notesInView = this._notesInViewScratch;
    noteConnsInView.length = 0;
    connsInView.length = 0;
    barsInView.length = 0;
    stubsInView.length = 0;
    capsInView.length = 0;
    nodesInView.length = 0;
    notesInView.length = 0;

    const hasSceneTrees = typeof document !== 'undefined' && Array.isArray(scene.trees) && scene.trees.length > 0;
    const totalSceneNodes = Array.isArray(scene.visibleNodes) ? scene.visibleNodes.length : 0;
    const isZooming = Boolean(uiState.zoomInteracting);
    const isLargeScene = hasSceneTrees && totalSceneNodes > DIRECT_VECTOR_NODE_CAP;
    // Keep each scene on a consistent text rasterizer while bypassing offscreen tile churn below `0.24x`
    // (where zero text is drawn and 4 batched architectural fills render 1,650 nodes directly in ~0.25ms):
    // - Small/medium scenes (<= 160 nodes) always draw 2-pass vectors directly onto the opaque main canvas.
    // - Large scenes (> 160 nodes) use offscreen chunk canvases across `z >= 0.24` (both during zoom and at rest).
    const useTileCache = isLargeScene && z >= PURE_VECTOR_LOD_MAX_Z;
    const visibleTrees = this._visibleTreesScratch;
    visibleTrees.length = 0;
    let visibleNodeCount = 0;

    if (isLargeScene) {
      const trees = scene.trees;
      if (useTileCache) {
        const needNodesForSubexpr = Boolean(uiState.hoveredSymbol && z >= SILHOUETTE_LOD_THRESHOLD);
        const needActiveCaps = Boolean(
          z >= 0.20 &&
          (uiState.selectedTreeIds?.size > 0 || uiState.hoveredCapPortTreeId || uiState.activeConnectDrag?.fromTreeId),
        );
        const needStubsOrConns = Boolean(uiState.selectedNodeId || uiState.hoveredNodeId || uiState.hoveredStubTargetId);
        const sym = needNodesForSubexpr ? uiState.hoveredSymbol : '';

        for (let tIdx = 0; tIdx < trees.length; tIdx++) {
          const tree = trees[tIdx];
          if (
            tree.rasterMaxX < viewBox.minX ||
            tree.rasterMinX > viewBox.maxX ||
            tree.rasterMaxY < viewBox.minY ||
            tree.rasterMinY > viewBox.maxY
          ) {
            continue;
          }
          visibleTrees.push(tree);
          const tNodes = tree.treeNodes || [];
          if (
            tree.minX >= viewBox.minX &&
            tree.maxX <= viewBox.maxX &&
            tree.minY >= viewBox.minY &&
            tree.maxY <= viewBox.maxY
          ) {
            visibleNodeCount += tNodes.length;
          } else {
            for (let i = 0; i < tNodes.length; i++) {
              const n = tNodes[i];
              if (n.x + n.w + 4 >= viewBox.minX && n.x - 4 <= viewBox.maxX && n.y + n.h + 3 >= viewBox.minY && n.y - 3 <= viewBox.maxY) {
                visibleNodeCount++;
              }
            }
          }

          if (needActiveCaps && tree.treeCaption) {
            const cap = tree.treeCaption;
            if (cap.x + cap.w >= viewBox.minX && cap.x <= viewBox.maxX && cap.y + cap.h >= viewBox.minY && cap.y <= viewBox.maxY) {
              capsInView.push(cap);
            }
          }
          if (needStubsOrConns) {
            const tStubs = tree.treeStubs || [];
            for (let i = 0; i < tStubs.length; i++) {
              const st = tStubs[i];
              if (st.x + st.w >= viewBox.minX && st.x <= viewBox.maxX && st.y + st.h >= viewBox.minY && st.y <= viewBox.maxY) {
                stubsInView.push(st);
              }
            }
            const tConns = tree.treeConnectors || [];
            for (let i = 0; i < tConns.length; i++) {
              connsInView.push(tConns[i]);
            }
          }
          if (needNodesForSubexpr) {
            for (let i = 0; i < tNodes.length; i++) {
              const n = tNodes[i];
              if (
                n.sequentText &&
                n.sequentText.includes(sym) &&
                n.x + n.w >= viewBox.minX &&
                n.x <= viewBox.maxX &&
                n.y + n.h >= viewBox.minY &&
                n.y <= viewBox.maxY
              ) {
                nodesInView.push(n);
              }
            }
          }
        }
      } else {
        // Pure architectural LOD-0 (`z < 0.24`): gather directly from `scene.trees` without 3,300-item R-Tree search
        const includeCaps = z >= 0.20;
        for (let tIdx = 0; tIdx < trees.length; tIdx++) {
          const tree = trees[tIdx];
          if (
            tree.rasterMaxX < viewBox.minX ||
            tree.rasterMinX > viewBox.maxX ||
            tree.rasterMaxY < viewBox.minY ||
            tree.rasterMinY > viewBox.maxY
          ) {
            continue;
          }
          this._appendTreeElementsInBox(
            tree,
            viewBox.minX,
            viewBox.minY,
            viewBox.maxX,
            viewBox.maxY,
            includeCaps,
            nodesInView,
            barsInView,
            stubsInView,
            connsInView,
            capsInView,
          );
        }
        visibleNodeCount = nodesInView.length;
      }

      if (scene.notes?.length > 0) {
        for (let i = 0; i < scene.notes.length; i++) {
          const nt = scene.notes[i];
          if (nt.x + nt.w >= viewBox.minX && nt.x <= viewBox.maxX && nt.y + nt.h >= viewBox.minY && nt.y <= viewBox.maxY) {
            notesInView.push(nt);
          }
        }
      }
      if (z >= 0.20 && scene.noteConnectors?.length > 0) {
        for (let i = 0; i < scene.noteConnectors.length; i++) {
          const nc = scene.noteConnectors[i];
          const minX = Math.min(nc.x1, nc.x2) - 16;
          const maxX = Math.max(nc.x1, nc.x2) + 16;
          const minY = Math.min(nc.y1, nc.y2) - 16;
          const maxY = Math.max(nc.y1, nc.y2) + 16;
          if (maxX >= viewBox.minX && minX <= viewBox.maxX && maxY >= viewBox.minY && minY <= viewBox.maxY) {
            noteConnsInView.push(nc);
          }
        }
      }
    } else {
      this.visibleScratch.length = 0;
      scene.rtree.search(viewBox, this.visibleScratch);
      for (let i = 0; i < this.visibleScratch.length; i++) {
        const item = this.visibleScratch[i];
        switch (item.kind) {
          case 'noteConnector': noteConnsInView.push(item.ref); break;
          case 'connector': connsInView.push(item.ref); break;
          case 'bar': barsInView.push(item.ref); break;
          case 'stub': stubsInView.push(item.ref); break;
          case 'caption': capsInView.push(item.ref); break;
          case 'node': nodesInView.push(item.ref); break;
          case 'note': notesInView.push(item.ref); break;
        }
      }
      visibleNodeCount = nodesInView.length;
    }

    if (uiState.noteSprings?.size > 0 && scene.notesById) {
      for (const [springNoteId, sp] of uiState.noteSprings) {
        const nt = scene.notesById.get(springNoteId);
        if (!nt) continue;
        if (
          sp.x + nt.w >= viewBox.minX &&
          sp.x <= viewBox.maxX &&
          sp.y + nt.h >= viewBox.minY &&
          sp.y <= viewBox.maxY &&
          !notesInView.includes(nt)
        ) {
          notesInView.push(nt);
        }
        const nc = nt.connRef;
        if (nc && nc.anchorRef && !noteConnsInView.includes(nc)) {
          const anc = nc.anchorRef;
          const minX = Math.min(sp.x, anc.x) - 16;
          const maxX = Math.max(sp.x + nt.w, anc.x + anc.w) + 16;
          const minY = Math.min(sp.y, anc.y) - 16;
          const maxY = Math.max(sp.y + nt.h, anc.y + anc.h) + 16;
          if (maxX >= viewBox.minX && minX <= viewBox.maxX && maxY >= viewBox.minY && minY <= viewBox.maxY) {
            noteConnsInView.push(nc);
          }
        }
      }
    }

    let lodLabel = 'LOD-2 CANVAS';
    if (z < SILHOUETTE_LOD_THRESHOLD) {
      lodLabel = 'LOD-0 ARCHITECTURAL';
    } else if (useTileCache) {
      lodLabel = isZooming ? 'LOD-1 TILED MIP' : 'LOD-2 TILED CANVAS';
    }

    // 3. Dynamic Underlay in World Space (multi-selection enclosures & O(1) node selection/hover halos underneath ink)
    ctx.save();
    ctx.translate(this.width * 0.5, this.height * 0.5);
    ctx.scale(z, z);
    ctx.translate(-camera.x, -camera.y);

    if (uiState.selectedTreeIds?.size > 0 && scene.treesById) {
      for (const tid of uiState.selectedTreeIds) {
        const tree = scene.treesById.get(tid);
        if (!tree) continue;
        if (
          tree.maxX + 18 >= viewBox.minX &&
          tree.minX - 18 <= viewBox.maxX &&
          tree.maxY + 14 >= viewBox.minY &&
          tree.minY - 14 <= viewBox.maxY
        ) {
          this._drawSelectedTreeFrame(ctx, tree, z, pal);
        }
      }
    }

    if (z >= SILHOUETTE_LOD_THRESHOLD) {
      this._drawNodeUnderlayHighlights(ctx, scene, viewBox, z, uiState, pal);
      if (uiState.hoveredSymbol && nodesInView.length > 0) {
        this._drawHoveredSubexprUnderlayPills(ctx, nodesInView, z, uiState.hoveredSymbol, uiState.compactGamma !== false, pal);
      }
    }

    if (!useTileCache) {
      if (!isLargeScene && this._mipTreeCache.size > 0) {
        this._clearMipTreeCache();
        this._lastTiledLayoutId = null;
      }
      this.hasPendingMipUpgrade = false;
      this._settlingFromZoom = false;
      this._drawStaticWorldInk(ctx, connsInView, stubsInView, barsInView, capsInView, nodesInView, z, pal);
    }
    ctx.restore();

    // 4. Static Proof Typography / Per-Tree Ceiling-Mip Chunk Blit
    if (useTileCache) {
      this._renderTiledForestInk(ctx, scene, visibleTrees, viewBox, camera, uiState, pal, isZooming);
    } else if (z >= PURE_VECTOR_LOD_MAX_Z) {
      const toMainCss = (wx, wy) => this._worldToScreenScratch(wx, wy, camera);
      this._drawStaticTypography(
        ctx,
        barsInView,
        stubsInView,
        capsInView,
        z >= SILHOUETTE_LOD_THRESHOLD ? nodesInView : null,
        z,
        toMainCss,
        pal,
        uiState.hoveredSymbol || '',
      );
    }

    // 5. Dynamic Overlays (selected/hovered bar/caption/stub overrides, dependency arcs, note tethers, drag wires)
    ctx.save();
    ctx.translate(this.width * 0.5, this.height * 0.5);
    ctx.scale(z, z);
    ctx.translate(-camera.x, -camera.y);

    if (uiState.showLinks) {
      for (let i = 0; i < scene.lemmaArcs.length; i++) {
        const arc = scene.lemmaArcs[i];
        if (arc.minX !== undefined && (arc.maxX < viewBox.minX || arc.minX > viewBox.maxX || arc.maxY < viewBox.minY || arc.minY > viewBox.maxY)) {
          continue;
        }
        this._drawLemmaArc(ctx, arc, z, uiState, pal);
      }
    }
    const metaArcsInView = this._metaArcsInViewScratch;
    metaArcsInView.length = 0;
    if (uiState.showLinks || (uiState.hoveredSymbol && uiState.hoveredSymbol.startsWith('?'))) {
      for (let i = 0; i < scene.metaArcs.length; i++) {
        const ml = scene.metaArcs[i];
        if (ml.minX !== undefined && (ml.maxX < viewBox.minX || ml.minX > viewBox.maxX || ml.maxY < viewBox.minY || ml.minY > viewBox.maxY)) {
          continue;
        }
        metaArcsInView.push(ml);
        this._drawMetaArc(ctx, ml, z, uiState, pal);
      }
    }

    for (let i = 0; i < noteConnsInView.length; i++) {
      this._drawNoteConnector(ctx, noteConnsInView[i], z, uiState, pal);
    }

    this._drawDynamicWorldOverrides(ctx, scene, viewBox, connsInView, stubsInView, capsInView, z, uiState, pal);

    if (z < 0.25) {
      for (let i = 0; i < notesInView.length; i++) {
        this._drawNoteFallback(ctx, notesInView[i], z, uiState, pal);
      }
    }

    if (uiState.activeConnectDrag) {
      this._drawConnectWire(ctx, uiState.activeConnectDrag, z, pal);
    }
    if (uiState.activeNoteAnchorDrag) {
      this._drawConnectWire(
        ctx,
        uiState.activeNoteAnchorDrag,
        z,
        pal,
        this._noteAccentColor(uiState.activeNoteAnchorDrag.color, pal),
      );
    }
    ctx.restore();

    // 6. Dynamic Screen-Space Overlays (hovered rule/caption/stub text, metavariable arc labels, tiled subexpr glyphs, marquee)
    this._drawDynamicScreenTypography(ctx, scene, viewBox, stubsInView, capsInView, nodesInView, metaArcsInView, camera, uiState, pal, useTileCache);

    if (uiState.activeMarquee) {
      this._drawMarqueeBox(ctx, uiState.activeMarquee, camera, pal);
    }

    ctx.restore();

    // 7. Sync Virtualized Sticky Notes DOM (only `.v-board-note` cards use DOM; sequents are 100% Canvas!)
    const domNotes = this._domNotesScratch;
    domNotes.length = 0;
    if (z >= 0.25 && notesInView.length > 0) {
      for (let i = 0; i < notesInView.length; i++) domNotes.push(notesInView[i]);
    }
    if (uiState.focusedNoteId && scene.notesById?.has(uiState.focusedNoteId)) {
      const focusedNt = scene.notesById.get(uiState.focusedNoteId);
      if (focusedNt && !domNotes.includes(focusedNt)) {
        domNotes.push(focusedNt);
      }
    }
    if (domNotes.length > 0 || this.mountedNotes.size > 0) {
      this._syncVirtualizedNotes(domNotes, camera, uiState, totalSceneNodes > 0);
    }

    // 8. Render Flat Minimal Minimap (offscreen base-layer cached)
    if (uiState.minimapOpen !== false && this.minimapVisible) {
      this._renderMinimap(scene, viewBox, uiState, pal);
    }

    this.stats.lodTier = lodLabel;
    this.stats.culledVisible = visibleNodeCount;
    this.stats.mountedDom = this.mountedNotes.size;
  }

  _getDotPattern(ctx, pal, tilePx) {
    const key = `${pal.bg}|${pal.dot}|${this.dpr}|${tilePx}`;
    const cached = this._dotPatternCache.get(key);
    if (cached !== undefined) return cached;
    if (typeof document === 'undefined') return null;

    const tile = document.createElement('canvas');
    tile.width = tilePx;
    tile.height = tilePx;
    const tctx = tile.getContext('2d', { alpha: false });
    if (!tctx) return null;

    const dotPx = 1.25 * this.dpr;
    tctx.fillStyle = pal.bg;
    tctx.fillRect(0, 0, tilePx, tilePx);
    tctx.fillStyle = pal.dot;
    tctx.fillRect(0, 0, dotPx, dotPx);

    const pat = ctx.createPattern(tile, 'repeat');
    if (this._dotPatternCache.size >= 256) {
      this._dotPatternCache.clear();
    }
    this._dotPatternCache.set(key, pat);
    return pat;
  }

  _drawBackground(ctx, camera, pal) {
    const z = camera.zoom;
    let step = 28;
    while (step * z < 18) step *= 2;
    while (step * z > 52) step *= 0.5;

    const spacing = step * z;
    const ox = ((this.width * 0.5 - camera.x * z) % spacing + spacing) % spacing;
    const oy = ((this.height * 0.5 - camera.y * z) % spacing + spacing) % spacing;

    const targetDev = spacing * this.dpr;
    const tilePx = targetDev <= 40 ? 32 : (targetDev <= 56 ? 48 : (targetDev <= 80 ? 64 : 96));
    const pat = this._dotMatrix ? this._getDotPattern(ctx, pal, tilePx) : null;
    if (pat && typeof pat.setTransform === 'function') {
      const s = spacing / tilePx;
      const m = this._dotMatrix;
      m.a = s;
      m.b = 0;
      m.c = 0;
      m.d = s;
      m.e = ox;
      m.f = oy;
      pat.setTransform(m);
      ctx.fillStyle = pat;
      ctx.fillRect(0, 0, this.width, this.height);
      return;
    }

    ctx.fillStyle = pal.bg;
    ctx.fillRect(0, 0, this.width, this.height);
    ctx.fillStyle = pal.dot;
    for (let x = ox; x < this.width; x += spacing) {
      for (let y = oy; y < this.height; y += spacing) {
        ctx.fillRect(x, y, 1.25, 1.25);
      }
    }
  }

  _drawInferenceBarsBatch(ctx, barsInView, z, pal) {
    if (barsInView.length === 0) return;
    const zFactor = Math.min(1.15, Math.max(0.45, z));
    const normalW = Math.max(0.9, 1.15 / zFactor);
    const foldTopW = 1 / zFactor;

    const openBars = this._openBarsScratch;
    const errBars = this._errBarsScratch;
    const foldedBars = this._foldedBarsScratch;
    openBars.length = 0;
    errBars.length = 0;
    foldedBars.length = 0;

    let normalCount = 0;
    ctx.beginPath();
    for (let i = 0; i < barsInView.length; i++) {
      const bar = barsInView[i];
      if (bar.folded) {
        foldedBars.push(bar);
      }
      if (bar.hasError) {
        errBars.push(bar);
      } else if (bar.status === 'open') {
        openBars.push(bar);
      } else if (!bar.folded) {
        ctx.moveTo(bar.x1, bar.y);
        ctx.lineTo(bar.x2, bar.y);
        normalCount++;
      }
    }
    if (normalCount > 0) {
      ctx.strokeStyle = pal.bar;
      ctx.lineWidth = normalW;
      ctx.stroke();
    }

    if (foldedBars.length > 0) {
      let solidFoldedBottomCount = 0;
      ctx.beginPath();
      for (let i = 0; i < foldedBars.length; i++) {
        const bar = foldedBars[i];
        if (!bar.hasError && bar.status !== 'open') {
          ctx.moveTo(bar.x1, bar.y);
          ctx.lineTo(bar.x2, bar.y);
          solidFoldedBottomCount++;
        }
      }
      if (solidFoldedBottomCount > 0) {
        ctx.strokeStyle = pal.barSelected;
        ctx.lineWidth = normalW;
        ctx.stroke();
      }

      ctx.beginPath();
      for (let i = 0; i < foldedBars.length; i++) {
        const bar = foldedBars[i];
        ctx.moveTo(bar.x1, bar.y - 3);
        ctx.lineTo(bar.x2, bar.y - 3);
      }
      ctx.strokeStyle = pal.barSelected;
      ctx.lineWidth = foldTopW;
      ctx.stroke();
    }

    if (errBars.length > 0) {
      ctx.beginPath();
      for (let i = 0; i < errBars.length; i++) {
        const bar = errBars[i];
        ctx.moveTo(bar.x1, bar.y);
        ctx.lineTo(bar.x2, bar.y);
      }
      ctx.strokeStyle = pal.error;
      ctx.lineWidth = normalW;
      ctx.stroke();
    }

    if (openBars.length > 0) {
      ctx.save();
      ctx.setLineDash([4, 3]);
      ctx.beginPath();
      for (let i = 0; i < openBars.length; i++) {
        const bar = openBars[i];
        ctx.moveTo(bar.x1, bar.y);
        ctx.lineTo(bar.x2, bar.y);
      }
      ctx.strokeStyle = pal.barOpen;
      ctx.lineWidth = normalW;
      ctx.stroke();
      ctx.restore();
    }
  }

  _drawInferenceBar(ctx, bar, z, uiState, pal) {
    ctx.save();
    const isSelected = uiState.selectedNodeId === bar.nodeId;
    const isOpen = bar.status === 'open';

    ctx.beginPath();
    ctx.moveTo(bar.x1, bar.y);
    ctx.lineTo(bar.x2, bar.y);

    if (bar.hasError) {
      ctx.strokeStyle = pal.error;
    } else if (isOpen) {
      ctx.setLineDash([4, 3]);
      ctx.strokeStyle = pal.barOpen;
    } else if (isSelected || bar.folded) {
      ctx.strokeStyle = pal.barSelected;
    } else {
      ctx.strokeStyle = pal.bar;
    }

    // Keep rule crisp ~1.15 screen px across zoom levels without bloating
    ctx.lineWidth = Math.max(0.9, (isSelected ? 1.6 : 1.15) / Math.min(1.15, Math.max(0.45, z)));
    ctx.stroke();
    ctx.setLineDash([]);

    // Double bar visual cue when a subtree is folded (`===` in proof trees represents abbreviated derivation!)
    if (bar.folded) {
      ctx.beginPath();
      ctx.moveTo(bar.x1, bar.y - 3);
      ctx.lineTo(bar.x2, bar.y - 3);
      ctx.strokeStyle = pal.barSelected;
      ctx.lineWidth = 1 / Math.min(1.15, Math.max(0.45, z));
      ctx.stroke();
    }
    ctx.restore();
  }

  _drawNodeUnderlayHighlights(ctx, scene, viewBox, z, uiState, pal) {
    const selNodeId = uiState.selectedNodeId;
    const hovNodeId = uiState.hoveredNodeId;
    const dropNodeId = uiState.connectTargetNodeId;
    const noteAncNodeId = uiState.hoveredNoteAnchorNodeId;
    const activeLine = uiState.activeSourceLine;

    if (!selNodeId && !hovNodeId && !dropNodeId && !noteAncNodeId && !(activeLine > 0)) {
      return;
    }

    const nodesMap = scene.nodesById;
    if (!nodesMap) return;

    const visited = this._highlightVisitedSet;
    visited.clear();

    const drawForNode = (n) => {
      if (!n || visited.has(n.id)) return;
      visited.add(n.id);
      if (
        n.x + n.w + 8 < viewBox.minX ||
        n.x - 8 > viewBox.maxX ||
        n.y + n.h + 6 < viewBox.minY ||
        n.y - 6 > viewBox.maxY
      ) {
        return;
      }
      const nid = n.id;
      if (dropNodeId === nid) {
        ctx.beginPath();
        ctx.roundRect(n.x - 5, n.y - 2, n.w + 10, n.h + 4, 6);
        ctx.fillStyle = pal.selectFill;
        ctx.fill();
        ctx.strokeStyle = pal.mint;
        ctx.lineWidth = 1.5 / Math.min(1.2, Math.max(0.5, z));
        ctx.stroke();
      } else if (!n.hasError && (selNodeId === nid || (activeLine > 0 && activeLine === n.sourceLine) || noteAncNodeId === nid)) {
        ctx.beginPath();
        ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
        ctx.fillStyle = pal.selectFill;
        ctx.fill();
      } else if (!n.hasError && hovNodeId === nid) {
        ctx.beginPath();
        ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
        ctx.fillStyle = pal.hoverFill;
        ctx.fill();
      }
    };

    if (dropNodeId) drawForNode(nodesMap.get(dropNodeId));
    if (selNodeId) drawForNode(nodesMap.get(selNodeId));
    if (noteAncNodeId) drawForNode(nodesMap.get(noteAncNodeId));
    if (activeLine > 0) {
      const lineNodes = scene.nodesBySourceLine?.get(activeLine);
      if (lineNodes) {
        for (let i = 0; i < lineNodes.length; i++) drawForNode(lineNodes[i]);
      }
    }
    if (hovNodeId) drawForNode(nodesMap.get(hovNodeId));
  }

  _drawStaticWorldInk(ctx, conns, stubs, bars, caps, nodes, z, pal) {
    for (let i = 0; i < conns.length; i++) {
      this._drawPinConnector(ctx, conns[i], NEUTRAL_UI_STATE, pal);
    }
    for (let i = 0; i < stubs.length; i++) {
      this._drawPremiseStub(ctx, stubs[i], z, NEUTRAL_UI_STATE, pal);
    }
    this._drawInferenceBarsBatch(ctx, bars, z, pal);
    for (let i = 0; i < caps.length; i++) {
      this._drawCaption(ctx, caps[i], z, NEUTRAL_UI_STATE, pal);
    }
    this._drawSequentNodesStaticBatch(ctx, nodes, z, pal);
  }

  _drawSequentNodesStaticBatch(ctx, nodes, z, pal) {
    if (nodes.length === 0) return;

    // LOD-0: Clean Flat Architectural Lines (< 0.28x zoom), batched into at most 4 color fills
    if (z < SILHOUETTE_LOD_THRESHOLD) {
      const barH = Math.max(2.5, 3.5 / Math.max(0.12, z));
      const halfBarH = barH * 0.5;
      const silMini = this._silMiniScratch;
      const silMint = this._silMintScratch;
      const silAmber = this._silAmberScratch;
      const silError = this._silErrorScratch;
      silMini.length = 0;
      silMint.length = 0;
      silAmber.length = 0;
      silError.length = 0;

      for (let i = 0; i < nodes.length; i++) {
        const n = nodes[i];
        if (n.hasError) silError.push(n);
        else if (n.status === 'open') silAmber.push(n);
        else if (n.isRoot) silMint.push(n);
        else silMini.push(n);
      }

      const fillBucket = (bucket, color) => {
        if (bucket.length === 0) return;
        ctx.fillStyle = color;
        ctx.beginPath();
        for (let i = 0; i < bucket.length; i++) {
          const n = bucket[i];
          ctx.rect(n.x + 4, n.cy - halfBarH, Math.max(8, n.w - 8), barH);
        }
        ctx.fill();
      };

      fillBucket(silMini, pal.miniNode);
      fillBucket(silMint, pal.mint);
      fillBucket(silAmber, pal.amber);
      fillBucket(silError, pal.error);
      return;
    }

    const openDots = this._openDotsScratch;
    const errDots = this._errDotsScratch;
    openDots.length = 0;
    errDots.length = 0;

    for (let i = 0; i < nodes.length; i++) {
      const n = nodes[i];
      if (n.hasError) {
        errDots.push(n);
      } else if (n.status === 'open') {
        openDots.push(n);
      }
    }

    if (errDots.length > 0) {
      ctx.beginPath();
      for (let i = 0; i < errDots.length; i++) {
        const n = errDots[i];
        ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
      }
      ctx.fillStyle = pal.errorFill;
      ctx.fill();
    }

    if (openDots.length > 0 || errDots.length > 0) {
      const dotScale = clamp(getTypographyMetrics().scale / 1.25, 0.85, 1.45);
      const offX = 6.5 * dotScale;
      const dotR = 2.8 * dotScale;
      if (openDots.length > 0) {
        ctx.beginPath();
        for (let i = 0; i < openDots.length; i++) {
          const n = openDots[i];
          const cx = n.x - offX;
          ctx.moveTo(cx + dotR, n.cy);
          ctx.arc(cx, n.cy, dotR, 0, Math.PI * 2);
        }
        ctx.fillStyle = pal.amber;
        ctx.fill();
      }
      if (errDots.length > 0) {
        ctx.beginPath();
        for (let i = 0; i < errDots.length; i++) {
          const n = errDots[i];
          const cx = n.x - offX;
          ctx.moveTo(cx + dotR, n.cy);
          ctx.arc(cx, n.cy, dotR, 0, Math.PI * 2);
        }
        ctx.fillStyle = pal.error;
        ctx.fill();
      }
    }
  }

  _drawDynamicWorldOverrides(ctx, scene, viewBox, connsInView, stubsInView, capsInView, z, uiState, pal) {
    const selId = uiState.selectedNodeId;
    const hovId = uiState.hoveredNodeId;
    const hovStubId = uiState.hoveredStubTargetId;
    const hovCapTreeId = uiState.hoveredCapPortTreeId;
    const dragCapTreeId = uiState.activeConnectDrag?.fromTreeId || null;
    const selTrees = uiState.selectedTreeIds;

    if (z < SILHOUETTE_LOD_THRESHOLD && selId) {
      const selNode = scene.nodesById?.get(selId);
      if (
        selNode &&
        !selNode.hasError &&
        selNode.status !== 'open' &&
        selNode.x + selNode.w >= viewBox.minX &&
        selNode.x <= viewBox.maxX &&
        selNode.y + selNode.h >= viewBox.minY &&
        selNode.y <= viewBox.maxY
      ) {
        const barH = Math.max(2.5, 3.5 / Math.max(0.12, z));
        ctx.fillStyle = pal.mint;
        ctx.fillRect(selNode.x + 4, selNode.cy - barH * 0.5, Math.max(8, selNode.w - 8), barH);
      }
    }

    if ((selId || hovId || hovStubId) && (connsInView.length > 0 || stubsInView.length > 0)) {
      for (let i = 0; i < connsInView.length; i++) {
        const conn = connsInView[i];
        if (
          conn.toId === selId ||
          conn.fromId === selId ||
          conn.toId === hovId ||
          conn.toId === hovStubId
        ) {
          this._drawPinConnector(ctx, conn, uiState, pal);
        }
      }
      for (let i = 0; i < stubsInView.length; i++) {
        const st = stubsInView[i];
        if (st.targetNodeId === selId || st.targetNodeId === hovId || st.targetNodeId === hovStubId) {
          if (z >= SILHOUETTE_LOD_THRESHOLD) {
            ctx.save();
            ctx.beginPath();
            ctx.roundRect(st.x, st.y + 1.5, st.w, st.h - 3, 5);
            ctx.fillStyle = pal.bg;
            ctx.fill();
            ctx.restore();
          }
          this._drawPremiseStub(ctx, st, z, uiState, pal);
        }
      }
    }

    if (selId) {
      const selBar = scene.barsByNodeId?.get(selId);
      if (selBar && selBar.x2 + selBar.ruleW + 16 >= viewBox.minX && selBar.x1 <= viewBox.maxX) {
        this._drawInferenceBar(ctx, selBar, z, uiState, pal);
      }
    }

    if (z >= 0.20 && (selTrees?.size > 0 || hovCapTreeId || dragCapTreeId)) {
      for (let i = 0; i < capsInView.length; i++) {
        const cap = capsInView[i];
        if (
          selTrees?.has(cap.treeId) ||
          cap.treeId === hovCapTreeId ||
          cap.treeId === dragCapTreeId
        ) {
          this._drawCaption(ctx, cap, z, uiState, pal);
        }
      }
    }
  }

  _drawSelectedTreeFrame(ctx, tree, z, pal) {
    const padX = 14;
    const padY = 10;
    const x = tree.minX - padX;
    const y = tree.minY - padY;
    const w = Math.max(24, tree.maxX - tree.minX + padX * 2);
    const h = Math.max(24, tree.maxY - tree.minY + padY * 2);
    const zClamp = clamp(z, 0.35, 1.25);

    ctx.save();
    ctx.beginPath();
    ctx.roundRect(x, y, w, h, 10);
    ctx.fillStyle = pal.treeSelectFill;
    ctx.fill();
    ctx.setLineDash([5 / zClamp, 3.5 / zClamp]);
    ctx.strokeStyle = pal.treeSelectStroke;
    ctx.lineWidth = 1.2 / zClamp;
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.restore();
  }

  _drawMarqueeBox(ctx, marquee, camera, pal) {
    const p1 = this.worldToScreen(marquee.minX, marquee.minY, camera);
    const p2 = this.worldToScreen(marquee.maxX, marquee.maxY, camera);
    const x = Math.round(Math.min(p1.x, p2.x)) + 0.5;
    const y = Math.round(Math.min(p1.y, p2.y)) + 0.5;
    const w = Math.max(1, Math.round(Math.abs(p2.x - p1.x)));
    const h = Math.max(1, Math.round(Math.abs(p2.y - p1.y)));

    ctx.save();
    ctx.fillStyle = pal.marqueeFill;
    ctx.fillRect(x, y, w, h);
    ctx.strokeStyle = pal.marqueeStroke;
    ctx.lineWidth = 1;
    ctx.strokeRect(x, y, w, h);
    ctx.restore();
  }

  _drawCaption(ctx, cap, z, uiState, pal) {
    if (z < 0.20) return;
    ctx.save();
    const isTreeSelected = Boolean(uiState.selectedTreeIds?.has(cap.treeId));
    const isPortHot =
      uiState.hoveredCapPortTreeId === cap.treeId ||
      uiState.activeConnectDrag?.fromTreeId === cap.treeId;

    const capScale = Math.max(1, cap.h / 25);
    const pillRadius = Math.min(8, Math.round(5.5 * capScale));
    ctx.beginPath();
    ctx.roundRect(cap.x, cap.y, cap.w, cap.h, pillRadius);
    ctx.fillStyle = pal.captionBg;
    ctx.fill();
    ctx.strokeStyle = (isTreeSelected || isPortHot) ? pal.mint : pal.captionBorder;
    ctx.lineWidth = (isTreeSelected ? 1.3 : 1) / Math.min(1.2, Math.max(0.5, z));
    ctx.stroke();

    // Declaration verdict indicator (`verified` | `axiomatic` | `incomplete` | `error` | `unchecked`)
    const glyphScale = Math.min(1.45, capScale);
    const dotX = cap.dotX ?? (cap.x + 11);
    const dotY = cap.cy;
    ctx.beginPath();
    if (cap.verdict === 'axiomatic') {
      const r = 3.5 * glyphScale;
      ctx.moveTo(dotX, dotY - r);
      ctx.lineTo(dotX + r, dotY);
      ctx.lineTo(dotX, dotY + r);
      ctx.lineTo(dotX - r, dotY);
      ctx.closePath();
      ctx.fillStyle = pal.axiomatic;
    } else {
      ctx.arc(dotX, dotY, 2.9 * glyphScale, 0, Math.PI * 2);
      ctx.fillStyle = cap.verdict === 'error'
        ? pal.error
        : cap.verdict === 'incomplete'
          ? pal.amber
          : cap.verdict === 'unchecked'
            ? pal.rule
            : pal.mint;
    }
    ctx.fill();

    // Right-side Link Output Port (drag onto another tree's `sorry` goal to apply this theorem)
    if (cap.canConnect) {
      const sepX = cap.portSepX ?? (cap.portX - 10);
      const sepPadY = Math.round(4.5 * capScale);
      ctx.beginPath();
      ctx.moveTo(sepX, cap.y + sepPadY);
      ctx.lineTo(sepX, cap.y + cap.h - sepPadY);
      ctx.strokeStyle = pal.captionBorder;
      ctx.lineWidth = 1 / Math.min(1.2, Math.max(0.5, z));
      ctx.stroke();

      if (isPortHot) {
        ctx.beginPath();
        ctx.arc(cap.portX, cap.portY, 6.4 * glyphScale, 0, Math.PI * 2);
        ctx.fillStyle = pal.selectFill;
        ctx.fill();
      }
      ctx.beginPath();
      ctx.arc(cap.portX, cap.portY, 3.2 * glyphScale, 0, Math.PI * 2);
      if (isPortHot) {
        ctx.fillStyle = pal.mint;
        ctx.fill();
      } else {
        ctx.strokeStyle = pal.rule;
        ctx.lineWidth = 1.25 / Math.min(1.2, Math.max(0.5, z));
        ctx.stroke();
      }
    }
    ctx.restore();
  }

  _noteAccentColor(color, pal, { forMinimap = false } = {}) {
    const norm = normalizeNoteColor(color);
    if (norm === 'amber') return pal.amber;
    if (norm === 'sky') return pal.sky;
    if (norm === 'violet') return pal.axiomatic;
    if (norm === 'slate') return forMinimap ? pal.miniNode : pal.rule;
    return pal.mint;
  }

  _getNoteVisualPos(nt, uiState) {
    if (uiState?.noteSprings?.size > 0) {
      const sp = uiState.noteSprings.get(nt.id);
      if (sp) return sp;
    }
    return nt;
  }

  _drawConnectWire(ctx, wire, z, pal, strokeColor = null) {
    ctx.save();
    const wireColor = strokeColor || pal.mint;
    const dx = wire.x2 - wire.x1;
    const dy = wire.y2 - wire.y1;
    ctx.beginPath();
    ctx.moveTo(wire.x1, wire.y1);
    if (Number.isFinite(wire.cp1x)) {
      ctx.bezierCurveTo(wire.cp1x, wire.cp1y, wire.cp2x, wire.cp2y, wire.x2, wire.y2);
    } else {
      const useHorizontal = wire.orient ? wire.orient === 'horizontal' : Math.abs(dx) > Math.abs(dy);
      if (useHorizontal) {
        const midX = (wire.x1 + wire.x2) * 0.5;
        ctx.bezierCurveTo(midX, wire.y1, midX, wire.y2, wire.x2, wire.y2);
      } else {
        const midY = (wire.y1 + wire.y2) * 0.5;
        ctx.bezierCurveTo(wire.x1, midY, wire.x2, midY, wire.x2, wire.y2);
      }
    }
    ctx.setLineDash([5, 3.5]);
    ctx.strokeStyle = wireColor;
    ctx.lineWidth = (wire.hasTarget ? 1.85 : 1.4) / Math.min(1.15, Math.max(0.45, z));
    ctx.stroke();
    ctx.setLineDash([]);

    ctx.beginPath();
    ctx.arc(wire.x2, wire.y2, wire.hasTarget ? 4 : 2.8, 0, Math.PI * 2);
    ctx.fillStyle = wireColor;
    ctx.fill();
    ctx.restore();
  }

  _drawNoteConnector(ctx, nc, z, uiState, pal) {
    if (z < 0.20) return;
    ctx.save();
    const sp = uiState.noteSprings?.size > 0 ? uiState.noteSprings.get(nc.noteId) : null;
    let geom = nc;
    if (sp && nc.noteRef && nc.anchorRef) {
      geom = computeNoteConnectorEndpoints(
        sp.x,
        sp.y,
        nc.noteRef.w,
        nc.noteRef.h,
        nc.anchorRef,
        getTypographyMetrics().scale,
        this._connScratch,
      );
      if (!geom) {
        ctx.restore();
        return;
      }
    }

    const isFollowing = isNoteFollowingActiveDrag(nc, uiState);
    const isHighlighted =
      !isFollowing && (
        uiState.hoveredNoteId === nc.noteId ||
        uiState.focusedNoteId === nc.noteId ||
        uiState.selectedNodeId === nc.anchorNodeId ||
        uiState.hoveredNodeId === nc.anchorNodeId
      );
    const accent = this._noteAccentColor(nc.color, pal);

    ctx.beginPath();
    ctx.moveTo(geom.x1, geom.y1);
    if (geom.orient === 'horizontal') {
      const midX = (geom.x1 + geom.x2) * 0.5;
      ctx.bezierCurveTo(midX, geom.y1, midX, geom.y2, geom.x2, geom.y2);
    } else {
      const midY = (geom.y1 + geom.y2) * 0.5;
      ctx.bezierCurveTo(geom.x1, midY, geom.x2, midY, geom.x2, geom.y2);
    }
    ctx.setLineDash([3, 3.5]);
    ctx.strokeStyle = accent;
    ctx.globalAlpha = isFollowing ? 0.24 : (isHighlighted ? 0.92 : 0.48);
    ctx.lineWidth = (isHighlighted ? 1.45 : 1.05) / clamp(z, 0.5, 1.15);
    ctx.stroke();
    ctx.setLineDash([]);

    ctx.beginPath();
    ctx.arc(geom.x1, geom.y1, isHighlighted ? 2.4 : 1.9, 0, Math.PI * 2);
    ctx.fillStyle = accent;
    ctx.fill();
    ctx.restore();
  }

  _drawPremiseStub(ctx, stub, z, uiState, pal) {
    ctx.save();
    const isErr = stub.status === 'error';
    const isOpen = stub.status === 'open';
    const isHighlighted =
      uiState.selectedNodeId === stub.targetNodeId ||
      uiState.hoveredNodeId === stub.targetNodeId ||
      uiState.hoveredStubTargetId === stub.targetNodeId;

    if (z < SILHOUETTE_LOD_THRESHOLD) {
      ctx.fillStyle = isErr ? pal.error : (isOpen ? pal.amber : pal.mint);
      const barH = Math.max(2, 3 / Math.max(0.12, z));
      ctx.fillRect(stub.x + 4, stub.cy - barH * 0.5, Math.max(8, stub.w - 8), barH);
      ctx.restore();
      return;
    }

    ctx.beginPath();
    ctx.roundRect(stub.x, stub.y + 1.5, stub.w, stub.h - 3, 5);
    if (isHighlighted) {
      ctx.fillStyle = pal.selectFill;
      ctx.fill();
    }
    ctx.setLineDash([2.5, 2.5]);
    ctx.strokeStyle = isErr
      ? pal.error
      : isOpen
        ? pal.amber
        : isHighlighted
          ? pal.mint
          : pal.pinLine;
    ctx.lineWidth = 1 / clamp(z, 0.5, 1.2);
    ctx.stroke();
    ctx.setLineDash([]);

    // Link port dot inside left edge of reference stub
    const stubScale = clamp(getTypographyMetrics().scale / 1.25, 0.85, 1.45);
    ctx.beginPath();
    ctx.arc(stub.x + 8 * stubScale, stub.cy, 2.3 * stubScale, 0, Math.PI * 2);
    ctx.fillStyle = isErr ? pal.error : (isOpen ? pal.amber : pal.mint);
    ctx.fill();

    ctx.restore();
  }

  _acquireChunkCanvas(w, h) {
    const useSmall = w <= SMALL_CHUNK_DEV_PX && h <= SMALL_CHUNK_DEV_PX;
    const pool = useSmall ? this._smallCanvasPool : this._largeCanvasPool;
    const bucketPx = useSmall ? SMALL_CHUNK_DEV_PX : CHUNK_DEV_PX;
    let c;
    if (pool.length > 0) {
      c = pool.pop();
    } else {
      c = document.createElement('canvas');
      c.width = bucketPx;
      c.height = bucketPx;
      c._bucketPx = bucketPx;
      c._ctx = c.getContext('2d');
    }
    this._activeChunkCanvasCount++;
    return c;
  }

  _releaseMipTreeEntry(entry) {
    if (!entry?.chunks) return;
    for (const ch of entry.chunks.values()) {
      if (ch && ch !== 'empty' && ch.canvas) {
        this._activeChunkCanvasCount = Math.max(0, this._activeChunkCanvasCount - 1);
        const isSmall = (ch.canvas._bucketPx || ch.canvas.width) <= SMALL_CHUNK_DEV_PX;
        if (isSmall) {
          if (this._smallCanvasPool.length < MAX_POOLED_SMALL_CANVASES) {
            this._smallCanvasPool.push(ch.canvas);
          }
        } else if (this._largeCanvasPool.length < MAX_POOLED_LARGE_CANVASES) {
          this._largeCanvasPool.push(ch.canvas);
        }
      }
    }
    entry.chunks.clear();
  }

  _clearMipTreeCache() {
    for (const entry of this._mipTreeCache.values()) {
      this._releaseMipTreeEntry(entry);
    }
    this._mipTreeCache.clear();
    this._residentMipsByTreeId.clear();
  }

  _evictMipCacheIfNeeded(protectedEntries = null) {
    const isProtected = (ent) =>
      protectedEntries instanceof Set ? protectedEntries.has(ent) : ent === protectedEntries;
    while (
      this._mipTreeCache.size > MAX_MIP_TREE_ENTRIES ||
      this._activeChunkCanvasCount > MAX_CACHED_CHUNK_CANVASES
    ) {
      let victimKey = null;
      let victimEntry = null;
      for (const [k, ent] of this._mipTreeCache.entries()) {
        if (!isProtected(ent)) {
          victimKey = k;
          victimEntry = ent;
          break;
        }
      }
      if (!victimKey) break;
      this._mipTreeCache.delete(victimKey);
      const treeSet = this._residentMipsByTreeId.get(victimEntry.treeId);
      if (treeSet) {
        treeSet.delete(victimEntry);
        if (treeSet.size === 0) this._residentMipsByTreeId.delete(victimEntry.treeId);
      }
      this._releaseMipTreeEntry(victimEntry);
    }
  }

  _findBestChunkFallback(tree, chunkBox, excludeEntry, themeKey, dpr, zTarget) {
    const treeSet = this._residentMipsByTreeId.get(tree.id);
    if (!treeSet || treeSet.size === 0) return null;
    const wantTextLod = zTarget >= SILHOUETTE_LOD_THRESHOLD;
    let bestSame = null;
    let bestSameScore = Infinity;
    let bestCross = null;
    let bestCrossDist = Infinity;

    for (const cand of treeSet) {
      if (
        cand === excludeEntry ||
        cand.geomId !== tree.geomId ||
        cand.themeKey !== themeKey ||
        cand.dpr !== dpr ||
        !this._entryCoversView(cand, tree, chunkBox)
      ) {
        continue;
      }
      const candIsText = cand.zRender >= SILHOUETTE_LOD_THRESHOLD;
      const dist = Math.abs(Math.log(cand.zRender / zTarget));
      if (candIsText === wantTextLod) {
        const score = cand.zRender >= zTarget ? dist : dist + 0.12;
        if (score < bestSameScore) {
          bestSameScore = score;
          bestSame = cand;
        }
      } else if (dist < bestCrossDist) {
        bestCrossDist = dist;
        bestCross = cand;
      }
    }
    return bestSame || bestCross;
  }

  _appendTreeElementsInBox(tree, cMinX, cMinY, cMaxX, cMaxY, includeCaps, nodesOut, barsOut, stubsOut, connsOut, capsOut) {
    const full =
      tree.rasterMinX >= cMinX &&
      tree.rasterMaxX <= cMaxX &&
      tree.rasterMinY >= cMinY &&
      tree.rasterMaxY <= cMaxY;

    const tNodes = tree.treeNodes || [];
    const tBars = tree.treeBars || [];
    const tStubs = tree.treeStubs || [];
    const tConns = tree.treeConnectors || [];
    const cap = includeCaps ? tree.treeCaption : null;

    if (full) {
      for (let i = 0; i < tNodes.length; i++) nodesOut.push(tNodes[i]);
      for (let i = 0; i < tBars.length; i++) barsOut.push(tBars[i]);
      for (let i = 0; i < tStubs.length; i++) stubsOut.push(tStubs[i]);
      for (let i = 0; i < tConns.length; i++) connsOut.push(tConns[i]);
      if (cap) capsOut.push(cap);
      return;
    }

    for (let i = 0; i < tNodes.length; i++) {
      const n = tNodes[i];
      if (n.x + n.w >= cMinX && n.x <= cMaxX && n.y + n.h >= cMinY && n.y <= cMaxY) {
        nodesOut.push(n);
      }
    }
    for (let i = 0; i < tBars.length; i++) {
      const b = tBars[i];
      const bRight = (b.ruleX ?? (b.x2 + 8)) + b.ruleW;
      if (bRight >= cMinX && b.x1 <= cMaxX && b.y + 10 >= cMinY && b.y - 10 <= cMaxY) {
        barsOut.push(b);
      }
    }
    for (let i = 0; i < tStubs.length; i++) {
      const st = tStubs[i];
      if (st.x + st.w >= cMinX && st.x <= cMaxX && st.y + st.h >= cMinY && st.y <= cMaxY) {
        stubsOut.push(st);
      }
    }
    for (let i = 0; i < tConns.length; i++) {
      const cn = tConns[i];
      if (
        Math.max(cn.x1, cn.x2) >= cMinX &&
        Math.min(cn.x1, cn.x2) <= cMaxX &&
        Math.max(cn.y1, cn.y2) >= cMinY &&
        Math.min(cn.y1, cn.y2) <= cMaxY
      ) {
        connsOut.push(cn);
      }
    }
    if (cap && cap.x + cap.w >= cMinX && cap.x <= cMaxX && cap.y + cap.h >= cMinY && cap.y <= cMaxY) {
      capsOut.push(cap);
    }
  }

  _collectTreeElementsInBox(tree, cMinX, cMinY, cMaxX, cMaxY, nodesOut, barsOut, stubsOut, connsOut, capsOut) {
    nodesOut.length = 0;
    barsOut.length = 0;
    stubsOut.length = 0;
    connsOut.length = 0;
    capsOut.length = 0;
    this._appendTreeElementsInBox(tree, cMinX, cMinY, cMaxX, cMaxY, true, nodesOut, barsOut, stubsOut, connsOut, capsOut);
  }

  _drawInstantChunkVectorFallback(ctx, tree, chunkBox, dstX, dstY, dstW, dstH, camera, pal) {
    if (dstW <= 0.25 || dstH <= 0.25) return;
    const z = camera.zoom;
    const dpr = this.dpr;
    const pad = 18 / Math.max(0.15, z);
    const nodes = this._chunkNodesScratch;
    const bars = this._chunkBarsScratch;
    const stubs = this._chunkStubsScratch;
    const conns = this._chunkConnsScratch;
    const caps = this._chunkCapsScratch;
    this._collectTreeElementsInBox(
      tree,
      chunkBox.minX - pad,
      chunkBox.minY - pad,
      chunkBox.maxX + pad,
      chunkBox.maxY + pad,
      nodes,
      bars,
      stubs,
      conns,
      caps,
    );
    if (nodes.length === 0 && bars.length === 0 && stubs.length === 0 && conns.length === 0 && caps.length === 0) {
      return;
    }

    const scaleDev = z * dpr;
    ctx.save();
    ctx.beginPath();
    ctx.rect(dstX, dstY, dstW, dstH);
    ctx.clip();

    ctx.save();
    ctx.setTransform(
      scaleDev,
      0,
      0,
      scaleDev,
      (this.width * 0.5 - camera.x * z) * dpr,
      (this.height * 0.5 - camera.y * z) * dpr,
    );
    this._drawStaticWorldInk(ctx, conns, stubs, bars, caps, nodes, z, pal);
    ctx.restore();

    if (z >= PURE_VECTOR_LOD_MAX_Z) {
      ctx.save();
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      const toMainCss = (wx, wy) => this._worldToScreenScratch(wx, wy, camera);
      this._drawStaticTypography(
        ctx,
        bars,
        stubs,
        caps,
        z >= SILHOUETTE_LOD_THRESHOLD ? nodes : null,
        z,
        toMainCss,
        pal,
      );
      ctx.restore();
    }

    ctx.restore();
  }

  _getVisibleChunkRange(entry, tree, viewBox) {
    const scaleDev = entry.scaleDev;
    const rMinX = tree.rasterMinX;
    const rMinY = tree.rasterMinY;
    const cx0 = clamp(Math.floor(((viewBox.minX - rMinX) * scaleDev) / CHUNK_DEV_PX), 0, entry.cols - 1);
    const cx1 = clamp(Math.floor(((viewBox.maxX - rMinX) * scaleDev) / CHUNK_DEV_PX), 0, entry.cols - 1);
    const cy0 = clamp(Math.floor(((viewBox.minY - rMinY) * scaleDev) / CHUNK_DEV_PX), 0, entry.rows - 1);
    const cy1 = clamp(Math.floor(((viewBox.maxY - rMinY) * scaleDev) / CHUNK_DEV_PX), 0, entry.rows - 1);
    return { cx0, cx1, cy0, cy1 };
  }

  _entryCoversView(entry, tree, viewBox) {
    const { cx0, cx1, cy0, cy1 } = this._getVisibleChunkRange(entry, tree, viewBox);
    for (let cy = cy0; cy <= cy1; cy++) {
      for (let cx = cx0; cx <= cx1; cx++) {
        if (!entry.chunks.has(cy * entry.cols + cx)) {
          return false;
        }
      }
    }
    return true;
  }

  _entryHasChunkAtWorld(entry, tree, wx, wy) {
    const cx = clamp(Math.floor(((wx - tree.rasterMinX) * entry.scaleDev) / CHUNK_DEV_PX), 0, entry.cols - 1);
    const cy = clamp(Math.floor(((wy - tree.rasterMinY) * entry.scaleDev) / CHUNK_DEV_PX), 0, entry.rows - 1);
    const ch = entry.chunks.get(cy * entry.cols + cx);
    return Boolean(ch && ch !== 'empty');
  }

  _materializeTreeChunk(entry, tree, cx, cy, pal) {
    const idx = cy * entry.cols + cx;
    const devX = cx * CHUNK_DEV_PX;
    const devY = cy * CHUNK_DEV_PX;
    const devW = Math.min(CHUNK_DEV_PX, entry.totalDevW - devX);
    const devH = Math.min(CHUNK_DEV_PX, entry.totalDevH - devY);
    if (devW <= 0 || devH <= 0) {
      entry.chunks.set(idx, 'empty');
      return 0;
    }

    const scaleDev = entry.scaleDev;
    const zRender = entry.zRender;
    const dpr = entry.dpr;
    const padW = 18 / Math.max(0.15, zRender);
    const cMinX = tree.rasterMinX + devX / scaleDev - padW;
    const cMinY = tree.rasterMinY + devY / scaleDev - padW;
    const cMaxX = tree.rasterMinX + (devX + devW) / scaleDev + padW;
    const cMaxY = tree.rasterMinY + (devY + devH) / scaleDev + padW;

    const nodes = this._chunkNodesScratch;
    const bars = this._chunkBarsScratch;
    const stubs = this._chunkStubsScratch;
    const conns = this._chunkConnsScratch;
    const caps = this._chunkCapsScratch;
    this._collectTreeElementsInBox(tree, cMinX, cMinY, cMaxX, cMaxY, nodes, bars, stubs, conns, caps);

    if (nodes.length === 0 && bars.length === 0 && stubs.length === 0 && conns.length === 0 && caps.length === 0) {
      entry.chunks.set(idx, 'empty');
      return 0;
    }

    const chunkCanvas = this._acquireChunkCanvas(devW, devH);
    const cctx = chunkCanvas._ctx || (chunkCanvas._ctx = chunkCanvas.getContext('2d'));
    cctx.setTransform(1, 0, 0, 1, 0, 0);
    cctx.clearRect(0, 0, Math.min(chunkCanvas.width, devW + 2), Math.min(chunkCanvas.height, devH + 2));

    cctx.save();
    cctx.beginPath();
    cctx.rect(0, 0, devW, devH);
    cctx.clip();

    // 1. World-space static vectors
    cctx.save();
    cctx.setTransform(
      scaleDev,
      0,
      0,
      scaleDev,
      -(tree.rasterMinX * scaleDev + devX),
      -(tree.rasterMinY * scaleDev + devY),
    );
    this._drawStaticWorldInk(cctx, conns, stubs, bars, caps, nodes, zRender, pal);
    cctx.restore();

    // 2. Screen-space crisp 2-pass tokenized typography
    if (zRender >= PURE_VECTOR_LOD_MAX_Z) {
      cctx.save();
      cctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      const cssOriginX = devX / dpr;
      const cssOriginY = devY / dpr;
      const rMinX = tree.rasterMinX;
      const rMinY = tree.rasterMinY;
      const posScratch = this._screenPosScratch;
      const toChunkCss = (wx, wy) => {
        posScratch.x = (wx - rMinX) * zRender - cssOriginX;
        posScratch.y = (wy - rMinY) * zRender - cssOriginY;
        return posScratch;
      };
      this._drawStaticTypography(
        cctx,
        bars,
        stubs,
        caps,
        zRender >= SILHOUETTE_LOD_THRESHOLD ? nodes : null,
        zRender,
        toChunkCss,
        pal,
      );
      cctx.restore();
    }

    cctx.restore();

    entry.chunks.set(idx, { canvas: chunkCanvas, devX, devY, devW, devH });
    return Math.max(1, nodes.length);
  }

  _blitChunk(ctx, ch, treeOriginDevX, treeOriginDevY, ox, oy, ratio, isExact1to1) {
    if (isExact1to1) {
      ctx.drawImage(ch.canvas, 0, 0, ch.devW, ch.devH, ox + ch.devX, oy + ch.devY, ch.devW, ch.devH);
    } else {
      const dstX = treeOriginDevX + ch.devX * ratio;
      const dstY = treeOriginDevY + ch.devY * ratio;
      const dstW = ch.devW * ratio;
      const dstH = ch.devH * ratio;
      if (dstW > 0.25 && dstH > 0.25) {
        ctx.drawImage(ch.canvas, 0, 0, ch.devW, ch.devH, dstX, dstY, dstW, dstH);
      }
    }
  }

  _blitTreeEntry(ctx, entry, tree, viewBox, camera, markExactTree = false, partialSlot = null, pal = null) {
    const z = camera.zoom;
    const dpr = this.dpr;
    const ratio = z / entry.zRender;
    const isExact1to1 = Math.abs(ratio - 1) < 1e-6;
    const treeOriginDevX = (this.width * 0.5 + (tree.rasterMinX - camera.x) * z) * dpr;
    const treeOriginDevY = (this.height * 0.5 + (tree.rasterMinY - camera.y) * z) * dpr;
    const ox = isExact1to1 ? Math.round(treeOriginDevX) : 0;
    const oy = isExact1to1 ? Math.round(treeOriginDevY) : 0;

    if (isExact1to1) {
      ctx.imageSmoothingEnabled = false;
      if (markExactTree) {
        this._exactBlittedTreeIds.add(tree.id);
      }
    } else {
      ctx.imageSmoothingEnabled = true;
      ctx.imageSmoothingQuality = 'medium';
    }

    let cx0;
    let cx1;
    let cy0;
    let cy1;
    if (partialSlot) {
      cx0 = partialSlot.cx0;
      cx1 = partialSlot.cx1;
      cy0 = partialSlot.cy0;
      cy1 = partialSlot.cy1;
    } else {
      ({ cx0, cx1, cy0, cy1 } = this._getVisibleChunkRange(entry, tree, viewBox));
    }

    for (let cy = cy0; cy <= cy1; cy++) {
      for (let cx = cx0; cx <= cx1; cx++) {
        const ch = entry.chunks.get(cy * entry.cols + cx);
        if (ch === 'empty') continue;
        if (ch) {
          this._blitChunk(ctx, ch, treeOriginDevX, treeOriginDevY, ox, oy, ratio, isExact1to1);
          continue;
        }
        if (!partialSlot) continue;

        const devX = cx * CHUNK_DEV_PX;
        const devY = cy * CHUNK_DEV_PX;
        const devW = Math.min(CHUNK_DEV_PX, entry.totalDevW - devX);
        const devH = Math.min(CHUNK_DEV_PX, entry.totalDevH - devY);
        if (devW <= 0 || devH <= 0) continue;

        const cMinX = Math.max(viewBox.minX, tree.rasterMinX + devX / entry.scaleDev);
        const cMinY = Math.max(viewBox.minY, tree.rasterMinY + devY / entry.scaleDev);
        const cMaxX = Math.min(viewBox.maxX, tree.rasterMinX + (devX + devW) / entry.scaleDev);
        const cMaxY = Math.min(viewBox.maxY, tree.rasterMinY + (devY + devH) / entry.scaleDev);
        if (cMaxX <= cMinX || cMaxY <= cMinY) continue;

        const chunkBox = this._chunkBoxScratch;
        chunkBox.minX = cMinX;
        chunkBox.minY = cMinY;
        chunkBox.maxX = cMaxX;
        chunkBox.maxY = cMaxY;
        const dstX = isExact1to1 ? (ox + devX) : (treeOriginDevX + devX * ratio);
        const dstY = isExact1to1 ? (oy + devY) : (treeOriginDevY + devY * ratio);
        const dstW = isExact1to1 ? devW : (devW * ratio);
        const dstH = isExact1to1 ? devH : (devH * ratio);
        const fallback =
          partialSlot.treeFallback ||
          this._findBestChunkFallback(tree, chunkBox, entry, entry.themeKey, dpr, entry.zRender);
        if (fallback) {
          if (dstW > 0.25 && dstH > 0.25) {
            ctx.save();
            ctx.beginPath();
            ctx.rect(dstX, dstY, dstW, dstH);
            ctx.clip();
            this._blitTreeEntry(ctx, fallback, tree, chunkBox, camera, false);
            ctx.restore();
          }
        } else {
          this._drawInstantChunkVectorFallback(ctx, tree, chunkBox, dstX, dstY, dstW, dstH, camera, pal);
        }
      }
    }
  }

  _renderTiledForestInk(ctx, scene, visibleTrees, viewBox, camera, uiState, pal, isZooming) {
    const z = camera.zoom;
    const dpr = this.dpr;
    const themeKey = uiState.theme || 'dark';
    this._lastThemeKey = themeKey;

    if (scene.layoutId == null || scene.layoutId !== this._lastTiledLayoutId) {
      this._lastTiledLayoutId = scene.layoutId ?? null;
      if (scene.treesById && this._residentMipsByTreeId.size > 0) {
        for (const [tid, treeSet] of this._residentMipsByTreeId.entries()) {
          const curTree = scene.treesById.get(tid);
          if (!curTree) {
            for (const staleEnt of treeSet) {
              this._mipTreeCache.delete(staleEnt.key);
              this._releaseMipTreeEntry(staleEnt);
            }
            this._residentMipsByTreeId.delete(tid);
            continue;
          }
          for (const ent of treeSet) {
            if (ent.geomId !== curTree.geomId) {
              this._mipTreeCache.delete(ent.key);
              treeSet.delete(ent);
              this._releaseMipTreeEntry(ent);
            }
          }
          if (treeSet.size === 0) {
            this._residentMipsByTreeId.delete(tid);
          }
        }
      }
    }

    let zTarget = z;
    let zKey = `exact:${z.toFixed(4)}`;
    if (isZooming) {
      this._settlingFromZoom = true;
      const { bucket, zMip } = quantizeZoomCeiling(z);
      zTarget = zMip;
      zKey = `mip:${bucket}`;
    }

    const budgetMs = isZooming ? ZOOM_TILE_BUDGET_MS : SETTLE_TILE_BUDGET_MS;
    const maxNodesBudget = isZooming ? ZOOM_MAX_RASTER_NODES_PER_FRAME : SETTLE_MAX_RASTER_NODES_PER_FRAME;
    const maxChunksBudget = isZooming ? ZOOM_MAX_NEW_CHUNKS_PER_FRAME : SETTLE_MAX_NEW_CHUNKS_PER_FRAME;
    let buildElapsedMs = 0;
    let builtChunksCount = 0;
    let rasterizedNodesCount = 0;
    let pendingUpgrade = false;

    const protectedSet = this._protectedMipEntriesScratch;
    protectedSet.clear();
    const plan = this._tiledRenderPlanScratch;
    let planCount = 0;
    const treeBox = this._treeViewBoxScratch;
    const wantTextLod = zTarget >= SILHOUETTE_LOD_THRESHOLD;

    // Pass 1a: Resolve target cache entries & protect resident fallbacks across pre-culled visible trees
    for (let tIdx = 0; tIdx < visibleTrees.length; tIdx++) {
      const tree = visibleTrees[tIdx];
      const cacheKey = `${tree.id}|${tree.geomId}|${themeKey}|${dpr}|${zKey}`;
      let entry = this._mipTreeCache.get(cacheKey);
      if (entry) {
        this._mipTreeCache.delete(cacheKey);
        this._mipTreeCache.set(cacheKey, entry);
      } else {
        let treeSet = this._residentMipsByTreeId.get(tree.id);
        if (!treeSet) {
          treeSet = new Set();
          this._residentMipsByTreeId.set(tree.id, treeSet);
        }

        const scaleDev = zTarget * dpr;
        const totalDevW = Math.max(1, Math.ceil((tree.rasterRelMaxX - tree.rasterRelMinX) * scaleDev));
        const totalDevH = Math.max(1, Math.ceil((tree.rasterRelMaxY - tree.rasterRelMinY) * scaleDev));
        entry = {
          key: cacheKey,
          treeId: tree.id,
          geomId: tree.geomId,
          themeKey,
          dpr,
          zRender: zTarget,
          scaleDev,
          totalDevW,
          totalDevH,
          cols: Math.max(1, Math.ceil(totalDevW / CHUNK_DEV_PX)),
          rows: Math.max(1, Math.ceil(totalDevH / CHUNK_DEV_PX)),
          chunks: new Map(),
        };
        this._mipTreeCache.set(cacheKey, entry);
        treeSet.add(entry);
      }
      protectedSet.add(entry);

      const { cx0, cx1, cy0, cy1 } = this._getVisibleChunkRange(entry, tree, viewBox);
      let missingChunks = 0;
      for (let cy = cy0; cy <= cy1; cy++) {
        for (let cx = cx0; cx <= cx1; cx++) {
          if (!entry.chunks.has(cy * entry.cols + cx)) {
            missingChunks++;
          }
        }
      }

      let treeFallback = null;
      if (!isZooming || missingChunks > 0) {
        treeBox.minX = Math.max(viewBox.minX, tree.rasterMinX);
        treeBox.minY = Math.max(viewBox.minY, tree.rasterMinY);
        treeBox.maxX = Math.min(viewBox.maxX, tree.rasterMaxX);
        treeBox.maxY = Math.min(viewBox.maxY, tree.rasterMaxY);
        if (treeBox.maxX > treeBox.minX && treeBox.maxY > treeBox.minY) {
          treeFallback = this._findBestChunkFallback(tree, treeBox, entry, themeKey, dpr, zTarget);
          if (treeFallback) {
            protectedSet.add(treeFallback);
            if (this._mipTreeCache.has(treeFallback.key)) {
              this._mipTreeCache.delete(treeFallback.key);
              this._mipTreeCache.set(treeFallback.key, treeFallback);
            }
          }
        }
      }

      let slot = plan[planCount];
      if (!slot) {
        slot = { tree: null, entry: null, cx0: 0, cx1: 0, cy0: 0, cy1: 0, missingChunks: 0, treeFallback: null };
        plan[planCount] = slot;
      }
      slot.tree = tree;
      slot.entry = entry;
      slot.cx0 = cx0;
      slot.cx1 = cx1;
      slot.cy0 = cy0;
      slot.cy1 = cy1;
      slot.missingChunks = missingChunks;
      slot.treeFallback = treeFallback;
      planCount++;
    }

    // Pass 1b: Materialize missing target chunks within the per-VSync time/node/chunk budget
    for (let pIdx = 0; pIdx < planCount; pIdx++) {
      const slot = plan[pIdx];
      if (slot.missingChunks === 0) continue;
      const { tree, entry, cx0, cx1, cy0, cy1 } = slot;
      let stillMissing = 0;

      for (let cy = cy0; cy <= cy1; cy++) {
        for (let cx = cx0; cx <= cx1; cx++) {
          const idx = cy * entry.cols + cx;
          if (entry.chunks.has(idx)) continue;

          const overBudget =
            builtChunksCount >= 1 &&
            (builtChunksCount >= maxChunksBudget ||
              rasterizedNodesCount >= maxNodesBudget ||
              buildElapsedMs >= budgetMs);

          if (!overBudget) {
            const t0 = performance.now();
            const builtNodes = this._materializeTreeChunk(entry, tree, cx, cy, pal);
            buildElapsedMs += performance.now() - t0;
            if (builtNodes > 0) {
              builtChunksCount++;
              rasterizedNodesCount += builtNodes;
            }
            this._evictMipCacheIfNeeded(protectedSet);
          } else {
            const devX = cx * CHUNK_DEV_PX;
            const devY = cy * CHUNK_DEV_PX;
            const devW = Math.min(CHUNK_DEV_PX, entry.totalDevW - devX);
            const devH = Math.min(CHUNK_DEV_PX, entry.totalDevH - devY);
            if (devW <= 0 || devH <= 0) {
              entry.chunks.set(idx, 'empty');
              continue;
            }
            stillMissing++;
            pendingUpgrade = true;
          }
        }
      }
      slot.missingChunks = stillMissing;
    }

    // Atomic Settle Check: Right after zooming (`_settlingFromZoom`), if an extra-dense viewport needs 1-2
    // background frames to finish materializing `exact` chunks (`pendingUpgrade`), keep resident `mip` tiles on
    // screen across all trees that have a same-LOD mip fallback rather than mixing half-`exact` / half-`mip` chunks.
    // Once all visible `exact` chunks are ready (`!pendingUpgrade`), swap atomically and clear `_settlingFromZoom`
    // so subsequent panning never downgrades settled `exact` trees back to `mip`.
    let holdUniformFallback = false;
    if (!isZooming) {
      if (!pendingUpgrade) {
        this._settlingFromZoom = false;
      } else if (this._settlingFromZoom && planCount > 0) {
        for (let pIdx = 0; pIdx < planCount; pIdx++) {
          const fb = plan[pIdx].treeFallback;
          if (fb && (fb.zRender >= SILHOUETTE_LOD_THRESHOLD) === wantTextLod) {
            holdUniformFallback = true;
            break;
          }
        }
      }
    }

    // Pass 2: Blit uniform mip fallback or target entries onto the main canvas
    ctx.save();
    ctx.setTransform(1, 0, 0, 1, 0, 0);

    for (let pIdx = 0; pIdx < planCount; pIdx++) {
      const slot = plan[pIdx];
      if (
        holdUniformFallback &&
        slot.treeFallback &&
        (slot.treeFallback.zRender >= SILHOUETTE_LOD_THRESHOLD) === wantTextLod
      ) {
        this._blitTreeEntry(ctx, slot.treeFallback, slot.tree, viewBox, camera, false);
      } else if (slot.missingChunks === 0) {
        this._blitTreeEntry(ctx, slot.entry, slot.tree, viewBox, camera, !isZooming);
      } else {
        this._blitTreeEntry(ctx, slot.entry, slot.tree, viewBox, camera, !isZooming, slot, pal);
      }
      slot.tree = null;
      slot.entry = null;
      slot.treeFallback = null;
    }

    ctx.restore();
    protectedSet.clear();

    this.hasPendingMipUpgrade = pendingUpgrade;
  }

  // Renders static proof typography (rule names, captions, premise stubs, and rich 2-pass tokenized sequents)
  // at exact pixel sizes (`fontSize * z` under `dpr`) for both direct rendering and offscreen tree chunks.
  _drawStaticTypography(ctx, bars, stubs, caps, sequentNodes, z, toCssPos, pal, hoveredSymbol = '') {
    const typo = getTypographyMetrics();
    const rulePxNum = typo.rulePx * z;
    const rulePx = rulePxNum.toFixed(3);

    ctx.save();
    ctx.textBaseline = 'middle';
    if ('textRendering' in ctx) {
      ctx.textRendering = 'geometricPrecision';
    }

    // 1. Right-hand `bussproofs` Inference Rule Names (culled below legible screen pixel height)
    if (rulePxNum >= MIN_LEGIBLE_RULE_PX && bars.length > 0) {
      ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      ctx.textAlign = 'left';
      let lastFill = '';

      for (let i = 0; i < bars.length; i++) {
        const bar = bars[i];
        if (!bar.ruleName) continue;
        const fill = bar.hasError
          ? pal.error
          : bar.status === 'open'
            ? pal.amber
            : bar.folded
              ? pal.ruleFolded
              : pal.rule;
        if (fill !== lastFill) {
          ctx.fillStyle = fill;
          lastFill = fill;
        }
        const p = toCssPos(bar.ruleX ?? (bar.x2 + 8), bar.y + 0.5);
        ctx.fillText(bar.ruleName, p.x, p.y);
      }
    }

    // 2. Theorem Captions
    if (z >= PURE_VECTOR_LOD_MAX_Z && caps.length > 0) {
      ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      ctx.textAlign = 'left';
      ctx.fillStyle = pal.captionText;
      for (let i = 0; i < caps.length; i++) {
        const cap = caps[i];
        const p = toCssPos(cap.textX ?? (cap.x + 20), cap.cy + 0.5);
        ctx.fillText(cap.text, p.x, p.y);
      }
    }

    // 2b. Detached Premise Reference Stubs (`⊢ φ` above inference bar)
    if (z >= SILHOUETTE_LOD_THRESHOLD && stubs.length > 0) {
      const stubPx = (typo.stubPx * z).toFixed(3);
      const stubScale = clamp(typo.scale / 1.25, 0.85, 1.45);
      ctx.font = `${stubPx}px ${MATH_FAMILY}`;
      ctx.textAlign = 'center';
      let lastFill = '';
      for (let i = 0; i < stubs.length; i++) {
        const st = stubs[i];
        const fill = st.status === 'error'
          ? pal.error
          : st.status === 'open'
            ? pal.amber
            : pal.inkCtx;
        if (fill !== lastFill) {
          ctx.fillStyle = fill;
          lastFill = fill;
        }
        const p = toCssPos(st.cx + 4 * stubScale, st.cy + 0.5);
        ctx.fillText(st.text, p.x, p.y);
      }
    }

    // 3. Rich 2-Pass Tokenized Mathematical Sequents (`normal` pass + `italic` pass -> only 2 `ctx.font` assignments!)
    if (sequentNodes && sequentNodes.length > 0) {
      this._drawSequentTypographyBatch(ctx, sequentNodes, z, toCssPos, typo, pal, hoveredSymbol);
    }

    ctx.restore();
  }

  _drawSequentTypographyBatch(ctx, nodes, z, toCssPos, typo, pal, hoveredSymbol = '') {
    const mathPxNum = typo.mathPx * z;
    const mathPx = mathPxNum.toFixed(3);
    const metaUnderlines = this._metaUnderlineScratch;
    metaUnderlines.length = 0;

    ctx.textAlign = 'left';

    const drawPass = (fontStr, isItalic) => {
      ctx.font = fontStr;
      let lastFill = '';
      for (let i = 0; i < nodes.length; i++) {
        const n = nodes[i];
        const seqLayout = n.seqLayout || (n.seqLayout = layoutSequentRuns(buildSequentParts(n, true)));
        const runs = isItalic ? seqLayout.italicRuns : seqLayout.normalRuns;
        if (runs.length === 0 && (isItalic || seqLayout.metaUnderlines.length === 0)) continue;
        const p = toCssPos(n.cx, n.cy + 0.5);
        const cx = p.x;
        const cy = p.y;
        const isErr = Boolean(n.hasError || n.status === 'error');
        const isOpen = !isErr && n.status === 'open';

        for (let r = 0; r < runs.length; r++) {
          const run = runs[r];
          const fill = (hoveredSymbol && run.subexpr === hoveredSymbol) || run.tone === 'meta'
            ? pal.mint
            : run.tone === 'ctx'
              ? pal.inkCtx
              : run.tone === 'turnstile'
                ? (isErr ? pal.error : pal.ink)
                : (isErr ? pal.error : (isOpen ? pal.amber : pal.ink));
          if (fill !== lastFill) {
            ctx.fillStyle = fill;
            lastFill = fill;
          }
          ctx.fillText(run.text, cx + run.x * z, cy);
        }

        if (!isItalic && seqLayout.metaUnderlines.length > 0) {
          const uy = cy + mathPxNum * 0.5;
          for (let m = 0; m < seqLayout.metaUnderlines.length; m++) {
            const mu = seqLayout.metaUnderlines[m];
            metaUnderlines.push(cx + mu.x0 * z, cx + mu.x1 * z, uy);
          }
        }
      }
    };

    drawPass(`${mathPx}px ${MATH_FAMILY}`, false);
    drawPass(`italic ${mathPx}px ${MATH_FAMILY}`, true);

    if (metaUnderlines.length > 0) {
      ctx.save();
      ctx.setLineDash([2.5, 2]);
      ctx.strokeStyle = pal.mint;
      ctx.lineWidth = 1;
      ctx.beginPath();
      for (let i = 0; i < metaUnderlines.length; i += 3) {
        ctx.moveTo(metaUnderlines[i], metaUnderlines[i + 2]);
        ctx.lineTo(metaUnderlines[i + 1], metaUnderlines[i + 2]);
      }
      ctx.stroke();
      ctx.restore();
    }
  }

  _treeWorldToScreen(scene, treeId, wx, wy, camera) {
    if (treeId && this._exactBlittedTreeIds.has(treeId) && scene?.treesById) {
      const tree = scene.treesById.get(treeId);
      if (tree) {
        const z = camera.zoom;
        const dpr = this.dpr;
        const exactEntry = this._mipTreeCache.get(
          `${tree.id}|${tree.geomId}|${this._lastThemeKey}|${dpr}|exact:${z.toFixed(4)}`,
        );
        if (exactEntry && this._entryHasChunkAtWorld(exactEntry, tree, wx, wy)) {
          const ox = Math.round((this.width * 0.5 + (tree.rasterMinX - camera.x) * z) * dpr);
          const oy = Math.round((this.height * 0.5 + (tree.rasterMinY - camera.y) * z) * dpr);
          return {
            x: ox / dpr + (wx - tree.rasterMinX) * z,
            y: oy / dpr + (wy - tree.rasterMinY) * z,
          };
        }
      }
    }
    return this.worldToScreen(wx, wy, camera);
  }

  _drawDynamicScreenTypography(ctx, scene, viewBox, stubsInView, capsInView, nodesInView, metaArcs, camera, uiState, pal, useTileCache = false) {
    const z = camera.zoom;
    const typo = getTypographyMetrics();
    const rulePxNum = typo.rulePx * z;
    const rulePx = rulePxNum.toFixed(3);
    const hovBarNodeId = uiState.hoveredBarNodeId;
    const selId = uiState.selectedNodeId;
    const hovId = uiState.hoveredNodeId;
    const hovStubId = uiState.hoveredStubTargetId;
    const hovCapTreeId = uiState.hoveredCapPortTreeId;
    const dragCapTreeId = uiState.activeConnectDrag?.fromTreeId || null;
    const selTrees = uiState.selectedTreeIds;

    ctx.save();
    ctx.textBaseline = 'middle';
    if ('textRendering' in ctx) {
      ctx.textRendering = 'geometricPrecision';
    }

    // 1. Hovered foldable bar rule label override (O(1) lookup via scene.barsByNodeId)
    if (hovBarNodeId && rulePxNum >= MIN_LEGIBLE_RULE_PX) {
      const hovBar = scene.barsByNodeId?.get(hovBarNodeId);
      if (
        hovBar &&
        hovBar.canFold &&
        hovBar.ruleName &&
        !hovBar.hasError &&
        hovBar.status !== 'open' &&
        hovBar.x2 + hovBar.ruleW + 16 >= viewBox.minX &&
        hovBar.x1 <= viewBox.maxX
      ) {
        ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
        ctx.textAlign = 'left';
        ctx.fillStyle = pal.ruleFolded;
        const p = this._treeWorldToScreen(scene, hovBar.treeId, hovBar.ruleX ?? (hovBar.x2 + 8), hovBar.y + 0.5, camera);
        ctx.fillText(hovBar.ruleName, p.x, p.y);
      }
    }

    // 2. Selected / port-hovered theorem caption text redraw (since caption pill was redrawn opaque on top)
    if (z >= PURE_VECTOR_LOD_MAX_Z && (selTrees?.size > 0 || hovCapTreeId || dragCapTreeId)) {
      ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      ctx.textAlign = 'left';
      for (let i = 0; i < capsInView.length; i++) {
        const cap = capsInView[i];
        const isSel = Boolean(selTrees?.has(cap.treeId));
        if (isSel || cap.treeId === hovCapTreeId || cap.treeId === dragCapTreeId) {
          ctx.fillStyle = isSel ? pal.ink : pal.captionText;
          const p = this.worldToScreen(cap.textX ?? (cap.x + 20), cap.cy + 0.5, camera);
          ctx.fillText(cap.text, p.x, p.y);
        }
      }
    }

    // 3. Highlighted premise stub text redraw
    if (z >= SILHOUETTE_LOD_THRESHOLD && (selId || hovId || hovStubId) && stubsInView.length > 0) {
      const stubPx = (typo.stubPx * z).toFixed(3);
      const stubScale = clamp(typo.scale / 1.25, 0.85, 1.45);
      ctx.font = `${stubPx}px ${MATH_FAMILY}`;
      ctx.textAlign = 'center';
      for (let i = 0; i < stubsInView.length; i++) {
        const st = stubsInView[i];
        if (st.targetNodeId === selId || st.targetNodeId === hovId || st.targetNodeId === hovStubId) {
          ctx.fillStyle = st.status === 'error'
            ? pal.error
            : st.status === 'open'
              ? pal.amber
              : pal.mint;
          const p = this.worldToScreen(st.cx + 4 * stubScale, st.cy + 0.5, camera);
          ctx.fillText(st.text, p.x, p.y);
        }
      }
    }

    // 4. Coupled Metavariable Arc Labels
    if (z >= 0.45 && metaArcs.length > 0 && (uiState.showLinks || (uiState.hoveredSymbol && uiState.hoveredSymbol.startsWith('?')))) {
      ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      ctx.textAlign = 'center';
      ctx.fillStyle = pal.mint;
      for (let i = 0; i < metaArcs.length; i++) {
        const ml = metaArcs[i];
        const midX = ml.labelX ?? ((ml.x1 + ml.x2) * 0.5);
        const midY = ml.labelY ?? (Math.min(ml.y1, ml.y2) - 24);
        const p = this.worldToScreen(midX, midY, camera);
        ctx.fillText(ml.metaVar, p.x, p.y);
      }
    }

    // 5. Subexpression Hover Linked Glyph Recolor (tiled mode only; direct mode colors `run.subexpr === sym` natively,
    //    and the translucent mint pill + border sits cleanly in the underlay behind all static proof ink!)
    if (useTileCache && z >= SILHOUETTE_LOD_THRESHOLD && uiState.hoveredSymbol && nodesInView.length > 0) {
      this._drawHoveredSubexprTiledGlyphs(ctx, scene, nodesInView, camera, uiState, typo, pal);
    }

    ctx.restore();
  }

  _drawHoveredSubexprUnderlayPills(ctx, nodesInView, z, sym, compactGamma, pal) {
    const typo = getTypographyMetrics();
    const pillH = Math.max(7 / z, typo.mathPx * 1.12);
    const halfPillH = pillH * 0.5;
    const radius = Math.min(5 / z, typo.mathPx * 0.2);
    const minW = 4 / z;
    let count = 0;

    ctx.beginPath();
    for (let i = 0; i < nodesInView.length; i++) {
      const n = nodesInView[i];
      if (!n.sequentText || !n.sequentText.includes(sym)) continue;
      const seqLayout = n.seqLayout || (n.seqLayout = layoutSequentRuns(buildSequentParts(n, compactGamma)));
      const boxes = seqLayout.subexprBoxes;
      if (!boxes || boxes.length === 0) continue;

      const py0 = n.cy + 0.5 - halfPillH;
      for (let b = 0; b < boxes.length; b++) {
        const box = boxes[b];
        if (box.sym !== sym) continue;
        const px0 = n.cx + box.pillX0;
        const pw = Math.max(minW, box.pillX1 - box.pillX0);
        ctx.roundRect(px0, py0, pw, pillH, radius);
        count++;
      }
    }
    if (count === 0) return;

    ctx.fillStyle = pal.selectFill;
    ctx.fill();
    ctx.strokeStyle = pal.treeSelectStroke;
    ctx.lineWidth = 1 / z;
    ctx.stroke();
  }

  _drawHoveredSubexprTiledGlyphs(ctx, scene, nodesInView, camera, uiState, typo, pal) {
    const sym = uiState.hoveredSymbol;
    if (!sym || sym.startsWith('?')) return; // `?meta` is already `pal.mint` in cached tiles!

    const z = camera.zoom;
    const mathPx = (typo.mathPx * z).toFixed(3);
    const normalFont = `${mathPx}px ${MATH_FAMILY}`;
    const italicFont = `italic ${mathPx}px ${MATH_FAMILY}`;

    const compactGamma = uiState.compactGamma !== false;
    ctx.textAlign = 'left';
    let activeFont = '';

    for (let i = 0; i < nodesInView.length; i++) {
      const n = nodesInView[i];
      if (!n.sequentText || !n.sequentText.includes(sym)) continue;
      const seqLayout = n.seqLayout || (n.seqLayout = layoutSequentRuns(buildSequentParts(n, compactGamma)));
      const boxes = seqLayout.subexprBoxes;
      if (!boxes || boxes.length === 0) continue;

      let cx = 0;
      let cy = 0;
      let hasCenter = false;

      for (let b = 0; b < boxes.length; b++) {
        const box = boxes[b];
        if (box.sym !== sym || box.tone === 'meta') continue;
        if (!hasCenter) {
          const p = this._treeWorldToScreen(scene, n.treeId, n.cx, n.cy + 0.5, camera);
          cx = p.x;
          cy = p.y;
          hasCenter = true;
        }

        const wantFont = box.isVar ? italicFont : normalFont;
        if (wantFont !== activeFont) {
          ctx.font = wantFont;
          activeFont = wantFont;
        }
        const gx = cx + box.x0 * z;
        // Neutralize underlying white/dark glyph AA strictly through the glyph stencil (zero opaque box!)
        ctx.globalAlpha = 0.68;
        ctx.fillStyle = pal.bg;
        ctx.fillText(box.sym, gx, cy);
        ctx.globalAlpha = 1;
        ctx.fillStyle = pal.mint;
        ctx.fillText(box.sym, gx, cy);
      }
    }
  }

  _drawPinConnector(ctx, conn, uiState, pal) {
    ctx.save();
    const isErr = conn.status === 'error';
    const isHighlighted =
      uiState.selectedNodeId === conn.toId ||
      uiState.selectedNodeId === conn.fromId ||
      uiState.hoveredNodeId === conn.toId ||
      uiState.hoveredStubTargetId === conn.toId;

    ctx.beginPath();
    ctx.moveTo(conn.x1, conn.y1);
    if (conn.orient === 'horizontal') {
      const midX = (conn.x1 + conn.x2) * 0.5;
      ctx.bezierCurveTo(midX, conn.y1, midX, conn.y2, conn.x2, conn.y2);
    } else {
      const midY = (conn.y1 + conn.y2) * 0.5;
      ctx.bezierCurveTo(conn.x1, midY, conn.x2, midY, conn.x2, conn.y2);
    }
    ctx.setLineDash([3.5, 3]);
    const connColor = isErr
      ? pal.error
      : conn.status === 'open'
        ? pal.amber
        : isHighlighted
          ? pal.mint
          : pal.pinLine;
    ctx.strokeStyle = connColor;
    ctx.lineWidth = isHighlighted ? 1.45 : 1.15;
    ctx.stroke();
    ctx.setLineDash([]);

    ctx.beginPath();
    ctx.arc(conn.x2, conn.y2, 2.2, 0, Math.PI * 2);
    ctx.fillStyle = connColor;
    ctx.fill();
    ctx.restore();
  }

  _drawLemmaArc(ctx, arc, z, uiState, pal) {
    ctx.save();
    const targetNodeId = arc.resolvedToNodeId || arc.toNodeId;
    const isHighlighted = Boolean(
      uiState && (
        uiState.selectedNodeId === targetNodeId ||
        uiState.hoveredNodeId === targetNodeId ||
        uiState.selectedNodeId === arc.toNodeId ||
        uiState.hoveredNodeId === arc.toNodeId ||
        uiState.selectedTreeIds?.has(arc.fromTreeId) ||
        uiState.hoveredCapPortTreeId === arc.fromTreeId ||
        (arc.fromRootId && (uiState.selectedNodeId === arc.fromRootId || uiState.hoveredNodeId === arc.fromRootId))
      ),
    );
    const stroke = isHighlighted ? pal.mint : pal.lemmaLine;

    ctx.beginPath();
    ctx.moveTo(arc.x1, arc.y1);
    if (Number.isFinite(arc.cp1x)) {
      ctx.bezierCurveTo(arc.cp1x, arc.cp1y, arc.cp2x, arc.cp2y, arc.x2, arc.y2);
    } else {
      const midX = (arc.x1 + arc.x2) * 0.5;
      ctx.bezierCurveTo(midX, arc.y1, midX, arc.y2, arc.x2, arc.y2);
    }
    ctx.setLineDash([4, 3.5]);
    ctx.strokeStyle = stroke;
    if (isHighlighted) ctx.globalAlpha = 0.88;
    ctx.lineWidth = (isHighlighted ? 1.5 : 1.15) / clamp(z, 0.5, 1.15);
    ctx.stroke();
    ctx.setLineDash([]);

    ctx.beginPath();
    ctx.arc(arc.x2, arc.y2, isHighlighted ? 2.5 : 2.0, 0, Math.PI * 2);
    ctx.fillStyle = stroke;
    ctx.fill();
    ctx.restore();
  }

  _drawMetaArc(ctx, ml, z, uiState, pal) {
    ctx.save();
    const fromId = ml.resolvedFromId || ml.fromNode;
    const toId = ml.resolvedToId || ml.toNode;
    const isHighlighted = Boolean(
      uiState && (
        uiState.hoveredSymbol === ml.metaVar ||
        uiState.selectedNodeId === fromId ||
        uiState.selectedNodeId === toId ||
        uiState.hoveredNodeId === fromId ||
        uiState.hoveredNodeId === toId
      ),
    );
    const stroke = isHighlighted ? pal.mint : pal.metaLine;

    ctx.beginPath();
    ctx.moveTo(ml.x1, ml.y1);
    if (Number.isFinite(ml.cp1x)) {
      ctx.bezierCurveTo(ml.cp1x, ml.cp1y, ml.cp2x, ml.cp2y, ml.x2, ml.y2);
    } else {
      const midX = (ml.x1 + ml.x2) * 0.5;
      ctx.bezierCurveTo(midX, ml.y1 - 10, midX, ml.y2 - 10, ml.x2, ml.y2);
    }
    ctx.setLineDash([2.5, 3]);
    ctx.strokeStyle = stroke;
    ctx.lineWidth = (isHighlighted ? 1.45 : 1.15) / clamp(z, 0.5, 1.15);
    ctx.stroke();
    ctx.setLineDash([]);

    const dotR = isHighlighted ? 2.3 : 1.85;
    ctx.fillStyle = stroke;
    ctx.beginPath();
    ctx.arc(ml.x1, ml.y1, dotR, 0, Math.PI * 2);
    ctx.fill();
    ctx.beginPath();
    ctx.arc(ml.x2, ml.y2, dotR, 0, Math.PI * 2);
    ctx.fill();
    ctx.restore();
  }

  _drawNoteFallback(ctx, nt, z, uiState, pal) {
    ctx.save();
    if (isNoteFollowingActiveDrag(nt, uiState)) {
      ctx.globalAlpha = 0.42;
    }
    const isNoteSelected = Boolean(!nt.resolvedAnchorId && uiState.selectedNoteIds?.has(nt.id));
    const vis = this._getNoteVisualPos(nt, uiState);
    ctx.beginPath();
    ctx.roundRect(vis.x, vis.y, nt.w, nt.h, 10);
    ctx.fillStyle = pal.captionBg;
    ctx.fill();
    ctx.strokeStyle = isNoteSelected ? pal.mint : pal.captionBorder;
    ctx.lineWidth = isNoteSelected ? 1.5 / Math.max(0.15, z) : 1;
    ctx.stroke();
    ctx.restore();
  }

  _truncateNoteGoal(goal, maxChars = 20) {
    const clean = String(goal || '⊤').replace(/\s+/g, ' ').trim();
    return clean.length > maxChars ? `${clean.slice(0, maxChars - 1)}…` : clean;
  }

  _syncVirtualizedNotes(notesInView, camera, uiState, hasSequents = false) {
    const z = camera.zoom;
    const typo = getTypographyMetrics();
    const zKey = `${z.toFixed(3)}|${typo.scale.toFixed(3)}`;

    // Sync Flat Modern Whiteboard Notes at native screen-space font scale
    const noteSet = this._noteIdSetScratch;
    noteSet.clear();
    for (let i = 0; i < notesInView.length; i++) {
      noteSet.add(notesInView[i].id);
    }
    for (const [id, el] of this.mountedNotes.entries()) {
      if (!noteSet.has(id)) {
        if (typeof document !== 'undefined' && el.contains(document.activeElement)) {
          document.activeElement.blur?.();
        }
        el.remove();
        this.mountedNotes.delete(id);
      }
    }
    const noteZ = z.toFixed(4);
    const noteScale = (z * typo.scale).toFixed(4);
    const supportsFieldSizing = typeof CSS !== 'undefined' && CSS.supports?.('field-sizing', 'content');

    for (const nt of notesInView) {
      let el = this.mountedNotes.get(nt.id);
      const color = normalizeNoteColor(nt.color);
      const readOnly = Boolean(this.notesReadOnly);
      const anchorSig = `${nt.resolvedAnchorId || ''}|${nt.resolvedAnchorGoal || ''}|${hasSequents ? '1' : '0'}`;

      if (!el) {
        el = document.createElement('div');
        el.className = 'v-board-note';
        el.dataset.noteId = nt.id;
        el.dataset.color = color;
        const swatchesHtml = NOTE_COLOR_OPTIONS.map(({ id: cid, label }) => (
          `<button type="button" class="v-note-swatch" data-action="set-note-color" data-note-id="${escapeHTML(nt.id)}" data-note-color="${cid}" aria-pressed="${String(color === cid)}" aria-label="${label}" title="${label}"></button>`
        )).join('');
        el.innerHTML = `
          <div class="v-note-head" title="Drag to move note">
            <div class="v-note-conn">
              <button type="button" class="v-note-port" data-note-port="${escapeHTML(nt.id)}">
                <svg class="v-note-port-svg" viewBox="0 0 16 16" aria-hidden="true">
                  <circle class="v-note-port-halo" cx="8" cy="8" r="6.5"></circle>
                  <circle class="v-note-port-ring" cx="8" cy="8" r="3.25"></circle>
                </svg>
              </button>
              <button type="button" class="v-note-target" data-note-target="${escapeHTML(nt.id)}" hidden>
                <span class="visually-hidden">Anchored to </span><span class="v-note-target-text"></span>
              </button>
            </div>
            <span class="v-note-grip" aria-hidden="true"></span>
            <button type="button" class="v-note-del" data-action="del-note" data-note-id="${escapeHTML(nt.id)}" aria-label="Delete note" title="Delete note">×</button>
          </div>
          <textarea class="v-note-body" data-note-id="${escapeHTML(nt.id)}" rows="2" placeholder="Write comment…" aria-label="Whiteboard note" spellcheck="false"></textarea>
          <div class="v-note-foot">
            <div class="v-note-swatches" role="group" aria-label="Note color">${swatchesHtml}</div>
          </div>
        `;
        const bodyEl = el.querySelector('.v-note-body');
        if (bodyEl) bodyEl.value = nt.body ?? '';
        el.dataset.contentSig = `${color}|${nt.body ?? ''}`;
        this.domOverlay.appendChild(el);
        this.mountedNotes.set(nt.id, el);
      } else {
        const contentSig = `${color}|${nt.body ?? ''}`;
        if (el.dataset.color !== color) {
          el.dataset.color = color;
          el.querySelectorAll('.v-note-swatch').forEach((sw) => {
            sw.setAttribute('aria-pressed', String(sw.dataset.noteColor === color));
          });
        }
        if (el.dataset.contentSig !== contentSig && !el.contains(document.activeElement)) {
          el.dataset.contentSig = contentSig;
          const bodyEl = el.querySelector('.v-note-body');
          if (bodyEl && bodyEl.value !== (nt.body ?? '')) {
            bodyEl.value = nt.body ?? '';
            if (!supportsFieldSizing) {
              bodyEl.style.height = 'auto';
              bodyEl.style.height = `${bodyEl.scrollHeight}px`;
            }
          }
        }
      }

      if (el.dataset.readonly !== (readOnly ? '1' : '0')) {
        el.dataset.readonly = readOnly ? '1' : '0';
        const bodyEl = el.querySelector('.v-note-body');
        if (bodyEl) bodyEl.readOnly = readOnly;
        const delEl = el.querySelector('.v-note-del');
        if (delEl) delEl.hidden = readOnly;
        const footEl = el.querySelector('.v-note-foot');
        if (footEl) footEl.hidden = readOnly;
        const portEl = el.querySelector('.v-note-port');
        if (portEl) portEl.disabled = readOnly;
      }

      if (el.dataset.anchorSig !== anchorSig) {
        el.dataset.anchorSig = anchorSig;
        const connEl = el.querySelector('.v-note-conn');
        const targetBtn = el.querySelector('.v-note-target');
        const targetTxtEl = el.querySelector('.v-note-target-text');
        const portBtn = el.querySelector('.v-note-port');
        const bodyEl = el.querySelector('.v-note-body');
        if (connEl && targetBtn && targetTxtEl && portBtn) {
          if (nt.resolvedAnchorId) {
            const shortGoal = this._truncateNoteGoal(nt.resolvedAnchorGoal, 19);
            connEl.hidden = false;
            connEl.classList.add('is-anchored');
            targetBtn.hidden = false;
            targetBtn.title = 'Click to inspect anchored sequent · Drag to move note';
            targetTxtEl.textContent = `⊢ ${shortGoal}`;
            portBtn.classList.add('is-anchored');
            portBtn.setAttribute('aria-label', `Re-anchor note from ⊢ ${shortGoal}`);
            portBtn.title = 'Drag ● onto another sequent to re-anchor';
            if (bodyEl) {
              bodyEl.setAttribute('aria-label', `Note for ⊢ ${this._truncateNoteGoal(nt.resolvedAnchorGoal, 32)}`);
            }
          } else {
            connEl.hidden = false;
            connEl.classList.remove('is-anchored');
            targetBtn.hidden = true;
            targetBtn.title = '';
            targetTxtEl.textContent = '';
            portBtn.classList.remove('is-anchored');
            portBtn.setAttribute(
              'aria-label',
              hasSequents ? 'Anchor note to sequent' : 'Unconnected note',
            );
            portBtn.title = hasSequents
              ? 'Drag ○ onto any sequent to anchor note'
              : 'Unconnected note — add a theorem to anchor';
            if (bodyEl) bodyEl.setAttribute('aria-label', 'Whiteboard note');
          }
        }
      }

      el.classList.toggle('is-selected', Boolean(!nt.resolvedAnchorId && uiState.selectedNoteIds?.has(nt.id)));
      el.classList.toggle('is-port-dragging', uiState.activeNoteAnchorDrag?.noteId === nt.id);
      el.classList.toggle('is-following-drag', isNoteFollowingActiveDrag(nt, uiState));

      if (el.dataset.zKey !== zKey) {
        el.dataset.zKey = zKey;
        el.style.setProperty('--note-z', noteZ);
        el.style.setProperty('--note-scale', noteScale);
        el.style.width = `${(nt.w * z).toFixed(2)}px`;
        if (!supportsFieldSizing) {
          const bodyEl = el.querySelector('.v-note-body');
          if (bodyEl) {
            bodyEl.style.height = 'auto';
            bodyEl.style.height = `${bodyEl.scrollHeight}px`;
          }
        }
      }
      const vis = this._getNoteVisualPos(nt, uiState);
      const p = this._worldToScreenScratch(vis.x, vis.y, camera);
      const posKey = `${p.x.toFixed(2)},${p.y.toFixed(2)}`;
      if (el.dataset.posKey !== posKey) {
        el.dataset.posKey = posKey;
        el.style.transform = `translate(${p.x.toFixed(2)}px, ${p.y.toFixed(2)}px)`;
      }
    }
  }

  _paintMinimapBaseBars(bctx, scene, mw, mh, transform, uiState, pal) {
    const { scale, cx, cy } = transform;
    bctx.fillStyle = pal.miniBg;
    bctx.fillRect(0, 0, mw, mh);

    const halfMw = mw * 0.5;
    const halfMh = mh * 0.5;
    const barH = Math.max(1.2, this.dpr);
    const selNodeId = uiState.selectedNodeId;
    const selTreeIds = uiState.selectedTreeIds;
    const hasSelTrees = Boolean(selTreeIds && selTreeIds.size > 0);

    bctx.fillStyle = pal.miniNode;
    bctx.beginPath();
    let hasStandard = false;
    const openIdxs = [];
    const mintIdxs = [];
    const errIdxs = [];

    for (let i = 0; i < scene.bars.length; i++) {
      const bar = scene.bars[i];
      if (bar.hasError) {
        errIdxs.push(i);
      } else if (bar.status === 'open') {
        openIdxs.push(i);
      } else if (bar.nodeId === selNodeId || (hasSelTrees && selTreeIds.has(bar.treeId))) {
        mintIdxs.push(i);
      } else {
        bctx.rect((bar.x1 - cx) * scale + halfMw, (bar.y - cy) * scale + halfMh, Math.max(2, (bar.x2 - bar.x1) * scale), barH);
        hasStandard = true;
      }
    }
    if (hasStandard) bctx.fill();

    const fillIndexedBars = (idxs, color) => {
      if (idxs.length === 0) return;
      bctx.fillStyle = color;
      bctx.beginPath();
      for (let k = 0; k < idxs.length; k++) {
        const bar = scene.bars[idxs[k]];
        bctx.rect((bar.x1 - cx) * scale + halfMw, (bar.y - cy) * scale + halfMh, Math.max(2, (bar.x2 - bar.x1) * scale), barH);
      }
      bctx.fill();
    };
    fillIndexedBars(mintIdxs, pal.mint);
    fillIndexedBars(openIdxs, pal.amber);
    fillIndexedBars(errIdxs, pal.error);
  }

  _ensureMinimapBaseLayer(scene, mw, mh, uiState, pal) {
    const selTreesKey = uiState.selectedTreeIds?.size > 0
      ? [...uiState.selectedTreeIds].sort().join(',')
      : '';
    const baseKey = `${scene.layoutId || 0}|${scene.bars.length}|${mw}|${mh}|${this.dpr}|${uiState.theme || 'dark'}|${uiState.selectedNodeId || ''}|${selTreesKey}`;
    if (this._minimapBaseKey === baseKey && this._minimapBaseCanvas && this._minimapBaseTransform) {
      return this._minimapBaseTransform;
    }

    const b = scene.bounds;
    const worldW = Math.max(400, b.maxX - b.minX + 200);
    const worldH = Math.max(260, b.maxY - b.minY + 200);
    const scale = Math.min(mw / worldW, mh / worldH);
    const transform = { scale, cx: (b.minX + b.maxX) * 0.5, cy: (b.minY + b.maxY) * 0.5, mw, mh };

    if (!this._minimapBaseCanvas && typeof document !== 'undefined') {
      this._minimapBaseCanvas = document.createElement('canvas');
      this._minimapBaseCtx = this._minimapBaseCanvas.getContext('2d', { alpha: false });
    }
    const bCanvas = this._minimapBaseCanvas;
    const bctx = this._minimapBaseCtx;
    if (!bCanvas || !bctx) {
      return transform;
    }

    if (bCanvas.width !== mw || bCanvas.height !== mh) {
      bCanvas.width = mw;
      bCanvas.height = mh;
    }
    this._paintMinimapBaseBars(bctx, scene, mw, mh, transform, uiState, pal);
    this._minimapBaseKey = baseKey;
    this._minimapBaseTransform = transform;
    return transform;
  }

  _renderMinimap(scene, viewBox, uiState, pal) {
    const mctx = this.miniCtx;
    const mw = this.minimapCanvas.width;
    const mh = this.minimapCanvas.height;
    if (mw === 0 || mh === 0) return;

    mctx.save();
    const transform = this._ensureMinimapBaseLayer(scene, mw, mh, uiState, pal);
    const { scale, cx, cy } = transform;
    const toMiniX = (wx) => (wx - cx) * scale + mw * 0.5;
    const toMiniY = (wy) => (wy - cy) * scale + mh * 0.5;
    this.minimapTransform = transform;

    if (this._minimapBaseCanvas && this._minimapBaseKey) {
      mctx.drawImage(this._minimapBaseCanvas, 0, 0);
    } else {
      this._paintMinimapBaseBars(mctx, scene, mw, mh, transform, uiState, pal);
    }

    // Draw whiteboard notes in minimap
    if (scene.notes && scene.notes.length > 0) {
      for (let i = 0; i < scene.notes.length; i++) {
        const nt = scene.notes[i];
        const vis = this._getNoteVisualPos(nt, uiState);
        const isSelNote = Boolean(!nt.resolvedAnchorId && uiState.selectedNoteIds?.has(nt.id));
        mctx.fillStyle = isSelNote
          ? pal.mint
          : this._noteAccentColor(nt.color, pal, { forMinimap: true });
        mctx.globalAlpha = isSelNote ? 0.9 : 0.55;
        mctx.fillRect(
          toMiniX(vis.x),
          toMiniY(vis.y),
          Math.max(3, nt.w * scale),
          Math.max(2.5, nt.h * scale)
        );
      }
      mctx.globalAlpha = 1;
    }

    // Active viewport box
    const vx = toMiniX(viewBox.minX);
    const vy = toMiniY(viewBox.minY);
    const vw = (viewBox.maxX - viewBox.minX) * scale;
    const vh = (viewBox.maxY - viewBox.minY) * scale;
    mctx.strokeStyle = pal.mint;
    mctx.lineWidth = Math.max(1.25, this.dpr);
    mctx.strokeRect(vx, vy, vw, vh);

    mctx.restore();
  }
}
