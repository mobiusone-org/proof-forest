// Flat Modern `bussproofs.sty` Canvas2D + Virtualized Sequent DOM Renderer
// Combines crisp typographic proof trees (frameless sequents + 1px fraction bars)
// with R-Tree viewport culling and 3-tier LOD for locked 60-120 FPS at scale.

import { formatSequentHTML, escapeHTML, getTypographyMetrics, clamp, MATH_FAMILY_STR, RULE_FAMILY_STR } from './math.js';
import { computeNoteConnectorEndpoints, isNoteFollowingActiveDrag } from './layout.js';
import { NOTE_COLOR_OPTIONS, normalizeNoteColor } from './history.js';

const MATH_FAMILY = MATH_FAMILY_STR;
const RULE_FAMILY = RULE_FAMILY_STR;

const MAX_MOUNTED_DOM_NODES = 72;
const DOM_LOD_ZOOM_THRESHOLD = 0.50;
const SILHOUETTE_LOD_THRESHOLD = 0.28;

const PALETTES = {
  dark: {
    bg: '#090b0e',
    dot: 'rgba(255, 255, 255, 0.055)',
    ink: '#f3f5f8',
    inkCtx: '#9ca3af',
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

    this.mountedNodes = new Map(); // nodeId -> HTMLElement
    this.mountedNotes = new Map(); // noteId -> HTMLElement
    this.visibleScratch = [];
    this._connScratch = { x1: 0, y1: 0, x2: 0, y2: 0, orient: 'horizontal' };
    this.resizeEpoch = 0;

    this.stats = {
      lodTier: 'LOD-2',
      culledVisible: 0,
      mountedDom: 0,
    };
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

  render(scene, camera, uiState) {
    const ctx = this.ctx;
    const dpr = this.dpr;
    const z = camera.zoom;
    const pal = PALETTES[uiState.theme || 'dark'] || PALETTES.dark;

    ctx.save();
    ctx.scale(dpr, dpr);

    // 1. Matte Minimal Background + Subtle Dot Grid
    this._drawBackground(ctx, camera, pal);

    if (!scene) {
      for (const el of this.mountedNodes.values()) {
        el.remove();
      }
      this.mountedNodes.clear();
      for (const el of this.mountedNotes.values()) {
        if (typeof document !== 'undefined' && el.contains(document.activeElement)) {
          document.activeElement.blur?.();
        }
        el.remove();
      }
      this.mountedNotes.clear();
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

    // 2. Spatial R-Tree Viewport Culling
    const viewBox = this.getViewportWorldBox(camera, 100);
    this.visibleScratch.length = 0;
    scene.rtree.search(viewBox, this.visibleScratch);

    const noteConnsInView = [];
    const connsInView = [];
    const barsInView = [];
    const stubsInView = [];
    const capsInView = [];
    const nodesInView = [];
    const notesInView = [];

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

    ctx.save();
    ctx.translate(this.width * 0.5, this.height * 0.5);
    ctx.scale(z, z);
    ctx.translate(-camera.x, -camera.y);

    // 3. Optional Dependency & Metavariable Arcs (only when toggled on or hovering ?m)
    if (uiState.showLinks) {
      for (let i = 0; i < scene.lemmaArcs.length; i++) {
        this._drawLemmaArc(ctx, scene.lemmaArcs[i], z, uiState, pal);
      }
    }
    if (uiState.showLinks || (uiState.hoveredSymbol && uiState.hoveredSymbol.startsWith('?'))) {
      for (let i = 0; i < scene.metaArcs.length; i++) {
        this._drawMetaArc(ctx, scene.metaArcs[i], z, uiState, pal);
      }
    }

    // 3b. Board Multi-Selection Tree Enclosures (underneath derivation ink so math stays sharp)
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

    // 4. Detached-Pin & Sequent-Note Leader Lines + Reference Stubs
    for (let i = 0; i < noteConnsInView.length; i++) {
      this._drawNoteConnector(ctx, noteConnsInView[i], z, uiState, pal);
    }
    for (let i = 0; i < connsInView.length; i++) {
      this._drawPinConnector(ctx, connsInView[i], uiState, pal);
    }
    for (let i = 0; i < stubsInView.length; i++) {
      this._drawPremiseStub(ctx, stubsInView[i], z, uiState, pal);
    }

    // 5. `bussproofs.sty` Horizontal Inference Lines & Right Rule Labels
    for (let i = 0; i < barsInView.length; i++) {
      this._drawInferenceBar(ctx, barsInView[i], z, uiState, pal);
    }

    // 6. Theorem Captions Below Root Conclusions (+ Link Output Ports)
    for (let i = 0; i < capsInView.length; i++) {
      this._drawCaption(ctx, capsInView[i], z, uiState, pal);
    }

    // 7. Determine Virtualized DOM Candidate Set
    const useDomOverlay = z >= DOM_LOD_ZOOM_THRESHOLD;
    let lodLabel = 'LOD-2 SEQUENT DOM';
    if (z < SILHOUETTE_LOD_THRESHOLD) lodLabel = 'LOD-0 ARCHITECTURAL';
    else if (!useDomOverlay) lodLabel = 'LOD-1 VECTOR MATH';

    const domCandidateSet = new Set();
    if (useDomOverlay && nodesInView.length > 0) {
      if (nodesInView.length <= MAX_MOUNTED_DOM_NODES) {
        for (let i = 0; i < nodesInView.length; i++) domCandidateSet.add(nodesInView[i].id);
      } else {
        const sorted = nodesInView.slice().sort((a, b) => {
          const da = (a.cx - camera.x) ** 2 + (a.cy - camera.y) ** 2;
          const db = (b.cx - camera.x) ** 2 + (b.cy - camera.y) ** 2;
          return da - db;
        });
        for (let i = 0; i < MAX_MOUNTED_DOM_NODES; i++) {
          domCandidateSet.add(sorted[i].id);
        }
      }
    }

    // 8. Draw Node Highlights & LOD-0 Silhouettes in World Space
    const canvasTextQueue = [];
    for (let i = 0; i < nodesInView.length; i++) {
      const n = nodesInView[i];
      const hasDom = domCandidateSet.has(n.id);
      this._drawSequentNode(ctx, n, z, hasDom, uiState, pal, canvasTextQueue);
    }

    if (z < 0.25) {
      for (let i = 0; i < notesInView.length; i++) {
        this._drawNoteFallback(ctx, notesInView[i], z, uiState, pal);
      }
    }

    // Live Drag-to-Connect Lemma Wire or Note Anchor Wire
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

    // 8b. Draw Screen-Space Crisp Vector Labels & LOD-1 Sequents (avoids WebKit/Blink scaled-ctx glyph blur)
    this._drawScreenSpaceTypography(ctx, barsInView, stubsInView, capsInView, canvasTextQueue, scene.metaArcs, camera, uiState, pal);

    // 8c. Crisp 1px Screen-Space Rubber-Band Marquee Selection Box
    if (uiState.activeMarquee) {
      this._drawMarqueeBox(ctx, uiState.activeMarquee, camera, pal);
    }

    ctx.restore();

    // 9. Sync Virtualized Frameless Sequent DOM (keep notes interactive down to z >= 0.25,
    // and never virtualize-unmount an actively focused note while the user is editing it!)
    const domNotes = z >= 0.25 ? notesInView.slice() : [];
    if (uiState.focusedNoteId && scene.notesById?.has(uiState.focusedNoteId)) {
      const focusedNt = scene.notesById.get(uiState.focusedNoteId);
      if (focusedNt && !domNotes.includes(focusedNt)) {
        domNotes.push(focusedNt);
      }
    }
    this._syncVirtualizedDOM(
      nodesInView,
      domCandidateSet,
      domNotes,
      camera,
      uiState,
      scene.visibleNodes.length > 0,
    );

    // 10. Render Flat Minimal Minimap (skip work when collapsed or hidden in compact stage!)
    if (uiState.minimapOpen !== false && this.minimapVisible) {
      this._renderMinimap(scene, viewBox, uiState, pal);
    }

    this.stats.lodTier = lodLabel;
    this.stats.culledVisible = nodesInView.length;
    this.stats.mountedDom = this.mountedNodes.size + this.mountedNotes.size;
  }

  _drawBackground(ctx, camera, pal) {
    ctx.fillStyle = pal.bg;
    ctx.fillRect(0, 0, this.width, this.height);

    const z = camera.zoom;
    let step = 28;
    while (step * z < 18) step *= 2;
    while (step * z > 52) step *= 0.5;

    const spacing = step * z;
    const ox = ((this.width * 0.5 - camera.x * z) % spacing + spacing) % spacing;
    const oy = ((this.height * 0.5 - camera.y * z) % spacing + spacing) % spacing;

    ctx.fillStyle = pal.dot;
    for (let x = ox; x < this.width; x += spacing) {
      for (let y = oy; y < this.height; y += spacing) {
        ctx.fillRect(x, y, 1.25, 1.25);
      }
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

  _drawSequentNode(ctx, n, z, hasDom, uiState, pal, canvasTextQueue) {
    const isSelected = uiState.selectedNodeId === n.id;
    const isHovered = uiState.hoveredNodeId === n.id;
    const isDropTarget = uiState.connectTargetNodeId === n.id;
    const isNoteAnchorTarget = uiState.hoveredNoteAnchorNodeId === n.id;
    const isLineMatch = uiState.activeSourceLine > 0 && uiState.activeSourceLine === n.sourceLine;
    const isOpen = n.status === 'open';
    const hasError = Boolean(n.hasError);

    ctx.save();

    // LOD-0: Clean Flat Architectural Lines (< 0.28x zoom)
    if (z < SILHOUETTE_LOD_THRESHOLD) {
      ctx.fillStyle = hasError
        ? pal.error
        : isOpen
          ? pal.amber
          : (isSelected || n.isRoot)
            ? pal.mint
            : pal.miniNode;
      const barH = Math.max(2.5, 3.5 / Math.max(0.12, z));
      ctx.fillRect(n.x + 4, n.cy - barH * 0.5, Math.max(8, n.w - 8), barH);
      ctx.restore();
      return;
    }

    // Drop target highlight when dragging a theorem link onto an open `sorry` goal
    if (isDropTarget) {
      ctx.beginPath();
      ctx.roundRect(n.x - 5, n.y - 2, n.w + 10, n.h + 4, 6);
      ctx.fillStyle = pal.selectFill;
      ctx.fill();
      ctx.strokeStyle = pal.mint;
      ctx.lineWidth = 1.5 / Math.min(1.2, Math.max(0.5, z));
      ctx.stroke();
    } else if (hasError) {
      ctx.beginPath();
      ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
      ctx.fillStyle = pal.errorFill;
      ctx.fill();
    } else if (isSelected || isLineMatch || isNoteAnchorTarget) {
      ctx.beginPath();
      ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
      ctx.fillStyle = pal.selectFill;
      ctx.fill();
    } else if (isHovered) {
      ctx.beginPath();
      ctx.roundRect(n.x - 3, n.y, n.w + 6, n.h, 5);
      ctx.fillStyle = pal.hoverFill;
      ctx.fill();
    }

    // Small open-goal or kernel-error indicator dot to the left of conclusion
    if (hasError || isOpen) {
      const dotScale = clamp(getTypographyMetrics().scale / 1.25, 0.85, 1.45);
      ctx.beginPath();
      ctx.arc(n.x - 6.5 * dotScale, n.cy, 2.8 * dotScale, 0, Math.PI * 2);
      ctx.fillStyle = hasError ? pal.error : pal.amber;
      ctx.fill();
    }

    // Queue LOD-1 text for native screen-space rasterization so glyphs are never bitmap-scaled
    if (!hasDom) {
      canvasTextQueue.push(n);
    }

    ctx.restore();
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

  // Renders all Canvas text at exact screen-space pixel sizes (`fontSize * zoom` under `dpr`)
  // so zooming out and back in never triggers low-res glyph atlas caching in WebKit/Blink.
  _drawScreenSpaceTypography(ctx, barsInView, stubsInView, capsInView, canvasTextQueue, metaArcs, camera, uiState, pal) {
    const z = camera.zoom;
    const toScreen = (wx, wy) => this.worldToScreen(wx, wy, camera);

    const typo = getTypographyMetrics();

    ctx.save();
    ctx.textBaseline = 'middle';

    // 1. Right-hand `bussproofs` Inference Rule Names
    if (z >= 0.32) {
      const rulePx = (typo.rulePx * z).toFixed(2);
      ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      ctx.textAlign = 'left';

      for (let i = 0; i < barsInView.length; i++) {
        const bar = barsInView[i];
        if (!bar.ruleName) continue;
        const isOpen = bar.status === 'open';
        const isHoveredBar = Boolean(bar.canFold) && uiState.hoveredBarNodeId === bar.nodeId;
        ctx.fillStyle = bar.hasError
          ? pal.error
          : isOpen
            ? pal.amber
            : (bar.folded || isHoveredBar)
              ? pal.ruleFolded
              : pal.rule;
        const p = toScreen(bar.ruleX ?? (bar.x2 + 8), bar.y + 0.5);
        ctx.fillText(bar.ruleName, p.x, p.y);
      }

      // 2. Theorem Captions
      for (let i = 0; i < capsInView.length; i++) {
        const cap = capsInView[i];
        ctx.fillStyle = uiState.selectedTreeIds?.has(cap.treeId) ? pal.ink : pal.captionText;
        const p = toScreen(cap.textX ?? (cap.x + 20), cap.cy + 0.5);
        ctx.fillText(cap.text, p.x, p.y);
      }

      // 2b. Detached Premise Reference Stubs (`⊢ φ` above inference bar)
      if (stubsInView.length > 0) {
        const stubPx = (typo.stubPx * z).toFixed(2);
        const stubScale = clamp(typo.scale / 1.25, 0.85, 1.45);
        ctx.font = `${stubPx}px ${MATH_FAMILY}`;
        ctx.textAlign = 'center';
        for (let i = 0; i < stubsInView.length; i++) {
          const st = stubsInView[i];
          const isHighlighted =
            uiState.selectedNodeId === st.targetNodeId ||
            uiState.hoveredNodeId === st.targetNodeId ||
            uiState.hoveredStubTargetId === st.targetNodeId;
          ctx.fillStyle = st.status === 'error'
            ? pal.error
            : st.status === 'open'
              ? pal.amber
              : isHighlighted
                ? pal.mint
                : pal.inkCtx;
          const p = toScreen(st.cx + 4 * stubScale, st.cy + 0.5);
          ctx.fillText(st.text, p.x, p.y);
        }
        ctx.font = `500 ${rulePx}px ${RULE_FAMILY}`;
      }

      // 3. Coupled Metavariable Labels (when visible)
      if (z >= 0.45 && (uiState.showLinks || (uiState.hoveredSymbol && uiState.hoveredSymbol.startsWith('?')))) {
        ctx.textAlign = 'center';
        ctx.fillStyle = pal.mint;
        for (let i = 0; i < metaArcs.length; i++) {
          const ml = metaArcs[i];
          const midX = ml.labelX ?? ((ml.x1 + ml.x2) * 0.5);
          const midY = ml.labelY ?? (Math.min(ml.y1, ml.y2) - 24);
          const p = toScreen(midX, midY);
          ctx.fillText(ml.metaVar, p.x, p.y);
        }
      }
    }

    // 4. LOD-1 Mathematical Sequents
    if (canvasTextQueue.length > 0) {
      const mathPx = (typo.mathPx * z).toFixed(2);
      ctx.font = `${mathPx}px ${MATH_FAMILY}`;
      ctx.textAlign = 'center';
      for (let i = 0; i < canvasTextQueue.length; i++) {
        const n = canvasTextQueue[i];
        ctx.fillStyle = (n.hasError || n.status === 'error')
          ? pal.error
          : (n.status === 'open' ? pal.amber : pal.ink);
        const p = toScreen(n.cx, n.cy + 0.5);
        ctx.fillText(n.sequentText, p.x, p.y);
      }
    }

    ctx.restore();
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

  _syncVirtualizedDOM(nodesInView, domCandidateSet, notesInView, camera, uiState, hasSequents = false) {
    for (const [id, el] of this.mountedNodes.entries()) {
      if (!domCandidateSet.has(id)) {
        el.remove();
        this.mountedNodes.delete(id);
      }
    }

    const z = camera.zoom;
    const typo = getTypographyMetrics();
    const zKey = `${z.toFixed(3)}|${typo.scale.toFixed(3)}`;
    const fontPx = `${(typo.mathPx * z).toFixed(2)}px`;
    const linePx = `${(typo.nodeH * z).toFixed(2)}px`;

    for (let i = 0; i < nodesInView.length; i++) {
      const n = nodesInView[i];
      if (!domCandidateSet.has(n.id)) continue;

      let el = this.mountedNodes.get(n.id);
      const sig = `${n.sequentText}|${n.status}|${Boolean(n.hasError)}|${uiState.compactGamma}|${uiState.hoveredSymbol}`;

      if (!el) {
        el = document.createElement('div');
        el.className = 'v-sequent-row';
        el.dataset.nodeId = n.id;
        this.domOverlay.appendChild(el);
        this.mountedNodes.set(n.id, el);
      }

      if (el.dataset.sig !== sig) {
        el.dataset.sig = sig;
        const stateCls = n.hasError ? ' is-error' : (n.status === 'open' ? ' is-open' : '');
        el.className = `v-sequent-row${stateCls}`;
        el.innerHTML = formatSequentHTML(n, uiState.compactGamma, uiState.hoveredSymbol);
      }

      // Render glyphs at native screen-space font size (no CSS `scale()` bitmap stretching!)
      const sizeKey = `${n.w}|${n.h}|${zKey}`;
      if (el.dataset.sizeKey !== sizeKey) {
        el.dataset.sizeKey = sizeKey;
        el.style.width = `${(n.w * z).toFixed(2)}px`;
        el.style.height = `${(n.h * z).toFixed(2)}px`;
        el.style.fontSize = fontPx;
        el.style.lineHeight = linePx;
      }

      const { x: sx, y: sy } = this.worldToScreen(n.x, n.y, camera);
      const posKey = `${sx.toFixed(2)},${sy.toFixed(2)}`;
      if (el.dataset.posKey !== posKey) {
        el.dataset.posKey = posKey;
        el.style.transform = `translate(${sx.toFixed(2)}px, ${sy.toFixed(2)}px)`;
      }
    }

    // Sync Flat Modern Whiteboard Notes at native screen-space font scale
    const noteSet = new Set(notesInView.map((nt) => nt.id));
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
      const { x: sx, y: sy } = this.worldToScreen(vis.x, vis.y, camera);
      const posKey = `${sx.toFixed(2)},${sy.toFixed(2)}`;
      if (el.dataset.posKey !== posKey) {
        el.dataset.posKey = posKey;
        el.style.transform = `translate(${sx.toFixed(2)}px, ${sy.toFixed(2)}px)`;
      }
    }
  }

  _renderMinimap(scene, viewBox, uiState, pal) {
    const mctx = this.miniCtx;
    const mw = this.minimapCanvas.width;
    const mh = this.minimapCanvas.height;
    if (mw === 0 || mh === 0) return;

    mctx.save();
    mctx.clearRect(0, 0, mw, mh);
    mctx.fillStyle = pal.miniBg;
    mctx.fillRect(0, 0, mw, mh);

    const b = scene.bounds;
    const worldW = Math.max(400, b.maxX - b.minX + 200);
    const worldH = Math.max(260, b.maxY - b.minY + 200);
    const scale = Math.min(mw / worldW, mh / worldH);
    const cx = (b.minX + b.maxX) * 0.5;
    const cy = (b.minY + b.maxY) * 0.5;

    const toMiniX = (wx) => (wx - cx) * scale + mw * 0.5;
    const toMiniY = (wy) => (wy - cy) * scale + mh * 0.5;
    this.minimapTransform = { scale, cx, cy, mw, mh };

    // Draw inference bars in minimap for true `bussproofs` silhouette
    for (let i = 0; i < scene.bars.length; i++) {
      const bar = scene.bars[i];
      mctx.fillStyle = bar.hasError
        ? pal.error
        : bar.status === 'open'
          ? pal.amber
          : (bar.nodeId === uiState.selectedNodeId || uiState.selectedTreeIds?.has(bar.treeId))
            ? pal.mint
            : pal.miniNode;
      const x = toMiniX(bar.x1);
      const y = toMiniY(bar.y);
      const w = Math.max(2, (bar.x2 - bar.x1) * scale);
      mctx.fillRect(x, y, w, Math.max(1.2, this.dpr));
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
