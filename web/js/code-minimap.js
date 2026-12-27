// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Zero-Dependency Direct-Window High-DPI Code Minimap
// Renders only the ~180–260 visible lines from packed `Uint32Array` micro-runs directly onto a single
// opaque Canvas2D surface (0 offscreen IOSurface allocations, 0 layout reflow reads during scroll/drag,
// rAF-coalesced painting & pointer scrubbing, <0.1ms per scroll frame even on 10,000+ line files).

import { clamp } from './math.js';

const MAX_RENDER_COLS = 76;
const MIN_SLIDER_HEIGHT_CSS = 20;
const BASE_ROW_PITCH_CSS = 2.8;
const BASE_BAR_HEIGHT_CSS = 1.6;
const BASE_CHAR_WIDTH_CSS = 1.15;
const PAD_BLOCK_CSS = 6;
const STRIP_X_CSS = 1.5;
const STRIP_W_CSS = 2.25;
const CODE_X_CSS = 6.5;
const RAIL_W_CSS = 3.5;

// Color bucket indices (0 = plain identifier/text, 1..10 = SYNTAX_KINDS)
const COLOR_KIND_TO_INDEX = Object.freeze({
  default: 0,
  comment: 1,
  string: 2,
  attribute: 3,
  keyword: 4,
  'decl-name': 5,
  tactic: 6,
  hole: 7,
  type: 8,
  operator: 9,
  number: 10,
});

const BUCKET_COUNT = 11;

const MINIMAP_PALETTES = Object.freeze({
  dark: Object.freeze({
    bg: '#0c0e12',
    railBg: 'rgba(255, 255, 255, 0.022)',
    buckets: Object.freeze([
      'rgba(203, 213, 225, 0.54)', // 0: default identifier
      'rgba(107, 118, 132, 0.60)', // 1: comment
      'rgba(134, 239, 172, 0.78)', // 2: string
      'rgba(167, 139, 250, 0.80)', // 3: attribute
      'rgba(192, 132, 252, 0.86)', // 4: keyword
      'rgba(96, 165, 250, 0.90)',  // 5: decl-name
      'rgba(56, 189, 248, 0.84)',  // 6: tactic
      '#eab308',                   // 7: hole (sorry)
      'rgba(45, 212, 191, 0.82)',  // 8: type
      'rgba(148, 163, 184, 0.60)', // 9: operator
      'rgba(251, 146, 60, 0.84)',  // 10: number
    ]),
    proven: '#18e299',
    provenBand: 'rgba(24, 226, 153, 0.10)',
    provenStripIdle: 'rgba(24, 226, 153, 0.40)',
    axiomatic: '#c084fc',
    axiomaticBand: 'rgba(192, 132, 252, 0.11)',
    axiomaticStripIdle: 'rgba(192, 132, 252, 0.44)',
    open: '#eab308',
    openBand: 'rgba(234, 179, 8, 0.12)',
    openStripIdle: 'rgba(234, 179, 8, 0.68)',
    error: '#f87171',
    errorBand: 'rgba(248, 113, 113, 0.13)',
    errorStripIdle: 'rgba(248, 113, 113, 0.78)',
    sky: '#38bdf8',
    activeLine: 'rgba(255, 255, 255, 0.24)',
    hoverLine: 'rgba(255, 255, 255, 0.075)',
    sliderFill: 'rgba(255, 255, 255, 0.06)',
    sliderFillHover: 'rgba(255, 255, 255, 0.095)',
    sliderFillDrag: 'rgba(24, 226, 153, 0.11)',
    sliderStroke: 'rgba(255, 255, 255, 0.16)',
    sliderStrokeHover: 'rgba(255, 255, 255, 0.28)',
    sliderStrokeDrag: 'rgba(24, 226, 153, 0.60)',
  }),
  light: Object.freeze({
    bg: '#f8fafc',
    railBg: 'rgba(15, 23, 42, 0.026)',
    buckets: Object.freeze([
      'rgba(51, 65, 85, 0.52)',    // 0: default identifier
      'rgba(100, 116, 139, 0.58)', // 1: comment
      'rgba(21, 128, 61, 0.76)',   // 2: string
      'rgba(109, 40, 217, 0.78)',  // 3: attribute
      'rgba(126, 34, 206, 0.84)',  // 4: keyword
      'rgba(29, 78, 216, 0.88)',   // 5: decl-name
      'rgba(3, 105, 161, 0.82)',   // 6: tactic
      '#b45309',                   // 7: hole (sorry)
      'rgba(15, 118, 110, 0.80)',  // 8: type
      'rgba(71, 85, 105, 0.58)',   // 9: operator
      'rgba(194, 65, 12, 0.82)',   // 10: number
    ]),
    proven: '#047857',
    provenBand: 'rgba(4, 120, 87, 0.085)',
    provenStripIdle: 'rgba(4, 120, 87, 0.36)',
    axiomatic: '#7e22ce',
    axiomaticBand: 'rgba(126, 34, 206, 0.095)',
    axiomaticStripIdle: 'rgba(126, 34, 206, 0.40)',
    open: '#b45309',
    openBand: 'rgba(180, 83, 9, 0.10)',
    openStripIdle: 'rgba(180, 83, 9, 0.64)',
    error: '#b91c1c',
    errorBand: 'rgba(185, 28, 28, 0.105)',
    errorStripIdle: 'rgba(185, 28, 28, 0.74)',
    sky: '#0369a1',
    activeLine: 'rgba(15, 23, 42, 0.20)',
    hoverLine: 'rgba(15, 23, 42, 0.065)',
    sliderFill: 'rgba(15, 23, 42, 0.052)',
    sliderFillHover: 'rgba(15, 23, 42, 0.085)',
    sliderFillDrag: 'rgba(4, 120, 87, 0.10)',
    sliderStroke: 'rgba(15, 23, 42, 0.15)',
    sliderStrokeHover: 'rgba(15, 23, 42, 0.27)',
    sliderStrokeDrag: 'rgba(4, 120, 87, 0.56)',
  }),
});

/**
 * Packs per-line syntax micro-runs into two compact `Uint32Array` buffers with zero per-token heap objects.
 * Each packed run uint32 encodes: `(colStart & 0xff) | ((colLen & 0xff) << 8) | ((colorIdx & 0x0f) << 16)`.
 */
export function buildMinimapLineRuns(src, lineStarts, tokens, maxCols = MAX_RENDER_COLS) {
  const totalLines = Math.max(1, lineStarts.length);
  const lineOffsets = new Uint32Array(totalLines + 1);
  const holeLines = new Set();
  const holeArr = [];
  const srcLen = src.length;
  const tokLen = Array.isArray(tokens) ? tokens.length : 0;

  let cap = Math.max(128, Math.min(totalLines * 6, 65536));
  let packed = new Uint32Array(cap);
  let runCount = 0;
  let tokIdx = 0;

  const pushRun = (colStart, colLen, colorIdx) => {
    if (colLen <= 0) return;
    if (runCount >= cap) {
      cap *= 2;
      const grown = new Uint32Array(cap);
      grown.set(packed);
      packed = grown;
    }
    packed[runCount++] =
      (colStart & 0xff) |
      ((Math.min(255, colLen) & 0xff) << 8) |
      ((colorIdx & 0x0f) << 16);
  };

  for (let ln = 0; ln < totalLines; ln++) {
    lineOffsets[ln] = runCount;
    const lineStart = lineStarts[ln];
    const rawEnd = ln + 1 < totalLines ? lineStarts[ln + 1] - 1 : srcLen;
    const lineEnd = rawEnd > lineStart && src.charCodeAt(rawEnd - 1) === 13 ? rawEnd - 1 : rawEnd;

    while (tokIdx < tokLen && tokens[tokIdx].end <= lineStart) {
      tokIdx++;
    }

    // Check for holes anywhere on the line (even past maxCols) so the overview rail never misses a `sorry`
    let scanTok = tokIdx;
    while (scanTok < tokLen && tokens[scanTok].start < lineEnd) {
      if (tokens[scanTok].kind === 'hole' && tokens[scanTok].end > lineStart) {
        const line1 = ln + 1;
        holeLines.add(line1);
        holeArr.push(line1);
        break;
      }
      scanTok++;
    }

    let col = 0;
    let p = lineStart;
    let curRunStart = -1;
    let curRunColor = 0;
    let localTokIdx = tokIdx;

    while (p < lineEnd && col < maxCols) {
      const ch = src.charCodeAt(p);
      if (ch === 32 || ch === 9) {
        if (curRunStart >= 0) {
          pushRun(curRunStart, col - curRunStart, curRunColor);
          curRunStart = -1;
        }
        col += ch === 9 ? (2 - (col & 1)) : 1;
        p++;
        continue;
      }

      while (localTokIdx < tokLen && tokens[localTokIdx].end <= p) {
        localTokIdx++;
      }
      let colorIdx = 0;
      if (localTokIdx < tokLen) {
        const tok = tokens[localTokIdx];
        if (tok.start <= p && tok.end > p) {
          colorIdx = COLOR_KIND_TO_INDEX[tok.kind] ?? 0;
        }
      }

      if (curRunStart < 0) {
        curRunStart = col;
        curRunColor = colorIdx;
      } else if (curRunColor !== colorIdx) {
        pushRun(curRunStart, col - curRunStart, curRunColor);
        curRunStart = col;
        curRunColor = colorIdx;
      }

      // Surrogate pair advances 2 UTF-16 code units for 1 monospace column
      if (ch >= 0xd800 && ch <= 0xdbff && p + 1 < lineEnd) {
        p += 2;
      } else {
        p += 1;
      }
      col += 1;
    }

    if (curRunStart >= 0) {
      pushRun(curRunStart, Math.min(maxCols, col) - curRunStart, curRunColor);
    }
  }

  lineOffsets[totalLines] = runCount;
  return {
    totalLines,
    lineOffsets,
    packedRuns: packed.subarray(0, runCount),
    holeLines,
    holeLineList: Uint32Array.from(holeArr),
  };
}

/**
 * Pure proportional minimap geometry calculation shared by rendering and pointer scrubbing.
 */
export function computeMinimapViewportMetrics({
  totalLines,
  cssH,
  uiScale = 1,
  scrollTop = 0,
  clientHeight = 240,
  scrollHeight = 240,
}) {
  const safeH = Math.max(1, cssH);
  const safeScale = clamp(uiScale || 1, 0.75, 1.75);
  const rowPitch = Math.round(BASE_ROW_PITCH_CSS * safeScale * 2) * 0.5;
  const barHeight = Math.max(1.1, BASE_BAR_HEIGHT_CSS * safeScale);
  const charWidth = Math.max(0.9, BASE_CHAR_WIDTH_CSS * safeScale);
  const padBlock = Math.round(PAD_BLOCK_CSS * safeScale);

  const lines = Math.max(1, totalLines || 1);
  const docMiniH = padBlock * 2 + lines * rowPitch;
  const viewH = Math.max(1, clientHeight || 1);
  const scrollH = Math.max(viewH, scrollHeight || viewH);
  const maxEditorScroll = Math.max(0, scrollH - viewH);
  const scrollRatio = maxEditorScroll > 0 ? clamp(scrollTop / maxEditorScroll, 0, 1) : 0;

  const fitsCompletely = docMiniH <= safeH;
  const maxMiniScroll = fitsCompletely ? 0 : (docMiniH - safeH);
  const miniScrollTop = scrollRatio * maxMiniScroll;

  const trackH = fitsCompletely ? Math.max(1, Math.min(safeH, docMiniH)) : safeH;
  const minSlider = Math.min(MIN_SLIDER_HEIGHT_CSS * safeScale, trackH);
  const rawSliderH = maxEditorScroll <= 0
    ? trackH
    : (viewH / scrollH) * (fitsCompletely ? trackH : docMiniH);
  const sliderH = clamp(rawSliderH, minSlider, trackH);
  const sliderTravel = Math.max(0, trackH - sliderH);
  const sliderY = scrollRatio * sliderTravel;

  return {
    rowPitch,
    barHeight,
    charWidth,
    padBlock,
    docMiniH,
    maxEditorScroll,
    scrollRatio,
    fitsCompletely,
    miniScrollTop,
    trackH,
    sliderH,
    sliderTravel,
    sliderY,
  };
}

export class CodeMinimap {
  constructor({
    containerEl,
    canvasEl,
    tipEl,
    tipDotEl,
    tipTextEl,
    tipLineEl,
    textarea,
    getSourceData,
    getEditorMetrics,
    onRequestScrollTop,
    onFocusLine,
  }) {
    this.containerEl = containerEl;
    this.canvasEl = canvasEl;
    this.ctx = canvasEl ? canvasEl.getContext('2d', { alpha: false }) : null;
    this.tipEl = tipEl;
    this.tipDotEl = tipDotEl;
    this.tipTextEl = tipTextEl;
    this.tipLineEl = tipLineEl;
    this.textarea = textarea;

    this.getSourceData = getSourceData;
    this.getEditorMetrics = getEditorMetrics || null;
    this.onRequestScrollTop = onRequestScrollTop || (() => {});
    this.onFocusLine = onFocusLine || null;

    this.theme = 'dark';
    this.uiScale = 1;
    this.cssW = 0;
    this.cssH = 0;
    this.dpr = 1;

    this._canvasTop = 0;
    this._runsDirty = true;
    this._cachedRuns = null;
    this._lastRunsSrc = null;
    this._lastRunsProfileId = '';
    this._diagByLine = new Map();
    this._warnLines = [];
    this._errLines = [];
    this._diagSummarySig = '';

    this._bucketScratch = Array.from({ length: BUCKET_COUNT }, () => []);
    this._railRowStamp = new Int32Array(0);
    this._railStampSeq = 1;

    this._renderRafId = 0;
    this._dragRafId = 0;
    this._hasPendingDragTop = false;
    this._pendingDragTop = 0;

    this._pointerInside = false;
    this._hoverSlider = false;
    this._hoverLine = 0;
    this._hoverY = 0;
    this._dragging = false;
    this._dragStartedInsideSlider = false;
    this._dragPointerId = -1;
    this._dragStartY = 0;
    this._dragGrabOffset = 0;
    this._dragMoved = false;
    this._lastMetrics = null;

    this._bindEvents();
  }

  setTheme(theme) {
    const next = theme === 'light' ? 'light' : 'dark';
    if (this.theme === next) return;
    this.theme = next;
    // Paint synchronously so View Transition snapshots capture the new theme palette in the exact same frame
    this.renderImmediate();
  }

  setUiScale(uiScale) {
    const next = clamp(Number(uiScale) || 1, 0.75, 1.75);
    if (Math.abs(next - this.uiScale) < 0.001) return;
    this.uiScale = next;
    this.render();
  }

  markDocumentDirty() {
    this._runsDirty = true;
  }

  markDecorationsDirty() {
    this._diagSummarySig = '';
  }

  isEffectivelyVisible() {
    if (!this.containerEl || !this.canvasEl) return false;
    return this.cssW > 4 && this.cssH > 4;
  }

  getRenderedWidth() {
    if (!this.containerEl) return 0;
    return this.containerEl.offsetWidth || 0;
  }

  _refreshCanvasOffset() {
    if (!this.canvasEl) return;
    this._canvasTop = this.canvasEl.getBoundingClientRect().top;
  }

  syncViewportSize() {
    if (!this.containerEl || !this.canvasEl) return false;

    const rect = this.canvasEl.getBoundingClientRect();
    this._canvasTop = rect.top;
    const nextCssW = Math.round(rect.width);
    const nextCssH = Math.round(rect.height);
    const nextDpr = clamp(
      typeof window !== 'undefined' ? (window.devicePixelRatio || 1) : 1,
      1,
      3,
    );

    const visNow = nextCssW > 4 && nextCssH > 4;
    if (!visNow) {
      const hadSize = this.cssW > 0 || this.cssH > 0;
      this.cssW = 0;
      this.cssH = 0;
      this._pointerInside = false;
      this._hoverSlider = false;
      this._hoverLine = 0;
      this._hideTooltip();
      return hadSize;
    }

    const bufW = Math.max(1, Math.round(nextCssW * nextDpr));
    const bufH = Math.max(1, Math.round(nextCssH * nextDpr));
    const sizeChanged =
      nextCssW !== this.cssW ||
      nextCssH !== this.cssH ||
      Math.abs(nextDpr - this.dpr) > 0.001 ||
      this.canvasEl.width !== bufW ||
      this.canvasEl.height !== bufH;

    this.cssW = nextCssW;
    this.cssH = nextCssH;
    this.dpr = nextDpr;

    if (this.canvasEl.width !== bufW || this.canvasEl.height !== bufH) {
      this.canvasEl.width = bufW;
      this.canvasEl.height = bufH;
    }
    if (this._railRowStamp.length < nextCssH + 4) {
      this._railRowStamp = new Int32Array(nextCssH + 64);
      this._railStampSeq = 1;
    }
    return sizeChanged;
  }

  _ensureParsedRuns(data) {
    const { src, lineStarts, tokens, profileId, diagnostics } = data;
    if (
      this._runsDirty ||
      !this._cachedRuns ||
      this._lastRunsSrc !== src ||
      this._lastRunsProfileId !== profileId
    ) {
      this._cachedRuns = buildMinimapLineRuns(src, lineStarts, tokens, MAX_RENDER_COLS);
      this._lastRunsSrc = src;
      this._lastRunsProfileId = profileId;
      this._runsDirty = false;
    }

    let diagSig = '';
    if (Array.isArray(diagnostics) && diagnostics.length > 0) {
      for (let i = 0; i < diagnostics.length; i++) {
        const d = diagnostics[i];
        if (d.severity === 'error' || d.severity === 'warning') {
          diagSig += `${d.line}:${d.severity[0]};`;
        }
      }
    }
    if (diagSig !== this._diagSummarySig) {
      this._diagSummarySig = diagSig;
      this._diagByLine.clear();
      this._warnLines.length = 0;
      this._errLines.length = 0;
      if (Array.isArray(diagnostics)) {
        for (let i = 0; i < diagnostics.length; i++) {
          const d = diagnostics[i];
          if (d.severity !== 'error' && d.severity !== 'warning') continue;
          const line = Math.max(1, d.line || 1);
          const prev = this._diagByLine.get(line);
          if (!prev || (d.severity === 'error' && prev.severity !== 'error')) {
            this._diagByLine.set(line, d);
          }
        }
        for (const [ln, d] of this._diagByLine.entries()) {
          if (d.severity === 'error') this._errLines.push(ln);
          else this._warnLines.push(ln);
        }
      }
    }

    return this._cachedRuns;
  }

  /**
   * Coalesces scroll/hover/caret minimap repaints to at most once per display VSync frame.
   */
  render() {
    if (!this.containerEl || !this.canvasEl) return;
    if (typeof requestAnimationFrame !== 'function') {
      this.renderImmediate();
      return;
    }
    if (this._renderRafId) return;
    this._renderRafId = requestAnimationFrame(() => {
      this._renderRafId = 0;
      this.renderImmediate();
    });
  }

  renderImmediate() {
    if (this._renderRafId && typeof cancelAnimationFrame === 'function') {
      cancelAnimationFrame(this._renderRafId);
      this._renderRafId = 0;
    }
    if (!this.ctx || !this.textarea) return;
    if (this.cssW <= 4 || this.cssH <= 4) {
      if (!this.syncViewportSize() || !this.isEffectivelyVisible()) return;
    }
    if (!this.isEffectivelyVisible()) return;

    const data = this.getSourceData ? this.getSourceData() : null;
    if (!data) return;

    const pal = MINIMAP_PALETTES[this.theme] || MINIMAP_PALETTES.dark;
    const runs = this._ensureParsedRuns(data);
    const edMetrics = this._readEditorMetrics();
    const metrics = computeMinimapViewportMetrics({
      totalLines: runs.totalLines,
      cssH: this.cssH,
      uiScale: this.uiScale,
      scrollTop: edMetrics.scrollTop,
      clientHeight: edMetrics.clientHeight,
      scrollHeight: edMetrics.scrollHeight,
    });
    this._lastMetrics = metrics;

    const ctx = this.ctx;
    const cssW = this.cssW;
    const cssH = this.cssH;
    const { miniScrollTop, rowPitch, barHeight, charWidth, padBlock, sliderY, sliderH } = metrics;
    if (this._pointerInside && !this._dragging) {
      this._hoverSlider = this._hoverY >= sliderY && this._hoverY <= sliderY + sliderH;
    }

    ctx.save();
    ctx.scale(this.dpr, this.dpr);
    ctx.fillStyle = pal.bg;
    ctx.fillRect(0, 0, cssW, cssH);

    const bodyW = Math.max(8, cssW - RAIL_W_CSS);
    const activeSpan = data.activeSpan;

    // 1. Focused theorem background spotlight (drawn behind code micro-glyphs)
    if (activeSpan) {
      const spTop = padBlock + (activeSpan.startLine - 1) * rowPitch - miniScrollTop;
      const spBot = padBlock + activeSpan.endLine * rowPitch - miniScrollTop;
      if (spBot > 0 && spTop < cssH) {
        const y = Math.max(0, spTop);
        const h = Math.max(2, Math.min(cssH, spBot) - y);
        const tone = activeSpan.tone || 'proven';
        ctx.fillStyle = tone === 'error'
          ? pal.errorBand
          : tone === 'open'
            ? pal.openBand
            : tone === 'axiomatic'
              ? pal.axiomaticBand
              : pal.provenBand;
        ctx.fillRect(0, y, bodyW, h);
      }
    }

    // 2. Visible theorem verdict strips (`[0 .. cssH]` culled)
    const spans = data.spans;
    if (Array.isArray(spans) && spans.length > 0) {
      for (let i = 0; i < spans.length; i++) {
        const sp = spans[i];
        const y0 = padBlock + (sp.startLine - 1) * rowPitch - miniScrollTop;
        if (y0 >= cssH) continue;
        const y1 = padBlock + sp.endLine * rowPitch - miniScrollTop;
        if (y1 <= 0) continue;
        const drawY = Math.max(0, y0);
        const drawH = Math.max(barHeight, Math.min(cssH, y1) - drawY - 0.6);
        const isFocused = Boolean(activeSpan && sp.id === activeSpan.id);
        const tone = sp.tone || 'proven';
        ctx.fillStyle = isFocused
          ? (tone === 'error' ? pal.error : tone === 'open' ? pal.open : tone === 'axiomatic' ? pal.axiomatic : pal.proven)
          : (tone === 'error' ? pal.errorStripIdle : tone === 'open' ? pal.openStripIdle : tone === 'axiomatic' ? pal.axiomaticStripIdle : pal.provenStripIdle);
        ctx.fillRect(STRIP_X_CSS, drawY, isFocused ? STRIP_W_CSS + 0.5 : STRIP_W_CSS, drawH);
      }
    }

    // 3. Direct Visible-Window Syntax Micro-Runs (`~180–260` visible lines max, 11 batched `fill()` calls, 0 offscreen canvases)
    const firstLineIdx = clamp(Math.floor((miniScrollTop - padBlock) / rowPitch), 0, runs.totalLines - 1);
    const lastLineIdx = clamp(Math.ceil((miniScrollTop + cssH - padBlock) / rowPitch), 0, runs.totalLines - 1);
    const codeMaxX = Math.max(CODE_X_CSS + 8, cssW - RAIL_W_CSS - 2.5);

    for (let b = 0; b < BUCKET_COUNT; b++) {
      this._bucketScratch[b].length = 0;
    }

    const { lineOffsets, packedRuns } = runs;
    for (let ln = firstLineIdx; ln <= lastLineIdx; ln++) {
      const y = padBlock + ln * rowPitch - miniScrollTop;
      if (y + barHeight < 0 || y > cssH) continue;
      const rStart = lineOffsets[ln];
      const rEnd = lineOffsets[ln + 1];
      for (let r = rStart; r < rEnd; r++) {
        const pack = packedRuns[r];
        const colStart = pack & 0xff;
        const colLen = (pack >>> 8) & 0xff;
        const colorIdx = (pack >>> 16) & 0x0f;
        const x = CODE_X_CSS + colStart * charWidth;
        if (x >= codeMaxX) break;
        const w = Math.min(codeMaxX - x, Math.max(1.2, colLen * charWidth - 0.35));
        this._bucketScratch[colorIdx].push(x, y, w);
      }
    }

    for (let b = 0; b < BUCKET_COUNT; b++) {
      const coords = this._bucketScratch[b];
      if (coords.length === 0) continue;
      ctx.fillStyle = pal.buckets[b];
      ctx.beginPath();
      for (let k = 0; k < coords.length; k += 3) {
        ctx.rect(coords[k], coords[k + 1], coords[k + 2], barHeight);
      }
      ctx.fill();
    }

    // 4. Hovered line band (when inspecting code blocks outside active drag)
    if (this._pointerInside && !this._dragging && this._hoverLine >= 1 && this._hoverLine <= runs.totalLines) {
      const hy = (metrics.fitsCompletely || this._hoverSlider)
        ? (padBlock + (this._hoverLine - 1) * rowPitch - miniScrollTop)
        : (this._hoverY - rowPitch * 0.5);
      if (hy + rowPitch > 0 && hy < cssH) {
        ctx.fillStyle = pal.hoverLine;
        ctx.fillRect(0, hy - 0.5, bodyW, rowPitch + 1);
      }
    }

    // 5. Active cursor line indicator
    const activeLine = data.activeSourceLine || 0;
    if (activeLine >= 1 && activeLine <= runs.totalLines) {
      const ay = padBlock + (activeLine - 1) * rowPitch - miniScrollTop;
      if (ay + rowPitch > 0 && ay < cssH) {
        ctx.fillStyle = pal.activeLine;
        ctx.fillRect(CODE_X_CSS - 1, ay, Math.max(4, bodyW - CODE_X_CSS), Math.max(1.4, barHeight));
      }
    }

    // 6. Right-edge Full-File Overview Rail (100% file map for occurrences, open holes, warnings, and errors)
    const railX = cssW - RAIL_W_CSS;
    ctx.fillStyle = pal.railBg;
    ctx.fillRect(railX, 0, RAIL_W_CSS, cssH);

    const totalLines = runs.totalLines;
    const lineToRailY = (line1) => {
      if (metrics.fitsCompletely) {
        return clamp(Math.round(padBlock + (line1 - 1) * rowPitch), 1, Math.max(1, cssH - 3));
      }
      return clamp(
        Math.round(((line1 - 0.5) / totalLines) * (cssH - 6)) + 2,
        1,
        Math.max(1, cssH - 3),
      );
    };

    // 6a. Active identifier occurrences / F2 rename target ticks
    if (Array.isArray(data.occLines) && data.occLines.length > 0) {
      const stamp = ++this._railStampSeq;
      ctx.fillStyle = data.occKind === 'rename' ? pal.proven : pal.sky;
      for (let i = 0; i < data.occLines.length; i++) {
        const ry = lineToRailY(data.occLines[i]);
        if (this._railRowStamp[ry] === stamp) continue;
        this._railRowStamp[ry] = stamp;
        ctx.fillRect(railX, ry, RAIL_W_CSS, 2);
      }
    }

    // 6b. Open `sorry` holes & warning ticks
    const holeList = runs.holeLineList;
    if (holeList.length > 0 || this._warnLines.length > 0) {
      const stamp = ++this._railStampSeq;
      ctx.fillStyle = pal.open;
      for (let i = 0; i < holeList.length; i++) {
        const hLine = holeList[i];
        if (this._diagByLine.get(hLine)?.severity === 'error') continue;
        const ry = lineToRailY(hLine);
        if (this._railRowStamp[ry] === stamp) continue;
        this._railRowStamp[ry] = stamp;
        ctx.fillRect(railX, ry, RAIL_W_CSS, 2.2);
      }
      for (let i = 0; i < this._warnLines.length; i++) {
        const ry = lineToRailY(this._warnLines[i]);
        if (this._railRowStamp[ry] === stamp) continue;
        this._railRowStamp[ry] = stamp;
        ctx.fillRect(railX, ry, RAIL_W_CSS, 2.2);
      }
    }

    // 6c. Kernel error ticks (drawn last so errors always sit on top)
    if (this._errLines.length > 0) {
      const stamp = ++this._railStampSeq;
      ctx.fillStyle = pal.error;
      for (let i = 0; i < this._errLines.length; i++) {
        const ry = lineToRailY(this._errLines[i]);
        if (this._railRowStamp[ry] === stamp) continue;
        this._railRowStamp[ry] = stamp;
        ctx.fillRect(railX - 0.5, ry, RAIL_W_CSS + 0.5, 2.8);
      }
    }

    // 7. Active Viewport Slider Window
    const isHighlightSlider = this._dragging || this._hoverSlider;
    ctx.fillStyle = this._dragging
      ? pal.sliderFillDrag
      : isHighlightSlider
        ? pal.sliderFillHover
        : pal.sliderFill;
    ctx.fillRect(0, sliderY, cssW, sliderH);

    ctx.strokeStyle = this._dragging
      ? pal.sliderStrokeDrag
      : isHighlightSlider
        ? pal.sliderStrokeHover
        : pal.sliderStroke;
    ctx.lineWidth = 1;
    ctx.strokeRect(0.5, sliderY + 0.5, Math.max(1, cssW - 1), Math.max(1, sliderH - 1));

    ctx.restore();
  }

  _scheduleDragScroll(targetTop) {
    this._pendingDragTop = targetTop;
    this._hasPendingDragTop = true;
    if (typeof requestAnimationFrame !== 'function') {
      this._hasPendingDragTop = false;
      this.onRequestScrollTop(targetTop, { animate: false });
      return;
    }
    if (this._dragRafId) return;
    this._dragRafId = requestAnimationFrame(() => {
      this._dragRafId = 0;
      if (!this._hasPendingDragTop) return;
      const top = this._pendingDragTop;
      this._hasPendingDragTop = false;
      this.onRequestScrollTop(top, { animate: false });
    });
  }

  _bindEvents() {
    if (!this.containerEl || !this.canvasEl) return;

    this.containerEl.addEventListener('contextmenu', (e) => {
      e.preventDefault();
    });

    // Forward mouse wheel / trackpad scroll over the minimap straight to the editor
    this.containerEl.addEventListener('wheel', (e) => {
      if (!this.textarea) return;
      const ed = this._readEditorMetrics();
      const unit = e.deltaMode === 1 ? ed.lineHeight : (e.deltaMode === 2 ? ed.clientHeight : 1);
      const maxTop = Math.max(0, ed.scrollHeight - ed.clientHeight);
      const curTop = this.textarea.scrollTop;
      const nextTop = clamp(curTop + e.deltaY * unit, 0, maxTop);
      const prevLeft = this.textarea.scrollLeft;
      if (e.deltaX) {
        this.textarea.scrollLeft = Math.max(0, prevLeft + e.deltaX * unit);
      }
      if (nextTop === curTop && this.textarea.scrollLeft === prevLeft) return;
      this.onRequestScrollTop(nextTop, { animate: false });
      if (this._pointerInside && !this._dragging && this.tipEl && !this.tipEl.hidden && this._lastMetrics) {
        const nextLine = this._resolveTargetLineAtY(this._hoverY, this._lastMetrics);
        this._hoverLine = nextLine;
        if (nextLine > 0) {
          this._updateTooltip(nextLine, this._hoverY);
        } else {
          this._hideTooltip();
        }
      }
    }, { passive: true });

    this.canvasEl.addEventListener('pointerenter', () => {
      this._refreshCanvasOffset();
    });

    this.canvasEl.addEventListener('pointerdown', (e) => {
      if (e.button !== 0 || !this.textarea || !this.isEffectivelyVisible()) return;
      // Preserve active `<textarea>` focus & selection when clicking/dragging the minimap
      e.preventDefault();

      this._refreshCanvasOffset();
      const localY = clamp(e.clientY - this._canvasTop, 0, Math.max(1, this.cssH));
      const ed = this._readEditorMetrics();
      const metrics = this._lastMetrics || computeMinimapViewportMetrics({
        totalLines: this._cachedRuns?.totalLines || 1,
        cssH: this.cssH,
        uiScale: this.uiScale,
        scrollTop: ed.scrollTop,
        clientHeight: ed.clientHeight,
        scrollHeight: ed.scrollHeight,
      });

      this._dragging = true;
      this._dragPointerId = e.pointerId;
      this._dragStartY = localY;
      this._dragMoved = false;
      this.containerEl.classList.add('is-dragging');
      this._hideTooltip();
      try { this.canvasEl.setPointerCapture(e.pointerId); } catch {}

      const insideSlider = localY >= metrics.sliderY && localY <= metrics.sliderY + metrics.sliderH;
      this._dragStartedInsideSlider = insideSlider;

      if (insideSlider) {
        // Grab slider thumb without jumping in case user drags; if released without dragging, `finishDrag`
        // centers on the clicked point inside the slider!
        this._dragGrabOffset = localY - metrics.sliderY;
        this.render();
        return;
      }

      // Clicked outside the slider: immediately jump so the slider centers right on `localY`
      // (works identically across 50-line and 10,000-line files, replacing the native scrollbar track!),
      // and lock `_dragGrabOffset` to the new slider position so holding & dragging scrubs 1:1 seamlessly.
      const targetRatio = this._ratioCenteringSliderAt(localY, metrics);
      const nextSliderY = targetRatio * metrics.sliderTravel;
      this._dragGrabOffset = localY - nextSliderY;
      this.onRequestScrollTop(targetRatio * metrics.maxEditorScroll, { animate: true });
      this.render();
    });

    this.canvasEl.addEventListener('pointermove', (e) => {
      if (!this.textarea || !this.isEffectivelyVisible()) return;
      const localY = clamp(e.clientY - this._canvasTop, 0, Math.max(1, this.cssH));
      this._pointerInside = true;

      const metrics = this._lastMetrics;
      if (!metrics) return;

      if (this._dragging && e.pointerId === this._dragPointerId) {
        if (Math.abs(localY - this._dragStartY) > 2.5) {
          this._dragMoved = true;
        }
        if (this._dragMoved) {
          const nextRatio = metrics.sliderTravel > 0
            ? clamp((localY - this._dragGrabOffset) / metrics.sliderTravel, 0, 1)
            : 0;
          this._scheduleDragScroll(nextRatio * metrics.maxEditorScroll);
        }
        return;
      }

      if (e.pointerType === 'touch') return;

      const nextHoverSlider = localY >= metrics.sliderY && localY <= metrics.sliderY + metrics.sliderH;
      const docY = metrics.miniScrollTop + localY;
      const pastShortDoc = metrics.fitsCompletely && docY > metrics.docMiniH + 14 && localY > metrics.sliderY + metrics.sliderH;
      const nextHoverLine = pastShortDoc ? 0 : this._resolveTargetLineAtY(localY, metrics);

      const changed = nextHoverSlider !== this._hoverSlider || nextHoverLine !== this._hoverLine || (!metrics.fitsCompletely && !nextHoverSlider && Math.abs(localY - this._hoverY) >= 1.5);
      this._hoverSlider = nextHoverSlider;
      this._hoverLine = nextHoverLine;
      this._hoverY = localY;

      if (changed) {
        if (nextHoverLine > 0) {
          this._updateTooltip(nextHoverLine, localY);
        } else {
          this._hideTooltip();
        }
        this.render();
      } else if (nextHoverLine > 0 && this.tipEl && !this.tipEl.hidden) {
        const tipY = clamp(Math.round(localY - 12), 6, Math.max(6, this.cssH - 30));
        this.tipEl.style.setProperty('--mini-tip-y', `${tipY}px`);
      }
    });

    const finishDrag = (e) => {
      if (!this._dragging) return;
      if (e && this._dragPointerId >= 0 && e.pointerId !== this._dragPointerId) return;
      if (this._hasPendingDragTop) {
        const top = this._pendingDragTop;
        this._hasPendingDragTop = false;
        if (this._dragRafId && typeof cancelAnimationFrame === 'function') {
          cancelAnimationFrame(this._dragRafId);
          this._dragRafId = 0;
        }
        this.onRequestScrollTop(top, { animate: false });
      } else if (
        e?.type === 'pointerup' &&
        this._dragStartedInsideSlider &&
        !this._dragMoved &&
        this._lastMetrics
      ) {
        // Clean click inside the slider: center viewport on the clicked point (or focus clicked line when non-scrollable)
        const metrics = this._lastMetrics;
        const clickY = this._dragStartY;
        if (metrics.maxEditorScroll > 0) {
          const targetRatio = this._ratioCenteringSliderAt(clickY, metrics);
          this.onRequestScrollTop(targetRatio * metrics.maxEditorScroll, { animate: true });
        } else if (this.onFocusLine) {
          const clickedLine = this._resolveRenderedLineAtY(clickY, metrics);
          this.onFocusLine(clickedLine);
        }
      }
      const relId = this._dragPointerId;
      this._dragging = false;
      this._dragStartedInsideSlider = false;
      this._dragPointerId = -1;
      this._dragMoved = false;
      this.containerEl.classList.remove('is-dragging');
      try { this.canvasEl.releasePointerCapture(relId); } catch {}
      this.render();
    };

    this.canvasEl.addEventListener('pointerup', finishDrag);
    this.canvasEl.addEventListener('pointercancel', finishDrag);
    this.canvasEl.addEventListener('lostpointercapture', finishDrag);

    this.canvasEl.addEventListener('pointerleave', () => {
      this._pointerInside = false;
      const hadHover = this._hoverSlider || this._hoverLine > 0;
      this._hoverSlider = false;
      this._hoverLine = 0;
      this._hideTooltip();
      if (!this._dragging && hadHover) {
        this.render();
      }
    });
  }

  _readEditorMetrics() {
    if (this.getEditorMetrics) {
      const m = this.getEditorMetrics();
      if (m && m.lineHeight > 0) return m;
    }
    return {
      lineHeight: 24,
      padTop: 12,
      clientHeight: this.textarea?.clientHeight || 240,
      scrollHeight: this.textarea?.scrollHeight || 240,
      scrollTop: this.textarea?.scrollTop || 0,
    };
  }

  _ratioCenteringSliderAt(localY, metrics) {
    if (metrics.sliderTravel <= 0) return 0;
    return clamp((localY - metrics.sliderH * 0.5) / metrics.sliderTravel, 0, 1);
  }

  _resolveRenderedLineAtY(localY, metrics) {
    const totalLines = this._cachedRuns?.totalLines || 1;
    const docY = metrics.miniScrollTop + localY;
    return clamp(Math.floor((docY - metrics.padBlock) / metrics.rowPitch) + 1, 1, totalLines);
  }

  _resolveTargetLineAtY(localY, metrics) {
    const totalLines = this._cachedRuns?.totalLines || 1;
    const insideSlider = localY >= metrics.sliderY && localY <= metrics.sliderY + metrics.sliderH;
    if (metrics.fitsCompletely || insideSlider) {
      return this._resolveRenderedLineAtY(localY, metrics);
    }
    const ed = this._readEditorMetrics();
    const targetTop = this._ratioCenteringSliderAt(localY, metrics) * metrics.maxEditorScroll;
    const centerEditorY = targetTop + ed.clientHeight * 0.5 - ed.padTop;
    return clamp(Math.floor(centerEditorY / ed.lineHeight) + 1, 1, totalLines);
  }

  _updateTooltip(line1, localY) {
    if (!this.tipEl || !this.tipTextEl || !this.tipLineEl) return;
    const data = this.getSourceData ? this.getSourceData() : null;
    if (!data) {
      this._hideTooltip();
      return;
    }

    const diag = this._diagByLine.get(line1);
    const hasHole = Boolean(this._cachedRuns?.holeLines?.has(line1));
    let span = null;
    if (Array.isArray(data.spans)) {
      for (let i = 0; i < data.spans.length; i++) {
        const sp = data.spans[i];
        if (line1 >= sp.startLine && line1 <= sp.endLine) {
          span = sp;
          break;
        }
      }
    }

    let tone = '';
    let label = '';

    if (diag && diag.severity === 'error') {
      tone = 'error';
      const firstMsg = String(diag.message || 'Error').split('\n')[0].trim();
      label = span ? `${span.name} · ${firstMsg}` : firstMsg;
    } else if (hasHole) {
      tone = 'open';
      label = span ? `${span.name} · sorry` : 'open goal (sorry)';
    } else if (diag && diag.severity === 'warning') {
      tone = 'open';
      const firstMsg = String(diag.message || 'Warning').split('\n')[0].trim();
      label = span ? `${span.name}` : firstMsg;
    } else if (span) {
      tone = span.tone || 'proven';
      label = span.name;
    } else {
      const { src, lineStarts } = data;
      const idx = clamp(line1 - 1, 0, lineStarts.length - 1);
      const ls = lineStarts[idx];
      const le = idx + 1 < lineStarts.length ? lineStarts[idx + 1] - 1 : src.length;
      const preview = src.slice(ls, Math.min(le, ls + 80)).trim();
      label = preview.length > 34 ? `${preview.slice(0, 33)}…` : preview;
    }

    if (this.tipDotEl) {
      if (tone) {
        this.tipDotEl.dataset.tone = tone;
        this.tipDotEl.hidden = false;
      } else {
        this.tipDotEl.hidden = true;
      }
    }

    if (tone === 'error' || tone === 'open') {
      this.tipEl.dataset.tone = tone;
    } else {
      delete this.tipEl.dataset.tone;
    }

    this.tipTextEl.textContent = label;
    this.tipTextEl.hidden = !label;
    this.tipLineEl.textContent = `L${line1}`;

    const tipY = clamp(Math.round(localY - 12), 6, Math.max(6, this.cssH - 30));
    this.tipEl.style.setProperty('--mini-tip-y', `${tipY}px`);
    this.tipEl.hidden = false;
  }

  _hideTooltip() {
    if (this.tipEl) {
      this.tipEl.hidden = true;
    }
  }
}
