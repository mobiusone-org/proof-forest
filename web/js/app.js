// Proof Forest — Interactive Derivation Whiteboard Controller
// Supports resizable left/right Inspector panel, collapsible Overview minimap,
// R-Tree spatial culling, and round-trip .lean elaboration.

import { computeForestLayout } from './layout.js';
import { ForestRenderer } from './renderer.js';
import { formatFormulaHTML, escapeHTML, statusBadgeMeta, setTypographyScale } from './math.js';

const STORAGE_KEYS = {
  drawerWidth: 'prfrst.drawerWidth',
  inspectorRatio: 'prfrst.inspectorRatio',
  dockSide: 'prfrst.inspectorDock', // Fresh key so default is strictly right-edge
  minimapOpen: 'prfrst.minimapOpen',
  fontScale: 'prfrst.fontScale',
  theme: 'prfrst.theme',
};

const state = {
  forest: null,
  scene: null,
  presets: [],
  orientation: 'gentzen', // 'gentzen' | 'topdown'
  toolMode: 'select',     // 'select' | 'pan'
  deepFolded: false,
  exportMode: 'sidecar',

  camera: {
    x: 0,
    y: 0,
    zoom: 1.0,
    targetX: 0,
    targetY: 0,
    targetZoom: 1.0,
    animating: false,
  },

  ui: {
    theme: 'dark',
    fontScalePct: 100,
    compactGamma: true,
    showLinks: false,
    minimapOpen: true,
    selectedNodeId: null,
    hoveredNodeId: null,
    hoveredBarNodeId: null,
    hoveredStubTargetId: null,
    hoveredCapPortTreeId: null,
    connectTargetNodeId: null,
    activeConnectDrag: null,
    hoveredSymbol: '',
    activeSourceLine: 0,
    pendingParamAction: null, // RuleAction currently awaiting inline parameter input
    pendingTheoremPos: null,  // Optional { x, y } world position when creating theorem from canvas right-click
    lastFailedTactic: null,   // { nodeId, tactic } preserved on kernel error for quick edit
  },

  history: {
    undoStack: [],
    redoStack: [],
    maxDepth: 50,
  },

  mutating: false,
  drag: null,
  spaceHeld: false,
  reducedMotion: window.matchMedia('(prefers-reduced-motion: reduce)').matches,
};

// DOM References
const workspaceLayout = document.getElementById('workspace-layout');
const sideDrawer = document.getElementById('side-drawer');
const drawerResizer = document.getElementById('drawer-resizer');
const paneResizer = document.getElementById('pane-resizer');
const inspectorPane = document.getElementById('inspector-pane');

const canvasStage = document.getElementById('canvas-stage');
const forestCanvas = document.getElementById('forest-canvas');
const domOverlay = document.getElementById('dom-overlay');
const minimapDetails = document.getElementById('minimap-details');
const minimapCanvas = document.getElementById('minimap-canvas');

const presetSelect = document.getElementById('preset-select');
const engineBadge = document.getElementById('engine-badge');
const btnFontSize = document.getElementById('btn-font-size');
const fontSizePopover = document.getElementById('font-size-popover');
const fontBtnLabel = document.getElementById('font-btn-label');
const fontScaleVal = document.getElementById('font-scale-val');
const fontScaleRange = document.getElementById('font-scale-range');
const btnFontDec = document.getElementById('btn-font-dec');
const btnFontInc = document.getElementById('btn-font-inc');
const perfDetails = document.getElementById('perf-details');
const statFps = document.getElementById('stat-fps');
const statRenderMs = document.getElementById('stat-render-ms');
const statNodes = document.getElementById('stat-nodes');
const statCulled = document.getElementById('stat-culled');
const statParse = document.getElementById('stat-parse');
const statLod = document.getElementById('stat-lod');
const statZoom = document.getElementById('stat-zoom');
const statForestSummary = document.getElementById('stat-forest-summary');
const statOpenGoals = document.getElementById('stat-open-goals');
const liveStatus = document.getElementById('live-status');

const inspectorBody = document.getElementById('inspector-body');
const inspRuleKind = document.getElementById('insp-rule-kind');
const editorFilename = document.getElementById('editor-filename');
const leanEditor = document.getElementById('lean-editor');
const lineGutter = document.getElementById('line-gutter');
const diagDrawer = document.getElementById('diag-drawer');
const fileOpenInput = document.getElementById('file-open-input');

const exportDialog = document.getElementById('export-dialog');
const exportLeanPreview = document.getElementById('export-lean-preview');
const exportSidecarPreview = document.getElementById('export-sidecar-preview');
const sidecarPreviewCol = document.getElementById('sidecar-preview-col');
const exportPreviewGrid = document.querySelector('.export-preview-grid');
const exportFeedback = document.getElementById('export-feedback');

const btnUndo = document.getElementById('btn-undo');
const btnRedo = document.getElementById('btn-redo');
const menuCursorAnchor = document.getElementById('menu-cursor-anchor');
const nodeContextMenu = document.getElementById('node-context-menu');

const theoremDialog = document.getElementById('theorem-dialog');
const theoremDialogTitle = document.getElementById('theorem-dialog-title');
const theoremDialogDesc = document.getElementById('theorem-dialog-desc');
const theoremForm = document.getElementById('theorem-form');
const thmModeInput = document.getElementById('thm-mode');
const thmSourceNodeInput = document.getElementById('thm-source-node');
const thmKindFieldset = document.getElementById('thm-kind-fieldset');
const thmNameGroup = document.getElementById('thm-name-group');
const thmNameInput = document.getElementById('thm-name-input');
const thmBindersGroup = document.getElementById('thm-binders-group');
const thmBindersInput = document.getElementById('thm-binders-input');
const thmGoalGroup = document.getElementById('thm-goal-group');
const thmGoalInput = document.getElementById('thm-goal-input');
const thmServerError = document.getElementById('thm-form-server-error');
const thmFooterNote = document.getElementById('thm-footer-note');
const btnSubmitThm = document.getElementById('btn-submit-thm');

const renderer = new ForestRenderer(forestCanvas, domOverlay, minimapCanvas);

async function init() {
  restoreWorkspacePreferences();
  installModernWebFallbacks();
  renderer.resize();
  window.addEventListener('resize', () => {
    clampDrawerWidthToViewport();
    renderer.resize();
  });

  wireSplitResizers();
  wireMinimapDisclosure();
  wireCanvasInteractions();
  wireToolbarAndShortcuts();
  wireInspectorActions();
  wireEditorAndExport();
  wireTheoremModalAndContextMenu();

  try {
    const [statusRes, presetsRes] = await Promise.all([
      fetch('/api/status').then((r) => r.json()),
      fetch('/api/presets').then((r) => r.json()),
    ]);

    if (statusRes.engineMode === 'lean4-container-worker' && statusRes.leanDetected) {
      engineBadge.textContent = `${formatShortLeanVersion(statusRes.leanVersion)} · CONTAINER KERNEL`;
      engineBadge.title = statusRes.leanVersion || '';
    } else if (statusRes.leanDetected) {
      engineBadge.textContent = `${formatShortLeanVersion(statusRes.leanVersion)} · INFOTREE KERNEL`;
      engineBadge.title = statusRes.leanVersion || '';
    } else {
      engineBadge.textContent = `AST FALLBACK · ${statusRes.goArch}`;
    }

    state.presets = presetsRes.presets || [];
    presetSelect.innerHTML = state.presets
      .map((p) => `<option value="${escapeHTML(p.id)}">${escapeHTML(p.Filename || p.filename)} — ${escapeHTML(p.subtitle)}</option>`)
      .join('');

    if (state.presets.length > 0) {
      await loadPreset(state.presets[0].id);
    }
  } catch (err) {
    engineBadge.textContent = 'OFFLINE';
    console.error(err);
  }

  startRenderLoop();
}

function restoreWorkspacePreferences() {
  try {
    const savedWidth = Number(localStorage.getItem(STORAGE_KEYS.drawerWidth));
    if (Number.isFinite(savedWidth) && savedWidth >= 250 && savedWidth <= 900) {
      setDrawerWidth(savedWidth, false);
    }
    const savedRatio = Number(localStorage.getItem(STORAGE_KEYS.inspectorRatio));
    if (Number.isFinite(savedRatio) && savedRatio >= 20 && savedRatio <= 80) {
      document.documentElement.style.setProperty('--inspector-ratio', `${savedRatio.toFixed(1)}%`);
    }
    const savedDock = localStorage.getItem(STORAGE_KEYS.dockSide);
    if (savedDock === 'left' || savedDock === 'right') {
      workspaceLayout.dataset.dock = savedDock;
    }
    const savedMini = localStorage.getItem(STORAGE_KEYS.minimapOpen);
    if (savedMini === 'false') {
      minimapDetails.open = false;
      state.ui.minimapOpen = false;
    }
    const savedTheme = localStorage.getItem(STORAGE_KEYS.theme);
    if (savedTheme === 'light' || savedTheme === 'dark') {
      applyTheme(savedTheme, false);
    }
    const savedFontPct = Number(localStorage.getItem(STORAGE_KEYS.fontScale));
    if (Number.isFinite(savedFontPct) && savedFontPct >= 85 && savedFontPct <= 150) {
      applyFontScale(savedFontPct, false);
    } else {
      applyFontScale(100, false);
    }
  } catch {
    applyFontScale(100, false);
  }
}

function applyFontScale(pct, persist = true) {
  const clamped = clamp(Math.round(Number(pct) || 100), 85, 150);
  state.ui.fontScalePct = clamped;
  const uiMultiplier = clamped / 100;
  document.documentElement.style.setProperty('--ui-scale', uiMultiplier.toFixed(3));

  const rootRemPx = parseFloat(getComputedStyle(document.documentElement).fontSize) || 16;
  setTypographyScale(uiMultiplier * (rootRemPx / 16));

  if (fontBtnLabel) fontBtnLabel.textContent = `${clamped}%`;
  if (fontScaleVal) fontScaleVal.textContent = `${clamped}%`;
  if (fontScaleRange) fontScaleRange.value = String(clamped);
  document.querySelectorAll('.font-preset-btn').forEach((btn) => {
    btn.setAttribute('aria-pressed', String(Number(btn.dataset.fontPct) === clamped));
  });

  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.fontScale, String(clamped)); } catch {}
  }

  if (state.forest) {
    rebuildScene();
    syncEditorGutter();
  }
  if (typeof renderer !== 'undefined' && renderer) {
    renderer.resize();
    requestAnimationFrame(() => renderer.resize());
  }
}

function formatShortLeanVersion(raw) {
  if (!raw) return 'LEAN 4';
  const m = String(raw).match(/version\s+([0-9]+\.[0-9]+(?:\.[0-9]+)?(?:-[A-Za-z0-9.]+)?)/i);
  if (m) return `LEAN ${m[1]}`;
  return String(raw).length > 18 ? 'LEAN 4' : String(raw).toUpperCase();
}

function applyTheme(next, persist = true) {
  const scheme = next === 'light' ? 'light' : 'dark';
  const root = document.documentElement;
  root.classList.add('theme-switching');
  state.ui.theme = scheme;
  root.setAttribute('data-theme', scheme);

  const metaScheme = document.querySelector('meta[name="color-scheme"]');
  if (metaScheme) metaScheme.content = scheme;

  const themeIconUse = document.getElementById('theme-icon-use');
  const themeBtnLabel = document.getElementById('theme-btn-label');
  themeIconUse?.setAttribute('href', scheme === 'light' ? '#prfrst-ico-moon' : '#prfrst-ico-sun');
  if (themeBtnLabel) themeBtnLabel.textContent = scheme === 'light' ? 'Dark Mode' : 'Paper Light';

  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.theme, scheme); } catch {}
  }

  // Paint Canvas2D synchronously in the exact same frame as the CSS scheme flip
  if (typeof renderer !== 'undefined' && renderer && state.scene) {
    renderer.render(state.scene, state.camera, state.ui);
  }
  requestAnimationFrame(() => {
    root.classList.remove('theme-switching');
  });
}

function syncDocumentTitle(forest) {
  const subject = (forest?.title && forest.title.trim()) || (forest?.filename && forest.filename.trim()) || '';
  document.title = subject ? `${subject} - Proof Forest` : 'Proof Forest';
}

function setDrawerWidth(px, persist = true) {
  const maxAllowed = Math.max(300, Math.floor(window.innerWidth * 0.65));
  const clamped = clamp(Math.round(px), 250, maxAllowed);
  document.documentElement.style.setProperty('--drawer-width', `${clamped}px`);
  drawerResizer.setAttribute('aria-valuenow', String(clamped));
  drawerResizer.setAttribute('aria-valuemax', String(maxAllowed));
  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.drawerWidth, String(clamped)); } catch {}
  }
}

function clampDrawerWidthToViewport() {
  const cur = sideDrawer.getBoundingClientRect().width;
  if (cur > 0) setDrawerWidth(cur, false);
}

function wireSplitResizers() {
  // 1. Vertical Inspector Width Resizer (Drag + Double-Click Reset + Keyboard Arrows)
  let draggingWidth = false;

  drawerResizer.addEventListener('pointerdown', (e) => {
    e.preventDefault();
    draggingWidth = true;
    drawerResizer.classList.add('is-active');
    workspaceLayout.classList.add('is-resizing');
    drawerResizer.setPointerCapture(e.pointerId);
  });

  drawerResizer.addEventListener('pointermove', (e) => {
    if (!draggingWidth) return;
    const layoutRect = workspaceLayout.getBoundingClientRect();
    const isRightDock = workspaceLayout.dataset.dock === 'right';
    const nextW = isRightDock
      ? layoutRect.right - e.clientX
      : e.clientX - layoutRect.left;
    setDrawerWidth(nextW, false);
    renderer.resize();
  });

  const finishWidthDrag = (e) => {
    if (!draggingWidth) return;
    draggingWidth = false;
    drawerResizer.classList.remove('is-active');
    workspaceLayout.classList.remove('is-resizing');
    try { drawerResizer.releasePointerCapture(e.pointerId); } catch {}
    setDrawerWidth(sideDrawer.getBoundingClientRect().width, true);
    renderer.resize();
  };
  drawerResizer.addEventListener('pointerup', finishWidthDrag);
  drawerResizer.addEventListener('pointercancel', finishWidthDrag);

  drawerResizer.addEventListener('dblclick', () => {
    setDrawerWidth(390, true);
    renderer.resize();
    announceStatus('Inspector width reset to default');
  });

  drawerResizer.addEventListener('keydown', (e) => {
    const step = e.shiftKey ? 64 : 24;
    const isRightDock = workspaceLayout.dataset.dock === 'right';
    const cur = sideDrawer.getBoundingClientRect().width || 390;
    if (e.key === 'ArrowRight') {
      e.preventDefault();
      setDrawerWidth(cur + (isRightDock ? -step : step), true);
      renderer.resize();
    } else if (e.key === 'ArrowLeft') {
      e.preventDefault();
      setDrawerWidth(cur + (isRightDock ? step : -step), true);
      renderer.resize();
    }
  });

  // 2. Horizontal Split Resizer between Sequent Inspector & .lean Editor
  let draggingHeight = false;

  paneResizer.addEventListener('pointerdown', (e) => {
    e.preventDefault();
    draggingHeight = true;
    paneResizer.classList.add('is-active');
    workspaceLayout.classList.add('is-resizing');
    paneResizer.setPointerCapture(e.pointerId);
  });

  paneResizer.addEventListener('pointermove', (e) => {
    if (!draggingHeight) return;
    const drawerRect = sideDrawer.getBoundingClientRect();
    if (drawerRect.height <= 0) return;
    const pct = clamp(((e.clientY - drawerRect.top) / drawerRect.height) * 100, 18, 78);
    document.documentElement.style.setProperty('--inspector-ratio', `${pct.toFixed(1)}%`);
  });

  const finishHeightDrag = (e) => {
    if (!draggingHeight) return;
    draggingHeight = false;
    paneResizer.classList.remove('is-active');
    workspaceLayout.classList.remove('is-resizing');
    try { paneResizer.releasePointerCapture(e.pointerId); } catch {}
    const drawerRect = sideDrawer.getBoundingClientRect();
    const inspRect = inspectorPane.getBoundingClientRect();
    if (drawerRect.height > 0) {
      const pct = clamp((inspRect.height / drawerRect.height) * 100, 18, 78);
      try { localStorage.setItem(STORAGE_KEYS.inspectorRatio, pct.toFixed(1)); } catch {}
    }
  };
  paneResizer.addEventListener('pointerup', finishHeightDrag);
  paneResizer.addEventListener('pointercancel', finishHeightDrag);

  paneResizer.addEventListener('keydown', (e) => {
    const drawerRect = sideDrawer.getBoundingClientRect();
    const inspRect = inspectorPane.getBoundingClientRect();
    if (drawerRect.height <= 0) return;
    const curPct = (inspRect.height / drawerRect.height) * 100;
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault();
      const next = clamp(curPct + (e.key === 'ArrowDown' ? 5 : -5), 18, 78);
      document.documentElement.style.setProperty('--inspector-ratio', `${next.toFixed(1)}%`);
      try { localStorage.setItem(STORAGE_KEYS.inspectorRatio, next.toFixed(1)); } catch {}
    }
  });

  // 3. Dock Left / Right Swap Button
  document.getElementById('btn-dock-side').addEventListener('click', () => {
    const next = workspaceLayout.dataset.dock === 'right' ? 'left' : 'right';
    workspaceLayout.dataset.dock = next;
    try { localStorage.setItem(STORAGE_KEYS.dockSide, next); } catch {}
    renderer.resize();
    announceStatus(`Inspector docked to ${next} side`);
  });
}

function wireMinimapDisclosure() {
  minimapDetails.addEventListener('toggle', () => {
    state.ui.minimapOpen = minimapDetails.open;
    try { localStorage.setItem(STORAGE_KEYS.minimapOpen, String(minimapDetails.open)); } catch {}
    if (minimapDetails.open) {
      renderer.resize();
    }
    announceStatus(minimapDetails.open ? 'Overview expanded' : 'Overview collapsed');
  });
}

function installModernWebFallbacks() {
  if (!('closedBy' in HTMLDialogElement.prototype)) {
    const outside = (e, dialog) => {
      const r = dialog.getBoundingClientRect();
      return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
    };
    for (const dialog of document.querySelectorAll('dialog[closedby="any"]')) {
      let pressedOutside = false;
      dialog.addEventListener('pointerdown', (e) => { pressedOutside = outside(e, dialog); });
      dialog.addEventListener('pointerup', (e) => {
        if (pressedOutside && outside(e, dialog)) dialog.close();
      });
    }
  }

  exportDialog.addEventListener('close', () => {
    exportDialog.returnValue = '';
  });
  theoremDialog.addEventListener('close', () => {
    theoremDialog.returnValue = '';
  });

  installValidationAriaSync();

  const bar = document.getElementById('board-toolbar');
  if (bar && !('focusGroup' in HTMLElement.prototype)) {
    const items = Array.from(bar.querySelectorAll('button'));
    items.forEach((b, i) => { b.tabIndex = i ? -1 : 0; });
    bar.addEventListener('focusin', ({ target }) => {
      if (items.includes(target)) {
        items.forEach((b) => { b.tabIndex = b === target ? 0 : -1; });
      }
    });
    bar.addEventListener('keydown', (e) => {
      const idx = items.indexOf(document.activeElement);
      if (idx < 0) return;
      const rtl = getComputedStyle(bar).direction === 'rtl';
      const steps = { ArrowRight: rtl ? -1 : 1, ArrowLeft: rtl ? 1 : -1 };
      let next = -1;
      if (e.key in steps) {
        next = (idx + steps[e.key] + items.length) % items.length;
      } else if (e.key === 'Home') {
        next = 0;
      } else if (e.key === 'End') {
        next = items.length - 1;
      }
      if (next >= 0) {
        e.preventDefault();
        items[next].focus();
      }
    });
  }
}

async function loadPreset(presetId) {
  if (!presetId || presetId === '__local__') return;
  const forest = await fetch(`/api/preset/${encodeURIComponent(presetId)}`).then((r) => r.json());
  const localOpt = presetSelect.querySelector('option[data-local-file="true"]');
  if (localOpt) localOpt.remove();
  clearHistory();
  applyForest(forest, true);
}

function applyForest(forest, fitAfter = false, preferredNodeId = null) {
  state.forest = forest;
  state.ui.pendingParamAction = null;
  rebuildScene();

  syncDocumentTitle(forest);
  editorFilename.textContent = forest.filename || 'Scratchpad.lean';
  leanEditor.value = forest.source || '';
  renderedGutterCount = 0;
  syncEditorGutter();
  renderDiagnostics(forest.diagnostics || []);

  if (forest.engineMode === 'lean4-container-worker') {
    engineBadge.textContent = `${formatShortLeanVersion(forest.leanVersion)} · CONTAINER KERNEL`;
    engineBadge.title = forest.leanVersion || '';
  } else if (forest.engineMode === 'lean4-infotree-kernel') {
    engineBadge.textContent = `${formatShortLeanVersion(forest.leanVersion)} · INFOTREE KERNEL`;
    engineBadge.title = forest.leanVersion || '';
  } else if (forest.engineMode) {
    engineBadge.textContent = `PORTABLE AST FALLBACK`;
  }

  const treeCount = forest.trees?.length ?? 0;
  const openCount = forest.stats?.openGoals ?? 0;
  if (statForestSummary) {
    statForestSummary.textContent = `${treeCount} ${treeCount === 1 ? 'theorem' : 'theorems'} · ${openCount === 0 ? 'proven' : `${openCount} open`}`;
  }
  statNodes.textContent = String(forest.stats?.totalNodes ?? 0);
  const us = forest.parseTimeUs ?? 1;
  statParse.textContent = us >= 1000 ? `${(us / 1000).toFixed(1)} ms` : `${us} µs`;
  statOpenGoals.textContent = `${openCount} OPEN`;

  if (fitAfter) {
    fitForestToScreen(true);
  }

  const candidateId = preferredNodeId || state.ui.selectedNodeId;
  if (candidateId && state.scene?.nodesById.has(candidateId)) {
    selectNode(candidateId, false);
  } else if (forest.trees && forest.trees.length > 0) {
    selectNode(forest.trees[0].rootId, false);
  } else {
    inspectorBody.innerHTML = '<p class="empty-hint">No declarations found. Click "+ Theorem" to create one on the whiteboard.</p>';
  }
}

let sceneEpoch = 0;
let prevFoldPressed = null;
let prevFoldDisabled = null;
let prevArrangeDisabled = null;

function syncToolbarState() {
  const btnFold = document.getElementById('btn-fold-depth');
  const btnArrange = document.getElementById('btn-reset-layout');

  let totalDeep = 0;
  let foldedDeep = 0;
  let hasManualTreeOffsets = false;

  for (const t of state.forest?.trees || []) {
    if (t.rootOffset != null) hasManualTreeOffsets = true;
    for (const n of t.nodes || []) {
      if (n.depth >= 2 && n.premiseIds && n.premiseIds.length > 0) {
        totalDeep++;
        if (n.folded) foldedDeep++;
      }
    }
  }

  const foldDisabled = totalDeep === 0;
  const foldPressed = !foldDisabled && foldedDeep === totalDeep;
  state.deepFolded = foldPressed;

  if (btnFold) {
    if (foldPressed !== prevFoldPressed) {
      prevFoldPressed = foldPressed;
      btnFold.setAttribute('aria-pressed', String(foldPressed));
    }
    if (foldDisabled !== prevFoldDisabled) {
      prevFoldDisabled = foldDisabled;
      btnFold.setAttribute('aria-disabled', String(foldDisabled));
      btnFold.title = foldDisabled
        ? 'No subtrees at depth ≥ 2 in current proof'
        : 'Fold subtrees at depth ≥ 2';
    }
  }

  const arrangeDisabled = !hasManualTreeOffsets;
  if (btnArrange && arrangeDisabled !== prevArrangeDisabled) {
    prevArrangeDisabled = arrangeDisabled;
    btnArrange.setAttribute('aria-disabled', String(arrangeDisabled));
    btnArrange.title = arrangeDisabled
      ? 'All theorem trees are already arranged'
      : 'Re-arrange moved theorem trees without overlap';
  }
}

function rebuildScene() {
  if (!state.forest) return;
  sceneEpoch++;
  state.scene = computeForestLayout(state.forest, {
    orientation: state.orientation,
    compactGamma: state.ui.compactGamma,
  });
  syncToolbarState();
}

function fitForestToScreen(instant = false) {
  if (!state.scene) return;
  const b = state.scene.bounds;
  const w = Math.max(260, b.maxX - b.minX);
  const h = Math.max(180, b.maxY - b.minY);
  const padX = 90;
  const padY = 96;
  const scaleX = Math.max(200, renderer.width - padX * 2) / w;
  const scaleY = Math.max(160, renderer.height - padY * 2) / h;
  const targetZoom = clamp(Math.min(scaleX, scaleY, 1.18), 0.12, 1.45);
  const targetX = (b.minX + b.maxX) * 0.5;
  const targetY = (b.minY + b.maxY) * 0.5;

  if (instant || state.reducedMotion) {
    state.camera.x = state.camera.targetX = targetX;
    state.camera.y = state.camera.targetY = targetY;
    state.camera.zoom = state.camera.targetZoom = targetZoom;
    state.camera.animating = false;
  } else {
    state.camera.targetX = targetX;
    state.camera.targetY = targetY;
    state.camera.targetZoom = targetZoom;
    state.camera.animating = true;
  }
}

function flyToWorld(wx, wy, minZoom = 0.92) {
  const z = Math.max(state.camera.zoom, minZoom);
  if (state.reducedMotion) {
    state.camera.x = state.camera.targetX = wx;
    state.camera.y = state.camera.targetY = wy;
    state.camera.zoom = state.camera.targetZoom = z;
    state.camera.animating = false;
  } else {
    state.camera.targetX = wx;
    state.camera.targetY = wy;
    state.camera.targetZoom = z;
    state.camera.animating = true;
  }
}

function wireCanvasInteractions() {
  canvasStage.addEventListener('wheel', (e) => {
    const activeNoteTa = e.target.closest?.('textarea.v-note-body');
    if (
      activeNoteTa &&
      document.activeElement === activeNoteTa &&
      !e.ctrlKey &&
      !e.metaKey &&
      activeNoteTa.scrollHeight > activeNoteTa.clientHeight + 1
    ) {
      return; // Allow native vertical scrolling inside a focused overflowing note
    }
    e.preventDefault();
    state.camera.animating = false;

    const rect = canvasStage.getBoundingClientRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;

    const isTrackpadGlide = !e.ctrlKey && !e.metaKey && Math.abs(e.deltaX) > 0;
    if (isTrackpadGlide) {
      state.camera.x += e.deltaX / state.camera.zoom;
      state.camera.y += e.deltaY / state.camera.zoom;
      return;
    }

    const worldBefore = renderer.screenToWorld(sx, sy, state.camera);
    const sensitivity = e.ctrlKey ? 0.0085 : 0.0018;
    const factor = Math.exp(-e.deltaY * sensitivity);
    const nextZoom = clamp(state.camera.zoom * factor, 0.08, 4.00);

    state.camera.zoom = nextZoom;
    state.camera.x = worldBefore.x - (sx - renderer.width * 0.5) / nextZoom;
    state.camera.y = worldBefore.y - (sy - renderer.height * 0.5) / nextZoom;
  }, { passive: false });

  canvasStage.addEventListener('dblclick', (e) => {
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card')) return;
    if (!state.scene) return;
    const rect = canvasStage.getBoundingClientRect();
    const world = renderer.screenToWorld(e.clientX - rect.left, e.clientY - rect.top, state.camera);
    const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
      it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub'
    );
    if (hit) {
      if (hit.kind === 'stub') {
        pushCurrentStateToUndo('Snap branch back');
        resetNodePin(hit.ref.targetNodeId);
        return;
      }
      const nodeId = hit.kind === 'bar' ? hit.ref.nodeId : hit.ref.id;
      toggleFoldNode(nodeId);
    }
  });

  const NOTE_COLOR_CYCLE = ['mint', 'amber', 'sky'];
  const supportsFieldSizing = typeof CSS !== 'undefined' && CSS.supports?.('field-sizing', 'content');
  let activeNoteEdit = null;
  let lastNoteCompositionEndAt = null;

  const isNoteImeConfirming = (e) =>
    e.isComposing ||
    e.keyCode === 229 ||
    (lastNoteCompositionEndAt !== null && Math.abs(e.timeStamp - lastNoteCompositionEndAt) < 50);

  domOverlay.addEventListener('click', (e) => {
    const actionBtn = e.target.closest('[data-action]');
    if (!actionBtn) return;
    if (actionBtn.dataset.action === 'del-note') {
      e.stopPropagation();
      deleteBoardNote(actionBtn.dataset.noteId);
    } else if (actionBtn.dataset.action === 'cycle-note-color') {
      e.stopPropagation();
      const nt = state.forest?.notes?.find((n) => n.id === actionBtn.dataset.noteId);
      if (!nt) return;
      pushCurrentStateToUndo('Change note color');
      const curIdx = NOTE_COLOR_CYCLE.indexOf(nt.color || 'mint');
      nt.color = NOTE_COLOR_CYCLE[(curIdx + 1) % NOTE_COLOR_CYCLE.length];
      const card = actionBtn.closest('.v-board-note');
      if (card) card.dataset.color = nt.color;
      rebuildScene();
    }
  });

  domOverlay.addEventListener('mouseover', (e) => {
    const sub = e.target.closest('.subexpr');
    state.ui.hoveredSymbol = sub ? sub.dataset.subexpr || '' : '';
  });
  domOverlay.addEventListener('mouseout', (e) => {
    if (e.target.closest('.subexpr')) {
      state.ui.hoveredSymbol = '';
    }
  });

  domOverlay.addEventListener('focusin', (e) => {
    const card = e.target.closest('.v-board-note');
    if (!card || !state.forest?.notes) return;
    const noteId = card.dataset.noteId;
    if (activeNoteEdit && activeNoteEdit.noteId === noteId) return;
    const nt = state.forest.notes.find((n) => n.id === noteId);
    if (!nt) return;
    activeNoteEdit = {
      noteId,
      snap: captureSnapshot('Edit note'),
      origBody: nt.body ?? '',
    };
  });

  domOverlay.addEventListener('focusout', (e) => {
    const card = e.target.closest('.v-board-note');
    if (!card) return;
    if (e.relatedTarget && card.contains(e.relatedTarget)) return;
    const nt = state.forest?.notes?.find((n) => n.id === card.dataset.noteId);
    if (nt && activeNoteEdit && activeNoteEdit.noteId === nt.id) {
      if ((nt.body ?? '') !== activeNoteEdit.origBody) {
        commitUndoSnapshot(activeNoteEdit.snap);
      }
      if (card.offsetHeight > 0) {
        nt._worldH = Math.round(card.offsetHeight / state.camera.zoom);
      }
      rebuildScene();
    }
    activeNoteEdit = null;
  });

  domOverlay.addEventListener('compositionend', (e) => {
    if (e.target.closest('.v-board-note')) {
      lastNoteCompositionEndAt = e.timeStamp;
    }
  });

  domOverlay.addEventListener('keydown', (e) => {
    const card = e.target.closest('.v-board-note');
    if (!card) return;

    if (e.key === 'Escape') {
      if (isNoteImeConfirming(e)) return;
      e.preventDefault();
      e.stopPropagation();
      e.target.blur();
      return;
    }

    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      e.stopPropagation();
      e.target.blur();
    }
  });

  domOverlay.addEventListener('input', (e) => {
    const noteBody = e.target.closest('.v-note-body');
    if (noteBody && state.forest?.notes) {
      const nt = state.forest.notes.find((n) => n.id === noteBody.dataset.noteId);
      if (nt) {
        nt.body = noteBody.value || '';
        if (!supportsFieldSizing) {
          noteBody.style.height = 'auto';
          noteBody.style.height = `${noteBody.scrollHeight}px`;
        }
        const card = noteBody.closest('.v-board-note');
        if (card) {
          card.dataset.contentSig = `${nt.color || 'mint'}|${nt.body}`;
          if (card.offsetHeight > 0) {
            nt._worldH = Math.round(card.offsetHeight / state.camera.zoom);
          }
        }
      }
    }
  });

  canvasStage.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card') || e.target.closest('.perf-card')) return;
    if (e.target.closest('[data-action]') || e.target.closest('textarea, input, [contenteditable="true"]')) return;

    const rect = canvasStage.getBoundingClientRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;
    const world = renderer.screenToWorld(sx, sy, state.camera);
    state.camera.animating = false;

    const forcePan = state.toolMode === 'pan' || state.spaceHeld || e.button === 1;

    if (e.button === 2 || (e.button === 0 && e.ctrlKey)) {
      return;
    }

    const preDragSnap = captureSnapshot('Move on canvas');

    if (!forcePan && state.scene) {
      const noteCard = e.target.closest('.v-board-note');
      if (noteCard) {
        const nt = state.forest.notes.find((x) => x.id === noteCard.dataset.noteId);
        if (nt) {
          state.drag = {
            kind: 'note',
            noteRef: nt,
            startSx: sx,
            startSy: sy,
            origX: nt.x,
            origY: nt.y,
            moved: false,
            preSnap: preDragSnap,
          };
          canvasStage.classList.add('is-dragging');
          canvasStage.setPointerCapture(e.pointerId);
          return;
        }
      }

      const hit = state.scene.rtree.hitTest(world.x, world.y, (item) =>
        item.kind === 'node' || item.kind === 'caption' || item.kind === 'bar' || item.kind === 'stub' || item.kind === 'note'
      );

      if (hit && hit.kind === 'stub') {
        selectNode(hit.ref.targetNodeId, false);
        return;
      }

      if (hit && hit.kind === 'bar' && world.x >= hit.ref.x2 + 2) {
        if (hit.ref.status === 'open') {
          selectNode(hit.ref.nodeId, false);
          openNodeContextMenu(hit.ref.nodeId, e.clientX, e.clientY);
        } else {
          toggleFoldNode(hit.ref.nodeId);
        }
        return;
      }

      if (hit && hit.kind === 'caption') {
        const cap = hit.ref;
        const rawTree = state.forest.trees.find((t) => t.id === cap.treeId);
        const layoutTree = state.scene.treesById.get(cap.treeId);
        const onPort = cap.canConnect && Math.hypot(world.x - cap.portX, world.y - cap.portY) <= 13;

        if (rawTree && layoutTree && (onPort || (e.shiftKey && cap.canConnect))) {
          if (layoutTree.rootPlaced) selectNode(layoutTree.rootPlaced.id, false);
          state.drag = {
            kind: 'connect-lemma',
            fromTreeId: rawTree.id,
            fromTreeName: rawTree.name,
            startX: cap.portX,
            startY: cap.portY,
            startSx: sx,
            startSy: sy,
            targetNodeId: null,
            moved: true,
          };
          state.ui.activeConnectDrag = {
            fromTreeId: rawTree.id,
            x1: cap.portX,
            y1: cap.portY,
            x2: world.x,
            y2: world.y,
            hasTarget: false,
          };
          canvasStage.setPointerCapture(e.pointerId);
          return;
        }

        if (rawTree && layoutTree) {
          if (layoutTree.rootPlaced) selectNode(layoutTree.rootPlaced.id, false);
          state.drag = {
            kind: 'tree',
            treeRef: rawTree,
            startSx: sx,
            startSy: sy,
            origX: 0,
            origY: 0,
            moved: false,
            preSnap: preDragSnap,
          };
          canvasStage.classList.add('is-dragging');
          canvasStage.setPointerCapture(e.pointerId);
          return;
        }
      }

      if (hit && hit.kind === 'node') {
        const placedNode = hit.ref;
        selectNode(placedNode.id, false);
        const rawTree = state.forest.trees.find((t) => t.id === placedNode.treeId);

        if (placedNode.isRoot && rawTree && e.shiftKey && rawTree.declKind !== 'example') {
          state.drag = {
            kind: 'connect-lemma',
            fromTreeId: rawTree.id,
            fromTreeName: rawTree.name,
            startX: placedNode.cx,
            startY: placedNode.cy,
            startSx: sx,
            startSy: sy,
            targetNodeId: null,
            moved: true,
          };
          state.ui.activeConnectDrag = {
            fromTreeId: rawTree.id,
            x1: placedNode.cx,
            y1: placedNode.cy,
            x2: world.x,
            y2: world.y,
            hasTarget: false,
          };
          canvasStage.setPointerCapture(e.pointerId);
          return;
        }

        if (placedNode.isRoot && rawTree) {
          state.drag = {
            kind: 'tree',
            treeRef: rawTree,
            startSx: sx,
            startSy: sy,
            origX: 0,
            origY: 0,
            moved: false,
            preSnap: preDragSnap,
          };
        } else if (rawTree) {
          const rawNode = rawTree.nodes.find((n) => n.id === placedNode.id);
          if (rawNode) {
            state.drag = {
              kind: 'branch',
              nodeRef: rawNode,
              startSx: sx,
              startSy: sy,
              origX: 0,
              origY: 0,
              origWorldCx: placedNode.cx,
              origWorldCy: placedNode.cy,
              moved: false,
              preSnap: preDragSnap,
            };
          }
        }
        canvasStage.classList.add('is-dragging');
        canvasStage.setPointerCapture(e.pointerId);
        return;
      }
    }

    state.drag = {
      kind: 'pan',
      startSx: sx,
      startSy: sy,
      origX: state.camera.x,
      origY: state.camera.y,
      moved: false,
    };
    canvasStage.classList.add('is-dragging');
    canvasStage.setPointerCapture(e.pointerId);
  });

  canvasStage.addEventListener('pointermove', (e) => {
    const rect = canvasStage.getBoundingClientRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;

    if (!state.drag) {
      if (isContextMenuOpen()) return;
      if (state.scene) {
        const world = renderer.screenToWorld(sx, sy, state.camera);
        const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
          it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub' || it.kind === 'caption'
        );
        state.ui.hoveredNodeId = hit && hit.kind === 'node' ? hit.ref.id : null;
        state.ui.hoveredBarNodeId = hit && hit.kind === 'bar' && world.x >= hit.ref.x2 + 2 ? hit.ref.nodeId : null;
        state.ui.hoveredStubTargetId = hit && hit.kind === 'stub' ? hit.ref.targetNodeId : null;
        const onPort = hit && hit.kind === 'caption' && hit.ref.canConnect &&
          Math.hypot(world.x - hit.ref.portX, world.y - hit.ref.portY) <= 13;
        state.ui.hoveredCapPortTreeId = onPort ? hit.ref.treeId : null;

        if (onPort) {
          canvasStage.style.cursor = 'crosshair';
        } else if (state.ui.hoveredBarNodeId || state.ui.hoveredStubTargetId) {
          canvasStage.style.cursor = 'pointer';
        } else {
          canvasStage.style.cursor = '';
        }
      }
      return;
    }

    if (state.drag.kind === 'connect-lemma') {
      const world = renderer.screenToWorld(sx, sy, state.camera);
      let matchedTarget = null;
      if (state.scene) {
        const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
          (it.kind === 'node' && it.ref.canEdit && it.ref.treeId !== state.drag.fromTreeId) ||
          (it.kind === 'bar' && it.ref.status === 'open')
        );
        if (hit) {
          const candNode = hit.kind === 'bar'
            ? state.scene.nodesById.get(hit.ref.nodeId)
            : hit.ref;
          if (candNode && candNode.canEdit && candNode.treeId !== state.drag.fromTreeId) {
            matchedTarget = candNode;
          }
        }
      }
      state.drag.targetNodeId = matchedTarget ? matchedTarget.id : null;
      state.ui.connectTargetNodeId = state.drag.targetNodeId;
      state.ui.activeConnectDrag = {
        fromTreeId: state.drag.fromTreeId,
        x1: state.drag.startX,
        y1: state.drag.startY,
        x2: matchedTarget ? matchedTarget.cx : world.x,
        y2: matchedTarget ? matchedTarget.cy : world.y,
        hasTarget: Boolean(matchedTarget),
      };
      return;
    }

    const dxScreen = sx - state.drag.startSx;
    const dyScreen = sy - state.drag.startSy;
    if (Math.abs(dxScreen) > 2 || Math.abs(dyScreen) > 2) {
      if (!state.drag.moved) {
        state.drag.moved = true;
        if (state.drag.kind === 'tree') {
          materializeAllAutoTreeOffsets();
          state.drag.origX = state.drag.treeRef.rootOffset.x;
          state.drag.origY = state.drag.treeRef.rootOffset.y;
        } else if (state.drag.kind === 'branch') {
          materializeAllAutoTreeOffsets();
          if (!state.drag.nodeRef.pinOffset) state.drag.nodeRef.pinOffset = { x: 0, y: 0 };
          state.drag.origX = state.drag.nodeRef.pinOffset.x;
          state.drag.origY = state.drag.nodeRef.pinOffset.y;
        }
      }
    }
    if (!state.drag.moved) return;

    const dxWorld = dxScreen / state.camera.zoom;
    const dyWorld = dyScreen / state.camera.zoom;

    if (state.drag.kind === 'pan') {
      state.camera.x = state.drag.origX - dxWorld;
      state.camera.y = state.drag.origY - dyWorld;
    } else if (state.drag.kind === 'tree') {
      state.drag.treeRef.rootOffset.x = state.drag.origX + dxWorld;
      state.drag.treeRef.rootOffset.y = state.drag.origY + dyWorld;
      rebuildScene();
    } else if (state.drag.kind === 'branch') {
      state.drag.nodeRef._draggingPinned = true;
      const targetWorldCx = state.drag.origWorldCx + dxWorld;
      const targetWorldCy = state.drag.origWorldCy + dyWorld;
      state.drag.nodeRef.pinOffset.x = state.drag.origX + dxWorld;
      state.drag.nodeRef.pinOffset.y = state.drag.origY + dyWorld;
      rebuildScene();

      // Compensate for any parent width collapse on detach so the dragged premise stays glued to the cursor
      const placedAfter = state.scene?.nodesById.get(state.drag.nodeRef.id);
      if (placedAfter) {
        const driftX = targetWorldCx - placedAfter.cx;
        const driftY = targetWorldCy - placedAfter.cy;
        if (Math.abs(driftX) > 0.1 || Math.abs(driftY) > 0.1) {
          state.drag.origX += driftX;
          state.drag.origY += driftY;
          state.drag.nodeRef.pinOffset.x = state.drag.origX + dxWorld;
          state.drag.nodeRef.pinOffset.y = state.drag.origY + dyWorld;
          rebuildScene();
        }
      }
    } else if (state.drag.kind === 'note') {
      state.drag.noteRef.x = state.drag.origX + dxWorld;
      state.drag.noteRef.y = state.drag.origY + dyWorld;
      rebuildScene();
    }
  });

  const endDrag = async (e) => {
    if (!state.drag) return;
    const wasMoved = state.drag.moved;
    const dragKind = state.drag.kind;
    const draggedNodeRef = state.drag.nodeRef;
    const connectFromName = state.drag.fromTreeName;
    const connectTargetId = state.drag.targetNodeId;
    const preSnap = state.drag.preSnap;
    if (draggedNodeRef) {
      delete draggedNodeRef._draggingPinned;
    }
    state.ui.activeConnectDrag = null;
    state.ui.connectTargetNodeId = null;
    canvasStage.classList.remove('is-dragging');
    try { canvasStage.releasePointerCapture(e.pointerId); } catch {}
    state.drag = null;

    if (dragKind === 'connect-lemma') {
      if (connectFromName && connectTargetId) {
        state.ui.showLinks = true;
        document.getElementById('btn-toggle-links')?.setAttribute('aria-pressed', 'true');
        await mutateProof({
          operation: 'connect_lemma',
          declName: connectFromName,
          nodeId: connectTargetId,
        }).catch(() => {});
      }
      return;
    }

    // Snap back inline automatically if the user drops a detached branch back onto its own `⊢ φ` stub!
    if (wasMoved && dragKind === 'branch' && draggedNodeRef && state.scene?.stubs) {
      const curPlaced = state.scene.nodesById.get(draggedNodeRef.id);
      const ownStub = state.scene.stubs.find((s) => s.targetNodeId === draggedNodeRef.id);
      if (curPlaced && ownStub && Math.hypot(curPlaced.cx - ownStub.cx, curPlaced.cy - ownStub.cy) < 28) {
        draggedNodeRef.pinOffset = null;
        rebuildScene();
        announceStatus('Branch snapped back into tree');
      }
    }

    if (wasMoved && dragKind !== 'pan' && preSnap) {
      commitUndoSnapshot(preSnap);
    }
    if (wasMoved && dragKind === 'branch' && state.ui.selectedNodeId) {
      const updated = state.scene?.nodesById.get(state.ui.selectedNodeId);
      if (updated) renderInspector(updated);
    }
  };
  canvasStage.addEventListener('pointerup', endDrag);
  canvasStage.addEventListener('pointercancel', endDrag);

  // Right-click contextual menu across the entire whiteboard:
  // 1. Sequent / Inference Bar / Stub -> Node Proof Menu
  // 2. Theorem Caption Pill -> Theorem Menu
  // 3. Empty Canvas -> Whiteboard Creation & View Menu (places new theorem/note right at cursor!)
  canvasStage.addEventListener('contextmenu', (e) => {
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card') || e.target.closest('.perf-card')) return;
    if (e.target.closest('textarea, input, [contenteditable="true"]')) return; // Preserve native Copy/Paste inside note fields!
    if (!state.scene) return;

    e.preventDefault();
    const rect = canvasStage.getBoundingClientRect();
    const world = renderer.screenToWorld(e.clientX - rect.left, e.clientY - rect.top, state.camera);
    const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
      it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub' || it.kind === 'caption'
    );

    if (hit && hit.kind === 'caption') {
      const layoutTree = state.scene.treesById.get(hit.ref.treeId);
      if (layoutTree?.rootPlaced) selectNode(layoutTree.rootPlaced.id, false);
      openTheoremContextMenu(hit.ref.treeId, e.clientX, e.clientY);
      return;
    }

    if (hit) {
      const nid = hit.kind === 'stub'
        ? hit.ref.targetNodeId
        : (hit.kind === 'bar' ? hit.ref.nodeId : hit.ref.id);
      selectNode(nid, false);
      openNodeContextMenu(nid, e.clientX, e.clientY, hit.kind === 'stub');
      return;
    }

    openCanvasContextMenu(world.x, world.y, e.clientX, e.clientY);
  });

  // Minimap click / drag navigation
  let miniDragging = false;
  const jumpFromMinimap = (e) => {
    const t = renderer.minimapTransform;
    if (!t) return;
    const rect = minimapCanvas.getBoundingClientRect();
    const mx = (e.clientX - rect.left) * renderer.dpr;
    const my = (e.clientY - rect.top) * renderer.dpr;
    state.camera.animating = false;
    state.camera.x = (mx - t.mw * 0.5) / t.scale + t.cx;
    state.camera.y = (my - t.mh * 0.5) / t.scale + t.cy;
  };
  minimapCanvas.addEventListener('pointerdown', (e) => {
    miniDragging = true;
    minimapCanvas.setPointerCapture(e.pointerId);
    jumpFromMinimap(e);
  });
  minimapCanvas.addEventListener('pointermove', (e) => {
    if (miniDragging) jumpFromMinimap(e);
  });
  minimapCanvas.addEventListener('pointerup', () => { miniDragging = false; });
}

function materializeAllAutoTreeOffsets() {
  if (!state.forest || !state.scene) return;
  for (const t of state.forest.trees) {
    if (!t.rootOffset) {
      const placed = state.scene.treesById.get(t.id);
      if (placed) {
        t.rootOffset = { x: placed.baseX, y: placed.baseY };
      }
    }
  }
}

function toggleFoldNode(nodeId) {
  if (!state.forest) return;
  for (const t of state.forest.trees) {
    const n = t.nodes.find((x) => x.id === nodeId);
    if (n && n.premiseIds && n.premiseIds.length > 0) {
      n.folded = !n.folded;
      rebuildScene();
      const placed = state.scene?.nodesById.get(nodeId);
      if (placed && state.ui.selectedNodeId === nodeId) renderInspector(placed);
      announceStatus(n.folded ? 'Subtree folded' : 'Subtree unfolded');
      return;
    }
  }
}

function resetNodePin(nodeId) {
  if (!state.forest) return;
  for (const t of state.forest.trees) {
    const n = t.nodes.find((x) => x.id === nodeId);
    if (n) {
      n.pinOffset = null;
      rebuildScene();
      const placed = state.scene?.nodesById.get(nodeId);
      if (placed) renderInspector(placed);
      announceStatus('Branch snapped back to tree');
      return;
    }
  }
}

function deleteBoardNote(noteId) {
  if (!state.forest?.notes) return;
  pushCurrentStateToUndo('Remove note');
  state.forest.notes = state.forest.notes.filter((n) => n.id !== noteId);
  rebuildScene();
  announceStatus('Note removed');
}

function selectNode(nodeId, fly = false) {
  state.ui.selectedNodeId = nodeId;
  const node = state.scene?.nodesById.get(nodeId);
  if (!node) return;

  state.ui.activeSourceLine = node.sourceLine || 0;
  syncEditorGutter(true);
  renderInspector(node);

  if (fly) {
    flyToWorld(node.cx, node.cy, 0.95);
  }
}

function wireInspectorActions() {
  inspectorBody.addEventListener('click', async (e) => {
    const ruleBtn = e.target.closest('[data-rule-idx]');
    if (ruleBtn && state.ui.selectedNodeId) {
      const node = state.scene?.nodesById.get(state.ui.selectedNodeId);
      const act = node?.actions?.[Number(ruleBtn.dataset.ruleIdx)];
      if (!node || !act) return;
      if (act.needsInput) {
        state.ui.pendingParamAction = act;
        renderInspector(node);
        const inp = document.getElementById('insp-param-input');
        inp?.focus();
        return;
      }
      await mutateProof({
        operation: 'apply_tactic',
        nodeId: node.id,
        actionId: act.id,
        tactic: act.tactic,
      });
      return;
    }

    const btn = e.target.closest('[data-insp-action]');
    if (!btn) return;
    const act = btn.dataset.inspAction;
    const nid = btn.dataset.nodeId;
    if (act === 'fold') toggleFoldNode(nid);
    else if (act === 'unpin') {
      pushCurrentStateToUndo('Snap branch back');
      resetNodePin(nid);
    } else if (act === 'prune') {
      await mutateProof({
        operation: 'prune_node',
        nodeId: nid,
      });
    } else if (act === 'extract-lemma') {
      const node = state.scene?.nodesById.get(nid);
      if (node) openExtractLemmaModal(node);
    } else if (act === 'cancel-param') {
      state.ui.pendingParamAction = null;
      const node = state.scene?.nodesById.get(nid);
      if (node) renderInspector(node);
    } else if (act === 'undo') {
      await performUndo();
    }
  });

  inspectorBody.addEventListener('submit', async (e) => {
    if (e.target.id === 'insp-tactic-form') {
      e.preventDefault();
      const inp = document.getElementById('insp-tactic-input');
      const tac = inp?.value.trim() || '';
      if (!tac || !state.ui.selectedNodeId) return;
      await mutateProof({
        operation: 'apply_tactic',
        nodeId: state.ui.selectedNodeId,
        actionId: 'custom_tactic',
        tactic: tac,
      });
    } else if (e.target.id === 'insp-param-form') {
      e.preventDefault();
      const inp = document.getElementById('insp-param-input');
      const val = inp?.value.trim() || '';
      const act = state.ui.pendingParamAction;
      if (!val || !act || !state.ui.selectedNodeId) return;
      await mutateProof({
        operation: 'apply_tactic',
        nodeId: state.ui.selectedNodeId,
        actionId: act.id,
        tactic: act.tactic,
        userInput: val,
      });
    }
  });
}

function renderInspector(node) {
  const meta = statusBadgeMeta(node);
  inspRuleKind.textContent = `${node.treeName} · L${node.sourceLine}`;

  const hasErr = Boolean(node.hasError && node.errors?.length);
  const statusIconId = node.status === 'open' ? 'prfrst-ico-open-goal' : 'prfrst-ico-check';
  const statusTone = hasErr
    ? 'tone-error'
    : (node.status === 'open' ? 'tone-open' : 'tone-proven');

  const hypsHtml = (node.hypotheses && node.hypotheses.length > 0)
    ? node.hypotheses.map((h) =>
        `<div class="${h.isNew ? 'insp-hyp-new' : ''}">${formatFormulaHTML(h.name)} : ${formatFormulaHTML(h.type)}</div>`
      ).join('')
    : `<div>∅ (empty context)</div>`;

  const canFold = node.premiseIds && node.premiseIds.length > 0;
  const foldBtn = canFold
    ? `<button type="button" class="flat-btn compact" data-insp-action="fold" data-node-id="${escapeHTML(node.id)}">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-fold"></use></svg>
         <span>${node.folded ? `Unfold (+${node.hiddenCount})` : 'Fold Premises'}</span>
       </button>`
    : '';
  const unpinBtn = node.isPinned
    ? `<button type="button" class="flat-btn compact" data-insp-action="unpin" data-node-id="${escapeHTML(node.id)}">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-arrange"></use></svg>
         <span>Snap Back</span>
       </button>`
    : '';
  const pruneBtn = node.canPrune
    ? `<button type="button" class="flat-btn compact danger-subtle" data-insp-action="prune" data-node-id="${escapeHTML(node.id)}" title="Reset this tactic step and its premises back to an open sorry goal">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-reset"></use></svg>
         <span>Reset to sorry</span>
       </button>`
    : '';
  const extractBtn = (node.canEdit && !hasErr)
    ? `<button type="button" class="flat-btn compact" data-insp-action="extract-lemma" data-node-id="${escapeHTML(node.id)}" title="Extract this open subgoal as a standalone theorem tree on the whiteboard">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-extract"></use></svg>
         <span>Extract Theorem…</span>
       </button>`
    : '';
  const actionsRow = (foldBtn || unpinBtn || pruneBtn || extractBtn)
    ? `<div class="insp-actions">${foldBtn}${unpinBtn}${extractBtn}${pruneBtn}</div>`
    : '';

  let errorBoxHtml = '';
  if (hasErr) {
    const combinedMsg = node.errors.map((d) => `L${d.line}: ${d.message}`).join('\n\n');
    const undoBtn = state.history.undoStack.length > 0
      ? `<button type="button" class="flat-btn compact" data-insp-action="undo" data-node-id="${escapeHTML(node.id)}">
           <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-undo"></use></svg>
           <span>Undo ⌘Z</span>
         </button>`
      : '';
    errorBoxHtml = `
      <div class="insp-error-box">
        <div class="insp-error-head">
          <span><span role="img" aria-label="Error">!</span> Kernel Error · L${node.errors[0].line}</span>
          ${undoBtn}
        </div>
        <pre id="insp-kernel-error" class="insp-error-pre">${escapeHTML(combinedMsg)}</pre>
      </div>
    `;
  }

  let editSectionHtml = '';
  if (node.canEdit) {
    const chipsHtml = (node.actions || []).map((act, idx) => `
      <button
        type="button"
        class="rule-chip${act.recommended ? ' is-recommended' : ''}"
        data-rule-idx="${idx}"
        title="${escapeHTML(act.description || act.tactic)}"
      >
        <span class="rule-sym">${escapeHTML(act.ruleSymbol || 'Rule')}</span>
        <span>${escapeHTML(act.label)}</span>
      </button>
    `).join('');

    const paramAct = state.ui.pendingParamAction;
    const paramFormHtml = paramAct
      ? `<form id="insp-param-form" class="tactic-form" aria-label="Rule parameter">
           <label for="insp-param-input" class="field-label">${escapeHTML(paramAct.inputLabel || 'Parameter')}</label>
           <div class="tactic-input-row">
             <input
               type="text"
               id="insp-param-input"
               name="param"
               class="flat-input code-input"
               required
               placeholder="${escapeHTML(paramAct.placeholder || '')}"
               autocorrect="off"
               autocapitalize="none"
               spellcheck="false"
               enterkeyhint="done"
             >
             <button type="submit" class="flat-btn primary compact">Apply</button>
             <button type="button" class="flat-btn compact" data-insp-action="cancel-param" data-node-id="${escapeHTML(node.id)}">Cancel</button>
           </div>
         </form>`
      : '';

    const prefillTac = state.ui.lastFailedTactic?.nodeId === node.id
      ? state.ui.lastFailedTactic.tactic
      : (hasErr && node.ruleKind !== 'open' ? node.rawTactic : '');
    const ariaInvalidAttr = hasErr
      ? ' aria-invalid="true" aria-describedby="insp-kernel-error"'
      : ' aria-invalid="false"';

    editSectionHtml = `
      <div class="insp-group">
        <span class="insp-k ${hasErr ? 'tone-error' : 'tone-open'}">
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-wand"></use></svg>
          <span>${hasErr ? 'Fix or Replace Tactic' : 'Apply Inference Rule'}</span>
        </span>
        <div class="rule-palette">${chipsHtml}</div>
        ${paramFormHtml}
        <form id="insp-tactic-form" class="tactic-form" aria-label="Custom prover tactic">
          <label for="insp-tactic-input" class="insp-k">Custom Tactic</label>
          <div class="tactic-input-row">
            <input
              type="text"
              id="insp-tactic-input"
              name="tactic"
              class="flat-input code-input"
              required
              value="${escapeHTML(prefillTac)}"
              placeholder="e.g. apply hQR, rw [h], omega"
              autocorrect="off"
              autocapitalize="none"
              spellcheck="false"
              enterkeyhint="done"${ariaInvalidAttr}
            >
            <button type="submit" class="flat-btn primary compact">Apply</button>
          </div>
        </form>
      </div>
    `;
  }

  inspectorBody.innerHTML = `
    <div class="insp-group">
      <span class="insp-k ${statusTone}">
        <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#${statusIconId}"></use></svg>
        <span>Rule · ${escapeHTML(meta.label)}</span>
      </span>
      <div class="insp-code">${escapeHTML(node.ruleName)} &nbsp;—&nbsp; ${escapeHTML(node.rawTactic)}</div>
      ${actionsRow}
    </div>
    ${errorBoxHtml}
    ${editSectionHtml}
    <div class="insp-group">
      <span class="insp-k">Conclusion</span>
      <div class="insp-math">⊢ ${formatFormulaHTML(node.goal)}</div>
    </div>
    <div class="insp-group">
      <span class="insp-k">Context Γ (${node.hypotheses?.length || 0})</span>
      <div class="insp-hyps">${hypsHtml}</div>
    </div>
  `;
}

function wireToolbarAndShortcuts() {
  presetSelect.addEventListener('change', () => {
    loadPreset(presetSelect.value);
  });

  // Font Size Setting Controls (`85%` – `150%` across UI, Editor, and Derivation Trees)
  fontScaleRange?.addEventListener('input', () => {
    applyFontScale(Number(fontScaleRange.value), true);
  });
  btnFontDec?.addEventListener('click', () => {
    applyFontScale(state.ui.fontScalePct - 5, true);
  });
  btnFontInc?.addEventListener('click', () => {
    applyFontScale(state.ui.fontScalePct + 5, true);
  });
  document.querySelectorAll('.font-preset-btn').forEach((btn) => {
    btn.addEventListener('click', () => {
      applyFontScale(Number(btn.dataset.fontPct), true);
    });
  });
  if (btnFontSize && fontSizePopover && typeof fontSizePopover.showPopover !== 'function') {
    btnFontSize.addEventListener('click', () => {
      fontSizePopover.classList.toggle('is-manual-open');
    });
  }

  // Theme toggle (Dark Graphite vs Paper Light) with atomic single-frame switch
  const btnTheme = document.getElementById('btn-theme');
  btnTheme.addEventListener('click', () => {
    const next = state.ui.theme === 'dark' ? 'light' : 'dark';
    applyTheme(next, true);
  });

  // Pointer mode buttons
  const modeBtns = document.querySelectorAll('[data-tool]');
  modeBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      state.toolMode = btn.dataset.tool;
      modeBtns.forEach((b) => b.setAttribute('aria-pressed', String(b === btn)));
    });
  });

  // Orientation toggles
  const btnGentzen = document.getElementById('btn-orient-gentzen');
  const btnTopdown = document.getElementById('btn-orient-topdown');
  const setOrientation = (orient) => {
    state.orientation = orient;
    btnGentzen.setAttribute('aria-pressed', String(orient === 'gentzen'));
    btnTopdown.setAttribute('aria-pressed', String(orient === 'topdown'));
    if (state.forest) {
      for (const t of state.forest.trees) t.rootOffset = null;
    }
    rebuildScene();
    fitForestToScreen(false);
  };
  btnGentzen.addEventListener('click', () => setOrientation('gentzen'));
  btnTopdown.addEventListener('click', () => setOrientation('topdown'));

  // Compact Gamma toggle
  const btnGamma = document.getElementById('btn-compact-gamma');
  btnGamma.addEventListener('click', () => {
    state.ui.compactGamma = !state.ui.compactGamma;
    btnGamma.setAttribute('aria-pressed', String(state.ui.compactGamma));
    if (state.forest) {
      for (const t of state.forest.trees) t.rootOffset = null;
    }
    rebuildScene();
    fitForestToScreen(false);
  });

  // Cross-theorem Links toggle
  const btnLinks = document.getElementById('btn-toggle-links');
  btnLinks.addEventListener('click', () => {
    state.ui.showLinks = !state.ui.showLinks;
    btnLinks.setAttribute('aria-pressed', String(state.ui.showLinks));
  });

  // Add New Theorem on Whiteboard
  document.getElementById('btn-new-theorem').addEventListener('click', () => {
    openNewTheoremModal();
  });

  btnUndo.addEventListener('click', () => performUndo());
  btnRedo.addEventListener('click', () => performRedo());

  // Add Freeform Whiteboard Note (staggered at viewport center & focused immediately)
  document.getElementById('btn-add-note').addEventListener('click', () => {
    addBoardNoteAt(state.camera.x - 134, state.camera.y - 54, { autoZoom: true, stagger: true });
  });

  const btnFoldDepth = document.getElementById('btn-fold-depth');
  btnFoldDepth.addEventListener('click', () => {
    if (!state.forest || btnFoldDepth.getAttribute('aria-disabled') === 'true') return;
    const nextFolded = !state.deepFolded;
    pushCurrentStateToUndo(nextFolded ? 'Fold deep subtrees' : 'Expand deep subtrees');
    for (const t of state.forest.trees) {
      for (const n of t.nodes) {
        if (n.depth >= 2 && n.premiseIds && n.premiseIds.length > 0) {
          n.folded = nextFolded;
        }
      }
    }
    rebuildScene();
    if (state.ui.selectedNodeId) {
      const sel = state.scene?.nodesById.get(state.ui.selectedNodeId);
      if (sel) renderInspector(sel);
    }
    announceStatus(nextFolded ? 'Folded deep subtrees' : 'Expanded deep subtrees');
  });

  const btnResetLayout = document.getElementById('btn-reset-layout');
  btnResetLayout.addEventListener('click', () => {
    if (!state.forest || btnResetLayout.getAttribute('aria-disabled') === 'true') return;
    pushCurrentStateToUndo('Arrange trees');
    for (const t of state.forest.trees) {
      t.rootOffset = null;
    }
    rebuildScene();
    fitForestToScreen(false);
    announceStatus('Arranged theorem trees without overlap');
  });

  document.getElementById('btn-fit').addEventListener('click', () => {
    fitForestToScreen(false);
    announceStatus('Fitted proof forest to viewport');
  });

  const btnDrawer = document.getElementById('btn-toggle-drawer');
  btnDrawer.addEventListener('click', () => {
    const collapsed = workspaceLayout.classList.toggle('drawer-collapsed');
    btnDrawer.setAttribute('aria-pressed', String(!collapsed));
    renderer.resize();
  });

  window.addEventListener('keydown', (e) => {
    if (e.code === 'Space' && !isEditingText(e.target)) {
      state.spaceHeld = true;
    }
    if ((e.metaKey || e.ctrlKey) && !isEditingText(e.target) && (e.key === 'z' || e.key === 'Z')) {
      e.preventDefault();
      if (e.shiftKey) performRedo();
      else performUndo();
      return;
    }
    if ((e.metaKey || e.ctrlKey) && !isEditingText(e.target) && (e.key === 'y' || e.key === 'Y')) {
      e.preventDefault();
      performRedo();
      return;
    }
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      elaborateEditorSource();
      return;
    }
    if (isEditingText(e.target) || exportDialog.open || theoremDialog.open) return;

    if (e.key === 'f' || e.key === 'F') fitForestToScreen(false);
    else if (e.key === 'b' || e.key === 'B') btnDrawer.click();
    else if (e.key === 'v' || e.key === 'V') modeBtns[0].click();
    else if (e.key === 'h' || e.key === 'H') modeBtns[1].click();
    else if (e.key === 'n' || e.key === 'N') document.getElementById('btn-add-note').click();
    else if (e.key === 't' || e.key === 'T') openNewTheoremModal();
  });
  window.addEventListener('keyup', (e) => {
    if (e.code === 'Space') state.spaceHeld = false;
  });
}

function isEditingText(target) {
  if (!target) return false;
  const tag = target.tagName;
  return tag === 'TEXTAREA' || tag === 'INPUT' || target.isContentEditable;
}

function wireEditorAndExport() {
  leanEditor.addEventListener('scroll', () => {
    lineGutter.scrollTop = leanEditor.scrollTop;
  });

  leanEditor.addEventListener('input', () => {
    syncEditorGutter();
  });

  leanEditor.addEventListener('click', () => {
    const upto = leanEditor.value.slice(0, leanEditor.selectionStart);
    const line = upto.split('\n').length;
    state.ui.activeSourceLine = line;
    syncEditorGutter();

    if (state.scene) {
      for (const n of state.scene.visibleNodes) {
        if (n.sourceLine === line) {
          selectNode(n.id, true);
          break;
        }
      }
    }
  });

  document.getElementById('btn-elaborate').addEventListener('click', () => {
    elaborateEditorSource();
  });

  // Open any local .lean file (via button or drag & drop anywhere on window)
  document.getElementById('btn-open-file').addEventListener('click', () => {
    fileOpenInput.value = '';
    fileOpenInput.click();
  });

  fileOpenInput.addEventListener('change', async () => {
    const file = fileOpenInput.files?.[0];
    if (file) await importLocalLeanFile(file);
  });

  window.addEventListener('dragover', (e) => {
    if (e.dataTransfer?.types?.includes('Files')) {
      e.preventDefault();
    }
  });

  window.addEventListener('drop', async (e) => {
    const file = e.dataTransfer?.files?.[0];
    if (file && (file.name.endsWith('.lean') || file.type.startsWith('text/'))) {
      e.preventDefault();
      await importLocalLeanFile(file);
    }
  });

  diagDrawer.addEventListener('click', (e) => {
    const item = e.target.closest('[data-diag-line]');
    if (!item) return;
    const line = Number(item.dataset.diagLine) || 1;
    state.ui.activeSourceLine = line;
    syncEditorGutter(true);
    if (state.scene) {
      for (const n of state.scene.visibleNodes) {
        if (n.sourceLine === line) {
          selectNode(n.id, true);
          break;
        }
      }
    }
  });

  const btnOpenExport = document.getElementById('btn-open-export');
  const modeSidecar = document.getElementById('mode-sidecar');
  const modeEmbedded = document.getElementById('mode-embedded');

  btnOpenExport.addEventListener('click', async () => {
    exportFeedback.textContent = '';
    await refreshExportPreview(false);
    exportDialog.showModal();
  });

  modeSidecar.addEventListener('click', async () => {
    state.exportMode = 'sidecar';
    modeSidecar.setAttribute('aria-pressed', 'true');
    modeEmbedded.setAttribute('aria-pressed', 'false');
    await refreshExportPreview(false);
  });

  modeEmbedded.addEventListener('click', async () => {
    state.exportMode = 'embedded';
    modeSidecar.setAttribute('aria-pressed', 'false');
    modeEmbedded.setAttribute('aria-pressed', 'true');
    await refreshExportPreview(false);
  });

  document.getElementById('btn-copy-lean').addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(exportLeanPreview.textContent || '');
      exportFeedback.textContent = 'Copied .lean to clipboard';
      announceStatus('Copied Lean 4 source to clipboard');
    } catch {
      exportFeedback.textContent = 'Clipboard access denied';
      announceStatus('Copy failed');
    }
  });

  document.getElementById('btn-save-disk').addEventListener('click', async () => {
    const res = await refreshExportPreview(true);
    if (res?.savedPaths?.length) {
      exportFeedback.textContent = `Saved ${res.savedPaths.map((p) => p.split('/').pop()).join(' + ')}`;
      announceStatus('Saved Lean file and layout to workspace');
    }
  });
}

async function importLocalLeanFile(file) {
  const text = await file.text();
  const res = await fetch('/api/elaborate', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({
      filename: file.name,
      source: text,
    }),
  }).then((r) => r.json());

  let localOpt = presetSelect.querySelector('option[data-local-file="true"]');
  if (!localOpt) {
    localOpt = document.createElement('option');
    localOpt.value = '__local__';
    localOpt.dataset.localFile = 'true';
    presetSelect.prepend(localOpt);
  }
  localOpt.textContent = `${file.name} — Local File`;
  presetSelect.value = '__local__';

  clearHistory();
  applyForest(res, true);
  announceStatus(`Loaded ${file.name} (${res.stats?.totalNodes || 0} nodes)`);
}

function renderDiagnostics(diags) {
  // Decorate gutter lines with error/warning markers
  for (let i = 0; i < lineGutter.children.length; i++) {
    lineGutter.children[i].classList.remove('has-error', 'has-warning');
  }
  if (!diags || diags.length === 0) {
    diagDrawer.hidden = true;
    diagDrawer.innerHTML = '';
    return;
  }

  for (const d of diags) {
    if (d.line > 0 && d.line <= lineGutter.children.length) {
      const el = lineGutter.children[d.line - 1];
      if (d.severity === 'error') el.classList.add('has-error');
      else if (d.severity === 'warning' && !el.classList.contains('has-error')) el.classList.add('has-warning');
    }
  }

  diagDrawer.hidden = false;
  diagDrawer.innerHTML = diags.map((d) => {
    const sev = d.severity === 'error' ? 'error' : d.severity === 'warning' ? 'warning' : 'info';
    return `<button type="button" class="diag-item" data-diag-line="${d.line}" title="${escapeHTML(d.message)}">
      <span class="diag-badge sev-${sev}">${escapeHTML(sev)} L${d.line}</span>
      <span class="diag-msg">${escapeHTML(d.message)}</span>
    </button>`;
  }).join('');
}

async function elaborateEditorSource() {
  if (!state.forest) return;
  const prevSnap = leanEditor.value !== state.forest.source ? captureSnapshot('Edit source') : null;
  const layout = collectCurrentLayout();
  const res = await fetch('/api/elaborate', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({
      filename: state.forest.filename || 'Scratchpad.lean',
      source: leanEditor.value,
      layout,
    }),
  }).then((r) => r.json());

  if (prevSnap) commitUndoSnapshot(prevSnap);
  applyForest(res, false);
  announceStatus(`Elaborated ${res.stats?.totalNodes || 0} nodes in ${res.parseTimeUs} µs`);
}

// ============================================================================
// Interactive Proof Mutation, Undo/Redo History, Context Menu & Theorem Dialog
// ============================================================================

function captureSnapshot(label = 'Proof edit') {
  if (!state.forest) return null;
  const canCloneForest = (state.forest.stats?.totalNodes || 0) <= 600;
  return {
    label,
    filename: state.forest.filename || 'Scratchpad.lean',
    source: leanEditor.value,
    layout: structuredClone(collectCurrentLayout()),
    selectedNodeId: state.ui.selectedNodeId,
    forestClone: canCloneForest ? structuredClone(state.forest) : null,
  };
}

function commitUndoSnapshot(snap) {
  if (!snap) return;
  state.history.undoStack.push(snap);
  if (state.history.undoStack.length > state.history.maxDepth) {
    state.history.undoStack.shift();
  }
  state.history.redoStack.length = 0;
  syncHistoryButtons();
}

function pushCurrentStateToUndo(label) {
  commitUndoSnapshot(captureSnapshot(label));
}

function clearHistory() {
  state.history.undoStack.length = 0;
  state.history.redoStack.length = 0;
  syncHistoryButtons();
}

function syncHistoryButtons() {
  btnUndo.disabled = state.history.undoStack.length === 0;
  btnRedo.disabled = state.history.redoStack.length === 0;
}

async function restoreSnapshot(snap) {
  if (!snap) return;
  if (snap.forestClone) {
    const restored = structuredClone(snap.forestClone);
    applySidecarToClientForest(restored, snap.layout);
    applyForest(restored, false, snap.selectedNodeId);
    return;
  }
  const res = await fetch('/api/elaborate', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({
      filename: snap.filename,
      source: snap.source,
      layout: snap.layout,
    }),
  }).then((r) => r.json());
  applyForest(res, false, snap.selectedNodeId);
}

function applySidecarToClientForest(forest, layout) {
  if (!forest || !layout) return;
  forest.notes = structuredClone(layout.notes || []);
  for (const t of forest.trees || []) {
    t.rootOffset = layout.treeOffsets?.[t.name]
      ? { ...layout.treeOffsets[t.name] }
      : null;
    for (const n of t.nodes || []) {
      n.pinOffset = layout.nodeOffsets?.[n.id]
        ? { ...layout.nodeOffsets[n.id] }
        : null;
      n.folded = Boolean(layout.foldedNodes?.[n.id]);
    }
  }
}

async function performUndo() {
  if (state.history.undoStack.length === 0 || state.mutating) return;
  const curSnap = captureSnapshot('Current');
  const prev = state.history.undoStack.pop();
  if (curSnap) state.history.redoStack.push(curSnap);
  syncHistoryButtons();
  await restoreSnapshot(prev);
  announceStatus(`Undid: ${prev.label}`);
}

async function performRedo() {
  if (state.history.redoStack.length === 0 || state.mutating) return;
  const curSnap = captureSnapshot('Current');
  const next = state.history.redoStack.pop();
  if (curSnap) state.history.undoStack.push(curSnap);
  syncHistoryButtons();
  await restoreSnapshot(next);
  announceStatus(`Redid: ${next.label}`);
}

async function mutateProof(payload) {
  if (!state.forest || state.mutating) return null;
  state.mutating = true;
  hideNodeContextMenu();

  // Materialize auto-packed tree coordinates before adding/extracting trees so existing trees stay anchored!
  if (payload.operation === 'add_theorem' || payload.operation === 'extract_lemma') {
    materializeAllAutoTreeOffsets();
  }
  const preSnap = captureSnapshot(payload.operation);
  const layout = collectCurrentLayout();

  try {
    const resp = await fetch('/api/mutate', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        filename: state.forest.filename || 'Scratchpad.lean',
        source: leanEditor.value,
        layout,
        ...payload,
      }),
    });
    const data = await resp.json();
    if (!resp.ok || data.error) {
      throw new Error(data.error || `HTTP ${resp.status}`);
    }

    commitUndoSnapshot(preSnap);

    if (payload.operation === 'extract_lemma' || payload.operation === 'connect_lemma') {
      state.ui.showLinks = true;
      document.getElementById('btn-toggle-links')?.setAttribute('aria-pressed', 'true');
    }

    const submittedCustomTac = payload.actionId === 'custom_tactic' ? (payload.tactic || '') : '';
    state.ui.lastFailedTactic = null;

    applyForest(data.forest, false, data.selectedNodeId);

    const focusedNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
    if (focusedNode?.hasError && focusedNode.errors?.length) {
      if (submittedCustomTac) {
        state.ui.lastFailedTactic = { nodeId: focusedNode.id, tactic: submittedCustomTac };
        renderInspector(focusedNode);
      }
      workspaceLayout.classList.remove('drawer-collapsed');
      document.getElementById('btn-toggle-drawer')?.setAttribute('aria-pressed', 'true');
      renderer.resize();
      document.getElementById('insp-tactic-input')?.focus();
      announceStatus(`Kernel error on L${focusedNode.errors[0].line}: ${focusedNode.errors[0].message}`);
      return data;
    }

    if (data.selectedNodeId && (payload.operation === 'add_theorem' || payload.operation === 'extract_lemma')) {
      const createdNode = state.scene?.nodesById.get(data.selectedNodeId);
      if (createdNode) flyToWorld(createdNode.cx, createdNode.cy, 0.92);
    }

    announceStatus(data.summary || 'Proof updated');
    return data;
  } catch (err) {
    announceStatus(`Proof edit error: ${err.message}`);
    throw err;
  } finally {
    state.mutating = false;
  }
}

function wireTheoremModalAndContextMenu() {
  // Toggle theorem identifier visibility when switching `theorem` vs `example`
  theoremForm.addEventListener('change', (e) => {
    if (e.target.name === 'declKind') {
      const isExample = e.target.value === 'example';
      thmNameGroup.hidden = isExample;
      thmNameInput.required = !isExample;
    }
  });

  document.getElementById('btn-cancel-thm').addEventListener('click', () => {
    theoremDialog.close('cancel');
  });

  theoremForm.addEventListener('submit', async (e) => {
    e.preventDefault();
    thmServerError.hidden = true;
    thmServerError.textContent = '';

    if (!theoremForm.checkValidity()) {
      const firstInvalid = theoremForm.querySelector(':invalid');
      firstInvalid?.focus();
      return;
    }

    const mode = thmModeInput.value;
    btnSubmitThm.disabled = true;

    try {
      if (mode === 'extract_lemma') {
        const srcNode = state.scene?.nodesById.get(thmSourceNodeInput.value);
        const parentTree = srcNode ? state.scene?.treesById.get(srcNode.treeId) : null;
        const pos = parentTree
          ? { x: Math.round(parentTree.minX - 240), y: Math.round(parentTree.baseY) }
          : { x: Math.round(state.camera.x - 220), y: Math.round(state.camera.y) };

        await mutateProof({
          operation: 'extract_lemma',
          nodeId: thmSourceNodeInput.value,
          declName: thmNameInput.value.trim(),
          position: pos,
        });
      } else {
        const selectedKind = theoremForm.querySelector('input[name="declKind"]:checked')?.value || 'theorem';
        const pos = state.ui.pendingTheoremPos || computeFreeCanvasSpot();
        state.ui.pendingTheoremPos = null;
        await mutateProof({
          operation: 'add_theorem',
          declKind: selectedKind,
          declName: thmNameInput.value.trim(),
          binders: thmBindersInput.value.trim(),
          goal: thmGoalInput.value.trim(),
          position: pos,
        });
      }
      theoremDialog.close('submitted');
    } catch (err) {
      thmServerError.textContent = err.message;
      thmServerError.hidden = false;
    } finally {
      btnSubmitThm.disabled = false;
    }
  });

  // Contextual Proof & Whiteboard Popover click actions
  nodeContextMenu.addEventListener('click', async (e) => {
    const btn = e.target.closest('[data-ctx-op]');
    if (!btn || btn.disabled) return;
    const op = btn.dataset.ctxOp;
    const nid = btn.dataset.nodeId;
    const treeId = btn.dataset.treeId;
    const wx = Number(btn.dataset.wx);
    const wy = Number(btn.dataset.wy);
    hideNodeContextMenu();

    // 1. Independent History Actions (bottom side-by-side bar)
    if (op === 'undo') {
      await performUndo();
      return;
    }
    if (op === 'redo') {
      await performRedo();
      return;
    }

    // 2. Whiteboard Canvas Actions
    if (op === 'new-theorem-here') {
      const pos = Number.isFinite(wx) && Number.isFinite(wy)
        ? { x: Math.round(wx), y: Math.round(wy) }
        : null;
      openNewTheoremModal(pos);
      return;
    }
    if (op === 'new-note-here') {
      const nx = Number.isFinite(wx) ? wx - 24 : state.camera.x - 134;
      const ny = Number.isFinite(wy) ? nyAnchor(wy) : state.camera.y - 54;
      addBoardNoteAt(nx, ny, { autoZoom: false, stagger: false });
      return;
    }
    if (op === 'arrange-board') {
      document.getElementById('btn-reset-layout')?.click();
      return;
    }
    if (op === 'fit-board') {
      fitForestToScreen(false);
      announceStatus('Fitted proof forest to viewport');
      return;
    }
    if (op === 'toggle-links') {
      document.getElementById('btn-toggle-links')?.click();
      return;
    }

    // 3. Theorem-Level Actions (from Caption Pill right-click)
    if (op === 'thm-focus-source') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree) {
        workspaceLayout.classList.remove('drawer-collapsed');
        document.getElementById('btn-toggle-drawer')?.setAttribute('aria-pressed', 'true');
        renderer.resize();
        state.ui.activeSourceLine = rawTree.startLine || 1;
        syncEditorGutter(true);
        leanEditor.focus();
      }
      return;
    }
    if (op === 'thm-toggle-fold') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree) {
        const foldable = rawTree.nodes.filter((n) => n.depth >= 1 && n.premiseIds?.length > 0);
        const anyUnfolded = foldable.some((n) => !n.folded);
        pushCurrentStateToUndo(anyUnfolded ? 'Fold theorem subtrees' : 'Expand theorem subtrees');
        for (const n of foldable) n.folded = anyUnfolded;
        rebuildScene();
        announceStatus(anyUnfolded ? `Folded subtrees in ${rawTree.name}` : `Expanded subtrees in ${rawTree.name}`);
      }
      return;
    }
    if (op === 'thm-snap-grid') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree) {
        pushCurrentStateToUndo('Snap theorem to grid');
        rawTree.rootOffset = null;
        rebuildScene();
        announceStatus(`Snapped ${rawTree.name} back to auto-layout`);
      }
      return;
    }

    // 4. Sequent / Premise Stub Actions
    const node = state.scene?.nodesById.get(nid);
    if (!node) return;

    if (op === 'rule') {
      const act = node.actions?.[Number(btn.dataset.ruleIdx)];
      if (!act) return;
      if (act.needsInput) {
        selectNode(nid, false);
        state.ui.pendingParamAction = act;
        renderInspector(node);
        workspaceLayout.classList.remove('drawer-collapsed');
        document.getElementById('btn-toggle-drawer')?.setAttribute('aria-pressed', 'true');
        renderer.resize();
        document.getElementById('insp-param-input')?.focus();
        return;
      }
      await mutateProof({
        operation: 'apply_tactic',
        nodeId: nid,
        actionId: act.id,
        tactic: act.tactic,
      }).catch(() => {});
    } else if (op === 'extract') {
      openExtractLemmaModal(node);
    } else if (op === 'prune') {
      await mutateProof({
        operation: 'prune_node',
        nodeId: nid,
      }).catch(() => {});
    } else if (op === 'fold') {
      toggleFoldNode(nid);
    } else if (op === 'unpin') {
      pushCurrentStateToUndo('Snap branch back');
      resetNodePin(nid);
    } else if (op === 'jump-detached') {
      selectNode(nid, true);
    } else if (op === 'node-focus-source') {
      workspaceLayout.classList.remove('drawer-collapsed');
      document.getElementById('btn-toggle-drawer')?.setAttribute('aria-pressed', 'true');
      renderer.resize();
      state.ui.activeSourceLine = node.sourceLine || 1;
      syncEditorGutter(true);
      leanEditor.focus();
    }
  });

  // Keyboard navigation (`ArrowDown`/`ArrowUp`/`Home`/`End`) inside context menu
  // without synchronous `focus()` churn on pointer hover!
  window.addEventListener('keydown', (e) => {
    if (!isContextMenuOpen()) return;
    if (!['ArrowDown', 'ArrowUp', 'Home', 'End'].includes(e.key)) return;
    const group = nodeContextMenu.querySelector('.popover-menu-list');
    if (!group) return;
    const items = [...group.querySelectorAll('button')].filter((b) => !b.disabled);
    if (items.length === 0) return;

    const cur = items.indexOf(document.activeElement);
    if (cur < 0) {
      // Enter menu on first ArrowDown/ArrowUp after a pointer right-click open
      e.preventDefault();
      const entry = (e.key === 'ArrowUp' || e.key === 'End') ? items[items.length - 1] : items[0];
      entry?.focus({ preventScroll: true });
      return;
    }
    if ('focusGroup' in HTMLElement.prototype && (e.key === 'ArrowDown' || e.key === 'ArrowUp')) {
      return;
    }
    const next = e.key === 'Home'
      ? 0
      : e.key === 'End'
        ? items.length - 1
        : (cur + (e.key === 'ArrowUp' ? -1 : 1) + items.length) % items.length;
    e.preventDefault();
    items[next]?.focus({ preventScroll: true });
  }, true);

  // Dismiss manual fallback popover on outside click or Escape
  document.addEventListener('pointerdown', (e) => {
    if (nodeContextMenu.classList.contains('is-manual-open') && !nodeContextMenu.contains(e.target)) {
      hideNodeContextMenu();
    }
  });
  document.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && nodeContextMenu.classList.contains('is-manual-open')) {
      hideNodeContextMenu();
    }
  });
}

function computeFreeCanvasSpot() {
  if (!state.scene || state.scene.treesById.size === 0) {
    return { x: Math.round(state.camera.x), y: Math.round(state.camera.y) };
  }
  const b = state.scene.bounds;
  return {
    x: Math.round(b.maxX + 220),
    y: Math.round((b.minY + b.maxY) * 0.5 + 40),
  };
}

function nyAnchor(wy) {
  return wy - 18;
}

function focusNoteBody(noteId) {
  const el = renderer?.mountedNotes?.get(noteId);
  const bodyEl = el?.querySelector('.v-note-body');
  if (bodyEl) {
    bodyEl.focus({ preventScroll: true });
    const len = bodyEl.value.length;
    bodyEl.setSelectionRange(len, len);
    return true;
  }
  return false;
}

function addBoardNoteAt(worldX, worldY, opts = {}) {
  if (!state.forest) return;
  const autoZoom = typeof opts === 'boolean' ? opts : Boolean(opts.autoZoom);
  const stagger = typeof opts === 'object' && Boolean(opts.stagger);

  pushCurrentStateToUndo('Add note');
  if (!state.forest.notes) state.forest.notes = [];

  let nx = Math.round(worldX);
  let ny = Math.round(worldY);
  if (stagger) {
    for (let step = 0; step < 8; step++) {
      const collided = state.forest.notes.some(
        (existing) => Math.abs(existing.x - nx) < 20 && Math.abs(existing.y - ny) < 20
      );
      if (!collided) break;
      nx += 26;
      ny += 26;
    }
  }

  const noteId = `note_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
  state.forest.notes.push({
    id: noteId,
    title: '',
    body: '',
    color: 'mint',
    x: nx,
    y: ny,
  });

  // Ensure readable zoom for immediate typing; if zoomed out below DOM note threshold, lift zoom immediately
  if (state.camera.zoom < 0.30) {
    state.camera.zoom = state.camera.targetZoom = 0.80;
    state.camera.x = state.camera.targetX = nx + 134;
    state.camera.y = state.camera.targetY = ny + 52;
    state.camera.animating = false;
  } else if (autoZoom && state.camera.zoom < 0.70) {
    flyToWorld(nx + 134, ny + 52, 0.85);
  }

  rebuildScene();
  // Mount the new note synchronously inside the user gesture so `.focus()` succeeds immediately
  renderer.render(state.scene, state.camera, state.ui);
  if (!focusNoteBody(noteId)) {
    requestAnimationFrame(() => focusNoteBody(noteId));
  }
  announceStatus('Added note — type memo or press Esc to finish');
}

function openNewTheoremModal(customPos = null) {
  state.ui.pendingTheoremPos = customPos;
  theoremForm.reset();
  thmServerError.hidden = true;
  thmModeInput.value = 'add_theorem';
  thmSourceNodeInput.value = '';
  theoremDialogTitle.textContent = 'New Theorem on Whiteboard';
  theoremDialogDesc.textContent = 'Create a new open derivation tree directly on the whiteboard and verify its signature with the active kernel.';
  thmKindFieldset.hidden = false;
  thmNameGroup.hidden = false;
  thmNameInput.required = true;
  thmBindersGroup.hidden = false;
  thmGoalGroup.hidden = false;
  thmGoalInput.required = true;
  thmGoalInput.readOnly = false;

  const nextIdx = (state.forest?.trees?.length || 0) + 1;
  thmNameInput.value = `lemma_${nextIdx}`;
  thmBindersInput.value = '(P Q : Prop) (hp : P)';
  thmGoalInput.value = 'Q → P';
  thmFooterNote.innerHTML = customPos
    ? 'Places new <code>:= by sorry</code> tree at clicked spot'
    : 'Appends valid <code>:= by sorry</code> block';
  btnSubmitThm.textContent = 'Create Tree';

  theoremDialog.showModal();
  thmNameInput.select();
}

function openExtractLemmaModal(node) {
  state.ui.pendingTheoremPos = null;
  theoremForm.reset();
  thmServerError.hidden = true;
  thmModeInput.value = 'extract_lemma';
  thmSourceNodeInput.value = node.id;
  theoremDialogTitle.textContent = 'Extract Subgoal as Standalone Theorem';
  theoremDialogDesc.textContent = 'Hoists this open sequent (Γ ⊢ φ) into its own theorem tree above the current declaration and links both trees.';
  thmKindFieldset.hidden = true;
  thmNameGroup.hidden = false;
  thmNameInput.required = true;
  thmBindersGroup.hidden = true;
  thmGoalGroup.hidden = false;
  thmGoalInput.required = true;
  thmGoalInput.readOnly = true;

  const existing = new Set((state.forest?.trees || []).map((t) => t.name));
  let base = `${node.treeName || 'subgoal'}_lem`;
  let cand = base;
  let k = 2;
  while (existing.has(cand)) {
    cand = `${base}_${k++}`;
  }
  thmNameInput.value = cand;
  thmGoalInput.value = node.goal;
  thmFooterNote.innerHTML = 'Replaces current <code>sorry</code> with <code>exact &lt;lemma&gt; …</code>';
  btnSubmitThm.textContent = 'Extract & Link';

  theoremDialog.showModal();
  thmNameInput.select();
}

function buildPopoverHistoryBarHTML() {
  const canUndo = state.history.undoStack.length > 0;
  const canRedo = state.history.redoStack.length > 0;
  return `
    <div class="popover-history-bar" role="group" aria-label="History actions">
      <button type="button" class="popover-undo-btn" data-ctx-op="undo" ${canUndo ? '' : 'disabled'} aria-label="Undo">
        <span class="popover-undo-label">
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-undo"></use></svg>
          <span>Undo</span>
        </span>
        <span class="popover-kbd" aria-hidden="true">⌘Z</span>
      </button>
      <button type="button" class="popover-undo-btn" data-ctx-op="redo" ${canRedo ? '' : 'disabled'} aria-label="Redo">
        <span class="popover-undo-label">
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-redo"></use></svg>
          <span>Redo</span>
        </span>
        <span class="popover-kbd" aria-hidden="true">⌘⇧Z</span>
      </button>
    </div>
  `;
}

function openCanvasContextMenu(worldX, worldY, clientX, clientY) {
  const wx = Math.round(worldX);
  const wy = Math.round(worldY);
  const linksChecked = Boolean(state.ui.showLinks);
  const canArrange = Boolean(state.forest?.trees?.some((t) => t.rootOffset != null));

  const html = `
    <div class="popover-head is-sans">Whiteboard</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Whiteboard actions">
      <button type="button" class="popover-item is-recommended" data-ctx-op="new-theorem-here" data-wx="${wx}" data-wy="${wy}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-plus"></use></svg>
          <span>New Theorem Here…</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">T</span>
      </button>
      <button type="button" class="popover-item" data-ctx-op="new-note-here" data-wx="${wx}" data-wy="${wy}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-note"></use></svg>
          <span>Add Note Here</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">N</span>
      </button>
      <hr class="popover-sep">
      <button type="button" class="popover-item" data-ctx-op="arrange-board" ${canArrange ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-arrange"></use></svg>
          <span>Auto-Arrange Trees</span>
        </span>
      </button>
      <button type="button" class="popover-item" data-ctx-op="fit-board">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-fit"></use></svg>
          <span>Fit All in View</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">F</span>
      </button>
      <button type="button" role="menuitemcheckbox" aria-checked="${linksChecked}" class="popover-item" data-ctx-op="toggle-links">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-links"></use></svg>
          <span>Show Cross-Tree Links</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${linksChecked ? '✓' : ''}</span>
      </button>
    </div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY);
}

function openTheoremContextMenu(treeId, clientX, clientY) {
  const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
  const rootNode = rawTree ? state.scene?.nodesById.get(rawTree.rootId) : null;
  if (!rawTree) return;

  const hasSubtrees = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0);
  const anyUnfolded = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0 && !n.folded);

  let listHtml = `
    <button type="button" class="popover-item" data-ctx-op="thm-focus-source" data-tree-id="${escapeHTML(rawTree.id)}">
      <span class="popover-item-main">
        <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-code"></use></svg>
        <span>Focus in Lean Editor</span>
      </span>
      <span class="popover-item-code" aria-hidden="true">L${rawTree.startLine}</span>
    </button>
  `;

  if (hasSubtrees) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="thm-toggle-fold" data-tree-id="${escapeHTML(rawTree.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-fold"></use></svg>
          <span>${anyUnfolded ? 'Fold Subtrees' : 'Expand Subtrees'}</span>
        </span>
      </button>
    `;
  }

  if (rawTree.rootOffset) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="thm-snap-grid" data-tree-id="${escapeHTML(rawTree.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-arrange"></use></svg>
          <span>Snap Tree to Auto-Grid</span>
        </span>
      </button>
    `;
  }

  if (rootNode?.canPrune) {
    listHtml += `
      <hr class="popover-sep">
      <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(rootNode.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-reset"></use></svg>
          <span>Reset Theorem to sorry</span>
        </span>
      </button>
    `;
  }

  const html = `
    <div class="popover-head is-sans">${escapeHTML(rawTree.declKind)} ${escapeHTML(rawTree.name)}</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Theorem actions">${listHtml}</div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY);
}

function openNodeContextMenu(nodeId, clientX, clientY, fromStub = false) {
  const node = state.scene?.nodesById.get(nodeId);
  if (!node) return;

  let listHtml = '';

  if (fromStub) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="jump-detached" data-node-id="${escapeHTML(node.id)}">
        <span>Jump to Detached Subtree</span>
      </button>
      <button type="button" class="popover-item is-recommended" data-ctx-op="unpin" data-node-id="${escapeHTML(node.id)}">
        <span>Snap Branch Back Here</span>
      </button>
    `;
    if (node.canEdit || node.canPrune) {
      listHtml += `<hr class="popover-sep">`;
    }
  }

  if (node.canEdit && node.actions?.length) {
    const topActions = node.actions.slice(0, 8);
    listHtml += topActions.map((act, idx) => `
      <button type="button" class="popover-item${act.recommended ? ' is-recommended' : ''}" data-ctx-op="rule" data-node-id="${escapeHTML(node.id)}" data-rule-idx="${idx}">
        <span>${escapeHTML(act.label)}</span>
        <span class="popover-item-code" aria-hidden="true">${escapeHTML(act.ruleSymbol || '')}</span>
      </button>
    `).join('');
    listHtml += `<hr class="popover-sep">`;
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="extract" data-node-id="${escapeHTML(node.id)}">
        <span>Extract as Standalone Theorem…</span>
      </button>
    `;
  } else {
    if (node.premiseIds?.length > 0) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="fold" data-node-id="${escapeHTML(node.id)}">
          <span>${node.folded ? `Unfold Premises (+${node.hiddenCount})` : 'Fold Premises'}</span>
        </button>
      `;
    }
    if (node.isPinned) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="unpin" data-node-id="${escapeHTML(node.id)}">
          <span>Snap Branch Back to Tree</span>
        </button>
      `;
    }
    if (node.canPrune) {
      listHtml += `
        <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(node.id)}">
          <span>Reset Subtree to sorry</span>
        </button>
      `;
    }
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="node-focus-source" data-node-id="${escapeHTML(node.id)}">
        <span>Focus in Lean Editor</span>
        <span class="popover-item-code" aria-hidden="true">L${node.sourceLine || 1}</span>
      </button>
    `;
  }

  const html = `
    <div class="popover-head">⊢ ${formatFormulaHTML(node.goal)}</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Sequent actions">${listHtml}</div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY);
}

function presentContextMenuAt(html, clientX, clientY) {
  nodeContextMenu.innerHTML = html;

  if (!('focusGroup' in HTMLElement.prototype)) {
    const group = nodeContextMenu.querySelector('.popover-menu-list');
    if (group) {
      group.setAttribute('role', 'menu');
      group.querySelectorAll('button:not([role])').forEach((item) => {
        item.setAttribute('role', 'menuitem');
      });
    }
  }

  menuCursorAnchor.style.left = `${clientX}px`;
  menuCursorAnchor.style.top = `${clientY}px`;

  if (typeof nodeContextMenu.showPopover === 'function') {
    try { nodeContextMenu.hidePopover(); } catch {}
    try {
      nodeContextMenu.showPopover({ source: menuCursorAnchor });
    } catch {
      nodeContextMenu.showPopover();
    }
  } else {
    nodeContextMenu.classList.add('is-manual-open');
  }

  if (!CSS.supports('position-area: block-end')) {
    const r = nodeContextMenu.getBoundingClientRect();
    const w = r.width || 256;
    const h = r.height || 260;
    const left = clientX + w + 12 > window.innerWidth ? Math.max(12, clientX - w) : clientX;
    const top = clientY + h + 12 > window.innerHeight ? Math.max(12, clientY - h) : clientY;
    nodeContextMenu.style.left = `${left}px`;
    nodeContextMenu.style.top = `${top}px`;
  }
}

function isContextMenuOpen() {
  try {
    if (nodeContextMenu.matches(':popover-open')) return true;
  } catch {}
  return nodeContextMenu.classList.contains('is-manual-open');
}

function hideNodeContextMenu() {
  if (typeof nodeContextMenu.hidePopover === 'function') {
    try { nodeContextMenu.hidePopover(); } catch {}
  }
  nodeContextMenu.classList.remove('is-manual-open');
}

function installValidationAriaSync() {
  const linkError = (el, shown) => {
    const errorId = el.dataset?.error;
    if (!errorId) return;
    const ids = (el.getAttribute('aria-describedby') || '')
      .split(/\s+/)
      .filter((id) => id && id !== errorId);
    if (shown) ids.push(errorId);
    if (ids.length) el.setAttribute('aria-describedby', ids.join(' '));
    else el.removeAttribute('aria-describedby');
  };

  const announcer = document.createElement('div');
  announcer.setAttribute('aria-live', 'polite');
  announcer.classList.add('visually-hidden');
  document.body.append(announcer);
  let announceTimer;
  let announcedField;

  const spokenText = (node) => {
    const copy = node.cloneNode(true);
    copy.querySelectorAll('[aria-hidden="true"]').forEach((n) => n.remove());
    copy.querySelectorAll('[role="img"][aria-label]').forEach((n) => n.replaceWith(`${n.getAttribute('aria-label')}: `));
    return copy.textContent.replace(/\s+/g, ' ').trim();
  };

  const announceError = (el) => {
    const error = document.getElementById(el.dataset.error);
    if (!error) return;
    const label = el.labels?.[0] ? `${spokenText(el.labels[0])}: ` : '';
    clearTimeout(announceTimer);
    announcer.textContent = '';
    announcedField = el;
    announceTimer = setTimeout(() => { announcer.textContent = label + spokenText(error); }, 500);
  };

  const supportsUserInvalid = CSS.supports('selector(:user-invalid)');
  const dirtyMap = new WeakMap();
  const flagged = new WeakSet();
  const announced = new WeakSet();

  const syncAria = (el, announce = false) => {
    if (!el?.matches?.('input, select, textarea')) return;
    let invalid = false;
    if (supportsUserInvalid) {
      invalid = el.matches(':user-invalid');
    } else {
      const st = dirtyMap.get(el);
      invalid = Boolean(st?.hasBlurred && st?.hasInteracted && !el.validity.valid);
      el.classList.toggle('user-invalid-fallback', invalid);
    }

    if (invalid) {
      if (announce && !announced.has(el)) {
        announceError(el);
        announced.add(el);
      }
      el.setAttribute('aria-invalid', 'true');
      linkError(el, true);
      flagged.add(el);
    } else if (flagged.has(el) || el.getAttribute('aria-invalid') !== 'true') {
      el.setAttribute('aria-invalid', 'false');
      linkError(el, false);
      flagged.delete(el);
      announced.delete(el);
      if (announcedField === el) {
        clearTimeout(announceTimer);
        announcer.textContent = '';
      }
    }
  };

  theoremForm.querySelectorAll('input, select, textarea').forEach((el) => syncAria(el));

  theoremForm.addEventListener('blur', (e) => {
    const st = dirtyMap.get(e.target) || { hasInteracted: false, hasBlurred: false };
    st.hasBlurred = true;
    dirtyMap.set(e.target, st);
    syncAria(e.target, true);
  }, true);

  theoremForm.addEventListener('input', (e) => {
    const st = dirtyMap.get(e.target) || { hasInteracted: false, hasBlurred: false };
    st.hasInteracted = true;
    dirtyMap.set(e.target, st);
    if (e.target.hasAttribute('aria-invalid')) syncAria(e.target);
  });

  theoremForm.addEventListener('invalid', (e) => {
    dirtyMap.set(e.target, { hasInteracted: true, hasBlurred: true });
    announced.add(e.target);
    syncAria(e.target);
  }, true);

  theoremForm.addEventListener('reset', (e) => {
    setTimeout(() => {
      [...e.target.elements].forEach((el) => {
        dirtyMap.delete(el);
        el.classList.remove('user-invalid-fallback');
        syncAria(el);
      });
    });
  }, true);
}

function collectCurrentLayout() {
  const treeOffsets = {};
  const nodeOffsets = {};
  const foldedNodes = {};

  if (state.forest?.trees) {
    for (const t of state.forest.trees) {
      if (t.rootOffset) {
        treeOffsets[t.name] = { x: Math.round(t.rootOffset.x), y: Math.round(t.rootOffset.y) };
      }
      for (const n of t.nodes) {
        if (n.pinOffset && (Math.abs(n.pinOffset.x) > 1 || Math.abs(n.pinOffset.y) > 1)) {
          nodeOffsets[n.id] = { x: Math.round(n.pinOffset.x), y: Math.round(n.pinOffset.y) };
        }
        if (n.folded) {
          foldedNodes[n.id] = true;
        }
      }
    }
  }

  const out = {
    version: 1,
    orientation: state.orientation,
    treeOffsets,
    nodeOffsets,
    foldedNodes,
    notes: state.forest?.notes || [],
  };
  if (state.forest?.title) {
    out.title = state.forest.title;
  }
  return out;
}

async function refreshExportPreview(persistDisk = false) {
  if (!state.forest) return null;
  const layout = collectCurrentLayout();
  const data = await fetch('/api/export', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({
      filename: state.forest.filename || 'ExportedProof.lean',
      source: leanEditor.value,
      mode: state.exportMode,
      persistDisk,
      layout,
    }),
  }).then((r) => r.json());

  exportLeanPreview.textContent = data.leanContent || '';
  exportSidecarPreview.textContent = data.sidecarJson || '{}';

  if (state.exportMode === 'embedded') {
    sidecarPreviewCol.style.display = 'none';
    exportPreviewGrid.classList.add('single-col');
  } else {
    sidecarPreviewCol.style.display = 'flex';
    exportPreviewGrid.classList.remove('single-col');
  }
  return data;
}

let renderedGutterCount = 0;
let prevActiveGutterLine = 0;

function syncEditorGutter(scrollToLine = false) {
  const totalLines = (leanEditor.value || '').split('\n').length;
  if (totalLines !== renderedGutterCount) {
    let html = '';
    for (let i = 1; i <= totalLines; i++) {
      html += `<div class="gutter-line">${i}</div>`;
    }
    lineGutter.innerHTML = html;
    renderedGutterCount = totalLines;
    prevActiveGutterLine = 0;
  }

  if (prevActiveGutterLine > 0 && prevActiveGutterLine <= renderedGutterCount) {
    lineGutter.children[prevActiveGutterLine - 1]?.classList.remove('is-active');
  }
  const active = state.ui.activeSourceLine;
  if (active > 0 && active <= renderedGutterCount) {
    lineGutter.children[active - 1]?.classList.add('is-active');
    prevActiveGutterLine = active;

    if (scrollToLine) {
      const lineHeight = parseFloat(getComputedStyle(leanEditor).lineHeight) || 20;
      const targetScroll = Math.max(0, (active - 4) * lineHeight);
      if (targetScroll < leanEditor.scrollTop || targetScroll > leanEditor.scrollTop + leanEditor.clientHeight - 48) {
        leanEditor.scrollTop = targetScroll;
        lineGutter.scrollTop = targetScroll;
      }
    }
  } else {
    prevActiveGutterLine = 0;
  }
}

function announceStatus(msg) {
  if (liveStatus) liveStatus.textContent = msg;
}

function startRenderLoop() {
  let lastHudStamp = performance.now();
  let lastRenderTimestamp = 0;
  let smoothedRenderMs = 0;
  const recentFrameDts = [];
  let lastRenderSig = '';
  let lastZoomText = '';

  function computeRenderSignature() {
    const c = state.camera;
    const u = state.ui;
    const wire = u.activeConnectDrag;
    const wireKey = wire ? `${wire.x1},${wire.y1},${wire.x2},${wire.y2},${wire.hasTarget}` : '';
    return `${sceneEpoch}|${renderer.resizeEpoch}|${c.x.toFixed(3)}|${c.y.toFixed(3)}|${c.zoom.toFixed(4)}|${u.theme}|${u.fontScalePct}|${u.compactGamma}|${u.showLinks}|${u.minimapOpen}|${u.selectedNodeId}|${u.hoveredNodeId}|${u.hoveredBarNodeId}|${u.hoveredStubTargetId}|${u.hoveredCapPortTreeId}|${u.connectTargetNodeId}|${wireKey}|${u.hoveredSymbol}|${u.activeSourceLine}`;
  }

  function flushPerfHud(now) {
    if (!perfDetails?.open) return;
    const isStreaming = (now - lastRenderTimestamp <= 220) && recentFrameDts.length >= 2;
    if (isStreaming) {
      let sumDt = 0;
      for (let i = 0; i < recentFrameDts.length; i++) sumDt += recentFrameDts[i];
      const avgDt = sumDt / recentFrameDts.length;
      const fps = clamp(Math.round(1000 / avgDt), 1, 120);
      statFps.textContent = String(fps);
      statFps.classList.add('accent-mint');
      statFps.classList.remove('is-idle');
    } else if (now - lastRenderTimestamp > 220) {
      statFps.textContent = 'IDLE';
      statFps.classList.remove('accent-mint');
      statFps.classList.add('is-idle');
    }
    if (statRenderMs) {
      statRenderMs.textContent = `${smoothedRenderMs.toFixed(2)} ms`;
    }
    statCulled.textContent = `${renderer.stats.culledVisible} / ${renderer.stats.mountedDom}`;
    statLod.textContent = renderer.stats.lodTier;
  }

  perfDetails?.addEventListener('toggle', () => {
    if (perfDetails.open) flushPerfHud(performance.now());
  });

  function tick(now) {
    if (state.camera.animating) {
      const lerp = 0.18;
      state.camera.x += (state.camera.targetX - state.camera.x) * lerp;
      state.camera.y += (state.camera.targetY - state.camera.y) * lerp;
      state.camera.zoom += (state.camera.targetZoom - state.camera.zoom) * lerp;

      if (
        Math.abs(state.camera.targetX - state.camera.x) < 0.35 &&
        Math.abs(state.camera.targetY - state.camera.y) < 0.35 &&
        Math.abs(state.camera.targetZoom - state.camera.zoom) < 0.001
      ) {
        state.camera.x = state.camera.targetX;
        state.camera.y = state.camera.targetY;
        state.camera.zoom = state.camera.targetZoom;
        state.camera.animating = false;
      }
    }

    // Demand-driven rendering: skip full 6-megapixel Canvas + DOM reconciliation when stationary
    // so UI overlays (context menus, dialogs, inspector) run with zero main-thread/GPU contention!
    const sig = computeRenderSignature();
    if (sig !== lastRenderSig) {
      lastRenderSig = sig;
      const t0 = performance.now();
      renderer.render(state.scene, state.camera, state.ui);
      const elapsed = performance.now() - t0;
      smoothedRenderMs = smoothedRenderMs === 0 ? elapsed : (smoothedRenderMs * 0.7 + elapsed * 0.3);

      const dt = now - lastRenderTimestamp;
      lastRenderTimestamp = now;
      if (dt > 2 && dt <= 120) {
        recentFrameDts.push(dt);
        if (recentFrameDts.length > 12) recentFrameDts.shift();
      } else {
        recentFrameDts.length = 0;
      }

      const zoomText = `${Math.round(state.camera.zoom * 100)}%`;
      if (zoomText !== lastZoomText) {
        lastZoomText = zoomText;
        statZoom.textContent = zoomText;
      }
    }

    if (perfDetails?.open && now - lastHudStamp >= 180) {
      flushPerfHud(now);
      lastHudStamp = now;
    }

    requestAnimationFrame(tick);
  }

  requestAnimationFrame(tick);
}

function clamp(v, lo, hi) {
  return v < lo ? lo : v > hi ? hi : v;
}

init();
