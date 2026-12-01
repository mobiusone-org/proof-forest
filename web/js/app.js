// Proof Forest — Interactive Derivation Whiteboard Controller
// Supports resizable left/right Inspector panel, collapsible Overview minimap,
// R-Tree spatial culling, and round-trip .lean elaboration.

import { api } from './api.js';
import { HistoryController, createEmptyLayout, normalizeLayout } from './history.js';
import { computeForestLayout } from './layout.js';
import { ForestRenderer } from './renderer.js';
import { formatFormulaHTML, escapeHTML, statusBadgeMeta, verdictBadgeMeta, setTypographyScale } from './math.js';
import { WorkspaceController, buildFolderTree } from './workspace.js';
import { SourceStudio, attachMathAbbreviationInput } from './editor.js';
import { resolveLanguageProfile } from './languages/index.js';

const STORAGE_KEYS = {
  fileDrawerWidth: 'prfrst.fileDrawerWidth',
  filesOpen: 'prfrst.filesOpen',
  inspectorOpen: 'prfrst.inspectorOpen',
  drawerWidth: 'prfrst.drawerWidth',
  inspectorRatio: 'prfrst.inspectorRatio',
  minimapOpen: 'prfrst.minimapOpen',
  fontScale: 'prfrst.fontScale',
  theme: 'prfrst.theme',
  lastWorkspaceId: 'prfrst.lastWorkspaceId',
};

const history = new HistoryController(50);

const state = {
  forest: null,
  layout: createEmptyLayout('gentzen'),
  scene: null,
  orientation: 'gentzen', // 'gentzen' | 'topdown'
  toolMode: 'select',     // 'select' | 'pan'
  deepFolded: false,
  exportScope: 'workspace', // 'workspace' | 'file'
  exportMode: 'sidecar',    // 'sidecar' | 'embedded'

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
    boardStale: false,
    selectedNodeId: null,
    hoveredNodeId: null,
    hoveredBarNodeId: null,
    hoveredStubTargetId: null,
    hoveredCapPortTreeId: null,
    connectTargetNodeId: null,
    activeConnectDrag: null,
    hoveredSymbol: '',
    activeSourceLine: 0,
    pendingParamAction: null,
    pendingTheoremPos: null,
    lastFailedTactic: null,
  },

  mutating: false,
  drag: null,
  draggingPinnedId: null,
  spaceHeld: false,
  reducedMotion: window.matchMedia('(prefers-reduced-motion: reduce)').matches,
};

// DOM References
const workspaceLayout = document.getElementById('workspace-layout');
const fileDrawer = document.getElementById('file-drawer');
const fileResizer = document.getElementById('file-resizer');
const sideDrawer = document.getElementById('side-drawer');
const drawerResizer = document.getElementById('drawer-resizer');
const paneResizer = document.getElementById('pane-resizer');
const inspectorPane = document.getElementById('inspector-pane');

const btnFullscreen = document.getElementById('btn-fullscreen');
const fullscreenIconUse = document.getElementById('fullscreen-icon-use');
const fullscreenBtnLabel = document.getElementById('fullscreen-btn-label');
const btnCollapseFiles = document.getElementById('btn-collapse-files');
const btnCollapseInspector = document.getElementById('btn-collapse-inspector');
const btnReopenFiles = document.getElementById('btn-reopen-files');
const btnReopenInspector = document.getElementById('btn-reopen-inspector');
const statActiveFile = document.getElementById('stat-active-file');
const statActiveFileDot = document.getElementById('stat-active-file-dot');

const canvasStage = document.getElementById('canvas-stage');
const forestCanvas = document.getElementById('forest-canvas');
const domOverlay = document.getElementById('dom-overlay');
const minimapDetails = document.getElementById('minimap-details');
const minimapCanvas = document.getElementById('minimap-canvas');

const btnWorkspaceMenu = document.getElementById('btn-workspace-menu');
const workspacePopover = document.getElementById('workspace-popover');
const topbarWsTitle = document.getElementById('topbar-ws-title');
const workspaceListEl = document.getElementById('workspace-list');
const templateListEl = document.getElementById('template-list');
const wsRenameForm = document.getElementById('ws-rename-form');
const wsRenameInput = document.getElementById('ws-rename-input');
const topbarSyncState = document.getElementById('topbar-sync-state');
const btnSaveCloud = document.getElementById('btn-save-cloud');

const explorerInlineForm = document.getElementById('explorer-inline-form');
const explorerInlineLabel = document.getElementById('explorer-inline-label');
const explorerInlineInput = document.getElementById('explorer-inline-input');
const explorerInlineError = document.getElementById('explorer-inline-error');
const explorerInlineSubmit = document.getElementById('explorer-inline-submit');
const fileTreeNav = document.getElementById('file-tree-nav');
const explorerFileCount = document.getElementById('explorer-file-count');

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
const leanEditor = document.getElementById('lean-editor');
const lineGutter = document.getElementById('line-gutter');
const editorHighlightLayer = document.getElementById('editor-highlight-layer');
const editorBandLayer = document.getElementById('editor-band-layer');
const editorThmBand = document.getElementById('editor-thm-band');
const editorLineBand = document.getElementById('editor-line-band');
const editorAbbrevHint = document.getElementById('editor-abbrev-hint');
const btnSourceOutline = document.getElementById('btn-source-outline');
const sourceOutlineDot = document.getElementById('source-outline-dot');
const sourceOutlineLabel = document.getElementById('source-outline-label');
const sourceOutlinePopover = document.getElementById('source-outline-popover');
const sourceOutlineList = document.getElementById('source-outline-list');
const btnSourceNextIssue = document.getElementById('btn-source-next-issue');
const sourceIssueLabel = document.getElementById('source-issue-label');
const diagDrawer = document.getElementById('diag-drawer');
const fileOpenInput = document.getElementById('file-open-input');
const folderOpenInput = document.getElementById('folder-open-input');
const wsAddFilesInput = document.getElementById('workspace-add-files-input');

const exportDialog = document.getElementById('export-dialog');
const exportLeanCode = document.getElementById('export-lean-code');
const exportSidecarCode = document.getElementById('export-sidecar-code');
const sidecarPreviewCol = document.getElementById('sidecar-preview-col');
const exportPreviewGrid = document.querySelector('.export-preview-grid');
const exportFeedback = document.getElementById('export-feedback');

const confirmDialog = document.getElementById('confirm-dialog');
const confirmDialogTitle = document.getElementById('confirm-dialog-title');
const confirmDialogDesc = document.getElementById('confirm-dialog-desc');
const confirmDialogNote = document.getElementById('confirm-dialog-note');
const btnConfirmAccept = document.getElementById('btn-confirm-accept');

const helpDialog = document.getElementById('help-dialog');
const btnOpenHelp = document.getElementById('btn-open-help');
const helpMathGrid = document.getElementById('help-math-grid');
const helpMathNote = document.getElementById('help-math-note');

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

const ws = new WorkspaceController({
  onActivateFile(rec, { fitAfter = false } = {}) {
    history.loadStacks(rec.undoStack, rec.redoStack);
    syncHistoryButtons();

    state.layout = normalizeLayout(rec.layout);
    const fileOrient = state.layout.orientation === 'topdown' ? 'topdown' : 'gentzen';
    state.orientation = fileOrient;
    state.layout.orientation = fileOrient;
    document.getElementById('btn-orient-gentzen')?.setAttribute('aria-pressed', String(fileOrient === 'gentzen'));
    document.getElementById('btn-orient-topdown')?.setAttribute('aria-pressed', String(fileOrient === 'topdown'));

    if (rec.camera && !fitAfter) {
      state.camera.x = state.camera.targetX = rec.camera.x;
      state.camera.y = state.camera.targetY = rec.camera.y;
      state.camera.zoom = state.camera.targetZoom = rec.camera.zoom;
      state.camera.animating = false;
    }

    try {
      if (ws.current.id) localStorage.setItem(STORAGE_KEYS.lastWorkspaceId, ws.current.id);
    } catch {}

    applyForest(rec.forest, fitAfter, rec.selectedNodeId);
    syncCloudTopbarUI();
  },

  readLiveEditorAndBoardState() {
    if (!state.forest) return null;
    state.layout.orientation = state.orientation;
    return {
      source: leanEditor.value,
      layout: normalizeLayout(state.layout, state.orientation),
      camera: {
        x: state.camera.x,
        y: state.camera.y,
        zoom: state.camera.zoom,
      },
      selectedNodeId: state.ui.selectedNodeId,
      undoStack: history.undoStack,
      redoStack: history.redoStack,
    };
  },

  onTreeChanged() {
    renderFileExplorerTree();
    syncCloudTopbarUI();
    sourceStudio?.refreshImports();
  },

  onWorkspaceListChanged() {
    renderWorkspacePopoverLists();
    syncCloudTopbarUI();
  },

  onSyncStatusChanged() {
    syncCloudTopbarUI();
    syncExplorerDirtyIndicators();
  },

  onSaveError(err) {
    announceStatus(`Save failed: ${err.message}`);
  },
});

const sourceStudio = new SourceStudio({
  textarea: leanEditor,
  highlightPre: editorHighlightLayer,
  bandLayer: editorBandLayer,
  thmBandEl: editorThmBand,
  lineBandEl: editorLineBand,
  gutterEl: lineGutter,
  abbrevHintEl: editorAbbrevHint,
  outlineBtn: btnSourceOutline,
  outlineDotEl: sourceOutlineDot,
  outlineLabelEl: sourceOutlineLabel,
  outlinePopover: sourceOutlinePopover,
  outlineListEl: sourceOutlineList,
  nextIssueBtn: btnSourceNextIssue,
  issueLabelEl: sourceIssueLabel,
  getWorkspacePathSet: () => new Set(ws.current.files.keys()),

  onSourceEdited(nextSource) {
    ws.markEditorEdited(nextSource, state.layout);
    syncBoardStaleState();
  },

  onCursorNavigate({ line, treeId, panCanvas = false }) {
    state.ui.activeSourceLine = line;
    if (!state.scene) return;

    let bestNode = null;
    // 1. Exact sourceLine match within the containing theorem tree (or anywhere in scene)
    for (const n of state.scene.visibleNodes) {
      if (n.sourceLine === line && (!treeId || n.treeId === treeId)) {
        bestNode = n;
        break;
      }
    }
    // 2. Fallback: nearest preceding step inside the containing theorem tree, or its root
    if (!bestNode && treeId) {
      let bestLine = -1;
      for (const n of state.scene.visibleNodes) {
        if (n.treeId !== treeId) continue;
        if (n.sourceLine > 0 && n.sourceLine <= line && n.sourceLine >= bestLine) {
          bestLine = n.sourceLine;
          bestNode = n;
        }
      }
      if (!bestNode) {
        const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
        if (rawTree?.rootId) {
          bestNode = state.scene.nodesById.get(rawTree.rootId) || null;
        }
      }
    }

    if (bestNode) {
      selectNode(bestNode.id, panCanvas, false);
    }
  },

  onSelectTree(treeId, { panCanvas = false } = {}) {
    const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
    if (rawTree?.rootId && state.scene?.nodesById.has(rawTree.rootId)) {
      selectNode(rawTree.rootId, panCanvas, false);
    }
  },

  async onOpenImportPath(targetPath) {
    try {
      await ws.switchFile(targetPath);
      announceStatus(`Opened imported module ${targetPath}`);
    } catch (err) {
      announceStatus(err.message);
    }
  },

  async onJumpTheoremRef(ref) {
    await jumpToTheoremDefinition(ref);
  },

  onJumpDiagnostic(target) {
    if (!state.scene) return;
    for (const n of state.scene.visibleNodes) {
      if (n.sourceLine === target.line) {
        selectNode(n.id, true, false);
        announceStatus(`Jumped to ${target.kind} at L${target.line}`);
        return;
      }
    }
    const sp = sourceStudio.spans.find((s) => target.line >= s.startLine && target.line <= s.endLine);
    if (sp?.rootId && state.scene.nodesById.has(sp.rootId)) {
      selectNode(sp.rootId, true, false);
    }
    announceStatus(`Jumped to ${target.kind} at L${target.line}`);
  },
});

async function init() {
  restoreWorkspacePreferences();
  installModernWebFallbacks();
  renderer.resize();
  window.addEventListener('resize', () => {
    clampDrawerWidthToViewport();
    renderer.resize();
  });

  window.addEventListener('beforeunload', (e) => {
    if (ws.hasAnyUnsaved()) {
      e.preventDefault();
    }
  });

  wireSplitResizers();
  wireFileExplorerAndCloudMenu();
  wireMinimapDisclosure();
  wireCanvasInteractions();
  wireToolbarAndShortcuts();
  wireInspectorActions();
  wireEditorAndExport();
  wireTheoremModalAndContextMenu();

  try {
    let savedWsId = '';
    try { savedWsId = localStorage.getItem(STORAGE_KEYS.lastWorkspaceId) || ''; } catch {}

    const statusRes = await api.fetchStatus();
    syncEngineBadge(statusRes);

    await ws.bootstrap(savedWsId);
  } catch (err) {
    engineBadge.textContent = 'OFFLINE';
    announceStatus(err.message || 'Server offline');
  }

  startRenderLoop();
}

function restoreWorkspacePreferences() {
  try {
    const savedFilesW = Number(localStorage.getItem(STORAGE_KEYS.fileDrawerWidth));
    if (Number.isFinite(savedFilesW) && savedFilesW >= 170 && savedFilesW <= 380) {
      setFileDrawerWidth(savedFilesW, false);
    }
    const savedFilesOpen = localStorage.getItem(STORAGE_KEYS.filesOpen);
    if (savedFilesOpen === 'false') {
      workspaceLayout.classList.add('files-collapsed');
    }
    const savedInspOpen = localStorage.getItem(STORAGE_KEYS.inspectorOpen);
    if (savedInspOpen === 'false') {
      workspaceLayout.classList.add('drawer-collapsed');
    }
    const savedWidth = Number(localStorage.getItem(STORAGE_KEYS.drawerWidth));
    if (Number.isFinite(savedWidth) && savedWidth >= 250 && savedWidth <= 900) {
      setDrawerWidth(savedWidth, false);
    }
    const savedRatio = Number(localStorage.getItem(STORAGE_KEYS.inspectorRatio));
    if (Number.isFinite(savedRatio) && savedRatio >= 20 && savedRatio <= 80) {
      document.documentElement.style.setProperty('--inspector-ratio', `${savedRatio.toFixed(1)}%`);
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
    sourceStudio?.refreshMetrics();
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
  const filePart = (forest?.filename && forest.filename.trim()) || ws.current.activePath || '';
  const wsPart = (ws.current.title && ws.current.title.trim()) || '';
  const prefix = filePart && wsPart ? `${filePart} · ${wsPart}` : (filePart || wsPart);
  document.title = prefix ? `${prefix} - Proof Forest` : 'Proof Forest';
}

function setFileDrawerWidth(px, persist = true) {
  const clamped = clamp(Math.round(px), 170, 380);
  document.documentElement.style.setProperty('--file-drawer-width', `${clamped}px`);
  fileResizer?.setAttribute('aria-valuenow', String(clamped));
  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.fileDrawerWidth, String(clamped)); } catch {}
  }
}

function setDrawerWidth(px, persist = true) {
  const maxAllowed = Math.max(300, Math.floor(window.innerWidth * 0.6));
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
  // 0. Vertical Left File Explorer Resizer
  let draggingFiles = false;
  fileResizer.addEventListener('pointerdown', (e) => {
    e.preventDefault();
    draggingFiles = true;
    fileResizer.classList.add('is-active');
    workspaceLayout.classList.add('is-resizing');
    fileResizer.setPointerCapture(e.pointerId);
  });

  fileResizer.addEventListener('pointermove', (e) => {
    if (!draggingFiles) return;
    const layoutRect = workspaceLayout.getBoundingClientRect();
    setFileDrawerWidth(e.clientX - layoutRect.left, false);
    renderer.resize();
  });

  const finishFilesDrag = (e) => {
    if (!draggingFiles) return;
    draggingFiles = false;
    fileResizer.classList.remove('is-active');
    workspaceLayout.classList.remove('is-resizing');
    try { fileResizer.releasePointerCapture(e.pointerId); } catch {}
    setFileDrawerWidth(fileDrawer.getBoundingClientRect().width, true);
    renderer.resize();
  };
  fileResizer.addEventListener('pointerup', finishFilesDrag);
  fileResizer.addEventListener('pointercancel', finishFilesDrag);

  fileResizer.addEventListener('dblclick', () => {
    setFileDrawerWidth(220, true);
    renderer.resize();
    announceStatus('Files explorer width reset to default');
  });

  fileResizer.addEventListener('keydown', (e) => {
    const step = e.shiftKey ? 48 : 20;
    const cur = fileDrawer.getBoundingClientRect().width || 220;
    if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
      e.preventDefault();
      setFileDrawerWidth(cur + (e.key === 'ArrowRight' ? step : -step), true);
      renderer.resize();
    }
  });

  // 1. Vertical Right Inspector Width Resizer (Drag + Double-Click Reset + Keyboard Arrows)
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
    setDrawerWidth(layoutRect.right - e.clientX, false);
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
    const cur = sideDrawer.getBoundingClientRect().width || 390;
    if (e.key === 'ArrowRight') {
      e.preventDefault();
      setDrawerWidth(cur - step, true);
      renderer.resize();
    } else if (e.key === 'ArrowLeft') {
      e.preventDefault();
      setDrawerWidth(cur + step, true);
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
  helpDialog?.addEventListener('close', () => {
    helpDialog.returnValue = '';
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

function askConfirmation({ title, desc, note = '', confirmLabel = 'Delete' }) {
  confirmDialogTitle.textContent = title;
  confirmDialogDesc.textContent = desc;
  if (confirmDialogNote) {
    confirmDialogNote.textContent = note;
    confirmDialogNote.hidden = !note;
  }
  btnConfirmAccept.textContent = confirmLabel;
  confirmDialog.returnValue = '';
  return new Promise((resolve) => {
    const onClose = () => {
      const accepted = confirmDialog.returnValue === 'confirm';
      confirmDialog.returnValue = '';
      resolve(accepted);
    };
    confirmDialog.addEventListener('close', onClose, { once: true });
    confirmDialog.showModal();
  });
}

function hidePopoverSafe(popEl) {
  if (!popEl) return;
  if (typeof popEl.hidePopover === 'function') {
    try { popEl.hidePopover(); } catch {}
  }
  popEl.classList.remove('is-manual-open');
}

// ============================================================================
// Left File Explorer, Cloud Workspace Popover & Sync UI
// ============================================================================

let explorerFormMode = null; // { op: 'new-file' | 'rename-file', oldPath?: string }
let pendingWsRenameId = '';

function openExplorerInlineForm(op, { initialValue = '', oldPath = '' } = {}) {
  explorerFormMode = { op, oldPath };
  explorerInlineError.hidden = true;
  explorerInlineError.textContent = '';

  if (op === 'new-file') {
    explorerInlineLabel.textContent = 'New .lean file path';
    explorerInlineInput.placeholder = 'e.g. Modular/Helper.lean';
    explorerInlineSubmit.textContent = 'Create';
  } else if (op === 'rename-file') {
    explorerInlineLabel.textContent = `Rename ${oldPath}`;
    explorerInlineInput.placeholder = 'New relative .lean path';
    explorerInlineSubmit.textContent = 'Rename';
  }

  explorerInlineInput.value = initialValue;
  explorerInlineForm.hidden = false;

  if (workspaceLayout.classList.contains('files-collapsed')) {
    setPaneVisibility({ filesOpen: true });
  }
  explorerInlineInput.focus();
  explorerInlineInput.select();
}

function closeExplorerInlineForm() {
  explorerFormMode = null;
  explorerInlineForm.hidden = true;
  explorerInlineError.hidden = true;
  explorerInlineError.textContent = '';
}

function openWorkspaceRenameForm(wsId, currentTitle) {
  pendingWsRenameId = wsId;
  if (!wsRenameForm || !wsRenameInput) return;
  wsRenameInput.value = currentTitle || '';
  wsRenameForm.hidden = false;
  wsRenameInput.focus();
  wsRenameInput.select();
}

function closeWorkspaceRenameForm() {
  pendingWsRenameId = '';
  if (wsRenameForm) wsRenameForm.hidden = true;
}

let preFullscreenPanes = { filesOpen: true, inspectorOpen: true };

function setPaneVisibility({ filesOpen, inspectorOpen, persist = true } = {}) {
  if (typeof filesOpen === 'boolean') {
    workspaceLayout.classList.toggle('files-collapsed', !filesOpen);
    if (persist) {
      try { localStorage.setItem(STORAGE_KEYS.filesOpen, String(filesOpen)); } catch {}
    }
  }
  if (typeof inspectorOpen === 'boolean') {
    workspaceLayout.classList.toggle('drawer-collapsed', !inspectorOpen);
    if (persist) {
      try { localStorage.setItem(STORAGE_KEYS.inspectorOpen, String(inspectorOpen)); } catch {}
    }
  }
  syncPaneLayoutControls();
  renderer.resize();
}

function toggleFullscreenMode() {
  const filesOpen = !workspaceLayout.classList.contains('files-collapsed');
  const inspectorOpen = !workspaceLayout.classList.contains('drawer-collapsed');
  const isFullscreen = !filesOpen && !inspectorOpen;

  if (!isFullscreen) {
    preFullscreenPanes = {
      filesOpen: filesOpen || !inspectorOpen,
      inspectorOpen: inspectorOpen || !filesOpen,
    };
    if (!filesOpen && !inspectorOpen) {
      preFullscreenPanes = { filesOpen: true, inspectorOpen: true };
    }
    setPaneVisibility({ filesOpen: false, inspectorOpen: false });
    announceStatus('Entered Fullscreen whiteboard');
  } else {
    const restoreFiles = preFullscreenPanes.filesOpen || (!preFullscreenPanes.filesOpen && !preFullscreenPanes.inspectorOpen);
    const restoreInsp = preFullscreenPanes.inspectorOpen || (!preFullscreenPanes.filesOpen && !preFullscreenPanes.inspectorOpen);
    setPaneVisibility({ filesOpen: restoreFiles, inspectorOpen: restoreInsp });
    announceStatus('Exited Fullscreen whiteboard');
  }
}

function syncPaneLayoutControls() {
  const filesCollapsed = workspaceLayout.classList.contains('files-collapsed');
  const inspCollapsed = workspaceLayout.classList.contains('drawer-collapsed');
  const isFullscreen = filesCollapsed && inspCollapsed;

  if (btnFullscreen) {
    btnFullscreen.setAttribute('aria-pressed', String(isFullscreen));
    fullscreenIconUse?.setAttribute('href', isFullscreen ? '#prfrst-ico-minimize' : '#prfrst-ico-maximize');
    if (fullscreenBtnLabel) {
      fullscreenBtnLabel.textContent = isFullscreen ? 'Exit Fullscreen' : 'Fullscreen';
    }
  }

  // Show vertical-center edge `›` / `‹` handles whenever the corresponding pane is collapsed (including Fullscreen)
  if (btnReopenFiles) {
    btnReopenFiles.hidden = !filesCollapsed;
  }
  if (btnReopenInspector) {
    btnReopenInspector.hidden = !inspCollapsed;
  }

  // Show active file path inside canvas top-left status ONLY when Files explorer is collapsed (zero duplication)
  const activePath = ws.activeFile?.path || state.forest?.filename || '';
  const showMetaFile = filesCollapsed && Boolean(activePath);
  if (statActiveFile) {
    statActiveFile.textContent = activePath;
    statActiveFile.hidden = !showMetaFile;
  }
  if (statActiveFileDot) {
    statActiveFileDot.hidden = !showMetaFile;
  }
}

function syncCloudTopbarUI() {
  const wsTitle = ws.current.title || ws.current.id || 'Workspace';
  if (topbarWsTitle) topbarWsTitle.textContent = wsTitle;

  syncPaneLayoutControls();

  const count = ws.current.files.size;
  if (explorerFileCount) {
    explorerFileCount.textContent = String(count);
  }

  const active = ws.activeFile;
  const btnElaborate = document.getElementById('btn-elaborate');
  if (topbarSyncState) {
    if (active?.saving) {
      topbarSyncState.textContent = 'Saving…';
      topbarSyncState.className = 'sync-state';
    } else if (active?.dirty) {
      topbarSyncState.textContent = '● Save ⌘S';
      topbarSyncState.className = 'sync-state is-dirty';
    } else {
      topbarSyncState.textContent = 'Saved';
      topbarSyncState.className = 'sync-state is-saved';
    }
  }
  btnElaborate?.classList.toggle('is-dirty', Boolean(active?.dirty));

  syncDocumentTitle(state.forest);
}

function syncExplorerDirtyIndicators() {
  fileTreeNav.querySelectorAll('[data-file-path]').forEach((btn) => {
    const rec = ws.current.files.get(btn.dataset.filePath);
    const dot = btn.querySelector('.file-dirty-dot');
    if (rec?.dirty && !dot) {
      const span = document.createElement('span');
      span.className = 'file-dirty-dot';
      span.setAttribute('aria-label', 'Unsaved changes');
      btn.appendChild(span);
    } else if (!rec?.dirty && dot) {
      dot.remove();
    }
  });
}

function renderWorkspacePopoverLists() {
  if (workspaceListEl) {
    workspaceListEl.innerHTML = ws.workspaces.map((item) => {
      const isCurrent = item.id === ws.current.id;
      const canDelete = ws.workspaces.length > 1;
      const renBtn = `<button type="button" class="ws-pop-icon-btn" data-ws-rename="${escapeHTML(item.id)}" data-ws-title="${escapeHTML(item.title)}" aria-label="Rename workspace ${escapeHTML(item.title)}" title="Rename workspace">
           <svg class="ui-icon" width="11" height="11" aria-hidden="true"><use href="#prfrst-ico-edit"></use></svg>
         </button>`;
      const delBtn = canDelete
        ? `<button type="button" class="ws-pop-icon-btn is-danger" data-ws-del="${escapeHTML(item.id)}" data-ws-title="${escapeHTML(item.title)}" aria-label="Delete workspace ${escapeHTML(item.title)}" title="Delete workspace">
             <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-trash"></use></svg>
           </button>`
        : '';
      return `
        <li class="ws-pop-row">
          <button type="button" class="ws-pop-select" data-ws-open="${escapeHTML(item.id)}" aria-current="${isCurrent ? 'true' : 'false'}">
            <span class="ws-pop-name">${escapeHTML(item.title)}</span>
            <span class="ws-pop-badge">${item.fileCount} ${item.fileCount === 1 ? 'file' : 'files'}</span>
          </button>
          ${renBtn}
          ${delBtn}
        </li>
      `;
    }).join('');
  }

  if (templateListEl) {
    templateListEl.innerHTML = ws.templates.map((t) => `
      <button type="button" class="ws-tmpl-btn" data-tmpl-id="${escapeHTML(t.id)}">
        <span class="ws-pop-name">${escapeHTML(t.title)}</span>
        <span class="ws-pop-badge">${t.files.length > 1 ? `${t.files.length} files` : t.activeFile}</span>
      </button>
    `).join('');
  }
}

function renderFileExplorerTree() {
  if (!fileTreeNav) return;
  const root = buildFolderTree(ws.fileList);

  const renderNode = (folderNode) => {
    let html = '';
    for (const sub of folderNode.folders.values()) {
      const isOpen = !ws.collapsedFolders.has(sub.path);
      html += `
        <details class="tree-folder" data-folder-path="${escapeHTML(sub.path)}" ${isOpen ? 'open' : ''}>
          <summary class="tree-folder-summary">
            <svg class="ui-icon tree-folder-chevron" width="10" height="10" aria-hidden="true"><use href="#prfrst-ico-chevron"></use></svg>
            <svg class="ui-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-folder"></use></svg>
            <span class="file-tree-name">${escapeHTML(sub.name)}</span>
          </summary>
          <div class="tree-folder-children">
            ${renderNode(sub)}
          </div>
        </details>
      `;
    }

    if (folderNode.files.length > 0) {
      html += `<ul class="file-tree-list" role="list">`;
      for (const rec of folderNode.files) {
        const baseName = rec.path.split('/').pop() || rec.path;
        const isCurrent = rec.path === ws.current.activePath;
        const modName = rec.path.replace(/\.lean$/i, '').replace(/\//g, '.');
        const dirtyDot = rec.dirty ? `<span class="file-dirty-dot" aria-label="Unsaved changes"></span>` : '';
        html += `
          <li class="file-tree-row">
            <button
              type="button"
              class="file-tree-item"
              data-file-path="${escapeHTML(rec.path)}"
              aria-current="${isCurrent ? 'true' : 'false'}"
              title="${escapeHTML(rec.path)} (module ${escapeHTML(modName)})"
            >
              <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-file"></use></svg>
              <span class="file-tree-name">${escapeHTML(baseName)}</span>
              ${dirtyDot}
            </button>
            <span class="file-row-actions">
              <button type="button" class="file-row-btn" data-file-rename="${escapeHTML(rec.path)}" aria-label="Rename ${escapeHTML(rec.path)}" title="Rename">
                <svg class="ui-icon" width="11" height="11" aria-hidden="true"><use href="#prfrst-ico-edit"></use></svg>
              </button>
              <button type="button" class="file-row-btn is-danger" data-file-delete="${escapeHTML(rec.path)}" aria-label="Delete ${escapeHTML(rec.path)}" title="Delete">
                <svg class="ui-icon" width="11" height="11" aria-hidden="true"><use href="#prfrst-ico-trash"></use></svg>
              </button>
            </span>
          </li>
        `;
      }
      html += `</ul>`;
    }
    return html;
  };

  fileTreeNav.innerHTML = renderNode(root);
}

function wireFileExplorerAndCloudMenu() {
  if (btnWorkspaceMenu && workspacePopover && typeof workspacePopover.showPopover !== 'function') {
    btnWorkspaceMenu.addEventListener('click', () => {
      workspacePopover.classList.toggle('is-manual-open');
    });
  }

  btnFullscreen?.addEventListener('click', () => {
    toggleFullscreenMode();
  });

  btnCollapseFiles?.addEventListener('click', () => {
    setPaneVisibility({ filesOpen: false });
    announceStatus('Collapsed Files pane');
  });

  btnReopenFiles?.addEventListener('click', () => {
    setPaneVisibility({ filesOpen: true });
    announceStatus('Expanded Files pane');
  });

  btnCollapseInspector?.addEventListener('click', () => {
    setPaneVisibility({ inspectorOpen: false });
    announceStatus('Collapsed Inspector pane');
  });

  btnReopenInspector?.addEventListener('click', () => {
    setPaneVisibility({ inspectorOpen: true });
    announceStatus('Expanded Inspector pane');
  });

  syncPaneLayoutControls();

  wsRenameForm?.addEventListener('submit', async (e) => {
    e.preventDefault();
    const nextTitle = wsRenameInput?.value.trim() || '';
    if (!nextTitle || !pendingWsRenameId) return;
    const targetId = pendingWsRenameId;
    closeWorkspaceRenameForm();
    await ws.renameWorkspace(nextTitle, targetId).catch((err) => announceStatus(err.message));
    announceStatus(`Renamed workspace to ${nextTitle}`);
  });

  document.getElementById('ws-rename-cancel')?.addEventListener('click', () => {
    closeWorkspaceRenameForm();
  });

  wsRenameInput?.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      e.preventDefault();
      e.stopPropagation();
      closeWorkspaceRenameForm();
    }
  });

  workspacePopover?.addEventListener('toggle', () => {
    closeWorkspaceRenameForm();
  });

  workspacePopover?.addEventListener('click', async (e) => {
    const renBtn = e.target.closest('[data-ws-rename]');
    if (renBtn) {
      e.stopPropagation();
      openWorkspaceRenameForm(renBtn.dataset.wsRename, renBtn.dataset.wsTitle || '');
      return;
    }

    const openBtn = e.target.closest('[data-ws-open]');
    if (openBtn) {
      const id = openBtn.dataset.wsOpen;
      closeWorkspaceRenameForm();
      hidePopoverSafe(workspacePopover);
      if (id && id !== ws.current.id) {
        await ws.openWorkspace(id).catch((err) => announceStatus(err.message));
        announceStatus(`Opened workspace ${ws.current.title}`);
      }
      return;
    }

    const delBtn = e.target.closest('[data-ws-del]');
    if (delBtn) {
      const id = delBtn.dataset.wsDel;
      const title = delBtn.dataset.wsTitle || id;
      hidePopoverSafe(workspacePopover);
      const ok = await askConfirmation({
        title: 'Delete Server Workspace?',
        desc: `Permanently delete "${title}" and all its .lean files from server workspaces?`,
        note: 'Built-in templates remain available under New from Template.',
        confirmLabel: 'Delete Workspace',
      });
      if (ok) {
        await ws.deleteWorkspace(id).catch((err) => announceStatus(err.message));
        announceStatus(`Deleted workspace ${title}`);
      }
      return;
    }

    const tmplBtn = e.target.closest('[data-tmpl-id]');
    if (tmplBtn) {
      const tmplId = tmplBtn.dataset.tmplId;
      hidePopoverSafe(workspacePopover);
      const snap = await ws.createWorkspace({ templateId: tmplId }).catch((err) => {
        announceStatus(err.message);
        return null;
      });
      if (snap) announceStatus(`Created workspace ${snap.title}`);
    }
  });

  document.getElementById('btn-ws-new-blank')?.addEventListener('click', async () => {
    const snap = await ws.createWorkspace({ title: 'Untitled Proof' }).catch((err) => {
      announceStatus(err.message);
      return null;
    });
    if (snap) {
      announceStatus(`Created blank workspace ${snap.title}`);
      openWorkspaceRenameForm(snap.id, snap.title);
    }
  });

  document.getElementById('btn-ws-import-files')?.addEventListener('click', () => {
    hidePopoverSafe(workspacePopover);
    fileOpenInput.value = '';
    fileOpenInput.click();
  });

  document.getElementById('btn-ws-import-folder')?.addEventListener('click', () => {
    hidePopoverSafe(workspacePopover);
    folderOpenInput.value = '';
    folderOpenInput.click();
  });

  document.getElementById('btn-explorer-new-file')?.addEventListener('click', () => {
    const activeDir = ws.current.activePath.includes('/')
      ? ws.current.activePath.slice(0, ws.current.activePath.lastIndexOf('/') + 1)
      : '';
    openExplorerInlineForm('new-file', { initialValue: `${activeDir}Lemma.lean` });
  });

  document.getElementById('btn-explorer-import')?.addEventListener('click', () => {
    wsAddFilesInput.value = '';
    wsAddFilesInput.click();
  });

  document.getElementById('explorer-inline-cancel')?.addEventListener('click', () => {
    closeExplorerInlineForm();
  });

  explorerInlineInput?.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      e.preventDefault();
      closeExplorerInlineForm();
    }
  });

  explorerInlineForm?.addEventListener('submit', async (e) => {
    e.preventDefault();
    if (!explorerFormMode) return;
    const rawVal = explorerInlineInput.value.trim();
    explorerInlineError.hidden = true;
    explorerInlineSubmit.disabled = true;

    try {
      if (explorerFormMode.op === 'new-file') {
        const created = await ws.createFile(rawVal);
        closeExplorerInlineForm();
        announceStatus(`Created ${created}`);
      } else if (explorerFormMode.op === 'rename-file') {
        const renamed = await ws.renameEntry(explorerFormMode.oldPath, rawVal);
        closeExplorerInlineForm();
        announceStatus(`Renamed to ${renamed}`);
      }
    } catch (err) {
      explorerInlineError.textContent = err.message;
      explorerInlineError.hidden = false;
    } finally {
      explorerInlineSubmit.disabled = false;
    }
  });

  fileTreeNav?.addEventListener('toggle', (e) => {
    const details = e.target.closest?.('details.tree-folder');
    if (!details) return;
    const p = details.dataset.folderPath;
    if (!p) return;
    if (details.open) ws.collapsedFolders.delete(p);
    else ws.collapsedFolders.add(p);
  }, true);

  fileTreeNav?.addEventListener('click', async (e) => {
    const renBtn = e.target.closest('[data-file-rename]');
    if (renBtn) {
      e.stopPropagation();
      const targetPath = renBtn.dataset.fileRename;
      openExplorerInlineForm('rename-file', { initialValue: targetPath, oldPath: targetPath });
      return;
    }

    const delBtn = e.target.closest('[data-file-delete]');
    if (delBtn) {
      e.stopPropagation();
      const targetPath = delBtn.dataset.fileDelete;
      const isLast = ws.current.files.size <= 1;
      const ok = await askConfirmation({
        title: `Delete ${targetPath}?`,
        desc: isLast
          ? `Delete "${targetPath}" and reset this workspace to a fresh Main.lean file?`
          : `Remove "${targetPath}" from workspace "${ws.current.title}" on the server?`,
        confirmLabel: 'Delete File',
      });
      if (ok) {
        await ws.deleteEntry(targetPath).catch((err) => announceStatus(err.message));
        announceStatus(`Deleted ${targetPath}`);
      }
      return;
    }

    const fileBtn = e.target.closest('[data-file-path]');
    if (fileBtn) {
      const targetPath = fileBtn.dataset.filePath;
      await ws.switchFile(targetPath).catch((err) => announceStatus(err.message));
    }
  });

  // Drag & drop directly onto Left File Explorer adds/merges into current workspace
  fileDrawer?.addEventListener('dragover', (e) => {
    if (e.dataTransfer?.types?.includes('Files')) {
      e.preventDefault();
      fileDrawer.classList.add('is-drop-target');
    }
  });
  fileDrawer?.addEventListener('dragleave', (e) => {
    if (!fileDrawer.contains(e.relatedTarget)) {
      fileDrawer.classList.remove('is-drop-target');
    }
  });
  fileDrawer?.addEventListener('drop', async (e) => {
    fileDrawer.classList.remove('is-drop-target');
    if (!e.dataTransfer?.files?.length && !e.dataTransfer?.items?.length) return;
    e.preventDefault();
    e.stopPropagation();
    try {
      const snap = await ws.importDataTransfer(e.dataTransfer, { intoCurrent: true });
      if (snap) announceStatus(`Imported files into ${snap.title}`);
    } catch (err) {
      announceStatus(`Import error: ${err.message}`);
    }
  });
}

function normalizeSourceForHashCheck(src) {
  return String(src || '').replace(/\r\n/g, '\n').trimEnd();
}

function isBoardStale() {
  if (!state.forest) return false;
  return normalizeSourceForHashCheck(leanEditor.value) !== normalizeSourceForHashCheck(state.forest.source);
}

function syncBoardStaleState() {
  const stale = isBoardStale();
  if (state.ui.boardStale === stale) return;
  state.ui.boardStale = stale;
  canvasStage?.classList.toggle('is-board-stale', stale);
  if (state.ui.selectedNodeId) {
    const curNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
    if (curNode) renderInspector(curNode);
  }
}

function syncEngineBadge({ engineMode = '', leanVersion = '', language = '' } = {}) {
  if (!engineBadge) return;
  if (engineMode === 'lean4-kernel') {
    engineBadge.textContent = `${formatShortLeanVersion(leanVersion)} · KERNEL`;
    engineBadge.title = leanVersion || '';
  } else if (language && language !== 'lean4') {
    const prof = resolveLanguageProfile({ language });
    engineBadge.textContent = `${prof.displayName.toUpperCase()} · SOURCE ONLY`;
    engineBadge.title = 'No kernel worker configured for this language';
  } else {
    engineBadge.textContent = 'NO LEAN KERNEL';
    engineBadge.title = 'Lean 4 toolchain not detected';
  }
}

function applyForest(forest, fitAfter = false, preferredNodeId = null) {
  state.forest = forest;
  state.ui.pendingParamAction = null;
  state.ui.boardStale = false;
  canvasStage?.classList.remove('is-board-stale');
  rebuildScene();

  syncDocumentTitle(forest);
  sourceStudio.setForest(forest, { filename: ws.activeFile?.path || forest.filename || '' });
  renderDiagnostics(forest.diagnostics || []);

  const previewLeanLabel = document.getElementById('preview-lean-label');
  if (previewLeanLabel) {
    const prof = resolveLanguageProfile({ language: forest.language, filename: forest.filename });
    const ext = forest.fileExt || prof.extensions?.[0] || '.lean';
    previewLeanLabel.textContent = `Active ${prof.displayName} Source (${ext})`;
  }

  syncEngineBadge(forest);

  const treeCount = forest.trees?.length ?? 0;
  const openCount = forest.stats?.openGoals ?? 0;
  const hasIncompleteOrErr = (forest.trees || []).some((t) => t.verdict !== 'verified');
  if (statForestSummary) {
    const summaryRight = openCount > 0
      ? `${openCount} open`
      : hasIncompleteOrErr
        ? 'incomplete'
        : 'verified';
    statForestSummary.textContent = `${treeCount} ${treeCount === 1 ? 'theorem' : 'theorems'} · ${summaryRight}`;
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
  const treeOffsets = state.layout?.treeOffsets || {};
  const foldedMap = state.layout?.foldedNodes || {};
  let hasManualTreeOffsets = false;

  for (const t of state.forest?.trees || []) {
    if (treeOffsets[t.name] || treeOffsets[t.id]) hasManualTreeOffsets = true;
    for (const n of t.nodes || []) {
      if (n.depth >= 2 && n.premiseIds && n.premiseIds.length > 0) {
        totalDeep++;
        if (foldedMap[n.id]) foldedDeep++;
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
  state.layout.orientation = state.orientation;
  state.scene = computeForestLayout(state.forest, state.layout, {
    orientation: state.orientation,
    compactGamma: state.ui.compactGamma,
    draggingPinnedId: state.draggingPinnedId,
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
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card') || e.target.closest('.perf-card') || e.target.closest('.stage-top-right') || e.target.closest('.stage-top-left') || e.target.closest('.pane-edge-reopen')) return;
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
      const nt = state.layout.notes.find((n) => n.id === actionBtn.dataset.noteId);
      if (!nt) return;
      pushCurrentStateToUndo('Change note color');
      const curIdx = NOTE_COLOR_CYCLE.indexOf(nt.color || 'mint');
      nt.color = NOTE_COLOR_CYCLE[(curIdx + 1) % NOTE_COLOR_CYCLE.length];
      const card = actionBtn.closest('.v-board-note');
      if (card) card.dataset.color = nt.color;
      rebuildScene();
      ws.scheduleLayoutAutoSave(state.layout);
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
    if (!card || !state.layout.notes) return;
    const noteId = card.dataset.noteId;
    if (activeNoteEdit && activeNoteEdit.noteId === noteId) return;
    const nt = state.layout.notes.find((n) => n.id === noteId);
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
    const nt = state.layout.notes?.find((n) => n.id === card.dataset.noteId);
    if (nt && activeNoteEdit && activeNoteEdit.noteId === nt.id) {
      if ((nt.body ?? '') !== activeNoteEdit.origBody) {
        commitUndoSnapshot(activeNoteEdit.snap);
        ws.scheduleLayoutAutoSave(state.layout);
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
    if (noteBody && state.layout.notes) {
      const nt = state.layout.notes.find((n) => n.id === noteBody.dataset.noteId);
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
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card') || e.target.closest('.perf-card') || e.target.closest('.stage-top-right') || e.target.closest('.stage-top-left') || e.target.closest('.pane-edge-reopen')) return;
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
        const nt = state.layout.notes.find((x) => x.id === noteCard.dataset.noteId);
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
          if (isBoardStale()) {
            announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before connecting theorems');
            return;
          }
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
          if (isBoardStale()) {
            announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before connecting theorems');
            return;
          }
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
          const tName = state.drag.treeRef.name;
          const curOff = state.layout.treeOffsets[tName] || { x: 0, y: 0 };
          state.layout.treeOffsets[tName] = { ...curOff };
          state.drag.origX = curOff.x;
          state.drag.origY = curOff.y;
        } else if (state.drag.kind === 'branch') {
          materializeAllAutoTreeOffsets();
          const nid = state.drag.nodeRef.id;
          const curPin = state.layout.nodeOffsets[nid] || { x: 0, y: 0 };
          state.layout.nodeOffsets[nid] = { ...curPin };
          state.drag.origX = curPin.x;
          state.drag.origY = curPin.y;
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
      const tName = state.drag.treeRef.name;
      state.layout.treeOffsets[tName] = {
        x: Math.round(state.drag.origX + dxWorld),
        y: Math.round(state.drag.origY + dyWorld),
      };
      rebuildScene();
    } else if (state.drag.kind === 'branch') {
      const nid = state.drag.nodeRef.id;
      state.draggingPinnedId = nid;
      const targetWorldCx = state.drag.origWorldCx + dxWorld;
      const targetWorldCy = state.drag.origWorldCy + dyWorld;
      state.layout.nodeOffsets[nid] = {
        x: Math.round(state.drag.origX + dxWorld),
        y: Math.round(state.drag.origY + dyWorld),
      };
      rebuildScene();

      // Compensate for any parent width collapse on detach so the dragged premise stays glued to the cursor
      const placedAfter = state.scene?.nodesById.get(nid);
      if (placedAfter) {
        const driftX = targetWorldCx - placedAfter.cx;
        const driftY = targetWorldCy - placedAfter.cy;
        if (Math.abs(driftX) > 0.1 || Math.abs(driftY) > 0.1) {
          state.drag.origX += driftX;
          state.drag.origY += driftY;
          state.layout.nodeOffsets[nid] = {
            x: Math.round(state.drag.origX + dxWorld),
            y: Math.round(state.drag.origY + dyWorld),
          };
          rebuildScene();
        }
      }
    } else if (state.drag.kind === 'note') {
      state.drag.noteRef.x = Math.round(state.drag.origX + dxWorld);
      state.drag.noteRef.y = Math.round(state.drag.origY + dyWorld);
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
    state.draggingPinnedId = null;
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
        delete state.layout.nodeOffsets[draggedNodeRef.id];
        rebuildScene();
        announceStatus('Branch snapped back into tree');
      }
    }

    if (wasMoved && dragKind !== 'pan' && preSnap) {
      commitUndoSnapshot(preSnap);
      ws.scheduleLayoutAutoSave(state.layout);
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
    if (e.target.closest('.floating-toolbar') || e.target.closest('.minimap-card') || e.target.closest('.perf-card') || e.target.closest('.stage-top-right') || e.target.closest('.stage-top-left') || e.target.closest('.pane-edge-reopen')) return;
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
    if (!state.layout.treeOffsets[t.name] && !state.layout.treeOffsets[t.id]) {
      const placed = state.scene.treesById.get(t.id);
      if (placed && t.name) {
        state.layout.treeOffsets[t.name] = {
          x: Math.round(placed.baseX),
          y: Math.round(placed.baseY),
        };
      }
    }
  }
}

function toggleFoldNode(nodeId) {
  if (!state.forest) return;
  for (const t of state.forest.trees) {
    const n = t.nodes.find((x) => x.id === nodeId);
    if (n && n.premiseIds && n.premiseIds.length > 0) {
      const nextFolded = !state.layout.foldedNodes[nodeId];
      if (nextFolded) state.layout.foldedNodes[nodeId] = true;
      else delete state.layout.foldedNodes[nodeId];
      rebuildScene();
      ws.scheduleLayoutAutoSave(state.layout);
      const placed = state.scene?.nodesById.get(nodeId);
      if (placed && state.ui.selectedNodeId === nodeId) renderInspector(placed);
      announceStatus(nextFolded ? 'Subtree folded' : 'Subtree unfolded');
      return;
    }
  }
}

function resetNodePin(nodeId) {
  if (!state.forest) return;
  delete state.layout.nodeOffsets[nodeId];
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  const placed = state.scene?.nodesById.get(nodeId);
  if (placed) renderInspector(placed);
  announceStatus('Branch snapped back to tree');
}

function deleteBoardNote(noteId) {
  if (!state.layout.notes) return;
  pushCurrentStateToUndo('Remove note');
  state.layout.notes = state.layout.notes.filter((n) => n.id !== noteId);
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  announceStatus('Note removed');
}

function selectNode(nodeId, fly = false, syncSource = true) {
  state.ui.selectedNodeId = nodeId;
  const node = state.scene?.nodesById.get(nodeId);
  if (!node) return;

  state.ui.activeSourceLine = node.sourceLine || 0;
  if (syncSource) {
    sourceStudio.setFocusedContext({
      treeId: node.treeId || null,
      sourceLine: node.sourceLine || 0,
      scroll: true,
    });
  }
  renderInspector(node);

  if (fly) {
    flyToWorld(node.cx, node.cy, 0.95);
  }
}

function wireInspectorActions() {
  inspectorBody.addEventListener('click', async (e) => {
    const jumpChip = e.target.closest('[data-jump-thm-name]');
    if (jumpChip) {
      await jumpToTheoremDefinition({
        name: jumpChip.dataset.jumpThmName || '',
        filePath: jumpChip.dataset.jumpThmFile || '',
        treeId: jumpChip.dataset.jumpThmTree || '',
        startLine: Number(jumpChip.dataset.jumpThmLine) || 1,
      });
      return;
    }

    const ruleBtn = e.target.closest('[data-rule-idx]');
    if (ruleBtn && state.ui.selectedNodeId) {
      if (ruleBtn.getAttribute('aria-disabled') === 'true' || isBoardStale()) {
        announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before applying rules');
        return;
      }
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
      }).catch(() => {});
      return;
    }

    const btn = e.target.closest('[data-insp-action]');
    if (!btn) return;
    const act = btn.dataset.inspAction;
    const nid = btn.dataset.nodeId;
    if (act === 'elaborate-now') {
      await elaborateEditorSource();
      return;
    }
    if (btn.getAttribute('aria-disabled') === 'true') {
      announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) first');
      return;
    }
    if (act === 'fold') toggleFoldNode(nid);
    else if (act === 'unpin') {
      pushCurrentStateToUndo('Snap branch back');
      resetNodePin(nid);
    } else if (act === 'prune') {
      await mutateProof({
        operation: 'prune_node',
        nodeId: nid,
      }).catch(() => {});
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
      if (isBoardStale()) {
        announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before applying tactics');
        return;
      }
      const inp = document.getElementById('insp-tactic-input');
      const tac = inp?.value.trim() || '';
      if (!tac || !state.ui.selectedNodeId) return;
      await mutateProof({
        operation: 'apply_tactic',
        nodeId: state.ui.selectedNodeId,
        actionId: 'custom_tactic',
        tactic: tac,
      }).catch(() => {});
    } else if (e.target.id === 'insp-param-form') {
      e.preventDefault();
      if (isBoardStale()) {
        announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before applying rules');
        return;
      }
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
      }).catch(() => {});
    }
  });
}

function renderInspector(node) {
  const meta = statusBadgeMeta(node);
  const verdictMeta = verdictBadgeMeta(node.treeVerdict || 'verified');
  const stale = isBoardStale();
  inspRuleKind.textContent = `${node.treeName} · ${verdictMeta.label} · L${node.sourceLine}`;

  const hasErr = Boolean(node.hasError && node.errors?.length);
  const statusIconId = node.status === 'open' ? 'prfrst-ico-open-goal' : 'prfrst-ico-check';
  const statusTone = hasErr
    ? 'tone-error'
    : (node.status === 'open' ? 'tone-open' : 'tone-proven');

  const staleAttr = stale ? ' aria-disabled="true" aria-describedby="insp-stale-banner"' : '';
  const staleBannerHtml = stale
    ? `<div id="insp-stale-banner" class="insp-stale-banner">
         <span>Source edited — elaborate to sync board before applying rules.</span>
         <button type="button" class="flat-btn primary compact" data-insp-action="elaborate-now">Elaborate ⌘↵</button>
       </div>`
    : '';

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
    ? `<button type="button" class="flat-btn compact danger-hover" data-insp-action="prune" data-node-id="${escapeHTML(node.id)}" title="Reset this tactic step and its premises back to an open sorry goal"${staleAttr}>
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#prfrst-ico-reset"></use></svg>
         <span>Reset to sorry</span>
       </button>`
    : '';
  const extractBtn = (node.canEdit && !hasErr)
    ? `<button type="button" class="flat-btn compact" data-insp-action="extract-lemma" data-node-id="${escapeHTML(node.id)}" title="Extract this open subgoal as a standalone theorem tree on the whiteboard"${staleAttr}>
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
    const undoBtn = history.canUndo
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
        title="${escapeHTML(act.description || act.tactic)}"${staleAttr}
      >
        <span class="rule-sym">${escapeHTML(act.ruleSymbol || 'Rule')}</span>
        <span>${escapeHTML(act.label)}</span>
      </button>
    `).join('');

    const paramAct = !stale ? state.ui.pendingParamAction : null;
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
            <button type="submit" class="flat-btn primary compact"${staleAttr}>Apply</button>
          </div>
        </form>
      </div>
    `;
  }

  const lemmaRefsHtml = Array.isArray(node.lemmaRefs) && node.lemmaRefs.length > 0
    ? `<div class="insp-lemma-refs">${node.lemmaRefs.map((ref) => {
        const locLabel = ref.filePath ? `${ref.filePath}:${ref.startLine}` : `L${ref.startLine}`;
        return `<button
          type="button"
          class="lemma-ref-chip"
          data-jump-thm-name="${escapeHTML(ref.name)}"
          data-jump-thm-file="${escapeHTML(ref.filePath || '')}"
          data-jump-thm-tree="${escapeHTML(ref.treeId || '')}"
          data-jump-thm-line="${ref.startLine || 1}"
          title="Go to theorem definition ${escapeHTML(ref.name)} (${escapeHTML(locLabel)})"
        >
          <span aria-hidden="true">↗</span>
          <span>${escapeHTML(ref.name)}</span>
          <span class="lemma-ref-loc">${escapeHTML(locLabel)}</span>
        </button>`;
      }).join('')}</div>`
    : '';

  inspectorBody.innerHTML = `
    ${staleBannerHtml}
    <div class="insp-group">
      <span class="insp-k ${statusTone}">
        <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#${statusIconId}"></use></svg>
        <span>Rule · ${escapeHTML(meta.label)}</span>
      </span>
      <div class="insp-code">${escapeHTML(node.ruleName)} &nbsp;—&nbsp; ${escapeHTML(node.rawTactic)}</div>
      ${lemmaRefsHtml}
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
  btnSaveCloud?.addEventListener('click', () => {
    saveAndElaborateCloud();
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
    state.layout.orientation = orient;
    btnGentzen.setAttribute('aria-pressed', String(orient === 'gentzen'));
    btnTopdown.setAttribute('aria-pressed', String(orient === 'topdown'));
    state.layout.treeOffsets = {};
    rebuildScene();
    ws.scheduleLayoutAutoSave(state.layout);
    fitForestToScreen(false);
  };
  btnGentzen.addEventListener('click', () => setOrientation('gentzen'));
  btnTopdown.addEventListener('click', () => setOrientation('topdown'));

  // Compact Gamma toggle
  const btnGamma = document.getElementById('btn-compact-gamma');
  btnGamma.addEventListener('click', () => {
    state.ui.compactGamma = !state.ui.compactGamma;
    btnGamma.setAttribute('aria-pressed', String(state.ui.compactGamma));
    state.layout.treeOffsets = {};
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
          if (nextFolded) state.layout.foldedNodes[n.id] = true;
          else delete state.layout.foldedNodes[n.id];
        }
      }
    }
    rebuildScene();
    ws.scheduleLayoutAutoSave(state.layout);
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
    state.layout.treeOffsets = {};
    rebuildScene();
    ws.scheduleLayoutAutoSave(state.layout);
    fitForestToScreen(false);
    announceStatus('Arranged theorem trees without overlap');
  });

  document.getElementById('btn-fit').addEventListener('click', () => {
    fitForestToScreen(false);
    announceStatus('Fitted proof forest to viewport');
  });

  btnOpenHelp?.addEventListener('click', () => {
    openHelpDialog();
  });

  window.addEventListener('keydown', (e) => {
    if (e.code === 'Space' && !isEditingText(e.target)) {
      state.spaceHeld = true;
    }
    if ((e.metaKey || e.ctrlKey) && (e.key === 's' || e.key === 'S')) {
      e.preventDefault();
      saveAndElaborateCloud();
      return;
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
    if (isEditingText(e.target) || exportDialog.open || theoremDialog.open || confirmDialog.open || helpDialog?.open) return;
    if (e.metaKey || e.ctrlKey || e.altKey) return;

    if (e.key === '?') {
      e.preventDefault();
      openHelpDialog();
    } else if (e.key === 'f' || e.key === 'F') fitForestToScreen(false);
    else if (e.key === '\\') toggleFullscreenMode();
    else if (e.key === 'e' || e.key === 'E') {
      const open = workspaceLayout.classList.contains('files-collapsed');
      setPaneVisibility({ filesOpen: open });
    } else if (e.key === 'b' || e.key === 'B') {
      const open = workspaceLayout.classList.contains('drawer-collapsed');
      setPaneVisibility({ inspectorOpen: open });
    }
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

const CURATED_MATH_KEYS = [
  'to', 'iff', 'forall', 'exists', 'and', 'or', 'not', 'vdash',
  'top', 'bot', 'ne', 'le', 'ge', '.', 'langle', 'rangle',
  'in', 'sub', 'cup', 'cap', 'alpha', 'beta', 'gamma', 'delta',
  'phi', 'psi', 'omega', 'nat', 'int', 'real',
];

function openHelpDialog() {
  if (!helpDialog) return;
  const prof = sourceStudio?.profile;
  if (helpMathGrid) {
    if (prof?.enableAbbreviations && prof.abbreviations) {
      if (helpMathNote) {
        helpMathNote.textContent = `Active profile (${prof.displayName}): type \\command in Source or New Theorem and press Space or Tab.`;
      }
      const frag = document.createDocumentFragment();
      const seenSyms = new Set();
      for (const key of CURATED_MATH_KEYS) {
        const sym = prof.abbreviations[key];
        if (!sym || seenSyms.has(sym)) continue;
        seenSyms.add(sym);
        const cell = document.createElement('div');
        cell.className = 'math-abbrev-cell';
        const symEl = document.createElement('span');
        symEl.className = 'math-abbrev-sym';
        symEl.textContent = sym;
        const cmdEl = document.createElement('code');
        cmdEl.className = 'math-abbrev-cmd';
        cmdEl.textContent = `\\${key}`;
        cell.append(symEl, cmdEl);
        frag.appendChild(cell);
      }
      helpMathGrid.replaceChildren(frag);
    } else {
      if (helpMathNote) {
        helpMathNote.textContent = `Active profile (${prof?.displayName || 'Proof Source'}) uses native ASCII keywords without backslash expansion.`;
      }
      helpMathGrid.replaceChildren();
    }
  }
  helpDialog.showModal();
}

async function jumpToTheoremDefinition({ name = '', filePath = '', treeId = '', startLine = 1 } = {}) {
  try {
    const curPath = ws.activeFile?.path || '';
    if (filePath && filePath !== curPath) {
      await ws.switchFile(filePath);
    }

    const trees = state.forest?.trees || [];
    const shortTarget = name.includes('.') ? name.slice(name.lastIndexOf('.') + 1) : name;
    let targetTree = null;

    if (treeId && !filePath) {
      targetTree = trees.find((t) => t.id === treeId) || null;
    }
    if (!targetTree && name) {
      targetTree = trees.find((t) => {
        const shortCand = t.name?.includes('.') ? t.name.slice(t.name.lastIndexOf('.') + 1) : t.name;
        return t.name === name || shortCand === shortTarget;
      }) || null;
    }
    if (!targetTree && startLine > 0) {
      targetTree = trees.find((t) => startLine >= t.startLine && startLine <= t.endLine) || null;
    }

    const line = targetTree?.startLine || startLine || 1;
    if (targetTree?.rootId && state.scene?.nodesById.has(targetTree.rootId)) {
      selectNode(targetTree.rootId, true, false);
    }
    sourceStudio.focusLineColumn(line, 1, { scroll: true, focusTextarea: false });
    announceStatus(
      filePath
        ? `Opened ${name || 'definition'} in ${filePath} (L${line})`
        : `Jumped to ${name || 'definition'} (L${line})`,
    );
  } catch (err) {
    announceStatus(err.message || 'Could not open theorem definition');
  }
}

function wireEditorAndExport() {
  if (btnSourceOutline && sourceOutlinePopover && typeof sourceOutlinePopover.showPopover !== 'function') {
    btnSourceOutline.addEventListener('click', () => {
      sourceOutlinePopover.classList.toggle('is-manual-open');
    });
  }

  attachMathAbbreviationInput(thmBindersInput, { getProfile: () => sourceStudio.profile });
  attachMathAbbreviationInput(thmGoalInput, { getProfile: () => sourceStudio.profile });

  document.getElementById('btn-elaborate').addEventListener('click', () => {
    elaborateEditorSource();
  });

  // Import files / .zip / folder into a new or active cloud workspace
  fileOpenInput.addEventListener('change', async () => {
    if (!fileOpenInput.files?.length) return;
    try {
      const snap = await ws.importBrowserFiles(fileOpenInput.files, { intoCurrent: false });
      if (snap) announceStatus(`Imported workspace ${snap.title} (${snap.fileCount} files)`);
    } catch (err) {
      announceStatus(`Import error: ${err.message}`);
    }
  });

  folderOpenInput.addEventListener('change', async () => {
    if (!folderOpenInput.files?.length) return;
    try {
      const snap = await ws.importBrowserFiles(folderOpenInput.files, { intoCurrent: false });
      if (snap) announceStatus(`Imported folder as workspace ${snap.title} (${snap.fileCount} files)`);
    } catch (err) {
      announceStatus(`Folder import error: ${err.message}`);
    }
  });

  wsAddFilesInput.addEventListener('change', async () => {
    if (!wsAddFilesInput.files?.length) return;
    try {
      const snap = await ws.importBrowserFiles(wsAddFilesInput.files, { intoCurrent: true });
      if (snap) announceStatus(`Added files to ${snap.title}`);
    } catch (err) {
      announceStatus(`Import error: ${err.message}`);
    }
  });

  window.addEventListener('dragover', (e) => {
    if (e.dataTransfer?.types?.includes('Files')) {
      e.preventDefault();
    }
  });

  window.addEventListener('drop', async (e) => {
    if (!e.dataTransfer?.files?.length && !e.dataTransfer?.items?.length) return;
    e.preventDefault();
    try {
      const snap = await ws.importDataTransfer(e.dataTransfer, { intoCurrent: false });
      if (snap) announceStatus(`Opened imported workspace ${snap.title}`);
    } catch (err) {
      announceStatus(`Drop import error: ${err.message}`);
    }
  });

  diagDrawer.addEventListener('click', (e) => {
    const item = e.target.closest('[data-diag-line]');
    if (!item) return;
    const line = Number(item.dataset.diagLine) || 1;
    const col = Number(item.dataset.diagCol) || 1;
    state.ui.activeSourceLine = line;
    sourceStudio.focusLineColumn(line, col, { scroll: true, focusTextarea: true });
    if (state.scene) {
      for (const n of state.scene.visibleNodes) {
        if (n.sourceLine === line) {
          selectNode(n.id, true, false);
          break;
        }
      }
    }
  });

  const btnOpenExport = document.getElementById('btn-open-export');
  const scopeWorkspace = document.getElementById('scope-workspace');
  const scopeFile = document.getElementById('scope-file');
  const modeSidecar = document.getElementById('mode-sidecar');
  const modeEmbedded = document.getElementById('mode-embedded');
  const btnDownloadSidecar = document.getElementById('btn-download-sidecar');
  const btnDownloadPrimary = document.getElementById('btn-download-primary');

  const setExportScope = async (scope) => {
    state.exportScope = scope;
    scopeWorkspace.setAttribute('aria-pressed', String(scope === 'workspace'));
    scopeFile.setAttribute('aria-pressed', String(scope === 'file'));
    exportFeedback.textContent = '';
    await refreshExportPreview();
  };

  btnOpenExport.addEventListener('click', async () => {
    exportFeedback.textContent = '';
    await ws.flushPendingSave();
    const defaultScope = ws.current.files.size > 1 ? 'workspace' : 'file';
    state.exportScope = defaultScope;
    scopeWorkspace.setAttribute('aria-pressed', String(defaultScope === 'workspace'));
    scopeFile.setAttribute('aria-pressed', String(defaultScope === 'file'));
    await refreshExportPreview();
    exportDialog.showModal();
  });

  scopeWorkspace.addEventListener('click', () => setExportScope('workspace'));
  scopeFile.addEventListener('click', () => setExportScope('file'));

  modeSidecar.addEventListener('click', async () => {
    state.exportMode = 'sidecar';
    modeSidecar.setAttribute('aria-pressed', 'true');
    modeEmbedded.setAttribute('aria-pressed', 'false');
    await refreshExportPreview();
  });

  modeEmbedded.addEventListener('click', async () => {
    state.exportMode = 'embedded';
    modeSidecar.setAttribute('aria-pressed', 'false');
    modeEmbedded.setAttribute('aria-pressed', 'true');
    await refreshExportPreview();
  });

  document.getElementById('btn-copy-lean').addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(exportLeanCode.textContent || '');
      exportFeedback.textContent = 'Copied .lean to clipboard';
      announceStatus('Copied Lean 4 source to clipboard');
    } catch {
      exportFeedback.textContent = 'Clipboard access denied';
      announceStatus('Copy failed');
    }
  });

  btnDownloadSidecar.addEventListener('click', async () => {
    const data = await refreshExportPreview();
    if (!data?.sidecarJson) return;
    downloadTextBlob(data.sidecarName || 'Layout.prfrst.json', data.sidecarJson, 'application/json');
    exportFeedback.textContent = `Downloaded ${data.sidecarName}`;
    announceStatus(`Downloaded ${data.sidecarName}`);
  });

  btnDownloadPrimary.addEventListener('click', async () => {
    if (state.exportScope === 'workspace') {
      await ws.flushPendingSave();
      triggerWorkspaceZipDownload(state.exportMode);
      exportFeedback.textContent = `Downloading ${ws.current.id || 'workspace'}.zip`;
      announceStatus('Downloaded workspace .zip archive');
    } else {
      const data = await refreshExportPreview();
      if (!data) return;
      downloadTextBlob(data.filename || 'Proof.lean', data.leanContent || '', 'text/plain;charset=utf-8');
      exportFeedback.textContent = `Downloaded ${data.filename}`;
      announceStatus(`Downloaded ${data.filename}`);
    }
  });
}

function downloadTextBlob(filename, textContent, mimeType) {
  const blob = new Blob([textContent], { type: mimeType });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1500);
}

function triggerWorkspaceZipDownload(mode = 'sidecar') {
  if (!ws.current.id) return;
  const a = document.createElement('a');
  a.href = `/api/workspaces/${encodeURIComponent(ws.current.id)}/export-zip?mode=${encodeURIComponent(mode)}`;
  a.download = `${ws.current.id}.zip`;
  document.body.appendChild(a);
  a.click();
  a.remove();
}

function renderDiagnostics(diags) {
  if (!diags || diags.length === 0) {
    diagDrawer.hidden = true;
    diagDrawer.innerHTML = '';
    return;
  }

  diagDrawer.hidden = false;
  diagDrawer.innerHTML = diags.map((d) => {
    const sev = d.severity === 'error' ? 'error' : d.severity === 'warning' ? 'warning' : 'info';
    const col = Math.max(1, d.column || 1);
    return `<button type="button" class="diag-item" data-diag-line="${d.line}" data-diag-col="${col}" title="${escapeHTML(d.message)}">
      <span class="diag-badge sev-${sev}">${escapeHTML(sev)} L${d.line}:${col}</span>
      <span class="diag-msg">${escapeHTML(d.message)}</span>
    </button>`;
  }).join('');
}

async function saveAndElaborateCloud() {
  await elaborateEditorSource(true);
}

async function elaborateEditorSource(announceSaved = false) {
  if (!state.forest) return;
  const prevSnap = normalizeSourceForHashCheck(leanEditor.value) !== normalizeSourceForHashCheck(state.forest.source)
    ? captureSnapshot('Edit source')
    : null;
  state.layout.orientation = state.orientation;
  const active = ws.activeFile;

  try {
    if (active && ws.current.id) {
      active.source = leanEditor.value;
      active.layout = normalizeLayout(state.layout, state.orientation);
      const data = await ws.persistFileRecord(active, { elaborate: true, setActive: true });
      if (prevSnap) commitUndoSnapshot(prevSnap);
      if (data?.forest) {
        applyForest(data.forest, false);
        announceStatus(
          announceSaved
            ? `Saved ${active.path} (${data.forest.stats?.totalNodes || 0} nodes)`
            : `Elaborated & saved ${data.forest.stats?.totalNodes || 0} nodes in ${data.forest.parseTimeUs} µs`
        );
      }
      return;
    }

    const res = await api.elaborate({
      filename: state.forest.filename || 'Scratchpad.lean',
      source: leanEditor.value,
    });
    if (prevSnap) commitUndoSnapshot(prevSnap);
    applyForest(res, false);
    announceStatus(`Elaborated ${res.stats?.totalNodes || 0} nodes in ${res.parseTimeUs} µs`);
  } catch (err) {
    announceStatus(`Elaborate/save failed: ${err.message}`);
  }
}

// ============================================================================
// Interactive Proof Mutation, Undo/Redo History, Context Menu & Theorem Dialog
// ============================================================================

function captureSnapshot(label = 'Proof edit') {
  if (!state.forest) return null;
  state.layout.orientation = state.orientation;
  return history.capture({
    label,
    filename: ws.current.activePath || state.forest.filename || 'Scratchpad.lean',
    source: leanEditor.value,
    layout: state.layout,
    selectedNodeId: state.ui.selectedNodeId,
  });
}

function commitUndoSnapshot(snap) {
  if (!snap) return;
  history.commit(snap);
  syncHistoryButtons();
}

function pushCurrentStateToUndo(label) {
  commitUndoSnapshot(captureSnapshot(label));
}

function syncHistoryButtons() {
  btnUndo.disabled = !history.canUndo;
  btnRedo.disabled = !history.canRedo;
}

async function restoreSnapshot(snap) {
  if (!snap) return;
  state.layout = normalizeLayout(snap.layout);
  state.orientation = state.layout.orientation;
  document.getElementById('btn-orient-gentzen')?.setAttribute('aria-pressed', String(state.orientation === 'gentzen'));
  document.getElementById('btn-orient-topdown')?.setAttribute('aria-pressed', String(state.orientation === 'topdown'));

  const res = await api.elaborate({
    workspaceId: ws.current.id || undefined,
    filename: snap.filename,
    source: snap.source,
  });
  applyForest(res, false, snap.selectedNodeId);

  const active = ws.activeFile;
  if (active) {
    active.source = res.source || snap.source;
    active.layout = normalizeLayout(state.layout, state.orientation);
    ws.scheduleLayoutAutoSave(active.layout);
  }
}

async function performUndo() {
  if (!history.canUndo || state.mutating) return;
  const prev = history.popUndo(captureSnapshot('Current'));
  syncHistoryButtons();
  if (!prev) return;
  try {
    await restoreSnapshot(prev);
    announceStatus(`Undid: ${prev.label}`);
  } catch (err) {
    announceStatus(`Undo failed: ${err.message}`);
  }
}

async function performRedo() {
  if (!history.canRedo || state.mutating) return;
  const next = history.popRedo(captureSnapshot('Current'));
  syncHistoryButtons();
  if (!next) return;
  try {
    await restoreSnapshot(next);
    announceStatus(`Redid: ${next.label}`);
  } catch (err) {
    announceStatus(`Redo failed: ${err.message}`);
  }
}

async function mutateProof(payload) {
  if (!state.forest || state.mutating) return null;
  if (isBoardStale()) {
    announceStatus('Source has un-elaborated edits — press Elaborate (⌘↵) before applying rules');
    return null;
  }
  state.mutating = true;
  hideNodeContextMenu();

  const desiredPosition = payload.position || null;
  if (payload.operation === 'add_theorem' || payload.operation === 'extract_lemma') {
    materializeAllAutoTreeOffsets();
  }
  const preSnap = captureSnapshot(payload.operation);

  try {
    const curFile = ws.current.activePath || state.forest.filename || 'Scratchpad.lean';
    const { position: _omitPos, ...serverPayload } = payload;
    const data = await api.mutate({
      workspaceId: ws.current.id || undefined,
      filename: curFile,
      source: leanEditor.value,
      sourceHash: state.forest.sourceHash || '',
      ...serverPayload,
    });

    commitUndoSnapshot(preSnap);

    if (payload.operation === 'prune_node' && payload.nodeId) {
      delete state.layout.foldedNodes[payload.nodeId];
    }

    if (desiredPosition && data.forest?.trees) {
      const createdTree = data.createdTreeId
        ? data.forest.trees.find((t) => t.id === data.createdTreeId)
        : null;
      const key = createdTree?.name || payload.declName || data.createdTreeId;
      if (key) {
        state.layout.treeOffsets[key] = {
          x: Math.round(desiredPosition.x),
          y: Math.round(desiredPosition.y),
        };
      }
    }

    if (payload.operation === 'extract_lemma' || payload.operation === 'connect_lemma') {
      state.ui.showLinks = true;
      document.getElementById('btn-toggle-links')?.setAttribute('aria-pressed', 'true');
    }

    const submittedCustomTac = payload.actionId === 'custom_tactic' ? (payload.tactic || '') : '';
    state.ui.lastFailedTactic = null;

    applyForest(data.forest, false, data.selectedNodeId);
    ws.recordServerMutatedResult(data.forest, state.layout);

    const focusedNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
    if (focusedNode?.hasError && focusedNode.errors?.length) {
      if (submittedCustomTac) {
        state.ui.lastFailedTactic = { nodeId: focusedNode.id, tactic: submittedCustomTac };
        renderInspector(focusedNode);
      }
      setPaneVisibility({ inspectorOpen: true });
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
        setPaneVisibility({ inspectorOpen: true });
        state.ui.activeSourceLine = rawTree.startLine || 1;
        sourceStudio.focusLineColumn(rawTree.startLine || 1, 1, { scroll: true, focusTextarea: true });
      }
      return;
    }
    if (op === 'thm-toggle-fold') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree) {
        const foldable = rawTree.nodes.filter((n) => n.depth >= 1 && n.premiseIds?.length > 0);
        const anyUnfolded = foldable.some((n) => !state.layout.foldedNodes[n.id]);
        pushCurrentStateToUndo(anyUnfolded ? 'Fold theorem subtrees' : 'Expand theorem subtrees');
        for (const n of foldable) {
          if (anyUnfolded) state.layout.foldedNodes[n.id] = true;
          else delete state.layout.foldedNodes[n.id];
        }
        rebuildScene();
        ws.scheduleLayoutAutoSave(state.layout);
        announceStatus(anyUnfolded ? `Folded subtrees in ${rawTree.name}` : `Expanded subtrees in ${rawTree.name}`);
      }
      return;
    }
    if (op === 'thm-snap-grid') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree) {
        pushCurrentStateToUndo('Snap theorem to grid');
        delete state.layout.treeOffsets[rawTree.name];
        delete state.layout.treeOffsets[rawTree.id];
        rebuildScene();
        ws.scheduleLayoutAutoSave(state.layout);
        announceStatus(`Snapped ${rawTree.name} back to auto-layout`);
      }
      return;
    }

    if (op === 'jump-thm-ref') {
      await jumpToTheoremDefinition({
        name: btn.dataset.thmName || '',
        filePath: btn.dataset.thmFile || '',
        treeId: btn.dataset.thmTree || '',
        startLine: Number(btn.dataset.thmLine) || 1,
      });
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
        setPaneVisibility({ inspectorOpen: true });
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
      setPaneVisibility({ inspectorOpen: true });
      state.ui.activeSourceLine = node.sourceLine || 1;
      sourceStudio.focusLineColumn(node.sourceLine || 1, 1, { scroll: true, focusTextarea: true });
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
  if (!Array.isArray(state.layout.notes)) state.layout.notes = [];

  let nx = Math.round(worldX);
  let ny = Math.round(worldY);
  if (stagger) {
    for (let step = 0; step < 8; step++) {
      const collided = state.layout.notes.some(
        (existing) => Math.abs(existing.x - nx) < 20 && Math.abs(existing.y - ny) < 20
      );
      if (!collided) break;
      nx += 26;
      ny += 26;
    }
  }

  const noteId = `note_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
  state.layout.notes.push({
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
  ws.scheduleLayoutAutoSave(state.layout);
  // Mount the new note synchronously inside the user gesture so `.focus()` succeeds immediately
  renderer.render(state.scene, state.camera, state.ui);
  if (!focusNoteBody(noteId)) {
    requestAnimationFrame(() => focusNoteBody(noteId));
  }
  announceStatus('Added note — type memo or press Esc to finish');
}

function openNewTheoremModal(customPos = null) {
  if (isBoardStale()) {
    announceStatus('Source edited — press Elaborate (⌘↵) before adding a theorem');
    return;
  }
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

  const existing = new Set((state.forest?.trees || []).map((t) => t.name));
  let nextIdx = (state.forest?.trees?.length || 0) + 1;
  while (existing.has(`lemma_${nextIdx}`)) {
    nextIdx++;
  }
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
  const canUndo = history.canUndo;
  const canRedo = history.canRedo;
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
  const treeOffsets = state.layout?.treeOffsets || {};
  const canArrange = Boolean(state.forest?.trees?.some((t) => treeOffsets[t.name] || treeOffsets[t.id]));
  const stale = isBoardStale();

  const html = `
    <div class="popover-head is-sans">Whiteboard</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Whiteboard actions">
      <button type="button" class="popover-item is-recommended" data-ctx-op="new-theorem-here" data-wx="${wx}" data-wy="${wy}" ${stale ? 'disabled' : ''}>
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

  const stale = isBoardStale();
  const hasSubtrees = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0);
  const anyUnfolded = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0 && !state.layout.foldedNodes[n.id]);
  const hasTreeOffset = Boolean(state.layout.treeOffsets[rawTree.name] || state.layout.treeOffsets[rawTree.id]);

  let listHtml = `
    <button type="button" class="popover-item" data-ctx-op="thm-focus-source" data-tree-id="${escapeHTML(rawTree.id)}">
      <span class="popover-item-main">
        <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#prfrst-ico-code"></use></svg>
        <span>Focus in Source</span>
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

  if (hasTreeOffset) {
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
      <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(rootNode.id)}" ${stale ? 'disabled' : ''}>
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
  const stale = isBoardStale();
  const disAttr = stale ? ' disabled' : '';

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
      <button type="button" class="popover-item${act.recommended ? ' is-recommended' : ''}" data-ctx-op="rule" data-node-id="${escapeHTML(node.id)}" data-rule-idx="${idx}"${disAttr}>
        <span>${escapeHTML(act.label)}</span>
        <span class="popover-item-code" aria-hidden="true">${escapeHTML(act.ruleSymbol || '')}</span>
      </button>
    `).join('');
    listHtml += `<hr class="popover-sep">`;
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="extract" data-node-id="${escapeHTML(node.id)}"${disAttr}>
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
        <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(node.id)}"${disAttr}>
          <span>Reset Subtree to sorry</span>
        </button>
      `;
    }
    if (Array.isArray(node.lemmaRefs) && node.lemmaRefs.length > 0) {
      for (const ref of node.lemmaRefs) {
        const loc = ref.filePath ? ref.filePath : `L${ref.startLine}`;
        listHtml += `
          <button
            type="button"
            class="popover-item"
            data-ctx-op="jump-thm-ref"
            data-thm-name="${escapeHTML(ref.name)}"
            data-thm-file="${escapeHTML(ref.filePath || '')}"
            data-thm-tree="${escapeHTML(ref.treeId || '')}"
            data-thm-line="${ref.startLine || 1}"
          >
            <span>Go to ${escapeHTML(ref.name)}</span>
            <span class="popover-item-code" aria-hidden="true">${escapeHTML(loc)}</span>
          </button>
        `;
      }
    }
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="node-focus-source" data-node-id="${escapeHTML(node.id)}">
        <span>Focus in Source</span>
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

async function refreshExportPreview() {
  if (!state.forest) return null;
  const activePath = ws.current.activePath || state.forest.filename || 'ExportedProof.lean';
  state.layout.orientation = state.orientation;
  const layout = normalizeLayout(state.layout, state.orientation);
  const data = await api.exportFile({
    filename: activePath,
    source: leanEditor.value,
    mode: state.exportMode,
    layout,
  });

  const scopeFileLabel = document.getElementById('scope-file-label');
  const previewLeanLabel = document.getElementById('preview-lean-label');
  const previewSidecarLabel = document.getElementById('preview-sidecar-label');
  const btnDownloadSidecar = document.getElementById('btn-download-sidecar');
  const btnPrimaryLabel = document.getElementById('btn-download-primary-label');

  if (scopeFileLabel) {
    scopeFileLabel.innerHTML = `Current File (<code>${escapeHTML(data.filename)}</code>)`;
  }
  if (previewLeanLabel) {
    const prof = resolveLanguageProfile({ filename: activePath });
    previewLeanLabel.textContent = `${activePath} (${prof.displayName})`;
  }
  exportLeanCode.textContent = data.leanContent || '';

  if (state.exportScope === 'workspace') {
    const rootSlug = ws.current.id || 'workspace';
    const manifestLines = [];
    for (const f of ws.fileList) {
      manifestLines.push(`${rootSlug}/${f.path}`);
      const fLayout = f.path === activePath ? layout : f.layout;
      const hasLayout = fLayout && (
        Object.keys(fLayout.treeOffsets || {}).length > 0 ||
        Object.keys(fLayout.nodeOffsets || {}).length > 0 ||
        Object.keys(fLayout.foldedNodes || {}).length > 0 ||
        (fLayout.notes && fLayout.notes.length > 0)
      );
      if (state.exportMode === 'sidecar' && hasLayout) {
        manifestLines.push(`${rootSlug}/${f.path.replace(/\.[^./]+$/, '.prfrst.json')}`);
      }
    }
    if (previewSidecarLabel) {
      previewSidecarLabel.textContent = `Archive Manifest (${rootSlug}.zip)`;
    }
    exportSidecarCode.textContent = manifestLines.join('\n');
    sidecarPreviewCol.style.display = 'flex';
    exportPreviewGrid.classList.remove('single-col');
    if (btnDownloadSidecar) btnDownloadSidecar.hidden = true;
    if (btnPrimaryLabel) btnPrimaryLabel.textContent = `Download ${rootSlug}.zip`;
  } else {
    if (previewSidecarLabel) {
      previewSidecarLabel.textContent = `Layout Sidecar (${data.sidecarName})`;
    }
    exportSidecarCode.textContent = data.sidecarJson || '{}';
    if (state.exportMode === 'embedded') {
      sidecarPreviewCol.style.display = 'none';
      exportPreviewGrid.classList.add('single-col');
      if (btnDownloadSidecar) btnDownloadSidecar.hidden = true;
    } else {
      sidecarPreviewCol.style.display = 'flex';
      exportPreviewGrid.classList.remove('single-col');
      if (btnDownloadSidecar) btnDownloadSidecar.hidden = false;
    }
    if (btnPrimaryLabel) btnPrimaryLabel.textContent = `Download ${data.filename}`;
  }

  return data;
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
