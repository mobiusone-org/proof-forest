// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Interactive Derivation Whiteboard Controller
// Supports resizable left/right Inspector panel, resizable & collapsible Overview minimap,
// R-Tree spatial culling, and round-trip .lean elaboration.

import { api, isAbortError, renderActionableErrorBanner, setApiErrorObserver } from './api.js';
import { ExtensionHost, buildGitSnapshot, buildSelectionSnapshot } from './extension.js';
import {
  HistoryController,
  createEmptyLayout,
  normalizeLayout,
  hasMeaningfulLayout,
  getTreeOffset,
  setTreeOffset,
  hasAnyTreeOffsets,
  findTreeForDeclaration,
  enqueuePendingLayoutMigration,
  drainPendingLayoutMigrations,
  NOTE_BASE_WIDTH,
  NOTE_BASE_MIN_HEIGHT,
  NOTE_COLOR_OPTIONS,
  normalizeNoteColor,
} from './history.js';
import {
  computeForestLayout,
  computeLemmaLinkEndpoints,
  computeSmoothWireCurve,
  resolveStageClickTarget,
  normalizeMarqueeBox,
  queryMarqueeSelection,
  resolveHitBoardEntity,
  materializeAutoTreeOffsets,
  captureMultiMoveOrigins,
  applyMultiMoveDelta,
  isNoteFollowingActiveDrag,
  stepNoteSpringsMap,
  snapWheelZoomToTarget,
  stepCursorPinnedWheelZoom,
  stepCameraFlight,
  WHEEL_ZOOM_TAU_DISCRETE,
  WHEEL_ZOOM_TAU_PINCH,
  WHEEL_ZOOM_LOG_EPS,
  PAN_DRAG_TAU,
  PAN_GLIDE_TAU,
  createPanVelocityBuffer,
  resetPanVelocityBuffer,
  recordPanSample,
  computePanReleaseScreenVelocity,
  stepExponentialPan,
} from './layout.js';
import { ForestRenderer, DIRECT_VECTOR_NODE_CAP, PURE_VECTOR_LOD_MAX_Z } from './renderer.js';
import {
  formatFormulaHTML,
  hitTestSequentSubexpr,
  escapeHTML,
  statusBadgeMeta,
  verdictBadgeMeta,
  setTypographyScale,
  getTypographyMetrics,
  clamp,
  createSvgSpriteIcon,
} from './math.js';
import { WorkspaceController, buildFolderTree, formatBuildAboutMeta, parseUrlGitHubParams } from './workspace.js';
import { WorkspaceDashboardController } from './dashboard.js';
import { GitController } from './git.js';
import { CodeNavController } from './code-nav.js';
import { TutorialController, TUTORIAL_STORAGE_KEY } from './tutorial.js';
import {
  SourceStudio,
  attachMathAbbreviationInput,
  formatPlatformShortcuts,
  installGlobalImeTracker,
  isImeComposingEvent,
  isModBackslashShortcut,
  resolveModLetterKey,
  resolveBoardShortcutKey,
  isPopoverElementOpen,
  hidePopoverElement,
  positionDropdownPopoverFallback,
  showAnchoredPopoverAtPoint,
} from './editor.js';
import {
  collectSymbolReferences,
  collectWorkspaceProblems,
  findBestElaboratedNodeForLine,
  offsetToLine,
  parseImportedDiagnosticTarget,
} from './ide.js';
import {
  resolveLanguageProfile,
  matchesTheoremName,
  sidecarPathForSource,
  pathToModuleName,
  scanInertToken,
} from './languages/index.js';

const SHORTCUTS = formatPlatformShortcuts();

const COMPACT_LAYOUT_QUERY = '(max-width: 48em)';

function isCompactViewport() {
  return window.matchMedia(COMPACT_LAYOUT_QUERY).matches;
}

const STORAGE_KEYS = {
  layoutMode: 'proof-forest.layoutMode',
  fileDrawerWidth: 'proof-forest.fileDrawerWidth.v3',
  filesOpen: 'proof-forest.filesOpen',
  inspectorOpen: 'proof-forest.inspectorOpen',
  drawerWidth: 'proof-forest.drawerWidth.v2',
  inspectorRatio: 'proof-forest.inspectorRatio',
  minimapOpen: 'proof-forest.minimapOpen',
  minimapSize: 'proof-forest.minimapSize',
  fontScale: 'proof-forest.fontScale.v3',
  theme: 'proof-forest.theme',
  lastWorkspaceId: 'proof-forest.lastWorkspaceId',
  pendingGitHubNav: 'proof-forest.pendingGitHubNav.v1',
  tutorialSeen: TUTORIAL_STORAGE_KEY,
};

const history = new HistoryController(50);

const state = {
  forest: null,
  layout: createEmptyLayout('gentzen'),
  scene: null,
  get orientation() {
    return this.layout.orientation === 'topdown' ? 'topdown' : 'gentzen';
  },
  set orientation(v) {
    this.layout.orientation = v === 'topdown' ? 'topdown' : 'gentzen';
  },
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
    wheelZoom: {
      active: false,
      targetZoom: 1.0,
      anchorWx: 0,
      anchorWy: 0,
      anchorSx: 0,
      anchorSy: 0,
      tau: WHEEL_ZOOM_TAU_DISCRETE,
    },
    panSmooth: {
      active: false,
      targetX: 0,
      targetY: 0,
      tau: PAN_DRAG_TAU,
    },
  },

  ui: {
    layoutMode: 'board', // 'board' | 'code'
    theme: 'dark',
    fontScalePct: 100,
    compactGamma: true,
    showLinks: false,
    minimapOpen: true,
    minimapWidth: null,
    minimapHeight: null,
    boardStale: false,
    selectedNodeId: null,
    selectedTreeIds: new Set(),
    selectedNoteIds: new Set(),
    activeMarquee: null,
    hoveredNodeId: null,
    hoveredBarNodeId: null,
    hoveredStubTargetId: null,
    hoveredCapPortTreeId: null,
    connectTargetNodeId: null,
    activeConnectDrag: null,
    activeNoteAnchorDrag: null,
    passiveMoveTreeIds: null,
    passiveMoveBranchId: null,
    noteSprings: new Map(),
    hoveredNoteId: null,
    focusedNoteId: null,
    hoveredNoteAnchorNodeId: null,
    hoveredSymbol: '',
    activeSourceLine: 0,
    zoomInteracting: false,
    pendingParamAction: null,
    pendingTheoremPos: null,
    lastFailedTactic: null,
  },

  zoomHoldUntil: 0,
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
const drawerResizer = document.getElementById('drawer-resizer');
const paneResizer = document.getElementById('pane-resizer');
const inspectorPane = document.getElementById('inspector-pane');
const sourcePane = document.getElementById('source-pane');
const layoutSwitch = document.getElementById('layout-switch');
const btnLayoutBoard = document.getElementById('btn-layout-board');
const btnLayoutCode = document.getElementById('btn-layout-code');

const btnFullscreen = document.getElementById('btn-fullscreen');
const fullscreenIconUse = document.getElementById('fullscreen-icon-use');
const btnToggleFiles = document.getElementById('btn-toggle-files');
const filesEdgeIconUse = document.getElementById('files-edge-icon-use');
const btnToggleInspector = document.getElementById('btn-toggle-inspector');
const inspectorEdgeIconUse = document.getElementById('inspector-edge-icon-use');
const statActiveFile = document.getElementById('stat-active-file');
const stageTopLeft = document.querySelector('.stage-top-left');
const sourceActiveFile = document.getElementById('source-active-file');

const canvasStage = document.getElementById('canvas-stage');
const forestCanvas = document.getElementById('forest-canvas');
const domOverlay = document.getElementById('dom-overlay');
const minimapDock = document.getElementById('minimap-dock');
const minimapDetails = document.getElementById('minimap-details');
const minimapCanvas = document.getElementById('minimap-canvas');
const minimapResizer = document.getElementById('minimap-resizer');

const btnWorkspaceMenu = document.getElementById('btn-workspace-menu');
const wsStageBanner = document.getElementById('ws-stage-banner');
const wsStageKicker = document.getElementById('ws-stage-kicker');
const wsStageDetail = document.getElementById('ws-stage-detail');
const btnStageFork = document.getElementById('btn-stage-fork');
const btnStageForkLabel = document.getElementById('btn-stage-fork-label');
const btnStageSignin = document.getElementById('btn-stage-signin');
const workspacePopover = document.getElementById('workspace-popover');
const topbarWsTitle = document.getElementById('topbar-ws-title');
const wsAccessPanel = document.getElementById('ws-access-panel');
const wsReadonlyBanner = document.getElementById('ws-readonly-banner');
const wsReadonlyText = document.getElementById('ws-readonly-text');
const btnWsPopFork = document.getElementById('btn-ws-pop-fork');
const btnWsPopForkLabel = document.getElementById('btn-ws-pop-fork-label');
const btnWsPopSignin = document.getElementById('btn-ws-pop-signin');
const btnWsPopPin = document.getElementById('btn-ws-pop-pin');
const btnWsPopPinLabel = document.getElementById('btn-ws-pop-pin-label');
const btnWsOwnerPin = document.getElementById('btn-ws-owner-pin');
const btnWsOwnerPinLabel = document.getElementById('btn-ws-owner-pin-label');
const wsOwnerShareBox = document.getElementById('ws-owner-share-box');
const btnNewTheorem = document.getElementById('btn-new-theorem');
const btnAddNote = document.getElementById('btn-add-note');
const wsVisRadios = Array.from(document.querySelectorAll('input[name="ws-visibility"]'));
const wsVisPrivateInput = document.getElementById('ws-vis-private');
const wsVisPrivatePill = document.getElementById('ws-vis-private-pill');
const wsVisMembersInput = document.getElementById('ws-vis-members');
const wsVisMembersPill = document.getElementById('ws-vis-members-pill');
const wsVisPublicInput = document.getElementById('ws-vis-public');
const wsVisPublicPill = document.getElementById('ws-vis-public-pill');
const globalErrorBanner = document.getElementById('global-error-banner');
const wsShareLinkRow = document.getElementById('ws-share-link-row');
const wsShareUrlInput = document.getElementById('ws-share-url-input');
const wsPinnedSection = document.getElementById('ws-pinned-section');
const wsPinnedListEl = document.getElementById('ws-pinned-list');
const wsOwnedSection = document.getElementById('ws-owned-section');
const wsOwnedKicker = document.getElementById('ws-owned-kicker');
const wsSamplesSection = document.getElementById('ws-samples-section');
const wsSamplesListEl = document.getElementById('ws-samples-list');
const wsBrowseSection = document.getElementById('ws-browse-section');
const btnWsBrowseAll = document.getElementById('btn-ws-browse-all');
const btnWsBrowseAllLabel = document.getElementById('btn-ws-browse-all-label');
const wsBrowseCountBadge = document.getElementById('ws-browse-count-badge');
const wsImportSection = document.getElementById('ws-import-section');
const wsImportKicker = document.getElementById('ws-import-kicker');
const btnWsNewBlank = document.getElementById('btn-ws-new-blank');
const btnWsNewBlankLabel = document.getElementById('btn-ws-new-blank-label');
const workspaceListEl = document.getElementById('workspace-list');
const wsRenameForm = document.getElementById('ws-rename-form');
const wsRenameInput = document.getElementById('ws-rename-input');

const explorerReadonlyBadge = document.getElementById('explorer-readonly-badge');
const btnExplorerNewFile = document.getElementById('btn-explorer-new-file');
const btnExplorerImport = document.getElementById('btn-explorer-import');
const explorerInlineForm = document.getElementById('explorer-inline-form');
const explorerInlineLabel = document.getElementById('explorer-inline-label');
const explorerInlineInput = document.getElementById('explorer-inline-input');
const explorerInlineError = document.getElementById('explorer-inline-error');
const explorerInlineSubmit = document.getElementById('explorer-inline-submit');
const fileTreeNav = document.getElementById('file-tree-nav');
const explorerFileCount = document.getElementById('explorer-file-count');

const proverStatusStatic = document.getElementById('prover-status-static');
const btnProverMenu = document.getElementById('btn-prover-menu');
const proverBtnDot = document.getElementById('prover-btn-dot');
const proverBtnLabel = document.getElementById('prover-btn-label');
const proverPickerCaret = document.getElementById('prover-picker-caret');
const proverPopover = document.getElementById('prover-popover');
const proverEnvList = document.getElementById('prover-env-list');
const proverPopNote = document.getElementById('prover-pop-note');
const envSwitchPopover = document.getElementById('env-switch-popover');
const envCalloutPill = document.getElementById('env-callout-pill');
const envCalloutKicker = document.getElementById('env-callout-kicker');
const envCalloutDot = document.getElementById('env-callout-dot');
const envCalloutTitle = document.getElementById('env-callout-title');
const envCalloutDesc = document.getElementById('env-callout-desc');
const btnEnvCalloutClose = document.getElementById('btn-env-callout-close');
const engineBadge = document.getElementById('engine-badge');
const engineStatusDot = document.getElementById('engine-status-dot');
const stageEmptyStatus = document.getElementById('stage-empty-status');
const stageStatusSpinner = document.getElementById('stage-status-spinner');
const stageStatusLabel = document.getElementById('stage-status-label');
const btnStageRetryElaborate = document.getElementById('btn-stage-retry-elaborate');
const btnSession = document.getElementById('btn-session');
const sessionBtnDot = document.getElementById('session-btn-dot');
const sessionPopover = document.getElementById('session-popover');
const sessionPopTitle = document.getElementById('session-pop-title');
const sessionPopBadge = document.getElementById('session-pop-badge');
const sessionUserBox = document.getElementById('session-user-box');
const sessionUserId = document.getElementById('session-user-id');
const sessionPopNote = document.getElementById('session-pop-note');
const sessionPopActions = document.getElementById('session-pop-actions');
const btnSessionGitCreds = document.getElementById('btn-session-git-creds');
const sessionActionLink = document.getElementById('session-action-link');
const sessionAboutLabel = document.getElementById('session-about-label');
const sessionAboutSource = document.getElementById('session-about-source');
const helpAboutLabel = document.getElementById('help-about-label');
const helpAboutSource = document.getElementById('help-about-source');
const btnFontSize = document.getElementById('btn-font-size');
const fontSizePopover = document.getElementById('font-size-popover');
const fontBtnLabel = document.getElementById('font-btn-label');
const fontScaleVal = document.getElementById('font-scale-val');
const fontScaleRange = document.getElementById('font-scale-range');
const btnFontDec = document.getElementById('btn-font-dec');
const btnFontInc = document.getElementById('btn-font-inc');
const perfDetails = document.getElementById('perf-details');
const statFps = document.getElementById('stat-fps');
const statFrameP95 = document.getElementById('stat-frame-p95');
const statRenderMs = document.getElementById('stat-render-ms');
const statLayoutMs = document.getElementById('stat-layout-ms');
const statNodes = document.getElementById('stat-nodes');
const statCulled = document.getElementById('stat-culled');
const statParse = document.getElementById('stat-parse');
const statLod = document.getElementById('stat-lod');
const statZoom = document.getElementById('stat-zoom');
const statOpenGoals = document.getElementById('stat-open-goals');
const liveStatus = document.getElementById('live-status');

const inspectorBody = document.getElementById('inspector-body');
const inspRuleKind = document.getElementById('insp-rule-kind');
const editorWrap = document.getElementById('editor-wrap');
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
const codeMinimap = document.getElementById('code-minimap');
const codeMinimapCanvas = document.getElementById('code-minimap-canvas');
const codeMinimapTip = document.getElementById('code-minimap-tip');
const codeMinimapTipDot = document.getElementById('code-minimap-tip-dot');
const codeMinimapTipText = document.getElementById('code-minimap-tip-text');
const codeMinimapTipLine = document.getElementById('code-minimap-tip-line');
const editorCaretAnchor = document.getElementById('editor-caret-anchor');
const editorSuggestPopover = document.getElementById('editor-suggest-popover');
const editorSuggestList = document.getElementById('editor-suggest-list');
const editorRenamePopover = document.getElementById('editor-rename-popover');
const editorRenameForm = document.getElementById('editor-rename-form');
const editorRenameBadge = document.getElementById('editor-rename-badge');
const editorRenameMeta = document.getElementById('editor-rename-meta');
const editorRenameInput = document.getElementById('editor-rename-input');
const editorRenameSubmit = document.getElementById('editor-rename-submit');
const editorRenameCancel = document.getElementById('editor-rename-cancel');
const editorRenameWsRow = document.getElementById('editor-rename-ws-row');
const editorRenameWsCheck = document.getElementById('editor-rename-ws-check');
const editorRenameWsLabel = document.getElementById('editor-rename-ws-label');
const editorRenameFeedback = document.getElementById('editor-rename-feedback');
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
const githubOpenDialog = document.getElementById('github-open-dialog');
const githubOpenForm = document.getElementById('github-open-form');
const githubOpenRepoInput = document.getElementById('github-open-repo');
const githubOpenRefInput = document.getElementById('github-open-ref');
const githubOpenDirInput = document.getElementById('github-open-dir');
const githubOpenError = document.getElementById('github-open-error');
const btnGithubOpenSubmit = document.getElementById('btn-github-open-submit');
const btnWsOpenGithub = document.getElementById('btn-ws-open-github');
const gitCloneDialog = document.getElementById('git-clone-dialog');
const gitSettingsDialog = document.getElementById('git-settings-dialog');
const btnTheme = document.getElementById('btn-theme');
const btnOpenHelp = document.getElementById('btn-open-help');
const helpMathGrid = document.getElementById('help-math-grid');
const helpMathNote = document.getElementById('help-math-note');

const btnUndo = document.getElementById('btn-undo');
const btnRedo = document.getElementById('btn-redo');
const menuCursorAnchor = document.getElementById('menu-cursor-anchor');
const nodeContextMenu = document.getElementById('node-context-menu');
const codeMenuCursorAnchor = document.getElementById('code-menu-cursor-anchor');
const codeContextMenu = document.getElementById('code-context-menu');
let activeCodeMenuCtx = null;
let restoreEditorFocusOnCodeMenuClose = false;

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

function syncBoardViewIndicator() {
  const dot = document.getElementById('board-view-dot');
  if (dot) {
    dot.hidden = !(state.orientation === 'topdown' || state.deepFolded);
  }
}

function syncOrientationButtons(orient) {
  document.getElementById('btn-orient-gentzen')?.setAttribute('aria-pressed', String(orient === 'gentzen'));
  document.getElementById('btn-orient-topdown')?.setAttribute('aria-pressed', String(orient === 'topdown'));
  syncBoardViewIndicator();
}

function resolveVisibleNodeForSourceLine(line, treeId = null) {
  if (!state.scene) return null;
  const exactBucket = line > 0 ? state.scene.nodesBySourceLine?.get(line) : null;
  if (exactBucket) {
    for (let i = 0; i < exactBucket.length; i++) {
      const n = exactBucket[i];
      if (!treeId || n.treeId === treeId) {
        return n;
      }
    }
  }
  const elab = findBestElaboratedNodeForLine(state.forest, treeId ? { treeId } : null, line);
  if (elab && state.scene.nodesById.has(elab.id)) {
    return state.scene.nodesById.get(elab.id);
  }
  if (treeId) {
    let bestLine = -1;
    let bestVisible = null;
    const treeNodes = state.scene.treesById?.get(treeId)?.nodes || state.scene.visibleNodes;
    for (let i = 0; i < treeNodes.length; i++) {
      const n = treeNodes[i];
      if (n.treeId !== treeId) continue;
      if (n.sourceLine > 0 && n.sourceLine <= line && n.sourceLine >= bestLine) {
        bestLine = n.sourceLine;
        bestVisible = n;
      }
    }
    if (bestVisible) return bestVisible;
  }
  const sp = sourceStudio?.spans?.find((s) => (treeId ? s.id === treeId : (line >= s.startLine && line <= s.endLine)));
  if (sp?.rootId && state.scene.nodesById.has(sp.rootId)) {
    return state.scene.nodesById.get(sp.rootId);
  }
  return null;
}

function selectNodeForSourceLine(line, { announceKind = '' } = {}) {
  if (!state.scene) return;
  const matchedNode = resolveVisibleNodeForSourceLine(line, null);
  if (matchedNode) {
    selectNode(matchedNode.id, false, false);
    focusTheoremTreeOnBoard(matchedNode.treeId, matchedNode, { preferStep: !matchedNode.isRoot });
  }
  if (announceKind) {
    announceStatus(`Jumped to ${announceKind} at L${line}`);
  }
}

let savedBoardCamera = null;
let gitCtl = null;
let codeNav = null;
let wsDiagDebounceTimer = 0;
let dashboardCtl = null;
let tutorialCtl = null;
let extensionHost = null;
let pendingAuthRejectedGitHub = null;

function saveLastWorkspaceForNav() {
  const urlGh = parseUrlGitHubParams(window.location.search);
  const activeGh = !ws.current.id && ws.current.github
    ? {
        repo: ws.current.github.canonicalSpec,
        ref: '',
        dir: ws.current.github.subdir || '',
        file: ws.current.activePath || '',
      }
    : null;
  const ghToSave = urlGh || activeGh || pendingAuthRejectedGitHub;
  if (ghToSave?.repo) {
    try {
      sessionStorage.setItem(STORAGE_KEYS.pendingGitHubNav, JSON.stringify(ghToSave));
    } catch {}
  }
  const pendingWs = new URLSearchParams(window.location.search).get('ws') || ws.current.id || '';
  if (pendingWs) {
    try {
      localStorage.setItem(STORAGE_KEYS.lastWorkspaceId, pendingWs);
    } catch {}
  }
}

function prepareForSignInNav() {
  ws.markIntentionalNavigation();
  saveLastWorkspaceForNav();
}

function dismissGlobalErrorBanner() {
  pendingAuthRejectedGitHub = null;
  if (globalErrorBanner && !globalErrorBanner.hidden) {
    globalErrorBanner.hidden = true;
    globalErrorBanner.classList.remove('is-success', 'has-action');
    globalErrorBanner.replaceChildren();
  }
}

function reportClientError(err, fallbackPrefix = '') {
  if (err && typeof err === 'object' && err.handled) return;
  const rawMsg = err?.message || String(err || 'Request failed');
  const msg = fallbackPrefix ? `${fallbackPrefix}: ${rawMsg}` : rawMsg;
  announceStatus(msg);

  if (globalErrorBanner && err && typeof err === 'object' && err.actionUrl && err.actionLabel) {
    renderActionableErrorBanner(
      globalErrorBanner,
      {
        message: msg,
        actionUrl: err.actionUrl,
        actionLabel: err.actionLabel,
        actionExternal: err.actionExternal,
      },
      {
        onBeforeNavigate: prepareForSignInNav,
        onActionClick: dismissGlobalErrorBanner,
      },
    );
    const closeBtn = document.createElement('button');
    closeBtn.type = 'button';
    closeBtn.className = 'flat-btn compact';
    closeBtn.setAttribute('aria-label', 'Dismiss notice');
    closeBtn.textContent = 'Dismiss';
    closeBtn.addEventListener('click', dismissGlobalErrorBanner);
    globalErrorBanner.appendChild(closeBtn);
  }
}

function buildExtensionWorkspaceSnapshot() {
  return {
    id: ws.current.id || '',
    title: ws.current.title || '',
    visibility: ws.current.visibility || 'private',
    environmentId: ws.resolveEffectiveEnvironment()?.id || ws.current.environmentId || '',
    activeFile: ws.current.activePath || '',
    canWrite: ws.canWriteCurrent,
    dirty: ws.hasAnyUnsaved(),
  };
}

function currentExtensionSelectionSnapshot() {
  const nodeId = state.ui.selectedNodeId || '';
  const node = nodeId ? state.scene?.nodesById.get(nodeId) : null;
  return buildSelectionSnapshot(node, {
    activeFile: ws.current.activePath || state.forest?.filename || '',
    boardStale: isBoardStale(),
  });
}

function notifyExtensionWorkspaceChanged() {
  extensionHost?.emitState('workspace:changed', buildExtensionWorkspaceSnapshot());
}

function notifyExtensionSelectionChanged() {
  extensionHost?.emitState('selection:changed', currentExtensionSelectionSnapshot());
}

function syncBuildAboutUI(statusRes = ws.session) {
  const meta = formatBuildAboutMeta(statusRes);
  for (const lbl of [sessionAboutLabel, helpAboutLabel]) {
    if (!lbl) continue;
    lbl.textContent = meta.labelText;
    lbl.title = meta.titleText;
  }
  for (const link of [sessionAboutSource, helpAboutSource]) {
    if (!link) continue;
    link.href = meta.sourceUrl;
    link.title = `Corresponding Source (${meta.license}): ${meta.sourceUrl}`;
  }
}

function applySessionStatus(statusRes, { syncTopbar = true } = {}) {
  ws.setSessionStatus(statusRes);
  gitCtl?.syncTopbarAvailability();
  syncAuthSessionUI(statusRes);
  syncBuildAboutUI(ws.session);
  syncEngineBadge(statusRes);
  if (syncTopbar) {
    syncCloudTopbarUI();
  }
  extensionHost?.emitState('status:changed', ws.session);
  if (ws.session.uiExtensionUrl) {
    void extensionHost?.loadModule(ws.session.uiExtensionUrl);
  }
}

async function openWorkspaceWithDraftGuard(id) {
  const cleanId = String(id || '').trim();
  if (!cleanId) return false;
  const hasPlaygroundDraft = !ws.canWriteCurrent && ws.hasUnsavedPlaygroundEdits();
  if (cleanId === ws.current.id && !hasPlaygroundDraft) return true;
  if (hasPlaygroundDraft) {
    const isResetSame = cleanId === ws.current.id;
    const ok = await askConfirmation({
      title: isResetSame ? 'Discard Local Draft?' : 'Discard Unsaved Playground Draft?',
      desc: isResetSame
        ? `Reload "${ws.current.title}" from the server and discard your unsaved browser edits?`
        : `Switching workspaces will discard your unsaved browser edits in "${ws.current.title}".`,
      note: ws.session.canPersist
        ? 'Use Fork / Save Copy first if you want to keep your edits on the server.'
        : 'Use Export (.zip / .lean) first if you want to keep a copy.',
      confirmLabel: isResetSame ? 'Discard Draft' : 'Discard & Switch',
    });
    if (!ok) return false;
  }
  await ws.openWorkspace(cleanId);
  syncBrowserWorkspaceQueryParam();
  return true;
}

async function openGitHubRepoWithDraftGuard({ repo, ref = '', dir = '', file = '' } = {}) {
  const cleanRepo = String(repo || '').trim();
  if (!cleanRepo) return null;
  const hasPlaygroundDraft = !ws.canWriteCurrent && ws.hasUnsavedPlaygroundEdits();
  if (hasPlaygroundDraft) {
    const ok = await askConfirmation({
      title: 'Discard Unsaved Playground Draft?',
      desc: `Opening "${cleanRepo}" will discard your unsaved browser edits in "${ws.current.title}".`,
      note: ws.session.canPersist
        ? 'Use Fork / Save Copy first if you want to keep your edits on the server.'
        : 'Use Export (.zip / .lean) first if you want to keep a copy.',
      confirmLabel: 'Discard & Open',
    });
    if (!ok) return null;
  }
  const snap = await ws.openGitHubRepository({ repo: cleanRepo, ref, dir, file });
  syncBrowserWorkspaceQueryParam();
  return snap;
}

function openGitHubDialog(prefill = {}) {
  if (!githubOpenDialog || !ws.canOpenGitHub) return;
  hidePopoverSafe(workspacePopover);
  renderActionableErrorBanner(githubOpenError, '');
  if (githubOpenRepoInput) {
    githubOpenRepoInput.value = prefill.repo ?? (ws.current.github?.canonicalSpec || '');
  }
  if (githubOpenRefInput) {
    githubOpenRefInput.value = prefill.ref ?? '';
  }
  if (githubOpenDirInput) {
    githubOpenDirInput.value = prefill.dir ?? (ws.current.github?.subdir || '');
  }
  if (!githubOpenDialog.open) {
    githubOpenDialog.showModal();
  }
  queueMicrotask(() => {
    githubOpenRepoInput?.focus();
    githubOpenRepoInput?.select();
  });
}

async function forkWorkspaceWithDraftGuard(id) {
  const cleanId = String(id || '').trim();
  if (!cleanId) return;
  if (cleanId === ws.current.id) {
    await handleForkCurrent();
    return;
  }
  const hasPlaygroundDraft = !ws.canWriteCurrent && ws.hasUnsavedPlaygroundEdits();
  if (hasPlaygroundDraft) {
    const ok = await askConfirmation({
      title: 'Discard Unsaved Playground Draft?',
      desc: `Forking another workspace will discard your unsaved browser edits in "${ws.current.title}".`,
      note: 'Use Fork / Save Copy on the current workspace first if you want to keep those edits.',
      confirmLabel: 'Discard & Fork',
    });
    if (!ok) return;
  }
  try {
    const forked = await ws.forkWorkspaceById(cleanId);
    syncBrowserWorkspaceQueryParam();
    announceStatus(`Forked workspace "${forked.title}"`);
  } catch (err) {
    reportClientError(err, 'Fork failed');
  }
}

async function confirmAndDeleteWorkspace(id, title) {
  const cleanId = String(id || '').trim();
  if (!cleanId) return false;
  const label = title || cleanId;
  const ok = await askConfirmation({
    title: 'Delete Server Workspace?',
    desc: `Permanently delete "${label}" and all its source files from server workspaces?`,
    note: 'Built-in samples remain available under Samples.',
    confirmLabel: 'Delete Workspace',
  });
  if (!ok) return false;
  try {
    await ws.deleteWorkspace(cleanId);
    syncBrowserWorkspaceQueryParam();
    announceStatus(`Deleted workspace ${label}`);
    return true;
  } catch (err) {
    reportClientError(err);
    return false;
  }
}

function findFirstOpenGoalNode() {
  if (!state.scene) return null;
  const selId = state.ui.selectedNodeId;
  if (selId && state.scene.nodesById.has(selId)) {
    const sel = state.scene.nodesById.get(selId);
    if (sel?.status === 'open') return sel;
  }
  for (const n of state.scene.visibleNodes || []) {
    if (n.status === 'open') return n;
  }
  for (const n of state.scene.nodesById.values()) {
    if (n.status === 'open') return n;
  }
  return null;
}

const ws = new WorkspaceController({
  onActivateFile(rec, { fitAfter = false, elaborationSkipped = '', verifying = false, stage2 = false } = {}) {
    const resetLoadingTimer = !stage2 && ws.isBootstrapped;
    if (!stage2) {
      dismissGlobalErrorBanner();
      flushActiveNoteEdit({ save: false });
      cancelInFlightEditorElaboration();
      if (restoreElabAbort) {
        restoreElabAbort.abort();
        restoreElabAbort = null;
      }
      inFlightRestoreSnap = null;
      savedBoardCamera = null;
      history.loadStacks(rec.undoStack, rec.redoStack);
      syncHistoryButtons();

      state.layout = normalizeLayout(rec.layout);
      syncOrientationButtons(state.orientation);
      state.camera.wheelZoom.active = false;
      state.camera.panSmooth.active = false;
      state.zoomHoldUntil = 0;
      state.ui.zoomInteracting = false;
      clearBoardSelection();

      if (rec.camera && !fitAfter) {
        state.camera.x = state.camera.targetX = rec.camera.x;
        state.camera.y = state.camera.targetY = rec.camera.y;
        state.camera.zoom = state.camera.targetZoom = rec.camera.zoom;
        state.camera.animating = false;
      }

      try {
        if (ws.current.id && ws.workspaces.some((w) => w.id === ws.current.id)) {
          localStorage.setItem(STORAGE_KEYS.lastWorkspaceId, ws.current.id);
        }
      } catch {}
      syncBrowserWorkspaceQueryParam();
    }

    if (verifying) {
      applyVerifyingSource(rec.path, rec.source, { resetTimer: resetLoadingTimer });
    } else if (rec.forest) {
      applyForest(rec.forest, fitAfter, rec.selectedNodeId);
    } else {
      applyUnverifiedSource(rec.path, rec.source, elaborationSkipped);
    }
    syncCloudTopbarUI();
    if (!ws.current.id && ws.current.github) {
      syncBrowserWorkspaceQueryParam();
    }
    codeNav?.onFileActivated(rec.path);
    notifyExtensionWorkspaceChanged();
  },

  onUrlWorkspaceRejected(rejectedId, err) {
    reportClientError(err, `Shared workspace "${rejectedId}" could not be opened`);
  },

  onUrlGitHubRejected(ghParams, err) {
    if (err?.status === 401 && ghParams?.repo) {
      pendingAuthRejectedGitHub = { ...ghParams };
    }
    const label = ghParams?.repo || 'GitHub repository';
    reportClientError(err, `Public GitHub repository "${label}" could not be opened`);
  },

  onEnvironmentAutoSwitched(info) {
    notifyEnvironmentAutoSwitch(info);
  },

  onEnvironmentNoticeCleared() {
    dismissEnvSwitchCallout({ restoreFocus: false });
  },

  readLiveEditorAndBoardState() {
    flushActiveNoteEdit({ save: false });
    if (!state.forest && !ws.activeFile) return null;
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
    notifyExtensionWorkspaceChanged();
  },

  onWorkspaceGitChanged() {
    gitCtl?.refreshStatus();
  },

  onWorkspaceGitDirtyChanged() {
    gitCtl?.scheduleStatusRefresh(220);
  },

  onWorkspaceListChanged() {
    renderWorkspacePopoverLists();
    syncCloudTopbarUI();
  },

  onSyncStatusChanged() {
    syncCloudTopbarUI();
    syncExplorerDirtyIndicators();
    gitCtl?.syncLiveEditorDirtyState();
    notifyExtensionWorkspaceChanged();
  },

  onWorkspaceCleared() {
    dismissGlobalErrorBanner();
    flushActiveNoteEdit({ save: false });
    if (liveElabAbort) {
      liveElabAbort.abort();
      liveElabAbort = null;
    }
    if (restoreElabAbort) {
      restoreElabAbort.abort();
      restoreElabAbort = null;
    }
    inFlightRestoreSnap = null;
    savedBoardCamera = null;
    codeNav?.resetForWorkspaceClear();
    history.loadStacks([], []);
    syncHistoryButtons();
    state.layout = createEmptyLayout('gentzen');
    syncOrientationButtons('gentzen');
    syncBrowserWorkspaceQueryParam();
    applyEmptyWorkspaceState();
    gitCtl?.refreshStatus();
    notifyExtensionWorkspaceChanged();
  },

  onDraftRestored({ baseWorkspaceId, canPersist, ownedDirty }) {
    announceStatus(
      ownedDirty
        ? `Restored unsaved browser edits — press ${SHORTCUTS.mod}S to save to server`
        : canPersist
          ? (baseWorkspaceId
              ? 'Restored unsaved playground draft — click Fork to save onto the server'
              : 'Restored local draft — click Save Copy to persist onto the server')
          : 'Restored unsaved playground draft from this browser',
    );
  },

  onConfirmDirtyDraftConflict({ title, paths }) {
    const fileNote = paths.length === 1 ? paths[0] : `${paths.length} files (${paths.slice(0, 3).join(', ')})`;
    return askConfirmation({
      title: 'Restore Unsaved Browser Edits?',
      desc: `"${title}" was updated on the server since your unsaved browser edits in ${fileNote}.`,
      note: `Restoring loads your browser draft as unsaved changes (server files stay untouched until you press ${SHORTCUTS.mod}S).`,
      confirmLabel: 'Restore Draft',
    });
  },

  onWorkspaceMissing(missingWsId) {
    void maybeRecoverMissingWorkspace(missingWsId);
  },

  onEmbeddedLayoutExtracted(rec) {
    if (!rec || rec.path !== ws.current.activePath) return;
    if (leanEditor && leanEditor.value !== rec.source) {
      const prevSel = Math.min(rec.source.length, leanEditor.selectionStart || 0);
      leanEditor.value = rec.source;
      leanEditor.setSelectionRange(prevSel, prevSel);
      sourceStudio?.handleViewportResize?.();
    }
    if (rec.layout) {
      state.layout = normalizeLayout(rec.layout);
      syncOrientationButtons(state.orientation);
      if (state.forest) {
        rebuildScene();
        renderSceneNow();
      }
    }
  },

  onSaveError(err) {
    if (!err || err.handled || err.status === 404) return;
    if (err.status === 401 && ws.isDraftPersistedInStorage) {
      const msg =
        'Save failed (session expired) — unsaved edits are backed up in this browser; reload or sign in to save.';
      if (err.actionUrl && err.actionLabel) {
        reportClientError({
          message: msg,
          actionUrl: err.actionUrl,
          actionLabel: err.actionLabel,
          actionExternal: err.actionExternal,
          handled: err.handled,
        });
      } else {
        announceStatus(msg);
      }
      return;
    }
    reportClientError(err, 'Save failed');
  },

  onElaborateError(err) {
    if (err && typeof err === 'object' && !err.handled && err.actionUrl && err.actionLabel) {
      reportClientError(err);
    }
  },
});

let recoveringMissingWs = false;

async function maybeRecoverMissingWorkspace(missingWsId) {
  if (recoveringMissingWs || !missingWsId || ws.current.id !== missingWsId || ws.current.files.size === 0) {
    return;
  }
  recoveringMissingWs = true;
  try {
    ws.flushBrowserDraftSync({ captureLive: true, forceEmergency: true });
    if (!ws.session.canPersist) {
      await ws.detachMissingServerWorkspace();
      syncBrowserWorkspaceQueryParam();
      announceStatus('Workspace is no longer on the server — converted to local draft buffer (use Export to save).');
      return;
    }
    const title = ws.current.title || missingWsId;
    const count = ws.current.files.size;
    const accepted = await askConfirmation({
      title: 'Workspace Not Found on Server',
      desc: `"${title}" no longer exists on the server, but all ${count} ${count === 1 ? 'file' : 'files'} and whiteboard layouts remain in this browser tab.`,
      note: 'Save them as a new server workspace now, or cancel to keep editing locally and export.',
      confirmLabel: 'Save as New Workspace',
      destructive: false,
    });
    if (accepted) {
      const saved = await ws.saveCurrentBufferAsNewWorkspace({ title });
      syncBrowserWorkspaceQueryParam();
      announceStatus(`Recovered & saved workspace "${saved.title}"`);
    } else {
      await ws.detachMissingServerWorkspace();
      syncBrowserWorkspaceQueryParam();
      announceStatus('Converted to local draft buffer — click Save Copy or Export anytime.');
    }
  } catch (recErr) {
    announceStatus(`Workspace recovery failed: ${recErr.message}`);
  } finally {
    recoveringMissingWs = false;
  }
}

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
  caretAnchorEl: editorCaretAnchor,
  suggestPopover: editorSuggestPopover,
  suggestListEl: editorSuggestList,
  renamePopover: editorRenamePopover,
  renameFormEl: editorRenameForm,
  renameBadgeEl: editorRenameBadge,
  renameMetaEl: editorRenameMeta,
  renameInputEl: editorRenameInput,
  renameSubmitBtn: editorRenameSubmit,
  renameCancelBtn: editorRenameCancel,
  renameWsRowEl: editorRenameWsRow,
  renameWsCheckEl: editorRenameWsCheck,
  renameWsLabelEl: editorRenameWsLabel,
  renameFeedbackEl: editorRenameFeedback,
  minimapEl: codeMinimap,
  minimapCanvasEl: codeMinimapCanvas,
  minimapTipEl: codeMinimapTip,
  minimapTipDotEl: codeMinimapTipDot,
  minimapTipTextEl: codeMinimapTipText,
  minimapTipLineEl: codeMinimapTipLine,
  getWorkspacePathSet: () => new Set(ws.current.files.keys()),
  getWorkspaceFiles: () => ws.current.files,
  getForest: () => state.forest,
  canMutate: () => !state.mutating,
  isSourceVisible: () =>
    state.ui.layoutMode === 'code' || !workspaceLayout?.classList.contains('drawer-collapsed'),

  onSourceEdited(nextSource) {
    ws.markEditorEdited(nextSource, state.layout);
    syncBoardStaleState();
    codeNav?.onSourceEdited();
    if (wsDiagDebounceTimer) clearTimeout(wsDiagDebounceTimer);
    wsDiagDebounceTimer = window.setTimeout(() => {
      wsDiagDebounceTimer = 0;
      if (state.ui.diagScope === 'workspace') {
        renderDiagnostics(state.forest?.diagnostics || []);
      }
      renderFileExplorerTree();
    }, 200);
  },

  onCursorNavigate({ line, treeId, treeChanged = false, reason = 'input', panCanvas = false }) {
    state.ui.activeSourceLine = line;
    if (!state.scene) return;

    const bestNode = resolveVisibleNodeForSourceLine(line, treeId);
    if (!bestNode) return;
    selectNode(bestNode.id, false, false);

    const targetTreeId = treeId || bestNode.treeId || null;
    const layoutTree = targetTreeId ? state.scene.treesById.get(targetTreeId) : null;
    const onDeclHeader = Boolean(layoutTree && line <= (layoutTree.startLine || 0));

    if (
      panCanvas ||
      (reason === 'click' && layoutTree && (treeChanged || onDeclHeader || !isTreeFocusedInStage(layoutTree))) ||
      (reason === 'keyboard' && layoutTree && treeChanged)
    ) {
      focusTheoremTreeOnBoard(targetTreeId, bestNode, { preferStep: !onDeclHeader });
    } else if (reason === 'click' || reason === 'keyboard') {
      ensureNodeVisibleInStage(bestNode, { minZoom: reason === 'click' ? 0.72 : 0 });
    } else if (reason === 'input' && state.ui.layoutMode === 'code' && renderer?.stageVisible) {
      if (layoutTree && treeChanged) {
        focusTheoremTreeOnBoard(targetTreeId, bestNode, { preferStep: !onDeclHeader });
      } else {
        ensureNodeVisibleInStage(bestNode);
      }
    }
  },

  onSelectTree(treeId, { panCanvas = false } = {}) {
    const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
    if (rawTree?.rootId && state.scene?.nodesById.has(rawTree.rootId)) {
      selectNode(rawTree.rootId, false, false);
      if (panCanvas) {
        focusTheoremTreeOnBoard(treeId);
      }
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
    selectNodeForSourceLine(target.line, { announceKind: target.kind });
  },

  async onRenameSymbol(edits) {
    await executeWorkspaceSymbolRename(edits);
  },

  onIdeStatus(msg) {
    if (msg) announceStatus(msg);
  },

  onContextMenu(ctx) {
    openCodeContextMenu(ctx);
  },

  onDismissContextMenu() {
    if (isPopoverElementOpen(codeContextMenu)) {
      restoreEditorFocusOnCodeMenuClose = false;
      hidePopoverSafe(codeContextMenu);
    }
  },
});

async function init() {
  restoreWorkspacePreferences();
  installModernWebFallbacks();
  syncCanvasViewport();
  if (typeof ResizeObserver === 'function' && canvasStage) {
    const stageObserver = new ResizeObserver(() => {
      syncCanvasViewport();
      sourceStudio.handleViewportResize();
      syncStageBannerInsets();
    });
    stageObserver.observe(canvasStage);
    if (minimapCanvas) stageObserver.observe(minimapCanvas);
    if (leanEditor) stageObserver.observe(leanEditor);
    if (editorWrap) stageObserver.observe(editorWrap);
    if (codeMinimap) stageObserver.observe(codeMinimap);
    if (stageTopLeft) stageObserver.observe(stageTopLeft);
  }
  const reducedMotionMql = window.matchMedia('(prefers-reduced-motion: reduce)');
  reducedMotionMql.addEventListener?.('change', (e) => {
    state.reducedMotion = e.matches;
    if (e.matches) {
      clearNoteSprings();
      state.zoomHoldUntil = 0;
      state.ui.zoomInteracting = false;
      if (state.camera.panSmooth.active) {
        state.camera.x = state.camera.panSmooth.targetX;
        state.camera.y = state.camera.panSmooth.targetY;
        state.camera.panSmooth.active = false;
      }
      if (state.camera.wheelZoom.active) {
        snapWheelZoomToTarget(state.camera, renderer.width, renderer.height);
      }
      if (state.camera.animating) {
        state.camera.x = state.camera.targetX;
        state.camera.y = state.camera.targetY;
        state.camera.zoom = state.camera.targetZoom;
        state.camera.animating = false;
      }
    }
  });

  window.addEventListener('resize', () => {
    invalidateStageRectCache();
    const curRemPx = parseFloat(getComputedStyle(document.documentElement).fontSize) || 16;
    if (Math.abs(curRemPx - lastRootRemPx) > 0.05) {
      applyFontScale(state.ui.fontScalePct, false);
    }
    if (
      isCompactViewport() &&
      !workspaceLayout.classList.contains('files-collapsed') &&
      !workspaceLayout.classList.contains('drawer-collapsed')
    ) {
      workspaceLayout.classList.add('files-collapsed');
      syncPaneLayoutControls();
    }
    clampDrawerWidthToViewport();
    syncCanvasViewport();
    tutorialCtl?.notifyLayoutGeometryChanged();
    refreshEnvCalloutPosition();
  });
  window.addEventListener('scroll', invalidateStageRectCache, { passive: true });

  window.addEventListener('storage', (e) => {
    tutorialCtl?.handleStorageEvent(e);
    if (e.key === STORAGE_KEYS.theme && (e.newValue === 'light' || e.newValue === 'dark')) {
      applyTheme(e.newValue, false);
    } else if (e.key === STORAGE_KEYS.layoutMode && (e.newValue === 'board' || e.newValue === 'code')) {
      preFullscreenPanes.active = false;
      setLayoutMode(e.newValue, { persist: false });
    } else if (e.key === STORAGE_KEYS.fontScale && e.newValue) {
      const pct = Number(e.newValue);
      if (Number.isFinite(pct) && pct >= 80 && pct <= 150) {
        applyFontScale(pct, false);
      }
    } else if (e.key === STORAGE_KEYS.minimapSize) {
      if (!e.newValue) {
        setMinimapSize(null, null, false);
      } else {
        try {
          const parsed = JSON.parse(e.newValue);
          if (Number.isFinite(parsed?.w) && Number.isFinite(parsed?.h)) {
            setMinimapSize(parsed.w, parsed.h, false, { clampToStage: false });
          }
        } catch {}
      }
      syncCanvasViewport();
    }
  });

  window.addEventListener('pagehide', () => {
    ws.flushAutoSaveOnHide();
  });

  window.addEventListener('beforeunload', (e) => {
    if (ws.shouldPreventBeforeUnload()) {
      e.preventDefault();
    }
  });

  installGlobalImeTracker();
  syncPlatformShortcutLabels();
  wireSplitResizers();
  wireFileExplorerAndCloudMenu();
  wireCopyLinkCommands();
  wireMinimapDisclosure();
  wireCanvasInteractions();
  wireToolbarAndShortcuts();
  wireInspectorActions();
  wireEditorAndExport();
  wireTheoremModalAndContextMenu();

  gitCtl = new GitController({
    ws,
    announceStatus,
    askConfirmation,
    hideWorkspacePopover: () => hidePopoverSafe(workspacePopover),
    onFileBadgesChanged: () => renderFileExplorerTree(),
    onGitStatusChanged: (st) => {
      extensionHost?.emitState('git:changed', buildGitSnapshot(st));
      codeNav?.onGitStatusUpdated(st);
    },
    onViewFileDiff: (targetPath) => {
      codeNav?.openGitDiffDialog(targetPath);
    },
    onBeforeNavigate: prepareForSignInNav,
  });

  codeNav = new CodeNavController({
    ws,
    api,
    sourceStudio,
    getGitController: () => gitCtl,
    getForest: () => state.forest,
    ensureSourceVisible: () => {
      if (state.ui.layoutMode !== 'code' && workspaceLayout?.classList.contains('drawer-collapsed')) {
        setPaneVisibility({ inspectorOpen: true });
      }
    },
    navigateToFileLine: async (targetPath, line = 1, col = 1) => {
      if (targetPath && targetPath !== ws.current.activePath && ws.current.files.has(targetPath)) {
        await ws.switchFile(targetPath);
      }
      state.ui.activeSourceLine = line;
      sourceStudio.focusLineColumn(line, col, { scroll: true, focusTextarea: true });
      selectNodeForSourceLine(line);
    },
    announceStatus,
  });
  sourceStudio.onBeforeNavigateJump = () => codeNav?.recordJumpOrigin();

  dashboardCtl = new WorkspaceDashboardController({
    ws,
    api,
    announceStatus,
    describeEnv: (env, opts) => describeProverEnvironmentDisplay(env, opts),
    onOpenWorkspace: async (id) => {
      try {
        const opened = await openWorkspaceWithDraftGuard(id);
        if (opened) {
          announceStatus(`Opened workspace ${ws.current.title}`);
        }
      } catch (err) {
        reportClientError(err);
      }
    },
    onForkWorkspace: async (id) => {
      await forkWorkspaceWithDraftGuard(id);
    },
    onDeleteWorkspace: async (id, title) => confirmAndDeleteWorkspace(id, title),
    onCreateBlank: () => {
      btnWsNewBlank?.click();
    },
    onImportFiles: () => {
      fileOpenInput.value = '';
      fileOpenInput.click();
    },
    onCloneGit: () => {
      gitCtl?.openCloneDialog();
    },
    onOpenGitHub: () => {
      openGitHubDialog();
    },
  });

  extensionHost = new ExtensionHost({
    getStatus: () => ws.session,
    getWorkspace: buildExtensionWorkspaceSnapshot,
    getSelection: currentExtensionSelectionSnapshot,
    getGitStatus: () => buildGitSnapshot(gitCtl?.status),
    onSlotChanged: (slotName) => {
      if (slotName === 'prover:footer') {
        syncProverPopoverUI(state.forest || {});
      }
    },
    actions: {
      announce: (msg) => announceStatus(String(msg || '')),
      refreshStatus: async () => {
        const nextStatus = await api.fetchStatus();
        applySessionStatus(nextStatus, { syncTopbar: true });
        return extensionHost.facade.getStatus();
      },
      refreshWorkspaces: async () => {
        await ws.refreshWorkspaceList();
      },
      openWorkspace: async (workspaceId) => {
        const opened = await openWorkspaceWithDraftGuard(workspaceId);
        return opened ? extensionHost.facade.getWorkspace() : null;
      },
      fillGitCloneForm: (fields = {}) => gitCtl?.fillCloneForm(fields),
      applyTactic: async (nodeId, tactic) => {
        const cleanNodeId = String(nodeId || '').trim();
        const cleanTactic = String(tactic || '').trim();
        if (!cleanNodeId || !cleanTactic) return null;
        if (!state.scene?.nodesById.has(cleanNodeId)) {
          announceStatus(`Target sequent "${cleanNodeId}" is not available on the active board`);
          return null;
        }
        return mutateProof({
          operation: 'apply_tactic',
          nodeId: cleanNodeId,
          actionId: 'custom_tactic',
          tactic: cleanTactic,
        });
      },
      insertSourceText: (text) => {
        if (!ws.session.canExecute || !leanEditor || leanEditor.readOnly) return false;
        const str = String(text ?? '');
        if (!str) return false;
        const selStart = Number.isFinite(leanEditor.selectionStart)
          ? leanEditor.selectionStart
          : leanEditor.value.length;
        const selEnd = Number.isFinite(leanEditor.selectionEnd)
          ? leanEditor.selectionEnd
          : selStart;
        sourceStudio.replaceRangeUndoable(selStart, selEnd, str);
        return true;
      },
      prepareForNavigation: ({ flushServerSave = true } = {}) =>
        ws.prepareForNavigation({
          flushServerSave,
          onBeforeNavigate: saveLastWorkspaceForNav,
        }),
    },
  });

  setApiErrorObserver((apiErr, meta) => {
    const res = extensionHost?.emit('api:error', {
      message: apiErr.message,
      status: apiErr.status,
      code: apiErr.code || '',
      actionLabel: apiErr.actionLabel || '',
      actionUrl: apiErr.actionUrl || '',
      details: apiErr.details || null,
      url: meta?.url || '',
      method: meta?.method || 'GET',
    });
    if (res?.handled) {
      apiErr.handled = true;
    }
  });

  tutorialCtl = new TutorialController({
    shortcuts: SHORTCUTS,
    isCompactViewport,
    getState: () => state,
    findFirstOpenGoalNode,
    onFocusOpenGoal: (node) => {
      if (state.ui.layoutMode === 'code' && workspaceLayout.classList.contains('drawer-collapsed')) {
        setPaneVisibility({ inspectorOpen: true });
      }
      selectNode(node.id, false, true);
      focusTheoremTreeOnBoard(node.treeId, node, { preferStep: true, instant: false });
      announceStatus(`Focused open goal in ${node.treeName}`);
    },
    onFitForest: () => {
      fitForestToScreen(false);
      announceStatus('Fitted proof forest to viewport');
    },
    onInspectOpenGoal: (node) => {
      preFullscreenPanes.active = false;
      if (workspaceLayout.classList.contains('drawer-collapsed')) {
        setPaneVisibility({ inspectorOpen: true });
      }
      selectNode(node.id, false, true);
      focusTheoremTreeOnBoard(node.treeId, node, { preferStep: true, instant: false });
      requestAnimationFrame(() => {
        const firstRule =
          inspectorBody?.querySelector('.rule-chip:not([aria-disabled="true"])') ||
          document.getElementById('insp-tactic-input');
        firstRule?.focus?.({ preventScroll: true });
      });
      announceStatus(`Inspecting open goal in ${node.treeName}`);
    },
    onToggleLinks: () => {
      document.getElementById('btn-toggle-links')?.click();
    },
    onToggleLayoutMode: () => {
      toggleLayoutMode();
    },
    announceStatus,
  });

  startRenderLoop();
  setStageEmptyStatus('loading', 'Loading workspace…');

  try {
    let savedWsId = '';
    try { savedWsId = localStorage.getItem(STORAGE_KEYS.lastWorkspaceId) || ''; } catch {}
    const urlParams = new URLSearchParams(window.location.search);
    const urlWsId = urlParams.get('ws') || '';
    let urlGithub = parseUrlGitHubParams(window.location.search);

    const statusRes = await api.fetchStatus();
    applySessionStatus(statusRes, { syncTopbar: false });
    if (!urlGithub && !urlWsId && statusRes.authenticated) {
      try {
        const rawPendingGh = sessionStorage.getItem(STORAGE_KEYS.pendingGitHubNav);
        if (rawPendingGh) {
          sessionStorage.removeItem(STORAGE_KEYS.pendingGitHubNav);
          const parsedGh = JSON.parse(rawPendingGh);
          if (parsedGh && typeof parsedGh.repo === 'string' && parsedGh.repo.trim()) {
            urlGithub = {
              repo: parsedGh.repo.trim(),
              ref: typeof parsedGh.ref === 'string' ? parsedGh.ref.trim() : '',
              dir: typeof parsedGh.dir === 'string' ? parsedGh.dir.trim() : '',
              file: typeof parsedGh.file === 'string' ? parsedGh.file.trim() : '',
            };
          }
        }
      } catch {}
    }
    const hadUrlGhOrWs = Boolean(urlGithub || urlWsId);
    await ws.bootstrap(savedWsId, { urlWsId, urlGithub });
    if (ws.current.github) {
      pendingAuthRejectedGitHub = null;
      syncBrowserWorkspaceQueryParam();
    } else if (hadUrlGhOrWs) {
      syncBrowserWorkspaceQueryParam();
    }
    if (!statusRes.canExecute) {
      if (ws.current.id) {
        if (leanEditor) leanEditor.readOnly = true;
        announceStatus('Viewing public read-only workspace — sign in to edit or run proofs.');
      } else {
        setStageEmptyStatus('hidden');
        if (inspectorBody) {
          inspectorBody.innerHTML = '<p class="empty-hint">Sign in to open workspaces and verify proofs.</p>';
        }
        announceStatus('Authentication required — access this server through your configured sign-in proxy.');
      }
    } else {
      if (leanEditor) leanEditor.readOnly = false;
      tutorialCtl?.maybeAutoStart({
        urlSearch: window.location.search,
        canExecute: Boolean(statusRes.canExecute),
      });
    }
  } catch (err) {
    setStageEmptyStatus('hidden');
    if (engineBadge) {
      engineBadge.textContent = 'Offline';
      engineBadge.title = 'Cannot reach the Proof Forest server';
    }
    if (proverBtnLabel) {
      proverBtnLabel.textContent = 'Offline';
    }
    if (btnProverMenu) {
      btnProverMenu.title = 'Cannot reach the Proof Forest server';
    }
    if (engineStatusDot) {
      engineStatusDot.dataset.tone = 'offline';
    }
    if (proverBtnDot) {
      proverBtnDot.dataset.tone = 'offline';
    }
    if (!state.scene && inspectorBody) {
      inspectorBody.innerHTML = '<p class="empty-hint">Cannot reach the Proof Forest server.</p>';
    }
    syncAuthSessionUI({ offline: true });
    announceStatus(err.message || 'Server offline');
  }
}

function restoreWorkspacePreferences() {
  try {
    localStorage.removeItem('proof-forest.fileDrawerWidth');
    localStorage.removeItem('proof-forest.fileDrawerWidth.v2');
    localStorage.removeItem('proof-forest.drawerWidth');
    localStorage.removeItem('proof-forest.fontScale');
    localStorage.removeItem('proof-forest.fontScale.v2');

    const savedFilesW = Number(localStorage.getItem(STORAGE_KEYS.fileDrawerWidth));
    if (Number.isFinite(savedFilesW) && savedFilesW >= 190 && savedFilesW <= 460) {
      setFileDrawerWidth(savedFilesW, false);
    }
    if (isCompactViewport()) {
      workspaceLayout.classList.add('files-collapsed', 'drawer-collapsed');
    } else {
      const savedFilesOpen = localStorage.getItem(STORAGE_KEYS.filesOpen);
      if (savedFilesOpen === 'false') {
        workspaceLayout.classList.add('files-collapsed');
      }
      const savedInspOpen = localStorage.getItem(STORAGE_KEYS.inspectorOpen);
      if (savedInspOpen === 'false') {
        workspaceLayout.classList.add('drawer-collapsed');
      }
    }
    const savedWidth = Number(localStorage.getItem(STORAGE_KEYS.drawerWidth));
    if (Number.isFinite(savedWidth) && savedWidth >= 280 && savedWidth <= 2400) {
      setDrawerWidth(savedWidth, false);
    }
    const savedRatio = Number(localStorage.getItem(STORAGE_KEYS.inspectorRatio));
    if (Number.isFinite(savedRatio) && savedRatio >= 18 && savedRatio <= 78) {
      setInspectorRatio(savedRatio, false);
    }
    const savedMini = localStorage.getItem(STORAGE_KEYS.minimapOpen);
    if (savedMini === 'false') {
      minimapDetails.open = false;
      state.ui.minimapOpen = false;
    }
    const savedMiniSize = localStorage.getItem(STORAGE_KEYS.minimapSize);
    if (savedMiniSize) {
      try {
        const parsed = JSON.parse(savedMiniSize);
        if (Number.isFinite(parsed?.w) && Number.isFinite(parsed?.h)) {
          setMinimapSize(parsed.w, parsed.h, false, { clampToStage: false });
        }
      } catch {}
    }
    const savedTheme = localStorage.getItem(STORAGE_KEYS.theme);
    if (savedTheme === 'light' || savedTheme === 'dark') {
      applyTheme(savedTheme, false);
    }
    const savedLayoutMode = localStorage.getItem(STORAGE_KEYS.layoutMode);
    if (savedLayoutMode === 'code' || savedLayoutMode === 'board') {
      setLayoutMode(savedLayoutMode, { persist: false });
    }
    const savedFontPct = Number(localStorage.getItem(STORAGE_KEYS.fontScale));
    if (Number.isFinite(savedFontPct) && savedFontPct >= 80 && savedFontPct <= 150) {
      applyFontScale(savedFontPct, false);
    } else {
      applyFontScale(100, false);
    }
  } catch {
    applyFontScale(100, false);
  }
}

const BASE_BOARD_TYPO_SCALE = 1.25;
let lastRootRemPx = 16;
let fontScaleMeasureRaf = 0;

function applyFontScale(pct, persist = true) {
  const clamped = clamp(Math.round(Number(pct) || 100), 80, 150);
  state.ui.fontScalePct = clamped;
  const uiMultiplier = clamped / 100;
  document.documentElement.style.setProperty('--ui-scale', uiMultiplier.toFixed(3));
  sourceStudio.setUiScale(uiMultiplier);

  const rootRemPx = parseFloat(getComputedStyle(document.documentElement).fontSize) || 16;
  lastRootRemPx = rootRemPx;
  setTypographyScale(uiMultiplier * BASE_BOARD_TYPO_SCALE * (rootRemPx / 16));

  const isDefaultScale = clamped === 100;
  if (fontBtnLabel) {
    fontBtnLabel.textContent = `${clamped}%`;
    fontBtnLabel.hidden = isDefaultScale;
  }
  btnFontSize?.classList.toggle('icon-btn', isDefaultScale);
  if (btnFontSize) {
    btnFontSize.setAttribute('aria-label', isDefaultScale ? 'Text size' : `Text size (${clamped}%)`);
    btnFontSize.title = `Adjust UI and derivation font size (${clamped}%)`;
  }
  if (fontScaleVal) fontScaleVal.textContent = `${clamped}%`;
  if (fontScaleRange) fontScaleRange.value = String(clamped);
  document.querySelectorAll('.font-preset-btn').forEach((btn) => {
    btn.setAttribute('aria-pressed', String(Number(btn.dataset.fontPct) === clamped));
  });

  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.fontScale, String(clamped)); } catch {}
  }

  // Invalidate cached DOM-measured note heights (`_worldH`) so note bounds & tethers rescale cleanly
  const clearCachedNoteHeights = (notes) => {
    if (!Array.isArray(notes)) return;
    for (let i = 0; i < notes.length; i++) {
      if (notes[i] && '_worldH' in notes[i]) {
        delete notes[i]._worldH;
      }
    }
  };
  clearCachedNoteHeights(state.layout?.notes);
  if (ws.current?.files) {
    for (const rec of ws.current.files.values()) {
      clearCachedNoteHeights(rec?.layout?.notes);
    }
  }

  if (state.forest) {
    rebuildScene();
    sourceStudio.refreshMetrics();
  }
  if (!syncCanvasViewport() && state.scene && renderer.stageVisible) {
    renderSceneNow();
  }
  if (fontScaleMeasureRaf) {
    cancelAnimationFrame(fontScaleMeasureRaf);
  }
  fontScaleMeasureRaf = requestAnimationFrame(() => {
    fontScaleMeasureRaf = 0;
    syncCanvasViewport();
    sourceStudio.handleViewportResize();
    syncStageBannerInsets();
    if (
      state.forest &&
      renderer.stageVisible &&
      renderer.mountedNotes.size > 0 &&
      Array.isArray(state.layout?.notes)
    ) {
      let anyMeasured = false;
      const z = state.camera.zoom || 1;
      for (const [noteId, card] of renderer.mountedNotes.entries()) {
        const nt = state.layout.notes.find((n) => n.id === noteId);
        if (!nt || !card) continue;
        const footH = card.classList.contains('is-editing')
          ? (card.querySelector('.v-note-foot')?.offsetHeight || 0)
          : 0;
        const restingPx = Math.max(0, card.offsetHeight - footH);
        if (restingPx > 0) {
          const nextWorldH = Math.round(restingPx / z);
          if (nextWorldH !== nt._worldH) {
            nt._worldH = nextWorldH;
            anyMeasured = true;
          }
        }
      }
      if (anyMeasured) {
        rebuildScene();
        renderSceneNow();
      }
    }
  });
}

let pendingThemeTarget = null;
let pendingLayoutTarget = null;

function applyTheme(next, persist = true) {
  const scheme = next === 'light' ? 'light' : 'dark';
  if (pendingThemeTarget === scheme) pendingThemeTarget = null;
  const root = document.documentElement;
  root.classList.add('theme-switching');
  state.ui.theme = scheme;
  root.setAttribute('data-theme', scheme);

  const metaScheme = document.querySelector('meta[name="color-scheme"]');
  if (metaScheme) metaScheme.content = scheme;

  if (btnTheme) {
    btnTheme.title = scheme === 'light'
      ? 'Theme: Paper Light · Click for Dark Graphite'
      : 'Theme: Dark Graphite · Click for Paper Light';
  }

  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.theme, scheme); } catch {}
  }

  // Paint Canvas2D synchronously in the exact same frame as the CSS scheme flip
  if (state.scene && renderer.stageVisible) {
    renderSceneNow();
  }
  sourceStudio.setTheme(scheme);
  requestAnimationFrame(() => {
    root.classList.remove('theme-switching');
  });
}

let uiVtSeq = 0;
let lastPointerIsMouse = true;
let hasVtPointerCoords = false;
let lastVtPointerX = -1;
let lastVtPointerY = -1;

function isUiVtActive() {
  const root = document.documentElement;
  return (
    root.classList.contains('theme-vt-active') ||
    root.classList.contains('layout-vt-active') ||
    root.classList.contains('pane-vt-active')
  );
}

function isPointInsideElement(x, y, el) {
  if (!el) return false;
  const r = el.getBoundingClientRect();
  return r.width > 0 && r.height > 0 && x >= r.left && x <= r.right && y >= r.top && y <= r.bottom;
}

function recordVtPointerEvent(e) {
  if (!e) return;
  if (e.pointerType) {
    lastPointerIsMouse = e.pointerType === 'mouse';
  }
  if (!lastPointerIsMouse) {
    hasVtPointerCoords = false;
    return;
  }
  if (typeof e.clientX === 'number' && typeof e.clientY === 'number') {
    lastVtPointerX = e.clientX;
    lastVtPointerY = e.clientY;
    hasVtPointerCoords = true;
  }
}

function findOpenTutorialButtonAtPoint(x, y) {
  if (!tutorialCtl?.isOpen || !tutorialCtl.popover) return null;
  if (!isPointInsideElement(x, y, tutorialCtl.popover)) return null;
  for (const btn of tutorialCtl.popover.querySelectorAll('button:not(:disabled)')) {
    if (isPointInsideElement(x, y, btn)) return btn;
  }
  return null;
}

function syncVtPointerState() {
  const root = document.documentElement;
  const active = hasVtPointerCoords && isUiVtActive();
  const x = lastVtPointerX;
  const y = lastVtPointerY;
  const overLayout = active && isPointInsideElement(x, y, layoutSwitch);
  const overTheme = active && isPointInsideElement(x, y, btnTheme);
  const overTourBtn = active && Boolean(findOpenTutorialButtonAtPoint(x, y));
  const overPaneCtrl =
    active &&
    (isPointInsideElement(x, y, btnToggleFiles) ||
      isPointInsideElement(x, y, btnToggleInspector) ||
      isPointInsideElement(x, y, btnFullscreen));
  const keepPointer =
    overLayout ||
    overTheme ||
    overTourBtn ||
    overPaneCtrl ||
    (active &&
      (isPointInsideElement(x, y, btnFontSize) || isPointInsideElement(x, y, btnOpenHelp)));

  root.classList.toggle('vt-keep-pointer', keepPointer);
  layoutSwitch?.classList.toggle('is-vt-hover', overLayout);
  btnLayoutBoard?.classList.toggle('is-vt-hover', overLayout && isPointInsideElement(x, y, btnLayoutBoard));
  btnLayoutCode?.classList.toggle('is-vt-hover', overLayout && isPointInsideElement(x, y, btnLayoutCode));
  btnTheme?.classList.toggle('is-vt-hover', overTheme);
}

const UI_VT_CLASSES = ['theme-vt-active', 'layout-vt-active', 'layout-vt-slots', 'pane-vt-active'];

function clearUiVtClasses() {
  document.documentElement.classList.remove(...UI_VT_CLASSES);
  syncVtPointerState();
}

function clearVtPointerCoords() {
  hasVtPointerCoords = false;
  if (isUiVtActive()) {
    syncVtPointerState();
  }
}

window.addEventListener('pointerdown', recordVtPointerEvent, { passive: true });

window.addEventListener(
  'pointermove',
  (e) => {
    recordVtPointerEvent(e);
    if (isUiVtActive()) {
      syncVtPointerState();
    }
  },
  { passive: true },
);

document.documentElement.addEventListener('pointerleave', clearVtPointerCoords);
window.addEventListener('blur', clearVtPointerCoords);

document.addEventListener('click', (e) => {
  if (
    !uiVtSeq ||
    e.button !== 0 ||
    (e.target !== document.documentElement && e.target !== document.body) ||
    !isUiVtActive()
  ) {
    return;
  }
  recordVtPointerEvent(e);
  const tourBtn = findOpenTutorialButtonAtPoint(e.clientX, e.clientY);
  if (tourBtn) {
    tourBtn.click();
  } else if (isPointInsideElement(e.clientX, e.clientY, btnTheme)) {
    const next = (pendingThemeTarget || state.ui.theme) === 'dark' ? 'light' : 'dark';
    toggleThemeWithTransition(next);
  } else if (isPointInsideElement(e.clientX, e.clientY, layoutSwitch)) {
    toggleLayoutMode();
  } else if (isPointInsideElement(e.clientX, e.clientY, btnFullscreen)) {
    toggleFullscreenMode();
  } else if (isPointInsideElement(e.clientX, e.clientY, btnToggleFiles)) {
    btnToggleFiles.click();
  } else if (isPointInsideElement(e.clientX, e.clientY, btnToggleInspector)) {
    btnToggleInspector.click();
  }
});

function runUiViewTransition(updateFn, classes = []) {
  if (
    state.reducedMotion ||
    document.hidden ||
    typeof document.startViewTransition !== 'function'
  ) {
    updateFn();
    return;
  }

  const root = document.documentElement;
  const seq = ++uiVtSeq;
  root.classList.remove(...UI_VT_CLASSES);
  if (classes.length > 0) {
    root.classList.add(...classes);
  }
  syncVtPointerState();

  let vt;
  try {
    vt = document.startViewTransition(() => {
      updateFn();
      syncVtPointerState();
    });
  } catch {
    if (seq === uiVtSeq) clearUiVtClasses();
    updateFn();
    return;
  }

  const clearVtClass = () => {
    if (seq === uiVtSeq) {
      clearUiVtClasses();
    }
  };
  vt.ready?.catch(() => {});
  vt.updateCallbackDone?.catch(() => {});
  vt.finished.then(clearVtClass, clearVtClass);
}

function toggleThemeWithTransition(next) {
  pendingThemeTarget = next === 'light' ? 'light' : 'dark';
  runUiViewTransition(() => applyTheme(next, true), ['theme-vt-active']);
}

function syncDocumentTitle(forest) {
  const filePart = (forest?.filename && forest.filename.trim()) || ws.current.activePath || '';
  const wsPart = (ws.current.title && ws.current.title.trim()) || '';
  const prefix = filePart && wsPart ? `${filePart} · ${wsPart}` : (filePart || wsPart);
  document.title = prefix ? `${prefix} - Proof Forest` : 'Proof Forest';
}

function setFileDrawerWidth(px, persist = true) {
  const compact = isCompactViewport();
  const shouldPersist = persist && !compact;
  if (px === null) {
    document.documentElement.style.removeProperty('--file-drawer-width');
    if (shouldPersist) {
      try { localStorage.removeItem(STORAGE_KEYS.fileDrawerWidth); } catch {}
    }
    const actual = Math.round(fileDrawer?.getBoundingClientRect().width || 276);
    fileResizer?.setAttribute('aria-valuenow', String(actual));
    return;
  }
  const minAllowed = compact ? 180 : 190;
  const maxAllowed = compact ? Math.max(180, Math.min(460, window.innerWidth - 68)) : 460;
  const clamped = clamp(Math.round(px), minAllowed, maxAllowed);
  document.documentElement.style.setProperty('--file-drawer-width', `${clamped}px`);
  fileResizer?.setAttribute('aria-valuenow', String(clamped));
  if (shouldPersist) {
    try { localStorage.setItem(STORAGE_KEYS.fileDrawerWidth, String(clamped)); } catch {}
  }
}

function setDrawerWidth(px, persist = true) {
  const compact = isCompactViewport();
  const shouldPersist = persist && !compact;
  const minAllowed = compact ? 220 : 280;
  const maxAllowed = compact
    ? Math.max(220, window.innerWidth - 68)
    : Math.max(340, Math.floor(window.innerWidth * 0.6));
  drawerResizer.setAttribute('aria-valuemax', String(maxAllowed));
  if (px === null) {
    document.documentElement.style.removeProperty('--drawer-width');
    if (shouldPersist) {
      try { localStorage.removeItem(STORAGE_KEYS.drawerWidth); } catch {}
    }
    const actual = Math.round(inspectorPane?.getBoundingClientRect().width || 460);
    drawerResizer.setAttribute('aria-valuenow', String(actual));
    return;
  }
  const clamped = clamp(Math.round(px), minAllowed, maxAllowed);
  document.documentElement.style.setProperty('--drawer-width', `${clamped}px`);
  drawerResizer.setAttribute('aria-valuenow', String(clamped));
  if (shouldPersist) {
    try { localStorage.setItem(STORAGE_KEYS.drawerWidth, String(clamped)); } catch {}
  }
}

function setInspectorRatio(pct, persist = true) {
  const clamped = clamp(Number(pct) || 45, 18, 78);
  document.documentElement.style.setProperty('--inspector-ratio', `${clamped.toFixed(1)}%`);
  paneResizer?.setAttribute('aria-valuenow', String(Math.round(clamped)));
  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.inspectorRatio, clamped.toFixed(1)); } catch {}
  }
}

const MINIMAP_DEFAULT_WIDTH = 168;
const MINIMAP_DEFAULT_HEIGHT = 96;
const MINIMAP_MIN_WIDTH = 140;
const MINIMAP_MIN_HEIGHT = 72;
const MINIMAP_MAX_WIDTH = 640;
const MINIMAP_MAX_HEIGHT = 480;
const MINIMAP_PRESETS = [
  { label: 'Default', w: MINIMAP_DEFAULT_WIDTH, h: MINIMAP_DEFAULT_HEIGHT, isDefault: true },
  { label: 'Medium', w: 264, h: 156, isDefault: false },
  { label: 'Large', w: 368, h: 224, isDefault: false },
];

let appliedMinimapCssW = '';
let appliedMinimapCssH = '';
let isMinimapResizingDrag = false;

function syncMinimapDockClearance() {
  if (!minimapDock || !canvasStage || isMinimapResizingDrag) return;
  const stageRect = canvasStage.getBoundingClientRect();
  if (stageRect.width <= 0 || stageRect.height <= 0) return;
  const toolbarEl = document.getElementById('board-toolbar');
  const tbRect = toolbarEl?.getBoundingClientRect();
  if (!tbRect || tbRect.width <= 0 || tbRect.height <= 0) {
    minimapDock.classList.remove('is-above-dock');
    return;
  }
  const wantW = minimapDetails?.open
    ? ((state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH) + 2)
    : Math.ceil(minimapDetails?.getBoundingClientRect().width || 110);
  const minimapLeft = stageRect.right - 12 - wantW;
  const toolbarRightWithGap = tbRect.right + 14;
  minimapDock.classList.toggle('is-above-dock', minimapLeft < toolbarRightWithGap);
}

function computeMinimapBounds() {
  const stageRect = canvasStage?.getBoundingClientRect();
  if (!stageRect || stageRect.width <= 0 || stageRect.height <= 0) {
    return {
      minW: MINIMAP_MIN_WIDTH,
      maxW: MINIMAP_MAX_WIDTH,
      minH: MINIMAP_MIN_HEIGHT,
      maxH: MINIMAP_MAX_HEIGHT,
      stageReady: false,
    };
  }

  const dockRect = minimapDock?.getBoundingClientRect();
  const dockVisible = Boolean(dockRect && dockRect.width > 0 && dockRect.height > 0);
  if (!dockVisible) {
    return {
      minW: MINIMAP_MIN_WIDTH,
      maxW: MINIMAP_MAX_WIDTH,
      minH: MINIMAP_MIN_HEIGHT,
      maxH: MINIMAP_MAX_HEIGHT,
      stageReady: false,
    };
  }

  const stageMaxW = Math.min(
    MINIMAP_MAX_WIDTH,
    Math.floor(stageRect.width - 36),
    Math.max(220, Math.floor(stageRect.width * 0.62))
  );
  const maxW = Math.max(MINIMAP_MIN_WIDTH, stageMaxW);

  const bottomOffset = Math.max(12, Math.round(stageRect.bottom - dockRect.bottom));
  const headerEl = minimapDetails?.querySelector('.minimap-header');
  const headerH = Math.ceil(headerEl?.getBoundingClientRect().height || 26);
  const topClearance = 56; // Keep top-right Fullscreen button unobstructed
  const idealAvailH = Math.floor(stageRect.height - bottomOffset - topClearance - headerH - 2);
  const hardAvailH = Math.max(48, Math.floor(stageRect.height - bottomOffset - 12 - headerH - 2));

  let minH = MINIMAP_MIN_HEIGHT;
  let maxH;
  if (idealAvailH >= MINIMAP_MIN_HEIGHT) {
    maxH = Math.min(
      MINIMAP_MAX_HEIGHT,
      idealAvailH,
      Math.max(150, Math.floor(stageRect.height * 0.65))
    );
  } else {
    maxH = Math.min(MINIMAP_MIN_HEIGHT, hardAvailH);
    minH = Math.min(MINIMAP_MIN_HEIGHT, maxH);
  }

  return { minW: MINIMAP_MIN_WIDTH, maxW, minH, maxH, stageReady: true };
}

function clampMinimapSizeToStage() {
  if (!minimapDock) return;
  syncMinimapDockClearance();
  const bounds = computeMinimapBounds();
  const hasCustom = state.ui.minimapWidth !== null || state.ui.minimapHeight !== null;
  const wantW = state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH;
  const wantH = state.ui.minimapHeight ?? MINIMAP_DEFAULT_HEIGHT;

  if (!bounds.stageReady && !hasCustom) {
    if (appliedMinimapCssW !== '') {
      minimapDock.style.removeProperty('--minimap-width');
      appliedMinimapCssW = '';
    }
    if (appliedMinimapCssH !== '') {
      minimapDock.style.removeProperty('--minimap-height');
      appliedMinimapCssH = '';
    }
    return;
  }

  const clampedW = bounds.stageReady
    ? clamp(Math.round(wantW), bounds.minW, bounds.maxW)
    : clamp(Math.round(wantW), MINIMAP_MIN_WIDTH, MINIMAP_MAX_WIDTH);
  const clampedH = bounds.stageReady
    ? clamp(Math.round(wantH), bounds.minH, bounds.maxH)
    : clamp(Math.round(wantH), MINIMAP_MIN_HEIGHT, MINIMAP_MAX_HEIGHT);

  const nextCssW = (!hasCustom && clampedW === MINIMAP_DEFAULT_WIDTH) ? '' : `${clampedW}px`;
  const nextCssH = (!hasCustom && clampedH === MINIMAP_DEFAULT_HEIGHT) ? '' : `${clampedH}px`;

  if (nextCssW !== appliedMinimapCssW) {
    if (nextCssW === '') minimapDock.style.removeProperty('--minimap-width');
    else minimapDock.style.setProperty('--minimap-width', nextCssW);
    appliedMinimapCssW = nextCssW;
  }
  if (nextCssH !== appliedMinimapCssH) {
    if (nextCssH === '') minimapDock.style.removeProperty('--minimap-height');
    else minimapDock.style.setProperty('--minimap-height', nextCssH);
    appliedMinimapCssH = nextCssH;
  }
}

function setMinimapSize(w, h, persist = true, { clampToStage = true } = {}) {
  if (w === null && h === null) {
    state.ui.minimapWidth = null;
    state.ui.minimapHeight = null;
    clampMinimapSizeToStage();
    if (persist) {
      try { localStorage.removeItem(STORAGE_KEYS.minimapSize); } catch {}
    }
    return;
  }

  const bounds = clampToStage ? computeMinimapBounds() : null;
  const minW = bounds?.stageReady ? bounds.minW : MINIMAP_MIN_WIDTH;
  const maxW = bounds?.stageReady ? bounds.maxW : MINIMAP_MAX_WIDTH;
  const minH = bounds?.stageReady ? bounds.minH : MINIMAP_MIN_HEIGHT;
  const maxH = bounds?.stageReady ? bounds.maxH : MINIMAP_MAX_HEIGHT;

  const baseW = w ?? state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH;
  const baseH = h ?? state.ui.minimapHeight ?? MINIMAP_DEFAULT_HEIGHT;
  const nextW = clamp(Math.round(baseW), minW, maxW);
  const nextH = clamp(Math.round(baseH), minH, maxH);

  state.ui.minimapWidth = nextW;
  state.ui.minimapHeight = nextH;
  clampMinimapSizeToStage();

  if (persist) {
    try {
      localStorage.setItem(STORAGE_KEYS.minimapSize, JSON.stringify({ w: nextW, h: nextH }));
    } catch {}
  }
}

let pendingFitOnReveal = false;
let pendingFocusTreeIdOnReveal = null;
let cachedStageRect = null;

function invalidateStageRectCache() {
  cachedStageRect = null;
}

function getStageRect(forceFresh = false) {
  if (!canvasStage) {
    return { left: 0, top: 0, right: 0, bottom: 0, width: 0, height: 0 };
  }
  if (forceFresh || !cachedStageRect || cachedStageRect.width <= 0 || cachedStageRect.height <= 0) {
    cachedStageRect = canvasStage.getBoundingClientRect();
  }
  return cachedStageRect;
}

function syncCanvasViewport() {
  if (!renderer) return false;
  invalidateStageRectCache();
  clampMinimapSizeToStage();
  if (renderer.resize()) {
    if (pendingFocusTreeIdOnReveal && state.scene) {
      const targetId = pendingFocusTreeIdOnReveal;
      pendingFocusTreeIdOnReveal = null;
      pendingFitOnReveal = false;
      focusTheoremTreeOnBoard(targetId, null, { instant: true });
    } else if (pendingFitOnReveal && state.scene) {
      pendingFitOnReveal = false;
      fitForestToScreen(true);
    }
    renderSceneNow();
    tutorialCtl?.notifyLayoutGeometryChanged();
    return true;
  }
  return false;
}

function clampDrawerWidthToViewport() {
  const maxAllowed = Math.max(340, Math.floor(window.innerWidth * 0.6));
  drawerResizer?.setAttribute('aria-valuemax', String(maxAllowed));
  const inlineVal = document.documentElement.style.getPropertyValue('--drawer-width').trim();
  const cur = inspectorPane.getBoundingClientRect().width;
  if (inlineVal) {
    const parsed = parseFloat(inlineVal);
    if (Number.isFinite(parsed) && parsed > 0) {
      setDrawerWidth(parsed, false);
    }
  } else if (cur > 0) {
    drawerResizer?.setAttribute('aria-valuenow', String(Math.round(cur)));
  }
  const filesInline = document.documentElement.style.getPropertyValue('--file-drawer-width').trim();
  if (!filesInline && fileDrawer) {
    const filesW = fileDrawer.getBoundingClientRect().width;
    if (filesW > 0) {
      fileResizer?.setAttribute('aria-valuenow', String(Math.round(filesW)));
    }
  }
}

function wireSplitResizers() {
  const clearRevealCallbacks = [];

  function wireVerticalPaneEdge({
    side,
    tabBtn,
    resizerEl,
    isCollapsed,
    computeWidthFromClientX,
    applyWidth,
    measureActualWidth,
    defaultWidth,
    resetMsg,
    expandMsg,
    collapseMsg,
    arrowStep,
    shiftArrowStep,
    invertArrow = false,
  }) {
    if (!resizerEl) return;
    let hideTimer = 0;
    let draggingResizer = false;
    let suppressClickUntil = 0;

    const clearReveal = () => {
      clearTimeout(hideTimer);
      hideTimer = 0;
      tabBtn?.classList.remove('is-revealed');
    };
    clearRevealCallbacks.push(clearReveal);

    const showTabNow = () => {
      if (!tabBtn || isCollapsed()) return;
      clearTimeout(hideTimer);
      hideTimer = 0;
      tabBtn.classList.add('is-revealed');
    };

    const scheduleHideTab = (delayMs = 360) => {
      if (!tabBtn) return;
      clearTimeout(hideTimer);
      hideTimer = window.setTimeout(() => {
        hideTimer = 0;
        const stillInteracting =
          resizerEl.matches(':hover, :focus-visible') ||
          resizerEl.classList.contains('is-active') ||
          tabBtn.matches(':hover, :focus-visible') ||
          tabBtn.classList.contains('is-dragging');
        if (isCollapsed() || !stillInteracting) {
          tabBtn.classList.remove('is-revealed');
        }
      }, delayMs);
    };

    const showTabOnKeyboardFocus = (el) => {
      try {
        if (el.matches(':focus-visible')) showTabNow();
      } catch {
        showTabNow();
      }
    };

    resizerEl.addEventListener('pointerenter', showTabNow);
    resizerEl.addEventListener('focus', () => showTabOnKeyboardFocus(resizerEl));
    resizerEl.addEventListener('pointerleave', () => scheduleHideTab(360));
    resizerEl.addEventListener('blur', () => scheduleHideTab(220));

    resizerEl.addEventListener('pointerdown', (e) => {
      if (e.button !== 0) return;
      e.preventDefault();
      draggingResizer = true;
      resizerEl.classList.add('is-active');
      workspaceLayout.classList.add('is-resizing');
      showTabNow();
      try { resizerEl.setPointerCapture(e.pointerId); } catch {}
    });

    resizerEl.addEventListener('pointermove', (e) => {
      if (!draggingResizer) return;
      const layoutRect = workspaceLayout.getBoundingClientRect();
      applyWidth(computeWidthFromClientX(e.clientX, layoutRect), false);
      syncCanvasViewport();
    });

    const finishResizerDrag = (e) => {
      if (!draggingResizer) return;
      draggingResizer = false;
      resizerEl.classList.remove('is-active');
      workspaceLayout.classList.remove('is-resizing');
      try { resizerEl.releasePointerCapture(e.pointerId); } catch {}
      applyWidth(measureActualWidth(), true);
      syncCanvasViewport();
      scheduleHideTab(360);
    };
    resizerEl.addEventListener('pointerup', finishResizerDrag);
    resizerEl.addEventListener('pointercancel', finishResizerDrag);
    resizerEl.addEventListener('lostpointercapture', finishResizerDrag);

    resizerEl.addEventListener('dblclick', () => {
      applyWidth(null, true);
      syncCanvasViewport();
      announceStatus(resetMsg);
    });

    resizerEl.addEventListener('keydown', (e) => {
      if (e.key !== 'ArrowRight' && e.key !== 'ArrowLeft') return;
      e.preventDefault();
      const step = e.shiftKey ? shiftArrowStep : arrowStep;
      const cur = measureActualWidth() || defaultWidth;
      const dir = (e.key === 'ArrowRight' ? 1 : -1) * (invertArrow ? -1 : 1);
      applyWidth(cur + dir * step, true);
      syncCanvasViewport();
      showTabNow();
    });

    if (!tabBtn) return;

    tabBtn.addEventListener('pointerenter', showTabNow);
    tabBtn.addEventListener('focus', () => showTabOnKeyboardFocus(tabBtn));
    tabBtn.addEventListener('pointerleave', () => scheduleHideTab(220));
    tabBtn.addEventListener('blur', () => scheduleHideTab(180));

    // Seamless dual-affordance on the edge tab:
    // - Short click (<= 4px movement) toggles collapse / restore.
    // - Horizontal drag (> 4px when open, or > 16px inward pull when collapsed) resizes smoothly.
    tabBtn.addEventListener('pointerdown', (e) => {
      if (e.button !== 0) return;
      const activePointerId = e.pointerId;
      const startX = e.clientX;
      const wasCollapsed = isCollapsed();
      let didDrag = false;
      let finished = false;

      const onMove = (ev) => {
        if (ev.pointerId !== activePointerId) return;
        if (ev.pointerType === 'mouse' && typeof ev.buttons === 'number' && (ev.buttons & 1) === 0) {
          onFinish(ev);
          return;
        }
        const dx = ev.clientX - startX;
        if (!didDrag) {
          const crossed = wasCollapsed
            ? (side === 'files' ? dx > 16 : dx < -16)
            : Math.abs(dx) > 4;
          if (!crossed) return;
          didDrag = true;
          try { tabBtn.setPointerCapture(activePointerId); } catch {}
          if (wasCollapsed) {
            preFullscreenPanes.active = false;
            setPaneVisibility(side === 'files' ? { filesOpen: true } : { inspectorOpen: true });
          }
          resizerEl.classList.add('is-active');
          workspaceLayout.classList.add('is-resizing');
          tabBtn.classList.add('is-dragging');
          showTabNow();
        }
        const layoutRect = workspaceLayout.getBoundingClientRect();
        applyWidth(computeWidthFromClientX(ev.clientX, layoutRect), false);
        syncCanvasViewport();
      };

      const onFinish = (ev) => {
        if (finished) return;
        if (ev?.pointerId != null && ev.pointerId !== activePointerId) return;
        finished = true;
        window.removeEventListener('pointermove', onMove);
        window.removeEventListener('pointerup', onFinish);
        window.removeEventListener('pointercancel', onFinish);
        window.removeEventListener('blur', onWindowBlur);
        tabBtn.removeEventListener('lostpointercapture', onFinish);
        if (!didDrag) return;
        suppressClickUntil = performance.now() + 250;
        resizerEl.classList.remove('is-active');
        workspaceLayout.classList.remove('is-resizing');
        tabBtn.classList.remove('is-dragging');
        try { tabBtn.releasePointerCapture(activePointerId); } catch {}
        applyWidth(measureActualWidth(), true);
        syncCanvasViewport();
        if (wasCollapsed) announceStatus(expandMsg());
        scheduleHideTab(360);
      };

      const onWindowBlur = () => onFinish(null);

      window.addEventListener('pointermove', onMove);
      window.addEventListener('pointerup', onFinish);
      window.addEventListener('pointercancel', onFinish);
      window.addEventListener('blur', onWindowBlur);
      tabBtn.addEventListener('lostpointercapture', onFinish);
    });

    tabBtn.addEventListener('click', (e) => {
      if (performance.now() < suppressClickUntil) {
        suppressClickUntil = 0;
        e.preventDefault();
        e.stopPropagation();
        return;
      }
      const nextOpen = isCollapsed();
      preFullscreenPanes.active = false;
      setPaneVisibility(
        side === 'files'
          ? { filesOpen: nextOpen, animate: true }
          : { inspectorOpen: nextOpen, animate: true },
      );
      if (nextOpen) {
        showTabNow();
        scheduleHideTab(480);
        announceStatus(expandMsg());
      } else {
        clearReveal();
        announceStatus(collapseMsg());
      }
    });
  }

  // 0. Vertical Left File Explorer Resizer + Unified Edge Tab
  wireVerticalPaneEdge({
    side: 'files',
    tabBtn: btnToggleFiles,
    resizerEl: fileResizer,
    isCollapsed: () => workspaceLayout.classList.contains('files-collapsed'),
    computeWidthFromClientX: (clientX, rect) => clientX - rect.left,
    applyWidth: setFileDrawerWidth,
    measureActualWidth: () => fileDrawer.getBoundingClientRect().width,
    defaultWidth: 276,
    resetMsg: 'Files explorer width reset to default',
    expandMsg: () => 'Expanded Files pane',
    collapseMsg: () => 'Collapsed Files pane',
    arrowStep: 20,
    shiftArrowStep: 48,
    invertArrow: false,
  });

  // 1. Vertical Right Inspector Width Resizer + Unified Edge Tab
  wireVerticalPaneEdge({
    side: 'inspector',
    tabBtn: btnToggleInspector,
    resizerEl: drawerResizer,
    isCollapsed: () => workspaceLayout.classList.contains('drawer-collapsed'),
    computeWidthFromClientX: (clientX, rect) => rect.right - clientX,
    applyWidth: setDrawerWidth,
    measureActualWidth: () => inspectorPane.getBoundingClientRect().width,
    defaultWidth: 460,
    resetMsg: 'Inspector width reset to default',
    expandMsg: () => 'Expanded Inspector pane',
    collapseMsg: () => 'Collapsed Inspector pane',
    arrowStep: 24,
    shiftArrowStep: 64,
    invertArrow: true,
  });

  workspaceLayout?.addEventListener('pointerdown', (e) => {
    if (!e.target?.closest?.('.pane-edge-tab, .drawer-resizer')) {
      for (const fn of clearRevealCallbacks) fn();
    }
  });

  // 2. Horizontal Split Resizer between Sequent Inspector & Secondary Drawer Pane
  let draggingHeight = false;

  paneResizer.addEventListener('pointerdown', (e) => {
    if (e.button !== 0) return;
    e.preventDefault();
    draggingHeight = true;
    paneResizer.classList.add('is-active');
    workspaceLayout.classList.add('is-resizing');
    try { paneResizer.setPointerCapture(e.pointerId); } catch {}
  });

  paneResizer.addEventListener('pointermove', (e) => {
    if (!draggingHeight) return;
    const layoutRect = workspaceLayout.getBoundingClientRect();
    if (layoutRect.height <= 0) return;
    const pct = clamp(((e.clientY - layoutRect.top) / layoutRect.height) * 100, 18, 78);
    setInspectorRatio(pct, false);
    if (state.ui.layoutMode === 'code') syncCanvasViewport();
  });

  const finishHeightDrag = (e) => {
    if (!draggingHeight) return;
    draggingHeight = false;
    paneResizer.classList.remove('is-active');
    workspaceLayout.classList.remove('is-resizing');
    try { paneResizer.releasePointerCapture(e.pointerId); } catch {}
    const layoutRect = workspaceLayout.getBoundingClientRect();
    const inspRect = inspectorPane.getBoundingClientRect();
    if (layoutRect.height > 0) {
      const pct = clamp((inspRect.height / layoutRect.height) * 100, 18, 78);
      setInspectorRatio(pct, true);
    }
    if (state.ui.layoutMode === 'code') syncCanvasViewport();
  };
  paneResizer.addEventListener('pointerup', finishHeightDrag);
  paneResizer.addEventListener('pointercancel', finishHeightDrag);
  paneResizer.addEventListener('lostpointercapture', finishHeightDrag);

  paneResizer.addEventListener('dblclick', () => {
    setInspectorRatio(45, true);
    if (state.ui.layoutMode === 'code') syncCanvasViewport();
    announceStatus('Inspector height reset to default');
  });

  paneResizer.addEventListener('keydown', (e) => {
    const layoutRect = workspaceLayout.getBoundingClientRect();
    const inspRect = inspectorPane.getBoundingClientRect();
    if (layoutRect.height <= 0) return;
    const curPct = (inspRect.height / layoutRect.height) * 100;
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault();
      const next = clamp(curPct + (e.key === 'ArrowDown' ? 5 : -5), 18, 78);
      setInspectorRatio(next, true);
      if (state.ui.layoutMode === 'code') syncCanvasViewport();
    }
  });
}

function syncMinimapResizerVisibility() {
  if (minimapResizer) {
    minimapResizer.hidden = !minimapDetails?.open;
  }
}

function wireMinimapDisclosure() {
  syncMinimapResizerVisibility();

  minimapDetails.addEventListener('toggle', () => {
    state.ui.minimapOpen = minimapDetails.open;
    syncMinimapResizerVisibility();
    try { localStorage.setItem(STORAGE_KEYS.minimapOpen, String(minimapDetails.open)); } catch {}
    syncCanvasViewport();
    if (minimapDetails.open) {
      requestAnimationFrame(() => {
        if (minimapDetails.open) syncCanvasViewport();
      });
    }
    announceStatus(minimapDetails.open ? 'Overview expanded' : 'Overview collapsed');
  });

  if (!minimapResizer) return;

  const resetMinimapToDefault = () => {
    setMinimapSize(null, null, true);
    syncCanvasViewport();
    announceStatus('Overview size reset to default');
  };

  let activePointerId = null;
  let startX = 0;
  let startY = 0;
  let startW = MINIMAP_DEFAULT_WIDTH;
  let startH = MINIMAP_DEFAULT_HEIGHT;
  let didDrag = false;
  let suppressCornerClickUntil = 0;
  let keyAnnounceTimer = 0;

  minimapResizer.addEventListener('pointerdown', (e) => {
    if (e.button !== 0 || !minimapDetails?.open) return;
    e.stopPropagation();
    const rect = minimapCanvas.getBoundingClientRect();
    activePointerId = e.pointerId;
    isMinimapResizingDrag = true;
    startX = e.clientX;
    startY = e.clientY;
    startW = rect.width > 0 ? rect.width : (state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH);
    startH = rect.height > 0 ? rect.height : (state.ui.minimapHeight ?? MINIMAP_DEFAULT_HEIGHT);
    didDrag = false;
    minimapResizer.classList.add('is-active');
    try { minimapResizer.setPointerCapture(e.pointerId); } catch {}
  });

  minimapResizer.addEventListener('pointermove', (e) => {
    if (activePointerId === null || e.pointerId !== activePointerId) return;
    const dx = startX - e.clientX;
    const dy = startY - e.clientY;
    if (!didDrag) {
      if (Math.hypot(dx, dy) < 2.5) return;
      didDrag = true;
      if (canvasStage) canvasStage.dataset.minimapResizing = 'xy';
    }

    let nextW = startW + dx;
    let nextH = startH + dy;
    if (e.shiftKey && startW > 0 && startH > 0) {
      const scale = Math.abs(dx) >= Math.abs(dy)
        ? (startW + dx) / startW
        : (startH + dy) / startH;
      nextW = startW * scale;
      nextH = startH * scale;
    }

    setMinimapSize(nextW, nextH, false);
    syncCanvasViewport();
  });

  const finishDrag = (e) => {
    if (activePointerId === null) return;
    if (e?.pointerId != null && e.pointerId !== activePointerId) return;
    const relId = activePointerId;
    const dragged = didDrag;
    activePointerId = null;
    isMinimapResizingDrag = false;
    didDrag = false;
    minimapResizer.classList.remove('is-active');
    if (canvasStage) delete canvasStage.dataset.minimapResizing;
    try { minimapResizer.releasePointerCapture(relId); } catch {}
    if (!dragged) return;
    suppressCornerClickUntil = performance.now() + 250;
    const rect = minimapCanvas.getBoundingClientRect();
    if (rect.width > 0 && rect.height > 0) {
      setMinimapSize(rect.width, rect.height, true);
    }
    syncCanvasViewport();
  };

  minimapResizer.addEventListener('pointerup', finishDrag);
  minimapResizer.addEventListener('pointercancel', finishDrag);
  minimapResizer.addEventListener('lostpointercapture', finishDrag);
  minimapResizer.addEventListener('dblclick', (e) => {
    e.preventDefault();
    e.stopPropagation();
    resetMinimapToDefault();
  });

  minimapResizer.addEventListener('click', (e) => {
    if (e.detail !== 0 && performance.now() < suppressCornerClickUntil) {
      suppressCornerClickUntil = 0;
      e.preventDefault();
      e.stopPropagation();
      return;
    }
    // Keyboard Enter/Space or assistive single-action activation (e.detail === 0) cycles preset sizes
    if (e.detail !== 0 || !minimapDetails?.open) return;
    const rect = minimapCanvas.getBoundingClientRect();
    const curW = rect.width > 0 ? rect.width : (state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH);
    const curH = rect.height > 0 ? rect.height : (state.ui.minimapHeight ?? MINIMAP_DEFAULT_HEIGHT);
    const bounds = computeMinimapBounds();

    let nextPreset = MINIMAP_PRESETS[0];
    for (let i = 1; i < MINIMAP_PRESETS.length; i++) {
      const p = MINIMAP_PRESETS[i];
      const effW = bounds.stageReady ? clamp(p.w, bounds.minW, bounds.maxW) : p.w;
      const effH = bounds.stageReady ? clamp(p.h, bounds.minH, bounds.maxH) : p.h;
      if (effW > curW + 12 || effH > curH + 10) {
        nextPreset = p;
        break;
      }
    }

    if (nextPreset.isDefault) {
      resetMinimapToDefault();
    } else {
      setMinimapSize(nextPreset.w, nextPreset.h, true);
      syncCanvasViewport();
      announceStatus(`Overview size: ${nextPreset.label}`);
    }
  });

  minimapResizer.addEventListener('keydown', (e) => {
    if (!minimapDetails?.open) return;
    if (e.key === 'Home') {
      e.preventDefault();
      clearTimeout(keyAnnounceTimer);
      resetMinimapToDefault();
      return;
    }
    const isHoriz = e.key === 'ArrowLeft' || e.key === 'ArrowRight';
    const isVert = e.key === 'ArrowUp' || e.key === 'ArrowDown';
    if (!isHoriz && !isVert) return;

    e.preventDefault();
    const rect = minimapCanvas.getBoundingClientRect();
    const curW = rect.width > 0 ? rect.width : (state.ui.minimapWidth ?? MINIMAP_DEFAULT_WIDTH);
    const curH = rect.height > 0 ? rect.height : (state.ui.minimapHeight ?? MINIMAP_DEFAULT_HEIGHT);
    const step = e.shiftKey ? 40 : 16;
    const nextW = isHoriz ? curW + (e.key === 'ArrowLeft' ? step : -step) : curW;
    const nextH = isVert ? curH + (e.key === 'ArrowUp' ? step : -step) : curH;
    const grew = nextW > curW || nextH > curH;

    setMinimapSize(nextW, nextH, true);
    syncCanvasViewport();

    clearTimeout(keyAnnounceTimer);
    keyAnnounceTimer = window.setTimeout(() => {
      announceStatus(grew ? 'Overview enlarged' : 'Overview shrunk');
    }, 280);
  });
}

function installModernWebFallbacks() {
  if (!('closedBy' in HTMLDialogElement.prototype)) {
    let pressedBackdropDialog = null;
    const isOutsideDialogBox = (e, dialog) => {
      if (e.target !== dialog) return false;
      const r = dialog.getBoundingClientRect();
      return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
    };
    document.addEventListener('pointerdown', (e) => {
      const dialog = e.target?.closest?.('dialog[closedby="any"]');
      pressedBackdropDialog = dialog && dialog.open && isOutsideDialogBox(e, dialog) ? dialog : null;
    });
    document.addEventListener('pointerup', (e) => {
      const dialog = pressedBackdropDialog;
      pressedBackdropDialog = null;
      if (dialog && dialog.open && isOutsideDialogBox(e, dialog)) {
        dialog.close();
      }
    });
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

  // Dismiss manual fallback popovers (or touch long-press manual context menu) on outside pointerdown or Escape
  const isManualPopOpen = (popEl) =>
    Boolean(popEl) &&
    (popEl.classList.contains('is-manual-open') || popEl.getAttribute('popover') === 'manual') &&
    isPopoverElementOpen(popEl);
  for (const ctxMenuEl of [nodeContextMenu, codeContextMenu]) {
    ctxMenuEl?.addEventListener('toggle', (e) => {
      if (e.newState === 'closed') {
        if (isPopoverElementOpen(ctxMenuEl)) return;
        if (ctxMenuEl.getAttribute('popover') === 'manual') {
          ctxMenuEl.setAttribute('popover', '');
        }
        if (ctxMenuEl === codeContextMenu) {
          const shouldRestore = restoreEditorFocusOnCodeMenuClose;
          restoreEditorFocusOnCodeMenuClose = false;
          if (
            shouldRestore &&
            leanEditor &&
            (document.activeElement === document.body || codeContextMenu.contains(document.activeElement))
          ) {
            leanEditor.focus({ preventScroll: true });
          }
        }
      }
    });
  }
  document.addEventListener('pointerdown', (e) => {
    if (isManualPopOpen(nodeContextMenu) && !nodeContextMenu.contains(e.target)) {
      hidePopoverSafe(nodeContextMenu);
    }
    if (isManualPopOpen(codeContextMenu) && !codeContextMenu.contains(e.target)) {
      restoreEditorFocusOnCodeMenuClose = false;
      hidePopoverSafe(codeContextMenu);
    }
    for (const [popEl, triggerEl] of manualFallbackPopovers) {
      if (
        popEl.classList.contains('is-manual-open') &&
        !popEl.contains(e.target) &&
        (!triggerEl || !triggerEl.contains(e.target))
      ) {
        hidePopoverSafe(popEl);
      }
    }
  });
  document.addEventListener('keydown', (e) => {
    if (e.key !== 'Escape' || isImeComposingEvent(e)) return;
    if (isManualPopOpen(nodeContextMenu)) {
      hidePopoverSafe(nodeContextMenu);
    }
    if (isManualPopOpen(codeContextMenu)) {
      hidePopoverSafe(codeContextMenu);
    }
    for (const popEl of manualFallbackPopovers.keys()) {
      if (popEl.classList.contains('is-manual-open')) {
        hidePopoverSafe(popEl);
      }
    }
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

let confirmDialogQueue = Promise.resolve();

function askConfirmation({ title, desc, note = '', confirmLabel = 'Delete', destructive = true }) {
  const runDialog = () =>
    new Promise((resolve) => {
      const present = () => {
        confirmDialogTitle.textContent = title;
        confirmDialogDesc.textContent = desc;
        if (confirmDialogNote) {
          confirmDialogNote.textContent = note;
          confirmDialogNote.hidden = !note;
        }
        btnConfirmAccept.textContent = confirmLabel;
        btnConfirmAccept.classList.toggle('danger', Boolean(destructive));
        btnConfirmAccept.classList.toggle('primary', !destructive);
        confirmDialog.returnValue = '';
        const onClose = () => {
          const accepted = confirmDialog.returnValue === 'confirm';
          confirmDialog.returnValue = '';
          resolve(accepted);
        };
        confirmDialog.addEventListener('close', onClose, { once: true });
        confirmDialog.showModal();
      };
      if (confirmDialog.open) {
        confirmDialog.addEventListener('close', present, { once: true });
      } else {
        present();
      }
    });

  const next = confirmDialogQueue.then(runDialog, runDialog);
  confirmDialogQueue = next.then(() => undefined, () => undefined);
  return next;
}

const manualFallbackPopovers = new Map();

function wirePopoverFallback(triggerEl, popEl, fallbackOpts = null) {
  if (!triggerEl || !popEl) return;
  const positionIfNeeded = () => {
    if (typeof fallbackOpts === 'function') {
      fallbackOpts();
    } else if (fallbackOpts) {
      positionDropdownPopoverFallback(triggerEl, popEl, fallbackOpts);
    }
  };
  popEl.addEventListener('toggle', (e) => {
    if (e.newState === 'open') {
      positionIfNeeded();
    }
  });
  if (typeof popEl.showPopover === 'function') return;
  manualFallbackPopovers.set(popEl, triggerEl);
  triggerEl.addEventListener('click', () => {
    const willOpen = !popEl.classList.contains('is-manual-open');
    for (const other of manualFallbackPopovers.keys()) {
      if (other !== popEl) hidePopoverSafe(other);
    }
    popEl.classList.toggle('is-manual-open', willOpen);
    if (triggerEl.hasAttribute('aria-expanded')) {
      triggerEl.setAttribute('aria-expanded', String(willOpen));
    }
    if (willOpen) positionIfNeeded();
  });
}

function hidePopoverSafe(popEl) {
  if (!popEl) return;
  hidePopoverElement(popEl);
  if ((popEl === nodeContextMenu || popEl === codeContextMenu) && popEl.getAttribute('popover') === 'manual') {
    popEl.setAttribute('popover', '');
  }
  const trig = manualFallbackPopovers.get(popEl);
  if (trig?.hasAttribute('aria-expanded')) {
    trig.setAttribute('aria-expanded', 'false');
  }
}

function hideAllContextMenus() {
  restoreEditorFocusOnCodeMenuClose = false;
  hidePopoverSafe(nodeContextMenu);
  hidePopoverSafe(codeContextMenu);
}

function closeAllOpenPopovers() {
  document.querySelectorAll('[popover]:not(#tutorial-popover):not(#env-switch-popover)').forEach((pop) => {
    if (isPopoverElementOpen(pop)) hidePopoverSafe(pop);
  });
}

const ENV_CALLOUT_AUTO_DISMISS_MS = 6500;
let envCalloutAutoTimer = 0;
let envCalloutPointerInside = false;
let envCalloutPersistent = false;
let envCalloutWired = false;
let cancelPendingEnvCalloutModalWait = null;

function activeProverAnchorEl() {
  return btnProverMenu && !btnProverMenu.hidden ? btnProverMenu : proverStatusStatic;
}

function isEnvSwitchCalloutOpen() {
  return Boolean(envSwitchPopover && isPopoverElementOpen(envSwitchPopover));
}

function clearEnvCalloutAutoTimer() {
  if (envCalloutAutoTimer) {
    clearTimeout(envCalloutAutoTimer);
    envCalloutAutoTimer = 0;
  }
}

function setProverIndicatorHighlight(tone = 'mint') {
  const cleanTone = tone || 'mint';
  for (const el of [btnProverMenu, proverStatusStatic]) {
    if (!el) continue;
    el.setAttribute('data-env-switched', cleanTone);
  }
}

function clearProverIndicatorHighlight() {
  for (const el of [btnProverMenu, proverStatusStatic]) {
    el?.removeAttribute('data-env-switched');
  }
}

function refreshEnvCalloutPosition() {
  if (!isEnvSwitchCalloutOpen()) return;
  const anchorEl = activeProverAnchorEl();
  if (anchorEl) {
    positionDropdownPopoverFallback(anchorEl, envSwitchPopover, {
      align: 'start',
      placement: 'below',
      gap: 8,
      fallbackWidth: 340,
    });
  }
}

function dismissEnvSwitchCallout({ restoreFocus = false } = {}) {
  if (cancelPendingEnvCalloutModalWait) {
    cancelPendingEnvCalloutModalWait();
    cancelPendingEnvCalloutModalWait = null;
  }
  clearEnvCalloutAutoTimer();
  envCalloutPointerInside = false;
  envCalloutPersistent = false;
  clearProverIndicatorHighlight();
  if (!envSwitchPopover) return;
  const hadFocus =
    restoreFocus ||
    (typeof document !== 'undefined' && envSwitchPopover.contains(document.activeElement));
  hidePopoverElement(envSwitchPopover);
  if (hadFocus && btnProverMenu && !btnProverMenu.hidden) {
    btnProverMenu.focus({ preventScroll: true });
  }
}

function scheduleEnvCalloutAutoDismiss(durationMs = ENV_CALLOUT_AUTO_DISMISS_MS) {
  clearEnvCalloutAutoTimer();
  if (!envSwitchPopover || envCalloutPersistent || durationMs <= 0) return;
  envCalloutAutoTimer = window.setTimeout(() => {
    envCalloutAutoTimer = 0;
    if (!isEnvSwitchCalloutOpen() || envCalloutPersistent) return;
    if (envCalloutPointerInside || envSwitchPopover.contains(document.activeElement)) {
      scheduleEnvCalloutAutoDismiss(durationMs);
      return;
    }
    dismissEnvSwitchCallout({ restoreFocus: false });
  }, durationMs);
}

function ensureEnvSwitchCalloutWired() {
  if (envCalloutWired || !envSwitchPopover) return;
  envCalloutWired = true;

  envSwitchPopover.addEventListener('toggle', (e) => {
    if (e.newState === 'closed') {
      clearEnvCalloutAutoTimer();
      envCalloutPointerInside = false;
      envCalloutPersistent = false;
      clearProverIndicatorHighlight();
    }
  });
  envSwitchPopover.addEventListener('pointerenter', () => {
    envCalloutPointerInside = true;
  });
  envSwitchPopover.addEventListener('pointerleave', () => {
    envCalloutPointerInside = false;
  });
  envSwitchPopover.addEventListener('focusout', () => {
    if (
      !envCalloutPersistent &&
      isEnvSwitchCalloutOpen() &&
      !envSwitchPopover.contains(document.activeElement)
    ) {
      scheduleEnvCalloutAutoDismiss();
    }
  });
  envSwitchPopover.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      e.preventDefault();
      e.stopPropagation();
      dismissEnvSwitchCallout({ restoreFocus: true });
    }
  });
  btnEnvCalloutClose?.addEventListener('click', (e) => {
    e.preventDefault();
    dismissEnvSwitchCallout({ restoreFocus: true });
  });
  proverStatusStatic?.addEventListener('click', () => {
    if (isEnvSwitchCalloutOpen()) {
      dismissEnvSwitchCallout({ restoreFocus: false });
    }
  });
}

function notifyEnvironmentAutoSwitch({ env, prevEnv = null, reason = '', isAutoSelected = false } = {}) {
  if (!env) return;
  ensureEnvSwitchCalloutWired();
  const disp = describeProverEnvironmentDisplay(env, { includeProofOnlySuffix: true });
  const pol = describeEnvironmentPolicyBadge(env, { canExecute: ws.session.canExecute !== false });
  const tone = pol.tone && pol.tone !== 'neutral' ? pol.tone : 'mint';
  const dotTone =
    pol.dotTone || (tone === 'violet' ? 'violet' : tone === 'amber' ? 'warn' : '');

  const cleanReason = String(reason || '').trim();
  const isNearestFallback = cleanReason.includes('→');
  const pillLabel = isNearestFallback
    ? 'NEAREST MATCH'
    : (isAutoSelected ? 'AUTO-SELECTED' : 'ENVIRONMENT');
  const kickerLabel = pol.label || 'PROVER';
  let descText = '';
  if (isNearestFallback) {
    descText = `Nearest available prover selected (${cleanReason}; exact toolchain is not provisioned).`;
  } else if (isAutoSelected && cleanReason) {
    descText = `Selected automatically for this workspace (${cleanReason}).`;
  } else if (prevEnv) {
    const prevDisp = describeProverEnvironmentDisplay(prevEnv, { includeProofOnlySuffix: true });
    descText = `Switched from ${prevDisp.label} for this workspace.`;
  } else {
    descText = 'Selected automatically for this workspace.';
  }

  const announcePrefix = isNearestFallback
    ? 'Nearest available prover environment selected'
    : (isAutoSelected ? 'Environment auto-selected' : 'Environment switched');
  const announceText = `${announcePrefix}: ${disp.label}. ${descText}`;
  if (!envSwitchPopover) {
    announceStatus(announceText);
    return;
  }

  const presentCallout = () => {
    cancelPendingEnvCalloutModalWait = null;
    envCalloutPersistent = isNearestFallback;
    clearEnvCalloutAutoTimer();
    setProverIndicatorHighlight(tone);
    envSwitchPopover.dataset.tone = tone;
    if (envCalloutPill) envCalloutPill.textContent = pillLabel;
    if (envCalloutKicker) envCalloutKicker.textContent = kickerLabel;
    if (envCalloutDot) {
      if (dotTone) envCalloutDot.dataset.tone = dotTone;
      else delete envCalloutDot.dataset.tone;
    }
    if (envCalloutTitle) envCalloutTitle.textContent = disp.label;
    if (envCalloutDesc) envCalloutDesc.textContent = descText;

    if (!isEnvSwitchCalloutOpen()) {
      if (typeof envSwitchPopover.showPopover === 'function') {
        try {
          envSwitchPopover.showPopover();
        } catch {
          envSwitchPopover.classList.add('is-manual-open');
        }
      } else {
        envSwitchPopover.classList.add('is-manual-open');
      }
    }
    refreshEnvCalloutPosition();
    if (!envCalloutPersistent) {
      scheduleEnvCalloutAutoDismiss();
    }

    if (typeof document.ariaNotify === 'function') {
      try {
        document.ariaNotify(announceText);
      } catch {
        announceStatus(announceText);
      }
    } else {
      announceStatus(announceText);
    }
  };

  if (cancelPendingEnvCalloutModalWait) {
    cancelPendingEnvCalloutModalWait();
    cancelPendingEnvCalloutModalWait = null;
  }
  const openModal = document.querySelector('dialog[open]');
  if (openModal) {
    const onModalClosed = () => {
      cancelPendingEnvCalloutModalWait = null;
      presentCallout();
    };
    openModal.addEventListener('close', onModalClosed, { once: true });
    cancelPendingEnvCalloutModalWait = () => {
      openModal.removeEventListener('close', onModalClosed);
    };
  } else {
    presentCallout();
  }
}

function activeWorkspaceProfile() {
  return resolveLanguageProfile({
    language: state.forest?.language,
    filename: ws.current.activePath || state.forest?.filename || '',
  });
}

// ============================================================================
// Left File Explorer, Cloud Workspace Popover & Sync UI
// ============================================================================

let explorerFormMode = null; // { op: 'new-file' | 'rename-file', oldPath?: string }
let pendingWsRenameId = '';

function openExplorerInlineForm(op, { initialValue = '', oldPath = '' } = {}) {
  explorerFormMode = { op, oldPath };
  renderActionableErrorBanner(explorerInlineError, '');

  const ext = activeWorkspaceProfile().extensions?.[0] || '.lean';
  if (op === 'new-file') {
    explorerInlineLabel.textContent = `New ${ext} file path`;
    explorerInlineInput.placeholder = `e.g. TypeSafety/Helper${ext}`;
    explorerInlineSubmit.textContent = 'Create';
  } else if (op === 'rename-file') {
    explorerInlineLabel.textContent = `Rename ${oldPath}`;
    explorerInlineInput.placeholder = `New relative ${ext} path`;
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
  renderActionableErrorBanner(explorerInlineError, '');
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

let preFullscreenPanes = {
  filesOpen: true,
  inspectorOpen: true,
  layoutMode: 'board',
  active: false,
};

function getStageSafeMargins() {
  const w = renderer?.width || 0;
  const h = renderer?.height || 0;
  return {
    padX: Math.min(72, Math.round(w * 0.12)),
    padTop: Math.min(62, Math.round(h * 0.14)),
    padBottom: Math.min(78, Math.round(h * 0.18)),
  };
}

function computeTreeFocusCamera(layoutTree) {
  const { padX, padTop, padBottom } = getStageSafeMargins();
  const availW = Math.max(120, renderer.width - padX * 2);
  const availH = Math.max(90, renderer.height - padTop - padBottom);
  const treeW = Math.max(180, layoutTree.maxX - layoutTree.minX);
  const treeH = Math.max(110, layoutTree.maxY - layoutTree.minY);
  const treeCx = (layoutTree.minX + layoutTree.maxX) * 0.5;
  const treeCy = (layoutTree.minY + layoutTree.maxY) * 0.5;
  const fitZoom = clamp(Math.min(availW / treeW, availH / treeH, 1.06), 0.22, 1.06);
  const offsetY = ((padBottom - padTop) * 0.5) / fitZoom;
  return {
    targetX: treeCx,
    targetY: treeCy + offsetY,
    fitZoom,
    padX,
    padTop,
    padBottom,
  };
}

function isTreeFocusedInStage(layoutTree) {
  if (!layoutTree || !renderer || renderer.width <= 4 || renderer.height <= 4) return false;
  const { fitZoom, padX, padTop, padBottom } = computeTreeFocusCamera(layoutTree);
  if (fitZoom < 0.58) return false;
  const camX = state.camera.animating ? state.camera.targetX : state.camera.x;
  const camY = state.camera.animating ? state.camera.targetY : state.camera.y;
  const z = (state.camera.animating ? state.camera.targetZoom : state.camera.zoom) || 1;
  if (z < fitZoom * 0.72 || z > fitZoom * 1.45) return false;

  const halfW = Math.max(20, renderer.width * 0.5 - padX * 0.65) / z;
  const topLim = Math.max(20, renderer.height * 0.5 - padTop * 0.75) / z;
  const botLim = Math.max(20, renderer.height * 0.5 - padBottom * 0.75) / z;
  return (
    layoutTree.minX >= camX - halfW &&
    layoutTree.maxX <= camX + halfW &&
    layoutTree.minY >= camY - topLim &&
    layoutTree.maxY <= camY + botLim
  );
}

function focusTheoremTreeOnBoard(treeId, focusNode = null, { preferStep = false, instant = false } = {}) {
  if (!state.scene) return;
  const layoutTree = treeId ? state.scene.treesById.get(treeId) : null;
  if (!layoutTree) {
    if (focusNode) flyToWorld(focusNode.cx, focusNode.cy, 0.92);
    return;
  }

  if (!canvasStage || canvasStage.clientWidth <= 0 || canvasStage.clientHeight <= 0) {
    state.camera.x = state.camera.targetX = (layoutTree.minX + layoutTree.maxX) * 0.5;
    state.camera.y = state.camera.targetY = (layoutTree.minY + layoutTree.maxY) * 0.5;
    state.camera.animating = false;
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    pendingFocusTreeIdOnReveal = treeId;
    pendingFitOnReveal = false;
    return;
  }
  pendingFocusTreeIdOnReveal = null;

  const { targetX, targetY, fitZoom, padTop, padBottom } = computeTreeFocusCamera(layoutTree);
  if (preferStep && focusNode && !focusNode.isRoot && fitZoom < 0.58) {
    const stepZoom = clamp(Math.max(state.camera.zoom || 1, 0.85), 0.72, 1.15);
    const stepOffsetY = ((padBottom - padTop) * 0.5) / stepZoom;
    setCameraTarget(focusNode.cx, focusNode.cy + stepOffsetY, stepZoom, { instant });
    return;
  }
  setCameraTarget(targetX, targetY, fitZoom, { instant });
}

function ensureNodeVisibleInStage(placedNode, { minZoom = 0, instant = false } = {}) {
  if (!placedNode || !renderer || renderer.width <= 4 || renderer.height <= 4) return;
  const curX = state.camera.animating ? state.camera.targetX : state.camera.x;
  const curY = state.camera.animating ? state.camera.targetY : state.camera.y;
  const curZoom = (state.camera.animating ? state.camera.targetZoom : state.camera.zoom) || 1;
  const targetZoom = Math.max(curZoom, minZoom);
  const { padX, padTop, padBottom } = getStageSafeMargins();
  const halfW = Math.max(24, renderer.width * 0.5 - padX) / targetZoom;
  const topLim = Math.max(24, renderer.height * 0.5 - padTop) / targetZoom;
  const botLim = Math.max(24, renderer.height * 0.5 - padBottom) / targetZoom;
  const dx = placedNode.cx - curX;
  const dy = placedNode.cy - curY;
  const outX = Math.abs(dx) > halfW;
  const outY = dy < -topLim || dy > botLim;
  if (outX || outY || targetZoom > curZoom + 0.01) {
    const offsetY = ((padBottom - padTop) * 0.5) / targetZoom;
    setCameraTarget(placedNode.cx, placedNode.cy + offsetY, targetZoom, { instant });
  }
}

function setLayoutMode(mode, { persist = true } = {}) {
  const prevMode = state.ui.layoutMode;
  const nextMode = mode === 'code' ? 'code' : 'board';
  if (pendingLayoutTarget === nextMode) pendingLayoutTarget = null;
  const isCode = nextMode === 'code';

  if (prevMode === 'board' && isCode && state.scene) {
    savedBoardCamera = {
      x: state.camera.x,
      y: state.camera.y,
      zoom: state.camera.zoom,
      selectedNodeId: state.ui.selectedNodeId,
    };
  }

  state.ui.layoutMode = nextMode;
  workspaceLayout.classList.toggle('is-code-first', isCode);

  if (persist) {
    try { localStorage.setItem(STORAGE_KEYS.layoutMode, nextMode); } catch {}
  }

  syncPaneLayoutControls();
  hideAllContextMenus();
  sourceStudio.refreshAfterLayoutChange();
  syncCanvasViewport();
  tutorialCtl?.notifyLayoutModeChanged();
  if (state.scene) {
    if (isCode && state.ui.selectedNodeId && state.scene.nodesById.has(state.ui.selectedNodeId)) {
      const selNode = state.scene.nodesById.get(state.ui.selectedNodeId);
      const selTree = selNode?.treeId ? state.scene.treesById.get(selNode.treeId) : null;
      if (selTree && !isTreeFocusedInStage(selTree)) {
        focusTheoremTreeOnBoard(selNode.treeId, selNode, { preferStep: true, instant: true });
      } else {
        ensureNodeVisibleInStage(selNode, { instant: true });
      }
    } else if (!isCode && prevMode === 'code') {
      if (savedBoardCamera && savedBoardCamera.selectedNodeId === state.ui.selectedNodeId) {
        setCameraTarget(savedBoardCamera.x, savedBoardCamera.y, savedBoardCamera.zoom, { instant: true });
      } else if (state.ui.selectedNodeId && state.scene.nodesById.has(state.ui.selectedNodeId)) {
        const selNode = state.scene.nodesById.get(state.ui.selectedNodeId);
        focusTheoremTreeOnBoard(selNode.treeId, selNode, { preferStep: false, instant: true });
      }
      savedBoardCamera = null;
    }
    lastRenderSig = '';
    if (renderer.stageVisible) {
      // Reuse ceiling-mip chunks during View Transition snapshot capture only when exact tiles are not already warm
      if (
        isUiVtActive() &&
        state.scene.visibleNodes.length > DIRECT_VECTOR_NODE_CAP &&
        !renderer.hasExactMipCoverage(state.scene, state.camera, state.ui)
      ) {
        markActiveZoomHold(performance.now(), 72);
      }
      renderSceneNow();
    }
    requestAnimationFrame(() => {
      if (syncCanvasViewport() && state.scene && renderer.stageVisible) {
        renderSceneNow();
      }
    });
  }
}

function selectLayoutMode(mode) {
  const targetMode = mode === 'code' ? 'code' : 'board';
  const wasFullscreen = preFullscreenPanes.active;
  const compact = isCompactViewport();
  const compactHasOpenDrawer =
    compact &&
    (!workspaceLayout.classList.contains('files-collapsed') ||
      !workspaceLayout.classList.contains('drawer-collapsed'));
  if (!wasFullscreen && !compactHasOpenDrawer && (pendingLayoutTarget || state.ui.layoutMode) === targetMode) return;
  pendingLayoutTarget = targetMode;

  const isCode = targetMode === 'code';
  const activeEl = document.activeElement;
  const focusWasInHiddenTarget =
    workspaceLayout.classList.contains('drawer-collapsed') &&
    !wasFullscreen &&
    Boolean(
      activeEl &&
        ((isCode && canvasStage?.contains(activeEl)) ||
          (!isCode && sourcePane?.contains(activeEl))),
    );

  const commitLayoutChange = () => {
    if (compact) {
      preFullscreenPanes.active = false;
      setPaneVisibility({
        filesOpen: false,
        inspectorOpen: false,
        persist: false,
      });
      setLayoutMode(targetMode, { persist: true });
    } else if (wasFullscreen) {
      const restoreFiles = preFullscreenPanes.filesOpen;
      const restoreInsp = isCode ? true : preFullscreenPanes.inspectorOpen;
      preFullscreenPanes.active = false;
      setPaneVisibility({
        filesOpen: restoreFiles,
        inspectorOpen: restoreInsp,
        persist: true,
      });
      setLayoutMode(targetMode, { persist: true });
    } else {
      setLayoutMode(targetMode, { persist: true });
    }
    if (focusWasInHiddenTarget) {
      (isCode ? btnLayoutCode : btnLayoutBoard)?.focus({ preventScroll: true });
    }
    announceStatus(isCode ? 'Switched to Code First layout' : 'Switched to Whiteboard First layout');
  };

  runUiViewTransition(
    commitLayoutChange,
    (wasFullscreen || compactHasOpenDrawer) ? ['layout-vt-active'] : ['layout-vt-active', 'layout-vt-slots'],
  );
}

function toggleLayoutMode() {
  if (preFullscreenPanes.active) {
    selectLayoutMode('code');
    return;
  }
  const curMode = pendingLayoutTarget || state.ui.layoutMode;
  selectLayoutMode(curMode === 'code' ? 'board' : 'code');
}

function setPaneVisibility({ filesOpen, inspectorOpen, persist = true, animate = false } = {}) {
  const applyChange = () => {
    const compact = isCompactViewport();
    const shouldPersist = persist && !compact;
    let nextFilesOpen = filesOpen;
    let nextInspOpen = inspectorOpen;
    if (compact) {
      if (nextFilesOpen === true && nextInspOpen === true) {
        nextFilesOpen = false;
      } else if (nextFilesOpen === true && typeof nextInspOpen !== 'boolean') {
        nextInspOpen = false;
      } else if (nextInspOpen === true && typeof nextFilesOpen !== 'boolean') {
        nextFilesOpen = false;
      }
    }

    if (typeof nextFilesOpen === 'boolean') {
      workspaceLayout.classList.toggle('files-collapsed', !nextFilesOpen);
      if (shouldPersist) {
        try { localStorage.setItem(STORAGE_KEYS.filesOpen, String(nextFilesOpen)); } catch {}
      }
    }
    if (typeof nextInspOpen === 'boolean') {
      workspaceLayout.classList.toggle('drawer-collapsed', !nextInspOpen);
      if (shouldPersist) {
        try { localStorage.setItem(STORAGE_KEYS.inspectorOpen, String(nextInspOpen)); } catch {}
      }
      if (nextInspOpen) {
        sourceStudio.refreshAfterLayoutChange();
      }
    }
    syncPaneLayoutControls();
    hideAllContextMenus();
    const resized = syncCanvasViewport();
    if (resized && state.scene && renderer?.stageVisible) {
      if (
        isUiVtActive() &&
        state.scene.visibleNodes.length > DIRECT_VECTOR_NODE_CAP &&
        !renderer.hasExactMipCoverage(state.scene, state.camera, state.ui)
      ) {
        markActiveZoomHold(performance.now(), 64);
      }
      renderSceneNow();
    }
    tutorialCtl?.notifyLayoutGeometryChanged();
  };

  if (animate) {
    runUiViewTransition(applyChange, ['pane-vt-active']);
  } else {
    applyChange();
  }
}

function toggleFullscreenMode() {
  const filesOpen = !workspaceLayout.classList.contains('files-collapsed');
  const inspectorOpen = !workspaceLayout.classList.contains('drawer-collapsed');
  const isFullscreen = state.ui.layoutMode === 'board' && !filesOpen && !inspectorOpen;

  const commitFullscreenToggle = () => {
    if (!isFullscreen) {
      preFullscreenPanes = {
        filesOpen,
        inspectorOpen,
        layoutMode: state.ui.layoutMode,
        active: true,
      };
      if (state.ui.layoutMode !== 'board') {
        setLayoutMode('board', { persist: false });
      }
      setPaneVisibility({ filesOpen: false, inspectorOpen: false, persist: false });
      announceStatus('Entered Fullscreen whiteboard');
    } else {
      const restoreMode = preFullscreenPanes.active ? preFullscreenPanes.layoutMode : 'board';
      const hadAnyOpen = preFullscreenPanes.active && (preFullscreenPanes.filesOpen || preFullscreenPanes.inspectorOpen);
      const restoreFiles = preFullscreenPanes.active
        ? (hadAnyOpen || restoreMode === 'code' ? preFullscreenPanes.filesOpen : true)
        : true;
      const restoreInsp = preFullscreenPanes.active
        ? (hadAnyOpen || restoreMode === 'code' ? preFullscreenPanes.inspectorOpen : true)
        : true;
      preFullscreenPanes.active = false;
      setPaneVisibility({ filesOpen: restoreFiles, inspectorOpen: restoreInsp, persist: false });
      if (restoreMode !== state.ui.layoutMode) {
        setLayoutMode(restoreMode, { persist: false });
      }
      announceStatus('Exited Fullscreen whiteboard');
    }
  };

  runUiViewTransition(commitFullscreenToggle, ['pane-vt-active']);
}

let pendingInspectorNodeId = null;

function syncPaneLayoutControls() {
  const filesCollapsed = workspaceLayout.classList.contains('files-collapsed');
  const inspCollapsed = workspaceLayout.classList.contains('drawer-collapsed');
  const isCode = state.ui.layoutMode === 'code';
  const isFullscreen = !isCode && filesCollapsed && inspCollapsed;

  btnLayoutBoard?.setAttribute('aria-pressed', String(!isCode));
  btnLayoutCode?.setAttribute('aria-pressed', String(isCode));
  if (layoutSwitch) {
    layoutSwitch.title = isCode
      ? `View: Code First · Click for Board (${SHORTCUTS.mod}\\)`
      : `View: Board First · Click for Code (${SHORTCUTS.mod}\\)`;
  }

  if (btnFullscreen) {
    const fsLabel = isFullscreen ? 'Exit Fullscreen whiteboard' : 'Fullscreen whiteboard';
    btnFullscreen.setAttribute('aria-pressed', String(isFullscreen));
    btnFullscreen.setAttribute('aria-label', fsLabel);
    btnFullscreen.title = `${fsLabel} (\\)`;
    fullscreenIconUse?.setAttribute('href', isFullscreen ? '#ico-minimize' : '#ico-maximize');
  }

  // Sync unified vertical-center edge tabs (`‹` / `›`) for both expanded and collapsed states
  const rightPaneDesc = isCode ? 'Inspector & Map pane' : 'Inspector & Source pane';
  if (btnToggleFiles) {
    btnToggleFiles.setAttribute('aria-expanded', String(!filesCollapsed));
    btnToggleFiles.title = filesCollapsed ? 'Expand Files pane (E)' : 'Collapse Files pane (E)';
    filesEdgeIconUse?.setAttribute('href', filesCollapsed ? '#ico-chevron-right' : '#ico-chevron-left');
    if (filesCollapsed) btnToggleFiles.classList.remove('is-revealed');
  }
  if (btnToggleInspector) {
    btnToggleInspector.setAttribute('aria-expanded', String(!inspCollapsed));
    btnToggleInspector.setAttribute('aria-label', rightPaneDesc);
    btnToggleInspector.setAttribute('aria-controls', isCode ? 'inspector-pane canvas-stage' : 'inspector-pane source-pane');
    btnToggleInspector.title = `${inspCollapsed ? 'Expand' : 'Collapse'} ${rightPaneDesc} (B)`;
    inspectorEdgeIconUse?.setAttribute('href', inspCollapsed ? '#ico-chevron-left' : '#ico-chevron-right');
    if (inspCollapsed) btnToggleInspector.classList.remove('is-revealed');
  }

  // Show active file path in the primary center pane ONLY when Files explorer is collapsed (zero duplication)
  const activePath = ws.activeFile?.path || state.forest?.filename || '';
  const showBoardMetaFile = filesCollapsed && !isCode && Boolean(activePath);
  const showSourceMetaFile = filesCollapsed && isCode && Boolean(activePath);
  if (statActiveFile) {
    statActiveFile.textContent = activePath;
    statActiveFile.hidden = !showBoardMetaFile;
  }
  if (sourceActiveFile) {
    sourceActiveFile.textContent = activePath;
    sourceActiveFile.hidden = !showSourceMetaFile;
  }
  if (!inspCollapsed && pendingInspectorNodeId) {
    const pid = pendingInspectorNodeId;
    pendingInspectorNodeId = null;
    const pNode = state.scene?.nodesById.get(pid);
    if (pNode) {
      renderInspector(pNode);
    }
  }
  syncStageBannerInsets();
}

let lastEditorScrollbarW = -1;
let lastEditorMinimapW = -1;
let lastBoardTopLeftClear = -1;

function syncStageBannerInsets() {
  if (!workspaceLayout || !wsStageBanner || wsStageBanner.hidden) return;
  const sbw = leanEditor ? Math.max(0, leanEditor.offsetWidth - leanEditor.clientWidth) : 0;
  if (sbw !== lastEditorScrollbarW) {
    lastEditorScrollbarW = sbw;
    workspaceLayout.style.setProperty('--editor-scrollbar-w', `${sbw}px`);
  }
  const miniW = sourceStudio ? sourceStudio.getMinimapRenderedWidth() : 0;
  if (miniW !== lastEditorMinimapW) {
    lastEditorMinimapW = miniW;
    workspaceLayout.style.setProperty('--editor-minimap-w', `${miniW}px`);
  }
  const isCode = state.ui.layoutMode === 'code';
  const leftClear = !isCode && stageTopLeft && stageTopLeft.offsetWidth > 0
    ? stageTopLeft.offsetLeft + stageTopLeft.offsetWidth + 10
    : 0;
  if (leftClear !== lastBoardTopLeftClear) {
    lastBoardTopLeftClear = leftClear;
    workspaceLayout.style.setProperty('--board-top-left-clear', `${leftClear}px`);
  }
}

function buildWorkspaceShareURL(wsId = ws.current.id) {
  if (!wsId) return '';
  const u = new URL(window.location.href);
  u.search = '';
  u.hash = '';
  u.searchParams.set('ws', wsId);
  return u.toString();
}

function syncBrowserWorkspaceQueryParam() {
  try {
    const u = new URL(window.location.href);
    let mutated = false;
    const curWsParam = u.searchParams.get('ws') || '';
    const curGhParam = u.searchParams.get('gh') || '';
    const activeGh = !ws.current.id ? ws.current.github : null;

    if (activeGh?.canonicalSpec) {
      if (curWsParam) {
        u.searchParams.delete('ws');
        mutated = true;
      }
      if (curGhParam !== activeGh.canonicalSpec) {
        u.searchParams.set('gh', activeGh.canonicalSpec);
        mutated = true;
      }
      if (u.searchParams.has('ref')) {
        u.searchParams.delete('ref');
        mutated = true;
      }
      const curDir = u.searchParams.get('dir') || '';
      const wantDir = activeGh.subdir || '';
      if (wantDir) {
        if (curDir !== wantDir) {
          u.searchParams.set('dir', wantDir);
          mutated = true;
        }
      } else if (u.searchParams.has('dir')) {
        u.searchParams.delete('dir');
        mutated = true;
      }
      const curFile = u.searchParams.get('file') || '';
      const wantFile = ws.current.files.size > 1 ? (ws.current.activePath || '') : '';
      if (wantFile) {
        if (curFile !== wantFile) {
          u.searchParams.set('file', wantFile);
          mutated = true;
        }
      } else if (u.searchParams.has('file')) {
        u.searchParams.delete('file');
        mutated = true;
      }
      if (mutated) {
        window.history.replaceState(null, '', u.toString());
      }
      return;
    }

    for (const ghKey of ['gh', 'ref', 'dir', 'file']) {
      if (u.searchParams.has(ghKey)) {
        u.searchParams.delete(ghKey);
        mutated = true;
      }
    }

    const isShareableNonSystem =
      ws.isSharedAuthMode &&
      Boolean(ws.current.id) &&
      ws.current.ownerId !== 'system' &&
      (ws.current.visibility === 'members' || ws.current.visibility === 'public');

    if (isShareableNonSystem) {
      if (curWsParam !== ws.current.id) {
        u.searchParams.set('ws', ws.current.id);
        mutated = true;
      }
    } else if (curWsParam && curWsParam !== ws.current.id) {
      u.searchParams.delete('ws');
      mutated = true;
    }

    if (mutated) {
      window.history.replaceState(null, '', u.toString());
    }
  } catch {}
}

function syncAuthSessionUI(statusRes = ws.session) {
  if (!btnSession) return;

  const isOffline = Boolean(statusRes?.offline);
  const mode = statusRes?.authMode || 'none';
  const authenticated = Boolean(statusRes?.authenticated);
  const userId = statusRes?.userId || '';
  const canExecute = statusRes?.canExecute !== undefined ? Boolean(statusRes.canExecute) : true;
  const canPersist = Boolean(statusRes?.canPersist);
  const gitDetected = Boolean(statusRes?.gitDetected);
  const loginUrl = statusRes?.authLoginUrl || '';
  const logoutUrl = statusRes?.authLogoutUrl || '';
  const allowManualGitCreds = statusRes?.policy?.allowManualGitCredentials !== false;
  const customSessionBadge = typeof statusRes?.sessionBadge === 'string' ? statusRes.sessionBadge.trim() : '';
  const customSessionNote = typeof statusRes?.sessionNote === 'string' ? statusRes.sessionNote.trim() : '';

  const showGitCreds = Boolean(!isOffline && canPersist && gitDetected && allowManualGitCreds);
  if (btnSessionGitCreds) {
    btnSessionGitCreds.hidden = !showGitCreds;
  }

  const applySessionView = ({
    dotTone = '',
    btnTitle = 'Session: Local',
    title = 'Local Session',
    badge = 'LOCAL',
    badgeTone = '',
    user = '',
    note = '',
    action = null,
  }) => {
    const effectiveBadge = !isOffline && customSessionBadge ? customSessionBadge : badge;
    const effectiveNote = !isOffline && customSessionNote ? customSessionNote : note;
    btnSession.title = btnTitle;
    btnSession.setAttribute('aria-label', `Account and session (${btnTitle})`);

    if (sessionBtnDot) {
      sessionBtnDot.hidden = !dotTone;
      if (dotTone) {
        sessionBtnDot.dataset.tone = dotTone;
      } else {
        delete sessionBtnDot.dataset.tone;
      }
    }
    if (sessionPopTitle) {
      sessionPopTitle.textContent = title;
    }
    if (sessionPopBadge) {
      sessionPopBadge.textContent = effectiveBadge;
      if (badgeTone) {
        sessionPopBadge.dataset.tone = badgeTone;
      } else {
        delete sessionPopBadge.dataset.tone;
      }
    }
    if (sessionUserBox && sessionUserId) {
      sessionUserId.textContent = user;
      sessionUserBox.hidden = !user;
    }
    if (sessionPopNote) {
      sessionPopNote.textContent = effectiveNote;
    }
    if (sessionActionLink) {
      if (action?.href) {
        sessionActionLink.href = action.href;
        sessionActionLink.textContent = action.label;
        sessionActionLink.title = action.title;
        sessionActionLink.className = action.variant
          ? `flat-btn compact ${action.variant} session-action-link`
          : 'flat-btn compact session-action-link';
        sessionActionLink.hidden = false;
      } else {
        sessionActionLink.hidden = true;
        sessionActionLink.textContent = '';
        sessionActionLink.removeAttribute('href');
        sessionActionLink.removeAttribute('title');
        sessionActionLink.className = 'flat-btn compact session-action-link';
      }
    }
    if (sessionPopActions) {
      sessionPopActions.hidden = !(showGitCreds || Boolean(action?.href));
    }
  };

  if (isOffline) {
    applySessionView({
      dotTone: 'amber',
      btnTitle: 'Server offline',
      title: 'Server Offline',
      badge: 'OFFLINE',
      badgeTone: 'amber',
      note: 'Cannot reach the Proof Forest server.',
    });
  } else if (mode === 'public') {
    applySessionView({
      btnTitle: 'Public Playground',
      title: 'Public Playground',
      badge: 'PLAYGROUND',
      note: 'Stateless playground — edits auto-save as a draft in this browser.',
    });
  } else if (mode === 'proxy' && authenticated && userId) {
    const displayUser = statusRes?.displayLabel || userId;
    applySessionView({
      dotTone: 'mint',
      btnTitle: `Signed in as ${displayUser}`,
      title: 'Account',
      badge: 'SIGNED IN',
      badgeTone: 'mint',
      user: displayUser,
      note: (gitDetected && allowManualGitCreds)
        ? 'Workspaces and Git credentials persist to your account.'
        : 'Workspaces persist to your account on this server.',
      action: logoutUrl
        ? {
            href: logoutUrl,
            label: 'Sign out',
            title: 'Sign out of current session',
            variant: 'danger-hover',
          }
        : null,
    });
  } else if (mode === 'proxy' && !authenticated) {
    const signinAction = loginUrl
      ? {
          href: loginUrl,
          label: 'Sign in',
          title: canExecute
            ? 'Sign in through authentication proxy to save workspaces'
            : 'Sign in through authentication proxy to open workspaces',
          variant: 'primary',
        }
      : null;

    if (canExecute) {
      applySessionView({
        dotTone: 'amber',
        btnTitle: loginUrl ? 'Guest session — click to sign in' : 'Guest Playground',
        title: 'Guest Session',
        badge: 'GUEST',
        badgeTone: 'amber',
        note: loginUrl
          ? 'Edits auto-save as a browser draft. Sign in to create or fork workspaces.'
          : 'Guest playground session — edits auto-save as a draft in this browser.',
        action: signinAction,
      });
    } else {
      applySessionView({
        dotTone: 'amber',
        btnTitle: 'Authentication required — click to sign in',
        title: 'Authentication Required',
        badge: 'LOCKED',
        badgeTone: 'amber',
        note: loginUrl
          ? 'Sign in through the authentication proxy to run proofs and open workspaces.'
          : 'Access this server through your configured authentication proxy.',
        action: signinAction,
      });
    }
  } else {
    applySessionView({
      btnTitle: 'Local session',
      title: 'Local Session',
      badge: 'LOCAL',
      note: 'Single-user local mode — workspaces save directly to disk.',
    });
  }
}

function syncCloudTopbarUI() {
  const count = ws.current.files.size;
  const canWrite = ws.canWriteCurrent;
  const canPersist = Boolean(ws.session.canPersist);
  const canExecute = Boolean(ws.session.canExecute);
  const isStaticPublicView = Boolean(!canExecute && ws.current.id);
  const isAuthLocked = Boolean(
    ws.session.authMode === 'proxy' &&
    !ws.session.authenticated &&
    !canExecute &&
    !ws.current.id,
  );
  const wsTitle = isAuthLocked && count === 0
    ? 'Sign in required'
    : !ws.isBootstrapped && !ws.current.id && count === 0
      ? 'Loading…'
      : (ws.current.title || ws.current.id || 'Workspace');
  if (topbarWsTitle) topbarWsTitle.textContent = wsTitle;

  if (leanEditor) {
    leanEditor.readOnly = !canExecute;
  }
  if (renderer) {
    const prevRo = Boolean(renderer.notesReadOnly);
    renderer.notesReadOnly = !canExecute;
    if (prevRo !== renderer.notesReadOnly && renderer.stageVisible && state.scene) {
      renderSceneNow();
    }
  }
  syncBoardMutationControls();
  if (wsImportSection) {
    wsImportSection.hidden = !(canPersist || canExecute);
  }
  if (btnWsOpenGithub) {
    btnWsOpenGithub.hidden = !ws.canOpenGitHub;
  }

  syncPaneLayoutControls();

  if (explorerFileCount) {
    explorerFileCount.textContent = String(count);
  }

  const ghMeta = !ws.current.id ? ws.current.github : null;
  const isGuestPlayground = Boolean(canExecute && !canPersist);
  const canSaveScratch = Boolean(canPersist && !canWrite && !ws.current.id && !ghMeta && count > 0);
  const canForkCurrent = Boolean(
    (canPersist && !canWrite && (ws.current.id || (ghMeta && count > 0))) || canSaveScratch,
  );
  const hasReadonlyContext = !canWrite && Boolean(ws.current.id || count > 0);
  const hasDraftEdits = hasReadonlyContext && ws.hasUnsavedPlaygroundEdits();
  const showStageBanner = isAuthLocked || hasReadonlyContext;
  const showStageSignin = Boolean(
    showStageBanner &&
    !canPersist &&
    ws.session.authMode === 'proxy' &&
    ws.session.authLoginUrl,
  );

  if (wsStageBanner) {
    wsStageBanner.hidden = !showStageBanner;
    if (showStageBanner) {
      const modKey = SHORTCUTS.mod;
      wsStageBanner.dataset.dirty = (isAuthLocked || hasDraftEdits) ? 'true' : 'false';

      if (wsStageKicker) {
        if (isAuthLocked) {
          wsStageKicker.textContent = 'AUTH REQUIRED';
        } else if (isGuestPlayground) {
          wsStageKicker.textContent = 'PLAYGROUND';
        } else {
          wsStageKicker.textContent = 'READ-ONLY';
        }
      }

      if (wsStageDetail) {
        if (isAuthLocked) {
          wsStageDetail.textContent = ws.session.authLoginUrl
            ? 'Sign in to open workspaces'
            : 'Access via authentication proxy';
        } else if (isStaticPublicView) {
          wsStageDetail.textContent = ws.session.authLoginUrl
            ? 'Public link · sign in to edit & run prover'
            : 'Public read-only workspace';
        } else if (ghMeta) {
          const refLabel = ghMeta.ref || (ghMeta.commit ? ghMeta.commit.slice(0, 7) : '');
          wsStageDetail.textContent = refLabel
            ? `GitHub · ${ghMeta.owner}/${ghMeta.repo}@${refLabel}`
            : `GitHub · ${ghMeta.owner}/${ghMeta.repo}`;
        } else if (!ws.current.id) {
          wsStageDetail.textContent = ws.current.unsavedLocalBuffer ? 'Local buffer' : 'Scratch buffer';
        } else if (ws.current.ownerId === 'system') {
          wsStageDetail.textContent = 'Built-in sample';
        } else if (ws.current.visibility === 'public') {
          wsStageDetail.textContent = ws.current.ownerLabel
            ? `Shared by @${ws.current.ownerLabel} · public link`
            : 'Public link workspace';
        } else if (ws.current.visibility === 'members') {
          wsStageDetail.textContent = ws.current.ownerLabel
            ? `Shared by @${ws.current.ownerLabel}`
            : 'Shared with members';
        } else {
          wsStageDetail.textContent = isGuestPlayground ? 'Shared link' : 'Shared read-only workspace';
        }
      }

      if (btnStageFork) {
        btnStageFork.hidden = isAuthLocked || !canForkCurrent;
        btnStageFork.title = canSaveScratch
          ? `Save this local file into My Workspaces (${modKey}S)`
          : `Fork a writable copy into My Workspaces (${modKey}S)`;
      }
      if (btnStageForkLabel) {
        btnStageForkLabel.textContent = canSaveScratch ? 'Save Copy' : 'Fork';
      }
      if (btnStageSignin) {
        if (showStageSignin) {
          btnStageSignin.href = ws.session.authLoginUrl;
          btnStageSignin.textContent = (isAuthLocked || isStaticPublicView) ? 'Sign in' : 'Sign in to Save';
          btnStageSignin.title = isAuthLocked
            ? 'Sign in through authentication proxy to open workspaces'
            : isStaticPublicView
              ? 'Sign in through authentication proxy to edit or verify proofs'
              : 'Sign in through authentication proxy to save workspaces';
          btnStageSignin.hidden = false;
        } else {
          btnStageSignin.hidden = true;
          btnStageSignin.removeAttribute('href');
        }
      }
    } else {
      delete wsStageBanner.dataset.dirty;
    }
    syncStageBannerInsets();
  }

  if (btnWsNewBlank) {
    btnWsNewBlank.hidden = !(canPersist || canExecute);
    btnWsNewBlank.title = canPersist
      ? 'Create a clean empty workspace on server'
      : 'Start a clean local scratch buffer in Playground';
  }
  if (btnWsNewBlankLabel) {
    btnWsNewBlankLabel.textContent = canPersist ? 'Blank Project' : 'New Scratch';
  }
  if (wsImportKicker) {
    wsImportKicker.textContent = canPersist ? 'Import New Workspace' : 'Open Local File in Playground';
  }
  if (explorerReadonlyBadge) {
    explorerReadonlyBadge.hidden = !hasReadonlyContext;
    if (hasReadonlyContext) {
      if (isGuestPlayground) {
        explorerReadonlyBadge.textContent = 'Playground';
        explorerReadonlyBadge.title = 'Playground mode — edits & derivations run live and stay in this browser';
      } else {
        explorerReadonlyBadge.textContent = 'Read-only';
        explorerReadonlyBadge.title = 'Read-only workspace — Fork to add, rename, or delete files';
      }
    }
  }
  if (btnExplorerNewFile) {
    btnExplorerNewFile.hidden = !canWrite;
    const ext = activeWorkspaceProfile().extensions?.[0] || '.lean';
    btnExplorerNewFile.setAttribute('aria-label', `New ${ext} file`);
    btnExplorerNewFile.title = `New ${ext} file in this workspace`;
  }
  if (btnExplorerImport) {
    btnExplorerImport.hidden = !canWrite;
  }

  syncProverPopoverUI(state.forest || {});

  if (wsAccessPanel) {
    const showReadonly = hasReadonlyContext || isAuthLocked;
    const showOwnerShare = ws.isSharedAuthMode && canWrite && Boolean(ws.current.id);
    wsAccessPanel.hidden = !(showReadonly || showOwnerShare);

    if (wsReadonlyBanner) {
      wsReadonlyBanner.hidden = !showReadonly;
      if (showReadonly && wsReadonlyText) {
        if (isAuthLocked) {
          wsReadonlyText.textContent = ws.session.authLoginUrl
            ? 'Authentication required · sign in to open workspaces'
            : 'Authentication required · access via proxy';
        } else if (isStaticPublicView) {
          wsReadonlyText.textContent = ws.session.authLoginUrl
            ? 'Public read-only link · sign in to edit & run prover'
            : 'Public read-only workspace (static view)';
        } else if (ghMeta) {
          if (hasDraftEdits) {
            wsReadonlyText.textContent = canPersist
              ? 'Unsaved draft on GitHub repo · fork to save'
              : 'Unsaved GitHub draft · stored in browser';
          } else {
            wsReadonlyText.textContent = canPersist
              ? 'Public GitHub repo (read-only) · fork to save'
              : 'Public GitHub repo · draft auto-saved in browser';
          }
        } else if (!ws.current.id) {
          wsReadonlyText.textContent = canPersist
            ? 'Local draft buffer · save to My Workspaces'
            : 'Local scratch buffer · draft saved in browser';
        } else if (ws.current.ownerId === 'system') {
          if (hasDraftEdits) {
            wsReadonlyText.textContent = canPersist
              ? 'Unsaved draft on sample · fork to save'
              : 'Unsaved sample draft · stored in browser';
          } else {
            wsReadonlyText.textContent = canPersist
              ? 'Built-in sample (read-only) · fork to save'
              : 'Built-in sample · draft auto-saved in browser';
          }
        } else if (ws.current.visibility === 'public') {
          wsReadonlyText.textContent = canPersist
            ? (hasDraftEdits ? 'Unsaved draft on public workspace · fork to save' : 'Public link workspace (read-only) · fork to save')
            : 'Public link workspace · draft auto-saved in browser';
        } else {
          wsReadonlyText.textContent = canPersist
            ? (hasDraftEdits ? 'Unsaved draft on shared workspace · fork to save' : 'Shared member workspace (read-only) · fork to save')
            : 'Shared workspace · draft auto-saved in browser';
        }
      }
      if (btnWsPopPin) {
        const showPin = Boolean(
          !isAuthLocked &&
          canPersist &&
          ws.current.id &&
          ws.current.ownerId !== 'system',
        );
        btnWsPopPin.hidden = !showPin;
        if (showPin) {
          const pinned = ws.isPinned(ws.current.id);
          btnWsPopPin.setAttribute('aria-pressed', String(pinned));
          if (btnWsPopPinLabel) btnWsPopPinLabel.textContent = pinned ? 'Pinned' : 'Pin';
          btnWsPopPin.title = pinned ? 'Unpin from Quick Switcher' : 'Pin to Quick Switcher';
        }
      }
      if (btnWsPopFork) {
        btnWsPopFork.hidden = isAuthLocked || !canForkCurrent;
      }
      if (btnWsPopForkLabel) {
        btnWsPopForkLabel.textContent = canSaveScratch ? 'Save Workspace' : 'Fork to Save';
      }
      if (btnWsPopSignin) {
        const showPopSignin = Boolean(!canPersist && ws.session.authMode === 'proxy' && ws.session.authLoginUrl);
        if (showPopSignin) {
          btnWsPopSignin.href = ws.session.authLoginUrl;
          btnWsPopSignin.textContent = (isAuthLocked || isStaticPublicView) ? 'Sign in' : 'Sign in to Save';
          btnWsPopSignin.title = isAuthLocked
            ? 'Sign in through authentication proxy to open workspaces'
            : isStaticPublicView
              ? 'Sign in through authentication proxy to edit or verify proofs'
              : 'Sign in through authentication proxy to save workspaces';
          btnWsPopSignin.hidden = false;
        } else {
          btnWsPopSignin.hidden = true;
          btnWsPopSignin.removeAttribute('href');
          btnWsPopSignin.removeAttribute('title');
        }
      }
    }

    if (wsOwnerShareBox) {
      wsOwnerShareBox.hidden = !showOwnerShare;
      if (showOwnerShare) {
        const curVis = ws.current.visibility || 'private';
        const allowListing = ws.session.allowPublicListing !== false;
        const allowPrivate = ws.session.policy?.allowPrivateVisibility !== false;
        const allowMembers = allowListing && ws.session.policy?.allowMembersVisibility !== false;
        const allowPublic = allowListing && ws.session.policy?.allowPublicVisibility !== false;
        if (btnWsOwnerPin) {
          const showOwnerPin = Boolean(canPersist && ws.current.id);
          btnWsOwnerPin.hidden = !showOwnerPin;
          if (showOwnerPin) {
            const pinned = ws.isPinned(ws.current.id);
            btnWsOwnerPin.setAttribute('aria-pressed', String(pinned));
            if (btnWsOwnerPinLabel) btnWsOwnerPinLabel.textContent = pinned ? 'Pinned' : 'Pin';
            btnWsOwnerPin.title = pinned ? 'Unpin from Quick Switcher' : 'Pin to Quick Switcher';
          }
        }
        if (wsVisPrivateInput && wsVisPrivatePill) {
          wsVisPrivateInput.disabled = !allowPrivate;
          wsVisPrivatePill.title = !allowPrivate ? 'Disabled by server policy' : '';
        }
        if (wsVisMembersInput && wsVisMembersPill) {
          const hideMembersOption = !allowListing && curVis !== 'members';
          wsVisMembersInput.hidden = hideMembersOption;
          wsVisMembersPill.hidden = hideMembersOption;
          wsVisMembersInput.disabled = !allowMembers;
          wsVisMembersPill.title = !allowMembers ? 'Disabled by server policy' : '';
        }
        if (wsVisPublicInput && wsVisPublicPill) {
          const hidePublicOption = !allowListing && curVis !== 'public';
          wsVisPublicInput.hidden = hidePublicOption;
          wsVisPublicPill.hidden = hidePublicOption;
          wsVisPublicInput.disabled = !allowPublic;
          wsVisPublicPill.title = !allowPublic ? 'Disabled by server policy' : '';
        }
        for (const r of wsVisRadios) {
          r.checked = r.value === curVis;
        }
        const hasShareLink = curVis === 'members' || curVis === 'public';
        if (wsShareLinkRow) {
          wsShareLinkRow.hidden = !hasShareLink;
        }
        if (hasShareLink && wsShareUrlInput) {
          wsShareUrlInput.value = buildWorkspaceShareURL(ws.current.id);
        }
      }
    }
  }

  const active = ws.activeFile;
  const btnElaborate = document.getElementById('btn-elaborate');
  if (btnElaborate) {
    const unverified = Boolean(active && isBoardStale());
    btnElaborate.disabled = !canExecute;
    btnElaborate.classList.toggle('is-dirty', Boolean(canExecute && (active?.dirty || unverified)));
    btnElaborate.title = !canExecute
      ? 'Sign in to run the prover'
      : !canWrite
        ? `Re-elaborate proof source (${SHORTCUTS.mod}Enter)`
        : active?.saving
          ? (unverified && !state.mutating ? 'Auto-saving…' : 'Saving & elaborating…')
          : unverified && !active?.dirty
            ? `Source auto-saved · press ${SHORTCUTS.mod}Enter to re-verify proof board`
            : `Elaborate & save proof source (${SHORTCUTS.mod}Enter / ${SHORTCUTS.mod}S)`;
  }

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

function buildWorkspaceListItemEl(item, { section = 'recent', pinIndex = -1, pinCount = 0 } = {}) {
  const isCurrent = item.id === ws.current.id;
  const itemWritable = Boolean(item.canWrite && ws.session.canPersist);
  const canDelete = itemWritable;
  const canForkRow = !itemWritable && Boolean(ws.session.canPersist && item.id);
  const canPinRow = Boolean(ws.session.canPersist && item.id && section !== 'samples');
  const isPinned = ws.isPinned(item.id);

  let kindTag;
  let badgeTone = '';
  if (item.ownerId === 'system') {
    kindTag = 'sample';
  } else if (!itemWritable && ws.isSharedAuthMode) {
    kindTag = item.ownerLabel ? `@${item.ownerLabel}` : (item.visibility === 'public' ? 'public' : 'members');
    badgeTone = item.visibility === 'public' ? 'mint' : 'sky';
  } else if (item.vcsMode === 'git') {
    const visSuffix = ws.isSharedAuthMode && item.visibility === 'public'
      ? ' · public'
      : (ws.isSharedAuthMode && item.visibility === 'members' ? ' · members' : '');
    kindTag = `git · ${item.gitBranch || 'HEAD'}${visSuffix}`;
    if (ws.isSharedAuthMode) {
      badgeTone = item.visibility === 'public' ? 'mint' : (item.visibility === 'members' ? 'sky' : '');
    }
  } else if (ws.isSharedAuthMode && item.visibility === 'public') {
    kindTag = 'public';
    badgeTone = 'mint';
  } else if (ws.isSharedAuthMode && item.visibility === 'members') {
    kindTag = 'members';
    badgeTone = 'sky';
  } else {
    kindTag = `${item.fileCount} ${item.fileCount === 1 ? 'file' : 'files'}`;
  }

  const li = document.createElement('li');
  li.className = 'ws-pop-row';

  const selectBtn = document.createElement('button');
  selectBtn.type = 'button';
  selectBtn.className = 'ws-pop-select';
  selectBtn.dataset.wsOpen = item.id;
  selectBtn.setAttribute('aria-current', isCurrent ? 'true' : 'false');

  const nameSpan = document.createElement('span');
  nameSpan.className = 'ws-pop-name';
  nameSpan.textContent = item.title;

  const badgeSpan = document.createElement('span');
  badgeSpan.className = 'ws-pop-badge';
  if (badgeTone) {
    badgeSpan.dataset.tone = badgeTone;
  }
  badgeSpan.textContent = kindTag;

  selectBtn.append(nameSpan, badgeSpan);
  li.appendChild(selectBtn);

  if (canPinRow || itemWritable || canDelete || canForkRow) {
    const actionsSpan = document.createElement('span');
    actionsSpan.className = 'ws-row-actions';

    if (section === 'pinned' && pinCount > 1) {
      if (pinIndex > 0) {
        const upBtn = document.createElement('button');
        upBtn.type = 'button';
        upBtn.className = 'ws-pop-icon-btn';
        upBtn.dataset.wsPinMove = item.id;
        upBtn.dataset.wsPinDelta = '-1';
        upBtn.title = 'Move pinned workspace up';
        upBtn.setAttribute('aria-label', `Move ${item.title} up in Pinned`);
        upBtn.appendChild(createSvgSpriteIcon('#ico-arrow-up', 11));
        actionsSpan.appendChild(upBtn);
      }
      if (pinIndex < pinCount - 1) {
        const downBtn = document.createElement('button');
        downBtn.type = 'button';
        downBtn.className = 'ws-pop-icon-btn';
        downBtn.dataset.wsPinMove = item.id;
        downBtn.dataset.wsPinDelta = '1';
        downBtn.title = 'Move pinned workspace down';
        downBtn.setAttribute('aria-label', `Move ${item.title} down in Pinned`);
        downBtn.appendChild(createSvgSpriteIcon('#ico-arrow-down', 11));
        actionsSpan.appendChild(downBtn);
      }
    }

    if (canPinRow) {
      const pinBtn = document.createElement('button');
      pinBtn.type = 'button';
      pinBtn.className = `ws-pop-icon-btn${isPinned ? ' is-pinned' : ''}`;
      pinBtn.dataset.wsPin = item.id;
      pinBtn.dataset.wsTitle = item.title;
      pinBtn.setAttribute('aria-pressed', String(isPinned));
      pinBtn.setAttribute('aria-label', `${isPinned ? 'Unpin' : 'Pin'} workspace ${item.title}`);
      pinBtn.title = isPinned ? 'Unpin from Quick Switcher' : 'Pin to Quick Switcher';
      pinBtn.appendChild(createSvgSpriteIcon('#ico-pin', 12));
      actionsSpan.appendChild(pinBtn);
    }
    if (canForkRow) {
      const forkBtn = document.createElement('button');
      forkBtn.type = 'button';
      forkBtn.className = 'ws-pop-icon-btn';
      forkBtn.dataset.wsFork = item.id;
      forkBtn.dataset.wsTitle = item.title;
      forkBtn.setAttribute('aria-label', `Fork ${item.title} into My Workspaces`);
      forkBtn.title = 'Fork writable copy into My Workspaces';
      forkBtn.appendChild(createSvgSpriteIcon('#ico-fork', 12));
      actionsSpan.appendChild(forkBtn);
    }
    if (itemWritable) {
      const renBtn = document.createElement('button');
      renBtn.type = 'button';
      renBtn.className = 'ws-pop-icon-btn';
      renBtn.dataset.wsRename = item.id;
      renBtn.dataset.wsTitle = item.title;
      renBtn.setAttribute('aria-label', `Rename workspace ${item.title}`);
      renBtn.title = 'Rename workspace';
      renBtn.appendChild(createSvgSpriteIcon('#ico-edit', 12));
      actionsSpan.appendChild(renBtn);
    }
    if (canDelete) {
      const delBtn = document.createElement('button');
      delBtn.type = 'button';
      delBtn.className = 'ws-pop-icon-btn is-danger';
      delBtn.dataset.wsDel = item.id;
      delBtn.dataset.wsTitle = item.title;
      delBtn.setAttribute('aria-label', `Delete workspace ${item.title}`);
      delBtn.title = 'Delete workspace';
      delBtn.appendChild(createSvgSpriteIcon('#ico-trash', 13));
      actionsSpan.appendChild(delBtn);
    }
    li.appendChild(actionsSpan);
  }
  return li;
}

function renderWorkspacePopoverLists() {
  if (!workspaceListEl) return;

  const pinnedItems = ws.pinnedWorkspaces || [];
  const recentItems = ws.recentWorkspaces || [];
  const sampleItems = ws.sampleWorkspaces || [];

  if (wsPinnedSection && wsPinnedListEl) {
    wsPinnedSection.hidden = pinnedItems.length === 0;
    wsPinnedListEl.replaceChildren(
      ...pinnedItems.map((item, idx) =>
        buildWorkspaceListItemEl(item, {
          section: 'pinned',
          pinIndex: idx,
          pinCount: pinnedItems.length,
        }),
      ),
    );
  }

  if (wsOwnedSection) wsOwnedSection.hidden = recentItems.length === 0;
  if (wsOwnedKicker) wsOwnedKicker.hidden = recentItems.length === 0;
  workspaceListEl.replaceChildren(
    ...recentItems.map((item) => buildWorkspaceListItemEl(item, { section: 'recent' })),
  );

  if (wsSamplesSection && wsSamplesListEl) {
    wsSamplesSection.hidden = !ws.session.canExecute || sampleItems.length === 0;
    wsSamplesListEl.replaceChildren(
      ...sampleItems.map((item) => buildWorkspaceListItemEl(item, { section: 'samples' })),
    );
  }

  if (wsBrowseSection) {
    const canBrowse = Boolean(ws.session.canExecute && (ws.session.canPersist || sampleItems.length > 0));
    wsBrowseSection.hidden = !canBrowse;
    if (canBrowse) {
      const showPortal = Boolean(
        ws.isSharedAuthMode &&
        ws.session.authenticated &&
        ws.session.allowPublicListing !== false,
      );
      if (btnWsBrowseAllLabel) {
        btnWsBrowseAllLabel.textContent = showPortal
          ? 'Search & Server Portal…'
          : 'Search All Workspaces…';
      }
      if (wsBrowseCountBadge) {
        if (showPortal) {
          wsBrowseCountBadge.textContent = `${ws.ownedTotal} mine · ${ws.portalTotal} shared`;
          wsBrowseCountBadge.hidden = false;
        } else if (ws.session.canPersist) {
          wsBrowseCountBadge.textContent = `${ws.ownedTotal}`;
          wsBrowseCountBadge.hidden = false;
        } else {
          wsBrowseCountBadge.textContent = '';
          wsBrowseCountBadge.hidden = true;
        }
      }
    }
  }
}

function renderFileExplorerTree() {
  if (!fileTreeNav) return;
  const root = buildFolderTree(ws.fileList);
  const wsProblems = collectWorkspaceProblems({
    filesMap: ws.current.files,
    activePath: ws.current.activePath,
    activeSource: leanEditor?.value,
    activeForest: state.forest,
  });

  const renderNode = (folderNode) => {
    let html = '';
    for (const sub of folderNode.folders.values()) {
      const isOpen = !ws.collapsedFolders.has(sub.path);
      html += `
        <details class="tree-folder" data-folder-path="${escapeHTML(sub.path)}" ${isOpen ? 'open' : ''}>
          <summary class="tree-folder-summary">
            <svg class="ui-icon tree-folder-chevron" width="11" height="11" aria-hidden="true"><use href="#ico-chevron"></use></svg>
            <svg class="ui-icon" width="15" height="15" aria-hidden="true"><use href="#ico-folder"></use></svg>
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
        const modName = pathToModuleName(rec.path);
        const dirtyDot = rec.dirty ? `<span class="file-dirty-dot" aria-label="Unsaved changes"></span>` : '';
        const pSummary = wsProblems.byFile.get(rec.path);
        let problemPill = '';
        if (pSummary?.errorCount > 0) {
          problemPill = `<span class="file-problem-pill" data-tone="error" title="${pSummary.errorCount} verification ${pSummary.errorCount === 1 ? 'error' : 'errors'}">!${pSummary.errorCount}</span>`;
        } else if (pSummary?.holeCount > 0) {
          problemPill = `<span class="file-problem-pill" data-tone="open" title="${pSummary.holeCount} open proof ${pSummary.holeCount === 1 ? 'goal' : 'goals'}">◦${pSummary.holeCount}</span>`;
        }
        const gitBadge = gitCtl?.getFileBadge(rec.path);
        const gitPill = gitBadge
          ? `<span class="git-status-pill" data-tone="${escapeHTML(gitBadge.tone)}" title="Git: ${escapeHTML(gitBadge.label)}">${escapeHTML(gitBadge.code)}</span>`
          : '';
        const rowActions = ws.canWriteCurrent
          ? `<span class="file-row-actions">
              <button type="button" class="file-row-btn" data-file-rename="${escapeHTML(rec.path)}" aria-label="Rename ${escapeHTML(rec.path)}" title="Rename">
                <svg class="ui-icon" width="13" height="13" aria-hidden="true"><use href="#ico-edit"></use></svg>
              </button>
              <button type="button" class="file-row-btn is-danger" data-file-delete="${escapeHTML(rec.path)}" aria-label="Delete ${escapeHTML(rec.path)}" title="Delete">
                <svg class="ui-icon" width="13" height="13" aria-hidden="true"><use href="#ico-trash"></use></svg>
              </button>
            </span>`
          : '';
        html += `
          <li class="file-tree-row">
            <button
              type="button"
              class="file-tree-item"
              data-file-path="${escapeHTML(rec.path)}"
              aria-current="${isCurrent ? 'true' : 'false'}"
              title="${escapeHTML(rec.path)} (module ${escapeHTML(modName)})"
            >
              <svg class="ui-icon" width="15" height="15" aria-hidden="true"><use href="#ico-file"></use></svg>
              <span class="file-tree-name">${escapeHTML(baseName)}</span>
              ${problemPill}
              ${gitPill}
              ${dirtyDot}
            </button>
            ${rowActions}
          </li>
        `;
      }
      html += `</ul>`;
    }
    return html;
  };

  fileTreeNav.innerHTML = renderNode(root);
}

function hasFileTransfer(dt) {
  if (!dt) return false;
  if (dt.files?.length > 0) return true;
  return Array.from(dt.types || []).includes('Files');
}

function wireFileExplorerAndCloudMenu() {
  wirePopoverFallback(btnProverMenu, proverPopover, {
    align: 'start',
    placement: 'below',
    gap: 6,
    fallbackWidth: 288,
  });

  wirePopoverFallback(btnWorkspaceMenu, workspacePopover, {
    align: 'start',
    placement: 'below',
    gap: 6,
    fallbackWidth: 320,
  });

  layoutSwitch?.addEventListener('click', (e) => {
    if (e.detail > 0) recordVtPointerEvent(e);
    toggleLayoutMode();
  });

  layoutSwitch?.addEventListener('keydown', (e) => {
    if (e.key === 'ArrowRight' || e.key === 'ArrowLeft') {
      e.preventDefault();
      if (e.key === 'ArrowRight') {
        selectLayoutMode('code');
        btnLayoutCode?.focus();
      } else {
        selectLayoutMode('board');
        btnLayoutBoard?.focus();
      }
    }
  });

  btnFullscreen?.addEventListener('click', () => {
    toggleFullscreenMode();
  });

  syncPaneLayoutControls();

  wsRenameForm?.addEventListener('submit', async (e) => {
    e.preventDefault();
    const nextTitle = wsRenameInput?.value.trim() || '';
    if (!nextTitle || !pendingWsRenameId) return;
    const targetId = pendingWsRenameId;
    closeWorkspaceRenameForm();
    try {
      await ws.renameWorkspace(nextTitle, targetId);
      announceStatus(`Renamed workspace to ${nextTitle}`);
    } catch (err) {
      announceStatus(err.message);
    }
  });

  document.getElementById('ws-rename-cancel')?.addEventListener('click', () => {
    closeWorkspaceRenameForm();
  });

  wsRenameInput?.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && !isImeComposingEvent(e)) {
      e.preventDefault();
      e.stopPropagation();
      closeWorkspaceRenameForm();
    }
  });

  workspacePopover?.addEventListener('toggle', () => {
    closeWorkspaceRenameForm();
  });

  workspacePopover?.addEventListener('click', async (e) => {
    const movePinBtn = e.target.closest('[data-ws-pin-move]');
    if (movePinBtn) {
      e.stopPropagation();
      const id = movePinBtn.dataset.wsPinMove;
      const delta = Number(movePinBtn.dataset.wsPinDelta || 0);
      if (!id || !delta) return;
      try {
        await ws.movePin(id, delta);
      } catch (err) {
        announceStatus(`Failed to reorder pinned workspace: ${err.message}`);
      }
      return;
    }

    const pinRowBtn = e.target.closest('[data-ws-pin]');
    if (pinRowBtn) {
      e.stopPropagation();
      const id = pinRowBtn.dataset.wsPin;
      const title = pinRowBtn.dataset.wsTitle || id;
      if (!id) return;
      try {
        const pinned = await ws.togglePin(id);
        announceStatus(
          pinned
            ? `Pinned "${title}" to Quick Switcher`
            : `Unpinned "${title}" from Quick Switcher`,
        );
      } catch (err) {
        announceStatus(`Pin update failed: ${err.message}`);
      }
      return;
    }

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
      if (!id) return;
      try {
        const opened = await openWorkspaceWithDraftGuard(id);
        if (opened) {
          announceStatus(`Opened workspace ${ws.current.title}`);
        }
      } catch (err) {
        reportClientError(err);
      }
      return;
    }

    const forkRowBtn = e.target.closest('[data-ws-fork]');
    if (forkRowBtn) {
      e.stopPropagation();
      const id = forkRowBtn.dataset.wsFork;
      closeWorkspaceRenameForm();
      hidePopoverSafe(workspacePopover);
      await forkWorkspaceWithDraftGuard(id);
      return;
    }

    const delBtn = e.target.closest('[data-ws-del]');
    if (delBtn) {
      const id = delBtn.dataset.wsDel;
      const title = delBtn.dataset.wsTitle || id;
      hidePopoverSafe(workspacePopover);
      await confirmAndDeleteWorkspace(id, title);
      return;
    }
  });

  btnWsNewBlank?.addEventListener('click', async () => {
    if (!ws.session.canPersist) {
      closeWorkspaceRenameForm();
      hidePopoverSafe(workspacePopover);
      if (!ws.canWriteCurrent && ws.hasUnsavedPlaygroundEdits()) {
        const ok = await askConfirmation({
          title: 'Discard Unsaved Playground Draft?',
          desc: `Starting a new scratch buffer will discard your unsaved browser edits in "${ws.current.title}".`,
          note: 'Use Export (.zip / .lean) first if you want to keep a copy.',
          confirmLabel: 'Discard & Reset',
        });
        if (!ok) return;
      }
      try {
        await ws.openLocalScratchWorkspace({ title: 'Scratch Playground' });
        syncBrowserWorkspaceQueryParam();
        announceStatus('Opened clean Playground scratch buffer');
      } catch (err) {
        announceStatus(err.message);
      }
      return;
    }
    const snap = await ws.createWorkspace({
      title: 'Untitled Proof',
    }).catch((err) => {
      reportClientError(err);
      return null;
    });
    if (snap) {
      announceStatus(`Created blank workspace ${snap.title}`);
      openWorkspaceRenameForm(snap.id, snap.title);
    }
  });

  proverPopover?.addEventListener('toggle', (e) => {
    if (e.newState === 'open') {
      dismissEnvSwitchCallout({ restoreFocus: false });
    } else if (e.newState === 'closed') {
      renderActionableErrorBanner(proverPopNote, '');
    }
  });

  workspacePopover?.addEventListener('toggle', (e) => {
    if (e.newState === 'open') {
      dismissEnvSwitchCallout({ restoreFocus: false });
    }
  });

  proverEnvList?.addEventListener('click', async (e) => {
    const item = e.target.closest('[data-prover-env]');
    if (!item || item.disabled) return;
    const nextEnvId = item.dataset.proverEnv || '';
    if (!nextEnvId) return;
    const candidateEnv = ws.getEnvironmentById(nextEnvId);
    if (candidateEnv?.restricted) {
      const restrictionMsg =
        (typeof candidateEnv.restrictionMessage === 'string' && candidateEnv.restrictionMessage.trim()) ||
        `${describeProverEnvironmentDisplay(candidateEnv).label} is restricted for this session.`;
      const res = extensionHost?.emit('environment:restricted', { environment: candidateEnv });
      if (res?.handled) {
        hidePopoverSafe(proverPopover);
        return;
      }
      const loginUrl = !ws.session.authenticated ? (ws.session.authLoginUrl || '') : '';
      renderActionableErrorBanner(
        proverPopNote,
        loginUrl
          ? {
              message: restrictionMsg,
              actionLabel: 'Sign in',
              actionUrl: loginUrl,
              actionExternal: false,
            }
          : restrictionMsg,
        { onBeforeNavigate: prepareForSignInNav },
      );
      announceStatus(restrictionMsg);
      return;
    }
    renderActionableErrorBanner(proverPopNote, '');
    hidePopoverSafe(proverPopover);
    try {
      const changed = await ws.setEnvironment(nextEnvId);
      syncEngineBadge(state.forest || {});
      if (changed === null) return;
      const chosen = ws.getEnvironmentById(nextEnvId) || ws.resolveEffectiveEnvironment();
      const label = chosen ? describeProverEnvironmentDisplay(chosen).label : nextEnvId;
      announceStatus(`Switched prover environment to ${label}`);
    } catch (err) {
      reportClientError(err, 'Failed to switch environment');
      syncEngineBadge(state.forest || {});
    }
  });

  const handleForkCurrent = async () => {
    hidePopoverSafe(workspacePopover);
    const wasLocalScratch = !ws.current.id && !ws.current.github;
    try {
      const forked = await ws.forkCurrentWorkspace();
      syncBrowserWorkspaceQueryParam();
      announceStatus(
        wasLocalScratch
          ? `Saved workspace "${forked.title}"`
          : `Forked workspace "${forked.title}"`,
      );
    } catch (err) {
      reportClientError(err, `${wasLocalScratch ? 'Save' : 'Fork'} failed`);
    }
  };
  btnStageFork?.addEventListener('click', handleForkCurrent);
  btnWsPopFork?.addEventListener('click', handleForkCurrent);

  btnWsOpenGithub?.addEventListener('click', () => {
    openGitHubDialog();
  });
  document.getElementById('btn-github-open-cancel')?.addEventListener('click', () => {
    githubOpenDialog?.close();
  });
  githubOpenForm?.addEventListener('submit', async (e) => {
    e.preventDefault();
    const repo = githubOpenRepoInput?.value.trim() || '';
    const ref = githubOpenRefInput?.value.trim() || '';
    const dir = githubOpenDirInput?.value.trim() || '';
    if (!repo) {
      githubOpenRepoInput?.focus();
      return;
    }
    renderActionableErrorBanner(githubOpenError, '');
    if (btnGithubOpenSubmit) btnGithubOpenSubmit.disabled = true;
    try {
      const snap = await openGitHubRepoWithDraftGuard({ repo, ref, dir });
      if (snap) {
        githubOpenDialog?.close();
        announceStatus(`Opened public GitHub repository ${snap.title}`);
      }
    } catch (err) {
      renderActionableErrorBanner(githubOpenError, err, { onBeforeNavigate: prepareForSignInNav });
    } finally {
      if (btnGithubOpenSubmit) btnGithubOpenSubmit.disabled = false;
    }
  });

  btnSessionGitCreds?.addEventListener('click', () => {
    hidePopoverSafe(sessionPopover);
    gitCtl?.openSettingsDialog();
  });
  sessionActionLink?.addEventListener('click', () => {
    hidePopoverSafe(sessionPopover);
    if (ws.session.authenticated) {
      // Clear browser-side draft & last workspace ID on sign-out to protect shared lab machines.
      ws.prepareForSignOut();
      try {
        localStorage.removeItem(STORAGE_KEYS.lastWorkspaceId);
        sessionStorage.removeItem(STORAGE_KEYS.pendingGitHubNav);
      } catch {}
    } else {
      prepareForSignInNav();
    }
  });
  const handleToggleCurrentPin = async () => {
    if (!ws.current.id || !ws.session.canPersist) return;
    try {
      const pinned = await ws.togglePin(ws.current.id);
      announceStatus(
        pinned
          ? `Pinned "${ws.current.title}" to Quick Switcher`
          : `Unpinned "${ws.current.title}" from Quick Switcher`,
      );
    } catch (err) {
      announceStatus(`Pin update failed: ${err.message}`);
    }
  };
  btnWsPopPin?.addEventListener('click', handleToggleCurrentPin);
  btnWsOwnerPin?.addEventListener('click', handleToggleCurrentPin);

  const openWorkspaceDashboard = (preferredTab = '') => {
    closeWorkspaceRenameForm();
    hidePopoverSafe(workspacePopover);
    dashboardCtl?.open(preferredTab);
  };
  btnWsBrowseAll?.addEventListener('click', () => {
    const showPortal = Boolean(
      ws.isSharedAuthMode &&
      ws.session.authenticated &&
      ws.session.allowPublicListing !== false &&
      ws.portalTotal > 0,
    );
    openWorkspaceDashboard(showPortal ? 'portal' : 'mine');
  });

  btnStageSignin?.addEventListener('click', prepareForSignInNav);
  btnWsPopSignin?.addEventListener('click', prepareForSignInNav);

  for (const radio of wsVisRadios) {
    radio.addEventListener('change', async () => {
      if (!radio.checked) return;
      const nextVis = radio.value;
      try {
        await ws.setVisibility(nextVis);
        syncBrowserWorkspaceQueryParam();
        announceStatus(
          nextVis === 'public'
            ? 'Public Link enabled — listed in Server Portal and viewable read-only via link without sign-in'
            : nextVis === 'members'
              ? 'Shared with Members — listed in Server Portal for signed-in users'
              : 'Sharing disabled — workspace is private',
        );
      } catch (err) {
        const curVis = ws.current.visibility || 'private';
        for (const r of wsVisRadios) {
          r.checked = r.value === curVis;
        }
        reportClientError(err, 'Visibility update failed');
      }
    });
  }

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

  btnExplorerNewFile?.addEventListener('click', () => {
    const activeDir = ws.current.activePath.includes('/')
      ? ws.current.activePath.slice(0, ws.current.activePath.lastIndexOf('/') + 1)
      : '';
    const ext = activeWorkspaceProfile().extensions?.[0] || '.lean';
    openExplorerInlineForm('new-file', { initialValue: `${activeDir}Lemma${ext}` });
  });

  btnExplorerImport?.addEventListener('click', () => {
    wsAddFilesInput.value = '';
    wsAddFilesInput.click();
  });

  document.getElementById('explorer-inline-cancel')?.addEventListener('click', () => {
    closeExplorerInlineForm();
  });

  explorerInlineInput?.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && !isImeComposingEvent(e)) {
      e.preventDefault();
      closeExplorerInlineForm();
    }
  });

  explorerInlineForm?.addEventListener('submit', async (e) => {
    e.preventDefault();
    if (!explorerFormMode) return;
    const rawVal = explorerInlineInput.value.trim();
    renderActionableErrorBanner(explorerInlineError, '');
    explorerInlineSubmit.disabled = true;

    try {
      if (explorerFormMode.op === 'new-file') {
        const created = await ws.createFile(rawVal);
        closeExplorerInlineForm();
        announceStatus(`Created ${created}`);
      } else if (explorerFormMode.op === 'rename-file') {
        const renamed = await ws.renameEntry(explorerFormMode.oldPath, rawVal);
        closeExplorerInlineForm();
        const impCount = ws.lastRenameImportUpdateCount || 0;
        announceStatus(
          impCount > 0
            ? `Renamed to ${renamed} (updated imports in ${impCount} ${impCount === 1 ? 'file' : 'files'})`
            : `Renamed to ${renamed}`,
        );
      }
    } catch (err) {
      renderActionableErrorBanner(explorerInlineError, err, { onBeforeNavigate: prepareForSignInNav });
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
          ? `Delete "${targetPath}" and reset this workspace to a fresh Main${activeWorkspaceProfile().extensions?.[0] || '.lean'} file?`
          : `Remove "${targetPath}" from workspace "${ws.current.title}" on the server?`,
        confirmLabel: 'Delete File',
      });
      if (ok) {
        try {
          await ws.deleteEntry(targetPath);
          announceStatus(`Deleted ${targetPath}`);
        } catch (err) {
          announceStatus(err.message);
        }
      }
      return;
    }

    const fileBtn = e.target.closest('[data-file-path]');
    if (fileBtn) {
      const targetPath = fileBtn.dataset.filePath;
      if (targetPath && targetPath !== ws.current.activePath) {
        codeNav?.recordJumpOrigin();
      }
      await ws.switchFile(targetPath).catch((err) => announceStatus(err.message));
    }
  });

  // Drag & drop directly onto Left File Explorer adds/merges into current workspace
  fileDrawer?.addEventListener('dragover', (e) => {
    if (hasFileTransfer(e.dataTransfer)) {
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
    if (!hasFileTransfer(e.dataTransfer)) return;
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
  if (!state.forest) return Boolean(ws.activeFile);
  return normalizeSourceForHashCheck(leanEditor.value) !== normalizeSourceForHashCheck(state.forest.source);
}

function syncBoardStaleState() {
  const stale = isBoardStale();
  if (state.ui.boardStale === stale) return;
  state.ui.boardStale = stale;
  syncCloudTopbarUI();
  if (state.ui.selectedNodeId) {
    const curNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
    if (curNode) renderInspector(curNode);
  }
  notifyExtensionSelectionChanged();
}

const STAGE_LOADING_REVEAL_DELAY_MS = 160;
const STAGE_REVERIFY_REVEAL_DELAY_MS = 1500;
const STAGE_LOADING_ELAPSED_START_MS = 2000;
const STAGE_LOADING_SLOW_HINT_MS = 4000;
let stageLoadingRevealTimer = 0;
let stageLoadingTickTimer = 0;
let stageLoadingStartedAt = 0;
let stageLoadingBaseLabel = '';

function clearStageLoadingTimers() {
  if (stageLoadingRevealTimer) {
    clearTimeout(stageLoadingRevealTimer);
    stageLoadingRevealTimer = 0;
  }
  if (stageLoadingTickTimer) {
    clearInterval(stageLoadingTickTimer);
    stageLoadingTickTimer = 0;
  }
}

function syncElaborateButtonProgressLabel(elapsedMs = 0) {
  const btnElaborate = document.getElementById('btn-elaborate');
  const btnLabel = document.getElementById('btn-elaborate-label');
  if (!btnLabel) return;
  const isBusy = Boolean(btnElaborate?.classList.contains('is-busy'));
  const sec = Math.floor(elapsedMs / 1000);
  const nextText = isBusy && elapsedMs >= STAGE_LOADING_ELAPSED_START_MS && sec >= 2
    ? `Elaborate (${sec}s)`
    : 'Elaborate';
  if (btnLabel.textContent !== nextText) {
    btnLabel.textContent = nextText;
  }
}

function formatStageLoadingLabel(baseLabel, elapsedMs) {
  const effectiveBase = elapsedMs >= STAGE_LOADING_SLOW_HINT_MS
    ? `Waiting for ${activeWorkspaceProfile().displayName} kernel…`
    : (baseLabel || 'Verifying proof…');
  const sec = Math.floor(elapsedMs / 1000);
  if (elapsedMs >= STAGE_LOADING_ELAPSED_START_MS && sec >= 2) {
    return `${effectiveBase} (${sec}s)`;
  }
  return effectiveBase;
}

function renderStageLoadingTick() {
  if (!stageEmptyStatus || stageEmptyStatus.dataset.mode !== 'loading' || !stageLoadingStartedAt) {
    clearStageLoadingTimers();
    syncElaborateButtonProgressLabel(0);
    return;
  }
  const elapsedMs = Math.max(0, performance.now() - stageLoadingStartedAt);
  if (state.scene !== null) {
    stageEmptyStatus.dataset.placement = 'floating';
  } else {
    delete stageEmptyStatus.dataset.placement;
  }
  if (stageStatusLabel) {
    stageStatusLabel.textContent = formatStageLoadingLabel(stageLoadingBaseLabel, elapsedMs);
  }
  syncElaborateButtonProgressLabel(elapsedMs);
}

function setStageEmptyStatus(mode, label = '', { resetTimer = false } = {}) {
  clearStageLoadingTimers();
  if (!stageEmptyStatus) return;

  if (mode === 'hidden') {
    stageLoadingStartedAt = 0;
    stageLoadingBaseLabel = '';
    delete stageEmptyStatus.dataset.placement;
    stageEmptyStatus.hidden = true;
    syncElaborateButtonProgressLabel(0);
    return;
  }

  if (mode === 'unverified') {
    stageLoadingStartedAt = 0;
    stageLoadingBaseLabel = '';
    syncElaborateButtonProgressLabel(0);
    if (state.scene !== null) {
      delete stageEmptyStatus.dataset.placement;
      stageEmptyStatus.hidden = true;
      return;
    }
    delete stageEmptyStatus.dataset.placement;
    stageEmptyStatus.dataset.mode = 'unverified';
    if (stageStatusSpinner) stageStatusSpinner.hidden = true;
    if (stageStatusLabel) stageStatusLabel.textContent = label || 'Verification pending';
    if (btnStageRetryElaborate) btnStageRetryElaborate.hidden = false;
    stageEmptyStatus.hidden = false;
    return;
  }

  const now = performance.now();
  if (resetTimer || !stageLoadingStartedAt) {
    stageLoadingStartedAt = now;
  }
  stageLoadingBaseLabel = label || 'Verifying proof…';
  const elapsedMs = Math.max(0, now - stageLoadingStartedAt);
  const hasExistingScene = state.scene !== null;
  const revealThresholdMs = hasExistingScene
    ? STAGE_REVERIFY_REVEAL_DELAY_MS
    : STAGE_LOADING_REVEAL_DELAY_MS;

  stageEmptyStatus.dataset.mode = 'loading';
  if (hasExistingScene) {
    stageEmptyStatus.dataset.placement = 'floating';
  } else {
    delete stageEmptyStatus.dataset.placement;
  }
  if (stageStatusSpinner) stageStatusSpinner.hidden = false;
  if (btnStageRetryElaborate) btnStageRetryElaborate.hidden = true;
  if (stageStatusLabel) {
    stageStatusLabel.textContent = formatStageLoadingLabel(stageLoadingBaseLabel, elapsedMs);
  }
  syncElaborateButtonProgressLabel(elapsedMs);

  const revealWaitMs = Math.max(0, revealThresholdMs - elapsedMs);
  if (revealWaitMs === 0) {
    stageEmptyStatus.hidden = false;
  } else if (hasExistingScene || stageEmptyStatus.hidden) {
    stageEmptyStatus.hidden = true;
    stageLoadingRevealTimer = window.setTimeout(() => {
      stageLoadingRevealTimer = 0;
      if (stageEmptyStatus.dataset.mode === 'loading') {
        renderStageLoadingTick();
        stageEmptyStatus.hidden = false;
      }
    }, revealWaitMs);
  }

  stageLoadingTickTimer = window.setInterval(renderStageLoadingTick, 1000);
}

function resolveActiveProverEnvironment(forestLike = state.forest) {
  const fname = forestLike?.filename || ws.current.activePath || '';
  if (forestLike?.environmentId) {
    const byId = ws.getEnvironmentById(forestLike.environmentId);
    if (byId) return byId;
  }
  return ws.resolveEffectiveEnvironment(fname);
}

function canMutateCurrentEnvironment() {
  if (!ws.session.canExecute) return false;
  if (state.forest?.engineMode === 'no-kernel') return false;
  const env = resolveActiveProverEnvironment(state.forest);
  if (env?.restricted) return false;
  if (env && env.capabilities && env.capabilities.mutate === false) {
    return false;
  }
  return true;
}

function syncBoardMutationControls() {
  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();
  const activeEnv = resolveActiveProverEnvironment(state.forest);
  if (btnNewTheorem) {
    btnNewTheorem.disabled = !canMut;
    btnNewTheorem.title = !canExec
      ? 'Sign in to add or edit theorems'
      : canMut
        ? ''
        : activeEnv?.restricted
          ? (activeEnv.restrictionMessage || 'Selected prover environment is restricted')
          : 'Interactive whiteboard proof construction is not supported by this prover environment';
  }
  if (btnAddNote) {
    btnAddNote.disabled = !canExec;
    btnAddNote.title = canExec
      ? `Add comment note (${SHORTCUTS.note})`
      : 'Sign in to add whiteboard notes';
  }
}

function hasEnvIdToken(id, token) {
  return String(id || '')
    .toLowerCase()
    .split(/[^a-z0-9]+/)
    .includes(token);
}

function isMathlibEnvironment(env) {
  return hasEnvIdToken(env?.id, 'mathlib');
}

function describeProverEnvironmentDisplay(env, { includeProofOnlySuffix = false, fallbackVersion = '' } = {}) {
  const baseLabel = formatCleanProverName(env, fallbackVersion);
  if (!env?.displayName && !env?.engineVersion && !fallbackVersion && !env?.language) {
    return { label: baseLabel, tone: '' };
  }
  if (isMathlibEnvironment(env)) {
    return {
      label: `${baseLabel} · Mathlib`,
      tone: 'violet',
    };
  }
  if (
    (env?.executionPolicy === 'unrestricted' && (!env?.language || env.language === 'lean4')) ||
    hasEnvIdToken(env?.id, 'full')
  ) {
    return {
      label: `${baseLabel} · Full`,
      tone: 'amber',
    };
  }
  return {
    label: includeProofOnlySuffix ? `${baseLabel} · Proof-Only` : baseLabel,
    tone: '',
  };
}

function describeEnvironmentPolicyBadge(env, { canExecute = true, missingSelected = false, engineMode = '' } = {}) {
  if (!canExecute) {
    return { label: 'LOCKED', tone: 'amber', dotTone: 'warn' };
  }
  if (missingSelected) {
    return { label: 'UNAVAILABLE', tone: 'danger', dotTone: 'offline' };
  }
  if (!env) {
    if (engineMode === 'lean4-kernel') {
      return { label: 'FULL', tone: 'amber', dotTone: 'warn' };
    }
    if (engineMode === 'lean4-proof-only') {
      return { label: 'PROOF-ONLY', tone: 'mint', dotTone: '' };
    }
    return { label: 'SOURCE-ONLY', tone: 'neutral', dotTone: 'pending' };
  }
  if (env.restricted) {
    const badgeLabel =
      (typeof env.restrictionBadge === 'string' && env.restrictionBadge.trim()) || 'RESTRICTED';
    return { label: badgeLabel, tone: 'amber', dotTone: 'warn' };
  }
  if (env.available === false || engineMode === 'no-kernel') {
    return { label: 'OFFLINE', tone: 'danger', dotTone: 'offline' };
  }
  if (isMathlibEnvironment(env)) {
    return { label: 'MATHLIB', tone: 'violet', dotTone: 'violet' };
  }
  if (env.executionPolicy === 'unrestricted') {
    return { label: 'FULL', tone: 'amber', dotTone: 'warn' };
  }
  return { label: 'PROOF-ONLY', tone: 'mint', dotTone: '' };
}

function formatCleanProverName(env, fallbackVersion = '') {
  const normalizeVer = (raw) => {
    const cleaned = String(raw || '').trim();
    if (!cleaned) return '';
    const m = cleaned.match(/version\s+([0-9]+\.[0-9]+(?:\.[0-9]+)?(?:-[A-Za-z0-9.]+)?)/i);
    if (m) return `Lean ${m[1]}`;
    return cleaned;
  };
  const fromDisp = normalizeVer(env?.displayName);
  if (fromDisp) return fromDisp;
  const fromVer = normalizeVer(fallbackVersion || env?.engineVersion);
  if (fromVer) return fromVer;
  if (env?.language === 'lean4') return 'Lean 4';
  return String(env?.id || '').trim() || 'Prover';
}

function syncProverPopoverUI(forestLike = null) {
  const canExecute = ws.session.canExecute !== false;
  const envs = ws.session.environments || [];
  const curEnvId = ws.current.environmentId || '';
  const hasMissingSelectedEnv = Boolean(curEnvId && !envs.some((e) => e.id === curEnvId));
  const hasProverSlot = Boolean(extensionHost?.isSlotMounted('prover:footer'));
  const showEnvPicker = canExecute && (envs.length > 1 || hasMissingSelectedEnv || hasProverSlot);

  if (!showEnvPicker) {
    hidePopoverSafe(proverPopover);
  }
  if (proverStatusStatic) {
    proverStatusStatic.hidden = showEnvPicker;
  }
  if (btnProverMenu) {
    btnProverMenu.hidden = !showEnvPicker;
  }
  refreshEnvCalloutPosition();

  const activeFilename = forestLike?.filename || state.forest?.filename || ws.current.activePath || '';

  if (proverEnvList && showEnvPicker) {
    const effectiveEnv = hasMissingSelectedEnv
      ? null
      : ws.resolveEffectiveEnvironment(activeFilename);
    const activeEnvId = hasMissingSelectedEnv ? curEnvId : (effectiveEnv?.id || '');
    const rows = [];
    for (const env of envs) {
      const isCurrent = activeEnvId === env.id;
      const isRestricted = Boolean(env.restricted);
      const pol = describeEnvironmentPolicyBadge(env, { canExecute });
      const tagTone = pol.tone && pol.tone !== 'neutral' ? ` data-tone="${pol.tone}"` : '';
      const cleanName = isRestricted
        ? describeProverEnvironmentDisplay(env).label
        : formatCleanProverName(env);
      const restrictedAttrs = isRestricted
        ? ` data-restricted="true" aria-disabled="true"${env.restrictionMessage ? ` title="${escapeHTML(env.restrictionMessage)}"` : ''}`
        : '';
      rows.push(
        `<button type="button" class="prover-env-item" data-prover-env="${escapeHTML(env.id)}" data-tone="${pol.tone}" aria-current="${isCurrent ? 'true' : 'false'}"${restrictedAttrs}>` +
          `<span class="prover-env-name">${escapeHTML(cleanName)}</span>` +
          `<span class="prover-env-tag"${tagTone}>${escapeHTML(pol.label)}</span>` +
        `</button>`,
      );
    }
    if (hasMissingSelectedEnv) {
      rows.push(
        `<button type="button" class="prover-env-item" data-prover-env="${escapeHTML(curEnvId)}" data-tone="danger" aria-current="true">` +
          `<span class="prover-env-name">${escapeHTML(curEnvId)}</span>` +
          `<span class="prover-env-tag" data-tone="danger">UNAVAILABLE</span>` +
        `</button>`,
      );
    }
    proverEnvList.innerHTML = rows.join('');
  }
}

function syncEngineBadge({
  environmentId = '',
  engineMode = '',
  engineVersion = '',
  leanVersion = '',
  language = '',
  filename = '',
  canExecute = true,
} = {}) {
  if (!engineBadge) return;
  syncBoardMutationControls();
  syncProverPopoverUI({ environmentId, engineMode, engineVersion, leanVersion, language, filename });
  const curEnvId = ws.current.environmentId || '';
  const hasMissingSelectedEnv = Boolean(
    curEnvId &&
    Array.isArray(ws.session.environments) &&
    !ws.session.environments.some((e) => e.id === curEnvId),
  );
  const setDotTone = (tone) => {
    for (const dot of [engineStatusDot, proverBtnDot]) {
      if (!dot) continue;
      if (tone) dot.dataset.tone = tone;
      else delete dot.dataset.tone;
    }
  };
  const setStatusLabels = (text, tip) => {
    const autoReason = String(ws.current.autoEnvironmentReason || '').trim();
    const fullTip = autoReason ? `${tip} · ${autoReason}` : tip;
    engineBadge.textContent = text;
    engineBadge.title = fullTip;
    if (proverStatusStatic) proverStatusStatic.title = fullTip;
    if (proverBtnLabel) proverBtnLabel.textContent = text;
    if (btnProverMenu) btnProverMenu.title = `${fullTip} · Click to switch environment`;
  };
  if (canExecute === false) {
    setStatusLabels('Auth Required', 'Sign in through the authentication proxy to run the prover kernel');
    setDotTone('warn');
    return;
  }
  if (hasMissingSelectedEnv) {
    setStatusLabels(`${curEnvId} (unavailable)`, `Prover environment "${curEnvId}" is unavailable on this server`);
    setDotTone('offline');
    return;
  }

  const matchedEnv = (environmentId && ws.getEnvironmentById(environmentId)) || resolveActiveProverEnvironment({ environmentId, filename }) || null;
  const pol = describeEnvironmentPolicyBadge(matchedEnv, { canExecute, engineMode });
  const ver = leanVersion || engineVersion || matchedEnv?.engineVersion || '';
  const hasActiveKernel =
    (matchedEnv && matchedEnv.available !== false && engineMode !== 'no-kernel') ||
    Boolean(engineMode && engineMode !== 'no-kernel');

  if (hasActiveKernel) {
    const baseName = formatCleanProverName(matchedEnv, ver);
    const isMathlib = pol.label === 'MATHLIB';
    const isFull = pol.label === 'FULL';
    const topbarText = matchedEnv
      ? describeProverEnvironmentDisplay(matchedEnv, { fallbackVersion: ver }).label
      : (isFull ? `${baseName} · Full` : baseName);
    if (matchedEnv?.restricted) {
      setStatusLabels(topbarText, matchedEnv.restrictionMessage || `${topbarText} (restricted)`);
      setDotTone(pol.dotTone);
      return;
    }
    const modeDesc = isMathlib
      ? 'Mathlib full kernel mode'
      : isFull
        ? 'Full kernel mode'
        : 'Proof-only kernel mode';
    setStatusLabels(topbarText, `${topbarText} (${modeDesc})`);
    setDotTone(pol.dotTone);
    return;
  }

  if (language && language !== 'lean4') {
    const prof = resolveLanguageProfile({ language });
    setStatusLabels(`${prof.displayName} · Source Only`, 'No kernel worker configured for this language');
    setDotTone('pending');
  } else {
    setStatusLabels('No Prover Kernel', 'Prover toolchain not detected');
    setDotTone('offline');
  }
}

function resetUnrenderedBoardState({
  filename = 'Main.lean',
  source = '',
  boardStale = false,
  stageMode = 'hidden',
  stageLabel = '',
  resetStageTimer = false,
  openGoalBadge = '',
} = {}) {
  hideAllContextMenus();
  clearNoteSprings();
  clearBoardSelection();
  pendingSceneRebuild = false;
  pendingSceneGeometryOnly = true;
  pendingInspectorNodeId = null;
  state.zoomHoldUntil = 0;
  state.ui.zoomInteracting = false;
  state.forest = null;
  state.scene = null;
  sceneEpoch++;
  state.ui.selectedNodeId = null;
  state.ui.pendingParamAction = null;
  state.ui.boardStale = boardStale;
  notifyExtensionSelectionChanged();
  setStageEmptyStatus(stageMode, stageLabel, { resetTimer: resetStageTimer });

  sourceStudio.setForest(
    { filename, source, trees: [], diagnostics: [] },
    { filename, verifying: stageMode === 'loading' },
  );
  renderDiagnostics([]);
  syncToolbarState();

  inspRuleKind.textContent = '—';
  statNodes.textContent = '0';
  statParse.textContent = '—';
  statOpenGoals.textContent = openGoalBadge;
  statOpenGoals.hidden = !openGoalBadge;
}

function applyEmptyWorkspaceState() {
  resetUnrenderedBoardState({
    filename: 'Main.lean',
    source: '',
    boardStale: false,
    stageMode: 'hidden',
  });
  inspectorBody.innerHTML = '<p class="empty-hint">No workspace open. Create a workspace or import proof files from the top-left Workspaces menu.</p>';
  if (renderer.stageVisible) {
    renderSceneNow();
  }
}

function applyVerifyingSource(filename, source, { resetTimer = false } = {}) {
  const prof = resolveLanguageProfile({ filename });
  resetUnrenderedBoardState({
    filename,
    source,
    boardStale: true,
    stageMode: 'loading',
    stageLabel: 'Verifying proof…',
    resetStageTimer: resetTimer,
    openGoalBadge: 'VERIFYING',
  });
  inspectorBody.innerHTML = `<p class="empty-hint">Verifying proof in ${escapeHTML(prof.displayName)} kernel…</p>`;
  if (renderer.stageVisible) {
    renderSceneNow();
  }
}

function applyUnverifiedSource(filename, source, reason = '') {
  const isStaticReadonly = reason === 'static-readonly' || !ws.session.canExecute;
  resetUnrenderedBoardState({
    filename,
    source,
    boardStale: !isStaticReadonly,
    stageMode: 'unverified',
    stageLabel: isStaticReadonly ? 'Static read-only view' : (reason ? 'Verification skipped' : 'Verification pending'),
    openGoalBadge: isStaticReadonly ? 'READ-ONLY' : 'PENDING',
  });
  if (isStaticReadonly) {
    inspectorBody.innerHTML = `
      <div class="insp-empty-actions">
        <p class="empty-hint">Static read-only view — no pre-verified proof tree is cached for <code>${escapeHTML(filename)}</code>. Sign in to run the prover.</p>
      </div>
    `;
    if (renderer.stageVisible) {
      renderSceneNow();
    }
    return;
  }
  const detailText = reason
    ? `Verification skipped (${escapeHTML(reason)}) — press Elaborate (${SHORTCUTS.elaborate}) to verify.`
    : `Source modified — press Elaborate (${SHORTCUTS.elaborate}) to verify.`;
  inspectorBody.innerHTML = `
    <div class="insp-empty-actions">
      <p class="empty-hint">${detailText}</p>
      <button type="button" class="flat-btn compact" data-action="retry-elaborate">Elaborate</button>
    </div>
  `;
  if (renderer.stageVisible) {
    renderSceneNow();
  }
  if (reason) {
    announceStatus(`Opened ${filename}; verification skipped (${reason}) — press ${SHORTCUTS.elaborate} to retry`);
  }
}

function applyForest(forest, fitAfter = false, preferredNodeId = null) {
  hidePopoverSafe(nodeContextMenu);
  setStageEmptyStatus('hidden');
  const activeRec = ws.activeFile;
  if (activeRec?.pendingLayoutMigrations?.length > 0) {
    const { changed, remaining } = drainPendingLayoutMigrations(
      state.layout,
      activeRec.pendingLayoutMigrations,
      forest,
    );
    activeRec.pendingLayoutMigrations = remaining;
    if (changed) {
      activeRec.layout = normalizeLayout(state.layout);
      ws.scheduleLayoutAutoSave(state.layout);
    }
  }
  state.forest = forest;
  state.ui.pendingParamAction = null;
  state.ui.boardStale = false;
  clearNoteSprings();
  rebuildScene();

  syncDocumentTitle(forest);
  sourceStudio.setForest(forest, { filename: ws.activeFile?.path || forest.filename || '' });
  renderDiagnostics(forest.diagnostics || []);
  renderFileExplorerTree();

  const previewLeanLabel = document.getElementById('preview-lean-label');
  if (previewLeanLabel) {
    const prof = resolveLanguageProfile({ language: forest.language, filename: forest.filename });
    const ext = forest.fileExt || prof.extensions?.[0] || '.lean';
    previewLeanLabel.textContent = `Active ${prof.displayName} Source (${ext})`;
  }

  syncEngineBadge(forest);

  const openCount = forest.stats?.openGoals ?? 0;
  statNodes.textContent = String(forest.stats?.totalNodes ?? 0);
  const us = forest.parseTimeUs ?? 1;
  statParse.textContent = us >= 1000 ? `${(us / 1000).toFixed(1)} ms` : `${us} µs`;
  statOpenGoals.textContent = openCount > 0 ? `${openCount} OPEN` : '';
  statOpenGoals.hidden = openCount === 0;

  if (fitAfter) {
    fitForestToScreen(true);
  }

  const candidateId = preferredNodeId || state.ui.selectedNodeId;
  if (candidateId && state.scene?.nodesById.has(candidateId)) {
    selectNode(candidateId, false);
  } else if (forest.trees && forest.trees.length > 0) {
    selectNode(forest.trees[0].rootId, false);
  } else {
    state.ui.selectedNodeId = null;
    pendingInspectorNodeId = null;
    inspRuleKind.textContent = '—';
    inspectorBody.innerHTML = '<p class="empty-hint">No declarations found. Write a theorem in Source or press "New Theorem" (T) on the board.</p>';
    tutorialCtl?.notifyForestApplied();
    notifyExtensionSelectionChanged();
  }
}

let sceneEpoch = 0;
let noteSpringEpoch = 0;
let boardSelectionEpoch = 0;
let prevFoldPressed = null;
let prevFoldDisabled = null;
let prevArrangeDisabled = null;

function isPanModeActive() {
  return state.toolMode === 'pan' || state.spaceHeld;
}

function hasBoardSelection() {
  return state.ui.selectedTreeIds.size > 0 || state.ui.selectedNoteIds.size > 0;
}

function boardSelectionCount() {
  return state.ui.selectedTreeIds.size + state.ui.selectedNoteIds.size;
}

function setsEqual(a, b) {
  if (a.size !== b.size) return false;
  for (const v of a) {
    if (!b.has(v)) return false;
  }
  return true;
}

function setBoardSelection(nextTreeIds, nextNoteIds) {
  const sameTrees = setsEqual(state.ui.selectedTreeIds, nextTreeIds);
  const sameNotes = setsEqual(state.ui.selectedNoteIds, nextNoteIds);
  if (sameTrees && sameNotes) return false;
  state.ui.selectedTreeIds = new Set(nextTreeIds);
  state.ui.selectedNoteIds = new Set(nextNoteIds);
  boardSelectionEpoch++;
  return true;
}

function clearBoardSelection({ silent = true } = {}) {
  const had = hasBoardSelection();
  if (!had && !state.ui.activeMarquee) return false;
  state.ui.selectedTreeIds.clear();
  state.ui.selectedNoteIds.clear();
  state.ui.activeMarquee = null;
  boardSelectionEpoch++;
  if (had && !silent) {
    announceStatus('Cleared board selection');
  }
  return had;
}

function pruneStaleBoardSelection() {
  if (!hasBoardSelection()) return;
  let changed = false;
  const treesMap = state.scene?.treesById;
  const notesMap = state.scene?.notesById;
  for (const tid of state.ui.selectedTreeIds) {
    if (!treesMap?.has(tid)) {
      state.ui.selectedTreeIds.delete(tid);
      changed = true;
    }
  }
  for (const nid of state.ui.selectedNoteIds) {
    const sNt = notesMap?.get(nid);
    if (!sNt || sNt.resolvedAnchorId) {
      state.ui.selectedNoteIds.delete(nid);
      changed = true;
    }
  }
  if (changed) boardSelectionEpoch++;
}

function describeBoardSelection() {
  const tc = state.ui.selectedTreeIds.size;
  const nc = state.ui.selectedNoteIds.size;
  const parts = [];
  if (tc > 0) parts.push(`${tc} ${tc === 1 ? 'theorem' : 'theorems'}`);
  if (nc > 0) parts.push(`${nc} ${nc === 1 ? 'note' : 'notes'}`);
  return parts.length > 0 ? `Selected ${parts.join(' and ')}` : 'Cleared board selection';
}

function seedInspectedTreeIntoSelection(entity) {
  if (hasBoardSelection() || !state.ui.selectedNodeId) return false;
  const curNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
  if (curNode?.treeId && (entity.kind !== 'tree' || entity.treeId !== curNode.treeId)) {
    state.ui.selectedTreeIds.add(curNode.treeId);
    return true;
  }
  return false;
}

function ensureBoardEntitySelected(entity, { seedCurrentInspectedTree = true } = {}) {
  if (!entity) return false;
  let changed = seedCurrentInspectedTree ? seedInspectedTreeIntoSelection(entity) : false;
  if (entity.kind === 'tree' && entity.treeId && state.scene?.treesById?.has(entity.treeId)) {
    if (!state.ui.selectedTreeIds.has(entity.treeId)) {
      state.ui.selectedTreeIds.add(entity.treeId);
      changed = true;
    }
  } else if (entity.kind === 'note' && entity.noteId) {
    const sNt = state.scene?.notesById?.get(entity.noteId);
    if (sNt && !sNt.resolvedAnchorId && !state.ui.selectedNoteIds.has(entity.noteId)) {
      state.ui.selectedNoteIds.add(entity.noteId);
      changed = true;
    }
  }
  if (changed) boardSelectionEpoch++;
  return changed;
}

function toggleBoardEntitySelection(entity) {
  if (!entity) return;
  seedInspectedTreeIntoSelection(entity);
  if (entity.kind === 'tree' && entity.treeId) {
    if (state.ui.selectedTreeIds.has(entity.treeId)) {
      state.ui.selectedTreeIds.delete(entity.treeId);
    } else if (state.scene?.treesById?.has(entity.treeId)) {
      state.ui.selectedTreeIds.add(entity.treeId);
    }
  } else if (entity.kind === 'note' && entity.noteId) {
    const sNt = state.scene?.notesById?.get(entity.noteId);
    if (state.ui.selectedNoteIds.has(entity.noteId)) {
      state.ui.selectedNoteIds.delete(entity.noteId);
    } else if (sNt && !sNt.resolvedAnchorId) {
      state.ui.selectedNoteIds.add(entity.noteId);
    }
  }
  boardSelectionEpoch++;
  if (state.ui.selectedTreeIds.size === 1 && state.ui.selectedNoteIds.size === 0) {
    const [onlyTid] = state.ui.selectedTreeIds;
    const lt = state.scene?.treesById?.get(onlyTid);
    if (lt?.rootPlaced) selectNode(lt.rootPlaced.id, false, false);
  }
  announceStatus(describeBoardSelection());
}

function selectAllBoardItems() {
  if (!state.scene) return;
  const nextTrees = new Set(state.scene.treesById.keys());
  const nextNotes = new Set();
  for (const nt of state.scene.notes || []) {
    if (nt?.id && !nt.resolvedAnchorId) {
      nextNotes.add(nt.id);
    }
  }
  if (nextTrees.size === 0 && nextNotes.size === 0) return;
  setBoardSelection(nextTrees, nextNotes);
  announceStatus(describeBoardSelection());
}

function hasAnySelectedTreeOffsets() {
  if (!state.forest?.trees || state.ui.selectedTreeIds.size === 0) return false;
  for (const t of state.forest.trees) {
    if (state.ui.selectedTreeIds.has(t.id) && getTreeOffset(state.layout, t)) {
      return true;
    }
  }
  return false;
}

function resetSelectedTreesLayout() {
  if (!state.forest?.trees || state.ui.selectedTreeIds.size === 0) return;
  const targets = state.forest.trees.filter(
    (t) => state.ui.selectedTreeIds.has(t.id) && Boolean(getTreeOffset(state.layout, t)),
  );
  if (targets.length === 0) return;
  pushCurrentStateToUndo('Reset selected trees position');
  for (const t of targets) {
    delete state.layout.treeOffsets[t.name];
    delete state.layout.treeOffsets[t.id];
  }
  clearNoteSprings();
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  announceStatus(
    targets.length === 1
      ? `Snapped ${targets[0].name} back to auto-layout`
      : `Snapped ${targets.length} selected theorems back to auto-layout`,
  );
}

function deleteSelectedBoardNotes() {
  if (!ws.session.canExecute) return;
  if (!Array.isArray(state.layout.notes) || state.ui.selectedNoteIds.size === 0) return;
  const delSet = new Set();
  for (const nid of state.ui.selectedNoteIds) {
    const sNt = state.scene?.notesById?.get(nid);
    if (!sNt?.resolvedAnchorId) delSet.add(nid);
  }
  if (delSet.size === 0) return;
  pushCurrentStateToUndo(delSet.size === 1 ? 'Remove note' : 'Remove selected notes');
  state.layout.notes = state.layout.notes.filter((n) => !delSet.has(n.id));
  for (const nid of delSet) {
    state.ui.selectedNoteIds.delete(nid);
    if (state.ui.noteSprings.delete(nid)) noteSpringEpoch++;
    if (state.ui.hoveredNoteId === nid) {
      state.ui.hoveredNoteId = null;
      state.ui.hoveredNoteAnchorNodeId = null;
    }
    if (state.ui.focusedNoteId === nid) {
      state.ui.focusedNoteId = null;
      state.ui.hoveredNoteAnchorNodeId = null;
    }
  }
  boardSelectionEpoch++;
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  announceStatus(delSet.size === 1 ? 'Note removed' : `Removed ${delSet.size} selected notes`);
}

function clearCanvasHoverState() {
  state.ui.hoveredNodeId = null;
  state.ui.hoveredBarNodeId = null;
  state.ui.hoveredStubTargetId = null;
  state.ui.hoveredCapPortTreeId = null;
  state.ui.hoveredNoteId = null;
  const focusedNt = state.ui.focusedNoteId
    ? state.scene?.notesById?.get(state.ui.focusedNoteId)
    : null;
  state.ui.hoveredNoteAnchorNodeId = focusedNt?.resolvedAnchorId || null;
  state.ui.hoveredSymbol = '';
  if (canvasStage) canvasStage.style.cursor = '';
}

function clearNoteSprings() {
  if (state.ui.noteSprings.size > 0) {
    state.ui.noteSprings.clear();
    noteSpringEpoch++;
  }
}

function isActiveDragTargetNote(nt) {
  return isNoteFollowingActiveDrag(nt, state.ui);
}

function seedNoteSpringsForActiveDrag() {
  if (state.reducedMotion || !state.scene?.notes) return;
  for (let i = 0; i < state.scene.notes.length; i++) {
    const nt = state.scene.notes[i];
    if (isActiveDragTargetNote(nt) && !state.ui.noteSprings.has(nt.id)) {
      state.ui.noteSprings.set(nt.id, { x: nt.x, y: nt.y, vx: 0, vy: 0 });
    }
  }
}

function syncToolbarState({ geometryOnly = false } = {}) {
  const btnFold = document.getElementById('btn-fold-depth');
  const btnArrange = document.getElementById('btn-reset-layout');

  const trees = state.forest?.trees || [];
  const hasManualTreeOffsets = hasAnyTreeOffsets(state.layout, trees);

  if (!geometryOnly) {
    let totalDeep = 0;
    let foldedDeep = 0;
    const foldedMap = state.layout?.foldedNodes || {};

    for (const t of trees) {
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
        const foldTip = document.getElementById('fold-depth-tip');
        if (foldTip) {
          foldTip.textContent = foldDisabled
            ? 'No subtrees at depth ≥ 2 in current proof'
            : 'Collapse premises at depth ≥ 2';
        }
      }
    }
    syncBoardViewIndicator();
  }

  const arrangeDisabled = !hasManualTreeOffsets;
  if (btnArrange && arrangeDisabled !== prevArrangeDisabled) {
    prevArrangeDisabled = arrangeDisabled;
    btnArrange.setAttribute('aria-disabled', String(arrangeDisabled));
    const arrangeTip = document.getElementById('arrange-tip');
    if (arrangeTip) {
      arrangeTip.textContent = arrangeDisabled
        ? 'All Trees Arranged'
        : 'Arrange Moved Trees';
    }
  }
}

let lastLayoutMs = 0;
let pendingSceneRebuild = false;
let pendingSceneGeometryOnly = true;

function scheduleSceneRebuild({ geometryOnly = false } = {}) {
  pendingSceneRebuild = true;
  if (!geometryOnly) {
    pendingSceneGeometryOnly = false;
  }
}

function flushPendingSceneRebuild() {
  if (!pendingSceneRebuild) return false;
  const geometryOnly = pendingSceneGeometryOnly;
  pendingSceneRebuild = false;
  pendingSceneGeometryOnly = true;
  rebuildScene({ geometryOnly });

  // Compensate once for any parent inference-bar collapse on branch detach (>0.75px absorbs 0.5px Math.round jitter)
  if (
    state.drag?.kind === 'branch' &&
    state.drag.moved &&
    state.drag.nodeRef?.id &&
    Number.isFinite(state.drag.lastTargetWorldCx) &&
    Number.isFinite(state.drag.lastTargetWorldCy)
  ) {
    const nid = state.drag.nodeRef.id;
    const placedAfter = state.scene?.nodesById.get(nid);
    if (placedAfter) {
      const driftX = state.drag.lastTargetWorldCx - placedAfter.cx;
      const driftY = state.drag.lastTargetWorldCy - placedAfter.cy;
      if (Math.abs(driftX) > 0.75 || Math.abs(driftY) > 0.75) {
        state.drag.origX += driftX;
        state.drag.origY += driftY;
        const dxW = state.drag.lastDxWorld || 0;
        const dyW = state.drag.lastDyWorld || 0;
        state.layout.nodeOffsets[nid] = {
          x: Math.round(state.drag.origX + dxW),
          y: Math.round(state.drag.origY + dyW),
        };
        rebuildScene({ geometryOnly: true });
      }
    }
  }
  return true;
}

function rebuildScene({ geometryOnly = false } = {}) {
  pendingSceneRebuild = false;
  pendingSceneGeometryOnly = true;
  if (!state.forest) return;
  sceneEpoch++;
  const t0 = performance.now();
  state.scene = computeForestLayout(state.forest, state.layout, {
    orientation: state.orientation,
    compactGamma: state.ui.compactGamma,
    draggingPinnedId: state.draggingPinnedId,
  });
  lastLayoutMs = performance.now() - t0;
  pruneStaleBoardSelection();
  syncToolbarState({ geometryOnly });
}

const ZOOM_INTERACT_HOLD_MS = 96;
const ZOOM_HOLD_REDUCED_MOTION_MS = 110;

function markActiveZoomHold(now = performance.now(), holdMs = ZOOM_INTERACT_HOLD_MS) {
  state.zoomHoldUntil = Math.max(state.zoomHoldUntil, now + holdMs);
  state.ui.zoomInteracting = true;
}

function computeIsZoomInteracting(now) {
  if (now < state.zoomHoldUntil) return true;
  if (state.camera.wheelZoom.active) return true;
  if (
    state.camera.animating &&
    Math.abs(Math.log(Math.max(0.08, state.camera.targetZoom || 1) / Math.max(0.08, state.camera.zoom || 1))) >
      WHEEL_ZOOM_LOG_EPS
  ) {
    return true;
  }
  return false;
}

function setCameraTarget(wx, wy, zoom, { instant = false } = {}) {
  state.camera.wheelZoom.active = false;
  state.camera.panSmooth.active = false;
  if (instant || state.reducedMotion) {
    state.camera.x = state.camera.targetX = wx;
    state.camera.y = state.camera.targetY = wy;
    state.camera.zoom = state.camera.targetZoom = zoom;
    state.camera.animating = false;
    state.zoomHoldUntil = 0;
    state.ui.zoomInteracting = false;
  } else {
    state.camera.targetX = wx;
    state.camera.targetY = wy;
    state.camera.targetZoom = zoom;
    state.camera.animating = true;
    state.ui.zoomInteracting = computeIsZoomInteracting(performance.now());
  }
}

function fitForestToScreen(instant = false) {
  if (!state.scene) return;
  hidePopoverSafe(nodeContextMenu);
  const b = state.scene.bounds;
  const targetX = (b.minX + b.maxX) * 0.5;
  const targetY = (b.minY + b.maxY) * 0.5;
  pendingFocusTreeIdOnReveal = null;

  if (!canvasStage || canvasStage.clientWidth <= 0 || canvasStage.clientHeight <= 0) {
    state.camera.x = state.camera.targetX = targetX;
    state.camera.y = state.camera.targetY = targetY;
    state.camera.animating = false;
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    pendingFitOnReveal = true;
    return;
  }
  pendingFitOnReveal = false;

  const w = Math.max(260, b.maxX - b.minX);
  const h = Math.max(180, b.maxY - b.minY);
  const padX = 90;
  const padY = 96;
  const scaleX = Math.max(200, renderer.width - padX * 2) / w;
  const scaleY = Math.max(160, renderer.height - padY * 2) / h;
  const targetZoom = clamp(Math.min(scaleX, scaleY, 1.18), 0.12, 1.45);
  setCameraTarget(targetX, targetY, targetZoom, { instant });
}

function flyToWorld(wx, wy, minZoom = 0.92) {
  setCameraTarget(wx, wy, Math.max(state.camera.zoom, minZoom));
}

const STAGE_CHROME_SELECTOR = '.floating-toolbar, .board-view-popover, .minimap-dock, .minimap-card, .perf-card, .stage-top-right, .stage-top-left, .pane-edge-tab, .ws-stage-banner, .stage-empty-status';
const PRIMARY_DRAG_SLOP_PX = 4;
const TOUCH_DRAG_SLOP_PX = 8;
const RIGHT_DRAG_SLOP_PX = 3.5;
const TOUCH_LONG_PRESS_MS = 460;
const TOUCH_DOUBLE_TAP_MS = 320;
const TOUCH_DOUBLE_TAP_DIST_PX = 26;

function isStageChromeTarget(target) {
  return Boolean(target?.closest?.(STAGE_CHROME_SELECTOR));
}

function syncCanvasCursorMode() {
  const panActive = isPanModeActive();
  canvasStage?.classList.toggle('is-pan-mode', panActive);
  if (panActive) {
    clearCanvasHoverState();
  }
}

function wireCanvasInteractions() {
  const activeTouchPointers = new Map(); // pointerId -> { sx, sy, clientX, clientY }
  let touchLongPressTimer = 0;
  let longPressConsumedPointerId = null;
  let suppressLongPressClick = false;
  let lastTouchDownTs = 0;
  let lastTouchStartedOnNote = false;
  let lastTouchTap = null;
  let lastTouchDoubleTapTs = 0;

  const clearTouchLongPress = () => {
    if (touchLongPressTimer) {
      clearTimeout(touchLongPressTimer);
      touchLongPressTimer = 0;
    }
  };

  window.addEventListener('pointerdown', () => {
    suppressLongPressClick = false;
  }, true);
  window.addEventListener('click', (e) => {
    if (suppressLongPressClick) {
      suppressLongPressClick = false;
      e.preventDefault();
      e.stopPropagation();
    }
  }, true);

  const beginConnectLemmaDrag = (e, rawTree, startX, startY, sx, sy, world, selectNodeId = null) => {
    clearTouchLongPress();
    if (isBoardStale()) {
      activeTouchPointers.delete(e.pointerId);
      announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) before connecting theorems`);
      return true;
    }
    if (selectNodeId) selectNode(selectNodeId, false);
    state.drag = {
      kind: 'connect-lemma',
      pointerId: e.pointerId,
      fromTreeId: rawTree.id,
      fromTreeName: rawTree.name,
      startX,
      startY,
      startSx: sx,
      startSy: sy,
      targetNodeId: null,
      moved: true,
    };
    state.ui.activeConnectDrag = {
      fromTreeId: rawTree.id,
      ...computeSmoothWireCurve(startX, startY, world.x, world.y),
      hasTarget: false,
    };
    canvasStage.classList.add('is-dragging');
    try { canvasStage.setPointerCapture(e.pointerId); } catch {}
    return true;
  };

  let lastWheelZoomTs = 0;
  let trackpadGlideUntil = 0;
  let continuousTrackpadZoomUntil = 0;
  const panVelocityBuf = createPanVelocityBuffer(8);
  const panRelVelScratch = { vx: 0, vy: 0 };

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
    state.camera.panSmooth.active = false;

    const now = performance.now();
    const rect = getStageRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;

    const isActivelyWheelZooming = state.camera.wheelZoom.active || (now - lastWheelZoomTs < 140);
    const hasIntentionalHorizontal =
      Math.abs(e.deltaX) > 0 &&
      (!isActivelyWheelZooming || Math.abs(e.deltaX) > 2.5 || Math.abs(e.deltaX) > Math.abs(e.deltaY) * 0.35);
    if (!e.ctrlKey && !e.metaKey && hasIntentionalHorizontal) {
      trackpadGlideUntil = now + 160;
    }
    const isTrackpadGlide = !e.ctrlKey && !e.metaKey && (hasIntentionalHorizontal || now < trackpadGlideUntil);
    if (isTrackpadGlide) {
      state.camera.wheelZoom.active = false;
      state.camera.x += e.deltaX / state.camera.zoom;
      state.camera.y += e.deltaY / state.camera.zoom;
      return;
    }

    const pixelDeltaY = e.deltaMode === 1
      ? e.deltaY * 33
      : (e.deltaMode === 2 ? e.deltaY * 300 : e.deltaY);
    if (pixelDeltaY === 0) return;

    const dtWheel = now - lastWheelZoomTs;
    lastWheelZoomTs = now;

    // Detect high-rate trackpad pinch / continuous scroll streams vs discrete notched wheel ticks.
    // Unified through `stepCursorPinnedWheelZoom` so mode transitions never discard in-flight zoom delta:
    // - Trackpad pinch/streams use ultra-short `WHEEL_ZOOM_TAU_PINCH` (14ms) for 1:1 finger feel + VSync beat smoothing.
    // - Discrete notched mouse wheels use `WHEEL_ZOOM_TAU_DISCRETE` (42ms) for crisp onset + smooth landing.
    const isFineTrackpadPinch = e.ctrlKey && e.deltaMode === 0 && Math.abs(pixelDeltaY) < 40;
    if (!e.ctrlKey && e.deltaMode === 0 && dtWheel < 26 && Math.abs(pixelDeltaY) < 16) {
      continuousTrackpadZoomUntil = now + 160;
    }
    const usePinchTau = isFineTrackpadPinch || now < continuousTrackpadZoomUntil;

    const sensitivity = e.ctrlKey ? 0.0085 : 0.0018;
    const factor = Math.exp(-pixelDeltaY * sensitivity);

    if (state.reducedMotion) {
      state.camera.wheelZoom.active = false;
      const worldBefore = renderer.screenToWorld(sx, sy, state.camera);
      const nextZoom = clamp(state.camera.zoom * factor, 0.08, 4.00);
      if (Math.abs(nextZoom - state.camera.zoom) > 1e-6) {
        markActiveZoomHold(now, usePinchTau ? ZOOM_INTERACT_HOLD_MS : ZOOM_HOLD_REDUCED_MOTION_MS);
      }
      state.camera.zoom = nextZoom;
      state.camera.x = worldBefore.x - (sx - renderer.width * 0.5) / nextZoom;
      state.camera.y = worldBefore.y - (sy - renderer.height * 0.5) / nextZoom;
      return;
    }

    const wz = state.camera.wheelZoom;
    const baseZoom = wz.active ? wz.targetZoom : state.camera.zoom;
    const nextTargetZoom = clamp(baseZoom * factor, 0.08, 4.00);
    const worldUnderCursor = renderer.screenToWorld(sx, sy, state.camera);

    wz.anchorWx = worldUnderCursor.x;
    wz.anchorWy = worldUnderCursor.y;
    wz.anchorSx = sx;
    wz.anchorSy = sy;
    wz.targetZoom = nextTargetZoom;
    wz.tau = usePinchTau ? WHEEL_ZOOM_TAU_PINCH : WHEEL_ZOOM_TAU_DISCRETE;
    wz.active = Math.abs(Math.log(nextTargetZoom / state.camera.zoom)) > WHEEL_ZOOM_LOG_EPS;
    if (Math.abs(nextTargetZoom - state.camera.zoom) > 1e-6) {
      markActiveZoomHold(now, ZOOM_INTERACT_HOLD_MS);
    }
    if (!wz.active) {
      snapWheelZoomToTarget(state.camera, renderer.width, renderer.height, nextTargetZoom);
    }
  }, { passive: false });

  const marqueeQueryScratch = [];

  const activateStageDoubleHitAt = (clientX, clientY) => {
    if (!state.scene) return false;
    hidePopoverSafe(nodeContextMenu);
    const rect = canvasStage.getBoundingClientRect();
    const world = renderer.screenToWorld(clientX - rect.left, clientY - rect.top, state.camera);
    const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
      it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub'
    );
    if (!hit) return false;
    if (hit.kind === 'stub') {
      pushCurrentStateToUndo('Snap branch back');
      resetNodePin(hit.ref.targetNodeId);
    } else {
      const nodeId = hit.kind === 'bar' ? hit.ref.nodeId : hit.ref.id;
      toggleFoldNode(nodeId);
    }
    return true;
  };

  canvasStage.addEventListener('dblclick', (e) => {
    if (performance.now() - lastTouchDoubleTapTs < 450) return;
    if (isPanModeActive()) return;
    if (isStageChromeTarget(e.target) || e.target?.closest?.('.v-board-note')) return;
    activateStageDoubleHitAt(e.clientX, e.clientY);
  });

  const supportsFieldSizing = typeof CSS !== 'undefined' && CSS.supports?.('field-sizing', 'content');

  domOverlay.addEventListener('pointerdown', (e) => {
    if (isPanModeActive()) return;
    if (e.button === 0 && e.target.closest('[data-action="set-note-color"], [data-action="del-note"]')) {
      e.preventDefault();
    }
  });

  domOverlay.addEventListener('click', (e) => {
    if (isPanModeActive()) {
      e.preventDefault();
      e.stopPropagation();
      return;
    }
    if (e.shiftKey && e.target.closest('.v-board-note')) {
      e.preventDefault();
      e.stopPropagation();
      return;
    }
    const targetBtn = e.target.closest('[data-note-target]');
    if (targetBtn && e.detail === 0) {
      e.stopPropagation();
      const sceneNt = state.scene?.notes?.find((n) => n.id === targetBtn.dataset.noteTarget);
      if (sceneNt?.resolvedAnchorId) {
        inspectAnchoredSequent(sceneNt.resolvedAnchorId);
      }
      return;
    }

    const portBtn = e.target.closest('[data-note-port]');
    if (portBtn && e.detail === 0) {
      e.stopPropagation();
      const noteId = portBtn.dataset.notePort;
      const sceneNt = state.scene?.notes?.find((n) => n.id === noteId);
      if (sceneNt?.resolvedAnchorId) {
        inspectAnchoredSequent(sceneNt.resolvedAnchorId);
      } else {
        anchorNoteToNearestSequent(noteId);
      }
      return;
    }

    const actionBtn = e.target.closest('[data-action]');
    if (!actionBtn) return;
    if (actionBtn.dataset.action === 'del-note') {
      e.stopPropagation();
      deleteBoardNote(actionBtn.dataset.noteId);
    } else if (actionBtn.dataset.action === 'set-note-color') {
      e.stopPropagation();
      setBoardNoteColor(
        actionBtn.dataset.noteId,
        actionBtn.dataset.noteColor,
        actionBtn.closest('.v-board-note'),
      );
    }
  });

  const resolveHoveredSubexprAtWorld = (world, hit = null) => {
    if (!state.scene || state.camera.zoom < 0.28) return '';
    const targetHit = hit || state.scene.rtree.hitTest(world.x, world.y, (it) => it.kind === 'node');
    if (!targetHit || targetHit.kind !== 'node') return '';
    const placedNode = targetHit.ref;
    if (Math.abs(world.y - placedNode.cy) > placedNode.h * 0.52) return '';
    return hitTestSequentSubexpr(placedNode.seqLayout, world.x - placedNode.cx);
  };

  domOverlay.addEventListener('mouseover', (e) => {
    if (state.drag || isPanModeActive()) return;
    const noteCard = e.target.closest('.v-board-note');
    if (noteCard && state.scene?.notesById) {
      state.ui.hoveredSymbol = '';
      const sNt = state.scene.notesById.get(noteCard.dataset.noteId);
      state.ui.hoveredNoteId = sNt ? sNt.id : null;
      state.ui.hoveredNoteAnchorNodeId = sNt?.resolvedAnchorId || null;
    }
  });
  domOverlay.addEventListener('mouseout', (e) => {
    if (state.drag) return;
    const noteCard = e.target.closest('.v-board-note');
    if (noteCard && (!e.relatedTarget || !noteCard.contains(e.relatedTarget))) {
      state.ui.hoveredNoteId = null;
      const focusedNt = state.ui.focusedNoteId
        ? state.scene?.notesById?.get(state.ui.focusedNoteId)
        : null;
      state.ui.hoveredNoteAnchorNodeId = focusedNt?.resolvedAnchorId || null;
    }
  });

  domOverlay.addEventListener('focusin', (e) => {
    const card = e.target.closest('.v-board-note');
    if (!card || !state.layout.notes) return;
    if (!e.target.closest('.v-note-body, .v-note-foot')) return;
    const noteId = card.dataset.noteId;
    clearBoardSelection();
    card.classList.add('is-editing');
    state.ui.focusedNoteId = noteId;
    const sNt = state.scene?.notes?.find((n) => n.id === noteId);
    if (sNt?.resolvedAnchorId) {
      state.ui.hoveredNoteAnchorNodeId = sNt.resolvedAnchorId;
    }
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
    if (
      e.relatedTarget &&
      card.contains(e.relatedTarget) &&
      e.relatedTarget.closest('.v-note-body, .v-note-foot')
    ) {
      return;
    }
    card.classList.remove('is-editing');
    if (state.ui.focusedNoteId === card.dataset.noteId) {
      state.ui.focusedNoteId = null;
      const hovNt = state.ui.hoveredNoteId
        ? state.scene?.notes?.find((n) => n.id === state.ui.hoveredNoteId)
        : null;
      state.ui.hoveredNoteAnchorNodeId = hovNt?.resolvedAnchorId || null;
    }
    flushActiveNoteEdit({ save: true, card, noteId: card.dataset.noteId });
  });

  domOverlay.addEventListener('keydown', (e) => {
    const card = e.target.closest('.v-board-note');
    if (!card || isImeComposingEvent(e)) return;

    if (e.key === 'Escape') {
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
          card.dataset.contentSig = `${normalizeNoteColor(nt.color)}|${nt.body}`;
          if (card.offsetHeight > 0) {
            const nextWorldH = Math.round(card.offsetHeight / state.camera.zoom);
            if (nextWorldH !== nt._worldH) {
              nt._worldH = nextWorldH;
              rebuildScene();
            }
          }
        }
        ws.scheduleLayoutAutoSave(state.layout);
      }
    }
  });

  let suppressNextContextMenuUntil = 0;

  const isCaptionPortHit = (hit, world) =>
    Boolean(
      hit &&
      hit.kind === 'caption' &&
      hit.ref.canConnect &&
      (typeof hit.ref.portSepX === 'number'
        ? world.x >= hit.ref.portSepX
        : Math.hypot(world.x - hit.ref.portX, world.y - hit.ref.portY) <= 13),
    );

  const syncContextMenuSelection = (entity) => {
    if (!hasBoardSelection()) return;
    if (!entity) return;
    const inSelection =
      (entity.kind === 'tree' && state.ui.selectedTreeIds.has(entity.treeId)) ||
      (entity.kind === 'note' && state.ui.selectedNoteIds.has(entity.noteId));
    if (!inSelection) {
      clearBoardSelection();
    }
  };

  // Contextual menu dispatcher across the entire whiteboard:
  // 1. Sequent / Inference Bar / Stub -> Node Proof Menu
  // 2. Theorem Caption Pill -> Theorem Menu
  // 3. Empty Canvas -> Whiteboard Creation & View Menu (places new theorem/note right at cursor!)
  const openStageContextMenuAt = (clientX, clientY, { fromKeyboard = false } = {}) => {
    if (!state.scene) return;
    const domHitNote = document.elementFromPoint(clientX, clientY)?.closest?.('.v-board-note');
    if (domHitNote?.dataset?.noteId) {
      const sNt = state.scene.notesById?.get(domHitNote.dataset.noteId);
      if (sNt) syncContextMenuSelection(resolveHitBoardEntity(state.scene, { kind: 'note', ref: sNt }));
      openNoteContextMenu(domHitNote.dataset.noteId, clientX, clientY, { focusFirst: fromKeyboard });
      return;
    }

    const rect = canvasStage.getBoundingClientRect();
    const world = renderer.screenToWorld(clientX - rect.left, clientY - rect.top, state.camera);
    const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
      it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub' || it.kind === 'caption' || it.kind === 'note'
    );

    if (hit && hit.kind === 'note') {
      syncContextMenuSelection(resolveHitBoardEntity(state.scene, hit));
      openNoteContextMenu(hit.ref.id, clientX, clientY, { focusFirst: fromKeyboard });
      return;
    }

    if (hit && hit.kind === 'caption') {
      syncContextMenuSelection({ kind: 'tree', treeId: hit.ref.treeId });
      const layoutTree = state.scene.treesById.get(hit.ref.treeId);
      if (layoutTree?.rootPlaced) selectNode(layoutTree.rootPlaced.id, false);
      openTheoremContextMenu(hit.ref.treeId, clientX, clientY, { focusFirst: fromKeyboard });
      return;
    }

    if (hit) {
      syncContextMenuSelection(resolveHitBoardEntity(state.scene, hit));
      const nid = hit.kind === 'stub'
        ? hit.ref.targetNodeId
        : (hit.kind === 'bar' ? hit.ref.nodeId : hit.ref.id);
      selectNode(nid, false);
      openNodeContextMenu(nid, clientX, clientY, hit.kind === 'stub', { focusFirst: fromKeyboard });
      return;
    }

    openCanvasContextMenu(world.x, world.y, clientX, clientY, { focusFirst: fromKeyboard });
  };

  const clearActiveDragTransientState = () => {
    state.draggingPinnedId = null;
    state.ui.passiveMoveTreeIds = null;
    state.ui.passiveMoveBranchId = null;
    state.ui.activeConnectDrag = null;
    state.ui.activeNoteAnchorDrag = null;
    state.ui.activeMarquee = null;
    state.ui.connectTargetNodeId = null;
    canvasStage.classList.remove('is-dragging', 'is-marquee');
    state.drag = null;
  };

  const rollbackCancelledDragLayout = (wasMoved, dragKind, preSnap) => {
    if (wasMoved && preSnap?.layout && ['multi-move', 'tree', 'branch', 'note'].includes(dragKind)) {
      state.layout = normalizeLayout(preSnap.layout, state.orientation);
      clearNoteSprings();
      rebuildScene();
    }
  };

  const abortActiveSingleDragForTouchTransition = () => {
    if (!state.drag) return;
    const wasMoved = Boolean(state.drag.moved);
    const dragKind = state.drag.kind;
    const preSnap = state.drag.preSnap;
    state.camera.panSmooth.active = false;
    resetPanVelocityBuffer(panVelocityBuf);
    clearActiveDragTransientState();
    rollbackCancelledDragLayout(wasMoved, dragKind, preSnap);
  };

  const beginPinchFromActiveTouches = () => {
    const iter = activeTouchPointers.entries();
    const first = iter.next().value;
    const second = iter.next().value;
    if (!first || !second) return false;
    const [idA, pA] = first;
    const [idB, pB] = second;

    state.camera.animating = false;
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    resetPanVelocityBuffer(panVelocityBuf);

    const midSx = (pA.sx + pB.sx) * 0.5;
    const midSy = (pA.sy + pB.sy) * 0.5;
    const startDist = Math.max(12, Math.hypot(pB.sx - pA.sx, pB.sy - pA.sy));
    const startZoom = state.camera.zoom;
    const anchorWorld = renderer.screenToWorld(midSx, midSy, state.camera);

    state.drag = {
      kind: 'pinch',
      pointerType: 'touch',
      pinchIdA: idA,
      pinchIdB: idB,
      startDist,
      startZoom,
      anchorWx: anchorWorld.x,
      anchorWy: anchorWorld.y,
      moved: true,
    };
    markActiveZoomHold(performance.now(), ZOOM_INTERACT_HOLD_MS);
    canvasStage.classList.remove('is-marquee');
    canvasStage.classList.add('is-dragging');
    clearCanvasHoverState();
    return true;
  };

  const armTouchLongPress = (pointerId, startSx, startSy, clientX, clientY) => {
    clearTouchLongPress();
    touchLongPressTimer = window.setTimeout(() => {
      touchLongPressTimer = 0;
      if (!state.scene || isPanModeActive() || activeTouchPointers.size !== 1) return;
      const pt = activeTouchPointers.get(pointerId);
      if (!pt) return;
      if (Math.hypot(pt.sx - startSx, pt.sy - startSy) > TOUCH_DRAG_SLOP_PX) return;
      if (state.drag && state.drag.moved) return;

      longPressConsumedPointerId = pointerId;
      lastTouchTap = null;
      abortActiveSingleDragForTouchTransition();
      suppressNextContextMenuUntil = performance.now() + 800;
      try { navigator.vibrate?.(10); } catch {}
      closeAllOpenPopovers();
      nodeContextMenu.setAttribute('popover', 'manual');
      openStageContextMenuAt(pt.clientX ?? clientX, pt.clientY ?? clientY);
    }, TOUCH_LONG_PRESS_MS);
  };

  canvasStage.addEventListener('pointerdown', (e) => {
    if (isStageChromeTarget(e.target)) return;

    if (e.pointerType === 'touch' && activeTouchPointers.size >= 1) {
      e.preventDefault();
      clearTouchLongPress();
      lastTouchTap = null;
      longPressConsumedPointerId = null;
      closeAllOpenPopovers();
      const rect = getStageRect(true);
      activeTouchPointers.set(e.pointerId, {
        sx: e.clientX - rect.left,
        sy: e.clientY - rect.top,
        clientX: e.clientX,
        clientY: e.clientY,
      });
      try { canvasStage.setPointerCapture(e.pointerId); } catch {}
      if (activeTouchPointers.size === 2) {
        abortActiveSingleDragForTouchTransition();
        beginPinchFromActiveTouches();
      }
      return;
    }

    if (state.drag) return;

    const isSecondaryGesture =
      e.button === 2 || (SHORTCUTS.isApple && e.button === 0 && e.ctrlKey && e.pointerType === 'mouse');
    const activeTextEl = e.target.closest('textarea, input, [contenteditable="true"]');

    if (isSecondaryGesture) {
      // Preserve native OS Cut/Copy/Paste when right-clicking inside an actively edited note field
      if (activeTextEl && document.activeElement === activeTextEl) return;
      closeAllOpenPopovers();

      const rect = getStageRect(true);
      const startSx = e.clientX - rect.left;
      const startSy = e.clientY - rect.top;
      state.camera.animating = false;
      state.camera.wheelZoom.active = false;
      state.camera.panSmooth.active = false;
      resetPanVelocityBuffer(panVelocityBuf);
      recordPanSample(panVelocityBuf, startSx, startSy, performance.now());
      state.drag = {
        kind: 'pan',
        pointerId: e.pointerId,
        isSecondary: true,
        startSx,
        startSy,
        origX: state.camera.x,
        origY: state.camera.y,
        moved: false,
      };
      try { canvasStage.setPointerCapture(e.pointerId); } catch {}
      return;
    }

    if (e.button !== 0 && e.button !== 1) return;
    const forcePan = isPanModeActive() || e.button === 1;
    if (!forcePan && e.button === 0 && !e.shiftKey && (e.target.closest('[data-action]') || activeTextEl)) return;
    if (forcePan || (e.button === 0 && e.shiftKey)) e.preventDefault();

    closeAllOpenPopovers();

    const rect = getStageRect(true);
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;
    if (e.pointerType === 'touch') {
      lastTouchDownTs = performance.now();
      lastTouchStartedOnNote = Boolean(e.target?.closest?.('.v-board-note'));
      activeTouchPointers.set(e.pointerId, { sx, sy, clientX: e.clientX, clientY: e.clientY });
      if (!forcePan && !e.target.closest('[data-note-port]')) {
        armTouchLongPress(e.pointerId, sx, sy, e.clientX, e.clientY);
      } else {
        clearTouchLongPress();
      }
    }
    const world = renderer.screenToWorld(sx, sy, state.camera);
    state.camera.animating = false;
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    resetPanVelocityBuffer(panVelocityBuf);
    recordPanSample(panVelocityBuf, sx, sy, performance.now());

    if (!forcePan && state.scene) {
      const noteCard = e.target.closest('.v-board-note');
      const hit = !noteCard
        ? state.scene.rtree.hitTest(world.x, world.y, (item) =>
            item.kind === 'node' || item.kind === 'caption' || item.kind === 'bar' || item.kind === 'stub' || item.kind === 'note'
          )
        : null;
      const onCapPort = isCaptionPortHit(hit, world);

      // Shift+Click / Shift+Drag on any tree or note toggles / adds to board multi-selection
      if (e.shiftKey && !onCapPort) {
        let shiftEntity = null;
        if (noteCard) {
          const sNt = state.scene.notesById?.get(noteCard.dataset.noteId);
          if (sNt) shiftEntity = resolveHitBoardEntity(state.scene, { kind: 'note', ref: sNt });
        } else if (hit) {
          shiftEntity = resolveHitBoardEntity(state.scene, hit);
        }
        if (shiftEntity) {
          state.drag = {
            kind: 'shift-select',
            pointerId: e.pointerId,
            entity: shiftEntity,
            startSx: sx,
            startSy: sy,
            moved: false,
            origins: null,
            snapLabel: 'Move selection',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }
      }

      const portBtn = e.target.closest('[data-note-port]');
      if (portBtn) {
        const nt = state.layout.notes?.find((x) => x.id === portBtn.dataset.notePort);
        const sceneNt = state.scene.notes?.find((x) => x.id === nt?.id);
        if (nt && sceneNt) {
          clearBoardSelection();
          if (state.ui.noteSprings.delete(nt.id)) noteSpringEpoch++;
          const btnRect = portBtn.getBoundingClientRect();
          const btnWorld = renderer.screenToWorld(
            (btnRect.left + btnRect.right) * 0.5 - rect.left,
            (btnRect.top + btnRect.bottom) * 0.5 - rect.top,
            state.camera,
          );
          state.drag = {
            kind: 'reanchor-note',
            pointerId: e.pointerId,
            noteRef: nt,
            sceneNote: sceneNt,
            startSx: sx,
            startSy: sy,
            wireStartX: Math.round(btnWorld.x),
            wireStartY: Math.round(btnWorld.y),
            targetNodeId: null,
            moved: false,
            snapLabel: 'Anchor note',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }
      }

      if (noteCard || (hit && hit.kind === 'note')) {
        const targetNoteId = noteCard ? noteCard.dataset.noteId : hit.ref.id;
        const nt = state.layout.notes?.find((x) => x.id === targetNoteId);
        const sceneNt = state.scene.notes?.find((x) => x.id === nt?.id);
        if (nt && sceneNt) {
          if (!sceneNt.resolvedAnchorId && state.ui.selectedNoteIds.has(nt.id)) {
            if (state.ui.noteSprings.delete(nt.id)) noteSpringEpoch++;
            state.drag = {
              kind: 'multi-move',
              pointerId: e.pointerId,
              startSx: sx,
              startSy: sy,
              moved: false,
              origins: null,
              clearSelectionOnClick: true,
              snapLabel: 'Move selection',
              preSnap: null,
            };
            try { canvasStage.setPointerCapture(e.pointerId); } catch {}
            return;
          }
          const inAnchoredTreeSel = Boolean(sceneNt.resolvedAnchorId && state.ui.selectedTreeIds.has(sceneNt.resolvedTreeId));
          if (!inAnchoredTreeSel) {
            clearBoardSelection();
          }
          if (state.ui.noteSprings.delete(nt.id)) noteSpringEpoch++;
          const clickedTargetChip = Boolean(noteCard && e.target.closest('[data-note-target]'));
          const anchorNode = sceneNt.resolvedAnchorId
            ? state.scene.nodesById.get(sceneNt.resolvedAnchorId) || null
            : null;
          state.drag = {
            kind: 'note',
            pointerId: e.pointerId,
            noteRef: nt,
            resolvedAnchorId: anchorNode ? anchorNode.id : '',
            clickInspectNodeId: clickedTargetChip && anchorNode ? anchorNode.id : '',
            clearSelectionOnClick: clickedTargetChip && inAnchoredTreeSel,
            startSx: sx,
            startSy: sy,
            origX: sceneNt.x,
            origY: sceneNt.y,
            origOffsetX: anchorNode ? sceneNt.x - anchorNode.cx : 0,
            origOffsetY: anchorNode ? sceneNt.y - anchorNode.cy : 0,
            moved: false,
            snapLabel: 'Move note',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }
      }

      const clickAction = resolveStageClickTarget(hit, world.x);

      if (hit && hit.kind === 'stub') {
        const inSel = Boolean(hit.ref.treeId && state.ui.selectedTreeIds.has(hit.ref.treeId));
        if (!inSel) clearBoardSelection();
        selectNode(hit.ref.targetNodeId, false);
        state.drag = {
          kind: 'click-target',
          pointerId: e.pointerId,
          startSx: sx,
          startSy: sy,
          moved: false,
          clearSelectionOnClick: inSel,
        };
        try { canvasStage.setPointerCapture(e.pointerId); } catch {}
        return;
      }

      if (clickAction?.kind === 'fold-bar') {
        const inSel = Boolean(hit.ref.treeId && state.ui.selectedTreeIds.has(hit.ref.treeId));
        if (inSel && boardSelectionCount() > 1) {
          state.drag = {
            kind: 'multi-move',
            pointerId: e.pointerId,
            startSx: sx,
            startSy: sy,
            moved: false,
            origins: null,
            clearSelectionOnClick: true,
            clickAction,
            snapLabel: 'Move selection',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }
        clearBoardSelection();
        state.drag = {
          kind: 'click-target',
          pointerId: e.pointerId,
          startSx: sx,
          startSy: sy,
          moved: false,
          clickAction,
        };
        try { canvasStage.setPointerCapture(e.pointerId); } catch {}
        return;
      }

      if (hit && hit.kind === 'caption') {
        const cap = hit.ref;
        const rawTree = state.forest.trees.find((t) => t.id === cap.treeId);
        const layoutTree = state.scene.treesById.get(cap.treeId);

        if (rawTree && layoutTree && onCapPort) {
          clearBoardSelection();
          beginConnectLemmaDrag(
            e,
            rawTree,
            cap.portX,
            cap.portY,
            sx,
            sy,
            world,
            layoutTree.rootPlaced?.id || null,
          );
          return;
        }

        if (rawTree && layoutTree) {
          if (state.ui.selectedTreeIds.has(cap.treeId)) {
            state.drag = {
              kind: 'multi-move',
              pointerId: e.pointerId,
              startSx: sx,
              startSy: sy,
              moved: false,
              origins: null,
              clearSelectionOnClick: true,
              clickSelectNodeId: layoutTree.rootPlaced?.id || '',
              snapLabel: 'Move selection',
              preSnap: null,
            };
            try { canvasStage.setPointerCapture(e.pointerId); } catch {}
            return;
          }
          clearBoardSelection();
          if (layoutTree.rootPlaced) selectNode(layoutTree.rootPlaced.id, false);
          state.drag = {
            kind: 'tree',
            pointerId: e.pointerId,
            treeRef: rawTree,
            startSx: sx,
            startSy: sy,
            origX: 0,
            origY: 0,
            moved: false,
            snapLabel: 'Move theorem',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }
      }

      if (hit && hit.kind === 'node') {
        const placedNode = hit.ref;
        const rawTree = state.forest.trees.find((t) => t.id === placedNode.treeId);

        if (rawTree && state.ui.selectedTreeIds.has(placedNode.treeId)) {
          state.drag = {
            kind: 'multi-move',
            pointerId: e.pointerId,
            startSx: sx,
            startSy: sy,
            moved: false,
            origins: null,
            clearSelectionOnClick: true,
            clickSelectNodeId: placedNode.id,
            snapLabel: 'Move selection',
            preSnap: null,
          };
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
          return;
        }

        clearBoardSelection();
        selectNode(placedNode.id, false);

        if (placedNode.isRoot && rawTree) {
          state.drag = {
            kind: 'tree',
            pointerId: e.pointerId,
            treeRef: rawTree,
            startSx: sx,
            startSy: sy,
            origX: 0,
            origY: 0,
            moved: false,
            snapLabel: 'Move theorem',
            preSnap: null,
          };
        } else if (rawTree) {
          const rawNode = rawTree.nodes.find((n) => n.id === placedNode.id);
          if (rawNode) {
            state.drag = {
              kind: 'branch',
              pointerId: e.pointerId,
              nodeRef: rawNode,
              startSx: sx,
              startSy: sy,
              origX: 0,
              origY: 0,
              origWorldCx: placedNode.cx,
              origWorldCy: placedNode.cy,
              moved: false,
              snapLabel: 'Detach branch',
              preSnap: null,
            };
          }
        }
        if (state.drag) {
          try { canvasStage.setPointerCapture(e.pointerId); } catch {}
        } else {
          activeTouchPointers.delete(e.pointerId);
          clearTouchLongPress();
        }
        return;
      }

      // Empty Canvas in Select & Move mode:
      // - Touch 1-finger drag keeps panning for natural tablet navigation (tap clears multi-selection).
      // - Mouse / pen drag performs rubber-band marquee selection.
      if (e.pointerType !== 'touch') {
        state.drag = {
          kind: 'marquee',
          pointerId: e.pointerId,
          additive: Boolean(e.shiftKey),
          baseTreeIds: e.shiftKey ? new Set(state.ui.selectedTreeIds) : new Set(),
          baseNoteIds: e.shiftKey ? new Set(state.ui.selectedNoteIds) : new Set(),
          startSx: sx,
          startSy: sy,
          startWx: world.x,
          startWy: world.y,
          moved: false,
        };
        try { canvasStage.setPointerCapture(e.pointerId); } catch {}
        return;
      }
    }

    state.drag = {
      kind: 'pan',
      pointerId: e.pointerId,
      startSx: sx,
      startSy: sy,
      origX: state.camera.x,
      origY: state.camera.y,
      moved: false,
      clearSelectionOnClick: !forcePan && !e.shiftKey,
    };
    if (forcePan) {
      canvasStage.classList.add('is-dragging');
    }
    try { canvasStage.setPointerCapture(e.pointerId); } catch {}
  });

  canvasStage.addEventListener('pointermove', (e) => {
    const rect = getStageRect();
    const sx = e.clientX - rect.left;
    const sy = e.clientY - rect.top;

    if (e.pointerType === 'touch' && activeTouchPointers.has(e.pointerId)) {
      const pt = activeTouchPointers.get(e.pointerId);
      pt.sx = sx;
      pt.sy = sy;
      pt.clientX = e.clientX;
      pt.clientY = e.clientY;
    }

    if (e.pointerType === 'touch' && e.pointerId === longPressConsumedPointerId) {
      return;
    }

    if (state.drag?.kind === 'pinch') {
      if (e.pointerId !== state.drag.pinchIdA && e.pointerId !== state.drag.pinchIdB) return;
      const pA = activeTouchPointers.get(state.drag.pinchIdA);
      const pB = activeTouchPointers.get(state.drag.pinchIdB);
      if (!pA || !pB) return;

      const midSx = (pA.sx + pB.sx) * 0.5;
      const midSy = (pA.sy + pB.sy) * 0.5;
      const dist = Math.max(12, Math.hypot(pB.sx - pA.sx, pB.sy - pA.sy));
      const rawZoom = state.drag.startZoom * (dist / state.drag.startDist);
      const nextZoom = clamp(rawZoom, 0.08, 4.00);
      const prevZoom = state.camera.zoom;
      state.camera.zoom = nextZoom;
      if (Math.abs(nextZoom - prevZoom) > 1e-6) {
        markActiveZoomHold(performance.now(), ZOOM_INTERACT_HOLD_MS);
      }
      state.camera.x = state.drag.anchorWx - (midSx - renderer.width * 0.5) / nextZoom;
      state.camera.y = state.drag.anchorWy - (midSy - renderer.height * 0.5) / nextZoom;

      if (Math.abs(rawZoom - nextZoom) > 1e-6) {
        state.drag.startDist = dist;
        state.drag.startZoom = nextZoom;
        state.drag.anchorWx = (midSx - renderer.width * 0.5) / nextZoom + state.camera.x;
        state.drag.anchorWy = (midSy - renderer.height * 0.5) / nextZoom + state.camera.y;
      }
      return;
    }

    if (!state.drag) {
      if (e.pointerType === 'touch') return;
      if (isPanModeActive()) {
        if (canvasStage.style.cursor) canvasStage.style.cursor = '';
        return;
      }
      if (isContextMenuOpen()) return;
      if (isStageChromeTarget(e.target) || e.target?.closest?.('.v-board-note')) {
        state.ui.hoveredNodeId = null;
        state.ui.hoveredBarNodeId = null;
        state.ui.hoveredStubTargetId = null;
        state.ui.hoveredCapPortTreeId = null;
        state.ui.hoveredSymbol = '';
        if (canvasStage.style.cursor) canvasStage.style.cursor = '';
        return;
      }
      if (state.scene) {
        const world = renderer.screenToWorld(sx, sy, state.camera);
        const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
          it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub' || it.kind === 'caption'
        );
        state.ui.hoveredNodeId = hit && hit.kind === 'node' ? hit.ref.id : null;
        state.ui.hoveredSymbol = hit && hit.kind === 'node' ? resolveHoveredSubexprAtWorld(world, hit) : '';
        const hoverAction = resolveStageClickTarget(hit, world.x);
        state.ui.hoveredBarNodeId = hoverAction?.kind === 'fold-bar' ? hoverAction.nodeId : null;
        state.ui.hoveredStubTargetId = hit && hit.kind === 'stub' ? hit.ref.targetNodeId : null;
        const onPort = isCaptionPortHit(hit, world);
        state.ui.hoveredCapPortTreeId = onPort ? hit.ref.treeId : null;

        const onCaptionBody = hit && hit.kind === 'caption' && !onPort;
        const onSelectedTreeNode = hit && hit.kind === 'node' && state.ui.selectedTreeIds.has(hit.ref.treeId);

        if (onPort) {
          canvasStage.style.cursor = 'crosshair';
        } else if (onCaptionBody || onSelectedTreeNode) {
          canvasStage.style.cursor = 'grab';
        } else if (state.ui.hoveredNodeId || state.ui.hoveredBarNodeId || state.ui.hoveredStubTargetId) {
          canvasStage.style.cursor = 'pointer';
        } else {
          canvasStage.style.cursor = '';
        }
      }
      return;
    }

    if (state.drag.pointerId != null && e.pointerId !== state.drag.pointerId) return;

    const primarySlopPx = e.pointerType === 'touch' ? TOUCH_DRAG_SLOP_PX : PRIMARY_DRAG_SLOP_PX;

    if (state.drag.kind === 'reanchor-note') {
      const dxScreen = sx - state.drag.startSx;
      const dyScreen = sy - state.drag.startSy;
      if (!state.drag.moved && Math.hypot(dxScreen, dyScreen) <= primarySlopPx) {
        return;
      }
      if (!state.drag.moved) {
        if (!state.drag.preSnap && state.drag.snapLabel) {
          state.drag.preSnap = captureSnapshot(state.drag.snapLabel);
        }
        state.drag.moved = true;
        canvasStage.classList.add('is-dragging');
        canvasStage.style.cursor = '';
      }
      const world = renderer.screenToWorld(sx, sy, state.camera);
      let matchedNode = null;
      if (state.scene) {
        const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
          it.kind === 'node' || it.kind === 'bar' || it.kind === 'stub'
        );
        if (hit) {
          matchedNode = hit.kind === 'node'
            ? hit.ref
            : hit.kind === 'bar'
              ? state.scene.nodesById.get(hit.ref.nodeId)
              : state.scene.nodesById.get(hit.ref.targetNodeId);
        }
      }
      state.drag.targetNodeId = matchedNode ? matchedNode.id : null;
      state.ui.connectTargetNodeId = state.drag.targetNodeId;
      state.ui.activeNoteAnchorDrag = {
        noteId: state.drag.noteRef.id,
        color: state.drag.noteRef.color || 'slate',
        x1: state.drag.wireStartX,
        y1: state.drag.wireStartY,
        x2: matchedNode ? matchedNode.cx : world.x,
        y2: matchedNode ? matchedNode.cy : world.y,
        hasTarget: Boolean(matchedNode),
      };
      return;
    }

    if (state.drag.kind === 'connect-lemma') {
      const world = renderer.screenToWorld(sx, sy, state.camera);
      let matchedTarget = null;
      if (state.scene) {
        const hit = state.scene.rtree.hitTest(world.x, world.y, (it) =>
          (it.kind === 'node' && it.ref.canEdit && it.ref.treeId !== state.drag.fromTreeId) ||
          (it.kind === 'bar' && it.ref.status === 'open') ||
          (it.kind === 'stub' && it.ref.status === 'open')
        );
        if (hit) {
          const candNode = hit.kind === 'bar'
            ? state.scene.nodesById.get(hit.ref.nodeId)
            : hit.kind === 'stub'
              ? state.scene.nodesById.get(hit.ref.targetNodeId)
              : hit.ref;
          if (candNode && candNode.canEdit && candNode.treeId !== state.drag.fromTreeId) {
            matchedTarget = candNode;
          }
        }
      }
      state.drag.targetNodeId = matchedTarget ? matchedTarget.id : null;
      state.ui.connectTargetNodeId = state.drag.targetNodeId;
      let snapEp = null;
      if (matchedTarget && state.scene) {
        const fromTree = state.scene.treesById.get(state.drag.fromTreeId) || null;
        const fromCap = state.scene.captions.find((c) => c.treeId === state.drag.fromTreeId) || null;
        snapEp = computeLemmaLinkEndpoints(fromTree, fromCap, matchedTarget, {
          typoScale: getTypographyMetrics().scale,
        });
      }
      const wireCurve = snapEp || computeSmoothWireCurve(
        state.drag.startX,
        state.drag.startY,
        matchedTarget ? matchedTarget.cx : world.x,
        matchedTarget ? matchedTarget.cy : world.y,
      );
      state.ui.activeConnectDrag = {
        fromTreeId: state.drag.fromTreeId,
        x1: wireCurve.x1,
        y1: wireCurve.y1,
        cp1x: wireCurve.cp1x,
        cp1y: wireCurve.cp1y,
        cp2x: wireCurve.cp2x,
        cp2y: wireCurve.cp2y,
        x2: wireCurve.x2,
        y2: wireCurve.y2,
        hasTarget: Boolean(matchedTarget),
      };
      return;
    }

    const dxScreen = sx - state.drag.startSx;
    const dyScreen = sy - state.drag.startSy;
    const exceededSlop = state.drag.isSecondary
      ? Math.hypot(dxScreen, dyScreen) > RIGHT_DRAG_SLOP_PX
      : Math.hypot(dxScreen, dyScreen) > primarySlopPx;
    if (exceededSlop) {
      clearTouchLongPress();
    }

    if (state.drag.kind === 'click-target') {
      if (exceededSlop && !state.drag.moved) {
        state.drag.moved = true;
      }
      return;
    }

    if (state.drag.kind === 'marquee') {
      if (!state.drag.moved && !exceededSlop) return;
      if (!state.drag.moved) {
        state.drag.moved = true;
        canvasStage.classList.add('is-marquee');
        clearCanvasHoverState();
      }
      const curWorld = renderer.screenToWorld(sx, sy, state.camera);
      const box = normalizeMarqueeBox(state.drag.startWx, state.drag.startWy, curWorld.x, curWorld.y);
      state.ui.activeMarquee = box;
      const { treeIds, noteIds } = queryMarqueeSelection(state.scene, box, {
        baseTreeIds: state.drag.baseTreeIds,
        baseNoteIds: state.drag.baseNoteIds,
        scratch: marqueeQueryScratch,
      });
      setBoardSelection(treeIds, noteIds);
      return;
    }

    if (exceededSlop && !state.drag.moved) {
      if (!state.drag.preSnap && state.drag.snapLabel) {
        state.drag.preSnap = captureSnapshot(state.drag.snapLabel);
      }
      if (state.drag.kind === 'shift-select') {
        ensureBoardEntitySelected(state.drag.entity);
        state.drag.kind = 'multi-move';
      }
      state.drag.moved = true;
      canvasStage.classList.add('is-dragging');
      canvasStage.style.cursor = '';
      if (state.drag.kind === 'pan') {
        state.ui.hoveredNodeId = null;
        state.ui.hoveredBarNodeId = null;
        state.ui.hoveredStubTargetId = null;
        state.ui.hoveredCapPortTreeId = null;
        state.ui.hoveredSymbol = '';
      } else if (state.drag.kind === 'multi-move') {
        state.drag.origins = captureMultiMoveOrigins(
          state.forest,
          state.scene,
          state.layout,
          state.ui.selectedTreeIds,
          state.ui.selectedNoteIds,
        );
        for (const nid of state.ui.selectedNoteIds) {
          if (state.ui.noteSprings.delete(nid)) noteSpringEpoch++;
        }
        state.ui.passiveMoveTreeIds = state.ui.selectedTreeIds.size > 0
          ? new Set(state.ui.selectedTreeIds)
          : null;
        seedNoteSpringsForActiveDrag();
      } else if (state.drag.kind === 'tree') {
        materializeAllAutoTreeOffsets();
        const curOff = getTreeOffset(state.layout, state.drag.treeRef) || { x: 0, y: 0 };
        setTreeOffset(state.layout, state.drag.treeRef, { ...curOff });
        state.drag.origX = curOff.x;
        state.drag.origY = curOff.y;
        state.ui.passiveMoveTreeIds = state.drag.treeRef.id ? new Set([state.drag.treeRef.id]) : null;
        seedNoteSpringsForActiveDrag();
      } else if (state.drag.kind === 'branch') {
        materializeAllAutoTreeOffsets();
        const nid = state.drag.nodeRef.id;
        const curPin = state.layout.nodeOffsets[nid] || { x: 0, y: 0 };
        state.layout.nodeOffsets[nid] = { ...curPin };
        state.drag.origX = curPin.x;
        state.drag.origY = curPin.y;
        state.ui.passiveMoveBranchId = nid;
        seedNoteSpringsForActiveDrag();
      }
    }
    if (!state.drag.moved) return;

    const dxWorld = dxScreen / state.camera.zoom;
    const dyWorld = dyScreen / state.camera.zoom;

    if (state.drag.kind === 'pan') {
      const desiredX = state.drag.origX - dxWorld;
      const desiredY = state.drag.origY - dyWorld;
      recordPanSample(panVelocityBuf, sx, sy, performance.now());
      if (state.reducedMotion) {
        state.camera.panSmooth.active = false;
        state.camera.x = desiredX;
        state.camera.y = desiredY;
      } else {
        const ps = state.camera.panSmooth;
        ps.targetX = desiredX;
        ps.targetY = desiredY;
        ps.tau = PAN_DRAG_TAU;
        ps.active = true;
      }
    } else if (state.drag.kind === 'multi-move') {
      applyMultiMoveDelta(state.layout, state.drag.origins, dxWorld, dyWorld);
      scheduleSceneRebuild({ geometryOnly: true });
    } else if (state.drag.kind === 'tree') {
      setTreeOffset(state.layout, state.drag.treeRef, {
        x: Math.round(state.drag.origX + dxWorld),
        y: Math.round(state.drag.origY + dyWorld),
      });
      scheduleSceneRebuild({ geometryOnly: true });
    } else if (state.drag.kind === 'branch') {
      const nid = state.drag.nodeRef.id;
      state.draggingPinnedId = nid;
      state.drag.lastTargetWorldCx = state.drag.origWorldCx + dxWorld;
      state.drag.lastTargetWorldCy = state.drag.origWorldCy + dyWorld;
      state.drag.lastDxWorld = dxWorld;
      state.drag.lastDyWorld = dyWorld;
      state.layout.nodeOffsets[nid] = {
        x: Math.round(state.drag.origX + dxWorld),
        y: Math.round(state.drag.origY + dyWorld),
      };
      scheduleSceneRebuild({ geometryOnly: true });
    } else if (state.drag.kind === 'note') {
      if (state.drag.resolvedAnchorId) {
        const anchorNode = state.scene?.nodesById.get(state.drag.resolvedAnchorId);
        const nextOx = Math.round(state.drag.origOffsetX + dxWorld);
        const nextOy = Math.round(state.drag.origOffsetY + dyWorld);
        state.drag.noteRef.anchorNodeId = state.drag.resolvedAnchorId;
        state.drag.noteRef.offsetX = nextOx;
        state.drag.noteRef.offsetY = nextOy;
        if (anchorNode) {
          state.drag.noteRef.x = Math.round(anchorNode.cx + nextOx);
          state.drag.noteRef.y = Math.round(anchorNode.cy + nextOy);
        }
      } else {
        state.drag.noteRef.x = Math.round(state.drag.origX + dxWorld);
        state.drag.noteRef.y = Math.round(state.drag.origY + dyWorld);
      }
      scheduleSceneRebuild({ geometryOnly: true });
    }
  });

  const endDrag = async (e) => {
    const wasTrackedTouch = Boolean(e?.pointerId != null && activeTouchPointers.has(e.pointerId));
    const isTouchEvent = e?.pointerType === 'touch' || wasTrackedTouch;
    if (wasTrackedTouch) {
      activeTouchPointers.delete(e.pointerId);
      try { canvasStage.releasePointerCapture(e.pointerId); } catch {}
    }
    if (activeTouchPointers.size === 0) {
      clearTouchLongPress();
    }

    if (e?.pointerId != null && e.pointerId === longPressConsumedPointerId) {
      longPressConsumedPointerId = null;
      if (e.type === 'pointerup') {
        suppressLongPressClick = true;
      }
      return;
    }

    if (state.drag?.kind === 'pinch') {
      if (e?.type === 'lostpointercapture' && !wasTrackedTouch) {
        return;
      }
      clearTouchLongPress();
      lastTouchTap = null;
      if (activeTouchPointers.size >= 2) {
        beginPinchFromActiveTouches();
        return;
      }
      if (activeTouchPointers.size === 1) {
        const [remId, remPt] = activeTouchPointers.entries().next().value;
        state.camera.panSmooth.active = false;
        resetPanVelocityBuffer(panVelocityBuf);
        recordPanSample(panVelocityBuf, remPt.sx, remPt.sy, performance.now());
        state.drag = {
          kind: 'pan',
          pointerId: remId,
          pointerType: 'touch',
          startSx: remPt.sx,
          startSy: remPt.sy,
          origX: state.camera.x,
          origY: state.camera.y,
          moved: true,
          clearSelectionOnClick: false,
        };
        return;
      }
      clearActiveDragTransientState();
      return;
    }

    if (!state.drag) return;
    if (state.drag.pointerId != null && e?.pointerId != null && e.pointerId !== state.drag.pointerId) return;
    clearTouchLongPress();
    flushPendingSceneRebuild();

    const wasMoved = state.drag.moved;
    if (wasMoved && isTouchEvent) {
      lastTouchTap = null;
    }
    const dragKind = state.drag.kind;
    const isSecondary = Boolean(state.drag.isSecondary);
    const clickAction = state.drag.clickAction || null;
    const clickSelectNodeId = state.drag.clickSelectNodeId || '';
    const clearSelectionOnClick = Boolean(state.drag.clearSelectionOnClick);
    const shiftEntity = state.drag.entity || null;
    const marqueeAdditive = Boolean(state.drag.additive);
    const marqueeBaseTrees = state.drag.baseTreeIds || null;
    const marqueeBaseNotes = state.drag.baseNoteIds || null;
    const draggedNodeRef = state.drag.nodeRef;
    const draggedNoteRef = state.drag.noteRef;
    const draggedSceneNote = state.drag.sceneNote;
    const clickInspectNodeId = state.drag.clickInspectNodeId || '';
    const connectFromName = state.drag.fromTreeName;
    const connectTargetId = state.drag.targetNodeId;
    const preSnap = state.drag.preSnap;
    const releasePtrId = state.drag.pointerId;
    const isCanceled = e?.type === 'pointercancel';
    clearActiveDragTransientState();
    if (releasePtrId != null) {
      try { canvasStage.releasePointerCapture(releasePtrId); } catch {}
    }
    if (!isTouchEvent && e?.type === 'pointerup' && !isPanModeActive() && Number.isFinite(e.clientX) && Number.isFinite(e.clientY)) {
      if (!isStageChromeTarget(e.target) && !e.target?.closest?.('.v-board-note')) {
        const rect = getStageRect();
        const world = renderer.screenToWorld(e.clientX - rect.left, e.clientY - rect.top, state.camera);
        state.ui.hoveredSymbol = resolveHoveredSubexprAtWorld(world);
      } else {
        state.ui.hoveredSymbol = '';
      }
    } else if (isTouchEvent || isCanceled || isPanModeActive()) {
      state.ui.hoveredSymbol = '';
    }

    if (dragKind === 'marquee') {
      if (isCanceled) {
        if (marqueeBaseTrees && marqueeBaseNotes) {
          setBoardSelection(marqueeBaseTrees, marqueeBaseNotes);
        }
        return;
      }
      if (!wasMoved) {
        if (e?.type === 'pointerup' && !marqueeAdditive) {
          clearBoardSelection({ silent: false });
        }
        return;
      }
      if (state.ui.selectedTreeIds.size === 1 && state.ui.selectedNoteIds.size === 0) {
        const [onlyTid] = state.ui.selectedTreeIds;
        const lt = state.scene?.treesById?.get(onlyTid);
        if (lt?.rootPlaced) selectNode(lt.rootPlaced.id, false, false);
      }
      if (hasBoardSelection()) {
        announceStatus(describeBoardSelection());
      }
      return;
    }

    if (dragKind === 'shift-select') {
      if (!wasMoved && e?.type === 'pointerup' && shiftEntity) {
        toggleBoardEntitySelection(shiftEntity);
      }
      return;
    }

    if (dragKind === 'pan') {
      if (!wasMoved && clearSelectionOnClick && e?.type === 'pointerup') {
        clearBoardSelection({ silent: false });
      }
      if (wasMoved && e?.type === 'pointerup' && !state.reducedMotion) {
        const relVel = computePanReleaseScreenVelocity(panVelocityBuf, performance.now(), panRelVelScratch);
        if (relVel.vx !== 0 || relVel.vy !== 0) {
          const z = Math.max(0.08, state.camera.zoom || 1);
          const ps = state.camera.panSmooth;
          ps.targetX = state.camera.x - (relVel.vx / z) * PAN_GLIDE_TAU;
          ps.targetY = state.camera.y - (relVel.vy / z) * PAN_GLIDE_TAU;
          ps.tau = PAN_GLIDE_TAU;
          ps.active = true;
        }
      } else if (e?.type === 'pointercancel') {
        state.camera.panSmooth.active = false;
      }
      resetPanVelocityBuffer(panVelocityBuf);
    }

    if (isSecondary) {
      suppressNextContextMenuUntil = performance.now() + 350;
      if (!wasMoved && e?.type === 'pointerup') {
        openStageContextMenuAt(e.clientX, e.clientY);
      }
      return;
    }

    if (isCanceled) {
      rollbackCancelledDragLayout(wasMoved, dragKind, preSnap);
      return;
    }

    if (dragKind === 'reanchor-note') {
      if (!wasMoved && e?.type === 'pointerup') {
        const resolvedId = draggedSceneNote?.resolvedAnchorId;
        if (resolvedId) {
          inspectAnchoredSequent(resolvedId, { announce: true });
        } else {
          announceStatus('Drag ○ port onto any sequent to anchor this note');
        }
        return;
      }
      if (wasMoved && connectTargetId && draggedNoteRef && draggedSceneNote) {
        const targetNode = state.scene?.nodesById.get(connectTargetId);
        if (targetNode) {
          draggedNoteRef.anchorNodeId = targetNode.id;
          draggedNoteRef.offsetX = Math.round(draggedSceneNote.x - targetNode.cx);
          draggedNoteRef.offsetY = Math.round(draggedSceneNote.y - targetNode.cy);
          draggedNoteRef.x = Math.round(draggedSceneNote.x);
          draggedNoteRef.y = Math.round(draggedSceneNote.y);
          if (preSnap) commitUndoSnapshot(preSnap);
          rebuildScene();
          ws.scheduleLayoutAutoSave(state.layout);
          selectNode(targetNode.id, false);
          announceStatus(`Anchored note to ⊢ ${targetNode.goal}`);
        }
      }
      return;
    }

    if (dragKind === 'connect-lemma') {
      if (connectFromName && connectTargetId) {
        await mutateProof({
          operation: 'connect_lemma',
          declName: connectFromName,
          nodeId: connectTargetId,
        }).catch(() => {});
      }
      return;
    }

    if (!wasMoved && e?.type === 'pointerup') {
      if (clearSelectionOnClick) {
        clearBoardSelection();
      }
      if (clickSelectNodeId) {
        selectNode(clickSelectNodeId, false);
      }
    }

    if (!wasMoved && dragKind === 'note' && clickInspectNodeId && e?.type === 'pointerup') {
      inspectAnchoredSequent(clickInspectNodeId, { announce: true });
      return;
    }

    if (!wasMoved && e?.type === 'pointerup' && clickAction) {
      lastTouchTap = null;
      if (clickAction.kind === 'fold-bar') {
        toggleFoldNode(clickAction.nodeId);
      }
      return;
    }

    if (
      !wasMoved &&
      isTouchEvent &&
      !lastTouchStartedOnNote &&
      e?.type === 'pointerup' &&
      !isPanModeActive() &&
      Number.isFinite(e.clientX) &&
      Number.isFinite(e.clientY)
    ) {
      const nowUp = performance.now();
      if (nowUp - lastTouchDownTs <= 300) {
        if (
          lastTouchTap &&
          nowUp - lastTouchTap.time <= TOUCH_DOUBLE_TAP_MS &&
          Math.hypot(e.clientX - lastTouchTap.clientX, e.clientY - lastTouchTap.clientY) <= TOUCH_DOUBLE_TAP_DIST_PX
        ) {
          lastTouchTap = null;
          if (activateStageDoubleHitAt(e.clientX, e.clientY)) {
            lastTouchDoubleTapTs = nowUp;
          }
        } else {
          lastTouchTap = { time: nowUp, clientX: e.clientX, clientY: e.clientY };
        }
      } else {
        lastTouchTap = null;
      }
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

    if (wasMoved && dragKind !== 'pan' && dragKind !== 'click-target' && preSnap) {
      commitUndoSnapshot(preSnap);
      ws.scheduleLayoutAutoSave(state.layout);
      if (dragKind === 'multi-move') {
        announceStatus(`Moved ${describeBoardSelection().replace(/^Selected /, '')}`);
      }
    }
    if (wasMoved && dragKind === 'branch' && state.ui.selectedNodeId) {
      const updated = state.scene?.nodesById.get(state.ui.selectedNodeId);
      if (updated) renderInspector(updated);
    }
  };
  let miniDragging = false;
  let miniPointerId = null;
  let miniIsSecondary = false;

  canvasStage.addEventListener('pointerup', endDrag);
  canvasStage.addEventListener('pointercancel', endDrag);
  canvasStage.addEventListener('lostpointercapture', endDrag);
  canvasStage.addEventListener('pointerleave', () => {
    if (!state.drag) {
      clearCanvasHoverState();
    }
  });
  const pruneEndedWindowTouch = (e) => {
    if (e.pointerId != null && activeTouchPointers.has(e.pointerId)) {
      endDrag(e);
    }
  };
  window.addEventListener('pointerup', pruneEndedWindowTouch);
  window.addEventListener('pointercancel', pruneEndedWindowTouch);
  window.addEventListener('blur', () => {
    clearTouchLongPress();
    activeTouchPointers.clear();
    longPressConsumedPointerId = null;
    if (state.drag) endDrag({ type: 'pointercancel' });
  });

  // Suppress native browser context menu anywhere in the window during or right after a right-drag pan
  window.addEventListener('contextmenu', (e) => {
    if (
      state.drag?.isSecondary ||
      (miniDragging && miniIsSecondary) ||
      performance.now() < suppressNextContextMenuUntil
    ) {
      e.preventDefault();
      e.stopPropagation();
    }
  }, true);

  // Prevent native context menu on the whiteboard while preserving keyboard ContextMenu / Shift+F10 access
  canvasStage.addEventListener('contextmenu', (e) => {
    if (isStageChromeTarget(e.target)) return;
    const activeTextEl = e.target.closest('textarea, input, [contenteditable="true"]');
    if (activeTextEl && document.activeElement === activeTextEl) return;
    if (!state.scene) return;

    e.preventDefault();
    if (state.drag?.isSecondary || performance.now() < suppressNextContextMenuUntil) return;

    // Keyboard ContextMenu / Shift+F10 invocation (no secondary pointerdown gesture)
    if (e.button === 0 && !e.ctrlKey) {
      const rect = canvasStage.getBoundingClientRect();
      let cx = e.clientX;
      let cy = e.clientY;
      if (cx <= 0 && cy <= 0) {
        const selNode = state.ui.selectedNodeId ? state.scene.nodesById.get(state.ui.selectedNodeId) : null;
        if (selNode) {
          const sp = renderer.worldToScreen(selNode.cx, selNode.cy, state.camera);
          cx = Math.round(rect.left + clamp(sp.x, 24, Math.max(24, rect.width - 24)));
          cy = Math.round(rect.top + clamp(sp.y, 24, Math.max(24, rect.height - 24)));
        } else {
          cx = Math.round(rect.left + rect.width * 0.5);
          cy = Math.round(rect.top + rect.height * 0.5);
        }
      }
      openStageContextMenuAt(cx, cy, { fromKeyboard: true });
    }
  });

  // Minimap click / drag navigation (supports both left-drag and right-drag)
  const jumpFromMinimap = (e) => {
    const t = renderer.minimapTransform;
    if (!t) return;
    const rect = minimapCanvas.getBoundingClientRect();
    const mx = (e.clientX - rect.left) * renderer.dpr;
    const my = (e.clientY - rect.top) * renderer.dpr;
    state.camera.animating = false;
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    state.camera.x = (mx - t.mw * 0.5) / t.scale + t.cx;
    state.camera.y = (my - t.mh * 0.5) / t.scale + t.cy;
  };
  const stopMiniDrag = (e) => {
    if (!miniDragging) return;
    if (miniPointerId != null && e?.pointerId != null && e.pointerId !== miniPointerId) return;
    const wasSec = miniIsSecondary;
    const relId = miniPointerId;
    miniDragging = false;
    miniPointerId = null;
    miniIsSecondary = false;
    if (relId != null) {
      try { minimapCanvas.releasePointerCapture(relId); } catch {}
    }
    if (wasSec) {
      suppressNextContextMenuUntil = performance.now() + 350;
    }
  };
  minimapCanvas.addEventListener('contextmenu', (e) => e.preventDefault());
  minimapCanvas.addEventListener('pointerdown', (e) => {
    if (e.button !== 0 && e.button !== 2) return;
    miniDragging = true;
    miniPointerId = e.pointerId;
    miniIsSecondary = e.button === 2;
    try { minimapCanvas.setPointerCapture(e.pointerId); } catch {}
    jumpFromMinimap(e);
  });
  minimapCanvas.addEventListener('pointermove', (e) => {
    if (miniDragging && (miniPointerId == null || e.pointerId === miniPointerId)) {
      jumpFromMinimap(e);
    }
  });
  minimapCanvas.addEventListener('pointerup', stopMiniDrag);
  minimapCanvas.addEventListener('pointercancel', stopMiniDrag);
  minimapCanvas.addEventListener('lostpointercapture', stopMiniDrag);
}

function materializeAllAutoTreeOffsets() {
  materializeAutoTreeOffsets(state.forest, state.scene, state.layout);
}

function toggleFoldNode(nodeId) {
  if (!state.forest) return;
  for (const t of state.forest.trees) {
    const n = t.nodes.find((x) => x.id === nodeId);
    if (n && n.premiseIds && n.premiseIds.length > 0) {
      const nextFolded = !state.layout.foldedNodes[nodeId];
      pushCurrentStateToUndo(nextFolded ? 'Fold subtree' : 'Unfold subtree');
      if (nextFolded) state.layout.foldedNodes[nodeId] = true;
      else delete state.layout.foldedNodes[nodeId];
      clearNoteSprings();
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

let activeNoteEdit = null;

function flushActiveNoteEdit({ save = true, card = null, noteId = '' } = {}) {
  if (!activeNoteEdit) return false;
  const targetId = noteId || activeNoteEdit.noteId;
  if (targetId !== activeNoteEdit.noteId) return false;

  const nt = state.layout?.notes?.find((n) => n.id === activeNoteEdit.noteId);
  const mountedCard = card || renderer?.mountedNotes?.get(activeNoteEdit.noteId) || null;
  let changed = false;
  if (nt) {
    if ((nt.body ?? '') !== activeNoteEdit.origBody) {
      commitUndoSnapshot(activeNoteEdit.snap);
      if (save) {
        ws.scheduleLayoutAutoSave(state.layout);
      }
      changed = true;
    }
    if (mountedCard) {
      const footH = mountedCard.querySelector('.v-note-foot')?.offsetHeight || 0;
      const restingPx = Math.max(0, mountedCard.offsetHeight - footH);
      if (restingPx > 0 && state.camera.zoom > 0) {
        nt._worldH = Math.round(restingPx / state.camera.zoom);
      }
      mountedCard.classList.remove('is-editing');
    }
    if (state.forest) {
      rebuildScene();
    }
  }
  if (state.ui.focusedNoteId === activeNoteEdit.noteId) {
    state.ui.focusedNoteId = null;
    const hovNt = state.ui.hoveredNoteId
      ? state.scene?.notes?.find((n) => n.id === state.ui.hoveredNoteId)
      : null;
    state.ui.hoveredNoteAnchorNodeId = hovNt?.resolvedAnchorId || null;
  }
  activeNoteEdit = null;
  return changed;
}

function inspectAnchoredSequent(nodeId, { announce = false } = {}) {
  if (!nodeId) return;
  selectNode(nodeId, false);
  const targetNode = state.scene?.nodesById.get(nodeId);
  if (targetNode) {
    ensureNodeVisibleInStage(targetNode, { minZoom: 0.72 });
  }
  setPaneVisibility({ inspectorOpen: true });
  if (announce) {
    announceStatus(`Focused anchored sequent ⊢ ${targetNode?.goal || ''}`);
  }
}

function anchorNoteToNearestSequent(noteId) {
  const nt = state.layout.notes?.find((n) => n.id === noteId);
  const sceneNt = state.scene?.notes?.find((n) => n.id === noteId);
  if (!nt || !sceneNt) return false;
  const nearest = findNearestVisibleSequent(sceneNt.x + sceneNt.w * 0.5, sceneNt.y + 24);
  if (!nearest) return false;
  pushCurrentStateToUndo('Anchor note to sequent');
  nt.anchorNodeId = nearest.id;
  nt.offsetX = Math.round(sceneNt.x - nearest.cx);
  nt.offsetY = Math.round(sceneNt.y - nearest.cy);
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  selectNode(nearest.id, false);
  announceStatus(`Anchored note to ⊢ ${nearest.goal}`);
  return true;
}

function setBoardNoteColor(noteId, nextColor, card = null) {
  if (!ws.session.canExecute || !state.layout.notes || !nextColor) return;
  const nt = state.layout.notes.find((n) => n.id === noteId);
  if (!nt) return;
  const normalizedCur = normalizeNoteColor(nt.color);
  const normalizedNext = normalizeNoteColor(nextColor);
  if (normalizedCur === normalizedNext) return;

  if (activeNoteEdit && activeNoteEdit.noteId === noteId) {
    if ((nt.body ?? '') !== activeNoteEdit.origBody) {
      commitUndoSnapshot(activeNoteEdit.snap);
    }
  }
  pushCurrentStateToUndo('Change note color');
  nt.color = normalizedNext;
  if (activeNoteEdit && activeNoteEdit.noteId === noteId) {
    activeNoteEdit = {
      noteId,
      snap: captureSnapshot('Edit note'),
      origBody: nt.body ?? '',
    };
  }
  if (card) {
    card.dataset.color = normalizedNext;
    card.querySelectorAll('.v-note-swatch').forEach((sw) => {
      sw.setAttribute('aria-pressed', String(sw.dataset.noteColor === normalizedNext));
    });
  }
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
}

function deleteBoardNote(noteId) {
  if (!ws.session.canExecute || !state.layout.notes) return;
  pushCurrentStateToUndo('Remove note');
  state.layout.notes = state.layout.notes.filter((n) => n.id !== noteId);
  if (state.ui.noteSprings.delete(noteId)) noteSpringEpoch++;
  if (state.ui.hoveredNoteId === noteId) {
    state.ui.hoveredNoteId = null;
    state.ui.hoveredNoteAnchorNodeId = null;
  }
  if (state.ui.focusedNoteId === noteId) {
    state.ui.focusedNoteId = null;
    state.ui.hoveredNoteAnchorNodeId = null;
  }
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
  tutorialCtl?.notifyNodeSelected(node);
  notifyExtensionSelectionChanged();

  if (fly) {
    flyToWorld(node.cx, node.cy, 0.95);
  }
}

async function triggerNodeRuleAction(nodeId, ruleIdx, { selectAndOpenInspector = false } = {}) {
  const node = state.scene?.nodesById.get(nodeId);
  const act = node?.actions?.[Number(ruleIdx)];
  if (!node || !act) return;
  if (act.needsInput) {
    if (selectAndOpenInspector) {
      selectNode(nodeId, false);
    }
    state.ui.pendingParamAction = act;
    renderInspector(node);
    if (selectAndOpenInspector) {
      setPaneVisibility({ inspectorOpen: true });
    }
    document.getElementById('insp-param-input')?.focus();
    return;
  }
  await mutateProof({
    operation: 'apply_tactic',
    nodeId: node.id,
    actionId: act.id,
    tactic: act.tactic,
  }).catch(() => {});
}

function wireInspectorActions() {
  attachMathAbbreviationInput(inspectorBody, {
    inputSelector: 'input.code-input',
    getProfile: () => sourceStudio.profile,
  });

  inspectorBody.addEventListener('click', async (e) => {
    if (e.target.closest('[data-action="retry-elaborate"]')) {
      await elaborateEditorSource(false);
      return;
    }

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

    const branchBtn = e.target.closest('[data-insp-branch-node]');
    if (branchBtn) {
      const targetId = branchBtn.dataset.inspBranchNode || '';
      if (targetId) {
        focusInspectorBranchNode(targetId);
      }
      return;
    }

    const ruleBtn = e.target.closest('[data-rule-idx]');
    if (ruleBtn && state.ui.selectedNodeId) {
      if (ruleBtn.getAttribute('aria-disabled') === 'true' || isBoardStale()) {
        announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) before applying rules`);
        return;
      }
      await triggerNodeRuleAction(state.ui.selectedNodeId, ruleBtn.dataset.ruleIdx);
      return;
    }

    const errPreClick = e.target.closest('#insp-kernel-error');
    if (errPreClick && !window.getSelection?.()?.toString()) {
      const copyBtn = errPreClick.closest('.insp-error-box')?.querySelector('button[command="--copy-text"]');
      if (copyBtn) {
        await copyFromTargetElement(copyBtn, errPreClick);
      }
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
    if (act === 'add-note') {
      addNoteForNode(nid, { autoZoom: true });
      return;
    }
    if (btn.getAttribute('aria-disabled') === 'true') {
      announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) first`);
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
        announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) before applying tactics`);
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
        announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) before applying rules`);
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

function unfoldAncestorsOfNode(targetNodeId) {
  if (!targetNodeId || !state.forest) return false;
  let unfoldedAny = false;
  for (const rawTree of state.forest.trees || []) {
    if (!Array.isArray(rawTree.nodes)) continue;
    const byId = new Map(rawTree.nodes.map((n) => [n.id, n]));
    const targetRaw = byId.get(targetNodeId);
    if (!targetRaw) continue;
    let curParent = targetRaw.parentId || '';
    const visited = new Set();
    while (curParent && !visited.has(curParent)) {
      visited.add(curParent);
      if (state.layout?.foldedNodes?.[curParent]) {
        if (!unfoldedAny) {
          pushCurrentStateToUndo('Unfold subtree');
        }
        delete state.layout.foldedNodes[curParent];
        unfoldedAny = true;
      }
      curParent = byId.get(curParent)?.parentId || '';
    }
    break;
  }
  if (unfoldedAny) {
    clearNoteSprings();
    rebuildScene();
    ws.scheduleLayoutAutoSave(state.layout);
  }
  return unfoldedAny;
}

function focusInspectorBranchNode(targetNodeId) {
  if (!targetNodeId || !state.forest) return;
  const hadInspectorFocus = Boolean(
    inspectorBody && document.activeElement && inspectorBody.contains(document.activeElement),
  );
  unfoldAncestorsOfNode(targetNodeId);
  selectNode(targetNodeId, false, true);
  const placed = state.scene?.nodesById.get(targetNodeId);
  if (placed) {
    ensureNodeVisibleInStage(placed, { minZoom: 0.72 });
    const loc = placed.sourceLine > 0 ? ` (L${placed.sourceLine})` : '';
    announceStatus(`Focused premise branch ⊢ ${placed.goal}${loc}`);
  }
  if (hadInspectorFocus && inspectorBody) {
    const nextTarget =
      inspectorBody.querySelector('.insp-branch-btn, .rule-chip:not([aria-disabled="true"]), #insp-tactic-input, .insp-actions button');
    nextTarget?.focus?.();
  }
}

function highlightInspectorCodeHTML(code, profile) {
  const src = String(code || '');
  if (!src) return '';
  const activeProfile = profile || sourceStudio?.profile || resolveLanguageProfile({
    language: state.forest?.language,
    filename: state.forest?.filename,
  });
  if (!activeProfile || typeof activeProfile.tokenize !== 'function') {
    return escapeHTML(src);
  }
  const tokens = activeProfile.tokenize(src);
  if (!tokens.length) return escapeHTML(src);

  let out = '';
  let cursor = 0;
  for (let i = 0; i < tokens.length; i++) {
    const tok = tokens[i];
    if (tok.start > cursor) {
      out += escapeHTML(src.slice(cursor, tok.start));
    }
    out += `<span class="syn-${escapeHTML(tok.kind)}">${escapeHTML(src.slice(tok.start, tok.end))}</span>`;
    cursor = tok.end;
  }
  if (cursor < src.length) {
    out += escapeHTML(src.slice(cursor));
  }
  return out;
}

function stepInspectorBracketDepth(ch, depth) {
  if (ch === '(' || ch === '[' || ch === '{' || ch === '⟨') return depth + 1;
  if (ch === ')' || ch === ']' || ch === '}' || ch === '⟩') return Math.max(0, depth - 1);
  return depth;
}

function splitTopLevelTacticSegments(line, profile) {
  const segs = [];
  let depth = 0;
  let segStart = -1;
  for (let i = 0; i < line.length; ) {
    const ch = line[i];
    if (depth === 0 && /\s/.test(ch)) {
      if (segStart >= 0) {
        segs.push(line.slice(segStart, i));
        segStart = -1;
      }
      i++;
      continue;
    }
    if (segStart < 0) segStart = i;
    const inert = scanInertToken(line, i, profile);
    if (inert) {
      i = inert.end;
      continue;
    }
    depth = stepInspectorBracketDepth(ch, depth);
    i++;
  }
  if (segStart >= 0) {
    segs.push(line.slice(segStart));
  }
  return segs;
}

function packTacticSegmentsLines(segs, maxCols, baseIndent = '') {
  if (segs.length <= 1) return baseIndent + (segs[0] || '');
  const contIndent = `${baseIndent}  `;
  const isLongBracketGroup = (s) =>
    s.length >= 24 && (s[0] === '(' || s[0] === '[' || s[0] === '{' || s[0] === '⟨');

  const lines = [];
  let curLine = `${baseIndent}${segs[0]}`;
  let startIdx = 1;
  if (segs.length >= 2 && !isLongBracketGroup(segs[1]) && (curLine.length + 1 + segs[1].length <= maxCols || segs.length > 2)) {
    curLine += ` ${segs[1]}`;
    startIdx = 2;
  }

  let prevSegWasLongGroup = false;
  for (let i = startIdx; i < segs.length; i++) {
    const seg = segs[i];
    const segLongGroup = isLongBracketGroup(seg);
    const fitsOnCurrent =
      lines.length > 0 &&
      !prevSegWasLongGroup &&
      !segLongGroup &&
      (curLine.length + 1 + seg.length <= maxCols);
    const fitsOnFirst =
      lines.length === 0 &&
      !segLongGroup &&
      (curLine.length + 1 + seg.length <= maxCols);

    if (fitsOnFirst || fitsOnCurrent) {
      curLine += ` ${seg}`;
      prevSegWasLongGroup = segLongGroup;
    } else {
      lines.push(curLine);
      curLine = `${contIndent}${seg}`;
      prevSegWasLongGroup = segLongGroup;
    }
  }
  lines.push(curLine);
  return lines.join('\n');
}

function formatStepTacticDisplay(ownTactic, profile) {
  const text = String(ownTactic || '').trim();
  if (!text) return '';
  if (text.includes('\n')) return text;

  const lineComment = profile?.lineComment || '--';
  if (lineComment && text.startsWith(lineComment)) {
    return text;
  }

  const MAX_INLINE_COLS = 52;
  if (text.length <= MAX_INLINE_COLS) {
    return text;
  }

  const headMatch = /^([A-Za-z_\u0370-\u03FF][A-Za-z0-9_'?!₀-₉]*)\b/.exec(text);
  const head = headMatch ? headMatch[1] : '';

  // 1. Cut / local binding declarations (`have h : T := by`, `let x : T := ...`, `suffices h : T by`)
  if (head === 'have' || head === 'let' || head === 'suffices') {
    let depth = 0;
    let colonIdx = -1;
    let assignIdx = -1;
    for (let i = head.length; i < text.length; ) {
      const inert = scanInertToken(text, i, profile);
      if (inert) {
        i = inert.end;
        continue;
      }
      if (depth === 0) {
        if (text[i] === ':' && text[i + 1] === '=') {
          if (assignIdx < 0) assignIdx = i;
          i += 2;
          continue;
        }
        if (text[i] === ':' && colonIdx < 0) {
          colonIdx = i;
          break;
        }
      }
      depth = stepInspectorBracketDepth(text[i], depth);
      i++;
    }
    const splitEnd = colonIdx > 0 ? colonIdx + 1 : (assignIdx > 0 ? assignIdx + 2 : -1);
    if (splitEnd > 0) {
      const lhs = text.slice(0, splitEnd).trim();
      const rhs = text.slice(splitEnd).trim();
      if (rhs) {
        const formattedRhs = rhs.length > MAX_INLINE_COLS - 2
          ? packTacticSegmentsLines(splitTopLevelTacticSegments(rhs, profile), MAX_INLINE_COLS, '  ')
          : `  ${rhs}`;
        return `${lhs}\n${formattedRhs}`;
      }
    }
  }

  // 2. Bracketed rewrite / simp rule lists (`rw [a, b, c] at h`, `simp only [a, b, c]`)
  if (head === 'rw' || head === 'rewrite' || head === 'erw' || head === 'rwa' || head === 'simp' || head === 'simp_all' || head === 'simpa' || head === 'dsimp') {
    let depth = 0;
    let openBr = -1;
    let closeBr = -1;
    const commas = [];
    for (let i = 0; i < text.length; ) {
      const inert = scanInertToken(text, i, profile);
      if (inert) {
        i = inert.end;
        continue;
      }
      if (depth === 0 && text[i] === '[' && openBr < 0) {
        openBr = i;
        depth = 1;
        i++;
        continue;
      }
      if (openBr >= 0 && closeBr < 0) {
        if (depth === 1 && text[i] === ',') {
          commas.push(i);
          i++;
          continue;
        }
        if (depth === 1 && text[i] === ']') {
          closeBr = i;
          depth = 0;
          break;
        }
      }
      depth = stepInspectorBracketDepth(text[i], depth);
      i++;
    }
    if (openBr >= 0 && closeBr > openBr && commas.length >= 1 && (closeBr - openBr) > 34) {
      const prefix = text.slice(0, openBr + 1).trim();
      const suffix = text.slice(closeBr).trim();
      const items = [];
      let prev = openBr + 1;
      for (const cIdx of commas) {
        items.push(text.slice(prev, cIdx).trim());
        prev = cIdx + 1;
      }
      const lastItem = text.slice(prev, closeBr).trim();
      if (lastItem) items.push(lastItem);
      if (items.length >= 2) {
        return `${prefix}\n  ${items.join(',\n  ')}\n${suffix}`;
      }
    }
  }

  // 3. General tactic / theorem application with top-level arguments
  const segs = splitTopLevelTacticSegments(text, profile);
  if (segs.length <= 1) return text;
  return packTacticSegmentsLines(segs, MAX_INLINE_COLS, '');
}

function formatInspectorRuleBadge(node, ownTactic) {
  if (node.ruleKind === 'open') {
    return { label: 'Open', isMuted: false };
  }
  const rawBadge = String(node.ruleName || '').trim();
  const cleanTac = String(ownTactic || '').trim();
  if (!rawBadge && !cleanTac) {
    return { label: node.declKind || 'Theorem', isMuted: true };
  }
  let badge = rawBadge;
  if (badge.startsWith('exact ')) {
    badge = 'exact';
  } else if (badge.startsWith('App (')) {
    badge = 'App';
  } else if (badge.startsWith('refine (')) {
    badge = 'refine';
  } else if (badge.startsWith("refine' (")) {
    badge = "refine'";
  } else if (node.ruleKind === 'rewrite' && badge.includes(' ')) {
    badge = badge.split(/\s+/)[0];
  }

  if (!badge || badge === cleanTac) {
    switch (node.ruleKind) {
      case 'axiom':
        badge = 'Axiom';
        break;
      case 'macro':
        badge = 'Auto';
        break;
      case 'intro':
        badge = 'Intro';
        break;
      case 'rewrite':
        badge = 'Rewrite';
        break;
      default:
        badge = rawBadge && rawBadge !== cleanTac ? rawBadge : 'Rule';
        break;
    }
  }
  return { label: badge, isMuted: false };
}

function summarizeSubtreeStatus(rawNodesById, startId) {
  let openCount = 0;
  let errorCount = 0;
  if (!rawNodesById || !startId) {
    return { tone: 'tone-proven', openCount: 0, errorCount: 0 };
  }
  const visited = new Set();
  const stack = [startId];
  while (stack.length > 0) {
    const nid = stack.pop();
    if (!nid || visited.has(nid)) continue;
    visited.add(nid);
    const cur = rawNodesById.get(nid);
    if (!cur) continue;
    if (cur.hasError || cur.status === 'error') errorCount++;
    else if (cur.status === 'open') openCount++;
    if (Array.isArray(cur.premiseIds)) {
      for (let i = 0; i < cur.premiseIds.length; i++) {
        stack.push(cur.premiseIds[i]);
      }
    }
  }
  const tone = errorCount > 0 ? 'tone-error' : (openCount > 0 ? 'tone-open' : 'tone-proven');
  return { tone, openCount, errorCount };
}

function buildInspectorBranchesHTML(node, rawNodesById) {
  const pids = Array.isArray(node.premiseIds) ? node.premiseIds : [];
  if (pids.length < 2) return '';

  const children = pids
    .map((pid) => rawNodesById?.get(pid) || state.scene?.nodesById.get(pid) || null)
    .filter(Boolean);
  if (children.length < 2) return '';

  const goalSet = new Set(children.map((ch) => String(ch.goal || '').trim()));
  const siblingsShareGoal = goalSet.size < children.length;

  const newNameSigs = children.map((ch) =>
    (ch.hypotheses || []).filter((h) => h.isNew).map((h) => h.name).join(',')
  );
  const nonEmptySigs = newNameSigs.filter(Boolean);
  const siblingsShareNewNames = new Set(nonEmptySigs).size < nonEmptySigs.length;

  const rowsHtml = children.map((ch, idx) => {
    const sub = summarizeSubtreeStatus(rawNodesById, ch.id);
    let label = String(ch.branchLabel || '').trim();
    if (!label) {
      const newHyps = (ch.hypotheses || []).filter((h) => h.isNew);
      if (newHyps.length > 0 && (siblingsShareGoal || node.ruleKind === 'structural')) {
        const desc = newHyps.slice(0, 2).map((h) =>
          siblingsShareNewNames ? `${h.name} : ${h.type}` : h.name
        ).join(', ');
        const suffix = newHyps.length > 2 ? ', …' : '';
        label = `· ${idx + 1} (${desc}${suffix})`;
      } else {
        label = `· ${idx + 1}`;
      }
    }

    let iconHtml = `<svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-check"></use></svg>`;
    let srStateHtml = `<span class="visually-hidden">Proven, </span>`;
    let pillHtml = '';
    if (sub.tone === 'tone-error') {
      iconHtml = `<span aria-hidden="true">!</span>`;
      srStateHtml = '';
      pillHtml = `<span class="insp-branch-pill tone-error">${sub.errorCount > 1 ? `${sub.errorCount} err` : 'error'}</span>`;
    } else if (sub.tone === 'tone-open') {
      iconHtml = `<svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-open-goal"></use></svg>`;
      srStateHtml = '';
      pillHtml = `<span class="insp-branch-pill tone-open">${sub.openCount > 1 ? `${sub.openCount} open` : 'open'}</span>`;
    }

    const locHtml = ch.sourceLine > 0
      ? `<span class="insp-branch-loc">L${ch.sourceLine}</span>`
      : '';

    return `<li class="insp-branch-item">
      <button type="button" class="insp-branch-btn" data-insp-branch-node="${escapeHTML(ch.id)}">
        <span class="insp-branch-icon ${sub.tone}">${iconHtml}</span>
        ${srStateHtml}
        <span class="insp-branch-label">${escapeHTML(label)}</span>
        <span class="insp-branch-sep" aria-hidden="true">→</span>
        <span class="insp-branch-goal">⊢ ${formatFormulaHTML(ch.goal)}</span>
        ${pillHtml}
        ${locHtml}
      </button>
    </li>`;
  }).join('');

  return `<ul class="insp-branch-list" role="list" aria-label="Premise branches">${rowsHtml}</ul>`;
}

function renderInspector(node) {
  if (!node) return;
  if (workspaceLayout?.classList.contains('drawer-collapsed')) {
    pendingInspectorNodeId = node.id;
    return;
  }
  pendingInspectorNodeId = null;

  const meta = statusBadgeMeta(node);
  const verdictMeta = verdictBadgeMeta(node.treeVerdict || 'verified');
  const stale = isBoardStale();
  inspRuleKind.textContent = `${node.treeName} · ${verdictMeta.label} · L${node.sourceLine}`;

  const hasErr = Boolean(node.hasError && node.errors?.length);
  const statusIconId = node.status === 'open' ? 'ico-open-goal' : 'ico-check';
  const statusTone = hasErr
    ? 'tone-error'
    : (node.status === 'open' ? 'tone-open' : 'tone-proven');

  const staleAttr = stale ? ' aria-disabled="true" aria-describedby="insp-stale-banner"' : '';
  const staleBannerHtml = stale
    ? `<div id="insp-stale-banner" class="insp-stale-banner">
         <span>Source edited — elaborate to sync board before applying rules.</span>
         <button type="button" class="flat-btn primary compact" data-insp-action="elaborate-now">Elaborate ${SHORTCUTS.mod}↵</button>
       </div>`
    : '';

  const hypsHtml = (node.hypotheses && node.hypotheses.length > 0)
    ? node.hypotheses.map((h) =>
        `<div class="${h.isNew ? 'insp-hyp-new' : ''}">${formatFormulaHTML(h.name)} : ${formatFormulaHTML(h.type)}</div>`
      ).join('')
    : `<div>∅ (empty context)</div>`;

  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();
  const canFold = node.premiseIds && node.premiseIds.length > 0;
  const foldBtn = canFold
    ? `<button type="button" class="flat-btn compact" data-insp-action="fold" data-node-id="${escapeHTML(node.id)}">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-fold"></use></svg>
         <span>${node.folded ? `Unfold (+${node.hiddenCount})` : 'Fold Premises'}</span>
       </button>`
    : '';
  const unpinBtn = node.isPinned
    ? `<button type="button" class="flat-btn compact" data-insp-action="unpin" data-node-id="${escapeHTML(node.id)}">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-arrange"></use></svg>
         <span>Snap Back</span>
       </button>`
    : '';
  const pruneBtn = (canMut && node.canPrune)
    ? `<button type="button" class="flat-btn compact danger-hover" data-insp-action="prune" data-node-id="${escapeHTML(node.id)}" title="Reset this tactic step and its premises back to an open sorry goal"${staleAttr}>
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-reset"></use></svg>
         <span>Reset to sorry</span>
       </button>`
    : '';
  const extractBtn = (canMut && node.canEdit && !hasErr)
    ? `<button type="button" class="flat-btn compact" data-insp-action="extract-lemma" data-node-id="${escapeHTML(node.id)}" title="Extract this open subgoal as a standalone theorem tree on the whiteboard"${staleAttr}>
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-extract"></use></svg>
         <span>Extract Theorem…</span>
       </button>`
    : '';
  const addNoteBtn = canExec
    ? `<button type="button" class="flat-btn compact" data-insp-action="add-note" data-node-id="${escapeHTML(node.id)}" title="Attach a comment note to this sequent (${SHORTCUTS.shiftPrefix}N)">
         <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-note"></use></svg>
         <span>Add Note</span>
       </button>`
    : '';
  const hasActionBtns = Boolean(foldBtn || unpinBtn || extractBtn || addNoteBtn || pruneBtn);
  const actionsRow = hasActionBtns ? `<div class="insp-actions">${foldBtn}${unpinBtn}${extractBtn}${addNoteBtn}${pruneBtn}</div>` : '';

  let errorBoxHtml = '';
  if (hasErr) {
    const combinedMsg = node.errors.map((d) => `L${d.line}: ${d.message}`).join('\n\n');
    const copyBtn = `
      <span class="copy-link-wrap insp-error-copy-wrap">
        <button
          type="button"
          class="flat-btn compact copy-link-btn insp-error-copy-btn"
          command="--copy-text"
          commandfor="insp-kernel-error"
          aria-label="Copy kernel error message"
          title="Copy error message"
        >
          <svg class="ui-icon copy-ico-default" width="12" height="12" aria-hidden="true"><use href="#ico-copy"></use></svg>
          <svg class="ui-icon copy-ico-done" width="12" height="12" aria-hidden="true"><use href="#ico-check"></use></svg>
          <span>Copy</span>
        </button>
        <span class="copy-tip" role="status"></span>
      </span>`;
    const undoBtn = history.canUndo
      ? `<button type="button" class="flat-btn compact" data-insp-action="undo" data-node-id="${escapeHTML(node.id)}">
           <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-undo"></use></svg>
           <span>Undo ${SHORTCUTS.mod}Z</span>
         </button>`
      : '';
    errorBoxHtml = `
      <div class="insp-error-box">
        <div class="insp-error-head">
          <span><span role="img" aria-label="Error">!</span> Kernel Error · L${node.errors[0].line}</span>
          <div class="insp-error-actions">${copyBtn}${undoBtn}</div>
        </div>
        <pre id="insp-kernel-error" class="insp-error-pre" title="Click to copy error message">${escapeHTML(combinedMsg)}</pre>
      </div>
    `;
  }

  const activeProfile = sourceStudio?.profile || resolveLanguageProfile({
    language: state.forest?.language,
    filename: state.forest?.filename,
  });
  const rawTree = state.forest?.trees?.find((t) => t.id === node.treeId) || null;
  const rawNodesById = rawTree?.nodes
    ? new Map(rawTree.nodes.map((n) => [n.id, n]))
    : null;
  const ownTactic = String(node.rawTactic || node.tactic || '').trim();
  const formattedTactic = formatStepTacticDisplay(ownTactic, activeProfile);
  const badgeMeta = formatInspectorRuleBadge(node, ownTactic);
  const badgeTone = badgeMeta.isMuted ? 'tone-muted' : statusTone;
  const isScrollableRulePre = formattedTactic.split('\n').length > 5 || formattedTactic.length > 220;
  const rulePreA11yAttrs = isScrollableRulePre
    ? ' role="region" aria-label="Inference tactic code" tabindex="0"'
    : '';
  const codeDisplayHtml = formattedTactic
    ? highlightInspectorCodeHTML(formattedTactic, activeProfile)
    : `<span class="syn-comment">${escapeHTML(node.treeName || 'declaration')}</span>`;
  const branchesHtml = buildInspectorBranchesHTML(node, rawNodesById);

  let editSectionHtml = '';
  if (canMut && node.canEdit) {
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
             <button type="submit" class="flat-btn primary">Apply</button>
             <button type="button" class="flat-btn" data-insp-action="cancel-param" data-node-id="${escapeHTML(node.id)}">Cancel</button>
           </div>
         </form>`
      : '';

    const singleLineOwnTac = ownTactic.replace(/\s+/g, ' ').trim();
    const prefillTac = state.ui.lastFailedTactic?.nodeId === node.id
      ? state.ui.lastFailedTactic.tactic
      : (hasErr && node.ruleKind !== 'open' ? (singleLineOwnTac || node.tactic || '') : '');
    const ariaInvalidAttr = hasErr
      ? ' aria-invalid="true" aria-describedby="insp-kernel-error"'
      : ' aria-invalid="false"';

    editSectionHtml = `
      <div class="insp-group">
        <span class="insp-k ${hasErr ? 'tone-error' : 'tone-open'}">
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-wand"></use></svg>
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
            <button type="submit" class="flat-btn primary"${staleAttr}>Apply</button>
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

  const axiomsGroupHtml = (node.treeVerdict === 'axiomatic' && Array.isArray(node.treeUsedAxioms) && node.treeUsedAxioms.length > 0)
    ? `<div class="insp-group">
         <span class="insp-k tone-axiomatic">Assumed Axioms (${node.treeUsedAxioms.length})</span>
         <div class="insp-axioms-list">${node.treeUsedAxioms.map((ax) =>
           `<span class="insp-axiom-chip"><span aria-hidden="true">◆</span><span>${escapeHTML(ax)}</span></span>`
         ).join('')}</div>
       </div>`
    : '';

  inspectorBody.innerHTML = `
    ${staleBannerHtml}
    <div class="insp-group">
      <span class="insp-k ${statusTone}">
        <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#${statusIconId}"></use></svg>
        <span>Rule · ${escapeHTML(meta.label)}</span>
      </span>
      <div class="insp-rule-card">
        <div class="insp-rule-step">
          <span class="insp-rule-badge" data-tone="${badgeTone}">${escapeHTML(badgeMeta.label)}</span>
          <pre class="insp-rule-pre"${rulePreA11yAttrs}><code class="insp-rule-code">${codeDisplayHtml}</code></pre>
        </div>
        ${branchesHtml}
      </div>
      ${lemmaRefsHtml}
      ${actionsRow}
    </div>
    ${axiomsGroupHtml}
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

function syncPlatformShortcutLabels() {
  const btnElab = document.getElementById('btn-elaborate');
  if (btnElab) btnElab.title = `Elaborate & save proof source (${SHORTCUTS.mod}Enter / ${SHORTCUTS.mod}S)`;
  if (btnUndo) btnUndo.title = `Undo (${SHORTCUTS.mod}Z)`;
  if (btnRedo) btnRedo.title = `Redo (${SHORTCUTS.modShift}Z)`;
  if (btnSourceNextIssue) btnSourceNextIssue.title = `Jump to next open goal or diagnostic (${SHORTCUTS.altKey}+Down)`;
  if (btnSourceOutline) btnSourceOutline.title = `Jump to declaration in current file (${SHORTCUTS.modShift}O)`;
  const btnNavBack = document.getElementById('btn-source-nav-back');
  const btnNavFwd = document.getElementById('btn-source-nav-forward');
  const btnFind = document.getElementById('btn-source-find');
  const btnPalette = document.getElementById('btn-code-palette');
  if (btnNavBack) btnNavBack.title = SHORTCUTS.isApple ? 'Navigate back (Ctrl + -)' : 'Navigate back (Ctrl+Alt+-)';
  if (btnNavFwd) btnNavFwd.title = SHORTCUTS.isApple ? 'Navigate forward (Ctrl + Shift + -)' : 'Navigate forward (Ctrl+Alt+Shift+-)';
  if (btnFind) btnFind.title = `Find & Replace in file (${SHORTCUTS.mod}F)`;
  if (btnPalette) btnPalette.title = `Quick Open, Symbols & Workspace Search (${SHORTCUTS.mod}P)`;

  document.querySelectorAll('[data-mod-kbd]').forEach((kbd) => {
    switch (kbd.dataset.modKbd) {
      case 'mod':
        kbd.textContent = SHORTCUTS.modKey;
        break;
      case 'alt':
        kbd.textContent = SHORTCUTS.altKey;
        break;
      case 'mod-click':
        kbd.textContent = `${SHORTCUTS.modKey}+Click`;
        break;
      case 'shift-z':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}Z`;
        break;
      case 'shift-n':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}N`;
        break;
      case 'shift-p':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}P`;
        break;
      case 'shift-f':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}F`;
        break;
      case 'shift-f12':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}F12`;
        break;
      case 'shift-tab':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}Tab`;
        break;
      case 'shift-right-click':
        kbd.textContent = `${SHORTCUTS.shiftPrefix}Right-Click`;
        break;
    }
  });
}

function wireToolbarAndShortcuts() {
  statZoom?.addEventListener('click', () => {
    if (Math.abs(state.camera.zoom - 1.0) < 0.005) return;
    setCameraTarget(state.camera.x, state.camera.y, 1.0);
    announceStatus('Reset zoom to 100%');
  });

  // Font Size Setting Controls (`80%` – `150%` across UI, Editor, and Derivation Trees)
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
  wirePopoverFallback(btnFontSize, fontSizePopover, {
    align: 'end',
    placement: 'below',
    gap: 6,
    fallbackWidth: 240,
  });
  wirePopoverFallback(btnSession, sessionPopover, {
    align: 'end',
    placement: 'below',
    gap: 6,
    fallbackWidth: 280,
  });

  // Upward-opening Board View Options Popover (Tree Orientation + Fold Deep Subtrees)
  const btnBoardView = document.getElementById('btn-board-view');
  const boardViewPopover = document.getElementById('board-view-popover');
  boardViewPopover?.addEventListener('toggle', (e) => {
    btnBoardView?.setAttribute('aria-expanded', String(e.newState === 'open'));
  });
  wirePopoverFallback(btnBoardView, boardViewPopover, {
    align: 'center',
    placement: 'above',
    gap: 8,
    fallbackWidth: 256,
  });

  // Theme toggle (Dark Graphite vs Paper Light) with fast GPU view-transition blend
  btnTheme?.addEventListener('click', (e) => {
    if (e.detail > 0) recordVtPointerEvent(e);
    const next = (pendingThemeTarget || state.ui.theme) === 'dark' ? 'light' : 'dark';
    toggleThemeWithTransition(next);
  });

  // Pointer mode buttons
  const modeBtns = document.querySelectorAll('[data-tool]');
  const btnToolSelect = document.querySelector('[data-tool="select"]');
  const btnToolPan = document.querySelector('[data-tool="pan"]');
  modeBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      const nextTool = btn.dataset.tool;
      if (nextTool === 'pan') {
        if (state.drag?.kind === 'marquee') {
          canvasStage.dispatchEvent(new PointerEvent('pointercancel', { pointerId: state.drag.pointerId }));
        }
        if (document.activeElement?.closest?.('.v-board-note')) {
          document.activeElement.blur();
        }
      }
      state.toolMode = nextTool;
      modeBtns.forEach((b) => b.setAttribute('aria-pressed', String(b === btn)));
      syncCanvasCursorMode();
    });
  });

  // Orientation toggles
  const btnGentzen = document.getElementById('btn-orient-gentzen');
  const btnTopdown = document.getElementById('btn-orient-topdown');
  const setOrientation = (orient) => {
    if (state.orientation === orient) return;
    pushCurrentStateToUndo('Change tree orientation');
    state.orientation = orient;
    syncOrientationButtons(orient);
    state.layout.treeOffsets = {};
    clearNoteSprings();
    rebuildScene();
    ws.scheduleLayoutAutoSave(state.layout);
    fitForestToScreen(false);
  };
  btnGentzen.addEventListener('click', () => setOrientation('gentzen'));
  btnTopdown.addEventListener('click', () => setOrientation('topdown'));

  // Compact Gamma toggle (pure display preference — preserves manual tree positions & clean Undo history)
  const btnGamma = document.getElementById('btn-compact-gamma');
  btnGamma.addEventListener('click', () => {
    state.ui.compactGamma = !state.ui.compactGamma;
    btnGamma.setAttribute('aria-pressed', String(state.ui.compactGamma));
    clearNoteSprings();
    rebuildScene();
    if (renderer.stageVisible) renderSceneNow();
    announceStatus(state.ui.compactGamma ? 'Compact context Γ enabled' : 'Expanded full context Γ');
  });

  // Cross-theorem Links toggle
  const btnLinks = document.getElementById('btn-toggle-links');
  btnLinks.addEventListener('click', () => {
    state.ui.showLinks = !state.ui.showLinks;
    btnLinks.setAttribute('aria-pressed', String(state.ui.showLinks));
    tutorialCtl?.notifyLinksToggled(state.ui.showLinks);
  });

  // Add New Theorem on Whiteboard
  document.getElementById('btn-new-theorem').addEventListener('click', () => {
    openNewTheoremModal();
  });

  btnUndo.addEventListener('click', () => performUndo());
  btnRedo.addEventListener('click', () => performRedo());

  // Add Standalone Whiteboard Note (independent world coordinates, focused immediately)
  document.getElementById('btn-add-note').addEventListener('click', () => {
    const pos = centeredCameraNotePos();
    addBoardNoteAt(pos.x, pos.y, { autoZoom: true, stagger: true });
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
    clearNoteSprings();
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
    clearNoteSprings();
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

  const isAnyDialogOpen = () => Boolean(document.querySelector('dialog[open]'));

  window.addEventListener('keydown', (e) => {
    if (isImeComposingEvent(e)) return;

    if (
      e.code === 'Space' &&
      !e.metaKey &&
      !e.ctrlKey &&
      !e.altKey &&
      !isEditingText(e.target) &&
      !isAnyDialogOpen() &&
      !isContextMenuOpen() &&
      !e.target?.closest?.('button, a, summary, select, details, [popover], dialog')
    ) {
      e.preventDefault();
      state.spaceHeld = true;
      syncCanvasCursorMode();
    }

    if (e.metaKey || e.ctrlKey) {
      const modLetter = !e.altKey ? resolveModLetterKey(e) : '';
      if (modLetter === 's') {
        e.preventDefault();
        if (!isAnyDialogOpen()) {
          saveAndElaborateCloud();
        }
        return;
      }
      if (modLetter === 'z') {
        const topMultiUndo = !e.shiftKey && history.undoStack[history.undoStack.length - 1]?.extraFiles?.length > 0;
        const topMultiRedo = e.shiftKey && history.redoStack[history.redoStack.length - 1]?.extraFiles?.length > 0;
        if (!isEditingText(e.target) || (e.target === leanEditor && !isBoardStale() && (topMultiUndo || topMultiRedo))) {
          e.preventDefault();
          if (e.shiftKey) performRedo();
          else performUndo();
          return;
        }
      }
      if (modLetter === 'y') {
        const topMultiRedo = history.redoStack[history.redoStack.length - 1]?.extraFiles?.length > 0;
        if (!isEditingText(e.target) || (e.target === leanEditor && !isBoardStale() && topMultiRedo)) {
          e.preventDefault();
          performRedo();
          return;
        }
      }
      if (
        !isEditingText(e.target) &&
        !isAnyDialogOpen() &&
        !isContextMenuOpen() &&
        !isPanModeActive() &&
        !e.shiftKey &&
        modLetter === 'a' &&
        !e.target?.closest?.('#inspector-pane, #source-pane, dialog, [popover]')
      ) {
        const domSel = window.getSelection?.();
        const hasInspectorTextSel = Boolean(
          domSel && !domSel.isCollapsed && domSel.anchorNode && inspectorPane?.contains(domSel.anchorNode),
        );
        if (!hasInspectorTextSel) {
          e.preventDefault();
          selectAllBoardItems();
          return;
        }
      }
      if (e.key === 'Enter') {
        if (!isAnyDialogOpen()) {
          e.preventDefault();
          elaborateEditorSource();
          return;
        }
      }
      if (isModBackslashShortcut(e)) {
        if (!isAnyDialogOpen()) {
          e.preventDefault();
          toggleLayoutMode();
          return;
        }
      }
      if (!isAnyDialogOpen()) {
        const isPrimaryMod = SHORTCUTS.isApple
          ? (e.metaKey && !e.ctrlKey)
          : (e.ctrlKey && !e.metaKey);
        const primaryLetter = isPrimaryMod && !e.altKey ? resolveModLetterKey(e) : '';

        if (primaryLetter === 'p') {
          e.preventDefault();
          codeNav?.openPalette(e.shiftKey ? 'symbols' : 'files');
          return;
        }
        if (primaryLetter === 'f' && e.shiftKey) {
          e.preventDefault();
          codeNav?.openPalette('text');
          return;
        }
        if (primaryLetter === 'o' && e.shiftKey) {
          e.preventDefault();
          if (!sourceStudio?.openOutlinePopover()) {
            codeNav?.openPalette('symbols');
          }
          return;
        }
        if (
          primaryLetter === 'f' &&
          !e.shiftKey &&
          (state.ui.layoutMode === 'code' || e.target?.closest?.('#source-pane'))
        ) {
          e.preventDefault();
          codeNav?.openFindBar({ showReplace: false });
          return;
        }
        if (
          isPrimaryMod &&
          e.altKey &&
          !e.shiftKey &&
          resolveModLetterKey(e) === 'f' &&
          (state.ui.layoutMode === 'code' || e.target?.closest?.('#source-pane'))
        ) {
          e.preventDefault();
          codeNav?.openFindBar({ showReplace: true });
          return;
        }
        if (
          !SHORTCUTS.isApple &&
          primaryLetter === 'h' &&
          !e.shiftKey &&
          (state.ui.layoutMode === 'code' || e.target?.closest?.('#source-pane'))
        ) {
          e.preventDefault();
          codeNav?.openFindBar({ showReplace: true });
          return;
        }
        if (resolveModLetterKey(e) === 'g' && e.ctrlKey && !e.metaKey && !e.altKey && !e.shiftKey) {
          e.preventDefault();
          codeNav?.openPalette('files', { initialQuery: ':' });
          return;
        }
        // Navigate Back/Forward: `Ctrl + -` on macOS (avoids `Option + Left/Right` word jump and `Cmd + -` zoom);
        // `Ctrl + Alt + -` on Windows/Linux (avoids `Ctrl + -` browser zoom and `Alt + Left` browser page back).
        const isNavMinusShortcut = SHORTCUTS.isApple
          ? (e.ctrlKey && !e.metaKey && !e.altKey && (e.key === '-' || e.key === '_' || e.code === 'Minus'))
          : (e.ctrlKey && e.altKey && !e.metaKey && (e.key === '-' || e.key === '_' || e.code === 'Minus'));
        if (isNavMinusShortcut) {
          e.preventDefault();
          if (e.shiftKey) codeNav?.navigateForward();
          else codeNav?.navigateBack();
          return;
        }
      }
    }

    if (!isAnyDialogOpen() && e.key === 'F12' && e.shiftKey && !e.metaKey && !e.ctrlKey && !e.altKey) {
      if (e.target === leanEditor || state.ui.layoutMode === 'code') {
        e.preventDefault();
        codeNav?.openReferencesAtCaret();
        return;
      }
    }

    if (isEditingText(e.target) || isAnyDialogOpen() || isContextMenuOpen()) return;

    if (e.key === 'Escape') {
      if (globalErrorBanner && !globalErrorBanner.hidden) {
        e.preventDefault();
        dismissGlobalErrorBanner();
        return;
      }
      if (state.drag) {
        e.preventDefault();
        canvasStage.dispatchEvent(new PointerEvent('pointercancel', { pointerId: state.drag.pointerId }));
        announceStatus('Drag cancelled');
        return;
      }
      if (hasBoardSelection()) {
        e.preventDefault();
        clearBoardSelection({ silent: false });
        return;
      }
      if (isEnvSwitchCalloutOpen()) {
        e.preventDefault();
        dismissEnvSwitchCallout({ restoreFocus: false });
        return;
      }
      if (tutorialCtl?.isOpen) {
        e.preventDefault();
        tutorialCtl.dismiss({ reason: 'dismissed', restoreFocus: false });
        return;
      }
    }

    if (
      !isPanModeActive() &&
      !e.metaKey &&
      !e.ctrlKey &&
      !e.altKey &&
      (e.key === 'Backspace' || e.key === 'Delete') &&
      state.ui.selectedNoteIds.size > 0
    ) {
      e.preventDefault();
      deleteSelectedBoardNotes();
      return;
    }

    const boardKey = resolveBoardShortcutKey(e);
    if (!boardKey) return;

    if (boardKey === '?') {
      e.preventDefault();
      openHelpDialog();
    } else if (boardKey === 'f') fitForestToScreen(false);
    else if (boardKey === '\\') toggleFullscreenMode();
    else if (boardKey === '|') toggleLayoutMode();
    else if (boardKey === 'e') {
      preFullscreenPanes.active = false;
      const open = workspaceLayout.classList.contains('files-collapsed');
      setPaneVisibility({ filesOpen: open, animate: true });
    } else if (boardKey === 'b') {
      preFullscreenPanes.active = false;
      const open = workspaceLayout.classList.contains('drawer-collapsed');
      setPaneVisibility({ inspectorOpen: open, animate: true });
    } else if (boardKey === 'v') btnToolSelect?.click();
    else if (boardKey === 'h') btnToolPan?.click();
    else if (boardKey === 'n') {
      e.preventDefault();
      if (e.shiftKey) addSequentNoteFromShortcut();
      else document.getElementById('btn-add-note').click();
    } else if (boardKey === 't') {
      e.preventDefault();
      openNewTheoremModal();
    }
  });
  window.addEventListener('keyup', (e) => {
    if (e.code === 'Space') {
      state.spaceHeld = false;
      syncCanvasCursorMode();
    }
  });
  window.addEventListener('blur', () => {
    state.spaceHeld = false;
    syncCanvasCursorMode();
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      state.spaceHeld = false;
      syncCanvasCursorMode();
      ws.flushAutoSaveOnHide();
    }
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
        helpMathNote.textContent = `Active profile (${prof.displayName}): type \\command in Source, Inspector, or New Theorem and press Space or Tab.`;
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

async function jumpToTheoremDefinition({ name = '', filePath = '', treeId = '', startLine = 1, column = 1 } = {}) {
  try {
    const focusWasInEditor = document.activeElement === leanEditor || state.ui.layoutMode === 'code';
    const curPath = ws.activeFile?.path || '';
    if (filePath && filePath !== curPath) {
      await ws.switchFile(filePath);
    }

    const trees = state.forest?.trees || [];
    let targetTree = null;

    if (treeId && !filePath) {
      targetTree = trees.find((t) => t.id === treeId) || null;
    }
    if (!targetTree && startLine > 0) {
      targetTree = trees.find((t) => t.startLine === startLine) || null;
    }
    if (!targetTree && name) {
      targetTree =
        trees.find((t) => t.qualifiedName === name || t.name === name) ||
        trees.find((t) => matchesTheoremName(t.name, name)) ||
        null;
    }

    const line = startLine > 0 ? startLine : (targetTree?.startLine || 1);
    const col = Math.max(1, column || 1);
    if (targetTree?.rootId && state.scene?.nodesById.has(targetTree.rootId)) {
      selectNode(targetTree.rootId, false, false);
      focusTheoremTreeOnBoard(targetTree.id);
    } else {
      selectNodeForSourceLine(line);
    }
    sourceStudio.focusLineColumn(line, col, { scroll: true, focusTextarea: focusWasInEditor });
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
  wirePopoverFallback(btnSourceOutline, sourceOutlinePopover, {
    align: 'start',
    placement: 'below',
    gap: 6,
    fallbackWidth: 260,
  });

  attachMathAbbreviationInput(thmBindersInput, { getProfile: () => sourceStudio.profile });
  attachMathAbbreviationInput(thmGoalInput, { getProfile: () => sourceStudio.profile });

  document.getElementById('btn-elaborate').addEventListener('click', () => {
    elaborateEditorSource();
  });

  btnStageRetryElaborate?.addEventListener('click', () => {
    elaborateEditorSource(false);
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
    if (hasFileTransfer(e.dataTransfer)) {
      e.preventDefault();
    }
  });

  window.addEventListener('drop', async (e) => {
    if (!hasFileTransfer(e.dataTransfer)) return;
    e.preventDefault();
    if (!ws.session.canExecute) {
      announceStatus('Sign in to import proof files.');
      return;
    }
    try {
      const snap = await ws.importDataTransfer(e.dataTransfer, { intoCurrent: false });
      if (snap) announceStatus(`Opened imported workspace ${snap.title}`);
    } catch (err) {
      announceStatus(`Drop import error: ${err.message}`);
    }
  });

  diagDrawer.addEventListener('click', async (e) => {
    const scopeBtn = e.target.closest('[data-diag-scope]');
    if (scopeBtn) {
      state.ui.diagScope = scopeBtn.dataset.diagScope === 'workspace' ? 'workspace' : 'file';
      renderDiagnostics(state.forest?.diagnostics || []);
      return;
    }
    if (e.target.closest('button[command^="--copy"]')) {
      return;
    }
    const msgEl = e.target.closest('.diag-msg');
    if (msgEl) {
      if (window.getSelection?.()?.toString()) return;
      const copyBtn = msgEl.closest('.diag-row')?.querySelector('.diag-copy-btn');
      if (copyBtn) {
        await copyFromTargetElement(copyBtn, msgEl);
      }
      return;
    }
    const item = e.target.closest('[data-diag-line]');
    if (!item) return;
    const targetFile = item.dataset.diagFile || '';
    const line = Number(item.dataset.diagLine) || 1;
    const col = Number(item.dataset.diagCol) || 1;
    codeNav?.recordJumpOrigin();
    if (targetFile && targetFile !== ws.current.activePath && ws.current.files.has(targetFile)) {
      try {
        await ws.switchFile(targetFile);
      } catch (err) {
        announceStatus(err.message);
        return;
      }
    }
    state.ui.activeSourceLine = line;
    sourceStudio.focusLineColumn(line, col, { scroll: true, focusTextarea: true });
    selectNodeForSourceLine(line);
  });

  const btnOpenExport = document.getElementById('btn-open-export');
  const scopeWorkspace = document.getElementById('scope-workspace');
  const scopeFile = document.getElementById('scope-file');
  const modeSidecar = document.getElementById('mode-sidecar');
  const modeEmbedded = document.getElementById('mode-embedded');
  const btnDownloadSidecar = document.getElementById('btn-download-sidecar');
  const btnDownloadPrimary = document.getElementById('btn-download-primary');

  const refreshExportPreviewHandled = async () => {
    try {
      return await refreshExportPreview();
    } catch (err) {
      const msg = `Export preview failed: ${err.message}`;
      exportFeedback.textContent = msg;
      announceStatus(msg);
      return null;
    }
  };

  const setExportScope = async (scope) => {
    state.exportScope = scope;
    scopeWorkspace.setAttribute('aria-pressed', String(scope === 'workspace'));
    scopeFile.setAttribute('aria-pressed', String(scope === 'file'));
    exportFeedback.textContent = '';
    await refreshExportPreviewHandled();
  };

  btnOpenExport.addEventListener('click', async () => {
    exportFeedback.textContent = '';
    flushActiveNoteEdit();
    await ws.flushPendingSave();
    const canExportZip = Boolean(ws.current.id) && (ws.canWriteCurrent || !ws.hasAnyUnsaved());
    scopeWorkspace.disabled = !canExportZip;
    scopeWorkspace.title = !ws.current.id
      ? 'Workspace .zip export requires a server workspace'
      : (!canExportZip ? 'Fork workspace or export Current File to include unsaved read-only edits' : '');
    if (!ws.session.canExecute) {
      state.exportMode = 'sidecar';
      modeSidecar.setAttribute('aria-pressed', 'true');
      modeEmbedded.setAttribute('aria-pressed', 'false');
    }
    modeEmbedded.disabled = !ws.session.canExecute;
    modeEmbedded.title = ws.session.canExecute ? '' : 'Sign in to embed whiteboard layout inside source comments';
    const defaultScope = canExportZip && (ws.current.files.size > 1 || !ws.session.canExecute) ? 'workspace' : 'file';
    state.exportScope = defaultScope;
    scopeWorkspace.setAttribute('aria-pressed', String(defaultScope === 'workspace'));
    scopeFile.setAttribute('aria-pressed', String(defaultScope === 'file'));
    await refreshExportPreviewHandled();
    exportDialog.showModal();
  });

  scopeWorkspace.addEventListener('click', () => setExportScope('workspace'));
  scopeFile.addEventListener('click', () => setExportScope('file'));

  modeSidecar.addEventListener('click', async () => {
    state.exportMode = 'sidecar';
    modeSidecar.setAttribute('aria-pressed', 'true');
    modeEmbedded.setAttribute('aria-pressed', 'false');
    await refreshExportPreviewHandled();
  });

  modeEmbedded.addEventListener('click', async () => {
    state.exportMode = 'embedded';
    modeSidecar.setAttribute('aria-pressed', 'false');
    modeEmbedded.setAttribute('aria-pressed', 'true');
    await refreshExportPreviewHandled();
  });

  document.getElementById('btn-copy-lean').addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(exportLeanCode.textContent || '');
      const prof = activeWorkspaceProfile();
      const ext = prof.extensions?.[0] || '.lean';
      exportFeedback.textContent = `Copied ${ext} to clipboard`;
      announceStatus(`Copied ${prof.displayName} source to clipboard`);
    } catch {
      exportFeedback.textContent = 'Clipboard access denied';
      announceStatus('Copy failed');
    }
  });

  btnDownloadSidecar.addEventListener('click', async () => {
    const data = await refreshExportPreviewHandled();
    if (!data?.sidecarJson) return;
    downloadTextBlob(data.sidecarName || 'Layout.proof-forest.json', data.sidecarJson, 'application/json');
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
      const data = await refreshExportPreviewHandled();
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
  const fileDiags = Array.isArray(diags) ? diags : [];
  const multiFile = ws.current.files.size > 1;
  const wsProblems = multiFile
    ? collectWorkspaceProblems({
        filesMap: ws.current.files,
        activePath: ws.current.activePath,
        activeSource: leanEditor?.value,
        activeForest: state.forest,
      })
    : null;
  const wsCount = wsProblems ? wsProblems.items.length : 0;
  const scope = multiFile && state.ui.diagScope === 'workspace' ? 'workspace' : 'file';

  if (scope === 'file' && fileDiags.length === 0) {
    diagDrawer.hidden = true;
    diagDrawer.innerHTML = '';
    return;
  }

  const pathSet = new Set(ws.current.files.keys());
  let rowsHtml = '';
  let visibleCount = 0;

  const renderDiagCopyWrap = (msgId, ariaLabel) =>
    `<span class="copy-link-wrap diag-copy-wrap">` +
      `<button type="button" class="flat-btn compact copy-link-btn diag-copy-btn" command="--copy-text" commandfor="${msgId}" aria-label="${escapeHTML(ariaLabel)}" title="Copy message">` +
        `<svg class="ui-icon copy-ico-default" width="12" height="12" aria-hidden="true"><use href="#ico-copy"></use></svg>` +
        `<svg class="ui-icon copy-ico-done" width="12" height="12" aria-hidden="true"><use href="#ico-check"></use></svg>` +
      `</button>` +
      `<span class="copy-tip" role="status"></span>` +
    `</span>`;

  if (scope === 'workspace' && wsProblems) {
    if (wsProblems.items.length === 0) {
      rowsHtml = `<p class="outline-empty-hint">No errors or open proof goals across ${ws.current.files.size} workspace files.</p>`;
    } else {
      const sliced = wsProblems.items.slice(0, 120);
      visibleCount = sliced.length;
      rowsHtml = sliced.map((it, idx) => {
        const sev = it.kind === 'error' ? 'error' : (it.kind === 'warning' ? 'warning' : 'info');
        const label = it.kind === 'hole' ? 'open' : sev;
        const col = Math.max(1, it.column || 1);
        const msgId = `diag-msg-ws-${idx}`;
        const fullCopy = `[${it.filePath}:${it.line}:${col} ${label}] ${it.message}`;
        return `<div class="diag-row" role="listitem" data-diag-copy-full="${escapeHTML(fullCopy)}">
          <button type="button" class="diag-loc-btn" data-diag-file="${escapeHTML(it.filePath)}" data-diag-line="${it.line}" data-diag-col="${col}" title="${escapeHTML(`Jump to ${it.filePath}:${it.line}:${col}`)}">
            <span class="diag-badge sev-${sev}">${escapeHTML(label)} L${it.line}:${col}</span>
            <span class="diag-file-tag">${escapeHTML(it.filePath)}</span>
          </button>
          <span id="${msgId}" class="diag-msg" title="Click to copy message">${escapeHTML(it.message)}</span>
          ${renderDiagCopyWrap(msgId, `Copy ${label} message in ${it.filePath} at line ${it.line}`)}
        </div>`;
      }).join('');
    }
  } else {
    visibleCount = fileDiags.length;
    rowsHtml = fileDiags.map((d, idx) => {
      const sev = d.severity === 'error' ? 'error' : d.severity === 'warning' ? 'warning' : 'info';
      const impTarget = parseImportedDiagnosticTarget(d.message, pathSet);
      const targetFile = impTarget ? impTarget.filePath : '';
      const targetLine = impTarget ? impTarget.line : d.line;
      const locCol = Math.max(1, d.column || 1);
      const jumpCol = impTarget ? 1 : locCol;
      const fileTag = impTarget ? `<span class="diag-file-tag">${escapeHTML(impTarget.filePath)}:L${impTarget.line} ↗</span>` : '';
      const jumpTitle = impTarget
        ? `Jump to ${impTarget.filePath}:L${impTarget.line}`
        : `Jump to L${d.line}:${locCol}`;
      const msgId = `diag-msg-file-${idx}`;
      const fullCopy = `[${sev} L${d.line}:${locCol}] ${d.message}`;
      return `<div class="diag-row" role="listitem" data-diag-copy-full="${escapeHTML(fullCopy)}">
        <button type="button" class="diag-loc-btn" data-diag-file="${escapeHTML(targetFile)}" data-diag-line="${targetLine}" data-diag-col="${jumpCol}" title="${escapeHTML(jumpTitle)}">
          <span class="diag-badge sev-${sev}">${escapeHTML(sev)} L${d.line}:${locCol}</span>
          ${fileTag}
        </button>
        <span id="${msgId}" class="diag-msg" title="Click to copy message">${escapeHTML(d.message)}</span>
        ${renderDiagCopyWrap(msgId, `Copy ${sev} message at line ${d.line}`)}
      </div>`;
    }).join('');
  }

  const headLeftHtml = multiFile
    ? `<div class="diag-scope-tabs" role="group" aria-label="Diagnostics scope">
        <button type="button" class="diag-scope-btn" data-diag-scope="file" aria-pressed="${scope === 'file'}">Current File (${fileDiags.length})</button>
        <button type="button" class="diag-scope-btn" data-diag-scope="workspace" aria-pressed="${scope === 'workspace'}">Workspace (${wsCount})</button>
      </div>`
    : `<span class="diag-head-label">Diagnostics (${fileDiags.length})</span>`;

  const copyAllHtml = visibleCount > 0
    ? `<div class="diag-head-actions">
        <span class="diag-head-hint">Click message to copy</span>
        <span class="copy-link-wrap diag-copy-all-wrap">
          <button
            type="button"
            class="flat-btn compact copy-link-btn diag-copy-all-btn"
            command="--copy-all-diags"
            commandfor="diag-drawer-list"
            aria-label="Copy all visible diagnostics"
            title="Copy all visible diagnostics"
          >
            <svg class="ui-icon copy-ico-default" width="11" height="11" aria-hidden="true"><use href="#ico-copy"></use></svg>
            <svg class="ui-icon copy-ico-done" width="11" height="11" aria-hidden="true"><use href="#ico-check"></use></svg>
            <span>Copy All</span>
          </button>
          <span class="copy-tip" role="status"></span>
        </span>
      </div>`
    : '';

  const headHtml = `<div class="diag-drawer-head">${headLeftHtml}${copyAllHtml}</div>`;

  diagDrawer.hidden = false;
  diagDrawer.innerHTML = `${headHtml}<div id="diag-drawer-list" class="diag-drawer-list" role="list">${rowsHtml}</div>`;
}

let elabReqSeq = 0;
let liveElabAbort = null;
let restoreElabAbort = null;
let inFlightRestoreSnap = null;

function cancelInFlightEditorElaboration() {
  elabReqSeq++;
  if (liveElabAbort) {
    liveElabAbort.abort();
    liveElabAbort = null;
  }
  if (restoreElabAbort) {
    restoreElabAbort.abort();
    restoreElabAbort = null;
  }
  inFlightRestoreSnap = null;
  const btnElaborate = document.getElementById('btn-elaborate');
  btnElaborate?.removeAttribute('aria-busy');
  btnElaborate?.classList.remove('is-busy');
  syncElaborateButtonProgressLabel(0);
  if (state.scene !== null && stageEmptyStatus?.dataset.mode === 'loading') {
    setStageEmptyStatus('hidden');
  }
}

const copyFeedbackTimers = new WeakMap();
let lastCopyAnnouncement = '';

function legacyClipboardCopy(text) {
  const previousFocus = document.activeElement;
  const field = Object.assign(document.createElement('textarea'), { value: text });
  field.setAttribute('readonly', '');
  field.style.cssText = 'position:fixed;inset-block-start:0;opacity:0';
  document.body.append(field);
  field.select();
  try {
    return document.execCommand('copy');
  } finally {
    field.remove();
    previousFocus?.focus({ preventScroll: true });
  }
}

function reportCopyButtonOutcome(button, ok) {
  const tip = button.nextElementSibling;
  clearTimeout(copyFeedbackTimers.get(button));
  button.removeAttribute('data-copied');
  button.removeAttribute('data-failed');
  let message = ok ? 'Copied' : 'Copy failed';
  if (message === lastCopyAnnouncement) {
    message += '\u00A0';
  }
  lastCopyAnnouncement = message;
  if (tip) tip.textContent = '';
  void button.offsetWidth;
  button.setAttribute(ok ? 'data-copied' : 'data-failed', '');
  if (tip) {
    requestAnimationFrame(() => {
      tip.textContent = message;
    });
  }
  copyFeedbackTimers.set(
    button,
    setTimeout(() => {
      button.removeAttribute('data-copied');
      button.removeAttribute('data-failed');
      if (tip) tip.textContent = '';
    }, 2000),
  );
}

async function copyTextWithButtonFeedback(button, rawText) {
  if (!button) return;
  const text = String(rawText || '').trim();
  if (!text) return;
  try {
    await navigator.clipboard.writeText(text);
    reportCopyButtonOutcome(button, true);
  } catch {
    const ok = legacyClipboardCopy(text);
    reportCopyButtonOutcome(button, Boolean(ok));
  }
}

async function copyFromTargetElement(button, target, command = '--copy-text') {
  if (!button || !target) return;
  if (command === '--copy-all-diags') {
    const rows = Array.from(target.querySelectorAll('[data-diag-copy-full]'));
    const combined = rows.map((r) => r.dataset.diagCopyFull || '').filter(Boolean).join('\n\n');
    await copyTextWithButtonFeedback(button, combined);
    return;
  }
  const text = target.matches('input, textarea')
    ? target.value
    : (target.innerText || target.textContent || '').trim();
  await copyTextWithButtonFeedback(button, text);
}

function wireCopyLinkCommands() {
  if ('CommandEvent' in window) {
    document.addEventListener(
      'command',
      (event) => {
        if (typeof event.command === 'string' && event.command.startsWith('--copy')) {
          copyFromTargetElement(event.source, event.target, event.command);
        }
      },
      true,
    );
  } else {
    document.addEventListener('click', (event) => {
      if (event.defaultPrevented) return;
      const button = event.target.closest('button[command^="--copy"]');
      if (!button) return;
      const target = document.getElementById(button.getAttribute('commandfor'));
      if (target) copyFromTargetElement(button, target, button.getAttribute('command'));
    });
  }
}

async function saveAndElaborateCloud() {
  if (!ws.canWriteCurrent) {
    if (ws.session.canPersist && (ws.current.id || ws.current.files.size > 0)) {
      const wasScratch = !ws.current.id && !ws.current.github;
      try {
        const forked = await ws.forkCurrentWorkspace();
        syncBrowserWorkspaceQueryParam();
        announceStatus(
          wasScratch
            ? `Saved workspace "${forked.title}"`
            : `Forked & saved as "${forked.title}"`,
        );
      } catch (err) {
        announceStatus(`${wasScratch ? 'Save' : 'Fork'} failed: ${err.message}`);
      }
      return;
    }
    if (state.ui.boardStale) {
      await elaborateEditorSource(false);
    } else {
      document.getElementById('btn-open-export')?.click();
    }
    return;
  }
  await elaborateEditorSource(true);
}

async function elaborateEditorSource(announceSaved = false) {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to run the prover.');
    return;
  }
  const active = ws.activeFile;
  const targetWsId = ws.current.id;
  if (!active) return;
  ws.cancelPendingElaboration();
  if (liveElabAbort) {
    liveElabAbort.abort();
    liveElabAbort = null;
  }
  const reqId = ++elabReqSeq;
  const hadForestBefore = Boolean(state.forest);
  const prevSnap = state.forest && normalizeSourceForHashCheck(leanEditor.value) !== normalizeSourceForHashCheck(state.forest.source)
    ? captureSnapshot('Edit source')
    : null;
  const targetPath = active.path;
  const btnElaborate = document.getElementById('btn-elaborate');
  btnElaborate?.setAttribute('aria-busy', 'true');
  btnElaborate?.classList.add('is-busy');
  setStageEmptyStatus('loading', 'Verifying proof…', { resetTimer: true });

  try {
    active.source = leanEditor.value;
    active.layout = normalizeLayout(state.layout, state.orientation);
    ws._recomputeDirty(active);

    if (!announceSaved && !active.dirty && ws.current.visibility !== 'public') {
      const ctl = new AbortController();
      liveElabAbort = ctl;
      const forest = await api.elaborate(
        {
          workspaceId: targetWsId,
          environmentId: ws.current.environmentId || undefined,
          workspaceFiles: ws.getPlaygroundOverlayFiles(targetPath),
          filename: targetPath,
          source: active.source,
        },
        { signal: ctl.signal },
      );
      if (reqId !== elabReqSeq || ws.current.id !== targetWsId || ws.current.activePath !== targetPath) return;
      if (prevSnap) commitUndoSnapshot(prevSnap);
      if (forest) {
        active.forest = forest;
        active.elaboratedSource = forest.source || active.source;
        active.elaboratedAtRev = ws.current.sourceRev;
        applyForest(forest, !hadForestBefore);
        announceStatus(`Elaborated ${forest.stats?.totalNodes || 0} nodes in ${forest.parseTimeUs} µs`);
      }
      return;
    }

    const data = await ws.persistFileRecord(active, { elaborate: true, setActive: true });
    if (reqId !== elabReqSeq || ws.current.id !== targetWsId || ws.current.activePath !== targetPath) return;
    if (prevSnap) commitUndoSnapshot(prevSnap);
    if (data?.forest) {
      applyForest(data.forest, !hadForestBefore);
      const wasPersisted = data.persisted !== false && ws.canWriteCurrent;
      announceStatus(
        !wasPersisted
          ? `Elaborated ${data.forest.stats?.totalNodes || 0} nodes in ${data.forest.parseTimeUs} µs (playground)`
          : announceSaved
            ? `Saved ${active.path} (${data.forest.stats?.totalNodes || 0} nodes)`
            : `Elaborated & saved ${data.forest.stats?.totalNodes || 0} nodes in ${data.forest.parseTimeUs} µs`,
      );
    } else if (data?.elaborationSkipped) {
      if (!state.scene) {
        applyUnverifiedSource(active.path, active.source, data.elaborationSkipped);
      } else {
        syncBoardStaleState();
        announceStatus(`Saved ${active.path}; verification skipped (${data.elaborationSkipped}) — press ${SHORTCUTS.elaborate} to retry`);
      }
    }
  } catch (err) {
    if (isAbortError(err) || reqId !== elabReqSeq) return;
    if (err?.status === 404 && targetWsId) {
      await maybeRecoverMissingWorkspace(targetWsId);
      return;
    }
    if (!state.scene) {
      setStageEmptyStatus('unverified', 'Verification failed');
    }
    reportClientError(err, 'Elaborate/save failed');
  } finally {
    if (reqId === elabReqSeq) {
      liveElabAbort = null;
      btnElaborate?.removeAttribute('aria-busy');
      btnElaborate?.classList.remove('is-busy');
      syncElaborateButtonProgressLabel(0);
      if (stageEmptyStatus?.dataset.mode === 'loading') {
        setStageEmptyStatus('hidden');
      }
    }
  }
}

// ============================================================================
// Interactive Proof Mutation, Undo/Redo History, Context Menu & Theorem Dialog
// ============================================================================

function captureSnapshot(label = 'Proof edit', { sourceOverride = undefined, extraFilePaths = null } = {}) {
  if (!state.forest) return null;
  const activePath = ws.current.activePath || state.forest.filename || 'Main.lean';
  let extraFiles = null;
  if (Array.isArray(extraFilePaths) && extraFilePaths.length > 0) {
    extraFiles = [];
    for (const p of extraFilePaths) {
      if (!p || p === activePath) continue;
      const rec = ws.current.files.get(p);
      if (rec) {
        extraFiles.push({
          path: rec.path,
          source: rec.source,
          layout: normalizeLayout(rec.layout),
          updateLayout: true,
        });
      }
    }
  }
  return history.capture({
    label,
    filename: activePath,
    source: sourceOverride !== undefined ? sourceOverride : leanEditor.value,
    layout: state.layout,
    selectedNodeId: state.ui.selectedNodeId,
    extraFiles,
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
  cancelInFlightEditorElaboration();
  ws._clearAutoSaveTimer?.({ resetWindow: true });
  const targetWsId = ws.current.id;
  const targetFilename = ws.current.activePath || snap.filename;

  inFlightRestoreSnap = snap;
  if (ws.activeFile) {
    ws.activeFile.pendingLayoutMigrations = [];
  }
  const restoredLayout = normalizeLayout(snap.layout);
  state.layout = restoredLayout;
  clearNoteSprings();
  syncOrientationButtons(state.orientation);

  if (Array.isArray(snap.extraFiles) && snap.extraFiles.length > 0) {
    try {
      const batchFiles = [
        ...snap.extraFiles.map((ef) => ({
          path: ef.path,
          source: ef.source,
          layout: ef.layout ? normalizeLayout(ef.layout) : undefined,
          updateLayout: Boolean(ef.updateLayout || ef.layout),
        })),
        {
          path: targetFilename,
          source: snap.source,
          layout: normalizeLayout(restoredLayout, restoredLayout.orientation),
          updateLayout: true,
        },
      ];
      const data = await ws.saveBatchFiles({
        files: batchFiles,
        activePath: targetFilename,
        elaborate: true,
      });
      if (inFlightRestoreSnap !== snap || ws.current.id !== targetWsId || ws.current.activePath !== targetFilename) {
        return;
      }
      if (data?.forest) {
        applyForest(data.forest, false, snap.selectedNodeId);
      } else if (data?.elaborationSkipped) {
        applyUnverifiedSource(targetFilename, snap.source, data.elaborationSkipped);
      }
    } finally {
      if (inFlightRestoreSnap === snap) {
        inFlightRestoreSnap = null;
      }
    }
    return;
  }

  const activeNow = ws.activeFile;
  if (
    activeNow?.forest &&
    (!ws.session.canExecute || activeNow.elaboratedSource === snap.source)
  ) {
    inFlightRestoreSnap = null;
    const restoredSrc = activeNow.forest.source ?? snap.source;
    if (activeNow.source !== restoredSrc) {
      activeNow.source = restoredSrc;
      ws.current.sourceRev++;
    }
    state.layout = restoredLayout;
    applyForest(activeNow.forest, false, snap.selectedNodeId);
    activeNow.layout = normalizeLayout(state.layout, state.orientation);
    ws.scheduleLayoutAutoSave(activeNow.layout);
    return;
  }

  const ctl = new AbortController();
  restoreElabAbort = ctl;
  setStageEmptyStatus('loading', 'Verifying proof…', { resetTimer: true });

  let res;
  try {
    res = await api.elaborate(
      {
        workspaceId: targetWsId || undefined,
        environmentId: ws.current.environmentId || undefined,
        workspaceFiles: ws.getPlaygroundOverlayFiles(targetFilename),
        filename: targetFilename,
        source: snap.source,
      },
      { signal: ctl.signal },
    );
  } finally {
    if (restoreElabAbort === ctl) {
      restoreElabAbort = null;
      if (inFlightRestoreSnap === snap) {
        inFlightRestoreSnap = null;
      }
      if (stageEmptyStatus?.dataset.mode === 'loading') {
        setStageEmptyStatus('hidden');
      }
    }
  }
  if (restoreElabAbort !== null || ws.current.id !== targetWsId || (ws.current.activePath && ws.current.activePath !== targetFilename)) {
    return;
  }
  state.layout = restoredLayout;
  applyForest(res, false, snap.selectedNodeId);

  const active = ws.activeFile;
  if (active) {
    const nextSrc = res.source ?? snap.source;
    if (active.source !== nextSrc) {
      active.source = nextSrc;
      ws.current.sourceRev++;
    }
    active.forest = res;
    active.elaboratedSource = active.source;
    active.elaboratedAtRev = ws.current.sourceRev;
    active.layout = normalizeLayout(state.layout, state.orientation);
    ws.scheduleLayoutAutoSave(active.layout);
  }
}

async function executeWorkspaceSymbolRename(edits) {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to rename symbols.');
    return;
  }
  if (!edits || !Array.isArray(edits.fileEdits) || edits.fileEdits.length === 0 || state.mutating) return;
  flushActiveNoteEdit();
  cancelInFlightEditorElaboration();
  state.mutating = true;

  const targetWsId = ws.current.id;
  const activePath = ws.current.activePath || state.forest?.filename || 'Main.lean';
  const originSelectedId = state.ui.selectedNodeId;
  const activeEdit = edits.fileEdits.find((f) => f.path === activePath) || null;
  const siblingEdits = edits.fileEdits.filter((f) => f.path !== activePath);
  const originSourceFallback = activeEdit ? activeEdit.source : leanEditor.value;

  // Capture pre-rename snapshot (including pre-rename active source, layout, and any sibling files)
  const preExtraFiles = siblingEdits.map((se) => {
    const sibRec = ws.current.files.get(se.path);
    return {
      path: se.path,
      source: se.prevSource,
      layout: sibRec ? normalizeLayout(sibRec.layout) : null,
      updateLayout: Boolean(sibRec),
    };
  });
  const preSnap = history.capture({
    label: `Rename ${edits.oldName} → ${edits.newName}`,
    filename: activePath,
    source: activeEdit ? activeEdit.prevSource : leanEditor.value,
    layout: state.layout,
    selectedNodeId: originSelectedId,
    extraFiles: preExtraFiles,
  });

  const nextActiveLayout = normalizeLayout(state.layout, state.orientation);
  const defRec = edits.definingFilePath && edits.definingFilePath !== activePath
    ? ws.current.files.get(edits.definingFilePath) || null
    : null;
  let preDefiningForest = null;

  try {
    if (edits.scopeKind === 'decl' && edits.isTheoremTree) {
      if (edits.definingFilePath === activePath && hasMeaningfulLayout(nextActiveLayout)) {
        if (state.forest && !isBoardStale()) {
          preDefiningForest = state.forest;
        } else {
          preDefiningForest = await api.elaborate({
            workspaceId: targetWsId || undefined,
            environmentId: ws.current.environmentId || undefined,
            workspaceFiles: ws.getPlaygroundOverlayFiles(activePath),
            filename: activePath,
            source: activeEdit ? activeEdit.prevSource : originSourceFallback,
          }).catch(() => null);
        }
      } else if (defRec && hasMeaningfulLayout(defRec.layout)) {
        if (defRec.forest && defRec.elaboratedSource === defRec.source) {
          preDefiningForest = defRec.forest;
        } else {
          preDefiningForest = await api.elaborate({
            workspaceId: targetWsId || undefined,
            environmentId: ws.current.environmentId || undefined,
            workspaceFiles: ws.getPlaygroundOverlayFiles(defRec.path),
            filename: defRec.path,
            source: defRec.source,
          }).catch(() => null);
        }
      }
      if (ws.current.id !== targetWsId) return;
    }

    // Always persist all affected files atomically and re-elaborate through the Lean kernel
    const batchFiles = edits.fileEdits.map((fe) => {
      if (fe.path === activePath) {
        return {
          path: fe.path,
          source: fe.source,
          layout: nextActiveLayout,
          updateLayout: true,
        };
      }
      return {
        path: fe.path,
        source: fe.source,
        updateLayout: false,
      };
    });

    if (!batchFiles.some((bf) => bf.path === activePath)) {
      batchFiles.push({
        path: activePath,
        source: originSourceFallback,
        layout: nextActiveLayout,
        updateLayout: true,
      });
    }

    const data = await ws.saveBatchFiles({
      files: batchFiles,
      activePath,
      elaborate: true,
    });
    if (ws.current.id !== targetWsId) return;

    const stillOnOriginFile = (ws.current.activePath || activePath) === activePath;
    const originRec = ws.current.files.get(activePath) || null;

    let nextSelectedId = stillOnOriginFile ? state.ui.selectedNodeId : originSelectedId;
    let layoutMigrationNote = '';
    if (edits.scopeKind === 'decl' && edits.isTheoremTree) {
      const targetRec = edits.definingFilePath === activePath ? originRec : defRec;
      const targetLayout = edits.definingFilePath === activePath ? nextActiveLayout : defRec?.layout;
      const hadLayout = hasMeaningfulLayout(targetLayout);
      const oldTree = preDefiningForest
        ? findTreeForDeclaration(preDefiningForest, {
            declLine: edits.declLine,
            qualifiedName: edits.oldQualifiedName || edits.oldName,
            shortName: edits.oldName,
          })
        : null;
      const fallbackNameKey =
        oldTree?.id && preDefiningForest?.trees?.filter((t) => t.name === oldTree.name).length === 1
          ? oldTree.name
          : '';
      const nextPending = targetRec
        ? enqueuePendingLayoutMigration(targetRec.pendingLayoutMigrations, {
            oldTreeId: oldTree?.id || '',
            declLine: edits.declLine,
            oldQualifiedName: edits.oldQualifiedName || edits.oldName,
            oldName: edits.oldName,
            newQualifiedName: edits.newQualifiedName || edits.newName,
            newName: edits.newName,
            fallbackNameKey,
          })
        : [];
      const hasQueuedOrResolvedSource = Boolean(
        oldTree?.id ||
        nextPending.length > (targetRec?.pendingLayoutMigrations?.length || 0) ||
        nextPending.some((m) => m.newName === edits.newName),
      );
      if (hasQueuedOrResolvedSource && targetRec) {
        if (edits.definingFilePath === activePath) {
          if (data?.forest) {
            const drained = drainPendingLayoutMigrations(nextActiveLayout, nextPending, data.forest);
            targetRec.pendingLayoutMigrations = drained.remaining;
            if (drained.changed) {
              if (oldTree?.id) {
                const newTree = findTreeForDeclaration(data.forest, {
                  declLine: edits.declLine,
                  qualifiedName: edits.newQualifiedName || edits.newName,
                  shortName: edits.newName,
                });
                if (newTree?.id) {
                  if (nextSelectedId && (nextSelectedId === oldTree.id || nextSelectedId.startsWith(`${oldTree.id}_r`))) {
                    nextSelectedId = `${newTree.id}${nextSelectedId.slice(oldTree.id.length)}`;
                  }
                  if (stillOnOriginFile && state.ui.selectedTreeIds.delete(oldTree.id)) {
                    state.ui.selectedTreeIds.add(newTree.id);
                    boardSelectionEpoch++;
                  }
                }
              }
              targetRec.layout = normalizeLayout(nextActiveLayout);
              if (stillOnOriginFile) {
                ws.scheduleLayoutAutoSave(nextActiveLayout);
              } else if (ws.canWriteCurrent) {
                await ws.persistFileRecord(targetRec, { elaborate: false }).catch(() => {});
              }
            }
          } else if (hadLayout) {
            targetRec.pendingLayoutMigrations = nextPending;
            layoutMigrationNote = '; layout will migrate on next elaborate';
          }
        } else if (defRec) {
          const defEdit = edits.fileEdits.find((f) => f.path === defRec.path);
          const postDefForest = defEdit
            ? await api.elaborate({
                workspaceId: targetWsId || undefined,
                environmentId: ws.current.environmentId || undefined,
                workspaceFiles: ws.getPlaygroundOverlayFiles(defRec.path),
                filename: defRec.path,
                source: defEdit.source,
              }).catch(() => null)
            : null;
          if (ws.current.id !== targetWsId) return;
          if (postDefForest) {
            const nextDefLayout = normalizeLayout(defRec.layout);
            const drained = drainPendingLayoutMigrations(nextDefLayout, nextPending, postDefForest);
            defRec.pendingLayoutMigrations = drained.remaining;
            if (drained.changed) {
              defRec.layout = nextDefLayout;
              if (ws.canWriteCurrent) {
                await ws.persistFileRecord(defRec, { elaborate: false }).catch(() => {});
              }
            }
          } else if (hadLayout) {
            defRec.pendingLayoutMigrations = nextPending;
            layoutMigrationNote = `; ${defRec.path} layout will migrate on next elaborate`;
          }
        }
      } else if (hadLayout) {
        layoutMigrationNote = '; layout not migrated while unverified';
      }
    }

    if ((ws.current.activePath || activePath) === activePath) {
      state.layout = nextActiveLayout;
      commitUndoSnapshot(preSnap);
      if (data?.forest) {
        applyForest(data.forest, false, nextSelectedId);
      } else if (data?.elaborationSkipped) {
        syncBoardStaleState();
      }
    } else {
      if (originRec && preSnap) {
        originRec.layout = normalizeLayout(nextActiveLayout);
        originRec.selectedNodeId = nextSelectedId;
        originRec.undoStack = [...(originRec.undoStack || []), preSnap].slice(-history.maxDepth);
        originRec.redoStack = [];
      }
      const switchedToAffected = edits.fileEdits.find((f) => f.path === ws.current.activePath);
      if (switchedToAffected && ws.activeFile) {
        await ws.switchFile(ws.current.activePath);
      }
    }

    const fileNote = edits.fileEdits.length > 1 ? ` across ${edits.fileEdits.length} files` : '';
    const skipNote = data?.elaborationSkipped ? ` — verification skipped (${data.elaborationSkipped})` : '';
    announceStatus(
      `Renamed ${edits.oldName} → ${edits.newName} (${edits.totalOccurrences} ${edits.totalOccurrences === 1 ? 'ref' : 'refs'}${fileNote})${skipNote}${layoutMigrationNote}`,
    );
  } catch (err) {
    if (ws.current.id === targetWsId && (ws.current.activePath || activePath) === activePath) {
      ws.markEditorEdited(leanEditor.value, state.layout);
      syncBoardStaleState();
    }
    announceStatus(`Rename failed: ${err.message}`);
  } finally {
    state.mutating = false;
  }
}

async function performUndo() {
  flushActiveNoteEdit();
  if (!history.canUndo || state.mutating) return;
  const topUndo = history.undoStack[history.undoStack.length - 1];
  const extraPaths = topUndo?.extraFiles?.map((ef) => ef.path) || null;
  const currentSnap = inFlightRestoreSnap || captureSnapshot('Current', { extraFilePaths: extraPaths });
  const prev = history.popUndo(currentSnap);
  syncHistoryButtons();
  if (!prev) return;
  try {
    await restoreSnapshot(prev);
    announceStatus(`Undid: ${prev.label}`);
  } catch (err) {
    if (isAbortError(err)) return;
    history.rollbackPopUndo(prev, currentSnap);
    syncHistoryButtons();
    announceStatus(`Undo failed: ${err.message}`);
  }
}

async function performRedo() {
  flushActiveNoteEdit();
  if (!history.canRedo || state.mutating) return;
  const topRedo = history.redoStack[history.redoStack.length - 1];
  const extraPaths = topRedo?.extraFiles?.map((ef) => ef.path) || null;
  const currentSnap = inFlightRestoreSnap || captureSnapshot('Current', { extraFilePaths: extraPaths });
  const next = history.popRedo(currentSnap);
  syncHistoryButtons();
  if (!next) return;
  try {
    await restoreSnapshot(next);
    announceStatus(`Redid: ${next.label}`);
  } catch (err) {
    if (isAbortError(err)) return;
    history.rollbackPopRedo(next, currentSnap);
    syncHistoryButtons();
    announceStatus(`Redo failed: ${err.message}`);
  }
}

async function mutateProof(payload) {
  flushActiveNoteEdit();
  if (!state.forest || state.mutating) return null;
  if (!canMutateCurrentEnvironment()) {
    announceStatus('Interactive whiteboard edits are not supported by this prover environment — edit source directly.');
    return null;
  }
  if (isBoardStale()) {
    announceStatus(`Source has un-elaborated edits — press Elaborate (${SHORTCUTS.mod}↵) before applying rules`);
    return null;
  }
  cancelInFlightEditorElaboration();
  state.mutating = true;
  hideAllContextMenus();
  setStageEmptyStatus('loading', 'Verifying proof…', { resetTimer: true });

  const desiredPosition = payload.position || null;
  if (payload.operation === 'add_theorem' || payload.operation === 'extract_lemma') {
    materializeAllAutoTreeOffsets();
  }
  const targetWsId = ws.current.id;
  const curFile = ws.current.activePath || state.forest.filename || 'Main.lean';
  const sendingSource = leanEditor.value;
  const sendingHash = state.forest.sourceHash || '';
  const mutatedLayout = normalizeLayout(state.layout, state.orientation);
  const preSnap = captureSnapshot(payload.operation);

  try {
    const { position: _omitPos, ...serverPayload } = payload;
    const data = await api.mutate({
      workspaceId: targetWsId || undefined,
      environmentId: ws.current.environmentId || undefined,
      workspaceFiles: ws.getPlaygroundOverlayFiles(curFile),
      filename: curFile,
      source: sendingSource,
      sourceHash: sendingHash,
      ...serverPayload,
    });

    if (ws.current.id !== targetWsId) {
      return data;
    }

    if (payload.operation === 'prune_node' && payload.nodeId) {
      const prunedId = payload.nodeId;
      const prunedPrefix = `${prunedId}_`;
      delete mutatedLayout.foldedNodes[prunedId];
      for (const k of Object.keys(mutatedLayout.foldedNodes || {})) {
        if (k.startsWith(prunedPrefix)) delete mutatedLayout.foldedNodes[k];
      }
      for (const k of Object.keys(mutatedLayout.nodeOffsets || {})) {
        if (k.startsWith(prunedPrefix)) delete mutatedLayout.nodeOffsets[k];
      }
      if (Array.isArray(mutatedLayout.notes)) {
        const rebasedOffsets = [];
        for (const nt of mutatedLayout.notes) {
          if (nt?.anchorNodeId === prunedId) {
            rebasedOffsets.push({ ox: Number(nt.offsetX) || 0, oy: Number(nt.offsetY) || 0 });
          }
        }
        for (const nt of mutatedLayout.notes) {
          if (nt && typeof nt.anchorNodeId === 'string' && nt.anchorNodeId.startsWith(prunedPrefix)) {
            let ox = Number.isFinite(Number(nt.offsetX)) ? Math.round(Number(nt.offsetX)) : 160;
            let oy = Number.isFinite(Number(nt.offsetY)) ? Math.round(Number(nt.offsetY)) : -36;
            for (let step = 0; step < 8; step++) {
              const hit = rebasedOffsets.some(
                (prev) => Math.abs(prev.ox - ox) < 18 && Math.abs(prev.oy - oy) < 18,
              );
              if (!hit) break;
              ox += 20;
              oy += 24;
            }
            nt.anchorNodeId = prunedId;
            nt.offsetX = ox;
            nt.offsetY = oy;
            rebasedOffsets.push({ ox, oy });
          }
        }
      }
    }

    if (desiredPosition && data.forest?.trees) {
      const createdTree = data.createdTreeId
        ? data.forest.trees.find((t) => t.id === data.createdTreeId)
        : null;
      const targetTree = createdTree || (
        (payload.declName || data.createdTreeId)
          ? { id: data.createdTreeId || '', name: payload.declName || data.createdTreeId }
          : null
      );
      if (targetTree) {
        setTreeOffset(mutatedLayout, targetTree, {
          x: Math.round(desiredPosition.x),
          y: Math.round(desiredPosition.y),
        });
      }
    }

    const stillOnTargetFile = (ws.current.activePath || curFile) === curFile;
    if (!stillOnTargetFile) {
      const bgRec = ws.current.files.get(curFile);
      if (bgRec) {
        if (preSnap) {
          bgRec.undoStack = [...(bgRec.undoStack || []), preSnap].slice(-history.maxDepth);
          bgRec.redoStack = [];
        }
        if (data.selectedNodeId) {
          bgRec.selectedNodeId = data.selectedNodeId;
        }
      }
      ws.recordServerMutatedResult(data.forest, mutatedLayout, {
        persisted: Boolean(data.persisted),
        targetWsId,
        targetPath: curFile,
      });
      announceStatus(data.summary ? `${curFile}: ${data.summary}` : `Updated ${curFile}`);
      return data;
    }

    state.layout = mutatedLayout;
    commitUndoSnapshot(preSnap);

    if (payload.operation === 'extract_lemma' || payload.operation === 'connect_lemma') {
      state.ui.showLinks = true;
      document.getElementById('btn-toggle-links')?.setAttribute('aria-pressed', 'true');
    }

    const submittedCustomTac = payload.actionId === 'custom_tactic' ? (payload.tactic || '') : '';
    state.ui.lastFailedTactic = null;

    applyForest(data.forest, false, data.selectedNodeId);
    ws.recordServerMutatedResult(data.forest, state.layout, {
      persisted: Boolean(data.persisted),
      targetWsId,
      targetPath: curFile,
    });

    const focusedNode = state.scene?.nodesById.get(state.ui.selectedNodeId);
    if (!focusedNode?.hasError) {
      tutorialCtl?.notifyProofMutated();
    }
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
    if (err?.status === 404 && targetWsId) {
      await maybeRecoverMissingWorkspace(targetWsId);
    } else {
      reportClientError(err, 'Proof edit error');
    }
    throw err;
  } finally {
    state.mutating = false;
    if (stageEmptyStatus?.dataset.mode === 'loading') {
      setStageEmptyStatus('hidden');
    }
  }
}

function syncThmNameCustomValidity() {
  if (!thmNameInput) return;
  if (thmNameInput.disabled) {
    thmNameInput.setCustomValidity('');
    return;
  }
  const raw = thmNameInput.value.trim();
  if (!raw) {
    thmNameInput.setCustomValidity('');
    return;
  }
  const prof = activeWorkspaceProfile();
  if (!prof.isValidIdentifier(raw)) {
    const errText = document.getElementById('thm-name-error');
    const msg = prof.vocabulary?.reservedWords?.has(raw)
      ? `'${raw}' is a reserved ${prof.displayName} keyword.`
      : `Enter a valid ${prof.displayName} identifier (letters, digits, _, ').`;
    if (errText) errText.textContent = msg;
    thmNameInput.setCustomValidity(msg);
  } else {
    thmNameInput.setCustomValidity('');
  }
}

function wireTheoremModalAndContextMenu() {
  // Toggle theorem identifier visibility & constraint state when switching `theorem` vs `example`
  theoremForm.addEventListener('change', (e) => {
    if (e.target.name === 'declKind') {
      const isExample = e.target.value === 'example';
      thmNameGroup.hidden = isExample;
      thmNameInput.disabled = isExample;
      thmNameInput.required = !isExample;
      syncThmNameCustomValidity();
    }
  });

  thmNameInput?.addEventListener('input', () => {
    syncThmNameCustomValidity();
  });

  document.getElementById('btn-cancel-thm').addEventListener('click', () => {
    theoremDialog.close('cancel');
  });

  theoremForm.addEventListener('submit', async (e) => {
    e.preventDefault();
    renderActionableErrorBanner(thmServerError, '');
    syncThmNameCustomValidity();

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
          declName: selectedKind === 'example' ? '' : thmNameInput.value.trim(),
          binders: thmBindersInput.value.trim(),
          goal: thmGoalInput.value.trim(),
          position: pos,
        });
      }
      theoremDialog.close('submitted');
    } catch (err) {
      renderActionableErrorBanner(thmServerError, err, { onBeforeNavigate: prepareForSignInNav });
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
    hidePopoverSafe(nodeContextMenu);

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
      const typo = getTypographyMetrics();
      const fallback = centeredCameraNotePos();
      const nx = Number.isFinite(wx) ? wx - Math.round(20 * typo.scale) : fallback.x;
      const ny = Number.isFinite(wy) ? wy - Math.round(19.5 * typo.scale) : fallback.y;
      addBoardNoteAt(nx, ny, { autoZoom: false, stagger: false });
      return;
    }

    // 2b. Note Context Actions
    const ctxNoteId = btn.dataset.noteId;
    if (op === 'note-focus-anchor') {
      const sceneNt = state.scene?.notes?.find((n) => n.id === ctxNoteId);
      if (sceneNt?.resolvedAnchorId) {
        inspectAnchoredSequent(sceneNt.resolvedAnchorId);
      }
      return;
    }
    if (op === 'note-reset-offset') {
      const nt = state.layout.notes?.find((n) => n.id === ctxNoteId);
      const sceneNt = state.scene?.notes?.find((n) => n.id === ctxNoteId);
      const anchorNode = sceneNt?.resolvedAnchorId ? state.scene?.nodesById.get(sceneNt.resolvedAnchorId) : null;
      if (nt && anchorNode) {
        pushCurrentStateToUndo('Reset note position');
        const auto = computeAutoNoteOffsetForNode(anchorNode, { ignoreNoteId: nt.id });
        nt.anchorNodeId = anchorNode.id;
        nt.offsetX = auto.offsetX;
        nt.offsetY = auto.offsetY;
        nt.x = auto.worldX;
        nt.y = auto.worldY;
        rebuildScene();
        ws.scheduleLayoutAutoSave(state.layout);
        announceStatus('Snapped note beside anchored sequent');
      }
      return;
    }
    if (op === 'note-anchor-nearest') {
      anchorNoteToNearestSequent(ctxNoteId);
      return;
    }
    if (op === 'note-detach') {
      const nt = state.layout.notes?.find((n) => n.id === ctxNoteId);
      const sceneNt = state.scene?.notes?.find((n) => n.id === ctxNoteId);
      if (nt && sceneNt) {
        pushCurrentStateToUndo('Detach note from sequent');
        nt.x = Math.round(sceneNt.x);
        nt.y = Math.round(sceneNt.y);
        delete nt.anchorNodeId;
        delete nt.offsetX;
        delete nt.offsetY;
        if (state.ui.hoveredNoteId === ctxNoteId || state.ui.focusedNoteId === ctxNoteId) {
          state.ui.hoveredNoteAnchorNodeId = null;
        }
        rebuildScene();
        ws.scheduleLayoutAutoSave(state.layout);
        announceStatus('Detached note into standalone whiteboard note');
      }
      return;
    }
    if (op === 'note-set-color') {
      setBoardNoteColor(ctxNoteId, btn.dataset.noteColor);
      return;
    }
    if (op === 'note-delete') {
      deleteBoardNote(ctxNoteId);
      return;
    }
    if (op === 'reset-selected-trees') {
      resetSelectedTreesLayout();
      return;
    }
    if (op === 'delete-selected-notes') {
      deleteSelectedBoardNotes();
      return;
    }
    if (op === 'clear-selection') {
      clearBoardSelection({ silent: false });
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
    if (op === 'thm-add-note') {
      const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
      if (rawTree?.rootId) {
        selectNode(rawTree.rootId, false);
        addNoteForNode(rawTree.rootId, { autoZoom: true });
      }
      return;
    }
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
      await triggerNodeRuleAction(nid, btn.dataset.ruleIdx, { selectAndOpenInspector: true });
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
    } else if (op === 'node-add-note') {
      addNoteForNode(nid, { autoZoom: true });
    } else if (op === 'node-focus-source') {
      setPaneVisibility({ inspectorOpen: true });
      state.ui.activeSourceLine = node.sourceLine || 1;
      sourceStudio.focusLineColumn(node.sourceLine || 1, 1, { scroll: true, focusTextarea: true });
    }
  });

  // Contextual Code / Source Studio Popover click actions
  codeContextMenu?.addEventListener('click', async (e) => {
    const btn = e.target.closest('[data-code-ctx-op]');
    if (!btn || btn.disabled) return;
    const op = btn.dataset.codeCtxOp;
    const ctx = activeCodeMenuCtx;
    activeCodeMenuCtx = null;
    restoreEditorFocusOnCodeMenuClose = false;

    // Synchronously start any clipboard promise within the transient user gesture before awaiting
    let pendingPastePromise = null;
    if (op === 'paste' && navigator.clipboard && typeof navigator.clipboard.readText === 'function') {
      try {
        pendingPastePromise = navigator.clipboard.readText();
      } catch (err) {
        pendingPastePromise = Promise.reject(err);
      }
    }

    hidePopoverSafe(codeContextMenu);
    if (!ctx || !leanEditor) return;

    const ensureBoardVisibleFromCode = () => {
      if (isCompactViewport() && state.ui.layoutMode === 'code') {
        selectLayoutMode('board');
      } else if (state.ui.layoutMode === 'code' && workspaceLayout?.classList.contains('drawer-collapsed')) {
        setPaneVisibility({ inspectorOpen: true });
      }
    };

    if (op === 'goto-def') {
      codeNav?.recordJumpOrigin();
      if (ctx.defTarget?.kind === 'import' && ctx.defTarget.path) {
        try {
          await ws.switchFile(ctx.defTarget.path);
          announceStatus(`Opened imported module ${ctx.defTarget.path}`);
        } catch (err) {
          announceStatus(err.message);
        }
      } else if (ctx.defTarget?.kind === 'symbol' && ctx.defTarget.ref) {
        await jumpToTheoremDefinition(ctx.defTarget.ref);
      }
      return;
    }

    if (op === 'find-refs') {
      codeNav?.openReferencesAtCaret(ctx.caretOffset);
      return;
    }

    if (op === 'view-git-diff') {
      await codeNav?.openGitDiffDialog(ws.current.activePath);
      return;
    }

    if (op === 'rename') {
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(ctx.caretOffset, ctx.caretOffset);
      sourceStudio.openRenameAtCaret();
      return;
    }

    if (op === 'focus-board') {
      ensureBoardVisibleFromCode();
      if (ctx.rawNodeId) {
        unfoldAncestorsOfNode(ctx.rawNodeId);
      }
      const placed =
        (ctx.rawNodeId && state.scene?.nodesById.get(ctx.rawNodeId)) ||
        (ctx.nodeId && state.scene?.nodesById.get(ctx.nodeId)) ||
        (ctx.treeId ? state.scene?.treesById.get(ctx.treeId)?.rootPlaced : null);
      if (placed) {
        selectNode(placed.id, false, false);
        const layoutTree = state.scene?.treesById.get(placed.treeId);
        const onDeclHeader = Boolean(layoutTree && ctx.line <= (layoutTree.startLine || 0));
        focusTheoremTreeOnBoard(placed.treeId, placed, { preferStep: !onDeclHeader });
        announceStatus(`Focused ⊢ ${placed.goal} on whiteboard`);
      } else if (ctx.treeId) {
        focusTheoremTreeOnBoard(ctx.treeId);
        announceStatus('Focused theorem on whiteboard');
      }
      return;
    }

    if (op === 'complete') {
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(ctx.caretOffset, ctx.caretOffset);
      sourceStudio.triggerCompletions();
      return;
    }

    if (op === 'toggle-comment') {
      sourceStudio.toggleCommentSelection({ selStart: ctx.selStart, selEnd: ctx.selEnd });
      return;
    }

    if (op === 'next-issue') {
      sourceStudio.stepToIssue(1);
      return;
    }

    if (op === 'elaborate') {
      await elaborateEditorSource();
      return;
    }

    if (op === 'extract-lemma') {
      const nid = btn.dataset.nodeId || ctx.rawNodeId || ctx.nodeId;
      if (nid) {
        unfoldAncestorsOfNode(nid);
        const targetNode = state.scene?.nodesById.get(nid);
        if (targetNode) {
          openExtractLemmaModal(targetNode);
        }
      }
      return;
    }

    if (op === 'add-note') {
      const nid = btn.dataset.nodeId || ctx.rawNodeId || ctx.nodeId;
      if (nid) {
        ensureBoardVisibleFromCode();
        unfoldAncestorsOfNode(nid);
        if (state.scene?.nodesById.has(nid)) {
          selectNode(nid, false, false);
          addNoteForNode(nid, { autoZoom: true });
        }
      }
      return;
    }

    if (op === 'copy') {
      const text = leanEditor.value.slice(ctx.selStart, ctx.selEnd);
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(ctx.selStart, ctx.selEnd);
      if (!text) return;
      let copied = false;
      if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
        try {
          await navigator.clipboard.writeText(text);
          copied = true;
        } catch {}
      }
      if (!copied) {
        try {
          copied = document.execCommand('copy');
        } catch {}
      }
      if (!copied) {
        copied = legacyClipboardCopy(text);
      }
      announceStatus(copied ? 'Copied selection to clipboard' : 'Copy failed');
      return;
    }

    if (op === 'cut') {
      if (leanEditor.readOnly || leanEditor.disabled || ctx.selEnd <= ctx.selStart) return;
      const text = leanEditor.value.slice(ctx.selStart, ctx.selEnd);
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(ctx.selStart, ctx.selEnd);
      let copied = false;
      if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
        try {
          await navigator.clipboard.writeText(text);
          copied = true;
        } catch {}
      }
      if (!copied) {
        copied = legacyClipboardCopy(text);
      }
      if (!copied) {
        announceStatus(`Clipboard access denied — press ${SHORTCUTS.mod}X to cut`);
        return;
      }
      sourceStudio.replaceRangeUndoable(ctx.selStart, ctx.selEnd, '', ctx.selStart, ctx.selStart);
      announceStatus('Cut selection to clipboard');
      return;
    }

    if (op === 'paste') {
      if (leanEditor.readOnly || leanEditor.disabled) return;
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(ctx.selStart, ctx.selEnd);
      if (!pendingPastePromise) {
        announceStatus(`Clipboard read unavailable — press ${SHORTCUTS.mod}V (or ${SHORTCUTS.shiftPrefix}Right-Click) to paste`);
        return;
      }
      try {
        const rawClip = await pendingPastePromise;
        const normalized = String(rawClip ?? '').replace(/\r\n?/g, '\n');
        sourceStudio.replaceRangeUndoable(ctx.selStart, ctx.selEnd, normalized);
      } catch {
        leanEditor.focus({ preventScroll: true });
        leanEditor.setSelectionRange(ctx.selStart, ctx.selEnd);
        announceStatus(`Browser blocked clipboard read — press ${SHORTCUTS.mod}V (or ${SHORTCUTS.shiftPrefix}Right-Click) to paste`);
      }
      return;
    }

    if (op === 'select-all') {
      const prevTop = leanEditor.scrollTop;
      const prevLeft = leanEditor.scrollLeft;
      leanEditor.focus({ preventScroll: true });
      leanEditor.setSelectionRange(0, leanEditor.value.length);
      leanEditor.scrollTop = prevTop;
      leanEditor.scrollLeft = prevLeft;
    }
  });

  // Keyboard navigation (`ArrowDown`/`ArrowUp`/`Home`/`End`/`Tab`) inside context menu
  // without synchronous `focus()` churn on pointer hover!
  window.addEventListener('keydown', (e) => {
    const openMenu = getOpenContextMenu();
    if (!openMenu) return;
    if (e.key === 'Tab' && openMenu.contains(document.activeElement)) {
      restoreEditorFocusOnCodeMenuClose = false;
      hidePopoverSafe(openMenu);
      if (openMenu === codeContextMenu && leanEditor) {
        e.preventDefault();
        leanEditor.focus({ preventScroll: true });
      }
      return;
    }
    if (!['ArrowDown', 'ArrowUp', 'Home', 'End'].includes(e.key)) return;
    const group = openMenu.querySelector('.popover-menu-list');
    if (!group) return;
    const items = [...group.querySelectorAll('button')].filter((b) => !b.disabled);
    if (items.length === 0) return;

    const cur = items.indexOf(document.activeElement);
    if (cur < 0) {
      const inOtherField =
        document.activeElement?.matches?.('input, textarea, select, [contenteditable="true"]') &&
        !(openMenu === codeContextMenu && document.activeElement === leanEditor);
      if (inOtherField) return;
      // Enter menu on first ArrowDown/ArrowUp after a pointer click open
      e.preventDefault();
      e.stopPropagation();
      if (openMenu === codeContextMenu) {
        restoreEditorFocusOnCodeMenuClose = true;
      }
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
    e.stopPropagation();
    items[next]?.focus({ preventScroll: true });
  }, true);
}

function nextAvailableDeclName(baseName, { alwaysNumber = false, startIndex = 1 } = {}) {
  const existing = new Set((state.forest?.trees || []).map((t) => t.name));
  if (!alwaysNumber && !existing.has(baseName)) {
    return baseName;
  }
  let idx = alwaysNumber ? startIndex : Math.max(2, startIndex);
  while (existing.has(`${baseName}_${idx}`)) {
    idx++;
  }
  return `${baseName}_${idx}`;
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

function centeredCameraNotePos() {
  const typo = getTypographyMetrics();
  return {
    x: Math.round(state.camera.x - NOTE_BASE_WIDTH * 0.5 * typo.scale),
    y: Math.round(state.camera.y - NOTE_BASE_MIN_HEIGHT * 0.5 * typo.scale),
  };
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

function findNearestVisibleSequent(worldX, worldY) {
  const vis = state.scene?.visibleNodes;
  if (!Array.isArray(vis) || vis.length === 0) return null;
  let best = null;
  let bestDistSq = Infinity;
  for (let i = 0; i < vis.length; i++) {
    const n = vis[i];
    const clampedX = clamp(worldX, n.x, n.x + n.w);
    const clampedY = clamp(worldY, n.y, n.y + n.h);
    const dx = worldX - clampedX;
    const dy = worldY - clampedY;
    const d2 = dx * dx + dy * dy;
    if (d2 < bestDistSq) {
      bestDistSq = d2;
      best = n;
    }
  }
  return best;
}

function computeAutoNoteOffsetForNode(node, { ignoreNoteId = '' } = {}) {
  const typo = getTypographyMetrics();
  const noteW = Math.round(NOTE_BASE_WIDTH * typo.scale);
  const noteH = Math.round(NOTE_BASE_MIN_HEIGHT * typo.scale);
  const gapX = Math.round(28 * typo.scale);
  const baseOffsetY = Math.round(-19.5 * typo.scale);
  const bar = state.scene?.bars?.find((b) => b.nodeId === node.id) || null;

  const rightEdge = Math.max(node.x + node.w, bar ? (bar.ruleX ?? (bar.x2 + 8)) + bar.ruleW : node.x + node.w);
  const leftEdge = Math.min(node.x, bar ? bar.x1 : node.x);

  const rightCandX = Math.round(rightEdge + gapX);
  const leftCandX = Math.round(leftEdge - gapX - noteW);
  const candY = Math.round(node.cy + baseOffsetY);

  let chosenX = rightCandX;
  if (state.scene?.rtree) {
    const scratchR = [];
    state.scene.rtree.search(
      { minX: rightCandX, minY: candY, maxX: rightCandX + noteW, maxY: candY + noteH },
      scratchR,
    );
    const rightHitsOtherTree = scratchR.some(
      (it) => (it.kind === 'node' || it.kind === 'bar' || it.kind === 'caption') && it.ref.treeId !== node.treeId,
    );
    if (rightHitsOtherTree) {
      const scratchL = [];
      state.scene.rtree.search(
        { minX: leftCandX, minY: candY, maxX: leftCandX + noteW, maxY: candY + noteH },
        scratchL,
      );
      const leftHitsAny = scratchL.some(
        (it) => it.kind === 'node' || it.kind === 'bar' || it.kind === 'caption',
      );
      if (!leftHitsAny) {
        chosenX = leftCandX;
      }
    }
  }

  let wx = chosenX;
  let wy = candY;
  const existingVisNotes = state.scene?.notes || [];
  for (let step = 0; step < 8; step++) {
    const collided = existingVisNotes.some(
      (existing) => existing.id !== ignoreNoteId && Math.abs(existing.x - wx) < 22 && Math.abs(existing.y - wy) < 22,
    );
    if (!collided) break;
    wx += Math.round(22 * typo.scale);
    wy += Math.round(26 * typo.scale);
  }

  return {
    offsetX: Math.round(wx - node.cx),
    offsetY: Math.round(wy - node.cy),
    worldX: wx,
    worldY: wy,
  };
}

function ensureNoteVisibleForEditing(worldX, worldY, autoZoom = true) {
  const typo = getTypographyMetrics();
  const noteW = Math.round(NOTE_BASE_WIDTH * typo.scale);
  const noteH = Math.round(NOTE_BASE_MIN_HEIGHT * typo.scale);
  const noteCenterX = worldX + Math.round(noteW * 0.5);
  const noteCenterY = worldY + Math.round(noteH * 0.5);

  if (state.camera.zoom < 0.30) {
    state.camera.wheelZoom.active = false;
    state.camera.panSmooth.active = false;
    state.camera.zoom = state.camera.targetZoom = 0.82;
    state.camera.x = state.camera.targetX = noteCenterX;
    state.camera.y = state.camera.targetY = noteCenterY;
    state.camera.animating = false;
    return;
  }

  const viewBox = renderer.getViewportWorldBox(state.camera, 60);
  const completelyOffscreen =
    worldX + noteW < viewBox.minX ||
    worldX > viewBox.maxX ||
    worldY + noteH < viewBox.minY ||
    worldY > viewBox.maxY;

  const minZ = autoZoom ? 0.72 : state.camera.zoom;
  if (completelyOffscreen) {
    const targetZoom = Math.max(state.camera.zoom, minZ);
    const { padTop, padBottom } = getStageSafeMargins();
    const offsetY = ((padBottom - padTop) * 0.5) / targetZoom;
    setCameraTarget(noteCenterX, noteCenterY + offsetY, targetZoom, { instant: true });
    return;
  }

  ensureNodeVisibleInStage({ cx: noteCenterX, cy: noteCenterY }, { minZoom: minZ });
}

function addNoteForNode(nodeId, { customWorldPos = null, autoZoom = true } = {}) {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to add whiteboard notes.');
    return;
  }
  if (!state.forest || !state.scene) return;
  const node = state.scene.nodesById.get(nodeId);
  if (!node) return;

  pushCurrentStateToUndo('Add note');
  if (!Array.isArray(state.layout.notes)) state.layout.notes = [];

  let offsetX;
  let offsetY;
  let wx;
  let wy;
  if (customWorldPos && Number.isFinite(customWorldPos.x) && Number.isFinite(customWorldPos.y)) {
    wx = Math.round(customWorldPos.x);
    wy = Math.round(customWorldPos.y);
    offsetX = Math.round(wx - node.cx);
    offsetY = Math.round(wy - node.cy);
  } else {
    const auto = computeAutoNoteOffsetForNode(node);
    offsetX = auto.offsetX;
    offsetY = auto.offsetY;
    wx = auto.worldX;
    wy = auto.worldY;
  }

  const noteId = `note_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
  state.layout.notes.push({
    id: noteId,
    title: '',
    body: '',
    color: 'slate',
    anchorNodeId: node.id,
    offsetX,
    offsetY,
    x: wx,
    y: wy,
  });

  ensureNoteVisibleForEditing(wx, wy, autoZoom);
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  renderer.render(state.scene, state.camera, state.ui);
  if (!focusNoteBody(noteId)) {
    requestAnimationFrame(() => focusNoteBody(noteId));
  }
  announceStatus(`Added note on ⊢ ${node.goal} — type comment or press Esc to finish`);
}

function addSequentNoteFromShortcut() {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to add whiteboard notes.');
    return;
  }
  if (!state.forest) return;
  if (state.scene && state.scene.visibleNodes.length > 0) {
    const viewBox = renderer.getViewportWorldBox(state.camera, 160);
    const selNode = state.ui.selectedNodeId ? state.scene.nodesById.get(state.ui.selectedNodeId) : null;
    const selInView = selNode &&
      selNode.cx >= viewBox.minX &&
      selNode.cx <= viewBox.maxX &&
      selNode.cy >= viewBox.minY &&
      selNode.cy <= viewBox.maxY;

    if (selInView) {
      addNoteForNode(selNode.id, { autoZoom: true });
      return;
    }

    const nearestInView = findNearestVisibleSequent(state.camera.x, state.camera.y);
    const chosen = nearestInView || selNode;
    if (chosen) {
      selectNode(chosen.id, false);
      addNoteForNode(chosen.id, { autoZoom: true });
      return;
    }
  }
  const fallback = centeredCameraNotePos();
  addBoardNoteAt(fallback.x, fallback.y, { autoZoom: true, stagger: true });
}

function addBoardNoteAt(worldX, worldY, opts = {}) {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to add whiteboard notes.');
    return;
  }
  if (!state.forest) return;
  const autoZoom = typeof opts === 'boolean' ? opts : Boolean(opts.autoZoom);
  const stagger = typeof opts === 'object' && Boolean(opts.stagger);
  const typo = getTypographyMetrics();
  const staggerStep = Math.round(24 * typo.scale);

  let nx = Math.round(worldX);
  let ny = Math.round(worldY);
  if (stagger && state.scene?.notes) {
    for (let step = 0; step < 8; step++) {
      const collided = state.scene.notes.some(
        (existing) => Math.abs(existing.x - nx) < 20 && Math.abs(existing.y - ny) < 20
      );
      if (!collided) break;
      nx += staggerStep;
      ny += staggerStep;
    }
  }

  pushCurrentStateToUndo('Add note');
  if (!Array.isArray(state.layout.notes)) state.layout.notes = [];

  const noteId = `note_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
  state.layout.notes.push({
    id: noteId,
    title: '',
    body: '',
    color: 'slate',
    x: nx,
    y: ny,
  });

  ensureNoteVisibleForEditing(nx, ny, autoZoom);
  rebuildScene();
  ws.scheduleLayoutAutoSave(state.layout);
  renderer.render(state.scene, state.camera, state.ui);
  if (!focusNoteBody(noteId)) {
    requestAnimationFrame(() => focusNoteBody(noteId));
  }
  announceStatus('Added standalone note — type memo or drag ○ port onto a sequent');
}

function openNewTheoremModal(customPos = null) {
  if (!ws.session.canExecute) {
    announceStatus('Static read-only view — sign in to add or edit theorems.');
    return;
  }
  if (!canMutateCurrentEnvironment()) {
    announceStatus('Interactive whiteboard edits are not supported by this prover environment — edit source directly.');
    return;
  }
  if (isBoardStale()) {
    announceStatus(`Source edited — press Elaborate (${SHORTCUTS.mod}↵) before adding a theorem`);
    return;
  }
  state.ui.pendingTheoremPos = customPos;
  theoremForm.reset();
  renderActionableErrorBanner(thmServerError, '');
  thmModeInput.value = 'add_theorem';
  thmSourceNodeInput.value = '';
  theoremDialogTitle.textContent = 'New Theorem on Whiteboard';
  theoremDialogDesc.textContent = 'Create a new open derivation tree directly on the whiteboard and verify its signature with the active kernel.';
  thmKindFieldset.hidden = false;
  thmNameGroup.hidden = false;
  thmNameInput.disabled = false;
  thmNameInput.required = true;
  thmBindersGroup.hidden = false;
  thmGoalGroup.hidden = false;
  thmGoalInput.required = true;
  thmGoalInput.readOnly = false;

  thmNameInput.value = nextAvailableDeclName('lemma', {
    alwaysNumber: true,
    startIndex: (state.forest?.trees?.length || 0) + 1,
  });
  syncThmNameCustomValidity();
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
  renderActionableErrorBanner(thmServerError, '');
  thmModeInput.value = 'extract_lemma';
  thmSourceNodeInput.value = node.id;
  theoremDialogTitle.textContent = 'Extract Subgoal as Standalone Theorem';
  theoremDialogDesc.textContent = 'Hoists this open sequent (Γ ⊢ φ) into its own theorem tree above the current declaration and links both trees.';
  thmKindFieldset.hidden = true;
  thmNameGroup.hidden = false;
  thmNameInput.disabled = false;
  thmNameInput.required = true;
  thmBindersGroup.hidden = true;
  thmGoalGroup.hidden = false;
  thmGoalInput.required = true;
  thmGoalInput.readOnly = true;

  const shortTreeName = (node.treeName || 'subgoal').split('.').pop() || 'subgoal';
  thmNameInput.value = nextAvailableDeclName(`${shortTreeName}_lem`, { alwaysNumber: false });
  syncThmNameCustomValidity();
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
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-undo"></use></svg>
          <span>Undo</span>
        </span>
        <span class="popover-kbd" aria-hidden="true">${SHORTCUTS.mod}Z</span>
      </button>
      <button type="button" class="popover-undo-btn" data-ctx-op="redo" ${canRedo ? '' : 'disabled'} aria-label="Redo">
        <span class="popover-undo-label">
          <svg class="ui-icon" width="12" height="12" aria-hidden="true"><use href="#ico-redo"></use></svg>
          <span>Redo</span>
        </span>
        <span class="popover-kbd" aria-hidden="true">${SHORTCUTS.modShift}Z</span>
      </button>
    </div>
  `;
}

function buildMultiSelectionMenuSectionHTML({
  includeLeadingSep = true,
  omitSingleNoteDelete = false,
  omitSingleTreeReset = false,
} = {}) {
  if (!hasBoardSelection()) return '';
  const canResetSelectedTrees = hasAnySelectedTreeOffsets();
  const tc = state.ui.selectedTreeIds.size;
  const noteCount = state.ui.selectedNoteIds.size;
  let items = '';

  if (canResetSelectedTrees && (!omitSingleTreeReset || tc > 1)) {
    items += `
      <button type="button" class="popover-item" data-ctx-op="reset-selected-trees">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-arrange"></use></svg>
          <span>${tc === 1 ? 'Snap Selected Tree to Auto-Grid' : `Reset ${tc} Selected Trees Position`}</span>
        </span>
      </button>
    `;
  }
  items += `
    <button type="button" class="popover-item" data-ctx-op="clear-selection">
      <span>Clear Selection</span>
      <span class="popover-item-code" aria-hidden="true">Esc</span>
    </button>
  `;
  if (noteCount > 0 && (!omitSingleNoteDelete || noteCount > 1)) {
    items += `
      <button type="button" class="popover-item is-danger" data-ctx-op="delete-selected-notes">
        <span>${noteCount === 1 ? 'Delete Selected Note' : `Delete ${noteCount} Selected Notes`}</span>
        <span class="popover-item-code" aria-hidden="true">⌫</span>
      </button>
    `;
  }
  return `${includeLeadingSep ? '<hr class="popover-sep">' : ''}${items}`;
}

function openCanvasContextMenu(worldX, worldY, clientX, clientY, { focusFirst = false } = {}) {
  const wx = Math.round(worldX);
  const wy = Math.round(worldY);
  const linksChecked = Boolean(state.ui.showLinks);
  const canArrange = hasAnyTreeOffsets(state.layout, state.forest?.trees || []);
  const stale = isBoardStale();
  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();
  const selSection = buildMultiSelectionMenuSectionHTML({ includeLeadingSep: true });

  const html = `
    <div class="popover-head is-sans">${hasBoardSelection() ? describeBoardSelection() : 'Whiteboard'}</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Whiteboard actions">
      <button type="button" class="popover-item is-recommended" data-ctx-op="new-theorem-here" data-wx="${wx}" data-wy="${wy}" ${(stale || !canMut) ? 'disabled' : ''}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-theorem-add"></use></svg>
          <span>New Theorem Here…</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">T</span>
      </button>
      <button type="button" class="popover-item" data-ctx-op="new-note-here" data-wx="${wx}" data-wy="${wy}" ${canExec ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-note"></use></svg>
          <span>Add Note Here</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">N</span>
      </button>
      ${selSection}
      <hr class="popover-sep">
      <button type="button" class="popover-item" data-ctx-op="fit-board">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-fit"></use></svg>
          <span>Fit All in View</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">F</span>
      </button>
      <button type="button" class="popover-item" data-ctx-op="arrange-board" ${canArrange ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-arrange"></use></svg>
          <span>Auto-Arrange Trees</span>
        </span>
      </button>
      <button type="button" role="menuitemcheckbox" aria-checked="${linksChecked}" class="popover-item" data-ctx-op="toggle-links">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-links"></use></svg>
          <span>Show Cross-Tree Links</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${linksChecked ? '✓' : ''}</span>
      </button>
    </div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY, {
    focusFirst,
    menuLabel: 'Whiteboard actions',
  });
}

function openNoteContextMenu(noteId, clientX, clientY, { focusFirst = false } = {}) {
  const sceneNt = state.scene?.notes?.find((n) => n.id === noteId);
  if (!sceneNt) return;
  if (!ws.session.canExecute) {
    if (!sceneNt.resolvedAnchorId) return;
    const headHtml = `<div class="popover-head">Note · ⊢ ${formatFormulaHTML(sceneNt.resolvedAnchorGoal)}</div>`;
    const html = `
      ${headHtml}
      <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Note actions">
        <button type="button" class="popover-item" data-ctx-op="note-focus-anchor" data-note-id="${escapeHTML(noteId)}">
          <span>Inspect Anchored Sequent</span>
        </button>
      </div>
    `;
    presentContextMenuAt(html, clientX, clientY, {
      focusFirst,
      menuLabel: 'Note actions',
    });
    return;
  }
  const hasSequents = Boolean(state.scene?.visibleNodes?.length);

  let listHtml = '';
  if (sceneNt.resolvedAnchorId) {
    const anchorNode = state.scene?.nodesById.get(sceneNt.resolvedAnchorId);
    const autoOff = anchorNode ? computeAutoNoteOffsetForNode(anchorNode, { ignoreNoteId: noteId }) : null;
    const curOx = sceneNt.x - (anchorNode?.cx || 0);
    const curOy = sceneNt.y - (anchorNode?.cy || 0);
    const canSnapBeside = Boolean(
      autoOff && Math.hypot(curOx - autoOff.offsetX, curOy - autoOff.offsetY) > 4
    );

    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="note-focus-anchor" data-note-id="${escapeHTML(noteId)}">
        <span>Inspect Anchored Sequent</span>
      </button>
    `;
    if (canSnapBeside) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="note-reset-offset" data-note-id="${escapeHTML(noteId)}">
          <span>Snap Beside Sequent</span>
        </button>
      `;
    }
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="note-detach" data-note-id="${escapeHTML(noteId)}">
        <span>Detach from Sequent</span>
      </button>
    `;
  } else {
    if (hasSequents) {
      listHtml += `
        <button type="button" class="popover-item is-recommended" data-ctx-op="note-anchor-nearest" data-note-id="${escapeHTML(noteId)}">
          <span>Anchor to Nearest Sequent</span>
        </button>
      `;
    }
    if (sceneNt.isOrphanAnchor) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="note-detach" data-note-id="${escapeHTML(noteId)}">
          <span>Detach from Missing Sequent</span>
        </button>
      `;
    }
  }

  const curColor = normalizeNoteColor(sceneNt.color);
  const swatchesHtml = NOTE_COLOR_OPTIONS.map((opt) => `
    <button
      type="button"
      role="menuitemradio"
      aria-checked="${String(curColor === opt.id)}"
      class="popover-color-swatch"
      data-ctx-op="note-set-color"
      data-note-id="${escapeHTML(noteId)}"
      data-note-color="${opt.id}"
      aria-label="Color: ${opt.label}"
      title="${opt.label}"
    ></button>
  `).join('');

  const isInGroupNoteSel = Boolean(!sceneNt.resolvedAnchorId && state.ui.selectedNoteIds.has(noteId) && boardSelectionCount() > 1);
  if (listHtml) {
    listHtml += `<hr class="popover-sep">`;
  }
  listHtml += `
    <div class="popover-color-bar" role="group" aria-label="Note color">
      <span class="popover-color-label" aria-hidden="true">Color</span>
      <div class="popover-color-swatches">${swatchesHtml}</div>
    </div>
    ${isInGroupNoteSel ? buildMultiSelectionMenuSectionHTML({ includeLeadingSep: true, omitSingleNoteDelete: true }) : ''}
    <hr class="popover-sep">
    <button type="button" class="popover-item is-danger" data-ctx-op="note-delete" data-note-id="${escapeHTML(noteId)}">
      <span>Delete Note</span>
    </button>
  `;

  const headHtml = sceneNt.resolvedAnchorId
    ? `<div class="popover-head">Note · ⊢ ${formatFormulaHTML(sceneNt.resolvedAnchorGoal)}</div>`
    : `<div class="popover-head is-sans">Note</div>`;

  const html = `
    ${headHtml}
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Note actions">${listHtml}</div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY, {
    focusFirst,
    menuLabel: 'Note actions',
  });
}

function openTheoremContextMenu(treeId, clientX, clientY, { focusFirst = false } = {}) {
  const rawTree = state.forest?.trees?.find((t) => t.id === treeId);
  const rootNode = rawTree ? state.scene?.nodesById.get(rawTree.rootId) : null;
  if (!rawTree) return;

  const stale = isBoardStale();
  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();
  const hasSubtrees = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0);
  const anyUnfolded = rawTree.nodes.some((n) => n.depth >= 1 && n.premiseIds?.length > 0 && !state.layout.foldedNodes[n.id]);
  const hasTreeOffset = Boolean(getTreeOffset(state.layout, rawTree));

  let listHtml = '';
  if (canExec) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="thm-add-note" data-tree-id="${escapeHTML(rawTree.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-note"></use></svg>
          <span>Add Note</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.shiftPrefix}N</span>
      </button>
    `;
  }
  listHtml += `
    <button type="button" class="popover-item" data-ctx-op="thm-focus-source" data-tree-id="${escapeHTML(rawTree.id)}">
      <span class="popover-item-main">
        <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-code"></use></svg>
        <span>Focus in Source</span>
      </span>
      <span class="popover-item-code" aria-hidden="true">L${rawTree.startLine}</span>
    </button>
  `;

  if (hasSubtrees) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="thm-toggle-fold" data-tree-id="${escapeHTML(rawTree.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-fold"></use></svg>
          <span>${anyUnfolded ? 'Fold Subtrees' : 'Expand Subtrees'}</span>
        </span>
      </button>
    `;
  }

  if (hasTreeOffset) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="thm-snap-grid" data-tree-id="${escapeHTML(rawTree.id)}">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-arrange"></use></svg>
          <span>Snap Tree to Auto-Grid</span>
        </span>
      </button>
    `;
  }

  if (state.ui.selectedTreeIds.has(rawTree.id) && boardSelectionCount() > 1) {
    listHtml += buildMultiSelectionMenuSectionHTML({
      includeLeadingSep: true,
      omitSingleTreeReset: hasTreeOffset,
    });
  }

  if (canMut && rootNode?.canPrune) {
    listHtml += `
      <hr class="popover-sep">
      <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(rootNode.id)}" ${stale ? 'disabled' : ''}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-reset"></use></svg>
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

  presentContextMenuAt(html, clientX, clientY, {
    focusFirst,
    menuLabel: 'Theorem actions',
  });
}

function openNodeContextMenu(nodeId, clientX, clientY, fromStub = false, { focusFirst = false } = {}) {
  const node = state.scene?.nodesById.get(nodeId);
  if (!node) return;
  const stale = isBoardStale();
  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();
  const disAttr = stale ? ' disabled' : '';

  let listHtml = '';

  const hasRuleList = Boolean(canMut && node.canEdit && node.actions?.length);
  const showPrune = Boolean(canMut && node.canPrune && (!hasRuleList || node.hasError));

  if (fromStub) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="jump-detached" data-node-id="${escapeHTML(node.id)}">
        <span>Jump to Detached Subtree</span>
      </button>
      <button type="button" class="popover-item is-recommended" data-ctx-op="unpin" data-node-id="${escapeHTML(node.id)}">
        <span>Snap Branch Back Here</span>
      </button>
      <hr class="popover-sep">
    `;
  }

  if (hasRuleList) {
    const topActions = node.actions.slice(0, 8);
    listHtml += topActions.map((act, idx) => `
      <button type="button" class="popover-item${act.recommended ? ' is-recommended' : ''}" data-ctx-op="rule" data-node-id="${escapeHTML(node.id)}" data-rule-idx="${idx}"${disAttr}>
        <span>${escapeHTML(act.label)}</span>
        <span class="popover-item-code" aria-hidden="true">${escapeHTML(act.ruleSymbol || '')}</span>
      </button>
    `).join('');
    listHtml += `<hr class="popover-sep">`;
    if (!node.hasError) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="extract" data-node-id="${escapeHTML(node.id)}"${disAttr}>
          <span>Extract as Standalone Theorem…</span>
        </button>
      `;
    }
    if (node.isPinned && !fromStub) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="unpin" data-node-id="${escapeHTML(node.id)}">
          <span>Snap Branch Back to Tree</span>
        </button>
      `;
    }
  } else {
    if (node.premiseIds?.length > 0) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="fold" data-node-id="${escapeHTML(node.id)}">
          <span>${node.folded ? `Unfold Premises (+${node.hiddenCount})` : 'Fold Premises'}</span>
        </button>
      `;
    }
    if (node.isPinned && !fromStub) {
      listHtml += `
        <button type="button" class="popover-item" data-ctx-op="unpin" data-node-id="${escapeHTML(node.id)}">
          <span>Snap Branch Back to Tree</span>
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
  }

  if (!fromStub && canExec) {
    listHtml += `
      <button type="button" class="popover-item" data-ctx-op="node-add-note" data-node-id="${escapeHTML(node.id)}">
        <span>Add Note</span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.shiftPrefix}N</span>
      </button>
    `;
  }
  listHtml += `
    <button type="button" class="popover-item" data-ctx-op="node-focus-source" data-node-id="${escapeHTML(node.id)}">
      <span>Focus in Source</span>
      <span class="popover-item-code" aria-hidden="true">L${node.sourceLine || 1}</span>
    </button>
  `;
  if (node.treeId && state.ui.selectedTreeIds.has(node.treeId) && boardSelectionCount() > 1) {
    listHtml += buildMultiSelectionMenuSectionHTML({ includeLeadingSep: true });
  }
  if (showPrune) {
    listHtml += `
      <hr class="popover-sep">
      <button type="button" class="popover-item is-danger" data-ctx-op="prune" data-node-id="${escapeHTML(node.id)}"${disAttr}>
        <span>Reset Subtree to sorry</span>
      </button>
    `;
  }

  const html = `
    <div class="popover-head">⊢ ${formatFormulaHTML(node.goal)}</div>
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Sequent actions">${listHtml}</div>
    ${buildPopoverHistoryBarHTML()}
  `;

  presentContextMenuAt(html, clientX, clientY, {
    focusFirst,
    menuLabel: 'Sequent actions',
  });
}

function openCodeContextMenu({
  clientX,
  clientY,
  fromKeyboard = false,
  caretOffset = 0,
  selStart = 0,
  selEnd = 0,
  line = 1,
  span = null,
} = {}) {
  if (!codeContextMenu || !codeMenuCursorAnchor || !leanEditor) return;
  hidePopoverSafe(nodeContextMenu);

  const src = leanEditor.value || '';
  const isReadOnly = Boolean(leanEditor.readOnly || leanEditor.disabled);
  const hasSelection = selEnd > selStart;
  const stale = isBoardStale();
  const canExec = Boolean(ws.session.canExecute);
  const canMut = canMutateCurrentEnvironment();

  const rawElabNode = state.forest
    ? findBestElaboratedNodeForLine(
        state.forest,
        span ? { treeId: span.id, qualifiedName: span.qualifiedName, shortName: span.name } : null,
        line,
      )
    : null;
  const rawElabTree = rawElabNode
    ? (state.forest?.trees?.find((t) => t.nodes?.includes(rawElabNode)) || null)
    : null;
  const exactPlacedNode = rawElabNode ? (state.scene?.nodesById.get(rawElabNode.id) || null) : null;
  const visibleNode = exactPlacedNode || resolveVisibleNodeForSourceLine(line, rawElabTree?.id || span?.id || null);
  const seqNode = exactPlacedNode || rawElabNode || visibleNode || null;
  const targetTreeId =
    exactPlacedNode?.treeId ||
    rawElabTree?.id ||
    visibleNode?.treeId ||
    (span && state.scene?.treesById.has(span.id) ? span.id : '');
  const canFocusBoard = Boolean(state.scene && (seqNode || targetTreeId));

  const defTarget = !hasSelection ? sourceStudio.resolveDefinitionAtOffset(caretOffset) : null;
  const showGoToDef = Boolean(defTarget && !(defTarget.kind === 'symbol' && defTarget.isSelfDeclLine));
  const renamePlan = (!hasSelection && !isReadOnly && canExec)
    ? sourceStudio.peekRenamePlanAtOffset(caretOffset)
    : { canRename: false };
  const canRenameNow = Boolean(renamePlan?.canRename && canExec && !state.mutating && !isReadOnly);
  const issues = sourceStudio.getIssueSummary();

  activeCodeMenuCtx = {
    caretOffset,
    selStart,
    selEnd,
    line,
    treeId: targetTreeId,
    nodeId: (exactPlacedNode || visibleNode)?.id || '',
    rawNodeId: rawElabNode?.id || '',
    defTarget,
  };
  restoreEditorFocusOnCodeMenuClose = Boolean(fromKeyboard);

  let headHtml = '';
  if (hasSelection) {
    const startLn = offsetToLine(sourceStudio.lineStarts, selStart);
    const endLn = offsetToLine(sourceStudio.lineStarts, Math.max(selStart, selEnd - 1));
    const spanCount = Math.max(1, endLn - startLn + 1);
    headHtml = `<div class="popover-head is-sans">${spanCount > 1 ? `${spanCount} Lines Selected · L${startLn}–${endLn}` : `Selection · L${startLn}`}</div>`;
  } else if (defTarget?.kind === 'import') {
    headHtml = `<div class="popover-head is-sans">import · ${escapeHTML(defTarget.path)}</div>`;
  } else if (!stale && seqNode?.goal) {
    headHtml = `<div class="popover-head">⊢ ${formatFormulaHTML(seqNode.goal)}</div>`;
  } else if (span) {
    headHtml = `<div class="popover-head is-sans">${escapeHTML(span.declKind)} ${escapeHTML(span.name)} · L${line}</div>`;
  } else {
    const activeFileLabel = ws.current.activePath || sourceStudio.filename || 'Source';
    headHtml = `<div class="popover-head is-sans">${escapeHTML(activeFileLabel)} · L${line}</div>`;
  }

  const sections = [];

  // Section 1: Symbol / Module / Board Navigation (& Rename when editable)
  let navSection = '';
  if (showGoToDef) {
    if (defTarget.kind === 'import') {
      navSection += `
        <button type="button" class="popover-item is-recommended" data-code-ctx-op="goto-def">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-file"></use></svg>
            <span class="popover-item-label">Open ${escapeHTML(defTarget.path)}</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">F12</span>
        </button>
      `;
    } else if (defTarget.kind === 'symbol' && defTarget.ref) {
      const extBase = defTarget.ref.filePath ? defTarget.ref.filePath.split('/').pop() : '';
      const goLabel = extBase
        ? `Go to ${escapeHTML(defTarget.ref.name)} (${escapeHTML(extBase)})`
        : `Go to ${escapeHTML(defTarget.ref.name)}`;
      navSection += `
        <button type="button" class="popover-item" data-code-ctx-op="goto-def">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-goto"></use></svg>
            <span class="popover-item-label">${goLabel}</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">F12</span>
        </button>
      `;
    }
  }
  if (!hasSelection) {
    const refsAtCursor = collectSymbolReferences({
      source: src,
      caretOffset,
      filePath: ws.current.activePath || sourceStudio.filename || 'Main.lean',
      profile: sourceStudio.profile,
      forest: state.forest,
      workspaceFiles: ws.current.files,
      symbolIndex: sourceStudio.symbolIndex,
    });
    if (refsAtCursor.found && refsAtCursor.items.length > 0) {
      navSection += `
        <button type="button" class="popover-item" data-code-ctx-op="find-refs">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-search"></use></svg>
            <span class="popover-item-label">Find References (${refsAtCursor.items.length})</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">${escapeHTML(SHORTCUTS.shiftPrefix)}F12</span>
        </button>
      `;
    }
  }
  if (!isReadOnly && !hasSelection) {
    const renameLabel = canRenameNow && renamePlan.oldName
      ? `Rename ${escapeHTML(renamePlan.oldName)}…`
      : 'Rename Symbol…';
    navSection += `
      <button type="button" class="popover-item" data-code-ctx-op="rename" ${canRenameNow ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-edit"></use></svg>
          <span class="popover-item-label">${renameLabel}</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">F2</span>
      </button>
    `;
  }
  const activeGitBadge = ws.current.activePath ? gitCtl?.getFileBadge(ws.current.activePath) : null;
  if (ws.canWriteCurrent && gitCtl?.status?.initialized && (activeGitBadge || ws.activeFile?.dirty)) {
    navSection += `
      <button type="button" class="popover-item" data-code-ctx-op="view-git-diff">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-git-branch"></use></svg>
          <span class="popover-item-label">View Git Diff…</span>
        </span>
      </button>
    `;
  }
  if (canFocusBoard || (!hasSelection && !isReadOnly)) {
    navSection += `
      <button type="button" class="popover-item" data-code-ctx-op="focus-board" ${canFocusBoard ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-board"></use></svg>
          <span class="popover-item-label">Focus on Board</span>
        </span>
      </button>
    `;
  }
  if (isReadOnly && issues.total > 0) {
    const issueLabel = issues.errorCount > 0
      ? (issues.holeCount > 0 ? 'Next Diagnostic / Goal' : 'Next Diagnostic')
      : 'Next Open Goal';
    navSection += `
      <button type="button" class="popover-item" data-code-ctx-op="next-issue">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-open-goal"></use></svg>
          <span class="popover-item-label">${issueLabel}</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.altKey}↓</span>
      </button>
    `;
  }
  if (navSection) {
    sections.push(navSection);
  }

  // Section 2: IDE Editing & Prover Verification (omitted in static read-only viewer)
  if (!isReadOnly) {
    let editSection = '';
    if (!hasSelection) {
      editSection += `
        <button type="button" class="popover-item" data-code-ctx-op="complete">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-wand"></use></svg>
            <span class="popover-item-label">Code Completion</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">Ctrl+Space</span>
        </button>
      `;
    }
    editSection += `
      <button type="button" class="popover-item" data-code-ctx-op="toggle-comment" ${!src.length ? 'disabled' : ''}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-code"></use></svg>
          <span class="popover-item-label">Toggle Comment</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.mod}/</span>
      </button>
    `;
    if (issues.total > 0) {
      const issueLabel = issues.errorCount > 0
        ? (issues.holeCount > 0 ? 'Next Diagnostic / Goal' : 'Next Diagnostic')
        : 'Next Open Goal';
      editSection += `
        <button type="button" class="popover-item" data-code-ctx-op="next-issue">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-open-goal"></use></svg>
            <span class="popover-item-label">${issueLabel}</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.altKey}↓</span>
        </button>
      `;
    }
    editSection += `
      <button type="button" class="popover-item${stale && canExec ? ' is-recommended' : ''}" data-code-ctx-op="elaborate" ${canExec ? '' : 'disabled'}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-play"></use></svg>
          <span class="popover-item-label">${stale ? 'Elaborate Changes' : 'Elaborate'}</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.elaborate}</span>
      </button>
    `;
    sections.push(editSection);
  }

  // Section 3: Lightweight Proof Assistance on Elaborated Sequents / Open Goals
  const canExtractHere = Boolean(!isReadOnly && !stale && canMut && seqNode?.canEdit && !seqNode?.hasError);
  const canNoteHere = Boolean(!isReadOnly && !stale && canExec && seqNode?.id);
  if (canExtractHere || canNoteHere) {
    let proofSection = '';
    if (canExtractHere) {
      proofSection += `
        <button type="button" class="popover-item" data-code-ctx-op="extract-lemma" data-node-id="${escapeHTML(seqNode.id)}">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-extract"></use></svg>
            <span class="popover-item-label">Extract as Standalone Theorem…</span>
          </span>
        </button>
      `;
    }
    if (canNoteHere) {
      proofSection += `
        <button type="button" class="popover-item" data-code-ctx-op="add-note" data-node-id="${escapeHTML(seqNode.id)}">
          <span class="popover-item-main">
            <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-note"></use></svg>
            <span class="popover-item-label">Add Note</span>
          </span>
          <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.shiftPrefix}N</span>
        </button>
      `;
    }
    sections.push(proofSection);
  }

  // Section 4: Clipboard
  let clipSection = '';
  if (!isReadOnly) {
    clipSection += `
      <button type="button" class="popover-item" data-code-ctx-op="cut" ${!hasSelection ? 'disabled' : ''}>
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-cut"></use></svg>
          <span class="popover-item-label">Cut</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.mod}X</span>
      </button>
    `;
  }
  clipSection += `
    <button type="button" class="popover-item" data-code-ctx-op="copy" ${hasSelection ? '' : 'disabled'}>
      <span class="popover-item-main">
        <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-copy"></use></svg>
        <span class="popover-item-label">Copy</span>
      </span>
      <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.mod}C</span>
    </button>
  `;
  if (!isReadOnly) {
    clipSection += `
      <button type="button" class="popover-item" data-code-ctx-op="paste">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-paste"></use></svg>
          <span class="popover-item-label">Paste</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.mod}V</span>
      </button>
    `;
  } else if (src.length > 0 && !(selStart === 0 && selEnd === src.length)) {
    clipSection += `
      <button type="button" class="popover-item" data-code-ctx-op="select-all">
        <span class="popover-item-main">
          <svg class="ui-icon popover-item-icon" width="13" height="13" aria-hidden="true"><use href="#ico-file"></use></svg>
          <span class="popover-item-label">Select All</span>
        </span>
        <span class="popover-item-code" aria-hidden="true">${SHORTCUTS.mod}A</span>
      </button>
    `;
  }
  sections.push(clipSection);

  const listHtml = sections.filter(Boolean).join('<hr class="popover-sep" aria-hidden="true">');

  const html = `
    ${headHtml}
    <div focusgroup="menu nomemory" class="popover-menu-list" aria-label="Source actions">${listHtml}</div>
  `;

  presentPopoverMenuAt(codeContextMenu, codeMenuCursorAnchor, '--code-menu-cursor-anchor', html, clientX, clientY, {
    focusFirst: fromKeyboard,
    menuLabel: 'Source actions',
    fallbackHeight: 310,
  });
}

function presentContextMenuAt(
  html,
  clientX,
  clientY,
  { focusFirst = false, menuLabel = 'Proof actions' } = {},
) {
  hidePopoverSafe(codeContextMenu);
  presentPopoverMenuAt(nodeContextMenu, menuCursorAnchor, '--menu-cursor-anchor', html, clientX, clientY, {
    focusFirst,
    menuLabel,
    fallbackHeight: 260,
  });
}

function presentPopoverMenuAt(
  menuEl,
  anchorEl,
  anchorCssName,
  html,
  clientX,
  clientY,
  { focusFirst = false, menuLabel = 'Actions', fallbackHeight = 260 } = {},
) {
  if (!menuEl || !anchorEl) return;
  menuEl.setAttribute('aria-label', menuLabel);
  menuEl.innerHTML = html;

  const group = menuEl.querySelector('.popover-menu-list');
  if (group && !('focusGroup' in HTMLElement.prototype)) {
    group.setAttribute('role', 'menu');
    group.querySelectorAll('button:not([role])').forEach((item) => {
      item.setAttribute('role', 'menuitem');
    });
  }

  showAnchoredPopoverAtPoint(menuEl, anchorEl, anchorCssName, {
    x: clientX,
    y: clientY,
    blockSize: 1,
    gap: 0,
    fallbackWidth: 256,
    fallbackHeight,
    reopenIfOpen: true,
  });

  if (focusFirst) {
    const firstItem = menuEl.querySelector('.popover-menu-list button:not(:disabled)');
    firstItem?.focus({ preventScroll: true });
  }
}

function getOpenContextMenu() {
  if (isPopoverElementOpen(codeContextMenu)) return codeContextMenu;
  if (isPopoverElementOpen(nodeContextMenu)) return nodeContextMenu;
  return null;
}

function isContextMenuOpen() {
  return Boolean(getOpenContextMenu());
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
  const activePath = ws.current.activePath || state.forest?.filename || 'ExportedProof.lean';
  const layout = normalizeLayout(state.layout, state.orientation);
  const baseName = activePath.split('/').pop() || 'ExportedProof.lean';
  const data = ws.session.canExecute
    ? await api.exportFile({
        filename: activePath,
        source: leanEditor.value,
        mode: state.exportMode,
        layout,
      })
    : {
        filename: baseName,
        sidecarName: sidecarPathForSource(baseName),
        leanContent: leanEditor.value,
        sidecarJson: JSON.stringify(layout, null, 2),
      };

  const scopeFileLabel = document.getElementById('scope-file-label');
  const previewLeanLabel = document.getElementById('preview-lean-label');
  const previewSidecarLabel = document.getElementById('preview-sidecar-label');
  const btnDownloadSidecar = document.getElementById('btn-download-sidecar');
  const btnPrimaryLabel = document.getElementById('btn-download-primary-label');
  const btnCopySpan = document.querySelector('#btn-copy-lean > span');
  const prof = resolveLanguageProfile({ filename: activePath });
  const ext = prof.extensions?.[0] || '.lean';

  const exportDialogDesc = document.getElementById('export-dialog-desc');
  const modeSidecarLabel = document.getElementById('mode-sidecar-label');
  const modeEmbeddedLabel = document.getElementById('mode-embedded-label');
  const embedTag = (ext === '.v' || ext === '.thy') ? '(* @proof-forest *)' : '/-! @proof-forest -/';

  if (exportDialogDesc) {
    exportDialogDesc.innerHTML = `Download the entire multi-file workspace directory as a <code>.zip</code> archive or export the active <code>${escapeHTML(ext)}</code> file with full whiteboard layout preservation.`;
  }
  if (modeSidecarLabel) {
    modeSidecarLabel.innerHTML = `Pure <code>${escapeHTML(ext)}</code> + Sidecar <code>.proof-forest.json</code>`;
  }
  if (modeEmbeddedLabel) {
    modeEmbeddedLabel.innerHTML = `Embedded <code>${escapeHTML(embedTag)}</code>`;
  }
  if (scopeFileLabel) {
    scopeFileLabel.innerHTML = `Current File (<code>${escapeHTML(data.filename)}</code>)`;
  }
  if (previewLeanLabel) {
    previewLeanLabel.textContent = `${activePath} (${prof.displayName})`;
  }
  if (btnCopySpan) {
    btnCopySpan.textContent = `Copy ${ext}`;
  }
  exportLeanCode.textContent = data.leanContent || '';

  if (state.exportScope === 'workspace') {
    const rootSlug = ws.current.id || 'workspace';
    const manifestLines = [];
    for (const f of ws.fileList) {
      manifestLines.push(`${rootSlug}/${f.path}`);
      const fLayout = f.path === activePath ? layout : f.layout;
      if (state.exportMode === 'sidecar' && hasMeaningfulLayout(fLayout)) {
        manifestLines.push(`${rootSlug}/${sidecarPathForSource(f.path)}`);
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

let lastRenderSig = '';
let lastZoomText = '';

function computeRenderSignature() {
  const c = state.camera;
  const u = state.ui;
  const wire = u.activeConnectDrag;
  const wireKey = wire ? `${wire.x1},${wire.y1},${wire.x2},${wire.y2},${wire.hasTarget}` : '';
  const nWire = u.activeNoteAnchorDrag;
  const nWireKey = nWire ? `${nWire.noteId},${nWire.x1},${nWire.y1},${nWire.x2},${nWire.y2},${nWire.hasTarget}` : '';
  const mq = u.activeMarquee;
  const mqKey = mq ? `${mq.minX.toFixed(1)},${mq.minY.toFixed(1)},${mq.maxX.toFixed(1)},${mq.maxY.toFixed(1)}` : '';
  const passiveDragCount = u.passiveMoveTreeIds ? u.passiveMoveTreeIds.size : 0;
  const hasScene = state.scene ? 1 : 0;
  const usesTiledMip = Boolean(
    state.scene &&
      c.zoom >= PURE_VECTOR_LOD_MAX_Z &&
      state.scene.visibleNodes.length > DIRECT_VECTOR_NODE_CAP,
  );
  const zoomFlag = usesTiledMip && u.zoomInteracting ? 1 : 0;
  return `${hasScene}|${sceneEpoch}|${noteSpringEpoch}|${boardSelectionEpoch}|${renderer.resizeEpoch}|${c.x.toFixed(3)}|${c.y.toFixed(3)}|${c.zoom.toFixed(4)}|${zoomFlag}|${u.theme}|${u.fontScalePct}|${u.compactGamma}|${u.showLinks}|${u.minimapOpen}|${u.selectedNodeId}|${u.hoveredNodeId}|${u.hoveredBarNodeId}|${u.hoveredStubTargetId}|${u.hoveredCapPortTreeId}|${u.connectTargetNodeId}|${wireKey}|${nWireKey}|${mqKey}|${passiveDragCount}|${u.passiveMoveBranchId}|${u.hoveredNoteId}|${u.focusedNoteId}|${u.hoveredNoteAnchorNodeId}|${u.hoveredSymbol}|${u.activeSourceLine}`;
}

function renderSceneNow(now = performance.now(), precomputedSig = '') {
  const rebuilt = flushPendingSceneRebuild();
  if (!precomputedSig || rebuilt) {
    state.ui.zoomInteracting = computeIsZoomInteracting(now);
  }
  const t0 = performance.now();
  renderer.render(state.scene, state.camera, state.ui);
  const elapsed = performance.now() - t0;
  lastRenderSig = !rebuilt && precomputedSig ? precomputedSig : computeRenderSignature();
  const zoomText = `${Math.round(state.camera.zoom * 100)}%`;
  if (zoomText !== lastZoomText) {
    lastZoomText = zoomText;
    statZoom.textContent = zoomText;
  }
  return elapsed;
}

function startRenderLoop() {
  let lastHudStamp = performance.now();
  let lastRenderTimestamp = 0;
  let lastTickStamp = 0;
  let wasActivePrevTick = false;
  let smoothedRenderMs = 0;
  const recentFrameDts = [];

  function flushPerfHud(now) {
    if (!perfDetails?.open) return;
    const isStreaming = (now - lastRenderTimestamp <= 240) && recentFrameDts.length >= 2;
    if (isStreaming) {
      let sumDt = 0;
      for (let i = 0; i < recentFrameDts.length; i++) sumDt += recentFrameDts[i];
      const avgDt = sumDt / recentFrameDts.length;
      const fps = clamp(Math.round(1000 / avgDt), 1, 120);
      statFps.textContent = String(fps);
      statFps.classList.add('accent-mint');
      statFps.classList.remove('is-idle');
      if (statFrameP95) {
        const sortedDts = recentFrameDts.slice().sort((a, b) => a - b);
        const p95Idx = Math.min(sortedDts.length - 1, Math.floor(sortedDts.length * 0.95));
        statFrameP95.textContent = `${sortedDts[p95Idx].toFixed(1)} ms`;
        statFrameP95.classList.remove('is-idle');
      }
    } else if (now - lastRenderTimestamp > 240) {
      statFps.textContent = 'IDLE';
      statFps.classList.remove('accent-mint');
      statFps.classList.add('is-idle');
      if (statFrameP95) {
        statFrameP95.textContent = 'IDLE';
        statFrameP95.classList.add('is-idle');
      }
    }
    if (statRenderMs) {
      statRenderMs.textContent = `${smoothedRenderMs.toFixed(2)} ms`;
    }
    if (statLayoutMs) {
      statLayoutMs.textContent = lastLayoutMs > 0 ? `${lastLayoutMs.toFixed(2)} ms` : '0.00 ms';
    }
    statCulled.textContent = `${renderer.stats.culledVisible} / ${renderer.stats.mountedDom}`;
    statLod.textContent = renderer.stats.lodTier;
  }

  perfDetails?.addEventListener('toggle', () => {
    if (perfDetails.open) flushPerfHud(performance.now());
  });

  function tick(now) {
    const rawTickDt = lastTickStamp > 0 ? (now - lastTickStamp) : 0;
    const dtSec = rawTickDt > 0 ? clamp(rawTickDt * 0.001, 0.0005, 0.034) : 1 / 60;
    lastTickStamp = now;

    // Record true VSync presentation duration of the immediately preceding rendered frame
    // (excludes idle frames between discrete wheel/trackpad events while capturing any real VSync miss)
    if (wasActivePrevTick && rawTickDt > 2 && rawTickDt <= 250) {
      recentFrameDts.push(rawTickDt);
      if (recentFrameDts.length > 24) recentFrameDts.shift();
    }

    flushPendingSceneRebuild();

    if (state.camera.animating) {
      if (state.reducedMotion) {
        state.camera.x = state.camera.targetX;
        state.camera.y = state.camera.targetY;
        state.camera.zoom = state.camera.targetZoom;
        state.camera.animating = false;
      } else {
        stepCameraFlight(state.camera, dtSec);
      }
    } else if (state.camera.wheelZoom.active) {
      if (state.reducedMotion) {
        snapWheelZoomToTarget(state.camera, renderer.width, renderer.height);
      } else {
        stepCursorPinnedWheelZoom(state.camera, state.camera.wheelZoom, renderer.width, renderer.height, dtSec);
      }
    } else if (state.camera.panSmooth.active) {
      if (state.reducedMotion) {
        state.camera.x = state.camera.panSmooth.targetX;
        state.camera.y = state.camera.panSmooth.targetY;
        state.camera.panSmooth.active = false;
      } else {
        stepExponentialPan(state.camera, state.camera.panSmooth, dtSec);
      }
    }

    if (state.ui.noteSprings.size > 0) {
      if (state.reducedMotion || !state.scene?.notesById) {
        clearNoteSprings();
      } else if (stepNoteSpringsMap(state.ui.noteSprings, state.scene.notesById, dtSec, isActiveDragTargetNote)) {
        noteSpringEpoch++;
      }
    }

    state.ui.zoomInteracting = computeIsZoomInteracting(now);

    // Demand-driven rendering: skip full 6-megapixel Canvas + DOM reconciliation when stationary
    // so UI overlays (context menus, dialogs, inspector) run with zero main-thread/GPU contention!
    const nextSig = computeRenderSignature();
    if (renderer.hasPendingMipUpgrade || nextSig !== lastRenderSig) {
      if (now - lastRenderTimestamp > 320) {
        recentFrameDts.length = 0;
      }
      const elapsed = renderSceneNow(now, nextSig);
      smoothedRenderMs = smoothedRenderMs === 0 ? elapsed : (smoothedRenderMs * 0.7 + elapsed * 0.3);
      lastRenderTimestamp = now;
      wasActivePrevTick = true;
    } else {
      wasActivePrevTick = false;
    }

    if (perfDetails?.open && now - lastHudStamp >= 180) {
      flushPerfHud(now);
      lastHudStamp = now;
    }

    requestAnimationFrame(tick);
  }

  requestAnimationFrame(tick);
}

init();
