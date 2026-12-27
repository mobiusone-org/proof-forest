// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Kernel-Agnostic SourceStudio Controller
// Provides zero-dependency syntax highlighting (CSS Custom Highlight API with DOM fallback),
// focused theorem range brackets & background spotlight, inline diagnostic squiggles,
// theorem outline & open-goal/issue navigation, local `import` jump, and math `\` input.

import {
  resolveLanguageProfile,
  toggleSourceComments,
  expandSelectionToLines,
  matchesTheoremName,
  shortIdentName,
  LEAN4_ABBREVIATIONS,
  MATH_ABBREV_TOKEN_RE,
} from './languages/index.js';
import {
  WorkspaceSymbolIndex,
  buildLineStartOffsets,
  offsetToLine,
  scanProofDeclarations,
  computeCompletions,
  planSymbolRename,
  validateRenameTarget,
  buildRenameEdits,
  collectCaretOccurrences,
  collectOutlineItems,
  computeSmartBracketEdit,
  computeSmartBackspaceEdit,
  computeSmartEnterEdit,
  findMatchingBracketOffsets,
  resolveHoverAtOffset,
  resolveWorkspaceDefinition,
} from './ide.js';
import { clamp } from './math.js';
import { CodeMinimap } from './code-minimap.js';

const SYNTAX_KINDS = [
  'comment',
  'string',
  'attribute',
  'keyword',
  'decl-name',
  'tactic',
  'hole',
  'type',
  'operator',
  'number',
];

const HIGHLIGHT_NAMES = [
  ...SYNTAX_KINDS.map((k) => `pf-syn-${k}`),
  'pf-syn-import-link',
  'pf-syn-occurrence',
  'pf-syn-rename-target',
  'pf-syn-search-match',
  'pf-syn-search-current',
  'pf-syn-bracket-match',
  'pf-diag-warning',
  'pf-diag-error',
];

const SUPPORTS_CUSTOM_HIGHLIGHTS =
  typeof CSS !== 'undefined' &&
  Boolean(CSS.highlights) &&
  typeof Highlight === 'function';

const VIRTUAL_OVERSCAN_LINES = 32;
const VIRTUAL_MARGIN_LINES = 10;
const DEFAULT_EDITOR_PAD_BLOCK = 12;
const DEFAULT_EDITOR_PAD_LEFT = 3;

function lowerBoundTokenEnd(tokens, targetOffset) {
  let lo = 0;
  let hi = tokens.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (tokens[mid].end <= targetOffset) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}

function lineColToOffset(lineStarts, textLen, line1, col1) {
  const lineIdx = clamp((line1 || 1) - 1, 0, lineStarts.length - 1);
  const lineStart = lineStarts[lineIdx];
  const lineEnd = lineIdx + 1 < lineStarts.length ? lineStarts[lineIdx + 1] - 1 : textLen;
  const colOffset = Math.max(0, (col1 || 1) - 1);
  return Math.min(lineEnd, lineStart + colOffset);
}

function offsetToLineCol(lineStarts, offset) {
  const line = offsetToLine(lineStarts, offset);
  const lineIdx = Math.max(0, line - 1);
  return {
    line,
    column: offset - lineStarts[lineIdx] + 1,
  };
}

export function isPopoverElementOpen(popEl) {
  if (!popEl) return false;
  try {
    if (popEl.matches(':popover-open')) return true;
  } catch {}
  return popEl.classList.contains('is-manual-open');
}

export function hidePopoverElement(popEl) {
  if (!popEl) return;
  popEl.classList.remove('is-manual-open');
  if (typeof popEl.hidePopover === 'function') {
    try { popEl.hidePopover(); } catch {}
  }
}

export function positionDropdownPopoverFallback(
  triggerEl,
  popEl,
  { align = 'start', placement = 'below', gap = 6, fallbackWidth = 240 } = {},
) {
  if (!triggerEl || !popEl || typeof window === 'undefined') return;
  const supportsAnchor =
    typeof CSS !== 'undefined' &&
    CSS.supports?.(placement === 'above' ? 'position-area: block-start center' : 'position-area: block-end') &&
    !popEl.classList.contains('is-manual-open');
  if (supportsAnchor) return;

  const btnRect = triggerEl.getBoundingClientRect();
  const popRect = popEl.getBoundingClientRect();
  const popW = popRect.width || fallbackWidth;
  let desiredLeft = btnRect.left;
  if (align === 'center') {
    desiredLeft = btnRect.left + btnRect.width * 0.5 - popW * 0.5;
  } else if (align === 'end') {
    desiredLeft = btnRect.right - popW;
  }
  const left = clamp(Math.round(desiredLeft), 12, Math.max(12, window.innerWidth - popW - 12));

  if (placement === 'above') {
    const bottom = Math.max(12, Math.round(window.innerHeight - btnRect.top + gap));
    popEl.style.inset = `auto auto ${bottom}px ${left}px`;
  } else {
    const popH = popRect.height || 220;
    const belowTop = Math.round(btnRect.bottom + gap);
    const top = belowTop + popH + 12 > window.innerHeight
      ? Math.max(12, Math.round(btnRect.top - popH - gap))
      : belowTop;
    popEl.style.inset = `${top}px auto auto ${left}px`;
  }
  popEl.style.translate = '0 0';
}

export function showAnchoredPopoverAtPoint(
  popEl,
  anchorEl,
  anchorCssName,
  {
    x,
    y,
    blockSize = 1,
    gap = 4,
    fallbackWidth = 260,
    fallbackHeight = 200,
    reopenIfOpen = false,
  } = {},
) {
  if (!popEl || !anchorEl) return;
  anchorEl.style.left = `${x}px`;
  anchorEl.style.top = `${y}px`;
  if (blockSize > 0) {
    anchorEl.style.blockSize = `${Math.round(blockSize)}px`;
  }

  const supportsAnchorArea = typeof CSS !== 'undefined' && CSS.supports?.('position-area: block-end');
  if (
    supportsAnchorArea &&
    (typeof ToggleEvent === 'undefined' || !('source' in ToggleEvent.prototype))
  ) {
    anchorEl.style.anchorName = anchorCssName;
    popEl.style.positionAnchor = anchorCssName;
  }

  if (reopenIfOpen || !isPopoverElementOpen(popEl)) {
    if (typeof popEl.showPopover === 'function') {
      if (reopenIfOpen) {
        try { popEl.hidePopover(); } catch {}
      }
      try {
        popEl.showPopover({ source: anchorEl });
      } catch {
        popEl.showPopover();
      }
    } else {
      popEl.classList.add('is-manual-open');
    }
  }

  if ((!supportsAnchorArea || popEl.classList.contains('is-manual-open')) && typeof window !== 'undefined') {
    const r = popEl.getBoundingClientRect();
    const w = r.width || fallbackWidth;
    const h = r.height || fallbackHeight;
    const left = x + w + 12 > window.innerWidth
      ? Math.max(12, blockSize <= 2 ? x - w : window.innerWidth - w - 12)
      : x;
    const belowY = y + (blockSize > 2 ? blockSize + gap : 0);
    const top = belowY + h + 12 > window.innerHeight
      ? Math.max(12, y - h - (blockSize > 2 ? gap : 0))
      : belowY;
    popEl.style.left = `${Math.round(left)}px`;
    popEl.style.top = `${Math.round(top)}px`;
  }
}

/**
 * Replaces `[replaceStart, replaceEnd]` inside an `<input>` or `<textarea>` while preserving
 * the browser's native Undo/Redo stack (`Cmd/Ctrl + Z`), falling back cleanly to `setRangeText`.
 */
function replaceControlRangeUndoable(
  inputEl,
  replaceStart,
  replaceEnd,
  insertText,
  finalSelStart = replaceStart + insertText.length,
  finalSelEnd = finalSelStart,
) {
  if (!inputEl || inputEl.readOnly || inputEl.disabled) return;
  const beforeVal = inputEl.value;
  const prevScrollTop = inputEl.scrollTop;
  const prevScrollLeft = inputEl.scrollLeft;

  if (typeof document !== 'undefined' && document.activeElement !== inputEl) {
    inputEl.focus({ preventScroll: true });
  }
  inputEl.setSelectionRange(replaceStart, replaceEnd);

  let appliedViaExecCommand = false;
  if (typeof document !== 'undefined' && typeof document.execCommand === 'function') {
    try {
      const expectedVal = beforeVal.slice(0, replaceStart) + insertText + beforeVal.slice(replaceEnd);
      if (document.execCommand('insertText', false, insertText) && inputEl.value === expectedVal) {
        appliedViaExecCommand = true;
      }
    } catch {
      appliedViaExecCommand = false;
    }
  }

  if (!appliedViaExecCommand) {
    if (inputEl.value !== beforeVal) inputEl.value = beforeVal;
    inputEl.setRangeText(insertText, replaceStart, replaceEnd, 'end');
    inputEl.setSelectionRange(finalSelStart, finalSelEnd);
    inputEl.scrollTop = prevScrollTop;
    inputEl.scrollLeft = prevScrollLeft;
    inputEl.dispatchEvent(new Event('input', { bubbles: true }));
    return;
  }

  inputEl.setSelectionRange(finalSelStart, finalSelEnd);
  inputEl.scrollTop = prevScrollTop;
  inputEl.scrollLeft = prevScrollLeft;
}

const lastCompositionEndByTarget = new WeakMap();
let globalImeTrackerInstalled = false;

function detectApplePlatform(nav = globalThis.navigator) {
  const platform = nav?.userAgentData?.platform || nav?.platform || nav?.userAgent || '';
  return /Mac|iPhone|iPad|iPod/i.test(platform);
}

export function formatPlatformShortcuts(isApple = detectApplePlatform()) {
  const mod = isApple ? '⌘' : 'Ctrl+';
  return {
    isApple,
    mod,
    modKey: isApple ? '⌘' : 'Ctrl',
    modShift: isApple ? '⌘⇧' : 'Ctrl+Shift+',
    altKey: isApple ? '⌥' : 'Alt',
    shiftPrefix: isApple ? '⇧' : 'Shift+',
    elaborate: `${mod}↵`,
  };
}

function recordCompositionEnd(target, timeStamp) {
  if (target && typeof target === 'object' && typeof timeStamp === 'number') {
    lastCompositionEndByTarget.set(target, timeStamp);
  }
}

/**
 * Installs a single document-wide capture listener for `compositionend` and blocks
 * Safari's post-composition confirming `Enter` (WebKit bug 165004) from implicitly submitting `<input>` forms.
 */
export function installGlobalImeTracker(doc = globalThis.document) {
  if (globalImeTrackerInstalled || !doc?.addEventListener) return;
  globalImeTrackerInstalled = true;
  doc.addEventListener('compositionend', (e) => {
    recordCompositionEnd(e.target, e.timeStamp);
  }, true);
  doc.addEventListener('keydown', (e) => {
    if (e.key === 'Enter' && !e.isComposing && isImeComposingEvent(e) && e.target?.tagName === 'INPUT') {
      e.preventDefault();
    }
  }, true);
}

/**
 * Cross-browser IME composition guard covering active composition, `keyCode === 229`,
 * and Safari's out-of-order `compositionend` -> `keydown` 50ms timestamp window.
 */
export function isImeComposingEvent(e) {
  if (!e) return false;
  if (e.isComposing || e.keyCode === 229) return true;
  const target = e.target;
  if (target && typeof target === 'object' && typeof e.timeStamp === 'number') {
    const lastEnd = lastCompositionEndByTarget.get(target);
    if (lastEnd !== undefined && Math.abs(e.timeStamp - lastEnd) < 50) {
      return true;
    }
  }
  return false;
}

/**
 * Detects unmodified regional currency-sign substitutions for ASCII `\` (0x5C):
 * - Japanese JIS `¥` (U+00A5)
 * - Korean KS `₩` (U+20A9)
 * Preserves IME composition (`ー` / `￥`), `Cmd/Ctrl` shortcuts, and intentional `Option + ¥`.
 */
function isRegionalBackslashKeyEvent(e) {
  if (!e || isImeComposingEvent(e)) return false;
  if (e.metaKey || e.ctrlKey || e.altKey) return false;
  return e.key === '\u00a5' || e.key === '\u20a9';
}

function isSinglePrintableAscii(key) {
  return typeof key === 'string' && key.length === 1 && /^[\x20-\x7e]$/.test(key);
}

function isCommentToggleShortcut(e) {
  if (!e || isImeComposingEvent(e)) return false;
  if (!(e.metaKey || e.ctrlKey) || e.altKey) return false;
  if (e.key === '/') return true;
  if (isSinglePrintableAscii(e.key)) return false;
  return !e.shiftKey && e.code === 'Slash';
}

export function isModBackslashShortcut(e) {
  if (!e || isImeComposingEvent(e)) return false;
  if (!(e.metaKey || e.ctrlKey) || e.altKey) return false;
  if (
    e.key === '\\' ||
    e.key === '|' ||
    e.key === '\u00a5' ||
    e.key === '\u20a9' ||
    e.key === '\uffe5' ||
    e.key === '\uff3c' ||
    e.key === '\uff5c'
  ) {
    return true;
  }
  // Never let physical `e.code` (e.g. JIS `]`/`}` on `Backslash`, UK `#`, French `*`) override a distinct ASCII key
  if (isSinglePrintableAscii(e.key)) return false;
  return (
    e.code === 'Backslash' ||
    e.code === 'IntlYen' ||
    (!e.shiftKey && e.code === 'IntlRo')
  );
}

export function resolveModLetterKey(e) {
  if (!e || isImeComposingEvent(e)) return '';
  if (isSinglePrintableAscii(e.key)) {
    return /^[A-Za-z]$/.test(e.key) ? e.key.toLowerCase() : '';
  }
  if (typeof e.code === 'string' && /^Key[A-Z]$/.test(e.code)) {
    return e.code.slice(3).toLowerCase();
  }
  return '';
}

/**
 * Resolves single-key whiteboard shortcuts (`\`, `|`, `?`, `f`, `v`, `h`, `e`, `b`, `t`, `n`).
 * Honors printable ASCII `e.key` first (preserving JIS `]`/`}`, Dvorak, Colemak, AZERTY, QWERTZ) and
 * falls back to physical `e.code` (`IntlYen`, `IntlRo`, `KeyF`, etc.) when non-Latin IME mode is active.
 */
export function resolveBoardShortcutKey(e) {
  if (!e || isImeComposingEvent(e)) return '';
  if (e.metaKey || e.ctrlKey || e.altKey) return '';

  if (e.key === '?' || e.key === '\uff1f') return '?';
  if (e.key === '|' || e.key === '\uff5c') return '|';
  if (
    !e.shiftKey &&
    (
      e.key === '\\' ||
      e.key === '\u00a5' ||
      e.key === '\u20a9' ||
      e.key === '\uffe5' ||
      e.key === '\uff3c'
    )
  ) {
    return '\\';
  }

  if (isSinglePrintableAscii(e.key)) {
    return e.key.toLowerCase();
  }

  if (e.shiftKey && e.code === 'Slash') return '?';
  if (e.shiftKey && (e.code === 'Backslash' || e.code === 'IntlYen')) return '|';
  if (!e.shiftKey && (e.code === 'Backslash' || e.code === 'IntlYen' || e.code === 'IntlRo')) return '\\';
  if (typeof e.code === 'string' && /^Key[A-Z]$/.test(e.code)) {
    return e.code.slice(3).toLowerCase();
  }
  return '';
}

/**
 * Attaches regional `¥`/`₩` -> `\` normalization and backslash math symbol expansion
 * (e.g. `\to` + Space/Tab -> `→`) to an `<input>`/`<textarea>` or a delegated container (`inputSelector`).
 */
export function attachMathAbbreviationInput(rootEl, {
  inputSelector = null,
  getProfile = null,
  fallbackAbbreviations = LEAN4_ABBREVIATIONS,
  hintEl = null,
} = {}) {
  if (!rootEl) return;

  let lastKeyHadAltOrMod = false;

  const resolveInput = (e) => {
    const el = inputSelector ? (e?.target?.closest?.(inputSelector) || null) : rootEl;
    if (!el || el.readOnly || el.disabled) return null;
    return el;
  };

  const activeAbbrevs = () => {
    const prof = getProfile ? getProfile() : null;
    if (prof) {
      return prof.enableAbbreviations ? prof.abbreviations : null;
    }
    return fallbackAbbreviations;
  };

  const findSlashTokenBeforeCaret = (inputEl) => {
    if (!inputEl) return null;
    const abbrevs = activeAbbrevs();
    if (!abbrevs) return null;
    if (inputEl.selectionStart !== inputEl.selectionEnd) return null;
    const caret = inputEl.selectionStart ?? 0;
    const before = inputEl.value.slice(Math.max(0, caret - 18), caret);
    const m = MATH_ABBREV_TOKEN_RE.exec(before);
    if (!m) return null;
    const key = m[1];
    const exact = abbrevs[key] || null;
    let preview = exact;
    let previewKey = key;
    if (!preview) {
      for (const cand of Object.keys(abbrevs)) {
        if (cand.startsWith(key)) {
          preview = abbrevs[cand];
          previewKey = cand;
          break;
        }
      }
    }
    if (!exact && !preview) return null;
    return {
      slashStart: caret - m[0].length,
      caret,
      key,
      exact,
      preview,
      previewKey,
    };
  };

  const updateHint = (inputEl) => {
    if (!hintEl) return;
    const tok = findSlashTokenBeforeCaret(inputEl);
    if (!tok) {
      hintEl.hidden = true;
      return;
    }
    hintEl.textContent = tok.exact
      ? `\\${tok.key} → ${tok.exact}  (Space / Tab)`
      : `\\${tok.previewKey} → ${tok.preview}`;
    hintEl.hidden = false;
  };

  rootEl.addEventListener('keydown', (e) => {
    const inputEl = resolveInput(e);
    if (!inputEl) return;
    lastKeyHadAltOrMod = Boolean(e.altKey || e.metaKey || e.ctrlKey);
    if (isImeComposingEvent(e)) return;

    if (isRegionalBackslashKeyEvent(e)) {
      e.preventDefault();
      replaceControlRangeUndoable(
        inputEl,
        inputEl.selectionStart ?? 0,
        inputEl.selectionEnd ?? 0,
        '\\',
      );
      updateHint(inputEl);
      return;
    }

    if (e.key === 'Escape' && hintEl && !hintEl.hidden) {
      hintEl.hidden = true;
      return;
    }
    if (e.key === ' ' || e.key === 'Tab' || e.key === 'Enter') {
      const tok = findSlashTokenBeforeCaret(inputEl);
      if (tok?.exact) {
        e.preventDefault();
        if (hintEl) hintEl.hidden = true;
        replaceControlRangeUndoable(inputEl, tok.slashStart, tok.caret, tok.exact);
      }
    }
  });

  rootEl.addEventListener('beforeinput', (e) => {
    const inputEl = resolveInput(e);
    if (!inputEl) return;
    if (
      !e.isComposing &&
      e.inputType === 'insertText' &&
      (e.data === '\u00a5' || e.data === '\u20a9') &&
      !lastKeyHadAltOrMod
    ) {
      e.preventDefault();
      replaceControlRangeUndoable(
        inputEl,
        inputEl.selectionStart ?? 0,
        inputEl.selectionEnd ?? 0,
        '\\',
      );
      updateHint(inputEl);
    }
  });

  rootEl.addEventListener('input', (e) => {
    const inputEl = resolveInput(e);
    if (!inputEl || e.isComposing) return;
    updateHint(inputEl);
  });

  rootEl.addEventListener('keyup', () => {
    lastKeyHadAltOrMod = false;
  });

  rootEl.addEventListener('blur', () => {
    lastKeyHadAltOrMod = false;
    if (hintEl) hintEl.hidden = true;
  }, Boolean(inputSelector));

  rootEl.addEventListener('click', (e) => {
    const inputEl = resolveInput(e);
    if (inputEl) updateHint(inputEl);
  });
}

export class SourceStudio {
  constructor({
    textarea,
    highlightPre,
    bandLayer,
    thmBandEl,
    lineBandEl,
    gutterEl,
    abbrevHintEl,
    outlineBtn,
    outlineDotEl,
    outlineLabelEl,
    outlinePopover,
    outlineListEl,
    nextIssueBtn,
    issueLabelEl,
    caretAnchorEl,
    suggestPopover,
    suggestListEl,
    renamePopover,
    renameFormEl,
    renameBadgeEl,
    renameMetaEl,
    renameInputEl,
    renameSubmitBtn,
    renameCancelBtn,
    renameWsRowEl,
    renameWsCheckEl,
    renameWsLabelEl,
    renameFeedbackEl,
    minimapEl,
    minimapCanvasEl,
    minimapTipEl,
    minimapTipDotEl,
    minimapTipTextEl,
    minimapTipLineEl,
    getWorkspacePathSet,
    getWorkspaceFiles,
    getForest,
    canMutate,
    isSourceVisible,
    onSourceEdited,
    onCursorNavigate,
    onSelectTree,
    onOpenImportPath,
    onJumpTheoremRef,
    onJumpDiagnostic,
    onRenameSymbol,
    onIdeStatus,
    onContextMenu,
    onDismissContextMenu,
  }) {
    this.textarea = textarea;
    this.highlightPre = highlightPre;
    this.bandLayer = bandLayer;
    this.thmBandEl = thmBandEl;
    this.lineBandEl = lineBandEl;
    this.gutterEl = gutterEl;
    this.abbrevHintEl = abbrevHintEl;
    this.outlineBtn = outlineBtn;
    this.outlineDotEl = outlineDotEl;
    this.outlineLabelEl = outlineLabelEl;
    this.outlinePopover = outlinePopover;
    this.outlineListEl = outlineListEl;
    this.outlineFilterInputEl =
      outlinePopover?.querySelector?.('#source-outline-filter') ||
      (typeof document !== 'undefined' ? document.getElementById('source-outline-filter') : null);
    this.hoverPopover =
      typeof document !== 'undefined' ? document.getElementById('editor-hover-popover') : null;
    this.nextIssueBtn = nextIssueBtn;
    this.issueLabelEl = issueLabelEl;
    this.caretAnchorEl = caretAnchorEl;
    this.suggestPopover = suggestPopover;
    this.suggestListEl = suggestListEl;
    this.renamePopover = renamePopover;
    this.renameFormEl = renameFormEl;
    this.renameBadgeEl = renameBadgeEl;
    this.renameMetaEl = renameMetaEl;
    this.renameInputEl = renameInputEl;
    this.renameSubmitBtn = renameSubmitBtn;
    this.renameCancelBtn = renameCancelBtn;
    this.renameWsRowEl = renameWsRowEl;
    this.renameWsCheckEl = renameWsCheckEl;
    this.renameWsLabelEl = renameWsLabelEl;
    this.renameFeedbackEl = renameFeedbackEl;

    this.getWorkspacePathSet = getWorkspacePathSet || (() => new Set());
    this.getWorkspaceFiles = getWorkspaceFiles || (() => null);
    this.getForest = getForest || (() => null);
    this.canMutate = canMutate || (() => true);
    this.isSourceVisible = isSourceVisible || (() => true);
    this.onSourceEdited = onSourceEdited || (() => {});
    this.onCursorNavigate = onCursorNavigate || (() => {});
    this.onSelectTree = onSelectTree || (() => {});
    this.onOpenImportPath = onOpenImportPath || (() => {});
    this.onJumpTheoremRef = onJumpTheoremRef || (() => {});
    this.onJumpDiagnostic = onJumpDiagnostic || (() => {});
    this.onRenameSymbol = onRenameSymbol || (async () => {});
    this.onIdeStatus = onIdeStatus || (() => {});
    this.onContextMenu = onContextMenu || null;
    this.onDismissContextMenu = onDismissContextMenu || (() => {});
    this.onBeforeNavigateJump = null;

    this.symbolIndex = new WorkspaceSymbolIndex();
    this.profile = resolveLanguageProfile({ language: 'lean4', filename: 'Main.lean' });
    this.filename = 'Main.lean';
    this.diagnostics = [];
    this.externalTheorems = [];
    this.spans = [];
    this.resolvedImports = [];
    this.lineStarts = [0];
    this.focusedTreeId = null;
    this.activeSourceLine = 0;

    this._mirrorTextNode = null;
    this._gutterTrack = null;
    this._prevLineCount = 1;
    this._tabMovesFocusOnce = false;
    this._rafSyncPending = false;
    this._layoutRafId = 0;
    this._pendingCaretReason = null;
    this._pointerDownInTextarea = false;
    this._issueCursor = -1;
    this._cachedLineHeight = 0;
    this._cachedPadTop = DEFAULT_EDITOR_PAD_BLOCK;
    this._cachedPadBottom = DEFAULT_EDITOR_PAD_BLOCK;
    this._cachedPadLeft = DEFAULT_EDITOR_PAD_LEFT;
    this._cachedCharWidth = 9.6;
    this._cachedClientH = 240;
    this._cachedScrollH = 240;
    this._hasRenderedSourceOnce = false;

    this._winStartLine = 1;
    this._winEndLine = 1;
    this._winTotalLines = 0;
    this._winStartOffset = 0;
    this._winEndOffset = 0;
    this._cachedDiagRanges = [];
    this._diagRangesDirty = true;

    this._gutterPool = [];
    this._mountedGutterCount = 0;
    this._gutterDiagSev = new Map();
    this._gutterImports = new Map();
    this._gutterSpanByLine = [];
    this._gitDiffMarkers = new Map();
    this._gutterWinStart = 0;

    this._searchRanges = [];
    this._searchActiveIndex = -1;
    this._outlineQuery = '';
    this._outlineSelectedIndex = -1;
    this._outlineItems = [];
    this._cachedOutlineFile = '';
    this._cachedOutlineSrc = null;
    this._cachedOutlineSpans = null;
    this._cachedOutlineAllItems = [];
    this._hoverTimer = 0;
    this._hoverAnchorStart = -1;
    this._hoverAnchorEnd = -1;

    this._suggestState = null;
    this._suggestIndex = 0;
    this._suggestUserNavigated = false;
    this._suppressNextAutoSuggest = false;
    this._activeRenamePlan = null;
    this._renameOriginCaret = 0;
    this._renameSubmitting = false;
    this._lastFallbackOccSig = '';
    this._activeOccKind = 'occurrence';
    this._activeOccLines = [];
    this._lastOccLinesSig = '';
    this._cachedOccSrc = null;
    this._cachedOccFile = '';
    this._cachedOccSelStart = -1;
    this._cachedOccSelEnd = -1;
    this._cachedOccRanges = [];
    this._lastTokenizedSrc = null;
    this._lastTokenizedProfileId = '';
    this._lastTokens = [];
    this._gutterStructureDirty = true;
    this._renderedGutterLineCount = 0;
    this._outlineListDirty = true;
    this._renderedOutlineActiveId = '';
    this._deferredFocusScroll = false;
    this._highlightsNeedRefresh = true;
    this._wasHiddenWhileRendered = false;
    this._bandInstantOnce = true;
    this._scrollAnimRafId = 0;
    this._scrollAnimPos = 0;
    this._scrollAnimTarget = 0;
    this._scrollAnimLastTs = 0;
    this._pendingProgrammaticScroll = false;
    this._lastProgrammaticScrollTop = 0;
    this._lastSyncedScrollLeft = 0;
    this._rightClickState = null;
    this._lastContextMenuTs = 0;
    this._contextMenuScrollTop = 0;
    this._contextMenuScrollLeft = 0;

    this.minimap = minimapCanvasEl
      ? new CodeMinimap({
          containerEl: minimapEl,
          canvasEl: minimapCanvasEl,
          tipEl: minimapTipEl,
          tipDotEl: minimapTipDotEl,
          tipTextEl: minimapTipTextEl,
          tipLineEl: minimapTipLineEl,
          textarea: this.textarea,
          getSourceData: () => {
            const src = this.textarea?.value || '';
            return {
              src,
              lineStarts: this.lineStarts,
              tokens: this._getTokens(src),
              profileId: this.profile.id,
              spans: this.spans,
              diagnostics: this.diagnostics,
              activeSpan: this._getActiveSpan(),
              activeSourceLine: this.activeSourceLine,
              occKind: this._activeOccKind,
              occLines: this._activeOccLines,
            };
          },
          getEditorMetrics: () => {
            if (!this._cachedLineHeight) {
              this._measureMetrics();
            }
            return {
              lineHeight: this._cachedLineHeight || 24,
              padTop: this._cachedPadTop ?? DEFAULT_EDITOR_PAD_BLOCK,
              clientHeight: this._cachedClientH || 240,
              scrollHeight: this._cachedScrollH || 240,
              scrollTop: this.textarea?.scrollTop || 0,
            };
          },
          onRequestScrollTop: (targetTop, { animate = false } = {}) => {
            if (animate) {
              this._animateScrollTopTo(targetTop);
            } else {
              this._cancelScrollAnim();
              this._setScrollTopSync(targetTop);
            }
          },
          onFocusLine: (line1) => {
            const prevTreeId = this.focusedTreeId;
            this.focusLineColumn(line1, 1, { scroll: false, focusTextarea: true });
            this._renderOccurrenceHighlights();
            this.onCursorNavigate({
              line: line1,
              treeId: this.focusedTreeId,
              treeChanged: Boolean(this.focusedTreeId && this.focusedTreeId !== prevTreeId),
              reason: 'click',
              panCanvas: false,
            });
          },
        })
      : null;
    if (this.minimap && typeof document !== 'undefined') {
      this.minimap.theme = document.documentElement?.dataset?.theme === 'light' ? 'light' : 'dark';
    }

    this._initDOM();
    this._bindEvents();
  }

  setTheme(theme) {
    this.minimap?.setTheme(theme);
  }

  setUiScale(uiScale) {
    this.minimap?.setUiScale(uiScale);
  }

  getMinimapRenderedWidth() {
    return this.minimap ? this.minimap.getRenderedWidth() : 0;
  }

  handleViewportResize() {
    if (!this.isSourceVisible()) return;
    const prevClientH = this._cachedClientH;
    const prevScrollH = this._cachedScrollH;
    this._measureMetrics();
    if (this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: false })) {
      this._renderSyntaxAndDiagnostics();
      this._paintGutterWindow();
    }
    this._syncBandsViewport({ instant: true });
    if (this.minimap) {
      const sizeChanged = this.minimap.syncViewportSize();
      if (sizeChanged || this._cachedClientH !== prevClientH || this._cachedScrollH !== prevScrollH) {
        this.minimap.render();
      }
    }
  }

  _initDOM() {
    if (this.gutterEl && typeof document !== 'undefined') {
      this._gutterTrack = document.createElement('div');
      this._gutterTrack.className = 'line-gutter-track';
      this.gutterEl.replaceChildren(this._gutterTrack);
    }

    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre) {
      this.highlightPre.textContent = '';
      this._mirrorTextNode = document.createTextNode('');
      this.highlightPre.appendChild(this._mirrorTextNode);
    }

    attachMathAbbreviationInput(this.textarea, {
      getProfile: () => this.profile,
      hintEl: this.abbrevHintEl,
    });

    if (this.renameInputEl) {
      attachMathAbbreviationInput(this.renameInputEl, {
        getProfile: () => this.profile,
      });
    }
    if (this.outlineFilterInputEl) {
      attachMathAbbreviationInput(this.outlineFilterInputEl, {
        getProfile: () => this.profile,
      });
    }
  }

  _measureMetrics() {
    if (!this.textarea || typeof getComputedStyle !== 'function') {
      return {
        lineHeight: 24,
        padTop: DEFAULT_EDITOR_PAD_BLOCK,
        padLeft: DEFAULT_EDITOR_PAD_LEFT,
        charWidth: 9.6,
      };
    }
    const cs = getComputedStyle(this.textarea);
    const cssLh = parseFloat(cs.lineHeight) || 24;
    const parsedPt = parseFloat(cs.paddingTop);
    const pt = Number.isFinite(parsedPt) ? parsedPt : DEFAULT_EDITOR_PAD_BLOCK;
    const parsedPb = parseFloat(cs.paddingBottom);
    const pb = Number.isFinite(parsedPb) ? parsedPb : pt;
    const parsedPl = parseFloat(cs.paddingLeft);
    const pl = Number.isFinite(parsedPl) ? parsedPl : DEFAULT_EDITOR_PAD_LEFT;
    const fs = parseFloat(cs.fontSize) || 16;
    const totalLines = Math.max(1, this.lineStarts.length);
    const clientH = this.textarea.clientHeight || 240;
    const rawScrollH = this.textarea.scrollHeight || 0;

    // Calibrate true subpixel line stride against native `<textarea>` scrollHeight on multi-line files
    // so fractional font scales (e.g. 90%, 115%) never accumulate vertical drift at line 2,500+
    let lh = cssLh;
    if (totalLines >= 20 && rawScrollH > clientH + 8) {
      const measuredStride = (rawScrollH - pt - pb) / totalLines;
      if (Math.abs(measuredStride - cssLh) < 1.5) {
        lh = measuredStride;
      }
    }

    const estScrollH = Math.round(totalLines * lh + pt + pb);
    const scrollH = Math.max(clientH, rawScrollH || estScrollH);
    this._cachedLineHeight = lh;
    this._cachedPadTop = pt;
    this._cachedPadBottom = pb;
    this._cachedPadLeft = pl;
    this._cachedCharWidth = fs * 0.6;
    this._cachedClientH = clientH;
    this._cachedScrollH = scrollH;
    return { lineHeight: lh, padTop: pt, padLeft: pl, charWidth: this._cachedCharWidth };
  }

  _computeWindowBounds(scrollTop = this.textarea?.scrollTop || 0) {
    const totalLines = Math.max(1, this.lineStarts.length);
    const lh = this._cachedLineHeight || 24;
    const pt = this._cachedPadTop ?? DEFAULT_EDITOR_PAD_BLOCK;
    const viewH = this._cachedClientH || 480;
    const firstVis = clamp(Math.floor(Math.max(0, scrollTop - pt) / lh) + 1, 1, totalLines);
    const visSpan = Math.max(16, Math.ceil(viewH / lh) + 2);
    const lastVis = clamp(firstVis + visSpan, 1, totalLines);
    return {
      totalLines,
      firstVis,
      lastVis,
      winStart: Math.max(1, firstVis - VIRTUAL_OVERSCAN_LINES),
      winEnd: Math.min(totalLines, lastVis + VIRTUAL_OVERSCAN_LINES),
    };
  }

  _ensureVirtualWindow(scrollTop = this.textarea?.scrollTop || 0, { force = false } = {}) {
    const { totalLines, firstVis, lastVis, winStart, winEnd } = this._computeWindowBounds(scrollTop);
    const needsShift =
      force ||
      this._winTotalLines !== totalLines ||
      this._winStartLine < 1 ||
      this._winEndLine < this._winStartLine ||
      (firstVis < this._winStartLine + VIRTUAL_MARGIN_LINES && this._winStartLine > 1) ||
      (lastVis > this._winEndLine - VIRTUAL_MARGIN_LINES && this._winEndLine < totalLines);

    if (!needsShift) return false;

    const src = this.textarea?.value || '';
    const srcLen = src.length;
    this._winTotalLines = totalLines;
    this._winStartLine = winStart;
    this._winEndLine = winEnd;
    this._winStartOffset = this.lineStarts[winStart - 1] ?? 0;
    let endOff = winEnd < totalLines
      ? Math.max(this._winStartOffset, (this.lineStarts[winEnd] ?? srcLen) - 1)
      : srcLen;
    if (endOff > this._winStartOffset && src.charCodeAt(endOff - 1) === 13) {
      endOff -= 1;
    }
    this._winEndOffset = endOff;
    return true;
  }

  _bindEvents() {
    if (!this.textarea) return;

    this.textarea.addEventListener('scroll', () => {
      const st = this.textarea.scrollTop;
      const sl = this.textarea.scrollLeft;
      const isProgrammaticEcho =
        this._pendingProgrammaticScroll &&
        Math.abs(st - this._lastProgrammaticScrollTop) < 1;
      this._pendingProgrammaticScroll = false;

      if (!isProgrammaticEcho) {
        if (this._scrollAnimRafId) {
          this._cancelScrollAnim();
        }
        this.syncScroll();
      } else if (sl !== this._lastSyncedScrollLeft) {
        this.syncScroll();
      }
      if (this._isSuggestOpen()) {
        this._closeSuggestPopover();
      }
      if (
        Math.abs(st - this._contextMenuScrollTop) >= 2 ||
        Math.abs(sl - this._contextMenuScrollLeft) >= 2
      ) {
        this.onDismissContextMenu();
      }
      if (this._isRenameOpen() && this._activeRenamePlan) {
        this._positionIdePopoverAtOffset(this.renamePopover, this._activeRenamePlan.activeTokenRange.start);
      }
    }, { passive: true });

    this.textarea.addEventListener('wheel', () => {
      this._cancelScrollAnim();
    }, { passive: true });

    this.textarea.addEventListener('input', (e) => {
      this.onDismissContextMenu();
      this._handleLiveInput(e);
      this.onSourceEdited(this.textarea.value);
    });

    this.textarea.addEventListener('blur', () => {
      if (this._isSuggestOpen()) {
        this._closeSuggestPopover();
      }
      if (!this._activeRenamePlan && this._activeOccLines.length > 0) {
        this._renderOccurrenceHighlights();
      }
    });

    this.textarea.addEventListener('keydown', (e) => {
      this._cancelScrollAnim();
      if (isImeComposingEvent(e)) return;

      // Ctrl + Space or Alt + Escape : Manual sequent-aware completion trigger
      if (
        (e.ctrlKey && !e.metaKey && !e.altKey && (e.code === 'Space' || e.key === ' ')) ||
        (e.altKey && !e.metaKey && !e.ctrlKey && e.key === 'Escape')
      ) {
        e.preventDefault();
        this._openCompletions({ manual: true });
        return;
      }

      // F2 : Scoped local or workspace-wide symbol rename
      if (e.key === 'F2' && !e.metaKey && !e.ctrlKey && !e.altKey && !e.shiftKey) {
        e.preventDefault();
        this.openRenameAtCaret();
        return;
      }

      // Active completion listbox keyboard navigation (focus stays inside `<textarea>`)
      if (this._isSuggestOpen() && this._suggestState?.items?.length) {
        if (e.key === 'Escape') {
          e.preventDefault();
          this._closeSuggestPopover();
          return;
        }
        if (!e.metaKey && !e.ctrlKey && !e.altKey && (e.key === 'ArrowDown' || e.key === 'ArrowUp')) {
          e.preventDefault();
          const len = this._suggestState.items.length;
          const step = e.key === 'ArrowDown' ? 1 : -1;
          this._suggestIndex = (this._suggestIndex + step + len) % len;
          this._suggestUserNavigated = true;
          this._syncSuggestSelectionDOM();
          return;
        }
        if (
          !e.metaKey &&
          !e.ctrlKey &&
          !e.altKey &&
          !e.shiftKey &&
          !e.defaultPrevented &&
          (e.key === 'Tab' || e.key === 'Enter')
        ) {
          const picked = this._suggestState.items[this._suggestIndex];
          const curPrefix = this._suggestState.prefix || '';
          const isAlreadyCompleteToken =
            e.key === 'Enter' &&
            !this._suggestUserNavigated &&
            curPrefix.length > 0 &&
            (
              picked?.insertText === curPrefix ||
              this.profile.vocabulary?.tactics?.has(curPrefix) ||
              this.profile.vocabulary?.keywords?.has(curPrefix)
            );
          if (isAlreadyCompleteToken) {
            // Let Enter insert a newline cleanly instead of clobbering `exact hp` into `exact hpq`
            this._closeSuggestPopover();
          } else if (picked) {
            e.preventDefault();
            this._acceptCompletionItem(picked);
            return;
          }
        }
      }

      // Accessibility escape hatch: Escape unlocks Tab focus navigation for the next keypress
      if (e.key === 'Escape') {
        this._tabMovesFocusOnce = true;
        return;
      }

      // Cmd/Ctrl + / (or ISO physical Slash) : Toggle comments (`--` in Lean 4, `(* ... *)` in Rocq)
      if (isCommentToggleShortcut(e)) {
        e.preventDefault();
        this._closeSuggestPopover();
        const res = toggleSourceComments(
          this.textarea.value,
          this.textarea.selectionStart,
          this.textarea.selectionEnd,
          this.profile,
        );
        if (res.text !== this.textarea.value) {
          this._applyProgrammaticEdit(
            res.replaceStart,
            res.replaceEnd,
            res.insertText,
            res.selectionStart,
            res.selectionEnd,
          );
        }
        return;
      }

      // F12 : Go to Definition (imported module or external/local theorem under caret)
      if (e.key === 'F12' && !e.metaKey && !e.ctrlKey && !e.altKey) {
        if (this._triggerDefinitionJumpAtCaret()) {
          e.preventDefault();
        }
        return;
      }

      // Alt + ArrowDown / ArrowUp : Step to next / previous open hole or diagnostic
      if (e.altKey && !e.metaKey && !e.ctrlKey && (e.key === 'ArrowDown' || e.key === 'ArrowUp')) {
        e.preventDefault();
        this._closeSuggestPopover();
        this.stepToIssue(e.key === 'ArrowUp' ? -1 : 1);
        return;
      }

      // Tab / Shift+Tab : 2-space block or inline indentation (unless Escape was just pressed)
      if (e.key === 'Tab') {
        if (this._tabMovesFocusOnce) {
          this._tabMovesFocusOnce = false;
          return;
        }
        // Let attachMathAbbreviationInput handle `\abbrev` + Tab first if event already prevented
        if (e.defaultPrevented) return;
        e.preventDefault();
        this._indentSelection(e.shiftKey);
        return;
      }

      this._tabMovesFocusOnce = false;

      // Smart Backspace: empty bracket pair `(|)` or 2-space soft-tab outdent
      if (e.key === 'Backspace' && !e.metaKey && !e.ctrlKey && !e.altKey && !e.shiftKey) {
        const bsEdit = computeSmartBackspaceEdit(
          this.textarea.value,
          this.textarea.selectionStart,
          this.textarea.selectionEnd,
        );
        if (bsEdit) {
          e.preventDefault();
          this._applyProgrammaticEdit(
            bsEdit.replaceStart,
            bsEdit.replaceEnd,
            bsEdit.insertText,
            bsEdit.selectionStart,
            bsEdit.selectionEnd,
          );
          return;
        }
      }

      // Smart Bracket Pair Wrapping, Auto-Closing & Skip-Over (`()`, `{}`, `[]`, `⟨⟩`)
      if (!e.metaKey && !e.ctrlKey && !e.altKey && !e.defaultPrevented && e.key.length === 1) {
        const brEdit = computeSmartBracketEdit(
          this.textarea.value,
          this.textarea.selectionStart,
          this.textarea.selectionEnd,
          e.key,
          this.profile,
          this.symbolIndex,
          this.filename,
        );
        if (brEdit) {
          e.preventDefault();
          if (brEdit.skipOnly) {
            this.textarea.setSelectionRange(brEdit.selectionStart, brEdit.selectionEnd);
            this._closeSuggestPopover();
          } else {
            this._applyProgrammaticEdit(
              brEdit.replaceStart,
              brEdit.replaceEnd,
              brEdit.insertText,
              brEdit.selectionStart,
              brEdit.selectionEnd,
            );
          }
          return;
        }
      }

      // Enter : Smart proof bullet / arm continuation, bracket expansion & prover auto-indent
      if (e.key === 'Enter' && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey) {
        if (e.defaultPrevented) return;
        const enterEdit = computeSmartEnterEdit(
          this.textarea.value,
          this.textarea.selectionStart,
          this.textarea.selectionEnd,
          this.profile,
        );
        if (enterEdit) {
          e.preventDefault();
          this._applyProgrammaticEdit(
            enterEdit.replaceStart,
            enterEdit.replaceEnd,
            enterEdit.insertText,
            enterEdit.selectionStart,
            enterEdit.selectionEnd,
          );
        }
      }
    });

    const CARET_REASON_PRIORITY = { input: 1, keyboard: 2, click: 3 };
    const scheduleCaretSync = (e, reason = 'keyboard') => {
      if (e?.type === 'click') {
        const now = typeof performance !== 'undefined' ? performance.now() : Date.now();
        const recentCtx = this._lastContextMenuTs > 0 && now - this._lastContextMenuTs < 400;
        const isModClick = detectApplePlatform()
          ? Boolean(e.metaKey && !e.ctrlKey)
          : Boolean(e.metaKey || e.ctrlKey);
        if (!recentCtx && isModClick) {
          if (this._triggerDefinitionJumpAtCaret()) {
            e.preventDefault();
            return;
          }
        }
      }
      if (
        !this._pendingCaretReason ||
        (CARET_REASON_PRIORITY[reason] || 0) > (CARET_REASON_PRIORITY[this._pendingCaretReason] || 0)
      ) {
        this._pendingCaretReason = reason;
      }
      if (this._rafSyncPending) return;
      this._rafSyncPending = true;
      requestAnimationFrame(() => {
        const syncedReason = this._pendingCaretReason || 'keyboard';
        this._rafSyncPending = false;
        this._pendingCaretReason = null;
        this._syncFromCaret({ reason: syncedReason });
      });
    };

    const clearPointerFlag = () => {
      this._pointerDownInTextarea = false;
    };
    this.textarea.addEventListener('pointerdown', (e) => {
      this._cancelScrollAnim();
      this._pointerDownInTextarea = true;
      if (e.button === 2 || (e.button === 0 && e.ctrlKey && detectApplePlatform())) {
        this._rightClickState = {
          shiftKey: Boolean(e.shiftKey),
          selStart: this.textarea.selectionStart ?? 0,
          selEnd: this.textarea.selectionEnd ?? 0,
          ts: typeof performance !== 'undefined' ? performance.now() : Date.now(),
        };
      } else {
        this._rightClickState = null;
      }
    });
    window.addEventListener('pointerup', clearPointerFlag);
    window.addEventListener('pointercancel', clearPointerFlag);

    this.textarea.addEventListener('contextmenu', (e) => {
      if (!this.onContextMenu) return;
      if ((this.textarea.readOnly || this.textarea.disabled) && !this.textarea.value.length) {
        return;
      }
      const now = typeof performance !== 'undefined' ? performance.now() : Date.now();
      const recentPtr = this._rightClickState && (now - this._rightClickState.ts < 1200)
        ? this._rightClickState
        : null;
      this._rightClickState = null;
      const isKeyboard = !recentPtr && e.button === 0 && !e.ctrlKey;
      // Preserve Shift + Right-Click for the browser/OS native `<textarea>` context menu
      // while allowing keyboard Shift + F10 (`isKeyboard === true`) to open our IDE menu.
      if (!isKeyboard && (e.shiftKey || recentPtr?.shiftKey)) {
        return;
      }

      e.preventDefault();
      this._lastContextMenuTs = now;
      this._closeSuggestPopover();
      if (this._isRenameOpen()) {
        this._closeRenamePopover({ restoreFocus: false });
      }

      let caretOffset;
      let selStart;
      let selEnd;
      let clientX = e.clientX;
      let clientY = e.clientY;

      if (isKeyboard) {
        selStart = this.textarea.selectionStart ?? 0;
        selEnd = this.textarea.selectionEnd ?? selStart;
        caretOffset = selStart;
        const anchor = this._measureCaretViewportAnchor(caretOffset);
        clientX = anchor.x;
        clientY = Math.round(anchor.y + anchor.lineHeight);
      } else {
        const preStart = recentPtr ? recentPtr.selStart : (this.textarea.selectionStart ?? 0);
        const preEnd = recentPtr ? recentPtr.selEnd : (this.textarea.selectionEnd ?? preStart);
        const hitOffset = this.offsetFromClientPoint(e.clientX, e.clientY);
        if (preEnd > preStart && hitOffset >= preStart && hitOffset <= preEnd) {
          const prevTop = this.textarea.scrollTop;
          const prevLeft = this.textarea.scrollLeft;
          this.textarea.focus({ preventScroll: true });
          this.textarea.setSelectionRange(preStart, preEnd);
          this.textarea.scrollTop = prevTop;
          this.textarea.scrollLeft = prevLeft;
          selStart = preStart;
          selEnd = preEnd;
          caretOffset = hitOffset;
        } else {
          const prevTop = this.textarea.scrollTop;
          const prevLeft = this.textarea.scrollLeft;
          this.textarea.focus({ preventScroll: true });
          this.textarea.setSelectionRange(hitOffset, hitOffset);
          this.textarea.scrollTop = prevTop;
          this.textarea.scrollLeft = prevLeft;
          this._syncFromCaret({ reason: 'click', panCanvas: false });
          selStart = hitOffset;
          selEnd = hitOffset;
          caretOffset = hitOffset;
        }
      }

      this._contextMenuScrollTop = this.textarea.scrollTop;
      this._contextMenuScrollLeft = this.textarea.scrollLeft;
      const line1 = offsetToLine(this.lineStarts, caretOffset);
      this.onContextMenu({
        clientX,
        clientY,
        fromKeyboard: isKeyboard,
        caretOffset,
        selStart,
        selEnd,
        line: line1,
        span: this._findSpanForLine(line1),
        source: 'editor',
      });
    });

    this.textarea.addEventListener('focus', (e) => {
      if (!this._pointerDownInTextarea) {
        scheduleCaretSync(e, 'keyboard');
      }
    });
    this.textarea.addEventListener('click', (e) => scheduleCaretSync(e, 'click'));
    this.textarea.addEventListener('keyup', (e) => {
      if (
        e.key === 'ArrowUp' ||
        e.key === 'ArrowDown' ||
        e.key === 'ArrowLeft' ||
        e.key === 'ArrowRight' ||
        e.key === 'Home' ||
        e.key === 'End' ||
        e.key === 'PageUp' ||
        e.key === 'PageDown'
      ) {
        scheduleCaretSync(e, 'keyboard');
      }
    });

    // Gutter click & wheel forwarding (keeps transform-synced gutter scrollable under pointer)
    this.gutterEl?.addEventListener('wheel', (e) => {
      if (!this.textarea) return;
      this._cancelScrollAnim();
      const unit = e.deltaMode === 1 ? (this._cachedLineHeight || 21) : (e.deltaMode === 2 ? (this.textarea.clientHeight || 240) : 1);
      if (e.deltaY) this.textarea.scrollTop += e.deltaY * unit;
      if (e.deltaX) this.textarea.scrollLeft += e.deltaX * unit;
      this.syncScroll();
    }, { passive: true });

    this.gutterEl?.addEventListener('click', (e) => {
      const impBtn = e.target.closest('[data-open-import]');
      if (impBtn) {
        e.stopPropagation();
        const targetPath = impBtn.dataset.openImport;
        if (targetPath) this.onOpenImportPath(targetPath);
        return;
      }
      const row = e.target.closest('[data-line]');
      if (row) {
        const line = Number(row.dataset.line) || 1;
        this.focusLineColumn(line, 1, { scroll: false });
        this._syncFromCaret({ reason: 'click' });
      }
    });

    this.gutterEl?.addEventListener('contextmenu', (e) => {
      if (!this.onContextMenu || !this.textarea) return;
      if ((this.textarea.readOnly || this.textarea.disabled) && !this.textarea.value.length) {
        return;
      }
      if (e.shiftKey && (e.button === 2 || e.ctrlKey)) {
        return;
      }
      e.preventDefault();
      this._lastContextMenuTs = typeof performance !== 'undefined' ? performance.now() : Date.now();
      this._closeSuggestPopover();
      if (this._isRenameOpen()) {
        this._closeRenamePopover({ restoreFocus: false });
      }

      const src = this.textarea.value || '';
      if (!this.lineStarts || this.lineStarts.length === 0) {
        this.lineStarts = buildLineStartOffsets(src);
      }
      const totalLines = Math.max(1, this.lineStarts.length);
      const row = e.target.closest('[data-line]');
      let line1 = row ? (Number(row.dataset.line) || 0) : 0;
      if (!line1) {
        const { lineHeight, padTop } = this._measureMetrics();
        const taRect = this.textarea.getBoundingClientRect();
        const relY = e.clientY - taRect.top + this.textarea.scrollTop - padTop;
        line1 = clamp(Math.floor(Math.max(0, relY) / (lineHeight || 24)) + 1, 1, totalLines);
      } else {
        line1 = clamp(line1, 1, totalLines);
      }

      const curStart = this.textarea.selectionStart ?? 0;
      const curEnd = this.textarea.selectionEnd ?? curStart;
      let selStart = curStart;
      let selEnd = curEnd;
      let caretOffset = curStart;

      let keepSelection = false;
      if (curEnd > curStart) {
        const sLn = offsetToLine(this.lineStarts, curStart);
        const eLn = offsetToLine(this.lineStarts, Math.max(curStart, curEnd - 1));
        if (line1 >= sLn && line1 <= eLn) {
          keepSelection = true;
        }
      }

      if (keepSelection) {
        this.textarea.focus({ preventScroll: true });
      } else {
        const lineIdx = line1 - 1;
        const ls = this.lineStarts[lineIdx] ?? 0;
        let le = lineIdx + 1 < this.lineStarts.length ? this.lineStarts[lineIdx + 1] - 1 : src.length;
        if (le > ls && src.charCodeAt(le - 1) === 13) le -= 1;

        let targetOffset = ls;
        const analysis = this.symbolIndex.getFileAnalysis(this.filename, src, this.profile);
        const headerDecl = analysis.declarations.find((d) => d.declKeywordLine === line1 && d.nameToken);
        if (headerDecl?.nameToken) {
          targetOffset = clamp(headerDecl.nameToken.start, ls, le);
        } else {
          const nonWs = src.slice(ls, le).search(/\S/);
          if (nonWs > 0) targetOffset = ls + nonWs;
        }

        const prevTop = this.textarea.scrollTop;
        const prevLeft = this.textarea.scrollLeft;
        this.textarea.focus({ preventScroll: true });
        this.textarea.setSelectionRange(targetOffset, targetOffset);
        this.textarea.scrollTop = prevTop;
        this.textarea.scrollLeft = prevLeft;
        this._syncFromCaret({ reason: 'click', panCanvas: false });
        selStart = targetOffset;
        selEnd = targetOffset;
        caretOffset = targetOffset;
      }

      this._contextMenuScrollTop = this.textarea.scrollTop;
      this._contextMenuScrollLeft = this.textarea.scrollLeft;
      this.onContextMenu({
        clientX: e.clientX,
        clientY: e.clientY,
        fromKeyboard: false,
        caretOffset,
        selStart,
        selEnd,
        line: line1,
        span: this._findSpanForLine(line1),
        source: 'gutter',
      });
    });

    // Outline popover item selection, live filtering & fallback anchor positioning
    this.outlinePopover?.addEventListener('toggle', (e) => {
      if (e.newState === 'open') {
        this._hideHoverPopover();
        this._outlineQuery = '';
        this._outlineSelectedIndex = 0;
        if (this.outlineFilterInputEl) {
          this.outlineFilterInputEl.value = '';
        }
        this._outlineListDirty = true;
        this._flushOutlineListDOM();
        positionDropdownPopoverFallback(this.outlineBtn, this.outlinePopover, {
          align: 'start',
          placement: 'below',
          gap: 6,
          fallbackWidth: 280,
        });
        this.outlineFilterInputEl?.focus?.({ preventScroll: true });
      }
    });

    this.outlineFilterInputEl?.addEventListener('input', () => {
      this._outlineQuery = this.outlineFilterInputEl.value || '';
      this._outlineSelectedIndex = 0;
      this._outlineListDirty = true;
      this._flushOutlineListDOM();
    });

    this.outlineFilterInputEl?.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;
      if (e.key === 'ArrowDown') {
        e.preventDefault();
        if (this._outlineItems.length > 0) {
          this._outlineSelectedIndex = (this._outlineSelectedIndex + 1) % this._outlineItems.length;
          this._syncOutlineKeyboardSelectionDOM();
        }
      } else if (e.key === 'ArrowUp') {
        e.preventDefault();
        if (this._outlineItems.length > 0) {
          this._outlineSelectedIndex =
            (this._outlineSelectedIndex - 1 + this._outlineItems.length) % this._outlineItems.length;
          this._syncOutlineKeyboardSelectionDOM();
        }
      } else if (e.key === 'Enter') {
        e.preventDefault();
        const chosen = this._outlineItems[Math.max(0, this._outlineSelectedIndex)];
        if (chosen) {
          this._activateOutlineItem(chosen.treeId, chosen.startLine);
        }
      } else if (e.key === 'Escape') {
        e.preventDefault();
        this._closeOutlinePopover();
        this.textarea?.focus?.({ preventScroll: true });
      }
    });

    this.outlineListEl?.addEventListener('click', (e) => {
      const btn = e.target.closest('[data-outline-line]');
      if (!btn) return;
      const treeId = btn.dataset.outlineTree || '';
      const startLine = Number(btn.dataset.outlineLine) || 1;
      this._activateOutlineItem(treeId, startLine);
    });

    // Next open goal / diagnostic button
    this.nextIssueBtn?.addEventListener('click', () => {
      this.stepToIssue(1);
    });

    this._bindIdeOverlayEvents();
  }

  _closeOutlinePopover() {
    hidePopoverElement(this.outlinePopover);
  }

  openOutlinePopover() {
    if (!this.outlinePopover || !this.outlineBtn || this.outlineBtn.hidden) return false;
    this._hideHoverPopover();
    if (this._isPopoverOpen(this.outlinePopover)) {
      this.outlineFilterInputEl?.focus?.({ preventScroll: true });
      return true;
    }
    try {
      this.outlinePopover.showPopover?.();
      return true;
    } catch {
      return false;
    }
  }

  _activateOutlineItem(treeId, startLine) {
    this.onBeforeNavigateJump?.();
    this._closeOutlinePopover();
    this.setFocusedContext({ treeId: treeId || null, sourceLine: startLine, scroll: true });
    this.focusLineColumn(startLine, 1, { scroll: false, focusTextarea: true });
    if (treeId) {
      this.onSelectTree(treeId, { panCanvas: true });
    }
  }

  _indentSelection(outdent = false) {
    const val = this.textarea.value;
    const selStart = this.textarea.selectionStart;
    const selEnd = this.textarea.selectionEnd;

    if (selStart === selEnd && !outdent) {
      replaceControlRangeUndoable(this.textarea, selStart, selEnd, '  ');
      return;
    }

    const { lineStart, lineEnd } = expandSelectionToLines(val, selStart, selEnd);

    const lines = val.slice(lineStart, lineEnd).split('\n');
    let firstDelta = 0;
    let totalDelta = 0;
    const updated = lines.map((line, idx) => {
      if (outdent) {
        const cut = line.startsWith('  ') ? 2 : line.startsWith(' ') || line.startsWith('\t') ? 1 : 0;
        if (idx === 0) firstDelta = -cut;
        totalDelta -= cut;
        return line.slice(cut);
      }
      if (!line.length) return line;
      if (idx === 0) firstDelta = 2;
      totalDelta += 2;
      return `  ${line}`;
    });

    const insertText = updated.join('\n');
    if (insertText === val.slice(lineStart, lineEnd)) return;

    const nextStart = Math.max(lineStart, selStart + (selStart > lineStart || selStart === selEnd ? firstDelta : 0));
    const nextEnd = Math.max(nextStart, selEnd + totalDelta);
    replaceControlRangeUndoable(this.textarea, lineStart, lineEnd, insertText, nextStart, nextEnd);
  }

  setForest(forest, { filename = '', verifying = false } = {}) {
    const prevFile = this.filename;
    const nextFile = filename || forest?.filename || this.filename || 'Main.lean';
    this.filename = nextFile;
    this.profile = resolveLanguageProfile({
      language: forest?.language || '',
      filename: nextFile,
    });

    const src = forest?.source ?? '';
    const sourceChanged = Boolean(this.textarea && this.textarea.value !== src);
    if (sourceChanged) {
      const curVal = this.textarea.value;
      const isFocused = document.activeElement === this.textarea;
      const onlyTrailingDiff =
        curVal.replace(/\r\n/g, '\n').trimEnd() === src.replace(/\r\n/g, '\n').trimEnd();
      if (!(isFocused && onlyTrailingDiff)) {
        this.textarea.value = src;
      }
    }
    if (nextFile !== prevFile) {
      this._gitDiffMarkers = new Map();
      this._hideHoverPopover();
    } else if (sourceChanged) {
      this._hideHoverPopover();
    }
    if (this._activeRenamePlan && (nextFile !== prevFile || sourceChanged)) {
      this._closeRenamePopover({ restoreFocus: false });
    }
    this.diagnostics = Array.isArray(forest?.diagnostics) ? forest.diagnostics : [];
    this.externalTheorems = Array.isArray(forest?.externalTheorems) ? forest.externalTheorems : [];
    this._diagRangesDirty = true;

    // Build canonical theorem spans from elaborated DerivationTrees (or shared IDE declaration scanner).
    // Skip full-file fallback declaration scanning during transient Stage-1 `verifying` hydration when
    // real kernel DerivationTrees are already in-flight!
    if (Array.isArray(forest?.trees) && forest.trees.length > 0) {
      this.spans = forest.trees.map((t) => {
        const startLine = Math.max(1, t.startLine || 1);
        const endLine = Math.max(startLine, t.endLine || startLine);
        const name = t.name || t.declKind || 'theorem';
        return {
          id: t.id,
          rootId: t.rootId,
          name,
          qualifiedName: t.qualifiedName || name,
          declKind: t.declKind || 'theorem',
          startLine,
          endLine,
          tone: t.verdict === 'error'
            ? 'error'
            : (t.verdict === 'incomplete' || t.verdict === 'unchecked')
              ? 'open'
              : t.verdict === 'axiomatic'
                ? 'axiomatic'
                : 'proven',
        };
      });
    } else if (verifying) {
      this.spans = [];
    } else {
      const fallbackDecls = scanProofDeclarations(src, {
        filePath: this.filename,
        profile: this.profile,
        symbolIndex: this.symbolIndex,
        allDeclarations: false,
      });
      this.spans = fallbackDecls.map((d, idx) => ({
        id: `fallback_${idx + 1}`,
        rootId: null,
        name: d.name,
        qualifiedName: d.qualifiedName || d.name,
        declKind: d.declKind,
        startLine: d.startLine,
        endLine: d.endLine,
        tone: d.verdict === 'verified' ? 'proven' : 'open',
      }));
    }

    if (nextFile !== prevFile) {
      this._cancelScrollAnim();
      this._bandInstantOnce = true;
    }
    this._issueCursor = -1;
    this._closeSuggestPopover();

    // Fast path for Stage-2 elaboration completion when file & source text are already hydrated
    if (!sourceChanged && nextFile === prevFile && this._hasRenderedSourceOnce && this.lineStarts.length > 0) {
      this._prevLineCount = this.lineStarts.length;
      this._gutterStructureDirty = true;
      this._outlineListDirty = true;
      this._highlightsNeedRefresh = true;
      this.minimap?.markDecorationsDirty();
      if (!this.isSourceVisible()) {
        this._wasHiddenWhileRendered = true;
        return;
      }
      if (!this._cachedLineHeight || this._wasHiddenWhileRendered) {
        this._measureMetrics();
        this._wasHiddenWhileRendered = false;
      }
      this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: true });
      this._renderSyntaxAndDiagnostics();
      this._renderGutter();
      this._renderBands();
      this._renderOutlineUI();
      this._renderIssueStepperUI();
      this.minimap?.syncViewportSize();
      this.syncScroll();
      return;
    }

    const nextLineStarts = buildLineStartOffsets(src);
    this._prevLineCount = nextLineStarts.length;
    this.refreshAll(nextLineStarts);
  }

  refreshImports() {
    const src = this.textarea?.value || '';
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._gutterStructureDirty = true;
    this._highlightsNeedRefresh = true;
    this.minimap?.markDecorationsDirty();
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._renderSyntaxAndDiagnostics();
    this._renderGutter();
    this.minimap?.render();
  }

  _handleLiveInput(e = null) {
    const src = this.textarea?.value || '';
    const newLineStarts = buildLineStartOffsets(src);
    const newCount = newLineStarts.length;
    const delta = newCount - this._prevLineCount;
    let spansModified = delta !== 0;
    let importLineTouched = false;

    if (this.spans.length > 0 || this._gutterImports.size > 0 || src.length > 0) {
      const caret = this.textarea?.selectionStart ?? 0;
      const curLine1 = offsetToLineCol(newLineStarts, caret).line;
      const editLine = curLine1 - Math.max(0, delta);
      const lineIdx = clamp(curLine1 - 1, 0, newCount - 1);
      const ls = newLineStarts[lineIdx];
      const le = lineIdx + 1 < newCount ? newLineStarts[lineIdx + 1] - 1 : src.length;
      const editedLineText = src.slice(ls, Math.min(le, ls + 160));
      const bulkEdit = /^(?:history|insertFromPaste|insertFromDrop|deleteByCut)/.test(
        String(e?.inputType || ''),
      );
      importLineTouched =
        bulkEdit ||
        /^\s*(?:import|Require|From)\b/.test(editedLineText) ||
        this._gutterImports.has(curLine1);
      const needsDeclRescan =
        this.spans.length > 0 &&
        (delta !== 0 ||
          bulkEdit ||
          /\b(?:theorem|lemma|example|def|abbrev|inductive|structure|class|axiom|Proposition|Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive)\b/.test(editedLineText));

      if (needsDeclRescan) {
        spansModified = true;
        const scanned = scanProofDeclarations(src, {
          filePath: this.filename,
          profile: this.profile,
          symbolIndex: this.symbolIndex,
          allDeclarations: true,
        });
        const usedIndices = new Set();

        for (const sp of this.spans) {
          const expectedStart = editLine < sp.startLine
            ? Math.max(1, sp.startLine + delta)
            : sp.startLine;
          const spShort = shortIdentName(sp.name);
          const spQual = sp.qualifiedName || sp.name;

          let bestIdx = -1;
          let bestDist = Infinity;
          for (let i = 0; i < scanned.length; i++) {
            if (usedIndices.has(i)) continue;
            const d = scanned[i];
            const exactQual = spQual && d.qualifiedName === spQual;
            const sameShort = !spQual.includes('.') && (d.name === spShort || d.qualifiedName === sp.name);
            if (!exactQual && !sameShort) continue;
            const dist = Math.abs(d.startLine - expectedStart) + (exactQual ? 0 : 1000);
            if (dist < bestDist) {
              bestDist = dist;
              bestIdx = i;
            }
          }

          if (bestIdx >= 0) {
            usedIndices.add(bestIdx);
            sp.startLine = scanned[bestIdx].startLine;
            sp.endLine = scanned[bestIdx].endLine;
          } else if (delta !== 0) {
            if (editLine < sp.startLine) {
              sp.startLine = Math.max(1, sp.startLine + delta);
              sp.endLine = Math.max(sp.startLine, sp.endLine + delta);
            } else if (editLine >= sp.startLine && editLine <= sp.endLine + 1) {
              sp.endLine = Math.max(sp.startLine, sp.endLine + delta);
            }
          }
        }
      }
    }

    this._prevLineCount = newCount;
    if (this._activeRenamePlan) {
      this._closeRenamePopover({ restoreFocus: false });
    }
    this.refreshAll(newLineStarts, {
      measureLayout: !this._cachedLineHeight,
      gutterDirty: spansModified || importLineTouched,
    });
    this._syncFromCaret({ reason: 'input', panCanvas: false });

    const suppressSuggest = this._suppressNextAutoSuggest;
    this._suppressNextAutoSuggest = false;
    if (suppressSuggest || e?.isComposing) {
      this._closeSuggestPopover();
      return;
    }
    const inputType = String(e?.inputType || '');
    if (inputType.startsWith('history') || inputType.startsWith('insertFromPaste')) {
      this._closeSuggestPopover();
      return;
    }
    if (inputType.startsWith('delete')) {
      if (this._isSuggestOpen()) {
        this._openCompletions({ manual: false });
      }
      return;
    }
    this._openCompletions({ manual: false });
  }

  _getTokens(src) {
    if (this._lastTokenizedSrc === src && this._lastTokenizedProfileId === this.profile.id) {
      return this._lastTokens;
    }
    const tokens = this.profile.tokenize(src);
    this._lastTokenizedSrc = src;
    this._lastTokenizedProfileId = this.profile.id;
    this._lastTokens = tokens;
    return tokens;
  }

  refreshAll(precomputedLineStarts = null, { measureLayout = true, gutterDirty = true } = {}) {
    const src = this.textarea?.value || '';
    this.lineStarts = precomputedLineStarts || buildLineStartOffsets(src);
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._diagRangesDirty = true;
    if (gutterDirty) {
      this._gutterStructureDirty = true;
      this._outlineListDirty = true;
    }
    this._highlightsNeedRefresh = true;
    this.minimap?.markDocumentDirty();
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._hasRenderedSourceOnce = true;
    this._wasHiddenWhileRendered = false;
    if (measureLayout || !this._cachedLineHeight) {
      this._measureMetrics();
      this.minimap?.syncViewportSize();
    } else {
      const lh = this._cachedLineHeight || 24;
      const pt = this._cachedPadTop ?? DEFAULT_EDITOR_PAD_BLOCK;
      const pb = this._cachedPadBottom ?? pt;
      this._cachedScrollH = Math.max(
        this._cachedClientH || 240,
        Math.round(Math.max(1, this.lineStarts.length) * lh + pt + pb),
      );
    }
    this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: true });
    this._renderSyntaxAndDiagnostics();
    if (this._gutterStructureDirty) {
      this._renderGutter();
    } else {
      this._paintGutterWindow();
    }
    this._renderBands();
    if (gutterDirty) {
      this._renderOutlineUI();
    }
    this._renderIssueStepperUI();
    this.syncScroll();
  }

  refreshMetrics() {
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._measureMetrics();
    if (this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: true })) {
      this._renderSyntaxAndDiagnostics();
      this._paintGutterWindow();
    }
    this._renderBands({ instant: true });
    this.minimap?.syncViewportSize();
    this.syncScroll();
    if (this._isSuggestOpen()) {
      this._closeSuggestPopover();
    }
    if (this._isRenameOpen() && this._activeRenamePlan) {
      this._positionIdePopoverAtOffset(this.renamePopover, this._activeRenamePlan.activeTokenRange.start);
    }
  }

  refreshAfterLayoutChange() {
    if (this._isSuggestOpen()) {
      this._closeSuggestPopover();
    }
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    const prevLh = this._cachedLineHeight;
    const prevPt = this._cachedPadTop;
    this._measureMetrics();
    const winShifted = this._ensureVirtualWindow(this.textarea?.scrollTop || 0, {
      force: this._highlightsNeedRefresh || this._wasHiddenWhileRendered,
    });

    if (winShifted || this._highlightsNeedRefresh || this._wasHiddenWhileRendered) {
      if (SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre && typeof document !== 'undefined' && !this._mirrorTextNode) {
        this._mirrorTextNode = document.createTextNode('');
        this.highlightPre.replaceChildren(this._mirrorTextNode);
      }
      this._renderSyntaxAndDiagnostics();
      this._wasHiddenWhileRendered = false;
    }
    if (this._gutterStructureDirty) {
      this._renderGutter();
    } else if (winShifted) {
      this._paintGutterWindow();
    } else {
      this._syncGutterFocus();
    }
    this._renderBands({ instant: true });
    this._renderOutlineUI();
    this._renderIssueStepperUI();
    if (this._deferredFocusScroll) {
      this._deferredFocusScroll = false;
      this._scrollSpanOrLineIntoView(this._getActiveSpan(), this.activeSourceLine, { instant: true });
    }
    this.minimap?.syncViewportSize();
    this.syncScroll({ immediateMinimap: true });

    if (typeof requestAnimationFrame === 'function') {
      if (this._layoutRafId && typeof cancelAnimationFrame === 'function') {
        cancelAnimationFrame(this._layoutRafId);
      }
      this._layoutRafId = requestAnimationFrame(() => {
        this._layoutRafId = 0;
        const { lineHeight, padTop } = this._measureMetrics();
        if (this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: false })) {
          this._renderSyntaxAndDiagnostics();
          this._paintGutterWindow();
        }
        if (lineHeight !== prevLh || padTop !== prevPt) {
          this._renderBands({ instant: true });
        }
        this.minimap?.syncViewportSize();
        this.syncScroll();
        if (this._isRenameOpen() && this._activeRenamePlan) {
          this._positionIdePopoverAtOffset(this.renamePopover, this._activeRenamePlan.activeTokenRange.start);
        }
      });
    }
  }

  syncScroll({ immediateMinimap = false } = {}) {
    if (!this.textarea) return;
    this._hideHoverPopover();
    const st = this.textarea.scrollTop;
    const sl = this.textarea.scrollLeft;
    this._lastSyncedScrollLeft = sl;
    const lh = this._cachedLineHeight || 24;

    if (this._ensureVirtualWindow(st, { force: false })) {
      this._renderSyntaxAndDiagnostics();
      this._paintGutterWindow();
    }

    const winTopPx = (Math.max(1, this._winStartLine) - 1) * lh;
    if (this._gutterTrack) {
      const gutterTopPx = (Math.max(1, this._gutterWinStart || this._winStartLine) - 1) * lh;
      this._gutterTrack.style.transform = `translate3d(0, ${gutterTopPx - st}px, 0)`;
    }
    if (this.highlightPre) {
      this.highlightPre.style.transform = `translate3d(${-sl}px, ${winTopPx - st}px, 0)`;
    }
    this._syncBandsViewport({ instant: true, scrollTop: st });
    if (immediateMinimap) {
      this.minimap?.renderImmediate();
    } else {
      this.minimap?.render();
    }
  }

  setFocusedContext({ treeId = undefined, sourceLine = undefined, scroll = false } = {}) {
    if (treeId !== undefined) {
      this.focusedTreeId = treeId;
    }
    if (sourceLine !== undefined) {
      this.activeSourceLine = sourceLine || 0;
    }
    // If treeId was not explicitly given, infer from activeSourceLine
    if (!this.focusedTreeId && this.activeSourceLine > 0) {
      const sp = this._findSpanForLine(this.activeSourceLine);
      if (sp) this.focusedTreeId = sp.id;
    }

    if (!this.isSourceVisible()) {
      if (scroll) this._deferredFocusScroll = true;
      return;
    }

    this._syncGutterFocus();
    this._renderBands();
    this._renderOutlineUI();

    if (scroll && this.textarea) {
      const prevTop = this.textarea.scrollTop;
      this._deferredFocusScroll = false;
      this._scrollSpanOrLineIntoView(this._getActiveSpan(), this.activeSourceLine);
      if (!this._scrollAnimRafId && this.textarea.scrollTop === prevTop) {
        this.minimap?.render();
      }
    } else {
      this.minimap?.render();
    }
  }

  _cancelScrollAnim() {
    if (this._scrollAnimRafId && typeof cancelAnimationFrame === 'function') {
      cancelAnimationFrame(this._scrollAnimRafId);
    }
    this._scrollAnimRafId = 0;
    this._scrollAnimLastTs = 0;
  }

  _setScrollTopSync(nextTop) {
    if (!this.textarea) return;
    const prevTop = this.textarea.scrollTop;
    this.textarea.scrollTop = nextTop;
    const appliedTop = this.textarea.scrollTop;
    if (appliedTop !== prevTop) {
      this._lastProgrammaticScrollTop = appliedTop;
      this._pendingProgrammaticScroll = true;
    }
    this.syncScroll();
  }

  _animateScrollTopTo(targetTop, { instant = false } = {}) {
    if (!this.textarea) return;
    const curTop = this.textarea.scrollTop;
    const reduced =
      instant ||
      typeof requestAnimationFrame !== 'function' ||
      (typeof window !== 'undefined' && Boolean(window.matchMedia?.('(prefers-reduced-motion: reduce)')?.matches));

    if (reduced || Math.abs(targetTop - curTop) < 2) {
      this._cancelScrollAnim();
      this._setScrollTopSync(targetTop);
      return;
    }

    // Short-Hop Glide: for multi-screen jumps (e.g. 1,000 lines), warp invisibly to ~1.1x viewport
    // away from target and glide the final hop in ~120ms so direction is clear with zero waiting!
    const viewH = this.textarea.clientHeight || 240;
    const hopCap = Math.max(220, viewH * 1.12);
    let startPos = this._scrollAnimRafId ? this._scrollAnimPos : curTop;
    if (Math.abs(targetTop - startPos) > hopCap) {
      startPos = targetTop - Math.sign(targetTop - startPos) * hopCap;
    }

    // Advance initial frame immediately (0ms onset latency)
    const EDITOR_SCROLL_TAU = 0.032;
    const firstDecay = Math.exp(-(1 / 60) / EDITOR_SCROLL_TAU);
    this._scrollAnimTarget = targetTop;
    this._scrollAnimPos = targetTop - (targetTop - startPos) * firstDecay;
    this._setScrollTopSync(this._scrollAnimPos);

    if (this._scrollAnimRafId) return;
    this._scrollAnimLastTs = typeof performance !== 'undefined' ? performance.now() : 0;

    const step = (now) => {
      if (!this.textarea) {
        this._scrollAnimRafId = 0;
        return;
      }
      const dt = this._scrollAnimLastTs > 0 ? clamp((now - this._scrollAnimLastTs) * 0.001, 0.001, 0.05) : 1 / 60;
      this._scrollAnimLastTs = now;
      const diff = this._scrollAnimTarget - this._scrollAnimPos;
      if (Math.abs(diff) <= 0.6) {
        this._scrollAnimRafId = 0;
        this._setScrollTopSync(this._scrollAnimTarget);
        return;
      }
      const decay = Math.exp(-dt / EDITOR_SCROLL_TAU);
      this._scrollAnimPos = this._scrollAnimTarget - diff * decay;
      this._setScrollTopSync(this._scrollAnimPos);
      this._scrollAnimRafId = requestAnimationFrame(step);
    };
    this._scrollAnimRafId = requestAnimationFrame(step);
  }

  _scrollSpanOrLineIntoView(span, line, { instant = false } = {}) {
    if (!this.textarea) return;
    const { lineHeight, padTop } = this._measureMetrics();
    const viewH = this.textarea.clientHeight || 240;
    const curTop = this._scrollAnimRafId ? this._scrollAnimTarget : this.textarea.scrollTop;

    const anchorLine = line > 0 ? line : span?.startLine || 1;
    const targetY = (anchorLine - 1) * lineHeight + padTop;
    let nextTop = null;

    if (span) {
      const spanTop = (span.startLine - 1) * lineHeight + padTop;
      const spanBottom = span.endLine * lineHeight + padTop;
      const spanH = spanBottom - spanTop;
      if (spanH + 36 <= viewH) {
        if (spanTop < curTop + 12 || spanBottom > curTop + viewH - 12) {
          nextTop = Math.max(0, spanTop - 18);
        }
        if (nextTop !== null) {
          this._animateScrollTopTo(nextTop, { instant });
        }
        return;
      }
    }

    if (targetY < curTop + 24 || targetY > curTop + viewH - 42) {
      nextTop = Math.max(0, targetY - viewH * 0.3);
      this._animateScrollTopTo(nextTop, { instant });
    }
  }

  focusLineColumn(line1, col1 = 1, { scroll = true, focusTextarea = true } = {}) {
    if (!this.textarea) return;
    const src = this.textarea.value;
    this.lineStarts = buildLineStartOffsets(src);
    const offset = lineColToOffset(this.lineStarts, src.length, line1, col1);
    if (focusTextarea) {
      this.textarea.focus({ preventScroll: true });
    }
    this.textarea.setSelectionRange(offset, offset);
    const sp = this._findSpanForLine(line1);
    this.setFocusedContext({
      treeId: sp ? sp.id : null,
      sourceLine: line1,
      scroll,
    });
  }

  _syncFromCaret({ reason = 'input', panCanvas = false } = {}) {
    if (!this.textarea) return;
    const caret = this.textarea.selectionStart ?? 0;
    const { line } = offsetToLineCol(this.lineStarts, caret);
    const sp = this._findSpanForLine(line);
    const nextTreeId = sp ? sp.id : null;

    const treeChanged = Boolean(nextTreeId && nextTreeId !== this.focusedTreeId);
    const changed = nextTreeId !== this.focusedTreeId || line !== this.activeSourceLine;
    this.focusedTreeId = nextTreeId;
    this.activeSourceLine = line;

    if (changed && this.isSourceVisible()) {
      this._syncGutterFocus();
      this._renderBands();
      this._renderOutlineUI();
      this.minimap?.render();
    }

    if (reason !== 'input') {
      if (this._isSuggestOpen()) {
        const st = this._suggestState;
        if (!st || caret < st.replaceStart || caret > st.replaceEnd) {
          this._closeSuggestPopover();
        }
      }
      this._renderOccurrenceHighlights();
    }

    this.onCursorNavigate({
      line,
      treeId: nextTreeId,
      treeChanged,
      reason,
      panCanvas,
    });
  }

  _findSpanForLine(line) {
    if (!line || line < 1) return null;
    for (const sp of this.spans) {
      if (line >= sp.startLine && line <= sp.endLine) {
        return sp;
      }
    }
    return null;
  }

  _getActiveSpan() {
    if (this.focusedTreeId) {
      const byId = this.spans.find((s) => s.id === this.focusedTreeId);
      if (byId) return byId;
    }
    if (this.activeSourceLine > 0) {
      return this._findSpanForLine(this.activeSourceLine);
    }
    return null;
  }

  offsetFromClientPoint(clientX, clientY) {
    if (!this.textarea) return 0;
    const src = this.textarea.value || '';
    if (!src.length) return 0;
    if (!this.lineStarts || this.lineStarts.length === 0) {
      this.lineStarts = buildLineStartOffsets(src);
    }
    const { lineHeight, padTop, padLeft, charWidth } = this._measureMetrics();
    const taRect = this.textarea.getBoundingClientRect();
    const relY = clientY - taRect.top + this.textarea.scrollTop - padTop;
    const lineIdx = clamp(Math.floor(Math.max(0, relY) / (lineHeight || 24)), 0, this.lineStarts.length - 1);
    const lineStart = this.lineStarts[lineIdx] ?? 0;
    let lineEnd = lineIdx + 1 < this.lineStarts.length ? this.lineStarts[lineIdx + 1] - 1 : src.length;
    if (lineEnd > lineStart && src.charCodeAt(lineEnd - 1) === 13) {
      lineEnd -= 1;
    }
    if (lineEnd <= lineStart) return lineStart;

    if (
      this._mirrorTextNode &&
      this._mirrorTextNode.length > 0 &&
      typeof Range === 'function' &&
      lineStart >= this._winStartOffset &&
      lineEnd <= this._winEndOffset
    ) {
      try {
        const winStart = this._winStartOffset;
        const textLen = this._mirrorTextNode.length;
        const rng = new Range();
        let lo = lineStart;
        let hi = lineEnd;
        let measuredAny = false;
        while (lo < hi) {
          const mid = (lo + hi) >>> 1;
          const code = src.charCodeAt(mid);
          const charSpan = (code >= 0xd800 && code <= 0xdbff && mid + 1 < lineEnd) ? 2 : 1;
          const rStart = clamp(mid - winStart, 0, textLen);
          const rEnd = clamp(mid + charSpan - winStart, rStart, textLen);
          if (rEnd <= rStart) break;
          rng.setStart(this._mirrorTextNode, rStart);
          rng.setEnd(this._mirrorTextNode, rEnd);
          const rect = rng.getBoundingClientRect();
          if (rect.width === 0 && rect.height === 0 && rect.left === 0 && rect.top === 0) {
            measuredAny = false;
            break;
          }
          measuredAny = true;
          const midX = (rect.left + rect.right) * 0.5;
          if (clientX < midX) {
            hi = mid;
          } else {
            lo = Math.min(lineEnd, mid + charSpan);
          }
        }
        if (measuredAny) {
          if (lo > lineStart && lo < lineEnd) {
            const loCode = src.charCodeAt(lo);
            if (loCode >= 0xdc00 && loCode <= 0xdfff) lo -= 1;
          }
          return clamp(lo, lineStart, lineEnd);
        }
      } catch {
        // Fall back to monospace column calculation below
      }
    }

    const targetCol = Math.max(0, (clientX - taRect.left + this.textarea.scrollLeft - padLeft) / (charWidth || 9.6));
    let col = 0;
    let pos = lineStart;
    while (pos < lineEnd) {
      const cp = src.codePointAt(pos);
      const step = cp > 0xffff ? 2 : 1;
      let w = 1;
      if (cp === 9) {
        w = 2 - (col % 2);
      } else if (
        (cp >= 0x1100 && cp <= 0x115f) ||
        (cp >= 0x2e80 && cp <= 0xa4cf && cp !== 0x303f) ||
        (cp >= 0xac00 && cp <= 0xd7a3) ||
        (cp >= 0xf900 && cp <= 0xfaff) ||
        (cp >= 0xfe10 && cp <= 0xfe6f) ||
        (cp >= 0xff00 && cp <= 0xff60) ||
        (cp >= 0xffe0 && cp <= 0xffe6)
      ) {
        w = 2;
      }
      if (targetCol < col + w * 0.5) {
        return pos;
      }
      col += w;
      pos += step;
    }
    return lineEnd;
  }

  resolveDefinitionAtOffset(caretOffset = this.textarea?.selectionStart ?? 0) {
    if (!this.textarea) return null;
    const src = this.textarea.value || '';
    const caret = clamp(caretOffset, 0, src.length);
    const pos = offsetToLineCol(this.lineStarts, caret);

    const imp =
      this.resolvedImports.find(
        (it) => it.resolvedPath && caret >= it.startOffset && caret <= it.endOffset,
      ) || this.resolvedImports.find((it) => it.line === pos.line && it.resolvedPath);
    if (imp) {
      return {
        kind: 'import',
        path: imp.resolvedPath,
        line: imp.line,
      };
    }

    const symRef = this._resolveSymbolAtOffset(src, caret);
    if (symRef) {
      let isSelfDeclLine = Boolean(!symRef.filePath && symRef.startLine === pos.line);
      if (!isSelfDeclLine && !symRef.filePath) {
        const analysis = this.symbolIndex.getFileAnalysis(this.filename, src, this.profile);
        isSelfDeclLine = analysis.declarations.some(
          (d) =>
            d.nameToken &&
            caret >= d.nameToken.start &&
            caret <= d.nameToken.end &&
            matchesTheoremName(d.shortName, symRef.name),
        );
      }
      return {
        kind: 'symbol',
        ref: symRef,
        isSelfDeclLine,
      };
    }
    return null;
  }

  peekRenamePlanAtOffset(caretOffset = this.textarea?.selectionStart ?? 0) {
    if (!this.textarea) return { canRename: false, reason: '' };
    return planSymbolRename({
      source: this.textarea.value,
      caretOffset: clamp(caretOffset, 0, this.textarea.value.length),
      filePath: this.filename,
      profile: this.profile,
      forest: this.getForest(),
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
    });
  }

  getIssueSummary() {
    const issues = this._collectIssues();
    let errorCount = 0;
    let holeCount = 0;
    let warningCount = 0;
    for (const it of issues) {
      if (it.kind === 'error') errorCount++;
      else if (it.kind === 'hole') holeCount++;
      else warningCount++;
    }
    return {
      total: issues.length,
      errorCount,
      holeCount,
      warningCount,
    };
  }

  triggerCompletions() {
    if (!this.textarea || this.textarea.readOnly || this.textarea.disabled) return;
    this.textarea.focus({ preventScroll: true });
    this._openCompletions({ manual: true });
  }

  toggleCommentSelection(rangeOverride = null) {
    if (!this.textarea || this.textarea.readOnly || this.textarea.disabled) return;
    this._closeSuggestPopover();
    const val = this.textarea.value;
    const selStart = rangeOverride && typeof rangeOverride.selStart === 'number'
      ? clamp(rangeOverride.selStart, 0, val.length)
      : this.textarea.selectionStart;
    const selEnd = rangeOverride && typeof rangeOverride.selEnd === 'number'
      ? clamp(Math.max(selStart, rangeOverride.selEnd), 0, val.length)
      : this.textarea.selectionEnd;
    this.textarea.focus({ preventScroll: true });
    const res = toggleSourceComments(val, selStart, selEnd, this.profile);
    if (res.text !== val) {
      this._applyProgrammaticEdit(
        res.replaceStart,
        res.replaceEnd,
        res.insertText,
        res.selectionStart,
        res.selectionEnd,
      );
    }
  }

  replaceRangeUndoable(replaceStart, replaceEnd, insertText, finalSelStart = replaceStart + insertText.length, finalSelEnd = finalSelStart) {
    if (!this.textarea || this.textarea.readOnly || this.textarea.disabled) return;
    this.textarea.focus({ preventScroll: true });
    this._applyProgrammaticEdit(replaceStart, replaceEnd, insertText, finalSelStart, finalSelEnd);
  }

  _triggerDefinitionJumpAtCaret() {
    const target = this.resolveDefinitionAtOffset(this.textarea?.selectionStart ?? 0);
    if (!target) return false;
    if (target.kind === 'import') {
      this.onBeforeNavigateJump?.();
      this.onOpenImportPath(target.path);
      return true;
    }
    if (target.kind === 'symbol' && target.ref) {
      this.onBeforeNavigateJump?.();
      this.onJumpTheoremRef(target.ref);
      return true;
    }
    return false;
  }

  _resolveSymbolAtOffset(src, caret) {
    if (!src) return null;
    const resolved = resolveWorkspaceDefinition({
      source: src,
      offset: caret,
      filePath: this.filename,
      profile: this.profile,
      forest: this.getForest(),
      spans: this.spans,
      externalTheorems: this.externalTheorems,
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
    });
    if (!resolved || resolved.kind === 'import') return null;
    return {
      name: resolved.name,
      filePath: resolved.filePath || '',
      treeId: resolved.treeId || '',
      startLine: resolved.startLine || 1,
      column: resolved.column || 1,
    };
  }

  _collectExternalSymbolRangesInWindow(sliceText, winStartOffset, tokens, firstTokIdx) {
    const out = [];
    if (!this.externalTheorems?.length || !sliceText.length) return out;

    const names = new Set();
    for (const ext of this.externalTheorems) {
      if (ext.name) names.add(ext.name);
      if (ext.shortName) names.add(ext.shortName);
    }
    if (!names.size) return out;

    const winEndOffset = winStartOffset + sliceText.length;
    const skipIntervals = [];
    for (let i = firstTokIdx; i < tokens.length; i++) {
      const t = tokens[i];
      if (t.start >= winEndOffset) break;
      if (t.kind === 'comment' || t.kind === 'string' || t.kind === 'decl-name') {
        skipIntervals.push(t);
      }
    }
    let skipIdx = 0;

    const re = /[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'.?!₀-₉ₐ-ₜ⁰-⁹α-ωΑ-Ω]*/g;
    let m;
    while ((m = re.exec(sliceText)) !== null) {
      const absStart = winStartOffset + m.index;
      const absEnd = absStart + m[0].length;
      while (skipIdx < skipIntervals.length && skipIntervals[skipIdx].end <= absStart) {
        skipIdx++;
      }
      if (skipIdx < skipIntervals.length && skipIntervals[skipIdx].start < absEnd) {
        continue;
      }
      if (names.has(m[0])) {
        out.push({ start: absStart, end: absEnd });
      }
    }
    return out;
  }

  _getDiagByteRanges(src) {
    if (!this._diagRangesDirty) return this._cachedDiagRanges;
    this._diagRangesDirty = false;
    const ranges = [];
    if (!this.diagnostics?.length || !src.length) {
      this._cachedDiagRanges = ranges;
      return ranges;
    }

    for (const d of this.diagnostics) {
      if (d.severity !== 'error' && d.severity !== 'warning') continue;
      const line = Math.max(1, d.line || 1);
      const col = Math.max(1, d.column || 1);
      let start = lineColToOffset(this.lineStarts, src.length, line, col);
      let end = 0;

      if (d.endLine > 0 && d.endColumn > 0) {
        end = lineColToOffset(this.lineStarts, src.length, d.endLine, d.endColumn);
      }
      if (end <= start) {
        // Highlight current word/token or remainder of trimmed line
        const lineIdx = Math.min(this.lineStarts.length - 1, line - 1);
        const lineStart = this.lineStarts[lineIdx];
        const lineEnd = lineIdx + 1 < this.lineStarts.length ? this.lineStarts[lineIdx + 1] - 1 : src.length;
        if (start >= lineEnd && lineEnd > lineStart) {
          start = lineStart + (src.slice(lineStart, lineEnd).search(/\S/) >= 0 ? src.slice(lineStart, lineEnd).search(/\S/) : 0);
          end = lineEnd;
        } else {
          let p = start;
          while (p < lineEnd && !/\s/.test(src[p])) p++;
          end = p > start ? p : Math.min(lineEnd, start + 1);
        }
      }
      if (end > start) {
        ranges.push({ start, end, severity: d.severity });
      }
    }
    this._cachedDiagRanges = ranges;
    return ranges;
  }

  _renderSyntaxAndDiagnostics() {
    if (!this.highlightPre) return;
    this._highlightsNeedRefresh = false;
    const src = this.textarea?.value || '';
    if (this._winTotalLines !== this.lineStarts.length || this._winEndLine < this._winStartLine) {
      this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: true });
    }

    const winStartOffset = clamp(this._winStartOffset, 0, src.length);
    const winEndOffset = clamp(Math.max(winStartOffset, this._winEndOffset), 0, src.length);
    const rawSlice = src.slice(winStartOffset, winEndOffset);
    const mirrorText = rawSlice.endsWith('\n') ? `${rawSlice} ` : rawSlice;
    const textLen = mirrorText.length;

    const tokens = this._getTokens(src);
    const firstTokIdx = lowerBoundTokenEnd(tokens, winStartOffset);
    const diagRanges = this._getDiagByteRanges(src);
    const importLinks = this.resolvedImports.filter(
      (imp) => Boolean(imp.resolvedPath) && imp.endOffset > winStartOffset && imp.startOffset < winEndOffset,
    );
    const extRanges = this._collectExternalSymbolRangesInWindow(rawSlice, winStartOffset, tokens, firstTokIdx);

    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this._mirrorTextNode) {
      this._mirrorTextNode.nodeValue = mirrorText;

      for (const name of HIGHLIGHT_NAMES) {
        CSS.highlights.delete(name);
      }

      if (!textLen) {
        this._renderOccurrenceHighlights(src);
        return;
      }

      const buckets = new Map();
      const pushRange = (bucketKey, absStart, absEnd) => {
        if (absEnd <= winStartOffset || absStart >= winEndOffset) return;
        const clampedStart = Math.max(0, Math.min(textLen, absStart - winStartOffset));
        const clampedEnd = Math.max(clampedStart, Math.min(textLen, absEnd - winStartOffset));
        if (clampedEnd <= clampedStart) return;
        const r = new Range();
        r.setStart(this._mirrorTextNode, clampedStart);
        r.setEnd(this._mirrorTextNode, clampedEnd);
        let arr = buckets.get(bucketKey);
        if (!arr) {
          arr = [];
          buckets.set(bucketKey, arr);
        }
        arr.push(r);
      };

      for (let i = firstTokIdx; i < tokens.length; i++) {
        const tok = tokens[i];
        if (tok.start >= winEndOffset) break;
        pushRange(`pf-syn-${tok.kind}`, tok.start, tok.end);
      }
      for (const imp of importLinks) {
        pushRange('pf-syn-import-link', imp.startOffset, imp.endOffset);
      }
      for (const extRange of extRanges) {
        pushRange('pf-syn-import-link', extRange.start, extRange.end);
      }
      for (const dr of diagRanges) {
        pushRange(dr.severity === 'error' ? 'pf-diag-error' : 'pf-diag-warning', dr.start, dr.end);
      }

      for (const [key, rangeList] of buckets.entries()) {
        if (!rangeList.length) continue;
        const hl = new Highlight(...rangeList);
        if (key === 'pf-diag-error') hl.priority = 4;
        else if (key === 'pf-diag-warning') hl.priority = 3;
        else if (key === 'pf-syn-hole' || key === 'pf-syn-import-link') hl.priority = 1;
        else hl.priority = 0;
        CSS.highlights.set(key, hl);
      }
      this._renderOccurrenceHighlights(src);
      return;
    }

    // Fallback for browsers without CSS.highlights: build safe DOM spans/marks for the visible window slice only
    this.highlightPre.textContent = '';
    if (!textLen) {
      this._lastFallbackOccSig = '';
      if (this._syncActiveOccurrenceLines('occurrence', []) && this.isSourceVisible()) {
        this.minimap?.render();
      }
      return;
    }

    const { occRanges, occKind } = this._computeActiveOccurrenceRanges(src);
    this._syncActiveOccurrenceLines(occKind, occRanges);
    const bracketPair = this._computeBracketMatchPair(src);
    const bracketSig = bracketPair ? `${bracketPair.openOffset}-${bracketPair.closeOffset}` : '';
    this._lastFallbackOccSig = `${occKind}:${this._searchActiveIndex}:${bracketSig}:${occRanges.map((r) => `${r.start}-${r.end}`).join(',')}`;

    const bracketSpans = bracketPair
      ? [
          { start: bracketPair.openOffset, end: bracketPair.openOffset + 1 },
          { start: bracketPair.closeOffset, end: bracketPair.closeOffset + 1 },
        ]
      : [];
    const activeSearchRange =
      occKind === 'search' && this._searchActiveIndex >= 0 && this._searchActiveIndex < occRanges.length
        ? occRanges[this._searchActiveIndex]
        : null;

    const winOccs = occRanges.filter((o) => o.end > winStartOffset && o.start < winEndOffset);
    const winBrackets = bracketSpans.filter((b) => b.end > winStartOffset && b.start < winEndOffset);
    const winDiags = diagRanges.filter((d) => d.end > winStartOffset && d.start < winEndOffset);
    const boundaries = new Set([0, textLen]);
    const addSpan = (absS, absE) => {
      if (absE <= winStartOffset || absS >= winEndOffset) return;
      boundaries.add(clamp(absS - winStartOffset, 0, textLen));
      boundaries.add(clamp(absE - winStartOffset, 0, textLen));
    };
    for (let i = firstTokIdx; i < tokens.length; i++) {
      const tok = tokens[i];
      if (tok.start >= winEndOffset) break;
      addSpan(tok.start, tok.end);
    }
    for (const imp of importLinks) addSpan(imp.startOffset, imp.endOffset);
    for (const ext of extRanges) addSpan(ext.start, ext.end);
    for (const occ of winOccs) addSpan(occ.start, occ.end);
    for (const br of winBrackets) addSpan(br.start, br.end);
    for (const dr of winDiags) addSpan(dr.start, dr.end);

    const sortedBounds = [...boundaries].sort((a, b) => a - b);
    const frag = document.createDocumentFragment();
    let tokIdx = firstTokIdx;

    for (let b = 0; b < sortedBounds.length - 1; b++) {
      const segStart = sortedBounds[b];
      const segEnd = sortedBounds[b + 1];
      if (segEnd <= segStart) continue;
      const absSegStart = winStartOffset + segStart;
      const absSegEnd = winStartOffset + segEnd;

      while (tokIdx < tokens.length && tokens[tokIdx].end <= absSegStart) tokIdx++;
      const tok = tokIdx < tokens.length && tokens[tokIdx].start < absSegEnd && tokens[tokIdx].end > absSegStart
        ? tokens[tokIdx]
        : null;
      const isLink =
        importLinks.some((imp) => imp.startOffset < absSegEnd && imp.endOffset > absSegStart) ||
        extRanges.some((ext) => ext.start < absSegEnd && ext.end > absSegStart);
      const isOcc = winOccs.some((occ) => occ.start < absSegEnd && occ.end > absSegStart);
      const isActiveSearch = Boolean(
        activeSearchRange && activeSearchRange.start < absSegEnd && activeSearchRange.end > absSegStart,
      );
      const isBracket = winBrackets.some((br) => br.start < absSegEnd && br.end > absSegStart);
      let diagSev = '';
      for (const dr of winDiags) {
        if (dr.start < absSegEnd && dr.end > absSegStart) {
          if (dr.severity === 'error') {
            diagSev = 'error';
            break;
          }
          diagSev = 'warning';
        }
      }

      const textSlice = mirrorText.slice(segStart, segEnd);
      if (!tok && !isLink && !isOcc && !isBracket && !diagSev) {
        frag.append(textSlice);
        continue;
      }
      const el = (tok?.kind === 'hole' || isOcc) ? document.createElement('mark') : document.createElement('span');
      const classes = [];
      if (tok) classes.push(`syn-${tok.kind}`);
      if (isLink) classes.push('syn-import-link');
      if (isBracket) classes.push('syn-bracket-match');
      if (isOcc) {
        if (occKind === 'search') {
          classes.push(isActiveSearch ? 'syn-search-current' : 'syn-search-match');
        } else {
          classes.push(occKind === 'rename' ? 'syn-rename-target' : 'syn-occurrence');
        }
      }
      if (diagSev === 'error') classes.push('diag-squiggle-err');
      else if (diagSev === 'warning') classes.push('diag-squiggle-warn');
      el.className = classes.join(' ');
      el.textContent = textSlice;
      frag.appendChild(el);
    }
    this.highlightPre.appendChild(frag);
  }

  _renderBands({ instant = false } = {}) {
    const snapNow = instant || this._bandInstantOnce;
    this._bandInstantOnce = false;
    this._syncBandsViewport({ instant: snapNow, scrollTop: this.textarea?.scrollTop || 0 });
  }

  _syncBandsViewport({ instant = true, scrollTop = this.textarea?.scrollTop || 0 } = {}) {
    const { lineHeight, padTop } = this._cachedLineHeight
      ? { lineHeight: this._cachedLineHeight, padTop: this._cachedPadTop }
      : this._measureMetrics();
    const viewH = this._cachedClientH || 480;

    const activeSpan = this._getActiveSpan();
    if (this.thmBandEl) {
      if (activeSpan) {
        const rawTop = (activeSpan.startLine - 1) * lineHeight + padTop - scrollTop;
        const rawBot = activeSpan.endLine * lineHeight + padTop - scrollTop;
        if (rawBot <= -12 || rawTop >= viewH + 12) {
          this.thmBandEl.hidden = true;
          this.thmBandEl.classList.remove('is-band-animated');
        } else {
          const wasHidden = this.thmBandEl.hidden;
          const clampedTop = Math.max(-6, rawTop);
          const clampedBot = Math.min(viewH + 6, rawBot);
          const height = Math.max(1, clampedBot - clampedTop);
          this.thmBandEl.classList.toggle('is-band-animated', !instant && !wasHidden);
          this.thmBandEl.style.transform = `translate3d(0, ${clampedTop}px, 0)`;
          this.thmBandEl.style.height = `${height}px`;
          this.thmBandEl.dataset.tone = activeSpan.tone || 'proven';
          this.thmBandEl.hidden = false;
        }
      } else {
        this.thmBandEl.hidden = true;
        this.thmBandEl.classList.remove('is-band-animated');
      }
    }

    if (this.lineBandEl) {
      const totalLines = this.lineStarts.length;
      if (this.activeSourceLine >= 1 && this.activeSourceLine <= totalLines) {
        const rawTop = (this.activeSourceLine - 1) * lineHeight + padTop - scrollTop;
        if (rawTop + lineHeight <= -8 || rawTop >= viewH + 8) {
          this.lineBandEl.hidden = true;
          this.lineBandEl.classList.remove('is-band-animated');
        } else {
          const wasHidden = this.lineBandEl.hidden;
          this.lineBandEl.classList.toggle('is-band-animated', !instant && !wasHidden);
          this.lineBandEl.style.transform = `translate3d(0, ${rawTop}px, 0)`;
          this.lineBandEl.style.height = `${lineHeight}px`;
          this.lineBandEl.hidden = false;
        }
      } else {
        this.lineBandEl.hidden = true;
        this.lineBandEl.classList.remove('is-band-animated');
      }
    }
  }

  _syncGutterFocus() {
    if (!this.gutterEl || !this.isSourceVisible()) return;
    const totalLines = Math.max(1, this.lineStarts.length);
    if (this._gutterStructureDirty || this._renderedGutterLineCount !== totalLines) {
      this._renderGutter();
      return;
    }
    this._paintGutterWindow();
  }

  _renderGutter() {
    if (!this.gutterEl) return;
    if (!this.isSourceVisible()) {
      this._gutterStructureDirty = true;
      return;
    }
    const totalLines = Math.max(1, this.lineStarts.length);

    this._gutterDiagSev.clear();
    for (const d of this.diagnostics) {
      if (!d.line) continue;
      if (d.severity === 'error') {
        this._gutterDiagSev.set(d.line, 'error');
      } else if (d.severity === 'warning' && this._gutterDiagSev.get(d.line) !== 'error') {
        this._gutterDiagSev.set(d.line, 'warning');
      }
    }

    this._gutterImports.clear();
    for (const imp of this.resolvedImports) {
      if (imp.resolvedPath && !this._gutterImports.has(imp.line)) {
        this._gutterImports.set(imp.line, imp);
      }
    }

    // Map unselected theorem spans subtly as well so all theorem boundaries are legible in the gutter
    this._gutterSpanByLine = new Array(totalLines + 1);
    for (const sp of this.spans) {
      for (let ln = sp.startLine; ln <= Math.min(totalLines, sp.endLine); ln++) {
        this._gutterSpanByLine[ln] = sp;
      }
    }

    // Lock deterministic column width by digit count via CSS custom properties so virtualized gutter never jitters on scroll
    const digits = Math.max(2, String(totalLines).length);
    let maxImportDigits = 0;
    for (const impLine of this._gutterImports.keys()) {
      const d = String(impLine).length;
      if (d > maxImportDigits) maxImportDigits = d;
    }
    if (typeof this.gutterEl.style?.setProperty === 'function') {
      this.gutterEl.style.setProperty('--gutter-digits', String(digits));
      if (maxImportDigits > 0) {
        this.gutterEl.style.setProperty('--gutter-import-digits', String(maxImportDigits));
      } else {
        this.gutterEl.style.removeProperty?.('--gutter-import-digits');
      }
    }
    if (this.gutterEl.dataset) {
      if (maxImportDigits > 0) {
        this.gutterEl.dataset.hasImports = 'true';
      } else {
        delete this.gutterEl.dataset.hasImports;
      }
    }

    this._gutterStructureDirty = false;
    this._renderedGutterLineCount = totalLines;
    this._paintGutterWindow();
  }

  _paintGutterWindow() {
    if (!this.gutterEl || !this.isSourceVisible()) return;
    const target = this._gutterTrack || this.gutterEl;
    const totalLines = Math.max(1, this.lineStarts.length);
    if (this._winTotalLines !== totalLines || this._winEndLine < this._winStartLine) {
      this._ensureVirtualWindow(this.textarea?.scrollTop || 0, { force: true });
    }

    const startLn = clamp(this._winStartLine, 1, totalLines);
    const endLn = clamp(Math.max(startLn, this._winEndLine), 1, totalLines);
    const needed = endLn - startLn + 1;
    const activeSpan = this._getActiveSpan();
    const modKey = detectApplePlatform() ? '⌘' : 'Ctrl';

    while (this._gutterPool.length < needed && typeof document !== 'undefined') {
      const root = document.createElement('div');
      root.className = 'gutter-line';
      const numEl = document.createElement('span');
      numEl.className = 'gutter-num';
      numEl.setAttribute('aria-hidden', 'true');
      root.appendChild(numEl);
      this._gutterPool.push({ root, numEl, impBtn: null });
    }

    if (this._mountedGutterCount !== needed) {
      const frag = typeof document !== 'undefined' ? document.createDocumentFragment() : null;
      if (frag) {
        for (let idx = 0; idx < needed; idx++) {
          frag.appendChild(this._gutterPool[idx].root);
        }
        target.replaceChildren(frag);
      }
      this._mountedGutterCount = needed;
    }

    for (let idx = 0; idx < needed; idx++) {
      const line1 = startLn + idx;
      const slot = this._gutterPool[idx];
      const row = slot.root;

      let cls = 'gutter-line';
      const sp = this._gutterSpanByLine[line1];
      if (sp) {
        const isFocused = activeSpan && sp.id === activeSpan.id;
        cls += isFocused ? ' in-focused-span' : ' in-idle-span';
        if (line1 === sp.startLine) cls += ' is-span-start';
        if (line1 === sp.endLine) cls += ' is-span-end';
        if (row.dataset.spanTone !== sp.tone) row.dataset.spanTone = sp.tone;
      } else if (row.dataset.spanTone) {
        delete row.dataset.spanTone;
      }

      if (line1 === this.activeSourceLine) cls += ' is-active';
      const sev = this._gutterDiagSev.get(line1);
      if (sev === 'error') cls += ' has-error';
      else if (sev === 'warning') cls += ' has-warning';

      const diffKind = !sev ? this._gitDiffMarkers.get(line1) : undefined;
      if (diffKind) {
        if (row.dataset.gitDiff !== diffKind) row.dataset.gitDiff = diffKind;
      } else if (row.dataset.gitDiff) {
        delete row.dataset.gitDiff;
      }

      if (row.className !== cls) row.className = cls;
      const lineStr = String(line1);
      if (row.dataset.line !== lineStr) {
        row.dataset.line = lineStr;
        slot.numEl.textContent = lineStr;
      }

      const imp = this._gutterImports.get(line1);
      if (imp) {
        if (!slot.impBtn && typeof document !== 'undefined') {
          const btn = document.createElement('button');
          btn.type = 'button';
          btn.className = 'gutter-import-btn';
          btn.textContent = '↗';
          row.insertBefore(btn, slot.numEl);
          slot.impBtn = btn;
        }
        if (slot.impBtn) {
          slot.impBtn.hidden = false;
          slot.impBtn.dataset.openImport = imp.resolvedPath;
          slot.impBtn.setAttribute('aria-label', `Open imported file ${imp.resolvedPath}`);
          slot.impBtn.title = `Open ${imp.resolvedPath} (${modKey}+Click import)`;
        }
      } else if (slot.impBtn && !slot.impBtn.hidden) {
        slot.impBtn.hidden = true;
      }
    }

    this._gutterWinStart = startLn;

    if (this._gutterTrack) {
      const lh = this._cachedLineHeight || 24;
      const st = this.textarea?.scrollTop || 0;
      this._gutterTrack.style.transform = `translate3d(0, ${(startLn - 1) * lh - st}px, 0)`;
    }
  }

  setGitDiffMarkers(markersMap) {
    this._gitDiffMarkers = markersMap instanceof Map ? markersMap : new Map();
    if (this.isSourceVisible()) {
      this._paintGutterWindow();
    }
  }

  setSearchHighlights(ranges = [], activeIndex = -1) {
    this._searchRanges = Array.isArray(ranges) ? ranges : [];
    this._searchActiveIndex = typeof activeIndex === 'number' ? activeIndex : -1;
    this._renderOccurrenceHighlights();
  }

  _getUnfilteredOutlineEntries(src = this.textarea?.value || '') {
    if (
      this._cachedOutlineSrc === src &&
      this._cachedOutlineFile === this.filename &&
      this._cachedOutlineSpans === this.spans
    ) {
      return this._cachedOutlineAllItems;
    }
    const items = collectOutlineItems({
      source: src,
      filePath: this.filename,
      profile: this.profile,
      spans: this.spans,
      symbolIndex: this.symbolIndex,
      query: '',
    });
    this._cachedOutlineFile = this.filename;
    this._cachedOutlineSrc = src;
    this._cachedOutlineSpans = this.spans;
    this._cachedOutlineAllItems = items;
    this._outlineListDirty = true;
    return items;
  }

  _collectAllOutlineEntries() {
    const all = this._getUnfilteredOutlineEntries();
    const q = String(this._outlineQuery || '').trim().toLowerCase();
    if (!q) return all;
    return all.filter(
      (it) =>
        it.name.toLowerCase().includes(q) ||
        it.declKind.toLowerCase().includes(q) ||
        (it.statement && it.statement.toLowerCase().includes(q)),
    );
  }

  _syncOutlineKeyboardSelectionDOM() {
    if (!this.outlineListEl) return;
    const rows = this.outlineListEl.querySelectorAll('[data-outline-idx]');
    rows.forEach((row, idx) => {
      if (idx === this._outlineSelectedIndex) {
        row.setAttribute('aria-current', 'true');
        row.scrollIntoView?.({ block: 'nearest' });
      } else {
        row.removeAttribute('aria-current');
      }
    });
  }

  _flushOutlineListDOM() {
    if (!this.outlineListEl) return;
    const activeSpan = this._getActiveSpan();
    const activeId = activeSpan ? activeSpan.id : '';
    const items = this._collectAllOutlineEntries();
    this._outlineItems = items;

    if (!this._outlineListDirty && !this._outlineQuery) {
      if (this._renderedOutlineActiveId !== activeId) {
        const children = this.outlineListEl.children;
        for (let i = 0; i < children.length; i++) {
          const btn = children[i];
          if (btn.dataset?.outlineTree === activeId && activeId) {
            btn.setAttribute('aria-current', 'true');
          } else {
            btn.removeAttribute('aria-current');
          }
        }
        this._renderedOutlineActiveId = activeId;
      }
      return;
    }

    const frag = document.createDocumentFragment();
    if (items.length === 0) {
      const empty = document.createElement('p');
      empty.className = 'outline-empty-hint';
      empty.textContent = this._outlineQuery ? 'No matching declarations' : 'No declarations in file';
      frag.appendChild(empty);
    } else {
      items.forEach((it, idx) => {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'outline-pop-item';
        btn.dataset.outlineIdx = String(idx);
        btn.dataset.outlineTree = it.treeId || '';
        btn.dataset.outlineLine = String(it.startLine);
        const isCurrent = this._outlineQuery
          ? idx === Math.max(0, this._outlineSelectedIndex)
          : Boolean((activeId && it.treeId === activeId) || (!activeId && idx === this._outlineSelectedIndex));
        if (isCurrent) {
          btn.setAttribute('aria-current', 'true');
        }

        const left = document.createElement('span');
        left.className = 'outline-item-main';

        const dot = document.createElement('span');
        dot.className = 'outline-status-dot';
        dot.dataset.tone = it.tone || 'decl';
        dot.setAttribute('aria-hidden', 'true');

        const kindBadge = document.createElement('span');
        kindBadge.className = 'outline-kind-badge';
        kindBadge.textContent = it.kind || it.declKind;

        const name = document.createElement('span');
        name.className = 'outline-item-name';
        name.textContent = it.name;

        left.append(dot, kindBadge, name);

        if (it.statement) {
          const stmtEl = document.createElement('span');
          stmtEl.className = 'outline-item-stmt';
          stmtEl.textContent = `: ${it.statement}`;
          left.appendChild(stmtEl);
        }

        const range = document.createElement('span');
        range.className = 'outline-item-range';
        range.textContent = it.startLine === it.endLine
          ? `L${it.startLine}`
          : `L${it.startLine}–${it.endLine}`;

        btn.append(left, range);
        frag.appendChild(btn);
      });
    }
    this.outlineListEl.replaceChildren(frag);
    this._outlineListDirty = false;
    this._renderedOutlineActiveId = activeId;
  }

  _renderOutlineUI() {
    if (!this.outlineBtn) return;
    const allItems = this._getUnfilteredOutlineEntries();
    const count = allItems.length;
    if (count === 0) {
      this._closeOutlinePopover();
      this.outlineBtn.hidden = true;
      return;
    }
    this.outlineBtn.hidden = false;

    const activeSpan = this._getActiveSpan();
    let activeSym = activeSpan;
    if (!activeSym && this.activeSourceLine > 0) {
      for (let i = allItems.length - 1; i >= 0; i--) {
        const it = allItems[i];
        if (it.kind !== 'ns' && it.kind !== 'sec' && this.activeSourceLine >= it.startLine && this.activeSourceLine <= it.endLine) {
          activeSym = it;
          break;
        }
      }
    }
    if (this.outlineDotEl) {
      this.outlineDotEl.dataset.tone = activeSym ? (activeSym.tone || 'decl') : 'idle';
    }
    if (this.outlineLabelEl) {
      if (activeSym) {
        this.outlineLabelEl.textContent = `${activeSym.name}`;
      } else if (this.spans.length > 0 && this.spans.length === count) {
        this.outlineLabelEl.textContent = `${count} ${count === 1 ? 'theorem' : 'theorems'}`;
      } else {
        this.outlineLabelEl.textContent = `${count} ${count === 1 ? 'symbol' : 'symbols'}`;
      }
    }

    if (this.outlineListEl && this._isPopoverOpen(this.outlinePopover)) {
      this._flushOutlineListDOM();
    }
  }

  _collectIssues() {
    const src = this.textarea?.value || '';
    const items = [];
    const seenLineKind = new Set();

    for (const d of this.diagnostics) {
      if (d.severity !== 'error' && d.severity !== 'warning') continue;
      const line = Math.max(1, d.line || 1);
      const col = Math.max(1, d.column || 1);
      const key = `diag:${line}:${col}`;
      if (seenLineKind.has(key)) continue;
      seenLineKind.add(key);
      items.push({ kind: d.severity, line, column: col, message: d.message });
    }

    const tokens = this._getTokens(src);
    for (const tok of tokens) {
      if (tok.kind !== 'hole') continue;
      const pos = offsetToLineCol(this.lineStarts, tok.start);
      const key = `hole:${pos.line}:${pos.column}`;
      if (seenLineKind.has(key)) continue;
      seenLineKind.add(key);
      items.push({ kind: 'hole', line: pos.line, column: pos.column, message: src.slice(tok.start, tok.end) });
    }

    items.sort((a, b) => (a.line - b.line) || (a.column - b.column));
    return items;
  }

  _renderIssueStepperUI() {
    if (!this.nextIssueBtn) return;
    const issues = this._collectIssues();
    if (issues.length === 0) {
      this.nextIssueBtn.hidden = true;
      return;
    }
    const errCount = issues.filter((it) => it.kind === 'error').length;
    const holeCount = issues.filter((it) => it.kind === 'hole').length;
    this.nextIssueBtn.hidden = false;
    this.nextIssueBtn.dataset.tone = errCount > 0 ? 'error' : 'open';
    if (this.issueLabelEl) {
      if (errCount > 0 && holeCount > 0) {
        this.issueLabelEl.textContent = `${errCount} err · ${holeCount} open`;
      } else if (errCount > 0) {
        this.issueLabelEl.textContent = `${errCount} ${errCount === 1 ? 'error' : 'errors'}`;
      } else if (holeCount > 0) {
        this.issueLabelEl.textContent = `${holeCount} open`;
      } else {
        this.issueLabelEl.textContent = `${issues.length} warn`;
      }
    }
  }

  stepToIssue(direction = 1) {
    const issues = this._collectIssues();
    if (!issues.length) return;
    this._issueCursor = (this._issueCursor + direction + issues.length) % issues.length;
    const target = issues[this._issueCursor];
    this.focusLineColumn(target.line, target.column, { scroll: true, focusTextarea: true });
    this.onJumpDiagnostic(target);
  }

  // ==========================================================================
  // Lightweight Source IDE: Occurrence Highlights, Completion & Scoped Rename
  // ==========================================================================

  _applyProgrammaticEdit(replaceStart, replaceEnd, insertText, selStart, selEnd) {
    this._suppressNextAutoSuggest = true;
    replaceControlRangeUndoable(this.textarea, replaceStart, replaceEnd, insertText, selStart, selEnd);
    this._suppressNextAutoSuggest = false;
  }

  _computeActiveOccurrenceRanges(src = this.textarea?.value || '') {
    if (this._activeRenamePlan?.primaryFileEdit?.ranges?.length) {
      return {
        occKind: 'rename',
        occRanges: this._activeRenamePlan.primaryFileEdit.ranges,
      };
    }
    if (this._searchRanges?.length > 0) {
      return {
        occKind: 'search',
        occRanges: this._searchRanges,
      };
    }
    if (!this.textarea || typeof document === 'undefined' || document.activeElement !== this.textarea) {
      this._cachedOccSrc = null;
      this._cachedOccRanges = [];
      return { occKind: 'occurrence', occRanges: [] };
    }
    const selStart = this.textarea.selectionStart ?? 0;
    const selEnd = this.textarea.selectionEnd ?? selStart;
    if (
      this._cachedOccSrc === src &&
      this._cachedOccFile === this.filename &&
      this._cachedOccSelStart === selStart &&
      this._cachedOccSelEnd === selEnd
    ) {
      return { occKind: 'occurrence', occRanges: this._cachedOccRanges };
    }
    const occRanges = collectCaretOccurrences({
      source: src,
      caretOffset: selStart,
      selStart,
      selEnd,
      filePath: this.filename,
      profile: this.profile,
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
    });
    this._cachedOccSrc = src;
    this._cachedOccFile = this.filename;
    this._cachedOccSelStart = selStart;
    this._cachedOccSelEnd = selEnd;
    this._cachedOccRanges = occRanges;
    return { occKind: 'occurrence', occRanges };
  }

  _syncActiveOccurrenceLines(occKind, occRanges) {
    this._activeOccKind = occKind;
    if (!occRanges.length) {
      const changed = this._lastOccLinesSig !== '';
      this._activeOccLines = [];
      this._lastOccLinesSig = '';
      return changed;
    }
    const lines = [];
    let lastLn = -1;
    for (let i = 0; i < occRanges.length; i++) {
      const ln = offsetToLine(this.lineStarts, occRanges[i].start);
      if (ln !== lastLn) {
        lines.push(ln);
        lastLn = ln;
      }
    }
    const sig = `${occKind}:${lines.join(',')}`;
    const changed = sig !== this._lastOccLinesSig;
    this._activeOccLines = lines;
    this._lastOccLinesSig = sig;
    return changed;
  }

  _computeBracketMatchPair(src) {
    if (
      !this.textarea ||
      typeof document === 'undefined' ||
      document.activeElement !== this.textarea ||
      !src.length
    ) {
      return null;
    }
    const selStart = this.textarea.selectionStart ?? 0;
    const selEnd = this.textarea.selectionEnd ?? selStart;
    if (selStart !== selEnd) return null;
    const analysis = this.symbolIndex.getFileAnalysis(this.filename, src, this.profile);
    return findMatchingBracketOffsets(src, selStart, analysis.inertSpans);
  }

  _renderOccurrenceHighlights(src = this.textarea?.value || '') {
    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this._mirrorTextNode) {
      CSS.highlights.delete('pf-syn-occurrence');
      CSS.highlights.delete('pf-syn-rename-target');
      CSS.highlights.delete('pf-syn-search-match');
      CSS.highlights.delete('pf-syn-search-current');
      CSS.highlights.delete('pf-syn-bracket-match');

      const { occKind, occRanges } = this._computeActiveOccurrenceRanges(src);
      const occLinesChanged = this._syncActiveOccurrenceLines(occKind, occRanges);
      const textLen = this._mirrorTextNode.length;
      const winStart = this._winStartOffset;
      const winEnd = this._winEndOffset;

      const makeDomRange = (absS, absE) => {
        if (absE <= winStart || absS >= winEnd || !textLen) return null;
        const s = Math.max(0, Math.min(textLen, absS - winStart));
        const e = Math.max(s, Math.min(textLen, absE - winStart));
        if (e <= s) return null;
        const rng = new Range();
        rng.setStart(this._mirrorTextNode, s);
        rng.setEnd(this._mirrorTextNode, e);
        return rng;
      };

      const bracketPair = this._computeBracketMatchPair(src);
      if (bracketPair) {
        const bRanges = [
          makeDomRange(bracketPair.openOffset, bracketPair.openOffset + 1),
          makeDomRange(bracketPair.closeOffset, bracketPair.closeOffset + 1),
        ].filter(Boolean);
        if (bRanges.length > 0) {
          const bHl = new Highlight(...bRanges);
          bHl.priority = 2;
          CSS.highlights.set('pf-syn-bracket-match', bHl);
        }
      }

      if (!textLen || !occRanges.length) {
        if (occLinesChanged && this.isSourceVisible()) this.minimap?.render();
        return;
      }

      if (occKind === 'search') {
        const matchRanges = [];
        let activeRange = null;
        occRanges.forEach((r, idx) => {
          const dr = makeDomRange(r.start, r.end);
          if (!dr) return;
          if (idx === this._searchActiveIndex) activeRange = dr;
          else matchRanges.push(dr);
        });
        if (matchRanges.length) {
          const mHl = new Highlight(...matchRanges);
          mHl.priority = 2;
          CSS.highlights.set('pf-syn-search-match', mHl);
        }
        if (activeRange) {
          const cHl = new Highlight(activeRange);
          cHl.priority = 3;
          CSS.highlights.set('pf-syn-search-current', cHl);
        }
      } else {
        const domRanges = occRanges.map((r) => makeDomRange(r.start, r.end)).filter(Boolean);
        if (domRanges.length) {
          const hl = new Highlight(...domRanges);
          hl.priority = occKind === 'rename' ? 2 : 1;
          CSS.highlights.set(occKind === 'rename' ? 'pf-syn-rename-target' : 'pf-syn-occurrence', hl);
        }
      }
      if (occLinesChanged && this.isSourceVisible()) {
        this.minimap?.render();
      }
      return;
    }

    if (!SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre) {
      const { occKind, occRanges } = this._computeActiveOccurrenceRanges(src);
      const occLinesChanged = this._syncActiveOccurrenceLines(occKind, occRanges);
      const bracketPair = this._computeBracketMatchPair(src);
      const bracketSig = bracketPair ? `${bracketPair.openOffset}-${bracketPair.closeOffset}` : '';
      const nextSig = `${occKind}:${this._searchActiveIndex}:${bracketSig}:${occRanges.map((r) => `${r.start}-${r.end}`).join(',')}`;
      if (nextSig !== this._lastFallbackOccSig) {
        this._renderSyntaxAndDiagnostics();
      }
      if (occLinesChanged && this.isSourceVisible()) {
        this.minimap?.render();
      }
    }
  }

  _bindIdeOverlayEvents() {
    if (this.suggestPopover) {
      // Keep focus in `<textarea>` when clicking a completion item
      this.suggestPopover.addEventListener('pointerdown', (e) => {
        if (e.target?.closest?.('[data-suggest-idx]')) {
          e.preventDefault();
        }
      });
      this.suggestPopover.addEventListener('click', (e) => {
        const btn = e.target?.closest?.('[data-suggest-idx]');
        if (!btn || !this._suggestState) return;
        const idx = Number(btn.dataset.suggestIdx);
        const item = this._suggestState.items[idx];
        if (item) {
          this._acceptCompletionItem(item);
        }
      });
      this.suggestPopover.addEventListener('toggle', (e) => {
        if (e.newState === 'closed') {
          this._suggestState = null;
        }
      });
    }

    if (this.renamePopover) {
      this.renamePopover.addEventListener('toggle', (e) => {
        if (e.newState === 'closed' && this._activeRenamePlan) {
          this._activeRenamePlan = null;
          this._renderOccurrenceHighlights();
        }
      });
    }

    this.renameInputEl?.addEventListener('input', () => {
      this._refreshRenameValidationUI();
    });

    this.renameInputEl?.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;
      if (e.key === 'Escape') {
        e.preventDefault();
        e.stopPropagation();
        this._closeRenamePopover({ restoreFocus: true });
      }
    });

    this.renameCancelBtn?.addEventListener('click', () => {
      this._closeRenamePopover({ restoreFocus: true });
    });

    this.renameFormEl?.addEventListener('submit', (e) => {
      e.preventDefault();
      this._submitRename();
    });

    if (typeof document !== 'undefined') {
      document.addEventListener('pointerdown', (e) => {
        if (this._isSuggestOpen() && !this.suggestPopover?.contains(e.target) && e.target !== this.textarea) {
          this._closeSuggestPopover();
        }
        if (this._isRenameOpen() && !this.renamePopover?.contains(e.target)) {
          this._closeRenamePopover({ restoreFocus: false });
        }
        this._hideHoverPopover();
      });
    }

    this._bindHoverEvents();
  }

  _clearHoverTimer() {
    if (this._hoverTimer) {
      clearTimeout(this._hoverTimer);
      this._hoverTimer = 0;
    }
  }

  _hideHoverPopover() {
    this._clearHoverTimer();
    this._hoverAnchorStart = -1;
    this._hoverAnchorEnd = -1;
    hidePopoverElement(this.hoverPopover);
  }

  _bindHoverEvents() {
    if (!this.textarea || !this.hoverPopover) return;
    this.textarea.addEventListener('pointermove', (e) => {
      if (e.buttons !== 0 || this._isSuggestOpen() || this._isRenameOpen()) {
        this._hideHoverPopover();
        return;
      }
      const clientX = e.clientX;
      const clientY = e.clientY;
      this._clearHoverTimer();
      this._hoverTimer = setTimeout(() => {
        this._hoverTimer = 0;
        this._evaluateHoverAtPoint(clientX, clientY);
      }, 180);
    });
    for (const ev of ['pointerleave', 'pointerdown', 'keydown', 'blur', 'wheel', 'contextmenu']) {
      this.textarea.addEventListener(ev, () => this._hideHoverPopover(), { passive: true });
    }
  }

  _evaluateHoverAtPoint(clientX, clientY) {
    if (!this.textarea || !this.hoverPopover || !this.isSourceVisible()) return;
    if (
      this._isSuggestOpen() ||
      this._isRenameOpen() ||
      this._isPopoverOpen(this.outlinePopover) ||
      (typeof document !== 'undefined' &&
        (document.querySelector('dialog[open]') ||
          document.querySelector('.proof-popover:popover-open, .settings-popover:popover-open')))
    ) {
      this._hideHoverPopover();
      return;
    }
    const src = this.textarea.value || '';
    if (!src.length) {
      this._hideHoverPopover();
      return;
    }
    const hitOffset = this.offsetFromClientPoint(clientX, clientY);
    const line1 = offsetToLine(this.lineStarts, hitOffset);
    const lineEnd = line1 < this.lineStarts.length ? this.lineStarts[line1] - 1 : src.length;
    if (hitOffset >= lineEnd) {
      this._hideHoverPopover();
      return;
    }
    // Reject hover in the blank right margin past the end of `line1`
    const endAnchor = this._measureCaretViewportAnchor(lineEnd);
    const maxRightPx = endAnchor.x + (this._cachedCharWidth || 10) * 1.5;
    if (clientX > maxRightPx) {
      this._hideHoverPopover();
      return;
    }

    if (
      this._isPopoverOpen(this.hoverPopover) &&
      hitOffset >= this._hoverAnchorStart &&
      hitOffset < this._hoverAnchorEnd
    ) {
      return;
    }

    const info = resolveHoverAtOffset({
      source: src,
      offset: hitOffset,
      filePath: this.filename,
      profile: this.profile,
      forest: this.getForest(),
      spans: this.spans,
      externalTheorems: this.externalTheorems,
      diagnostics: this.diagnostics,
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
    });

    if (!info || (!info.symbol && (!info.diagnostics || info.diagnostics.length === 0))) {
      this._hideHoverPopover();
      return;
    }

    this._hoverAnchorStart = info.range.start;
    this._hoverAnchorEnd = info.range.end;
    this._renderHoverDOM(info);
    this.hoverPopover.scrollTop = 0;
    const { x, y, lineHeight } = this._measureCaretViewportAnchor(info.range.start);
    showAnchoredPopoverAtPoint(this.hoverPopover, this.caretAnchorEl, '--editor-caret-anchor', {
      x,
      y,
      blockSize: lineHeight,
      gap: 5,
      fallbackWidth: 340,
      fallbackHeight: 150,
    });
  }

  _renderHoverDOM(info) {
    if (!this.hoverPopover) return;
    const frag = document.createDocumentFragment();

    if (info.diagnostics?.length > 0) {
      const dList = document.createElement('div');
      dList.className = 'hover-diag-list';
      for (const d of info.diagnostics) {
        const row = document.createElement('div');
        row.className = 'hover-diag-item';
        const badge = document.createElement('span');
        const sev = d.severity === 'error' ? 'error' : (d.severity === 'warning' ? 'warning' : 'info');
        badge.className = `diag-badge sev-${sev}`;
        badge.textContent = sev;
        const txt = document.createElement('span');
        txt.textContent = d.message;
        row.append(badge, txt);
        dList.appendChild(row);
      }
      frag.appendChild(dList);
    }

    if (info.symbol) {
      const sBlock = document.createElement('div');
      sBlock.className = 'hover-sym-block';

      const head = document.createElement('div');
      head.className = 'hover-sym-head';

      const kindPill = document.createElement('span');
      kindPill.className = 'editor-rename-badge';
      kindPill.textContent = info.symbol.badge || 'SYMBOL';
      head.appendChild(kindPill);

      if (info.symbol.verdict) {
        const vPill = document.createElement('span');
        vPill.className = 'hover-verdict-pill';
        vPill.dataset.verdict = info.symbol.verdict;
        vPill.textContent =
          info.symbol.verdict === 'axiomatic' && info.symbol.usedAxioms?.length
            ? `axiomatic (${info.symbol.usedAxioms.join(', ')})`
            : info.symbol.verdict;
        head.appendChild(vPill);
      }

      if (info.symbol.originFile) {
        const loc = document.createElement('span');
        loc.textContent = info.symbol.defLine
          ? `${info.symbol.originFile}:L${info.symbol.defLine}`
          : info.symbol.originFile;
        head.appendChild(loc);
      } else if (info.symbol.defLine > 0) {
        const loc = document.createElement('span');
        loc.textContent = `L${info.symbol.defLine}`;
        head.appendChild(loc);
      }

      const sig = document.createElement('pre');
      sig.className = 'hover-sym-sig';
      const code = document.createElement('code');
      code.textContent = info.symbol.signature || info.symbol.name;
      sig.appendChild(code);

      sBlock.append(head, sig);
      frag.appendChild(sBlock);
    }

    this.hoverPopover.replaceChildren(frag);
  }

  _isPopoverOpen(popEl) {
    return isPopoverElementOpen(popEl);
  }

  _isSuggestOpen() {
    return this._isPopoverOpen(this.suggestPopover);
  }

  _isRenameOpen() {
    return this._isPopoverOpen(this.renamePopover);
  }

  _measureCaretViewportAnchor(offset) {
    if (!this.textarea) return { x: 24, y: 24, lineHeight: 24 };
    const { lineHeight, padTop, padLeft, charWidth } = this._measureMetrics();
    const taRect = this.textarea.getBoundingClientRect();

    let x = 0;
    let y = 0;
    let measuredViaRange = false;

    if (
      this._mirrorTextNode &&
      this._mirrorTextNode.length > 0 &&
      typeof Range === 'function' &&
      offset >= this._winStartOffset &&
      offset <= this._winEndOffset
    ) {
      try {
        const textLen = this._mirrorTextNode.length;
        const clamped = clamp(offset - this._winStartOffset, 0, textLen);
        const rng = new Range();
        rng.setStart(this._mirrorTextNode, clamped);
        rng.setEnd(this._mirrorTextNode, clamped);
        let r = rng.getBoundingClientRect();
        if (r.width === 0 && r.height === 0 && clamped > 0 && this._mirrorTextNode.nodeValue[clamped - 1] !== '\n') {
          rng.setStart(this._mirrorTextNode, clamped - 1);
          rng.setEnd(this._mirrorTextNode, clamped);
          r = rng.getBoundingClientRect();
          if (r.top > 0 || r.left > 0) {
            x = r.right;
            y = r.top;
            measuredViaRange = true;
          }
        } else if (r.top > 0 || r.left > 0) {
          x = r.left;
          y = r.top;
          measuredViaRange = true;
        }
      } catch {
        measuredViaRange = false;
      }
    }

    if (!measuredViaRange) {
      const pos = offsetToLineCol(this.lineStarts, offset);
      x = taRect.left + padLeft + (pos.column - 1) * charWidth - this.textarea.scrollLeft;
      y = taRect.top + padTop + (pos.line - 1) * lineHeight - this.textarea.scrollTop;
    }

    const minAnchorPad = Math.max(2, Math.min(8, Math.round(padLeft)));
    const clampedX = clamp(Math.round(x), Math.round(taRect.left + minAnchorPad), Math.round(taRect.right - 16));
    const clampedY = clamp(Math.round(y), Math.round(taRect.top + 4), Math.round(taRect.bottom - lineHeight));
    return { x: clampedX, y: clampedY, lineHeight };
  }

  _positionIdePopoverAtOffset(popEl, offset, anchorId = '--editor-caret-anchor') {
    if (!popEl || !this.caretAnchorEl) return;
    const { x, y, lineHeight } = this._measureCaretViewportAnchor(offset);
    showAnchoredPopoverAtPoint(popEl, this.caretAnchorEl, anchorId, {
      x,
      y,
      blockSize: lineHeight,
      gap: 4,
      fallbackWidth: 280,
      fallbackHeight: 180,
    });
  }

  _closeSuggestPopover() {
    this._suggestState = null;
    this._suggestIndex = 0;
    this._suggestUserNavigated = false;
    hidePopoverElement(this.suggestPopover);
  }

  _openCompletions({ manual = false } = {}) {
    if (!this.textarea || !this.suggestPopover || !this.suggestListEl) return;
    if (this.textarea.selectionStart !== this.textarea.selectionEnd) {
      this._closeSuggestPopover();
      return;
    }
    const caret = this.textarea.selectionStart ?? 0;
    const result = computeCompletions({
      source: this.textarea.value,
      caretOffset: caret,
      filePath: this.filename,
      profile: this.profile,
      forest: this.getForest(),
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
      manual,
    });

    if (!result || !result.items.length) {
      this._closeSuggestPopover();
      if (manual) {
        this.onIdeStatus('No completions at current cursor position');
      }
      return;
    }

    this._suggestState = result;
    this._suggestIndex = 0;
    this._suggestUserNavigated = false;
    this._renderSuggestListDOM();
    this._positionIdePopoverAtOffset(this.suggestPopover, result.replaceStart);
  }

  _renderSuggestListDOM() {
    if (!this.suggestListEl || !this._suggestState) return;
    const frag = document.createDocumentFragment();
    this._suggestState.items.forEach((item, idx) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'suggest-item';
      btn.tabIndex = -1;
      btn.dataset.suggestIdx = String(idx);
      if (idx === this._suggestIndex) {
        btn.setAttribute('aria-current', 'true');
      }

      const kindEl = document.createElement('span');
      kindEl.className = 'suggest-kind';
      kindEl.dataset.kind = item.kind;
      kindEl.textContent = item.kind;

      const labelEl = document.createElement('span');
      labelEl.className = 'suggest-label';
      if (item.recommended) {
        const star = document.createElement('span');
        star.className = 'suggest-star';
        star.setAttribute('aria-hidden', 'true');
        star.textContent = '★';
        labelEl.appendChild(star);
      }
      labelEl.append(item.label);

      const detailEl = document.createElement('span');
      detailEl.className = 'suggest-detail';
      detailEl.textContent = item.detail || '';

      btn.append(kindEl, labelEl, detailEl);
      frag.appendChild(btn);
    });
    this.suggestListEl.replaceChildren(frag);
  }

  _syncSuggestSelectionDOM() {
    if (!this.suggestListEl) return;
    const rows = this.suggestListEl.querySelectorAll('[data-suggest-idx]');
    rows.forEach((row, idx) => {
      if (idx === this._suggestIndex) {
        row.setAttribute('aria-current', 'true');
        row.scrollIntoView?.({ block: 'nearest' });
      } else {
        row.removeAttribute('aria-current');
      }
    });
  }

  _acceptCompletionItem(item) {
    if (!this.textarea || !this._suggestState || !item) return;
    const { replaceStart } = this._suggestState;
    const liveEnd = Math.max(replaceStart, this.textarea.selectionStart ?? this._suggestState.replaceEnd);
    const insertText = item.insertText;
    const finalStart = typeof item.selectOffsetStart === 'number'
      ? replaceStart + item.selectOffsetStart
      : replaceStart + insertText.length;
    const finalEnd = typeof item.selectOffsetEnd === 'number'
      ? replaceStart + item.selectOffsetEnd
      : finalStart;

    this._closeSuggestPopover();
    this._applyProgrammaticEdit(replaceStart, liveEnd, insertText, finalStart, finalEnd);
  }

  openRenameAtCaret() {
    if (!this.textarea || this.textarea.readOnly || this.textarea.disabled || !this.renamePopover || !this.renameInputEl) return false;
    if (!this.canMutate()) {
      this.onIdeStatus('Wait for the current proof step to finish before renaming');
      return false;
    }
    this._closeSuggestPopover();

    const caret = this.textarea.selectionStart ?? 0;
    const plan = planSymbolRename({
      source: this.textarea.value,
      caretOffset: caret,
      filePath: this.filename,
      profile: this.profile,
      forest: this.getForest(),
      workspaceFiles: this.getWorkspaceFiles(),
      symbolIndex: this.symbolIndex,
    });

    if (!plan.canRename) {
      this.onIdeStatus(plan.reason || 'Symbol at cursor cannot be renamed');
      return false;
    }

    this._activeRenamePlan = plan;
    this._renameOriginCaret = caret;

    if (this.renameBadgeEl) {
      this.renameBadgeEl.textContent = plan.badge;
      this.renameBadgeEl.dataset.scope = plan.scopeKind;
    }

    const primaryCount = plan.primaryFileEdit.ranges.length;
    const crossRefCount = plan.crossFileEdits.reduce((s, f) => s + f.ranges.length, 0);
    const totalFiles = (primaryCount > 0 ? 1 : 0) + plan.crossFileEdits.length;

    if (this.renameMetaEl) {
      if (plan.scopeKind === 'local') {
        this.renameMetaEl.textContent = `in ${plan.enclosingDeclName} · ${primaryCount} ${primaryCount === 1 ? 'ref' : 'refs'}`;
      } else if (totalFiles > 1) {
        const totalRefs = primaryCount + crossRefCount;
        this.renameMetaEl.textContent = `${plan.oldName} · ${totalRefs} refs in ${totalFiles} files`;
      } else {
        this.renameMetaEl.textContent = `${plan.oldName} · ${primaryCount} ${primaryCount === 1 ? 'ref' : 'refs'}`;
      }
    }

    if (this.renameWsRowEl && this.renameWsCheckEl && this.renameWsLabelEl) {
      const invokedFromImporter = plan.scopeKind === 'decl' && plan.definingFilePath !== this.filename;
      if (plan.crossFileEdits.length > 0 && !invokedFromImporter) {
        const otherNames = plan.crossFileEdits
          .slice(0, 2)
          .map((f) => f.filePath.split('/').pop())
          .join(', ');
        const more = plan.crossFileEdits.length > 2 ? ` +${plan.crossFileEdits.length - 2}` : '';
        this.renameWsCheckEl.checked = true;
        this.renameWsCheckEl.disabled = false;
        this.renameWsLabelEl.textContent =
          `Update ${crossRefCount} ${crossRefCount === 1 ? 'ref' : 'refs'} in ${otherNames}${more}`;
        this.renameWsRowEl.hidden = false;
      } else if (invokedFromImporter) {
        const extraImporterCount = Math.max(0, plan.crossFileEdits.length - 1);
        const extraNote = extraImporterCount > 0 ? ` + ${extraImporterCount} more` : '';
        this.renameWsCheckEl.checked = true;
        this.renameWsCheckEl.disabled = true;
        this.renameWsLabelEl.textContent =
          `Updates definition in ${plan.definingFilePath}${extraNote} (${crossRefCount} ${crossRefCount === 1 ? 'ref' : 'refs'})`;
        this.renameWsRowEl.hidden = false;
      } else {
        this.renameWsCheckEl.checked = true;
        this.renameWsCheckEl.disabled = false;
        this.renameWsRowEl.hidden = true;
      }
    }

    this.renameInputEl.value = plan.oldName;
    this._refreshRenameValidationUI();
    this._renderOccurrenceHighlights();
    this._positionIdePopoverAtOffset(this.renamePopover, plan.activeTokenRange.start);

    this.renameInputEl.focus({ preventScroll: true });
    this.renameInputEl.select();
    return true;
  }

  _refreshRenameValidationUI() {
    if (!this._activeRenamePlan || !this.renameInputEl) return { valid: false };
    const check = validateRenameTarget(this._activeRenamePlan, this.renameInputEl.value);
    if (this.renameFeedbackEl) {
      if (check.error) {
        this.renameFeedbackEl.textContent = check.error;
        this.renameFeedbackEl.dataset.tone = 'error';
        this.renameFeedbackEl.hidden = false;
        this.renameInputEl.setAttribute('aria-invalid', 'true');
      } else if (check.warning) {
        this.renameFeedbackEl.textContent = check.warning;
        this.renameFeedbackEl.dataset.tone = 'warning';
        this.renameFeedbackEl.hidden = false;
        this.renameInputEl.removeAttribute('aria-invalid');
      } else {
        this.renameFeedbackEl.textContent = '';
        this.renameFeedbackEl.hidden = true;
        this.renameInputEl.removeAttribute('aria-invalid');
      }
    }
    if (this.renameSubmitBtn) {
      const canSubmit = check.valid || Boolean(check.allowWithWarning);
      this.renameSubmitBtn.disabled = !canSubmit || this._renameSubmitting;
    }
    return check;
  }

  _closeRenamePopover({ restoreFocus = false } = {}) {
    this._activeRenamePlan = null;
    hidePopoverElement(this.renamePopover);
    this._renderOccurrenceHighlights();
    if (restoreFocus && this.textarea) {
      this.textarea.focus({ preventScroll: true });
    }
  }

  async _submitRename() {
    if (!this._activeRenamePlan || !this.renameInputEl || this._renameSubmitting) return;
    if (!this.canMutate()) {
      this.onIdeStatus('Wait for the current proof step to finish before renaming');
      return;
    }
    const plan = this._activeRenamePlan;
    const rawNewName = this.renameInputEl.value.trim();
    if (rawNewName === plan.oldName) {
      this._closeRenamePopover({ restoreFocus: true });
      return;
    }
    const check = validateRenameTarget(plan, rawNewName);
    if (!check.valid && !check.allowWithWarning) {
      this._refreshRenameValidationUI();
      return;
    }

    const includeCrossFile =
      plan.definingFilePath !== this.filename ||
      Boolean(!this.renameWsCheckEl || this.renameWsCheckEl.checked);

    const edits = buildRenameEdits(plan, rawNewName, {
      includeCrossFile,
      caretOffset: this._renameOriginCaret,
    });

    if (!edits.fileEdits.length) {
      this._closeRenamePopover({ restoreFocus: true });
      return;
    }

    const hasCrossFileEdits = edits.fileEdits.some((f) => !f.isActive);
    this._renameSubmitting = true;
    if (this.renameSubmitBtn) this.renameSubmitBtn.disabled = true;

    try {
      this._closeRenamePopover({ restoreFocus: true });
      if (edits.activeReplacement.changed) {
        if (hasCrossFileEdits) {
          // Cross-file rename uses atomic multi-file workspace Undo rather than single-textarea Undo
          const prevTop = this.textarea.scrollTop;
          const prevLeft = this.textarea.scrollLeft;
          this.textarea.value = edits.activeReplacement.nextSource;
          this.textarea.setSelectionRange(
            edits.activeReplacement.nextCaretOffset,
            edits.activeReplacement.nextCaretOffset,
          );
          this.textarea.scrollTop = prevTop;
          this.textarea.scrollLeft = prevLeft;
          this._suppressNextAutoSuggest = true;
          this._handleLiveInput();
          this._suppressNextAutoSuggest = false;
          this.onSourceEdited(this.textarea.value);
        } else {
          this._applyProgrammaticEdit(
            edits.activeReplacement.replaceStart,
            edits.activeReplacement.replaceEnd,
            edits.activeReplacement.insertText,
            edits.activeReplacement.nextCaretOffset,
            edits.activeReplacement.nextCaretOffset,
          );
        }
      }
      await this.onRenameSymbol(edits);
    } finally {
      this._renameSubmitting = false;
    }
  }
}
