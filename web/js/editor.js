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
  computeSmartBracketEdit,
  computeSmartBackspaceEdit,
  computeSmartEnterEdit,
} from './ide.js';
import { clamp } from './math.js';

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
  'pf-diag-warning',
  'pf-diag-error',
];

const SUPPORTS_CUSTOM_HIGHLIGHTS =
  typeof CSS !== 'undefined' &&
  Boolean(CSS.highlights) &&
  typeof Highlight === 'function';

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
    this._cachedPadTop = 12;
    this._cachedPadLeft = 14;
    this._cachedCharWidth = 9.6;

    this._suggestState = null;
    this._suggestIndex = 0;
    this._suggestUserNavigated = false;
    this._suppressNextAutoSuggest = false;
    this._activeRenamePlan = null;
    this._renameOriginCaret = 0;
    this._renameSubmitting = false;
    this._lastFallbackOccSig = '';
    this._lastTokenizedSrc = null;
    this._lastTokenizedProfileId = '';
    this._lastTokens = [];
    this._gutterStructureDirty = true;
    this._renderedGutterLineCount = 0;
    this._renderedGutterActiveLine = 0;
    this._renderedGutterSpanRange = null;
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
    this._applyingProgrammaticScroll = false;

    this._initDOM();
    this._bindEvents();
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
  }

  _measureMetrics() {
    if (!this.textarea || typeof getComputedStyle !== 'function') {
      return { lineHeight: 24, padTop: 12, padLeft: 14, charWidth: 9.6 };
    }
    const cs = getComputedStyle(this.textarea);
    const lh = parseFloat(cs.lineHeight) || 24;
    const pt = parseFloat(cs.paddingTop) || 12;
    const pl = parseFloat(cs.paddingLeft) || 14;
    const fs = parseFloat(cs.fontSize) || 16;
    this._cachedLineHeight = lh;
    this._cachedPadTop = pt;
    this._cachedPadLeft = pl;
    this._cachedCharWidth = fs * 0.6;
    return { lineHeight: lh, padTop: pt, padLeft: pl, charWidth: this._cachedCharWidth };
  }

  _bindEvents() {
    if (!this.textarea) return;

    this.textarea.addEventListener('scroll', () => {
      if (!this._applyingProgrammaticScroll && this._scrollAnimRafId) {
        this._cancelScrollAnim();
      }
      this.syncScroll();
      if (this._isSuggestOpen()) {
        this._closeSuggestPopover();
      }
      if (this._isRenameOpen() && this._activeRenamePlan) {
        this._positionIdePopoverAtOffset(this.renamePopover, this._activeRenamePlan.activeTokenRange.start);
      }
    }, { passive: true });

    this.textarea.addEventListener('wheel', () => {
      this._cancelScrollAnim();
    }, { passive: true });

    this.textarea.addEventListener('input', (e) => {
      this._handleLiveInput(e);
      this.onSourceEdited(this.textarea.value);
    });

    this.textarea.addEventListener('blur', () => {
      if (this._isSuggestOpen()) {
        this._closeSuggestPopover();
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
      if (e?.type === 'click' && (e.metaKey || e.ctrlKey)) {
        if (this._triggerDefinitionJumpAtCaret()) {
          e.preventDefault();
          return;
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
    this.textarea.addEventListener('pointerdown', () => {
      this._cancelScrollAnim();
      this._pointerDownInTextarea = true;
    });
    window.addEventListener('pointerup', clearPointerFlag);
    window.addEventListener('pointercancel', clearPointerFlag);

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

    // Outline popover item selection & fallback anchor positioning
    this.outlinePopover?.addEventListener('toggle', (e) => {
      if (e.newState === 'open') {
        this._flushOutlineListDOM();
        positionDropdownPopoverFallback(this.outlineBtn, this.outlinePopover, {
          align: 'start',
          placement: 'below',
          gap: 6,
          fallbackWidth: 260,
        });
      }
    });

    this.outlineListEl?.addEventListener('click', (e) => {
      const btn = e.target.closest('[data-outline-tree]');
      if (!btn) return;
      const treeId = btn.dataset.outlineTree;
      const startLine = Number(btn.dataset.outlineLine) || 1;
      this._closeOutlinePopover();
      this.setFocusedContext({ treeId, sourceLine: startLine, scroll: true });
      this.focusLineColumn(startLine, 1, { scroll: false, focusTextarea: false });
      this.onSelectTree(treeId, { panCanvas: true });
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

  setForest(forest, { filename = '' } = {}) {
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
    if (this._activeRenamePlan && (nextFile !== prevFile || sourceChanged)) {
      this._closeRenamePopover({ restoreFocus: false });
    }
    this.diagnostics = Array.isArray(forest?.diagnostics) ? forest.diagnostics : [];
    this.externalTheorems = Array.isArray(forest?.externalTheorems) ? forest.externalTheorems : [];

    // Build canonical theorem spans from elaborated DerivationTrees (or shared IDE declaration scanner)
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
    this._prevLineCount = src.split('\n').length;
    this._issueCursor = -1;
    this._closeSuggestPopover();
    this.refreshAll();
  }

  refreshImports() {
    const src = this.textarea?.value || '';
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._gutterStructureDirty = true;
    this._highlightsNeedRefresh = true;
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._renderSyntaxAndDiagnostics();
    this._renderGutter();
  }

  _handleLiveInput(e = null) {
    const src = this.textarea?.value || '';
    const newLineStarts = buildLineStartOffsets(src);
    const newCount = newLineStarts.length;
    const delta = newCount - this._prevLineCount;

    if (this.spans.length > 0) {
      const scanned = scanProofDeclarations(src, {
        filePath: this.filename,
        profile: this.profile,
        symbolIndex: this.symbolIndex,
        allDeclarations: true,
      });
      const usedIndices = new Set();

      const caret = this.textarea?.selectionStart ?? 0;
      const editLine = offsetToLineCol(newLineStarts, caret).line - Math.max(0, delta);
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

    this._prevLineCount = newCount;
    if (this._activeRenamePlan) {
      this._closeRenamePopover({ restoreFocus: false });
    }
    this.refreshAll(newLineStarts);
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

  refreshAll(precomputedLineStarts = null) {
    const src = this.textarea?.value || '';
    this.lineStarts = precomputedLineStarts || buildLineStartOffsets(src);
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._gutterStructureDirty = true;
    this._outlineListDirty = true;
    this._highlightsNeedRefresh = true;
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._measureMetrics();
    this._renderSyntaxAndDiagnostics();
    this._renderGutter();
    this._renderBands();
    this._renderOutlineUI();
    this._renderIssueStepperUI();
    this.syncScroll();
  }

  refreshMetrics() {
    if (!this.isSourceVisible()) {
      this._wasHiddenWhileRendered = true;
      return;
    }
    this._measureMetrics();
    this._renderBands({ instant: true });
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

    if (this._highlightsNeedRefresh || this._wasHiddenWhileRendered) {
      if (SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre && typeof document !== 'undefined') {
        this._mirrorTextNode = document.createTextNode('');
        this.highlightPre.replaceChildren(this._mirrorTextNode);
      }
      this._renderSyntaxAndDiagnostics();
      this._wasHiddenWhileRendered = false;
    }
    this._syncGutterFocus();
    this._renderBands({ instant: true });
    this._renderOutlineUI();
    this._renderIssueStepperUI();
    if (this._deferredFocusScroll) {
      this._deferredFocusScroll = false;
      this._scrollSpanOrLineIntoView(this._getActiveSpan(), this.activeSourceLine, { instant: true });
    }
    this.syncScroll();

    if (typeof requestAnimationFrame === 'function') {
      if (this._layoutRafId && typeof cancelAnimationFrame === 'function') {
        cancelAnimationFrame(this._layoutRafId);
      }
      this._layoutRafId = requestAnimationFrame(() => {
        this._layoutRafId = 0;
        const { lineHeight, padTop } = this._measureMetrics();
        if (lineHeight !== prevLh || padTop !== prevPt) {
          this._renderBands({ instant: true });
        }
        this.syncScroll();
        if (this._isRenameOpen() && this._activeRenamePlan) {
          this._positionIdePopoverAtOffset(this.renamePopover, this._activeRenamePlan.activeTokenRange.start);
        }
      });
    }
  }

  syncScroll() {
    if (!this.textarea) return;
    const st = this.textarea.scrollTop;
    const sl = this.textarea.scrollLeft;
    if (this._gutterTrack) {
      this._gutterTrack.style.transform = `translateY(${-st}px)`;
    }
    if (this.highlightPre) {
      this.highlightPre.style.transform = `translate(${-sl}px, ${-st}px)`;
    }
    if (this.bandLayer) {
      this.bandLayer.style.transform = `translateY(${-st}px)`;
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
      this._deferredFocusScroll = false;
      this._scrollSpanOrLineIntoView(this._getActiveSpan(), this.activeSourceLine);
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
    this._applyingProgrammaticScroll = true;
    this.textarea.scrollTop = nextTop;
    this._applyingProgrammaticScroll = false;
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

  _triggerDefinitionJumpAtCaret() {
    if (!this.textarea) return false;
    const caret = this.textarea.selectionStart ?? 0;
    const pos = offsetToLineCol(this.lineStarts, caret);

    const imp =
      this.resolvedImports.find(
        (it) => it.resolvedPath && caret >= it.startOffset && caret <= it.endOffset,
      ) || this.resolvedImports.find((it) => it.line === pos.line && it.resolvedPath);
    if (imp) {
      this.onOpenImportPath(imp.resolvedPath);
      return true;
    }

    const symRef = this._resolveSymbolAtOffset(this.textarea.value, caret);
    if (symRef) {
      this.onJumpTheoremRef(symRef);
      return true;
    }
    return false;
  }

  _resolveSymbolAtOffset(src, caret) {
    if (!src) return null;
    const isIdChar = (ch) => Boolean(ch && /[A-Za-z0-9_'.?₀-₉α-ωΑ-Ω]/.test(ch));
    let left = caret;
    if (left > 0 && !isIdChar(src[left]) && isIdChar(src[left - 1])) {
      left--;
    }
    if (!isIdChar(src[left])) return null;

    while (left > 0 && isIdChar(src[left - 1])) left--;
    let right = left;
    while (right < src.length && isIdChar(src[right])) right++;

    const rawSym = src.slice(left, right).replace(/^\.+|\.+$/g, '');
    if (!rawSym) return null;

    // 1. Cross-file imported workspace theorem
    for (const ext of this.externalTheorems) {
      if (matchesTheoremName(ext.name, rawSym) || (ext.shortName && ext.shortName === rawSym)) {
        return {
          name: ext.name,
          filePath: ext.filePath,
          treeId: '',
          startLine: ext.startLine || 1,
        };
      }
    }

    // 2. Same-file theorem declaration
    for (const sp of this.spans) {
      if (matchesTheoremName(sp.name, rawSym)) {
        return {
          name: sp.name,
          filePath: '',
          treeId: sp.id,
          startLine: sp.startLine || 1,
        };
      }
    }

    // 3. Same-file or imported workspace `def` / `inductive` / constructor declaration
    const shortRaw = rawSym.includes('.') ? rawSym.slice(rawSym.lastIndexOf('.') + 1) : rawSym;
    const analysis = this.symbolIndex.getFileAnalysis(this.filename, src, this.profile);
    const localDecl = analysis.declarations.find((d) => d.shortName === shortRaw);
    if (localDecl) {
      return {
        name: localDecl.shortName,
        filePath: '',
        treeId: '',
        startLine: localDecl.startLine || 1,
      };
    }
    const wsFiles = this.getWorkspaceFiles();
    if (wsFiles) {
      for (const impA of this.symbolIndex.getImportedAnalyses(this.filename, src, wsFiles, this.profile)) {
        const impDecl = impA.declarations.find((d) => !d.isPrivate && d.shortName === shortRaw);
        if (impDecl) {
          return {
            name: impDecl.shortName,
            filePath: impA.filePath,
            treeId: '',
            startLine: impDecl.startLine || 1,
          };
        }
      }
    }
    return null;
  }

  _collectExternalSymbolRanges(src, tokens) {
    const out = [];
    if (!this.externalTheorems?.length || !src.length) return out;

    const names = new Set();
    for (const ext of this.externalTheorems) {
      if (ext.name) names.add(ext.name);
      if (ext.shortName) names.add(ext.shortName);
    }
    if (!names.size) return out;

    // Mask comments & strings so we only underline real code references
    const skipIntervals = tokens.filter((t) => t.kind === 'comment' || t.kind === 'string' || t.kind === 'decl-name');
    let skipIdx = 0;

    const re = /[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'.?₀-₉α-ωΑ-Ω]*/g;
    let m;
    while ((m = re.exec(src)) !== null) {
      const start = m.index;
      const end = start + m[0].length;
      while (skipIdx < skipIntervals.length && skipIntervals[skipIdx].end <= start) {
        skipIdx++;
      }
      if (skipIdx < skipIntervals.length && skipIntervals[skipIdx].start < end) {
        continue;
      }
      if (names.has(m[0])) {
        out.push({ start, end });
      }
    }
    return out;
  }

  _computeDiagByteRanges(src) {
    const ranges = [];
    if (!this.diagnostics?.length || !src.length) return ranges;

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
    return ranges;
  }

  _renderSyntaxAndDiagnostics() {
    if (!this.highlightPre) return;
    this._highlightsNeedRefresh = false;
    const src = this.textarea?.value || '';
    const mirrorText = src.endsWith('\n') ? `${src} ` : src;
    const tokens = this._getTokens(src);
    const diagRanges = this._computeDiagByteRanges(src);
    const importLinks = this.resolvedImports.filter((imp) => Boolean(imp.resolvedPath));

    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this._mirrorTextNode) {
      this._mirrorTextNode.nodeValue = mirrorText;
      const textLen = mirrorText.length;

      for (const name of HIGHLIGHT_NAMES) {
        CSS.highlights.delete(name);
      }

      if (!textLen) return;

      const buckets = new Map();
      const pushRange = (bucketKey, s, e) => {
        const clampedStart = Math.max(0, Math.min(textLen, s));
        const clampedEnd = Math.max(clampedStart, Math.min(textLen, e));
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

      for (const tok of tokens) {
        pushRange(`pf-syn-${tok.kind}`, tok.start, tok.end);
      }
      for (const imp of importLinks) {
        pushRange('pf-syn-import-link', imp.startOffset, imp.endOffset);
      }
      for (const extRange of this._collectExternalSymbolRanges(src, tokens)) {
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

    // Fallback for browsers without CSS.highlights: build safe DOM spans/marks using textContent
    this.highlightPre.textContent = '';
    if (!mirrorText.length) return;

    const extRanges = this._collectExternalSymbolRanges(src, tokens);
    const { occRanges, occKind } = this._computeActiveOccurrenceRanges(src);
    this._lastFallbackOccSig = `${occKind}:${occRanges.map((r) => `${r.start}-${r.end}`).join(',')}`;
    const boundaries = new Set([0, mirrorText.length]);
    const addSpan = (s, e) => {
      boundaries.add(clamp(s, 0, mirrorText.length));
      boundaries.add(clamp(e, 0, mirrorText.length));
    };
    for (const tok of tokens) addSpan(tok.start, tok.end);
    for (const imp of importLinks) addSpan(imp.startOffset, imp.endOffset);
    for (const ext of extRanges) addSpan(ext.start, ext.end);
    for (const occ of occRanges) addSpan(occ.start, occ.end);
    for (const dr of diagRanges) addSpan(dr.start, dr.end);

    const sortedBounds = [...boundaries].sort((a, b) => a - b);
    const frag = document.createDocumentFragment();
    let tokIdx = 0;

    for (let b = 0; b < sortedBounds.length - 1; b++) {
      const segStart = sortedBounds[b];
      const segEnd = sortedBounds[b + 1];
      if (segEnd <= segStart) continue;

      while (tokIdx < tokens.length && tokens[tokIdx].end <= segStart) tokIdx++;
      const tok = tokIdx < tokens.length && tokens[tokIdx].start < segEnd && tokens[tokIdx].end > segStart
        ? tokens[tokIdx]
        : null;
      const isLink =
        importLinks.some((imp) => imp.startOffset < segEnd && imp.endOffset > segStart) ||
        extRanges.some((ext) => ext.start < segEnd && ext.end > segStart);
      const isOcc = occRanges.some((occ) => occ.start < segEnd && occ.end > segStart);
      let diagSev = '';
      for (const dr of diagRanges) {
        if (dr.start < segEnd && dr.end > segStart) {
          if (dr.severity === 'error') {
            diagSev = 'error';
            break;
          }
          diagSev = 'warning';
        }
      }

      const textSlice = mirrorText.slice(segStart, segEnd);
      if (!tok && !isLink && !isOcc && !diagSev) {
        frag.append(textSlice);
        continue;
      }
      const el = (tok?.kind === 'hole' || isOcc) ? document.createElement('mark') : document.createElement('span');
      const classes = [];
      if (tok) classes.push(`syn-${tok.kind}`);
      if (isLink) classes.push('syn-import-link');
      if (isOcc) classes.push(occKind === 'rename' ? 'syn-rename-target' : 'syn-occurrence');
      if (diagSev === 'error') classes.push('diag-squiggle-err');
      else if (diagSev === 'warning') classes.push('diag-squiggle-warn');
      el.className = classes.join(' ');
      el.textContent = textSlice;
      frag.appendChild(el);
    }
    this.highlightPre.appendChild(frag);
  }

  _renderBands({ instant = false } = {}) {
    const { lineHeight, padTop } = this._cachedLineHeight
      ? { lineHeight: this._cachedLineHeight, padTop: this._cachedPadTop }
      : this._measureMetrics();
    const snapNow = instant || this._bandInstantOnce;
    this._bandInstantOnce = false;

    const activeSpan = this._getActiveSpan();
    if (this.thmBandEl) {
      if (activeSpan) {
        const wasHidden = this.thmBandEl.hidden;
        const top = (activeSpan.startLine - 1) * lineHeight + padTop;
        const height = Math.max(1, activeSpan.endLine - activeSpan.startLine + 1) * lineHeight;
        this.thmBandEl.classList.toggle('is-band-animated', !snapNow && !wasHidden);
        this.thmBandEl.style.transform = `translate3d(0, ${top}px, 0)`;
        this.thmBandEl.style.height = `${height}px`;
        this.thmBandEl.dataset.tone = activeSpan.tone || 'proven';
        this.thmBandEl.hidden = false;
      } else {
        this.thmBandEl.hidden = true;
        this.thmBandEl.classList.remove('is-band-animated');
      }
    }

    if (this.lineBandEl) {
      const totalLines = this.lineStarts.length;
      if (this.activeSourceLine >= 1 && this.activeSourceLine <= totalLines) {
        const wasHidden = this.lineBandEl.hidden;
        const top = (this.activeSourceLine - 1) * lineHeight + padTop;
        this.lineBandEl.classList.toggle('is-band-animated', !snapNow && !wasHidden);
        this.lineBandEl.style.transform = `translate3d(0, ${top}px, 0)`;
        this.lineBandEl.style.height = `${lineHeight}px`;
        this.lineBandEl.hidden = false;
      } else {
        this.lineBandEl.hidden = true;
        this.lineBandEl.classList.remove('is-band-animated');
      }
    }
  }

  _syncGutterFocus() {
    if (!this.gutterEl || !this.isSourceVisible()) return;
    const target = this._gutterTrack || this.gutterEl;
    const totalLines = Math.max(1, this.lineStarts.length);
    if (
      this._gutterStructureDirty ||
      this._renderedGutterLineCount !== totalLines ||
      target.children.length !== totalLines
    ) {
      this._renderGutter();
      return;
    }

    const rows = target.children;
    if (this._renderedGutterActiveLine !== this.activeSourceLine) {
      if (this._renderedGutterActiveLine >= 1 && this._renderedGutterActiveLine <= totalLines) {
        rows[this._renderedGutterActiveLine - 1]?.classList.remove('is-active');
      }
      if (this.activeSourceLine >= 1 && this.activeSourceLine <= totalLines) {
        rows[this.activeSourceLine - 1]?.classList.add('is-active');
      }
      this._renderedGutterActiveLine = this.activeSourceLine;
    }

    const activeSpan = this._getActiveSpan();
    const prevSpan = this._renderedGutterSpanRange;
    const nextId = activeSpan ? activeSpan.id : '';
    const prevId = prevSpan ? prevSpan.id : '';

    if (
      nextId !== prevId ||
      (activeSpan && prevSpan && (activeSpan.startLine !== prevSpan.startLine || activeSpan.endLine !== prevSpan.endLine))
    ) {
      if (prevSpan) {
        const endPrev = Math.min(totalLines, prevSpan.endLine);
        for (let ln = Math.max(1, prevSpan.startLine); ln <= endPrev; ln++) {
          const r = rows[ln - 1];
          if (r) {
            r.classList.remove('in-focused-span');
            r.classList.add('in-idle-span');
          }
        }
      }
      if (activeSpan) {
        const endNext = Math.min(totalLines, activeSpan.endLine);
        for (let ln = Math.max(1, activeSpan.startLine); ln <= endNext; ln++) {
          const r = rows[ln - 1];
          if (r) {
            r.classList.remove('in-idle-span');
            r.classList.add('in-focused-span');
          }
        }
      }
      this._renderedGutterSpanRange = activeSpan
        ? { id: activeSpan.id, startLine: activeSpan.startLine, endLine: activeSpan.endLine }
        : null;
    }
  }

  _renderGutter() {
    if (!this.gutterEl) return;
    if (!this.isSourceVisible()) {
      this._gutterStructureDirty = true;
      return;
    }
    const totalLines = Math.max(1, this.lineStarts.length);
    const activeSpan = this._getActiveSpan();

    const diagSevByLine = new Map();
    for (const d of this.diagnostics) {
      if (!d.line) continue;
      if (d.severity === 'error') {
        diagSevByLine.set(d.line, 'error');
      } else if (d.severity === 'warning' && diagSevByLine.get(d.line) !== 'error') {
        diagSevByLine.set(d.line, 'warning');
      }
    }

    const importByLine = new Map();
    for (const imp of this.resolvedImports) {
      if (imp.resolvedPath && !importByLine.has(imp.line)) {
        importByLine.set(imp.line, imp);
      }
    }

    // Map unselected theorem spans subtly as well so all theorem boundaries are legible in the gutter
    const spanByLine = new Array(totalLines + 1);
    for (const sp of this.spans) {
      for (let ln = sp.startLine; ln <= Math.min(totalLines, sp.endLine); ln++) {
        spanByLine[ln] = sp;
      }
    }

    const modKey = detectApplePlatform() ? '⌘' : 'Ctrl';
    const frag = document.createDocumentFragment();
    for (let i = 1; i <= totalLines; i++) {
      const row = document.createElement('div');
      let cls = 'gutter-line';
      const sp = spanByLine[i];
      if (sp) {
        const isFocused = activeSpan && sp.id === activeSpan.id;
        cls += isFocused ? ' in-focused-span' : ' in-idle-span';
        if (i === sp.startLine) cls += ' is-span-start';
        if (i === sp.endLine) cls += ' is-span-end';
        row.dataset.spanTone = sp.tone;
      }
      if (i === this.activeSourceLine) cls += ' is-active';
      const sev = diagSevByLine.get(i);
      if (sev === 'error') cls += ' has-error';
      else if (sev === 'warning') cls += ' has-warning';

      row.className = cls;
      row.dataset.line = String(i);

      const imp = importByLine.get(i);
      if (imp) {
        const impBtn = document.createElement('button');
        impBtn.type = 'button';
        impBtn.className = 'gutter-import-btn';
        impBtn.dataset.openImport = imp.resolvedPath;
        impBtn.setAttribute('aria-label', `Open imported file ${imp.resolvedPath}`);
        impBtn.title = `Open ${imp.resolvedPath} (${modKey}+Click import)`;
        impBtn.textContent = '↗';
        row.appendChild(impBtn);
      }

      const numSpan = document.createElement('span');
      numSpan.className = 'gutter-num';
      numSpan.setAttribute('aria-hidden', 'true');
      numSpan.textContent = String(i);
      row.appendChild(numSpan);

      frag.appendChild(row);
    }

    const target = this._gutterTrack || this.gutterEl;
    target.replaceChildren(frag);
    if (this._gutterTrack) {
      this._gutterTrack.style.transform = `translateY(${-(this.textarea?.scrollTop || 0)}px)`;
    }
    this._gutterStructureDirty = false;
    this._renderedGutterLineCount = totalLines;
    this._renderedGutterActiveLine = this.activeSourceLine;
    this._renderedGutterSpanRange = activeSpan
      ? { id: activeSpan.id, startLine: activeSpan.startLine, endLine: activeSpan.endLine }
      : null;
  }

  _flushOutlineListDOM() {
    if (!this.outlineListEl) return;
    const activeSpan = this._getActiveSpan();
    const activeId = activeSpan ? activeSpan.id : '';

    if (!this._outlineListDirty) {
      if (this._renderedOutlineActiveId !== activeId) {
        const items = this.outlineListEl.children;
        for (let i = 0; i < items.length; i++) {
          const btn = items[i];
          if (btn.dataset.outlineTree === activeId && activeId) {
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
    for (const sp of this.spans) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'outline-pop-item';
      btn.dataset.outlineTree = sp.id;
      btn.dataset.outlineLine = String(sp.startLine);
      if (activeId && sp.id === activeId) {
        btn.setAttribute('aria-current', 'true');
      }

      const left = document.createElement('span');
      left.className = 'outline-item-main';

      const dot = document.createElement('span');
      dot.className = 'outline-status-dot';
      dot.dataset.tone = sp.tone;
      dot.setAttribute('aria-hidden', 'true');

      const name = document.createElement('span');
      name.className = 'outline-item-name';
      name.textContent = sp.name;

      left.append(dot, name);

      const range = document.createElement('span');
      range.className = 'outline-item-range';
      range.textContent = sp.startLine === sp.endLine
        ? `L${sp.startLine}`
        : `L${sp.startLine}–${sp.endLine}`;

      btn.append(left, range);
      frag.appendChild(btn);
    }
    this.outlineListEl.replaceChildren(frag);
    this._outlineListDirty = false;
    this._renderedOutlineActiveId = activeId;
  }

  _renderOutlineUI() {
    if (!this.outlineBtn) return;
    const count = this.spans.length;
    if (count === 0) {
      this.outlineBtn.hidden = true;
      return;
    }
    this.outlineBtn.hidden = false;

    const activeSpan = this._getActiveSpan();
    if (this.outlineDotEl) {
      this.outlineDotEl.dataset.tone = activeSpan ? activeSpan.tone : 'idle';
    }
    if (this.outlineLabelEl) {
      this.outlineLabelEl.textContent = activeSpan
        ? `${activeSpan.name}`
        : `${count} ${count === 1 ? 'theorem' : 'theorems'}`;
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
    if (!this.textarea || typeof document === 'undefined' || document.activeElement !== this.textarea) {
      return { occKind: 'occurrence', occRanges: [] };
    }
    const selStart = this.textarea.selectionStart ?? 0;
    const selEnd = this.textarea.selectionEnd ?? selStart;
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
    return { occKind: 'occurrence', occRanges };
  }

  _renderOccurrenceHighlights(src = this.textarea?.value || '') {
    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this._mirrorTextNode) {
      CSS.highlights.delete('pf-syn-occurrence');
      CSS.highlights.delete('pf-syn-rename-target');
      const textLen = this._mirrorTextNode.length;
      if (!textLen) return;
      const { occKind, occRanges } = this._computeActiveOccurrenceRanges(src);
      if (!occRanges.length) return;
      const domRanges = [];
      for (const r of occRanges) {
        const s = Math.max(0, Math.min(textLen, r.start));
        const e = Math.max(s, Math.min(textLen, r.end));
        if (e <= s) continue;
        const rng = new Range();
        rng.setStart(this._mirrorTextNode, s);
        rng.setEnd(this._mirrorTextNode, e);
        domRanges.push(rng);
      }
      if (!domRanges.length) return;
      const hl = new Highlight(...domRanges);
      hl.priority = occKind === 'rename' ? 2 : 1;
      CSS.highlights.set(occKind === 'rename' ? 'pf-syn-rename-target' : 'pf-syn-occurrence', hl);
      return;
    }

    if (!SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre) {
      const { occKind, occRanges } = this._computeActiveOccurrenceRanges(src);
      const nextSig = `${occKind}:${occRanges.map((r) => `${r.start}-${r.end}`).join(',')}`;
      if (nextSig !== this._lastFallbackOccSig) {
        this._renderSyntaxAndDiagnostics();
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
      });
    }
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

    if (this._mirrorTextNode && this._mirrorTextNode.length > 0 && typeof Range === 'function') {
      try {
        const textLen = this._mirrorTextNode.length;
        const clamped = clamp(offset, 0, textLen);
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

    const clampedX = clamp(Math.round(x), Math.round(taRect.left + 8), Math.round(taRect.right - 16));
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
