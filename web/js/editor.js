// Proof Forest — Kernel-Agnostic SourceStudio Controller
// Provides zero-dependency syntax highlighting (CSS Custom Highlight API with DOM fallback),
// focused theorem range brackets & background spotlight, inline diagnostic squiggles,
// theorem outline & open-goal/issue navigation, local `import` jump, and math `\` input.

import {
  resolveLanguageProfile,
  toggleSourceComments,
  expandSelectionToLines,
  matchesTheoremName,
  LEAN4_ABBREVIATIONS,
} from './languages/index.js';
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
  'pf-diag-warning',
  'pf-diag-error',
];

const SUPPORTS_CUSTOM_HIGHLIGHTS =
  typeof CSS !== 'undefined' &&
  Boolean(CSS.highlights) &&
  typeof Highlight === 'function';

function buildLineStartOffsets(text) {
  const starts = [0];
  for (let i = 0; i < text.length; i++) {
    if (text.charCodeAt(i) === 10) {
      starts.push(i + 1);
    }
  }
  return starts;
}

function lineColToOffset(lineStarts, textLen, line1, col1) {
  const lineIdx = clamp((line1 || 1) - 1, 0, lineStarts.length - 1);
  const lineStart = lineStarts[lineIdx];
  const lineEnd = lineIdx + 1 < lineStarts.length ? lineStarts[lineIdx + 1] - 1 : textLen;
  const colOffset = Math.max(0, (col1 || 1) - 1);
  return Math.min(lineEnd, lineStart + colOffset);
}

function offsetToLineCol(lineStarts, offset) {
  let lo = 0;
  let hi = lineStarts.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (lineStarts[mid] <= offset) lo = mid + 1;
    else hi = mid - 1;
  }
  const lineIdx = Math.max(0, hi);
  return {
    line: lineIdx + 1,
    column: offset - lineStarts[lineIdx] + 1,
  };
}

/**
 * Replaces `[replaceStart, replaceEnd]` inside an `<input>` or `<textarea>` while preserving
 * the browser's native Undo/Redo stack (`Cmd/Ctrl + Z`), falling back cleanly to `setRangeText`.
 */
export function replaceControlRangeUndoable(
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

export function detectApplePlatform(nav = globalThis.navigator) {
  const platform = nav?.userAgentData?.platform || nav?.platform || nav?.userAgent || '';
  return /Mac|iPhone|iPad|iPod/i.test(platform);
}

export function formatPlatformShortcuts(isApple = detectApplePlatform()) {
  return {
    isApple,
    mod: isApple ? '⌘' : 'Ctrl+',
    modKey: isApple ? '⌘' : 'Ctrl',
    modShift: isApple ? '⌘⇧' : 'Ctrl+Shift+',
    altKey: isApple ? '⌥' : 'Alt',
    shiftPrefix: isApple ? '⇧' : 'Shift+',
  };
}

export function recordCompositionEnd(target, timeStamp) {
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
export function isRegionalBackslashKeyEvent(e) {
  if (!e || isImeComposingEvent(e)) return false;
  if (e.metaKey || e.ctrlKey || e.altKey) return false;
  return e.key === '\u00a5' || e.key === '\u20a9';
}

function isSinglePrintableAscii(key) {
  return typeof key === 'string' && key.length === 1 && /^[\x20-\x7e]$/.test(key);
}

export function isCommentToggleShortcut(e) {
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
    const m = /\\([A-Za-z.<>-]{1,14})$/.exec(before);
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
    getWorkspacePathSet,
    onSourceEdited,
    onCursorNavigate,
    onSelectTree,
    onOpenImportPath,
    onJumpTheoremRef,
    onJumpDiagnostic,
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

    this.getWorkspacePathSet = getWorkspacePathSet || (() => new Set());
    this.onSourceEdited = onSourceEdited || (() => {});
    this.onCursorNavigate = onCursorNavigate || (() => {});
    this.onSelectTree = onSelectTree || (() => {});
    this.onOpenImportPath = onOpenImportPath || (() => {});
    this.onJumpTheoremRef = onJumpTheoremRef || (() => {});
    this.onJumpDiagnostic = onJumpDiagnostic || (() => {});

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
  }

  _measureMetrics() {
    if (!this.textarea || typeof getComputedStyle !== 'function') {
      return { lineHeight: 20, padTop: 12 };
    }
    const cs = getComputedStyle(this.textarea);
    const lh = parseFloat(cs.lineHeight) || 20;
    const pt = parseFloat(cs.paddingTop) || 12;
    this._cachedLineHeight = lh;
    this._cachedPadTop = pt;
    return { lineHeight: lh, padTop: pt };
  }

  _bindEvents() {
    if (!this.textarea) return;

    this.textarea.addEventListener('scroll', () => {
      this.syncScroll();
    }, { passive: true });

    this.textarea.addEventListener('input', () => {
      this._handleLiveInput();
      this.onSourceEdited(this.textarea.value);
    });

    this.textarea.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;

      // Accessibility escape hatch: Escape unlocks Tab focus navigation for the next keypress
      if (e.key === 'Escape') {
        this._tabMovesFocusOnce = true;
        return;
      }

      // Cmd/Ctrl + / (or ISO physical Slash) : Toggle comments (`--` in Lean 4, `(* ... *)` in Rocq)
      if (isCommentToggleShortcut(e)) {
        e.preventDefault();
        const res = toggleSourceComments(
          this.textarea.value,
          this.textarea.selectionStart,
          this.textarea.selectionEnd,
          this.profile,
        );
        if (res.text !== this.textarea.value) {
          replaceControlRangeUndoable(
            this.textarea,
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

      // Enter : Prover-aware smart auto-indent
      if (e.key === 'Enter' && !e.metaKey && !e.ctrlKey && !e.shiftKey && !e.altKey) {
        if (e.defaultPrevented) return;
        const start = this.textarea.selectionStart;
        const end = this.textarea.selectionEnd;
        const val = this.textarea.value;
        const lineStart = val.lastIndexOf('\n', Math.max(0, start - 1)) + 1;
        const lineBefore = val.slice(lineStart, start);
        const indent = this.profile.computeAutoIndent(lineBefore);
        if (indent.length > 0) {
          e.preventDefault();
          replaceControlRangeUndoable(this.textarea, start, end, `\n${indent}`);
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
      this.textarea.scrollTop += e.deltaY;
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

    // Outline popover item selection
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
  }

  _closeOutlinePopover() {
    if (!this.outlinePopover) return;
    this.outlinePopover.classList.remove('is-manual-open');
    if (typeof this.outlinePopover.hidePopover === 'function') {
      try { this.outlinePopover.hidePopover(); } catch {}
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

  setForest(forest, { filename = '' } = {}) {
    const nextFile = filename || forest?.filename || this.filename || 'Main.lean';
    this.filename = nextFile;
    this.profile = resolveLanguageProfile({
      language: forest?.language || '',
      filename: nextFile,
    });

    const src = forest?.source ?? '';
    if (this.textarea && this.textarea.value !== src) {
      const curVal = this.textarea.value;
      const isFocused = document.activeElement === this.textarea;
      const onlyTrailingDiff =
        curVal.replace(/\r\n/g, '\n').trimEnd() === src.replace(/\r\n/g, '\n').trimEnd();
      if (!(isFocused && onlyTrailingDiff)) {
        this.textarea.value = src;
      }
    }
    this.diagnostics = Array.isArray(forest?.diagnostics) ? forest.diagnostics : [];
    this.externalTheorems = Array.isArray(forest?.externalTheorems) ? forest.externalTheorems : [];

    // Build canonical theorem spans from elaborated DerivationTrees (or language fallback scanner)
    const errLines = new Set(
      this.diagnostics.filter((d) => d.severity === 'error').map((d) => d.line),
    );

    if (Array.isArray(forest?.trees) && forest.trees.length > 0) {
      this.spans = forest.trees.map((t) => {
        const startLine = Math.max(1, t.startLine || 1);
        const endLine = Math.max(startLine, t.endLine || startLine);
        const nodeHasErr = Array.isArray(t.nodes) && t.nodes.some((n) => n.hasError);
        let diagInSpan = false;
        for (const ln of errLines) {
          if (ln >= startLine && ln <= endLine) {
            diagInSpan = true;
            break;
          }
        }
        return {
          id: t.id,
          rootId: t.rootId,
          name: t.name || t.declKind || 'theorem',
          declKind: t.declKind || 'theorem',
          startLine,
          endLine,
          tone: (t.verdict === 'error' || nodeHasErr || diagInSpan)
            ? 'error'
            : (t.verdict === 'incomplete' || t.verdict === 'unchecked')
              ? 'open'
              : 'proven',
        };
      });
    } else {
      this.spans = this.profile.scanDeclarations(src).map((d, idx) => ({
        id: `fallback_${idx + 1}`,
        rootId: null,
        name: d.name,
        declKind: d.declKind,
        startLine: d.startLine,
        endLine: d.endLine,
        tone: d.verdict === 'verified' ? 'proven' : 'open',
      }));
    }

    this._prevLineCount = src.split('\n').length;
    this._issueCursor = -1;
    this.refreshAll();
  }

  refreshImports() {
    const src = this.textarea?.value || '';
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._renderSyntaxAndDiagnostics();
    this._renderGutter();
  }

  _handleLiveInput() {
    const src = this.textarea?.value || '';
    const newLineStarts = buildLineStartOffsets(src);
    const newCount = newLineStarts.length;
    const delta = newCount - this._prevLineCount;

    if (this.spans.length > 0) {
      const scanned = this.profile.scanDeclarations(src);
      const scannedByName = new Map();
      for (const d of scanned) {
        if (d.name && !scannedByName.has(d.name)) {
          scannedByName.set(d.name, d);
        }
      }

      const caret = this.textarea?.selectionStart ?? 0;
      const editLine = offsetToLineCol(newLineStarts, caret).line - Math.max(0, delta);
      for (const sp of this.spans) {
        const liveDecl = scannedByName.get(sp.name);
        if (liveDecl) {
          sp.startLine = liveDecl.startLine;
          sp.endLine = liveDecl.endLine;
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
    this.refreshAll();
    this._syncFromCaret({ reason: 'input', panCanvas: false });
  }

  refreshAll() {
    const src = this.textarea?.value || '';
    this.lineStarts = buildLineStartOffsets(src);
    this.resolvedImports = this.profile.parseImports(src, this.getWorkspacePathSet());
    this._measureMetrics();
    this._renderSyntaxAndDiagnostics();
    this._renderGutter();
    this._renderBands();
    this._renderOutlineUI();
    this._renderIssueStepperUI();
    this.syncScroll();
  }

  refreshMetrics() {
    this._measureMetrics();
    this._renderBands();
    this.syncScroll();
  }

  refreshAfterLayoutChange() {
    const prevLh = this._cachedLineHeight;
    const prevPt = this._cachedPadTop;
    this._measureMetrics();

    if (SUPPORTS_CUSTOM_HIGHLIGHTS && this.highlightPre && typeof document !== 'undefined') {
      this._mirrorTextNode = document.createTextNode('');
      this.highlightPre.replaceChildren(this._mirrorTextNode);
    }
    this._renderSyntaxAndDiagnostics();
    this._renderBands();
    this.syncScroll();

    if (typeof requestAnimationFrame === 'function') {
      if (this._layoutRafId && typeof cancelAnimationFrame === 'function') {
        cancelAnimationFrame(this._layoutRafId);
      }
      this._layoutRafId = requestAnimationFrame(() => {
        this._layoutRafId = 0;
        const { lineHeight, padTop } = this._measureMetrics();
        if (lineHeight !== prevLh || padTop !== prevPt) {
          this._renderBands();
        }
        this.syncScroll();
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

    this._renderGutter();
    this._renderBands();
    this._renderOutlineUI();

    if (scroll && this.textarea) {
      this._scrollSpanOrLineIntoView(this._getActiveSpan(), this.activeSourceLine);
    }
  }

  _scrollSpanOrLineIntoView(span, line) {
    if (!this.textarea) return;
    const { lineHeight, padTop } = this._measureMetrics();
    const viewH = this.textarea.clientHeight || 240;
    const curTop = this.textarea.scrollTop;

    const anchorLine = line > 0 ? line : span?.startLine || 1;
    const targetY = (anchorLine - 1) * lineHeight + padTop;

    if (span) {
      const spanTop = (span.startLine - 1) * lineHeight + padTop;
      const spanBottom = span.endLine * lineHeight + padTop;
      const spanH = spanBottom - spanTop;
      if (spanH + 36 <= viewH) {
        if (spanTop < curTop + 12 || spanBottom > curTop + viewH - 12) {
          this.textarea.scrollTop = Math.max(0, spanTop - 18);
          this.syncScroll();
        }
        return;
      }
    }

    if (targetY < curTop + 24 || targetY > curTop + viewH - 42) {
      this.textarea.scrollTop = Math.max(0, targetY - viewH * 0.3);
      this.syncScroll();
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

    if (changed) {
      this._renderGutter();
      this._renderBands();
      this._renderOutlineUI();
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
    const src = this.textarea?.value || '';
    const mirrorText = src.endsWith('\n') ? `${src} ` : src;
    const tokens = this.profile.tokenize(src);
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
        if (key === 'pf-diag-error') hl.priority = 3;
        else if (key === 'pf-diag-warning') hl.priority = 2;
        else if (key === 'pf-syn-hole' || key === 'pf-syn-import-link') hl.priority = 1;
        else hl.priority = 0;
        CSS.highlights.set(key, hl);
      }
      return;
    }

    // Fallback for browsers without CSS.highlights: build safe DOM spans/marks using textContent
    this.highlightPre.textContent = '';
    if (!mirrorText.length) return;

    const extRanges = this._collectExternalSymbolRanges(src, tokens);
    const boundaries = new Set([0, mirrorText.length]);
    const addSpan = (s, e) => {
      boundaries.add(clamp(s, 0, mirrorText.length));
      boundaries.add(clamp(e, 0, mirrorText.length));
    };
    for (const tok of tokens) addSpan(tok.start, tok.end);
    for (const imp of importLinks) addSpan(imp.startOffset, imp.endOffset);
    for (const ext of extRanges) addSpan(ext.start, ext.end);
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
      if (!tok && !isLink && !diagSev) {
        frag.append(textSlice);
        continue;
      }
      const el = tok?.kind === 'hole' ? document.createElement('mark') : document.createElement('span');
      const classes = [];
      if (tok) classes.push(`syn-${tok.kind}`);
      if (isLink) classes.push('syn-import-link');
      if (diagSev === 'error') classes.push('diag-squiggle-err');
      else if (diagSev === 'warning') classes.push('diag-squiggle-warn');
      el.className = classes.join(' ');
      el.textContent = textSlice;
      frag.appendChild(el);
    }
    this.highlightPre.appendChild(frag);
  }

  _renderBands() {
    const { lineHeight, padTop } = this._cachedLineHeight
      ? { lineHeight: this._cachedLineHeight, padTop: this._cachedPadTop }
      : this._measureMetrics();

    const activeSpan = this._getActiveSpan();
    if (this.thmBandEl) {
      if (activeSpan) {
        const top = (activeSpan.startLine - 1) * lineHeight + padTop;
        const height = Math.max(1, activeSpan.endLine - activeSpan.startLine + 1) * lineHeight;
        this.thmBandEl.style.top = `${top}px`;
        this.thmBandEl.style.height = `${height}px`;
        this.thmBandEl.dataset.tone = activeSpan.tone || 'proven';
        this.thmBandEl.hidden = false;
      } else {
        this.thmBandEl.hidden = true;
      }
    }

    if (this.lineBandEl) {
      const totalLines = this.lineStarts.length;
      if (this.activeSourceLine >= 1 && this.activeSourceLine <= totalLines) {
        const top = (this.activeSourceLine - 1) * lineHeight + padTop;
        this.lineBandEl.style.top = `${top}px`;
        this.lineBandEl.style.height = `${lineHeight}px`;
        this.lineBandEl.hidden = false;
      } else {
        this.lineBandEl.hidden = true;
      }
    }
  }

  _renderGutter() {
    if (!this.gutterEl) return;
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
        const modKey = detectApplePlatform() ? '⌘' : 'Ctrl';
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

    if (this.outlineListEl) {
      const frag = document.createDocumentFragment();
      for (const sp of this.spans) {
        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'outline-pop-item';
        btn.dataset.outlineTree = sp.id;
        btn.dataset.outlineLine = String(sp.startLine);
        if (activeSpan && sp.id === activeSpan.id) {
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

    const tokens = this.profile.tokenize(src);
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
}
