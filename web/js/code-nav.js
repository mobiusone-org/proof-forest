// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Code Navigation, Search, Find/Replace & Git Diff Controller
// Keeps `app.js` lean by encapsulating:
//   1. Back / Forward navigation history stack (`Ctrl + -` / `Ctrl + Shift + -`)
//   2. Non-modal in-file Find & Replace bar (`Cmd/Ctrl + F` / `Cmd/Ctrl + Alt + F`)
//   3. Unified Quick Open (MRU + `:line`), Workspace Symbols, Text Search & References palette
//   4. Cached `(wsId, headCommit, path)` Git HEAD baseline syncing for 2px gutter diff indicators
//      and the read-only Git Unified Diff preview modal.

import { buildUnifiedDiff, computeGutterDiffMarkers } from './diff.js';
import { attachMathAbbreviationInput, isImeComposingEvent } from './editor.js';
import {
  collectSymbolReferences,
  collectWorkspaceProblems,
  collectWorkspaceSymbols,
  findInText,
  offsetToLine,
  searchWorkspaceText,
} from './ide.js';

const MAX_NAV_HISTORY = 50;
const MAX_HEAD_CACHE_ENTRIES = 96;

export class CodeNavController {
  constructor({
    ws,
    api,
    sourceStudio,
    getGitController,
    getForest,
    ensureSourceVisible,
    navigateToFileLine,
    announceStatus,
  }) {
    this.ws = ws;
    this.api = api;
    this.sourceStudio = sourceStudio;
    this.getGitController = getGitController || (() => null);
    this.getForest = getForest || (() => null);
    this.ensureSourceVisible = ensureSourceVisible || (() => {});
    this.navigateToFileLine = navigateToFileLine || (async () => {});
    this.announce = announceStatus || (() => {});

    this._activeWsId = '';
    this._mruPaths = [];
    this._backStack = [];
    this._forwardStack = [];
    this._isReplayingHistory = false;

    // In-file Find & Replace state
    this._findOpen = false;
    this._replaceOpen = false;
    this._findCase = false;
    this._findWord = false;
    this._findMatches = [];
    this._findActiveIdx = -1;
    this._findEditTimer = 0;
    this._suppressEditRecompute = false;

    // Unified Palette state (`files` | `symbols` | `text` | `refs`)
    this._paletteMode = 'files';
    this._paletteCase = false;
    this._paletteWord = false;
    this._paletteItems = [];
    this._paletteSelectedIdx = 0;
    this._lastRefsResult = null;

    // Git HEAD baseline cache (`${wsId}\0${headCommit}\0${path}` -> `{ exists, content }`)
    this._headCache = new Map();
    this._headInFlight = new Map();
    this._diffDebounceTimer = 0;
    this._diffSyncSeq = 0;
    this._activeDiffDialogPath = '';

    this._bindDOM();
  }

  _bindDOM() {
    if (typeof document === 'undefined') return;

    this.btnNavBack = document.getElementById('btn-source-nav-back');
    this.btnNavForward = document.getElementById('btn-source-nav-forward');
    this.btnSourceFind = document.getElementById('btn-source-find');
    this.btnCodePalette = document.getElementById('btn-code-palette');

    // In-file Find & Replace DOM
    this.findBar = document.getElementById('editor-find-bar');
    this.findInput = document.getElementById('editor-find-input');
    this.btnFindCase = document.getElementById('btn-find-case');
    this.btnFindWord = document.getElementById('btn-find-word');
    this.findCountEl = document.getElementById('editor-find-count');
    this.btnFindPrev = document.getElementById('btn-find-prev');
    this.btnFindNext = document.getElementById('btn-find-next');
    this.btnFindClose = document.getElementById('btn-find-close');
    this.btnToggleReplace = document.getElementById('btn-find-toggle-replace');
    this.replaceRow = document.getElementById('editor-replace-row');
    this.replaceInput = document.getElementById('editor-replace-input');
    this.btnReplaceOne = document.getElementById('btn-replace-one');
    this.btnReplaceAll = document.getElementById('btn-replace-all');

    // Unified Palette DOM
    this.paletteDialog = document.getElementById('code-palette-dialog');
    this.paletteTitle = document.getElementById('code-palette-title');
    this.paletteTabFiles = document.getElementById('palette-tab-files');
    this.paletteTabSymbols = document.getElementById('palette-tab-symbols');
    this.paletteTabText = document.getElementById('palette-tab-text');
    this.paletteTabRefs = document.getElementById('palette-tab-refs');
    this.paletteInput = document.getElementById('code-palette-input');
    this.paletteTextOpts = document.getElementById('code-palette-text-opts');
    this.btnPaletteCase = document.getElementById('btn-palette-case');
    this.btnPaletteWord = document.getElementById('btn-palette-word');
    this.paletteList = document.getElementById('code-palette-list');
    this.paletteEmpty = document.getElementById('code-palette-empty');
    this.paletteSummary = document.getElementById('code-palette-summary');

    // Git Unified Diff Dialog DOM
    this.gitDiffDialog = document.getElementById('git-diff-dialog');
    this.gitDiffTitle = document.getElementById('git-diff-title');
    this.gitDiffStats = document.getElementById('git-diff-stats');
    this.gitDiffBody = document.getElementById('git-diff-body');
    this.btnGitDiffOpenFile = document.getElementById('btn-git-diff-open-file');

    const getProfile = () => this.sourceStudio?.profile;
    for (const inputEl of [this.findInput, this.replaceInput, this.paletteInput]) {
      if (inputEl) {
        attachMathAbbreviationInput(inputEl, { getProfile });
      }
    }

    this._wireEvents();
  }

  _wireEvents() {
    this.btnNavBack?.addEventListener('click', () => {
      this.navigateBack();
    });
    this.btnNavForward?.addEventListener('click', () => {
      this.navigateForward();
    });
    this.btnSourceFind?.addEventListener('click', () => {
      this.openFindBar({ showReplace: false });
    });
    this.btnCodePalette?.addEventListener('click', () => {
      this.openPalette('files');
    });

    // Find & Replace events
    this.findInput?.addEventListener('input', () => {
      this._recomputeFindMatches({ scrollToNearest: true });
    });
    this.findInput?.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;
      if (e.key === 'Enter') {
        e.preventDefault();
        this.stepFindMatch(e.shiftKey ? -1 : 1);
      } else if (e.key === 'Escape') {
        e.preventDefault();
        e.stopPropagation();
        this.closeFindBar({ focusEditor: true });
      }
    });
    this.replaceInput?.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;
      if (e.key === 'Enter') {
        e.preventDefault();
        if (e.metaKey || e.ctrlKey) this.replaceAllMatches();
        else this.replaceCurrentMatch();
      } else if (e.key === 'Escape') {
        e.preventDefault();
        e.stopPropagation();
        this.closeFindBar({ focusEditor: true });
      }
    });
    this.btnFindCase?.addEventListener('click', () => {
      this._findCase = !this._findCase;
      this.btnFindCase.setAttribute('aria-pressed', String(this._findCase));
      this._recomputeFindMatches({ scrollToNearest: true });
    });
    this.btnFindWord?.addEventListener('click', () => {
      this._findWord = !this._findWord;
      this.btnFindWord.setAttribute('aria-pressed', String(this._findWord));
      this._recomputeFindMatches({ scrollToNearest: true });
    });
    this.btnFindPrev?.addEventListener('click', () => this.stepFindMatch(-1));
    this.btnFindNext?.addEventListener('click', () => this.stepFindMatch(1));
    this.btnFindClose?.addEventListener('click', () => this.closeFindBar({ focusEditor: true }));
    this.btnToggleReplace?.addEventListener('click', () => {
      this._setReplaceVisible(!this._replaceOpen);
      if (this._replaceOpen) this.replaceInput?.focus({ preventScroll: true });
    });
    this.btnReplaceOne?.addEventListener('click', () => this.replaceCurrentMatch());
    this.btnReplaceAll?.addEventListener('click', () => this.replaceAllMatches());

    // Unified Palette events
    for (const tabBtn of [
      this.paletteTabFiles,
      this.paletteTabSymbols,
      this.paletteTabText,
      this.paletteTabRefs,
    ]) {
      tabBtn?.addEventListener('click', () => {
        const mode = tabBtn.dataset.paletteMode;
        if (mode) {
          this._setPaletteMode(mode, { keepQuery: mode !== 'refs' });
          this.paletteInput?.focus({ preventScroll: true });
        }
      });
    }

    this.paletteInput?.addEventListener('input', () => {
      this._paletteSelectedIdx = 0;
      this._refreshPaletteResults();
    });

    this.paletteInput?.addEventListener('keydown', (e) => {
      if (isImeComposingEvent(e)) return;
      if (e.key === 'ArrowDown') {
        e.preventDefault();
        if (this._paletteItems.length > 0) {
          this._paletteSelectedIdx = (this._paletteSelectedIdx + 1) % this._paletteItems.length;
          this._syncPaletteSelectionDOM();
        }
      } else if (e.key === 'ArrowUp') {
        e.preventDefault();
        if (this._paletteItems.length > 0) {
          this._paletteSelectedIdx =
            (this._paletteSelectedIdx - 1 + this._paletteItems.length) % this._paletteItems.length;
          this._syncPaletteSelectionDOM();
        }
      } else if (e.key === 'Enter') {
        e.preventDefault();
        this._activatePaletteItem(this._paletteItems[this._paletteSelectedIdx]);
      } else if (e.key === 'Escape') {
        e.preventDefault();
        this.paletteDialog?.close();
      }
    });

    this.btnPaletteCase?.addEventListener('click', () => {
      this._paletteCase = !this._paletteCase;
      this.btnPaletteCase.setAttribute('aria-pressed', String(this._paletteCase));
      this._paletteSelectedIdx = 0;
      this._refreshPaletteResults();
    });

    this.btnPaletteWord?.addEventListener('click', () => {
      this._paletteWord = !this._paletteWord;
      this.btnPaletteWord.setAttribute('aria-pressed', String(this._paletteWord));
      this._paletteSelectedIdx = 0;
      this._refreshPaletteResults();
    });

    this.paletteList?.addEventListener('click', (e) => {
      const btn = e.target.closest('[data-palette-idx]');
      if (!btn) return;
      const idx = Number(btn.dataset.paletteIdx);
      this._activatePaletteItem(this._paletteItems[idx]);
    });

    this.btnGitDiffOpenFile?.addEventListener('click', async () => {
      const targetPath = this._activeDiffDialogPath;
      this.gitDiffDialog?.close();
      if (targetPath && this.ws.current.files.has(targetPath)) {
        this.recordJumpOrigin();
        await this.navigateToFileLine(targetPath, 1, 1);
      }
    });
  }

  // ==========================================================================
  // 1. Workspace Lifecycle, MRU File Order & Back / Forward History Stack
  // ==========================================================================

  onFileActivated(filePath) {
    const wsId = this.ws.current.id || '__scratch__';
    if (wsId !== this._activeWsId) {
      this._activeWsId = wsId;
      this._mruPaths = [];
      this._backStack = [];
      this._forwardStack = [];
      this._lastRefsResult = null;
      if (this.paletteTabRefs) this.paletteTabRefs.hidden = true;
      if (this.paletteDialog?.open) this.paletteDialog.close();
      if (this.gitDiffDialog?.open) this.gitDiffDialog.close();
      this._syncNavButtons();
    }
    if (filePath) {
      this._mruPaths = [filePath, ...this._mruPaths.filter((p) => p !== filePath)];
    }
    if (this._findOpen) {
      this._syncFindReadOnlyState();
      this._recomputeFindMatches({ scrollToNearest: false });
    }
    this.syncActiveGitGutterDiff();
  }

  onSourceEdited() {
    if (this._findOpen && !this._suppressEditRecompute) {
      if (this._findEditTimer) clearTimeout(this._findEditTimer);
      this._findEditTimer = setTimeout(() => {
        this._findEditTimer = 0;
        if (this._findOpen) {
          this._recomputeFindMatches({ scrollToNearest: false });
        }
      }, 80);
    }
    this.scheduleGitGutterDiffSync();
  }

  onGitStatusUpdated(freshStatus = null) {
    // Seed immutable HEAD cache strictly from authoritative fresh `/git/status` responses for clean, non-dirty files
    const st = freshStatus || this.getGitController()?.status;
    const wsId = this.ws.current.id;
    if (wsId && this.ws.canWriteCurrent && st?.initialized && st?.headCommit) {
      const dirtyPathsInGit = new Set(Array.isArray(st.files) ? st.files.map((f) => f.path) : []);
      for (const [path, rec] of this.ws.current.files.entries()) {
        if (!dirtyPathsInGit.has(path) && !rec.dirty && !rec.unsavedLocalBuffer && typeof rec.savedSource === 'string') {
          const key = `${wsId}\0${st.headCommit}\0${path}`;
          if (!this._headCache.has(key)) {
            this._putHeadCache(key, { exists: true, content: rec.savedSource });
          }
        }
      }
    }
    this.syncActiveGitGutterDiff();
  }

  resetForWorkspaceClear() {
    if (this._findEditTimer) {
      clearTimeout(this._findEditTimer);
      this._findEditTimer = 0;
    }
    if (this._diffDebounceTimer) {
      clearTimeout(this._diffDebounceTimer);
      this._diffDebounceTimer = 0;
    }
    this._mruPaths = [];
    this._backStack = [];
    this._forwardStack = [];
    this._lastRefsResult = null;
    if (this.paletteTabRefs) this.paletteTabRefs.hidden = true;
    if (this.paletteDialog?.open) this.paletteDialog.close();
    if (this.gitDiffDialog?.open) this.gitDiffDialog.close();
    this._syncNavButtons();
    if (this._findOpen) {
      this.closeFindBar({ focusEditor: false });
    }
    this.sourceStudio?.setGitDiffMarkers(null);
  }

  _readCurrentLocation() {
    const path = this.ws.current.activePath || this.sourceStudio?.filename || '';
    if (!path) return null;
    const ta = this.sourceStudio?.textarea;
    const caret = ta?.selectionStart ?? 0;
    const starts = this.sourceStudio?.lineStarts || [0];
    const line = offsetToLine(starts, caret);
    const col = Math.max(1, caret - (starts[Math.max(0, line - 1)] || 0) + 1);
    return {
      wsId: this.ws.current.id || '__scratch__',
      path,
      line,
      column: col,
    };
  }

  recordJumpOrigin() {
    if (this._isReplayingHistory) return;
    const loc = this._readCurrentLocation();
    if (!loc) return;
    const last = this._backStack[this._backStack.length - 1];
    if (last && last.wsId === loc.wsId && last.path === loc.path && last.line === loc.line) {
      last.column = loc.column;
    } else {
      this._backStack.push(loc);
      if (this._backStack.length > MAX_NAV_HISTORY) {
        this._backStack.shift();
      }
    }
    this._forwardStack = [];
    this._syncNavButtons();
  }

  async navigateBack() {
    const curWsId = this.ws.current.id || '__scratch__';
    while (this._backStack.length > 0) {
      const target = this._backStack.pop();
      if (target.wsId !== curWsId || !this.ws.current.files.has(target.path)) {
        continue;
      }
      const curLoc = this._readCurrentLocation();
      if (curLoc && curLoc.path === target.path && curLoc.line === target.line) {
        continue;
      }
      if (curLoc) {
        this._forwardStack.push(curLoc);
      }
      this._syncNavButtons();
      this._isReplayingHistory = true;
      try {
        await this.navigateToFileLine(target.path, target.line, target.column);
      } finally {
        this._isReplayingHistory = false;
      }
      this._syncNavButtons();
      return true;
    }
    this._syncNavButtons();
    return false;
  }

  async navigateForward() {
    const curWsId = this.ws.current.id || '__scratch__';
    while (this._forwardStack.length > 0) {
      const target = this._forwardStack.pop();
      if (target.wsId !== curWsId || !this.ws.current.files.has(target.path)) {
        continue;
      }
      const curLoc = this._readCurrentLocation();
      if (curLoc) {
        this._backStack.push(curLoc);
      }
      this._syncNavButtons();
      this._isReplayingHistory = true;
      try {
        await this.navigateToFileLine(target.path, target.line, target.column);
      } finally {
        this._isReplayingHistory = false;
      }
      this._syncNavButtons();
      return true;
    }
    this._syncNavButtons();
    return false;
  }

  _syncNavButtons() {
    if (this.btnNavBack) this.btnNavBack.disabled = this._backStack.length === 0;
    if (this.btnNavForward) this.btnNavForward.disabled = this._forwardStack.length === 0;
  }

  // ==========================================================================
  // 2. Non-Modal In-File Find & Replace Bar
  // ==========================================================================

  get isFindOpen() {
    return this._findOpen;
  }

  _syncFindReadOnlyState() {
    const ro = Boolean(this.sourceStudio?.textarea?.readOnly || this.sourceStudio?.textarea?.disabled);
    if (this.replaceInput) this.replaceInput.disabled = ro;
    if (this.btnReplaceOne) this.btnReplaceOne.disabled = ro || this._findMatches.length === 0;
    if (this.btnReplaceAll) this.btnReplaceAll.disabled = ro || this._findMatches.length === 0;
  }

  _setReplaceVisible(show) {
    const ro = Boolean(this.sourceStudio?.textarea?.readOnly || this.sourceStudio?.textarea?.disabled);
    this._replaceOpen = Boolean(show && !ro);
    if (this.replaceRow) this.replaceRow.hidden = !this._replaceOpen;
    this.btnToggleReplace?.setAttribute('aria-expanded', String(this._replaceOpen));
  }

  openFindBar({ showReplace = false, seedFromSelection = true } = {}) {
    if (!this.findBar || !this.findInput) return;
    this.ensureSourceVisible();
    this._findOpen = true;
    this.findBar.hidden = false;
    this._setReplaceVisible(showReplace);
    this._syncFindReadOnlyState();

    const ta = this.sourceStudio?.textarea;
    if (seedFromSelection && ta && ta.selectionEnd > ta.selectionStart) {
      const sel = ta.value.slice(ta.selectionStart, ta.selectionEnd);
      if (sel.length > 0 && sel.length <= 120 && !sel.includes('\n')) {
        this.findInput.value = sel;
      }
    }

    this._recomputeFindMatches({ scrollToNearest: false });
    const targetInput = showReplace && this._replaceOpen && this.findInput.value
      ? this.replaceInput
      : this.findInput;
    targetInput?.focus({ preventScroll: true });
    targetInput?.select?.();
  }

  closeFindBar({ focusEditor = false } = {}) {
    if (this._findEditTimer) {
      clearTimeout(this._findEditTimer);
      this._findEditTimer = 0;
    }
    this._suppressEditRecompute = false;
    if (!this.findBar) return;
    this._findOpen = false;
    this.findBar.hidden = true;
    this._findMatches = [];
    this._findActiveIdx = -1;
    this.sourceStudio?.setSearchHighlights([], -1);
    if (focusEditor) {
      this.sourceStudio?.textarea?.focus({ preventScroll: true });
    }
  }

  _recomputeFindMatches({ scrollToNearest = false } = {}) {
    if (!this._findOpen || !this.findInput) return;
    const query = this.findInput.value || '';
    const src = this.sourceStudio?.textarea?.value || '';
    if (!query.length) {
      this._findMatches = [];
      this._findActiveIdx = -1;
      this._renderFindCount();
      this._syncFindReadOnlyState();
      this.sourceStudio?.setSearchHighlights([], -1);
      return;
    }

    const matches = findInText(src, query, {
      caseSensitive: this._findCase,
      wholeWord: this._findWord,
      profile: this.sourceStudio?.profile,
    });
    this._findMatches = matches;

    if (matches.length === 0) {
      this._findActiveIdx = -1;
    } else {
      const caret = this.sourceStudio?.textarea?.selectionStart ?? 0;
      let idx = matches.findIndex((m) => m.start >= caret);
      if (idx < 0) idx = 0;
      this._findActiveIdx = idx;
    }

    this._renderFindCount();
    this._syncFindReadOnlyState();
    this.sourceStudio?.setSearchHighlights(this._findMatches, this._findActiveIdx);

    if (scrollToNearest && this._findActiveIdx >= 0 && matches[this._findActiveIdx]) {
      const hit = matches[this._findActiveIdx];
      this.sourceStudio?.focusLineColumn(hit.line, hit.column, {
        scroll: true,
        focusTextarea: false,
      });
    }
  }

  _renderFindCount() {
    if (!this.findCountEl) return;
    const query = this.findInput?.value || '';
    if (!query.length) {
      this.findCountEl.textContent = '0 / 0';
      delete this.findCountEl.dataset.empty;
      return;
    }
    if (this._findMatches.length === 0) {
      this.findCountEl.textContent = 'No match';
      this.findCountEl.dataset.empty = 'true';
      return;
    }
    delete this.findCountEl.dataset.empty;
    this.findCountEl.textContent = `${this._findActiveIdx + 1} / ${this._findMatches.length}`;
  }

  stepFindMatch(delta = 1) {
    if (!this._findMatches.length) return;
    this._findActiveIdx =
      (this._findActiveIdx + delta + this._findMatches.length) % this._findMatches.length;
    const hit = this._findMatches[this._findActiveIdx];
    this._renderFindCount();
    this.sourceStudio?.setSearchHighlights(this._findMatches, this._findActiveIdx);
    this.sourceStudio?.focusLineColumn(hit.line, hit.column, {
      scroll: true,
      focusTextarea: false,
    });
  }

  replaceCurrentMatch() {
    const ta = this.sourceStudio?.textarea;
    if (!ta || ta.readOnly || ta.disabled || !this._findMatches.length) return;
    const idx = Math.max(0, Math.min(this._findMatches.length - 1, this._findActiveIdx));
    const hit = this._findMatches[idx];
    const replacement = this.replaceInput?.value ?? '';
    const nextCaret = hit.start + replacement.length;
    this._suppressEditRecompute = true;
    try {
      this.sourceStudio.replaceRangeUndoable(hit.start, hit.end, replacement, nextCaret, nextCaret);
    } finally {
      this._suppressEditRecompute = false;
    }
    this._recomputeFindMatches({ scrollToNearest: true });
    this.replaceInput?.focus({ preventScroll: true });
  }

  replaceAllMatches() {
    const ta = this.sourceStudio?.textarea;
    if (!ta || ta.readOnly || ta.disabled || !this._findMatches.length) return;
    const replacement = this.replaceInput?.value ?? '';
    const src = ta.value;
    const count = this._findMatches.length;
    const firstStart = this._findMatches[0].start;
    const lastEnd = this._findMatches[count - 1].end;

    // Build single atomic replacement span `[firstStart, lastEnd]` so one Cmd+Z undoes Replace All!
    let pieces = '';
    let cursor = firstStart;
    for (const m of this._findMatches) {
      if (m.start > cursor) {
        pieces += src.slice(cursor, m.start);
      }
      pieces += replacement;
      cursor = m.end;
    }
    const finalCaret = firstStart + pieces.length;
    this._suppressEditRecompute = true;
    try {
      this.sourceStudio.replaceRangeUndoable(firstStart, lastEnd, pieces, finalCaret, finalCaret);
    } finally {
      this._suppressEditRecompute = false;
    }
    this._recomputeFindMatches({ scrollToNearest: false });
    this.announce(`Replaced ${count} ${count === 1 ? 'occurrence' : 'occurrences'}`);
    this.replaceInput?.focus({ preventScroll: true });
  }

  // ==========================================================================
  // 3. Unified Quick Open, Workspace Symbols, Text Search & References Palette
  // ==========================================================================

  openPalette(mode = 'files', { initialQuery = '' } = {}) {
    if (!this.paletteDialog || !this.paletteInput) return;
    if (mode !== 'refs' && this.paletteTabRefs) {
      this.paletteTabRefs.hidden = Boolean(!this._lastRefsResult?.found);
    }
    this._setPaletteMode(mode, { keepQuery: false, explicitQuery: initialQuery });
    if (!this.paletteDialog.open) {
      this.paletteDialog.showModal();
    }
    this.paletteInput.focus({ preventScroll: true });
    if (initialQuery && initialQuery !== ':') {
      this.paletteInput.select();
    } else if (initialQuery === ':') {
      this.paletteInput.setSelectionRange(1, 1);
    }
  }

  openReferencesAtCaret(caretOffset = this.sourceStudio?.textarea?.selectionStart ?? 0) {
    const src = this.sourceStudio?.textarea?.value || '';
    const filePath = this.ws.current.activePath || this.sourceStudio?.filename || 'Main.lean';
    const refs = collectSymbolReferences({
      source: src,
      caretOffset,
      filePath,
      profile: this.sourceStudio?.profile,
      forest: this.getForest(),
      workspaceFiles: this.ws.current.files,
      symbolIndex: this.sourceStudio?.symbolIndex,
    });
    if (!refs.found || !refs.items.length) {
      this.announce('No workspace symbol references found at cursor');
      return false;
    }
    this._lastRefsResult = refs;
    if (this.paletteTabRefs) {
      this.paletteTabRefs.hidden = false;
    }
    this.openPalette('refs', { initialQuery: '' });
    return true;
  }

  _setPaletteMode(mode, { keepQuery = false, explicitQuery = '' } = {}) {
    this._paletteMode = mode;
    this._paletteSelectedIdx = 0;

    const tabs = [
      [this.paletteTabFiles, 'files'],
      [this.paletteTabSymbols, 'symbols'],
      [this.paletteTabText, 'text'],
      [this.paletteTabRefs, 'refs'],
    ];
    for (const [btn, m] of tabs) {
      btn?.setAttribute('aria-pressed', String(m === mode));
    }

    if (this.paletteTextOpts) {
      this.paletteTextOpts.hidden = mode !== 'text';
    }

    const titles = {
      files: 'Quick Open',
      symbols: 'Workspace Symbols',
      text: 'Search Workspace Text',
      refs: this._lastRefsResult?.found
        ? `References: ${this._lastRefsResult.qualifiedName}`
        : 'Symbol References',
    };
    const placeholders = {
      files: 'Filter files by name, or type :line to jump…',
      symbols: 'Search theorems, defs, inductives across workspace…',
      text: 'Search text across all workspace files…',
      refs: 'Filter references by file or line content…',
    };
    if (this.paletteTitle) this.paletteTitle.textContent = titles[mode] || 'Quick Open';
    if (this.paletteInput) {
      this.paletteInput.placeholder = placeholders[mode] || '';
      if (!keepQuery) {
        this.paletteInput.value = explicitQuery;
      }
    }
    this._refreshPaletteResults();
  }

  _refreshPaletteResults() {
    if (!this.paletteList) return;
    const rawQuery = this.paletteInput?.value || '';
    const activePath = this.ws.current.activePath || this.sourceStudio?.filename || '';
    const activeSrc = this.sourceStudio?.textarea?.value ?? '';
    const filesMap = this.ws.current.files;

    let items = [];
    let summary = '';
    let emptyMsg = 'No matching items';

    if (this._paletteMode === 'files' && (rawQuery.trimStart().startsWith('@') || rawQuery.trimStart().startsWith('#'))) {
      const isCurrentFileOnly = rawQuery.trimStart().startsWith('@');
      const symQuery = rawQuery.trimStart().slice(1).trim();
      const singleFileMap = isCurrentFileOnly && activePath && filesMap.has(activePath)
        ? new Map([[activePath, filesMap.get(activePath)]])
        : filesMap;
      const syms = collectWorkspaceSymbols({
        filesMap: singleFileMap,
        activePath,
        activeSource: activeSrc,
        activeForest: this.getForest(),
        query: symQuery,
        symbolIndex: this.sourceStudio?.symbolIndex,
      });
      const toneMap = { verified: 'proven', incomplete: 'open', axiomatic: 'axiomatic', error: 'error' };
      items = syms.map((s) => ({
        kind: 'symbol',
        filePath: s.filePath,
        line: s.startLine,
        column: 1,
        tone: toneMap[s.verdict] || 'decl',
        badge: s.category || s.declKind,
        label: s.qualifiedName,
        sub: s.statement ? `: ${s.statement}` : s.declKind,
        loc: isCurrentFileOnly ? `L${s.startLine}` : `${s.filePath}:L${s.startLine}`,
      }));
      summary = `${items.length} ${isCurrentFileOnly ? 'file' : 'workspace'} ${items.length === 1 ? 'symbol' : 'symbols'}`;
      emptyMsg = 'No matching declarations';
    } else if (this._paletteMode === 'files') {
      const trimmed = rawQuery.trim();
      const colonIdx = trimmed.lastIndexOf(':');
      let pathQuery = trimmed;
      let lineNum = 0;
      if (colonIdx >= 0) {
        const maybeLine = trimmed.slice(colonIdx + 1).trim();
        if (/^\d+$/.test(maybeLine)) {
          lineNum = Math.max(1, Number.parseInt(maybeLine, 10));
          pathQuery = trimmed.slice(0, colonIdx).trim();
        } else if (colonIdx === 0 && maybeLine === '') {
          pathQuery = '';
        }
      }

      if (trimmed.startsWith(':') && pathQuery === '') {
        const totalLines = Math.max(1, this.sourceStudio?.lineStarts?.length || 1);
        const targetLn = lineNum > 0 ? Math.min(totalLines, lineNum) : 1;
        items = activePath
          ? [
              {
                kind: 'line',
                filePath: activePath,
                line: targetLn,
                column: 1,
                badge: 'LINE',
                label: `Go to Line ${targetLn}`,
                sub: `${activePath} (1–${totalLines})`,
                loc: `L${targetLn}`,
              },
            ]
          : [];
        summary = activePath ? `Line jump in ${activePath}` : '';
      } else {
        const problems = collectWorkspaceProblems({
          filesMap,
          activePath,
          activeSource: activeSrc,
          activeForest: this.getForest(),
        });
        const mruRank = new Map(this._mruPaths.map((p, i) => [p, i]));
        const allPaths = [...filesMap.keys()].sort((a, b) => {
          // Put previous MRU file at index 0 when query is empty so Cmd+P -> Enter toggles recent files naturally
          const ra = mruRank.has(a) ? mruRank.get(a) : 9999;
          const rb = mruRank.has(b) ? mruRank.get(b) : 9999;
          if (!pathQuery && this._mruPaths.length > 1) {
            if (a === this._mruPaths[1]) return -1;
            if (b === this._mruPaths[1]) return 1;
          }
          if (ra !== rb) return ra - rb;
          return a.localeCompare(b);
        });

        const qLower = pathQuery.toLowerCase();
        for (const p of allPaths) {
          if (qLower && !p.toLowerCase().includes(qLower)) continue;
          const rec = filesMap.get(p);
          const pInfo = problems.byFile.get(p);
          const statusBits = [];
          if (rec?.dirty) statusBits.push('unsaved');
          if (pInfo?.errorCount > 0) statusBits.push(`${pInfo.errorCount} err`);
          if (pInfo?.holeCount > 0) statusBits.push(`${pInfo.holeCount} open`);
          items.push({
            kind: 'file',
            filePath: p,
            line: lineNum || 1,
            column: 1,
            tone: pInfo?.errorCount > 0 ? 'error' : (pInfo?.holeCount > 0 ? 'open' : (pInfo?.elaborated ? 'proven' : 'decl')),
            badge: p === activePath ? 'ACTIVE' : 'FILE',
            label: p,
            sub: statusBits.join(' · '),
            loc: lineNum > 0 ? `L${lineNum}` : '',
          });
        }
        summary = `${items.length} of ${filesMap.size} ${filesMap.size === 1 ? 'file' : 'files'}`;
      }
    } else if (this._paletteMode === 'symbols') {
      const syms = collectWorkspaceSymbols({
        filesMap,
        activePath,
        activeSource: activeSrc,
        activeForest: this.getForest(),
        query: rawQuery,
        symbolIndex: this.sourceStudio?.symbolIndex,
      });
      const toneMap = { verified: 'proven', incomplete: 'open', axiomatic: 'axiomatic', error: 'error' };
      items = syms.map((s) => ({
        kind: 'symbol',
        filePath: s.filePath,
        line: s.startLine,
        column: 1,
        tone: toneMap[s.verdict] || 'decl',
        badge: s.category || s.declKind,
        label: s.qualifiedName,
        sub: s.statement ? `: ${s.statement}` : s.declKind,
        loc: `${s.filePath}:L${s.startLine}`,
      }));
      summary = `${items.length} ${items.length === 1 ? 'declaration' : 'declarations'}`;
      emptyMsg = 'No matching workspace declarations';
    } else if (this._paletteMode === 'text') {
      if (!rawQuery.length) {
        items = [];
        summary = `Search across ${filesMap.size} workspace ${filesMap.size === 1 ? 'file' : 'files'}`;
        emptyMsg = 'Type a search term to scan all files in this workspace';
      } else {
        const res = searchWorkspaceText({
          filesMap,
          activePath,
          activeSource: activeSrc,
          query: rawQuery,
          caseSensitive: this._paletteCase,
          wholeWord: this._paletteWord,
        });
        items = res.items.map((hit) => ({
          kind: 'text',
          filePath: hit.filePath,
          line: hit.line,
          column: hit.column,
          badge: '',
          label: `${hit.filePath}:${hit.line}`,
          previewText: hit.previewText,
          previewMatchStart: hit.previewMatchStart,
          previewMatchEnd: hit.previewMatchEnd,
          loc: `L${hit.line}:${hit.column}`,
        }));
        summary = res.truncated
          ? `Showing first ${items.length} of ${res.totalMatches} matches`
          : `${res.totalMatches} ${res.totalMatches === 1 ? 'match' : 'matches'}`;
        emptyMsg = `No matches for "${rawQuery}"`;
      }
    } else if (this._paletteMode === 'refs') {
      const refs = this._lastRefsResult;
      const qLower = rawQuery.trim().toLowerCase();
      if (refs?.found) {
        items = refs.items
          .filter(
            (r) =>
              !qLower ||
              r.filePath.toLowerCase().includes(qLower) ||
              r.lineText.toLowerCase().includes(qLower),
          )
          .map((r) => ({
            kind: 'ref',
            filePath: r.filePath,
            line: r.line,
            column: r.column,
            badge: r.isDefinition ? 'DEF' : 'REF',
            label: `${r.filePath}:${r.line}`,
            sub: r.lineText,
            loc: `L${r.line}:${r.column}`,
          }));
        summary = `${items.length} ${items.length === 1 ? 'reference' : 'references'} (${refs.badge})`;
      }
      emptyMsg = 'No matching references';
    }

    this._paletteItems = items;
    this._paletteSelectedIdx = items.length > 0 ? Math.min(this._paletteSelectedIdx, items.length - 1) : 0;
    this._renderPaletteListDOM(emptyMsg, summary);
  }

  _renderPaletteListDOM(emptyMsg, summary) {
    if (!this.paletteList) return;
    if (this.paletteSummary) this.paletteSummary.textContent = summary;

    if (this._paletteItems.length === 0) {
      this.paletteList.replaceChildren();
      this.paletteList.hidden = true;
      if (this.paletteEmpty) {
        this.paletteEmpty.textContent = emptyMsg;
        this.paletteEmpty.hidden = false;
      }
      return;
    }
    this.paletteList.hidden = false;
    if (this.paletteEmpty) this.paletteEmpty.hidden = true;

    const frag = document.createDocumentFragment();
    this._paletteItems.forEach((it, idx) => {
      const li = document.createElement('li');
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'code-palette-item-btn';
      btn.dataset.paletteIdx = String(idx);
      if (idx === this._paletteSelectedIdx) {
        btn.setAttribute('aria-current', 'true');
      }

      const main = document.createElement('span');
      main.className = 'code-palette-item-main';

      if (it.tone) {
        const dot = document.createElement('span');
        dot.className = 'outline-status-dot';
        dot.dataset.tone = it.tone;
        dot.setAttribute('aria-hidden', 'true');
        main.appendChild(dot);
      }
      if (it.badge) {
        const badge = document.createElement('span');
        badge.className = 'outline-kind-badge';
        badge.textContent = it.badge;
        main.appendChild(badge);
      }

      const label = document.createElement('span');
      label.className = 'code-palette-item-label';
      label.textContent = it.label;
      main.appendChild(label);

      if (typeof it.previewText === 'string') {
        const sub = document.createElement('span');
        sub.className = 'code-palette-item-sub';
        const s = Math.max(0, Math.min(it.previewText.length, it.previewMatchStart || 0));
        const e = Math.max(s, Math.min(it.previewText.length, it.previewMatchEnd || s));
        if (s > 0) sub.append(it.previewText.slice(0, s));
        if (e > s) {
          const mark = document.createElement('mark');
          mark.className = 'code-palette-match-hl';
          mark.textContent = it.previewText.slice(s, e);
          sub.appendChild(mark);
        }
        if (e < it.previewText.length) sub.append(it.previewText.slice(e));
        main.appendChild(sub);
      } else if (it.sub) {
        const sub = document.createElement('span');
        sub.className = 'code-palette-item-sub';
        sub.textContent = it.sub;
        main.appendChild(sub);
      }

      btn.appendChild(main);

      if (it.loc) {
        const loc = document.createElement('span');
        loc.className = 'code-palette-item-loc';
        loc.textContent = it.loc;
        btn.appendChild(loc);
      }

      li.appendChild(btn);
      frag.appendChild(li);
    });
    this.paletteList.replaceChildren(frag);
  }

  _syncPaletteSelectionDOM() {
    if (!this.paletteList) return;
    const buttons = this.paletteList.querySelectorAll('[data-palette-idx]');
    buttons.forEach((btn, idx) => {
      if (idx === this._paletteSelectedIdx) {
        btn.setAttribute('aria-current', 'true');
        btn.scrollIntoView?.({ block: 'nearest' });
      } else {
        btn.removeAttribute('aria-current');
      }
    });
  }

  async _activatePaletteItem(item) {
    if (!item) return;
    this.paletteDialog?.close();
    this.ensureSourceVisible();
    this.recordJumpOrigin();
    await this.navigateToFileLine(item.filePath, item.line || 1, item.column || 1);
  }

  // ==========================================================================
  // 4. Git HEAD Baseline Cache, 2px Gutter Diff Sync & Unified Diff Preview
  // ==========================================================================

  _putHeadCache(cacheKey, entry) {
    if (this._headCache.has(cacheKey)) {
      this._headCache.delete(cacheKey);
    } else if (this._headCache.size >= MAX_HEAD_CACHE_ENTRIES) {
      const oldest = this._headCache.keys().next().value;
      if (oldest !== undefined) this._headCache.delete(oldest);
    }
    this._headCache.set(cacheKey, entry);
  }

  async _resolveHeadFileEntry(wsId, headCommit, filePath, { fileStatusBadge = null, fileRec = null } = {}) {
    const lookupPath = fileStatusBadge?.origPath || filePath;
    const cacheKey = `${wsId}\0${headCommit}\0${lookupPath}`;
    if (this._headCache.has(cacheKey)) {
      return this._headCache.get(cacheKey);
    }
    // Zero-network fast path ONLY when the file has neither uncommitted Git changes nor unsaved local edits
    if (
      !fileStatusBadge &&
      fileRec &&
      !fileRec.dirty &&
      typeof fileRec.savedSource === 'string' &&
      !fileRec.unsavedLocalBuffer
    ) {
      const entry = { exists: true, content: fileRec.savedSource };
      this._putHeadCache(cacheKey, entry);
      return entry;
    }

    if (this._headInFlight.has(cacheKey)) {
      return this._headInFlight.get(cacheKey);
    }
    const reqPromise = this.api
      .getWorkspaceGitHeadFile(wsId, lookupPath, { silent: true })
      .then((res) => {
        const entry = {
          exists: Boolean(res?.exists),
          content: res?.exists ? String(res.content ?? '') : '',
        };
        const resolvedKey = res?.headCommit
          ? `${wsId}\0${res.headCommit}\0${lookupPath}`
          : cacheKey;
        this._putHeadCache(resolvedKey, entry);
        return entry;
      })
      .finally(() => {
        this._headInFlight.delete(cacheKey);
      });

    this._headInFlight.set(cacheKey, reqPromise);
    return reqPromise;
  }

  scheduleGitGutterDiffSync(delayMs = 140) {
    if (this._diffDebounceTimer) clearTimeout(this._diffDebounceTimer);
    this._diffDebounceTimer = setTimeout(() => {
      this._diffDebounceTimer = 0;
      this.syncActiveGitGutterDiff();
    }, delayMs);
  }

  async syncActiveGitGutterDiff() {
    if (this._diffDebounceTimer) {
      clearTimeout(this._diffDebounceTimer);
      this._diffDebounceTimer = 0;
    }
    const gitCtl = this.getGitController();
    const st = gitCtl?.status;
    const wsId = this.ws.current.id;
    const activePath = this.ws.current.activePath;
    const activeRec = activePath ? this.ws.current.files.get(activePath) : null;

    if (
      !wsId ||
      !activePath ||
      !activeRec ||
      !this.ws.canWriteCurrent ||
      !st?.initialized ||
      !st?.headCommit
    ) {
      this.sourceStudio?.setGitDiffMarkers(null);
      return;
    }

    const badge = gitCtl.fileStatusByPath.get(activePath) || null;
    // Untracked (`U`) or newly added (`A`) files without a prior `origPath` in HEAD omit full-file stripes.
    if (badge && (badge.code === 'U' || badge.code === 'A') && !badge.origPath) {
      this.sourceStudio?.setGitDiffMarkers(null);
      return;
    }

    const lookupPath = badge?.origPath || activePath;
    const cacheKey = `${wsId}\0${st.headCommit}\0${lookupPath}`;
    if (!badge && !activeRec.dirty && !this._headCache.has(cacheKey)) {
      this.sourceStudio?.setGitDiffMarkers(null);
      return;
    }

    const seq = ++this._diffSyncSeq;
    try {
      const headEntry = await this._resolveHeadFileEntry(wsId, st.headCommit, activePath, {
        fileStatusBadge: badge,
        fileRec: activeRec,
      });
      if (
        seq !== this._diffSyncSeq ||
        this.ws.current.id !== wsId ||
        this.ws.current.activePath !== activePath
      ) {
        return;
      }
      if (!headEntry?.exists) {
        this.sourceStudio?.setGitDiffMarkers(null);
        return;
      }
      const currentLive = this.sourceStudio?.textarea?.value ?? activeRec.source;
      const markers = computeGutterDiffMarkers(headEntry.content, currentLive);
      this.sourceStudio?.setGitDiffMarkers(markers.size > 0 ? markers : null);
    } catch {
      if (seq === this._diffSyncSeq) {
        this.sourceStudio?.setGitDiffMarkers(null);
      }
    }
  }

  async openGitDiffDialog(targetPath = this.ws.current.activePath) {
    if (!this.gitDiffDialog || !this.gitDiffBody) return false;
    const gitCtl = this.getGitController();
    const st = gitCtl?.status;
    const wsId = this.ws.current.id;
    if (!wsId || !targetPath || !this.ws.canWriteCurrent || !st?.initialized) {
      this.announce('Git diff is available for initialized writable Git workspaces');
      return false;
    }

    const rec = this.ws.current.files.get(targetPath);
    if (!rec) {
      this.announce(`File ${targetPath} is not loaded in the editor`);
      return false;
    }

    const currentText =
      targetPath === this.ws.current.activePath && this.sourceStudio?.textarea
        ? this.sourceStudio.textarea.value
        : rec.source;

    let baseText = '';
    if (st.headCommit) {
      const badge = gitCtl.fileStatusByPath.get(targetPath) || null;
      if (!badge || (badge.code !== 'U' && badge.code !== 'A')) {
        try {
          const headEntry = await this._resolveHeadFileEntry(wsId, st.headCommit, targetPath, {
            fileStatusBadge: badge,
            fileRec: rec,
          });
          if (headEntry?.exists) {
            baseText = headEntry.content;
          }
        } catch (err) {
          this.announce(`Failed to read HEAD revision: ${err.message}`);
          return false;
        }
      }
    }

    this._activeDiffDialogPath = targetPath;
    const diff = buildUnifiedDiff(baseText, currentText, { contextLines: 3 });

    if (this.gitDiffTitle) {
      this.gitDiffTitle.textContent = `${targetPath} (HEAD → Working Tree)`;
    }
    if (this.gitDiffStats) {
      this.gitDiffStats.replaceChildren();
      const addSpan = document.createElement('span');
      addSpan.className = 'git-diff-stat-add';
      addSpan.textContent = `+${diff.additions}`;
      const sep = document.createTextNode(' / ');
      const delSpan = document.createElement('span');
      delSpan.className = 'git-diff-stat-del';
      delSpan.textContent = `-${diff.deletions}`;
      this.gitDiffStats.append(addSpan, sep, delSpan);
    }

    const frag = document.createDocumentFragment();
    if (diff.hunks.length === 0) {
      const cleanMsg = document.createElement('p');
      cleanMsg.className = 'empty-hint git-diff-empty';
      cleanMsg.textContent = 'Working tree matches HEAD (no line changes).';
      frag.appendChild(cleanMsg);
    } else {
      for (const hunk of diff.hunks) {
        const hdr = document.createElement('div');
        hdr.className = 'git-diff-hunk-hdr';
        hdr.textContent = hunk.header;
        frag.appendChild(hdr);

        for (const row of hunk.rows) {
          const rowEl = document.createElement('div');
          rowEl.className = 'git-diff-row';
          rowEl.dataset.kind = row.kind;

          const oldLn = document.createElement('span');
          oldLn.className = 'git-diff-ln';
          oldLn.textContent = row.oldLine > 0 ? String(row.oldLine) : '';

          const newLn = document.createElement('span');
          newLn.className = 'git-diff-ln';
          newLn.textContent = row.newLine > 0 ? String(row.newLine) : '';

          const sigil = document.createElement('span');
          sigil.className = 'git-diff-sigil';
          sigil.textContent = row.kind === 'add' ? '+' : (row.kind === 'del' ? '-' : ' ');

          const code = document.createElement('span');
          code.textContent = row.text;

          rowEl.append(oldLn, newLn, sigil, code);
          frag.appendChild(rowEl);
        }
      }
      if (diff.truncated) {
        const truncEl = document.createElement('div');
        truncEl.className = 'git-diff-hunk-hdr';
        truncEl.textContent = `… diff preview truncated after ${diff.hunks.length} hunks …`;
        frag.appendChild(truncEl);
      }
    }
    this.gitDiffBody.replaceChildren(frag);
    if (!this.gitDiffDialog.open) {
      this.gitDiffDialog.showModal();
    }
    return true;
  }
}
