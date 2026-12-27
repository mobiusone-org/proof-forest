// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Lightweight Non-Modal Onboarding Tour Controller
// Built for software engineers: non-blocking `popover="manual"` card tethered via CSS Anchor Positioning
// (with viewport-clamped JS fallback), zero focus hijack on initial load, 1-click Skip / Esc dismissal,
// modal `<dialog>` auto-suspension, WCAG 2.4.11 focus-not-obscured dodging, and live workspace feedback.

import { isPopoverElementOpen, hidePopoverElement } from './editor.js';
import { clamp, escapeHTML } from './math.js';

export const TUTORIAL_STORAGE_KEY = 'proof-forest.tutorial.v1';

let cachedSupportsDisplayTransition;
let cachedSupportsAnchorArea;

function supportsCssAnchorArea() {
  if (cachedSupportsAnchorArea !== undefined) return cachedSupportsAnchorArea;
  cachedSupportsAnchorArea =
    typeof CSS !== 'undefined' && Boolean(CSS.supports?.('position-area: block-end'));
  return cachedSupportsAnchorArea;
}

function canTransitionDisplay() {
  if (cachedSupportsDisplayTransition !== undefined) return cachedSupportsDisplayTransition;
  if (
    typeof window === 'undefined' ||
    typeof getComputedStyle !== 'function' ||
    !window.CSS?.supports?.('transition-behavior', 'allow-discrete') ||
    !document?.body
  ) {
    return false;
  }
  const probe = document.createElement('div');
  probe.style.cssText = 'transition: display 1s allow-discrete !important; display: block;';
  document.body.appendChild(probe);
  getComputedStyle(probe).display;
  probe.style.display = 'none';
  cachedSupportsDisplayTransition = getComputedStyle(probe).display === 'block';
  probe.remove();
  return cachedSupportsDisplayTransition;
}

function supportsTopLayerExit() {
  return (
    typeof window !== 'undefined' &&
    Boolean(window.CSS?.supports?.('overlay', 'auto')) &&
    canTransitionDisplay()
  );
}

function rectsOverlap(a, b, pad = 6) {
  if (!a || !b || a.width <= 0 || a.height <= 0 || b.width <= 0 || b.height <= 0) return false;
  return (
    a.left < b.right + pad &&
    a.right > b.left - pad &&
    a.top < b.bottom + pad &&
    a.bottom > b.top - pad
  );
}

export function buildTutorialSteps(shortcuts = { mod: '⌘', shiftPrefix: '⇧' }) {
  const mod = shortcuts.mod || '⌘';
  const shiftPrefix = shortcuts.shiftPrefix || '⇧';
  return [
    {
      id: 'forest',
      stepLabel: 'Derivation Trees',
      anchor: 'stage',
      targetSelector: '.stage-top-left',
      placement: 'below-start',
      title: 'Proofs as Interactive Derivation Trees',
      bodyHtml:
        'Each Lean 4 declaration elaborates into a Gentzen tree (<span class="tutorial-math">Γ ⊢ φ</span>): conclusions sit at the root bar, tactic steps stack above, and open <code>sorry</code> goals highlight in amber.',
      shortcuts: [
        { keys: ['Right-Drag'], label: 'Pan canvas (or 2-finger scroll)' },
        { keys: ['Wheel', 'Pinch'], label: 'Zoom around cursor' },
        { keys: ['F'], label: 'Fit entire forest in viewport' },
      ],
    },
    {
      id: 'inspector',
      stepLabel: 'Kernel Rules',
      anchor: 'inspector',
      targetSelector: '#inspector-pane',
      placement: 'left-start',
      title: 'Type-Directed Rules & Sandboxed Kernel',
      bodyHtml:
        'Select or right-click any open <code>sorry</code> to inspect its context <span class="tutorial-math">Γ</span> and apply synthesized rules or raw Lean 4 tactics. Every edit patches <code>.lean</code> and verifies in the kernel.',
      shortcuts: [
        { keys: ['Click'], label: 'Inspect context Γ & rule chips' },
        { keys: ['Right-Click'], label: 'Open contextual rule menu' },
        { keys: [`${mod}Z`], label: 'Undo tree & .lean step atomically' },
      ],
    },
    {
      id: 'whiteboard',
      stepLabel: 'Refactoring',
      anchor: 'toolbar',
      targetSelector: '#board-toolbar',
      placement: 'above-center',
      title: 'Wire Lemmas, Detach Branches & Extract',
      bodyHtml:
        'Drag a proven theorem’s <code>○</code> port onto an open <code>sorry</code> to apply it as a lemma. Drag any premise to detach deep subtrees, or extract subgoals as standalone theorems.',
      shortcuts: [
        { keys: ['Drag ○'], label: 'Apply proven theorem to sorry' },
        { keys: ['T', 'N', `${shiftPrefix}N`], label: 'New theorem tree / canvas notes' },
        { keys: ['V'], label: 'Marquee multi-select on board' },
      ],
    },
    {
      id: 'roundtrip',
      stepLabel: 'Code & Git',
      anchor: 'layout',
      targetSelector: '#layout-switch',
      placement: 'below-end',
      title: '1:1 Source Sync, Pure .lean & Git',
      bodyHtml:
        'Board and Code views stay bidirectionally linked by line. Spatial layout saves to <code>.proof-forest.json</code> sidecars, keeping <code>.lean</code> files pure for <code>lake</code> and Git.',
      shortcuts: [
        { keys: [`${mod}\\`], label: 'Toggle Board / Code primary view' },
        { keys: [`${mod}↵`], label: 'Re-elaborate edited .lean source' },
        { keys: ['\\to + Space'], label: 'Expand Unicode math (→, ∀, ¬)' },
      ],
    },
  ];
}

export class TutorialController {
  constructor({
    shortcuts,
    isCompactViewport,
    getState,
    findFirstOpenGoalNode,
    onFocusOpenGoal,
    onFitForest,
    onInspectOpenGoal,
    onToggleLinks,
    onToggleLayoutMode,
    announceStatus,
  }) {
    this.shortcuts = shortcuts || { mod: '⌘', shiftPrefix: '⇧' };
    this.steps = buildTutorialSteps(this.shortcuts);
    this.isCompactViewport = isCompactViewport || (() => false);
    this.getState = getState || (() => null);
    this.findFirstOpenGoalNode = findFirstOpenGoalNode || (() => null);
    this.onFocusOpenGoal = onFocusOpenGoal || (() => {});
    this.onFitForest = onFitForest || (() => {});
    this.onInspectOpenGoal = onInspectOpenGoal || (() => {});
    this.onToggleLinks = onToggleLinks || (() => {});
    this.onToggleLayoutMode = onToggleLayoutMode || (() => {});
    this.announceStatus = announceStatus || (() => {});

    this.popover = document.getElementById('tutorial-popover');
    this.kickerEl = document.getElementById('tutorial-step-kicker');
    this.titleEl = document.getElementById('tutorial-title');
    this.bodyEl = document.getElementById('tutorial-body');
    this.shortcutsEl = document.getElementById('tutorial-shortcuts');
    this.actionBarEl = document.getElementById('tutorial-action-bar');
    this.actionHintEl = document.getElementById('tutorial-action-hint');
    this.tryBtn = document.getElementById('btn-tutorial-try');
    this.tryBtnLabel = document.getElementById('btn-tutorial-try-label');
    this.skipBtn = document.getElementById('btn-tutorial-skip');
    this.prevBtn = document.getElementById('btn-tutorial-prev');
    this.nextBtn = document.getElementById('btn-tutorial-next');
    this.dotsWrap = document.getElementById('tutorial-dots');
    this.startFromHelpBtn = document.getElementById('btn-start-tour-from-help');
    this.helpDialog = document.getElementById('help-dialog');
    this.helpTriggerBtn = document.getElementById('btn-open-help');
    this.modalDialogs = Array.from(document.querySelectorAll('dialog'));
    this.targetElsByStepId = new Map(
      this.steps.map((s) => [s.id, s.targetSelector ? document.querySelector(s.targetSelector) : null]),
    );

    this.stepIndex = 0;
    this.active = false;
    this.suspendedForModal = false;
    this.closingPromise = null;
    this.returnFocusEl = null;
    this._runSeq = 0;
    this._posRaf = 0;
    this.completedSignals = {
      selectedOpenGoal: false,
      mutatedProof: false,
      toggledLinks: false,
      toggledLayout: false,
    };

    this._buildStepDots();
    this._bindEvents();
  }

  get isOpen() {
    return Boolean(this.active && !this.suspendedForModal && isPopoverElementOpen(this.popover));
  }

  hasSeenTutorial() {
    try {
      return Boolean(localStorage.getItem(TUTORIAL_STORAGE_KEY));
    } catch {
      return false;
    }
  }

  markSeen(reason = 'dismissed') {
    try {
      localStorage.setItem(TUTORIAL_STORAGE_KEY, reason);
    } catch {}
  }

  maybeAutoStart({ urlSearch = window.location.search, canExecute = true } = {}) {
    if (!this.popover || !canExecute) return false;
    const params = new URLSearchParams(urlSearch || '');
    const forceTour = params.get('tour') === '1';
    if (!forceTour && this.hasSeenTutorial()) {
      return false;
    }
    // Never hijack keyboard focus on automatic initial page load
    this.start({ stepIndex: 0, focusOnOpen: false, triggerEl: null });
    return true;
  }

  start({ stepIndex = 0, focusOnOpen = true, triggerEl = null, resetSignals = true } = {}) {
    if (!this.popover) return;
    const seq = ++this._runSeq;
    this.popover.removeAttribute('data-closing');
    this.popover.removeAttribute('data-dodge');
    this.active = true;
    this.suspendedForModal = false;
    if (resetSignals) {
      this.completedSignals = {
        selectedOpenGoal: false,
        mutatedProof: false,
        toggledLinks: false,
        toggledLayout: false,
      };
    }
    if (triggerEl instanceof HTMLElement) {
      this.returnFocusEl = triggerEl;
    }
    this.stepIndex = clamp(Number(stepIndex) || 0, 0, this.steps.length - 1);

    this._syncOpenGoalSignalFromState();
    this._renderCurrentStep();

    if (this._isAnyModalDialogOpen()) {
      this.suspendedForModal = true;
      return;
    }

    this._showPopoverElement();
    this.refreshPosition();

    if (focusOnOpen) {
      requestAnimationFrame(() => {
        if (seq === this._runSeq && this.isOpen) {
          this.nextBtn?.focus({ preventScroll: true });
        }
      });
    }
  }

  async dismiss({ reason = 'dismissed', restoreFocus = false, announce = true } = {}) {
    if (!this.popover || (!this.active && !isPopoverElementOpen(this.popover))) return;
    const seq = ++this._runSeq;
    const hadFocusInside = this.popover.contains(document.activeElement);
    this.active = false;
    this.suspendedForModal = false;
    this.markSeen(reason);

    await this._closePopoverAnimated();
    if (seq !== this._runSeq) return;

    if (announce) {
      this.announceStatus(
        reason === 'completed'
          ? 'Quick tour completed — reopen anytime from Help (?)'
          : 'Quick tour skipped — reopen anytime from Help (?)',
      );
    }

    if (restoreFocus || hadFocusInside) {
      const fallbackFocus =
        (this.returnFocusEl && this.returnFocusEl.isConnected && !this.returnFocusEl.closest('dialog:not([open])'))
          ? this.returnFocusEl
          : this.helpTriggerBtn;
      this.returnFocusEl = null;
      fallbackFocus?.focus?.({ preventScroll: true });
    } else {
      this.returnFocusEl = null;
    }
  }

  goToStep(nextIndex, { keepFocus = true } = {}) {
    if (!this.popover || !this.active) return;
    const clamped = clamp(Number(nextIndex) || 0, 0, this.steps.length - 1);
    if (clamped === this.stepIndex) return;
    const focusWasPrev = keepFocus && document.activeElement === this.prevBtn;
    this.stepIndex = clamped;
    this.popover.removeAttribute('data-dodge');
    this._renderCurrentStep();
    this.refreshPosition();

    if (focusWasPrev && clamped === 0) {
      this.nextBtn?.focus({ preventScroll: true });
    }
  }

  next() {
    if (this.stepIndex >= this.steps.length - 1) {
      this.dismiss({ reason: 'completed', restoreFocus: true });
      return;
    }
    this.goToStep(this.stepIndex + 1);
  }

  prev() {
    if (this.stepIndex <= 0) return;
    this.goToStep(this.stepIndex - 1);
  }

  notifyNodeSelected(node) {
    const wasSelected = this.completedSignals.selectedOpenGoal;
    if (node?.status === 'open') {
      this.completedSignals.selectedOpenGoal = true;
    }
    if (
      this.isOpen &&
      (this.stepIndex <= 1 || this.completedSignals.selectedOpenGoal !== wasSelected)
    ) {
      this._renderStepDynamicControls();
    }
  }

  notifyForestApplied() {
    this._syncOpenGoalSignalFromState();
    if (this.isOpen) {
      this._renderStepDynamicControls();
    }
  }

  notifyProofMutated() {
    this.completedSignals.mutatedProof = true;
    if (this.isOpen) {
      this._renderStepDynamicControls();
    }
  }

  notifyLinksToggled(showLinks) {
    if (showLinks) {
      this.completedSignals.toggledLinks = true;
    }
    if (this.isOpen && this.stepIndex === 2) {
      this._renderStepDynamicControls();
    }
  }

  notifyLayoutModeChanged() {
    if (this.active) {
      this.completedSignals.toggledLayout = true;
    }
    if (this.isOpen) {
      this._renderStepDynamicControls();
      this.refreshPosition();
      this.scheduleRefreshPosition();
    }
  }

  notifyLayoutGeometryChanged() {
    if (this.isOpen) {
      this.scheduleRefreshPosition();
    }
  }

  scheduleRefreshPosition() {
    if (this._posRaf || !this.isOpen) return;
    this._posRaf = requestAnimationFrame(() => {
      this._posRaf = 0;
      this.refreshPosition();
    });
  }

  handleStorageEvent(e) {
    if (e.key === TUTORIAL_STORAGE_KEY && e.newValue && this.active) {
      this.active = false;
      this.suspendedForModal = false;
      hidePopoverElement(this.popover);
    }
  }

  _isAnyModalDialogOpen() {
    for (let i = 0; i < this.modalDialogs.length; i++) {
      if (this.modalDialogs[i].open) return true;
    }
    return false;
  }

  syncModalDialogState() {
    if (!this.active || !this.popover) return;
    const anyModalOpen = this._isAnyModalDialogOpen();
    if (anyModalOpen && !this.suspendedForModal) {
      this.suspendedForModal = true;
      hidePopoverElement(this.popover);
    } else if (!anyModalOpen && this.suspendedForModal) {
      this.suspendedForModal = false;
      this._renderCurrentStep();
      this._showPopoverElement();
      this.refreshPosition();
    }
  }

  refreshPosition() {
    if (!this.isOpen || !this.popover) return;
    const step = this.steps[this.stepIndex];
    if (!step) return;

    const dodge = this.popover.getAttribute('data-dodge');
    if (dodge === 'floating' || dodge === 'floating-left') {
      this.popover.setAttribute('data-anchor', dodge);
      this._clearInlineFallbackPosition();
      return;
    }

    if (this.isCompactViewport()) {
      this.popover.setAttribute('data-anchor', 'floating');
      this._clearInlineFallbackPosition();
      return;
    }

    const primaryTarget = this.targetElsByStepId.get(step.id) || null;
    const primaryRect = primaryTarget?.getBoundingClientRect?.() || null;
    const primaryVisible = Boolean(primaryRect && primaryRect.width > 0 && primaryRect.height > 0);

    if (!primaryVisible) {
      this.popover.setAttribute('data-anchor', 'floating');
      this._clearInlineFallbackPosition();
      return;
    }

    this.popover.setAttribute('data-anchor', step.anchor);

    if (supportsCssAnchorArea() && !this.popover.classList.contains('is-manual-open')) {
      this._clearInlineFallbackPosition();
      return;
    }

    this._applyViewportClampedFallback(primaryRect, step.placement);
  }

  _clearInlineFallbackPosition() {
    if (!this.popover) return;
    this.popover.style.removeProperty('inset');
    this.popover.style.removeProperty('translate');
  }

  _applyViewportClampedFallback(targetRect, placement) {
    if (!this.popover || typeof window === 'undefined') return;
    const popRect = this.popover.getBoundingClientRect();
    const popW = popRect.width || 356;
    const popH = popRect.height || 236;
    const margin = 12;
    const gap = 10;

    let left = margin;
    let top = margin;

    if (placement === 'left-start') {
      const candidateLeft = targetRect.left - popW - gap;
      left = candidateLeft >= margin ? candidateLeft : targetRect.right + gap;
      top = targetRect.top + 8;
    } else if (placement === 'above-center') {
      left = targetRect.left + targetRect.width * 0.5 - popW * 0.5;
      const candidateTop = targetRect.top - popH - gap;
      top = candidateTop >= margin ? candidateTop : targetRect.bottom + gap;
    } else if (placement === 'below-end') {
      left = targetRect.right - popW;
      const candidateTop = targetRect.bottom + gap;
      top = candidateTop + popH + margin <= window.innerHeight ? candidateTop : targetRect.top - popH - gap;
    } else {
      // 'below-start'
      left = targetRect.left;
      const candidateTop = targetRect.bottom + gap;
      top = candidateTop + popH + margin <= window.innerHeight ? candidateTop : targetRect.top - popH - gap;
    }

    const clampedLeft = clamp(Math.round(left), margin, Math.max(margin, window.innerWidth - popW - margin));
    const clampedTop = clamp(Math.round(top), margin, Math.max(margin, window.innerHeight - popH - margin));
    this.popover.style.inset = `${clampedTop}px auto auto ${clampedLeft}px`;
    this.popover.style.translate = '0 0';
  }

  _syncOpenGoalSignalFromState() {
    const st = this.getState();
    const selId = st?.ui?.selectedNodeId;
    const selNode = selId ? st?.scene?.nodesById?.get(selId) : null;
    if (selNode?.status === 'open') {
      this.completedSignals.selectedOpenGoal = true;
    }
  }

  _buildStepDots() {
    if (!this.dotsWrap) return;
    const frag = document.createDocumentFragment();
    this.steps.forEach((step, idx) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'tutorial-dot-btn';
      btn.dataset.tourStep = String(idx);
      btn.setAttribute('aria-label', `Step ${idx + 1} of ${this.steps.length}: ${step.stepLabel}`);
      const pip = document.createElement('span');
      pip.className = 'tutorial-dot-pip';
      pip.setAttribute('aria-hidden', 'true');
      btn.appendChild(pip);
      frag.appendChild(btn);
    });
    this.dotsWrap.replaceChildren(frag);
  }

  _renderCurrentStep() {
    const step = this.steps[this.stepIndex];
    if (!step || !this.popover) return;

    if (this.kickerEl) {
      this.kickerEl.textContent = `${this.stepIndex + 1} / ${this.steps.length} · ${step.stepLabel.toUpperCase()}`;
    }
    if (this.titleEl) {
      this.titleEl.textContent = step.title;
    }
    if (this.bodyEl) {
      this.bodyEl.innerHTML = step.bodyHtml;
    }
    if (this.shortcutsEl) {
      this.shortcutsEl.innerHTML = step.shortcuts
        .map(
          (item) =>
            `<div class="tutorial-shortcut-row"><dt>${item.keys
              .map((k) => `<kbd>${escapeHTML(k)}</kbd>`)
              .join('<span class="tutorial-kbd-sep">/</span>')}</dt><dd>${escapeHTML(item.label)}</dd></div>`,
        )
        .join('');
    }

    if (this.dotsWrap) {
      this.dotsWrap.querySelectorAll('.tutorial-dot-btn').forEach((btn, idx) => {
        if (idx === this.stepIndex) {
          btn.setAttribute('aria-current', 'step');
        } else {
          btn.removeAttribute('aria-current');
        }
      });
    }

    if (this.prevBtn) {
      this.prevBtn.disabled = this.stepIndex === 0;
    }
    if (this.nextBtn) {
      const isLast = this.stepIndex === this.steps.length - 1;
      this.nextBtn.textContent = isLast ? 'Done' : 'Next';
    }

    this._renderStepDynamicControls();
  }

  _renderStepDynamicControls() {
    const step = this.steps[this.stepIndex];
    if (!step) return;
    const st = this.getState();
    const openNode = this.findFirstOpenGoalNode();
    const selNode = st?.ui?.selectedNodeId ? st?.scene?.nodesById?.get(st.ui.selectedNodeId) : null;

    let tryLabel = '';
    let hintText = '';
    let isDone = false;

    if (step.id === 'forest') {
      tryLabel = openNode ? 'Focus sorry' : 'Fit Forest';
      isDone = Boolean(selNode?.status === 'open' || this.completedSignals.selectedOpenGoal);
      hintText = isDone
        ? 'Open sorry goal selected on canvas'
        : (openNode ? `Open goal in ${openNode.treeName}` : 'Center derivation forest in view');
    } else if (step.id === 'inspector') {
      tryLabel = openNode ? 'Inspect sorry' : 'Fit Forest';
      isDone = Boolean(this.completedSignals.mutatedProof);
      hintText = isDone
        ? 'Tactic verified by Lean 4 kernel'
        : (openNode ? 'Open synthesized rules in Inspector' : 'Select any sequent to inspect Γ');
    } else if (step.id === 'whiteboard') {
      const linksOn = Boolean(st?.ui?.showLinks);
      tryLabel = linksOn ? 'Hide Links' : 'Show Links';
      isDone = Boolean(linksOn || this.completedSignals.toggledLinks);
      hintText = linksOn
        ? 'Cross-theorem dependency wires active'
        : 'Preview cross-theorem call-graph wires';
    } else if (step.id === 'roundtrip') {
      const mode = st?.ui?.layoutMode === 'code' ? 'code' : 'board';
      tryLabel = mode === 'board' ? 'Code View' : 'Board View';
      isDone = Boolean(this.completedSignals.toggledLayout);
      hintText = isDone
        ? `Active mode: ${mode === 'code' ? 'Code Studio' : 'Derivation Board'}`
        : 'Preview 1:1 synchronized layout switch';
    }

    if (this.tryBtn && this.tryBtnLabel) {
      this.tryBtnLabel.textContent = tryLabel;
    }
    if (this.actionBarEl) {
      this.actionBarEl.toggleAttribute('data-done', isDone);
    }
    if (this.actionHintEl) {
      this.actionHintEl.textContent = hintText;
    }
  }

  _runStepAction() {
    const step = this.steps[this.stepIndex];
    if (!step) return;
    if (step.id === 'forest') {
      const openNode = this.findFirstOpenGoalNode();
      if (openNode) {
        this.completedSignals.selectedOpenGoal = true;
        this.onFocusOpenGoal(openNode);
      } else {
        this.onFitForest();
      }
      this._renderStepDynamicControls();
    } else if (step.id === 'inspector') {
      const openNode = this.findFirstOpenGoalNode();
      if (openNode) {
        this.completedSignals.selectedOpenGoal = true;
        this.onInspectOpenGoal(openNode);
      } else {
        this.onFitForest();
      }
      this._renderStepDynamicControls();
      this.refreshPosition();
    } else if (step.id === 'whiteboard') {
      this.completedSignals.toggledLinks = true;
      this.onToggleLinks();
      this._renderStepDynamicControls();
    } else if (step.id === 'roundtrip') {
      this.onToggleLayoutMode();
    }
  }

  _showPopoverElement() {
    if (!this.popover || isPopoverElementOpen(this.popover)) return;
    if (typeof this.popover.showPopover === 'function') {
      try {
        this.popover.showPopover();
      } catch {}
    } else {
      this.popover.classList.add('is-manual-open');
    }
  }

  async _closePopoverAnimated() {
    if (!this.popover || !isPopoverElementOpen(this.popover)) return;
    if (this.closingPromise) {
      await this.closingPromise;
      return;
    }
    this.closingPromise = (async () => {
      if (!supportsTopLayerExit() && typeof this.popover.getAnimations === 'function') {
        this.popover.setAttribute('data-closing', '');
        const animations = this.popover.getAnimations({ subtree: true });
        if (animations.length > 0) {
          await Promise.race([
            Promise.allSettled(animations.map((a) => a.finished)),
            new Promise((r) => setTimeout(r, 320)),
          ]);
        }
        this.popover.removeAttribute('data-closing');
      }
      if (!this.active) {
        hidePopoverElement(this.popover);
      }
    })();
    try {
      await this.closingPromise;
    } finally {
      this.closingPromise = null;
    }
  }

  _bindEvents() {
    if (!this.popover) return;

    this.skipBtn?.addEventListener('click', (e) => {
      e.preventDefault();
      this.dismiss({ reason: 'dismissed', restoreFocus: true });
    });

    this.prevBtn?.addEventListener('click', () => {
      this.prev();
    });

    this.nextBtn?.addEventListener('click', () => {
      this.next();
    });

    this.tryBtn?.addEventListener('click', () => {
      this._runStepAction();
    });

    this.dotsWrap?.addEventListener('click', (e) => {
      const btn = e.target.closest('[data-tour-step]');
      if (!btn) return;
      this.goToStep(Number(btn.dataset.tourStep));
    });

    this.popover.addEventListener('keydown', (e) => {
      if (e.key === 'Escape') {
        e.preventDefault();
        e.stopPropagation();
        this.dismiss({ reason: 'dismissed', restoreFocus: true });
        return;
      }
      if (!e.metaKey && !e.ctrlKey && !e.altKey) {
        if (e.key === 'ArrowRight') {
          e.preventDefault();
          if (this.stepIndex < this.steps.length - 1) {
            this.goToStep(this.stepIndex + 1);
          }
        } else if (e.key === 'ArrowLeft') {
          e.preventDefault();
          if (this.stepIndex > 0) {
            this.goToStep(this.stepIndex - 1);
          }
        }
      }
    });

    this.startFromHelpBtn?.addEventListener('click', () => {
      if (this.helpDialog?.open) {
        this.helpDialog.close();
      }
      this.start({
        stepIndex: 0,
        focusOnOpen: true,
        triggerEl: this.helpTriggerBtn,
      });
    });

    // Automatically pause the non-modal tour card whenever any modal <dialog> opens
    const observeDialogs = () => {
      this.modalDialogs.forEach((dlg) => {
        dlg.addEventListener('close', () => {
          requestAnimationFrame(() => this.syncModalDialogState());
        });
      });
      if (typeof MutationObserver === 'function') {
        const mo = new MutationObserver(() => this.syncModalDialogState());
        this.modalDialogs.forEach((dlg) => {
          mo.observe(dlg, { attributes: true, attributeFilter: ['open'] });
        });
      }
    };
    observeDialogs();

    // WCAG 2.4.11 Focus Not Obscured: if keyboard focus lands on an outside control
    // overlapped by the non-modal tour popover, dodge to the floating corner.
    document.addEventListener('focusin', (e) => {
      if (!this.isOpen || !this.popover) return;
      const target = e.target;
      if (!(target instanceof HTMLElement) || this.popover.contains(target)) return;
      if (target === document.body || target === document.documentElement || target.id === 'lean-editor') return;
      const popRect = this.popover.getBoundingClientRect();
      const targetRect = target.getBoundingClientRect();
      if (rectsOverlap(popRect, targetRect, 4)) {
        const nextDodge = this.popover.getAttribute('data-anchor') === 'floating' ? 'floating-left' : 'floating';
        this.popover.setAttribute('data-dodge', nextDodge);
        if (nextDodge === 'floating-left') {
          this.popover.setAttribute('data-anchor', 'floating-left');
          this._clearInlineFallbackPosition();
        } else {
          this.refreshPosition();
        }
      }
    });
  }
}
