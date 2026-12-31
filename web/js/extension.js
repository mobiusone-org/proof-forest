// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Thin Same-Origin UI Extension Host
// Provides read-only snapshots, structural DOM slot mounting, event subscriptions,
// and safe action/HTTP delegation for optional same-origin ES modules (`script-src 'self'`).

import { ApiError, requestJSON, validateSameOriginRelativePath } from './api.js';

export const EXTENSION_SLOTS = Object.freeze([
  'topbar:status',
  'workspace:banner',
  'session:body',
  'prover:footer',
  'git-clone:header',
  'git-settings:header',
  'inspector:footer',
  'help:footer',
]);

export const EXTENSION_EVENTS = Object.freeze([
  'status:changed',
  'workspace:changed',
  'selection:changed',
  'git:changed',
  'environment:restricted',
  'api:error',
]);

const KNOWN_SLOT_SET = new Set(EXTENSION_SLOTS);
const KNOWN_EVENT_SET = new Set(EXTENSION_EVENTS);

export function freezeSnapshot(value, seen = new WeakSet()) {
  if (value === null || value === undefined || typeof value !== 'object') {
    return value;
  }
  if (seen.has(value)) {
    return undefined;
  }
  seen.add(value);
  if (Array.isArray(value)) {
    return Object.freeze(value.map((item) => freezeSnapshot(item, seen)));
  }
  const out = {};
  for (const key of Object.keys(value)) {
    const prop = value[key];
    if (typeof prop === 'function' || typeof prop === 'symbol') continue;
    out[key] = freezeSnapshot(prop, seen);
  }
  return Object.freeze(out);
}

export function formatSequentText(hypotheses, goal) {
  const goalText = String(goal || '').trim();
  const hyps = Array.isArray(hypotheses)
    ? hypotheses
        .filter((h) => h && (h.name || h.type))
        .map((h) => (h.name ? `${h.name} : ${h.type || ''}` : String(h.type || '')))
    : [];
  if (hyps.length === 0) {
    return goalText ? `⊢ ${goalText}` : '⊢';
  }
  return goalText ? `${hyps.join(', ')} ⊢ ${goalText}` : `${hyps.join(', ')} ⊢`;
}

export function buildSelectionSnapshot(node, { activeFile = '', boardStale = false } = {}) {
  if (!node) return null;
  const hypotheses = Array.isArray(node.hypotheses)
    ? node.hypotheses.map((h) => ({
        name: h.name || '',
        type: h.type || '',
        isNew: Boolean(h.isNew),
      }))
    : [];
  const goal = node.goal || '';
  return {
    nodeId: node.id,
    treeId: node.treeId || '',
    treeName: node.treeName || '',
    sequent: formatSequentText(hypotheses, goal),
    hypotheses,
    goal,
    rule: node.ruleLabel || node.rawTactic || node.tactic || '',
    openGoal: node.status === 'open',
    hasError: Boolean(node.hasError),
    boardStale: Boolean(boardStale),
    activeFile: activeFile || '',
    line: node.sourceLine || 0,
  };
}

export function buildWorkspaceSnapshot(
  cur,
  { effectiveEnvironmentId = '', canWrite = false, dirty = false } = {},
) {
  const wsCur = cur || {};
  const gh =
    wsCur.github && typeof wsCur.github === 'object' ? { ...wsCur.github } : null;
  const ver =
    wsCur.verification && typeof wsCur.verification === 'object'
      ? { ...wsCur.verification }
      : null;
  return {
    id: wsCur.id || '',
    title: wsCur.title || '',
    visibility: wsCur.visibility || 'private',
    environmentId: effectiveEnvironmentId || wsCur.environmentId || '',
    activeFile: wsCur.activePath || wsCur.activeFile || '',
    canWrite: Boolean(canWrite),
    dirty: Boolean(dirty),
    gitBranch: wsCur.gitBranch || '',
    gitRemoteUrl: wsCur.gitRemoteUrl || '',
    github: gh,
    verification: ver,
  };
}

export function buildGitSnapshot(rawStatus) {
  const st = rawStatus || null;
  return {
    initialized: Boolean(st?.initialized),
    branch: st?.branch || '',
    remoteUrl: st?.remoteUrl || '',
    clean: st ? Boolean(st.clean) : true,
    ahead: Number(st?.ahead || 0),
    behind: Number(st?.behind || 0),
  };
}

export class ExtensionHost {
  constructor({
    root = globalThis.document,
    getStatus = () => ({}),
    getWorkspace = () => ({}),
    getSelection = () => null,
    getGitStatus = () => ({}),
    actions = {},
    onSlotChanged = null,
    importer = (url) => import(url),
  } = {}) {
    this._root = root;
    this._getStatus = getStatus;
    this._getWorkspace = getWorkspace;
    this._getSelection = getSelection;
    this._getGitStatus = getGitStatus;
    this._onSlotChanged = typeof onSlotChanged === 'function' ? onSlotChanged : null;
    this._importer = importer;

    this._listeners = new Map();
    this._slotCleanups = new Map();
    this._slotGen = new Map();
    this._mountedSlots = new Set();
    this._lastStateSig = new Map();
    this._loadedUrls = new Set();

    const safeAction = (fn) => (...args) => (typeof fn === 'function' ? fn(...args) : undefined);

    this.facade = Object.freeze({
      getStatus: () => freezeSnapshot(this._getStatus()),
      getWorkspace: () => freezeSnapshot(this._getWorkspace()),
      getSelection: () => freezeSnapshot(this._getSelection()),
      getGitStatus: () => freezeSnapshot(this._getGitStatus()),

      slots: Object.freeze({
        mount: (slotName, nodeOrFactory) => this.mountSlot(slotName, nodeOrFactory),
        unmount: (slotName) => this.unmountSlot(slotName),
      }),

      events: Object.freeze({
        on: (type, listener) => this.on(type, listener),
      }),

      actions: Object.freeze({
        announce: safeAction(actions.announce),
        refreshStatus: safeAction(actions.refreshStatus),
        refreshWorkspaces: safeAction(actions.refreshWorkspaces),
        openWorkspace: safeAction(actions.openWorkspace),
        fillGitCloneForm: safeAction(actions.fillGitCloneForm),
        applyTactic: safeAction(actions.applyTactic),
        insertSourceText: safeAction(actions.insertSourceText),
        prepareForNavigation: async (...args) =>
          typeof actions.prepareForNavigation === 'function'
            ? await actions.prepareForNavigation(...args)
            : { savedOnServer: false, draftPersisted: false },
      }),

      http: Object.freeze({
        requestJSON: async (url, options = {}) => {
          const cleanPath = validateSameOriginRelativePath(url);
          if (!cleanPath) {
            throw new ApiError(
              'Extension HTTP requests must use a same-origin relative path starting with "/"',
              0,
            );
          }
          return requestJSON(cleanPath, {
            ...options,
            silent: options.silent ?? true,
          });
        },
      }),
    });
  }

  _findSlotElement(slotName) {
    if (!KNOWN_SLOT_SET.has(slotName) || !this._root?.querySelector) return null;
    return this._root.querySelector(`[data-ext-slot="${slotName}"]`);
  }

  isSlotMounted(slotName) {
    return this._mountedSlots.has(slotName);
  }

  mountSlot(slotName, nodeOrFactory) {
    if (!KNOWN_SLOT_SET.has(slotName)) {
      console.warn(`[ProofForest] Unknown UI extension slot "${slotName}".`);
      return () => {};
    }
    const container = this._findSlotElement(slotName);
    if (!container) {
      return () => {};
    }

    const gen = (this._slotGen.get(slotName) || 0) + 1;
    this._slotGen.set(slotName, gen);
    this._runSlotCleanup(slotName);
    container.replaceChildren();
    container.hidden = false;

    try {
      if (typeof nodeOrFactory === 'function') {
        const ret = nodeOrFactory(container);
        if (typeof ret === 'function') {
          this._slotCleanups.set(slotName, ret);
        } else if (ret && typeof ret === 'object' && typeof ret.nodeType === 'number' && !container.contains(ret)) {
          container.replaceChildren(ret);
        }
      } else if (nodeOrFactory && typeof nodeOrFactory === 'object' && typeof nodeOrFactory.nodeType === 'number') {
        container.replaceChildren(nodeOrFactory);
      } else if (typeof nodeOrFactory === 'string' && nodeOrFactory) {
        container.replaceChildren(nodeOrFactory);
      }
    } catch (err) {
      console.warn(`[ProofForest] UI extension failed mounting slot "${slotName}":`, err);
      container.replaceChildren();
    }

    const hasContent = container.childNodes.length > 0;
    container.hidden = !hasContent;
    if (hasContent) {
      this._mountedSlots.add(slotName);
    } else {
      this._mountedSlots.delete(slotName);
    }
    this._onSlotChanged?.(slotName, hasContent);
    return () => {
      if (this._slotGen.get(slotName) === gen) {
        this.unmountSlot(slotName);
      }
    };
  }

  unmountSlot(slotName) {
    if (!KNOWN_SLOT_SET.has(slotName)) return false;
    this._slotGen.set(slotName, (this._slotGen.get(slotName) || 0) + 1);
    this._runSlotCleanup(slotName);
    const container = this._findSlotElement(slotName);
    const wasMounted = this._mountedSlots.delete(slotName);
    if (container) {
      container.replaceChildren();
      container.hidden = true;
    }
    if (wasMounted) {
      this._onSlotChanged?.(slotName, false);
    }
    return wasMounted;
  }

  _runSlotCleanup(slotName) {
    const cleanup = this._slotCleanups.get(slotName);
    if (!cleanup) return;
    this._slotCleanups.delete(slotName);
    try {
      cleanup();
    } catch (err) {
      console.warn(`[ProofForest] UI extension cleanup failed for slot "${slotName}":`, err);
    }
  }

  on(type, listener) {
    if (!KNOWN_EVENT_SET.has(type) || typeof listener !== 'function') {
      return () => {};
    }
    let bucket = this._listeners.get(type);
    if (!bucket) {
      bucket = new Set();
      this._listeners.set(type, bucket);
    }
    bucket.add(listener);
    return () => {
      bucket.delete(listener);
    };
  }

  emit(type, payload) {
    const bucket = this._listeners.get(type);
    if (!bucket || bucket.size === 0) {
      return { handled: false };
    }
    const snapshot = freezeSnapshot(payload);
    let handled = false;
    for (const listener of [...bucket]) {
      try {
        const res = listener(snapshot);
        if (res && typeof res === 'object' && res.handled === true) {
          handled = true;
        }
      } catch (err) {
        console.warn(`[ProofForest] UI extension listener failed on "${type}":`, err);
      }
    }
    return { handled };
  }

  emitState(type, payload) {
    let sig = null;
    try {
      sig = JSON.stringify(payload ?? null);
    } catch {
      return this.emit(type, payload);
    }
    if (this._lastStateSig.get(type) === sig) {
      return { handled: false };
    }
    this._lastStateSig.set(type, sig);
    return this.emit(type, payload);
  }

  async loadModule(rawUrl) {
    if (rawUrl === undefined || rawUrl === null || String(rawUrl).trim() === '') {
      return false;
    }
    const cleanUrl = validateSameOriginRelativePath(String(rawUrl));
    if (!cleanUrl) {
      console.warn('[ProofForest] Ignored invalid non-same-origin uiExtensionUrl:', rawUrl);
      return false;
    }
    if (this._loadedUrls.has(cleanUrl)) {
      return true;
    }
    this._loadedUrls.add(cleanUrl);

    try {
      const mod = await this._importer(cleanUrl);
      if (typeof mod?.register !== 'function') {
        console.warn(`[ProofForest] UI extension "${cleanUrl}" must export a register(host) function.`);
        return false;
      }
      await mod.register(this.facade);
      return true;
    } catch (err) {
      console.warn(`[ProofForest] Failed to initialize UI extension "${cleanUrl}":`, err);
      return false;
    }
  }
}
