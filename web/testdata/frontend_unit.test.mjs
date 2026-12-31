// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { afterEach, describe, it } from 'node:test';

import {
  ApiError,
  api,
  createActionableErrorLink,
  requestJSON,
  setApiErrorObserver,
  uploadBinary,
  validateSameOriginRelativePath,
} from '../js/api.js';
import { createSvgSpriteIcon } from '../js/math.js';
import { ExtensionHost, buildWorkspaceSnapshot } from '../js/extension.js';
import {
  DEFAULT_LICENSE_SPDX,
  DEFAULT_SOURCE_URL,
  WorkspaceController,
  chooseInitialWorkspaceFile,
  formatBuildAboutMeta,
  githubDraftMatchesUrl,
  inferWorkspaceAutoEnvironment,
  normalizeGitHubSnapshotMeta,
  parseUrlGitHubParams,
  resolvePassiveElaborationSkipReason,
  sanitizeExternalSourceUrl,
  sourceHasProofDeclaration,
} from '../js/workspace.js';

const originalFetch = globalThis.fetch;
const originalLocation = globalThis.location;
const originalLocalStorage = globalThis.localStorage;
const originalDocument = globalThis.document;

function createMemoryStorage({ failWrites = false } = {}) {
  const store = new Map();
  return {
    getItem(key) {
      return store.has(key) ? store.get(key) : null;
    },
    setItem(key, value) {
      if (failWrites) {
        throw new Error('QuotaExceededError');
      }
      store.set(String(key), String(value));
    },
    removeItem(key) {
      store.delete(String(key));
    },
    clear() {
      store.clear();
    },
  };
}

function createFakeResponse({
  status = 200,
  ok = status >= 200 && status < 300,
  redirected = false,
  contentType = 'application/json',
  bodyText = '',
  jsonValue = undefined,
} = {}) {
  const headers = new Headers();
  if (contentType) {
    headers.set('content-type', contentType);
  }
  return {
    status,
    ok,
    redirected,
    headers,
    async json() {
      if (jsonValue !== undefined) {
        return jsonValue;
      }
      return JSON.parse(bodyText);
    },
  };
}

afterEach(() => {
  globalThis.fetch = originalFetch;
  if (originalLocation === undefined) {
    delete globalThis.location;
  } else {
    globalThis.location = originalLocation;
  }
  if (originalLocalStorage === undefined) {
    delete globalThis.localStorage;
  } else {
    globalThis.localStorage = originalLocalStorage;
  }
  if (originalDocument === undefined) {
    delete globalThis.document;
  } else {
    globalThis.document = originalDocument;
  }
  setApiErrorObserver(null);
});

describe('api.js AJAX headers and reverse-proxy session expiry detection', () => {
  it('attaches Accept and X-Requested-With headers by default without overriding explicit headers', async () => {
    const calls = [];
    globalThis.fetch = async (url, init) => {
      calls.push({ url, init });
      return createFakeResponse({ jsonValue: { ok: true } });
    };

    await requestJSON('/api/status');
    assert.equal(calls.length, 1);
    assert.equal(calls[0].init.headers['Accept'], 'application/json');
    assert.equal(calls[0].init.headers['X-Requested-With'], 'XMLHttpRequest');
    assert.equal(calls[0].init.headers['Content-Type'], undefined);

    await requestJSON('/api/elaborate', {
      method: 'POST',
      body: { filename: 'Main.lean', source: 'theorem t : True := trivial\n' },
    });
    assert.equal(calls[1].init.headers['Accept'], 'application/json');
    assert.equal(calls[1].init.headers['X-Requested-With'], 'XMLHttpRequest');
    assert.equal(calls[1].init.headers['Content-Type'], 'application/json');

    await uploadBinary('/api/workspaces/import?title=Archive', {
      contentType: 'application/zip',
      headers: new Headers({ 'X-Upload-Source': 'unit-test' }),
      body: new Uint8Array([1, 2, 3]),
    });
    assert.equal(calls[2].init.headers['Accept'], 'application/json');
    assert.equal(calls[2].init.headers['X-Requested-With'], 'XMLHttpRequest');
    assert.equal(calls[2].init.headers['Content-Type'], 'application/zip');
    assert.equal(calls[2].init.headers['x-upload-source'], 'unit-test');

    await requestJSON('/api/custom', {
      headers: {
        accept: 'application/vnd.proof-forest+json',
        'X-Requested-With': 'ProofForestExtension',
      },
    });
    assert.equal(calls[3].init.headers['accept'], 'application/vnd.proof-forest+json');
    assert.equal(calls[3].init.headers['Accept'], undefined);
    assert.equal(calls[3].init.headers['X-Requested-With'], 'ProofForestExtension');

    // Verify validateSameOriginRelativePath remains strict against protocol-relative and traversal inputs
    assert.equal(validateSameOriginRelativePath('//evil.example/p'), '');
    assert.equal(validateSameOriginRelativePath('/../etc/passwd'), '');
    assert.equal(validateSameOriginRelativePath('/?ws=ws_123'), '/?ws=ws_123');
  });

  it('converts non-JSON 401 and HTML login redirects into structured auth_session_expired ApiErrors', async () => {
    globalThis.location = {
      origin: 'https://proof.example.edu',
      pathname: '/',
      search: '?ws=ws_abc123',
    };

    const observed = [];
    setApiErrorObserver((err, meta) => {
      observed.push({ err, meta });
    });

    // 1. Reverse proxy returns HTML 401 Unauthorized
    globalThis.fetch = async () =>
      createFakeResponse({
        status: 401,
        ok: false,
        contentType: 'text/html; charset=utf-8',
        bodyText: '<!doctype html><html><body>401 Authorization Required</body></html>',
      });

    await assert.rejects(
      () => api.saveWorkspaceFiles('ws_abc123', { files: [], elaborate: false, setActive: false }),
      (err) => {
        assert.ok(err instanceof ApiError);
        assert.equal(err.status, 401);
        assert.equal(err.code, 'auth_session_expired');
        assert.equal(
          err.message,
          'Your authentication session has expired. Reload or sign in to continue.',
        );
        assert.equal(err.actionLabel, 'Reload');
        assert.equal(err.actionUrl, '/?ws=ws_abc123');
        assert.equal(err.actionExternal, false);
        return true;
      },
    );
    assert.equal(observed.length, 1);
    assert.equal(observed[0].err.code, 'auth_session_expired');

    // 2. Reverse proxy redirects fetch() to a same-origin 200 OK HTML login page
    globalThis.fetch = async () =>
      createFakeResponse({
        status: 200,
        ok: true,
        redirected: true,
        contentType: 'text/html; charset=UTF-8',
        bodyText: '<!doctype html><html><title>Sign in - Authelia</title></html>',
      });

    await assert.rejects(
      () => api.elaborate({ filename: 'Main.lean', source: 'theorem t : True := trivial\n' }),
      (err) => {
        assert.ok(err instanceof ApiError);
        assert.equal(err.status, 401);
        assert.equal(err.code, 'auth_session_expired');
        assert.equal(err.actionLabel, 'Reload');
        assert.equal(err.actionUrl, '/?ws=ws_abc123');
        return true;
      },
    );

    // 3. Fallback to '/' when location has an unsafe path, and preserve structured JSON 401 from server
    globalThis.location = {
      origin: 'https://proof.example.edu',
      pathname: '//evil.example',
      search: '',
    };
    globalThis.fetch = async () =>
      createFakeResponse({
        status: 401,
        ok: false,
        contentType: 'text/plain',
        bodyText: '',
      });
    await assert.rejects(
      () => requestJSON('/api/workspaces'),
      (err) => {
        assert.equal(err.code, 'auth_session_expired');
        assert.equal(err.actionUrl, '/');
        return true;
      },
    );

    globalThis.fetch = async () =>
      createFakeResponse({
        status: 401,
        ok: false,
        contentType: 'application/json',
        jsonValue: {
          error: 'authentication required',
          code: 'custom_auth_gate',
          actionLabel: 'Sign in via SSO',
          actionUrl: '/oauth2/sign_in',
        },
      });
    await assert.rejects(
      () => requestJSON('/api/workspaces'),
      (err) => {
        assert.equal(err.status, 401);
        assert.equal(err.code, 'custom_auth_gate');
        assert.equal(err.message, 'authentication required');
        assert.equal(err.actionLabel, 'Sign in via SSO');
        assert.equal(err.actionUrl, '/oauth2/sign_in');
        return true;
      },
    );
  });

  it('sanitizes actionUrl inside createActionableErrorLink even for plain error objects', () => {
    globalThis.document = {
      createElement(tag) {
        const listeners = new Map();
        return {
          tagName: tag.toUpperCase(),
          className: '',
          href: '',
          target: '',
          rel: '',
          textContent: '',
          addEventListener(type, fn) {
            listeners.set(type, fn);
          },
          click() {
            listeners.get('click')?.();
          },
        };
      },
    };
    assert.equal(
      createActionableErrorLink({
        message: 'Bad link',
        actionLabel: 'Click',
        actionUrl: 'javascript:alert(1)',
      }),
      null,
    );
    const safeLink = createActionableErrorLink({
      message: 'Reload needed',
      actionLabel: 'Reload',
      actionUrl: '/?ws=01-logic',
    });
    assert.ok(safeLink);
    assert.equal(safeLink.href, '/?ws=01-logic');

    // External HTTPS SSO link with actionExternal: false navigates in same tab, runs onBeforeNavigate, and keeps rel="noopener noreferrer"
    let beforeNavRan = false;
    const ssoLink = createActionableErrorLink(
      {
        message: 'Sign in to use Mathlib.',
        actionLabel: 'Sign in',
        actionUrl: 'https://sso.example.edu/login',
        actionExternal: false,
      },
      {
        onBeforeNavigate: () => {
          beforeNavRan = true;
        },
      },
    );
    assert.ok(ssoLink);
    assert.equal(ssoLink.target, '');
    assert.equal(ssoLink.rel, 'noopener noreferrer');
    ssoLink.click();
    assert.equal(beforeNavRan, true);
  });
});

describe('ExtensionHost.actions.prepareForNavigation and beforeunload guard', () => {
  async function createBootstrappedOwnedWorkspace({ failStorageWrites = false } = {}) {
    globalThis.localStorage = createMemoryStorage({ failWrites: failStorageWrites });
    globalThis.location = {
      origin: 'https://proof.example.edu',
      pathname: '/',
      search: '?ws=ws_owned_1',
    };

    let liveSource = 'theorem t : True := trivial\n';
    const ws = new WorkspaceController({
      onActivateFile() {},
      readLiveEditorAndBoardState: () => ({
        source: liveSource,
        layout: null,
        camera: { x: 0, y: 0, zoom: 1 },
        selectedNodeId: null,
        undoStack: [],
        redoStack: [],
      }),
    });
    ws.setSessionStatus({
      authMode: 'proxy',
      authenticated: true,
      userId: 'alice@example.edu',
      canExecute: true,
      canPersist: true,
      environments: [
        {
          id: 'lean4-proof-only',
          language: 'lean4',
          displayName: 'Lean 4.37.1',
          extensions: ['.lean'],
          executionPolicy: 'proof-only',
          available: true,
        },
        {
          id: 'lean4-mathlib',
          language: 'lean4',
          displayName: 'Lean 4.37.1',
          extensions: ['.lean'],
          executionPolicy: 'unrestricted',
          available: true,
          restricted: false,
        },
      ],
    });

    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/workspaces/ws_owned_1')) {
        return createFakeResponse({
          jsonValue: {
            id: 'ws_owned_1',
            title: 'Alice Owned Proof',
            ownerId: 'alice@example.edu',
            visibility: 'private',
            canWrite: true,
            activeFile: 'Main.lean',
            files: [{ path: 'Main.lean', source: liveSource }],
            forest: {
              filename: 'Main.lean',
              source: liveSource,
              trees: [],
            },
          },
        });
      }
      return createFakeResponse({ jsonValue: { workspaces: [] } });
    };

    await ws.openWorkspace('ws_owned_1', '', { refreshList: false });

    const host = new ExtensionHost({
      getStatus: () => ws.session,
      actions: {
        prepareForNavigation: ({ flushServerSave = true } = {}) =>
          ws.prepareForNavigation({
            flushServerSave,
            onBeforeNavigate: () => {
              try {
                globalThis.localStorage.setItem('proof-forest.lastWorkspaceId', ws.current.id);
              } catch {}
            },
          }),
      },
    });

    return {
      ws,
      host,
      setLiveSource(next) {
        liveSource = next;
        ws.markEditorEdited(next, null);
      },
    };
  }

  it('flushes debounced server save via host.actions.prepareForNavigation() and suppresses beforeunload', async () => {
    const { ws, host, setLiveSource } = await createBootstrappedOwnedWorkspace();
    let savedPayloads = [];
    globalThis.fetch = async (url, init) => {
      assert.equal(url, '/api/workspaces/ws_owned_1/files');
      const body = JSON.parse(init.body);
      savedPayloads.push(body);
      return createFakeResponse({
        jsonValue: {
          savedPaths: ['Main.lean'],
          workspace: {
            id: 'ws_owned_1',
            files: [{ path: 'Main.lean', source: body.files[0].source }],
          },
        },
      });
    };

    setLiveSource('theorem t : True := by\n  trivial\n');
    assert.equal(ws.hasAnyUnsaved(), true);
    // Without intentional navigation, accidental tab close MUST prompt beforeunload
    assert.equal(ws.shouldPreventBeforeUnload(), true);

    const res = await host.facade.actions.prepareForNavigation();
    assert.deepEqual(res, { savedOnServer: true, draftPersisted: true });
    assert.equal(savedPayloads.length, 1);
    assert.equal(savedPayloads[0].files[0].source, 'theorem t : True := by\n  trivial\n');
    assert.equal(ws.hasAnyUnsaved(), false);
    assert.equal(ws.shouldPreventBeforeUnload(), false);
    assert.equal(globalThis.localStorage.getItem('proof-forest.lastWorkspaceId'), 'ws_owned_1');
  });

  it('falls back to localStorage draft on 401 expiry and suppresses spurious beforeunload only during intentional navigation', async () => {
    const { ws, host, setLiveSource } = await createBootstrappedOwnedWorkspace();
    globalThis.fetch = async () =>
      createFakeResponse({
        status: 401,
        ok: false,
        contentType: 'text/html',
        bodyText: '<html>Session Expired</html>',
      });

    setLiveSource('theorem unsaved_after_expiry : True := trivial\n');
    assert.equal(ws.hasAnyUnsaved(), true);

    // 1. Accidental tab close before clicking Reload / Sign in MUST still warn the user
    assert.equal(ws.shouldPreventBeforeUnload(), true);

    // 2. Explicit navigation via ExtensionHost (or prepareForSignInNav) catches 401, preserves owned-dirty draft,
    //    and suppresses beforeunload during the intentional navigation grace window
    const res = await host.facade.actions.prepareForNavigation();
    assert.deepEqual(res, { savedOnServer: false, draftPersisted: true });
    assert.equal(ws.hasAnyUnsaved(), true);
    assert.equal(ws.shouldPreventBeforeUnload(), false);

    const rawDraft = globalThis.localStorage.getItem('proof-forest.playgroundDraft.v1');
    assert.ok(rawDraft);
    const parsedDraft = JSON.parse(rawDraft);
    assert.equal(parsedDraft.draftKind, 'owned-dirty');
    assert.equal(parsedDraft.baseWorkspaceId, 'ws_owned_1');
    assert.equal(parsedDraft.files[0].source, 'theorem unsaved_after_expiry : True := trivial\n');

    // 3. After pagehide / grace reset, normal tab-close protection resumes
    ws.clearIntentionalNavigation();
    assert.equal(ws.shouldPreventBeforeUnload(), true);
  });

  it('remains fail-closed on beforeunload when localStorage backup fails even during intentional navigation', async () => {
    const { ws, host, setLiveSource } = await createBootstrappedOwnedWorkspace({
      failStorageWrites: true,
    });
    globalThis.fetch = async () =>
      createFakeResponse({
        status: 401,
        ok: false,
        contentType: 'text/plain',
        bodyText: 'Unauthorized',
      });

    setLiveSource('theorem huge_or_unbacked_edit : True := trivial\n');
    const res = await host.facade.actions.prepareForNavigation();
    assert.deepEqual(res, { savedOnServer: false, draftPersisted: false });
    // Because neither server save nor localStorage draft succeeded, beforeunload MUST still protect the user!
    assert.equal(ws.shouldPreventBeforeUnload(), true);
  });
});

describe('Public GitHub read-only snapshot viewer, browser draft recovery, and app-layer fork', () => {
  it('parses ?gh= query parameters and normalizes GitHub snapshot metadata', () => {
    assert.equal(parseUrlGitHubParams('?ws=01-logic'), null);
    assert.deepEqual(parseUrlGitHubParams('?gh=alice/proofs@main&dir=src/Core&file=Basic.lean'), {
      repo: 'alice/proofs@main',
      ref: '',
      dir: 'src/Core',
      file: 'Basic.lean',
    });
    const meta = normalizeGitHubSnapshotMeta({
      owner: 'alice',
      repo: 'proofs',
      ref: 'main',
      commit: '0123456789abcdef0123456789abcdef01234567',
    });
    assert.equal(meta.canonicalSpec, 'alice/proofs@main');
    assert.equal(meta.webUrl, 'https://github.com/alice/proofs');

    const guestWs = new WorkspaceController({});
    guestWs.setSessionStatus({
      authMode: 'proxy',
      authenticated: false,
      canPersist: false,
      canExecute: true,
      policy: { allowGitHubSnapshot: false },
    });
    assert.equal(guestWs.canOpenGitHub, false);

    guestWs.setSessionStatus({
      authMode: 'proxy',
      authenticated: true,
      userId: 'alice@example.edu',
      canPersist: true,
      canExecute: true,
    });
    assert.equal(guestWs.canOpenGitHub, true);
  });

  it('opens ?gh=owner/repo read-only, tracks trial edits in draft storage, and forks into a writable workspace', async () => {
    globalThis.localStorage = createMemoryStorage();
    let liveSource = '';
    const calls = [];

    const ghSnapshot = {
      id: '',
      title: 'alice/lean-logic',
      canWrite: false,
      visibility: 'public',
      activeFile: 'Soundness.lean',
      files: [
        { path: 'Soundness.lean', source: 'import Syntax\ntheorem goal : True := by\n  sorry\n' },
        { path: 'Syntax.lean', source: 'theorem helper : True := trivial\n' },
      ],
      forest: {
        filename: 'Soundness.lean',
        source: 'import Syntax\ntheorem goal : True := by\n  sorry\n',
        trees: [],
      },
      github: {
        owner: 'alice',
        repo: 'lean-logic',
        ref: 'main',
        commit: 'a1b2c3d4e5f60718293a4b5c6d7e8f9012345678',
        canonicalSpec: 'alice/lean-logic@main',
      },
    };

    globalThis.fetch = async (url, init) => {
      calls.push({ url, method: init?.method || 'GET', body: init?.body ? JSON.parse(init.body) : null });
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({ jsonValue: { workspaces: [], samples: [] } });
      }
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({ jsonValue: ghSnapshot });
      }
      if (url === '/api/workspaces/import') {
        const reqBody = JSON.parse(init.body);
        return createFakeResponse({
          status: 201,
          jsonValue: {
            id: 'ws_forked_gh_1',
            title: reqBody.title,
            canWrite: true,
            visibility: 'private',
            activeFile: reqBody.activeFile || 'Soundness.lean',
            files: reqBody.files.map((f) => ({ path: f.path, source: f.content })),
            forest: {
              filename: 'Soundness.lean',
              source: reqBody.files[0].content,
              trees: [],
            },
          },
        });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    const ws = new WorkspaceController({
      onActivateFile(rec) {
        liveSource = rec.source;
      },
      readLiveEditorAndBoardState() {
        return {
          source: liveSource,
          layout: { version: 1, orientation: 'gentzen' },
          camera: null,
          selectedNodeId: null,
          undoStack: [],
          redoStack: [],
        };
      },
    });
    ws.setSessionStatus({
      authMode: 'proxy',
      authenticated: true,
      userId: 'bob@example.edu',
      canPersist: true,
      canExecute: true,
    });

    await ws.bootstrap('', {
      urlGithub: parseUrlGitHubParams('?gh=alice/lean-logic@main'),
    });

    assert.equal(ws.canWriteCurrent, false);
    assert.equal(ws.current.id, '');
    assert.equal(ws.current.github?.canonicalSpec, 'alice/lean-logic@main');
    assert.equal(ws.hasUnsavedPlaygroundEdits(), false);

    // User performs a trial derivation edit in read-only mode
    liveSource = 'import Syntax\ntheorem goal : True := by\n  exact helper\n';
    ws.markEditorEdited(liveSource, { version: 1, orientation: 'gentzen' });
    assert.equal(ws.hasUnsavedPlaygroundEdits(), true);
    assert.equal(ws.flushBrowserDraftSync(), true);

    const savedDraft = JSON.parse(globalThis.localStorage.getItem('proof-forest.playgroundDraft.v1'));
    assert.equal(savedDraft.github.canonicalSpec, 'alice/lean-logic@main');

    // User forks into their own writable workspace; trial derivation edits carry over seamlessly
    const forked = await ws.forkCurrentWorkspace();
    assert.equal(forked.id, 'ws_forked_gh_1');
    assert.equal(ws.current.id, 'ws_forked_gh_1');
    assert.equal(ws.current.title, 'alice/lean-logic (Fork)');
    assert.equal(ws.current.github, null);
    assert.equal(ws.canWriteCurrent, true);
    assert.equal(ws.activeFile.source, 'import Syntax\ntheorem goal : True := by\n  exact helper\n');
    assert.equal(globalThis.localStorage.getItem('proof-forest.playgroundDraft.v1'), null);
  });

  it('matches GitHub drafts strictly and fires onUrlGitHubRejected after fallback sample activation', async () => {
    const draftGh = {
      owner: 'alice',
      repo: 'proofs',
      ref: 'main',
      commit: '0123456789abcdef0123456789abcdef01234567',
      subdir: 'Core',
    };
    assert.equal(
      githubDraftMatchesUrl(draftGh, parseUrlGitHubParams('?gh=alice/proofs@main&dir=Core')),
      true,
    );
    assert.equal(
      githubDraftMatchesUrl(
        draftGh,
        parseUrlGitHubParams('?gh=https://github.com/Alice/Proofs/tree/0123456789abcdef0123456789abcdef01234567/Core'),
      ),
      true,
    );
    // Reject prefix-overlapping repo names, mismatched branches, and mismatched subdirs
    assert.equal(
      githubDraftMatchesUrl(draftGh, parseUrlGitHubParams('?gh=alice/proofs-v2@main&dir=Core')),
      false,
    );
    assert.equal(
      githubDraftMatchesUrl(
        draftGh,
        parseUrlGitHubParams('?gh=https://github.com/alice/proofs/tree/dev/Core'),
      ),
      false,
    );
    assert.equal(
      githubDraftMatchesUrl(draftGh, parseUrlGitHubParams('?gh=alice/proofs@main&dir=Other')),
      false,
    );

    // 401 ApiError with external HTTPS SSO login URL defaults actionExternal to false (in-tab SSO navigation)
    const sso401 = new ApiError('Sign in required', 401, {
      code: 'github_auth_required',
      actionLabel: 'Sign in',
      actionUrl: 'https://sso.example.edu/oauth2/sign_in',
    });
    assert.equal(sso401.actionExternal, false);

    // Verify onUrlGitHubRejected fires AFTER fallback sample onActivateFile (so banner isn't wiped by sample activation)
    globalThis.localStorage = createMemoryStorage();
    const events = [];
    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({
          jsonValue: {
            workspaces: [{ id: '01-logic', title: '01 Logic', ownerId: 'system', canWrite: false }],
            samples: [{ id: '01-logic', title: '01 Logic', ownerId: 'system', canWrite: false }],
          },
        });
      }
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          status: 401,
          ok: false,
          jsonValue: {
            error: 'Sign in is required to open external GitHub repositories on this server.',
            code: 'github_auth_required',
            actionLabel: 'Sign in',
            actionUrl: 'https://sso.example.edu/oauth2/sign_in',
          },
        });
      }
      if (url.startsWith('/api/workspaces/01-logic')) {
        return createFakeResponse({
          jsonValue: {
            id: '01-logic',
            title: '01 Logic',
            ownerId: 'system',
            canWrite: false,
            activeFile: 'Logic.lean',
            files: [{ path: 'Logic.lean', source: 'theorem s : True := trivial\n' }],
            forest: { filename: 'Logic.lean', source: 'theorem s : True := trivial\n', trees: [] },
          },
        });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    const ws = new WorkspaceController({
      onActivateFile(rec) {
        events.push(`activate:${rec.path}`);
      },
      onUrlGitHubRejected(ghParams, err) {
        events.push(`rejected:${ghParams.repo}:${err.status}:${err.actionExternal}`);
      },
    });
    ws.setSessionStatus({
      authMode: 'proxy',
      authenticated: false,
      canPersist: false,
      canExecute: true,
      policy: { allowGitHubSnapshot: false },
    });

    await ws.bootstrap('', {
      urlGithub: parseUrlGitHubParams('?gh=alice/lean-logic'),
    });

    assert.equal(ws.current.id, '01-logic');
    assert.deepEqual(events, [
      'activate:Logic.lean',
      'rejected:alice/lean-logic:401:false',
    ]);
  });

  it('skips import-only index files for initial active file and notifies on environment auto-switch', async () => {
    const entries = [
      { path: 'AdditionWorld.lean', source: 'import AdditionWorld.Level1\n/-!\n# World\nMentioning lemma in doc.\n-/\n' },
      { path: 'MyNat/Definition.lean', source: 'import Mathlib.Tactic.Basic\ninductive MyNat where | zero\n' },
      { path: 'AdditionWorld/Level1.lean', source: 'import MyNat.Definition\nlemma zero_add : True := trivial\n' },
    ];
    assert.equal(sourceHasProofDeclaration(entries[0].path, entries[0].source), false);
    assert.equal(sourceHasProofDeclaration(entries[2].path, entries[2].source), true);
    assert.equal(chooseInitialWorkspaceFile(entries), 'AdditionWorld/Level1.lean');

    const envs = [
      { id: 'lean4-4.37.1-proof-only', language: 'lean4', displayName: 'Lean 4.37.1', executionPolicy: 'proof-only', extensions: ['.lean'], available: true },
      { id: 'lean4-4.37.1-mathlib', language: 'lean4', displayName: 'Lean 4.37.1', executionPolicy: 'unrestricted', extensions: ['.lean'], available: true },
    ];
    const inferred = inferWorkspaceAutoEnvironment(entries, envs, 'lean4-4.37.1-proof-only');
    assert.equal(inferred.environmentId, 'lean4-4.37.1-mathlib');
    assert.equal(inferred.reason, 'import Mathlib');

    globalThis.localStorage = createMemoryStorage();
    const envSwitchNotices = [];
    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          jsonValue: {
            id: '',
            title: 'leanprover/lean4-samples · NaturalNumbers',
            environmentId: 'lean4-4.37.1-mathlib',
            autoEnvironmentReason: 'import Mathlib',
            canWrite: false,
            activeFile: 'AdditionWorld/Level1.lean',
            files: entries,
            github: {
              owner: 'leanprover',
              repo: 'lean4-samples',
              subdir: 'NaturalNumbers',
              canonicalSpec: 'leanprover/lean4-samples',
              webUrl: 'https://github.com/leanprover/lean4-samples',
              cloneUrl: 'https://github.com/leanprover/lean4-samples.git',
            },
            forest: {
              environmentId: 'lean4-4.37.1-mathlib',
              filename: 'AdditionWorld/Level1.lean',
              source: entries[2].source,
              trees: [],
            },
          },
        });
      }
      if (url.startsWith('/api/workspaces/01-logic')) {
        return createFakeResponse({
          jsonValue: {
            id: '01-logic',
            title: '01 Logic',
            environmentId: '',
            canWrite: false,
            activeFile: 'Logic.lean',
            files: [{ path: 'Logic.lean', source: 'theorem t : True := trivial\n' }],
            forest: { filename: 'Logic.lean', source: 'theorem t : True := trivial\n', trees: [] },
          },
        });
      }
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({ jsonValue: { workspaces: [], samples: [] } });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    let clearedCount = 0;
    const ws = new WorkspaceController({
      onActivateFile() {},
      onEnvironmentAutoSwitched(info) {
        envSwitchNotices.push({
          envId: info.env?.id,
          prevId: info.prevEnv?.id || '',
          reason: info.reason,
          isAutoSelected: info.isAutoSelected,
        });
      },
      onEnvironmentNoticeCleared() {
        clearedCount += 1;
      },
    });
    ws.setSessionStatus({
      authMode: 'none',
      authenticated: true,
      canPersist: true,
      canExecute: true,
      defaultEnvironmentId: 'lean4-4.37.1-proof-only',
      environments: envs,
    });

    await ws.bootstrap('', {
      urlGithub: parseUrlGitHubParams('?gh=leanprover/lean4-samples&dir=NaturalNumbers'),
    });
    assert.equal(envSwitchNotices.length, 1);
    assert.deepEqual(envSwitchNotices[0], {
      envId: 'lean4-4.37.1-mathlib',
      prevId: 'lean4-4.37.1-proof-only',
      reason: 'import Mathlib',
      isAutoSelected: true,
    });

    await ws.openWorkspace('01-logic');
    assert.equal(envSwitchNotices.length, 2);
    assert.deepEqual(envSwitchNotices[1], {
      envId: 'lean4-4.37.1-proof-only',
      prevId: 'lean4-4.37.1-mathlib',
      reason: '',
      isAutoSelected: false,
    });

    // Opening a repository whose nearest available environment happens to match the currently active
    // default environment still surfaces the nearest-version fallback notice (`v4.1.0 → 4.37.1`).
    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          jsonValue: {
            id: '',
            title: 'alice/old-std',
            environmentId: 'lean4-4.37.1-proof-only',
            autoEnvironmentReason: 'lean-toolchain v4.1.0 → 4.37.1',
            canWrite: false,
            activeFile: 'Main.lean',
            files: [{ path: 'Main.lean', source: 'theorem t : True := trivial\n' }],
            github: {
              owner: 'alice',
              repo: 'old-std',
              canonicalSpec: 'alice/old-std',
              webUrl: 'https://github.com/alice/old-std',
              cloneUrl: 'https://github.com/alice/old-std.git',
            },
            forest: {
              environmentId: 'lean4-4.37.1-proof-only',
              filename: 'Main.lean',
              source: 'theorem t : True := trivial\n',
              trees: [],
            },
          },
        });
      }
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({ jsonValue: { workspaces: [], samples: [] } });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };
    await ws.openGitHubRepository({ repo: 'alice/old-std' });
    assert.equal(envSwitchNotices.length, 3);
    assert.deepEqual(envSwitchNotices[2], {
      envId: 'lean4-4.37.1-proof-only',
      prevId: 'lean4-4.37.1-proof-only',
      reason: 'lean-toolchain v4.1.0 → 4.37.1',
      isAutoSelected: true,
    });

    // Navigating from `alice/old-std` (`4.37.1-proof-only`) to `01-logic` (`4.37.1-proof-only`, no fallback)
    // clears any persistent environment notice from the previous workspace.
    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/workspaces/01-logic')) {
        return createFakeResponse({
          jsonValue: {
            id: '01-logic',
            title: '01 Logic',
            environmentId: '',
            canWrite: false,
            activeFile: 'Logic.lean',
            files: [{ path: 'Logic.lean', source: 'theorem t : True := trivial\n' }],
            forest: { filename: 'Logic.lean', source: 'theorem t : True := trivial\n', trees: [] },
          },
        });
      }
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({ jsonValue: { workspaces: [], samples: [] } });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };
    await ws.openWorkspace('01-logic');
    assert.equal(envSwitchNotices.length, 3);
    assert.equal(clearedCount, 1);
  });

  it('normalizes sprite icon hrefs and fires auto-switch notice on GitHub draft hydration', async () => {
    globalThis.document = {
      createElementNS(_ns, tag) {
        const attrs = new Map();
        return {
          tagName: tag,
          children: [],
          setAttribute(k, v) {
            attrs.set(k, String(v));
          },
          getAttribute(k) {
            return attrs.get(k) ?? null;
          },
          appendChild(ch) {
            this.children.push(ch);
            return ch;
          },
        };
      },
    };
    const svgBare = createSvgSpriteIcon('ico-close', 12);
    const svgHash = createSvgSpriteIcon('#ico-close', 12);
    assert.equal(svgBare.children[0].getAttribute('href'), '#ico-close');
    assert.equal(svgHash.children[0].getAttribute('href'), '#ico-close');

    const storage = createMemoryStorage();
    storage.setItem(
      'proof-forest.unsaved-draft.v1',
      JSON.stringify({
        version: 1,
        draftKind: 'readonly-copy',
        baseWorkspaceId: '',
        title: 'leanprover/lean4-samples · NaturalNumbers',
        activePath: 'AdditionWorld/Level1.lean',
        github: {
          owner: 'leanprover',
          repo: 'lean4-samples',
          subdir: 'NaturalNumbers',
          canonicalSpec: 'leanprover/lean4-samples',
        },
        files: [
          {
            path: 'AdditionWorld/Level1.lean',
            source: 'import Mathlib.Tactic.Have\nlemma zero_add : True := trivial\n',
            layout: null,
          },
        ],
      }),
    );
    globalThis.localStorage = storage;

    const envs = [
      { id: 'lean4-4.37.1-proof-only', language: 'lean4', displayName: 'Lean 4.37.1', executionPolicy: 'proof-only', extensions: ['.lean'], available: true },
      { id: 'lean4-4.37.1-mathlib', language: 'lean4', displayName: 'Lean 4.37.1', executionPolicy: 'unrestricted', extensions: ['.lean'], available: true },
    ];
    globalThis.fetch = async (url) => {
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          jsonValue: {
            id: '',
            title: 'leanprover/lean4-samples · NaturalNumbers',
            environmentId: 'lean4-4.37.1-mathlib',
            autoEnvironmentReason: 'import Mathlib',
            canWrite: false,
            activeFile: 'AdditionWorld/Level1.lean',
            files: [
              {
                path: 'AdditionWorld/Level1.lean',
                source: 'import Mathlib.Tactic.Have\nlemma zero_add : True := sorry\n',
              },
            ],
            github: {
              owner: 'leanprover',
              repo: 'lean4-samples',
              subdir: 'NaturalNumbers',
              canonicalSpec: 'leanprover/lean4-samples',
            },
          },
        });
      }
      if (url === '/api/elaborate') {
        return createFakeResponse({
          jsonValue: {
            environmentId: 'lean4-4.37.1-mathlib',
            filename: 'AdditionWorld/Level1.lean',
            trees: [],
          },
        });
      }
      if (url.startsWith('/api/workspaces?')) {
        return createFakeResponse({ jsonValue: { workspaces: [], samples: [] } });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    const notices = [];
    const ws = new WorkspaceController({
      onActivateFile() {},
      onEnvironmentAutoSwitched(info) {
        notices.push({
          envId: info.env?.id,
          reason: info.reason,
          isAutoSelected: info.isAutoSelected,
        });
      },
    });
    ws.setSessionStatus({
      authMode: 'none',
      authenticated: true,
      canPersist: true,
      canExecute: true,
      defaultEnvironmentId: 'lean4-4.37.1-proof-only',
      environments: envs,
    });

    await ws.bootstrap('', {
      urlGithub: parseUrlGitHubParams('?gh=leanprover/lean4-samples&dir=NaturalNumbers'),
    });
    assert.equal(notices.length, 1);
    assert.deepEqual(notices[0], {
      envId: 'lean4-4.37.1-mathlib',
      reason: 'import Mathlib',
      isAutoSelected: true,
    });

    const indexHtml = fs.readFileSync(
      path.resolve(import.meta.dirname, '..', 'index.html'),
      'utf8',
    );
    const brandStart = indexHtml.indexOf('<div class="brand-group">');
    const moduleStart = indexHtml.indexOf('<div class="module-group">');
    assert.ok(brandStart >= 0 && moduleStart > brandStart);
    const brandGroupHtml = indexHtml.slice(brandStart, moduleStart);
    assert.match(brandGroupHtml, /id="env-switch-popover"[^>]*popover="manual"/);
    assert.match(brandGroupHtml, /id="btn-env-callout-close"[\s\S]*?<use href="#ico-close"><\/use>/);
    assert.doesNotMatch(brandGroupHtml, /id="btn-env-callout-change"/);
    assert.doesNotMatch(indexHtml, /id="toast-region"/);
  });

  it('formats version, revision, license, and AGPL Section 13 source links safely in UI footers', () => {
    assert.equal(sanitizeExternalSourceUrl(''), DEFAULT_SOURCE_URL);
    assert.equal(sanitizeExternalSourceUrl('javascript:alert(1)'), DEFAULT_SOURCE_URL);
    assert.equal(sanitizeExternalSourceUrl('/relative/repo'), DEFAULT_SOURCE_URL);
    assert.equal(sanitizeExternalSourceUrl('https://user:pass@git.example.edu/repo'), DEFAULT_SOURCE_URL);
    assert.equal(
      sanitizeExternalSourceUrl('https://git.example.edu/formal/proof-forest'),
      'https://git.example.edu/formal/proof-forest',
    );

    const sha256Rev = 'f4772840123456789abcdef0123456789abcdef0123456789abcdef012345678';
    const releaseMeta = formatBuildAboutMeta({
      version: 'v0.1.0',
      revision: sha256Rev,
      license: 'AGPL-3.0-or-later',
      sourceUrl: 'https://github.com/mobiusone-org/proof-forest/tree/v0.1.0',
    });
    assert.equal(releaseMeta.labelText, 'Proof Forest v0.1.0 · AGPL-3.0-or-later');
    assert.equal(releaseMeta.shortRevision, 'f477284');
    assert.equal(releaseMeta.sourceUrl, 'https://github.com/mobiusone-org/proof-forest/tree/v0.1.0');
    assert.match(releaseMeta.titleText, /f4772840123456789abcdef/);

    const devDirtyMeta = formatBuildAboutMeta({
      version: 'dev',
      revision: `${sha256Rev}-dirty`,
      sourceUrl: 'javascript:evil()',
    });
    assert.equal(devDirtyMeta.labelText, `Proof Forest dev (f477284-dirty) · ${DEFAULT_LICENSE_SPDX}`);
    assert.equal(devDirtyMeta.sourceUrl, DEFAULT_SOURCE_URL);

    const ws = new WorkspaceController({ onActivateFile() {} });
    ws.setSessionStatus({
      version: 'v0.1.0',
      revision: sha256Rev,
      sourceUrl: 'https://git.example.edu/formal/proof-forest',
      license: 'AGPL-3.0-or-later',
    });
    assert.equal(ws.session.version, 'v0.1.0');
    assert.equal(ws.session.revision, sha256Rev);
    assert.equal(ws.session.sourceUrl, 'https://git.example.edu/formal/proof-forest');
    assert.equal(ws.session.license, 'AGPL-3.0-or-later');

    const indexHtml = fs.readFileSync(
      path.resolve(import.meta.dirname, '..', 'index.html'),
      'utf8',
    );
    const sessionStart = indexHtml.indexOf('id="session-popover"');
    const helpStart = indexHtml.indexOf('id="help-dialog"');
    assert.ok(sessionStart >= 0 && helpStart > sessionStart);
    const sessionHtml = indexHtml.slice(sessionStart, indexHtml.indexOf('</header>', sessionStart));
    const helpHtml = indexHtml.slice(helpStart, indexHtml.indexOf('</dialog>', helpStart));
    assert.match(sessionHtml, /id="session-about-footer"/);
    assert.match(sessionHtml, /id="session-about-source"[^>]*rel="noopener noreferrer"/);
    assert.match(helpHtml, /id="help-about-footer"/);
    assert.match(helpHtml, /id="help-about-source"[^>]*rel="noopener noreferrer"/);
  });

  it('skips futile proof-only elaboration on unedited Mathlib/Full file switches while elaborating pure Std siblings', async () => {
    globalThis.localStorage = createMemoryStorage();
    const files = [
      { path: 'MyNat/Defs.lean', source: 'import Mathlib.Tactic.Basic\ndef z : Nat := 0\n' },
      { path: 'Level1.lean', source: 'import MyNat.Defs\ntheorem lvl1 : True := trivial\n' },
      { path: 'Level2.lean', source: 'import MyNat.Defs\ntheorem lvl2 : True := trivial\n' },
      { path: 'PureStd.lean', source: 'theorem pure_ok : True := trivial\n' },
    ];
    const envsWithRestrictedMathlib = [
      {
        id: 'lean4-4.37.1-proof-only',
        language: 'lean4',
        displayName: 'Lean 4.37.1',
        executionPolicy: 'proof-only',
        extensions: ['.lean'],
        available: true,
      },
      {
        id: 'lean4-4.37.1-mathlib',
        language: 'lean4',
        displayName: 'Lean 4.37.1',
        executionPolicy: 'unrestricted',
        extensions: ['.lean'],
        available: true,
        restricted: true,
        restrictionMessage: 'Sign in to use Lean 4.37.1 · Mathlib.',
      },
    ];

    assert.equal(
      resolvePassiveElaborationSkipReason({
        targetPath: 'Level2.lean',
        targetSource: files[2].source,
        filesMap: files,
        environments: envsWithRestrictedMathlib,
        effectiveEnv: envsWithRestrictedMathlib[0],
      }),
      'Sign in to use Lean 4.37.1 · Mathlib.',
    );
    assert.equal(
      resolvePassiveElaborationSkipReason({
        targetPath: 'PureStd.lean',
        targetSource: files[3].source,
        filesMap: files,
        environments: envsWithRestrictedMathlib,
        effectiveEnv: envsWithRestrictedMathlib[0],
      }),
      '',
    );

    const elabRequests = [];
    globalThis.fetch = async (url, init = {}) => {
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          jsonValue: {
            id: '',
            title: 'org/mixed',
            environmentId: '',
            canWrite: false,
            activeFile: 'Level1.lean',
            elaborationSkipped: 'Sign in to use Lean 4.37.1 · Mathlib.',
            files,
            github: {
              owner: 'org',
              repo: 'mixed',
              ref: 'main',
              commit: '0123456789abcdef0123456789abcdef01234567',
              canonicalSpec: 'org/mixed@main',
              webUrl: 'https://github.com/org/mixed/tree/main',
              cloneUrl: 'https://github.com/org/mixed.git',
            },
          },
        });
      }
      if (url === '/api/elaborate') {
        const payload = JSON.parse(init.body);
        elabRequests.push(payload.filename);
        return createFakeResponse({
          jsonValue: {
            filename: payload.filename,
            source: payload.source,
            trees: [],
          },
        });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    const activations = [];
    const ws = new WorkspaceController({
      onActivateFile(rec, opts = {}) {
        activations.push({
          path: rec.path,
          skipped: opts.elaborationSkipped || '',
          verifying: Boolean(opts.verifying),
          hasForest: Boolean(rec.forest),
        });
      },
    });
    ws.setSessionStatus({
      canExecute: true,
      canPersist: false,
      defaultEnvironmentId: 'lean4-4.37.1-proof-only',
      environments: envsWithRestrictedMathlib,
    });

    await ws.openGitHubRepository({ repo: 'org/mixed@main' });
    // Switching to another transitive Mathlib file (`Level2.lean`) must NOT call `/api/elaborate`.
    await ws.switchFile('Level2.lean');
    assert.deepEqual(elabRequests, []);
    assert.equal(activations.at(-1)?.path, 'Level2.lean');
    assert.equal(activations.at(-1)?.skipped, 'Sign in to use Lean 4.37.1 · Mathlib.');

    // Switching to a pure Std file (`PureStd.lean`) in the same repo DOES elaborate normally.
    await ws.switchFile('PureStd.lean');
    assert.deepEqual(elabRequests, ['PureStd.lean']);
    assert.equal(activations.at(-1)?.path, 'PureStd.lean');
    assert.equal(activations.at(-1)?.hasForest, true);

    // ExtensionHost.getWorkspace() exposes frozen `github`, `gitRemoteUrl`, and `gitBranch` metadata.
    const host = new ExtensionHost({
      getWorkspace: () =>
        buildWorkspaceSnapshot(ws.current, {
          effectiveEnvironmentId: ws.resolveEffectiveEnvironment()?.id || '',
          canWrite: ws.canWriteCurrent,
          dirty: ws.hasAnyUnsaved(),
        }),
    });
    const extSnap = host.facade.getWorkspace();
    assert.equal(Object.isFrozen(extSnap), true);
    assert.equal(Object.isFrozen(extSnap.github), true);
    assert.equal(extSnap.github?.owner, 'org');
    assert.equal(extSnap.github?.repo, 'mixed');
    assert.equal(extSnap.github?.commit, '0123456789abcdef0123456789abcdef01234567');
    assert.equal(extSnap.github?.canonicalSpec, 'org/mixed@main');
    assert.equal(extSnap.gitRemoteUrl, '');
  });

  it('forwards githubOrigin on pre-verified read-only file switches and drops it immediately upon source edits', async () => {
    globalThis.localStorage = createMemoryStorage();
    const commitSha = 'abcdef0123456789abcdef0123456789abcdef01';
    const files = [
      { path: 'Main.lean', source: 'import Mathlib.Tactic\ntheorem a : True := trivial\n' },
      { path: 'Sub.lean', source: 'import Mathlib.Tactic\ntheorem b : True := trivial\n' },
    ];
    const observedElaborates = [];
    globalThis.fetch = async (url, init = {}) => {
      if (url.startsWith('/api/github/snapshot?')) {
        return createFakeResponse({
          jsonValue: {
            id: '',
            title: 'org/verified-math',
            environmentId: '',
            canWrite: false,
            activeFile: 'Main.lean',
            files,
            github: {
              owner: 'org',
              repo: 'verified-math',
              ref: 'main',
              commit: commitSha,
              canonicalSpec: 'org/verified-math@main',
              webUrl: 'https://github.com/org/verified-math/tree/main',
              cloneUrl: 'https://github.com/org/verified-math.git',
            },
            verification: {
              source: 'ci',
              commit: commitSha,
              filesDigest: '1'.repeat(64),
              leanVersion: 'Lean 4.37.1',
            },
            forest: {
              filename: 'Main.lean',
              source: files[0].source,
              trees: [],
            },
          },
        });
      }
      if (url === '/api/elaborate') {
        const payload = JSON.parse(init.body);
        observedElaborates.push(payload);
        return createFakeResponse({
          jsonValue: {
            filename: payload.filename,
            source: payload.source,
            trees: [],
          },
        });
      }
      throw new Error(`Unexpected fetch URL: ${url}`);
    };

    const ws = new WorkspaceController({ onActivateFile() {} });
    ws.setSessionStatus({
      canExecute: true,
      canPersist: false,
      defaultEnvironmentId: 'lean4-4.37.1-proof-only',
      environments: [
        {
          id: 'lean4-4.37.1-proof-only',
          language: 'lean4',
          displayName: 'Lean 4.37.1',
          executionPolicy: 'proof-only',
          extensions: ['.lean'],
          available: true,
        },
      ],
    });

    await ws.openGitHubRepository({ repo: 'org/verified-math@main' });
    const extSnap = buildWorkspaceSnapshot(ws.current, { canWrite: false, dirty: false });
    assert.equal(extSnap.verification?.commit, commitSha);
    assert.equal(extSnap.verification?.filesDigest, '1'.repeat(64));

    // Clean switch to `Sub.lean` forwards `githubOrigin` instead of passively skipping!
    await ws.switchFile('Sub.lean');
    assert.equal(observedElaborates.length, 1);
    assert.deepEqual(observedElaborates[0].githubOrigin, {
      owner: 'org',
      repo: 'verified-math',
      ref: 'main',
      commit: commitSha,
    });

    // Editing `Sub.lean` marks it dirty and omits `githubOrigin` on subsequent elaboration.
    const subRec = ws.current.files.get('Sub.lean');
    subRec.source += '-- edited\n';
    subRec.dirty = true;
    await ws._elaborateAndActivate(subRec, { fitAfter: false });
    assert.equal(observedElaborates.length, 2);
    assert.equal(observedElaborates[1].githubOrigin, undefined);
  });
});

import './ide_and_diff.test.mjs';
