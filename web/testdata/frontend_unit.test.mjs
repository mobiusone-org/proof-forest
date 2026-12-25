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
import { ExtensionHost } from '../js/extension.js';
import { WorkspaceController } from '../js/workspace.js';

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

import './ide_and_diff.test.mjs';
