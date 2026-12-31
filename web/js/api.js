// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Unified HTTP API Client
// Centralizes `fetch()`, `resp.ok` inspection, structured error causes, and declarative deadlines.

const DEFAULT_TIMEOUT_MS = 30_000;
const ELABORATE_TIMEOUT_MS = 65_000;

let apiErrorObserver = null;

export function setApiErrorObserver(fn) {
  apiErrorObserver = typeof fn === 'function' ? fn : null;
}

export function isLoopbackHostname(hostname = '') {
  const clean = String(hostname || '').trim().toLowerCase().replace(/^\[|\]$/g, '');
  return clean === 'localhost' || clean === '127.0.0.1' || clean === '::1' || clean.startsWith('127.');
}

function hasControlOrBackslash(str) {
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    if (c <= 0x20 || c === 0x7f || c === 0x5c) return true;
  }
  return false;
}

function isSameTupleOrigin(candidateUrl, trustedOriginStr) {
  if (!trustedOriginStr || trustedOriginStr === 'null' || !/^https?:\/\//i.test(trustedOriginStr)) {
    return false;
  }
  if ('Origin' in globalThis) {
    try {
      return Origin.from(candidateUrl).isSameOrigin(Origin.from(trustedOriginStr));
    } catch {
      return false;
    }
  }
  return candidateUrl.origin !== 'null' && candidateUrl.origin === trustedOriginStr;
}

/**
 * Validates that `raw` is a strict same-origin relative path (`^/(?!/)`) with no scheme,
 * protocol-relative `//`, backslashes (literal or `%5c`), control characters, or `..` segments.
 */
export function validateSameOriginRelativePath(raw, loc = globalThis.location) {
  if (typeof raw !== 'string') return '';
  const trimmed = raw.trim();
  if (!trimmed || !trimmed.startsWith('/') || trimmed.startsWith('//')) return '';
  if (hasControlOrBackslash(trimmed) || /%5c/i.test(trimmed)) return '';

  const baseOrigin =
    loc?.origin && loc.origin !== 'null' && /^https?:\/\//i.test(loc.origin)
      ? loc.origin
      : 'https://proof-forest.internal';

  try {
    const parsed = new URL(trimmed, baseOrigin);
    if (!isSameTupleOrigin(parsed, baseOrigin)) return '';
    if (decodeURIComponent(parsed.pathname).includes('\\')) return '';
    const qIdx = trimmed.search(/[?#]/);
    const rawPath = qIdx >= 0 ? trimmed.slice(0, qIdx) : trimmed;
    if (rawPath.split('/').includes('..') || decodeURIComponent(rawPath).split('/').includes('..')) {
      return '';
    }
    return trimmed;
  } catch {
    return '';
  }
}

/**
 * Validates an actionable remediation URL from an error response, permitting only same-origin
 * relative paths (`^/(?!/)`) or explicit `https://` URLs (plus `http://` strictly on loopback hosts).
 * Rejects `javascript:`, `data:`, `vbscript:`, protocol-relative `//`, userinfo, and backslashes.
 */
export function sanitizeActionUrl(raw, loc = globalThis.location) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed || hasControlOrBackslash(trimmed)) return null;

  if (trimmed.startsWith('/')) {
    const rel = validateSameOriginRelativePath(trimmed, loc);
    return rel ? { href: rel, external: false } : null;
  }

  try {
    const parsed = new URL(trimmed);
    if (!parsed.hostname || parsed.username || parsed.password || parsed.origin === 'null') {
      return null;
    }
    const proto = parsed.protocol.toLowerCase();
    if (proto !== 'https:' && !(proto === 'http:' && isLoopbackHostname(parsed.hostname))) {
      return null;
    }
    return {
      href: parsed.toString(),
      external: !isSameTupleOrigin(parsed, loc?.origin),
    };
  } catch {
    return null;
  }
}

export function createActionableErrorLink(
  err,
  { className = 'flat-btn compact primary error-banner-action', onBeforeNavigate = null, onClick = null } = {},
) {
  if (!err || typeof err !== 'object' || !err.actionUrl || !err.actionLabel) return null;
  const sanitized = sanitizeActionUrl(err.actionUrl);
  const label = String(err.actionLabel || '').trim();
  if (!sanitized || !label) return null;
  const isExternal = err.actionExternal !== undefined ? Boolean(err.actionExternal) : sanitized.external;
  const link = document.createElement('a');
  link.className = className;
  link.href = sanitized.href;
  link.textContent = label;
  if (sanitized.external || isExternal) {
    link.rel = 'noopener noreferrer';
  }
  if (isExternal) {
    link.target = '_blank';
  }
  if (typeof onBeforeNavigate === 'function' || typeof onClick === 'function') {
    link.addEventListener('click', () => {
      if (!isExternal && typeof onBeforeNavigate === 'function') {
        try { onBeforeNavigate(); } catch {}
      }
      if (typeof onClick === 'function') {
        try { onClick(); } catch {}
      }
    });
  }
  return link;
}

/**
 * Safely populates a `.server-error-banner` (or inline error container) using DOM nodes
 * (`textContent` + validated `<a>`) without `innerHTML`, optionally rendering an actionable link.
 */
export function renderActionableErrorBanner(
  bannerEl,
  errOrMessage,
  {
    isSuccess = false,
    onBeforeNavigate = null,
    onActionClick = null,
    actionClassName = 'flat-btn compact primary error-banner-action',
  } = {},
) {
  if (!bannerEl) return false;
  if (!errOrMessage || (typeof errOrMessage === 'object' && errOrMessage.handled)) {
    bannerEl.hidden = true;
    bannerEl.classList.remove('is-success', 'has-action');
    bannerEl.replaceChildren();
    return false;
  }

  const msg = typeof errOrMessage === 'string'
    ? errOrMessage
    : (errOrMessage.message || 'Request failed');
  if (!msg) {
    bannerEl.hidden = true;
    bannerEl.classList.remove('is-success', 'has-action');
    bannerEl.replaceChildren();
    return false;
  }

  bannerEl.classList.toggle('is-success', Boolean(isSuccess));
  const link = !isSuccess
    ? createActionableErrorLink(errOrMessage, {
        className: actionClassName,
        onBeforeNavigate,
        onClick: onActionClick,
      })
    : null;

  if (link) {
    const textSpan = document.createElement('span');
    textSpan.className = 'error-banner-text';
    textSpan.textContent = msg;
    bannerEl.classList.add('has-action');
    bannerEl.replaceChildren(textSpan, link);
  } else {
    bannerEl.classList.remove('has-action');
    bannerEl.replaceChildren(msg);
  }
  bannerEl.hidden = false;
  return true;
}

export class ApiError extends Error {
  constructor(message, status = 0, options = undefined) {
    super(message, options?.cause !== undefined ? { cause: options.cause } : undefined);
    this.name = 'ApiError';
    this.status = status;
    this.code = typeof options?.code === 'string' ? options.code.trim() : '';
    const sanitizedAction = sanitizeActionUrl(options?.actionUrl);
    const rawLabel = typeof options?.actionLabel === 'string' ? options.actionLabel.trim() : '';
    this.actionUrl = sanitizedAction && rawLabel ? sanitizedAction.href : '';
    this.actionLabel = this.actionUrl ? rawLabel : '';
    this.actionExternal =
      options?.actionExternal !== undefined
        ? Boolean(options.actionExternal)
        : Boolean(this.actionUrl && sanitizedAction?.external && status !== 401);
    this.details = options?.details && typeof options.details === 'object' ? options.details : null;
    this.handled = false;
  }
}

export function isAbortError(err) {
  return Boolean(err && (err.name === 'AbortError' || err.cause?.name === 'AbortError'));
}

const MAX_KEEPALIVE_BODY_BYTES = 60_000;
const AUTH_SESSION_EXPIRED_MESSAGE =
  'Your authentication session has expired. Reload or sign in to continue.';

function buildRequestHeaders(headers = {}, extraDefaults = undefined) {
  const entries = [];
  if (headers) {
    if (typeof headers.entries === 'function') {
      for (const [k, v] of headers.entries()) {
        entries.push([String(k), String(v)]);
      }
    } else if (Array.isArray(headers)) {
      for (const pair of headers) {
        if (Array.isArray(pair) && pair.length >= 2) {
          entries.push([String(pair[0]), String(pair[1])]);
        }
      }
    } else if (typeof headers === 'object') {
      for (const [k, v] of Object.entries(headers)) {
        if (v !== undefined) {
          entries.push([String(k), String(v)]);
        }
      }
    }
  }

  const lowerKeys = new Set(entries.map(([k]) => k.toLowerCase()));
  const out = {};
  if (!lowerKeys.has('accept')) {
    out['Accept'] = 'application/json';
  }
  if (!lowerKeys.has('x-requested-with')) {
    out['X-Requested-With'] = 'XMLHttpRequest';
  }
  if (extraDefaults) {
    for (const [k, v] of Object.entries(extraDefaults)) {
      if (v !== undefined && !lowerKeys.has(k.toLowerCase())) {
        out[k] = String(v);
      }
    }
  }
  for (const [k, v] of entries) {
    out[k] = v;
  }
  return out;
}

function resolveCurrentReloadActionUrl(loc = globalThis.location) {
  if (loc && typeof loc.pathname === 'string' && loc.pathname) {
    const search = typeof loc.search === 'string' ? loc.search : '';
    const candidate = validateSameOriginRelativePath(`${loc.pathname}${search}`, loc);
    if (candidate) return candidate;
  }
  return '/';
}

function isHtmlRedirectResponse(resp) {
  if (!resp?.redirected) return false;
  const ct = resp.headers?.get?.('content-type') || '';
  return /\btext\/html\b/i.test(ct);
}

function createAuthSessionExpiredError(cause = undefined) {
  return new ApiError(AUTH_SESSION_EXPIRED_MESSAGE, 401, {
    code: 'auth_session_expired',
    actionLabel: 'Reload',
    actionUrl: resolveCurrentReloadActionUrl(),
    cause,
  });
}

async function sendRequest(
  url,
  {
    method = 'GET',
    headers = {},
    defaultHeaders = undefined,
    body = undefined,
    timeoutMs = DEFAULT_TIMEOUT_MS,
    signal = undefined,
    keepalive = false,
    timeoutMessage = '',
    failureMessage = 'Network request failed',
    silent = false,
  } = {},
) {
  const timeoutSignal = AbortSignal.timeout(timeoutMs);
  const fetchSignal = signal
    ? (typeof AbortSignal.any === 'function' ? AbortSignal.any([signal, timeoutSignal]) : signal)
    : timeoutSignal;

  const notifyError = (apiErr) => {
    if (!silent && apiErrorObserver && apiErr instanceof ApiError) {
      try {
        apiErrorObserver(apiErr, { url, method });
      } catch {}
    }
    return apiErr;
  };

  const useKeepalive = Boolean(
    keepalive &&
    (body === undefined ||
      (typeof body === 'string' && new Blob([body]).size <= MAX_KEEPALIVE_BODY_BYTES)),
  );
  const requestHeaders = buildRequestHeaders(headers, defaultHeaders);

  try {
    const resp = await fetch(url, {
      method,
      headers: requestHeaders,
      body,
      signal: fetchSignal,
      keepalive: useKeepalive,
    });

    let data = null;
    try {
      data = await resp.json();
    } catch (parseErr) {
      if (resp.status === 401 || isHtmlRedirectResponse(resp)) {
        throw notifyError(createAuthSessionExpiredError(parseErr));
      }
      if (!resp.ok) {
        throw notifyError(new ApiError(`HTTP ${resp.status} for ${url}`, resp.status, { cause: parseErr }));
      }
      throw notifyError(new ApiError(`Invalid JSON response from ${url}`, resp.status, { cause: parseErr }));
    }

    const hasStructuredError = Boolean(typeof data?.error === 'string' && data.error.trim());
    if (!hasStructuredError && (resp.status === 401 || isHtmlRedirectResponse(resp))) {
      throw notifyError(createAuthSessionExpiredError());
    }

    if (!resp.ok || data?.error) {
      throw notifyError(
        new ApiError(data?.error || `HTTP ${resp.status}`, resp.status, {
          code: data?.code,
          actionLabel: data?.actionLabel,
          actionUrl: data?.actionUrl,
          details: data && typeof data === 'object' ? data : null,
        }),
      );
    }
    return data;
  } catch (err) {
    if (err instanceof ApiError) throw err;
    if (err?.name === 'TimeoutError') {
      const msg = timeoutMessage || `Request timed out after ${Math.round(timeoutMs / 1000)}s`;
      throw notifyError(new ApiError(msg, 504, { cause: err }));
    }
    if (err?.name === 'AbortError') {
      throw err;
    }
    throw notifyError(new ApiError(err?.message || failureMessage, 0, { cause: err }));
  }
}

export async function requestJSON(
  url,
  {
    method = 'GET',
    headers = {},
    body = undefined,
    timeoutMs = DEFAULT_TIMEOUT_MS,
    signal = undefined,
    keepalive = false,
    silent = false,
  } = {},
) {
  let serializedBody;
  let defaultHeaders;
  if (body !== undefined) {
    defaultHeaders = { 'Content-Type': 'application/json' };
    serializedBody = JSON.stringify(body);
  }
  return sendRequest(url, {
    method,
    headers,
    defaultHeaders,
    body: serializedBody,
    timeoutMs,
    signal,
    keepalive,
    silent,
  });
}

export async function uploadBinary(url, { contentType, headers = {}, body, timeoutMs = 45_000 }) {
  return sendRequest(url, {
    method: 'POST',
    headers,
    defaultHeaders: contentType ? { 'Content-Type': contentType } : undefined,
    body,
    timeoutMs,
    timeoutMessage: 'Upload timed out',
    failureMessage: 'Upload failed',
  });
}

export const api = {
  fetchStatus: () => requestJSON('/api/status', { timeoutMs: 5_000 }),
  elaborate: (
    { workspaceId, environmentId, workspaceFiles, githubOrigin, leanOptions, filename, source },
    { signal } = {},
  ) =>
    requestJSON('/api/elaborate', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      signal,
      body: {
        workspaceId: workspaceId || undefined,
        environmentId: environmentId || undefined,
        workspaceFiles: workspaceFiles || undefined,
        githubOrigin: githubOrigin || undefined,
        leanOptions: Array.isArray(leanOptions) && leanOptions.length > 0 ? leanOptions : undefined,
        filename,
        source,
      },
    }),
  mutate: (payload) =>
    requestJSON('/api/mutate', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: payload,
    }),
  exportFile: (payload) =>
    requestJSON('/api/export', {
      method: 'POST',
      body: payload,
    }),
  listWorkspaces: ({ scope = '', q = '', env = '', sort = '', limit = 0, offset = 0 } = {}) => {
    const params = new URLSearchParams();
    if (scope) params.set('scope', scope);
    if (q) params.set('q', q);
    if (env) params.set('env', env);
    if (sort) params.set('sort', sort);
    if (limit > 0) params.set('limit', String(limit));
    if (offset > 0) params.set('offset', String(offset));
    const qs = params.size > 0 ? `?${params.toString()}` : '';
    return requestJSON(`/api/workspaces${qs}`);
  },
  updateUserWorkspacePrefs: (payload) =>
    requestJSON('/api/user/workspace-prefs', {
      method: 'PUT',
      body: payload,
    }),
  openWorkspace: (wsId, preferredFile = '', { elaborate = true, touchRecent = true } = {}) => {
    const params = new URLSearchParams();
    if (preferredFile) params.set('file', preferredFile);
    if (!elaborate) params.set('elaborate', 'false');
    if (!touchRecent) params.set('touchRecent', 'false');
    const qs = params.size > 0 ? `?${params.toString()}` : '';
    return requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}${qs}`, {
      timeoutMs: elaborate ? ELABORATE_TIMEOUT_MS : DEFAULT_TIMEOUT_MS,
    });
  },
  createWorkspace: ({ title = '', environmentId = '' } = {}) =>
    requestJSON('/api/workspaces', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: {
        title,
        environmentId: environmentId || undefined,
      },
    }),
  forkWorkspace: (wsId, payload = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/fork`, {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: payload,
    }),
  updateWorkspace: (wsId, payload) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}`, {
      method: 'PATCH',
      body: payload,
    }),
  deleteWorkspace: (wsId) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}`, {
      method: 'DELETE',
    }),
  saveWorkspaceFiles: (wsId, payload, { keepalive = false, silent = false } = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/files`, {
      method: 'PUT',
      timeoutMs: payload?.elaborate ? ELABORATE_TIMEOUT_MS : DEFAULT_TIMEOUT_MS,
      body: payload,
      keepalive,
      silent,
    }),
  renameWorkspaceEntry: (wsId, { oldPath, newPath }) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/rename`, {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: { oldPath, newPath },
    }),
  deleteWorkspaceEntry: (wsId, targetPath) =>
    requestJSON(
      `/api/workspaces/${encodeURIComponent(wsId)}/file?path=${encodeURIComponent(targetPath)}`,
      { method: 'DELETE' },
    ),
  importWorkspaceJson: (payload) =>
    requestJSON('/api/workspaces/import', {
      method: 'POST',
      body: payload,
      timeoutMs: 45_000,
    }),
  importWorkspaceZip: (qsString, arrayBuffer) =>
    uploadBinary(`/api/workspaces/import?${qsString}`, {
      contentType: 'application/zip',
      body: arrayBuffer,
    }),
  cloneGitWorkspace: (payload) =>
    requestJSON('/api/workspaces/clone', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: payload,
    }),
  openGitHubSnapshot: ({ repo, ref = '', dir = '', file = '', elaborate = true } = {}) => {
    const params = new URLSearchParams();
    params.set('repo', String(repo || '').trim());
    if (ref) params.set('ref', String(ref).trim());
    if (dir) params.set('dir', String(dir).trim());
    if (file) params.set('file', String(file).trim());
    if (!elaborate) params.set('elaborate', 'false');
    return requestJSON(`/api/github/snapshot?${params.toString()}`, {
      timeoutMs: elaborate ? ELABORATE_TIMEOUT_MS : DEFAULT_TIMEOUT_MS,
    });
  },
  getWorkspaceGitStatus: (wsId, { silent = false } = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/status`, { silent }),
  getWorkspaceGitHeadFile: (wsId, path, { silent = true } = {}) =>
    requestJSON(
      `/api/workspaces/${encodeURIComponent(wsId)}/git/head-file?path=${encodeURIComponent(path)}`,
      { silent },
    ),
  initWorkspaceGit: (wsId, payload = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/init`, {
      method: 'POST',
      body: payload,
    }),
  updateWorkspaceGitConfig: (wsId, payload = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/config`, {
      method: 'POST',
      body: payload,
    }),
  ensureWorkspaceDeployKey: (wsId, { regenerate = false } = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/deploy-key`, {
      method: 'POST',
      body: { regenerate },
    }),
  switchWorkspaceGitBranch: (wsId, { branch, create = false }) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/branch`, {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: { branch, create },
    }),
  commitWorkspaceGit: (wsId, payload) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/commit`, {
      method: 'POST',
      body: payload,
    }),
  syncWorkspaceGit: (wsId, payload = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/sync`, {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: payload,
    }),
  discardWorkspaceGit: (wsId, { paths = [] } = {}) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/discard`, {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: { paths },
    }),
  listGitCredentials: ({ silent = false } = {}) =>
    requestJSON('/api/git/credentials', { silent }),
  upsertGitCredential: (payload) =>
    requestJSON('/api/git/credentials', {
      method: 'PUT',
      body: payload,
    }),
  deleteGitCredential: (id) =>
    requestJSON(`/api/git/credentials?id=${encodeURIComponent(id)}`, {
      method: 'DELETE',
    }),
};
