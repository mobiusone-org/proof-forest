// Proof Forest — Unified HTTP API Client
// Centralizes `fetch()`, `resp.ok` inspection, structured error causes, and declarative deadlines.

const DEFAULT_TIMEOUT_MS = 30_000;
const ELABORATE_TIMEOUT_MS = 65_000;

export class ApiError extends Error {
  constructor(message, status = 0, options = undefined) {
    super(message, options);
    this.name = 'ApiError';
    this.status = status;
  }
}

export function isAbortError(err) {
  return Boolean(err && (err.name === 'AbortError' || err.cause?.name === 'AbortError'));
}

async function sendRequest(
  url,
  {
    method = 'GET',
    headers = {},
    body = undefined,
    timeoutMs = DEFAULT_TIMEOUT_MS,
    signal = undefined,
    timeoutMessage = '',
    failureMessage = 'Network request failed',
  } = {},
) {
  const timeoutSignal = AbortSignal.timeout(timeoutMs);
  const fetchSignal = signal
    ? (typeof AbortSignal.any === 'function' ? AbortSignal.any([signal, timeoutSignal]) : signal)
    : timeoutSignal;

  try {
    const resp = await fetch(url, {
      method,
      headers,
      body,
      signal: fetchSignal,
    });

    let data = null;
    try {
      data = await resp.json();
    } catch (parseErr) {
      if (!resp.ok) {
        throw new ApiError(`HTTP ${resp.status} for ${url}`, resp.status, { cause: parseErr });
      }
      throw new ApiError(`Invalid JSON response from ${url}`, resp.status, { cause: parseErr });
    }

    if (!resp.ok || data?.error) {
      throw new ApiError(data?.error || `HTTP ${resp.status}`, resp.status);
    }
    return data;
  } catch (err) {
    if (err instanceof ApiError) throw err;
    if (err?.name === 'TimeoutError') {
      const msg = timeoutMessage || `Request timed out after ${Math.round(timeoutMs / 1000)}s`;
      throw new ApiError(msg, 504, { cause: err });
    }
    if (err?.name === 'AbortError') {
      throw err;
    }
    throw new ApiError(err?.message || failureMessage, 0, { cause: err });
  }
}

export async function requestJSON(
  url,
  { method = 'GET', body = undefined, timeoutMs = DEFAULT_TIMEOUT_MS, signal = undefined } = {},
) {
  const headers = {};
  let serializedBody;
  if (body !== undefined) {
    headers['Content-Type'] = 'application/json';
    serializedBody = JSON.stringify(body);
  }
  return sendRequest(url, {
    method,
    headers,
    body: serializedBody,
    timeoutMs,
    signal,
  });
}

export async function uploadBinary(url, { contentType, body, timeoutMs = 45_000 }) {
  return sendRequest(url, {
    method: 'POST',
    headers: { 'Content-Type': contentType },
    body,
    timeoutMs,
    timeoutMessage: 'Upload timed out',
    failureMessage: 'Upload failed',
  });
}

export const api = {
  fetchStatus: () => requestJSON('/api/status', { timeoutMs: 5_000 }),
  elaborate: ({ workspaceId, environmentId, workspaceFiles, filename, source }, { signal } = {}) =>
    requestJSON('/api/elaborate', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      signal,
      body: {
        workspaceId: workspaceId || undefined,
        environmentId: environmentId || undefined,
        workspaceFiles: workspaceFiles || undefined,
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
  saveWorkspaceFiles: (wsId, payload) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/files`, {
      method: 'PUT',
      timeoutMs: payload?.elaborate ? ELABORATE_TIMEOUT_MS : DEFAULT_TIMEOUT_MS,
      body: payload,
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
  getWorkspaceGitStatus: (wsId) =>
    requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}/git/status`),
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
  listGitCredentials: () => requestJSON('/api/git/credentials'),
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
