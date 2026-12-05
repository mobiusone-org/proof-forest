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

async function sendRequest(
  url,
  {
    method = 'GET',
    headers = {},
    body = undefined,
    timeoutMs = DEFAULT_TIMEOUT_MS,
    timeoutMessage = '',
    failureMessage = 'Network request failed',
  } = {},
) {
  try {
    const resp = await fetch(url, {
      method,
      headers,
      body,
      signal: AbortSignal.timeout(timeoutMs),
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
    if (err instanceof DOMException && err.name === 'TimeoutError') {
      const msg = timeoutMessage || `Request timed out after ${Math.round(timeoutMs / 1000)}s`;
      throw new ApiError(msg, 504, { cause: err });
    }
    throw new ApiError(err?.message || failureMessage, 0, { cause: err });
  }
}

export async function requestJSON(url, { method = 'GET', body = undefined, timeoutMs = DEFAULT_TIMEOUT_MS } = {}) {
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
  elaborate: ({ workspaceId, filename, source }) =>
    requestJSON('/api/elaborate', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: {
        workspaceId: workspaceId || undefined,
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
  listWorkspaces: () => requestJSON('/api/workspaces'),
  openWorkspace: (wsId, preferredFile = '') => {
    const qs = preferredFile ? `?file=${encodeURIComponent(preferredFile)}` : '';
    return requestJSON(`/api/workspaces/${encodeURIComponent(wsId)}${qs}`, {
      timeoutMs: ELABORATE_TIMEOUT_MS,
    });
  },
  createWorkspace: ({ title = '', templateId = '' } = {}) =>
    requestJSON('/api/workspaces', {
      method: 'POST',
      timeoutMs: ELABORATE_TIMEOUT_MS,
      body: { title, templateId },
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
};
