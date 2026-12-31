// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Multi-File Workspace & File Tree Controller
// Disk is the single source of truth for workspace files; layout lives strictly in SidecarLayout.

import { ApiError, api, isAbortError, validateSameOriginRelativePath } from './api.js';
import { normalizeLayout, normalizeNoteColor } from './history.js';
import { planFileRenameImportUpdates } from './ide.js';
import {
  resolveLanguageProfile,
  getRegisteredProfiles,
  isSupportedSourcePath,
  isReservedProjectFile,
  SIDECAR_EXT,
} from './languages/index.js';

const PLAYGROUND_DRAFT_STORAGE_KEY = 'proof-forest.playgroundDraft.v1';
const PREFERRED_ENV_STORAGE_KEY = 'proof-forest.preferredEnv.v1';
const MAX_DRAFT_STORAGE_CHARS = 2_400_000;
const MAX_DRAFT_AGE_MS = 7 * 24 * 60 * 60 * 1000;
export const LAYOUT_AUTOSAVE_DEBOUNCE_MS = 800;
export const SOURCE_AUTOSAVE_DEBOUNCE_MS = 1_500;
export const SOURCE_AUTOSAVE_MAX_WAIT_MS = 10_000;
export const INTENTIONAL_NAV_GRACE_MS = 5_000;
const DEFAULT_STARTER_LEAN_SOURCE =
  '-- Lean 4 Proof Forest Workspace\n\ntheorem starter_goal (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n';

export const DEFAULT_SOURCE_URL = 'https://github.com/mobiusone-org/proof-forest';
export const DEFAULT_LICENSE_SPDX = 'AGPL-3.0-or-later';

export function sanitizeExternalSourceUrl(rawUrl, fallback = DEFAULT_SOURCE_URL) {
  if (typeof rawUrl !== 'string') return fallback;
  const trimmed = rawUrl.trim();
  if (!trimmed || trimmed.length > 2048 || /[\u0000-\u0020\u007f]/.test(trimmed)) {
    return fallback;
  }
  try {
    const u = new URL(trimmed);
    if ((u.protocol !== 'https:' && u.protocol !== 'http:') || !u.host || u.username || u.password) {
      return fallback;
    }
    return trimmed;
  } catch {
    return fallback;
  }
}

export function formatBuildAboutMeta(status = {}) {
  const version = typeof status?.version === 'string' && status.version.trim() ? status.version.trim() : 'dev';
  const revision = typeof status?.revision === 'string' ? status.revision.trim() : '';
  const license = typeof status?.license === 'string' && status.license.trim()
    ? status.license.trim()
    : DEFAULT_LICENSE_SPDX;
  const sourceUrl = sanitizeExternalSourceUrl(status?.sourceUrl);

  let shortRev = revision;
  if (shortRev) {
    const dirty = shortRev.endsWith('-dirty');
    const clean = dirty ? shortRev.slice(0, -'-dirty'.length) : shortRev;
    if (/^[0-9a-fA-F]{8,64}$/.test(clean)) {
      shortRev = dirty ? `${clean.slice(0, 7)}-dirty` : clean.slice(0, 7);
    }
  }

  let versionDisplay = version;
  if (version === 'dev' && shortRev) {
    versionDisplay = `dev (${shortRev})`;
  } else if (version !== 'dev' && shortRev.endsWith('-dirty')) {
    versionDisplay = `${version} (${shortRev})`;
  }

  const labelText = `Proof Forest ${versionDisplay} · ${license}`;
  const titleText = revision
    ? `Proof Forest ${version} (${revision}) — ${license}`
    : `Proof Forest ${version} — ${license}`;

  return {
    version,
    revision,
    shortRevision: shortRev,
    license,
    sourceUrl,
    labelText,
    titleText,
  };
}

export function hasModuleImports(source, filename = '') {
  if (!source) return false;
  const profile = resolveLanguageProfile({ filename });
  return profile.hasImports(source);
}

const LEAN_MATHLIB_IMPORT_ROOTS = new Set([
  'Mathlib',
  'Batteries',
  'Aesop',
  'Qq',
  'ProofWidgets',
  'Plausible',
  'ImportGraph',
  'LeanSearchClient',
]);

const LEAN_FULL_IMPORT_ROOTS = new Set(['Lean', 'Lake']);

function leanWorkspacePathToModuleName(relPath = '') {
  let clean = String(relPath || '').trim().replaceAll('\\', '/').replace(/^\/+/, '');
  if (clean.toLowerCase().endsWith('.lean')) {
    clean = clean.slice(0, -'.lean'.length);
  }
  return clean
    .split('/')
    .map((s) => s.trim())
    .filter((s) => s && s !== '.')
    .join('.');
}

export function resolvePassiveElaborationSkipReason({
  targetPath = '',
  targetSource = '',
  filesMap = null,
  environments = [],
  effectiveEnv = null,
} = {}) {
  if (effectiveEnv?.restricted) {
    return (
      String(effectiveEnv.restrictionMessage || '').trim() ||
      `${effectiveEnv.displayName || effectiveEnv.id || 'Selected prover environment'} is restricted for this session.`
    );
  }
  if (effectiveEnv?.executionPolicy === 'unrestricted') {
    return '';
  }
  const leanProfile = resolveLanguageProfile({ filename: targetPath });
  if (leanProfile.id !== 'lean4' || typeof leanProfile.parseImports !== 'function') {
    return '';
  }

  const modToSrc = new Map();
  if (filesMap instanceof Map) {
    for (const [p, rec] of filesMap.entries()) {
      if (resolveLanguageProfile({ filename: p }).id !== 'lean4') continue;
      const mod = leanWorkspacePathToModuleName(p);
      if (mod) modToSrc.set(mod, typeof rec === 'string' ? rec : String(rec?.source || ''));
    }
  } else if (Array.isArray(filesMap)) {
    for (const ent of filesMap) {
      if (!ent?.path || resolveLanguageProfile({ filename: ent.path }).id !== 'lean4') continue;
      const mod = leanWorkspacePathToModuleName(ent.path);
      if (mod) modToSrc.set(mod, String(ent.source || ''));
    }
  }
  const startMod = leanWorkspacePathToModuleName(targetPath) || '__target__';
  modToSrc.set(startMod, String(targetSource || ''));

  let mathlibRoot = '';
  let fullRoot = '';
  const visited = new Set([startMod]);
  const queue = [startMod];
  while (queue.length > 0) {
    const curMod = queue.shift();
    const curSrc = modToSrc.get(curMod) || '';
    for (const imp of leanProfile.parseImports(curSrc, null)) {
      const impMod = String(imp.moduleName || '').trim();
      if (!impMod) continue;
      if (modToSrc.has(impMod)) {
        if (!visited.has(impMod)) {
          visited.add(impMod);
          queue.push(impMod);
        }
        continue;
      }
      const root = impMod.split('.')[0];
      if (LEAN_MATHLIB_IMPORT_ROOTS.has(root)) {
        if (!mathlibRoot || root === 'Mathlib') mathlibRoot = root;
      } else if (LEAN_FULL_IMPORT_ROOTS.has(root) && !fullRoot) {
        fullRoot = root;
      }
    }
  }
  if (!mathlibRoot && !fullRoot) {
    return '';
  }

  const availEnvs = Array.isArray(environments)
    ? environments.filter((e) => e && e.available !== false && String(e.language || 'lean4').toLowerCase() === 'lean4')
    : [];
  const isMathlib = (e) => /(?:^|[^a-z0-9])mathlib(?:$|[^a-z0-9])/i.test(String(e.id || ''));
  const formatRestriction = (e) =>
    String(e.restrictionMessage || '').trim() ||
    `${e.displayName || e.id || 'Selected prover environment'} is restricted for this session.`;

  if (mathlibRoot) {
    const mathlibEnvs = availEnvs.filter(isMathlib);
    const restrictedHit = mathlibEnvs.find((e) => e.restricted);
    if (restrictedHit) return formatRestriction(restrictedHit);
    if (mathlibEnvs.length === 0) {
      return `import ${mathlibRoot} requires a Mathlib prover environment, which is not available on this server.`;
    }
    return '';
  }

  const fullEnvs = availEnvs.filter((e) => e.executionPolicy === 'unrestricted');
  const restrictedFull = fullEnvs.find((e) => e.restricted && !isMathlib(e)) || fullEnvs.find((e) => e.restricted);
  if (restrictedFull) return formatRestriction(restrictedFull);
  if (fullEnvs.length === 0) {
    return `import ${fullRoot} requires an unrestricted Full prover environment, which is not available on this server.`;
  }
  return '';
}

export function sourceHasProofDeclaration(path = '', source = '') {
  const src = String(source || '');
  if (!src.trim()) return false;
  const profile = resolveLanguageProfile({ filename: path });
  const starters = profile.vocabulary?.proofDeclStarters;
  if (!starters || typeof profile.tokenize !== 'function') return false;
  for (const tok of profile.tokenize(src)) {
    if (tok.kind === 'keyword' && starters.has(src.slice(tok.start, tok.end))) {
      return true;
    }
  }
  return false;
}

export function chooseInitialWorkspaceFile(entries = []) {
  if (!Array.isArray(entries) || entries.length === 0) return '';
  const pickFrom = (pool) => {
    for (const cand of ['Main.lean', 'Basic.lean', 'Main.v', 'Main.thy']) {
      const hit = pool.find((e) => e.path.toLowerCase() === cand.toLowerCase());
      if (hit) return hit.path;
    }
    const topHit = pool.find((e) => !e.path.includes('/'));
    if (topHit) return topHit.path;
    const baseHit = pool.find((e) => {
      const base = e.path.split('/').pop()?.toLowerCase() || '';
      return base === 'basic.lean' || base === 'main.lean';
    });
    if (baseHit) return baseHit.path;
    return pool[0].path;
  };
  const proofEntries = entries.filter((e) => sourceHasProofDeclaration(e.path, e.source));
  return proofEntries.length > 0 ? pickFrom(proofEntries) : pickFrom(entries);
}

export function inferWorkspaceAutoEnvironment(entries = [], environments = [], defaultEnvironmentId = '') {
  if (!Array.isArray(entries) || entries.length === 0 || !Array.isArray(environments) || environments.length === 0) {
    return { environmentId: '', reason: '' };
  }
  const activeCand = chooseInitialWorkspaceFile(entries) || entries[0].path;
  const profile = resolveLanguageProfile({ filename: activeCand });
  const selectable = environments.filter(
    (e) => e && e.available !== false && !e.restricted && String(e.language || '').toLowerCase() === profile.id,
  );
  if (selectable.length === 0) {
    return { environmentId: '', reason: '' };
  }
  const defId = String(defaultEnvironmentId || '').trim();
  const finish = (envId, reason) => {
    if (!envId) return { environmentId: '', reason: '' };
    if ((defId && envId === defId) || (!defId && environments.length <= 1)) {
      return { environmentId: envId, reason: '' };
    }
    return { environmentId: envId, reason };
  };
  if (profile.id !== 'lean4') {
    return finish(selectable[0].id, `${profile.displayName} source files`);
  }

  let mathlibRoot = '';
  let fullRoot = '';
  for (const ent of entries) {
    const entProfile = resolveLanguageProfile({ filename: ent.path });
    if (entProfile.id !== 'lean4' || typeof entProfile.parseImports !== 'function') continue;
    for (const imp of entProfile.parseImports(ent.source || '', null)) {
      const root = String(imp.moduleName || '').split('.')[0];
      if (LEAN_MATHLIB_IMPORT_ROOTS.has(root)) {
        if (!mathlibRoot || root === 'Mathlib') mathlibRoot = root;
      } else if (LEAN_FULL_IMPORT_ROOTS.has(root) && !fullRoot) {
        fullRoot = root;
      }
    }
  }
  const isMathlib = (e) => /(?:^|[^a-z0-9])mathlib(?:$|[^a-z0-9])/i.test(String(e.id || ''));
  if (mathlibRoot) {
    const hit = selectable.find(isMathlib);
    if (hit) return finish(hit.id, `import ${mathlibRoot}`);
  }
  if (fullRoot) {
    const hit =
      selectable.find((e) => e.executionPolicy === 'unrestricted' && !isMathlib(e)) ||
      selectable.find((e) => e.executionPolicy === 'unrestricted');
    if (hit) return finish(hit.id, `import ${fullRoot}`);
  }
  return { environmentId: '', reason: '' };
}

export function canonicalLayoutSig(layout) {
  if (!layout) return '';
  const norm = {
    o: layout.orientation || 'gentzen',
    t: layout.title || '',
    trees: sortMapEntries(layout.treeOffsets),
    nodes: sortMapEntries(layout.nodeOffsets),
    folds: Object.keys(layout.foldedNodes || {}).filter((k) => layout.foldedNodes[k]).toSorted(),
    notes: (layout.notes || []).map((n) => {
      const anchor = typeof n.anchorNodeId === 'string' ? n.anchorNodeId.trim() : '';
      const color = normalizeNoteColor(n.color);
      if (anchor) {
        return {
          id: n.id,
          b: n.body || '',
          c: color,
          a: anchor,
          ox: Math.round(n.offsetX || 0),
          oy: Math.round(n.offsetY || 0),
        };
      }
      return {
        id: n.id,
        b: n.body || '',
        c: color,
        x: Math.round(n.x || 0),
        y: Math.round(n.y || 0),
      };
    }),
  };
  return JSON.stringify(norm);
}

const EMPTY_LAYOUT_SIG = canonicalLayoutSig(normalizeLayout(null));

function hasNonDefaultLayout(layout) {
  const norm = normalizeLayout(layout);
  return canonicalLayoutSig(norm) !== EMPTY_LAYOUT_SIG;
}

function sortMapEntries(obj) {
  if (!obj) return [];
  return Object.keys(obj)
    .toSorted()
    .map((k) => [k, Math.round(obj[k]?.x || 0), Math.round(obj[k]?.y || 0)]);
}

export function normalizeClientSourcePath(raw, defaultExt = '.lean') {
  let s = String(raw || '').replace(/\\/g, '/').trim().replace(/^\/+/, '');
  if (!s) throw new Error(`Enter a file name (e.g. Helper${defaultExt} or TypeSafety/Helper${defaultExt}).`);
  if (s.includes('..') || s.includes(':')) {
    throw new Error('Relative parent traversal ("..") is not allowed.');
  }
  const parts = s.split('/').map((p) => p.trim()).filter(Boolean);
  if (parts.length === 0) throw new Error('File path cannot be empty.');
  for (const seg of parts) {
    if (seg === '.' || seg === '..' || seg.startsWith('.')) {
      throw new Error(`Invalid path segment "${seg}".`);
    }
  }
  let joined = parts.join('/');
  const knownExts = getRegisteredProfiles().flatMap((p) => p.extensions);
  const lower = joined.toLowerCase();
  if (!knownExts.some((ext) => lower.endsWith(ext))) {
    joined += defaultExt;
  }
  if (isReservedProjectFile(joined)) {
    throw new Error(`${parts[parts.length - 1]} is reserved; choose a module file name.`);
  }
  return joined;
}

export function buildFolderTree(fileRecords) {
  const root = { name: '', path: '', folders: new Map(), files: [] };
  const sorted = Array.from(fileRecords).toSorted((a, b) => a.path.localeCompare(b.path));
  for (const rec of sorted) {
    const segs = rec.path.split('/');
    let cur = root;
    let prefix = '';
    for (let i = 0; i < segs.length - 1; i++) {
      const dirName = segs[i];
      prefix = prefix ? `${prefix}/${dirName}` : dirName;
      if (!cur.folders.has(dirName)) {
        cur.folders.set(dirName, { name: dirName, path: prefix, folders: new Map(), files: [] });
      }
      cur = cur.folders.get(dirName);
    }
    cur.files.push(rec);
  }
  return root;
}

export function parseUrlGitHubParams(urlSearch = '') {
  const params = new URLSearchParams(urlSearch || '');
  const repo = String(params.get('gh') || '').trim();
  if (!repo) return null;
  return {
    repo,
    ref: String(params.get('ref') || '').trim(),
    dir: String(params.get('dir') || '').trim(),
    file: String(params.get('file') || '').trim(),
  };
}

export function normalizeGitHubSnapshotMeta(raw) {
  if (!raw || typeof raw !== 'object') return null;
  const owner = typeof raw.owner === 'string' ? raw.owner.trim() : '';
  const repo = typeof raw.repo === 'string' ? raw.repo.trim() : '';
  if (!owner || !repo) return null;
  const ref = typeof raw.ref === 'string' ? raw.ref.trim() : '';
  const commit = typeof raw.commit === 'string' ? raw.commit.trim() : '';
  const subdir = typeof raw.subdir === 'string' ? raw.subdir.trim() : '';
  const srcDir = typeof raw.srcDir === 'string' ? raw.srcDir.trim() : '';
  const leanToolchain = typeof raw.leanToolchain === 'string' ? raw.leanToolchain.trim() : '';
  const leanOptions =
    Array.isArray(raw.leanOptions) && raw.leanOptions.length > 0
      ? raw.leanOptions
          .filter((o) => o && typeof o === 'object' && typeof o.name === 'string' && o.name.trim())
          .map((o) => {
            const ent = { name: o.name.trim() };
            if (typeof o.boolVal === 'boolean') ent.boolVal = o.boolVal;
            else if (typeof o.natVal === 'number' && Number.isInteger(o.natVal) && o.natVal >= 0) ent.natVal = o.natVal;
            else if (typeof o.strVal === 'string') ent.strVal = o.strVal;
            return ent;
          })
          .filter((o) => 'boolVal' in o || 'natVal' in o || 'strVal' in o)
      : undefined;
  const webUrl = typeof raw.webUrl === 'string' ? raw.webUrl.trim() : `https://github.com/${owner}/${repo}`;
  const cloneUrl = typeof raw.cloneUrl === 'string' ? raw.cloneUrl.trim() : `https://github.com/${owner}/${repo}.git`;
  const canonicalSpec =
    typeof raw.canonicalSpec === 'string' && raw.canonicalSpec.trim()
      ? raw.canonicalSpec.trim()
      : (ref && ref.toUpperCase() !== 'HEAD' ? `${owner}/${repo}@${ref}` : `${owner}/${repo}`);
  const out = {
    owner,
    repo,
    ref,
    commit,
    subdir,
    srcDir,
    leanToolchain,
    webUrl,
    cloneUrl,
    canonicalSpec,
  };
  if (leanOptions && leanOptions.length > 0) {
    out.leanOptions = leanOptions;
  }
  return out;
}

function parseClientGitHubSpec(rawSpec = '', refOverride = '', dirOverride = '') {
  const spec = String(rawSpec || '').trim();
  if (!spec) return null;
  let owner = '';
  let repo = '';
  let parsedRef = '';
  let parsedDir = '';

  const lower = spec.toLowerCase();
  if (lower.startsWith('https://') || lower.startsWith('http://') || lower.startsWith('github.com/')) {
    try {
      const u = new URL(lower.startsWith('github.com/') ? `https://${spec}` : spec);
      const host = u.hostname.toLowerCase();
      if (host !== 'github.com' && host !== 'www.github.com') return null;
      const segs = u.pathname.split('/').filter(Boolean);
      if (segs.length < 2) return null;
      owner = segs[0];
      repo = segs[1].replace(/\.git$/i, '');
      if (segs.length >= 4 && (segs[2] === 'tree' || segs[2] === 'blob')) {
        parsedRef = segs[3];
        if (segs[2] === 'tree' && segs.length > 4) {
          parsedDir = segs.slice(4).join('/');
        }
      }
    } catch {
      return null;
    }
  } else {
    let base = spec;
    const atIdx = spec.indexOf('@');
    if (atIdx >= 0) {
      base = spec.slice(0, atIdx);
      parsedRef = spec.slice(atIdx + 1);
    }
    const segs = base.replace(/^\/+|\/+$/g, '').split('/');
    if (segs.length !== 2) return null;
    owner = segs[0];
    repo = segs[1].replace(/\.git$/i, '');
  }
  if (!owner || !repo) return null;
  const ref = String(refOverride || parsedRef || '').trim();
  const dir = String(dirOverride || parsedDir || '').trim().replace(/^\/+|\/+$/g, '');
  return {
    owner: owner.toLowerCase(),
    repo: repo.toLowerCase(),
    ref: ref.toUpperCase() === 'HEAD' ? '' : ref,
    dir,
  };
}

export function githubDraftMatchesUrl(draftGh, urlGh) {
  if (!draftGh || !urlGh?.repo) return false;
  const parsed = parseClientGitHubSpec(urlGh.repo, urlGh.ref, urlGh.dir);
  if (!parsed) return false;
  if (parsed.owner !== String(draftGh.owner || '').toLowerCase()) return false;
  if (parsed.repo !== String(draftGh.repo || '').toLowerCase()) return false;
  if (parsed.ref) {
    const draftRef = String(draftGh.ref || '').trim();
    const draftCommit = String(draftGh.commit || '').trim();
    if (parsed.ref !== draftRef && parsed.ref.toLowerCase() !== draftCommit.toLowerCase()) {
      return false;
    }
  }
  if (parsed.dir !== String(draftGh.subdir || '').trim()) return false;
  return true;
}

export class WorkspaceController {
  constructor(callbacks) {
    this.cb = callbacks;
    this.workspaces = [];
    this.pinnedWorkspaces = [];
    this.recentWorkspaces = [];
    this.sampleWorkspaces = [];
    this.pinnedIds = new Set();
    this.ownedTotal = 0;
    this.portalTotal = 0;
    this.samplesTotal = 0;
    this.collapsedFolders = new Set();
    this.session = {
      version: 'dev',
      revision: '',
      sourceUrl: DEFAULT_SOURCE_URL,
      license: DEFAULT_LICENSE_SPDX,
      authMode: 'none',
      authenticated: true,
      userId: '',
      displayLabel: '',
      sessionBadge: '',
      sessionNote: '',
      uiExtensionUrl: '',
      policy: {
        allowPrivateVisibility: true,
        allowMembersVisibility: true,
        allowPublicVisibility: true,
        allowManualGitCredentials: true,
        allowGitHubSnapshot: true,
      },
      canPersist: true,
      canExecute: true,
      allowPublicListing: true,
      gitDetected: false,
      gitAmbientEnabled: false,
      authLoginUrl: '',
      authLogoutUrl: '',
      defaultEnvironmentId: '',
      environments: [],
    };
    this.current = {
      id: '',
      title: 'Proof Forest',
      description: '',
      templateId: '',
      environmentId: '',
      ownerId: '',
      ownerLabel: '',
      visibility: 'private',
      canWrite: true,
      unsavedLocalBuffer: false,
      activePath: '',
      vcsMode: '',
      gitBranch: '',
      gitRemoteUrl: '',
      sidecarTracked: true,
      github: null,
      sourceRev: 1,
      files: new Map(),
    };
    this._saveTimer = null;
    this._saveTimerDueAt = 0;
    this._firstUnsavedEditAt = 0;
    this._pendingAutoSaveAfterFlight = false;
    this._draftTimer = null;
    this._draftPersistedOk = true;
    this._intentionalNavUntil = 0;
    this._signingOut = false;
    this._inFlightSaves = 0;
    this._inFlightSavePromises = new Set();
    this._elabAbort = null;
    this._bootstrapped = false;
  }

  get isBootstrapped() {
    return this._bootstrapped;
  }

  setSessionStatus(status = {}) {
    this._signingOut = false;
    const allowPublicListing = status.allowPublicListing !== undefined ? Boolean(status.allowPublicListing) : true;
    const rawPolicy = status.policy && typeof status.policy === 'object' ? status.policy : null;
    const policy = {
      allowPrivateVisibility: rawPolicy?.allowPrivateVisibility !== undefined
        ? Boolean(rawPolicy.allowPrivateVisibility)
        : true,
      allowMembersVisibility: allowPublicListing && (
        rawPolicy?.allowMembersVisibility !== undefined
          ? Boolean(rawPolicy.allowMembersVisibility)
          : true
      ),
      allowPublicVisibility: allowPublicListing && (
        rawPolicy?.allowPublicVisibility !== undefined
          ? Boolean(rawPolicy.allowPublicVisibility)
          : true
      ),
      allowManualGitCredentials: rawPolicy?.allowManualGitCredentials !== undefined
        ? Boolean(rawPolicy.allowManualGitCredentials)
        : true,
      allowGitHubSnapshot: rawPolicy?.allowGitHubSnapshot !== undefined
        ? Boolean(rawPolicy.allowGitHubSnapshot)
        : true,
    };
    const about = formatBuildAboutMeta(status);
    this.session = {
      version: about.version,
      revision: about.revision,
      sourceUrl: about.sourceUrl,
      license: about.license,
      authMode: status.authMode || 'none',
      authenticated: status.authenticated !== undefined ? Boolean(status.authenticated) : true,
      userId: status.userId || '',
      displayLabel: status.displayLabel || '',
      sessionBadge: typeof status.sessionBadge === 'string' ? status.sessionBadge.trim() : '',
      sessionNote: typeof status.sessionNote === 'string' ? status.sessionNote.trim() : '',
      uiExtensionUrl: validateSameOriginRelativePath(status.uiExtensionUrl),
      policy,
      canPersist: status.canPersist !== undefined ? Boolean(status.canPersist) : true,
      canExecute: status.canExecute !== undefined ? Boolean(status.canExecute) : true,
      allowPublicListing,
      gitDetected: Boolean(status.gitDetected),
      gitAmbientEnabled: Boolean(status.gitAmbientEnabled),
      authLoginUrl: status.authLoginUrl || '',
      authLogoutUrl: status.authLogoutUrl || '',
      defaultEnvironmentId: status.defaultEnvironmentId || '',
      environments: Array.isArray(status.environments) ? status.environments : [],
    };
  }

  getEnvironmentById(envId) {
    const id = String(envId || '').trim();
    if (!id) return null;
    return this.session.environments.find((e) => e.id === id) || null;
  }

  environmentSupportsFilename(env, filename = '') {
    if (!env || !Array.isArray(env.extensions) || env.extensions.length === 0) return true;
    const lower = String(filename || '').trim().toLowerCase();
    const dotIdx = lower.lastIndexOf('.');
    if (dotIdx < 0) return true;
    const ext = lower.slice(dotIdx);
    return env.extensions.some((x) => String(x).toLowerCase() === ext);
  }

  rememberPreferredEnvironment(envId) {
    const clean = String(envId || '').trim();
    if (!clean) return;
    try {
      localStorage.setItem(PREFERRED_ENV_STORAGE_KEY, clean);
    } catch {}
  }

  isEnvironmentSelectable(env) {
    return Boolean(env && env.available !== false && !env.restricted);
  }

  resolvePreferredNewWorkspaceEnvironment() {
    let stored = '';
    try {
      stored = String(localStorage.getItem(PREFERRED_ENV_STORAGE_KEY) || '').trim();
    } catch {}
    for (const candId of [stored, this.current.environmentId]) {
      if (!candId) continue;
      const env = this.getEnvironmentById(candId);
      if (this.isEnvironmentSelectable(env)) {
        return env.id;
      }
    }
    return '';
  }

  resolveAutoEnvironment(filename = this.current.activePath) {
    const envs = this.session.environments || [];
    const lower = String(filename || '').trim().toLowerCase();
    const dotIdx = lower.lastIndexOf('.');
    const ext = dotIdx >= 0 ? lower.slice(dotIdx) : '.lean';
    if (this.session.defaultEnvironmentId) {
      const def = this.getEnvironmentById(this.session.defaultEnvironmentId);
      if (this.isEnvironmentSelectable(def) && Array.isArray(def.extensions) && def.extensions.some((x) => String(x).toLowerCase() === ext)) {
        return def;
      }
    }
    return (
      envs.find((e) => this.isEnvironmentSelectable(e) && Array.isArray(e.extensions) && e.extensions.some((x) => String(x).toLowerCase() === ext)) ||
      envs.find((e) => !e.restricted && Array.isArray(e.extensions) && e.extensions.some((x) => String(x).toLowerCase() === ext)) ||
      null
    );
  }

  resolveEffectiveEnvironment(filename = this.current.activePath) {
    if (this.current.environmentId) {
      const explicit = this.getEnvironmentById(this.current.environmentId);
      if (!explicit) return null;
      if (this.environmentSupportsFilename(explicit, filename)) {
        return explicit;
      }
    }
    return this.resolveAutoEnvironment(filename);
  }

  resolveUneditedElaborationSkipReason(rec = this.activeFile) {
    if (!rec) return '';
    return resolvePassiveElaborationSkipReason({
      targetPath: rec.path,
      targetSource: rec.source,
      filesMap: this.current.files,
      environments: this.session.environments || [],
      effectiveEnv: this.resolveEffectiveEnvironment(rec.path),
    });
  }

  get preferredFileExtension() {
    const env = this.resolveEffectiveEnvironment();
    if (env && Array.isArray(env.extensions) && env.extensions.length > 0) {
      return env.extensions[0];
    }
    const active = String(this.current.activePath || '');
    const dotIdx = active.lastIndexOf('.');
    if (dotIdx >= 0) {
      const ext = active.slice(dotIdx);
      if (isSupportedSourcePath(`x${ext}`)) return ext;
    }
    return '.lean';
  }

  get isDraftPersistedInStorage() {
    return this._draftPersistedOk;
  }

  hasUnsavedPlaygroundEdits() {
    if (this.canWriteCurrent) return false;
    if (!this.current.id && this.current.unsavedLocalBuffer && this.current.files.size > 0) return true;
    for (const rec of this.current.files.values()) {
      if (rec.dirty) return true;
    }
    return false;
  }

  hasUnsavedOwnedEdits() {
    if (!this.canWriteCurrent || !this.current.id) return false;
    for (const rec of this.current.files.values()) {
      if (rec.dirty) return true;
    }
    return false;
  }

  prepareForSignOut() {
    this._signingOut = true;
    this.clearIntentionalNavigation();
    this._clearAutoSaveTimer({ resetWindow: true });
    this.clearBrowserDraft();
    try {
      localStorage.removeItem(PREFERRED_ENV_STORAGE_KEY);
    } catch {}
  }

  get isIntentionalNavigationActive() {
    return this._intentionalNavUntil > 0 && Date.now() < this._intentionalNavUntil;
  }

  clearIntentionalNavigation() {
    this._intentionalNavUntil = 0;
  }

  markIntentionalNavigation(graceMs = INTENTIONAL_NAV_GRACE_MS) {
    this.flushBrowserDraftSync();
    const duration = Math.max(0, Number(graceMs) || 0);
    this._intentionalNavUntil = duration > 0 ? Date.now() + duration : 0;
    return Boolean(this.isDraftPersistedInStorage);
  }

  shouldPreventBeforeUnload({ flushDraft = true } = {}) {
    const intentional = this.isIntentionalNavigationActive;
    if (flushDraft) {
      this.flushBrowserDraftSync();
    }
    if (this.canWriteCurrent) {
      return this.hasAnyUnsaved() && (!intentional || !this.isDraftPersistedInStorage);
    }
    return this.hasUnsavedPlaygroundEdits() && !this.isDraftPersistedInStorage;
  }

  async prepareForNavigation({ flushServerSave = true, onBeforeNavigate = null } = {}) {
    const syncBeforeNav = () => {
      this.markIntentionalNavigation();
      if (typeof onBeforeNavigate === 'function') {
        try {
          onBeforeNavigate();
        } catch {}
      }
    };
    syncBeforeNav();
    if (
      flushServerSave &&
      !this._signingOut &&
      this.session.canExecute &&
      this.canWriteCurrent &&
      this.hasAnyUnsaved()
    ) {
      try {
        await this.flushPendingSave();
      } catch {
        // Fall back to the localStorage draft persisted by markIntentionalNavigation().
      }
      syncBeforeNav();
    }
    return {
      savedOnServer: !this.hasAnyUnsaved(),
      draftPersisted: Boolean(this.isDraftPersistedInStorage),
    };
  }

  _clearAutoSaveTimer({ resetWindow = false } = {}) {
    if (this._saveTimer) {
      clearTimeout(this._saveTimer);
      this._saveTimer = null;
    }
    this._saveTimerDueAt = 0;
    if (resetWindow) {
      this._firstUnsavedEditAt = 0;
      this._pendingAutoSaveAfterFlight = false;
    }
  }

  _hasDormantAuthenticatedDraftInStorage() {
    if (this.session.authenticated) return false;
    try {
      const raw = localStorage.getItem(PLAYGROUND_DRAFT_STORAGE_KEY);
      if (!raw) return false;
      const parsed = JSON.parse(raw);
      return Boolean(typeof parsed?.actorUserId === 'string' && parsed.actorUserId.trim());
    } catch {
      return false;
    }
  }

  clearBrowserDraft() {
    if (this._draftTimer) {
      clearTimeout(this._draftTimer);
      this._draftTimer = null;
    }
    this._draftPersistedOk = true;
    try {
      localStorage.removeItem(PLAYGROUND_DRAFT_STORAGE_KEY);
    } catch {}
  }

  scheduleBrowserDraftSave(delayMs = 350) {
    if (this._signingOut || !this.session.canExecute) return;
    if (this._draftTimer) clearTimeout(this._draftTimer);
    this._draftTimer = setTimeout(() => {
      this._draftTimer = null;
      this.flushBrowserDraftSync({ captureLive: false });
    }, delayMs);
  }

  flushBrowserDraftSync({ captureLive = true, forceEmergency = false } = {}) {
    if (this._draftTimer) {
      clearTimeout(this._draftTimer);
      this._draftTimer = null;
    }
    if (this._signingOut || (!forceEmergency && !this.session.canExecute)) {
      return false;
    }
    if (captureLive) {
      this.captureOutgoingState();
    }

    const isOwnedDirtyMode = !forceEmergency && this.canWriteCurrent;
    if (!forceEmergency) {
      if (isOwnedDirtyMode) {
        if (!this.hasUnsavedOwnedEdits()) {
          this.clearBrowserDraft();
          return false;
        }
      } else if (!this.hasUnsavedPlaygroundEdits()) {
        if (!this._hasDormantAuthenticatedDraftInStorage()) {
          this.clearBrowserDraft();
        }
        return false;
      }
    } else if (this.current.files.size === 0) {
      return false;
    }

    const buildDraftFiles = (dirtyOnly) => {
      const out = [];
      for (const rec of this.current.files.values()) {
        if (dirtyOnly && !rec.dirty) continue;
        const normLayout = normalizeLayout(rec.layout);
        const entry = {
          path: rec.path,
          source: rec.source,
        };
        if (isOwnedDirtyMode) {
          entry.baseSavedSource = rec.savedSource;
        }
        if (hasNonDefaultLayout(normLayout)) {
          entry.layout = normLayout;
        }
        out.push(entry);
      }
      return out;
    };

    const githubMeta = !forceEmergency ? normalizeGitHubSnapshotMeta(this.current.github) : null;
    const files = buildDraftFiles(isOwnedDirtyMode);
    if (files.length === 0) {
      return false;
    }
    const serializeDraft = (fileList) =>
      JSON.stringify({
        version: 1,
        draftKind: isOwnedDirtyMode ? 'owned-dirty' : 'playground',
        authMode: this.session.authMode || 'none',
        savedAt: Date.now(),
        actorUserId: this.session.authenticated ? (this.session.userId || '') : '',
        baseWorkspaceId: forceEmergency ? '' : (this.current.id || ''),
        github: githubMeta || undefined,
        environmentId: this.current.environmentId || '',
        title: this.current.title || 'Scratch Playground',
        activePath: this.current.activePath || fileList[0]?.path || '',
        files: fileList,
      });

    let payload = serializeDraft(files);
    if (payload.length > MAX_DRAFT_STORAGE_CHARS && githubMeta && !isOwnedDirtyMode) {
      const dirtyFiles = buildDraftFiles(true);
      if (dirtyFiles.length > 0) {
        payload = serializeDraft(dirtyFiles);
      }
    }
    if (payload.length > MAX_DRAFT_STORAGE_CHARS) {
      this._draftPersistedOk = false;
      return false;
    }
    try {
      localStorage.setItem(PLAYGROUND_DRAFT_STORAGE_KEY, payload);
      this._draftPersistedOk = true;
      return true;
    } catch {
      this._draftPersistedOk = false;
      return false;
    }
  }

  _readSavedBrowserDraft() {
    let raw = '';
    try {
      raw = localStorage.getItem(PLAYGROUND_DRAFT_STORAGE_KEY) || '';
    } catch {
      return null;
    }
    if (!raw) return null;
    try {
      const parsed = JSON.parse(raw);
      if (
        parsed?.version !== 1 ||
        !Array.isArray(parsed.files) ||
        parsed.files.length === 0 ||
        !Number.isFinite(parsed.savedAt) ||
        Date.now() - parsed.savedAt > MAX_DRAFT_AGE_MS
      ) {
        this.clearBrowserDraft();
        return null;
      }
      const cleanFiles = [];
      for (const item of parsed.files) {
        if (!item || typeof item.source !== 'string') continue;
        const normPath = normalizeClientSourcePath(item.path);
        const cleanItem = {
          path: normPath,
          source: item.source,
          layout: normalizeLayout(item.layout),
        };
        if (typeof item.baseSavedSource === 'string') {
          cleanItem.baseSavedSource = item.baseSavedSource;
        }
        cleanFiles.push(cleanItem);
      }
      if (cleanFiles.length === 0) {
        this.clearBrowserDraft();
        return null;
      }
      return {
        draftKind: parsed.draftKind === 'owned-dirty' ? 'owned-dirty' : 'playground',
        authMode: typeof parsed.authMode === 'string' ? parsed.authMode.trim() : '',
        actorUserId: typeof parsed.actorUserId === 'string' ? parsed.actorUserId.trim() : '',
        baseWorkspaceId: typeof parsed.baseWorkspaceId === 'string' ? parsed.baseWorkspaceId.trim() : '',
        github: normalizeGitHubSnapshotMeta(parsed.github),
        environmentId: typeof parsed.environmentId === 'string' ? parsed.environmentId.trim() : '',
        title: typeof parsed.title === 'string' && parsed.title.trim() ? parsed.title.trim() : 'Recovered Draft',
        activePath: typeof parsed.activePath === 'string' ? parsed.activePath.trim() : cleanFiles[0].path,
        files: cleanFiles,
      };
    } catch {
      this.clearBrowserDraft();
      return null;
    }
  }

  _createUnsavedDraftRecord(path, source, layout) {
    return {
      path,
      source,
      savedSource: '',
      layout,
      savedLayoutSig: '',
      dirty: true,
      saving: false,
      forest: null,
      elaboratedSource: null,
      elaboratedAtRev: 0,
      camera: null,
      selectedNodeId: null,
      undoStack: [],
      redoStack: [],
      pendingLayoutMigrations: [],
    };
  }

  async _activateHydratedDraft(draftRestoredInfo = null) {
    this._bootstrapped = true;
    this.cb.onWorkspaceListChanged?.();
    this.cb.onTreeChanged?.();
    this.cb.onWorkspaceGitChanged?.(this.current.id);
    const active = this.activeFile;
    if (active) {
      this.cb.onActivateFile(active, { fitAfter: false, verifying: true });
    }
    if (draftRestoredInfo) {
      this.cb.onDraftRestored?.(draftRestoredInfo);
    }
    if (active) {
      await this._elaborateAndActivate(active, { fitAfter: true, stage2: true });
    }
  }

  async _hydrateLocalDraftAsScratch(draft) {
    const activeFile = draft.files.some((f) => f.path === draft.activePath)
      ? draft.activePath
      : (chooseInitialWorkspaceFile(draft.files) || draft.files[0].path);
    const inferred = draft.environmentId
      ? { environmentId: draft.environmentId, reason: '' }
      : inferWorkspaceAutoEnvironment(
          draft.files,
          this.session.environments,
          this.session.defaultEnvironmentId,
        );
    return this._applySnapshot(
      {
        id: '',
        title: draft.title || 'Recovered Draft',
        environmentId: inferred.environmentId || '',
        autoEnvironmentReason: inferred.reason || undefined,
        fileCount: draft.files.length,
        canWrite: false,
        unsavedLocalBuffer: true,
        visibility: 'private',
        activeFile,
        github: draft.github || undefined,
        files: draft.files,
      },
      { fitAfter: true, clearFiles: true, refreshList: false },
    );
  }

  async _hydrateGitHubDraft(draft, preferredFile = '') {
    const gh = draft?.github;
    if (!gh) {
      return this._hydrateLocalDraftAsScratch(draft);
    }
    let baseSnap = null;
    try {
      baseSnap = await api.openGitHubSnapshot({
        repo: gh.canonicalSpec || `${gh.owner}/${gh.repo}`,
        ref: gh.commit || gh.ref || '',
        dir: gh.subdir || '',
        elaborate: false,
      });
    } catch {
      await this._hydrateLocalDraftAsScratch(draft);
      this.cb.onDraftRestored?.({ baseWorkspaceId: '', githubSpec: gh.canonicalSpec, canPersist: this.session.canPersist });
      return baseSnap;
    }

    const prevCtx = this._captureEnvironmentSwitchContext();
    this.current.files.clear();
    this._hydrateSnapshot(baseSnap);
    if (draft.environmentId) {
      this.current.environmentId = draft.environmentId;
    }
    const autoReason =
      (!draft.environmentId || draft.environmentId === baseSnap.environmentId) &&
      typeof baseSnap.autoEnvironmentReason === 'string'
        ? baseSnap.autoEnvironmentReason.trim()
        : '';
    this.current.autoEnvironmentReason = autoReason;
    this._maybeNotifyEnvironmentSwitch(prevCtx, autoReason);
    for (const df of draft.files) {
      const existing = this.current.files.get(df.path);
      const dfLayout = normalizeLayout(df.layout);
      if (existing) {
        existing.source = df.source;
        existing.layout = dfLayout;
        existing.forest = null;
        existing.elaboratedSource = null;
        existing.elaboratedAtRev = 0;
        this._recomputeDirty(existing);
      } else {
        this.current.files.set(df.path, this._createUnsavedDraftRecord(df.path, df.source, dfLayout));
      }
    }
    this.current.sourceRev++;
    const cleanPref = String(preferredFile || '').trim();
    if (cleanPref && this.current.files.has(cleanPref)) {
      this.current.activePath = cleanPref;
    } else if (draft.activePath && this.current.files.has(draft.activePath)) {
      this.current.activePath = draft.activePath;
    }
    await this._activateHydratedDraft({
      baseWorkspaceId: '',
      githubSpec: this.current.github?.canonicalSpec || gh.canonicalSpec,
      canPersist: this.session.canPersist,
    });
    return baseSnap;
  }

  _notifyIfWorkspaceMissing(wsId, err) {
    if (err?.status === 404 && wsId && this.current.id === wsId) {
      this.flushBrowserDraftSync({ captureLive: true, forceEmergency: true });
      this.cb.onWorkspaceMissing?.(wsId, err);
    }
  }

  get isSharedAuthMode() {
    return this.session.authMode !== 'none';
  }

  get canWriteCurrent() {
    return Boolean(this.session.canPersist && this.current.id && this.current.canWrite);
  }

  get canOpenGitHub() {
    return Boolean(this.session.canExecute && this.session.policy?.allowGitHubSnapshot !== false);
  }

  /**
   * Returns in-memory sibling sources modified during a read-only playground session (or imported
   * locally without a server workspace ID) so cross-module `import` elaborations resolve cleanly.
   */
  getPlaygroundOverlayFiles(excludePath = '') {
    if (this.canWriteCurrent) return undefined;
    let overlay = null;
    for (const [p, rec] of this.current.files.entries()) {
      if (p === excludePath) continue;
      if (!this.current.id || rec.source !== rec.savedSource) {
        if (!overlay) overlay = {};
        overlay[p] = rec.source;
      }
    }
    return overlay || undefined;
  }

  get activeFile() {
    return this.current.files.get(this.current.activePath) || null;
  }

  get fileList() {
    return [...this.current.files.values()].toSorted((a, b) => a.path.localeCompare(b.path));
  }

  hasAnyUnsaved() {
    if (this._inFlightSaves > 0 || this._saveTimer !== null) return true;
    for (const f of this.current.files.values()) {
      if (f.dirty) return true;
    }
    return false;
  }

  async bootstrap(preferredWsId = '', { urlWsId = '', urlGithub = null } = {}) {
    const trimmedUrlWs = String(urlWsId || '').trim();
    const hasUrlGh = Boolean(urlGithub && String(urlGithub.repo || '').trim());
    if (!this.session.canExecute) {
      this._applyListPayload({});
      if (hasUrlGh) {
        this.cb.onUrlGitHubRejected?.(
          urlGithub,
          new ApiError(
            'Sign in is required to open external GitHub repositories on this server.',
            401,
            {
              code: 'github_auth_required',
              actionLabel: this.session.authLoginUrl ? 'Sign in' : '',
              actionUrl: this.session.authLoginUrl || '',
            },
          ),
        );
      } else if (trimmedUrlWs) {
        try {
          await this.openWorkspace(trimmedUrlWs, '', { clearDraft: false, refreshList: false });
          return;
        } catch (err) {
          this.cb.onUrlWorkspaceRejected?.(trimmedUrlWs, err);
        }
      }
      this._bootstrapped = true;
      this.cb.onWorkspaceListChanged?.();
      this.cb.onWorkspaceGitChanged?.('');
      return;
    }

    const listData = await api.listWorkspaces({ scope: 'quick' });
    this._applyListPayload(listData);

    let draft = this._readSavedBrowserDraft();
    let preserveDormantAuthDraft = false;
    if (draft?.draftKind === 'owned-dirty' && draft.authMode && draft.authMode !== this.session.authMode) {
      this.clearBrowserDraft();
      draft = null;
    }
    if (draft?.actorUserId) {
      if (!this.session.authenticated) {
        // Keep the signed-in user's draft sealed in storage without hydrating it into an unauthenticated
        // session (protecting shared terminals while allowing seamless recovery once SSO re-authenticates).
        draft = null;
        preserveDormantAuthDraft = true;
      } else if (this.session.userId && draft.actorUserId !== this.session.userId) {
        this.clearBrowserDraft();
        draft = null;
      }
    } else if (draft?.draftKind === 'owned-dirty' && !this.session.authenticated) {
      draft = null;
    }

    let deferredUrlRejection = null;
    if (hasUrlGh) {
      if (draft && !draft.baseWorkspaceId && githubDraftMatchesUrl(draft.github, urlGithub)) {
        await this._hydrateGitHubDraft(draft, urlGithub.file);
        return;
      }
      try {
        await this.openGitHubRepository(urlGithub, { clearDraft: false });
        return;
      } catch (err) {
        deferredUrlRejection = () => this.cb.onUrlGitHubRejected?.(urlGithub, err);
      }
    }

    if (!deferredUrlRejection && trimmedUrlWs && (!draft || draft.baseWorkspaceId !== trimmedUrlWs)) {
      try {
        await this.openWorkspace(trimmedUrlWs, '', { clearDraft: false, refreshList: true });
        return;
      } catch (err) {
        deferredUrlRejection = () => this.cb.onUrlWorkspaceRejected?.(trimmedUrlWs, err);
      }
    }

    try {

    let prefetchedBaseSnap = null;
    if (draft) {
      const shouldRestore =
        draft.draftKind === 'owned-dirty' ||
        !draft.baseWorkspaceId ||
        !this.session.canPersist ||
        !preferredWsId ||
        preferredWsId === draft.baseWorkspaceId ||
        trimmedUrlWs === draft.baseWorkspaceId;

      if (shouldRestore) {
        if (!draft.baseWorkspaceId) {
          if (draft.github) {
            await this._hydrateGitHubDraft(draft);
            return;
          }
          await this._hydrateLocalDraftAsScratch(draft);
          this.cb.onDraftRestored?.({ baseWorkspaceId: '', canPersist: this.session.canPersist });
          return;
        }
        let baseSnap = null;
        try {
          baseSnap = await api.openWorkspace(draft.baseWorkspaceId, '', { elaborate: false });
        } catch {
          await this._hydrateLocalDraftAsScratch(draft);
          this.cb.onDraftRestored?.({ baseWorkspaceId: '', canPersist: this.session.canPersist });
          return;
        }

        if (!baseSnap.canWrite) {
          this.current.files.clear();
          this._hydrateSnapshot(baseSnap);
          for (const df of draft.files) {
            const existing = this.current.files.get(df.path);
            const dfLayout = normalizeLayout(df.layout);
            if (existing) {
              existing.source = df.source;
              existing.layout = dfLayout;
              existing.forest = null;
              existing.elaboratedSource = null;
              existing.elaboratedAtRev = 0;
              this._recomputeDirty(existing);
            } else {
              this.current.files.set(df.path, this._createUnsavedDraftRecord(df.path, df.source, dfLayout));
            }
          }
          this.current.sourceRev++;
          if (draft.activePath && this.current.files.has(draft.activePath)) {
            this.current.activePath = draft.activePath;
          }
          await this._activateHydratedDraft({
            baseWorkspaceId: draft.baseWorkspaceId,
            canPersist: this.session.canPersist,
          });
          return;
        }

        if (draft.draftKind === 'owned-dirty') {
          this.current.files.clear();
          this._hydrateSnapshot(baseSnap);
          const applicable = [];
          const conflictedPaths = [];
          for (const df of draft.files) {
            const existing = this.current.files.get(df.path);
            const dfLayout = normalizeLayout(df.layout);
            const dfLayoutSig = canonicalLayoutSig(dfLayout);
            if (existing) {
              if (existing.savedSource === df.source && existing.savedLayoutSig === dfLayoutSig) {
                continue;
              }
              if (df.baseSavedSource !== undefined && existing.savedSource !== df.baseSavedSource) {
                conflictedPaths.push(df.path);
              }
              applicable.push({ df, existing, dfLayout });
            } else {
              conflictedPaths.push(df.path);
              applicable.push({ df, existing: null, dfLayout });
            }
          }

          let applyDirty = applicable.length > 0;
          if (applyDirty && conflictedPaths.length > 0 && typeof this.cb.onConfirmDirtyDraftConflict === 'function') {
            applyDirty = Boolean(
              await this.cb.onConfirmDirtyDraftConflict({
                title: baseSnap.title || draft.baseWorkspaceId,
                paths: conflictedPaths,
              }),
            );
          }

          if (applyDirty) {
            for (const { df, existing, dfLayout } of applicable) {
              if (existing) {
                existing.source = df.source;
                existing.layout = dfLayout;
                existing.forest = null;
                existing.elaboratedSource = null;
                existing.elaboratedAtRev = 0;
                this._recomputeDirty(existing);
              } else {
                this.current.files.set(df.path, this._createUnsavedDraftRecord(df.path, df.source, dfLayout));
              }
            }
            this.current.sourceRev++;
            if (draft.activePath && this.current.files.has(draft.activePath)) {
              this.current.activePath = draft.activePath;
            }
          } else {
            this.clearBrowserDraft();
          }

          await this._activateHydratedDraft(
            applyDirty
              ? {
                  baseWorkspaceId: draft.baseWorkspaceId,
                  canPersist: this.session.canPersist,
                  ownedDirty: true,
                }
              : null,
          );
          return;
        }

        // Base workspace is already writable by the signed-in user; discard obsolete playground draft.
        this.clearBrowserDraft();
        prefetchedBaseSnap = baseSnap;
      }
    }

    let targetId = preferredWsId;
    if (!targetId || !this.workspaces.some((w) => w.id === targetId)) {
      const logicWs = this.workspaces.find((w) => w.id === '01-logic');
      targetId = logicWs ? logicWs.id : (this.workspaces[0]?.id || '');
    }
    if (targetId) {
      if (prefetchedBaseSnap && prefetchedBaseSnap.id === targetId) {
        if (!preserveDormantAuthDraft) {
          this.clearBrowserDraft();
        }
        await this._applySnapshot(prefetchedBaseSnap, { fitAfter: true, clearFiles: true, refreshList: false });
      } else {
        await this.openWorkspace(targetId, '', { clearDraft: !preserveDormantAuthDraft, refreshList: false });
      }
    } else {
      this._bootstrapped = true;
      this.cb.onWorkspaceCleared?.();
      this.cb.onWorkspaceListChanged?.();
    }
    } finally {
      deferredUrlRejection?.();
    }
  }

  _applyListPayload(listData = {}) {
    this.workspaces = Array.isArray(listData.workspaces) ? listData.workspaces : [];
    this.pinnedWorkspaces = Array.isArray(listData.pinned) ? listData.pinned : [];
    this.recentWorkspaces = Array.isArray(listData.recent) ? listData.recent : [];
    this.sampleWorkspaces = Array.isArray(listData.samples)
      ? listData.samples
      : this.workspaces.filter((w) => w.ownerId === 'system');
    this.pinnedIds = new Set(Array.isArray(listData.pinnedIds) ? listData.pinnedIds : []);
    this.ownedTotal = Number(listData.ownedTotal || 0);
    this.portalTotal = Number(listData.portalTotal || 0);
    this.samplesTotal = Number(listData.samplesTotal ?? this.sampleWorkspaces.length);
  }

  async refreshWorkspaceList() {
    if (!this.session.canExecute) {
      this._applyListPayload({});
      this.cb.onWorkspaceListChanged?.();
      return;
    }
    const listData = await api.listWorkspaces({ scope: 'quick' });
    this._applyListPayload(listData);
    this.cb.onWorkspaceListChanged?.();
  }

  isPinned(wsId = this.current.id) {
    return Boolean(wsId && this.pinnedIds.has(wsId));
  }

  async togglePin(wsId = this.current.id) {
    const cleanId = String(wsId || '').trim();
    if (!cleanId || !this.session.canPersist) return false;
    const wasPinned = this.isPinned(cleanId);
    const res = await api.updateUserWorkspacePrefs(wasPinned ? { unpinId: cleanId } : { pinId: cleanId });
    if (res?.quick) {
      this._applyListPayload(res.quick);
      this.cb.onWorkspaceListChanged?.();
    } else {
      await this.refreshWorkspaceList();
    }
    return !wasPinned;
  }

  async movePin(wsId, delta) {
    const cleanId = String(wsId || '').trim();
    if (!cleanId || !this.session.canPersist || !delta) return;
    const order = [...this.pinnedIds];
    const idx = order.indexOf(cleanId);
    const nextIdx = idx + delta;
    if (idx < 0 || nextIdx < 0 || nextIdx >= order.length) return;
    [order[idx], order[nextIdx]] = [order[nextIdx], order[idx]];
    const res = await api.updateUserWorkspacePrefs({ pinnedIds: order });
    if (res?.quick) {
      this._applyListPayload(res.quick);
      this.cb.onWorkspaceListChanged?.();
    } else {
      await this.refreshWorkspaceList();
    }
  }

  _hydrateSnapshot(snap) {
    const isUnsavedLocal = Boolean(snap.unsavedLocalBuffer);
    const nextFiles = new Map();
    for (const entry of snap.files || []) {
      const prev = this.current.id === snap.id ? this.current.files.get(entry.path) : null;
      const layout = normalizeLayout(entry.layout);
      const layoutSig = canonicalLayoutSig(layout);
      nextFiles.set(entry.path, {
        path: entry.path,
        source: entry.source || '',
        savedSource: isUnsavedLocal ? '' : (entry.source || ''),
        layout,
        savedLayoutSig: isUnsavedLocal ? '' : layoutSig,
        dirty: isUnsavedLocal,
        saving: false,
        forest: prev?.elaboratedSource === entry.source ? prev.forest : null,
        elaboratedSource: prev?.elaboratedSource === entry.source ? prev.elaboratedSource : null,
        elaboratedAtRev: prev?.elaboratedAtRev || 0,
        camera: prev?.camera || null,
        selectedNodeId: prev?.selectedNodeId || null,
        undoStack: prev?.undoStack || [],
        redoStack: prev?.redoStack || [],
        pendingLayoutMigrations: prev?.pendingLayoutMigrations || [],
      });
    }

    this.current = {
      id: snap.id || '',
      title: snap.title || snap.id || 'Scratch Playground',
      description: snap.description || '',
      templateId: snap.templateId || '',
      environmentId: snap.environmentId || '',
      autoEnvironmentReason: typeof snap.autoEnvironmentReason === 'string' ? snap.autoEnvironmentReason.trim() : '',
      ownerId: snap.ownerId || '',
      ownerLabel: snap.ownerLabel || '',
      visibility: snap.visibility || 'private',
      canWrite: snap.canWrite !== undefined ? Boolean(snap.canWrite && this.session.canPersist) : Boolean(this.session.canPersist && snap.id),
      unsavedLocalBuffer: isUnsavedLocal,
      activePath: snap.activeFile || snap.files?.[0]?.path || '',
      vcsMode: snap.vcsMode || '',
      gitBranch: snap.gitBranch || '',
      gitRemoteUrl: snap.gitRemoteUrl || '',
      sidecarTracked: snap.sidecarTracked !== undefined ? Boolean(snap.sidecarTracked) : true,
      github: !snap.id ? normalizeGitHubSnapshotMeta(snap.github) : null,
      verification:
        !snap.id && snap.verification && typeof snap.verification === 'object'
          ? { ...snap.verification }
          : null,
      sourceRev: (this.current.sourceRev || 0) + 1,
      files: nextFiles,
    };

    if (snap.forest && this.current.activePath) {
      const active = this.current.files.get(this.current.activePath);
      if (active) {
        active.forest = snap.forest;
        active.elaboratedSource = active.source;
        active.elaboratedAtRev = this.current.sourceRev;
      }
    }
  }

  hasPreverifiedSnapshotRecord() {
    return Boolean(!this.current.id && this.current.github && this.current.verification?.filesDigest);
  }

  _workspaceIdentityKey() {
    return `${this.current.id || ''}::${this.current.github?.canonicalSpec || ''}::${this.current.github?.subdir || ''}`;
  }

  _captureEnvironmentSwitchContext() {
    const wasBootstrapped = this._bootstrapped;
    const prevWsKey = wasBootstrapped ? this._workspaceIdentityKey() : '';
    const prevEnv = wasBootstrapped
      ? this.resolveEffectiveEnvironment()
      : (this.session.defaultEnvironmentId ? this.getEnvironmentById(this.session.defaultEnvironmentId) : null);
    const prevEnvId = prevEnv?.id || this.session.defaultEnvironmentId || '';
    return { wasBootstrapped, prevWsKey, prevEnv, prevEnvId };
  }

  _maybeNotifyEnvironmentSwitch({ wasBootstrapped, prevWsKey, prevEnv, prevEnvId }, autoReason = '') {
    const nextEnv = this.resolveEffectiveEnvironment();
    const nextEnvId = nextEnv?.id || '';
    const nextWsKey = this._workspaceIdentityKey();
    const cleanReason = String(autoReason || '').trim();
    const switchedFromPrev = Boolean(prevEnvId && nextEnvId && nextEnvId !== prevEnvId);
    const isDifferentWs = !wasBootstrapped || nextWsKey !== prevWsKey;
    if (
      nextEnv &&
      ((cleanReason && (switchedFromPrev || isDifferentWs)) ||
        (!cleanReason && wasBootstrapped && switchedFromPrev && nextWsKey !== prevWsKey))
    ) {
      this.cb.onEnvironmentAutoSwitched?.({
        env: nextEnv,
        prevEnv,
        reason: cleanReason,
        isAutoSelected: Boolean(cleanReason),
      });
    } else if (wasBootstrapped && nextWsKey !== prevWsKey) {
      this.cb.onEnvironmentNoticeCleared?.();
    }
  }

  async _applySnapshot(snap, { fitAfter = true, clearFiles = false, refreshList = true, skipGitRefresh = false } = {}) {
    this._abortPendingElaboration();
    const prevCtx = this._captureEnvironmentSwitchContext();

    if (clearFiles) {
      this.current.files.clear();
    }
    this._hydrateSnapshot(snap);
    this._bootstrapped = true;

    this._maybeNotifyEnvironmentSwitch(prevCtx, snap?.autoEnvironmentReason);

    this.cb.onWorkspaceListChanged?.();
    this.cb.onTreeChanged?.();
    if (!skipGitRefresh) {
      this.cb.onWorkspaceGitChanged?.(this.current.id);
    }
    const listRefreshPromise = refreshList
      ? this.refreshWorkspaceList().catch(() => {})
      : null;

    const active = this.activeFile;
    const shouldFit = typeof fitAfter === 'function' ? fitAfter(active) : fitAfter;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: shouldFit });
    } else if (active && snap.elaborationSkipped) {
      this.cb.onActivateFile(active, { fitAfter: false, elaborationSkipped: snap.elaborationSkipped });
    } else if (active) {
      const canUsePreverified = this.hasPreverifiedSnapshotRecord() && !this.hasAnyUnsaved();
      const passiveSkip = !active.dirty && !canUsePreverified
        ? this.resolveUneditedElaborationSkipReason(active)
        : '';
      if (passiveSkip) {
        this.cb.onActivateFile(active, { fitAfter: false, elaborationSkipped: passiveSkip });
      } else {
        this.cb.onActivateFile(active, { fitAfter: false, verifying: true });
        await this._elaborateAndActivate(active, { fitAfter: shouldFit, stage2: true });
      }
    }

    if (listRefreshPromise) {
      await listRefreshPromise;
    }
    return snap;
  }

  async applyGitSnapshot(snap, { fitAfter = false, clearFiles = false, refreshList = true } = {}) {
    if (!snap) return null;
    this.clearBrowserDraft();
    return this._applySnapshot(snap, { fitAfter, clearFiles, refreshList, skipGitRefresh: true });
  }

  async openLocalScratchWorkspace({ title = 'Scratch Playground', environmentId = undefined } = {}) {
    this._abortPendingElaboration();
    if (!this._hasDormantAuthenticatedDraftInStorage()) {
      this.clearBrowserDraft();
    }
    const cleanTitle = String(title || '').trim() || 'Scratch Playground';
    const chosenEnvId = environmentId !== undefined
      ? String(environmentId || '').trim()
      : this.resolvePreferredNewWorkspaceEnvironment();
    const chosenEnv = chosenEnvId ? this.getEnvironmentById(chosenEnvId) : null;
    const starterExt = chosenEnv?.extensions?.[0] || '.lean';
    const starterPath = `Main${starterExt}`;
    const starterProfile = resolveLanguageProfile({ filename: starterPath });
    const starterSrc = starterExt === '.lean'
      ? DEFAULT_STARTER_LEAN_SOURCE
      : (typeof starterProfile?.starterTemplate === 'function'
          ? starterProfile.starterTemplate('main')
          : DEFAULT_STARTER_LEAN_SOURCE);
    return this._applySnapshot(
      {
        id: '',
        title: cleanTitle,
        environmentId: chosenEnvId,
        fileCount: 1,
        canWrite: false,
        unsavedLocalBuffer: false,
        visibility: 'private',
        activeFile: starterPath,
        files: [{ path: starterPath, source: starterSrc }],
      },
      { fitAfter: true, clearFiles: true, refreshList: false },
    );
  }

  async openGitHubRepository({ repo, ref = '', dir = '', file = '' } = {}, { clearDraft = true } = {}) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const snap = await api.openGitHubSnapshot({
      repo,
      ref,
      dir,
      file,
      elaborate: true,
    });
    if (clearDraft && !this._hasDormantAuthenticatedDraftInStorage()) {
      this.clearBrowserDraft();
    }
    await this._applySnapshot(snap, {
      fitAfter: true,
      clearFiles: true,
      refreshList: false,
      skipGitRefresh: false,
    });
    return snap;
  }

  async cloneGitRepository({ remoteUrl, branch = '', title = '', sidecarTracked = true }) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const res = await api.cloneGitWorkspace({
      remoteUrl,
      branch: branch || undefined,
      title: title || undefined,
      sidecarTracked,
    });
    this.clearBrowserDraft();
    await this._applySnapshot(res.workspace, { fitAfter: true, clearFiles: true, refreshList: true, skipGitRefresh: true });
    return res;
  }

  async openWorkspace(wsId, preferredFile = '', { clearDraft = true, refreshList = true } = {}) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const isStaticViewer = !this.session.canExecute;
    const snap = await api.openWorkspace(wsId, preferredFile, {
      elaborate: isStaticViewer,
      touchRecent: !isStaticViewer,
    });
    if (clearDraft) {
      this.clearBrowserDraft();
    }
    await this._applySnapshot(snap, {
      fitAfter: true,
      clearFiles: true,
      refreshList: refreshList && !isStaticViewer,
      skipGitRefresh: isStaticViewer,
    });
  }

  async createWorkspace({ title = '', environmentId = undefined } = {}) {
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const chosenEnvId = environmentId !== undefined
      ? String(environmentId || '').trim()
      : this.resolvePreferredNewWorkspaceEnvironment();
    const snap = await api.createWorkspace({ title, environmentId: chosenEnvId });
    this.clearBrowserDraft();
    return this._applySnapshot(snap, { fitAfter: true, clearFiles: true, refreshList: true });
  }

  async forkWorkspaceById(wsId, { title = '' } = {}) {
    const targetId = String(wsId || '').trim();
    if (!targetId || targetId === this.current.id) {
      return this.forkCurrentWorkspace({ title });
    }
    this._abortPendingElaboration();
    await this.flushPendingSave();
    const snap = await api.forkWorkspace(targetId, {
      title: String(title || '').trim() || undefined,
    });
    this.clearBrowserDraft();
    return this._applySnapshot(snap, { fitAfter: true, clearFiles: true, refreshList: true });
  }

  async forkCurrentWorkspace({ title = '' } = {}) {
    if (!this.current.id) {
      return this.saveCurrentBufferAsNewWorkspace({ title });
    }
    this._abortPendingElaboration();
    this.captureOutgoingState();

    const files = [];
    for (const rec of this.current.files.values()) {
      files.push({
        path: rec.path,
        source: rec.source,
        layout: normalizeLayout(rec.layout),
        updateLayout: true,
      });
    }
    const snap = await api.forkWorkspace(this.current.id, {
      title: String(title || '').trim() || undefined,
      activeFile: this.current.activePath || undefined,
      environmentId: this.current.environmentId || undefined,
      files,
    });
    this.clearBrowserDraft();
    return this._applySnapshot(snap, { fitAfter: false, clearFiles: true, refreshList: true });
  }

  async saveCurrentBufferAsNewWorkspace({ title = '' } = {}) {
    if (!this.session.canPersist) {
      throw new Error('Sign in to save workspaces onto the server.');
    }
    if (this.current.files.size === 0) {
      throw new Error('Current workspace buffer has no files to save.');
    }
    this._abortPendingElaboration();
    this.captureOutgoingState();

    const rawUploads = [];
    for (const rec of this.current.files.values()) {
      rawUploads.push({ path: rec.path, content: rec.source });
      const normLayout = normalizeLayout(rec.layout);
      if (hasNonDefaultLayout(normLayout)) {
        rawUploads.push({
          path: `${rec.path}${SIDECAR_EXT}`,
          content: JSON.stringify(normLayout),
        });
      }
    }
    let desiredTitle = String(title || '').trim();
    if (!desiredTitle) {
      const baseTitle = String(this.current.title || '').trim() || 'Recovered Workspace';
      if (this.current.github && !baseTitle.endsWith(' (Fork)')) {
        desiredTitle = `${baseTitle} (Fork)`;
      } else {
        desiredTitle = baseTitle;
      }
    }
    const snap = await api.importWorkspaceJson({
      title: desiredTitle,
      activeFile: this.current.activePath || undefined,
      environmentId: this.current.environmentId || undefined,
      preservePaths: true,
      files: rawUploads,
    });
    this.clearBrowserDraft();
    return this._applySnapshot(snap, { fitAfter: false, clearFiles: true, refreshList: true });
  }

  async detachMissingServerWorkspace() {
    this._clearAutoSaveTimer({ resetWindow: true });
    this.captureOutgoingState();
    this.current.id = '';
    this.current.canWrite = false;
    this.current.unsavedLocalBuffer = true;
    this.current.ownerId = '';
    this.current.ownerLabel = '';
    this.current.visibility = 'private';
    this.current.vcsMode = '';
    this.current.gitBranch = '';
    this.current.gitRemoteUrl = '';
    this.current.github = null;
    this.current.verification = null;
    for (const rec of this.current.files.values()) {
      rec.savedSource = '';
      rec.saving = false;
      this._recomputeDirty(rec);
    }
    this.flushBrowserDraftSync({ captureLive: false, forceEmergency: true });
    await this.refreshWorkspaceList().catch(() => {});
    this.cb.onTreeChanged?.();
  }

  async setEnvironment(nextEnvironmentId) {
    const cleanEnvId = String(nextEnvironmentId || '').trim();
    if (cleanEnvId) {
      const targetEnv = this.getEnvironmentById(cleanEnvId);
      if (targetEnv?.restricted) {
        throw new Error(targetEnv.restrictionMessage || 'Selected prover environment is restricted.');
      }
    }
    const curEffectiveId = this.resolveEffectiveEnvironment()?.id || this.current.environmentId || '';
    if (cleanEnvId === curEffectiveId) {
      if (cleanEnvId) this.rememberPreferredEnvironment(cleanEnvId);
      return null;
    }
    if (cleanEnvId) {
      this.rememberPreferredEnvironment(cleanEnvId);
    }
    this._abortPendingElaboration();
    if (this.canWriteCurrent && this.current.id) {
      await this.flushPendingSave();
      const targetId = this.current.id;
      try {
        const snap = await api.updateWorkspace(targetId, {
          environmentId: cleanEnvId,
          elaborate: false,
        });
        if (targetId === this.current.id) {
          this.current.environmentId = snap.environmentId || '';
        }
        await this.refreshWorkspaceList().catch(() => {});
      } catch (err) {
        this._notifyIfWorkspaceMissing(targetId, err);
        throw err;
      }
    } else {
      this.current.environmentId = cleanEnvId;
    }
    this.current.autoEnvironmentReason = '';
    this.cb.onEnvironmentNoticeCleared?.();

    this.current.sourceRev++;
    for (const rec of this.current.files.values()) {
      rec.forest = null;
      rec.elaboratedSource = null;
      rec.elaboratedAtRev = 0;
    }
    this.cb.onTreeChanged?.();
    const active = this.activeFile;
    if (active) {
      this.cb.onActivateFile(active, { fitAfter: false, verifying: true });
      await this._elaborateAndActivate(active, { fitAfter: false, stage2: true });
    }
    return this.current.environmentId;
  }

  async setVisibility(nextVisibility) {
    if (!this.canWriteCurrent || !this.current.id) return null;
    const targetId = this.current.id;
    try {
      const snap = await api.updateWorkspace(targetId, { visibility: nextVisibility });
      this.current.visibility = snap.visibility || nextVisibility;
      await this.refreshWorkspaceList();
      this.cb.onTreeChanged?.();
      return snap;
    } catch (err) {
      this._notifyIfWorkspaceMissing(targetId, err);
      throw err;
    }
  }

  async renameWorkspace(newTitle, targetWsId = this.current.id) {
    const trimmed = String(newTitle || '').trim();
    const id = targetWsId || this.current.id;
    if (!trimmed || !id) return;
    try {
      const snap = await api.updateWorkspace(id, { title: trimmed });
      if (id === this.current.id) {
        this.current.title = snap.title || trimmed;
      }
      await this.refreshWorkspaceList();
      this.cb.onTreeChanged?.();
    } catch (err) {
      this._notifyIfWorkspaceMissing(id, err);
      throw err;
    }
  }

  async deleteWorkspace(wsId) {
    this._abortPendingElaboration();
    this._clearAutoSaveTimer({ resetWindow: true });
    const deletingCurrent = this.current.id === wsId;
    if (this.current.id && !deletingCurrent) {
      await this.flushPendingSave();
    }
    const data = await api.deleteWorkspace(wsId);
    if (Array.isArray(data?.workspaces) && data?.ownedTotal !== undefined) {
      this._applyListPayload(data);
    } else {
      await this.refreshWorkspaceList().catch(() => {});
    }
    if (deletingCurrent) {
      this.clearBrowserDraft();
      this.current.id = '';
      this.current.activePath = '';
      this.current.files.clear();
      const nextWs =
        this.workspaces.find((w) => w.canWrite) ||
        this.workspaces.find((w) => w.id === '01-logic') ||
        this.workspaces[0];
      if (nextWs) {
        await this.openWorkspace(nextWs.id);
      } else {
        this.current.title = 'Proof Forest';
        this.current.description = '';
        this.current.templateId = '';
        this.current.ownerId = '';
        this.current.ownerLabel = '';
        this.current.visibility = 'private';
        this.current.canWrite = false;
        this.current.vcsMode = '';
        this.current.gitBranch = '';
        this.current.gitRemoteUrl = '';
        this.current.sidecarTracked = true;
        this.current.github = null;
        this.current.verification = null;
        this.cb.onWorkspaceCleared?.();
        this.cb.onWorkspaceListChanged?.();
        this.cb.onTreeChanged?.();
      }
    } else {
      this.cb.onWorkspaceListChanged?.();
    }
  }

  captureOutgoingState() {
    const cur = this.activeFile;
    if (!cur) return;
    const live = this.cb.readLiveEditorAndBoardState?.();
    if (!live) return;

    if (live.source !== cur.source) {
      cur.source = live.source;
      this.current.sourceRev++;
    }
    cur.layout = normalizeLayout(live.layout);
    cur.camera = live.camera;
    cur.selectedNodeId = live.selectedNodeId;
    cur.undoStack = live.undoStack;
    cur.redoStack = live.redoStack;
    this._recomputeDirty(cur);
  }

  _recomputeDirty(rec) {
    if (!this.session.canExecute) {
      rec.dirty = false;
      return;
    }
    const srcDiff = rec.source !== rec.savedSource;
    const layoutDiff = canonicalLayoutSig(rec.layout) !== rec.savedLayoutSig;
    rec.dirty = srcDiff || layoutDiff;
  }

  markEditorEdited(nextSource, currentLayout) {
    if (!this.session.canExecute) return;
    const cur = this.activeFile;
    if (!cur) return;
    cur.source = nextSource;
    if (currentLayout) cur.layout = normalizeLayout(currentLayout);
    const wasDirty = cur.dirty;
    this._recomputeDirty(cur);
    this.scheduleBrowserDraftSave();
    if (this.canWriteCurrent) {
      if (cur.dirty) {
        this.scheduleSourceAutoSave();
      } else if (!this.hasUnsavedOwnedEdits()) {
        this._clearAutoSaveTimer({ resetWindow: true });
      }
    }
    if (cur.dirty !== wasDirty) {
      this.cb.onTreeChanged?.();
    } else {
      this.cb.onSyncStatusChanged?.();
    }
  }

  _collectDirtyBatchFiles({ excludePathPrefix = '' } = {}) {
    const out = [];
    const cleanPrefix = String(excludePathPrefix || '').trim();
    for (const rec of this.current.files.values()) {
      if (!rec.dirty) continue;
      if (cleanPrefix && (rec.path === cleanPrefix || rec.path.startsWith(`${cleanPrefix}/`))) {
        continue;
      }
      out.push({
        path: rec.path,
        source: rec.source,
        layout: rec.layout,
        updateLayout: true,
      });
    }
    return out;
  }

  async waitForInFlightSaves() {
    while (this._inFlightSavePromises.size > 0) {
      await Promise.allSettled([...this._inFlightSavePromises]);
    }
  }

  _armAutoSaveTimer(delayMs) {
    if (this._signingOut || !this.session.canExecute || !this.canWriteCurrent) {
      return;
    }
    const now = Date.now();
    if (!this._firstUnsavedEditAt) {
      this._firstUnsavedEditAt = now;
    }
    const maxDueAt = this._firstUnsavedEditAt + SOURCE_AUTOSAVE_MAX_WAIT_MS;
    const targetDueAt = Math.max(now, Math.min(now + Math.max(0, delayMs), maxDueAt));
    this._clearAutoSaveTimer({ resetWindow: false });
    this._saveTimerDueAt = targetDueAt;
    this._saveTimer = setTimeout(() => {
      this._saveTimer = null;
      this._saveTimerDueAt = 0;
      void this._runBackgroundAutoSave();
    }, Math.max(0, targetDueAt - now));
  }

  scheduleSourceAutoSave(delayMs = SOURCE_AUTOSAVE_DEBOUNCE_MS) {
    if (!this.session.canExecute || !this.canWriteCurrent) {
      return;
    }
    this._armAutoSaveTimer(delayMs);
  }

  scheduleLayoutAutoSave(layout) {
    const cur = this.activeFile;
    if (!cur) return;
    cur.layout = normalizeLayout(layout);
    if (!this.session.canExecute) {
      return;
    }
    this._recomputeDirty(cur);
    this.cb.onSyncStatusChanged?.();

    this.scheduleBrowserDraftSave();
    if (!this.canWriteCurrent) {
      return;
    }
    if (!cur.dirty && !this.hasUnsavedOwnedEdits()) {
      this._clearAutoSaveTimer({ resetWindow: true });
      return;
    }
    this._armAutoSaveTimer(LAYOUT_AUTOSAVE_DEBOUNCE_MS);
  }

  async _runBackgroundAutoSave({ keepalive = false } = {}) {
    if (this._signingOut || !this.session.canExecute || !this.canWriteCurrent) {
      return null;
    }
    if (this._inFlightSaves > 0) {
      this._pendingAutoSaveAfterFlight = true;
      return null;
    }
    const dirtyFiles = this._collectDirtyBatchFiles();
    if (dirtyFiles.length === 0) {
      this._firstUnsavedEditAt = 0;
      return null;
    }
    try {
      return await this.saveBatchFiles({
        files: dirtyFiles,
        activePath: this.current.activePath,
        elaborate: false,
        setActive: false,
        background: true,
        keepalive,
      });
    } catch (err) {
      if (keepalive && (isAbortError(err) || err?.status === 0)) {
        return null;
      }
      this.cb.onSaveError?.(err);
      return null;
    }
  }

  flushAutoSaveOnHide() {
    this.clearIntentionalNavigation();
    this.flushBrowserDraftSync({ captureLive: true });
    if (this._signingOut || !this.session.canExecute || !this.canWriteCurrent) {
      return;
    }
    if (!this.hasUnsavedOwnedEdits()) {
      return;
    }
    this._clearAutoSaveTimer({ resetWindow: false });
    void this._runBackgroundAutoSave({ keepalive: true });
  }

  async flushPendingSave({ excludePathPrefix = '' } = {}) {
    this._clearAutoSaveTimer({ resetWindow: true });
    await this.waitForInFlightSaves();
    this.captureOutgoingState();
    if (!this.canWriteCurrent) {
      return;
    }
    const dirtyFiles = this._collectDirtyBatchFiles({ excludePathPrefix });
    if (dirtyFiles.length > 0) {
      await this.saveBatchFiles({
        files: dirtyFiles,
        activePath: this.current.activePath,
        elaborate: false,
        setActive: false,
      });
    }
  }

  async persistFileRecord(rec, { elaborate = false, setActive = false, background = false, keepalive = false } = {}) {
    if (!rec) return null;
    if (!background && this._inFlightSavePromises.size > 0) {
      const savingWsId = this.current.id;
      const targetPath = rec.path;
      await this.waitForInFlightSaves();
      if (this.current.id !== savingWsId) return null;
      rec = this.current.files.get(targetPath) || rec;
    }
    return this.saveBatchFiles({
      files: [{
        path: rec.path,
        source: rec.source,
        layout: rec.layout,
        updateLayout: true,
      }],
      activePath: rec.path,
      elaborate,
      setActive,
      background,
      keepalive,
    });
  }

  /**
   * Atomically persists one or more workspace files (single save, background source/layout auto-save,
   * symbol rename, or multi-file Undo/Redo) when writable, or updates browser-memory playground state
   * when read-only, and optionally re-elaborates `activePath` on the server.
   */
  async saveBatchFiles({
    files,
    activePath = this.current.activePath,
    elaborate = true,
    setActive = false,
    background = false,
    keepalive = false,
  }) {
    if (!Array.isArray(files) || files.length === 0) return null;
    this._clearAutoSaveTimer({ resetWindow: !background });

    if (!this.canWriteCurrent) {
      let anySourceChanged = false;
      const savedPaths = [];
      for (const f of files) {
        const rec = this.current.files.get(f.path);
        const nextLayout = (f.updateLayout || f.layout) ? normalizeLayout(f.layout) : rec?.layout;
        if (rec) {
          if (rec.source !== f.source) {
            rec.source = f.source;
            anySourceChanged = true;
          }
          if (nextLayout) {
            rec.layout = nextLayout;
          }
          if (f.path !== activePath) {
            rec.forest = null;
            rec.elaboratedSource = null;
            rec.elaboratedAtRev = 0;
          }
          this._recomputeDirty(rec);
        }
        savedPaths.push(f.path);
      }

      if (anySourceChanged) {
        this.current.sourceRev++;
      }
      if (setActive && activePath && this.current.files.has(activePath)) {
        this.current.activePath = activePath;
      }
      let forest = null;
      if (elaborate && activePath) {
        const activeRec = this.current.files.get(activePath);
        if (activeRec) {
          const sendingSource = activeRec.source;
          forest = await api.elaborate({
            workspaceId: this.current.id || undefined,
            environmentId: this.current.environmentId || undefined,
            workspaceFiles: this.getPlaygroundOverlayFiles(activePath),
            filename: activePath,
            source: sendingSource,
          });
          if (activeRec.source === sendingSource) {
            activeRec.forest = forest;
            activeRec.elaboratedSource = forest.source || sendingSource;
            activeRec.elaboratedAtRev = this.current.sourceRev;
          }
        }
      }
      this.scheduleBrowserDraftSave(60);
      this.cb.onTreeChanged?.();
      return { savedPaths, forest, persisted: false };
    }

    const touchedRecs = [];
    for (const f of files) {
      const rec = this.current.files.get(f.path);
      if (rec) {
        rec._savingCount = (rec._savingCount || 0) + 1;
        rec.saving = true;
        touchedRecs.push(rec);
      }
    }
    this._inFlightSaves++;
    this.cb.onSyncStatusChanged?.();

    const flightGate = Promise.withResolvers();
    this._inFlightSavePromises.add(flightGate.promise);
    let saveSucceeded = false;
    try {
      let anySourceChanged = false;
      const sentEntries = files.map((f) => {
        const rec = this.current.files.get(f.path);
        const sendingSource = f.source;
        const updateLayout = Boolean(f.updateLayout || f.layout);
        const sendingLayout = updateLayout ? normalizeLayout(f.layout) : undefined;
        const sendingLayoutSig = sendingLayout ? canonicalLayoutSig(sendingLayout) : '';

        if (!rec || sendingSource !== rec.savedSource) {
          anySourceChanged = true;
        }
        // Apply caller-supplied source/layout synchronously before yielding to `await` so
        // concurrent user edits during network flight are never overwritten on completion.
        if (rec) {
          if (rec.source !== sendingSource) {
            rec.source = sendingSource;
          }
          if (updateLayout && sendingLayout && canonicalLayoutSig(rec.layout) !== sendingLayoutSig) {
            rec.layout = sendingLayout;
          }
        }
        return {
          payload: {
            path: f.path,
            source: sendingSource,
            layout: sendingLayout,
            updateLayout,
          },
          sendingSource,
          sendingLayoutSig,
        };
      });

      const payloadFiles = sentEntries.map((e) => e.payload);
      const savingWsId = this.current.id;
      let data;
      try {
        data = await api.saveWorkspaceFiles(
          savingWsId,
          {
            files: payloadFiles,
            activeFile: activePath || undefined,
            elaborate,
            setActive,
          },
          { keepalive },
        );
      } catch (err) {
        this.flushBrowserDraftSync({ captureLive: false });
        this._notifyIfWorkspaceMissing(savingWsId, err);
        throw err;
      }

      if (this.current.id !== savingWsId) {
        return data;
      }

      if (anySourceChanged) {
        this.current.sourceRev++;
      }
      const serverFilesByPath = new Map();
      if (Array.isArray(data.workspace?.files)) {
        for (const sf of data.workspace.files) {
          if (sf?.path) serverFilesByPath.set(sf.path, sf);
        }
      }
      let activeSendingSource = null;
      for (const entry of sentEntries) {
        const { payload, sendingSource, sendingLayoutSig } = entry;
        const srvFile = serverFilesByPath.get(payload.path);
        const diskSource = typeof srvFile?.source === 'string' ? srvFile.source : sendingSource;
        const extractedEmbeddedLayout = diskSource !== sendingSource && Boolean(srvFile?.layout);
        if (payload.path === activePath) {
          activeSendingSource = diskSource;
        }
        const rec = this.current.files.get(payload.path);
        if (!rec) continue;
        const untouchedDuringFlight = rec.source === sendingSource;
        rec.savedSource = diskSource;
        if (srvFile?.layout) {
          const normDiskLayout = normalizeLayout(srvFile.layout);
          rec.savedLayoutSig = canonicalLayoutSig(normDiskLayout);
          if (extractedEmbeddedLayout && untouchedDuringFlight) {
            rec.source = diskSource;
            rec.layout = normDiskLayout;
            this.cb.onEmbeddedLayoutExtracted?.(rec);
          }
        } else if (payload.updateLayout && payload.layout) {
          rec.savedLayoutSig = sendingLayoutSig;
        }
        if (diskSource !== sendingSource && untouchedDuringFlight && rec.source !== diskSource) {
          rec.source = diskSource;
          this.cb.onEmbeddedLayoutExtracted?.(rec);
        }
        if (payload.path !== activePath) {
          // Sibling source changed on disk; invalidate cached forest so switching to it re-elaborates cleanly
          rec.forest = null;
          rec.elaboratedSource = null;
          rec.elaboratedAtRev = 0;
        }
        this._recomputeDirty(rec);
      }

      if (data.forest && activePath) {
        const activeRec = this.current.files.get(activePath);
        if (activeRec && (activeSendingSource === null || activeRec.source === activeSendingSource)) {
          activeRec.forest = data.forest;
          activeRec.elaboratedSource = data.forest.source || activeRec.source;
          activeRec.elaboratedAtRev = this.current.sourceRev;
        }
      }

      if (!this.hasUnsavedOwnedEdits()) {
        this._firstUnsavedEditAt = 0;
        this._pendingAutoSaveAfterFlight = false;
        this.clearBrowserDraft();
      } else {
        this.scheduleBrowserDraftSave(60);
      }

      saveSucceeded = true;
      return data;
    } finally {
      this._inFlightSavePromises.delete(flightGate.promise);
      flightGate.resolve();
      for (const rec of touchedRecs) {
        rec._savingCount = Math.max(0, (rec._savingCount || 1) - 1);
        rec.saving = rec._savingCount > 0;
      }
      this._inFlightSaves = Math.max(0, this._inFlightSaves - 1);
      const needFollowUpAutoSave =
        saveSucceeded &&
        this._inFlightSaves === 0 &&
        this.canWriteCurrent &&
        !this._signingOut &&
        this.hasUnsavedOwnedEdits() &&
        (this._pendingAutoSaveAfterFlight || (background && this._saveTimer === null));
      if (this._inFlightSaves === 0) {
        this._pendingAutoSaveAfterFlight = false;
      }
      if (background) {
        this.cb.onSyncStatusChanged?.();
      } else {
        this.cb.onTreeChanged?.();
      }
      this.cb.onWorkspaceGitDirtyChanged?.();
      if (needFollowUpAutoSave && this._saveTimer === null) {
        this._firstUnsavedEditAt = Date.now();
        this.scheduleSourceAutoSave();
      }
    }
  }

  recordServerMutatedResult(
    forest,
    layout,
    { persisted = true, targetWsId = this.current.id, targetPath = this.current.activePath } = {},
  ) {
    if (!forest) return false;
    if (targetWsId !== undefined && targetWsId !== this.current.id) {
      return false;
    }
    const rec = targetPath ? this.current.files.get(targetPath) : this.activeFile;
    if (!rec) return false;
    rec.source = forest.source || rec.source;
    if (persisted && this.canWriteCurrent) {
      rec.savedSource = rec.source;
    }
    if (layout) {
      rec.layout = normalizeLayout(layout);
    }
    this.current.sourceRev++;
    rec.forest = forest;
    rec.elaboratedSource = rec.source;
    rec.elaboratedAtRev = this.current.sourceRev;
    this._recomputeDirty(rec);
    if (rec.dirty && this.canWriteCurrent) {
      if (rec === this.activeFile) {
        // If client-side layout also changed (e.g. positioning a newly created/extracted theorem), persist sidecar.
        this.scheduleLayoutAutoSave(rec.layout);
      } else {
        this.persistFileRecord(rec, { elaborate: false }).catch((err) => {
          this.cb.onSaveError?.(err);
        });
      }
    } else if (!this.canWriteCurrent) {
      this.scheduleBrowserDraftSave(60);
    }
    this.cb.onTreeChanged?.();
    if (persisted && this.canWriteCurrent) {
      this.cb.onWorkspaceGitDirtyChanged?.();
    }
    return rec === this.activeFile;
  }

  async switchFile(targetPath) {
    if (!this.current.files.has(targetPath)) return;
    if (targetPath === this.current.activePath && this.activeFile?.forest) return;
    this._abortPendingElaboration();

    // Wait for any dirty outgoing file to persist on disk BEFORE elaborating the next file
    // so server-side import resolution always reads up-to-date sibling files from disk.
    await this.flushPendingSave();

    this.current.activePath = targetPath;
    const next = this.activeFile;
    this.cb.onTreeChanged?.();

    if (this.canWriteCurrent && this.current.id) {
      api.updateWorkspace(this.current.id, { activeFile: targetPath }).catch(() => {});
    }

    const canReuseCached =
      next.forest &&
      next.elaboratedSource === next.source &&
      (!hasModuleImports(next.source, next.path) || next.elaboratedAtRev === this.current.sourceRev);

    if (canReuseCached) {
      this.cb.onActivateFile(next, { fitAfter: !next.camera });
      return;
    }

    if (!this.session.canExecute) {
      if (!this.current.id) {
        this.cb.onActivateFile(next, { fitAfter: false, elaborationSkipped: 'static-readonly' });
        return;
      }
      this.cb.onActivateFile(next, { fitAfter: false, verifying: true });
      const targetWsId = this.current.id;
      try {
        const snap = await api.openWorkspace(targetWsId, targetPath, {
          elaborate: true,
          touchRecent: false,
        });
        if (this.current.id !== targetWsId) return;
        if (snap.forest) {
          next.forest = snap.forest;
          next.elaboratedSource = next.source;
          next.elaboratedAtRev = this.current.sourceRev;
        }
        if (this.current.activePath === targetPath) {
          this.cb.onActivateFile(next, {
            fitAfter: !next.camera && Boolean(next.forest),
            elaborationSkipped: next.forest ? '' : (snap.elaborationSkipped || 'static-readonly'),
          });
        }
      } catch (err) {
        if (this.current.id === targetWsId && this.current.activePath === targetPath) {
          this.cb.onActivateFile(next, {
            fitAfter: false,
            elaborationSkipped: err?.message || 'static-readonly',
          });
        }
      }
      return;
    }

    const canUsePreverified = this.hasPreverifiedSnapshotRecord() && !this.hasAnyUnsaved();
    if (!next.dirty && !canUsePreverified) {
      const skipReason = this.resolveUneditedElaborationSkipReason(next);
      if (skipReason) {
        this.cb.onActivateFile(next, { fitAfter: false, elaborationSkipped: skipReason });
        return;
      }
    }

    this.cb.onActivateFile(next, { fitAfter: false, verifying: true });
    await this._elaborateAndActivate(next, { fitAfter: !next.camera, stage2: true });
  }

  cancelPendingElaboration() {
    this._abortPendingElaboration();
  }

  _abortPendingElaboration() {
    if (this._elabAbort) {
      this._elabAbort.abort();
      this._elabAbort = null;
    }
  }

  async _elaborateAndActivate(rec, { fitAfter = false, stage2 = false } = {}) {
    this._abortPendingElaboration();
    const targetWsId = this.current.id;
    const sendingSource = rec.source;
    const ctl = new AbortController();
    this._elabAbort = ctl;
    const cleanReadOnlyGh =
      !targetWsId && this.current.github && !rec.dirty && !this.hasAnyUnsaved()
        ? {
            owner: this.current.github.owner,
            repo: this.current.github.repo,
            ref: this.current.github.ref || undefined,
            commit: this.current.github.commit || undefined,
            subdir: this.current.github.subdir || undefined,
          }
        : undefined;
    try {
      const forest = await api.elaborate(
        {
          workspaceId: targetWsId,
          environmentId: this.current.environmentId || undefined,
          workspaceFiles: this.getPlaygroundOverlayFiles(rec.path),
          githubOrigin: cleanReadOnlyGh,
          leanOptions: !targetWsId ? this.current.github?.leanOptions : undefined,
          filename: rec.path,
          source: sendingSource,
        },
        { signal: ctl.signal },
      );
      if (this._elabAbort !== ctl || this.current.id !== targetWsId) return;
      const isStillActive = !this.current.activePath || this.current.activePath === rec.path;
      if (rec.source !== sendingSource) {
        if (isStillActive) {
          this.cb.onActivateFile(rec, { fitAfter: false, elaborationSkipped: '', stage2 });
        }
        return;
      }
      rec.forest = forest;
      rec.elaboratedSource = forest.source || sendingSource;
      rec.elaboratedAtRev = this.current.sourceRev;
      if (isStillActive) {
        this.cb.onActivateFile(rec, { fitAfter, stage2 });
      }
    } catch (err) {
      if (isAbortError(err)) return;
      if (this._elabAbort !== ctl || this.current.id !== targetWsId) return;
      this._notifyIfWorkspaceMissing(targetWsId, err);
      this.cb.onElaborateError?.(err);
      if (!this.current.activePath || this.current.activePath === rec.path) {
        this.cb.onActivateFile(rec, {
          fitAfter: false,
          elaborationSkipped: err?.message || 'Verification unavailable',
          stage2,
        });
      }
    } finally {
      if (this._elabAbort === ctl) {
        this._elabAbort = null;
      }
    }
  }

  async createFile(rawRelPath) {
    const normPath = normalizeClientSourcePath(rawRelPath, this.preferredFileExtension);
    if (this.current.files.has(normPath)) {
      throw new Error(`File "${normPath}" already exists in this workspace.`);
    }
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const prof = resolveLanguageProfile({ filename: normPath });
    const baseName = normPath.split('/').pop() || 'Goal.lean';
    const ext = prof.extensions?.[0] || '.lean';
    const stem = baseName.slice(0, Math.max(1, baseName.length - ext.length));
    const safeIdent = stem.replace(/[^A-Za-z0-9_]/g, '_').replace(/^([0-9])/, 'thm_$1').toLowerCase() || 'new_goal';
    const starter = typeof prof.starterTemplate === 'function'
      ? prof.starterTemplate(safeIdent)
      : `-- ${normPath}\n`;

    const targetWsId = this.current.id;
    let data;
    try {
      data = await api.saveWorkspaceFiles(targetWsId, {
        files: [{ path: normPath, source: starter, updateLayout: false }],
        activeFile: normPath,
        elaborate: true,
        setActive: true,
      });
    } catch (err) {
      this._notifyIfWorkspaceMissing(targetWsId, err);
      throw err;
    }

    this.current.sourceRev++;
    const savedPath = data.savedPaths?.[0] || normPath;
    const emptyLayout = normalizeLayout(null);
    const rec = {
      path: savedPath,
      source: data.forest?.source || starter,
      savedSource: data.forest?.source || starter,
      layout: emptyLayout,
      savedLayoutSig: canonicalLayoutSig(emptyLayout),
      dirty: false,
      saving: false,
      forest: data.forest || null,
      elaboratedSource: data.forest ? (data.forest.source || starter) : null,
      elaboratedAtRev: data.forest ? this.current.sourceRev : 0,
      camera: null,
      selectedNodeId: null,
      undoStack: [],
      redoStack: [],
    };
    this.current.files.set(savedPath, rec);
    this.current.activePath = savedPath;
    await this.refreshWorkspaceList();

    if (rec.forest) {
      this.cb.onActivateFile(rec, { fitAfter: true });
    } else if (data.elaborationSkipped) {
      this.cb.onActivateFile(rec, { fitAfter: false, elaborationSkipped: data.elaborationSkipped });
    } else {
      await this._elaborateAndActivate(rec, { fitAfter: true });
    }
    this.cb.onTreeChanged?.();
    this.cb.onWorkspaceGitDirtyChanged?.();
    return savedPath;
  }

  async renameEntry(oldPath, rawNewPath) {
    this.lastRenameImportUpdateCount = 0;
    const oldProf = resolveLanguageProfile({ filename: oldPath });
    const defaultExt = oldProf.extensions?.[0] || '.lean';
    const normNew = normalizeClientSourcePath(rawNewPath, defaultExt);
    if (normNew === oldPath) return oldPath;
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const oldRec = this.current.files.get(oldPath);
    const targetWsId = this.current.id;
    let data;
    try {
      data = await api.renameWorkspaceEntry(targetWsId, { oldPath, newPath: normNew });
    } catch (err) {
      this._notifyIfWorkspaceMissing(targetWsId, err);
      throw err;
    }
    const snap = data.workspace;
    const newPath = data.newPath || normNew;
    this.clearBrowserDraft();
    this._hydrateSnapshot(snap);

    if (oldRec && this.current.files.has(newPath)) {
      const migrated = this.current.files.get(newPath);
      migrated.camera = oldRec.camera;
      migrated.selectedNodeId = oldRec.selectedNodeId;
      migrated.undoStack = (oldRec.undoStack || []).map((s) => ({ ...s, filename: newPath }));
      migrated.redoStack = (oldRec.redoStack || []).map((s) => ({ ...s, filename: newPath }));
      migrated.pendingLayoutMigrations = oldRec.pendingLayoutMigrations || [];
    }

    // Automatically update importing sibling files so intra-workspace `import` lines never break on rename
    const importUpdates = planFileRenameImportUpdates({
      oldPath,
      newPath,
      filesMap: this.current.files,
    });
    if (importUpdates.length > 0 && targetWsId) {
      for (const upd of importUpdates) {
        const sib = this.current.files.get(upd.path);
        if (sib) {
          sib.source = upd.source;
          sib.dirty = sib.source !== sib.savedSource;
          sib.forest = null;
          sib.elaboratedSource = null;
        }
      }
      try {
        await api.saveWorkspaceFiles(
          targetWsId,
          {
            files: importUpdates.map((upd) => ({ path: upd.path, source: upd.source })),
            activeFile: this.current.activePath || undefined,
            elaborate: false,
            setActive: false,
          },
          { silent: true },
        );
        for (const upd of importUpdates) {
          const sib = this.current.files.get(upd.path);
          if (sib && sib.source === upd.source) {
            sib.savedSource = upd.source;
            sib.dirty = false;
          }
        }
        this.lastRenameImportUpdateCount = importUpdates.length;
        // Invalidate pre-rename snapshot forest whenever sibling imports changed (direct or transitive)
        const activeAfter = this.activeFile;
        if (activeAfter) {
          activeAfter.forest = null;
          activeAfter.elaboratedSource = null;
        }
      } catch {
        // Keep renamed entry intact; leave updated sibling buffers marked dirty & backed up locally
        this.scheduleBrowserDraftBackup?.();
      }
    }

    const active = this.activeFile;
    if (active?.forest) {
      this.cb.onActivateFile(active, { fitAfter: false });
    } else if (active && snap.elaborationSkipped) {
      this.cb.onActivateFile(active, { fitAfter: false, elaborationSkipped: snap.elaborationSkipped });
    } else if (active) {
      if (importUpdates.length > 0) {
        this.cb.onActivateFile(active, { fitAfter: false, verifying: true });
      }
      await this._elaborateAndActivate(active, { fitAfter: false });
    }
    this.cb.onTreeChanged?.();
    this.cb.onWorkspaceGitDirtyChanged?.();
    return newPath;
  }

  async deleteEntry(targetPath) {
    this._abortPendingElaboration();
    await this.flushPendingSave({ excludePathPrefix: targetPath });
    const targetWsId = this.current.id;
    let snap;
    try {
      snap = await api.deleteWorkspaceEntry(targetWsId, targetPath);
    } catch (err) {
      this._notifyIfWorkspaceMissing(targetWsId, err);
      throw err;
    }
    this.clearBrowserDraft();
    await this._applySnapshot(snap, {
      fitAfter: (active) => !active.camera,
      clearFiles: false,
      refreshList: true,
    });
  }

  async importBrowserFiles(fileList, { intoCurrent = false, customTitle = '' } = {}) {
    const arr = Array.from(fileList || []);
    if (arr.length === 0) return null;
    this._abortPendingElaboration();
    await this.flushPendingSave();

    const mergeIntoCurrent = Boolean(intoCurrent && this.canWriteCurrent && this.current.id);

    if (arr.length === 1 && arr[0].name.toLowerCase().endsWith('.zip')) {
      if (!this.session.canPersist) {
        throw new Error('Sign in to import .zip archives onto the server, or open .lean files/folders directly in Playground mode.');
      }
      const zipFile = arr[0];
      const qs = new URLSearchParams();
      if (mergeIntoCurrent) qs.set('targetWs', this.current.id);
      if (customTitle) qs.set('title', customTitle);
      else if (!mergeIntoCurrent) qs.set('title', zipFile.name.replace(/\.zip$/i, ''));

      const snap = await api.importWorkspaceZip(qs.toString(), await zipFile.arrayBuffer());
      this.clearBrowserDraft();
      return this._applySnapshot(snap, {
        fitAfter: mergeIntoCurrent ? (active) => !active.camera : true,
        clearFiles: !mergeIntoCurrent,
        refreshList: true,
      });
    }

    const rawUploads = [];
    for (const f of arr) {
      const rel = (f.webkitRelativePath || f._droppedRelativePath || f.name).replace(/\\/g, '/').replace(/^\/+/, '');
      const lower = rel.toLowerCase();
      if (!isSupportedSourcePath(lower) && !lower.endsWith(SIDECAR_EXT)) continue;
      if (isReservedProjectFile(lower)) continue;
      rawUploads.push({ path: rel, content: await f.text() });
    }
    if (rawUploads.length === 0) {
      throw new Error(`No supported proof source (.lean, .v, .thy) or ${SIDECAR_EXT} files found in selection.`);
    }

    if (!this.session.canPersist) {
      const { suggestedTitle, stripped } = stripSharedUploadRootPrefix(rawUploads);
      const sidecarsByExactPath = new Map();
      const sidecarsByStem = new Map();
      const sources = [];
      for (const item of stripped) {
        if (item.path.toLowerCase().endsWith(SIDECAR_EXT)) {
          const prefix = item.path
            .slice(0, item.path.length - SIDECAR_EXT.length)
            .replace(/\\/g, '/')
            .split('/')
            .map((p) => p.trim())
            .filter(Boolean)
            .join('/');
          if (!prefix) continue;
          try {
            const parsed = JSON.parse(item.content);
            if (isSupportedSourcePath(prefix)) {
              sidecarsByExactPath.set(prefix, parsed);
            } else {
              sidecarsByStem.set(prefix, parsed);
            }
          } catch {}
        } else {
          sources.push(item);
        }
      }
      if (sources.length === 0) {
        throw new Error('No valid proof source files found in selection.');
      }
      const normSources = sources.map((s) => {
        const norm = normalizeClientSourcePath(s.path);
        const dot = norm.lastIndexOf('.');
        const stem = dot > 0 ? norm.slice(0, dot) : norm;
        return { norm, stem, content: s.content };
      });
      const stemCounts = new Map();
      for (const s of normSources) {
        stemCounts.set(s.stem, (stemCounts.get(s.stem) || 0) + 1);
      }
      const entries = normSources
        .map((s) => ({
          path: s.norm,
          source: s.content,
          layout:
            sidecarsByExactPath.get(s.norm) ||
            (stemCounts.get(s.stem) === 1 ? sidecarsByStem.get(s.stem) : null) ||
            null,
        }))
        .toSorted((a, b) => a.path.localeCompare(b.path));
      const activeFile = chooseInitialWorkspaceFile(entries) || entries[0].path;
      const inferredEnv = inferWorkspaceAutoEnvironment(
        entries,
        this.session.environments,
        this.session.defaultEnvironmentId,
      );
      const localSnap = {
        id: '',
        title: customTitle || suggestedTitle || activeFile.replace(/\.[^./]+$/, ''),
        environmentId: inferredEnv.environmentId,
        autoEnvironmentReason: inferredEnv.reason || undefined,
        fileCount: entries.length,
        canWrite: false,
        unsavedLocalBuffer: true,
        visibility: 'private',
        activeFile,
        files: entries,
      };
      await this._applySnapshot(localSnap, { fitAfter: true, clearFiles: true, refreshList: false });
      this.flushBrowserDraftSync({ captureLive: false });
      return localSnap;
    }

    const snap = await api.importWorkspaceJson({
      title: customTitle,
      targetWorkspaceId: mergeIntoCurrent ? this.current.id : '',
      files: rawUploads,
    });
    this.clearBrowserDraft();
    return this._applySnapshot(snap, {
      fitAfter: mergeIntoCurrent ? (active) => !active.camera : true,
      clearFiles: !mergeIntoCurrent,
      refreshList: true,
    });
  }

  async importDataTransfer(dataTransfer, { intoCurrent = false } = {}) {
    if (!dataTransfer) return null;

    if (dataTransfer.items && dataTransfer.items.length > 0) {
      const entries = [];
      for (const item of dataTransfer.items) {
        if (item.kind === 'file' && typeof item.webkitGetAsEntry === 'function') {
          const entry = item.webkitGetAsEntry();
          if (entry) entries.push(entry);
        }
      }
      if (entries.some((e) => e.isDirectory)) {
        const collected = [];
        for (const ent of entries) {
          await readEntryRecursive(ent, '', collected);
        }
        return this.importBrowserFiles(collected, { intoCurrent });
      }
    }

    return this.importBrowserFiles(dataTransfer.files, { intoCurrent });
  }
}

function stripSharedUploadRootPrefix(rawUploads) {
  if (!Array.isArray(rawUploads) || rawUploads.length === 0) {
    return { suggestedTitle: '', stripped: rawUploads || [] };
  }
  const splitItems = rawUploads.map((item) => ({
    segs: String(item.path || '').split('/').filter(Boolean),
    content: item.content,
  }));
  if (splitItems[0].segs.length < 2) {
    return { suggestedTitle: '', stripped: rawUploads };
  }
  const candRoot = splitItems[0].segs[0];
  let allShareRoot = true;
  let usesRootAsModulePrefix = false;
  for (const it of splitItems) {
    if (it.segs.length < 2 || it.segs[0] !== candRoot) {
      allShareRoot = false;
      break;
    }
    const base = it.segs[it.segs.length - 1];
    if (isSupportedSourcePath(base)) {
      const prof = resolveLanguageProfile({ filename: base });
      for (const imp of prof.parseImports(it.content, null)) {
        if (imp.moduleName?.startsWith(`${candRoot}.`)) {
          usesRootAsModulePrefix = true;
          break;
        }
      }
    }
  }
  if (!allShareRoot || usesRootAsModulePrefix) {
    return { suggestedTitle: '', stripped: rawUploads };
  }
  return {
    suggestedTitle: candRoot,
    stripped: splitItems.map((it) => ({
      path: it.segs.slice(1).join('/'),
      content: it.content,
    })),
  };
}

async function readEntryRecursive(entry, parentPath, outFiles) {
  const curPath = parentPath ? `${parentPath}/${entry.name}` : entry.name;
  if (entry.name.startsWith('.')) return;
  const lower = entry.name.toLowerCase();
  if (entry.isDirectory) {
    if (lower === 'build' || lower === 'node_modules' || lower === '__macosx') return;
    const reader = entry.createReader();
    const allChildren = [];
    while (true) {
      const batch = await new Promise((resolve, reject) => reader.readEntries(resolve, reject));
      if (!batch || batch.length === 0) break;
      allChildren.push(...batch);
    }
    for (const ch of allChildren) {
      await readEntryRecursive(ch, curPath, outFiles);
    }
  } else if (entry.isFile) {
    if ((!isSupportedSourcePath(lower) && !lower.endsWith(SIDECAR_EXT)) || isReservedProjectFile(lower)) return;
    const file = await new Promise((resolve, reject) => entry.file(resolve, reject));
    Object.defineProperty(file, '_droppedRelativePath', { value: curPath, configurable: true });
    outFiles.push(file);
  }
}
