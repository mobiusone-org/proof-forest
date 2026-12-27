// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Prover-Agnostic LanguageProfile Registry
// Routes `ProofForest.language` or workspace file extensions (`.lean`, `.v`, ...)
// to compact declarative LanguageProfiles without duplicating tokenizer loops.

export {
  defaultIdentStart,
  createIdentMatcher,
  createProverTokenizer,
  stripHeaderCommentsOnLine,
  pathToModuleName,
  scanInertToken,
  scanDottedIdentChain,
  MATH_ABBREV_PREFIX_RE,
  MATH_ABBREV_TOKEN_RE,
} from './core.js';

import { lean4Profile, LEAN4_ABBREVIATIONS } from './lean4.js';
import { rocqProfile } from './rocq.js';
import { isabelleProfile } from './isabelle.js';

const PROFILES = [lean4Profile, rocqProfile, isabelleProfile];
const BY_ID = new Map(PROFILES.map((p) => [p.id.toLowerCase(), p]));
const BY_EXT = new Map();
for (const profile of PROFILES) {
  for (const ext of profile.extensions) {
    BY_EXT.set(ext.toLowerCase(), profile);
  }
}

export function resolveLanguageProfile({ language = '', filename = '' } = {}) {
  const normLang = String(language || '').trim().toLowerCase();
  if (normLang && BY_ID.has(normLang)) {
    return BY_ID.get(normLang);
  }
  const normFile = String(filename || '').trim().toLowerCase();
  const dotIdx = normFile.lastIndexOf('.');
  if (dotIdx >= 0) {
    const ext = normFile.slice(dotIdx);
    if (BY_EXT.has(ext)) {
      return BY_EXT.get(ext);
    }
  }
  return lean4Profile;
}

export function getRegisteredProfiles() {
  return PROFILES;
}

export const SIDECAR_EXT = '.proof-forest.json';

export function sidecarPathForSource(pathStr) {
  return String(pathStr || '').replace(/\.[^./]+$/, SIDECAR_EXT);
}

export function isSupportedSourcePath(pathStr) {
  const lower = String(pathStr || '').trim().toLowerCase();
  return PROFILES.some((p) => p.extensions.some((ext) => lower.endsWith(ext)));
}

export function isReservedProjectFile(pathStr) {
  const base = String(pathStr || '').trim().split(/[\\/]/).pop()?.toLowerCase() || '';
  return PROFILES.some((p) => (p.reservedBasenames || []).includes(base));
}

export function shortIdentName(name) {
  const s = String(name || '');
  const idx = s.lastIndexOf('.');
  return idx >= 0 ? s.slice(idx + 1) : s;
}

export function matchesTheoremName(candidateName, queryWord) {
  if (!candidateName || !queryWord) return false;
  const candShort = shortIdentName(candidateName);
  const queryShort = shortIdentName(queryWord);
  return (
    candidateName === queryWord ||
    candShort === queryWord ||
    (queryWord.includes('.') && candShort === queryShort)
  );
}

export function expandSelectionToLines(source, selStart, selEnd) {
  const lineStart = source.lastIndexOf('\n', Math.max(0, selStart - 1)) + 1;
  let lineEnd = source.indexOf('\n', selEnd);
  if (lineEnd === -1) lineEnd = source.length;
  if (selEnd > selStart && source[selEnd - 1] === '\n') {
    lineEnd = selEnd - 1;
  }
  return { lineStart, lineEnd };
}

/**
 * Toggles comments on `[selStart, selEnd]` in `source` using the active LanguageProfile:
 * - Uses `profile.lineComment` (e.g. `--` for Lean 4) when available.
 * - Falls back to `profile.blockComment` (e.g. `(* ... *)` for Rocq) when no line comment exists.
 */
export function toggleSourceComments(source, selStart, selEnd, profile) {
  if (!profile) {
    return {
      text: source,
      replaceStart: selStart,
      replaceEnd: selStart,
      insertText: '',
      selectionStart: selStart,
      selectionEnd: selEnd,
    };
  }

  if (profile.lineComment) {
    const prefix = `${profile.lineComment} `;
    const rawPrefix = profile.lineComment;
    const { lineStart, lineEnd } = expandSelectionToLines(source, selStart, selEnd);

    const block = source.slice(lineStart, lineEnd);
    const lines = block.split('\n');
    const nonEmpty = lines.filter((l) => l.trim().length > 0);
    const allCommented = nonEmpty.length > 0 && nonEmpty.every((l) => l.trimStart().startsWith(rawPrefix));

    let deltaFirst = 0;
    let totalDelta = 0;
    const updated = lines.map((line, idx) => {
      if (!line.trim()) return line;
      const indentLen = line.search(/\S/);
      const indent = line.slice(0, indentLen);
      const rest = line.slice(indentLen);
      if (allCommented) {
        const cut = rest.startsWith(prefix) ? prefix.length : rawPrefix.length;
        if (idx === 0) deltaFirst = -cut;
        totalDelta -= cut;
        return indent + rest.slice(cut);
      }
      if (idx === 0) deltaFirst = prefix.length;
      totalDelta += prefix.length;
      return indent + prefix + rest;
    });

    const insertText = updated.join('\n');
    const nextText = source.slice(0, lineStart) + insertText + source.slice(lineEnd);
    const nextStart = selStart === selEnd
      ? Math.max(lineStart, selStart + deltaFirst)
      : Math.max(lineStart, selStart + (selStart > lineStart ? deltaFirst : 0));
    const nextEnd = Math.max(nextStart, selEnd + totalDelta);
    return {
      text: nextText,
      replaceStart: lineStart,
      replaceEnd: lineEnd,
      insertText,
      selectionStart: nextStart,
      selectionEnd: nextEnd,
    };
  }

  if (profile.blockComment) {
    const openTok = `${profile.blockComment.open} `;
    const closeTok = ` ${profile.blockComment.close}`;
    const rawOpen = profile.blockComment.open;
    const rawClose = profile.blockComment.close;

    let rangeStart = selStart;
    let rangeEnd = selEnd;
    if (rangeStart === rangeEnd) {
      rangeStart = source.lastIndexOf('\n', Math.max(0, selStart - 1)) + 1;
      rangeEnd = source.indexOf('\n', selStart);
      if (rangeEnd === -1) rangeEnd = source.length;
    }

    const selected = source.slice(rangeStart, rangeEnd);
    const trimmed = selected.trim();
    if (trimmed.startsWith(rawOpen) && trimmed.endsWith(rawClose)) {
      const leadWs = selected.slice(0, selected.indexOf(rawOpen));
      const trailWs = selected.slice(selected.lastIndexOf(rawClose) + rawClose.length);
      let inner = trimmed.slice(rawOpen.length, trimmed.length - rawClose.length);
      if (inner.startsWith(' ')) inner = inner.slice(1);
      if (inner.endsWith(' ')) inner = inner.slice(0, -1);
      const unwrapped = leadWs + inner + trailWs;
      const nextText = source.slice(0, rangeStart) + unwrapped + source.slice(rangeEnd);
      return {
        text: nextText,
        replaceStart: rangeStart,
        replaceEnd: rangeEnd,
        insertText: unwrapped,
        selectionStart: rangeStart,
        selectionEnd: rangeStart + unwrapped.length,
      };
    }

    if (selStart === selEnd) {
      const indentIdx = selected.search(/\S/);
      if (indentIdx > 0) {
        rangeStart += indentIdx;
      }
    }
    const innerTarget = source.slice(rangeStart, rangeEnd);
    const wrapped = `${openTok}${innerTarget}${closeTok}`;
    const nextText = source.slice(0, rangeStart) + wrapped + source.slice(rangeEnd);
    return {
      text: nextText,
      replaceStart: rangeStart,
      replaceEnd: rangeEnd,
      insertText: wrapped,
      selectionStart: selStart === selEnd ? rangeStart + openTok.length : rangeStart,
      selectionEnd: selStart === selEnd ? rangeStart + openTok.length : rangeStart + wrapped.length,
    };
  }

  return {
    text: source,
    replaceStart: selStart,
    replaceEnd: selStart,
    insertText: '',
    selectionStart: selStart,
    selectionEnd: selEnd,
  };
}

export { LEAN4_ABBREVIATIONS };
