// Proof Forest — Prover-Agnostic LanguageProfile Registry & Shared Lexer Core
// Routes `ProofForest.language` or workspace file extensions (`.lean`, `.v`, ...)
// to compact declarative LanguageProfiles without duplicating tokenizer loops.

export function defaultIdentStart(ch) {
  if (!ch) return false;
  const code = ch.charCodeAt(0);
  return (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || ch === '_' || (code >= 0x0370 && code <= 0x03ff);
}

/**
 * Builds identifier character predicates and reserved-word-aware identifier validation
 * shared between the syntax tokenizer, completion engine, and symbol rename validator.
 */
export function createIdentMatcher({
  isIdentStart = defaultIdentStart,
  isIdentExtra = () => false,
  reservedWords = new Set(),
} = {}) {
  const isIdentPart = (ch) => {
    if (!ch) return false;
    if (isIdentStart(ch)) return true;
    const code = ch.charCodeAt(0);
    return (code >= 48 && code <= 57) || isIdentExtra(ch);
  };

  const isValidIdentifier = (word) => {
    if (typeof word !== 'string' || word.length === 0 || word === '_') return false;
    if (reservedWords.has(word)) return false;
    if (!isIdentStart(word[0])) return false;
    for (let i = 1; i < word.length; i++) {
      if (!isIdentPart(word[i])) return false;
    }
    return true;
  };

  return Object.freeze({ isIdentStart, isIdentPart, isValidIdentifier });
}

/**
 * Builds a single-pass syntax tokenizer from a declarative language specification.
 */
export function createProverTokenizer(spec) {
  const {
    lineComment = null,
    blockComment = null, // { open, close }
    doubleQuoteEscape = 'backslash', // 'backslash' | 'doubled'
    bracketAttrPrefix = null, // '@[' | '#['
    hashCommands = false,
    commandWords = null,
    asciiOperators = [],
    unicodeOperators = new Set(),
    extraSingleOps = new Set(),
    declStarters = new Set(),
    anonDeclStarter = 'example',
    keywords = new Set(),
    tactics = new Set(),
    holes = new Set(),
    types = new Set(),
    declStopChars = new Set([':', '(', '{', '[']),
    isIdentStart = defaultIdentStart,
    isIdentExtra = () => false,
  } = spec;

  const isIdentPart = (ch) => {
    if (!ch) return false;
    if (isIdentStart(ch)) return true;
    const code = ch.charCodeAt(0);
    return (code >= 48 && code <= 57) || isIdentExtra(ch);
  };

  const bOpen0 = blockComment ? blockComment.open[0] : '';
  const bOpen1 = blockComment ? blockComment.open[1] : '';
  const bClose0 = blockComment ? blockComment.close[0] : '';
  const bClose1 = blockComment ? blockComment.close[1] : '';
  const lComm0 = lineComment ? lineComment[0] : '';
  const lComm1 = lineComment ? lineComment[1] : '';

  return function tokenize(source) {
    const tokens = [];
    const len = source.length;
    let i = 0;
    let expectDeclName = false;

    while (i < len) {
      const ch = source[i];
      const next = source[i + 1];

      if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') {
        i++;
        continue;
      }

      if (blockComment && ch === bOpen0 && next === bOpen1) {
        const start = i;
        i += 2;
        let depth = 1;
        while (i < len && depth > 0) {
          if (source[i] === bOpen0 && source[i + 1] === bOpen1) {
            depth++;
            i += 2;
          } else if (source[i] === bClose0 && source[i + 1] === bClose1) {
            depth--;
            i += 2;
          } else {
            i++;
          }
        }
        tokens.push({ start, end: i, kind: 'comment' });
        continue;
      }

      if (lineComment && ch === lComm0 && next === lComm1) {
        const start = i;
        i += 2;
        while (i < len && source[i] !== '\n') i++;
        tokens.push({ start, end: i, kind: 'comment' });
        continue;
      }

      if (ch === '"') {
        const start = i++;
        while (i < len) {
          if (doubleQuoteEscape === 'backslash' && source[i] === '\\') {
            i += 2;
            continue;
          }
          if (doubleQuoteEscape === 'doubled' && source[i] === '"' && source[i + 1] === '"') {
            i += 2;
            continue;
          }
          if (source[i] === '"') {
            i++;
            break;
          }
          i++;
        }
        tokens.push({ start, end: i, kind: 'string' });
        expectDeclName = false;
        continue;
      }

      if (
        (bracketAttrPrefix && ch === bracketAttrPrefix[0] && next === bracketAttrPrefix[1]) ||
        (hashCommands && ch === '#' && isIdentStart(next))
      ) {
        const start = i;
        if (next === '[') {
          i += 2;
          let depth = 1;
          while (i < len && depth > 0) {
            if (source[i] === '[') depth++;
            else if (source[i] === ']') depth--;
            i++;
          }
        } else {
          i++;
          while (i < len && isIdentPart(source[i])) i++;
        }
        tokens.push({ start, end: i, kind: 'attribute' });
        expectDeclName = false;
        continue;
      }

      if (ch >= '0' && ch <= '9') {
        const start = i++;
        while (i < len && ((source[i] >= '0' && source[i] <= '9') || source[i] === '_')) i++;
        tokens.push({ start, end: i, kind: 'number' });
        expectDeclName = false;
        continue;
      }

      let matchedOpLen = 0;
      for (let k = 0; k < asciiOperators.length; k++) {
        const op = asciiOperators[k];
        if (source.startsWith(op, i)) {
          matchedOpLen = op.length;
          break;
        }
      }
      if (matchedOpLen > 0) {
        tokens.push({ start: i, end: i + matchedOpLen, kind: 'operator' });
        i += matchedOpLen;
        expectDeclName = false;
        continue;
      }

      if (unicodeOperators.has(ch) || extraSingleOps.has(ch)) {
        tokens.push({ start: i, end: i + 1, kind: 'operator' });
        i++;
        expectDeclName = false;
        continue;
      }

      if (isIdentStart(ch)) {
        const start = i++;
        while (i < len) {
          if (isIdentPart(source[i])) {
            i++;
          } else if (source[i] === '.' && isIdentStart(source[i + 1])) {
            i++;
          } else {
            break;
          }
        }
        const word = source.slice(start, i);
        if (holes.has(word)) {
          tokens.push({ start, end: i, kind: 'hole' });
          expectDeclName = false;
        } else if (expectDeclName) {
          tokens.push({ start, end: i, kind: 'decl-name' });
          expectDeclName = false;
        } else if (commandWords && commandWords.has(word)) {
          tokens.push({ start, end: i, kind: 'attribute' });
        } else if (keywords.has(word)) {
          tokens.push({ start, end: i, kind: 'keyword' });
          expectDeclName = declStarters.has(word) && word !== anonDeclStarter;
        } else if (tactics.has(word)) {
          tokens.push({ start, end: i, kind: 'tactic' });
        } else if (types.has(word)) {
          tokens.push({ start, end: i, kind: 'type' });
        }
        continue;
      }

      if (declStopChars.has(ch)) {
        expectDeclName = false;
      }
      i++;
    }

    return tokens;
  };
}

/**
 * Strips nested block comments and optional line comments from a single header line,
 * tracking `blockDepth` across lines.
 */
export function stripHeaderCommentsOnLine(raw, state, { blockOpen, blockClose, lineComment = null }) {
  let j = 0;
  let code = '';
  while (j < raw.length) {
    if (state.blockDepth > 0) {
      if (raw[j] === blockOpen[0] && raw[j + 1] === blockOpen[1]) {
        state.blockDepth++;
        j += 2;
        continue;
      }
      if (raw[j] === blockClose[0] && raw[j + 1] === blockClose[1]) {
        state.blockDepth--;
        j += 2;
        continue;
      }
      code += '  ';
      j++;
      continue;
    }
    if (raw[j] === blockOpen[0] && raw[j + 1] === blockOpen[1]) {
      state.blockDepth++;
      code += '  ';
      j += 2;
      continue;
    }
    if (lineComment && raw[j] === lineComment[0] && raw[j + 1] === lineComment[1]) {
      break;
    }
    code += raw[j++];
  }
  return code;
}

import { lean4Profile, LEAN4_ABBREVIATIONS } from './lean4.js';
import { rocqProfile } from './rocq.js';

const PROFILES = [lean4Profile, rocqProfile];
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
