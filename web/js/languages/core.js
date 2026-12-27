// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Shared Prover Lexer & Header Comment Core
// Pure leaf module imported by language profiles (`lean4.js`, `rocq.js`) and re-exported by `index.js`
// so language profiles and the registry form a strict DAG without circular imports.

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

export const MATH_ABBREV_PREFIX_RE = /\\[A-Za-z.<>{}-]{0,14}$/;
export const MATH_ABBREV_TOKEN_RE = /\\([A-Za-z.<>{}-]{1,14})$/;

/**
 * Converts a workspace-relative source file path (`TypeSafety/Syntax.lean`) into a dotted module name.
 */
export function pathToModuleName(relPath, extensions = null) {
  let clean = String(relPath || '')
    .replace(/\\/g, '/')
    .replace(/^\/+/, '');
  if (Array.isArray(extensions) && extensions.length > 0) {
    const lower = clean.toLowerCase();
    for (const ext of extensions) {
      if (ext && lower.endsWith(ext.toLowerCase())) {
        clean = clean.slice(0, clean.length - ext.length);
        break;
      }
    }
  } else {
    clean = clean.replace(/\.[^./]+$/, '');
  }
  return clean.split('/').map((s) => s.trim()).filter(Boolean).join('.');
}

/**
 * Scans a nested block comment, line comment, or double-quoted string literal starting at `startIdx`.
 * Shared between `createProverTokenizer` and `scanCodeTokens` so lexical boundaries never diverge.
 */
export function scanInertToken(
  source,
  startIdx,
  { lineComment = null, blockComment = null, doubleQuoteEscape = 'backslash' } = {},
) {
  const len = source.length;
  const ch = source[startIdx];
  const next = source[startIdx + 1];

  if (blockComment && ch === blockComment.open[0] && next === blockComment.open[1]) {
    const bOpen0 = blockComment.open[0];
    const bOpen1 = blockComment.open[1];
    const bClose0 = blockComment.close[0];
    const bClose1 = blockComment.close[1];
    let i = startIdx + 2;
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
    return { start: startIdx, end: i, kind: 'comment' };
  }

  if (lineComment && ch === lineComment[0] && next === lineComment[1]) {
    let i = startIdx + 2;
    while (i < len && source[i] !== '\n') i++;
    return { start: startIdx, end: i, kind: 'comment' };
  }

  if (ch === '"') {
    let i = startIdx + 1;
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
    return { start: startIdx, end: i, kind: 'string' };
  }

  return null;
}

/**
 * Scans a dotted identifier chain (`Foo.bar.baz`) starting at `startIdx`.
 */
export function scanDottedIdentChain(
  source,
  startIdx,
  isIdentStart = defaultIdentStart,
  isIdentPart = null,
) {
  const partPred = isIdentPart || createIdentMatcher({ isIdentStart }).isIdentPart;
  const len = source.length;
  const segments = [];
  let i = startIdx;
  while (i < len && isIdentStart(source[i])) {
    const segStart = i++;
    while (i < len && partPred(source[i])) i++;
    segments.push({ start: segStart, end: i, text: source.slice(segStart, i) });
    if (source[i] === '.' && isIdentStart(source[i + 1])) {
      i++;
    } else {
      break;
    }
  }
  return { start: startIdx, end: i, segments };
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

  const { isIdentPart } = createIdentMatcher({ isIdentStart, isIdentExtra });
  const inertOpts = { lineComment, blockComment, doubleQuoteEscape };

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

      const inert = scanInertToken(source, i, inertOpts);
      if (inert) {
        tokens.push(inert);
        if (inert.kind === 'string') {
          expectDeclName = false;
        }
        i = inert.end;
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
        const chain = scanDottedIdentChain(source, i, isIdentStart, isIdentPart);
        const start = chain.start;
        i = chain.end;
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
