// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Zero-Dependency Lightweight IDE Engine for SourceStudio
// Provides fast O(N) comment/string-safe lexical scanning, block/branch-scoped local binding
// resolution, sequent-aware (Γ / φ) code completion, workspace-wide symbol rename planning,
// caret occurrence highlighting, and smart proof structure editing.

import {
  defaultIdentStart,
  resolveLanguageProfile,
  shortIdentName,
  matchesTheoremName,
  pathToModuleName,
  scanInertToken,
  scanDottedIdentChain,
  MATH_ABBREV_PREFIX_RE,
} from './languages/index.js';

const MAX_COMPLETION_ITEMS = 12;
const MAX_OCCURRENCE_FILE_LENGTH = 150_000;
const MAX_OCCURRENCE_RANGES = 200;
const MAX_SYMBOL_CACHE_ENTRIES = 256;

const BRACKET_PAIRS = new Map([
  ['(', ')'],
  ['{', '}'],
  ['[', ']'],
  ['⟨', '⟩'],
]);

const CLOSING_BRACKETS = new Set([')', '}', ']', '⟩']);

const SAFE_AFTER_AUTO_CLOSE_RE = /^[\s)}\]⟩,:;.]$/;

const TACTIC_ARG_CONTEXT_RE =
  /\b(exact|apply|eapply|refine|cases|rcases|destruct|induction|specialize|clear|revert|unfold|contradiction|absurd|use|exists)\s+$/;

const REWRITE_BRACKET_CONTEXT_RE =
  /\b(rw|rewrite|erw|simp|simp_all|dsimp)(?:\s+only)?\s*\[[^\]]*$/;

const ASSIGN_TERM_CONTEXT_RE = /(?:\b(?:have|let)\b[^:=\n]*:=\s*(?!by\b)|:=\s*(?!by\b))$/;

const LEAN4_SNIPPETS = Object.freeze([
  {
    trigger: 'have',
    label: 'have h : … := by',
    detail: 'local subproof cut',
    buildInsert(lineIndent) {
      return {
        insertText: `have h : _ := by\n${lineIndent}  `,
        selectOffsetStart: 5,
        selectOffsetEnd: 6,
      };
    },
  },
  {
    trigger: 'cases',
    label: 'cases … with',
    detail: 'pattern split',
    buildInsert(lineIndent) {
      return {
        insertText: `cases h with\n${lineIndent}  | `,
        selectOffsetStart: 6,
        selectOffsetEnd: 7,
      };
    },
  },
  {
    trigger: 'induction',
    label: 'induction … with',
    detail: 'inductive proof',
    buildInsert(lineIndent) {
      return {
        insertText: `induction h with\n${lineIndent}  | `,
        selectOffsetStart: 10,
        selectOffsetEnd: 11,
      };
    },
  },
]);

export function buildLineStartOffsets(text) {
  const starts = [0];
  for (let i = 0; i < text.length; i++) {
    if (text.charCodeAt(i) === 10) {
      starts.push(i + 1);
    }
  }
  return starts;
}

export function offsetToLine(lineStarts, offset) {
  let lo = 0;
  let hi = lineStarts.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (lineStarts[mid] <= offset) lo = mid + 1;
    else hi = mid - 1;
  }
  return Math.max(0, hi) + 1;
}

function isOffsetInsideInertSpan(inertSpans, offset) {
  let lo = 0;
  let hi = inertSpans.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const sp = inertSpans[mid];
    if (offset < sp.start) {
      hi = mid - 1;
    } else if (offset >= sp.end) {
      lo = mid + 1;
    } else {
      return offset > sp.start;
    }
  }
  return false;
}

/**
 * Single-pass lexical scanner that skips nested block comments, line comments, and string literals
 * via shared `scanInertToken` / `scanDottedIdentChain`, emitting identifier segments with dotted-chain metadata.
 */
function scanCodeTokens(source, profile) {
  const text = String(source || '');
  const len = text.length;
  const lineStarts = buildLineStartOffsets(text);
  const inertSpans = [];
  const identTokens = [];

  const isIdentStart = profile?.isIdentStart || defaultIdentStart;
  const isIdentPart = profile?.isIdentPart || ((ch) => defaultIdentStart(ch) || (ch >= '0' && ch <= '9'));
  const inertOpts = {
    lineComment: profile?.lineComment || null,
    blockComment: profile?.blockComment || null,
    doubleQuoteEscape: profile?.doubleQuoteEscape || (profile?.id === 'rocq' ? 'doubled' : 'backslash'),
  };

  let i = 0;
  while (i < len) {
    const ch = text[i];

    if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') {
      i++;
      continue;
    }

    const inert = scanInertToken(text, i, inertOpts);
    if (inert) {
      inertSpans.push(inert);
      i = inert.end;
      continue;
    }

    if (isIdentStart(ch)) {
      const chain = scanDottedIdentChain(text, i, isIdentStart, isIdentPart);
      const chainStart = chain.start;
      const chainEnd = chain.end;
      const chainSegs = chain.segments;
      i = chainEnd;
      const fullChain = chainSegs.length > 1 ? text.slice(chainStart, chainEnd) : chainSegs[0].text;
      for (let sIdx = 0; sIdx < chainSegs.length; sIdx++) {
        const seg = chainSegs[sIdx];
        const prevRawChar = seg.start > 0 ? text[seg.start - 1] : '';
        const nextRawChar = seg.end < len ? text[seg.end] : '';
        identTokens.push({
          text: seg.text,
          start: seg.start,
          end: seg.end,
          line: offsetToLine(lineStarts, seg.start),
          prevRawChar,
          nextRawChar,
          qualifierPrefix: sIdx > 0 ? chainSegs.slice(0, sIdx).map((p) => p.text).join('.') : '',
          fullChain,
          chainStart,
          chainEnd,
          isChainHead: sIdx === 0,
          isChainTail: sIdx === chainSegs.length - 1,
        });
      }
      continue;
    }

    i++;
  }

  return { lineStarts, inertSpans, identTokens };
}

/**
 * Replaces all characters inside `inertSpans` (comments & strings) with spaces while preserving `\n`
 * in a single O(N) pass so line-based structural scanners never match commented-out code.
 */
function blankInertSpans(text, inertSpans) {
  if (!inertSpans.length) return text;
  let out = '';
  let cursor = 0;
  for (const sp of inertSpans) {
    if (sp.start > cursor) {
      out += text.slice(cursor, sp.start);
    }
    for (let i = sp.start; i < sp.end; i++) {
      out += text.charCodeAt(i) === 10 ? '\n' : ' ';
    }
    cursor = sp.end;
  }
  if (cursor < text.length) {
    out += text.slice(cursor);
  }
  return out;
}

function countVisualIndent(line) {
  let col = 0;
  for (let i = 0; i < line.length; i++) {
    if (line[i] === ' ') col += 1;
    else if (line[i] === '\t') col += 2;
    else break;
  }
  return col;
}

function parseHeaderBindersAndStatement(headerText, headerStartOffset, identTokensInHeader, profile) {
  const binders = [];
  let statement = '';
  if (!headerText) return { binders, statement };

  const len = headerText.length;
  let i = 0;
  while (i < len) {
    while (i < len && /\s/.test(headerText[i])) i++;
    if (i >= len) break;

    const ch = headerText[i];
    if (ch === '(' || ch === '{' || ch === '[') {
      const closeCh = ch === '(' ? ')' : (ch === '{' ? '}' : ']');
      let depth = 1;
      const groupStart = i + 1;
      i++;
      while (i < len && depth > 0) {
        if (headerText[i] === ch) depth++;
        else if (headerText[i] === closeCh) depth--;
        i++;
      }
      const groupEnd = depth === 0 ? i - 1 : i;
      const groupText = headerText.slice(groupStart, groupEnd);
      const colonIdx = findTopLevelColon(groupText);
      if (colonIdx > 0) {
        const namesPartEnd = headerStartOffset + groupStart + colonIdx;
        const namesPartStart = headerStartOffset + groupStart;
        const typeStr = groupText.slice(colonIdx + 1).trim().replace(/\s+/g, ' ');
        for (const tok of identTokensInHeader) {
          if (tok.start >= namesPartStart && tok.end <= namesPartEnd && tok.prevRawChar !== '.') {
            if (tok.text !== '_' && (!profile?.vocabulary?.reservedWords?.has(tok.text))) {
              binders.push({
                name: tok.text,
                type: typeStr,
                start: tok.start,
                end: tok.end,
              });
            }
          }
        }
      }
      continue;
    }

    if (ch === ':' && headerText[i + 1] !== '=') {
      statement = headerText.slice(i + 1).trim().replace(/\s+/g, ' ');
      break;
    }
    i++;
  }

  return { binders, statement };
}

function findTopLevelColon(s) {
  let depth = 0;
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch === '(' || ch === '{' || ch === '[' || ch === '⟨') depth++;
    else if (ch === ')' || ch === '}' || ch === ']' || ch === '⟩') {
      if (depth > 0) depth--;
    } else if (depth === 0 && ch === ':' && s[i + 1] !== '=') {
      return i;
    }
  }
  return -1;
}

const MODIFIER_WORDS = new Set([
  'private', 'protected', 'noncomputable', 'partial', 'unsafe', 'scoped', 'local',
  'Local', 'Global',
]);

const DECL_KIND_SHORT = Object.freeze({
  theorem: 'thm',
  lemma: 'thm',
  example: 'thm',
  schematic_goal: 'thm',
  proposition: 'thm',
  corollary: 'thm',
  Proposition: 'thm',
  Property: 'thm',
  Example: 'thm',
  Goal: 'thm',
  Theorem: 'thm',
  Lemma: 'thm',
  Corollary: 'thm',
  Fact: 'thm',
  Remark: 'thm',
  def: 'def',
  abbrev: 'def',
  definition: 'def',
  fun: 'def',
  primrec: 'def',
  function: 'def',
  abbreviation: 'def',
  Definition: 'def',
  Fixpoint: 'def',
  CoFixpoint: 'def',
  axiom: 'axm',
  opaque: 'def',
  axiomatization: 'axm',
  consts: 'axm',
  Axiom: 'axm',
  Hypothesis: 'axm',
  Parameter: 'axm',
  Variable: 'axm',
  Variables: 'axm',
  inductive: 'ind',
  datatype: 'ind',
  codatatype: 'ind',
  record: 'ind',
  type_synonym: 'ind',
  typedef: 'ind',
  locale: 'ind',
  CoInductive: 'ind',
  Inductive: 'ind',
  structure: 'ind',
  class: 'ind',
  Record: 'ind',
  Structure: 'ind',
  Class: 'ind',
  instantiation: 'def',
  instance: 'def',
  Instance: 'def',
});

/**
 * Extracts declarations, inductive constructors, namespace scopes, and lexical tokens for one file.
 */
export function extractFileSymbols(source, filePath = 'Main.lean', profile = null) {
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const text = String(source || '');
  const { lineStarts, inertSpans, identTokens } = scanCodeTokens(text, activeProfile);
  const cleanText = blankInertSpans(text, inertSpans);
  const rawLines = text.split('\n');
  const cleanLines = cleanText.split('\n');
  const moduleName = activeProfile.pathToModuleName
    ? activeProfile.pathToModuleName(filePath)
    : pathToModuleName(filePath);

  const declStarters = activeProfile.vocabulary?.declStarters || new Set(['theorem', 'lemma', 'def', 'inductive']);
  const proofDeclStarters = activeProfile.vocabulary?.proofDeclStarters || null;
  const topStopWords = activeProfile.vocabulary?.topStopWords || new Set();
  const anonStarter = activeProfile.vocabulary?.anonDeclStarter !== undefined
    ? activeProfile.vocabulary.anonDeclStarter
    : (activeProfile.id === 'rocq' ? 'Goal' : 'example');

  // Track namespace / Module & open scopes by 1-based line, plus outline landmarks
  const nsStack = [];
  const rootOpenSet = [];
  const nsByLine = new Array(rawLines.length + 1).fill('');
  const openByLine = new Array(rawLines.length + 1);
  openByLine[0] = [];
  const scopeLandmarks = [];

  const collectActiveOpens = () => {
    const out = [...rootOpenSet];
    for (const f of nsStack) {
      if (f.opens?.length) out.push(...f.opens);
    }
    return out;
  };

  for (let idx = 0; idx < cleanLines.length; idx++) {
    const line1 = idx + 1;
    const curNsPrefix = nsStack
      .filter((f) => f.kind === 'ns' && f.name)
      .map((f) => f.name)
      .join('.');
    nsByLine[line1] = curNsPrefix;
    openByLine[line1] = collectActiveOpens();

    const trimmed = cleanLines[idx].trim();
    if (!trimmed) continue;
    const fields = trimmed.split(/\s+/);
    const head = fields[0];
    if ((head === 'namespace' || head === 'Module') && fields[1]) {
      const cleanArg = fields[1].replace(/\.$/, '');
      const segs = cleanArg.split('.').filter(Boolean);
      const qualNs = curNsPrefix ? `${curNsPrefix}.${segs.join('.')}` : segs.join('.');
      const landmark = segs.length > 0
        ? {
            declKind: head,
            category: 'ns',
            shortName: segs.join('.'),
            qualifiedName: qualNs,
            startLine: line1,
            endLine: rawLines.length,
          }
        : null;
      if (landmark) scopeLandmarks.push(landmark);
      for (let sIdx = 0; sIdx < segs.length; sIdx++) {
        nsStack.push({
          kind: 'ns',
          name: segs[sIdx],
          opens: [],
          landmark: sIdx === 0 ? landmark : null,
        });
      }
    } else if (head === 'section' || head === 'Section') {
      const secName = (fields[1] || '').replace(/\.$/, '');
      const landmark = secName
        ? {
            declKind: head,
            category: 'sec',
            shortName: secName,
            qualifiedName: curNsPrefix ? `${curNsPrefix}.${secName}` : secName,
            startLine: line1,
            endLine: rawLines.length,
          }
        : null;
      if (landmark) scopeLandmarks.push(landmark);
      nsStack.push({ kind: 'sec', name: secName, opens: [], landmark });
    } else if (head === 'open' || head === 'Open') {
      // Lean `open Foo Bar` / `open Foo (a b)` / `open scoped Foo`
      const openTargetList = nsStack.length > 0 ? nsStack[nsStack.length - 1].opens : rootOpenSet;
      for (let fi = 1; fi < fields.length; fi++) {
        const tok = fields[fi];
        if (tok === 'scoped' || tok === 'in') {
          if (tok === 'in') break;
          continue;
        }
        if (tok.startsWith('(') || tok.startsWith('[')) {
          while (fi < fields.length && !fields[fi].endsWith(')') && !fields[fi].endsWith(']')) {
            fi++;
          }
          continue;
        }
        const cleanOpen = tok.replace(/\.$/, '');
        if (cleanOpen && /^[A-Za-z_α-ωΑ-Ω]/.test(cleanOpen) && !openTargetList.includes(cleanOpen)) {
          openTargetList.push(cleanOpen);
        }
      }
      openByLine[line1] = collectActiveOpens();
    } else if (head === 'end' || head === 'End') {
      const popFrame = () => {
        const popped = nsStack.pop();
        if (popped?.landmark) {
          popped.landmark.endLine = line1;
        }
      };
      if (!fields[1]) {
        if (nsStack.length > 0) popFrame();
      } else {
        const segs = fields[1].replace(/\.$/, '').split('.').filter(Boolean);
        for (let k = 0; k < segs.length && nsStack.length > 0; k++) {
          popFrame();
        }
      }
    }
  }

  // Group identTokens by 1-based line for fast header lookups
  const tokensByLine = new Map();
  for (const tok of identTokens) {
    let list = tokensByLine.get(tok.line);
    if (!list) {
      list = [];
      tokensByLine.set(tok.line, list);
    }
    list.push(tok);
  }

  const declarations = [];
  let current = null;
  let pendingAttrLine = 0;

  const lineEndOffset = (line1) => {
    const idx = Math.max(0, Math.min(rawLines.length - 1, line1 - 1));
    return lineStarts[idx] + rawLines[idx].length;
  };

  const lastNonEmptyCodeLineBefore = (stopLine1, minLine1) => {
    for (let ln = stopLine1 - 1; ln >= minLine1; ln--) {
      if (cleanLines[ln - 1]?.trim().length > 0) return ln;
    }
    return minLine1;
  };

  const finalizeCurrent = (stopBeforeLine1) => {
    if (!current) return;
    const endLine = Math.max(
      current.startLine,
      lastNonEmptyCodeLineBefore(stopBeforeLine1, current.declKeywordLine),
    );
    current.endLine = endLine;
    current.endOffset = lineEndOffset(endLine);

    // Parse header binders & statement from clean text between nameToken.end and `:=` / `where` / `Proof.`
    const hdrStartLine = current.declKeywordLine;
    const hdrEndLine = Math.min(endLine, current.bodyStartLine || endLine);
    const sliceStart = current.nameToken ? current.nameToken.end : current.headerStartOffset;
    const rawSliceEnd = lineEndOffset(hdrEndLine);
    if (rawSliceEnd > sliceStart) {
      const cleanHeader = cleanText.slice(sliceStart, rawSliceEnd);
      const assignMatch = activeProfile.id === 'rocq'
        ? /(?::=|\.\s*$)/m.exec(cleanHeader)
        : /(?::=|\bwhere\b)/.exec(cleanHeader);
      const cutLen = assignMatch ? assignMatch.index : cleanHeader.length;
      const headerOnly = cleanHeader.slice(0, cutLen);
      const headerToks = identTokens.filter(
        (t) => t.start >= sliceStart && t.end <= sliceStart + cutLen,
      );
      const parsed = parseHeaderBindersAndStatement(headerOnly, sliceStart, headerToks, activeProfile);
      current.binders = parsed.binders;
      current.statement = parsed.statement;
    }

    declarations.push(current);

    // Extract constructors for `inductive` declarations
    if (current.category === 'ind' && (current.declKind === 'inductive' || current.declKind === 'Inductive' || current.declKind === 'CoInductive')) {
      for (let ln = current.declKeywordLine + 1; ln <= endLine; ln++) {
        const cl = cleanLines[ln - 1];
        const barMatch = /^(\s*)\|\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'?!₀-₉ₐ-ₜ⁰-⁹α-ωΑ-Ω]*)(.*)$/.exec(cl);
        if (!barMatch) continue;
        const ctorName = barMatch[2];
        const lineToks = tokensByLine.get(ln) || [];
        const ctorTok = lineToks.find((t) => t.text === ctorName && t.prevRawChar !== '.');
        if (!ctorTok) continue;
        const sigRest = barMatch[3].trim();
        const colonIdx = findTopLevelColon(sigRest);
        const ctorSig = colonIdx >= 0
          ? sigRest.slice(colonIdx + 1).trim().replace(/\s+/g, ' ')
          : current.shortName;
        const nsPrefix = current.qualifiedName || current.shortName;
        declarations.push({
          declKind: 'ctor',
          category: 'ctor',
          shortName: ctorName,
          qualifiedName: nsPrefix ? `${nsPrefix}.${ctorName}` : ctorName,
          parentType: current.shortName,
          moduleName,
          filePath,
          isPrivate: current.isPrivate,
          nameToken: ctorTok,
          startLine: ln,
          endLine: ln,
          startOffset: lineStarts[ln - 1],
          endOffset: lineEndOffset(ln),
          binders: [],
          statement: ctorSig,
        });
      }
    }

    current = null;
  };

  for (let idx = 0; idx < cleanLines.length; idx++) {
    const line1 = idx + 1;
    const cl = cleanLines[idx];
    const trimmed = cl.trim();
    if (!trimmed) continue;

    const indent = countVisualIndent(cl);
    const atTopOrNsIndent = indent === 0 || (nsByLine[line1] !== '' && indent <= 2);

    if (atTopOrNsIndent && (trimmed.startsWith('@[') || trimmed.startsWith('#['))) {
      const afterClose = trimmed.includes(']') ? trimmed.slice(trimmed.lastIndexOf(']') + 1).trim() : '';
      if (!afterClose) {
        finalizeCurrent(line1);
        if (!pendingAttrLine) pendingAttrLine = line1;
        continue;
      }
    }

    const stopHead = trimmed.replace(/^(?:(?:scoped|local)\s+)+/, '').split(/[\s:]/)[0];
    if (atTopOrNsIndent && (trimmed.startsWith('#') || topStopWords.has(stopHead))) {
      finalizeCurrent(line1);
      pendingAttrLine = 0;
      continue;
    }

    const lineToks = tokensByLine.get(line1) || [];
    if (atTopOrNsIndent && lineToks.length > 0) {
      let tPos = 0;
      let isPrivate = false;
      // Skip leading attributes like `@[simp]` on the same line
      const firstNonWs = cl.search(/\S/);
      if (cl.startsWith('@[', firstNonWs) || cl.startsWith('#[', firstNonWs)) {
        const closeBracket = cl.indexOf(']', firstNonWs + 2);
        if (closeBracket >= 0) {
          const absClose = lineStarts[idx] + closeBracket + 1;
          while (tPos < lineToks.length && lineToks[tPos].start < absClose) tPos++;
        }
      }
      while (tPos < lineToks.length && MODIFIER_WORDS.has(lineToks[tPos].text)) {
        if (lineToks[tPos].text === 'private' || lineToks[tPos].text === 'Local') {
          isPrivate = true;
        }
        tPos++;
      }

      const kwTok = lineToks[tPos];
      if (kwTok && declStarters.has(kwTok.text)) {
        finalizeCurrent(pendingAttrLine || line1);
        const startLine = pendingAttrLine || line1;
        pendingAttrLine = 0;

        const isAnon = kwTok.text === anonStarter;
        const nameTok = !isAnon && lineToks[tPos + 1] && lineToks[tPos + 1].line === line1
          ? lineToks[tPos + 1]
          : null;
        const shortName = nameTok ? shortIdentName(nameTok.fullChain || nameTok.text) : '';
        const ns = nsByLine[line1];
        const rawDeclName = nameTok ? (nameTok.fullChain || nameTok.text) : '';
        const qualifiedName = rawDeclName
          ? (ns ? `${ns}.${rawDeclName}` : rawDeclName)
          : '';

        const hasBodyStartOnLine = activeProfile.id === 'rocq'
          ? /\bProof\s*\./.test(cl)
          : /(?::=|\bwhere\b)/.test(cl);

        current = {
          declKind: kwTok.text,
          category: DECL_KIND_SHORT[kwTok.text] || 'def',
          shortName,
          qualifiedName,
          parentType: '',
          moduleName,
          filePath,
          isPrivate,
          declKeywordLine: line1,
          nameToken: nameTok ? { ...nameTok, start: nameTok.isChainTail ? nameTok.start : nameTok.chainEnd - shortName.length, end: nameTok.chainEnd, text: shortName } : null,
          headerStartOffset: kwTok.end,
          bodyStartLine: hasBodyStartOnLine ? line1 : 0,
          startLine,
          endLine: line1,
          startOffset: lineStarts[startLine - 1],
          endOffset: lineEndOffset(line1),
          binders: [],
          statement: '',
        };
        if (
          activeProfile.id === 'rocq' &&
          (!proofDeclStarters || !proofDeclStarters.has(kwTok.text)) &&
          /\.\s*$/.test(trimmed)
        ) {
          finalizeCurrent(line1 + 1);
        }
        continue;
      }
    }

    pendingAttrLine = 0;
    if (current && !current.bodyStartLine) {
      const hasAssign = activeProfile.id === 'rocq'
        ? /\bProof\s*\./.test(cl)
        : /(?::=|\bwhere\b)/.test(cl);
      if (hasAssign) {
        current.bodyStartLine = line1;
      }
    }
    if (current && activeProfile.id === 'rocq') {
      const isProofDecl = !proofDeclStarters || proofDeclStarters.has(current.declKind);
      if (
        /\b(Qed|Defined|Admitted|Abort)\s*\./.test(trimmed) ||
        (!isProofDecl && /\.\s*$/.test(trimmed))
      ) {
        finalizeCurrent(line1 + 1);
      }
    }
  }

  finalizeCurrent(rawLines.length + 1);

  return {
    filePath,
    moduleName,
    profile: activeProfile,
    source: text,
    lineStarts,
    rawLines,
    cleanLines,
    inertSpans,
    identTokens,
    tokensByLine,
    nsByLine,
    openByLine,
    scopeLandmarks,
    declarations,
  };
}

/**
 * Scans proof/declaration spans using the comment-, namespace-, and Unicode-aware `extractFileSymbols`
 * analyzer (sharing the `WorkspaceSymbolIndex` cache when provided).
 */
export function scanProofDeclarations(
  source,
  { filePath = 'Main.lean', profile = null, symbolIndex = null, allDeclarations = false } = {},
) {
  if (!source) return [];
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex
    ? symbolIndex.getFileAnalysis(filePath, source, activeProfile)
    : extractFileSymbols(source, filePath, activeProfile);
  const proofStarters = activeProfile.vocabulary?.proofDeclStarters || null;
  const holes = activeProfile.vocabulary?.holes || new Set();

  const out = [];
  let tokCursor = 0;
  const toks = analysis.identTokens;

  for (const d of analysis.declarations) {
    if (d.category === 'ctor') continue;
    if (!allDeclarations && proofStarters && !proofStarters.has(d.declKind)) continue;

    while (tokCursor < toks.length && toks[tokCursor].end <= d.startOffset) {
      tokCursor++;
    }
    let hasHole = false;
    for (let k = tokCursor; k < toks.length && toks[k].start <= d.endOffset; k++) {
      if (toks[k].prevRawChar !== '.' && holes.has(toks[k].text)) {
        hasHole = true;
        break;
      }
    }

    const kindLower = d.declKind.toLowerCase();
    const fallbackName = `${kindLower}_${out.length + 1}`;
    out.push({
      declKind: kindLower,
      name: d.shortName || fallbackName,
      qualifiedName: d.qualifiedName || d.shortName || fallbackName,
      startLine: d.startLine,
      endLine: d.endLine,
      verdict: hasHole ? 'incomplete' : 'unchecked',
    });
  }
  return out;
}

/**
 * Memoized workspace-wide symbol & import index keyed by `(path, source)`.
 */
export class WorkspaceSymbolIndex {
  constructor() {
    this._cache = new Map();
  }

  getFileAnalysis(filePath, source, profile = null) {
    const normPath = String(filePath || 'Main.lean');
    const srcStr = String(source || '');
    const resolvedProf = profile || resolveLanguageProfile({ filename: normPath });
    const cached = this._cache.get(normPath);
    if (cached && cached.source === srcStr && cached.profileId === resolvedProf.id) {
      // Refresh LRU position
      this._cache.delete(normPath);
      this._cache.set(normPath, cached);
      return cached.analysis;
    }
    const analysis = extractFileSymbols(srcStr, normPath, resolvedProf);
    if (this._cache.has(normPath)) {
      this._cache.delete(normPath);
    } else if (this._cache.size >= MAX_SYMBOL_CACHE_ENTRIES) {
      const oldestKey = this._cache.keys().next().value;
      if (oldestKey !== undefined) this._cache.delete(oldestKey);
    }
    this._cache.set(normPath, {
      source: srcStr,
      profileId: resolvedProf.id,
      analysis,
    });
    return analysis;
  }

  /**
   * Resolves all workspace file paths imported (directly or transitively) by `mainPath`.
   */
  getImportedAnalyses(mainPath, mainSource, workspaceFilesMap, profile = null) {
    if (!workspaceFilesMap || workspaceFilesMap.size === 0) return [];
    const pathSet = new Set(workspaceFilesMap.keys());
    const mainProf = profile || resolveLanguageProfile({ filename: mainPath });

    const visited = new Set([mainPath]);
    const queue = [];
    for (const imp of mainProf.parseImports(mainSource, pathSet)) {
      if (imp.resolvedPath && !visited.has(imp.resolvedPath)) {
        visited.add(imp.resolvedPath);
        queue.push(imp.resolvedPath);
      }
    }

    const imported = [];
    while (queue.length > 0) {
      const depPath = queue.shift();
      const rec = workspaceFilesMap.get(depPath);
      if (!rec) continue;
      const depSrc = typeof rec === 'string' ? rec : (rec.source ?? '');
      const depAnalysis = this.getFileAnalysis(depPath, depSrc);
      imported.push(depAnalysis);
      for (const imp of depAnalysis.profile.parseImports(depSrc, pathSet)) {
        if (imp.resolvedPath && !visited.has(imp.resolvedPath)) {
          visited.add(imp.resolvedPath);
          queue.push(imp.resolvedPath);
        }
      }
    }
    return imported;
  }

  /**
   * Resolves all sibling workspace files that import `targetDefPath` (directly or transitively).
   */
  getImportingAnalyses(targetDefPath, activePath, activeSource, workspaceFilesMap) {
    if (!workspaceFilesMap || workspaceFilesMap.size === 0) return [];
    const pathSet = new Set(workspaceFilesMap.keys());

    // Build reverse dependency edges: importedPath -> [importerPath]
    const reverseDeps = new Map();
    for (const [p, rec] of workspaceFilesMap.entries()) {
      const src = p === activePath
        ? activeSource
        : (typeof rec === 'string' ? rec : (rec.source ?? ''));
      const prof = resolveLanguageProfile({ filename: p });
      for (const imp of prof.parseImports(src, pathSet)) {
        if (!imp.resolvedPath) continue;
        let arr = reverseDeps.get(imp.resolvedPath);
        if (!arr) {
          arr = [];
          reverseDeps.set(imp.resolvedPath, arr);
        }
        arr.push(p);
      }
    }

    const visited = new Set([targetDefPath]);
    const queue = [...(reverseDeps.get(targetDefPath) || [])];
    const out = [];
    while (queue.length > 0) {
      const importerPath = queue.shift();
      if (visited.has(importerPath)) continue;
      visited.add(importerPath);
      const rec = workspaceFilesMap.get(importerPath);
      if (!rec) continue;
      const src = importerPath === activePath
        ? activeSource
        : (typeof rec === 'string' ? rec : (rec.source ?? ''));
      out.push(this.getFileAnalysis(importerPath, src));
      for (const nextImporter of reverseDeps.get(importerPath) || []) {
        if (!visited.has(nextImporter)) {
          queue.push(nextImporter);
        }
      }
    }
    return out;
  }
}

/**
 * Finds the top-level theorem/definition block containing `line1` (including trailing indented lines
 * while typing at the end of a proof before the next top-level command).
 */
function findEnclosingDeclaration(analysis, line1) {
  const nonCtors = analysis.declarations.filter((d) => d.category !== 'ctor');
  for (let idx = 0; idx < nonCtors.length; idx++) {
    const d = nonCtors[idx];
    if (line1 >= d.startLine && line1 <= d.endLine) {
      return d;
    }
    // Trailing indented line right below `d.endLine` before the next top-level declaration
    const nextDeclStart = idx + 1 < nonCtors.length ? nonCtors[idx + 1].startLine : analysis.rawLines.length + 1;
    if (line1 > d.endLine && line1 < nextDeclStart) {
      const cl = analysis.cleanLines[line1 - 1] || '';
      const raw = analysis.rawLines[line1 - 1] || '';
      if (countVisualIndent(raw) > 0 || (cl.trim() === '' && line1 === d.endLine + 1)) {
        return {
          ...d,
          endLine: Math.max(d.endLine, line1),
          endOffset: analysis.lineStarts[line1 - 1] + raw.length,
        };
      }
    }
  }
  return null;
}

/**
 * Computes the indentation-bounded scope `[scopeStart, scopeEnd)` for a tactic or case-arm binding
 * inside `decl`, accurately isolating sibling `| pat =>` arms and `·` subgoal bullets.
 */
function computeBlockScopeEnd(analysis, decl, startLine1, anchorIndent, kind) {
  const maxLine = Math.min(analysis.cleanLines.length, decl.endLine);
  for (let ln = startLine1 + 1; ln <= maxLine; ln++) {
    const cl = analysis.cleanLines[ln - 1];
    const trimmed = cl.trim();
    if (!trimmed) continue;
    const ind = countVisualIndent(cl);
    if (kind === 'arm') {
      // Another `|` arm at `<= anchorIndent`, or any dedented construct `< anchorIndent`
      if (trimmed.startsWith('|') && ind <= anchorIndent) {
        return analysis.lineStarts[ln - 1] - 1;
      }
      if (!trimmed.startsWith('|') && ind < anchorIndent) {
        return analysis.lineStarts[ln - 1] - 1;
      }
    } else {
      // Tactic inside a `·` bullet or indented subproof: stops when a sibling `·` or `|` appears at `< anchorIndent`
      if ((trimmed.startsWith('·') || trimmed.startsWith('|')) && ind < anchorIndent) {
        return analysis.lineStarts[ln - 1] - 1;
      }
      if (ind < anchorIndent && ln > startLine1) {
        return analysis.lineStarts[ln - 1] - 1;
      }
    }
  }
  return decl.endOffset;
}

/**
 * Collects all local variable / hypothesis bindings inside `decl` with exact scope intervals
 * `[scopeStart, scopeEnd)`, merging header binders, tactic bindings, case-arm pattern variables,
 * and kernel-elaborated `DerivationNode` hypotheses.
 */
function collectDeclarationLocalBindings(analysis, decl, knownCtorOrDeclNames = new Set()) {
  if (!decl) return [];
  const bindings = [];
  const reserved = analysis.profile.vocabulary?.reservedWords || new Set();
  const tactics = analysis.profile.vocabulary?.tactics || new Set();

  const pushBinding = ({ name, type = '', defToken = null, scopeStart, scopeEnd, source = 'lexical' }) => {
    if (!name || name === '_' || name.includes('✝') || name.includes('_hyg')) return;
    if (reserved.has(name)) return;
    bindings.push({
      name,
      type,
      defToken,
      scopeStart,
      scopeEnd,
      source,
    });
  };

  // 1. Declaration header binders: scope spans the entire declaration
  for (const b of decl.binders || []) {
    pushBinding({
      name: b.name,
      type: b.type || '',
      defToken: { text: b.name, start: b.start, end: b.end },
      scopeStart: decl.startOffset,
      scopeEnd: decl.endOffset,
      source: 'binder',
    });
  }

  // 2. Body lines: `intro`, `intros`, `have`, `let`, `suffices`, `obtain`, `rcases`, `fun`, `| arm =>`
  const maxLine = Math.min(analysis.cleanLines.length, decl.endLine);
  for (let ln = decl.declKeywordLine; ln <= maxLine; ln++) {
    const cl = analysis.cleanLines[ln - 1];
    const trimmed = cl.trim();
    if (!trimmed) continue;
    const lineStart = analysis.lineStarts[ln - 1];
    const lineToks = analysis.tokensByLine.get(ln) || [];
    if (!lineToks.length) continue;

    // Strip leading `· ` bullet to determine actual tactic indent
    let rawIndent = countVisualIndent(cl);
    const bulletMatch = /^(\s*·\s+)/.exec(cl);
    const tacticIndent = bulletMatch ? bulletMatch[1].length : rawIndent;

    // Case / induction / match pattern arm: `| ctor v1 v2 =>`
    let tacticScanMinOffset = 0;
    if (trimmed.startsWith('|') && cl.includes('=>')) {
      const arrowIdx = cl.indexOf('=>');
      const arrowAbs = lineStart + arrowIdx;
      tacticScanMinOffset = arrowAbs + 2;
      const armScopeEnd = computeBlockScopeEnd(analysis, decl, ln, rawIndent, 'arm');
      const armToks = lineToks.filter((t) => t.end <= arrowAbs);
      // Skip the first constructor/branch tag chain right after `|`
      const firstChainEnd = armToks.length > 0 ? armToks[0].chainEnd : 0;
      for (const tok of armToks) {
        if (tok.end <= firstChainEnd) continue;
        if (tok.prevRawChar === '.' || tok.nextRawChar === '.') continue;
        if (knownCtorOrDeclNames.has(tok.text) || tactics.has(tok.text)) continue;
        pushBinding({
          name: tok.text,
          type: '',
          defToken: tok,
          scopeStart: lineStart,
          scopeEnd: armScopeEnd,
          source: 'arm',
        });
      }
      // Continue inspecting RHS of `=>` on the same line (e.g. `| inl hp => intro hq`)
    }

    for (let ti = 0; ti < lineToks.length; ti++) {
      const tok = lineToks[ti];
      if (tok.start < tacticScanMinOffset) continue;
      if (tok.prevRawChar === '.') continue;

      // `intro x y` / `intros x y`
      if (tok.text === 'intro' || tok.text === 'intros') {
        const scopeEnd = computeBlockScopeEnd(analysis, decl, ln, tacticIndent, 'tactic');
        for (let k = ti + 1; k < lineToks.length; k++) {
          const arg = lineToks[k];
          if (arg.prevRawChar === '.') continue;
          if (reserved.has(arg.text) || tactics.has(arg.text)) break;
          pushBinding({
            name: arg.text,
            type: '',
            defToken: arg,
            scopeStart: tok.start,
            scopeEnd,
            source: 'intro',
          });
        }
        break;
      }

      // `have h : T :=` / `let x : T :=` / `suffices h : T`
      if (tok.text === 'have' || tok.text === 'let' || tok.text === 'suffices') {
        const nameTok = lineToks[ti + 1];
        if (nameTok && nameTok.prevRawChar !== '.' && !reserved.has(nameTok.text)) {
          const scopeEnd = computeBlockScopeEnd(analysis, decl, ln, tacticIndent, 'tactic');
          const afterName = cl.slice(nameTok.end - lineStart);
          let inferredType = '';
          const typeMatch = /^\s*:\s*(.+?)(?::=|\bby\b|\bfrom\b|$)/.exec(afterName);
          if (typeMatch) {
            inferredType = typeMatch[1].trim().replace(/\s+/g, ' ');
          }
          pushBinding({
            name: nameTok.text,
            type: inferredType,
            defToken: nameTok,
            scopeStart: tok.start,
            scopeEnd,
            source: tok.text,
          });
        }
      }

      // `obtain ⟨a, b⟩ :=`
      if (tok.text === 'obtain') {
        const assignIdx = cl.indexOf(':=', tok.end - lineStart);
        const stopAbs = assignIdx >= 0 ? lineStart + assignIdx : lineStart + cl.length;
        const scopeEnd = computeBlockScopeEnd(analysis, decl, ln, tacticIndent, 'tactic');
        for (let k = ti + 1; k < lineToks.length && lineToks[k].end <= stopAbs; k++) {
          const pat = lineToks[k];
          if (pat.text === 'rfl' || pat.prevRawChar === '.' || knownCtorOrDeclNames.has(pat.text)) continue;
          pushBinding({
            name: pat.text,
            type: '',
            defToken: pat,
            scopeStart: tok.start,
            scopeEnd,
            source: 'obtain',
          });
        }
      }

      // `fun x y =>`
      if (tok.text === 'fun') {
        const arrowIdx = cl.indexOf('=>', tok.end - lineStart);
        const stopAbs = arrowIdx >= 0 ? lineStart + arrowIdx : lineStart + cl.length;
        const scopeEnd = computeBlockScopeEnd(analysis, decl, ln, tacticIndent, 'tactic');
        for (let k = ti + 1; k < lineToks.length && lineToks[k].end <= stopAbs; k++) {
          const p = lineToks[k];
          if (p.prevRawChar === '.') continue;
          const prevSlice = cl.slice(tok.end - lineStart, p.start - lineStart);
          if (prevSlice.includes(':')) continue;
          pushBinding({
            name: p.text,
            type: '',
            defToken: p,
            scopeStart: tok.start,
            scopeEnd,
            source: 'fun',
          });
        }
      }
    }
  }

  return bindings;
}

export function findBestElaboratedNodeForLine(forest, decl, line1) {
  if (!forest || !Array.isArray(forest.trees) || !forest.trees.length) return null;
  let tree = null;
  if (decl?.treeId) {
    tree = forest.trees.find((t) => t.id === decl.treeId) || null;
  }
  if (!tree && decl?.qualifiedName) {
    tree = forest.trees.find(
      (t) => t.qualifiedName === decl.qualifiedName || t.name === decl.qualifiedName,
    ) || null;
  }
  if (!tree && decl?.shortName) {
    tree = forest.trees.find(
      (t) => shortIdentName(t.name) === decl.shortName || t.name === decl.qualifiedName,
    ) || null;
  }
  if (!tree) {
    tree = forest.trees.find((t) => line1 >= (t.startLine || 1) && line1 <= (t.endLine || 1) + 2) || null;
  }
  if (!tree || !Array.isArray(tree.nodes) || !tree.nodes.length) return null;

  let exact = null;
  let nearestBefore = null;
  let bestLine = -1;
  for (const n of tree.nodes) {
    if (n.sourceLine === line1) {
      exact = n;
      break;
    }
    if (n.sourceLine > 0 && n.sourceLine <= line1 && n.sourceLine >= bestLine) {
      bestLine = n.sourceLine;
      nearestBefore = n;
    }
  }
  if (exact) return exact;
  if (nearestBefore) return nearestBefore;
  return tree.nodes.find((n) => n.id === tree.rootId) || tree.nodes[0] || null;
}

function stripOuterParensLoose(s) {
  let out = String(s || '').replace(/\s+/g, ' ').trim();
  while (out.startsWith('(') && out.endsWith(')')) {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < out.length - 1; i++) {
      const ch = out[i];
      if (ch === '(') depth++;
      else if (ch === ')') {
        depth--;
        if (depth === 0) {
          wrapsAll = false;
          break;
        }
      }
    }
    if (!wrapsAll || depth !== 1) break;
    out = out.slice(1, -1).trim();
  }
  return out;
}

function findTopLevelOpLoose(clean, ops, { last = false } = {}) {
  let depth = 0;
  let found = null;
  for (let i = 0; i < clean.length; i++) {
    const ch = clean[i];
    if (ch === '(' || ch === '{' || ch === '[' || ch === '⟨') depth++;
    else if ((ch === ')' || ch === '}' || ch === ']' || ch === '⟩') && depth > 0) depth--;
    else if (depth === 0) {
      for (const op of ops) {
        if (clean.startsWith(op, i)) {
          const hit = { index: i, op };
          if (!last) return hit;
          found = hit;
          i += op.length - 1;
          break;
        }
      }
    }
  }
  return found;
}

function hasTopLevelOpLoose(s, ops) {
  return Boolean(findTopLevelOpLoose(stripOuterParensLoose(s), ops));
}

function peelForallLoose(s) {
  let work = stripOuterParensLoose(s);
  while (work.startsWith('∀')) {
    const comma = findTopLevelOpLoose(work, [',']);
    if (!comma) break;
    work = stripOuterParensLoose(work.slice(comma.index + 1));
  }
  return work;
}

function isNegOrNeTailLoose(s) {
  const clean = stripOuterParensLoose(s);
  if (!clean || clean.startsWith('∃') || clean.startsWith('∀')) return false;
  if (hasTopLevelOpLoose(clean, ['↔', '<->', '→', '->', '∨', '\\/', '∧', '/\\'])) return false;
  if (clean.startsWith('¬') || /^Not\s+/.test(clean)) return true;
  return hasTopLevelOpLoose(clean, ['≠', '!=']);
}

function conclusionMatchesGoal(typeOrStmt, goalStr) {
  if (!typeOrStmt || !goalStr) return { exact: false, conclusion: false };
  const normGoal = stripOuterParensLoose(goalStr);
  const normType = stripOuterParensLoose(typeOrStmt);
  if (!normGoal || !normType) return { exact: false, conclusion: false };
  if (normType === normGoal) return { exact: true, conclusion: true };

  // Peel top-level `∀` binders and `→` arrows (respecting looser `↔` / `∃`)
  let work = peelForallLoose(normType);
  while (!work.startsWith('∃') && !hasTopLevelOpLoose(work, ['↔', '<->'])) {
    const arrow = findTopLevelOpLoose(work, ['→', '->'], { last: true });
    if (!arrow) break;
    work = peelForallLoose(work.slice(arrow.index + arrow.op.length));
  }
  const tail = stripOuterParensLoose(work);
  if (tail && (tail === normGoal || tail.split(/\s+/)[0] === normGoal.split(/\s+/)[0])) {
    return { exact: false, conclusion: true };
  }
  if ((normGoal === 'False' || normGoal === '⊥') && isNegOrNeTailLoose(tail)) {
    return { exact: false, conclusion: true };
  }
  return { exact: false, conclusion: false };
}

function buildKnownDeclNameSet(analysis, importedAnalyses = [], forest = null) {
  const names = new Set();
  for (const d of analysis.declarations) {
    if (d.shortName) names.add(d.shortName);
  }
  for (const impA of importedAnalyses) {
    for (const d of impA.declarations) {
      if (!d.isPrivate && d.shortName) names.add(d.shortName);
    }
  }
  for (const ext of forest?.externalTheorems || []) {
    if (ext.shortName) names.add(ext.shortName);
    if (ext.name) names.add(shortIdentName(ext.name));
  }
  return names;
}

function scoreCandidateMatch(candidateLabel, query) {
  if (!query) return 50;
  if (candidateLabel === query) return 110;
  if (candidateLabel.startsWith(query)) return 100;
  const lowerCand = candidateLabel.toLowerCase();
  const lowerQuery = query.toLowerCase();
  if (lowerCand === lowerQuery) return 95;
  if (lowerCand.startsWith(lowerQuery)) return 88;

  // Snake_case / camelCase boundary match (e.g. `lem_dn` -> `lem_double_neg`)
  const parts = candidateLabel.split(/[_.]/).filter(Boolean);
  if (parts.length > 1) {
    const initials = parts.map((p) => p[0].toLowerCase()).join('');
    if (initials.startsWith(lowerQuery)) return 76;
    if (parts.some((p) => p.toLowerCase().startsWith(lowerQuery))) return 72;
  }

  const subIdx = lowerCand.indexOf(lowerQuery);
  if (subIdx >= 0) return Math.max(40, 65 - subIdx);
  return 0;
}

/**
 * Computes context-aware completions for `caretOffset` in `source` with zero server round-trips.
 */
export function computeCompletions({
  source,
  caretOffset,
  filePath = 'Main.lean',
  profile = null,
  forest = null,
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
  manual = false,
}) {
  const text = String(source || '');
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const caret = Math.max(0, Math.min(text.length, caretOffset ?? 0));

  // Defer exclusively to backslash math input (`\to`, `\forall`, `\{{`, ...) whenever active before caret
  const recentBefore = text.slice(Math.max(0, caret - 18), caret);
  if (activeProfile.enableAbbreviations && MATH_ABBREV_PREFIX_RE.test(recentBefore)) {
    return null;
  }

  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);
  if (isOffsetInsideInertSpan(analysis.inertSpans, caret)) {
    return null;
  }

  const caretLine = offsetToLine(analysis.lineStarts, caret);
  const lineStart = analysis.lineStarts[caretLine - 1];
  const lineBeforeCaret = text.slice(lineStart, caret);

  // 1. Check `import ...` module completion context
  const importHeaderMatch = activeProfile.id === 'rocq'
    ? /^\s*(?:From\s+[A-Za-z0-9_.]+\s+)?Require(?:\s+(?:Import|Export))?\s+([A-Za-z0-9_.]*)$/.exec(lineBeforeCaret)
    : /^\s*(?:prelude\s+)?(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(?:[A-Za-z0-9_.]+\s+)*([A-Za-z0-9_.]*)$/.exec(lineBeforeCaret);

  if (importHeaderMatch && workspaceFiles && workspaceFiles.size > 0) {
    const modPrefix = importHeaderMatch[1] || '';
    const replaceStart = caret - modPrefix.length;
    const selfMod = analysis.moduleName;
    const existingMods = new Set(
      activeProfile.parseImports(text, new Set(workspaceFiles.keys())).map((it) => it.moduleName),
    );
    const items = [];
    for (const siblingPath of workspaceFiles.keys()) {
      if (siblingPath === filePath) continue;
      const sibProf = resolveLanguageProfile({ filename: siblingPath });
      if (sibProf.id !== activeProfile.id) continue;
      const modName = sibProf.pathToModuleName ? sibProf.pathToModuleName(siblingPath) : '';
      if (!modName || modName === selfMod || existingMods.has(modName)) continue;
      const mScore = scoreCandidateMatch(modName, modPrefix);
      if (modPrefix && mScore <= 0) continue;
      items.push({
        label: modName,
        insertText: modName,
        kind: 'mod',
        detail: siblingPath,
        recommended: false,
        score: mScore + 200,
      });
    }
    items.sort((a, b) => (b.score - a.score) || a.label.localeCompare(b.label));
    if (!items.length) return null;
    return {
      replaceStart,
      replaceEnd: caret,
      prefix: modPrefix,
      contextKind: 'import',
      items: items.slice(0, MAX_COMPLETION_ITEMS),
    };
  }

  // Extract identifier prefix immediately preceding caret
  const isIdentPart = activeProfile.isIdentPart;
  const isIdentStart = activeProfile.isIdentStart;
  let prefixStart = caret;
  while (prefixStart > lineStart && isIdentPart(text[prefixStart - 1])) {
    prefixStart--;
  }
  if (prefixStart < caret && !isIdentStart(text[prefixStart])) {
    return null;
  }
  const prefix = text.slice(prefixStart, caret);

  // Do not pop up completions while typing the name of a brand-new declaration (`theorem my_new_name|`)
  const beforePrefixTrimmed = text.slice(lineStart, prefixStart).trim();
  const declWords = activeProfile.vocabulary?.declStarters || new Set();
  const beforeWords = beforePrefixTrimmed.split(/\s+/).filter(Boolean);
  const lastWordBeforePrefix = beforeWords[beforeWords.length - 1] || '';
  if (declWords.has(lastWordBeforePrefix) && text[prefixStart - 1] !== '.') {
    return null;
  }

  // 1b. Qualified dot-completion (`Namespace.` or `InductiveType.ctor`) across current & imported workspace files
  if (prefixStart > lineStart && text[prefixStart - 1] === '.') {
    let qEnd = prefixStart - 1;
    let qStart = qEnd;
    while (
      qStart > lineStart &&
      (isIdentPart(text[qStart - 1]) || text[qStart - 1] === '.')
    ) {
      qStart--;
    }
    const rawQual = text.slice(qStart, qEnd).replace(/^\.+|\.+$/g, '');
    if (rawQual && isIdentStart(rawQual[0])) {
      const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
      const dotItems = new Map();
      const addDotItem = (item) => {
        const prev = dotItems.get(item.insertText);
        if (!prev || item.score > prev.score) dotItems.set(item.insertText, item);
      };
      for (const srcA of [analysis, ...importedAnalyses]) {
        const isSelf = srcA.filePath === filePath;
        for (const d of srcA.declarations) {
          if ((!isSelf && d.isPrivate) || !d.shortName) continue;
          if (!isQualifierCompatibleWithDecl(rawQual, d)) continue;
          const mScore = prefix ? scoreCandidateMatch(d.shortName, prefix) : 60;
          if (prefix && mScore <= 0) continue;
          addDotItem({
            label: d.shortName,
            insertText: d.shortName,
            kind: d.category || 'def',
            detail: d.statement || d.declKind,
            recommended: false,
            score: mScore + (isSelf ? 260 : 240),
          });
        }
        // Also suggest nested child namespace segments (e.g. `Foo.` -> `Bar` when `Foo.Bar` exists)
        for (const lm of srcA.scopeLandmarks || []) {
          if (lm.category !== 'ns' || !lm.qualifiedName) continue;
          const prefixDot = `${rawQual}.`;
          if (!lm.qualifiedName.startsWith(prefixDot)) continue;
          const nextSeg = lm.qualifiedName.slice(prefixDot.length).split('.')[0];
          if (!nextSeg) continue;
          const mScore = prefix ? scoreCandidateMatch(nextSeg, prefix) : 50;
          if (prefix && mScore <= 0) continue;
          addDotItem({
            label: nextSeg,
            insertText: nextSeg,
            kind: 'mod',
            detail: `namespace ${rawQual}.${nextSeg}`,
            recommended: false,
            score: mScore + 210,
          });
        }
      }
      const sortedDot = [...dotItems.values()].sort(
        (a, b) => (b.score - a.score) || a.label.localeCompare(b.label),
      );
      if (sortedDot.length > 0) {
        return {
          replaceStart: prefixStart,
          replaceEnd: caret,
          prefix,
          contextKind: 'dot',
          items: sortedDot.slice(0, MAX_COMPLETION_ITEMS),
        };
      }
    }
  }

  // Detect proof tactic argument context before `prefixStart`
  const beforePrefixOnLine = text.slice(lineStart, prefixStart);
  const tacticArgMatch = TACTIC_ARG_CONTEXT_RE.exec(beforePrefixOnLine);
  const rwBracketMatch = REWRITE_BRACKET_CONTEXT_RE.exec(beforePrefixOnLine);
  const assignTermMatch = ASSIGN_TERM_CONTEXT_RE.exec(beforePrefixOnLine);
  const tacticVerb = tacticArgMatch ? tacticArgMatch[1] : (rwBracketMatch ? rwBracketMatch[1] : '');
  const isImmediateArgContext = Boolean(tacticArgMatch || rwBracketMatch || assignTermMatch);

  // Trigger threshold: manual (`Ctrl+Space`), immediate tactic/import arg context, or >= 2 identifier chars
  if (!manual && !isImmediateArgContext && prefix.length < 2) {
    return null;
  }

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownCtorOrDeclNames = buildKnownDeclNameSet(analysis, importedAnalyses, forest);

  const enclosingDecl = findEnclosingDeclaration(analysis, caretLine);
  const elabNode = enclosingDecl ? findBestElaboratedNodeForLine(forest, enclosingDecl, caretLine) : null;
  const activeGoal = elabNode?.goal || enclosingDecl?.statement || '';

  const candidates = new Map();
  const upsertCandidate = (cand) => {
    if (!cand.label) return;
    const key = cand.key || `${cand.kind}:${cand.insertText}`;
    const existing = candidates.get(key);
    if (!existing || cand.score > existing.score) {
      candidates.set(key, cand);
    }
  };

  // 2. Local Sequent Context Γ (elaborated node hypotheses + live lexical bindings in enclosing block)
  const localMap = new Map();
  if (elabNode && Array.isArray(elabNode.hypotheses)) {
    for (const h of elabNode.hypotheses) {
      if (!h.name || h.name.includes('✝') || h.name.includes('_hyg')) continue;
      localMap.set(h.name, { name: h.name, type: h.type || '', isNew: Boolean(h.isNew) });
    }
  }
  if (enclosingDecl) {
    const lexLocals = collectDeclarationLocalBindings(analysis, enclosingDecl, knownCtorOrDeclNames);
    for (const lb of lexLocals) {
      if (caret >= lb.scopeStart && caret <= lb.scopeEnd + 2) {
        const prev = localMap.get(lb.name);
        if (!prev) {
          localMap.set(lb.name, { name: lb.name, type: lb.type || '', isNew: false });
        } else if (!prev.type && lb.type) {
          prev.type = lb.type;
        }
      }
    }
  }

  const knownInductiveNames = new Set(['False', 'And', 'Or', 'Exists', 'Nat', 'Bool', 'List', 'Option', 'Sum', 'Prod']);
  for (const srcAnalysis of [analysis, ...importedAnalyses]) {
    for (const d of srcAnalysis?.declarations || []) {
      if (d.category === 'ind' && d.shortName) {
        knownInductiveNames.add(d.shortName);
      }
      if (d.category === 'ind' && d.qualifiedName) {
        knownInductiveNames.add(d.qualifiedName);
      }
    }
  }
  const hasInductiveHead = (typeStr) => {
    if (!typeStr) return false;
    const clean = stripOuterParensLoose(typeStr);
    if (!clean || clean.startsWith('∀')) return false;
    if (clean.startsWith('∃')) return true;
    if (hasTopLevelOpLoose(clean, ['↔', '<->'])) return true;
    if (hasTopLevelOpLoose(clean, ['→', '->'])) return false;
    if (hasTopLevelOpLoose(clean, ['∨', '\\/', '∧', '/\\'])) return true;
    if (clean.startsWith('¬') || /^Not\s+/.test(clean) || hasTopLevelOpLoose(clean, ['≠', '!='])) return false;
    if (clean === '⊥' || clean === 'ℕ') return true;
    const headTok = clean.split(/[^A-Za-z0-9_'.α-ωΑ-Ω₀-₉ₐ-ₜ⁰-⁹]+/)[0];
    return Boolean(headTok && knownInductiveNames.has(headTok));
  };

  for (const hyp of localMap.values()) {
    const mScore = scoreCandidateMatch(hyp.name, prefix);
    if (prefix && mScore <= 0) continue;
    const goalFit = conclusionMatchesGoal(hyp.type, activeGoal);
    let boost = 320;
    let recommended = false;
    if (tacticVerb === 'exact' && goalFit.exact) {
      boost += 120;
      recommended = true;
    } else if ((tacticVerb === 'apply' || tacticVerb === 'eapply' || tacticVerb === 'refine') && goalFit.conclusion) {
      boost += 110;
      recommended = true;
    } else if ((tacticVerb === 'cases' || tacticVerb === 'induction' || tacticVerb === 'destruct') && hasInductiveHead(hyp.type)) {
      boost += 85;
      recommended = true;
    } else if (rwBracketMatch && /[=↔]/.test(hyp.type)) {
      boost += 95;
      recommended = true;
    } else if (goalFit.exact) {
      boost += 45;
    }
    if (hyp.isNew) boost += 10;

    upsertCandidate({
      key: `id:${hyp.name}`,
      label: hyp.name,
      insertText: hyp.name,
      kind: 'hyp',
      detail: hyp.type ? `: ${hyp.type}` : 'local',
      recommended,
      score: mScore + boost,
    });
  }

  // 3. Open-goal recommended kernel RuleActions when typing a tactic at the start of a proof line
  const isAtLineTacticStart = /^\s*(?:·\s+|\|\s*[^=]+=>\s*)?$/.test(beforePrefixOnLine);
  if (isAtLineTacticStart && elabNode?.status === 'open' && Array.isArray(elabNode.actions)) {
    for (const act of elabNode.actions) {
      if (!act.tactic || act.needsInput) continue;
      const mScore = scoreCandidateMatch(act.tactic, prefix);
      if (prefix && mScore <= 0) continue;
      upsertCandidate({
        key: `act:${act.tactic}`,
        label: act.tactic,
        insertText: act.tactic,
        kind: 'act',
        detail: act.ruleSymbol ? `${act.ruleSymbol} · goal step` : (act.label || 'goal step'),
        recommended: Boolean(act.recommended),
        score: mScore + (act.recommended ? 360 : 290),
      });
    }
  }

  // 4. Same-file declarations & constructors (enriched with elaborated ProofForest statements)
  const treeStmtByName = new Map();
  for (const t of forest?.trees || []) {
    if (t.name && t.statement) {
      treeStmtByName.set(shortIdentName(t.name), t.statement);
    }
  }

  for (const d of analysis.declarations) {
    if (!d.shortName) continue;
    if (enclosingDecl && d.shortName === enclosingDecl.shortName && d.declKind === 'theorem') {
      // Avoid suggesting the non-inductive theorem currently being proved to itself unless recursive def
      continue;
    }
    const mScore = scoreCandidateMatch(d.shortName, prefix);
    if (prefix && mScore <= 0) continue;
    const stmt = treeStmtByName.get(d.shortName) || d.statement || d.declKind;
    const goalFit = conclusionMatchesGoal(stmt, activeGoal);
    let boost = 230;
    let recommended = false;
    if ((tacticVerb === 'apply' || tacticVerb === 'exact' || tacticVerb === 'refine') && goalFit.conclusion) {
      boost += 95;
      recommended = true;
    } else if (rwBracketMatch && /[=↔]/.test(stmt)) {
      boost += 75;
    }
    upsertCandidate({
      key: `id:${d.shortName}`,
      label: d.shortName,
      insertText: d.shortName,
      kind: d.category || 'thm',
      detail: stmt,
      recommended,
      score: mScore + boost,
    });
  }

  // 5. Imported workspace declarations & externalTheorems
  const extStmtByName = new Map();
  for (const ext of forest?.externalTheorems || []) {
    const sName = ext.shortName || shortIdentName(ext.name);
    if (sName) extStmtByName.set(sName, ext);
  }

  for (const impA of importedAnalyses) {
    for (const d of impA.declarations) {
      if (d.isPrivate || !d.shortName) continue;
      const mScore = scoreCandidateMatch(d.shortName, prefix);
      if (prefix && mScore <= 0) continue;
      const extMeta = extStmtByName.get(d.shortName);
      const stmt = extMeta?.statement || d.statement || d.declKind;
      const shortMod = shortIdentName(impA.moduleName);
      const goalFit = conclusionMatchesGoal(stmt, activeGoal);
      let boost = 205;
      let recommended = false;
      if ((tacticVerb === 'apply' || tacticVerb === 'exact' || tacticVerb === 'refine') && goalFit.conclusion) {
        boost += 90;
        recommended = true;
      }
      upsertCandidate({
        key: `id:${d.shortName}`,
        label: d.shortName,
        insertText: d.shortName,
        kind: d.category || 'thm',
        detail: shortMod ? `${shortMod} · ${stmt}` : stmt,
        recommended,
        score: mScore + boost,
      });
    }
  }

  // Also include any `forest.externalTheorems` when `workspaceFiles` wasn't populated
  for (const ext of forest?.externalTheorems || []) {
    const sName = ext.shortName || shortIdentName(ext.name);
    if (!sName || candidates.has(`id:${sName}`)) continue;
    const mScore = scoreCandidateMatch(sName, prefix);
    if (prefix && mScore <= 0) continue;
    const goalFit = conclusionMatchesGoal(ext.statement, activeGoal);
    const shortMod = shortIdentName(ext.module || '');
    upsertCandidate({
      key: `id:${sName}`,
      label: sName,
      insertText: sName,
      kind: 'thm',
      detail: shortMod && ext.statement ? `${shortMod} · ${ext.statement}` : (ext.statement || ext.module || 'imported'),
      recommended: Boolean((tacticVerb === 'apply' || tacticVerb === 'exact') && goalFit.conclusion),
      score: mScore + 205 + (goalFit.conclusion ? 80 : 0),
    });
  }

  // 6. Tactics, proof structure snippets, keywords, and types (primarily outside bare hypothesis-arg slots)
  const vocab = activeProfile.vocabulary;
  if (!isImmediateArgContext || prefix.length >= 2) {
    if (isAtLineTacticStart && activeProfile.id === 'lean4' && enclosingDecl) {
      const tacticCol = beforePrefixOnLine.replace(/\t/g, '  ').length;
      const lineIndent = ' '.repeat(tacticCol);
      for (const snip of LEAN4_SNIPPETS) {
        const mScore = scoreCandidateMatch(snip.trigger, prefix);
        if (prefix && mScore <= 0) continue;
        const built = snip.buildInsert(lineIndent);
        upsertCandidate({
          key: `snip:${snip.trigger}`,
          label: snip.label,
          insertText: built.insertText,
          selectOffsetStart: built.selectOffsetStart,
          selectOffsetEnd: built.selectOffsetEnd,
          kind: 'snip',
          detail: snip.detail,
          recommended: false,
          score: mScore + 185,
        });
      }
    }

    if (vocab) {
      for (const tac of vocab.tactics || []) {
        if (isImmediateArgContext && !tac.includes('.')) continue;
        const mScore = scoreCandidateMatch(tac, prefix);
        if (!prefix && !manual) continue;
        if (prefix && mScore <= 0) continue;
        upsertCandidate({
          key: `tac:${tac}`,
          label: tac,
          insertText: tac,
          kind: 'tac',
          detail: 'tactic',
          recommended: false,
          score: mScore + (enclosingDecl ? 175 : 110),
        });
      }

      for (const tp of vocab.types || []) {
        const mScore = scoreCandidateMatch(tp, prefix);
        if (!prefix || mScore <= 0) continue;
        upsertCandidate({
          key: `type:${tp}`,
          label: tp,
          insertText: tp,
          kind: 'type',
          detail: 'type',
          recommended: false,
          score: mScore + 145,
        });
      }

      for (const kw of vocab.keywords || []) {
        if (isImmediateArgContext) continue;
        const mScore = scoreCandidateMatch(kw, prefix);
        if (!prefix || mScore <= 0) continue;
        upsertCandidate({
          key: `kw:${kw}`,
          label: kw,
          insertText: kw,
          kind: 'kw',
          detail: 'keyword',
          recommended: false,
          score: mScore + (enclosingDecl ? 120 : 165),
        });
      }

      for (const hole of vocab.holes || []) {
        if (isImmediateArgContext) continue;
        const mScore = scoreCandidateMatch(hole, prefix);
        if (!prefix || mScore <= 0) continue;
        upsertCandidate({
          key: `hole:${hole}`,
          label: hole,
          insertText: hole,
          kind: 'tac',
          detail: 'open goal',
          recommended: false,
          score: mScore + 140,
        });
      }
    }
  }

  const sorted = [...candidates.values()].sort(
    (a, b) => (b.score - a.score) || a.label.localeCompare(b.label),
  );
  if (!sorted.length) return null;

  // Auto-dismiss when the sole remaining candidate is already typed verbatim
  if (
    !manual &&
    prefix.length > 0 &&
    sorted.length === 1 &&
    sorted[0].insertText === prefix &&
    typeof sorted[0].selectOffsetStart !== 'number'
  ) {
    return null;
  }

  return {
    replaceStart: prefixStart,
    replaceEnd: caret,
    prefix,
    contextKind: isImmediateArgContext ? 'arg' : 'general',
    items: sorted.slice(0, MAX_COMPLETION_ITEMS),
  };
}

function findIdentTokenAtCaret(analysis, caretOffset) {
  const caret = Math.max(0, caretOffset ?? 0);
  if (isOffsetInsideInertSpan(analysis.inertSpans, caret)) return null;

  // Binary search in `identTokens` for token containing `caret` or immediately left of `caret`
  const toks = analysis.identTokens;
  let lo = 0;
  let hi = toks.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const t = toks[mid];
    if (caret < t.start) {
      hi = mid - 1;
    } else if (caret > t.end) {
      lo = mid + 1;
    } else {
      return t;
    }
  }
  return null;
}

function isQualifierCompatibleWithDecl(qualifierPrefix, declSym) {
  if (!qualifierPrefix) return true;
  const cleanQual = String(qualifierPrefix).replace(/^\.+|\.+$/g, '');
  if (!cleanQual) return true;
  const qParts = cleanQual.split('.').filter(Boolean);
  if (!qParts.length) return true;

  // Multi-segment qualifier (e.g. `Foo.Bar` for `Foo.Bar.baz` or `Module.Type` for `ctor`):
  // require contiguous suffix match against the declaration's namespace / module / parentType prefix.
  const declPrefixes = [];
  if (declSym.qualifiedName && declSym.qualifiedName.includes('.')) {
    declPrefixes.push(declSym.qualifiedName.slice(0, declSym.qualifiedName.lastIndexOf('.')));
  }
  if (declSym.parentType) {
    declPrefixes.push(declSym.parentType);
    if (declSym.moduleName) declPrefixes.push(`${declSym.moduleName}.${declSym.parentType}`);
  }
  if (declSym.moduleName) {
    declPrefixes.push(declSym.moduleName);
  }
  for (const dp of declPrefixes) {
    if (dp === cleanQual || dp.endsWith(`.${cleanQual}`)) {
      return true;
    }
  }
  if (qParts.length > 1) {
    return false;
  }

  const tailQual = qParts[0];
  const allowedChain = [];
  if (declSym.moduleName) allowedChain.push(...declSym.moduleName.split('.'));
  if (declSym.qualifiedName && declSym.qualifiedName.includes('.')) {
    const q = declSym.qualifiedName.split('.');
    allowedChain.push(...q.slice(0, -1));
  }
  if (declSym.parentType) allowedChain.push(declSym.parentType);
  return allowedChain.includes(tailQual);
}

function scoreDeclVisibilityAtLine(fileAnalysis, line1, d) {
  const curNs = fileAnalysis.nsByLine?.[line1] || '';
  const activeOpens = fileAnalysis.openByLine?.[line1] || [];
  const qn = d.qualifiedName || d.shortName;
  if (curNs && qn === `${curNs}.${d.shortName}`) return 100;
  if (curNs && curNs.includes('.')) {
    const parts = curNs.split('.');
    for (let len = parts.length - 1; len >= 1; len--) {
      if (qn === `${parts.slice(0, len).join('.')}.${d.shortName}`) return 90;
    }
  }
  for (const opNs of activeOpens) {
    if (qn === `${opNs}.${d.shortName}` || qn.endsWith(`.${opNs}.${d.shortName}`)) {
      return 85;
    }
  }
  if (qn === d.shortName) return 70;
  return 10;
}

function collectDeclReferencesInFile(fileAnalysis, declSym, knownCtorOrDeclNames) {
  const ranges = [];
  const targetShort = declSym.shortName;
  if (!targetShort) return ranges;

  const isSameDecl = (d) =>
    d.filePath === declSym.filePath &&
    d.startLine === declSym.startLine &&
    (d.qualifiedName || d.shortName) === (declSym.qualifiedName || declSym.shortName);

  const competingSameFileDecls = fileAnalysis.declarations.filter(
    (d) => d.shortName === targetShort && !isSameDecl(d),
  );

  // Precompute local shadowing ranges per declaration in `fileAnalysis`
  const shadowIntervals = [];
  for (const d of fileAnalysis.declarations) {
    if (d.category === 'ctor') continue;
    const locals = collectDeclarationLocalBindings(fileAnalysis, d, knownCtorOrDeclNames);
    for (const lb of locals) {
      if (lb.name === targetShort) {
        shadowIntervals.push({ start: lb.scopeStart, end: lb.scopeEnd });
      }
    }
  }

  const isShadowed = (offset) =>
    shadowIntervals.some((iv) => offset >= iv.start && offset <= iv.end);

  // Skip `import ...` header lines so module names in `import Foo` are never mistaken for symbol refs
  const importHeaderSpans = fileAnalysis.profile.parseImports(fileAnalysis.source, null);
  const isInsideImportHeader = (offset) =>
    importHeaderSpans.some((imp) => offset >= imp.startOffset && offset <= imp.endOffset);

  const declHasNamespace =
    declSym.category !== 'ctor' &&
    Boolean(declSym.qualifiedName && declSym.qualifiedName !== declSym.shortName);

  for (const tok of fileAnalysis.identTokens) {
    if (tok.text !== targetShort) continue;
    if (isInsideImportHeader(tok.start)) continue;

    // Exact defining name token in the defining file
    if (
      fileAnalysis.filePath === declSym.filePath &&
      declSym.nameToken &&
      tok.start === declSym.nameToken.start &&
      tok.end === declSym.nameToken.end
    ) {
      ranges.push({ start: tok.start, end: tok.end, line: tok.line, isDefinition: true });
      continue;
    }

    // Never match the defining header token of a different declaration with the same `shortName`
    if (
      competingSameFileDecls.some(
        (od) => od.nameToken && tok.start === od.nameToken.start && tok.end === od.nameToken.end,
      )
    ) {
      continue;
    }

    if (tok.prevRawChar === '.') {
      if (!tok.isChainTail) continue;
      if (!isQualifierCompatibleWithDecl(tok.qualifierPrefix, declSym)) continue;
      ranges.push({ start: tok.start, end: tok.end, line: tok.line, isDefinition: false });
      continue;
    }

    if (isShadowed(tok.start)) continue;

    const targetVis = scoreDeclVisibilityAtLine(fileAnalysis, tok.line, declSym);
    if (declHasNamespace && targetVis < 70) {
      // `declSym` is inside a namespace that is neither enclosing nor `open`ed on `tok.line`
      continue;
    }
    if (
      competingSameFileDecls.some(
        (od) => scoreDeclVisibilityAtLine(fileAnalysis, tok.line, od) > targetVis,
      )
    ) {
      continue;
    }
    ranges.push({ start: tok.start, end: tok.end, line: tok.line, isDefinition: false });
  }

  return ranges;
}

/**
 * Shared scope & declaration resolver used by both `planSymbolRename` and `collectCaretOccurrences`
 * so occurrence highlights and symbol renames obey identical shadowing and qualifier rules.
 */
function resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownCtorOrDeclNames) {
  const enclosingDecl = findEnclosingDeclaration(analysis, tok.line);
  if (enclosingDecl && tok.prevRawChar !== '.') {
    const onOwnDeclHeader =
      enclosingDecl.nameToken &&
      tok.start === enclosingDecl.nameToken.start &&
      tok.end === enclosingDecl.nameToken.end;

    if (!onOwnDeclHeader) {
      const locals = collectDeclarationLocalBindings(analysis, enclosingDecl, knownCtorOrDeclNames);
      let bestLocal = null;
      for (const lb of locals) {
        if (lb.name === tok.text && tok.start >= lb.scopeStart && tok.start <= lb.scopeEnd) {
          if (!bestLocal || (lb.scopeEnd - lb.scopeStart) <= (bestLocal.scopeEnd - bestLocal.scopeStart)) {
            bestLocal = lb;
          }
        }
      }
      if (bestLocal) {
        const localRanges = [];
        for (const candTok of analysis.identTokens) {
          if (candTok.start < bestLocal.scopeStart || candTok.end > bestLocal.scopeEnd) continue;
          if (candTok.text !== bestLocal.name || candTok.prevRawChar === '.') continue;
          localRanges.push({ start: candTok.start, end: candTok.end, line: candTok.line });
        }
        return { kind: 'local', enclosingDecl, locals, bestLocal, localRanges };
      }
    }
  }

  const curNs = analysis.nsByLine?.[tok.line] || '';
  const activeOpens = analysis.openByLine?.[tok.line] || [];

  const pickBestDecl = (declList, qualifier = '') => {
    let best = null;
    let bestRank = -1;
    for (const d of declList) {
      if (d.shortName !== tok.text) continue;
      if (qualifier && !isQualifierCompatibleWithDecl(qualifier, d)) continue;
      let rank = 10;
      const qn = d.qualifiedName || d.shortName;
      if (qualifier) {
        const cleanQ = qualifier.replace(/^\.+|\.+$/g, '');
        if (qn === `${cleanQ}.${d.shortName}`) rank = 100;
        else if (curNs && qn === `${curNs}.${cleanQ}.${d.shortName}`) rank = 95;
        else if (qn.endsWith(`.${cleanQ}.${d.shortName}`)) rank = 85;
        else if (d.parentType === cleanQ) rank = 80;
        else rank = 50;
      } else {
        if (curNs && qn === `${curNs}.${d.shortName}`) {
          rank = 100;
        } else if (curNs && curNs.includes('.')) {
          // Check parent namespace prefixes of `curNs` (e.g. `A.B` can see `A.foo`)
          const parts = curNs.split('.');
          for (let len = parts.length - 1; len >= 1; len--) {
            if (qn === `${parts.slice(0, len).join('.')}.${d.shortName}`) {
              rank = Math.max(rank, 90);
              break;
            }
          }
        }
        if (rank < 85 && activeOpens.length > 0) {
          for (const opNs of activeOpens) {
            if (qn === `${opNs}.${d.shortName}` || qn.endsWith(`.${opNs}.${d.shortName}`)) {
              rank = 85;
              break;
            }
          }
        }
        if (rank < 70 && qn === d.shortName) {
          rank = 70;
        }
      }
      if (rank > bestRank) {
        bestRank = rank;
        best = d;
      }
    }
    return best;
  };

  let targetDecl = null;
  if (tok.prevRawChar === '.') {
    targetDecl =
      pickBestDecl(analysis.declarations, tok.qualifierPrefix) ||
      pickBestDecl(
        importedAnalyses.flatMap((a) => a.declarations.filter((d) => !d.isPrivate)),
        tok.qualifierPrefix,
      );
  } else {
    targetDecl =
      pickBestDecl(analysis.declarations, '') ||
      pickBestDecl(
        importedAnalyses.flatMap((a) => a.declarations.filter((d) => !d.isPrivate)),
        '',
      );
  }

  if (targetDecl) {
    return { kind: 'decl', enclosingDecl, targetDecl };
  }
  return { kind: 'unbound', enclosingDecl };
}

/**
 * Resolves the symbol under `caretOffset` and plans either a block-scoped local rename
 * or a declaration rename across the defining file and any importing workspace files.
 */
export function planSymbolRename({
  source,
  caretOffset,
  filePath = 'Main.lean',
  profile = null,
  forest = null,
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
}) {
  const text = String(source || '');
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);
  const tok = findIdentTokenAtCaret(analysis, caretOffset);

  if (!tok) {
    return { canRename: false, reason: 'Place the cursor on a hypothesis or theorem identifier to rename.' };
  }

  const vocab = activeProfile.vocabulary;
  if (vocab?.reservedWords?.has(tok.text) || vocab?.holes?.has(tok.text) || tok.text === '_') {
    return { canRename: false, reason: `Cannot rename reserved keyword '${tok.text}'.` };
  }

  // Prevent renaming `import ModuleName` paths via symbol rename (file rename lives in Files explorer)
  const imports = activeProfile.parseImports(text, workspaceFiles ? new Set(workspaceFiles.keys()) : null);
  if (imports.some((imp) => tok.start >= imp.startOffset && tok.end <= imp.endOffset)) {
    return { canRename: false, reason: 'Use the Files explorer to rename module files.' };
  }

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownCtorOrDeclNames = buildKnownDeclNameSet(analysis, importedAnalyses, forest);
  const resolved = resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownCtorOrDeclNames);

  // 1. Locally bound hypothesis / binder / arm pattern variable
  if (resolved.kind === 'local') {
    const { enclosingDecl, locals, bestLocal, localRanges } = resolved;
    const existingNamesInDecl = new Set(locals.map((l) => l.name));
    const elabNode = findBestElaboratedNodeForLine(forest, enclosingDecl, tok.line);
    for (const h of elabNode?.hypotheses || []) {
      if (h.name && !h.name.includes('✝')) existingNamesInDecl.add(h.name);
    }

    return {
      canRename: true,
      scopeKind: 'local',
      badge: 'LOCAL',
      oldName: bestLocal.name,
      enclosingDeclName: enclosingDecl.shortName || enclosingDecl.declKind,
      definingFilePath: filePath,
      declCategory: 'local',
      isTheoremTree: false,
      activeTokenRange: { start: tok.start, end: tok.end },
      existingNamesInScope: existingNamesInDecl,
      primaryFileEdit: {
        filePath,
        source: text,
        ranges: localRanges,
      },
      crossFileEdits: [],
      profile: activeProfile,
    };
  }

  // 2. Declaration or constructor in the current file or an imported workspace file
  if (resolved.kind === 'decl') {
    const { targetDecl } = resolved;
    const defAnalysis = targetDecl.filePath === filePath
      ? analysis
      : symbolIndex.getFileAnalysis(
          targetDecl.filePath,
          typeof workspaceFiles?.get(targetDecl.filePath) === 'string'
            ? workspaceFiles.get(targetDecl.filePath)
            : (workspaceFiles?.get(targetDecl.filePath)?.source ?? ''),
        );

    const defRanges = collectDeclReferencesInFile(defAnalysis, targetDecl, knownCtorOrDeclNames);
    const importingAnalyses = !targetDecl.isPrivate
      ? symbolIndex.getImportingAnalyses(targetDecl.filePath, filePath, text, workspaceFiles)
      : [];

    const allFileMatches = [];
    if (defRanges.length > 0) {
      allFileMatches.push({
        filePath: defAnalysis.filePath,
        source: defAnalysis.source,
        ranges: defRanges,
        isDefiningFile: true,
      });
    }
    for (const impA of importingAnalyses) {
      const refs = collectDeclReferencesInFile(impA, targetDecl, knownCtorOrDeclNames);
      if (refs.length > 0) {
        allFileMatches.push({
          filePath: impA.filePath,
          source: impA.source,
          ranges: refs,
          isDefiningFile: false,
        });
      }
    }

    const primaryFileEdit = allFileMatches.find((m) => m.filePath === filePath) || {
      filePath,
      source: text,
      ranges: [],
      isDefiningFile: targetDecl.filePath === filePath,
    };
    const crossFileEdits = allFileMatches.filter((m) => m.filePath !== filePath);

    const existingDeclNames = new Set(knownCtorOrDeclNames);
    for (const d of defAnalysis.declarations) {
      if (d.shortName) existingDeclNames.add(d.shortName);
    }

    const badgeMap = { thm: 'THEOREM', def: 'DEF', ind: 'TYPE', ctor: 'CTOR', axm: 'AXIOM' };
    const isTheoremTree =
      targetDecl.category === 'thm' ||
      Boolean(forest?.trees?.some((t) => shortIdentName(t.name) === targetDecl.shortName));

    return {
      canRename: true,
      scopeKind: 'decl',
      badge: badgeMap[targetDecl.category] || 'DECL',
      oldName: targetDecl.shortName,
      oldQualifiedName: targetDecl.qualifiedName || targetDecl.shortName,
      enclosingDeclName: '',
      definingFilePath: targetDecl.filePath,
      declLine: targetDecl.declKeywordLine || targetDecl.startLine || 0,
      declCategory: targetDecl.category,
      isTheoremTree,
      activeTokenRange: { start: tok.start, end: tok.end },
      existingNamesInScope: existingDeclNames,
      primaryFileEdit,
      crossFileEdits,
      profile: activeProfile,
    };
  }

  // 3. Built-in tactics or standard library types/constants cannot be renamed
  if (vocab?.tactics?.has(tok.text) || vocab?.types?.has(tok.text) || tok.prevRawChar === '.') {
    return {
      canRename: false,
      reason: `Cannot rename built-in or external library symbol '${tok.fullChain || tok.text}'.`,
    };
  }

  // 4. Unbound identifier inside a theorem body currently being drafted -> local rename within enclosing decl
  const { enclosingDecl } = resolved;
  if (enclosingDecl) {
    const localRanges = analysis.identTokens
      .filter(
        (t) =>
          t.start >= enclosingDecl.startOffset &&
          t.end <= enclosingDecl.endOffset &&
          t.text === tok.text &&
          t.prevRawChar !== '.',
      )
      .map((t) => ({ start: t.start, end: t.end, line: t.line }));

    return {
      canRename: true,
      scopeKind: 'local',
      badge: 'LOCAL',
      oldName: tok.text,
      enclosingDeclName: enclosingDecl.shortName || enclosingDecl.declKind,
      definingFilePath: filePath,
      declCategory: 'local',
      isTheoremTree: false,
      activeTokenRange: { start: tok.start, end: tok.end },
      existingNamesInScope: new Set(),
      primaryFileEdit: {
        filePath,
        source: text,
        ranges: localRanges,
      },
      crossFileEdits: [],
      profile: activeProfile,
    };
  }

  return {
    canRename: false,
    reason: `Symbol '${tok.text}' is not defined in this workspace.`,
  };
}

/**
 * Validates a candidate new identifier for a planned rename.
 */
export function validateRenameTarget(plan, rawNewName) {
  const nextName = String(rawNewName || '').trim();
  if (!plan?.canRename) {
    return { valid: false, error: plan?.reason || 'Symbol cannot be renamed.' };
  }
  if (!nextName) {
    return { valid: false, error: 'Enter a non-empty identifier.' };
  }
  if (nextName === plan.oldName) {
    return { valid: false, unchanged: true, error: '' };
  }
  const prof = plan.profile || resolveLanguageProfile({});
  if (!prof.isValidIdentifier(nextName)) {
    if (prof.vocabulary?.reservedWords?.has(nextName)) {
      return { valid: false, error: `'${nextName}' is a reserved ${prof.displayName} keyword.` };
    }
    return { valid: false, error: `Enter a valid ${prof.displayName} identifier.` };
  }
  if (plan.existingNamesInScope?.has(nextName)) {
    return {
      valid: false,
      warning: `'${nextName}' already exists in scope and may shadow an existing symbol.`,
      allowWithWarning: true,
    };
  }
  return { valid: true, warning: '', error: '' };
}

/**
 * Applies non-overlapping sorted range replacements to `source`, returning both the full updated string
 * and a minimal single-span `{ replaceStart, replaceEnd, insertText, nextCaretOffset }` suitable for
 * atomic single-step Undo in `<textarea>` via `replaceControlRangeUndoable`.
 */
function applyRangesReplacement(source, ranges, newName, originalCaretOffset = 0) {
  const sorted = [...(ranges || [])].sort((a, b) => a.start - b.start);
  if (sorted.length === 0) {
    return {
      nextSource: source,
      changed: false,
      replaceStart: originalCaretOffset,
      replaceEnd: originalCaretOffset,
      insertText: '',
      nextCaretOffset: originalCaretOffset,
    };
  }

  const firstStart = sorted[0].start;
  const lastEnd = sorted[sorted.length - 1].end;
  let middle = '';
  let cursor = firstStart;
  let caretDelta = 0;

  for (const r of sorted) {
    if (r.start < cursor) continue; // Guard against accidental duplicate range
    middle += source.slice(cursor, r.start) + newName;
    const delta = newName.length - (r.end - r.start);
    if (r.end <= originalCaretOffset) {
      caretDelta += delta;
    } else if (originalCaretOffset >= r.start && originalCaretOffset <= r.end) {
      caretDelta += newName.length - (originalCaretOffset - r.start);
    }
    cursor = r.end;
  }

  const nextSource = source.slice(0, firstStart) + middle + source.slice(lastEnd);
  const nextCaretOffset = Math.max(0, Math.min(nextSource.length, originalCaretOffset + caretDelta));

  return {
    nextSource,
    changed: nextSource !== source,
    replaceStart: firstStart,
    replaceEnd: lastEnd,
    insertText: middle,
    nextCaretOffset,
    count: sorted.length,
  };
}

/**
 * Builds concrete per-file edits for a confirmed rename operation.
 */
export function buildRenameEdits(plan, rawNewName, { includeCrossFile = true, caretOffset = 0 } = {}) {
  const newName = String(rawNewName || '').trim();
  const activeRes = applyRangesReplacement(
    plan.primaryFileEdit.source,
    plan.primaryFileEdit.ranges,
    newName,
    caretOffset,
  );

  const fileEdits = [];
  if (activeRes.changed) {
    fileEdits.push({
      path: plan.primaryFileEdit.filePath,
      prevSource: plan.primaryFileEdit.source,
      source: activeRes.nextSource,
      count: activeRes.count,
      isActive: true,
      isDefiningFile: plan.definingFilePath === plan.primaryFileEdit.filePath,
    });
  }

  if (includeCrossFile && Array.isArray(plan.crossFileEdits)) {
    for (const cf of plan.crossFileEdits) {
      // If cross-file is the defining file and user unchecked cross-file, skip; when checked, include all
      const res = applyRangesReplacement(cf.source, cf.ranges, newName, 0);
      if (res.changed) {
        fileEdits.push({
          path: cf.filePath,
          prevSource: cf.source,
          source: res.nextSource,
          count: res.count,
          isActive: false,
          isDefiningFile: plan.definingFilePath === cf.filePath,
        });
      }
    }
  }

  const totalOccurrences = fileEdits.reduce((acc, f) => acc + (f.count || 0), 0);
  const newQualifiedName =
    plan.oldQualifiedName && plan.oldQualifiedName.includes('.')
      ? `${plan.oldQualifiedName.slice(0, plan.oldQualifiedName.lastIndexOf('.'))}.${newName}`
      : newName;

  return {
    oldName: plan.oldName,
    newName,
    oldQualifiedName: plan.oldQualifiedName || plan.oldName,
    newQualifiedName,
    scopeKind: plan.scopeKind,
    definingFilePath: plan.definingFilePath,
    declLine: plan.declLine || 0,
    isTheoremTree: plan.isTheoremTree,
    activeReplacement: activeRes,
    fileEdits,
    totalOccurrences,
  };
}

/**
 * Computes token-exact scope-aware occurrence ranges of the identifier under `caretOffset`
 * for zero-DOM `CSS.highlights` (`pf-syn-occurrence`).
 */
export function collectCaretOccurrences({
  source,
  caretOffset,
  selStart = caretOffset,
  selEnd = caretOffset,
  filePath = 'Main.lean',
  profile = null,
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
}) {
  const text = String(source || '');
  if (!text.length || text.length > MAX_OCCURRENCE_FILE_LENGTH) return [];
  if (selEnd - selStart > 64 || text.slice(selStart, selEnd).includes('\n')) return [];

  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);
  const tok = findIdentTokenAtCaret(analysis, caretOffset);
  if (!tok) return [];

  const vocab = activeProfile.vocabulary;
  if (vocab?.keywords?.has(tok.text) || vocab?.tactics?.has(tok.text) || vocab?.holes?.has(tok.text) || tok.text === '_') {
    return [];
  }

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownNames = buildKnownDeclNameSet(analysis, importedAnalyses, null);
  const resolved = resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownNames);

  if (resolved.kind === 'local') {
    const capped = resolved.localRanges.slice(0, MAX_OCCURRENCE_RANGES);
    return capped.length >= 2 ? capped : [];
  }

  if (resolved.kind === 'decl') {
    const refs = collectDeclReferencesInFile(analysis, resolved.targetDecl, knownNames).slice(0, MAX_OCCURRENCE_RANGES);
    return refs.length >= 2 ? refs : [];
  }

  // Unbound / external symbol occurrences inside the enclosing block or file
  const out = [];
  for (const cand of analysis.identTokens) {
    if (cand.text !== tok.text) continue;
    if (cand.prevRawChar === '.' && !cand.isChainTail) continue;
    if (tok.prevRawChar !== '.' && cand.prevRawChar === '.') continue;
    out.push({ start: cand.start, end: cand.end });
    if (out.length >= MAX_OCCURRENCE_RANGES) break;
  }
  return out.length >= 2 ? out : [];
}

/**
 * Smart bracket auto-closing, selection wrapping, and closing-bracket skip-over (`()`, `{}`, `[]`, `⟨⟩`).
 */
export function computeSmartBracketEdit(source, selStart, selEnd, typedKey, profile, symbolIndex = null, filePath = 'Main.lean') {
  const openClose = BRACKET_PAIRS.get(typedKey);
  const isClosing = CLOSING_BRACKETS.has(typedKey);
  if (!openClose && !isClosing) return null;

  const text = String(source || '');
  // Selection wrap: `P → Q` + `(` -> `(P → Q)` keeping `P → Q` selected
  if (openClose && selEnd > selStart) {
    const inner = text.slice(selStart, selEnd);
    return {
      replaceStart: selStart,
      replaceEnd: selEnd,
      insertText: `${typedKey}${inner}${openClose}`,
      selectionStart: selStart + typedKey.length,
      selectionEnd: selEnd + typedKey.length,
    };
  }

  if (selStart !== selEnd) return null;

  // Check if caret is inside a comment, string, or backslash abbreviation
  const beforeShort = text.slice(Math.max(0, selStart - 18), selStart);
  if (MATH_ABBREV_PREFIX_RE.test(beforeShort)) return null;

  const analysis = symbolIndex
    ? symbolIndex.getFileAnalysis(filePath, text, profile)
    : extractFileSymbols(text, filePath, profile);
  if (isOffsetInsideInertSpan(analysis.inertSpans, selStart)) return null;

  // Avoid auto-pairing `/-` or `(*` block-comment openers when user types `-` or `*` (handled natively),
  // or `{` right after `@[` etc.
  const nextCh = selStart < text.length ? text[selStart] : '';

  // Closing bracket skip-over: `(|)` + `)` -> `()|`
  if (isClosing) {
    if (nextCh === typedKey) {
      return {
        skipOnly: true,
        selectionStart: selStart + typedKey.length,
        selectionEnd: selStart + typedKey.length,
      };
    }
    return null;
  }

  // Opening bracket auto-close when followed by whitespace, EOL/EOF, or closing delimiter
  if (!nextCh || SAFE_AFTER_AUTO_CLOSE_RE.test(nextCh)) {
    return {
      replaceStart: selStart,
      replaceEnd: selEnd,
      insertText: `${typedKey}${openClose}`,
      selectionStart: selStart + typedKey.length,
      selectionEnd: selStart + typedKey.length,
    };
  }

  return null;
}

/**
 * Smart Backspace:
 * 1. Deletes both characters when inside an empty bracket pair `(|)`, `{|}`, `[|]`, `⟨|⟩`.
 * 2. Outdents 2-space soft-tab indentation together when the caret is in leading spaces on a line
 *    (snapping odd space counts cleanly to the nearest 2-space tab stop).
 */
export function computeSmartBackspaceEdit(source, selStart, selEnd, tabSize = 2) {
  if (selStart !== selEnd || selStart <= 0) return null;

  if (selStart < source.length) {
    const prevCh = source[selStart - 1];
    const nextCh = source[selStart];
    if (BRACKET_PAIRS.get(prevCh) === nextCh) {
      return {
        replaceStart: selStart - 1,
        replaceEnd: selStart + 1,
        insertText: '',
        selectionStart: selStart - 1,
        selectionEnd: selStart - 1,
      };
    }
  }

  const lineStart = source.lastIndexOf('\n', selStart - 1) + 1;
  const beforeOnLine = source.slice(lineStart, selStart);
  if (beforeOnLine.length >= 2 && /^ +$/.test(beforeOnLine)) {
    const step = beforeOnLine.length % tabSize || tabSize;
    if (step > 1) {
      const nextPos = selStart - step;
      return {
        replaceStart: nextPos,
        replaceEnd: selStart,
        insertText: '',
        selectionStart: nextPos,
        selectionEnd: nextPos,
      };
    }
  }

  return null;
}

/**
 * Smart `Enter` handling for Lean 4 / Rocq proof structures:
 * 1. Empty subgoal bullet (`  · `) or empty case arm (`  | `) -> strips empty marker & unindents cleanly.
 * 2. Empty bracket pair `(|)` -> expands into indented multi-line block.
 * 3. `cases/induction/match ... with` at EOL in Lean 4 -> inserts `\n${leading}  | `.
 * 4. Standard prover-aware auto-indent (`computeAutoIndent`).
 */
export function computeSmartEnterEdit(source, selStart, selEnd, profile) {
  const text = String(source || '');
  const activeProfile = profile || resolveLanguageProfile({});
  const lineStart = text.lastIndexOf('\n', Math.max(0, selStart - 1)) + 1;
  let lineEnd = text.indexOf('\n', selEnd);
  if (lineEnd === -1) lineEnd = text.length;

  const lineBefore = text.slice(lineStart, selStart);
  const lineAfter = text.slice(selEnd, lineEnd);
  const leading = (/^[ \t]*/.exec(lineBefore) || [''])[0];

  // 1. Clean exit on empty bullet (`  · `) or empty pattern arm (`  | `) when pressing Enter at EOL
  if (selStart === selEnd && lineAfter.trim() === '') {
    const emptyBullet = activeProfile.id === 'rocq'
      ? /^([ \t]*)[-+*][ \t]*$/.exec(lineBefore)
      : /^([ \t]*)(?:·|\|)[ \t]*$/.exec(lineBefore);
    if (emptyBullet) {
      const baseIndent = emptyBullet[1];
      return {
        replaceStart: lineStart,
        replaceEnd: lineEnd,
        insertText: baseIndent,
        selectionStart: lineStart + baseIndent.length,
        selectionEnd: lineStart + baseIndent.length,
      };
    }
  }

  // 2. Split empty bracket pair `(|)` / `{|}` / `[|]` across lines
  if (selStart === selEnd && selStart > 0 && selStart < text.length) {
    const prevCh = text[selStart - 1];
    const nextCh = text[selStart];
    if ((prevCh === '(' && nextCh === ')') || (prevCh === '{' && nextCh === '}') || (prevCh === '[' && nextCh === ']')) {
      const innerIndent = `${leading}  `;
      const insertText = `\n${innerIndent}\n${leading}`;
      const caretPos = selStart + 1 + innerIndent.length;
      return {
        replaceStart: selStart,
        replaceEnd: selEnd,
        insertText,
        selectionStart: caretPos,
        selectionEnd: caretPos,
      };
    }
  }

  // 3. `cases ... with` / `induction ... with` / `match ... with` -> start pattern arm `| `
  const codeBefore = activeProfile.lineComment
    ? lineBefore.replace(new RegExp(`${activeProfile.lineComment.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}.*$`), '').trimEnd()
    : lineBefore.trimEnd();

  if (
    activeProfile.id === 'lean4' &&
    lineAfter.trim() === '' &&
    /^\s*(?:cases|induction|match)\b.*\bwith$/.test(codeBefore)
  ) {
    const armPrefix = `\n${leading}  | `;
    return {
      replaceStart: selStart,
      replaceEnd: selEnd,
      insertText: armPrefix,
      selectionStart: selStart + armPrefix.length,
      selectionEnd: selStart + armPrefix.length,
    };
  }

  // 4. Standard prover auto-indent
  const indent = activeProfile.computeAutoIndent(lineBefore);
  if (indent.length > 0) {
    const insertText = `\n${indent}`;
    return {
      replaceStart: selStart,
      replaceEnd: selEnd,
      insertText,
      selectionStart: selStart + insertText.length,
      selectionEnd: selStart + insertText.length,
    };
  }

  return null;
}

// ============================================================================
// Multi-File Navigation, Search, References, Problems, Hover & Import Rename
// ============================================================================

const REVERSE_BRACKET_PAIRS = new Map([
  [')', '('],
  ['}', '{'],
  [']', '['],
  ['⟩', '⟨'],
]);

function findIdentTokenStrictlyContaining(analysis, offset) {
  if (offset < 0 || isOffsetInsideInertSpan(analysis.inertSpans, offset)) return null;
  const toks = analysis.identTokens;
  let lo = 0;
  let hi = toks.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const t = toks[mid];
    if (offset < t.start) {
      hi = mid - 1;
    } else if (offset >= t.end) {
      lo = mid + 1;
    } else {
      return t;
    }
  }
  return null;
}

/**
 * Finds the matching bracket pair `{ openOffset, closeOffset }` when `caretOffset` sits
 * adjacent to `(`, `)`, `{`, `}`, `[`, `]`, `⟨`, or `⟩` outside comments and string literals.
 */
export function findMatchingBracketOffsets(source, caretOffset, inertSpans = []) {
  const text = String(source || '');
  if (!text.length) return null;
  const caret = Math.max(0, Math.min(text.length, caretOffset ?? 0));

  let anchor = -1;
  if (
    caret < text.length &&
    (BRACKET_PAIRS.has(text[caret]) || REVERSE_BRACKET_PAIRS.has(text[caret])) &&
    !isOffsetInsideInertSpan(inertSpans, caret)
  ) {
    anchor = caret;
  } else if (
    caret > 0 &&
    (BRACKET_PAIRS.has(text[caret - 1]) || REVERSE_BRACKET_PAIRS.has(text[caret - 1])) &&
    !isOffsetInsideInertSpan(inertSpans, caret - 1)
  ) {
    anchor = caret - 1;
  }
  if (anchor < 0) return null;

  const ch = text[anchor];
  const MAX_SCAN_DISTANCE = 12_000;

  if (BRACKET_PAIRS.has(ch)) {
    const wantClose = BRACKET_PAIRS.get(ch);
    const limit = Math.min(text.length, anchor + MAX_SCAN_DISTANCE);
    let depth = 1;
    for (let i = anchor + 1; i < limit; i++) {
      const c = text[i];
      if (c !== ch && c !== wantClose) continue;
      if (isOffsetInsideInertSpan(inertSpans, i)) continue;
      if (c === ch) depth++;
      else {
        depth--;
        if (depth === 0) return { openOffset: anchor, closeOffset: i };
      }
    }
    return null;
  }

  const wantOpen = REVERSE_BRACKET_PAIRS.get(ch);
  const minPos = Math.max(0, anchor - MAX_SCAN_DISTANCE);
  let depth = 1;
  for (let i = anchor - 1; i >= minPos; i--) {
    const c = text[i];
    if (c !== ch && c !== wantOpen) continue;
    if (isOffsetInsideInertSpan(inertSpans, i)) continue;
    if (c === ch) depth++;
    else {
      depth--;
      if (depth === 0) return { openOffset: i, closeOffset: anchor };
    }
  }
  return null;
}

/**
 * Namespace-, `open`-, and local-scope-aware Go-to-Definition resolver across the active file
 * and imported workspace modules.
 */
export function resolveWorkspaceDefinition({
  source,
  offset,
  filePath = 'Main.lean',
  profile = null,
  forest = null,
  spans = [],
  externalTheorems = [],
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
}) {
  const text = String(source || '');
  if (!text.length) return null;
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);

  // 1. Check direct `import ModuleName` header jump
  const pathSet = workspaceFiles ? new Set(workspaceFiles.keys()) : null;
  const imports = activeProfile.parseImports(text, pathSet);
  for (const imp of imports) {
    if (imp.resolvedPath && offset >= imp.startOffset && offset <= imp.endOffset) {
      return {
        kind: 'import',
        name: imp.moduleName,
        filePath: imp.resolvedPath,
        treeId: '',
        startLine: 1,
        column: 1,
      };
    }
  }

  const tok = findIdentTokenAtCaret(analysis, offset);
  if (!tok) return null;

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownCtorOrDeclNames = buildKnownDeclNameSet(analysis, importedAnalyses, forest);
  const resolved = resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownCtorOrDeclNames);

  // 2. Scoped local binding (`have h`, `intro h`, header binder, case arm variable)
  if (resolved.kind === 'local' && resolved.bestLocal?.defToken) {
    const defTok = resolved.bestLocal.defToken;
    // If already standing on the binder's own defining token, don't self-jump silently
    if (offset >= defTok.start && offset <= defTok.end) {
      return null;
    }
    const defLine = defTok.line || offsetToLine(analysis.lineStarts, defTok.start);
    const defCol = defTok.start - analysis.lineStarts[Math.max(0, defLine - 1)] + 1;
    return {
      kind: 'local',
      name: resolved.bestLocal.name,
      filePath: '',
      treeId: '',
      startLine: defLine,
      column: Math.max(1, defCol),
    };
  }

  // 3. Workspace declaration / theorem / inductive / constructor (same-file or imported)
  if (resolved.kind === 'decl' && resolved.targetDecl) {
    const d = resolved.targetDecl;
    const isSameFile = d.filePath === filePath;
    let treeId = '';
    if (isSameFile) {
      const matchingSpan = spans.find(
        (sp) =>
          sp.startLine === d.startLine ||
          sp.name === d.qualifiedName ||
          matchesTheoremName(sp.name, d.shortName),
      );
      if (matchingSpan) treeId = matchingSpan.id;
    }
    const defTok = d.nameToken;
    const targetAnalysis = isSameFile
      ? analysis
      : importedAnalyses.find((a) => a.filePath === d.filePath);
    const startLine = d.declKeywordLine || d.startLine || 1;
    const col = defTok && targetAnalysis
      ? Math.max(1, defTok.start - (targetAnalysis.lineStarts[Math.max(0, (defTok.line || startLine) - 1)] || 0) + 1)
      : 1;
    return {
      kind: 'decl',
      name: d.qualifiedName || d.shortName,
      filePath: isSameFile ? '' : d.filePath,
      treeId,
      startLine,
      column: col,
    };
  }

  // 4. Fallback to kernel-provided `externalTheorems` / `spans` when `workspaceFiles` map is partial
  const rawChain = tok.fullChain || tok.text;
  for (const ext of externalTheorems || []) {
    if (
      ext.name === rawChain ||
      matchesTheoremName(ext.name, rawChain) ||
      (ext.shortName && ext.shortName === tok.text && tok.prevRawChar !== '.')
    ) {
      return {
        kind: 'decl',
        name: ext.name,
        filePath: ext.filePath,
        treeId: '',
        startLine: ext.startLine || 1,
        column: 1,
      };
    }
  }
  for (const sp of spans || []) {
    if (sp.name === rawChain || matchesTheoremName(sp.name, rawChain)) {
      return {
        kind: 'decl',
        name: sp.name,
        filePath: '',
        treeId: sp.id,
        startLine: sp.startLine || 1,
        column: 1,
      };
    }
  }

  return null;
}

/**
 * Collects all scoped references to the symbol under `caretOffset` (either local within the
 * enclosing proof block or declaration-wide across the defining file and importing files).
 */
export function collectSymbolReferences({
  source,
  caretOffset,
  filePath = 'Main.lean',
  profile = null,
  forest = null,
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
}) {
  const text = String(source || '');
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);
  const tok = findIdentTokenAtCaret(analysis, caretOffset);
  if (!tok) return { found: false, items: [] };

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownCtorOrDeclNames = buildKnownDeclNameSet(analysis, importedAnalyses, forest);
  const resolved = resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownCtorOrDeclNames);

  const buildItem = (fileA, rng, isDef = false) => {
    const line1 = rng.line || offsetToLine(fileA.lineStarts, rng.start);
    const lineStart = fileA.lineStarts[Math.max(0, line1 - 1)] || 0;
    const rawLine = fileA.rawLines[Math.max(0, line1 - 1)] || '';
    return {
      filePath: fileA.filePath,
      line: line1,
      column: Math.max(1, rng.start - lineStart + 1),
      startOffset: rng.start,
      endOffset: rng.end,
      lineText: rawLine.trim(),
      isDefinition: Boolean(isDef || rng.isDefinition),
    };
  };

  if (resolved.kind === 'local') {
    const defStart = resolved.bestLocal.defToken?.start ?? -1;
    const items = resolved.localRanges.map((r) =>
      buildItem(analysis, r, r.start === defStart),
    );
    return {
      found: true,
      scopeKind: 'local',
      badge: 'LOCAL',
      symbolName: resolved.bestLocal.name,
      qualifiedName: resolved.bestLocal.name,
      definingFilePath: filePath,
      items,
    };
  }

  if (resolved.kind === 'decl') {
    const { targetDecl } = resolved;
    const getSrc = (p) => {
      if (p === filePath) return text;
      const rec = workspaceFiles?.get(p);
      return typeof rec === 'string' ? rec : (rec?.source ?? '');
    };
    const defAnalysis = targetDecl.filePath === filePath
      ? analysis
      : symbolIndex.getFileAnalysis(targetDecl.filePath, getSrc(targetDecl.filePath));
    const importingAnalyses = !targetDecl.isPrivate
      ? symbolIndex.getImportingAnalyses(targetDecl.filePath, filePath, text, workspaceFiles)
      : [];

    const items = [];
    for (const r of collectDeclReferencesInFile(defAnalysis, targetDecl, knownCtorOrDeclNames)) {
      items.push(buildItem(defAnalysis, r, r.isDefinition));
    }
    for (const impA of importingAnalyses) {
      for (const r of collectDeclReferencesInFile(impA, targetDecl, knownCtorOrDeclNames)) {
        items.push(buildItem(impA, r, false));
      }
    }
    const badgeMap = { thm: 'THEOREM', def: 'DEF', ind: 'TYPE', ctor: 'CTOR', axm: 'AXIOM' };
    return {
      found: true,
      scopeKind: 'decl',
      badge: badgeMap[targetDecl.category] || 'DECL',
      symbolName: targetDecl.shortName,
      qualifiedName: targetDecl.qualifiedName || targetDecl.shortName,
      definingFilePath: targetDecl.filePath,
      items,
    };
  }

  return { found: false, items: [] };
}

/**
 * Merges kernel-elaborated proof `spans` with lexical `extractFileSymbols` declarations
 * (`def`, `inductive`, `structure`, `axiom`, `namespace`, `section`) for the file outline popover,
 * optionally filtered by `query`.
 */
export function collectOutlineItems({
  source,
  filePath = 'Main.lean',
  profile = null,
  spans = [],
  symbolIndex = new WorkspaceSymbolIndex(),
  query = '',
}) {
  const text = String(source || '');
  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);

  const spanByStartLine = new Map();
  const spanByShortName = new Map();
  for (const sp of spans || []) {
    spanByStartLine.set(sp.startLine, sp);
    if (sp.name) spanByShortName.set(shortIdentName(sp.name), sp);
  }

  const items = [];
  const claimedSpanIds = new Set();

  for (const lm of analysis.scopeLandmarks || []) {
    items.push({
      id: '',
      treeId: '',
      kind: lm.category, // 'ns' | 'sec'
      declKind: lm.declKind,
      name: lm.shortName,
      qualifiedName: lm.qualifiedName || lm.shortName,
      statement: '',
      tone: 'scope',
      startLine: lm.startLine,
      endLine: lm.endLine,
    });
  }

  for (const d of analysis.declarations) {
    if (d.category === 'ctor') continue;
    const matchedSpan =
      spanByStartLine.get(d.startLine) ||
      spanByStartLine.get(d.declKeywordLine) ||
      (d.shortName ? spanByShortName.get(d.shortName) : null) ||
      null;
    if (matchedSpan) claimedSpanIds.add(matchedSpan.id);

    const displayName = d.qualifiedName || d.shortName || matchedSpan?.name || d.declKind;
    items.push({
      id: matchedSpan ? matchedSpan.id : '',
      treeId: matchedSpan ? matchedSpan.id : '',
      kind: d.category || 'def',
      declKind: d.declKind,
      name: displayName,
      qualifiedName: displayName,
      statement: matchedSpan?.statement || d.statement || '',
      tone: matchedSpan ? matchedSpan.tone : 'decl',
      startLine: matchedSpan ? matchedSpan.startLine : d.startLine,
      endLine: matchedSpan ? matchedSpan.endLine : d.endLine,
    });
  }

  // Include any kernel spans not matched above (e.g. anonymous `example` blocks)
  for (const sp of spans || []) {
    if (claimedSpanIds.has(sp.id)) continue;
    items.push({
      id: sp.id,
      treeId: sp.id,
      kind: 'thm',
      declKind: sp.declKind || 'theorem',
      name: sp.name,
      qualifiedName: sp.name,
      statement: sp.statement || '',
      tone: sp.tone || 'idle',
      startLine: sp.startLine,
      endLine: sp.endLine,
    });
  }

  items.sort((a, b) => (a.startLine - b.startLine) || ((a.kind === 'ns' ? -1 : 0) - (b.kind === 'ns' ? -1 : 0)));

  const q = String(query || '').trim().toLowerCase();
  if (!q) return items;
  return items.filter(
    (it) =>
      it.name.toLowerCase().includes(q) ||
      it.declKind.toLowerCase().includes(q) ||
      (it.statement && it.statement.toLowerCase().includes(q)),
  );
}

/**
 * Fast in-file substring / whole-word search returning 1-based `{ start, end, line, column }` matches.
 */
export function findInText(
  source,
  query,
  { caseSensitive = false, wholeWord = false, maxMatches = 2_000, profile = null } = {},
) {
  const text = String(source || '');
  const needleRaw = String(query || '');
  if (!text.length || !needleRaw.length) return [];

  const haystack = caseSensitive ? text : text.toLowerCase();
  const needle = caseSensitive ? needleRaw : needleRaw.toLowerCase();
  const lineStarts = buildLineStartOffsets(text);
  const isWordChar = profile?.isIdentPart || ((ch) => /[A-Za-z0-9_'?!₀-₉ₐ-ₜ⁰-⁹α-ωΑ-Ω]/.test(ch));

  const matches = [];
  let pos = 0;
  while (pos <= haystack.length - needle.length && matches.length < maxMatches) {
    const idx = haystack.indexOf(needle, pos);
    if (idx < 0) break;
    const end = idx + needle.length;
    let ok = true;
    if (wholeWord) {
      if (idx > 0 && isWordChar(text[idx - 1])) ok = false;
      if (end < text.length && isWordChar(text[end])) ok = false;
    }
    if (ok) {
      const line = offsetToLine(lineStarts, idx);
      const col = idx - lineStarts[Math.max(0, line - 1)] + 1;
      matches.push({ start: idx, end, line, column: col });
      pos = Math.max(idx + 1, end);
    } else {
      pos = idx + 1;
    }
  }
  return matches;
}

/**
 * Searches across all workspace files in memory (`filesMap`), placing `activePath` first.
 */
export function searchWorkspaceText({
  filesMap,
  activePath = '',
  activeSource = null,
  query = '',
  caseSensitive = false,
  wholeWord = false,
  maxResults = 250,
}) {
  const needle = String(query || '');
  if (!filesMap || !needle.length) {
    return { totalMatches: 0, truncated: false, items: [] };
  }

  const paths = [...filesMap.keys()].sort((a, b) => {
    if (a === activePath) return -1;
    if (b === activePath) return 1;
    return a.localeCompare(b);
  });

  const items = [];
  let totalMatches = 0;
  let truncated = false;

  for (const filePath of paths) {
    const rec = filesMap.get(filePath);
    const src = filePath === activePath && typeof activeSource === 'string'
      ? activeSource
      : (typeof rec === 'string' ? rec : (rec?.source ?? ''));
    if (!src) continue;
    const prof = resolveLanguageProfile({ filename: filePath });
    const fileMatches = findInText(src, needle, {
      caseSensitive,
      wholeWord,
      maxMatches: maxResults + 50,
      profile: prof,
    });
    if (!fileMatches.length) continue;

    const rawLines = src.split('\n');
    for (const m of fileMatches) {
      totalMatches++;
      if (items.length >= maxResults) {
        truncated = true;
        continue;
      }
      const rawLine = rawLines[m.line - 1] || '';
      const leadTrim = rawLine.length - rawLine.trimStart().length;
      const trimmedLine = rawLine.trim();
      const relStart = Math.max(0, m.column - 1 - leadTrim);
      // Clip very long preview lines cleanly around the match
      const clipStart = relStart > 48 ? relStart - 24 : 0;
      const previewPrefix = clipStart > 0 ? '…' : '';
      const previewText = previewPrefix + trimmedLine.slice(clipStart, clipStart + 120);
      const previewMatchStart = previewPrefix.length + (relStart - clipStart);
      const previewMatchEnd = Math.min(previewText.length, previewMatchStart + (m.end - m.start));

      items.push({
        filePath,
        line: m.line,
        column: m.column,
        startOffset: m.start,
        endOffset: m.end,
        previewText,
        previewMatchStart,
        previewMatchEnd,
      });
    }
  }

  return { totalMatches, truncated, items };
}

/**
 * Lists and fuzzy/substring-filters declarations across all workspace files in memory.
 */
export function collectWorkspaceSymbols({
  filesMap,
  activePath = '',
  activeSource = null,
  activeForest = null,
  query = '',
  symbolIndex = new WorkspaceSymbolIndex(),
  maxResults = 250,
}) {
  if (!filesMap || filesMap.size === 0) return [];
  const q = String(query || '').trim();
  const qLower = q.toLowerCase();

  const paths = [...filesMap.keys()].sort((a, b) => {
    if (a === activePath) return -1;
    if (b === activePath) return 1;
    return a.localeCompare(b);
  });

  const candidates = [];
  for (const filePath of paths) {
    const rec = filesMap.get(filePath);
    const src = filePath === activePath && typeof activeSource === 'string'
      ? activeSource
      : (typeof rec === 'string' ? rec : (rec?.source ?? ''));
    const forest = filePath === activePath && activeForest
      ? activeForest
      : (typeof rec === 'object' && rec?.elaboratedSource === src ? rec.forest : null);

    const verdictByShort = new Map();
    for (const tr of forest?.trees || []) {
      if (tr.name) verdictByShort.set(shortIdentName(tr.name), tr.verdict || '');
    }

    const analysis = symbolIndex.getFileAnalysis(filePath, src);
    for (const d of analysis.declarations) {
      const dispName = d.qualifiedName || d.shortName || d.declKind;
      let score = filePath === activePath ? 20 : 0;
      if (q) {
        const sShort = scoreCandidateMatch(d.shortName || dispName, q);
        const sQual = d.qualifiedName ? scoreCandidateMatch(d.qualifiedName, q) : 0;
        const bestSym = Math.max(sShort, sQual);
        if (bestSym > 0) {
          score += bestSym + 100;
        } else if (d.statement && d.statement.toLowerCase().includes(qLower)) {
          score += 35;
        } else {
          continue;
        }
      }
      candidates.push({
        filePath,
        declKind: d.declKind,
        category: d.category || 'def',
        shortName: d.shortName || dispName,
        qualifiedName: dispName,
        statement: d.statement || '',
        verdict: verdictByShort.get(d.shortName) || '',
        startLine: d.declKeywordLine || d.startLine || 1,
        score,
      });
    }
  }

  if (q) {
    candidates.sort(
      (a, b) =>
        (b.score - a.score) ||
        a.filePath.localeCompare(b.filePath) ||
        (a.startLine - b.startLine),
    );
  }
  return candidates.slice(0, maxResults);
}

const IMPORTED_DIAG_RE = /^In imported ([^\s:]+):(\d+):\s*([\s\S]*)$/;

/**
 * Parses `In imported <filePath>:<line>: <message>` diagnostics emitted by the Lean extractor
 * so clicking them navigates directly to `<filePath>` at `<line>`.
 */
export function parseImportedDiagnosticTarget(message, workspacePathSet = null) {
  const m = IMPORTED_DIAG_RE.exec(String(message || '').trim());
  if (!m) return null;
  const rawPath = m[1];
  const line = Math.max(1, Number.parseInt(m[2], 10) || 1);
  const innerMessage = m[3] || '';
  if (workspacePathSet && workspacePathSet.size > 0 && !workspacePathSet.has(rawPath)) {
    return null;
  }
  return { filePath: rawPath, line, innerMessage };
}

const holeScanCache = new Map();
const MAX_HOLE_CACHE_ENTRIES = 256;

function getCachedLexicalHoles(filePath, source, profile) {
  const cached = holeScanCache.get(filePath);
  if (cached && cached.source === source && cached.profileId === profile.id) {
    return cached.holes;
  }
  const lineStarts = buildLineStartOffsets(source);
  const tokens = profile.tokenize(source);
  const holes = [];
  for (const tok of tokens) {
    if (tok.kind !== 'hole') continue;
    const line = offsetToLine(lineStarts, tok.start);
    const column = tok.start - lineStarts[Math.max(0, line - 1)] + 1;
    holes.push({
      line,
      column,
      token: source.slice(tok.start, tok.end),
    });
  }
  if (!holeScanCache.has(filePath) && holeScanCache.size >= MAX_HOLE_CACHE_ENTRIES) {
    const firstKey = holeScanCache.keys().next().value;
    if (firstKey !== undefined) holeScanCache.delete(firstKey);
  }
  holeScanCache.set(filePath, { source, profileId: profile.id, holes });
  return holes;
}

/**
 * Aggregates known kernel diagnostics (including cross-file `In imported X:line:` attributions)
 * and comment-safe open proof holes (`sorry` / `admit`) across all workspace files without
 * triggering background prover jobs.
 */
export function collectWorkspaceProblems({
  filesMap,
  activePath = '',
  activeSource = null,
  activeForest = null,
}) {
  const byFile = new Map();
  const items = [];
  if (!filesMap || filesMap.size === 0) {
    return { items, byFile, totalErrors: 0, totalWarnings: 0, totalHoles: 0 };
  }

  const pathSet = new Set(filesMap.keys());
  const ensureSummary = (p) => {
    let s = byFile.get(p);
    if (!s) {
      s = { errorCount: 0, warningCount: 0, holeCount: 0, elaborated: false };
      byFile.set(p, s);
    }
    return s;
  };

  const seenDiagKeys = new Set();
  const pushProblem = (item) => {
    const dedupKey = `${item.filePath}:${item.kind}:${item.line}:${item.column}:${item.message}`;
    if (seenDiagKeys.has(dedupKey)) return;
    seenDiagKeys.add(dedupKey);
    items.push(item);
    const summary = ensureSummary(item.filePath);
    if (item.kind === 'error') summary.errorCount++;
    else if (item.kind === 'warning') summary.warningCount++;
    else if (item.kind === 'hole') summary.holeCount++;
  };

  const paths = [...filesMap.keys()].sort((a, b) => {
    if (a === activePath) return -1;
    if (b === activePath) return 1;
    return a.localeCompare(b);
  });

  // Pass 1: Direct kernel diagnostics on elaborated files + cross-file `In imported` attributions
  for (const p of paths) {
    const rec = filesMap.get(p);
    const src = p === activePath && typeof activeSource === 'string'
      ? activeSource
      : (typeof rec === 'string' ? rec : (rec?.source ?? ''));
    const forest = p === activePath && activeForest
      ? activeForest
      : (typeof rec === 'object' && rec?.elaboratedSource === src ? rec.forest : null);

    const summary = ensureSummary(p);
    if (forest) {
      summary.elaborated = true;
      for (const d of forest.diagnostics || []) {
        const sev = d.severity === 'error' ? 'error' : (d.severity === 'warning' ? 'warning' : 'info');
        if (sev === 'info') continue;
        const impTarget = parseImportedDiagnosticTarget(d.message, pathSet);
        if (impTarget) {
          pushProblem({
            filePath: impTarget.filePath,
            kind: sev,
            line: impTarget.line,
            column: 1,
            message: impTarget.innerMessage || d.message,
            viaImporter: p,
          });
        } else {
          pushProblem({
            filePath: p,
            kind: sev,
            line: Math.max(1, d.line || 1),
            column: Math.max(1, d.column || 1),
            message: d.message || '',
          });
        }
      }
    }
  }

  // Pass 2: Fast comment/string-safe lexical open goals (`sorry` / `admit`) across all files
  for (const p of paths) {
    const rec = filesMap.get(p);
    const src = p === activePath && typeof activeSource === 'string'
      ? activeSource
      : (typeof rec === 'string' ? rec : (rec?.source ?? ''));
    const prof = resolveLanguageProfile({ filename: p });
    const holes = getCachedLexicalHoles(p, src, prof);
    for (const h of holes) {
      pushProblem({
        filePath: p,
        kind: 'hole',
        line: h.line,
        column: h.column,
        message: `Open proof goal (${h.token})`,
      });
    }
  }

  // Sort errors first, then warnings, then open holes, keeping active file first within ties
  const kindOrder = { error: 0, warning: 1, hole: 2 };
  items.sort((a, b) => {
    const ka = kindOrder[a.kind] ?? 3;
    const kb = kindOrder[b.kind] ?? 3;
    if (ka !== kb) return ka - kb;
    if (a.filePath !== b.filePath) {
      if (a.filePath === activePath) return -1;
      if (b.filePath === activePath) return 1;
      return a.filePath.localeCompare(b.filePath);
    }
    return (a.line - b.line) || (a.column - b.column);
  });

  let totalErrors = 0;
  let totalWarnings = 0;
  let totalHoles = 0;
  for (const s of byFile.values()) {
    totalErrors += s.errorCount;
    totalWarnings += s.warningCount;
    totalHoles += s.holeCount;
  }

  return { items, byFile, totalErrors, totalWarnings, totalHoles };
}

/**
 * Plans import-header updates across sibling workspace files when `oldPath` is renamed to `newPath`
 * (supporting both single-file renames and directory prefix renames across Lean 4, Rocq, and Isabelle).
 */
export function planFileRenameImportUpdates({
  oldPath,
  newPath,
  filesMap,
  activePath = '',
  activeSource = null,
}) {
  if (!oldPath || !newPath || oldPath === newPath || !filesMap || filesMap.size === 0) {
    return [];
  }

  // Build mapping of renamed source paths `prevRelPath -> nextRelPath` (handles both file & folder renames)
  const renamedPairs = [];
  const oldPrefix = `${oldPath.replace(/\/+$/, '')}/`;
  const newPrefix = `${newPath.replace(/\/+$/, '')}/`;

  if (filesMap.has(newPath) && !filesMap.has(oldPath)) {
    // Post-rename `filesMap` snapshot (where `oldPath` was already moved to `newPath`)
    renamedPairs.push({ prevPath: oldPath, nextPath: newPath });
  } else if (filesMap.has(oldPath)) {
    renamedPairs.push({ prevPath: oldPath, nextPath: newPath });
  } else {
    // Directory rename: match any entries currently under `newPrefix` (post-rename) or `oldPrefix` (pre-rename)
    for (const p of filesMap.keys()) {
      if (p.startsWith(newPrefix)) {
        const tail = p.slice(newPrefix.length);
        renamedPairs.push({ prevPath: `${oldPrefix}${tail}`, nextPath: p });
      } else if (p.startsWith(oldPrefix)) {
        const tail = p.slice(oldPrefix.length);
        renamedPairs.push({ prevPath: p, nextPath: `${newPrefix}${tail}` });
      }
    }
  }
  if (!renamedPairs.length) return [];

  // Virtual path set containing the `prevPath` entries so `parseImports` resolves them deterministically
  const virtualPrevPaths = new Set(filesMap.keys());
  for (const pair of renamedPairs) {
    virtualPrevPaths.add(pair.prevPath);
  }
  const renameMapByPrevPath = new Map(renamedPairs.map((pair) => [pair.prevPath, pair.nextPath]));
  const renamedDestSet = new Set(renamedPairs.map((pair) => pair.nextPath));

  const updates = [];
  for (const [filePath, rec] of filesMap.entries()) {
    const src = filePath === activePath && typeof activeSource === 'string'
      ? activeSource
      : (typeof rec === 'string' ? rec : (rec?.source ?? ''));
    if (!src) continue;
    const prof = resolveLanguageProfile({ filename: filePath });
    const imports = prof.parseImports(src, virtualPrevPaths);
    if (!imports.length) continue;

    const replacements = [];
    for (const imp of imports) {
      const matchedPrev =
        (imp.resolvedPath && renameMapByPrevPath.has(imp.resolvedPath) ? imp.resolvedPath : null) ||
        (imp.candidatePath && renameMapByPrevPath.has(imp.candidatePath) ? imp.candidatePath : null);
      if (!matchedPrev) continue;

      const destPath = renameMapByPrevPath.get(matchedPrev);
      if (!destPath || destPath === filePath) continue;
      const destProf = resolveLanguageProfile({ filename: destPath });
      if (destProf.id !== prof.id) continue;

      const rawTok = src.slice(imp.startOffset, imp.endOffset);
      const nextMod = prof.pathToModuleName(destPath);
      if (!nextMod) continue;

      let replacement = nextMod;
      if (prof.id === 'isabelle') {
        const wasQuoted = rawTok.startsWith('"') && rawTok.endsWith('"');
        const thyStem = destPath.replace(/\.thy$/i, '');
        const needsQuotes = wasQuoted || thyStem.includes('/');
        replacement = needsQuotes ? `"${thyStem}"` : thyStem;
      } else if (prof.id === 'rocq' && rawTok !== imp.moduleName) {
        // `From Dir Require Import Short.` where `rawTok` is `Short`
        const prevDir = matchedPrev.includes('/') ? matchedPrev.slice(0, matchedPrev.lastIndexOf('/')) : '';
        const nextDir = destPath.includes('/') ? destPath.slice(0, destPath.lastIndexOf('/')) : '';
        if (prevDir !== nextDir) continue;
        replacement = shortIdentName(nextMod);
      }

      if (replacement && replacement !== rawTok) {
        replacements.push({
          start: imp.startOffset,
          end: imp.endOffset,
          replacement,
        });
      }
    }

    if (!replacements.length) continue;
    replacements.sort((a, b) => b.start - a.start);
    let nextSource = src;
    for (const rep of replacements) {
      nextSource = nextSource.slice(0, rep.start) + rep.replacement + nextSource.slice(rep.end);
    }
    if (nextSource !== src) {
      // If `filesMap` was pre-rename and `filePath` itself was also renamed, emit under its post-rename path
      const emitPath = renameMapByPrevPath.has(filePath) && !renamedDestSet.has(filePath)
        ? renameMapByPrevPath.get(filePath)
        : filePath;
      updates.push({
        path: emitPath,
        prevSource: src,
        source: nextSource,
      });
    }
  }

  return updates;
}

/**
 * Resolves zero-server hover metadata at `offset` (strictly inside token/diagnostic bounds):
 * 1. Kernel diagnostics (`error` | `warning` | `info`) covering `offset`
 * 2. In-scope local hypothesis / binder / type parameter (`node.hypotheses`, `node.typeParams`, or lexical binder)
 * 3. Same-file or imported workspace declaration (`theorem`, `lemma`, `def`, `inductive`, constructor, `axiom`)
 */
export function resolveHoverAtOffset({
  source,
  offset,
  filePath = 'Main.lean',
  profile = null,
  forest = null,
  spans = [],
  externalTheorems = [],
  diagnostics = [],
  workspaceFiles = null,
  symbolIndex = new WorkspaceSymbolIndex(),
}) {
  const text = String(source || '');
  if (!text.length || offset < 0 || offset >= text.length) return null;

  const activeProfile = profile || resolveLanguageProfile({ filename: filePath });
  const analysis = symbolIndex.getFileAnalysis(filePath, text, activeProfile);
  const line = offsetToLine(analysis.lineStarts, offset);
  const lineStart = analysis.lineStarts[Math.max(0, line - 1)] || 0;
  const lineEnd = line < analysis.lineStarts.length ? analysis.lineStarts[line] - 1 : text.length;
  const col = offset - lineStart + 1;

  // 1. Diagnostics covering `offset`
  const matchedDiags = [];
  let diagAnchorRange = null;
  for (const d of diagnostics || forest?.diagnostics || []) {
    const dLine = Math.max(1, d.line || 1);
    const dCol = Math.max(1, d.column || 1);
    const dStart = Math.min(lineEnd, (analysis.lineStarts[Math.max(0, dLine - 1)] || 0) + dCol - 1);
    let dEnd = 0;
    if (d.endLine > 0 && d.endColumn > 0) {
      const eLineStart = analysis.lineStarts[Math.min(analysis.lineStarts.length - 1, d.endLine - 1)] || 0;
      dEnd = eLineStart + d.endColumn - 1;
    }
    if (dEnd <= dStart) {
      if (dLine !== line) continue;
      const rawLine = analysis.rawLines[dLine - 1] || '';
      const firstNonWs = rawLine.search(/\S/);
      const effStart = dCol - 1 >= rawLine.length && firstNonWs >= 0
        ? (analysis.lineStarts[dLine - 1] || 0) + firstNonWs
        : dStart;
      let p = effStart;
      const dLineEnd = (analysis.lineStarts[dLine - 1] || 0) + rawLine.length;
      while (p < dLineEnd && !/\s/.test(text[p])) p++;
      dEnd = p > effStart ? p : dLineEnd;
      if (offset >= effStart && offset < dEnd) {
        matchedDiags.push({ severity: d.severity || 'error', message: d.message || '', line: dLine, column: dCol });
        if (!diagAnchorRange) diagAnchorRange = { start: effStart, end: dEnd };
      }
    } else if (offset >= dStart && offset < dEnd) {
      matchedDiags.push({ severity: d.severity || 'error', message: d.message || '', line: dLine, column: dCol });
      if (!diagAnchorRange) diagAnchorRange = { start: dStart, end: dEnd };
    }
  }

  // 2. Check import module hover
  const pathSet = workspaceFiles ? new Set(workspaceFiles.keys()) : null;
  for (const imp of activeProfile.parseImports(text, pathSet)) {
    if (offset >= imp.startOffset && offset < imp.endOffset && imp.resolvedPath) {
      return {
        range: { start: imp.startOffset, end: imp.endOffset },
        diagnostics: matchedDiags,
        symbol: {
          badge: 'MODULE',
          name: imp.moduleName,
          signature: imp.resolvedPath,
          verdict: '',
          usedAxioms: [],
          originFile: imp.resolvedPath,
          defLine: 1,
        },
      };
    }
  }

  const tok = findIdentTokenStrictlyContaining(analysis, offset);
  if (!tok) {
    if (matchedDiags.length > 0) {
      return {
        range: diagAnchorRange || { start: offset, end: Math.min(lineEnd, offset + 1) },
        diagnostics: matchedDiags,
        symbol: null,
      };
    }
    return null;
  }

  const importedAnalyses = symbolIndex.getImportedAnalyses(filePath, text, workspaceFiles, activeProfile);
  const knownCtorOrDeclNames = buildKnownDeclNameSet(analysis, importedAnalyses, forest);
  const resolved = resolveScopedSymbolAtToken(analysis, tok, importedAnalyses, knownCtorOrDeclNames);
  const enclosingDecl = resolved.enclosingDecl || findEnclosingDeclaration(analysis, line);
  const elabNode = enclosingDecl ? findBestElaboratedNodeForLine(forest, enclosingDecl, line) : null;

  // 3. Local hypothesis / type parameter / lexical binder
  if (resolved.kind === 'local' || (elabNode && tok.prevRawChar !== '.')) {
    const hypFromNode =
      elabNode?.hypotheses?.find((h) => h.name === tok.text) ||
      elabNode?.typeParams?.find((h) => h.name === tok.text) ||
      null;
    if (resolved.kind === 'local' || hypFromNode) {
      const name = hypFromNode?.name || resolved.bestLocal?.name || tok.text;
      const typeStr = hypFromNode?.type || resolved.bestLocal?.type || '';
      const valStr = hypFromNode?.value ? ` := ${hypFromNode.value}` : '';
      return {
        range: { start: tok.start, end: tok.end },
        diagnostics: matchedDiags,
        symbol: {
          badge: 'HYP',
          name,
          signature: typeStr ? `${name} : ${typeStr}${valStr}` : `${name} (local binding)`,
          goal: elabNode?.goal || '',
          verdict: '',
          usedAxioms: [],
          originFile: '',
          defLine: resolved.bestLocal?.defToken?.line || 0,
        },
      };
    }
  }

  // 4. Workspace declaration / theorem / inductive / constructor
  if (resolved.kind === 'decl' && resolved.targetDecl) {
    const d = resolved.targetDecl;
    const isSameFile = d.filePath === filePath;
    let treeMeta = null;
    if (isSameFile && forest?.trees) {
      treeMeta =
        forest.trees.find(
          (t) =>
            t.startLine === d.startLine ||
            t.qualifiedName === d.qualifiedName ||
            shortIdentName(t.name) === d.shortName,
        ) || null;
    } else if (!isSameFile && forest?.importedTheorems) {
      treeMeta =
        forest.importedTheorems.find(
          (t) =>
            (t.originFile === d.filePath && shortIdentName(t.name) === d.shortName) ||
            t.qualifiedName === d.qualifiedName,
        ) || null;
    }
    const extMeta = !isSameFile
      ? (externalTheorems || forest?.externalTheorems || []).find(
          (e) => e.filePath === d.filePath && (e.shortName === d.shortName || shortIdentName(e.name) === d.shortName),
        )
      : null;

    const stmt = treeMeta?.statement || extMeta?.statement || d.statement || '';
    const dispName = treeMeta?.qualifiedName || d.qualifiedName || d.shortName;
    const binderPrefix = !treeMeta && d.binders?.length
      ? `${d.binders.map((b) => (b.type ? `(${b.name} : ${b.type})` : b.name)).join(' ')} `
      : '';
    const sig = stmt
      ? `${d.declKind} ${dispName} ${binderPrefix}: ${stmt}`.replace(/\s+/g, ' ').trim()
      : `${d.declKind} ${dispName}`;
    const badgeMap = { thm: 'THEOREM', def: 'DEF', ind: 'TYPE', ctor: 'CTOR', axm: 'AXIOM' };

    return {
      range: { start: tok.start, end: tok.end },
      diagnostics: matchedDiags,
      symbol: {
        badge: badgeMap[d.category] || d.declKind.toUpperCase(),
        name: dispName,
        signature: sig,
        verdict: treeMeta?.verdict || '',
        usedAxioms: Array.isArray(treeMeta?.usedAxioms) ? treeMeta.usedAxioms : [],
        originFile: isSameFile ? '' : d.filePath,
        defLine: d.declKeywordLine || d.startLine || 1,
      },
    };
  }

  // 5. Fallback to `forest.importedTheorems` / `externalTheorems` / `spans`
  const rawChain = tok.fullChain || tok.text;
  for (const impTr of forest?.importedTheorems || []) {
    if (matchesTheoremName(impTr.name, rawChain)) {
      return {
        range: { start: tok.start, end: tok.end },
        diagnostics: matchedDiags,
        symbol: {
          badge: (impTr.declKind || 'theorem').toUpperCase(),
          name: impTr.qualifiedName || impTr.name,
          signature: impTr.statement
            ? `${impTr.declKind || 'theorem'} ${impTr.name} : ${impTr.statement}`
            : `${impTr.declKind || 'theorem'} ${impTr.name}`,
          verdict: impTr.verdict || '',
          usedAxioms: Array.isArray(impTr.usedAxioms) ? impTr.usedAxioms : [],
          originFile: impTr.originFile || '',
          defLine: impTr.startLine || 1,
        },
      };
    }
  }

  if (matchedDiags.length > 0) {
    return {
      range: { start: tok.start, end: tok.end },
      diagnostics: matchedDiags,
      symbol: null,
    };
  }
  return null;
}
