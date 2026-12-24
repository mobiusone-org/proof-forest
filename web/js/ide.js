// Proof Forest — Zero-Dependency Lightweight IDE Engine for SourceStudio
// Provides fast O(N) comment/string-safe lexical scanning, block/branch-scoped local binding
// resolution, sequent-aware (Γ / φ) code completion, workspace-wide symbol rename planning,
// caret occurrence highlighting, and smart proof structure editing.

import {
  defaultIdentStart,
  resolveLanguageProfile,
  shortIdentName,
  pathToModuleName,
  scanInertToken,
  scanDottedIdentChain,
  MATH_ABBREV_PREFIX_RE,
} from './languages/index.js';

const MAX_COMPLETION_ITEMS = 12;
const MAX_OCCURRENCE_FILE_LENGTH = 150_000;
const MAX_OCCURRENCE_RANGES = 200;
const MAX_SYMBOL_CACHE_ENTRIES = 64;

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

  // Track namespace / Module scope by 1-based line
  const nsStack = [];
  const nsByLine = new Array(rawLines.length + 1).fill('');
  for (let idx = 0; idx < cleanLines.length; idx++) {
    nsByLine[idx + 1] = nsStack
      .filter((f) => f.kind === 'ns' && f.name)
      .map((f) => f.name)
      .join('.');
    const trimmed = cleanLines[idx].trim();
    if (!trimmed) continue;
    const fields = trimmed.split(/\s+/);
    const head = fields[0];
    if ((head === 'namespace' || head === 'Module') && fields[1]) {
      for (const seg of fields[1].replace(/\.$/, '').split('.')) {
        if (seg) nsStack.push({ kind: 'ns', name: seg });
      }
    } else if (head === 'section' || head === 'Section') {
      nsStack.push({ kind: 'sec', name: fields[1] || '' });
    } else if (head === 'end' || head === 'End') {
      if (!fields[1]) {
        if (nsStack.length > 0) nsStack.pop();
      } else {
        const segs = fields[1].replace(/\.$/, '').split('.').filter(Boolean);
        for (let k = 0; k < segs.length && nsStack.length > 0; k++) {
          nsStack.pop();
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
  const qParts = qualifierPrefix.split('.').filter(Boolean);
  if (!qParts.length) return true;
  const tailQual = qParts[qParts.length - 1];

  const allowedChain = [];
  if (declSym.moduleName) allowedChain.push(...declSym.moduleName.split('.'));
  if (declSym.qualifiedName && declSym.qualifiedName.includes('.')) {
    const q = declSym.qualifiedName.split('.');
    allowedChain.push(...q.slice(0, -1));
  }
  if (declSym.parentType) allowedChain.push(declSym.parentType);
  const allowedSet = new Set(allowedChain.filter(Boolean));
  return allowedSet.has(tailQual);
}

function collectDeclReferencesInFile(fileAnalysis, declSym, knownCtorOrDeclNames) {
  const ranges = [];
  const targetShort = declSym.shortName;
  if (!targetShort) return ranges;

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

    if (tok.prevRawChar === '.') {
      if (!tok.isChainTail) continue;
      if (!isQualifierCompatibleWithDecl(tok.qualifierPrefix, declSym)) continue;
      ranges.push({ start: tok.start, end: tok.end, line: tok.line, isDefinition: false });
      continue;
    }

    if (isShadowed(tok.start)) continue;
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

  let targetDecl = null;
  if (tok.prevRawChar === '.') {
    targetDecl =
      analysis.declarations.find(
        (d) => d.shortName === tok.text && isQualifierCompatibleWithDecl(tok.qualifierPrefix, d),
      ) ||
      importedAnalyses
        .flatMap((a) => a.declarations.filter((d) => !d.isPrivate))
        .find((d) => d.shortName === tok.text && isQualifierCompatibleWithDecl(tok.qualifierPrefix, d)) ||
      null;
  } else {
    targetDecl =
      analysis.declarations.find((d) => d.shortName === tok.text) ||
      importedAnalyses
        .flatMap((a) => a.declarations.filter((d) => !d.isPrivate))
        .find((d) => d.shortName === tok.text) ||
      null;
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
