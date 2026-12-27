// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Isabelle/HOL LanguageProfile (`isabelle` / `.thy`)
// Compact declarative profile sharing `createProverTokenizer` for Isar / HOL theory files.

import { createProverTokenizer, createIdentMatcher, stripHeaderCommentsOnLine, pathToModuleName } from './core.js';

const ISABELLE_PROOF_DECL_STARTERS = new Set([
  'theorem', 'lemma', 'corollary', 'proposition', 'schematic_goal',
]);

const ISABELLE_DECL_STARTERS = new Set([
  ...ISABELLE_PROOF_DECL_STARTERS,
  'definition', 'fun', 'primrec', 'function', 'abbreviation',
  'datatype', 'codatatype', 'record', 'type_synonym', 'typedef',
  'axiomatization', 'consts', 'locale', 'class', 'instantiation', 'instance',
]);

const ISABELLE_TOP_STOP_WORDS = new Set([
  'theory', 'imports', 'begin', 'end', 'section', 'subsection', 'subsubsection',
  'paragraph', 'text', 'txt', 'context', 'interpretation', 'notation', 'no_notation',
  'declare', 'lemmas', 'thm', 'term', 'typ', 'value', 'find_theorems',
]);

const ISABELLE_KEYWORDS = new Set([
  ...ISABELLE_DECL_STARTERS,
  ...ISABELLE_TOP_STOP_WORDS,
  'where', 'assumes', 'shows', 'fixes', 'obtains', 'defines', 'for', 'if', 'and', 'is',
  'proof', 'qed', 'by', 'done', 'apply', 'prefer', 'defer', 'back',
  'have', 'show', 'thus', 'hence', 'then', 'from', 'with', 'using', 'unfolding',
  'fix', 'assume', 'presume', 'obtain', 'let', 'define', 'note', 'case', 'next',
  'moreover', 'ultimately', 'also', 'finally', 'in', 'else', 'of',
]);

const ISABELLE_TACTICS = new Set([
  'simp', 'auto', 'blast', 'fastforce', 'force', 'clarify', 'clarsimp', 'safe',
  'rule', 'erule', 'drule', 'frule', 'intro', 'elim', 'dest', 'subst',
  'induct', 'induction', 'cases', 'coinduct', 'rule_tac', 'case_tac',
  'arith', 'linarith', 'presburger', 'algebra', 'metis', 'meson', 'sledgehammer',
  'simp_all', 'assumption', 'contradiction', 'trivial',
]);

const ISABELLE_HOLES = new Set(['sorry', 'oops']);

const ISABELLE_TYPES = new Set([
  'bool', 'nat', 'int', 'rat', 'real', 'char', 'string', 'unit',
  'list', 'set', 'option', 'prod', 'sum', 'fun', 'prop',
  'True', 'False',
]);

const ISABELLE_RESERVED_WORDS = new Set([
  ...ISABELLE_KEYWORDS,
  ...ISABELLE_HOLES,
]);

const isIsabelleIdentExtra = (ch) => ch === '\'';

const isabelleIdentMatcher = createIdentMatcher({
  isIdentExtra: isIsabelleIdentExtra,
  reservedWords: ISABELLE_RESERVED_WORDS,
});

const tokenizeIsabelle = createProverTokenizer({
  lineComment: null,
  blockComment: { open: '(*', close: '*)' },
  doubleQuoteEscape: 'backslash',
  bracketAttrPrefix: null,
  hashCommands: false,
  commandWords: new Set(['thm', 'term', 'typ', 'value', 'find_theorems']),
  asciiOperators: ['<==>', '==>', '-->', '<->', '=>', '==', ':='],
  unicodeOperators: new Set([
    '∀', '∃', '⟶', '⟷', '⟹', '⇒', '≡', '∧', '∨', '¬', '⊢', '⊤', '⊥',
    '≠', '≤', '≥', '∈', '∉', '⊆', '⊂', '∪', '∩', '⟦', '⟧',
  ]),
  declStarters: ISABELLE_DECL_STARTERS,
  anonDeclStarter: '',
  declStopChars: new Set([':', '(', '[', '"']),
  keywords: ISABELLE_KEYWORDS,
  tactics: ISABELLE_TACTICS,
  holes: ISABELLE_HOLES,
  types: ISABELLE_TYPES,
  isIdentExtra: isIsabelleIdentExtra,
});

function parseIsabelleImports(source, workspacePathSet = null) {
  if (!source) return [];
  const results = [];
  const lines = String(source).split('\n');
  const commentState = { blockDepth: 0 };
  let lineOffset = 0;
  let inImports = false;

  for (let idx = 0; idx < lines.length; idx++) {
    const raw = lines[idx];
    const code = stripHeaderCommentsOnLine(raw, commentState, {
      blockOpen: '(*',
      blockClose: '*)',
    });
    const trimmed = code.trim();
    if (!trimmed) {
      lineOffset += raw.length + 1;
      continue;
    }

    let rest = code;
    let searchFrom = 0;
    if (!inImports) {
      const m = /^(\s*(?:theory\s+[A-Za-z0-9_']+\s+)?imports\s+)(.*)$/.exec(code);
      if (m) {
        inImports = true;
        searchFrom = m[1].length;
        rest = m[2];
      } else if (/^\s*begin\b/.test(code)) {
        break;
      } else {
        lineOffset += raw.length + 1;
        continue;
      }
    }

    const beginMatch = /\bbegin\b/.exec(rest);
    const importSlice = beginMatch ? rest.slice(0, beginMatch.index) : rest;
    for (const rawTok of importSlice.match(/"[^"]+"|[A-Za-z0-9_.\/']+/g) || []) {
      const cleanMod = rawTok.replace(/^"|"$/g, '').trim();
      if (!cleanMod || cleanMod === 'Main' || cleanMod === 'Complex_Main') continue;
      const modRel = cleanMod.endsWith('.thy')
        ? cleanMod
        : `${cleanMod.replace(/\./g, '/')}.thy`;
      const baseOnly = modRel.split('/').pop() || modRel;
      const resolvedPath = workspacePathSet?.has(modRel)
        ? modRel
        : (workspacePathSet?.has(baseOnly) ? baseOnly : null);
      const foundIdx = code.indexOf(rawTok, searchFrom);
      const colIdx = foundIdx >= 0 ? foundIdx : Math.max(0, raw.indexOf(rawTok));
      if (foundIdx >= 0) searchFrom = foundIdx + rawTok.length;
      results.push({
        line: idx + 1,
        startOffset: lineOffset + colIdx,
        endOffset: lineOffset + colIdx + rawTok.length,
        moduleName: cleanMod,
        candidatePath: modRel,
        resolvedPath,
      });
    }

    if (beginMatch) break;
    lineOffset += raw.length + 1;
  }
  return results;
}

export const isabelleProfile = Object.freeze({
  id: 'isabelle',
  displayName: 'Isabelle/HOL',
  extensions: ['.thy'],
  reservedBasenames: ['root'],
  lineComment: null,
  blockComment: { open: '(*', close: '*)', nested: true },
  doubleQuoteEscape: 'backslash',
  enableAbbreviations: false,
  abbreviations: {},
  vocabulary: Object.freeze({
    declStarters: ISABELLE_DECL_STARTERS,
    proofDeclStarters: ISABELLE_PROOF_DECL_STARTERS,
    topStopWords: ISABELLE_TOP_STOP_WORDS,
    anonDeclStarter: '',
    keywords: ISABELLE_KEYWORDS,
    tactics: ISABELLE_TACTICS,
    types: ISABELLE_TYPES,
    holes: ISABELLE_HOLES,
    reservedWords: ISABELLE_RESERVED_WORDS,
  }),
  isIdentStart: isabelleIdentMatcher.isIdentStart,
  isIdentPart: isabelleIdentMatcher.isIdentPart,
  isValidIdentifier: isabelleIdentMatcher.isValidIdentifier,
  pathToModuleName: (relPath) => pathToModuleName(relPath, ['.thy']),
  starterTemplate(stem) {
    const theoryName = String(stem || 'Main').replace(/[^A-Za-z0-9_']/g, '_').replace(/^([0-9])/, 'Theory_$1') || 'Main';
    const capitalized = theoryName[0].toUpperCase() + theoryName.slice(1);
    return `theory ${capitalized}\n  imports Main\nbegin\n\ntheorem ${theoryName}_step: "P ⟹ (P ⟹ Q) ⟹ Q"\n  sorry\n\nend\n`;
  },
  tokenize: tokenizeIsabelle,
  parseImports: parseIsabelleImports,
  hasImports: (source) => parseIsabelleImports(source, null).length > 0,
  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const trimmed = lineBeforeCursor.trim();
    if (/^(?:theorem|lemma|corollary|proposition|proof)\b/.test(trimmed)) {
      return `${leading}  `;
    }
    return leading;
  },
});
