// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Rocq LanguageProfile (`rocq` / `.v`)
// Compact declarative profile sharing `createProverTokenizer` for Gallina / Vernacular / Ltac.

import { createProverTokenizer, createIdentMatcher, stripHeaderCommentsOnLine, pathToModuleName } from './core.js';

const ROCQ_PROOF_DECL_STARTERS = new Set([
  'Theorem', 'Lemma', 'Fact', 'Remark', 'Corollary', 'Proposition', 'Property', 'Example', 'Goal',
]);

const ROCQ_DECL_STARTERS = new Set([
  ...ROCQ_PROOF_DECL_STARTERS,
  'Definition', 'Fixpoint', 'CoFixpoint', 'Inductive', 'CoInductive',
  'Record', 'Structure', 'Class', 'Instance', 'Axiom', 'Hypothesis', 'Parameter',
  'Variable', 'Variables',
]);

const ROCQ_TOP_STOP_WORDS = new Set([
  'Module', 'Section', 'End', 'Require', 'Import', 'Export', 'From', 'Open', 'Close',
  'Context', 'Notation', 'Infix', 'Ltac', 'Ltac2', 'Set', 'Unset',
  'Check', 'Print', 'About', 'Search', 'Locate', 'Eval', 'Compute',
  'Hint', 'Arguments', 'Implicit', 'Coercion', 'Canonical', 'Typeclasses', 'Opaque', 'Transparent',
]);

const ROCQ_KEYWORDS = new Set([
  ...ROCQ_DECL_STARTERS,
  ...ROCQ_TOP_STOP_WORDS,
  'Proof', 'Qed', 'Defined', 'Abort',
  'Scope', 'Let', 'Local', 'Global',
  'match', 'with', 'end', 'fun', 'let', 'in', 'if', 'then', 'else', 'fix', 'cofix', 'as', 'return',
  'forall', 'exists', 'struct',
]);

const ROCQ_TACTICS = new Set([
  'intro', 'intros', 'apply', 'eapply', 'exact', 'refine',
  'rewrite', 'simpl', 'cbn', 'cbv', 'unfold', 'fold', 'change',
  'destruct', 'induction', 'inversion', 'injection', 'discriminate', 'subst',
  'split', 'left', 'right', 'exists', 'eexists', 'constructor', 'econstructor',
  'assumption', 'eassumption', 'contradiction', 'absurd', 'exfalso',
  'reflexivity', 'symmetry', 'transitivity', 'congruence', 'f_equal',
  'assert', 'pose', 'specialize', 'generalize', 'dependent', 'revert', 'clear',
  'auto', 'eauto', 'tauto', 'intuition', 'firstorder', 'lia', 'nia', 'ring', 'field', 'easy', 'now',
]);

const ROCQ_HOLES = new Set(['admit', 'Admitted', 'give_up']);

const ROCQ_TYPES = new Set([
  'Prop', 'Set', 'Type', 'SProp',
  'nat', 'bool', 'Z', 'N', 'positive', 'Q', 'R', 'unit', 'Empty_set',
  'list', 'option', 'sum', 'prod', 'sig', 'sigT',
  'True', 'False', 'and', 'or', 'iff', 'eq', 'not', 'ex',
]);

const ROCQ_RESERVED_WORDS = new Set([
  ...ROCQ_KEYWORDS,
  ...ROCQ_HOLES,
  'Prop', 'Set', 'Type', 'SProp',
]);

const isRocqIdentExtra = (ch) => ch === '\'';

const rocqIdentMatcher = createIdentMatcher({
  isIdentExtra: isRocqIdentExtra,
  reservedWords: ROCQ_RESERVED_WORDS,
});

const tokenizeRocq = createProverTokenizer({
  lineComment: null,
  blockComment: { open: '(*', close: '*)' },
  doubleQuoteEscape: 'doubled',
  bracketAttrPrefix: '#[',
  hashCommands: false,
  commandWords: new Set(['Check', 'Print', 'About', 'Search', 'Locate']),
  asciiOperators: ['<->', ':=', '->', '=>', '/\\', '\\/', '<>'],
  unicodeOperators: new Set(['∀', '∃', '→', '↔', '←', '⇒', '∧', '∨', '¬', '⊢', '⊤', '⊥', '≠', '≤', '≥']),
  extraSingleOps: new Set(['~']),
  declStarters: ROCQ_DECL_STARTERS,
  anonDeclStarter: 'Goal',
  declStopChars: new Set([':', '(', '{', '.']),
  keywords: ROCQ_KEYWORDS,
  tactics: ROCQ_TACTICS,
  holes: ROCQ_HOLES,
  types: ROCQ_TYPES,
  isIdentExtra: isRocqIdentExtra,
});

function parseRocqImports(source, workspacePathSet = null) {
  if (!source) return [];
  const results = [];
  const lines = String(source).split('\n');
  const commentState = { blockDepth: 0 };
  let lineOffset = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const raw = lines[idx];
    const code = stripHeaderCommentsOnLine(raw, commentState, {
      blockOpen: '(*',
      blockClose: '*)',
    });
    const m = /^(\s*(?:From\s+([A-Za-z0-9_.]+)\s+)?Require(?:\s+(?:Import|Export))?\s+)(.+?)\.(?:\s|$)/.exec(code);
    if (m) {
      const prefix = m[2] ? m[2].replace(/\./g, '/') : '';
      let searchFrom = m[1].length;
      for (const mod of m[3].trim().split(/\s+/).filter(Boolean)) {
        const modRel = `${mod.replace(/\./g, '/')}.v`;
        const prefixedCandidate = prefix ? `${prefix}/${modRel}` : modRel;
        const resolvedPath = workspacePathSet?.has(prefixedCandidate)
          ? prefixedCandidate
          : (workspacePathSet?.has(modRel) ? modRel : null);
        const foundIdx = code.indexOf(mod, searchFrom);
        const colIdx = foundIdx >= 0 ? foundIdx : Math.max(0, raw.indexOf(mod));
        if (foundIdx >= 0) searchFrom = foundIdx + mod.length;
        results.push({
          line: idx + 1,
          startOffset: lineOffset + colIdx,
          endOffset: lineOffset + colIdx + mod.length,
          moduleName: m[2] ? `${m[2]}.${mod}` : mod,
          candidatePath: prefixedCandidate,
          resolvedPath,
        });
      }
    }
    lineOffset += raw.length + 1;
  }
  return results;
}

export const rocqProfile = Object.freeze({
  id: 'rocq',
  displayName: 'Rocq',
  extensions: ['.v'],
  reservedBasenames: ['_coqproject', '_rocqproject'],
  lineComment: null,
  blockComment: { open: '(*', close: '*)', nested: true },
  doubleQuoteEscape: 'doubled',
  enableAbbreviations: false,
  abbreviations: {},
  vocabulary: Object.freeze({
    declStarters: ROCQ_DECL_STARTERS,
    proofDeclStarters: ROCQ_PROOF_DECL_STARTERS,
    topStopWords: ROCQ_TOP_STOP_WORDS,
    anonDeclStarter: 'Goal',
    keywords: ROCQ_KEYWORDS,
    tactics: ROCQ_TACTICS,
    types: ROCQ_TYPES,
    holes: ROCQ_HOLES,
    reservedWords: ROCQ_RESERVED_WORDS,
  }),
  isIdentStart: rocqIdentMatcher.isIdentStart,
  isIdentPart: rocqIdentMatcher.isIdentPart,
  isValidIdentifier: rocqIdentMatcher.isValidIdentifier,
  pathToModuleName: (relPath) => pathToModuleName(relPath, ['.v']),
  starterTemplate(stem) {
    return `(* ${stem}.v *)\n\nTheorem ${stem}_step : forall P Q : Prop, P -> (P -> Q) -> Q.\nProof.\n  admit.\nAdmitted.\n`;
  },
  tokenize: tokenizeRocq,
  parseImports: parseRocqImports,
  hasImports: (source) => parseRocqImports(source, null).length > 0,
  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const trimmed = lineBeforeCursor.trim();
    if (/^Proof\s*\.$/.test(trimmed) || /^[-+*](?:\s|$)/.test(trimmed) || /=>\s*$/.test(trimmed)) {
      return `${leading}  `;
    }
    return leading;
  },
});
