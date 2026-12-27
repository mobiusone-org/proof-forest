// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

// Proof Forest — Lean 4 LanguageProfile (`lean4` / `.lean`)
// Declarative Lean 4 profile built on the shared prover tokenizer core.

import { createProverTokenizer, createIdentMatcher, stripHeaderCommentsOnLine, pathToModuleName } from './core.js';

const LEAN4_PROOF_DECL_STARTERS = new Set(['theorem', 'lemma', 'example']);

const LEAN4_DECL_STARTERS = new Set([
  ...LEAN4_PROOF_DECL_STARTERS, 'def', 'abbrev', 'axiom', 'opaque',
  'structure', 'inductive', 'class', 'instance',
]);

const LEAN4_TOP_STOP_WORDS = new Set([
  'import', 'open', 'variable', 'variables', 'namespace', 'section', 'end',
  'universe', 'universes', 'export', 'mutual',
  'notation', 'prefix', 'postfix', 'infix', 'infixl', 'infixr',
  'set_option', 'deriving', 'attribute', 'include', 'omit',
]);

const LEAN4_KEYWORDS = new Set([
  ...LEAN4_DECL_STARTERS,
  ...LEAN4_TOP_STOP_WORDS,
  'prelude', 'public', 'meta',
  'private', 'protected', 'noncomputable', 'unsafe', 'partial', 'scoped', 'local',
  'termination_by', 'decreasing_by',
  'by', 'where', 'have', 'let', 'show', 'suffices', 'calc', 'from',
  'match', 'with', 'if', 'then', 'else', 'fun', 'do', 'in', 'return', 'at',
]);

const LEAN4_TACTICS = new Set([
  'intro', 'intros', 'rintro', 'apply', 'exact', 'refine', 'use', 'exists',
  'rw', 'rewrite', 'erw', 'simp', 'simp_all', 'dsimp',
  'cases', 'rcases', 'obtain', 'induction', 'constructor',
  'left', 'right', 'And.intro', 'Or.inl', 'Or.inr',
  'assumption', 'contradiction', 'absurd', 'exfalso', 'trivial', 'rfl',
  'symm', 'trans', 'congr', 'ext', 'funext', 'propext',
  'ring', 'linarith', 'nlinarith', 'omega', 'decide', 'aesop', 'tauto',
  'specialize', 'revert', 'clear', 'rename_i', 'change', 'unfold',
  'repeat', 'first', 'try', 'all_goals', 'any_goals',
]);

const LEAN4_HOLES = new Set(['sorry', 'admit']);

const LEAN4_TYPES = new Set([
  'Prop', 'Type', 'Sort', 'Nat', 'Int', 'Bool', 'String', 'Char', 'Unit', 'Empty',
  'List', 'Array', 'Option', 'Sum', 'Prod', 'Sigma', 'Subtype',
  'True', 'False', 'And', 'Or', 'Not', 'Iff', 'Eq', 'Exists',
]);

const LEAN4_RESERVED_WORDS = new Set([
  ...LEAN4_KEYWORDS,
  ...LEAN4_HOLES,
  'Prop', 'Type', 'Sort', 'for', 'unless', 'try', 'catch', 'finally',
]);

const isLean4IdentExtra = (ch) =>
  ch === '\'' ||
  ch === '?' ||
  ch === '!' ||
  (ch >= '₀' && ch <= '₉') ||
  (ch >= 'ₐ' && ch <= 'ₜ') ||
  (ch >= '⁰' && ch <= '⁹');

const lean4IdentMatcher = createIdentMatcher({
  isIdentExtra: isLean4IdentExtra,
  reservedWords: LEAN4_RESERVED_WORDS,
});

export const LEAN4_ABBREVIATIONS = Object.freeze({
  to: '→', r: '→', imp: '→', '->': '→',
  l: '←', '<-': '←',
  iff: '↔', lr: '↔', '<->': '↔',
  mapsto: '↦',
  and: '∧', wedge: '∧',
  or: '∨', vee: '∨',
  not: '¬', neg: '¬',
  forall: '∀', all: '∀',
  exists: '∃', ex: '∃',
  entails: '⊢', turnstile: '⊢', vdash: '⊢',
  models: '⊨', nvdash: '⊬',
  Downarrow: '⇓', downarrow: '↓', uparrow: '↑', Rightarrow: '⇒',
  longrightarrow: '⟶', Longrightarrow: '⟹', leadsto: '↝',
  top: '⊤', bot: '⊥', false: '⊥',
  ne: '≠', le: '≤', ge: '≥', equiv: '≡', sim: '∼', approx: '≈',
  in: '∈', notin: '∉', sub: '⊆', cup: '∪', cap: '∩',
  times: '×', comp: '∘', oplus: '⊕', otimes: '⊗', bullet: '∙',
  '.': '·', cdot: '·',
  '<': '⟨', '>': '⟩', langle: '⟨', rangle: '⟩',
  '{{': '⦃', '}}': '⦄', llbracket: '⟦', rrbracket: '⟧', llb: '⟦', rrb: '⟧',
  alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', eps: 'ε', zeta: 'ζ',
  eta: 'η', theta: 'θ', iota: 'ι', kappa: 'κ', lam: 'λ', lambda: 'λ',
  mu: 'μ', nu: 'ν', xi: 'ξ', pi: 'π', rho: 'ρ', sigma: 'σ', tau: 'τ',
  phi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω',
  Gamma: 'Γ', Delta: 'Δ', Theta: 'Θ', Lambda: 'Λ', Pi: 'Π', Sigma: 'Σ', Phi: 'Φ', Psi: 'Ψ', Omega: 'Ω',
  nat: 'ℕ', int: 'ℤ', rat: 'ℚ', real: 'ℝ',
});

const tokenizeLean4 = createProverTokenizer({
  lineComment: '--',
  blockComment: { open: '/-', close: '-/' },
  doubleQuoteEscape: 'backslash',
  bracketAttrPrefix: '@[',
  hashCommands: true,
  asciiOperators: ['<->', ':=', '->', '=>', '<-', '/\\', '\\/'],
  unicodeOperators: new Set([
    '∀', '∃', '→', '↔', '←', '↦', '⇒', '⟶', '⟹', '↝', '⇓', '↓', '↑',
    '∧', '∨', '¬', '⊢', '⊨', '⊬', '⊤', '⊥',
    '≠', '≤', '≥', '≈', '≡', '∼', '∈', '∉', '⊆', '⊂', '∪', '∩',
    '×', '∘', '⊕', '⊗', '∙', '·', '⟨', '⟩', '⦃', '⦄', '⟦', '⟧',
  ]),
  declStarters: LEAN4_DECL_STARTERS,
  anonDeclStarter: 'example',
  keywords: LEAN4_KEYWORDS,
  tactics: LEAN4_TACTICS,
  holes: LEAN4_HOLES,
  types: LEAN4_TYPES,
  isIdentExtra: isLean4IdentExtra,
});

function parseLean4Imports(source, workspacePathSet = null) {
  if (!source) return [];
  const results = [];
  const lines = String(source).split('\n');
  const commentState = { blockDepth: 0 };
  let lineOffset = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const raw = lines[idx];
    const code = stripHeaderCommentsOnLine(raw, commentState, {
      blockOpen: '/-',
      blockClose: '-/',
      lineComment: '--',
    });
    const trimmed = code.trim();
    if (!trimmed || trimmed === 'prelude' || trimmed === 'module') {
      lineOffset += raw.length + 1;
      continue;
    }

    const m = /^(\s*(?:(?:module|prelude)\s+)*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?)(.+)$/.exec(code);
    if (!m) break;

    let searchFrom = m[1].length;
    for (const mod of m[2].trim().split(/\s+/).filter(Boolean)) {
      const candidatePath = `${mod.replace(/\./g, '/')}.lean`;
      const resolvedPath = workspacePathSet?.has(candidatePath) ? candidatePath : null;
      const foundIdx = code.indexOf(mod, searchFrom);
      const colIdx = foundIdx >= 0 ? foundIdx : Math.max(0, raw.indexOf(mod));
      if (foundIdx >= 0) searchFrom = foundIdx + mod.length;
      results.push({
        line: idx + 1,
        startOffset: lineOffset + colIdx,
        endOffset: lineOffset + colIdx + mod.length,
        moduleName: mod,
        candidatePath,
        resolvedPath,
      });
    }
    lineOffset += raw.length + 1;
  }
  return results;
}

export const lean4Profile = Object.freeze({
  id: 'lean4',
  displayName: 'Lean 4',
  extensions: ['.lean'],
  reservedBasenames: ['lakefile.lean'],
  lineComment: '--',
  blockComment: { open: '/-', close: '-/', nested: true },
  doubleQuoteEscape: 'backslash',
  enableAbbreviations: true,
  abbreviations: LEAN4_ABBREVIATIONS,
  vocabulary: Object.freeze({
    declStarters: LEAN4_DECL_STARTERS,
    proofDeclStarters: LEAN4_PROOF_DECL_STARTERS,
    topStopWords: LEAN4_TOP_STOP_WORDS,
    keywords: LEAN4_KEYWORDS,
    tactics: LEAN4_TACTICS,
    types: LEAN4_TYPES,
    holes: LEAN4_HOLES,
    reservedWords: LEAN4_RESERVED_WORDS,
  }),
  isIdentStart: lean4IdentMatcher.isIdentStart,
  isIdentPart: lean4IdentMatcher.isIdentPart,
  isValidIdentifier: lean4IdentMatcher.isValidIdentifier,
  pathToModuleName: (relPath) => pathToModuleName(relPath, ['.lean']),
  starterTemplate(stem) {
    return `-- ${stem}.lean\n\ntheorem ${stem}_step (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by\n  sorry\n`;
  },
  tokenize: tokenizeLean4,
  parseImports: parseLean4Imports,
  hasImports: (source) => parseLean4Imports(source, null).length > 0,
  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const code = lineBeforeCursor.replace(/--.*$/, '').trimEnd();
    if (/^\s*·(?:\s|$)/.test(code)) {
      return `${leading}  `;
    }
    if (/(?::=\s*by|\bby|\bwhere|\bdo|\bwith|=>)\s*$/.test(code)) {
      return `${leading}  `;
    }
    return leading;
  },
});
