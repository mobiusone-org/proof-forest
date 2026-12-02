// Proof Forest — Rocq LanguageProfile (`rocq` / `.v`)
// Compact declarative profile sharing `createProverTokenizer` for Gallina / Vernacular / Ltac.

import { createProverTokenizer, stripHeaderCommentsOnLine } from './index.js';

const ROCQ_DECL_STARTERS = new Set([
  'Theorem', 'Lemma', 'Fact', 'Remark', 'Corollary', 'Proposition', 'Property',
  'Example', 'Definition', 'Fixpoint', 'CoFixpoint', 'Inductive', 'CoInductive',
  'Record', 'Structure', 'Class', 'Instance', 'Axiom', 'Hypothesis', 'Parameter',
]);

export const tokenizeRocq = createProverTokenizer({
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
  anonDeclStarter: 'Example',
  declStopChars: new Set([':', '(', '{', '.']),
  keywords: new Set([
    ...ROCQ_DECL_STARTERS,
    'Proof', 'Qed', 'Defined', 'Abort',
    'Module', 'Section', 'End', 'Require', 'Import', 'Export', 'From', 'Open', 'Close', 'Scope',
    'Variables', 'Variable', 'Context', 'Let', 'Notation', 'Infix', 'Ltac', 'Local', 'Global',
    'match', 'with', 'end', 'fun', 'let', 'in', 'if', 'then', 'else', 'fix', 'cofix', 'as', 'return',
    'forall', 'exists', 'struct',
  ]),
  tactics: new Set([
    'intro', 'intros', 'apply', 'eapply', 'exact', 'refine',
    'rewrite', 'simpl', 'cbn', 'cbv', 'unfold', 'fold', 'change',
    'destruct', 'induction', 'inversion', 'injection', 'discriminate', 'subst',
    'split', 'left', 'right', 'exists', 'eexists', 'constructor', 'econstructor',
    'assumption', 'eassumption', 'contradiction', 'absurd', 'exfalso',
    'reflexivity', 'symmetry', 'transitivity', 'congruence', 'f_equal',
    'assert', 'pose', 'specialize', 'generalize', 'dependent', 'revert', 'clear',
    'auto', 'eauto', 'tauto', 'intuition', 'firstorder', 'lia', 'nia', 'ring', 'field', 'easy', 'now',
  ]),
  holes: new Set(['admit', 'Admitted', 'give_up']),
  types: new Set([
    'Prop', 'Set', 'Type', 'SProp',
    'nat', 'bool', 'Z', 'N', 'positive', 'Q', 'R', 'unit', 'Empty_set',
    'list', 'option', 'sum', 'prod', 'sig', 'sigT',
    'True', 'False', 'and', 'or', 'iff', 'eq', 'not', 'ex',
  ]),
  isIdentExtra: (ch) => ch === '\'',
});

export function parseRocqImports(source, workspacePathSet = null) {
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

export function scanRocqFallbackDeclarations(source) {
  if (!source) return [];
  const lines = String(source).split('\n');
  const decls = [];
  let current = null;

  for (let idx = 0; idx < lines.length; idx++) {
    const trimmed = lines[idx].trim();
    const m = /^(Theorem|Lemma|Fact|Remark|Corollary|Proposition|Example)\s+([A-Za-z0-9_']+)?/.exec(trimmed);
    if (m) {
      if (current) {
        current.endLine = Math.max(current.startLine, idx);
        decls.push(current);
      }
      current = {
        declKind: m[1].toLowerCase(),
        name: m[2] || `${m[1].toLowerCase()}_${decls.length + 1}`,
        startLine: idx + 1,
        endLine: idx + 1,
        verdict: 'unchecked',
      };
    }
    if (current) {
      if (/\b(admit|Admitted|give_up)\b/.test(trimmed)) current.verdict = 'incomplete';
      if (/\b(Qed|Defined|Admitted|Abort)\s*\./.test(trimmed)) {
        current.endLine = idx + 1;
        decls.push(current);
        current = null;
      }
    }
  }
  if (current) {
    current.endLine = lines.length;
    decls.push(current);
  }
  return decls;
}

export const rocqProfile = Object.freeze({
  id: 'rocq',
  displayName: 'Rocq',
  extensions: ['.v'],
  reservedBasenames: ['_coqproject', '_rocqproject'],
  lineComment: null,
  blockComment: { open: '(*', close: '*)', nested: true },
  enableAbbreviations: false,
  abbreviations: {},
  starterTemplate(stem) {
    return `(* ${stem}.v *)\n\nTheorem ${stem}_step : forall P Q : Prop, P -> (P -> Q) -> Q.\nProof.\n  admit.\nAdmitted.\n`;
  },
  tokenize: tokenizeRocq,
  parseImports: parseRocqImports,
  hasImports: (source) => parseRocqImports(source, null).length > 0,
  scanDeclarations: scanRocqFallbackDeclarations,
  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const trimmed = lineBeforeCursor.trim();
    return (/^Proof\s*\.$/.test(trimmed) || /^[-+*]\s*$/.test(trimmed)) ? `${leading}  ` : leading;
  },
});
