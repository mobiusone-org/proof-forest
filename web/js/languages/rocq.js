// Proof Forest — Rocq LanguageProfile (`rocq` / `.v`)
// Validates multi-kernel modularity for Gallina / Vernacular / Ltac:
// - Nested `(* ... *)` block comments with NO line-comment syntax (`lineComment: null`)
// - Period-terminated `Theorem ... Proof. ... Qed. / Admitted.` spans
// - `From ... Require Import ...` / `Require Import ...` module path resolution

const ROCQ_DECL_STARTERS = new Set([
  'Theorem', 'Lemma', 'Fact', 'Remark', 'Corollary', 'Proposition', 'Property',
  'Example', 'Definition', 'Fixpoint', 'CoFixpoint', 'Inductive', 'CoInductive',
  'Record', 'Structure', 'Class', 'Instance', 'Axiom', 'Hypothesis', 'Parameter',
]);

const ROCQ_KEYWORDS = new Set([
  ...ROCQ_DECL_STARTERS,
  'Proof', 'Qed', 'Defined', 'Abort',
  'Module', 'Section', 'End', 'Require', 'Import', 'Export', 'From', 'Open', 'Close', 'Scope',
  'Variables', 'Variable', 'Context', 'Let', 'Notation', 'Infix', 'Ltac', 'Local', 'Global',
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

const ROCQ_HOLES = new Set([
  'admit', 'Admitted', 'give_up',
]);

const ROCQ_TYPES = new Set([
  'Prop', 'Set', 'Type', 'SProp',
  'nat', 'bool', 'Z', 'N', 'positive', 'Q', 'R', 'unit', 'Empty_set',
  'list', 'option', 'sum', 'prod', 'sig', 'sigT',
  'True', 'False', 'and', 'or', 'iff', 'eq', 'not', 'ex',
]);

const ROCQ_UNICODE_OPS = new Set([
  '∀', '∃', '→', '↔', '←', '⇒', '∧', '∨', '¬', '⊢', '⊤', '⊥', '≠', '≤', '≥',
]);

function isIdentStart(ch) {
  if (!ch) return false;
  const code = ch.charCodeAt(0);
  return (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || ch === '_' || (code >= 0x0370 && code <= 0x03ff);
}

function isIdentPart(ch) {
  if (!ch) return false;
  if (isIdentStart(ch)) return true;
  const code = ch.charCodeAt(0);
  return (code >= 48 && code <= 57) || ch === '\'';
}

export function tokenizeRocq(source) {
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

    // Nested Rocq block comment `(* ... *)`
    if (ch === '(' && next === '*') {
      const start = i;
      i += 2;
      let depth = 1;
      while (i < len && depth > 0) {
        if (source[i] === '(' && source[i + 1] === '*') {
          depth++;
          i += 2;
        } else if (source[i] === '*' && source[i + 1] === ')') {
          depth--;
          i += 2;
        } else {
          i++;
        }
      }
      tokens.push({ start, end: i, kind: 'comment' });
      continue;
    }

    // String literal `"..."` (Rocq escapes quotes as `""`)
    if (ch === '"') {
      const start = i++;
      while (i < len) {
        if (source[i] === '"' && source[i + 1] === '"') {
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

    // Attribute `#[...]`
    if (ch === '#' && next === '[') {
      const start = i;
      i += 2;
      let depth = 1;
      while (i < len && depth > 0) {
        if (source[i] === '[') depth++;
        else if (source[i] === ']') depth--;
        i++;
      }
      tokens.push({ start, end: i, kind: 'attribute' });
      expectDeclName = false;
      continue;
    }

    // Numeric literal
    if (ch >= '0' && ch <= '9') {
      const start = i++;
      while (i < len && source[i] >= '0' && source[i] <= '9') i++;
      tokens.push({ start, end: i, kind: 'number' });
      expectDeclName = false;
      continue;
    }

    // ASCII logical/Gallina operators
    if (
      (ch === ':' && next === '=') ||
      (ch === '-' && next === '>') ||
      (ch === '<' && next === '-' && source[i + 2] === '>') ||
      (ch === '=' && next === '>') ||
      (ch === '/' && next === '\\') ||
      (ch === '\\' && next === '/') ||
      (ch === '<' && next === '>')
    ) {
      const step = (ch === '<' && next === '-' && source[i + 2] === '>') ? 3 : 2;
      tokens.push({ start: i, end: i + step, kind: 'operator' });
      i += step;
      expectDeclName = false;
      continue;
    }

    if (ROCQ_UNICODE_OPS.has(ch) || ch === '~') {
      tokens.push({ start: i, end: i + 1, kind: 'operator' });
      i++;
      expectDeclName = false;
      continue;
    }

    // Identifiers & qualified names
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
      if (ROCQ_HOLES.has(word)) {
        tokens.push({ start, end: i, kind: 'hole' });
        expectDeclName = false;
      } else if (expectDeclName) {
        tokens.push({ start, end: i, kind: 'decl-name' });
        expectDeclName = false;
      } else if (word === 'Check' || word === 'Print' || word === 'About' || word === 'Search' || word === 'Locate') {
        tokens.push({ start, end: i, kind: 'attribute' });
      } else if (ROCQ_KEYWORDS.has(word)) {
        tokens.push({ start, end: i, kind: 'keyword' });
        expectDeclName = ROCQ_DECL_STARTERS.has(word) && word !== 'Example';
      } else if (ROCQ_TACTICS.has(word)) {
        tokens.push({ start, end: i, kind: 'tactic' });
      } else if (ROCQ_TYPES.has(word)) {
        tokens.push({ start, end: i, kind: 'type' });
      }
      continue;
    }

    if (ch === ':' || ch === '(' || ch === '{' || ch === '.') {
      expectDeclName = false;
    }
    i++;
  }

  return tokens;
}

export function parseRocqImports(source, workspacePathSet = null) {
  if (!source) return [];
  const results = [];
  const lines = String(source).split('\n');
  let blockDepth = 0;
  let lineOffset = 0;

  for (let idx = 0; idx < lines.length; idx++) {
    const raw = lines[idx];
    let j = 0;
    let code = '';
    while (j < raw.length) {
      if (blockDepth > 0) {
        if (raw[j] === '(' && raw[j + 1] === '*') { blockDepth++; j += 2; continue; }
        if (raw[j] === '*' && raw[j + 1] === ')') { blockDepth--; j += 2; continue; }
        code += '  ';
        j++;
        continue;
      }
      if (raw[j] === '(' && raw[j + 1] === '*') { blockDepth++; code += '  '; j += 2; continue; }
      code += raw[j++];
    }

    const trimmed = code.trim();
    // Match `From Prefix Require [Import|Export] Mod1 Mod2.` or `Require [Import|Export] Mod1 Mod2.`
    const m = /^(?:From\s+([A-Za-z0-9_.]+)\s+)?Require(?:\s+(?:Import|Export))?\s+([^.]+)\./.exec(trimmed);
    if (m) {
      const prefix = m[1] ? m[1].replace(/\./g, '/') : '';
      const mods = m[2].trim().split(/\s+/).filter(Boolean);
      for (const mod of mods) {
        const modRel = `${mod.replace(/\./g, '/')}.v`;
        const prefixedCandidate = prefix ? `${prefix}/${modRel}` : modRel;
        let resolvedPath = null;
        if (workspacePathSet) {
          if (workspacePathSet.has(prefixedCandidate)) resolvedPath = prefixedCandidate;
          else if (workspacePathSet.has(modRel)) resolvedPath = modRel;
        }
        const colIdx = raw.indexOf(mod);
        results.push({
          line: idx + 1,
          startOffset: lineOffset + Math.max(0, colIdx),
          endOffset: lineOffset + Math.max(0, colIdx) + mod.length,
          moduleName: m[1] ? `${m[1]}.${mod}` : mod,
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
        status: 'proven',
      };
    }
    if (current) {
      if (/\b(admit|Admitted|give_up)\b/.test(trimmed)) {
        current.status = 'open';
      }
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
  holePattern: /\b(admit|Admitted|give_up)\b/g,

  tokenize: tokenizeRocq,
  parseImports: parseRocqImports,
  hasImports(source) {
    return parseRocqImports(source, null).length > 0;
  },
  scanDeclarations: scanRocqFallbackDeclarations,

  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const trimmed = lineBeforeCursor.trim();
    if (/^Proof\s*\.$/.test(trimmed) || /^[-+*]\s*$/.test(trimmed)) {
      return `${leading}  `;
    }
    return leading;
  },
});
