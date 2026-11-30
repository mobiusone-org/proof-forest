// Proof Forest — Lean 4 LanguageProfile (`lean4` / `.lean`)
// Encapsulates Lean 4 lexical rules, nested `/- ... -/` & `--` comments, tactic/declaration
// vocabularies, `import` module path resolution, smart `by`/bullet indentation, and `\` math input.

const LEAN4_DECL_STARTERS = new Set([
  'theorem', 'lemma', 'example', 'def', 'abbrev', 'axiom', 'opaque',
  'structure', 'inductive', 'class', 'instance',
]);

const LEAN4_KEYWORDS = new Set([
  ...LEAN4_DECL_STARTERS,
  'namespace', 'section', 'end', 'open', 'import', 'prelude', 'public', 'meta',
  'variable', 'variables', 'universe', 'universes', 'export', 'mutual',
  'private', 'protected', 'noncomputable', 'unsafe', 'partial',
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
  'specialize', 'revert', 'clear', 'rename_i', 'change', 'unfold', 'repeat', 'first', 'try', 'all_goals', 'any_goals',
]);

const LEAN4_HOLES = new Set([
  'sorry', 'admit',
]);

const LEAN4_TYPES = new Set([
  'Prop', 'Type', 'Sort', 'Nat', 'Int', 'Bool', 'String', 'Char', 'Unit', 'Empty',
  'List', 'Array', 'Option', 'Sum', 'Prod', 'Sigma', 'Subtype',
  'True', 'False', 'And', 'Or', 'Not', 'Iff', 'Eq', 'Exists',
]);

const LEAN4_UNICODE_OPS = new Set([
  '∀', '∃', '→', '↔', '←', '↦', '⇒', '∧', '∨', '¬', '⊢', '⊤', '⊥',
  '≠', '≤', '≥', '≈', '≡', '∈', '∉', '⊆', '⊂', '∪', '∩', '×', '∘', '·', '⟨', '⟩',
]);

export const LEAN4_ABBREVIATIONS = Object.freeze({
  to: '→',
  r: '→',
  imp: '→',
  '->': '→',
  l: '←',
  '<-': '←',
  iff: '↔',
  lr: '↔',
  '<->': '↔',
  mapsto: '↦',
  and: '∧',
  wedge: '∧',
  or: '∨',
  vee: '∨',
  not: '¬',
  neg: '¬',
  forall: '∀',
  all: '∀',
  exists: '∃',
  ex: '∃',
  entails: '⊢',
  turnstile: '⊢',
  vdash: '⊢',
  top: '⊤',
  bot: '⊥',
  false: '⊥',
  ne: '≠',
  le: '≤',
  ge: '≥',
  in: '∈',
  notin: '∉',
  sub: '⊆',
  cup: '∪',
  cap: '∩',
  times: '×',
  comp: '∘',
  '.': '·',
  cdot: '·',
  '<': '⟨',
  '>': '⟩',
  langle: '⟨',
  rangle: '⟩',
  alpha: 'α',
  beta: 'β',
  gamma: 'γ',
  delta: 'δ',
  eps: 'ε',
  zeta: 'ζ',
  eta: 'η',
  theta: 'θ',
  iota: 'ι',
  kappa: 'κ',
  lam: 'λ',
  lambda: 'λ',
  mu: 'μ',
  nu: 'ν',
  xi: 'ξ',
  pi: 'π',
  rho: 'ρ',
  sigma: 'σ',
  tau: 'τ',
  phi: 'φ',
  chi: 'χ',
  psi: 'ψ',
  omega: 'ω',
  Gamma: 'Γ',
  Delta: 'Δ',
  Theta: 'Θ',
  Lambda: 'Λ',
  Pi: 'Π',
  Sigma: 'Σ',
  Phi: 'Φ',
  Psi: 'Ψ',
  Omega: 'Ω',
  nat: 'ℕ',
  int: 'ℤ',
  rat: 'ℚ',
  real: 'ℝ',
});

function isIdentStart(ch) {
  if (!ch) return false;
  const code = ch.charCodeAt(0);
  if ((code >= 65 && code <= 90) || (code >= 97 && code <= 122) || ch === '_') return true;
  // Greek / mathematical letters used as Lean identifiers
  if (code >= 0x0370 && code <= 0x03ff) return true;
  return false;
}

function isIdentPart(ch) {
  if (!ch) return false;
  if (isIdentStart(ch)) return true;
  const code = ch.charCodeAt(0);
  if (code >= 48 && code <= 57) return true;
  if (ch === '\'' || ch === '?' || ch === '!' || ch === '₀' || ch === '₁' || ch === '₂' || ch === '₃') return true;
  return false;
}

export function tokenizeLean4(source) {
  const tokens = [];
  const len = source.length;
  let i = 0;
  let expectDeclName = false;

  while (i < len) {
    const ch = source[i];
    const next = source[i + 1];

    // Whitespace
    if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') {
      i++;
      continue;
    }

    // Nested block comment `/- ... -/`
    if (ch === '/' && next === '-') {
      const start = i;
      i += 2;
      let depth = 1;
      while (i < len && depth > 0) {
        if (source[i] === '/' && source[i + 1] === '-') {
          depth++;
          i += 2;
        } else if (source[i] === '-' && source[i + 1] === '/') {
          depth--;
          i += 2;
        } else {
          i++;
        }
      }
      tokens.push({ start, end: i, kind: 'comment' });
      continue;
    }

    // Line comment `-- ...`
    if (ch === '-' && next === '-') {
      const start = i;
      i += 2;
      while (i < len && source[i] !== '\n') i++;
      tokens.push({ start, end: i, kind: 'comment' });
      continue;
    }

    // String literal `"..."`
    if (ch === '"') {
      const start = i++;
      while (i < len) {
        if (source[i] === '\\') {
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

    // Attribute `@[...]` or `#check` / `#eval` / `#print` command
    if ((ch === '@' && next === '[') || (ch === '#' && isIdentStart(next))) {
      const start = i;
      if (ch === '@') {
        i += 2;
        let bracketDepth = 1;
        while (i < len && bracketDepth > 0) {
          if (source[i] === '[') bracketDepth++;
          else if (source[i] === ']') bracketDepth--;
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

    // Numeric literal
    if (ch >= '0' && ch <= '9') {
      const start = i++;
      while (i < len && ((source[i] >= '0' && source[i] <= '9') || source[i] === '_')) i++;
      tokens.push({ start, end: i, kind: 'number' });
      expectDeclName = false;
      continue;
    }

    // Multi-char ASCII operators
    if (
      (ch === ':' && next === '=') ||
      (ch === '-' && next === '>') ||
      (ch === '<' && next === '-' && source[i + 2] === '>') ||
      (ch === '=' && next === '>') ||
      (ch === '<' && next === '-') ||
      (ch === '/' && next === '\\') ||
      (ch === '\\' && next === '/')
    ) {
      const step = (ch === '<' && next === '-' && source[i + 2] === '>') ? 3 : 2;
      tokens.push({ start: i, end: i + step, kind: 'operator' });
      i += step;
      expectDeclName = false;
      continue;
    }

    // Single-char Unicode math/logic operators & tactic bullet `·`
    if (LEAN4_UNICODE_OPS.has(ch)) {
      tokens.push({ start: i, end: i + 1, kind: 'operator' });
      i++;
      expectDeclName = false;
      continue;
    }

    // Identifiers & dotted names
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
      if (LEAN4_HOLES.has(word)) {
        tokens.push({ start, end: i, kind: 'hole' });
        expectDeclName = false;
      } else if (expectDeclName) {
        tokens.push({ start, end: i, kind: 'decl-name' });
        expectDeclName = false;
      } else if (LEAN4_KEYWORDS.has(word)) {
        tokens.push({ start, end: i, kind: 'keyword' });
        expectDeclName = LEAN4_DECL_STARTERS.has(word) && word !== 'example';
      } else if (LEAN4_TACTICS.has(word)) {
        tokens.push({ start, end: i, kind: 'tactic' });
      } else if (LEAN4_TYPES.has(word)) {
        tokens.push({ start, end: i, kind: 'type' });
      }
      continue;
    }

    if (ch === ':' || ch === '(' || ch === '{' || ch === '[') {
      expectDeclName = false;
    }
    i++;
  }

  return tokens;
}

export function parseLean4Imports(source, workspacePathSet = null) {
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
        if (raw[j] === '/' && raw[j + 1] === '-') { blockDepth++; j += 2; continue; }
        if (raw[j] === '-' && raw[j + 1] === '/') { blockDepth--; j += 2; continue; }
        code += '  ';
        j++;
        continue;
      }
      if (raw[j] === '/' && raw[j + 1] === '-') { blockDepth++; code += '  '; j += 2; continue; }
      if (raw[j] === '-' && raw[j + 1] === '-') break;
      code += raw[j++];
    }

    const trimmed = code.trim();
    if (!trimmed) {
      lineOffset += raw.length + 1;
      continue;
    }
    if (trimmed === 'prelude') {
      lineOffset += raw.length + 1;
      continue;
    }

    const m = /^(?:prelude\s+)?(?:(?:public|meta)\s+)*import\s+(.+)$/.exec(trimmed);
    if (!m) break;

    const mods = m[1].trim().split(/\s+/).filter(Boolean);
    for (const mod of mods) {
      const candidatePath = `${mod.replace(/\./g, '/')}.lean`;
      const resolvedPath = workspacePathSet && workspacePathSet.has(candidatePath)
        ? candidatePath
        : null;
      const colIdx = raw.indexOf(mod);
      results.push({
        line: idx + 1,
        startOffset: lineOffset + Math.max(0, colIdx),
        endOffset: lineOffset + Math.max(0, colIdx) + mod.length,
        moduleName: mod,
        candidatePath,
        resolvedPath,
      });
    }
    lineOffset += raw.length + 1;
  }

  return results;
}

export function scanLean4FallbackDeclarations(source) {
  if (!source) return [];
  const lines = String(source).split('\n');
  const decls = [];
  let current = null;

  const flush = (endLine) => {
    if (!current) return;
    current.endLine = Math.max(current.startLine, endLine);
    decls.push(current);
    current = null;
  };

  for (let idx = 0; idx < lines.length; idx++) {
    const raw = lines[idx];
    const trimmed = raw.trim();
    const m = /^(?:@(?:[^\s]+)\s+)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|example)\b\s*([A-Za-z0-9_'.]+)?/.exec(trimmed);
    if (m && raw.search(/\S/) === 0) {
      flush(lastNonEmptyLineBefore(lines, idx));
      current = {
        declKind: m[1],
        name: m[2] || `${m[1]}_${decls.length + 1}`,
        startLine: idx + 1,
        endLine: idx + 1,
        status: 'proven',
      };
    } else if (current && raw.search(/\S/) === 0 && /^(namespace|section|end|def|abbrev|axiom|structure|inductive|#check|#eval)\b/.test(trimmed)) {
      flush(lastNonEmptyLineBefore(lines, idx));
    }
    if (current && /\b(sorry|admit)\b/.test(raw.replace(/--.*$/, ''))) {
      current.status = 'open';
    }
  }
  flush(lastNonEmptyLineBefore(lines, lines.length));
  return decls;
}

function lastNonEmptyLineBefore(lines, stopIdx) {
  for (let i = stopIdx - 1; i >= 0; i--) {
    const t = lines[i].trim();
    if (t && !t.startsWith('--') && !t.startsWith('/-! @prfrst')) {
      return i + 1;
    }
  }
  return Math.max(1, stopIdx);
}

export const lean4Profile = Object.freeze({
  id: 'lean4',
  displayName: 'Lean 4',
  extensions: ['.lean'],
  reservedBasenames: ['lakefile.lean'],
  lineComment: '--',
  blockComment: { open: '/-', close: '-/', nested: true },
  enableAbbreviations: true,
  abbreviations: LEAN4_ABBREVIATIONS,
  holePattern: /\b(sorry|admit)\b/g,

  tokenize: tokenizeLean4,
  parseImports: parseLean4Imports,
  hasImports(source) {
    return parseLean4Imports(source, null).length > 0;
  },
  scanDeclarations: scanLean4FallbackDeclarations,

  computeAutoIndent(lineBeforeCursor) {
    const leading = (/^[ \t]*/.exec(lineBeforeCursor) || [''])[0];
    const code = lineBeforeCursor.replace(/--.*$/, '').trimEnd();
    if (/(?::=\s*by|\bby|\bwhere|\bdo)\s*$/.test(code)) {
      return `${leading}  `;
    }
    if (/^\s*·\s*$/.test(code)) {
      return `${leading}  `;
    }
    return leading;
  },
});
