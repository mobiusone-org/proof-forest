// Academic Sequent & Mathematical Typography Formatter (`bussproofs.sty` style)
// Uses exact offscreen Canvas text measurement so horizontal inference bars
// and sibling subtrees never collide by even a single pixel.

export const MATH_FAMILY_STR = '"STIX Two Text", "STIX Two Math", "Latin Modern Math", "Cambria Math", "Times New Roman", Georgia, serif';
export const RULE_FAMILY_STR = '"Inter", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif';

export function clamp(v, lo, hi) {
  return Math.max(lo, Math.min(hi, v));
}

let typographyScale = 1;
const italicOverhangCache = new Map();

export function setTypographyScale(scale) {
  const clamped = clamp(Number(scale) || 1, 0.75, 2.5);
  if (Math.abs(clamped - typographyScale) > 0.001) {
    typographyScale = clamped;
    mathWidthCache.clear();
    stubWidthCache.clear();
    ruleWidthCache.clear();
    italicOverhangCache.clear();
  }
}

export function getTypographyMetrics() {
  const s = typographyScale;
  const mathPx = 16 * s;
  const stubPx = 14.4 * s;
  const rulePx = 11.2 * s;
  return {
    scale: s,
    mathPx,
    stubPx,
    rulePx,
    nodeH: Math.round(25 * s),
    levelStepY: Math.round(40 * s),
    mathFont: `${mathPx.toFixed(2)}px ${MATH_FAMILY_STR}`,
    stubFont: `${stubPx.toFixed(2)}px ${MATH_FAMILY_STR}`,
    ruleFont: `500 ${rulePx.toFixed(2)}px ${RULE_FAMILY_STR}`,
  };
}

const KEYWORDS_SET = new Set([
  'Prop', 'Type', 'Set', 'Even', 'Odd', 'Prime', 'Continuous', 'IsOpen',
  'Group', 'Invariant', 'Coherent', 'False', 'True', 'Witness', 'range'
]);
const QUANTIFIERS_SET = new Set(['∀', '∃', '∑']);
const OPERATORS_SET = new Set([
  '→', '⇒', '⟶', '⟹', '↝', '⇓', '↓', '↑', '↔', '∧', '∨', '¬',
  '⊢', '⊨', '⊬', '≤', '≥', '≠', '=', '≡', '∼', '≈',
  '∈', '∉', '⊆', '⊂', '∩', '∪', '⊕', '⊗', '∙', '∘', '×',
  '+', '-', '*', '%', '^', '|', ';'
]);

const TOKEN_RE = /(\?[A-Za-z0-9_₀-₉']+|[A-Za-zα-ωΑ-Ωℕℤℚℝ][A-Za-z0-9_₀-₉α-ωΑ-Ω']*|[∀∃∑¬]|[→⇒⟶⟹↝⇓↓↑↔∧∨⊢⊨⊬≤≥≠=≡∼≈∈∉⊆⊂∩∪⊕⊗∙∘×+\-*%^|;]|[()⟨⟩⦃⦄⟦⟧\[\],:]|\d+|\s+|.)/g;

let measureCtx = null;
function getMeasureCtx() {
  if (!measureCtx && typeof document !== 'undefined') {
    const c = document.createElement('canvas');
    measureCtx = c.getContext('2d');
  }
  return measureCtx;
}

export function escapeHTML(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

// Formats a DerivationNode into a classic `bussproofs.sty` sequent string: `Γ, hp : P ⊢ Q`
export function buildSequentParts(node, compactGamma = true) {
  const hyps = node.hypotheses || [];
  let lhs = '';

  if (hyps.length === 0) {
    lhs = '';
  } else if (!compactGamma) {
    lhs = hyps.map((h) => `${h.name} : ${h.type}`).join(', ');
  } else {
    let baseCount = 0;
    const localHyps = [];
    for (let i = 0; i < hyps.length; i++) {
      if (hyps[i].isNew) localHyps.push(hyps[i]);
      else baseCount++;
    }
    const parts = [];
    if (baseCount > 0) parts.push('Γ');
    for (let i = 0; i < localHyps.length; i++) {
      const h = localHyps[i];
      parts.push(`${h.name} : ${h.type}`);
    }
    lhs = parts.join(', ');
  }

  const rhs = node.goal || '⊤';
  const fullText = lhs ? `${lhs} ⊢ ${rhs}` : `⊢ ${rhs}`;
  return { lhs, rhs, fullText };
}

function getItalicOverhangStyle(tok) {
  const cached = italicOverhangCache.get(tok);
  if (cached !== undefined) return cached;

  let leftEm = /^[fjpqy]/.test(tok) ? 0.06 : 0;
  let rightEm = /[A-Za-zα-ωΑ-Ω']$/.test(tok)
    ? (/f$/.test(tok) ? 0.18 : 0.13)
    : 0.02;

  const ctx = getMeasureCtx();
  if (ctx) {
    ctx.font = `italic 100px ${MATH_FAMILY_STR}`;
    const m = ctx.measureText(tok);
    if (typeof m.actualBoundingBoxLeft === 'number') {
      leftEm = Math.max(leftEm, m.actualBoundingBoxLeft / 100);
    }
    if (typeof m.actualBoundingBoxRight === 'number') {
      rightEm = Math.max(rightEm, (m.actualBoundingBoxRight - m.width) / 100);
    }
  }

  const styleStr = ` style="--ink-over-l:${leftEm.toFixed(3)}em;--ink-over-r:${rightEm.toFixed(3)}em"`;
  if (italicOverhangCache.size > 2000) italicOverhangCache.clear();
  italicOverhangCache.set(tok, styleStr);
  return styleStr;
}

export function formatFormulaHTML(expr, highlightedSymbol = '') {
  if (!expr) return '';
  const tokens = String(expr).match(TOKEN_RE) || [String(expr)];
  let html = '';

  for (let i = 0; i < tokens.length; i++) {
    const tok = tokens[i];
    if (/^\s+$/.test(tok)) {
      html += tok;
      continue;
    }
    const safe = escapeHTML(tok);
    if (tok.startsWith('?') && tok.length > 1) {
      const active = highlightedSymbol === tok ? ' is-linked' : '';
      html += `<span class="m-meta subexpr${active}" data-subexpr="${safe}" title="Shared Metavariable ${safe}">${safe}</span>`;
    } else if (QUANTIFIERS_SET.has(tok)) {
      html += `<span class="m-quant">${safe}</span>`;
    } else if (OPERATORS_SET.has(tok)) {
      html += `<span class="m-op">${safe}</span>`;
    } else if (tok === 'ℕ' || tok === 'ℤ' || tok === 'ℚ' || tok === 'ℝ' || tok === 'Γ' || KEYWORDS_SET.has(tok)) {
      const active = highlightedSymbol === tok ? ' is-linked' : '';
      html += `<span class="m-kw subexpr${active}" data-subexpr="${safe}">${safe}</span>`;
    } else if (/^[()⟨⟩⦃⦄⟦⟧\[\],:]$/.test(tok)) {
      html += `<span class="m-delim">${safe}</span>`;
    } else if (/^\d+$/.test(tok)) {
      html += `<span class="m-num">${safe}</span>`;
    } else if (/^[A-Za-zα-ωΑ-Ω]/.test(tok)) {
      const isLinked = highlightedSymbol === tok;
      const active = isLinked ? ' is-linked' : '';
      const overStyle = isLinked ? getItalicOverhangStyle(tok) : '';
      html += `<span class="m-var subexpr${active}" data-subexpr="${safe}"${overStyle}>${safe}</span>`;
    } else {
      html += safe;
    }
  }
  return html;
}

export function formatSequentHTML(node, compactGamma = true, highlightedSymbol = '') {
  const { lhs, rhs } = buildSequentParts(node, compactGamma);
  const lhsHtml = lhs ? `<span class="seq-ctx">${formatFormulaHTML(lhs, highlightedSymbol)}</span> ` : '';
  return `${lhsHtml}<span class="seq-turnstile">⊢</span> <span class="seq-goal">${formatFormulaHTML(rhs, highlightedSymbol)}</span>`;
}

const mathWidthCache = new Map();
const stubWidthCache = new Map();
const ruleWidthCache = new Map();

export function measureSequentPx(text) {
  const cached = mathWidthCache.get(text);
  if (cached !== undefined) return cached;

  const typo = getTypographyMetrics();
  const ctx = getMeasureCtx();
  let w;
  if (ctx) {
    ctx.font = typo.mathFont;
    w = Math.ceil(ctx.measureText(text).width);
  } else {
    w = Math.ceil(String(text).length * 9.2 * typo.scale);
  }
  if (mathWidthCache.size > 6000) mathWidthCache.clear();
  mathWidthCache.set(text, w);
  return w;
}

export function measureStubPx(text) {
  if (!text) return 0;
  const cached = stubWidthCache.get(text);
  if (cached !== undefined) return cached;

  const typo = getTypographyMetrics();
  const ctx = getMeasureCtx();
  let w;
  if (ctx) {
    ctx.font = typo.stubFont;
    w = Math.ceil(ctx.measureText(text).width);
  } else {
    w = Math.ceil(String(text).length * 8.3 * typo.scale);
  }
  if (stubWidthCache.size > 3000) stubWidthCache.clear();
  stubWidthCache.set(text, w);
  return w;
}

export function measureRulePx(text) {
  if (!text) return 0;
  const cached = ruleWidthCache.get(text);
  if (cached !== undefined) return cached;

  const typo = getTypographyMetrics();
  const ctx = getMeasureCtx();
  let w;
  if (ctx) {
    ctx.font = typo.ruleFont;
    w = Math.ceil(ctx.measureText(text).width);
  } else {
    w = Math.ceil(String(text).length * 7.2 * typo.scale);
  }
  if (ruleWidthCache.size > 3000) ruleWidthCache.clear();
  ruleWidthCache.set(text, w);
  return w;
}

export function statusBadgeMeta(node) {
  if (node.status === 'error' || node.hasError) {
    return { icon: '!', label: 'KERNEL ERROR', tone: 'error' };
  }
  if (node.status === 'open') {
    const isSorry = node.hole?.kind === 'sorry' || node.ruleName === 'sorry';
    return { icon: '◌', label: isSorry ? 'OPEN GOAL (sorry)' : 'OPEN GOAL', tone: 'open' };
  }
  if (node.ruleKind === 'macro') {
    return { icon: '•', label: 'AUTO', tone: 'macro' };
  }
  if (node.metaVars && node.metaVars.length > 0) {
    return { icon: '•', label: `COUPLED ${node.metaVars[0]}`, tone: 'coupled' };
  }
  return { icon: '•', label: 'CLOSED', tone: 'proven' };
}

export function verdictBadgeMeta(verdict) {
  switch (verdict) {
    case 'error':
      return { label: 'ERROR', tone: 'error' };
    case 'incomplete':
      return { label: 'INCOMPLETE', tone: 'open' };
    case 'unchecked':
      return { label: 'UNCHECKED', tone: 'open' };
    case 'axiomatic':
      return { label: 'AXIOMATIC', tone: 'axiomatic' };
    default:
      return { label: 'VERIFIED', tone: 'proven' };
  }
}
