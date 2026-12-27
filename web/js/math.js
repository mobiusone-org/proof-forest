// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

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
    stubWidthCache.clear();
    ruleWidthCache.clear();
    italicOverhangCache.clear();
    normalTokenWidthCache.clear();
    italicTokenWidthCache.clear();
    sequentRunLayoutCache.clear();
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
    if (measureCtx && 'textRendering' in measureCtx) {
      measureCtx.textRendering = 'geometricPrecision';
    }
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

function computeItalicOverhang(tok) {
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

  const entry = { leftEm, rightEm };
  if (italicOverhangCache.size > 2000) italicOverhangCache.clear();
  italicOverhangCache.set(tok, entry);
  return entry;
}

function classifyMathToken(tok) {
  if (/^\s+$/.test(tok)) return 'space';
  if (tok.startsWith('?') && tok.length > 1) return 'meta';
  if (QUANTIFIERS_SET.has(tok)) return 'quant';
  if (OPERATORS_SET.has(tok)) return 'op';
  if (tok === 'ℕ' || tok === 'ℤ' || tok === 'ℚ' || tok === 'ℝ' || tok === 'Γ' || KEYWORDS_SET.has(tok)) return 'kw';
  if (/^[()⟨⟩⦃⦄⟦⟧\[\],:]$/.test(tok)) return 'delim';
  if (/^\d+$/.test(tok)) return 'num';
  if (/^[A-Za-zα-ωΑ-Ω]/.test(tok)) return 'var';
  return 'other';
}

export function formatFormulaHTML(expr) {
  if (!expr) return '';
  const tokens = String(expr).match(TOKEN_RE) || [String(expr)];
  let html = '';

  for (let i = 0; i < tokens.length; i++) {
    const tok = tokens[i];
    const kind = classifyMathToken(tok);
    if (kind === 'space') {
      html += tok;
      continue;
    }
    const safe = escapeHTML(tok);
    switch (kind) {
      case 'meta':
        html += `<span class="m-meta" title="Shared Metavariable ${safe}">${safe}</span>`;
        break;
      case 'quant':
        html += `<span class="m-quant">${safe}</span>`;
        break;
      case 'op':
        html += `<span class="m-op">${safe}</span>`;
        break;
      case 'kw':
        html += `<span class="m-kw">${safe}</span>`;
        break;
      case 'delim':
        html += `<span class="m-delim">${safe}</span>`;
        break;
      case 'num':
        html += `<span class="m-num">${safe}</span>`;
        break;
      case 'var':
        html += `<span class="m-var">${safe}</span>`;
        break;
      default:
        html += safe;
        break;
    }
  }
  return html;
}

const stubWidthCache = new Map();
const ruleWidthCache = new Map();
const normalTokenWidthCache = new Map();
const italicTokenWidthCache = new Map();
const sequentRunLayoutCache = new Map();

function measureMathTokenPx(tok, italic, typo) {
  if (!tok) return 0;
  const cache = italic ? italicTokenWidthCache : normalTokenWidthCache;
  const cached = cache.get(tok);
  if (cached !== undefined) return cached;

  const ctx = getMeasureCtx();
  let w;
  if (ctx) {
    ctx.font = italic ? `italic ${typo.mathFont}` : typo.mathFont;
    w = ctx.measureText(tok).width;
  } else {
    w = String(tok).length * (italic ? 9.0 : 9.2) * typo.scale;
  }
  if (cache.size > 4000) cache.clear();
  cache.set(tok, w);
  return w;
}

function classifyFormulaTokens(expr, baseTone) {
  if (!expr) return [];
  const rawTokens = String(expr).match(TOKEN_RE) || [String(expr)];
  const out = [];
  for (let i = 0; i < rawTokens.length; i++) {
    const tok = rawTokens[i];
    switch (classifyMathToken(tok)) {
      case 'space':
        out.push({ text: ' ', isSpace: true, italic: false, tone: baseTone, subexpr: '', isVar: false });
        break;
      case 'meta':
        out.push({ text: tok, isSpace: false, italic: false, tone: 'meta', subexpr: tok, isVar: false });
        break;
      case 'kw':
        out.push({ text: tok, isSpace: false, italic: false, tone: baseTone, subexpr: tok, isVar: false });
        break;
      case 'var':
        out.push({ text: tok, isSpace: false, italic: true, tone: baseTone, subexpr: tok, isVar: true });
        break;
      default:
        out.push({ text: tok, isSpace: false, italic: false, tone: baseTone, subexpr: '', isVar: false });
        break;
    }
  }
  return out;
}

/**
 * Computes and caches exact base-scale (`z = 1`) tokenized draw runs and subexpression hitboxes
 * for a sequent (`{ lhs, rhs }`), unifying italic variables, upright operators, metavariable
 * underlines, and proportional turnstile spacing across all zoom levels.
 */
export function layoutSequentRuns(seqParts) {
  const lhs = seqParts?.lhs || '';
  const rhs = seqParts?.rhs || '⊤';
  const cacheKey = `${lhs}\u0000${rhs}`;
  const cached = sequentRunLayoutCache.get(cacheKey);
  if (cached !== undefined) return cached;

  const typo = getTypographyMetrics();
  const turnstileGap = typo.mathPx * 0.25;
  const pillPadX = typo.mathPx * 0.11;

  const normalRuns = [];
  const italicRuns = [];
  const metaUnderlines = [];
  const subexprBoxes = [];

  let cursorX = 0;

  const pushSegment = (tokObj) => {
    const w = measureMathTokenPx(tokObj.text, tokObj.italic, typo);
    const x0 = cursorX;
    const x1 = cursorX + w;
    cursorX = x1;

    const targetList = tokObj.italic ? italicRuns : normalRuns;
    const lastRun = targetList.length > 0 ? targetList[targetList.length - 1] : null;
    if (
      lastRun &&
      lastRun.tone === tokObj.tone &&
      !lastRun.subexpr &&
      !tokObj.subexpr &&
      tokObj.tone !== 'meta' &&
      Math.abs((lastRun.x + lastRun.w) - x0) < 0.05
    ) {
      lastRun.text += tokObj.text;
      lastRun.w = x1 - lastRun.x;
    } else {
      targetList.push({
        text: tokObj.text,
        tone: tokObj.tone,
        subexpr: tokObj.subexpr || '',
        x: x0,
        w,
      });
    }

    if (tokObj.tone === 'meta') {
      metaUnderlines.push({ x0, x1 });
    }

    if (tokObj.subexpr) {
      let overL = 0;
      let overR = 0;
      if (tokObj.isVar) {
        const ov = computeItalicOverhang(tokObj.subexpr);
        overL = ov.leftEm * typo.mathPx;
        overR = ov.rightEm * typo.mathPx;
      }
      subexprBoxes.push({
        sym: tokObj.subexpr,
        x0,
        x1,
        pillX0: x0 - pillPadX - overL,
        pillX1: x1 + pillPadX + overR,
        isVar: tokObj.isVar,
        tone: tokObj.tone,
      });
    }
  };

  if (lhs) {
    const lhsTokens = classifyFormulaTokens(lhs, 'ctx');
    for (let i = 0; i < lhsTokens.length; i++) {
      pushSegment(lhsTokens[i]);
    }
    cursorX += turnstileGap;
  }

  pushSegment({ text: '⊢', isSpace: false, italic: false, tone: 'turnstile', subexpr: '', isVar: false });
  cursorX += turnstileGap;

  const rhsTokens = classifyFormulaTokens(rhs, 'goal');
  for (let i = 0; i < rhsTokens.length; i++) {
    pushSegment(rhsTokens[i]);
  }

  const totalW = cursorX;
  const halfW = totalW * 0.5;

  for (let i = 0; i < normalRuns.length; i++) {
    normalRuns[i].x -= halfW;
  }
  for (let i = 0; i < italicRuns.length; i++) {
    italicRuns[i].x -= halfW;
  }
  for (let i = 0; i < metaUnderlines.length; i++) {
    metaUnderlines[i].x0 -= halfW;
    metaUnderlines[i].x1 -= halfW;
  }
  for (let i = 0; i < subexprBoxes.length; i++) {
    const b = subexprBoxes[i];
    b.x0 -= halfW;
    b.x1 -= halfW;
    b.pillX0 -= halfW;
    b.pillX1 -= halfW;
  }

  const layout = {
    width: Math.ceil(totalW),
    normalRuns,
    italicRuns,
    metaUnderlines,
    subexprBoxes,
  };
  if (sequentRunLayoutCache.size > 8000) sequentRunLayoutCache.clear();
  sequentRunLayoutCache.set(cacheKey, layout);
  return layout;
}

export function hitTestSequentSubexpr(seqLayout, localX) {
  const boxes = seqLayout?.subexprBoxes;
  if (!boxes || boxes.length === 0) return '';
  // First pass: exact glyph advance bounds `[x0, x1]` via binary search
  let lo = 0;
  let hi = boxes.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const b = boxes[mid];
    if (localX < b.x0) {
      hi = mid - 1;
    } else if (localX > b.x1) {
      lo = mid + 1;
    } else {
      return b.sym;
    }
  }
  // Second pass: check generous italic-overhang pill bounds around nearest neighbors
  const candA = hi >= 0 ? boxes[hi] : null;
  if (candA && localX >= candA.pillX0 && localX <= candA.pillX1) return candA.sym;
  const candB = lo < boxes.length ? boxes[lo] : null;
  if (candB && localX >= candB.pillX0 && localX <= candB.pillX1) return candB.sym;
  return '';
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

export function createSvgSpriteIcon(symbolHref, sizePx = 13) {
  const rawHref = String(symbolHref || '').trim();
  const normalizedHref = rawHref && !rawHref.startsWith('#') ? `#${rawHref}` : rawHref;
  const ns = 'http://www.w3.org/2000/svg';
  const svg = document.createElementNS(ns, 'svg');
  svg.setAttribute('class', 'ui-icon');
  svg.setAttribute('width', String(sizePx));
  svg.setAttribute('height', String(sizePx));
  svg.setAttribute('aria-hidden', 'true');
  const use = document.createElementNS(ns, 'use');
  use.setAttribute('href', normalizedHref);
  svg.appendChild(use);
  return svg;
}
