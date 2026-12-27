// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

import assert from 'node:assert/strict';
import { describe, it } from 'node:test';

import {
  buildUnifiedDiff,
  computeGutterDiffMarkers,
  computeLineDiffOps,
  splitLogicalLines,
} from '../js/diff.js';
import {
  WorkspaceSymbolIndex,
  collectOutlineItems,
  collectSymbolReferences,
  collectWorkspaceProblems,
  collectWorkspaceSymbols,
  computeCompletions,
  extractFileSymbols,
  findInText,
  findMatchingBracketOffsets,
  parseImportedDiagnosticTarget,
  planFileRenameImportUpdates,
  resolveHoverAtOffset,
  resolveWorkspaceDefinition,
  searchWorkspaceText,
} from '../js/ide.js';

describe('diff.js line diff, gutter change markers, and unified diff hunks', () => {
  it('normalizes POSIX trailing newlines consistently with git diff line counts', () => {
    assert.deepEqual(splitLogicalLines(''), []);
    assert.deepEqual(splitLogicalLines('theorem a : True := trivial\n'), ['theorem a : True := trivial']);
    assert.deepEqual(splitLogicalLines('a\r\nb\r\n'), ['a', 'b']);
  });

  it('computes modified, added, and deleted 1-based gutter markers accurately', () => {
    const base = [
      'import Foo',
      '',
      'theorem t1 (P : Prop) (hp : P) : P := by',
      '  sorry',
      '',
      'theorem old_gone : True := trivial',
    ].join('\n') + '\n';

    const cur = [
      'import Foo',
      '',
      'theorem t1 (P : Prop) (hp : P) : P := by',
      '  have h2 : P := hp',
      '  exact h2',
      '',
    ].join('\n') + '\n';

    const markers = computeGutterDiffMarkers(base, cur);
    assert.equal(markers.get(1), undefined);
    assert.equal(markers.get(4), 'modified'); // `sorry` replaced by `have h2 : P := hp`
    assert.equal(markers.get(5), 'added');    // `exact h2` inserted
    assert.equal(markers.get(6), 'deleted');  // `theorem old_gone` deleted below line 6
  });

  it('returns empty markers when texts match and builds structured unified diff hunks', () => {
    const src = 'line 1\nline 2\nline 3\nline 4\nline 5\n';
    assert.equal(computeGutterDiffMarkers(src, src).size, 0);

    const edited = 'line 1\nline 2 edited\nline 3\nline 4\nline 5\nline 6\n';
    const diff = buildUnifiedDiff(src, edited, { contextLines: 1 });
    assert.equal(diff.additions, 2);
    assert.equal(diff.deletions, 1);
    assert.equal(diff.hunks.length, 2);
    assert.equal(diff.hunks[0].header, '@@ -1,3 +1,3 @@');
    assert.equal(diff.hunks[1].header, '@@ -5,1 +5,2 @@');
  });

  it('falls back safely without hanging when edit distance exceeds Myers cap', () => {
    const a = Array.from({ length: 1400 }, (_, i) => `old_${i}`).join('\n');
    const b = Array.from({ length: 1400 }, (_, i) => `new_${i}`).join('\n');
    const ops = computeLineDiffOps(a, b);
    assert.ok(ops.length >= 2);
    const markers = computeGutterDiffMarkers(a, b);
    assert.equal(markers.get(1), 'modified');
  });
});

describe('ide.js namespace-aware definition jump, dot-completion, references, and hover', () => {
  const syntaxSrc = [
    'namespace Lang',
    '',
    'inductive Ty where',
    '  | bool : Ty',
    '  | arrow : Ty → Ty → Ty',
    '',
    'def idTy (t : Ty) : Ty := t',
    '',
    'end Lang',
    '',
    'namespace Other',
    'def idTy (n : Nat) : Nat := n',
    'end Other',
  ].join('\n') + '\n';

  const mainSrc = [
    'import Syntax',
    '',
    'open Lang',
    '',
    'theorem demo (t : Ty) : idTy t = Other.idTy 0 → Ty := by',
    '  intro hEq',
    '  have hLocal : Ty := Ty.bool',
    '  exact hLocal',
  ].join('\n') + '\n';

  const makeFilesMap = () =>
    new Map([
      ['Syntax.lean', { path: 'Syntax.lean', source: syntaxSrc }],
      ['Main.lean', { path: 'Main.lean', source: mainSrc }],
    ]);

  it('resolves qualified names, open namespaces, and local bindings accurately in Go-to-Definition', () => {
    const files = makeFilesMap();
    const symbolIndex = new WorkspaceSymbolIndex();

    // `idTy t` with `open Lang` -> jumps to `Lang.idTy` (line 7 of Syntax.lean), NOT `Other.idTy` (line 12)
    const openCallOffset = mainSrc.indexOf('idTy t');
    const defOpen = resolveWorkspaceDefinition({
      source: mainSrc,
      offset: openCallOffset + 1,
      filePath: 'Main.lean',
      workspaceFiles: files,
      symbolIndex,
    });
    assert.ok(defOpen);
    assert.equal(defOpen.filePath, 'Syntax.lean');
    assert.equal(defOpen.startLine, 7);

    // `Other.idTy` -> jumps to `Other.idTy` (line 12 of Syntax.lean)
    const qualCallOffset = mainSrc.indexOf('Other.idTy') + 'Other.'.length + 1;
    const defQual = resolveWorkspaceDefinition({
      source: mainSrc,
      offset: qualCallOffset,
      filePath: 'Main.lean',
      workspaceFiles: files,
      symbolIndex,
    });
    assert.ok(defQual);
    assert.equal(defQual.filePath, 'Syntax.lean');
    assert.equal(defQual.startLine, 12);

    // `hLocal` in `exact hLocal` -> jumps to `have hLocal` on line 7 of Main.lean
    const localUseOffset = mainSrc.lastIndexOf('hLocal') + 2;
    const defLocal = resolveWorkspaceDefinition({
      source: mainSrc,
      offset: localUseOffset,
      filePath: 'Main.lean',
      workspaceFiles: files,
      symbolIndex,
    });
    assert.ok(defLocal);
    assert.equal(defLocal.kind, 'local');
    assert.equal(defLocal.filePath, '');
    assert.equal(defLocal.startLine, 7);
  });

  it('provides dot-completions for workspace namespaces and inductive constructors', () => {
    const files = makeFilesMap();
    const draft = 'import Syntax\nopen Lang\n#check Ty.';
    const res = computeCompletions({
      source: draft,
      caretOffset: draft.length,
      filePath: 'Main.lean',
      workspaceFiles: files,
      symbolIndex: new WorkspaceSymbolIndex(),
    });
    assert.ok(res);
    assert.equal(res.contextKind, 'dot');
    const labels = res.items.map((it) => it.label);
    assert.ok(labels.includes('bool'));
    assert.ok(labels.includes('arrow'));
  });

  it('collects cross-file declaration references without mixing same-shortName declarations in other namespaces', () => {
    const files = makeFilesMap();
    const symbolIndex = new WorkspaceSymbolIndex();
    const offsetInLangIdTy = syntaxSrc.indexOf('def idTy (t : Ty)') + 5;
    const refs = collectSymbolReferences({
      source: syntaxSrc,
      caretOffset: offsetInLangIdTy,
      filePath: 'Syntax.lean',
      workspaceFiles: files,
      symbolIndex,
    });
    assert.equal(refs.found, true);
    assert.equal(refs.qualifiedName, 'Lang.idTy');
    // Should include definition in Syntax.lean + `idTy t` in Main.lean, NOT `Other.idTy`!
    assert.equal(refs.items.length, 2);
    assert.equal(refs.items[0].filePath, 'Syntax.lean');
    assert.equal(refs.items[0].line, 7);
    assert.equal(refs.items[1].filePath, 'Main.lean');
    assert.equal(refs.items[1].line, 5);
  });

  it('resolves hover metadata for diagnostics, kernel hypotheses, and workspace declarations', () => {
    const files = makeFilesMap();
    const forest = {
      trees: [
        {
          id: 'tree_demo',
          name: 'demo',
          declKind: 'theorem',
          statement: 'idTy t = Other.idTy 0 → Ty',
          verdict: 'verified',
          startLine: 5,
          endLine: 8,
          nodes: [
            {
              id: 'tree_demo_r',
              sourceLine: 8,
              goal: 'Ty',
              hypotheses: [
                { name: 't', type: 'Lang.Ty' },
                { name: 'hLocal', type: 'Lang.Ty' },
              ],
            },
          ],
        },
      ],
      diagnostics: [
        { line: 8, column: 3, endLine: 8, endColumn: 8, severity: 'warning', message: 'sample warning' },
      ],
    };

    const hypHover = resolveHoverAtOffset({
      source: mainSrc,
      offset: mainSrc.lastIndexOf('hLocal') + 1,
      filePath: 'Main.lean',
      forest,
      diagnostics: forest.diagnostics,
      workspaceFiles: files,
    });
    assert.ok(hypHover?.symbol);
    assert.equal(hypHover.symbol.badge, 'HYP');
    assert.equal(hypHover.symbol.signature, 'hLocal : Lang.Ty');

    const declHover = resolveHoverAtOffset({
      source: mainSrc,
      offset: mainSrc.indexOf('idTy t') + 1,
      filePath: 'Main.lean',
      forest,
      workspaceFiles: files,
    });
    assert.ok(declHover?.symbol);
    assert.equal(declHover.symbol.name, 'Lang.idTy');
    assert.equal(declHover.symbol.originFile, 'Syntax.lean');
  });
});

describe('ide.js outline, search, problems, brackets, and file-rename import updates', () => {
  it('merges theorems, defs, inductives, and namespaces in collectOutlineItems with filtering', () => {
    const src = [
      'namespace Core',
      'inductive Expr where',
      '  | lit : Nat → Expr',
      'def eval : Expr → Nat := fun _ => 0',
      'theorem eval_lit : eval (Expr.lit 0) = 0 := rfl',
      'end Core',
    ].join('\n');
    const spans = [
      { id: 'tree_eval_lit', name: 'Core.eval_lit', tone: 'proven', startLine: 5, endLine: 5, statement: 'eval (Expr.lit 0) = 0' },
    ];
    const all = collectOutlineItems({ source: src, spans });
    assert.deepEqual(
      all.map((x) => `${x.kind}:${x.name}`),
      ['ns:Core', 'ind:Core.Expr', 'def:Core.eval', 'thm:Core.eval_lit'],
    );
    const filtered = collectOutlineItems({ source: src, spans, query: 'eval' });
    assert.equal(filtered.length, 2);
  });

  it('finds matching brackets while skipping nested comments and strings', () => {
    const src = 'theorem t (h : (P /- ) -/ ∧ " ) ")) : True := ⟨⟩';
    const analysis = extractFileSymbols(src, 'Main.lean');
    const outerOpen = src.indexOf('(h');
    const pair = findMatchingBracketOffsets(src, outerOpen, analysis.inertSpans);
    assert.deepEqual(pair, { openOffset: outerOpen, closeOffset: src.lastIndexOf(')') });

    const angleOpen = src.indexOf('⟨');
    assert.deepEqual(
      findMatchingBracketOffsets(src, angleOpen + 1, analysis.inertSpans),
      { openOffset: angleOpen, closeOffset: angleOpen + 1 },
    );
  });

  it('searches text and symbols across workspace files and aggregates problems & imported errors', () => {
    const files = new Map([
      ['A.lean', { path: 'A.lean', source: '-- sorry in comment\ntheorem a : Prop := by\n  sorry\n' }],
      ['B.lean', { path: 'B.lean', source: 'import A\ntheorem b : True := trivial\n' }],
    ]);
    const activeForest = {
      diagnostics: [
        { line: 1, column: 1, severity: 'error', message: 'In imported A.lean:2: type mismatch' },
      ],
    };

    const impTarget = parseImportedDiagnosticTarget('In imported A.lean:2: type mismatch', new Set(files.keys()));
    assert.deepEqual(impTarget, { filePath: 'A.lean', line: 2, innerMessage: 'type mismatch' });

    const probs = collectWorkspaceProblems({
      filesMap: files,
      activePath: 'B.lean',
      activeForest,
    });
    assert.equal(probs.totalErrors, 1);
    assert.equal(probs.totalHoles, 1); // comment `sorry` ignored!
    assert.equal(probs.byFile.get('A.lean').errorCount, 1);
    assert.equal(probs.byFile.get('A.lean').holeCount, 1);
    assert.equal(probs.byFile.get('B.lean').errorCount, 0);

    const textHits = searchWorkspaceText({ filesMap: files, activePath: 'B.lean', query: 'theorem', wholeWord: true });
    assert.equal(textHits.totalMatches, 2);
    assert.equal(textHits.items[0].filePath, 'B.lean');

    const syms = collectWorkspaceSymbols({ filesMap: files, activePath: 'B.lean', query: 'a' });
    assert.equal(syms.length, 1);
    assert.equal(syms[0].filePath, 'A.lean');

    const inFile = findInText('foo bar foobar foo', 'foo', { wholeWord: true });
    assert.equal(inFile.length, 2);
  });

  it('rewrites importing files cleanly on single-file and subfolder renames without touching comments', () => {
    const files = new Map([
      ['Core/Types.lean', { path: 'Core/Types.lean', source: 'def X := Nat\n' }],
      [
        'Main.lean',
        {
          path: 'Main.lean',
          source: '/- import Core.Syntax -/\npublic import Core.Syntax Other.Mod\n\ndef Y := X\n',
        },
      ],
    ]);

    const updates = planFileRenameImportUpdates({
      oldPath: 'Core/Syntax.lean',
      newPath: 'Core/Types.lean',
      filesMap: files,
    });
    assert.equal(updates.length, 1);
    assert.equal(updates[0].path, 'Main.lean');
    assert.equal(
      updates[0].source,
      '/- import Core.Syntax -/\npublic import Core.Types Other.Mod\n\ndef Y := X\n',
    );
  });
});

import { CodeNavController } from '../js/code-nav.js';

describe('CodeNavController navigation history and zero-request Git HEAD gutter diff cache', () => {
  it('records and replays Back / Forward jumps across workspace files', async () => {
    const files = new Map([
      ['A.lean', { path: 'A.lean', source: 'line1\nline2\nline3\n', savedSource: 'line1\nline2\nline3\n', dirty: false }],
      ['B.lean', { path: 'B.lean', source: 'b1\nb2\nb3\nb4\n', savedSource: 'b1\nb2\nb3\nb4\n', dirty: false }],
    ]);
    const ws = {
      canWriteCurrent: true,
      current: { id: 'ws_nav_1', activePath: 'A.lean', files },
    };
    const studio = {
      filename: 'A.lean',
      textarea: { value: 'line1\nline2\nline3\n', selectionStart: 7 }, // line 2 col 2
      lineStarts: [0, 6, 12, 18],
      setGitDiffMarkers() {},
    };
    const visited = [];
    const nav = new CodeNavController({
      ws,
      api: { getWorkspaceGitHeadFile: async () => ({ exists: false }) },
      sourceStudio: studio,
      navigateToFileLine: async (path, line, col) => {
        ws.current.activePath = path;
        studio.filename = path;
        const rec = files.get(path);
        studio.textarea.value = rec.source;
        const starts = [0];
        for (let i = 0; i < rec.source.length; i++) {
          if (rec.source[i] === '\n') starts.push(i + 1);
        }
        studio.lineStarts = starts;
        studio.textarea.selectionStart = (starts[line - 1] || 0) + (col - 1);
        visited.push(`${path}:${line}:${col}`);
      },
    });

    nav.onFileActivated('A.lean');
    nav.recordJumpOrigin();
    await nav.navigateToFileLine('B.lean', 4, 1);
    nav.onFileActivated('B.lean');

    assert.equal(await nav.navigateBack(), true);
    assert.equal(visited[visited.length - 1], 'A.lean:2:2');

    assert.equal(await nav.navigateForward(), true);
    assert.equal(visited[visited.length - 1], 'B.lean:4:1');

    // Switching workspace ID clears stale history and cross-workspace reference state
    nav._lastRefsResult = { found: true, qualifiedName: 'Old.sym', items: [{ filePath: 'A.lean', line: 1 }] };
    ws.current.id = 'ws_nav_2';
    nav.onFileActivated('A.lean');
    assert.equal(nav._lastRefsResult, null);
    assert.equal(nav._backStack.length, 0);
  });

  it('computes gutter diff markers with zero HTTP calls when editing a clean Git file and skips untracked files', async () => {
    let headApiCalls = 0;
    const baseSrc = 'theorem t : True := by\n  sorry\n';
    const files = new Map([
      ['Main.lean', { path: 'Main.lean', source: baseSrc, savedSource: baseSrc, dirty: false }],
      ['New.lean', { path: 'New.lean', source: 'def x := 1\n', savedSource: 'def x := 1\n', dirty: false }],
    ]);
    const ws = {
      canWriteCurrent: true,
      current: { id: 'ws_git_1', activePath: 'Main.lean', files },
    };
    let latestMarkers = null;
    const studio = {
      filename: 'Main.lean',
      textarea: { value: baseSrc, selectionStart: 0 },
      lineStarts: [0, 23],
      setGitDiffMarkers(m) {
        latestMarkers = m;
      },
    };
    const gitState = {
      status: { initialized: true, headCommit: 'abc123456789' },
      fileStatusByPath: new Map([['New.lean', { code: 'U', tone: 'added', label: 'Untracked' }]]),
    };

    const nav = new CodeNavController({
      ws,
      api: {
        getWorkspaceGitHeadFile: async () => {
          headApiCalls++;
          return { exists: true, headCommit: 'abc123456789', content: baseSrc };
        },
      },
      sourceStudio: studio,
      getGitController: () => gitState,
    });

    // 1. Clean Main.lean seeds HEAD cache from `savedSource` with 0 network requests
    nav.onGitStatusUpdated(gitState.status);
    assert.equal(headApiCalls, 0);
    assert.equal(latestMarkers, null);

    // 2. Editing line 2 immediately produces a `modified` marker on line 2 with STILL 0 network requests
    const edited = 'theorem t : True := by\n  trivial\n';
    files.get('Main.lean').source = edited;
    files.get('Main.lean').dirty = true;
    studio.textarea.value = edited;
    await nav.syncActiveGitGutterDiff();
    assert.equal(headApiCalls, 0);
    assert.equal(latestMarkers?.get(2), 'modified');

    // 2b. Background auto-save finishes (`dirty = false`, `savedSource = edited`) BEFORE `/git/status`
    // refreshes (`fileStatusByPath` still temporarily lacks 'Main.lean'): immutable HEAD cache MUST NOT
    // be overwritten by `savedSource`, so line 2 remains marked `modified`!
    files.get('Main.lean').savedSource = edited;
    files.get('Main.lean').dirty = false;
    await nav.syncActiveGitGutterDiff();
    assert.equal(headApiCalls, 0);
    assert.equal(latestMarkers?.get(2), 'modified');

    // 3. Untracked file (`U`) suppresses full-file gutter bar noise
    ws.current.activePath = 'New.lean';
    studio.filename = 'New.lean';
    studio.textarea.value = 'def x := 1\n';
    await nav.syncActiveGitGutterDiff();
    assert.equal(latestMarkers, null);
    assert.equal(headApiCalls, 0);

    // 4. Renamed file (`R` with `origPath`) queries `HEAD:<origPath>` rather than the post-rename path
    let queriedHeadPath = '';
    files.set('Renamed.lean', {
      path: 'Renamed.lean',
      source: edited,
      savedSource: edited,
      dirty: false,
    });
    gitState.fileStatusByPath.set('Renamed.lean', {
      code: 'R',
      tone: 'modified',
      label: 'Renamed',
      kind: 'renamed',
      origPath: 'Original.lean',
    });
    nav.api.getWorkspaceGitHeadFile = async (_wsId, reqPath) => {
      queriedHeadPath = reqPath;
      headApiCalls++;
      return { exists: true, headCommit: 'abc123456789', content: baseSrc };
    };
    ws.current.activePath = 'Renamed.lean';
    studio.filename = 'Renamed.lean';
    studio.textarea.value = edited;
    await nav.syncActiveGitGutterDiff();
    assert.equal(queriedHeadPath, 'Original.lean');
    assert.equal(latestMarkers?.get(2), 'modified');
  });
});
