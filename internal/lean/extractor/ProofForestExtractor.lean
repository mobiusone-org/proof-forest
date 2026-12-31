-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2026 MobiusOne.org and contributors

-- Proof Forest Embedded Lean 4 InfoTree Extractor Worker
-- Bundled inside the Go binary (`//go:embed`) and executed via `lean --run`.
-- Caches warm Environments in RAM so subsequent `.lean` elaborations complete in milliseconds,
-- extracting kernel-verified InfoTree sequents (Γ ⊢ φ), byte-accurate syntax spans,
-- goal holes, declaration verdicts, metavariable couplings, and compiler diagnostics.

import Lean

open Lean Elab Command Meta

namespace ProofForest

structure SyntaxRangeOut where
  startByte : Nat
  endByte   : Nat
  startLine : Nat
  startCol  : Nat
  endLine   : Nat
  endCol    : Nat
  deriving ToJson, FromJson

structure GoalHoleOut where
  kind       : String
  startByte  : Nat
  endByte    : Nat
  indent     : Nat
  goalIndex  : Nat := 0
  goalCount  : Nat := 0
  useBullets : Bool := false
  deriving ToJson, FromJson

structure HypOut where
  name           : String
  type           : String
  value          : String := ""
  typeHead       : String := ""
  conclusionHead : String := ""
  isNew          : Bool := false
  deriving ToJson, FromJson

structure DiagnosticOut where
  startByte : Nat := 0
  endByte   : Nat := 0
  line      : Nat
  column    : Nat
  endLine   : Nat := 0
  endColumn : Nat := 0
  severity  : String
  message   : String
  deriving ToJson, FromJson

structure MetaLinkOut where
  id       : String
  metaVar  : String
  fromNode : String
  toNode   : String
  reason   : String
  deriving ToJson

structure NodeOut where
  id          : String
  treeId      : String
  parentId    : String
  premiseIds  : List String
  goal        : String
  goalHead    : String := ""
  nonPropGoal : Bool := false
  tactic      : String
  rawTactic   : String
  branchLabel : String := ""
  ruleName    : String
  ruleKind    : String
  status      : String
  range       : Option SyntaxRangeOut := none
  hole        : Option GoalHoleOut := none
  hypotheses  : List HypOut
  typeParams  : List HypOut := []
  metaVars    : List String
  depth       : Nat
  sourceLine  : Nat
  deriving ToJson

structure TreeOut where
  id             : String
  name           : String
  qualifiedName  : String := ""
  originModule   : String := ""
  originFile     : String := ""
  declKind       : String
  statement      : String
  conclusionHead : String := ""
  verdict        : String
  usedAxioms     : List String := []
  range          : Option SyntaxRangeOut := none
  startLine      : Nat
  endLine        : Nat
  rootId         : String
  nodes          : List NodeOut
  deriving ToJson

structure CommandOut where
  range      : SyntaxRangeOut
  scopeKey   : String
  nsPrefix   : String := ""
  isMovable  : Bool := false
  declNames  : List String := []
  shortNames : List String := []
  deps       : List Nat := []
  deriving ToJson

structure ForestStatsOut where
  totalTrees : Nat
  totalNodes : Nat
  openGoals  : Nat
  deriving ToJson

structure ForestOut where
  language         : String := "lean4"
  fileExt          : String := ".lean"
  filename         : String
  engineMode       : String := "lean4-proof-only"
  leanVersion      : String
  parseTimeUs      : Nat
  trees            : List TreeOut
  importedTheorems : List TreeOut := []
  commands         : List CommandOut := []
  metaLinks        : List MetaLinkOut
  diagnostics      : List DiagnosticOut
  stats            : ForestStatsOut
  deriving ToJson

inductive WorkerMode where
  | proofOnly
  | full
  deriving BEq, Inhabited

def WorkerMode.modeStr : WorkerMode → String
  | .proofOnly => "proof-only"
  | .full      => "full"

def WorkerMode.engineModeStr : WorkerMode → String
  | .proofOnly => "lean4-proof-only"
  | .full      => "lean4-kernel"

structure RespOut where
  id     : Nat
  forest : ForestOut
  deriving ToJson

structure StepRecord where
  goalMVar          : MVarId
  displayMVar       : Option MVarId := none
  spawnedMVars      : List MVarId
  tacticLabel       : String
  rawTactic         : String
  selfBranchLabel   : String := ""
  childBranchLabels : List (MVarId × String) := []
  ruleName          : String
  ruleKind          : String
  isSorry           : Bool
  sourceLine        : Nat
  indent            : Nat := 0
  range             : Option SyntaxRangeOut
  ctxBefore         : ContextInfo
  mctxBefore        : MetavarContext
  mctxAfter         : MetavarContext

structure StdImport where
  module   : String := ""
  line     : Nat := 1
  isPublic : Option Bool := none
  fromFile : Option String := none
  fromLine : Option Nat := none
  deriving FromJson

structure DepMod where
  module        : String := ""
  filename      : String := ""
  source        : String := ""
  hash          : String := ""
  stdlibImports : Option (List StdImport) := none
  depModules    : Option (List String) := none
  deriving FromJson

structure LeanOptionItem where
  name    : String := ""
  boolVal : Option Bool := none
  natVal  : Option Nat := none
  strVal  : Option String := none
  deriving FromJson

structure ReqMsg where
  id            : Nat := 0
  module        : String := "Scratchpad"
  filename      : String := "Scratchpad.lean"
  source        : String := ""
  stdlibImports : List StdImport := []
  deps          : List DepMod := []
  leanOptions   : Option (List LeanOptionItem) := none
  deriving FromJson

def strToLeanName (s : String) : Name :=
  let clean := s.trimAscii.toString
  if clean.isEmpty then `Scratchpad
  else (clean.splitOn ".").foldl (fun acc part =>
    let p := part.trimAscii.toString
    if p.isEmpty then acc else Name.str acc p
  ) Name.anonymous

def firstLineClean (s : String) : String :=
  let line := (s.trimAscii.toString.splitOn "\n").headD ""
  line.trimAscii.toString

def truncateChars (s : String) (maxLen : Nat) : String :=
  let cs := s.toList
  if cs.length <= maxLen then s
  else String.ofList (cs.take (maxLen - 1)) ++ "…"

def utf16Col1At (fileMap : FileMap) (line : Nat) (bytePos : String.Pos.Raw) : Nat :=
  let lineStart := fileMap.ofPosition { line := line, column := 0 }
  if bytePos.byteIdx <= lineStart.byteIdx then 1
  else
    let slice := String.Pos.Raw.extract fileMap.source lineStart bytePos
    slice.toList.foldl (fun acc c => acc + (if c.toNat >= 0x10000 then 2 else 1)) 1

def runeCol0At (fileMap : FileMap) (line : Nat) (bytePos : String.Pos.Raw) : Nat :=
  let lineStart := fileMap.ofPosition { line := line, column := 0 }
  if bytePos.byteIdx <= lineStart.byteIdx then 0
  else
    let slice := String.Pos.Raw.extract fileMap.source lineStart bytePos
    slice.toList.length

def syntaxRangeOf (fileMap : FileMap) (stx : Syntax) (canonicalOnly : Bool := true) : Option SyntaxRangeOut := do
  let sp ← stx.getPos? canonicalOnly
  let ep ← stx.getTailPos? canonicalOnly
  let spos := fileMap.toPosition sp
  let epos := fileMap.toPosition ep
  some {
    startByte := sp.byteIdx
    endByte   := ep.byteIdx
    startLine := spos.line
    startCol  := utf16Col1At fileMap spos.line sp
    endLine   := epos.line
    endCol    := utf16Col1At fileMap epos.line ep
  }

-- Semantic Classification Criterion:
--   * Open Proof Obligation (`incomplete` / amber): Every written syntax, binder, term, and tactic
--     elaborated validly, and the message solely reports remaining unclosed subgoals
--     (`hasSorry` or block-level `Tactic.unsolvedGoals`, excluding explicit `done` assertions).
--   * Invalid Step (`error` / red): A written command, term, or tactic itself was rejected by the
--     kernel/elaborator (syntax error, unknown identifier, type mismatch, failed tactic, `done` failure).
def isCrossFileMessage (expectedFileName : String) (msg : Message) : Bool :=
  !msg.fileName.isEmpty && !expectedFileName.isEmpty && msg.fileName != expectedFileName

def isUnsolvedGoalsTag (msg : Message) : Bool :=
  msg.kind == `Tactic.unsolvedGoals || msg.data.hasTag (· == `Tactic.unsolvedGoals)

def isExplicitDoneFailure (fileMap : FileMap) (msg : Message) (expectedFileName : String := "") : Bool :=
  if isCrossFileMessage expectedFileName msg then false
  else match msg.endPos with
    | some ep =>
      let sp := fileMap.ofPosition msg.pos
      let epPos := fileMap.ofPosition ep
      String.Pos.Raw.extract fileMap.source sp epPos == "done"
    | none => false

def isOpenObligationMsg (fileMap : FileMap) (msg : Message) (expectedFileName : String := "") : Bool :=
  if isCrossFileMessage expectedFileName msg then false
  else
    msg.kind == `hasSorry ||
    msg.data.hasTag (· == `hasSorry) ||
    (isUnsolvedGoalsTag msg && !isExplicitDoneFailure fileMap msg expectedFileName)

def messageToDiagnostic (fileMap : FileMap) (msg : Message) (expectedFileName : String := "") : IO DiagnosticOut := do
  let txt ← msg.data.toString
  if isCrossFileMessage expectedFileName msg then
    let sev := match msg.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "info"
    return {
      line     := 1
      column   := 1
      severity := sev
      message  := s!"In imported {msg.fileName}:{msg.pos.line}: {txt.trimAscii.toString}"
    }
  let isObligation := isOpenObligationMsg fileMap msg expectedFileName
  let isUnsolvedBlock := isUnsolvedGoalsTag msg && !isExplicitDoneFailure fileMap msg expectedFileName
  let sev :=
    if isObligation then "warning"
    else match msg.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "info"
  let sp := fileMap.ofPosition msg.pos
  let sByte := sp.byteIdx
  let sCol := utf16Col1At fileMap msg.pos.line sp
  -- Block-level `Tactic.unsolvedGoals` spans the entire `by ...` block; anchor its range to the
  -- block opener so valid child tactics and `sorry` obligations inside the block are not underlined.
  let (eLine, eCol, eByte) :=
    if isUnsolvedBlock then (0, 0, sByte)
    else match msg.endPos with
      | some ep =>
        let epRaw := fileMap.ofPosition ep
        (ep.line, utf16Col1At fileMap ep.line epRaw, epRaw.byteIdx)
      | none    => (0, 0, sByte)
  return {
    startByte := sByte
    endByte   := eByte
    line      := msg.pos.line
    column    := sCol
    endLine   := eLine
    endColumn := eCol
    severity  := sev
    message   := txt.trimAscii.toString
  }

def isTacticHeadDelim (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '[' || c == '(' || c == '{' || c == '⟨'

def splitTacticHead (s : String) : String × String :=
  let cs := s.toList
  let headCs := cs.takeWhile (fun c => !isTacticHeadDelim c)
  let restCs := cs.drop headCs.length
  (String.ofList headCs, (String.ofList restCs).trimAscii.toString)

def classifyTactic (kind : Name) (raw : String) : String × String × Bool :=
  let kStr := kind.toString
  let trimmed := firstLineClean raw
  let (head, restArg) := splitTacticHead trimmed
  if kStr.endsWith "tacticSorry" || head == "sorry" || head == "admit" then
    ("sorry", "open", true)
  else if head == "intro" || head == "intros" || head == "rintro" then
    ("→I", "intro", false)
  else if head == "have" then
    let (hTok, _) := splitTacticHead restArg
    let label :=
      if hTok.isEmpty || hTok.startsWith ":" then
        if restArg.startsWith "⟨" then "Have (⟨…⟩)" else "Have"
      else
        s!"Have ({truncateChars hTok 16})"
    (label, "structural", false)
  else if head == "suffices" then
    ("Suffices", "structural", false)
  else if head == "induction" || head == "induction'" then
    let (v, _) := splitTacticHead restArg
    (if v.isEmpty then "Ind" else s!"Ind ({truncateChars v 16})", "structural", false)
  else if head == "cases" || head == "rcases" || head == "cases'" then
    let (v, _) := splitTacticHead restArg
    (if v.isEmpty then "Cases" else s!"Cases ({truncateChars v 16})", "structural", false)
  else if head == "obtain" then
    ("Obtain", "structural", false)
  else if head == "match" then
    ("Match", "structural", false)
  else if head == "by_cases" then
    ("Cases", "structural", false)
  else if head == "by_contra" || head == "by_contra!" || head == "contrapose" || head == "contrapose!" then
    (head, "structural", false)
  else if head == "use" || head == "exists" then
    ("∃I", "structural", false)
  else if head == "ext" || head == "funext" || head == "congr" || head == "gcongr" then
    (head, "structural", false)
  else if head == "constructor" then
    ("∧I", "structural", false)
  else if head == "left" then
    ("∨I₁", "structural", false)
  else if head == "right" then
    ("∨I₂", "structural", false)
  else if head == "exfalso" then
    ("⊥E", "structural", false)
  else if head == "apply" then
    let arg := truncateChars restArg 20
    (if arg.isEmpty then "App" else s!"App ({arg})", "apply", false)
  else if head == "refine" || head == "refine'" then
    let arg := truncateChars restArg 20
    (if arg.isEmpty then head else s!"{head} ({arg})", "apply", false)
  else if head == "exact" then
    let arg := truncateChars restArg 18
    (if arg.isEmpty then "exact" else s!"exact {arg}", "axiom", false)
  else if head == "rfl" || kStr.endsWith "tacticRfl" then
    ("rfl", "axiom", false)
  else if head == "assumption" || head == "trivial" || head == "contradiction" then
    (head, "axiom", false)
  else if head == "rw" || head == "rewrite" || head == "erw" || head == "rwa" then
    (truncateChars trimmed 24, "rewrite", false)
  else if head == "unfold" || head == "dsimp" || head == "change" ||
          head == "push_neg" || head == "push_cast" || head == "norm_cast" ||
          head == "ring_nf" || head == "field_simp" || head == "zify" || head == "qify" || head == "rify" then
    (truncateChars trimmed 22, "rewrite", false)
  else if head == "simp" || head == "simp_all" || head == "simpa" || head == "omega" || head == "lia" ||
          head == "decide" || head == "linarith" || head == "nlinarith" || head == "ring" ||
          head == "abel" || head == "group" || head == "noncomm_ring" || head == "norm_num" ||
          head == "positivity" || head == "polyrith" || head == "aesop" || head == "tauto" ||
          head == "itauto" || head == "grind" || head == "continuity" || head == "measurability" ||
          head == "fun_prop" || head == "fin_cases" || head == "interval_cases" then
    (head, "macro", false)
  else
    (truncateChars head 20, "apply", false)

def isWrapperKind (kind : Name) : Bool :=
  let s := kind.toString
  kind == `null ||
  kind == `by ||
  s.endsWith "byTactic" ||
  s.endsWith "tacticSeq" ||
  s.endsWith "tacticSeq1Indented" ||
  s.endsWith "tacticSeqBracketed" ||
  s.endsWith "paren" ||
  s.endsWith "cdot" ||
  s.endsWith "cdotTk" ||
  s.endsWith "focus" ||
  s.endsWith "withAnnotateState" ||
  s == "«;»" || s == "«]»" || s == "«[»"

def isCompoundKind (kind : Name) (head : String) : Bool :=
  let s := kind.toString
  s.endsWith "tacticHave__" ||
  s.endsWith "tacticHave'" ||
  s.endsWith "tacticHaveI__" ||
  s.endsWith "tacticLet__" ||
  s.endsWith "tacticLet'__" ||
  s.endsWith "tacticLetI__" ||
  s.endsWith "tacticSuffices_" ||
  s.endsWith ".induction" ||
  s.endsWith ".cases" ||
  s.endsWith ".rcases" ||
  s.endsWith ".match" ||
  head == "have" || head == "suffices" || head == "induction" || head == "cases" || head == "rcases"

def dedupMVars (xs : List MVarId) : List MVarId :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def hasDirectCdotChild (children : PersistentArray InfoTree) : Bool :=
  children.toList.any fun ch =>
    match ch with
    | .node (.ofTacticInfo cti) _ => cti.stx.getKind.toString.endsWith "cdot"
    | .context _ (.node (.ofTacticInfo cti) _) => cti.stx.getKind.toString.endsWith "cdot"
    | _ => false

-- Collects unassigned expression metavariables (`?w`) appearing inside an expression in `mctx`,
-- chasing any intermediate metavariable assignments already recorded in `mctx.eAssignment`.
partial def collectUnassignedExprMVars (mctx : MetavarContext) (e : Expr) : List MVarId :=
  let (_, st) := StateT.run (go e) []
  st.reverse
where
  go (x : Expr) : StateM (List MVarId) Unit := do
    match x with
    | .mvar id =>
      match mctx.eAssignment.find? id with
      | some assigned =>
        if assigned.hasSorry then
          let cur ← get
          if !cur.contains id then set (id :: cur)
        else
          go assigned
      | none =>
        let cur ← get
        if !cur.contains id then set (id :: cur)
    | .app f a => go f; go a
    | .lam _ t b _ => go t; go b
    | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()

-- Records the innermost enclosing tactic sequence (`tacticSeq1Indented` / `tacticSeqBracketed`)
-- for each unsolved MVarId so `scaffold` knows the exact tail byte, visual indent, and goal index.
-- Excludes coupled witness metavariables (e.g. `?w : α` from `apply Exists.intro`) that appear
-- inside another unsolved sibling goal in the same block, preventing orphaned `· sorry` bullets
-- once solving the primary premise unifies `?w`.
partial def collectBlockHoles
    (fileMap : FileMap)
    (finalMCtx : MetavarContext)
    (tree : InfoTree)
    (holesRef : IO.Ref (List (MVarId × GoalHoleOut)))
    (claimedRef : IO.Ref (List MVarId))
    : IO Unit := do
  match tree with
  | .context _ ch => collectBlockHoles fileMap finalMCtx ch holesRef claimedRef
  | .hole _ => pure ()
  | .node info children =>
    for ch in children.toList do
      collectBlockHoles fileMap finalMCtx ch holesRef claimedRef
    match info with
    | .ofTacticInfo ti =>
      let ks := ti.stx.getKind.toString
      if ks.endsWith "tacticSeq1Indented" || ks.endsWith "tacticSeqBracketed" then
        if let some rng := syntaxRangeOf fileMap ti.stx true then
          let inherited := ti.goalsBefore.drop 1
          let curClaimed ← claimedRef.get
          let unsolved := dedupMVars <| ti.goalsAfter.filter fun g =>
            !inherited.contains g &&
            !curClaimed.contains g &&
            (match finalMCtx.eAssignment.find? g with
             | some e => e.hasSorry
             | none => true)
          if !unsolved.isEmpty then
            claimedRef.modify (· ++ unsolved)
            let mut coupledSet : List MVarId := []
            for other in unsolved do
              if let some d := ti.mctxAfter.findDecl? other then
                for mid in collectUnassignedExprMVars ti.mctxAfter d.type do
                  if mid != other && !coupledSet.contains mid then
                    coupledSet := coupledSet ++ [mid]
                for ldecl in d.lctx do
                  if !ldecl.isImplementationDetail && !ldecl.isAuxDecl then
                    for mid in collectUnassignedExprMVars ti.mctxAfter ldecl.type do
                      if mid != other && !coupledSet.contains mid then
                        coupledSet := coupledSet ++ [mid]
            let primary := unsolved.filter fun g => !coupledSet.contains g
            let targets := if primary.isEmpty then unsolved else primary
            let useBullets := targets.length >= 2 || hasDirectCdotChild children
            let indent := match ti.stx.getPos? true with
              | some sp => runeCol0At fileMap rng.startLine sp
              | none    => rng.startCol - 1
            let mut idx := 0
            for g in targets do
              let hole : GoalHoleOut := {
                kind       := "unsolved"
                startByte  := rng.endByte
                endByte    := rng.endByte
                indent     := indent
                goalIndex  := idx
                goalCount  := targets.length
                useBullets := useBullets
              }
              holesRef.modify (· ++ [(g, hole)])
              idx := idx + 1
    | _ => pure ()

-- Collects user-level tactic transitions from an InfoTree subtree.
partial def dropLeadingIndentCols (cs : List Char) (rem : Nat) : List Char :=
  match cs, rem with
  | _, 0 => cs
  | ' ' :: rest, r + 1 => dropLeadingIndentCols rest r
  | '\t' :: rest, r + 1 => dropLeadingIndentCols rest r
  | _, _ => cs

def trimRightHorizontalWs (s : String) : String :=
  String.ofList <| (s.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r')).reverse

def dedentSourceSlice (fileMap : FileMap) (sp ep : String.Pos.Raw) (baseIndent : Nat) : String :=
  if ep.byteIdx <= sp.byteIdx then ""
  else
    let raw := String.Pos.Raw.extract fileMap.source sp ep
    let lines := raw.splitOn "\n"
    match lines with
    | [] => ""
    | [single] => single.trimAscii.toString
    | first :: tail =>
      let headClean := first.trimAscii.toString
      let tailClean := tail.map fun ln =>
        let rtrimmed := trimRightHorizontalWs ln
        if rtrimmed.trimAscii.isEmpty then ""
        else String.ofList (dropLeadingIndentCols rtrimmed.toList baseIndent)
      (String.intercalate "\n" (headClean :: tailClean)).trimAscii.toString

partial def stripLeanCommentsChars (cs : List Char) (blockDepth : Nat) (inStr : Bool) (acc : List Char) : List Char :=
  match cs with
  | [] => acc.reverse
  | c :: rest =>
    if blockDepth > 0 then
      match c, rest with
      | '/', '-' :: r2 => stripLeanCommentsChars r2 (blockDepth + 1) false acc
      | '-', '/' :: r2 =>
        let nextAcc := if blockDepth == 1 then ' ' :: acc else acc
        stripLeanCommentsChars r2 (blockDepth - 1) false nextAcc
      | _, _ => stripLeanCommentsChars rest blockDepth false acc
    else if inStr then
      match c, rest with
      | '\\', c2 :: r2 => stripLeanCommentsChars r2 0 true (c2 :: '\\' :: acc)
      | '"', _ => stripLeanCommentsChars rest 0 false ('"' :: acc)
      | _, _ => stripLeanCommentsChars rest 0 true (c :: acc)
    else
      match c, rest with
      | '/', '-' :: r2 => stripLeanCommentsChars r2 1 false acc
      | '-', '-' :: r2 =>
        let afterLine := r2.dropWhile (· != '\n')
        stripLeanCommentsChars afterLine 0 false acc
      | '"', _ => stripLeanCommentsChars rest 0 true ('"' :: acc)
      | _, _ => stripLeanCommentsChars rest 0 false (c :: acc)

partial def collapseCharsWs (cs : List Char) (pendingSpace : Bool) (acc : List Char) : List Char :=
  match cs with
  | [] => acc.reverse
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      collapseCharsWs rest (!acc.isEmpty) acc
    else if pendingSpace then
      collapseCharsWs rest false (c :: ' ' :: acc)
    else
      collapseCharsWs rest false (c :: acc)

def collapseWsLabel (s : String) : String :=
  let noComments := stripLeanCommentsChars s.toList 0 false []
  let joined := String.ofList (collapseCharsWs noComments false [])
  if joined.startsWith "|" && joined.length > 1 && !(joined.startsWith "| ") && !(joined.startsWith "||") then
    "| " ++ (joined.drop 1).trimAscii.toString
  else
    joined

def extractSyntaxCleanLabel (fileMap : FileMap) (stx : Syntax) : String :=
  match stx.getPos? true, stx.getTailPos? true with
  | some sp, some ep => collapseWsLabel (String.Pos.Raw.extract fileMap.source sp ep)
  | _, _ => ""

def findDirectOrNullChildByKind (stx : Syntax) (targetKind : Name) : Option Syntax := Id.run do
  for a in stx.getArgs do
    if a.getKind == targetKind then
      return some a
    if a.getKind == `null then
      for b in a.getArgs do
        if b.getKind == targetKind then
          return some b
  return none

partial def collectEntryGoalsInSpan
    (startB endB : Nat)
    (g0 : MVarId)
    (restBefore : List MVarId)
    (tree : InfoTree)
    : List MVarId :=
  match tree with
  | .context _ ch => collectEntryGoalsInSpan startB endB g0 restBefore ch
  | .hole _ => []
  | .node info children =>
    let here : List MVarId := match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos? true, ti.goalsBefore.head? with
        | some sp, some g =>
          if sp.byteIdx >= startB && sp.byteIdx <= endB && g != g0 && !restBefore.contains g then [g]
          else []
        | _, _ => []
      | _ => []
    dedupMVars (here ++ children.toList.flatMap (collectEntryGoalsInSpan startB endB g0 restBefore))

def matchAltArmsToGoals
    (arms : List (Syntax × String))
    (children : PersistentArray InfoTree)
    (g0 : MVarId)
    (restBefore allSpawned : List MVarId)
    (childSteps : List StepRecord)
    : List (MVarId × String) := Id.run do
  let mut labels : List (MVarId × String) := []
  for (armStx, lbl) in arms do
    if !lbl.isEmpty then
      if let (some sp, some ep) := (armStx.getPos? true, armStx.getTailPos? true) then
        let sB := sp.byteIdx
        let eB := ep.byteIdx
        for st in childSteps do
          if allSpawned.contains st.goalMVar && !(labels.any (·.1 == st.goalMVar)) then
            if let some r := st.range then
              if r.startByte >= sB && r.startByte <= eB then
                labels := labels ++ [(st.goalMVar, lbl)]
        for ch in children.toList do
          for g in collectEntryGoalsInSpan sB eB g0 restBefore ch do
            if allSpawned.contains g && !(labels.any (·.1 == g)) then
              labels := labels ++ [(g, lbl)]
  if arms.length == allSpawned.length then
    let mut idx := 0
    for g in allSpawned do
      if !(labels.any (·.1 == g)) then
        let lbl := arms[idx]!.2
        if !lbl.isEmpty then
          labels := labels ++ [(g, lbl)]
      idx := idx + 1
  return labels

def decomposeCompoundStepSyntax
    (fileMap : FileMap)
    (stx : Syntax)
    (baseIndent : Nat)
    (defaultOwn cleanTac : String)
    (children : PersistentArray InfoTree)
    (g0 : MVarId)
    (restBefore entryGoals allSpawned : List MVarId)
    (childSteps : List StepRecord)
    : String × String × List (MVarId × String) := Id.run do
  let kind := stx.getKind
  let kStr := kind.toString

  -- 1. `cases` / `induction` with `inductionAlts` (`with | ... => ...`)
  if let some altsStx := findDirectOrNullChildByKind stx ``Lean.Parser.Tactic.inductionAlts then
    let baseHeader := match stx.getPos? true, altsStx.getPos? true with
      | some sp, some wp =>
        let h := dedentSourceSlice fileMap sp wp baseIndent
        if h.isEmpty then cleanTac else h
      | _, _ => cleanTac
    let altNodes := altsStx[2].getArgs.toList
    let arms := altNodes.map fun alt => (alt, extractSyntaxCleanLabel fileMap alt[0])
    let labels := matchAltArmsToGoals arms children g0 restBefore allSpawned childSteps
    let ownRaw :=
      if allSpawned.length == 1 then
        let g1 := allSpawned[0]!
        let lbl0 := (labels.find? (·.1 == g1)).map (·.2) |>.getD (arms.head?.map (·.2) |>.getD "")
        if lbl0.isEmpty then baseHeader else s!"{baseHeader} with {lbl0}"
      else
        baseHeader
    return (ownRaw, "", labels)

  -- 2. Tactic `match ... with | pat => seq`
  if kind == ``Lean.Parser.Tactic.match && stx.getNumArgs >= 6 then
    let withAtom := stx[4]
    let matchAlts := stx[5]
    let baseHeader := match stx.getPos? true, withAtom.getPos? true with
      | some sp, some wp =>
        let h := dedentSourceSlice fileMap sp wp baseIndent
        if h.isEmpty then cleanTac else h
      | _, _ => cleanTac
    let altNodes := if matchAlts.getNumArgs > 0 then matchAlts[0].getArgs.toList else []
    let arms := altNodes.map fun mAlt =>
      let lbl := match mAlt[0].getPos? true, mAlt[1].getTailPos? true with
        | some sp, some ep => collapseWsLabel (String.Pos.Raw.extract fileMap.source sp ep)
        | _, _ => ""
      (mAlt, lbl)
    let labels := matchAltArmsToGoals arms children g0 restBefore allSpawned childSteps
    let ownRaw :=
      if allSpawned.length == 1 then
        let g1 := allSpawned[0]!
        let lbl0 := (labels.find? (·.1 == g1)).map (·.2) |>.getD (arms.head?.map (·.2) |>.getD "")
        if lbl0.isEmpty then baseHeader else s!"{baseHeader} with {lbl0}"
      else
        baseHeader
    return (ownRaw, "", labels)

  -- 3. `have` / `let` with `letDecl`
  if let some letDecl := findDirectOrNullChildByKind stx ``Lean.Parser.Term.letDecl then
    if letDecl.getNumArgs > 0 then
      let declBody := letDecl[0]
      if declBody.getNumArgs >= 2 then
        let rawBinder := extractSyntaxCleanLabel fileMap declBody[0]
        let binder := if rawBinder.isEmpty then "this" else truncateChars rawBinder 22
        let valStx := declBody[declBody.getNumArgs - 1]!
        let valKind := valStx.getKind
        if (valKind == ``Lean.Parser.Term.byTactic || valKind == ``Lean.Parser.Term.byTactic') && valStx.getNumArgs >= 1 then
          let byAtom := valStx[0]
          let ownRaw := match stx.getPos? true, byAtom.getTailPos? true with
            | some sp, some bp =>
              let h := dedentSourceSlice fileMap sp bp baseIndent
              if h.isEmpty then cleanTac else h
            | _, _ => cleanTac
          let labels :=
            if allSpawned.length >= 2 then
              allSpawned.map fun g =>
                let isInner := entryGoals.contains g || (entryGoals.isEmpty && some g == allSpawned.head?)
                (g, if isInner then s!"prove {binder}" else s!"with {binder}")
            else []
          return (ownRaw, "", labels)

  -- 4. `suffices` (`Lean.Parser.Tactic.tacticSuffices_`)
  if kStr.endsWith "tacticSuffices_" && stx.getNumArgs >= 2 then
    let suffDecl := stx[1]
    if suffDecl.getNumArgs >= 3 then
      let optBinder := suffDecl[0]
      let binder :=
        if (optBinder.getPos? true).isSome then
          let bNode := if optBinder.getNumArgs > 0 then optBinder[0] else optBinder
          let rawB := extractSyntaxCleanLabel fileMap bNode
          if rawB.isEmpty then "this" else truncateChars rawB 22
        else "this"
      let bodyStx := suffDecl[2]
      let bodyKind := bodyStx.getKind
      if (bodyKind == ``Lean.Parser.Term.byTactic' || bodyKind == ``Lean.Parser.Term.byTactic) && bodyStx.getNumArgs >= 1 then
        let byAtom := bodyStx[0]
        let ownRaw := match stx.getPos? true, byAtom.getTailPos? true with
          | some sp, some bp =>
            let h := dedentSourceSlice fileMap sp bp baseIndent
            if h.isEmpty then cleanTac else h
          | _, _ => cleanTac
        let labels :=
          if allSpawned.length >= 2 then
            allSpawned.map fun g =>
              let isInner := entryGoals.contains g || (entryGoals.isEmpty && some g == allSpawned.head?)
              (g, if isInner then s!"with {binder}" else s!"prove {binder}")
          else []
        return (ownRaw, "", labels)

  return (defaultOwn, "", [])

partial def findDirectChildTacticGoal (children : PersistentArray InfoTree) : Option MVarId :=
  children.toList.findSome? fun ch =>
    match ch with
    | .context _ sub => findDirectChildTacticGoal (PersistentArray.empty.push sub)
    | .node (.ofTacticInfo cti) _ => cti.goalsBefore.head?
    | _ => none

partial def collectSteps
    (fileMap : FileMap)
    (ctxOpt : Option ContextInfo)
    (tree : InfoTree)
    : IO (List StepRecord) := do
  match tree with
  | .context pctx child =>
    let nextCtx := pctx.mergeIntoOuter? ctxOpt
    collectSteps fileMap nextCtx child
  | .hole _ =>
    pure []
  | .node info children =>
    match info, ctxOpt with
    | .ofTacticInfo ti, some ctx =>
      let kind := ti.stx.getKind
      let posOpt := ti.stx.getPos? true
      let rawReprint := (ti.stx.reprint.getD "").trimAscii.toString

      let kStr := kind.toString
      if posOpt.isNone || isWrapperKind kind then
        let mut acc : List StepRecord := []
        for ch in children.toList do
          let sub ← collectSteps fileMap (some ctx) ch
          acc := acc ++ sub
        return acc

      -- Transparent `case tag x => seq` block: resolves the focused goal in `ti.goalsBefore`
      -- (even when `case` arms are written out of constructor order or rename binders) and
      -- attaches `case tag x` directly as the branch label of the arm's entry step.
      if (kStr.endsWith ".case" || kStr.endsWith ".case'") && ti.stx.getNumArgs >= 3 then
        let mut childSteps : List StepRecord := []
        for ch in children.toList do
          let sub ← collectSteps fileMap (some ctx) ch
          childSteps := childSteps ++ sub
        let hdrEnd := ti.stx[1].getTailPos? true <|> ti.stx[2].getPos? true
        let caseLbl := match ti.stx.getPos? true, hdrEnd with
          | some sp, some ep => collapseWsLabel (String.Pos.Raw.extract fileMap.source sp ep)
          | _, _ => ""
        let innerGoalOpt := (childSteps.head?.map (·.goalMVar)) <|> findDirectChildTacticGoal children
        let consumedGoalOpt := (ti.goalsBefore.filter (!ti.goalsAfter.contains ·)).head?
        let targetGoalOpt := match innerGoalOpt with
          | some ig => if ti.goalsBefore.contains ig then some ig else (consumedGoalOpt <|> ti.goalsBefore.head?)
          | none => consumedGoalOpt <|> ti.goalsBefore.head?
        if !childSteps.isEmpty then
          match innerGoalOpt, targetGoalOpt with
          | some ig, some tg =>
            let mut taggedFirst := false
            let mut remapped : List StepRecord := []
            for st in childSteps do
              if !taggedFirst && st.goalMVar == ig then
                taggedFirst := true
                let nextLbl := if st.selfBranchLabel.isEmpty then caseLbl else st.selfBranchLabel
                let dispOpt := st.displayMVar <|> (if ig != tg then some ig else none)
                remapped := remapped ++ [{ st with goalMVar := tg, displayMVar := dispOpt, selfBranchLabel := nextLbl }]
              else
                remapped := remapped ++ [st]
            return remapped
          | _, _ =>
            return childSteps
        else if let some tg := targetGoalOpt then
          let rngCase := syntaxRangeOf fileMap ti.stx true
          let lnCase := rngCase.map (·.startLine) |>.getD 0
          let indCase := match ti.stx.getPos? true, rngCase with
            | some sp, some r => runeCol0At fileMap r.startLine sp
            | _, some r       => r.startCol - 1
            | _, none         => 0
          let otherBefore := ti.goalsBefore.filter (· != tg)
          let spawnedAfter := dedupMVars (ti.goalsAfter.filter (fun g => !otherBefore.contains g && g != tg))
          let cleanCase := if caseLbl.isEmpty then firstLineClean rawReprint else caseLbl
          return [{
            goalMVar          := tg
            displayMVar       := innerGoalOpt.filter (· != tg)
            spawnedMVars      := spawnedAfter
            tacticLabel       := cleanCase
            rawTactic         := cleanCase
            selfBranchLabel   := caseLbl
            childBranchLabels := []
            ruleName          := truncateChars cleanCase 20
            ruleKind          := "structural"
            isSorry           := false
            sourceLine        := lnCase
            indent            := indCase
            range             := rngCase
            ctxBefore         := ctx
            mctxBefore        := ti.mctxBefore
            mctxAfter         := ti.mctxAfter
          }]

      let rngOpt := syntaxRangeOf fileMap ti.stx true
      let line := match rngOpt with
        | some r => r.startLine
        | none => 0
      let baseIndent := match ti.stx.getPos? true, rngOpt with
        | some sp, some r => runeCol0At fileMap r.startLine sp
        | _, some r       => r.startCol - 1
        | _, none         => 0
      let defaultOwn := match ti.stx.getPos? true, ti.stx.getTailPos? true with
        | some sp, some ep =>
          let s := dedentSourceSlice fileMap sp ep baseIndent
          if s.isEmpty then (if rawReprint.isEmpty then "" else rawReprint) else s
        | _, _ => rawReprint
      let cleanTac := firstLineClean (if defaultOwn.isEmpty then rawReprint else defaultOwn)
      let (head, _) := splitTacticHead cleanTac

      match ti.goalsBefore with
      | [] => pure []
      | g0 :: restBefore =>
        let (ruleName, ruleKind, isSorry) := classifyTactic kind cleanTac
        let directAfter := ti.goalsAfter.filter (fun g => !restBefore.contains g && g != g0)
        let mkStep (spawned : List MVarId) (ownRaw selfLbl : String) (childLbls : List (MVarId × String)) : StepRecord := {
          goalMVar          := g0
          spawnedMVars      := spawned
          tacticLabel       := cleanTac
          rawTactic         := if ownRaw.isEmpty then cleanTac else ownRaw
          selfBranchLabel   := selfLbl
          childBranchLabels := childLbls
          ruleName          := ruleName
          ruleKind          := ruleKind
          isSorry           := isSorry
          sourceLine        := line
          indent            := baseIndent
          range             := rngOpt
          ctxBefore         := ctx
          mctxBefore        := ti.mctxBefore
          mctxAfter         := ti.mctxAfter
        }

        if isCompoundKind kind head then
          let mut childSteps : List StepRecord := []
          for ch in children.toList do
            let sub ← collectSteps fileMap (some ctx) ch
            childSteps := childSteps ++ sub

          let producedInside := childSteps.foldl (fun acc s => acc ++ s.spawnedMVars) []
          let entryGoals := dedupMVars <|
            (childSteps.map (·.goalMVar)).filter (fun g =>
              g != g0 && !restBefore.contains g && !producedInside.contains g)

          let allSpawned := dedupMVars (entryGoals ++ directAfter)
          let (ownRaw, selfLbl, childLbls) :=
            decomposeCompoundStepSyntax fileMap ti.stx baseIndent defaultOwn cleanTac children g0 restBefore entryGoals allSpawned childSteps
          return mkStep allSpawned ownRaw selfLbl childLbls :: childSteps
        else
          -- Atomic / Macro leaf tactic: do NOT descend into internal macro expansions (`rw`, `simp`, `omega`)
          return [mkStep (dedupMVars directAfter) defaultOwn "" []]
    | _, _ =>
      let mut acc : List StepRecord := []
      for ch in children.toList do
        let sub ← collectSteps fileMap ctxOpt ch
        acc := acc ++ sub
      return acc

partial def exprGoalHead (e : Expr) : String :=
  match e.consumeMData with
  | .forallE _ _ b _ =>
    if b.hasLooseBVars then "∀" else "→"
  | .letE _ _ _ b _ =>
    exprGoalHead b
  | other =>
    match other.getAppFn.consumeMData with
    | .const nm _ => nm.eraseMacroScopes.toString
    | .fvar fid => s!"fvar:{fid.name}"
    | .bvar _ | .mvar _ => "*"
    | .sort _ => "Sort"
    | _ => ""

partial def exprConclusionHead (e : Expr) : String :=
  match e.consumeMData with
  | .forallE _ _ b _ => exprConclusionHead b
  | .letE _ _ _ b _ => exprConclusionHead b
  | other => exprGoalHead other

-- Pretty-prints a goal MVarId's local hypotheses Γ and target φ inside its recorded MetavarContext
def formatGoalState
    (ctx : ContextInfo)
    (mctx : MetavarContext)
    (mvarId : MVarId)
    (baseFVars : List FVarId)
    : IO (List HypOut × List HypOut × String × String × String × List String × Bool) := do
  match mctx.findDecl? mvarId with
  | none => pure ([], [], "⊤", "True", "True", [], false)
  | some decl =>
    let ctxWithM := { ctx with mctx := mctx }
    ctxWithM.runMetaM decl.lctx do
      let mut visibleDecls : List LocalDecl := []
      for ldecl in decl.lctx do
        if !ldecl.isImplementationDetail && !ldecl.isAuxDecl then
          visibleDecls := visibleDecls ++ [ldecl]
      let mut hyps : List HypOut := []
      let mut typeParams : List HypOut := []
      let mut idx := 0
      for ldecl in visibleDecls do
        let tp ← instantiateMVars ldecl.type
        let tpFmt ← ppExpr tp
        let shadowed := (visibleDecls.drop (idx + 1)).any (fun later => later.userName == ldecl.userName)
        let baseNm := ldecl.userName.eraseMacroScopes.toString
        let accessible := !ldecl.userName.isAnonymous && !ldecl.userName.hasMacroScopes && !shadowed && !baseNm.isEmpty && baseNm != "[anonymous]"
        let isTypeParam := tp.isSort
        if isTypeParam then
          if accessible then
            typeParams := typeParams ++ [{
              name := ldecl.userName.toString
              type := tpFmt.pretty
            }]
        else
          let dispNm :=
            if !accessible then
              if baseNm.isEmpty || baseNm == "[anonymous]" then "x✝" else s!"{baseNm}✝"
            else
              ldecl.userName.toString
          let valStr ← match ldecl.value? with
            | some v =>
              let vInst ← instantiateMVars v
              pure (← ppExpr vInst).pretty
            | none => pure ""
          hyps := hyps ++ [{
            name           := dispNm
            type           := tpFmt.pretty
            value          := valStr
            typeHead       := exprGoalHead tp
            conclusionHead := exprConclusionHead tp
            isNew          := !baseFVars.contains ldecl.fvarId
          }]
        idx := idx + 1
      let targetInst ← instantiateMVars decl.type
      let isProp ← Meta.isProp targetInst
      let goalFmt ← ppExpr targetInst
      let gHead := exprGoalHead targetInst
      let cHead := exprConclusionHead targetInst
      let rawMVars := collectUnassignedExprMVars mctx targetInst
      let mut mvarNames : List String := []
      for mid in rawMVars do
        if let some mdecl := mctx.findDecl? mid then
          let nm := if mdecl.userName.isAnonymous then s!"?m.{mid.name}" else s!"?{mdecl.userName}"
          if !mvarNames.contains nm then mvarNames := mvarNames ++ [nm]
      pure (hyps, typeParams, goalFmt.pretty, gHead, cHead, mvarNames, !isProp)

partial def findRootByGoal (ctxOpt : Option ContextInfo) (tree : InfoTree) : Option (MVarId × ContextInfo × MetavarContext × MetavarContext) :=
  match tree with
  | .context pctx child => findRootByGoal (pctx.mergeIntoOuter? ctxOpt) child
  | .hole _ => none
  | .node info children =>
    match info, ctxOpt with
    | .ofTacticInfo ti, some ctx =>
      if ti.stx.getKind.toString.endsWith "byTactic" && (ti.stx.getPos? true).isSome then
        match ti.goalsBefore.head? with
        | some g => some (g, ctx, ti.mctxBefore, ti.mctxAfter)
        | none => none
      else
        children.toList.findSome? (findRootByGoal (some ctx))
    | _, _ =>
      children.toList.findSome? (findRootByGoal ctxOpt)

partial def collectTermInfoConstantsAndSorry (tree : InfoTree) : List Name × Bool :=
  match tree with
  | .context _ ch => collectTermInfoConstantsAndSorry ch
  | .hole _ => ([], false)
  | .node info children =>
    let (hereConsts, hereSorry) := match info with
      | .ofTermInfo ti => (ti.expr.getUsedConstants.toList, ti.expr.hasSorry)
      | _ => ([], false)
    children.toList.foldl (fun (cs, hs) ch =>
      let (subCs, subHs) := collectTermInfoConstantsAndSorry ch
      (cs ++ subCs, hs || subHs)
    ) (hereConsts, hereSorry)

partial def collectDeclCommandTrees (tree : InfoTree) : List (Syntax × InfoTree) :=
  match tree with
  | .context pctx child =>
    (collectDeclCommandTrees child).map fun (stx, sub) => (stx, .context pctx sub)
  | .node (.ofCommandInfo ci) children =>
    let ck := ci.stx.getKind
    let isLemma := match ck with | .str _ "lemma" => true | _ => false
    if ck == `Lean.Parser.Command.declaration || isLemma then
      [(ci.stx, tree)]
    else
      children.toList.flatMap collectDeclCommandTrees
  | .node _ children =>
    children.toList.flatMap collectDeclCommandTrees
  | .hole _ => []

def extractDeclHeader (stx : Syntax) : Option (String × String) := do
  let sk := stx.getKind
  let isTopLemma := match sk with | .str _ "lemma" => true | _ => false
  if isTopLemma then
    if stx.getNumArgs >= 2 then
      let grp := stx[1]
      let declId := if grp.getNumArgs >= 2 then grp[1] else grp
      let idNode := if declId.getKind == `Lean.Parser.Command.declId then declId[0] else declId
      let nm := idNode.getId.eraseMacroScopes.toString
      if nm.isEmpty || nm == "[anonymous]" then none else some ("theorem", nm)
    else
      none
  else
    if sk != `Lean.Parser.Command.declaration then none
    let decl := stx[1]
    let dk := decl.getKind
    let isDeclLemma := match dk with | .str _ "lemma" => true | _ => false
    let declKindOpt : Option String :=
      if dk == `Lean.Parser.Command.theorem || isDeclLemma then
        some "theorem"
      else if dk == `Lean.Parser.Command.example then
        some "example"
      else if dk == `Lean.Parser.Command.definition || dk == `Lean.Parser.Command.abbrev then
        let hasByBody := decl.getArgs.any fun a =>
          a.getKind == `Lean.Parser.Command.declValSimple && a[1].getKind == `Lean.Parser.Term.byTactic
        if hasByBody then some "def" else none
      else
        none
    let declKind ← declKindOpt
    if declKind == "example" then
      some ("example", "example")
    else
      let declId := decl[1]
      let idNode := if declId.getKind == `Lean.Parser.Command.declId then declId[0] else declId
      let nm := idNode.getId.toString
      if nm.isEmpty || nm == "[anonymous]" then none else some (declKind, nm)

structure CacheEntry where
  key              : String
  env              : Environment
  userNotKinds     : NameSet := {}
  importedTheorems : List TreeOut := []

structure EnvCache where
  initEnv         : Option Environment := none
  totalPinnedMods : Nat := 0
  entries         : List CacheEntry := []

def altHeaderCacheKey (key : String) : Option String :=
  if key.startsWith "full:std:" then
    some ("full:hdr:" ++ (key.drop 9).toString)
  else if key.startsWith "full:hdr:" then
    some ("full:std:" ++ (key.drop 9).toString)
  else if key.startsWith "proof-only:std:" then
    some ("proof-only:hdr:" ++ (key.drop 15).toString)
  else if key.startsWith "proof-only:hdr:" then
    some ("proof-only:std:" ++ (key.drop 15).toString)
  else
    none

def lookupEnvCache (cacheRef : IO.Ref EnvCache) (key : String) : IO (Option (Environment × NameSet × List TreeOut)) := do
  let cur ← cacheRef.get
  if key.isEmpty then
    return cur.initEnv.map (fun e => (e, {}, []))
  match cur.entries.find? (fun e => e.key == key) with
  | some hit =>
    let rest := cur.entries.filter (fun e => e.key != key)
    cacheRef.set { cur with entries := hit :: rest }
    return some (hit.env, hit.userNotKinds, hit.importedTheorems)
  | none =>
    match altHeaderCacheKey key with
    | none => return none
    | some altKey =>
      match cur.entries.find? (fun e => e.key == altKey) with
      | none => return none
      | some hit =>
        let rest := cur.entries.filter (fun e => e.key != altKey)
        cacheRef.set { cur with entries := hit :: rest }
        return some (hit.env, hit.userNotKinds, hit.importedTheorems)

def prepareForUncachedHeaderLoad (cacheRef : IO.Ref EnvCache) (reqLoadsRef : IO.Ref Nat) : IO Unit := do
  let loadsInReq ← reqLoadsRef.get
  let cur ← cacheRef.get
  -- `processHeader` permanently pins compacted `.olean` regions at fixed virtual addresses until OS
  -- process exit; loading another large import graph in the same process collides with those addresses
  -- and relocates into anonymous heap. Exit cleanly on the *first* cache miss of a new request once
  -- >= 800 modules were pinned by prior requests so `bridge.go` transparently respawns a fresh worker,
  -- while never exiting mid-request (`loadsInReq > 0`) after this request already loaded a header.
  if loadsInReq == 0 && cur.totalPinnedMods >= 800 then
    IO.Process.exit 0
  reqLoadsRef.set (loadsInReq + 1)

def recordHeaderLoad (cacheRef : IO.Ref EnvCache) (mode : WorkerMode) (env : Environment) (hadErr : Bool := false) : IO Unit := do
  -- Even when `processHeader` fails on a trailing missing module and returns an empty `Environment`
  -- (`moduleNames.size == 0`), C++ `importModules` has already mapped preceding `.olean` modules into
  -- virtual memory; attribute >= 800 pinned modules in `full` mode so the next uncached header recycles
  -- cleanly instead of relocating repeated Mathlib loads into anonymous heap.
  let pinned :=
    if env.header.moduleNames.size > 0 then env.header.moduleNames.size
    else if hadErr && mode == .full then 800
    else 0
  cacheRef.modify fun cur => { cur with totalPinnedMods := cur.totalPinnedMods + pinned }

def insertEnvCache
    (cacheRef : IO.Ref EnvCache)
    (key : String)
    (env : Environment)
    (userNotKinds : NameSet := {})
    (importedTheorems : List TreeOut := [])
    : IO Unit := do
  let cur ← cacheRef.get
  if key.isEmpty then
    cacheRef.set { cur with initEnv := some env }
  else
    let rest := cur.entries.filter (fun e => e.key != key)
    cacheRef.set { cur with entries := ({ key := key, env := env, userNotKinds := userNotKinds, importedTheorems := importedTheorems } :: rest).take 24 }

unsafe def initWarmEnv : IO Environment := do
  enableInitializersExecution
  let warmCtx := Parser.mkInputContext "" "<warmup>"
  let (whdr, _, wmsgs) ← Parser.parseHeader warmCtx
  let (we, _) ← processHeader whdr {} wmsgs warmCtx
  return we

-- ─── Proof-Only Mode: Closed Syntax Allowlist, `autoParam` Guard & Axiom Tracking ───

def mkDiagnosticAtSyntax (fileMap : FileMap) (stx : Syntax) (severity : String) (msg : String) : DiagnosticOut :=
  match syntaxRangeOf fileMap stx false with
  | some r => {
      startByte := r.startByte
      endByte   := r.endByte
      line      := r.startLine
      column    := r.startCol
      endLine   := r.endLine
      endColumn := r.endCol
      severity  := severity
      message   := msg
    }
  | none => {
      line     := 1
      column   := 1
      severity := severity
      message  := msg
    }

def allowedTopCommandKinds : List Name := [
  `Lean.Parser.Command.declaration,
  `Lean.Parser.Command.namespace,
  `Lean.Parser.Command.section,
  `Lean.Parser.Command.end,
  `Lean.Parser.Command.variable,
  `Lean.Parser.Command.universe,
  `Lean.Parser.Command.open,
  `Lean.Parser.Command.include,
  `Lean.Parser.Command.omit,
  `Lean.Parser.Command.mutual,
  `Lean.Parser.Command.in,
  `Lean.Parser.Command.set_option,
  `Lean.Parser.Command.attribute,
  `Lean.Parser.Command.deriving,
  `Lean.Parser.Command.notation,
  `Lean.Parser.Command.mixfix,
  `Lean.Parser.Command.moduleDoc,
  `Lean.Parser.Command.check,
  `Lean.Parser.Command.print,
  `Lean.Parser.Command.printAxioms,
  `Lean.Parser.Command.printEqns,
  `Lean.Parser.Command.printSig,
  `Lean.Parser.Command.eoi
]

def allowedDeclSubKinds : List Name := [
  `Lean.Parser.Command.theorem,
  `Lean.Parser.Command.definition,
  `Lean.Parser.Command.abbrev,
  `Lean.Parser.Command.example,
  `Lean.Parser.Command.inductive,
  `Lean.Parser.Command.classInductive,
  `Lean.Parser.Command.structure,
  `Lean.Parser.Command.instance,
  `Lean.Parser.Command.axiom
]

def allowedSimpleAttrs : List Name := [
  `reducible, `semireducible, `irreducible, `implicit_reducible, `instance_reducible,
  `inline, `noinline, `always_inline, `inline_if_reduce, `macro_inline,
  `elab_as_elim, `match_pattern, `refl, `symm, `congr, `deprecated
]

def allowedDerivingClasses : List Name := [
  `DecidableEq, `BEq, `Repr, `Inhabited, `Nonempty, `Ord, `Hashable, `LawfulBEq, `ReflBEq, `ToString
]

def allowedSetOptions : List Name := [
  `pp.all, `pp.universes, `pp.notation, `pp.explicit, `pp.coercions,
  `pp.numeralTypes, `pp.natLit, `pp.beta, `pp.fullNames, `pp.privateNames,
  `pp.funBinderTypes, `pp.letVarTypes, `pp.piBinderTypes, `pp.parens,
  `pp.proofs, `pp.instances, `pp.instanceTypes, `pp.deepTerms, `pp.maxSteps,
  `pp.width, `pp.structureInstances, `pp.fieldNotation,
  `linter.unusedVariables, `linter.deprecated, `linter.unusedTactic,
  `linter.unreachableTactic, `linter.unusedSimpArgs,
  `autoImplicit, `relaxedAutoImplicit, `hygiene
]

def simpAllowedConfigNames : List Name := [
  `arith, `decide, `zeta, `zetaDelta, `beta, `eta, `iota, `proj,
  `contextual, `singlePass, `failIfUnchanged, `ground, `onlyContextual,
  `autoUnfold, `implicitDefEqProofs, `letToHave, `maxSteps, `maxDischargeDepth
]

def allowedTacticConfigs : List (Name × List Name) := [
  (`Lean.Parser.Tactic.decide, [`revert, `kernel, `zetaReduce]),
  (`Lean.Parser.Tactic.simp, simpAllowedConfigNames),
  (`Lean.Parser.Tactic.simpAll, simpAllowedConfigNames),
  (`Lean.Parser.Tactic.simpa, simpAllowedConfigNames),
  (`Lean.Parser.Tactic.simpaArgsRest, simpAllowedConfigNames),
  (`Lean.Parser.Tactic.dsimp, simpAllowedConfigNames),
  (`Lean.Parser.Tactic.omega, [`splitNatSub, `splitNatAbs]),
  (`Lean.Parser.Tactic.lia, [`splitNatSub, `splitNatAbs]),
  (`Lean.Parser.Tactic.rwSeq, [`occs]),
  (`Lean.Parser.Tactic.rewriteSeq, [`occs]),
  (`Lean.Parser.Tactic.apply, [`newGoals, `synthAssignedInstances, `allowSynthFailures])
]

-- Closed set of every SyntaxNodeKind permitted anywhere inside a command in `proof-only` mode.
def allowedSyntaxKindsList : List Name := [
  -- Structural, primitive literals, binders & tokens
  `null, `ident, `str, `num, `rawNatLit, `hexnum, `scientific, `char, `name,
  `fieldIdx, `group, `choice, `hygieneInfo, `patternIgnore, `interpolatedStrKind,
  `Lean.binderIdent, `Lean.explicitBinders, `Lean.bracketedExplicitBinders,
  `Lean.unbracketedExplicitBinders, `Lean.cdot, `Lean.cdotTk,
  `precArg, `precLead, `precMax, `precMin, `precMin1,
  `prioDefault, `prioHigh, `prioLow, `prioMid, `«prec(_)», `«prio(_)»,
  `Lean.Parser.precedence, `Lean.Parser.Syntax.addPrec, `Lean.Parser.Syntax.subPrec, `Lean.Parser.Syntax.numPrec,
  `token.all, `token.true, `token.false, `token.« <-», `token.« ←», `token.«*»,
  `token.«->», `token.«.», `token.«<-», `token.«<=», `token.«=>», `token.«·»,
  `token.«←», `token.«→», `token.«⇐», `token.«⇒», `token.«⊢»,

  -- Universe levels
  `Lean.Parser.Level.addLit, `Lean.Parser.Level.hole, `Lean.Parser.Level.imax,
  `Lean.Parser.Level.max, `Lean.Parser.Level.paren,

  -- Commands, declarations & benign modifiers (`unsafe`, `partial`, `meta`, `public`, `opaque` excluded)
  `Lean.Parser.Command.declaration, `Lean.Parser.Command.theorem, `Lean.Parser.Command.definition,
  `Lean.Parser.Command.abbrev, `Lean.Parser.Command.example, `Lean.Parser.Command.inductive,
  `Lean.Parser.Command.classInductive, `Lean.Parser.Command.structure, `Lean.Parser.Command.structureTk,
  `Lean.Parser.Command.classTk, `Lean.Parser.Command.instance, `Lean.Parser.Command.axiom,
  `Lean.Parser.Command.ctor, `Lean.Parser.Command.declId, `Lean.Parser.Command.declModifiers,
  `Lean.Parser.Command.declSig, `Lean.Parser.Command.optDeclSig, `Lean.Parser.Command.declValSimple,
  `Lean.Parser.Command.declValEqns, `Lean.Parser.Command.whereStructInst, `Lean.Parser.Command.structCtor,
  `Lean.Parser.Command.structFields, `Lean.Parser.Command.structExplicitBinder,
  `Lean.Parser.Command.structImplicitBinder, `Lean.Parser.Command.structInstBinder,
  `Lean.Parser.Command.structSimpleBinder, `Lean.Parser.Command.structParent,
  `Lean.Parser.Command.extends, `Lean.Parser.Command.optDeriving, `Lean.Parser.Command.deriving,
  `Lean.Parser.Command.derivingClass, `Lean.Parser.Command.computedField, `Lean.Parser.Command.computedFields,
  `Lean.Parser.Command.namespace, `Lean.Parser.Command.section, `Lean.Parser.Command.sectionHeader,
  `Lean.Parser.Command.end, `Lean.Parser.Command.variable, `Lean.Parser.Command.universe,
  `Lean.Parser.Command.open, `Lean.Parser.Command.openSimple, `Lean.Parser.Command.openOnly,
  `Lean.Parser.Command.openHiding, `Lean.Parser.Command.openRenaming, `Lean.Parser.Command.openRenamingItem,
  `Lean.Parser.Command.openScoped, `Lean.Parser.Command.include, `Lean.Parser.Command.omit,
  `Lean.Parser.Command.mutual, `Lean.Parser.Command.in, `Lean.Parser.Command.set_option,
  `Lean.Parser.Command.attribute, `Lean.Parser.Command.eraseAttr, `Lean.Parser.Command.moduleDoc,
  `Lean.Parser.Command.docComment, `Lean.Parser.Command.commentBody,
  `Lean.Parser.Command.private, `Lean.Parser.Command.protected,
  `Lean.Parser.Command.noncomputable, `Lean.Parser.Command.nonrec,
  `Lean.Parser.Command.namedName, `Lean.Parser.Command.namedPrio,
  `Lean.Parser.Command.identPrec,
  `Lean.Parser.Command.prefix, `Lean.Parser.Command.postfix,
  `Lean.Parser.Command.infix, `Lean.Parser.Command.infixl, `Lean.Parser.Command.infixr,
  `Lean.Parser.Command.check, `Lean.Parser.Command.print, `Lean.Parser.Command.printAxioms,
  `Lean.Parser.Command.printEqns, `Lean.Parser.Command.printSig, `Lean.Parser.Command.eoi,

  -- Safe attribute nodes (`extern`, `export`, `macro`, `simproc*`, `cbv_eval` excluded)
  `Lean.Parser.Term.attributes, `Lean.Parser.Term.attrInstance, `Lean.Parser.Term.attrKind,
  `Lean.Parser.Term.local, `Lean.Parser.Term.scoped,
  `Lean.Parser.Attr.simple, `Lean.Parser.Attr.simp, `Lean.Parser.Attr.instance,
  `Lean.Parser.Attr.class, `Lean.Parser.Attr.default_instance, `Lean.Parser.Attr.ext, `Lean.Attr.coe,

  -- Termination clauses (`partialFixpoint`, `inductiveFixpoint`, `coinductiveFixpoint` excluded)
  `Lean.Parser.Termination.suffix, `Lean.Parser.Termination.terminationBy,
  `Lean.Parser.Termination.terminationBy?, `Lean.Parser.Termination.decreasingBy,

  -- Terms, binders, pattern matching & `calc` (`unsafe`, `byElab`, `includeStr`, `binderTactic`, `do`, `quot` excluded)
  `Lean.Parser.Term.anonymousCtor, `Lean.Parser.Term.app, `Lean.Parser.Term.arrow,
  `Lean.Parser.Term.basicFun, `Lean.Parser.Term.binderDefault, `Lean.Parser.Term.binop,
  `Lean.Parser.Term.binop_lazy, `Lean.Parser.Term.binrel, `Lean.Parser.Term.binrel_no_prop,
  `Lean.Parser.Term.byTactic, `Lean.Parser.Term.byTactic', `Lean.Parser.Term.cdot,
  `Lean.Parser.Term.depArrow, `Lean.Parser.Term.dotIdent, `Lean.Parser.Term.ellipsis,
  `Lean.Parser.Term.optEllipsis, `Lean.Parser.Term.explicit, `Lean.Parser.Term.explicitBinder,
  `Lean.Parser.Term.explicitUniv, `Lean.Parser.Term.forall, `Lean.Parser.Term.fromTerm,
  `Lean.Parser.Term.fun, `Lean.Parser.Term.generalizingParam, `Lean.Parser.Term.have,
  `Lean.Parser.Term.haveI, `Lean.Parser.Term.hole, `Lean.Parser.Term.hygienicLParen,
  `Lean.Parser.Term.implicitBinder, `Lean.Parser.Term.inaccessible, `Lean.Parser.Term.inferInstanceAs,
  `Lean.Parser.Term.instBinder, `Lean.Parser.Term.leftact, `Lean.Parser.Term.rightact,
  `Lean.Parser.Term.let, `Lean.Parser.Term.letConfig, `Lean.Parser.Term.letDecl,
  `Lean.Parser.Term.letEqnsDecl, `Lean.Parser.Term.letI, `Lean.Parser.Term.letId,
  `Lean.Parser.Term.letIdDecl, `Lean.Parser.Term.letIdDeclNoBinders, `Lean.Parser.Term.letNegOpt,
  `Lean.Parser.Term.letOptEq, `Lean.Parser.Term.letOptGeneralize, `Lean.Parser.Term.letOptNondep,
  `Lean.Parser.Term.letOptUsedOnly, `Lean.Parser.Term.letOptZeta, `Lean.Parser.Term.letOpts,
  `Lean.Parser.Term.letPatDecl, `Lean.Parser.Term.letPosOpt, `Lean.Parser.Term.letRecDecl,
  `Lean.Parser.Term.letRecDecls, `Lean.Parser.Term.let_delayed, `Lean.Parser.Term.let_fun,
  `Lean.Parser.Term.letrec, `Lean.Parser.Term.match, `Lean.Parser.Term.matchAlt,
  `Lean.Parser.Term.matchAlts, `Lean.Parser.Term.matchAltsWhereDecls, `Lean.Parser.Term.matchDiscr,
  `Lean.Parser.Term.motive, `Lean.Parser.Term.namedArgument, `Lean.Parser.Term.namedPattern,
  `Lean.Parser.Term.noImplicitLambda, `Lean.Parser.Term.nofun, `Lean.Parser.Term.noindex,
  `Lean.Parser.Term.nomatch, `Lean.Parser.Term.open, `Lean.Parser.Term.paren,
  `Lean.Parser.Term.pipeProj, `Lean.Parser.Term.proj, `Lean.Parser.Term.prop,
  `Lean.Parser.Term.set_option, `Lean.Parser.Term.show, `Lean.Parser.Term.sorry,
  `Lean.Parser.Term.sort, `Lean.Parser.Term.strictImplicitBinder, `Lean.Parser.Term.structInst,
  `Lean.Parser.Term.structInstArrayRef, `Lean.Parser.Term.structInstDefault,
  `Lean.Parser.Term.structInstField, `Lean.Parser.Term.structInstFieldDef,
  `Lean.Parser.Term.structInstFieldEqns, `Lean.Parser.Term.structInstFields,
  `Lean.Parser.Term.structInstLVal, `Lean.Parser.Term.subst, `Lean.Parser.Term.suffices,
  `Lean.Parser.Term.sufficesDecl, `Lean.Parser.Term.syntheticHole, `Lean.Parser.Term.tuple,
  `Lean.Parser.Term.type, `Lean.Parser.Term.typeAscription, `Lean.Parser.Term.typeOf,
  `Lean.Parser.Term.typeSpec, `Lean.Parser.Term.unop, `Lean.Parser.Term.valueOf,
  `Lean.Parser.Term.whereDecls,
  `termIfThenElse, `termDepIfThenElse, `termIfLet, `boolIfThenElse,
  `coeNotation, `coeFunNotation, `coeSortNotation, `termS!_,
  `Lean.calc, `Lean.calcFirstStep, `Lean.calcStep, `Lean.calcSteps, `Lean.calcTactic,
  `Lean.«binderPred<_», `Lean.«binderPred>_», `Lean.«binderPred∈_», `Lean.«binderPred∉_»,
  `Lean.«binderPred≠_», `Lean.«binderPred≤_», `Lean.«binderPred≥_», `Lean.«binderPred⊂_»,
  `Lean.«binderPred⊃_», `Lean.«binderPred⊆_», `Lean.«binderPred⊇_»,
  `Lean.«termSatisfies_binder_pred%__», `Lean.«term_Matches_|»,
  `Lean.«term∀__,_», `Lean.«term∃__,_»,

  -- Standard `Init` & `Std` mathematical, logical, and collection operator notations
  `«term#[_,]», `«term%[_|_]», `«term-_», `«termExists_,_», `«term[_]»,
  `«term_!=_», `«term_$__», `«term_%_», `«term_&&&_», `«term_&&_», `«term_*>_»,
  `«term_*_», `«term_++_», `«term_+_», `«term_-_», `«term_/_», `«term_::_»,
  `«term_<$>_», `«term_<&&>_», `«term_<&>_», `«term_<*>_», `«term_<*_», `«term_<->_»,
  `«term_<<<_», `«term_<=<_», `«term_<=_», `«term_<_», `«term_<|>_», `«term_<|_»,
  `«term_<||>_», `«term_=<<_», `«term_==_», `«term_=_», `«term_>=>_», `«term_>=_»,
  `«term_>>=_», `«term_>>>_», `«term_>>_», `«term_>_», `«term_\_», `«term_^^^_»,
  `«term_^_», `«term__[_]'_», `«term__[_]_!», `«term__[_]_?», `«term__[_]»,
  `«term_|>_», `«term_||_», `«term_|||_», `«term_×'__1», `«term_×'_»,
  `«term_×__1», `«term_×_», `«term_•_», `«term_⁻¹», `«term_↔_», `«term_∈_»,
  `«term_∉_», `«term_∘_», `«term_∣_», `«term_∧_», `«term_∨_», `«term_∩_»,
  `«term_∪_», `«term_≈_», `«term_≍_», `«term_≠_», `«term_≤_», `«term_≥_»,
  `«term_⊂_», `«term_⊃_», `«term_⊆_», `«term_⊇_», `«term_⊕'_», `«term_⊕_»,
  `«term{_:_//_}», `«term{_}», `«term{}», `«term~~~_», `«term¬_»,
  `«termΣ'_,_», `«termΣ_,_», `«term‹_›», `«term∃_,_», `«term∅», `«term∎»,
  `Array.«term__[:_]», `Array.«term__[_:]», `Array.«term__[_:_]», `Array.«term_~_»,
  `BitVec.«term__#'__», `BitVec.«term__#__», `Bool.«term_^^_», `Int.«term-[_+1]»,
  `List.«term_<+:_», `List.«term_<+_», `List.«term_<:+:_», `List.«term_<:+_», `List.«term_~_»,
  `Rat.«term_/._», `Vector.«term#v[_,]», `Vector.«term_~_»,
  `Lean.Order.«term_⇨_», `Lean.Order.«term_⊑_», `Lean.Order.«term_⊓_», `Lean.Order.«term_⊔_»,
  `Lean.Order.«term⊤», `Lean.Order.«term⊥», `Lean.Order.«term⨅_,_», `Lean.Order.«term⨆_,_»,
  `Std.«term*...*», `Std.«term*...<_», `Std.«term*...=_», `Std.«term*..._»,
  `Std.«term_...*», `Std.«term_...<_», `Std.«term_...=_», `Std.«term_..._»,
  `Std.«term_<...*», `Std.«term_<...<_», `Std.«term_<...=_», `Std.«term_<..._»,
  `Std.Legacy.Range.«term[:_:_]», `Std.Legacy.Range.«term[:_]»,
  `Std.Legacy.Range.«term[_:_:_]», `Std.Legacy.Range.«term[_:_]»,
  `Std.HashMap.«term_~m_», `Std.HashMap.Raw.«term_~m_», `Std.HashSet.«term_~m_», `Std.HashSet.Raw.«term_~m_»,
  `Std.DHashMap.«term_~m_», `Std.DHashMap.Raw.«term_~m_»,
  `Std.TreeMap.«term_~m_», `Std.TreeMap.Raw.«term_~m_», `Std.TreeSet.«term_~m_», `Std.TreeSet.Raw.«term_~m_»,
  `Std.DTreeMap.«term_~m_», `Std.DTreeMap.Raw.«term_~m_»,

  -- Standard proof tactics (`nativeDecide`, `decide_cbv`, `cbv`, `runTac`, `bv*`, `sleep`, `dbgTrace` excluded)
  `Lean.Parser.Tactic.acNf0, `Lean.Parser.Tactic.acRfl, `Lean.Parser.Tactic.allGoals,
  `Lean.Parser.Tactic.anyGoals, `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.applyAssumption,
  `Lean.Parser.Tactic.applyRfl, `Lean.Parser.Tactic.applyRules, `Lean.Parser.Tactic.assumption,
  `Lean.Parser.Tactic.case, `Lean.Parser.Tactic.case', `Lean.Parser.Tactic.caseArg,
  `Lean.Parser.Tactic.cases, `Lean.Parser.Tactic.change, `Lean.Parser.Tactic.classical,
  `Lean.Parser.Tactic.clear, `Lean.Parser.Tactic.clearValue, `Lean.Parser.Tactic.clearValueArg,
  `Lean.Parser.Tactic.clearValueHyp, `Lean.Parser.Tactic.clearValueStar,
  `Lean.Parser.Tactic.configItem, `Lean.Parser.Tactic.posConfigItem,
  `Lean.Parser.Tactic.negConfigItem, `Lean.Parser.Tactic.valConfigItem,
  `Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.congr, `Lean.Parser.Tactic.constructor,
  `Lean.Parser.Tactic.contradiction, `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.delta,
  `Lean.Parser.Tactic.done, `Lean.Parser.Tactic.dsimp, `Lean.Parser.Tactic.dsimpArgs,
  `Lean.Parser.Tactic.dsimpAutoUnfold, `Lean.Parser.Tactic.dsimpKind,
  `Lean.Parser.Tactic.elimTarget, `Lean.Parser.Tactic.eqRefl, `Lean.Parser.Tactic.exact,
  `Lean.Parser.Tactic.exposeNames, `Lean.Parser.Tactic.extractLets, `Lean.Parser.Tactic.fail,
  `Lean.Parser.Tactic.failIfSuccess, `Lean.Parser.Tactic.falseOrByContra,
  `Lean.Parser.Tactic.first, `Lean.Parser.Tactic.focus, `Lean.Parser.Tactic.funCases,
  `Lean.Parser.Tactic.funInduction, `Lean.Parser.Tactic.generalize, `Lean.Parser.Tactic.generalizeArg,
  `Lean.Parser.Tactic.induction, `Lean.Parser.Tactic.inductionAlt, `Lean.Parser.Tactic.inductionAltLHS,
  `Lean.Parser.Tactic.inductionAlts, `Lean.Parser.Tactic.injection, `Lean.Parser.Tactic.injections,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.introMatch, `Lean.Parser.Tactic.intros,
  `Lean.Parser.Tactic.left, `Lean.Parser.Tactic.letToHave, `Lean.Parser.Tactic.letrec,
  `Lean.Parser.Tactic.lia, `Lean.Parser.Tactic.liftLets, `Lean.Parser.Tactic.location,
  `Lean.Parser.Tactic.locationHyp, `Lean.Parser.Tactic.locationType, `Lean.Parser.Tactic.locationWildcard,
  `Lean.Parser.Tactic.match, `Lean.Parser.Tactic.normCast0, `Lean.Parser.Tactic.obtain,
  `Lean.Parser.Tactic.omega, `Lean.Parser.Tactic.open, `Lean.Parser.Tactic.paren,
  `Lean.Parser.Tactic.pushCast, `Lean.Parser.Tactic.rcases, `Lean.Parser.Tactic.rcasesPat.clear,
  `Lean.Parser.Tactic.rcasesPat.explicit, `Lean.Parser.Tactic.rcasesPat.ignore,
  `Lean.Parser.Tactic.rcasesPat.one, `Lean.Parser.Tactic.rcasesPat.paren,
  `Lean.Parser.Tactic.rcasesPat.tuple, `Lean.Parser.Tactic.rcasesPatLo, `Lean.Parser.Tactic.rcasesPatMed,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.refine', `Lean.Parser.Tactic.rename,
  `Lean.Parser.Tactic.renameI, `Lean.Parser.Tactic.repeat', `Lean.Parser.Tactic.repeat1',
  `Lean.Parser.Tactic.replace, `Lean.Parser.Tactic.revert, `Lean.Parser.Tactic.rewriteSeq,
  `Lean.Parser.Tactic.right, `Lean.Parser.Tactic.rintro, `Lean.Parser.Tactic.rintroPat.binder,
  `Lean.Parser.Tactic.rintroPat.one, `Lean.Parser.Tactic.rotateLeft, `Lean.Parser.Tactic.rotateRight,
  `Lean.Parser.Tactic.rwRule, `Lean.Parser.Tactic.rwRuleSeq, `Lean.Parser.Tactic.rwSeq,
  `Lean.Parser.Tactic.rwa, `Lean.Parser.Tactic.rwaAt, `Lean.Parser.Tactic.seq1,
  `Lean.Parser.Tactic.set_option, `Lean.Parser.Tactic.show, `Lean.Parser.Tactic.simp,
  `Lean.Parser.Tactic.simpAll, `Lean.Parser.Tactic.simpAllArith, `Lean.Parser.Tactic.simpAllArithBang,
  `Lean.Parser.Tactic.simpAllAutoUnfold, `Lean.Parser.Tactic.simpAllKind,
  `Lean.Parser.Tactic.simpArgs, `Lean.Parser.Tactic.simpArith, `Lean.Parser.Tactic.simpArithBang,
  `Lean.Parser.Tactic.simpAutoUnfold, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma,
  `Lean.Parser.Tactic.simpPost, `Lean.Parser.Tactic.simpPre, `Lean.Parser.Tactic.simpStar,
  `Lean.Parser.Tactic.simpa, `Lean.Parser.Tactic.simpaArgsRest, `Lean.Parser.Tactic.simpaUsingBang,
  `Lean.Parser.Tactic.simpaUsingBangArgsRest, `Lean.Parser.Tactic.skip,
  `Lean.Parser.Tactic.solveByElim, `Lean.Parser.Tactic.SolveByElim.arg,
  `Lean.Parser.Tactic.SolveByElim.args, `Lean.Parser.Tactic.SolveByElim.erase,
  `Lean.Parser.Tactic.SolveByElim.star, `Lean.Parser.Tactic.SolveByElim.using_,
  `Lean.Parser.Tactic.specialize, `Lean.Parser.Tactic.split, `Lean.Parser.Tactic.subst,
  `Lean.Parser.Tactic.substEqs, `Lean.Parser.Tactic.substVars, `Lean.Parser.Tactic.symm,
  `Lean.Parser.Tactic.symmSaturate, `Lean.Parser.Tactic.tacDepIfThenElse,
  `Lean.Parser.Tactic.tacIfThenElse, `Lean.Parser.Tactic.tacticAc_nf_,
  `Lean.Parser.Tactic.tacticAdmit, `Lean.Parser.Tactic.tacticAnd_intros,
  `Lean.Parser.Tactic.tacticApply_mod_cast_, `Lean.Parser.Tactic.tacticAssumption_mod_cast_,
  `Lean.Parser.Tactic.tacticErw___, `Lean.Parser.Tactic.tacticExact_mod_cast_,
  `Lean.Parser.Tactic.tacticExfalso, `Lean.Parser.Tactic.tacticHave',
  `Lean.Parser.Tactic.tacticHaveI__, `Lean.Parser.Tactic.tacticHave__,
  `Lean.Parser.Tactic.tacticInfer_instance, `Lean.Parser.Tactic.tacticIterate____,
  `Lean.Parser.Tactic.tacticLet'__, `Lean.Parser.Tactic.tacticLetI__, `Lean.Parser.Tactic.tacticLet__,
  `Lean.Parser.Tactic.tacticNofun, `Lean.Parser.Tactic.tacticNorm_cast__,
  `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl, `Lean.Parser.Tactic.tacticRfl',
  `Lean.Parser.Tactic.tacticRw_mod_cast___, `Lean.Parser.Tactic.tacticSeq,
  `Lean.Parser.Tactic.tacticSeq1Indented, `Lean.Parser.Tactic.tacticSeqBracketed,
  `Lean.Parser.Tactic.tacticSimpa!_, `Lean.Parser.Tactic.tacticSimpa!__1,
  `Lean.Parser.Tactic.tacticSorry, `Lean.Parser.Tactic.tacticStop_,
  `Lean.Parser.Tactic.tacticSuffices_, `Lean.Parser.Tactic.tacticTrivial,
  `Lean.Parser.Tactic.tacticTry_, `Lean.Parser.Tactic.unfold, `Lean.Parser.Tactic.unknown,
  `Lean.Parser.Tactic.withAnnotateState, `Lean.Parser.Tactic.withImplicit,
  `Lean.Parser.Tactic.withReducible, `Lean.Parser.Tactic.withReducibleAndInstances,
  `Lean.Parser.Tactic.withUnfoldingAll, `Lean.Parser.Tactic.withUnfoldingNone,
  `Lean.Parser.Tactic.«tacticExists_,,», `Lean.Parser.Tactic.«tacticNext_=>_»,
  `Lean.Parser.Tactic.«tacticNomatch_,,», `Lean.Parser.Tactic.«tactic_<;>_»,
  `«tacticBy_cases_:_», `«tactic∎», `tacticFunext___,
  `Lean.Elab.Tactic.Ext.applyExtTheorem, `Lean.Elab.Tactic.Ext.ext, `Lean.Elab.Tactic.Ext.tacticExt1___,
  `tacticClean_wf, `tacticDecreasing_tactic, `tacticDecreasing_trivial,
  `tacticDecreasing_trivial_pre_omega, `tacticDecreasing_with_, `tacticSimp_wf,
  `tacticGet_elem_tactic, `tacticGet_elem_tactic_trivial,
  `Array.tacticArray_get_dec, `Array.tacticArray_mem_dec,
  `List.tacticSizeOf_list_dec, `String.Internal.tacticOrder
]

def allowedSyntaxKinds : NameSet :=
  allowedSyntaxKindsList.foldl (fun acc k => acc.insert k) {}

def isAllowedImportModule (wsDepMods : List Name) (modName : Name) : Bool :=
  wsDepMods.contains modName ||
  modName == `Init || (`Init).isPrefixOf modName ||
  modName == `Std || (`Std).isPrefixOf modName

def validateHeaderProofOnly
    (fileMap : FileMap)
    (header : TSyntax ``Parser.Module.header)
    (wsDepMods : List Name)
    : List DiagnosticOut := Id.run do
  let mut diags : List DiagnosticOut := []
  let raw := header.raw
  if !raw[0].isNone then
    diags := diags ++ [mkDiagnosticAtSyntax fileMap raw[0] "error"
      "proof-only mode: 'module' header modifier is not permitted"]
  if !raw[1].isNone then
    diags := diags ++ [mkDiagnosticAtSyntax fileMap raw[1] "error"
      "proof-only mode: 'prelude' header modifier is not permitted"]
  for impStx in raw[2].getArgs do
    -- `Module.import`: #[optPublic, optMeta, "import", optAll, modIdent, ...]
    if !impStx[0].isNone || !impStx[1].isNone || !impStx[3].isNone then
      diags := diags ++ [mkDiagnosticAtSyntax fileMap impStx "error"
        "proof-only mode: import modifiers ('public', 'meta', 'all') are not permitted"]
    else
      let modId := impStx[4].getId
      if !isAllowedImportModule wsDepMods modId then
        diags := diags ++ [mkDiagnosticAtSyntax fileMap impStx "error"
          s!"proof-only mode: import '{modId}' is not permitted (only intra-workspace modules, Init, and Std are allowed)"]
  return diags

def isSafeLiteralOptionVal (stx : Syntax) (maxNum : Nat) : Bool :=
  match stx with
  | .atom _ "true"  => true
  | .atom _ "false" => true
  | .ident _ _ `true _  => true
  | .ident _ _ `false _ => true
  | .node _ `num _ =>
    match stx.isNatLit? with
    | some n => n <= maxNum
    | none   => false
  | .node _ `str _ => stx.isStrLit?.isSome
  | _ => false

def validateTacticOptConfig (parentKind : Name) (optCfg : Syntax) : Option (Syntax × String) := Id.run do
  let items := optCfg[0].getArgs
  if items.isEmpty then
    return none
  let allowedNames := match allowedTacticConfigs.find? (fun (k, _) => k == parentKind) with
    | some (_, ns) => ns
    | none => []
  for cfgItem in items do
    let inner := cfgItem[0]
    let ik := inner.getKind
    if ik == `Lean.Parser.Tactic.posConfigItem || ik == `Lean.Parser.Tactic.negConfigItem then
      let optNm := inner[1].getId.eraseMacroScopes
      if !allowedNames.contains optNm then
        return some (inner, s!"proof-only mode: tactic configuration flag '{optNm}' is not permitted on '{parentKind}'")
    else if ik == `Lean.Parser.Tactic.valConfigItem then
      let optNm := inner[1].getId.eraseMacroScopes
      let valStx := inner[3]
      if !allowedNames.contains optNm then
        return some (inner, s!"proof-only mode: tactic configuration option '{optNm}' is not permitted on '{parentKind}'")
      if !isSafeLiteralOptionVal valStx 2000 then
        return some (valStx, s!"proof-only mode: tactic configuration '{optNm}' must be a bounded literal value")
    else
      return some (cfgItem, s!"proof-only mode: unsupported tactic configuration syntax '{ik}'")
  return none

partial def syntaxNodeCount (stx : Syntax) : Nat :=
  match stx with
  | .node _ _ args => args.foldl (fun acc a => acc + syntaxNodeCount a) 1
  | _ => 1

partial def countIdentOccurrences (target : Name) (stx : Syntax) : Nat :=
  match stx with
  | .ident _ _ val _ => if val.eraseMacroScopes == target then 1 else 0
  | .node _ _ args => args.foldl (fun acc a => acc + countIdentOccurrences target a) 0
  | _ => 0

partial def validateBoundedPrecedenceNums (maxVal : Nat) (stx : Syntax) : Option (Syntax × String) :=
  match stx with
  | .node _ `num _ =>
    match stx.isNatLit? with
    | some n =>
      if n <= maxVal then none
      else some (stx, s!"proof-only mode: notation precedence/priority literal {n} exceeds maximum {maxVal}")
    | none => some (stx, "proof-only mode: invalid numeric literal in notation precedence/priority")
  | .node _ _ args => args.findSome? (validateBoundedPrecedenceNums maxVal)
  | _ => none

def validateNotationOperatorStr (stx : Syntax) : Option (Syntax × String) :=
  if stx.getKind != `str then
    some (stx, "proof-only mode: notation operator token must be a string literal")
  else
    match stx.isStrLit? with
    | none => some (stx, "proof-only mode: invalid notation operator string literal")
    | some s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then
        some (stx, "proof-only mode: notation operator token cannot be empty or whitespace-only")
      else if s.length > 64 then
        some (stx, "proof-only mode: notation operator token exceeds 64 characters")
      else if s.toList.any (fun c => c == '\n' || c == '\r' || c.val < 0x20) then
        some (stx, "proof-only mode: control characters are not permitted in notation tokens")
      else
        none

mutual
partial def validateAllNodesProofOnly (userNotKinds : NameSet) (stx : Syntax) : Option (Syntax × String) := do
  match stx with
  | .missing => none
  | .atom _ _ => none
  | .ident _ _ val _ =>
    let clean := val.eraseMacroScopes
    let isAutoParam :=
      clean == `autoParam ||
      match clean with
      | .str _ "autoParam" => true
      | _ => false
    if isAutoParam then
      some (stx, "proof-only mode: identifier 'autoParam' is not permitted")
    else
      none
  | .node _ kind args =>
    if kind == `Lean.Parser.Command.notation || kind == `Lean.Parser.Command.mixfix then
      validateNotationOrMixfixProofOnly stx
    else if !allowedSyntaxKinds.contains kind && !userNotKinds.contains kind then
      if kind == `Lean.Parser.Command.partial then
        some (stx, "proof-only mode: 'partial def' cannot be unfolded in proofs; use terminating 'def' (with optional 'termination_by') or an 'inductive' relation")
      else if kind == `Lean.Parser.Command.unsafe || kind == `Lean.Parser.Term.unsafe then
        some (stx, "proof-only mode: 'unsafe' is not permitted")
      else if kind == `Lean.Parser.Term.binderTactic then
        some (stx, "proof-only mode: tactic auto-parameter binders '(h : P := by ...)' are not permitted")
      else
        some (stx, s!"proof-only mode: syntax '{kind}' is not permitted")
    else
      -- Context-sensitive node checks
      if kind == `Lean.Parser.Attr.simple then
        let attrNm := args[0]!.getId.eraseMacroScopes
        let hasExtraArg := args.size > 1 && !args[1]!.isNone && args[1]![0]!.isNatLit?.isNone
        if !allowedSimpleAttrs.contains attrNm then
          some (stx, s!"proof-only mode: attribute '@[{attrNm}]' is not permitted")
        else if hasExtraArg then
          some (stx, s!"proof-only mode: attribute arguments on '@[{attrNm}]' are not permitted")
        else
          args.findSome? (validateAllNodesProofOnly userNotKinds)
      else if kind == `Lean.Parser.Command.derivingClass then
        let idents := args.filter (·.isIdent)
        let hasExtra := args.any (fun a => !a.isIdent && !a.isNone)
        if hasExtra || idents.size != 1 then
          some (stx, "proof-only mode: deriving modifiers or custom configurations are not permitted")
        else
          let clsNm := idents[0]!.getId.eraseMacroScopes
          if !allowedDerivingClasses.contains clsNm then
            some (stx, s!"proof-only mode: deriving '{clsNm}' is not permitted")
          else
            args.findSome? (validateAllNodesProofOnly userNotKinds)
      else if kind == `Lean.Parser.Command.set_option ||
              kind == `Lean.Parser.Term.set_option ||
              kind == `Lean.Parser.Tactic.set_option then
        let optNm := args[1]!.getId.eraseMacroScopes
        let valStx := args[3]!
        if !allowedSetOptions.contains optNm then
          some (stx, s!"proof-only mode: set_option '{optNm}' is not permitted")
        else if !isSafeLiteralOptionVal valStx 1000 then
          some (valStx, s!"proof-only mode: set_option '{optNm}' requires a bounded literal value")
        else
          args.findSome? (validateAllNodesProofOnly userNotKinds)
      else
        -- If any direct child is `Lean.Parser.Tactic.optConfig`, validate its flags against `kind`
        let cfgErr := args.findSome? fun ch =>
          if ch.getKind == `Lean.Parser.Tactic.optConfig then
            validateTacticOptConfig kind ch
          else
            none
        match cfgErr with
        | some e => some e
        | none   => args.findSome? (validateAllNodesProofOnly userNotKinds)

partial def validateNotationOrMixfixProofOnly (cmd : Syntax) : Option (Syntax × String) := Id.run do
  let k := cmd.getKind
  if cmd.getArgs.size < 10 then
    return some (cmd, "proof-only mode: malformed notation command")
  if !cmd[1].isNone then
    return some (cmd[1], "proof-only mode: attributes on notation declarations are not permitted")
  if let some err := validateBoundedPrecedenceNums 2048 cmd[4] then
    return some err
  if let some err := validateBoundedPrecedenceNums 2048 cmd[6] then
    return some err

  let rhs := cmd[9]
  if syntaxNodeCount rhs > 64 then
    return some (rhs, "proof-only mode: notation right-hand side is too large; define an 'abbrev' or 'def' helper and point the notation to it")

  if k == `Lean.Parser.Command.mixfix then
    if let some err := validateNotationOperatorStr cmd[7] then
      return some err
  else
    let items := cmd[7].getArgs
    if items.isEmpty || items.size > 16 then
      return some (cmd[7], "proof-only mode: notation pattern must have between 1 and 16 items")
    let mut lhsVars : List Name := []
    let mut strCount := 0
    for it in items do
      if it.getKind == `str then
        if let some err := validateNotationOperatorStr it then
          return some err
        strCount := strCount + 1
      else if it.getKind == `Lean.Parser.Command.identPrec then
        let idStx := it[0]
        if !idStx.isIdent then
          return some (it, "proof-only mode: invalid variable binder in notation pattern")
        let v := idStx.getId.eraseMacroScopes
        if v.isAnonymous then
          return some (it, "proof-only mode: anonymous variable binder is not permitted in notation")
        if lhsVars.contains v then
          return some (idStx, s!"proof-only mode: duplicate notation variable '{v}'")
        if let some err := validateBoundedPrecedenceNums 2048 it[1] then
          return some err
        lhsVars := lhsVars ++ [v]
      else
        return some (it, s!"proof-only mode: unsupported notation item '{it.getKind}'; only string tokens and variable binders are permitted")
    if strCount == 0 then
      return some (cmd[7], "proof-only mode: notation must include at least one symbol string token")
    for v in lhsVars do
      if countIdentOccurrences v rhs > 1 then
        return some (rhs, s!"proof-only mode: notation variable '{v}' may appear at most once on the right-hand side; define an 'abbrev' or 'def' helper and point the notation to it")

  -- Validate all children of the notation command (including RHS) strictly against STATIC `allowedSyntaxKinds`
  -- (`userNotKinds = {}`), guaranteeing user notations cannot chain into DAG expansion bombs.
  return cmd.getArgs.findSome? (validateAllNodesProofOnly {})
end

partial def unwrapCommandIn (cmd : Syntax) : Syntax :=
  if cmd.getKind == `Lean.Parser.Command.in then
    unwrapCommandIn cmd[2]
  else
    cmd

def isNotationOrMixfixCmd (cmd : Syntax) : Bool :=
  let ik := (unwrapCommandIn cmd).getKind
  ik == `Lean.Parser.Command.notation || ik == `Lean.Parser.Command.mixfix

partial def validateTopCommandProofOnly (userNotKinds : NameSet) (cmd : Syntax) : Option (Syntax × String) :=
  let k := cmd.getKind
  if !allowedTopCommandKinds.contains k then
    some (cmd, s!"proof-only mode: top-level command '{k}' is not permitted")
  else if k == `Lean.Parser.Command.notation || k == `Lean.Parser.Command.mixfix then
    validateNotationOrMixfixProofOnly cmd
  else if k == `Lean.Parser.Command.declaration then
    let decl := cmd[1]
    let dk := decl.getKind
    -- Check `partial` / `unsafe` / `meta` modifiers explicitly first for clear diagnostics
    let mods := cmd[0]
    if mods.getKind == `Lean.Parser.Command.declModifiers && !mods[6].isNone && mods[6][0].getKind == `Lean.Parser.Command.partial then
      some (mods[6][0], "proof-only mode: 'partial def' cannot be unfolded in proofs; use terminating 'def' (with optional 'termination_by') or an 'inductive' relation")
    else if mods.getKind == `Lean.Parser.Command.declModifiers && !mods[5].isNone then
      some (mods[5], "proof-only mode: 'unsafe' declarations are not permitted")
    else if !allowedDeclSubKinds.contains dk then
      some (decl, s!"proof-only mode: declaration kind '{dk}' is not permitted")
    else
      validateAllNodesProofOnly userNotKinds cmd
  else if k == `Lean.Parser.Command.mutual then
    let mutBlockErr := cmd[1].getArgs.findSome? fun elem =>
      if isNotationOrMixfixCmd elem then
        some (elem, "proof-only mode: notation declarations are not permitted inside 'mutual' blocks")
      else
        validateTopCommandProofOnly userNotKinds elem
    match mutBlockErr with
    | some e => some e
    | none   => validateAllNodesProofOnly userNotKinds cmd
  else if k == `Lean.Parser.Command.in then
    if isNotationOrMixfixCmd cmd[0] then
      some (cmd[0], "proof-only mode: notation declarations cannot appear on the left-hand side of 'in'")
    else
      match validateTopCommandProofOnly userNotKinds cmd[0] with
      | some e => some e
      | none =>
        match validateTopCommandProofOnly userNotKinds cmd[2] with
        | some e => some e
        | none   => validateAllNodesProofOnly userNotKinds cmd
  else
    validateAllNodesProofOnly userNotKinds cmd

-- Injects `noncomputable` onto computable declarations (`def`, `abbrev`, `instance`) using
-- `SourceInfo.none` so compiler code generation is suppressed without shifting byte offsets.
partial def injectNoncomputableCmd (cmd : Syntax) : Syntax :=
  let k := cmd.getKind
  if k == `Lean.Parser.Command.declaration then
    let mods := cmd[0]
    let decl := cmd[1]
    let dk := decl.getKind
    let isComputableDecl :=
      dk == `Lean.Parser.Command.definition ||
      dk == `Lean.Parser.Command.abbrev ||
      dk == `Lean.Parser.Command.instance
    if !isComputableDecl || mods.getKind != `Lean.Parser.Command.declModifiers || !mods[4].isNone then
      cmd
    else
      let ncAtom := Syntax.atom .none "noncomputable"
      let ncNode := Syntax.node .none `Lean.Parser.Command.noncomputable #[ncAtom]
      let optNode := Syntax.node .none nullKind #[ncNode]
      cmd.setArg 0 (mods.setArg 4 optNode)
  else if k == `Lean.Parser.Command.mutual then
    let elems' := cmd[1].getArgs.map injectNoncomputableCmd
    cmd.setArg 1 (cmd[1].setArgs elems')
  else if k == `Lean.Parser.Command.in then
    let rhs' := injectNoncomputableCmd cmd[2]
    cmd.setArg 2 rhs'
  else
    cmd

def isAllowedNotationAuxConstType (tp : Expr) : Bool :=
  match tp with
  | .const nm _ =>
    nm == `Lean.ParserDescr ||
    nm == `Lean.TrailingParserDescr ||
    nm == `Lean.Macro ||
    nm == `Lean.PrettyPrinter.Unexpander
  | _ => false

-- Collects newly added constants in `envAfter` relative to `envBefore`.
-- For non-notation commands, blocks any constant whose type or value references `Lean.Syntax` (`autoParam` defense).
-- For validated `notation` / `mixfix` commands, requires every added constant to be a standard
-- parser/macro/unexpander descriptor (`ParserDescr` | `TrailingParserDescr` | `Macro` | `Unexpander`).
def inspectNewConstants (isNotationCmd : Bool) (envBefore envAfter : Environment) : (List Name × Option Name) := Id.run do
  let privBefore := envBefore.setExporting false
  let privAfter := envAfter.setExporting false
  let (added, badStx) := privAfter.checked.get.constants.foldStage2 (fun (accNames, badOpt) name cinfo =>
    if privBefore.contains (skipRealize := false) name then
      (accNames, badOpt)
    else
      let nextBad := match badOpt with
        | some b => some b
        | none =>
          if isNotationCmd then
            if isAllowedNotationAuxConstType cinfo.type then none else some name
          else
            let inType := cinfo.type.getUsedConstants.contains ``Lean.Syntax
            let inVal := match cinfo.value? (allowOpaque := true) with
              | some v => v.getUsedConstants.contains ``Lean.Syntax
              | none   => false
            if inType || inVal then some name else none
      (name :: accNames, nextBad)
  ) ([], none)
  return (added, badStx)

abbrev EnvReaderM := ReaderM Environment

instance : MonadEnv EnvReaderM where
  getEnv := read
  modifyEnv _ := pure ()

def collectAxiomsPure (env : Environment) (c : Name) : Array Name :=
  ReaderT.run (collectAxioms (m := EnvReaderM) c) env

def isStandardAxiom (ax : Name) : Bool :=
  ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice

structure CmdBundle where
  cmd         : Syntax
  cmdOut      : Option CommandOut := none
  trees       : List InfoTree
  messages    : List Message
  addedConsts : List Name
  envAfter    : Environment

def isLemmaCommandKind (k : Name) : Bool :=
  match k with
  | .str _ "lemma" => true
  | _ => false

partial def isMovableTopCommand (cmd : Syntax) : Bool :=
  let k := cmd.getKind
  k == `Lean.Parser.Command.declaration ||
  isLemmaCommandKind k ||
  k == `Lean.Parser.Command.mutual ||
  isNotationOrMixfixCmd cmd ||
  (k == `Lean.Parser.Command.in && cmd.getNumArgs >= 3 && isMovableTopCommand cmd[2])

def isScopeBarrierCommand (cmd : Syntax) : Bool :=
  let k := cmd.getKind
  k == `Lean.Parser.Command.variable ||
  k == `Lean.Parser.Command.universe ||
  k == `Lean.Parser.Command.open ||
  k == `Lean.Parser.Command.include ||
  k == `Lean.Parser.Command.omit ||
  k == `Lean.Parser.Command.set_option

partial def collectSyntaxOwnerDeps (stx : Syntax) (stxOwner : NameMap Nat) (maxIdx : Nat) (acc : List Nat) : List Nat :=
  match stx with
  | .node _ nk args =>
    let acc1 := match stxOwner.find? nk with
      | some idx => if idx < maxIdx && !acc.contains idx then acc ++ [idx] else acc
      | none => acc
    args.foldl (fun a ch => collectSyntaxOwnerDeps ch stxOwner maxIdx a) acc1
  | _ => acc

def hasInternalNameComponent : Name → Bool
  | .anonymous => false
  | .num p _   => hasInternalNameComponent p
  | .str p s   => s.startsWith "_" || hasInternalNameComponent p

def isCompilerGeneratedAuxSuffix (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" ||
    s == "below" || s == "ibelow" || s == "ndrec" || s == "ndrecOn" ||
    s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" ||
    s == "inj" || s == "injEq" || s == "sizeOf_spec" || s.startsWith "eq_"
  | _ => false

def sanitizeImportSegment (s : String) : String :=
  String.ofList <| s.trimAscii.toString.toList.map fun c =>
    if c == '.' || c == '\'' || c.isWhitespace then '_' else c

partial def collectTheoremDeclStx (stx : Syntax) : List (Syntax × String) :=
  let k := stx.getKind
  if k == `Lean.Parser.Command.declaration then
    let decl := stx[1]
    if decl.getKind == `Lean.Parser.Command.theorem || isLemmaCommandKind decl.getKind then
      let declId := decl[1]
      let idNode := if declId.getKind == `Lean.Parser.Command.declId then declId[0] else declId
      let nm := idNode.getId.eraseMacroScopes.toString
      if nm.isEmpty || nm == "[anonymous]" then [] else [(stx, nm)]
    else []
  else if isLemmaCommandKind k then
    if stx.getNumArgs >= 2 then
      let grp := stx[1]
      let declId := if grp.getNumArgs >= 2 then grp[1] else grp
      let idNode := if declId.getKind == `Lean.Parser.Command.declId then declId[0] else declId
      let nm := idNode.getId.eraseMacroScopes.toString
      if nm.isEmpty || nm == "[anonymous]" then [] else [(stx, nm)]
    else []
  else if k == `Lean.Parser.Command.mutual || k == `Lean.Parser.Command.in || k == `null then
    stx.getArgs.toList.flatMap collectTheoremDeclStx
  else []

def proofOnlyBaseOptions : Options :=
  Options.empty
    |>.set `maxHeartbeats (200000 : Nat)
    |>.set `Elab.async false
    |>.set `doc.verso false

def fullModeBaseOptions : Options :=
  Options.empty.set `Elab.async false

def applyReqLeanOptions (mode : WorkerMode) (base : Options) (items : List LeanOptionItem) : Options :=
  items.foldl (fun opts item =>
    let clean := item.name.trimAscii.toString
    if clean.isEmpty then opts
    else
      let k := strToLeanName clean
      if k == `Elab.async then opts
      else if mode == .proofOnly && (k == `maxHeartbeats || k == `doc.verso || !allowedSetOptions.contains k) then opts
      else match item.boolVal with
        | some b => opts.set k b
        | none => match item.natVal with
          | some n => opts.set k n
          | none => match item.strVal with
            | some s => opts.set k s
            | none => opts
  ) base

def formatConstantSignature
    (env : Environment)
    (filePath : String)
    (fileMap : FileMap)
    (opts : Options)
    (declType : Expr)
    (includeTypeParams : Bool := false)
    : IO (Option (List HypOut × List HypOut × String × String × String × Bool)) := do
  let cmdSt := Command.mkState env {} opts
  let cmdCtx : Command.Context := {
    cmdPos    := 0
    fileName  := filePath
    fileMap   := fileMap
    snap?     := none
    cancelTk? := none
  }
  let fmtRes ← EIO.toIO' <| (Command.liftTermElabM do
    Meta.forallTelescope declType fun xs body => do
      let lctx ← getLCtx
      let mut hyps : List HypOut := []
      let mut typeParams : List HypOut := []
      for x in xs do
        if let some ld := lctx.find? x.fvarId! then
          let tp ← instantiateMVars ld.type
          let tpFmt ← ppExpr tp
          let baseNm := ld.userName.eraseMacroScopes.toString
          let accessible := !ld.userName.isAnonymous && !ld.userName.hasMacroScopes && !baseNm.isEmpty && baseNm != "[anonymous]"
          if tp.isSort then
            if includeTypeParams && accessible then
              typeParams := typeParams ++ [{
                name := ld.userName.toString
                type := tpFmt.pretty
              }]
          else if ld.binderInfo.isExplicit then
            let dispNm :=
              if !includeTypeParams then baseNm
              else if accessible then ld.userName.toString
              else if baseNm.isEmpty || baseNm == "[anonymous]" then "x✝" else s!"{baseNm}✝"
            hyps := hyps ++ [{
              name           := dispNm
              type           := tpFmt.pretty
              typeHead       := exprGoalHead tp
              conclusionHead := exprConclusionHead tp
              isNew          := false
            }]
      let bodyInst ← instantiateMVars body
      let isP ← Meta.isProp bodyInst
      let stmtFmt ← ppExpr bodyInst
      pure (hyps, typeParams, stmtFmt.pretty, exprGoalHead bodyInst, exprConclusionHead bodyInst, !isP)
  ).run cmdCtx |>.run cmdSt
  match fmtRes with
  | .ok (res, _) => pure (some res)
  | .error _     => pure none

partial def findTypeSpecTerm (stx : Syntax) : Option Syntax :=
  let k := stx.getKind
  if (k == `Lean.Parser.Term.typeSpec || k == `Lean.Parser.Command.typeSpec) && stx.getNumArgs >= 2 then
    some stx[1]
  else
    stx.getArgs.toList.findSome? findTypeSpecTerm

def extractImportedTheoremsFromBundles
    (modName filePath : String)
    (fileMap : FileMap)
    (depBundles : List CmdBundle)
    : IO (List TreeOut) := do
  let mut out : List TreeOut := []
  let cleanMod := sanitizeImportSegment modName
  for bundle in depBundles do
    let thmDecls := collectTheoremDeclStx bundle.cmd
    for (thmStx, rawThmId) in thmDecls do
      let matching := bundle.addedConsts.filter fun c =>
        !Lean.isPrivateName c &&
        (let cs := c.eraseMacroScopes.toString
         cs == rawThmId || cs.endsWith ("." ++ rawThmId))
      for c in matching do
        match (bundle.envAfter.setExporting false).find? c with
        | some (.thmInfo tval) =>
          let qualName := c.eraseMacroScopes.toString
          let rng := syntaxRangeOf fileMap thmStx false
          let sLn := match rng with | some r => r.startLine | none => 1
          let eLn := match rng with | some r => r.endLine | none => sLn
          if let some (hyps, _, stmtStr, _, cHead, _) ← formatConstantSignature bundle.envAfter filePath fileMap proofOnlyBaseOptions tval.type false then
            let axs := collectAxiomsPure bundle.envAfter c
            let hasSorry := axs.contains ``sorryAx
            let hasUserAx := axs.any fun a => a != ``sorryAx && !isStandardAxiom a
            let verdict :=
              if hasSorry then "incomplete"
              else if hasUserAx then "axiomatic"
              else "verified"
            let nodeStatus := if hasSorry then "open" else "closed"
            let treeId := s!"import_{cleanMod}_{sanitizeImportSegment qualName}"
            let rootId := s!"{treeId}_r"
            let rootNode : NodeOut := {
              id         := rootId
              treeId     := treeId
              parentId   := ""
              premiseIds := []
              goal       := stmtStr
              goalHead   := cHead
              tactic     := ""
              rawTactic  := ""
              ruleName   := ""
              ruleKind   := ""
              status     := nodeStatus
              hypotheses := hyps
              metaVars   := []
              depth      := 0
              sourceLine := sLn
            }
            out := out ++ [{
              id             := treeId
              name           := qualName
              qualifiedName  := qualName
              originModule   := modName
              originFile     := filePath
              declKind       := "theorem"
              statement      := stmtStr
              conclusionHead := cHead
              verdict        := verdict
              startLine      := sLn
              endLine        := eLn
              rootId         := rootId
              nodes          := [rootNode]
            }]
        | _ => pure ()
  return out

def collectNewTermSyntaxKinds (envBefore envAfter : Environment) : List Name := Id.run do
  let beforeSet : NameSet := match (Parser.parserExtension.getState envBefore).categories.find? `term with
    | some cat => cat.kinds.toList.foldl (fun acc (k, _) => acc.insert k) {}
    | none => {}
  match (Parser.parserExtension.getState envAfter).categories.find? `term with
  | none => return []
  | some afterCat =>
    let mut added : List Name := []
    for (k, _) in afterCat.kinds.toList do
      if !beforeSet.contains k then
        added := k :: added
    return added

def runModuleCommandsStepwise
    (mode : WorkerMode)
    (inputCtx : Parser.InputContext)
    (initParserState : Parser.ModuleParserState)
    (baseEnv : Environment)
    (initUserNotKinds : NameSet := {})
    (defaultPublicScope : Bool := false)
    (extraOpts : List LeanOptionItem := [])
    : IO (Environment × NameSet × List CmdBundle × List DiagnosticOut) := do
  let rawBaseOpts : Options := match mode with
    | .proofOnly => proofOnlyBaseOptions
    | .full      => fullModeBaseOptions
  let baseOpts := applyReqLeanOptions mode rawBaseOpts extraOpts
  -- Clear file-local `declRangeExt` entries inherited from upstream in-memory workspace modules so
  -- Lean / Mathlib linters (`dupNamespace`, `docPrime`, `declType`, etc.) never re-lint imported
  -- declarations against the current file's `FileMap`.
  let cleanBaseEnv := Lean.declRangeExt.modifyState baseEnv (fun _ => {}) (asyncMode := .local)
  let initSt := Command.mkState cleanBaseEnv {} baseOpts
  let initScopes := if defaultPublicScope then initSt.scopes.map (fun sc => { sc with isPublic := true }) else initSt.scopes
  let mut cmdState : Command.State := {
    initSt with
    scopes    := initScopes
    infoState := { enabled := true }
  }
  let mut pstate := initParserState
  let mut userNotKinds := initUserNotKinds
  let mut bundles : List CmdBundle := []
  let mut extraDiags : List DiagnosticOut := []
  let mut scopeStack : List Nat := [0]
  let mut nextScopeSeq : Nat := 0
  let mut scopeVarEpoch : Nat := 0
  let mut constOwner : NameMap Nat := {}
  let mut stxOwner : NameMap Nat := {}

  repeat do
    let cmdPos := pstate.pos
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env           := cmdState.env
      options       := scope.opts
      currNamespace := scope.currNamespace
      openDecls     := scope.openDecls
    }
    let (cmd, ps, parseMsgs) := Parser.parseCommand inputCtx pmctx pstate {}
    pstate := ps
    if Parser.isTerminalCommand cmd then
      for pm in parseMsgs.toList do
        if !isCrossFileMessage inputCtx.fileName pm || pm.severity == .error then
          extraDiags := extraDiags ++ [← messageToDiagnostic inputCtx.fileMap pm inputCtx.fileName]
      break

    -- In `proof-only` mode, validate syntax BEFORE elaboration; on violation, skip only this command.
    if mode == .proofOnly then
      if let some (badStx, reason) := validateTopCommandProofOnly userNotKinds cmd then
        for pm in parseMsgs.toList do
          if !isCrossFileMessage inputCtx.fileName pm || pm.severity == .error then
            extraDiags := extraDiags ++ [← messageToDiagnostic inputCtx.fileMap pm inputCtx.fileName]
        extraDiags := extraDiags ++ [mkDiagnosticAtSyntax inputCtx.fileMap badStx "error" reason]
        continue

    let isNotCmd := isNotationOrMixfixCmd cmd
    let savedState := cmdState
    let cmdToElab := if mode == .proofOnly then injectNoncomputableCmd cmd else cmd
    let cmdCtx : Command.Context := {
      cmdPos    := cmdPos
      fileName  := inputCtx.fileName
      fileMap   := inputCtx.fileMap
      snap?     := none
      cancelTk? := none
    }
    let elabStderr ← IO.getStderr
    match (← IO.withStdout elabStderr <| EIO.toIO' <| (Command.elabCommandTopLevel cmdToElab cmdCtx).run savedState) with
    | .error e =>
      let txt ← e.toMessageData.toString
      extraDiags := extraDiags ++ [mkDiagnosticAtSyntax inputCtx.fileMap cmd "error" txt.trimAscii.toString]
      cmdState := savedState
    | .ok (_, sNew) =>
      let rawCombinedMsgs := parseMsgs.toList ++ sNew.messages.toList
      let (combinedMsgs, crossMsgs) := rawCombinedMsgs.partition (fun m => !isCrossFileMessage inputCtx.fileName m)
      for cm in crossMsgs do
        if cm.severity == .error then
          extraDiags := extraDiags ++ [← messageToDiagnostic inputCtx.fileMap cm inputCtx.fileName]
      let notHasElabErr := isNotCmd && rawCombinedMsgs.any (·.severity == .error)
      if mode == .proofOnly && notHasElabErr then
        -- Roll back failed notation commands so half-registered parser entries cannot pollute subsequent commands
        for pm in combinedMsgs do
          extraDiags := extraDiags ++ [← messageToDiagnostic inputCtx.fileMap pm inputCtx.fileName]
        cmdState := savedState
      else
        let (addedConsts, badSyntaxConst?) := inspectNewConstants isNotCmd savedState.env sNew.env
        if mode == .proofOnly && badSyntaxConst?.isSome then
          -- Roll back pre-command state completely if elaboration synthesized any unexpected/Syntax constant
          let badNm := badSyntaxConst?.getD .anonymous
          let msg := if isNotCmd
            then s!"proof-only mode: notation command synthesized unexpected constant '{badNm}'"
            else s!"proof-only mode: definition producing 'Lean.Syntax' constant '{badNm}' is not permitted"
          extraDiags := extraDiags ++ [mkDiagnosticAtSyntax inputCtx.fileMap cmd "error" msg]
          cmdState := savedState
        else
          let newNotKinds := if isNotCmd then collectNewTermSyntaxKinds savedState.env sNew.env else []
          if mode == .proofOnly && isNotCmd then
            for nk in newNotKinds do
              userNotKinds := userNotKinds.insert nk

          let cmdIdx := bundles.length
          let preNs := if scope.currNamespace.isAnonymous then "" else scope.currNamespace.eraseMacroScopes.toString
          let curScopeKey := String.intercalate "/" (scopeStack.reverse.map toString) ++ s!"@{scopeVarEpoch}"

          let mut depIdxs : List Nat := collectSyntaxOwnerDeps cmd stxOwner cmdIdx []
          let privAfter := sNew.env.setExporting false
          let mut declNames : List String := []
          let mut shortNames : List String := []
          let nsDot := if preNs.isEmpty then "" else preNs ++ "."

          for c in addedConsts do
            if let some cinfo := privAfter.find? c then
              for u in cinfo.type.getUsedConstants do
                if let some oIdx := constOwner.find? u then
                  if oIdx < cmdIdx && !depIdxs.contains oIdx then
                    depIdxs := depIdxs ++ [oIdx]
              if let some valExpr := cinfo.value? (allowOpaque := true) then
                for u in valExpr.getUsedConstants do
                  if let some oIdx := constOwner.find? u then
                    if oIdx < cmdIdx && !depIdxs.contains oIdx then
                      depIdxs := depIdxs ++ [oIdx]

            let userC := (Lean.privateToUserName? c).getD c
            if !userC.isAnonymous && !userC.hasMacroScopes && !hasInternalNameComponent userC && !isCompilerGeneratedAuxSuffix userC then
              let qStr := userC.toString
              if !declNames.contains qStr then
                declNames := declNames ++ [qStr]
              let relStr := if !nsDot.isEmpty && qStr.startsWith nsDot then (qStr.drop nsDot.length).toString else qStr
              if !relStr.isEmpty && !shortNames.contains relStr then
                shortNames := shortNames ++ [relStr]

          let sortedDeps := depIdxs.mergeSort (· < ·)
          let cmdOutOpt : Option CommandOut := (syntaxRangeOf inputCtx.fileMap cmd false).map fun rng => {
            range      := rng
            scopeKey   := curScopeKey
            nsPrefix   := preNs
            isMovable  := isMovableTopCommand cmd
            declNames  := declNames
            shortNames := shortNames
            deps       := sortedDeps
          }

          for c in addedConsts do
            constOwner := constOwner.insert c cmdIdx
          for nk in newNotKinds do
            stxOwner := stxOwner.insert nk cmdIdx

          let oldScopeLen := savedState.scopes.length
          let newScopeLen := sNew.scopes.length
          if newScopeLen > oldScopeLen then
            for _ in [0 : newScopeLen - oldScopeLen] do
              nextScopeSeq := nextScopeSeq + 1
              scopeStack := nextScopeSeq :: scopeStack
          else if newScopeLen < oldScopeLen then
            let dropped := scopeStack.drop (oldScopeLen - newScopeLen)
            scopeStack := if dropped.isEmpty then [0] else dropped
          else if isScopeBarrierCommand cmd then
            scopeVarEpoch := scopeVarEpoch + 1

          cmdState := sNew
          bundles := bundles ++ [{
            cmd         := cmd
            cmdOut      := cmdOutOpt
            trees       := sNew.infoState.trees.toList
            messages    := combinedMsgs
            addedConsts := addedConsts
            envAfter    := sNew.env
          }]

  return (cmdState.env, userNotKinds, bundles, extraDiags)

def mkEarlyErrorResponse (mode : WorkerMode) (t0 : Nat) (req : ReqMsg) (diags : List DiagnosticOut) : IO Json := do
  let elapsedUs := ((← IO.monoNanosNow) - t0) / 1000
  let resp : RespOut := {
    id := req.id
    forest := {
      filename    := req.filename
      engineMode  := mode.engineModeStr
      leanVersion := s!"Lean {Lean.versionString}"
      parseTimeUs := elapsedUs
      trees       := []
      metaLinks   := []
      diagnostics := diags
      stats       := {
        totalTrees := 0
        totalNodes := 0
        openGoals  := 0
      }
    }
  }
  return toJson resp

unsafe def elaborateToJson
    (mode : WorkerMode)
    (cacheRef : IO.Ref EnvCache)
    (req : ReqMsg)
    : IO Json := do
  let t0 ← IO.monoNanosNow
  let inputCtx := Parser.mkInputContext req.source req.filename
  let (header, parserState, hdrParseMsgs) ← Parser.parseHeader inputCtx

  -- If the file header itself has a syntax error, report only header diagnostics and stop.
  if hdrParseMsgs.toList.any (·.severity == .error) then
    let mut hdrDiags : List DiagnosticOut := []
    for msg in hdrParseMsgs.toList do
      hdrDiags := hdrDiags ++ [← messageToDiagnostic inputCtx.fileMap msg inputCtx.fileName]
    return ← mkEarlyErrorResponse mode t0 req hdrDiags

  let wsDepNames : List Name := req.deps.map (fun d => strToLeanName d.module)
  if mode == .proofOnly then
    let hdrPolicyDiags := validateHeaderProofOnly inputCtx.fileMap header wsDepNames
    if !hdrPolicyDiags.isEmpty then
      return ← mkEarlyErrorResponse mode t0 req hdrPolicyDiags

  let mut preDiags : List DiagnosticOut := []
  let mut curUserNotKinds : NameSet := {}
  let mut curImportedThms : List TreeOut := []
  let mut curEnv : Environment ← match (← cacheRef.get).initEnv with
    | some e => pure e
    | none =>
      let we ← initWarmEnv
      insertEnvCache cacheRef "" we
      pure we

  let modePfx := mode.modeStr
  let isFullModule := mode == .full && !header.raw[0].isNone
  let reqLoadsRef ← IO.mkRef (0 : Nat)

  let reqLeanOpts := req.leanOptions.getD []
  if req.deps.isEmpty then
    -- Single-file path: process the file's own header directly
    let rawHdrKey := (header.raw.reprint.getD "").trimAscii.toString
    let headerKey := if rawHdrKey.isEmpty then "" else s!"{modePfx}:hdr:{rawHdrKey}"
    match (← lookupEnvCache cacheRef headerKey) with
    | some (cachedEnv, cachedNotKinds, _) =>
      curEnv := cachedEnv
      curUserNotKinds := cachedNotKinds
    | none =>
      prepareForUncachedHeaderLoad cacheRef reqLoadsRef
      enableInitializersExecution
      let (e, m) ← processHeader header {} hdrParseMsgs inputCtx
      curEnv := e
      for msg in m.toList do
        if !isCrossFileMessage inputCtx.fileName msg || msg.severity == .error then
          preDiags := preDiags ++ [← messageToDiagnostic inputCtx.fileMap msg inputCtx.fileName]
      let hasHdrErr := m.toList.any (fun msg => msg.severity == .error)
      recordHeaderLoad cacheRef mode e hasHdrErr
      if hasHdrErr then
        return ← mkEarlyErrorResponse mode t0 req preDiags
      else
        insertEnvCache cacheRef headerKey e {}
  else
    -- Multi-file workspace path:
    -- 1. Load external/stdlib imports first
    if mode == .proofOnly then
      for si in req.stdlibImports do
        let cleanMod := si.module.trimAscii.toString
        let hasBadChar := cleanMod.isEmpty || cleanMod.toList.any (fun c => c.isWhitespace || c.val < 0x20)
        let siMod := strToLeanName cleanMod
        if hasBadChar || !isAllowedImportModule [] siMod then
          let baseMsg := s!"proof-only mode: import '{si.module}' is not permitted (only intra-workspace modules, Init, and Std are allowed)"
          let fullMsg := match si.fromFile with
            | some ff => if ff.isEmpty || ff == req.filename then baseMsg else s!"In imported {ff}:{si.fromLine.getD 1}: {baseMsg}"
            | none => baseMsg
          preDiags := preDiags ++ [{
            line     := if si.line >= 1 then si.line else 1
            column   := 1
            severity := "error"
            message  := fullMsg
          }]
      if !preDiags.isEmpty then
        return ← mkEarlyErrorResponse mode t0 req preDiags

    let mut chainKey := if isFullModule then s!"{modePfx}:init:mod" else s!"{modePfx}:init"
    let baseInitEnv := curEnv
    let formatStdHeaderKey (useModHdr : Bool) (forcePublicAll : Bool) (imps : List StdImport) : (String × String) :=
      let stdHeaderSrc :=
        let body := imps.foldl (fun acc si =>
          let kw := if useModHdr && (forcePublicAll || si.isPublic.getD false) then "public import" else "import"
          let line := s!"{kw} {si.module.trimAscii.toString}"
          if acc.isEmpty then line else acc ++ "\n" ++ line
        ) ""
        if useModHdr then "module\n" ++ body else body
      (stdHeaderSrc, s!"{modePfx}:std:{stdHeaderSrc}")
    let loadStdEnvFor (ownerFilename : String) (useModHdr : Bool) (forcePublicAll : Bool) (imps : List StdImport) : IO (Environment × String × List DiagnosticOut) := do
      if imps.isEmpty then
        let k0 := if useModHdr then s!"{modePfx}:init:mod" else s!"{modePfx}:init"
        return (baseInitEnv, k0, [])
      let (stdHeaderSrc, stdCacheKey) := formatStdHeaderKey useModHdr forcePublicAll imps
      match (← lookupEnvCache cacheRef stdCacheKey) with
      | some (cachedStdEnv, _, _) =>
        return (cachedStdEnv, stdCacheKey, [])
      | none =>
        prepareForUncachedHeaderLoad cacheRef reqLoadsRef
        enableInitializersExecution
        let stdCtx := Parser.mkInputContext (stdHeaderSrc ++ "\n") ownerFilename
        let (stdHdr, stdAfterHdr, stdParseMsgs) ← Parser.parseHeader stdCtx
        if mode == .proofOnly then
          let stdPolicyErrs := validateHeaderProofOnly stdCtx.fileMap stdHdr []
          if !stdPolicyErrs.isEmpty || !stdCtx.atEnd stdAfterHdr.pos then
            let errs := if stdPolicyErrs.isEmpty then [{
              line := 1, column := 1, severity := "error",
              message := "proof-only mode: invalid stdlib import header"
            }] else stdPolicyErrs
            return (baseInitEnv, stdCacheKey, errs)
        let (stdEnv, stdMsgs) ← processHeader stdHdr {} stdParseMsgs stdCtx
        let hasStdErr := stdMsgs.toList.any (fun msg => msg.severity == .error)
        recordHeaderLoad cacheRef mode stdEnv hasStdErr
        if hasStdErr then
          let mut errs : List DiagnosticOut := []
          for msg in stdMsgs.toList do
            let sev := match msg.severity with
              | .error => "error"
              | .warning => "warning"
              | .information => "info"
            let txt := (← msg.data.toString).trimAscii.toString
            let siByExact := imps.find? fun si =>
              let m := si.module.trimAscii.toString
              !m.isEmpty &&
                ((txt.splitOn s!"of module {m} ").length > 1 ||
                 (txt.splitOn s!"of module {m}\n").length > 1 ||
                 txt.endsWith s!"of module {m}" ||
                 (txt.splitOn s!"module '{m}'").length > 1 ||
                 (txt.splitOn s!"`{m}`").length > 1 ||
                 (txt.splitOn s!"'{m}'").length > 1)
            let siByPrefix := imps.find? fun si =>
              let m := si.module.trimAscii.toString
              let root := (m.splitOn ".").headD ""
              !root.isEmpty && (txt.splitOn s!"module prefix '{root}'").length > 1
            let siOpt := siByExact <|> siByPrefix <|>
              (if msg.pos.line > 1 then imps[msg.pos.line - 1]?
               else if imps.length == 1 then imps[0]?
               else none)
            let (mappedLine, fullMsg) := match siOpt with
              | some si =>
                let baseLn := if si.line >= 1 then si.line else 1
                match si.fromFile with
                | some ff =>
                  if ff.isEmpty then (baseLn, txt)
                  else if ff == ownerFilename then (si.fromLine.getD baseLn, txt)
                  else (baseLn, s!"In imported {ff}:{si.fromLine.getD 1}: {txt}")
                | none => (baseLn, txt)
              | none => (1, txt)
            errs := errs ++ [{
              line     := mappedLine
              column   := 1
              severity := sev
              message  := fullMsg
            }]
          return (stdEnv, stdCacheKey, errs)
        insertEnvCache cacheRef stdCacheKey stdEnv {}
        return (stdEnv, stdCacheKey, [])

    let mut reqStdEnv := baseInitEnv
    if !req.stdlibImports.isEmpty then
      let (stdEnv, stdKey, stdErrs) ← loadStdEnvFor req.filename isFullModule false req.stdlibImports
      if !stdErrs.isEmpty then
        return ← mkEarlyErrorResponse mode t0 req stdErrs
      reqStdEnv := stdEnv
      curEnv := stdEnv
      chainKey := stdKey

    -- 2. Layer workspace dependencies in topological order while enforcing DAG import isolation:
    --    * Each dependency receives ONLY user notations (`ownNotKindsByMod`) from its own transitive `depModules`.
    --    * Whenever a dependency sits after an unrelated sibling (`priorMods` not in `dep.depModules`),
    --      we first verify `dep` in an isolated Environment containing strictly its own `stdlibImports` and
    --      `depModules` (cached under `iso:<mod>:<hash>`), ensuring missing imports never pass by leaking
    --      declarations, instances, or `@[simp]` lemmas from unimported sibling files.
    let mut chainHasErr := !preDiags.isEmpty
    let mut priorMods : List String := []
    let mut ownNotKindsByMod : List (String × List Name) := []
    let buildNotKindsFor (byMod : List (String × List Name)) (allowedMods : List String) : NameSet :=
      byMod.foldl (fun acc (m, ks) =>
        if allowedMods.contains m then ks.foldl (fun a k => a.insert k) acc else acc
      ) {}

    for dep in req.deps do
      let depMods := dep.depModules.getD []
      let depStdImps := dep.stdlibImports.getD []
      let depAllowedMods := if depMods.isEmpty && priorMods.isEmpty then [] else depMods
      let hasUnimportedSibling := priorMods.any (fun pm => !depMods.contains pm)

      -- 2a. Independent DAG closure check when unimported siblings precede `dep`
      if !chainHasErr && hasUnimportedSibling then
        let isoKey := s!"{modePfx}:iso:{dep.module}:{dep.hash}"
        if (← lookupEnvCache cacheRef isoKey).isNone then
          let depCtxIso := Parser.mkInputContext dep.source dep.filename
          let (depHdrIso, _, depHdrMsgsIso) ← Parser.parseHeader depCtxIso
          if !depHdrMsgsIso.toList.any (·.severity == .error) then
            let depIsoMod := mode == .full && !depHdrIso.raw[0].isNone
            let (_, depStdKey) := formatStdHeaderKey depIsoMod false depStdImps
            let canReuseReqStdEnv ← do
              if depStdImps.isEmpty || (depIsoMod && !isFullModule) then
                pure false
              else if (← lookupEnvCache cacheRef depStdKey).isSome then
                pure false
              else
                let pinnedNow := (← cacheRef.get).totalPinnedMods
                let largeGraph := reqStdEnv.header.moduleNames.size >= 250 || pinnedNow >= 250
                let coveredByReq := depStdImps.all fun si =>
                  let m := si.module.trimAscii.toString
                  let needPub := depIsoMod && (si.isPublic.getD false)
                  req.stdlibImports.any fun rsi =>
                    rsi.module.trimAscii.toString == m && (!needPub || (rsi.isPublic.getD false))
                pure (largeGraph && coveredByReq)
            let (isoStdEnv, _, isoStdErrs) ←
              if canReuseReqStdEnv then
                let reused := if isFullModule && !depIsoMod then reqStdEnv.setExporting false else reqStdEnv
                pure (reused, "", [])
              else
                loadStdEnvFor dep.filename depIsoMod false depStdImps
            if !isoStdErrs.isEmpty then
              chainHasErr := true
              for sd in isoStdErrs do
                let wrapped := if sd.message.startsWith "In imported " then sd.message else s!"In imported {dep.filename}:{sd.line}: {sd.message}"
                preDiags := preDiags ++ [{
                  line := 1, column := 1, severity := "error",
                  message := wrapped
                }]
            else
              let mut isoEnv := isoStdEnv
              let mut isoSubNotKinds : List (String × List Name) := []
              for subDep in req.deps do
                if depMods.contains subDep.module then
                  let subDepMods := subDep.depModules.getD []
                  let subCtx := Parser.mkInputContext subDep.source subDep.filename
                  let (subHdr, subPs, _) ← Parser.parseHeader subCtx
                  let subLegacyPub := depIsoMod && subHdr.raw[0].isNone
                  let subBase := if depIsoMod then isoEnv.setExporting false else isoEnv
                  let subAllowedNK : NameSet := isoSubNotKinds.foldl (fun acc (m, ks) =>
                    if subDepMods.contains m then ks.foldl (fun a k => a.insert k) acc else acc
                  ) {}
                  let (subEnvOut, subOutNK, _, _) ←
                    runModuleCommandsStepwise mode subCtx subPs (subBase.setMainModule (strToLeanName subDep.module)) subAllowedNK subLegacyPub reqLeanOpts
                  let subNewNK := if mode == .proofOnly then subOutNK.toList.filter (fun k => !subAllowedNK.contains k) else []
                  isoSubNotKinds := isoSubNotKinds ++ [(subDep.module, subNewNK)]
                  isoEnv := subEnvOut
              let (_, depPsIso, _) ← Parser.parseHeader depCtxIso
              let isoAllowedNK : NameSet := isoSubNotKinds.foldl (fun acc (_, ks) =>
                ks.foldl (fun a k => a.insert k) acc
              ) {}
              let isoBase := if depIsoMod then isoEnv.setExporting false else isoEnv
              let (isoEnvOut, _, isoBundles, isoExtraDiags) ←
                runModuleCommandsStepwise mode depCtxIso depPsIso (isoBase.setMainModule (strToLeanName dep.module)) isoAllowedNK false reqLeanOpts
              let mut isoErrs : List (Nat × String) := []
              for ed in isoExtraDiags do
                if ed.severity == "error" then
                  isoErrs := isoErrs ++ [(ed.line, ed.message)]
              for ib in isoBundles do
                for im in ib.messages do
                  if im.severity == .error then
                    let itxt ← im.data.toString
                    isoErrs := isoErrs ++ [(im.pos.line, itxt.trimAscii.toString)]
              if !isoErrs.isEmpty then
                chainHasErr := true
                for (ln, msgTxt) in isoErrs do
                  preDiags := preDiags ++ [{
                    line     := 1
                    column   := 1
                    severity := "error"
                    message  := s!"In imported {dep.filename}:{ln}: {msgTxt}"
                  }]
              else
                insertEnvCache cacheRef isoKey isoEnvOut isoAllowedNK []

      -- 2b. Composite prefix chain assembly for `req.module`
      chainKey := s!"{chainKey}|dep:{dep.module}:{dep.hash}"
      let cachedDepOpt ← if !chainHasErr then lookupEnvCache cacheRef chainKey else pure none
      match cachedDepOpt with
      | some (cachedDepEnv, cachedDepNotKinds, cachedImpThms) =>
        let priorNK := buildNotKindsFor ownNotKindsByMod priorMods
        let newNK := if mode == .proofOnly then cachedDepNotKinds.toList.filter (fun k => !priorNK.contains k) else []
        ownNotKindsByMod := ownNotKindsByMod ++ [(dep.module, newNK)]
        curEnv := cachedDepEnv
        curUserNotKinds := cachedDepNotKinds
        curImportedThms := cachedImpThms
      | none =>
        if !chainHasErr then
          let depCtx := Parser.mkInputContext dep.source dep.filename
          let (depHdr, depParserState, depHdrMsgs) ← Parser.parseHeader depCtx
          if depHdrMsgs.toList.any (·.severity == .error) then
            chainHasErr := true
            for hm in depHdrMsgs.toList do
              if hm.severity == .error then
                let htxt ← hm.data.toString
                preDiags := preDiags ++ [{
                  line     := 1
                  column   := 1
                  severity := "error"
                  message  := s!"In imported {dep.filename}:{hm.pos.line}: {htxt.trimAscii.toString}"
                }]
          else
            let depAllowedWsNames : List Name := depAllowedMods.map strToLeanName
            let depHdrPolicy := if mode == .proofOnly then validateHeaderProofOnly depCtx.fileMap depHdr depAllowedWsNames else []
            if !depHdrPolicy.isEmpty then
              chainHasErr := true
              for pd in depHdrPolicy do
                preDiags := preDiags ++ [{
                  line     := 1
                  column   := 1
                  severity := "error"
                  message  := s!"In imported {dep.filename}:{pd.line}: {pd.message}"
                }]
            else
              let depLegacyPublic := isFullModule && depHdr.raw[0].isNone
              let depBaseEnv := if isFullModule then curEnv.setExporting false else curEnv
              let depEnvIn := depBaseEnv.setMainModule (strToLeanName dep.module)
              let depAllowedNK := buildNotKindsFor ownNotKindsByMod depAllowedMods
              let (depEnvOut, depOutNK, depBundles, depExtraDiags) ←
                runModuleCommandsStepwise mode depCtx depParserState depEnvIn depAllowedNK depLegacyPublic reqLeanOpts
              let newNK := if mode == .proofOnly then depOutNK.toList.filter (fun k => !depAllowedNK.contains k) else []
              ownNotKindsByMod := ownNotKindsByMod ++ [(dep.module, newNK)]
              curEnv := depEnvOut
              curUserNotKinds := buildNotKindsFor ownNotKindsByMod (priorMods ++ [dep.module])
              let mut depErrTexts : List (Nat × String) := []
              for ed in depExtraDiags do
                if ed.severity == "error" then
                  depErrTexts := depErrTexts ++ [(ed.line, ed.message)]
              for db in depBundles do
                for dm in db.messages do
                  if dm.severity == .error then
                    let dtxt ← dm.data.toString
                    depErrTexts := depErrTexts ++ [(dm.pos.line, dtxt.trimAscii.toString)]
              if !depErrTexts.isEmpty then
                chainHasErr := true
                for (ln, msgTxt) in depErrTexts do
                  preDiags := preDiags ++ [{
                    line     := 1
                    column   := 1
                    severity := "error"
                    message  := s!"In imported {dep.filename}:{ln}: {msgTxt}"
                  }]
              else if !chainHasErr then
                let depThms ← extractImportedTheoremsFromBundles dep.module dep.filename depCtx.fileMap depBundles
                for dt in depThms do
                  if !(curImportedThms.any (fun existing => existing.name == dt.name)) then
                    curImportedThms := curImportedThms ++ [dt]
                insertEnvCache cacheRef chainKey curEnv curUserNotKinds curImportedThms
      priorMods := priorMods ++ [dep.module]

    if chainHasErr then
      return ← mkEarlyErrorResponse mode t0 req preDiags

  let mainBaseEnv := if isFullModule then curEnv.setExporting false else curEnv
  let mainEnv := mainBaseEnv.setMainModule (strToLeanName req.module)
  let (_, _, cmdBundles, bodyExtraDiags) ←
    runModuleCommandsStepwise mode inputCtx parserState mainEnv curUserNotKinds false reqLeanOpts

  -- Collect diagnostics across all elaborated and skipped commands
  let mut diags : List DiagnosticOut := preDiags ++ bodyExtraDiags
  for b in cmdBundles do
    for msg in b.messages do
      diags := diags ++ [← messageToDiagnostic inputCtx.fileMap msg inputCtx.fileName]

  let mut treesOut : List TreeOut := []
  let mut metaLinksOut : List MetaLinkOut := []
  let mut usedTreeIds : List String := []

  let mut totalNodes := 0
  let mut openGoals := 0
  let mut metaLinkSeq := 0
  let mut treeIdx := 0

  for bundle in cmdBundles do
    let msgsInBundle := bundle.messages
    let envAtCmd := bundle.envAfter
    let declTrees := bundle.trees.flatMap collectDeclCommandTrees
    let multiDeclInBundle := declTrees.length > 1
    for (cmdStx, infoTree) in declTrees do
      if let some (declKind, rawName) := extractDeclHeader cmdStx then
          if let some (rootMVar, rootCtx, rootMCtx, finalMCtx) := findRootByGoal none infoTree then
            treeIdx := treeIdx + 1
            let declName := if rawName == "example" then s!"example_{treeIdx}" else rawName
            let cleanDeclId := (declName.replace "." "_").replace "'" "_"
            let baseTreeId := s!"tree_{cleanDeclId}"
            let treeId := if usedTreeIds.contains baseTreeId
              then s!"{baseTreeId}_{treeIdx}"
              else baseTreeId
            usedTreeIds := usedTreeIds ++ [treeId]

            let declRange := syntaxRangeOf inputCtx.fileMap cmdStx false
            let startLine := match declRange with
              | some r => r.startLine
              | none => 1
            let endLine := match declRange with
              | some r => r.endLine
              | none => startLine

            let baseFVars : List FVarId := match rootMCtx.findDecl? rootMVar with
              | some d => d.lctx.foldl (fun acc ld => if ld.isImplementationDetail then acc else acc ++ [ld.fvarId]) []
              | none => []

            let blockHolesRef ← IO.mkRef ([] : List (MVarId × GoalHoleOut))
            let claimedHolesRef ← IO.mkRef ([] : List MVarId)
            collectBlockHoles inputCtx.fileMap finalMCtx infoTree blockHolesRef claimedHolesRef
            let blockHoles ← blockHolesRef.get

            let steps ← collectSteps inputCtx.fileMap none infoTree
            let mut stepMap : List (MVarId × StepRecord) := []
            for st in steps do
              if !(stepMap.any (fun (k, _) => k == st.goalMVar)) then
                stepMap := stepMap ++ [(st.goalMVar, st)]

            let nodesRef ← IO.mkRef ([] : List NodeOut)
            let metaOwnersRef ← IO.mkRef ([] : List (String × List String))
            let treeHasOpenRef ← IO.mkRef false

            let appendNode
                (nodeId parentId : String)
                (premiseIds : List String)
                (goalStr goalHead : String)
                (nonPropGoal : Bool)
                (tactic rawTactic branchLabel ruleName ruleKind statusStr : String)
                (rng : Option SyntaxRangeOut)
                (hole : Option GoalHoleOut)
                (hyps typeParams : List HypOut)
                (mvars : List String)
                (depth sourceLine : Nat)
                : IO Unit := do
              nodesRef.modify (· ++ [{
                id          := nodeId
                treeId      := treeId
                parentId    := parentId
                premiseIds  := premiseIds
                goal        := goalStr
                goalHead    := goalHead
                nonPropGoal := nonPropGoal
                tactic      := tactic
                rawTactic   := rawTactic
                branchLabel := branchLabel
                ruleName    := ruleName
                ruleKind    := ruleKind
                status      := statusStr
                range       := rng
                hole        := hole
                hypotheses  := hyps
                typeParams  := typeParams
                metaVars    := mvars
                depth       := depth
                sourceLine  := sourceLine
              }])

            let rec buildNode
                (fuel : Nat)
                (mvar : MVarId)
                (parentId : String)
                (path : String)
                (incomingBranchLabel : String)
                (fallbackLine : Nat)
                (fallbackCtx : ContextInfo)
                (fallbackMCtx : MetavarContext)
                (depth : Nat)
                : IO String := do
              let nodeId := s!"{treeId}_{path}"
              if fuel == 0 then
                let (hyps, tParams, goalStr, gHead, _, mvars, nonProp) ← formatGoalState fallbackCtx fallbackMCtx mvar baseFVars
                appendNode nodeId parentId [] goalStr gHead nonProp
                  "…" "-- depth limit reached" incomingBranchLabel "…" "macro" "closed" none none hyps tParams mvars depth fallbackLine
                return nodeId

              match stepMap.find? (fun (k, _) => k == mvar) with
              | some (_, st) =>
                let fmtMVar := st.displayMVar.getD mvar
                let (hyps, tParams, goalStr, gHead, _, mvars, nonProp) ← formatGoalState st.ctxBefore st.mctxBefore fmtMVar baseFVars

                for mv in mvars do
                  metaOwnersRef.modify fun cur =>
                    match cur.find? (fun (k, _) => k == mv) with
                    | some (_, ids) =>
                      cur.map (fun (k, v) => if k == mv && !v.contains nodeId then (k, v ++ [nodeId]) else (k, v))
                    | none => cur ++ [(mv, [nodeId])]

                let mut childNodeIds : List String := []
                let mut childIdx := 0
                for childMVar in st.spawnedMVars do
                  let chLbl := (st.childBranchLabels.find? (·.1 == childMVar)).map (·.2) |>.getD ""
                  let cid ← buildNode (fuel - 1) childMVar nodeId s!"{path}_{childIdx}" chLbl st.sourceLine st.ctxBefore st.mctxAfter (depth + 1)
                  childNodeIds := childNodeIds ++ [cid]
                  childIdx := childIdx + 1

                let isOpenSelf := st.isSorry
                if isOpenSelf then treeHasOpenRef.set true

                let holeOpt : Option GoalHoleOut :=
                  if isOpenSelf then
                    st.range.map fun r => {
                      kind      := "sorry"
                      startByte := r.startByte
                      endByte   := r.endByte
                      indent    := st.indent
                    }
                  else none

                let statusStr := if isOpenSelf then "open" else "closed"
                let effBranchLabel := if incomingBranchLabel.isEmpty then st.selfBranchLabel else incomingBranchLabel
                appendNode nodeId parentId childNodeIds goalStr gHead nonProp st.tacticLabel st.rawTactic effBranchLabel
                  st.ruleName st.ruleKind statusStr st.range holeOpt hyps tParams mvars depth st.sourceLine
                pure nodeId

              | none =>
                let (hyps, tParams, goalStr, gHead, _, mvars, nonProp) ← formatGoalState fallbackCtx fallbackMCtx mvar baseFVars
                let unsolvedHole := (blockHoles.find? (fun (k, _) => k == mvar)).map (·.2)
                let emitUnsolved : IO String := do
                  treeHasOpenRef.set true
                  appendNode nodeId parentId [] goalStr gHead nonProp
                    "unsolved" "-- unsolved goal" incomingBranchLabel "open" "open" "open" none unsolvedHole hyps tParams mvars depth fallbackLine
                  pure nodeId
                match finalMCtx.eAssignment.find? mvar with
                | some assignedExpr =>
                  if !assignedExpr.hasSorry && (collectUnassignedExprMVars finalMCtx assignedExpr).isEmpty then
                    let ctxFinal := { fallbackCtx with mctx := finalMCtx }
                    let valPretty ← match finalMCtx.findDecl? mvar with
                      | some d =>
                        ctxFinal.runMetaM d.lctx do
                          let inst ← instantiateMVars assignedExpr
                          pure (← ppExpr inst).pretty
                      | none => pure "term"
                    let shortVal := truncateChars valPretty 16
                    appendNode nodeId parentId [] goalStr gHead nonProp
                      s!"unified := {valPretty}" s!"-- unified metavariable := {valPretty}" incomingBranchLabel
                      s!"unify ({shortVal})" "axiom" "closed" none none hyps tParams mvars depth fallbackLine
                    pure nodeId
                  else
                    emitUnsolved
                | none =>
                  emitUnsolved

            let rootNodeId ← buildNode 512 rootMVar "" "r" "" startLine rootCtx rootMCtx 0
            let builtNodes ← nodesRef.get
            let treeHasOpen ← treeHasOpenRef.get
            let (_, _, rootGoalStr, _, rootConclusionHead, _, _) ← formatGoalState rootCtx rootMCtx rootMVar baseFVars

            for nd in builtNodes do
              totalNodes := totalNodes + 1
              if nd.status == "open" then openGoals := openGoals + 1

            let metaOwners ← metaOwnersRef.get
            for (mv, owners) in metaOwners do
              if owners.length >= 2 then
                for i in [0 : owners.length - 1] do
                  metaLinkSeq := metaLinkSeq + 1
                  metaLinksOut := metaLinksOut ++ [{
                    id       := s!"meta_{treeIdx}_{metaLinkSeq}"
                    metaVar  := mv
                    fromNode := owners[i]!
                    toNode   := owners[i+1]!
                    reason   := s!"Shared metavariable {mv} in MetavarContext"
                  }]

            -- Transitive axiom & indirect-sorry inspection via `Lean.collectAxioms`
            let mut usedAxSet : NameSet := {}
            let mut qualDeclName : String := ""
            if declKind != "example" then
              let matchedConsts := bundle.addedConsts.filter fun c =>
                let userC := (Lean.privateToUserName? c).getD c
                let cs := userC.eraseMacroScopes.toString
                !userC.isAnonymous && !userC.hasMacroScopes && !hasInternalNameComponent userC && !isCompilerGeneratedAuxSuffix userC &&
                  (cs == rawName || cs.endsWith ("." ++ rawName))
              match matchedConsts.head? with
              | some c0 =>
                qualDeclName := ((Lean.privateToUserName? c0).getD c0).eraseMacroScopes.toString
              | none =>
                qualDeclName := match bundle.cmdOut with
                  | some co => if co.nsPrefix.isEmpty then declName else s!"{co.nsPrefix}.{declName}"
                  | none    => declName
              let targetConsts := if matchedConsts.isEmpty then bundle.addedConsts else matchedConsts
              for c in targetConsts do
                for ax in collectAxiomsPure envAtCmd c do
                  usedAxSet := usedAxSet.insert ax
            else
              -- `example` rolls back environment additions, so inspect constants in its root proof & goal
              let ctxFinal := { rootCtx with mctx := finalMCtx }
              let exprConsts ← match finalMCtx.findDecl? rootMVar with
                | some d =>
                  ctxFinal.runMetaM d.lctx do
                    let tgt ← instantiateMVars d.type
                    let mut cs := tgt.getUsedConstants
                    if let some assigned := finalMCtx.eAssignment.find? rootMVar then
                      let prf ← instantiateMVars assigned
                      cs := cs ++ prf.getUsedConstants
                    pure cs
                | none => pure #[]
              for uc in exprConsts do
                if (envAtCmd.setExporting false).find? uc matches some (.axiomInfo _) then
                  usedAxSet := usedAxSet.insert uc
                for ax in collectAxiomsPure envAtCmd uc do
                  usedAxSet := usedAxSet.insert ax

            let hasTransitiveSorry := usedAxSet.contains ``sorryAx
            let userAxioms : List String :=
              (usedAxSet.toList.filter fun a => a != ``sorryAx && !isStandardAxiom a)
                |>.map Name.toString
                |>.mergeSort (· < ·)

            -- Kernel-truthful declaration verdict (`verified` | `axiomatic` | `incomplete` | `error`):
            -- `error` iff a written command/term/tactic in this command bundle was rejected;
            -- `incomplete` iff open proof obligations or direct/indirect `sorryAx` remain;
            -- `axiomatic` iff closed cleanly using one or more user-declared `axiom`s;
            -- `verified` iff closed cleanly using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
            let msgsInDecl :=
              if !multiDeclInBundle then msgsInBundle
              else match declRange with
                | some r => msgsInBundle.filter fun m => m.pos.line >= r.startLine && m.pos.line <= r.endLine
                | none   => msgsInBundle
            let declHasErr := msgsInDecl.any fun m =>
              m.severity == .error && !isOpenObligationMsg inputCtx.fileMap m
            let declHasOpenObligation :=
              treeHasOpen || hasTransitiveSorry || msgsInDecl.any (isOpenObligationMsg inputCtx.fileMap)
            let verdict :=
              if declHasErr then "error"
              else if declHasOpenObligation then "incomplete"
              else if !userAxioms.isEmpty then "axiomatic"
              else "verified"

            treesOut := treesOut ++ [{
              id             := treeId
              name           := declName
              qualifiedName  := qualDeclName
              declKind       := declKind
              statement      := rootGoalStr
              conclusionHead := rootConclusionHead
              verdict        := verdict
              usedAxioms     := userAxioms
              range          := declRange
              startLine      := startLine
              endLine        := endLine
              rootId         := rootNodeId
              nodes          := builtNodes
            }]
          else if declKind == "theorem" || declKind == "example" then
            -- Term-mode or equation-mode `theorem` / `lemma` / `example` (no `by` tactic block):
            -- extract signature, proof term summary, transitive axioms, and `sorryAx` directly from kernel environment & InfoTree.
            treeIdx := treeIdx + 1
            let declName := if rawName == "example" then s!"example_{treeIdx}" else rawName
            let cleanDeclId := (declName.replace "." "_").replace "'" "_"
            let baseTreeId := s!"tree_{cleanDeclId}"
            let treeId := if usedTreeIds.contains baseTreeId
              then s!"{baseTreeId}_{treeIdx}"
              else baseTreeId
            usedTreeIds := usedTreeIds ++ [treeId]
            let rootNodeId := s!"{treeId}_r"

            let declRange := syntaxRangeOf inputCtx.fileMap cmdStx false
            let startLine := match declRange with
              | some r => r.startLine
              | none => 1
            let endLine := match declRange with
              | some r => r.endLine
              | none => startLine

            let (termConsts, termHasSorry) := collectTermInfoConstantsAndSorry infoTree
            let mut usedAxSet : NameSet := {}
            let mut qualDeclName : String := ""
            let mut primaryConst : Option Name := none

            if declKind != "example" then
              let matchedConsts := bundle.addedConsts.filter fun c =>
                let userC := (Lean.privateToUserName? c).getD c
                let cs := userC.eraseMacroScopes.toString
                !userC.isAnonymous && !userC.hasMacroScopes && !hasInternalNameComponent userC && !isCompilerGeneratedAuxSuffix userC &&
                  (cs == rawName || cs.endsWith ("." ++ rawName))
              match matchedConsts.head? with
              | some c0 =>
                primaryConst := some c0
                qualDeclName := ((Lean.privateToUserName? c0).getD c0).eraseMacroScopes.toString
              | none =>
                qualDeclName := match bundle.cmdOut with
                  | some co => if co.nsPrefix.isEmpty then declName else s!"{co.nsPrefix}.{declName}"
                  | none    => declName
              let targetConsts := if matchedConsts.isEmpty then bundle.addedConsts else matchedConsts
              for c in targetConsts do
                for ax in collectAxiomsPure envAtCmd c do
                  usedAxSet := usedAxSet.insert ax
              if targetConsts.isEmpty then
                for uc in termConsts do
                  if (envAtCmd.setExporting false).find? uc matches some (.axiomInfo _) then
                    usedAxSet := usedAxSet.insert uc
                  for ax in collectAxiomsPure envAtCmd uc do
                    usedAxSet := usedAxSet.insert ax
            else
              for uc in termConsts do
                if (envAtCmd.setExporting false).find? uc matches some (.axiomInfo _) then
                  usedAxSet := usedAxSet.insert uc
                for ax in collectAxiomsPure envAtCmd uc do
                  usedAxSet := usedAxSet.insert ax

            let fmtBaseOpts := applyReqLeanOptions mode (match mode with | .proofOnly => proofOnlyBaseOptions | .full => fullModeBaseOptions) reqLeanOpts
            let mut hyps : List HypOut := []
            let mut typeParams : List HypOut := []
            let mut rootGoalStr : String := "Prop"
            let mut rootGoalHead : String := ""
            let mut rootConclusionHead : String := ""
            let mut nonProp : Bool := false

            match primaryConst >>= (envAtCmd.setExporting false).find? with
            | some cinfo =>
              if let some (hs, tps, sStr, gHd, cHd, np) ← formatConstantSignature envAtCmd inputCtx.fileName inputCtx.fileMap fmtBaseOpts cinfo.type true then
                hyps := hs
                typeParams := tps
                rootGoalStr := sStr
                rootGoalHead := gHd
                rootConclusionHead := cHd
                nonProp := np
            | none =>
              let declBody := if cmdStx.getNumArgs >= 2 then cmdStx[1] else cmdStx
              for a in declBody.getArgs do
                if a.getKind == `Lean.Parser.Command.declSig || a.getKind == `Lean.Parser.Command.optDeclSig then
                  if let some tyNode := findTypeSpecTerm a then
                    let lbl := extractSyntaxCleanLabel inputCtx.fileMap tyNode
                    if !lbl.isEmpty then
                      rootGoalStr := lbl
                    else if let (some sp, some ep) := (tyNode.getPos? false, tyNode.getTailPos? false) then
                      let rawLbl := collapseWsLabel (String.Pos.Raw.extract inputCtx.fileMap.source sp ep)
                      if !rawLbl.isEmpty then
                        rootGoalStr := rawLbl

            let declNode := if cmdStx.getNumArgs >= 2 then cmdStx[1] else cmdStx
            let mut termRaw : String := ""
            let mut termRange : Option SyntaxRangeOut := none
            let mut termLine : Nat := startLine
            for a in declNode.getArgs do
              if a.getKind == `Lean.Parser.Command.declValSimple && a.getNumArgs >= 2 then
                let termStx := a[1]
                termRange := syntaxRangeOf inputCtx.fileMap termStx false
                if let some r := termRange then
                  termLine := r.startLine
                match termStx.getPos? false, termStx.getTailPos? false with
                | some sp, some ep =>
                  termRaw := (String.Pos.Raw.extract inputCtx.fileMap.source sp ep).trimAscii.toString
                | _, _ => pure ()

            let msgsInDecl :=
              if !multiDeclInBundle then msgsInBundle
              else match declRange with
                | some r => msgsInBundle.filter fun m => m.pos.line >= r.startLine && m.pos.line <= r.endLine
                | none   => msgsInBundle
            let declHasErr := msgsInDecl.any fun m =>
              m.severity == .error && !isOpenObligationMsg inputCtx.fileMap m
            let hasTransitiveSorry := usedAxSet.contains ``sorryAx || termHasSorry
            let userAxioms : List String :=
              (usedAxSet.toList.filter fun a => a != ``sorryAx && !isStandardAxiom a)
                |>.map Name.toString
                |>.mergeSort (· < ·)
            let declHasOpenObligation :=
              hasTransitiveSorry || msgsInDecl.any (isOpenObligationMsg inputCtx.fileMap)
            let verdict :=
              if declHasErr then "error"
              else if declHasOpenObligation then "incomplete"
              else if !userAxioms.isEmpty then "axiomatic"
              else "verified"

            let isBareSorry := termRaw == "sorry"
            let nodeStatus := if isBareSorry then "open" else "closed"
            let holeOpt : Option GoalHoleOut :=
              if isBareSorry then
                termRange.map fun r => {
                  kind      := "sorry"
                  startByte := r.startByte
                  endByte   := r.endByte
                  indent    := 0
                }
              else none
            let tacLbl := if termRaw.isEmpty then "term" else firstLineClean termRaw
            let rawTac := if termRaw.isEmpty then tacLbl else termRaw
            let (rName, rKind) :=
              if isBareSorry then ("sorry", "open")
              else (s!"term ({truncateChars tacLbl 16})", "axiom")

            totalNodes := totalNodes + 1
            if nodeStatus == "open" then
              openGoals := openGoals + 1

            let rootNode : NodeOut := {
              id          := rootNodeId
              treeId      := treeId
              parentId    := ""
              premiseIds  := []
              goal        := rootGoalStr
              goalHead    := rootGoalHead
              nonPropGoal := nonProp
              tactic      := tacLbl
              rawTactic   := rawTac
              branchLabel := ""
              ruleName    := rName
              ruleKind    := rKind
              status      := nodeStatus
              range       := termRange
              hole        := holeOpt
              hypotheses  := hyps
              typeParams  := typeParams
              metaVars    := []
              depth       := 0
              sourceLine  := termLine
            }

            treesOut := treesOut ++ [{
              id             := treeId
              name           := declName
              qualifiedName  := qualDeclName
              declKind       := declKind
              statement      := rootGoalStr
              conclusionHead := rootConclusionHead
              verdict        := verdict
              usedAxioms     := userAxioms
              range          := declRange
              startLine      := startLine
              endLine        := endLine
              rootId         := rootNodeId
              nodes          := [rootNode]
            }]

  let commandsOut := cmdBundles.filterMap (·.cmdOut)
  let elapsedUs := ((← IO.monoNanosNow) - t0) / 1000
  let resp : RespOut := {
    id := req.id
    forest := {
      filename         := req.filename
      engineMode       := mode.engineModeStr
      leanVersion      := s!"Lean {Lean.versionString}"
      parseTimeUs      := elapsedUs
      trees            := treesOut
      importedTheorems := curImportedThms
      commands         := commandsOut
      metaLinks        := metaLinksOut
      diagnostics      := diags
      stats            := {
        totalTrees := treesOut.length
        totalNodes := totalNodes
        openGoals  := openGoals
      }
    }
  }
  return toJson resp

unsafe def dumpSyntaxRegistryJson : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let ctx := Parser.mkInputContext "import Std\n" "<registry-dump>"
  let (hdr, _, msgs) ← Parser.parseHeader ctx
  let (stdEnv, hdrMsgs) ← processHeader hdr {} msgs ctx
  for m in hdrMsgs.toList do
    if m.severity == .error then
      throw <| IO.userError (← m.data.toString)
  let updEnv ← updateEnvAttributesImpl stdEnv
  let pState := Parser.parserExtension.getState updEnv
  let mut catFields : List (String × Json) := []
  let sortedCats := pState.categories.toList.mergeSort (fun a b => a.1.toString < b.1.toString)
  for (catName, cat) in sortedCats do
    let ks := cat.kinds.toList.map (·.1.toString) |>.mergeSort (· < ·)
    catFields := catFields ++ [(catName.toString, toJson ks)]
  let allKinds := pState.kinds.toList.map (·.1.toString) |>.mergeSort (· < ·)
  let attrs := (getAttributeNames updEnv).map Name.toString |>.mergeSort (· < ·)
  let allowedCmds := allowedTopCommandKinds.map Name.toString |>.mergeSort (· < ·)
  let allowedAttrs := allowedSimpleAttrs.map Name.toString |>.mergeSort (· < ·)
  let out := Json.mkObj [
    ("leanVersion", Json.str Lean.versionString),
    ("allKindsCount", toJson allKinds.length),
    ("attributesCount", toJson attrs.length),
    ("allowedTopCommandKinds", toJson allowedCmds),
    ("allowedSimpleAttrs", toJson allowedAttrs),
    ("categories", Json.mkObj catFields),
    ("allKinds", toJson allKinds),
    ("attributes", toJson attrs)
  ]
  let stdout ← IO.getStdout
  stdout.putStrLn out.compress
  stdout.flush

def resolveWorkerMode (args : List String) : IO (Bool × WorkerMode × Option String) := do
  let mut dumpReg := false
  let mut rawModeOpt : Option String := none
  let mut ipcOutOpt : Option String := none
  for a in args do
    if a == "--dump-syntax-registry" then
      dumpReg := true
    else if a.startsWith "--mode=" then
      rawModeOpt := some ((a.drop 7).trimAscii.toString)
    else if a.startsWith "--ipc-out=" then
      let p := (a.drop 10).trimAscii.toString
      if !p.isEmpty then
        ipcOutOpt := some p
  if rawModeOpt.isNone then
    if let some envMode ← IO.getEnv "PROOF_FOREST_LEAN_MODE" then
      let trimmed := envMode.trimAscii.toString
      if !trimmed.isEmpty then
        rawModeOpt := some trimmed
  let mode ← match rawModeOpt with
    | none | some "proof-only" => pure WorkerMode.proofOnly
    | some "full" => pure WorkerMode.full
    | some other => throw <| IO.userError s!"unsupported Proof Forest Lean mode '{other}' (expected 'proof-only' or 'full')"
  if mode == .full then
    if (← IO.getEnv "PROOF_FOREST_WORKER_SLIM") == some "1" then
      throw <| IO.userError "slim proof-only worker binary cannot be started in '--mode=full'"
  return (dumpReg, mode, ipcOutOpt)

unsafe def workerLoop (args : List String) : IO Unit := do
  let (dumpReg, mode, ipcOutOpt) ← resolveWorkerMode args
  if dumpReg then
    dumpSyntaxRegistryJson
    return

  enableInitializersExecution
  initSearchPath (← findSysroot)
  let cacheRef ← IO.mkRef ({} : EnvCache)
  let stdin ← IO.getStdin
  let ipcOut ← match ipcOutOpt with
    | some p =>
      let h ← IO.FS.Handle.mk p .append
      pure (IO.FS.Stream.ofHandle h)
    | none =>
      IO.getStdout

  -- Warm up base `Init` environment immediately on worker boot so the first user click is instant!
  let env ← initWarmEnv
  cacheRef.set { initEnv := some env, entries := [] }

  ipcOut.putStrLn s!"\{\"ready\":true,\"mode\":\"{mode.modeStr}\",\"leanVersion\":\"Lean {Lean.versionString}\"}"
  ipcOut.flush

  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let parsedJson := Json.parse trimmed
      let fallbackId : Nat := match parsedJson with
        | .ok j => (j.getObjValAs? Nat "id").toOption.getD 0
        | .error _ => 0
      let respJson ← match parsedJson >>= fromJson? with
        | .ok (req : ReqMsg) =>
          try
            elaborateToJson mode cacheRef req
          catch e =>
            pure <| Json.mkObj [
              ("id", toJson req.id),
              ("error", Json.str e.toString)
            ]
        | .error err =>
          pure <| Json.mkObj [
            ("id", toJson fallbackId),
            ("error", Json.str err)
          ]
      ipcOut.putStrLn respJson.compress
      ipcOut.flush

end ProofForest

def main (args : List String) : IO Unit := unsafe ProofForest.workerLoop args
