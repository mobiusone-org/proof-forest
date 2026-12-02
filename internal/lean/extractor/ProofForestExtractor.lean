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
  name  : String
  type  : String
  isNew : Bool := false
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

structure LemmaLinkOut where
  id         : String
  fromTreeId : String
  toTreeId   : String
  toNodeId   : String
  lemmaName  : String
  deriving ToJson

structure MetaLinkOut where
  id       : String
  metaVar  : String
  fromNode : String
  toNode   : String
  reason   : String
  deriving ToJson

structure NodeOut where
  id          : String
  path        : String
  treeId      : String
  parentId    : String
  premiseIds  : List String
  branchLabel : String
  goal        : String
  tactic      : String
  rawTactic   : String
  ruleName    : String
  ruleKind    : String
  status      : String
  range       : Option SyntaxRangeOut := none
  hole        : Option GoalHoleOut := none
  hypotheses  : List HypOut
  addedHyps   : List HypOut
  metaVars    : List String
  depth       : Nat
  sourceLine  : Nat
  deriving ToJson

structure TreeOut where
  id        : String
  name      : String
  declKind  : String
  statement : String
  verdict   : String
  range     : Option SyntaxRangeOut := none
  startLine : Nat
  endLine   : Nat
  rootId    : String
  nodes     : List NodeOut
  deriving ToJson

structure ForestStatsOut where
  totalTrees   : Nat
  totalNodes   : Nat
  provenNodes  : Nat
  openGoals    : Nat
  macroNodes   : Nat
  coupledPairs : Nat
  deriving ToJson

structure ForestOut where
  language    : String := "lean4"
  fileExt     : String := ".lean"
  filename    : String
  source      : String
  engineMode  : String := "lean4-kernel"
  leanVersion : String
  parseTimeUs : Nat
  trees       : List TreeOut
  lemmaLinks  : List LemmaLinkOut
  metaLinks   : List MetaLinkOut
  diagnostics : List DiagnosticOut
  stats       : ForestStatsOut
  deriving ToJson

structure RespOut where
  id     : Nat
  forest : ForestOut
  deriving ToJson

structure StepRecord where
  goalMVar     : MVarId
  spawnedMVars : List MVarId
  branchLabel  : String
  tacticLabel  : String
  rawTactic    : String
  ruleName     : String
  ruleKind     : String
  isSorry      : Bool
  sourceLine   : Nat
  range        : Option SyntaxRangeOut
  ctxBefore    : ContextInfo
  mctxBefore   : MetavarContext
  mctxAfter    : MetavarContext

structure DepMod where
  module   : String := ""
  filename : String := ""
  source   : String := ""
  hash     : String := ""
  deriving FromJson

structure StdImport where
  module : String := ""
  line   : Nat := 1
  deriving FromJson

structure ReqMsg where
  id            : Nat := 0
  module        : String := "Scratchpad"
  filename      : String := "Scratchpad.lean"
  source        : String := ""
  stdlibImports : List StdImport := []
  deps          : List DepMod := []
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

def isIdentContChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || ('₀' <= c && c <= '₉') ||
  ('ₐ' <= c && c <= 'ₜ') || (c.toNat >= 0x0391 && c.toNat <= 0x03C9)

def hasPrefixChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => h == n && hasPrefixChars hs ns

def containsIdentToken (haystack needle : String) : Bool :=
  let nChars := needle.toList
  let nLen := nChars.length
  if nLen == 0 then false
  else
    let rec go (prevIdent : Bool) (cs : List Char) : Bool :=
      match cs with
      | [] => false
      | c :: rest =>
        let matchHere :=
          !prevIdent &&
          hasPrefixChars cs nChars &&
          match cs.drop nLen with
          | [] => true
          | nextC :: _ => !isIdentContChar nextC
        if matchHere then true
        else go (isIdentContChar c) rest
    go false haystack.toList

def truncateChars (s : String) (maxLen : Nat) : String :=
  let cs := s.toList
  if cs.length <= maxLen then s
  else String.ofList (cs.take (maxLen - 1)) ++ "…"

def syntaxRangeOf (fileMap : FileMap) (stx : Syntax) (canonicalOnly : Bool := true) : Option SyntaxRangeOut := do
  let sp ← stx.getPos? canonicalOnly
  let ep ← stx.getTailPos? canonicalOnly
  let spos := fileMap.toPosition sp
  let epos := fileMap.toPosition ep
  some {
    startByte := sp.byteIdx
    endByte   := ep.byteIdx
    startLine := spos.line
    startCol  := spos.column + 1
    endLine   := epos.line
    endCol    := epos.column + 1
  }

-- Semantic Classification Criterion:
--   * Open Proof Obligation (`incomplete` / amber): Every written syntax, binder, term, and tactic
--     elaborated validly, and the message solely reports remaining unclosed subgoals
--     (`hasSorry` or block-level `Tactic.unsolvedGoals`, excluding explicit `done` assertions).
--   * Invalid Step (`error` / red): A written command, term, or tactic itself was rejected by the
--     kernel/elaborator (syntax error, unknown identifier, type mismatch, failed tactic, `done` failure).
def isUnsolvedGoalsTag (msg : Message) : Bool :=
  msg.kind == `Tactic.unsolvedGoals || msg.data.hasTag (· == `Tactic.unsolvedGoals)

def isExplicitDoneFailure (fileMap : FileMap) (msg : Message) : Bool :=
  match msg.endPos with
  | some ep =>
    let sp := fileMap.ofPosition msg.pos
    let epPos := fileMap.ofPosition ep
    String.Pos.Raw.extract fileMap.source sp epPos == "done"
  | none => false

def isOpenObligationMsg (fileMap : FileMap) (msg : Message) : Bool :=
  msg.kind == `hasSorry ||
  msg.data.hasTag (· == `hasSorry) ||
  (isUnsolvedGoalsTag msg && !isExplicitDoneFailure fileMap msg)

def messageToDiagnostic (fileMap : FileMap) (msg : Message) : IO DiagnosticOut := do
  let isObligation := isOpenObligationMsg fileMap msg
  let isUnsolvedBlock := isUnsolvedGoalsTag msg && !isExplicitDoneFailure fileMap msg
  let sev :=
    if isObligation then "warning"
    else match msg.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "info"
  let txt ← msg.data.toString
  let sByte := (fileMap.ofPosition msg.pos).byteIdx
  -- Block-level `Tactic.unsolvedGoals` spans the entire `by ...` block; anchor its range to the
  -- block opener so valid child tactics and `sorry` obligations inside the block are not underlined.
  let (eLine, eCol, eByte) :=
    if isUnsolvedBlock then (0, 0, sByte)
    else match msg.endPos with
      | some ep => (ep.line, ep.column + 1, (fileMap.ofPosition ep).byteIdx)
      | none    => (0, 0, sByte)
  return {
    startByte := sByte
    endByte   := eByte
    line      := msg.pos.line
    column    := msg.pos.column + 1
    endLine   := eLine
    endColumn := eCol
    severity  := sev
    message   := txt.trimAscii.toString
  }

def classifyTactic (kind : Name) (raw : String) : String × String × Bool :=
  let kStr := kind.toString
  let trimmed := firstLineClean raw
  let head := (trimmed.splitOn " ").headD trimmed
  if kStr.endsWith "tacticSorry" || head == "sorry" || head == "admit" then
    ("sorry", "open", true)
  else if head == "intro" || head == "intros" then
    ("→I", "intro", false)
  else if head == "have" then
    let parts := trimmed.splitOn " "
    let hName := if parts.length > 1 then parts[1]! else "h"
    (s!"Have ({hName})", "structural", false)
  else if head == "suffices" then
    ("Suffices", "structural", false)
  else if head == "induction" then
    let parts := trimmed.splitOn " "
    let v := if parts.length > 1 then parts[1]! else ""
    (if v.isEmpty then "Ind" else s!"Ind ({v})", "structural", false)
  else if head == "cases" || head == "rcases" then
    let parts := trimmed.splitOn " "
    let v := if parts.length > 1 then parts[1]! else ""
    (if v.isEmpty then "Cases" else s!"Cases ({v})", "structural", false)
  else if head == "constructor" then
    ("∧I", "structural", false)
  else if head == "left" then
    ("∨I₁", "structural", false)
  else if head == "right" then
    ("∨I₂", "structural", false)
  else if head == "apply" then
    let arg := truncateChars ((trimmed.drop 6).trimAscii.toString) 20
    (s!"App ({arg})", "apply", false)
  else if head == "exact" then
    let arg := truncateChars ((trimmed.drop 6).trimAscii.toString) 18
    (s!"exact {arg}", "axiom", false)
  else if head == "rfl" || kStr.endsWith "tacticRfl" then
    ("rfl", "axiom", false)
  else if head == "assumption" || head == "trivial" || head == "contradiction" then
    (head, "axiom", false)
  else if head == "rw" || head == "rewrite" then
    (truncateChars trimmed 24, "rewrite", false)
  else if head == "unfold" || head == "dsimp" || head == "change" then
    (truncateChars trimmed 22, "rewrite", false)
  else if head == "simp" || head == "simp_all" || head == "omega" || head == "decide" || head == "linarith" || head == "ring" || head == "aesop" || head == "tauto" then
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
  s.endsWith "tacticLet__" ||
  s.endsWith "tacticSuffices_" ||
  s.endsWith "induction" ||
  s.endsWith "cases" ||
  s.endsWith "rcases" ||
  head == "have" || head == "suffices" || head == "induction" || head == "cases" || head == "rcases"

def extractBranchTag (raw : String) : String :=
  let t := firstLineClean raw
  if t.startsWith "|" then
    let body := (t.drop 1).trimAscii.toString
    let tagPart := (body.splitOn "=>").headD body
    "| " ++ tagPart.trimAscii.toString
  else ""

def dedupMVars (xs : List MVarId) : List MVarId :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def hasDirectCdotChild (children : PersistentArray InfoTree) : Bool :=
  children.toList.any fun ch =>
    match ch with
    | .node (.ofTacticInfo cti) _ => cti.stx.getKind.toString.endsWith "cdot"
    | .context _ (.node (.ofTacticInfo cti) _) => cti.stx.getKind.toString.endsWith "cdot"
    | _ => false

-- Records the innermost enclosing tactic sequence (`tacticSeq1Indented` / `tacticSeqBracketed`)
-- for each unsolved MVarId so `scaffold` knows the exact tail byte, visual indent, and goal index.
partial def collectBlockHoles
    (fileMap : FileMap)
    (finalMCtx : MetavarContext)
    (tree : InfoTree)
    (holesRef : IO.Ref (List (MVarId × GoalHoleOut)))
    : IO Unit := do
  match tree with
  | .context _ ch => collectBlockHoles fileMap finalMCtx ch holesRef
  | .hole _ => pure ()
  | .node info children =>
    for ch in children.toList do
      collectBlockHoles fileMap finalMCtx ch holesRef
    match info with
    | .ofTacticInfo ti =>
      let ks := ti.stx.getKind.toString
      if ks.endsWith "tacticSeq1Indented" || ks.endsWith "tacticSeqBracketed" then
        if let some rng := syntaxRangeOf fileMap ti.stx true then
          let inherited := ti.goalsBefore.drop 1
          let curRecorded ← holesRef.get
          let unsolved := dedupMVars <| ti.goalsAfter.filter fun g =>
            !inherited.contains g &&
            !(curRecorded.any (fun (k, _) => k == g)) &&
            (match finalMCtx.eAssignment.find? g with
             | some e => e.hasSorry
             | none => true)
          if !unsolved.isEmpty then
            let useBullets := unsolved.length >= 2 || hasDirectCdotChild children
            let indent := rng.startCol - 1
            let mut idx := 0
            for g in unsolved do
              let hole : GoalHoleOut := {
                kind       := "unsolved"
                startByte  := rng.endByte
                endByte    := rng.endByte
                indent     := indent
                goalIndex  := idx
                goalCount  := unsolved.length
                useBullets := useBullets
              }
              holesRef.modify (· ++ [(g, hole)])
              idx := idx + 1
    | _ => pure ()

-- Collects user-level tactic transitions from an InfoTree subtree.
partial def collectSteps
    (fileMap : FileMap)
    (ctxOpt : Option ContextInfo)
    (tree : InfoTree)
    (pendingBranch : String := "")
    : IO (List StepRecord) := do
  match tree with
  | .context pctx child =>
    let nextCtx := pctx.mergeIntoOuter? ctxOpt
    collectSteps fileMap nextCtx child pendingBranch
  | .hole _ =>
    pure []
  | .node info children =>
    match info, ctxOpt with
    | .ofTacticInfo ti, some ctx =>
      let kind := ti.stx.getKind
      let posOpt := ti.stx.getPos? true
      let rawReprint := (ti.stx.reprint.getD "").trimAscii.toString

      -- Induction/cases alternative `| tag => ...`
      if kind == `null && posOpt.isSome && rawReprint.startsWith "|" then
        let tag := extractBranchTag rawReprint
        let mut acc : List StepRecord := []
        for ch in children.toList do
          let sub ← collectSteps fileMap (some ctx) ch (if tag.isEmpty then pendingBranch else tag)
          acc := acc ++ sub
        return acc

      if posOpt.isNone || isWrapperKind kind then
        let mut acc : List StepRecord := []
        let mut curBranch := pendingBranch
        for ch in children.toList do
          let sub ← collectSteps fileMap (some ctx) ch curBranch
          if !sub.isEmpty then curBranch := ""
          acc := acc ++ sub
        return acc

      let rngOpt := syntaxRangeOf fileMap ti.stx true
      let line := match rngOpt with
        | some r => r.startLine
        | none => 0
      let cleanTac := firstLineClean rawReprint
      let head := (cleanTac.splitOn " ").headD cleanTac

      match ti.goalsBefore with
      | [] => pure []
      | g0 :: restBefore =>
        let (ruleName, ruleKind, isSorry) := classifyTactic kind cleanTac
        let directAfter := ti.goalsAfter.filter (fun g => !restBefore.contains g && g != g0)
        let mkStep (spawned : List MVarId) : StepRecord := {
          goalMVar     := g0
          spawnedMVars := spawned
          branchLabel  := pendingBranch
          tacticLabel  := cleanTac
          rawTactic    := if rawReprint.isEmpty then cleanTac else rawReprint
          ruleName     := ruleName
          ruleKind     := ruleKind
          isSorry      := isSorry
          sourceLine   := line
          range        := rngOpt
          ctxBefore    := ctx
          mctxBefore   := ti.mctxBefore
          mctxAfter    := ti.mctxAfter
        }

        if isCompoundKind kind head then
          let mut childSteps : List StepRecord := []
          for ch in children.toList do
            let sub ← collectSteps fileMap (some ctx) ch ""
            childSteps := childSteps ++ sub

          let producedInside := childSteps.foldl (fun acc s => acc ++ s.spawnedMVars) []
          let entryGoals := dedupMVars <|
            (childSteps.map (·.goalMVar)).filter (fun g =>
              g != g0 && !restBefore.contains g && !producedInside.contains g)

          let allSpawned := dedupMVars (entryGoals ++ directAfter)
          return mkStep allSpawned :: childSteps
        else
          -- Atomic / Macro leaf tactic: do NOT descend into internal macro expansions (`rw`, `simp`, `omega`)
          return [mkStep (dedupMVars directAfter)]
    | _, _ =>
      let mut acc : List StepRecord := []
      for ch in children.toList do
        let sub ← collectSteps fileMap ctxOpt ch pendingBranch
        acc := acc ++ sub
      return acc

-- Collects unassigned expression metavariables (`?w`) appearing inside an expression
def collectExprMVars (e : Expr) : List MVarId :=
  let (_, st) := StateT.run (go e) []
  st.reverse
where
  go (x : Expr) : StateM (List MVarId) Unit := do
    match x with
    | .mvar id =>
      let cur ← get
      if !cur.contains id then set (id :: cur)
    | .app f a => go f; go a
    | .lam _ t b _ => go t; go b
    | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()

-- Pretty-prints a goal MVarId's local hypotheses Γ and target φ inside its recorded MetavarContext
def formatGoalState
    (ctx : ContextInfo)
    (mctx : MetavarContext)
    (mvarId : MVarId)
    (baseFVars : List FVarId)
    : IO (List HypOut × String × List String) := do
  match mctx.findDecl? mvarId with
  | none => pure ([], "⊤", [])
  | some decl =>
    let ctxWithM := { ctx with mctx := mctx }
    ctxWithM.runMetaM decl.lctx do
      let mut visibleDecls : List LocalDecl := []
      for ldecl in decl.lctx do
        if !ldecl.isImplementationDetail && !ldecl.isAuxDecl then
          visibleDecls := visibleDecls ++ [ldecl]
      let mut hyps : List HypOut := []
      let mut idx := 0
      for ldecl in visibleDecls do
        let tp ← instantiateMVars ldecl.type
        let isTypeParam := tp.isSort
        if !isTypeParam then
          let tpFmt ← ppExpr tp
          let shadowed := (visibleDecls.drop (idx + 1)).any (fun later => later.userName == ldecl.userName)
          let baseNm := ldecl.userName.eraseMacroScopes.toString
          let dispNm :=
            if ldecl.userName.isAnonymous || ldecl.userName.hasMacroScopes || shadowed then
              if baseNm.isEmpty || baseNm == "[anonymous]" then "x✝" else s!"{baseNm}✝"
            else
              ldecl.userName.toString
          hyps := hyps ++ [{
            name  := dispNm
            type  := tpFmt.pretty
            isNew := !baseFVars.contains ldecl.fvarId
          }]
        idx := idx + 1
      let targetInst ← instantiateMVars decl.type
      let goalFmt ← ppExpr targetInst
      let rawMVars := collectExprMVars targetInst
      let mut mvarNames : List String := []
      for mid in rawMVars do
        if let some mdecl := mctx.findDecl? mid then
          let nm := if mdecl.userName.isAnonymous then s!"?m.{mid.name}" else s!"?{mdecl.userName}"
          if !mvarNames.contains nm then mvarNames := mvarNames ++ [nm]
      pure (hyps, goalFmt.pretty, mvarNames)

partial def findRootByGoal (ctxOpt : Option ContextInfo) (tree : InfoTree) : Option (MVarId × ContextInfo × MetavarContext × MetavarContext) :=
  match tree with
  | .context pctx child => findRootByGoal (pctx.mergeIntoOuter? ctxOpt) child
  | .hole _ => none
  | .node info children =>
    match info, ctxOpt with
    | .ofTacticInfo ti, some ctx =>
      if ti.stx.getKind.toString.endsWith "byTactic" then
        match ti.goalsBefore.head? with
        | some g => some (g, ctx, ti.mctxBefore, ti.mctxAfter)
        | none => none
      else
        children.toList.findSome? (findRootByGoal (some ctx))
    | _, _ =>
      children.toList.findSome? (findRootByGoal ctxOpt)

def extractDeclHeader (stx : Syntax) : Option (String × String) := do
  if stx.getKind != `Lean.Parser.Command.declaration then none
  let decl := stx[1]
  let k := decl.getKind.toString
  let declKind :=
    if k.endsWith "theorem" then "theorem"
    else if k.endsWith "example" then "example"
    else if k.endsWith "abbrev" || k.endsWith "definition" then "def"
    else "theorem"
  if declKind == "example" then
    some ("example", "example")
  else
    let declId := decl[1]
    let idNode := if declId.getKind == `Lean.Parser.Command.declId then declId[0] else declId
    let nm := idNode.getId.toString
    if nm.isEmpty || nm == "[anonymous]" then none else some (declKind, nm)

structure CacheEntry where
  key : String
  env : Environment

structure EnvCache where
  initEnv : Option Environment := none
  entries : List CacheEntry := []

def lookupEnvCache (cacheRef : IO.Ref EnvCache) (key : String) : IO (Option Environment) := do
  let cur ← cacheRef.get
  if key.isEmpty then
    return cur.initEnv
  match cur.entries.find? (fun e => e.key == key) with
  | none => return none
  | some hit =>
    let rest := cur.entries.filter (fun e => e.key != key)
    cacheRef.set { cur with entries := hit :: rest }
    return some hit.env

def insertEnvCache (cacheRef : IO.Ref EnvCache) (key : String) (env : Environment) : IO Unit := do
  let cur ← cacheRef.get
  if key.isEmpty then
    cacheRef.set { cur with initEnv := some env }
  else
    let rest := cur.entries.filter (fun e => e.key != key)
    cacheRef.set { cur with entries := ({ key := key, env := env } :: rest).take 24 }

unsafe def initWarmEnv : IO Environment := do
  enableInitializersExecution
  let warmCtx := Parser.mkInputContext "" "<warmup>"
  let (whdr, _, wmsgs) ← Parser.parseHeader warmCtx
  let (we, _) ← processHeader whdr {} wmsgs warmCtx
  return we

def mkEarlyErrorResponse (t0 : Nat) (req : ReqMsg) (diags : List DiagnosticOut) : IO Json := do
  let elapsedUs := ((← IO.monoNanosNow) - t0) / 1000
  let resp : RespOut := {
    id := req.id
    forest := {
      filename    := req.filename
      source      := req.source
      leanVersion := s!"Lean {Lean.versionString}"
      parseTimeUs := elapsedUs
      trees       := []
      lemmaLinks  := []
      metaLinks   := []
      diagnostics := diags
      stats       := {
        totalTrees   := 0
        totalNodes   := 0
        provenNodes  := 0
        openGoals    := 0
        macroNodes   := 0
        coupledPairs := 0
      }
    }
  }
  return toJson resp

unsafe def elaborateToJson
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
      hdrDiags := hdrDiags ++ [← messageToDiagnostic inputCtx.fileMap msg]
    return ← mkEarlyErrorResponse t0 req hdrDiags

  let mut preDiags : List DiagnosticOut := []
  let mut curEnv : Environment ← match (← cacheRef.get).initEnv with
    | some e => pure e
    | none =>
      let we ← initWarmEnv
      insertEnvCache cacheRef "" we
      pure we

  let mut initCmdMsgs : MessageLog := hdrParseMsgs

  if req.deps.isEmpty then
    -- Single-file path: process the file's own header directly
    let headerKey := (header.raw.reprint.getD "").trimAscii.toString
    match (← lookupEnvCache cacheRef headerKey) with
    | some cachedEnv =>
      curEnv := cachedEnv
    | none =>
      enableInitializersExecution
      let (e, m) ← processHeader header {} hdrParseMsgs inputCtx
      curEnv := e
      initCmdMsgs := m
      let hasHdrErr := m.toList.any (fun msg => msg.severity == .error)
      if hasHdrErr then
        let mut hdrDiags : List DiagnosticOut := []
        for msg in m.toList do
          hdrDiags := hdrDiags ++ [← messageToDiagnostic inputCtx.fileMap msg]
        return ← mkEarlyErrorResponse t0 req hdrDiags
      else
        insertEnvCache cacheRef headerKey e
  else
    -- Multi-file workspace path:
    -- 1. Load external/stdlib imports first
    let mut chainKey := "init"
    if !req.stdlibImports.isEmpty then
      let stdHeaderSrc := req.stdlibImports.foldl (fun acc si =>
        let line := s!"import {si.module}"
        if acc.isEmpty then line else acc ++ "\n" ++ line
      ) ""
      let stdCacheKey := s!"std:{stdHeaderSrc}"
      chainKey := stdCacheKey
      match (← lookupEnvCache cacheRef stdCacheKey) with
      | some cachedStdEnv =>
        curEnv := cachedStdEnv
      | none =>
        enableInitializersExecution
        let stdCtx := Parser.mkInputContext (stdHeaderSrc ++ "\n") req.filename
        let (stdHdr, _, stdParseMsgs) ← Parser.parseHeader stdCtx
        let (stdEnv, stdMsgs) ← processHeader stdHdr {} stdParseMsgs stdCtx
        curEnv := stdEnv
        let hasStdErr := stdMsgs.toList.any (fun msg => msg.severity == .error)
        if hasStdErr then
          for msg in stdMsgs.toList do
            let sev := match msg.severity with
              | .error => "error"
              | .warning => "warning"
              | .information => "info"
            let txt ← msg.data.toString
            let mappedLine := match req.stdlibImports[msg.pos.line - 1]? with
              | some si => si.line
              | none => 1
            preDiags := preDiags ++ [{
              line     := mappedLine
              column   := 1
              severity := sev
              message  := txt.trimAscii.toString
            }]
          return ← mkEarlyErrorResponse t0 req preDiags
        else
          insertEnvCache cacheRef stdCacheKey stdEnv

    -- 2. Layer workspace dependencies in topological order with prefix LRU caching
    let mut chainHasErr := !preDiags.isEmpty
    for dep in req.deps do
      chainKey := s!"{chainKey}|dep:{dep.module}:{dep.hash}"
      let cachedDepOpt ← if !chainHasErr then lookupEnvCache cacheRef chainKey else pure none
      match cachedDepOpt with
      | some cachedDepEnv =>
        curEnv := cachedDepEnv
      | none =>
        let depCtx := Parser.mkInputContext dep.source dep.filename
        let (_, depParserState, depHdrMsgs) ← Parser.parseHeader depCtx
        let depEnvIn := curEnv.setMainModule (strToLeanName dep.module)
        let depCmdState : Command.State := Command.mkState depEnvIn depHdrMsgs {}
        let depAfter ← IO.processCommands depCtx depParserState depCmdState
        curEnv := depAfter.commandState.env
        let depHasErr := depAfter.commandState.messages.toList.any (fun m => m.severity == .error)
        if depHasErr then
          chainHasErr := true
          for dmsg in depAfter.commandState.messages.toList do
            if dmsg.severity == .error then
              let dtxt ← dmsg.data.toString
              preDiags := preDiags ++ [{
                line     := 1
                column   := 1
                severity := "error"
                message  := s!"In imported {dep.filename}:{dmsg.pos.line}: {dtxt.trimAscii.toString}"
              }]
        else if !chainHasErr then
          insertEnvCache cacheRef chainKey curEnv

    if chainHasErr then
      return ← mkEarlyErrorResponse t0 req preDiags

  let mainEnv := curEnv.setMainModule (strToLeanName req.module)
  let initMsgCount := initCmdMsgs.toList.length
  let initCmdState : Command.State := { Command.mkState mainEnv initCmdMsgs {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState initCmdState

  -- Collect Lean compiler diagnostics emitted in body commands
  let bodyMsgs := s.commandState.messages.toList.drop initMsgCount
  let mut diags : List DiagnosticOut := preDiags
  for msg in bodyMsgs do
    diags := diags ++ [← messageToDiagnostic inputCtx.fileMap msg]

  -- Pair each top-level command InfoTree with diagnostics in `[cmdStartByte, nextCmdStartByte)`
  -- so trailing/EOF syntax errors after `endLine` attach to their declaration without leaking.
  let infoTrees := s.commandState.infoState.trees.toList
  let cmdStarts : List (Option Nat) := infoTrees.map fun t =>
    let stxOpt : Option Syntax := match t with
      | .context _ (.node (.ofCommandInfo ci) _) => some ci.stx
      | .node (.ofCommandInfo ci) _ => some ci.stx
      | _ => none
    stxOpt.bind fun stx => (syntaxRangeOf inputCtx.fileMap stx false).map (·.startByte)
  let mut cmdBundles : List (List InfoTree × List Message) := []
  let mut cmdIdx := 0
  for t in infoTrees do
    let curStartOpt : Option Nat := match cmdStarts[cmdIdx]? with
      | some x => x
      | none => none
    let nextStartOpt : Option Nat := (cmdStarts.drop (cmdIdx + 1)).findSome? id
    let msgsForCmd := match curStartOpt with
      | some sb =>
        bodyMsgs.filter fun m =>
          let mb := (inputCtx.fileMap.ofPosition m.pos).byteIdx
          mb >= sb && match nextStartOpt with
            | some nb => mb < nb
            | none => true
      | none => []
    cmdBundles := cmdBundles ++ [([t], msgsForCmd)]
    cmdIdx := cmdIdx + 1

  let mut treesOut : List TreeOut := []
  let mut metaLinksOut : List MetaLinkOut := []
  let lemmaLinksRef ← IO.mkRef ([] : List LemmaLinkOut)
  let mut knownTheorems : List (String × String) := [] -- (name, treeId)

  let mut totalNodes := 0
  let mut provenNodes := 0
  let mut openGoals := 0
  let mut macroNodes := 0
  let mut coupledPairs := 0
  let mut treeIdx := 0

  for (bundleTrees, msgsInDecl) in cmdBundles do
    for infoTree in bundleTrees do
      let topCmdOpt : Option Syntax := match infoTree with
        | .context _ (.node (.ofCommandInfo ci) _) => some ci.stx
        | .node (.ofCommandInfo ci) _ => some ci.stx
        | _ => none

      if let some cmdStx := topCmdOpt then
        if let some (declKind, rawName) := extractDeclHeader cmdStx then
          if let some (rootMVar, rootCtx, rootMCtx, finalMCtx) := findRootByGoal none infoTree then
            treeIdx := treeIdx + 1
            let declName := if rawName == "example" then s!"example_{treeIdx}" else rawName
            let cleanDeclId := (declName.replace "." "_").replace "'" "_"
            let baseTreeId := s!"tree_{cleanDeclId}"
            let treeId := if knownTheorems.any (fun (_, tid) => tid == baseTreeId)
              then s!"{baseTreeId}_{treeIdx}"
              else baseTreeId
            knownTheorems := knownTheorems ++ [(declName, treeId)]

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
            collectBlockHoles inputCtx.fileMap finalMCtx infoTree blockHolesRef
            let blockHoles ← blockHolesRef.get

            let steps ← collectSteps inputCtx.fileMap none infoTree ""
            let mut stepMap : List (MVarId × StepRecord) := []
            for st in steps do
              if !(stepMap.any (fun (k, _) => k == st.goalMVar)) then
                stepMap := stepMap ++ [(st.goalMVar, st)]

            let nodesRef ← IO.mkRef ([] : List NodeOut)
            let metaOwnersRef ← IO.mkRef ([] : List (String × List String))
            let treeHasOpenRef ← IO.mkRef false

            let appendNode
                (nodeId path parentId : String)
                (premiseIds : List String)
                (branchLabel goalStr tactic rawTactic ruleName ruleKind statusStr : String)
                (rng : Option SyntaxRangeOut)
                (hole : Option GoalHoleOut)
                (hyps : List HypOut)
                (mvars : List String)
                (depth sourceLine : Nat)
                : IO Unit := do
              nodesRef.modify (· ++ [{
                id          := nodeId
                path        := path
                treeId      := treeId
                parentId    := parentId
                premiseIds  := premiseIds
                branchLabel := branchLabel
                goal        := goalStr
                tactic      := tactic
                rawTactic   := rawTactic
                ruleName    := ruleName
                ruleKind    := ruleKind
                status      := statusStr
                range       := rng
                hole        := hole
                hypotheses  := hyps
                addedHyps   := hyps.filter (·.isNew)
                metaVars    := mvars
                depth       := depth
                sourceLine  := sourceLine
              }])

            let rec buildNode
                (fuel : Nat)
                (mvar : MVarId)
                (parentId : String)
                (path : String)
                (fallbackLine : Nat)
                (fallbackCtx : ContextInfo)
                (fallbackMCtx : MetavarContext)
                (depth : Nat)
                : IO String := do
              let nodeId := s!"{treeId}_{path}"
              if fuel == 0 then
                let (hyps, goalStr, mvars) ← formatGoalState fallbackCtx fallbackMCtx mvar baseFVars
                appendNode nodeId path parentId [] "" goalStr
                  "…" "-- depth limit reached" "…" "macro" "closed" none none hyps mvars depth fallbackLine
                return nodeId

              match stepMap.find? (fun (k, _) => k == mvar) with
              | some (_, st) =>
                let (hyps, goalStr, mvars) ← formatGoalState st.ctxBefore st.mctxBefore mvar baseFVars

                for mv in mvars do
                  metaOwnersRef.modify fun cur =>
                    match cur.find? (fun (k, _) => k == mv) with
                    | some (_, ids) =>
                      cur.map (fun (k, v) => if k == mv && !v.contains nodeId then (k, v ++ [nodeId]) else (k, v))
                    | none => cur ++ [(mv, [nodeId])]

                for (thmNm, fromTreeId) in knownTheorems do
                  if fromTreeId != treeId && containsIdentToken st.rawTactic thmNm then
                    lemmaLinksRef.modify (· ++ [{
                      id         := s!"lem_{fromTreeId}_{nodeId}"
                      fromTreeId := fromTreeId
                      toTreeId   := treeId
                      toNodeId   := nodeId
                      lemmaName  := thmNm
                    }])

                let mut childNodeIds : List String := []
                let mut childIdx := 0
                for childMVar in st.spawnedMVars do
                  let cid ← buildNode (fuel - 1) childMVar nodeId s!"{path}_{childIdx}" st.sourceLine st.ctxBefore st.mctxAfter (depth + 1)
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
                      indent    := r.startCol - 1
                    }
                  else none

                let statusStr := if isOpenSelf then "open" else "closed"
                appendNode nodeId path parentId childNodeIds st.branchLabel goalStr st.tacticLabel st.rawTactic
                  st.ruleName st.ruleKind statusStr st.range holeOpt hyps mvars depth st.sourceLine
                pure nodeId

              | none =>
                let (hyps, goalStr, mvars) ← formatGoalState fallbackCtx fallbackMCtx mvar baseFVars
                let unsolvedHole := (blockHoles.find? (fun (k, _) => k == mvar)).map (·.2)
                let emitUnsolved : IO String := do
                  treeHasOpenRef.set true
                  appendNode nodeId path parentId [] "" goalStr
                    "unsolved" "-- unsolved goal" "open" "open" "open" none unsolvedHole hyps mvars depth fallbackLine
                  pure nodeId
                match finalMCtx.eAssignment.find? mvar with
                | some assignedExpr =>
                  if !assignedExpr.hasSorry then
                    let ctxFinal := { fallbackCtx with mctx := finalMCtx }
                    let valPretty ← match finalMCtx.findDecl? mvar with
                      | some d =>
                        ctxFinal.runMetaM d.lctx do
                          let inst ← instantiateMVars assignedExpr
                          pure (← ppExpr inst).pretty
                      | none => pure "term"
                    let shortVal := truncateChars valPretty 16
                    appendNode nodeId path parentId [] "" goalStr
                      s!"unified := {valPretty}" s!"-- unified metavariable := {valPretty}"
                      s!"unify ({shortVal})" "axiom" "closed" none none hyps mvars depth fallbackLine
                    pure nodeId
                  else
                    emitUnsolved
                | none =>
                  emitUnsolved

            let rootNodeId ← buildNode 512 rootMVar "" "r" startLine rootCtx rootMCtx 0
            let builtNodes ← nodesRef.get
            let treeHasOpen ← treeHasOpenRef.get
            let (_, rootGoalStr, _) ← formatGoalState rootCtx rootMCtx rootMVar baseFVars

            for nd in builtNodes do
              totalNodes := totalNodes + 1
              if nd.status == "open" then openGoals := openGoals + 1 else provenNodes := provenNodes + 1
              if nd.ruleKind == "macro" then macroNodes := macroNodes + 1

            let metaOwners ← metaOwnersRef.get
            for (mv, owners) in metaOwners do
              if owners.length >= 2 then
                for i in [0 : owners.length - 1] do
                  coupledPairs := coupledPairs + 1
                  metaLinksOut := metaLinksOut ++ [{
                    id       := s!"meta_{treeIdx}_{coupledPairs}"
                    metaVar  := mv
                    fromNode := owners[i]!
                    toNode   := owners[i+1]!
                    reason   := s!"Shared metavariable {mv} in MetavarContext"
                  }]

            -- Kernel-truthful declaration verdict (`verified` | `incomplete` | `error`):
            -- `error` iff a written command/term/tactic in this command bundle was rejected;
            -- `incomplete` iff all written steps succeeded and only open proof obligations remain.
            let declHasErr := msgsInDecl.any fun m =>
              m.severity == .error && !isOpenObligationMsg inputCtx.fileMap m
            let declHasOpenObligation := treeHasOpen || msgsInDecl.any (isOpenObligationMsg inputCtx.fileMap)
            let verdict :=
              if declHasErr then "error"
              else if declHasOpenObligation then "incomplete"
              else "verified"

            treesOut := treesOut ++ [{
              id        := treeId
              name      := declName
              declKind  := declKind
              statement := rootGoalStr
              verdict   := verdict
              range     := declRange
              startLine := startLine
              endLine   := endLine
              rootId    := rootNodeId
              nodes     := builtNodes
            }]

  let lemmaLinksOut ← lemmaLinksRef.get
  let elapsedUs := ((← IO.monoNanosNow) - t0) / 1000
  let resp : RespOut := {
    id := req.id
    forest := {
      filename    := req.filename
      source      := req.source
      leanVersion := s!"Lean {Lean.versionString}"
      parseTimeUs := elapsedUs
      trees       := treesOut
      lemmaLinks  := lemmaLinksOut
      metaLinks   := metaLinksOut
      diagnostics := diags
      stats       := {
        totalTrees   := treesOut.length
        totalNodes   := totalNodes
        provenNodes  := provenNodes
        openGoals    := openGoals
        macroNodes   := macroNodes
        coupledPairs := coupledPairs
      }
    }
  }
  return toJson resp

unsafe def workerLoop : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let cacheRef ← IO.mkRef ({} : EnvCache)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  -- Warm up base `Init` environment immediately on worker boot so the first user click is instant!
  let env ← initWarmEnv
  cacheRef.set { initEnv := some env, entries := [] }

  stdout.putStrLn "{\"ready\":true}"
  stdout.flush

  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let respJson ← match Json.parse trimmed >>= fromJson? with
        | .ok (req : ReqMsg) =>
          try
            elaborateToJson cacheRef req
          catch e =>
            pure <| Json.mkObj [
              ("id", toJson req.id),
              ("error", Json.str e.toString)
            ]
        | .error err =>
          pure <| Json.mkObj [("error", Json.str err)]
      stdout.putStrLn respJson.compress
      stdout.flush

end ProofForest

def main : IO Unit := unsafe ProofForest.workerLoop
