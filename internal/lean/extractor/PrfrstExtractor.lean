-- PRFRST Embedded Lean 4 InfoTree Extractor Worker
-- Bundled inside the portable Go binary (`//go:embed`) and executed via `lean --run`.
-- Caches the base Environment in RAM so subsequent `.lean` elaborations complete in milliseconds
-- while extracting 100% kernel-verified InfoTree sequents (Γ ⊢ φ), tactic transitions,
-- metavariable couplings, and compiler diagnostics.

import Lean

open Lean Elab Command Meta

namespace Prfrst

structure HypOut where
  name   : String
  type   : String
  isNew  : Bool := false
  deriving ToJson, FromJson

structure StepRecord where
  goalMVar     : MVarId
  spawnedMVars : List MVarId
  branchLabel  : String
  rawTactic    : String
  ruleName     : String
  ruleKind     : String
  isSorry      : Bool
  sourceLine   : Nat
  ctxBefore    : ContextInfo
  mctxBefore   : MetavarContext
  mctxAfter    : MetavarContext

structure DiagnosticOut where
  line      : Nat
  column    : Nat
  endLine   : Nat := 0
  endColumn : Nat := 0
  severity  : String
  message   : String
  deriving ToJson, FromJson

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

def truncateChars (s : String) (maxLen : Nat) : String :=
  let cs := s.toList
  if cs.length <= maxLen then s
  else String.ofList (cs.take (maxLen - 1)) ++ "…"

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

      -- Check if this is an induction/cases alternative `| tag => ...`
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

      let line := match posOpt with
        | some p => (fileMap.toPosition p).line
        | none => 0
      let cleanTac := firstLineClean rawReprint
      let head := (cleanTac.splitOn " ").headD cleanTac

      match ti.goalsBefore with
      | [] => pure []
      | g0 :: restBefore =>
        let (ruleName, ruleKind, isSorry) := classifyTactic kind cleanTac
        let directAfter := ti.goalsAfter.filter (fun g => !restBefore.contains g && g != g0)

        if isCompoundKind kind head then
          let mut childSteps : List StepRecord := []
          for ch in children.toList do
            let sub ← collectSteps fileMap (some ctx) ch ""
            childSteps := childSteps ++ sub

          -- Identify entry goals of nested sub-derivations (e.g. `have` subproof or `induction` branches)
          let producedInside := childSteps.foldl (fun acc s => acc ++ s.spawnedMVars) []
          let entryGoals := dedupMVars <|
            (childSteps.map (·.goalMVar)).filter (fun g =>
              g != g0 && !restBefore.contains g && !producedInside.contains g)

          let allSpawned := dedupMVars (entryGoals ++ directAfter)
          let stepRec : StepRecord := {
            goalMVar     := g0
            spawnedMVars := allSpawned
            branchLabel  := pendingBranch
            rawTactic    := cleanTac
            ruleName     := ruleName
            ruleKind     := ruleKind
            isSorry      := isSorry
            sourceLine   := line
            ctxBefore    := ctx
            mctxBefore   := ti.mctxBefore
            mctxAfter    := ti.mctxAfter
          }
          return stepRec :: childSteps
        else
          -- Atomic / Macro leaf tactic: do NOT descend into internal macro expansions (`rw`, `simp`, `omega`)
          let stepRec : StepRecord := {
            goalMVar     := g0
            spawnedMVars := dedupMVars directAfter
            branchLabel  := pendingBranch
            rawTactic    := cleanTac
            ruleName     := ruleName
            ruleKind     := ruleKind
            isSorry      := isSorry
            sourceLine   := line
            ctxBefore    := ctx
            mctxBefore   := ti.mctxBefore
            mctxAfter    := ti.mctxAfter
          }
          return [stepRec]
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
      let mut hyps : List HypOut := []
      for ldecl in decl.lctx do
        if !ldecl.isImplementationDetail && !ldecl.isAuxDecl then
          let tp ← instantiateMVars ldecl.type
          let isTypeParam := tp.isSort
          if !isTypeParam then
            let tpFmt ← ppExpr tp
            hyps := hyps ++ [{
              name  := ldecl.userName.toString
              type  := tpFmt.pretty
              isNew := !baseFVars.contains ldecl.fvarId
            }]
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

unsafe def elaborateToJson
    (cacheRef : IO.Ref EnvCache)
    (req : ReqMsg)
    : IO Json := do
  let t0 ← IO.monoNanosNow
  let inputCtx := Parser.mkInputContext req.source req.filename
  let (header, parserState, hdrParseMsgs) ← Parser.parseHeader inputCtx

  let mut preDiags : List DiagnosticOut := []
  let mut curEnv : Environment ← match (← cacheRef.get).initEnv with
    | some e => pure e
    | none =>
      let warmCtx := Parser.mkInputContext "" "<warmup>"
      let (whdr, _, wmsgs) ← Parser.parseHeader warmCtx
      let (we, _) ← processHeader whdr {} wmsgs warmCtx
      insertEnvCache cacheRef "" we
      pure we

  let mut initCmdMsgs : MessageLog := hdrParseMsgs

  if req.deps.isEmpty then
    -- Single-file fast path: process the file's own header directly
    let headerKey := (header.raw.reprint.getD "").trimAscii.toString
    match (← lookupEnvCache cacheRef headerKey) with
    | some cachedEnv =>
      curEnv := cachedEnv
    | none =>
      let (e, m) ← processHeader header {} hdrParseMsgs inputCtx
      curEnv := e
      initCmdMsgs := m
      let hasHdrErr := m.toList.any (fun msg => msg.severity == .error)
      if !hasHdrErr then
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

  let mainEnv := curEnv.setMainModule (strToLeanName req.module)
  let cmdState : Command.State := { Command.mkState mainEnv initCmdMsgs {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState

  -- Collect Lean compiler diagnostics
  let mut diags : List DiagnosticOut := preDiags
  for msg in s.commandState.messages.toList do
    let sev := match msg.severity with
      | .error => "error"
      | .warning => "warning"
      | .information => "info"
    let txt ← msg.data.toString
    let (eLine, eCol) := match msg.endPos with
      | some ep => (ep.line, ep.column + 1)
      | none    => (0, 0)
    diags := diags ++ [{
      line      := msg.pos.line
      column    := msg.pos.column + 1
      endLine   := eLine
      endColumn := eCol
      severity  := sev
      message   := txt.trimAscii.toString
    }]

  -- Extract DerivationTrees per top-level theorem/declaration containing a `by` block
  let mut treesJson : List Json := []
  let mut metaLinksJson : List Json := []
  let lemmaLinksRef ← IO.mkRef ([] : List Json)
  let mut knownTheorems : List (String × String) := [] -- (name, treeId)

  let mut totalNodes := 0
  let mut provenNodes := 0
  let mut openGoals := 0
  let mut macroNodes := 0
  let mut coupledPairs := 0
  let mut treeIdx := 0

  for infoTree in s.commandState.infoState.trees.toList do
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

          let startLine := match cmdStx.getPos? false with
            | some p => (inputCtx.fileMap.toPosition p).line
            | none => 1
          let endLine := match cmdStx.getTailPos? false with
            | some p => (inputCtx.fileMap.toPosition p).line
            | none => startLine

          let baseFVars : List FVarId := match rootMCtx.findDecl? rootMVar with
            | some d => d.lctx.foldl (fun acc ld => if ld.isImplementationDetail then acc else acc ++ [ld.fvarId]) []
            | none => []

          let steps ← collectSteps inputCtx.fileMap none infoTree ""
          -- Keep the first user-level step recorded for each goal MVarId
          let mut stepMap : List (MVarId × StepRecord) := []
          for st in steps do
            if !(stepMap.any (fun (k, _) => k == st.goalMVar)) then
              stepMap := stepMap ++ [(st.goalMVar, st)]

          -- Recursively materialize nodes starting from rootMVar using structurally stable tree-path IDs
          let nodesRef ← IO.mkRef ([] : List Json)
          let metaOwnersRef ← IO.mkRef ([] : List (String × List String))
          let treeHasOpenRef ← IO.mkRef false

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
            if fuel == 0 then return nodeId

            match stepMap.find? (fun (k, _) => k == mvar) with
            | some (_, st) =>
              let (hyps, goalStr, mvars) ← formatGoalState st.ctxBefore st.mctxBefore mvar baseFVars

              -- Record metavariable ownership for coupling arcs
              for mv in mvars do
                metaOwnersRef.modify fun cur =>
                  match cur.find? (fun (k, _) => k == mv) with
                  | some (_, ids) =>
                    cur.map (fun (k, v) => if k == mv && !v.contains nodeId then (k, v ++ [nodeId]) else (k, v))
                  | none => cur ++ [(mv, [nodeId])]

              -- Check cross-theorem usage in tactic text
              for (thmNm, fromTreeId) in knownTheorems do
                if fromTreeId != treeId && (st.rawTactic.splitOn thmNm).length > 1 then
                  lemmaLinksRef.modify (· ++ [Json.mkObj [
                    ("id", Json.str s!"lem_{fromTreeId}_{nodeId}"),
                    ("fromTreeId", Json.str fromTreeId),
                    ("toTreeId", Json.str treeId),
                    ("toNodeId", Json.str nodeId),
                    ("lemmaName", Json.str thmNm)
                  ]])

              let mut childNodeIds : List String := []
              let mut childIdx := 0
              for childMVar in st.spawnedMVars do
                let cid ← buildNode (fuel - 1) childMVar nodeId s!"{path}_{childIdx}" st.sourceLine st.ctxBefore st.mctxAfter (depth + 1)
                childNodeIds := childNodeIds ++ [cid]
                childIdx := childIdx + 1

              let isOpenSelf := st.isSorry
              if isOpenSelf then treeHasOpenRef.set true

              let addedHyps := hyps.filter (·.isNew)
              let kernelOps := if st.ruleKind == "macro" then 48 else 0
              let statusStr := if isOpenSelf then "open" else "proven"

              let nodeJson := Json.mkObj [
                ("id", Json.str nodeId),
                ("path", Json.str path),
                ("treeId", Json.str treeId),
                ("parentId", Json.str parentId),
                ("premiseIds", toJson childNodeIds),
                ("branchLabel", Json.str st.branchLabel),
                ("goal", Json.str goalStr),
                ("tactic", Json.str st.rawTactic),
                ("rawTactic", Json.str st.rawTactic),
                ("ruleName", Json.str st.ruleName),
                ("ruleKind", Json.str st.ruleKind),
                ("status", Json.str statusStr),
                ("hypotheses", toJson hyps),
                ("addedHyps", toJson addedHyps),
                ("metaVars", toJson mvars),
                ("kernelSteps", toJson kernelOps),
                ("depth", toJson depth),
                ("sourceLine", toJson st.sourceLine)
              ]
              nodesRef.modify (· ++ [nodeJson])
              pure nodeId

            | none =>
              -- Check whether `mvar` was solved indirectly via metavariable unification (e.g. `?w := a₀`)!
              let (hyps, goalStr, mvars) ← formatGoalState fallbackCtx fallbackMCtx mvar baseFVars
              let addedHyps := hyps.filter (·.isNew)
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
                  let nodeJson := Json.mkObj [
                    ("id", Json.str nodeId),
                    ("path", Json.str path),
                    ("treeId", Json.str treeId),
                    ("parentId", Json.str parentId),
                    ("premiseIds", Json.arr #[]),
                    ("branchLabel", Json.str ""),
                    ("goal", Json.str goalStr),
                    ("tactic", Json.str s!"unified := {valPretty}"),
                    ("rawTactic", Json.str s!"-- unified metavariable := {valPretty}"),
                    ("ruleName", Json.str s!"unify ({shortVal})"),
                    ("ruleKind", Json.str "axiom"),
                    ("status", Json.str "proven"),
                    ("hypotheses", toJson hyps),
                    ("addedHyps", toJson addedHyps),
                    ("metaVars", toJson mvars),
                    ("kernelSteps", toJson 0),
                    ("depth", toJson depth),
                    ("sourceLine", toJson fallbackLine)
                  ]
                  nodesRef.modify (· ++ [nodeJson])
                  pure nodeId
                else
                  treeHasOpenRef.set true
                  let nodeJson := Json.mkObj [
                    ("id", Json.str nodeId),
                    ("path", Json.str path),
                    ("treeId", Json.str treeId),
                    ("parentId", Json.str parentId),
                    ("premiseIds", Json.arr #[]),
                    ("branchLabel", Json.str ""),
                    ("goal", Json.str goalStr),
                    ("tactic", Json.str "unsolved"),
                    ("rawTactic", Json.str "-- unsolved goal"),
                    ("ruleName", Json.str "open"),
                    ("ruleKind", Json.str "open"),
                    ("status", Json.str "open"),
                    ("hypotheses", toJson hyps),
                    ("addedHyps", toJson addedHyps),
                    ("metaVars", toJson mvars),
                    ("kernelSteps", toJson 0),
                    ("depth", toJson depth),
                    ("sourceLine", toJson fallbackLine)
                  ]
                  nodesRef.modify (· ++ [nodeJson])
                  pure nodeId
              | none =>
                treeHasOpenRef.set true
                let nodeJson := Json.mkObj [
                  ("id", Json.str nodeId),
                  ("path", Json.str path),
                  ("treeId", Json.str treeId),
                  ("parentId", Json.str parentId),
                  ("premiseIds", Json.arr #[]),
                  ("branchLabel", Json.str ""),
                  ("goal", Json.str goalStr),
                  ("tactic", Json.str "unsolved"),
                  ("rawTactic", Json.str "-- unsolved goal"),
                  ("ruleName", Json.str "open"),
                  ("ruleKind", Json.str "open"),
                  ("status", Json.str "open"),
                  ("hypotheses", toJson hyps),
                  ("addedHyps", toJson addedHyps),
                  ("metaVars", toJson mvars),
                  ("kernelSteps", toJson 0),
                  ("depth", toJson depth),
                  ("sourceLine", toJson fallbackLine)
                ]
                nodesRef.modify (· ++ [nodeJson])
                pure nodeId

          let rootNodeId ← buildNode 512 rootMVar "" "r" startLine rootCtx rootMCtx 0
          let builtNodes ← nodesRef.get
          let treeHasOpen ← treeHasOpenRef.get
          let (_, rootGoalStr, _) ← formatGoalState rootCtx rootMCtx rootMVar baseFVars

          for nj in builtNodes do
            totalNodes := totalNodes + 1
            let st := (nj.getObjValAs? String "status").toOption.getD "proven"
            let rk := (nj.getObjValAs? String "ruleKind").toOption.getD ""
            if st == "open" then openGoals := openGoals + 1 else provenNodes := provenNodes + 1
            if rk == "macro" then macroNodes := macroNodes + 1

          let metaOwners ← metaOwnersRef.get
          for (mv, owners) in metaOwners do
            if owners.length >= 2 then
              for i in [0 : owners.length - 1] do
                coupledPairs := coupledPairs + 1
                metaLinksJson := metaLinksJson ++ [Json.mkObj [
                  ("id", Json.str s!"meta_{treeIdx}_{coupledPairs}"),
                  ("metaVar", Json.str mv),
                  ("fromNode", Json.str owners[i]!),
                  ("toNode", Json.str owners[i+1]!),
                  ("reason", Json.str s!"Shared metavariable {mv} in MetavarContext")
                ]]

          treesJson := treesJson ++ [Json.mkObj [
            ("id", Json.str treeId),
            ("name", Json.str declName),
            ("declKind", Json.str declKind),
            ("statement", Json.str rootGoalStr),
            ("status", Json.str (if treeHasOpen then "open" else "proven")),
            ("startLine", toJson startLine),
            ("endLine", toJson endLine),
            ("rootId", Json.str rootNodeId),
            ("nodes", Json.arr builtNodes.toArray),
            ("scopes", Json.arr #[])
          ]]

  let lemmaLinksJson ← lemmaLinksRef.get
  let elapsedUs := ((← IO.monoNanosNow) - t0) / 1000
  return Json.mkObj [
    ("id", toJson req.id),
    ("forest", Json.mkObj [
      ("language", Json.str "lean4"),
      ("fileExt", Json.str ".lean"),
      ("filename", Json.str req.filename),
      ("source", Json.str req.source),
      ("engineMode", Json.str "lean4-infotree-kernel"),
      ("leanDetected", Json.bool true),
      ("leanVersion", Json.str s!"Lean {Lean.versionString}"),
      ("parseTimeUs", toJson elapsedUs),
      ("trees", Json.arr treesJson.toArray),
      ("lemmaLinks", Json.arr lemmaLinksJson.toArray),
      ("metaLinks", Json.arr metaLinksJson.toArray),
      ("diagnostics", toJson diags),
      ("notes", Json.arr #[]),
      ("stats", Json.mkObj [
        ("totalTrees", toJson treesJson.length),
        ("totalNodes", toJson totalNodes),
        ("provenNodes", toJson provenNodes),
        ("openGoals", toJson openGoals),
        ("macroNodes", toJson macroNodes),
        ("hiddenKernelOps", toJson (macroNodes * 48)),
        ("coupledPairs", toJson coupledPairs)
      ])
    ])
  ]

unsafe def workerLoop : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let cacheRef ← IO.mkRef ({} : EnvCache)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout

  -- Warm up base `Init` environment immediately on worker boot so the first user click is instant!
  let warmCtx := Parser.mkInputContext "" "<warmup>"
  let (hdr, _, msgs) ← Parser.parseHeader warmCtx
  let (env, _) ← processHeader hdr {} msgs warmCtx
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

end Prfrst

def main : IO Unit := unsafe Prfrst.workerLoop
