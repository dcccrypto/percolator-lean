import Lean
import LeanSVM.Svm.Checker
import Percolator.AuditCheckerNeg.Audit.Bad
/-!
# Percolator.AuditChecker

Thin wrapper over `LeanSVM.Svm.Checker` for real compiled `Percolator.Core.dispatch`
(`#core_audit_check <ProgPrefix>` and `#core_audit_report <ProgPrefix>`), reusing
`LeanSVM.Svm.Checker.{codeMask, countCode, isAuditOrigin, sumAuditedRanges}` and
matching its Astra-hardened 5-rule enforcement:
1. Directory import rules (`Impl`, `Audit`) allowing `LeanSVM.Svm.Decl`,
   `Percolator.Layout`, and `Percolator.Core.Dispatch` (zero direct `LeanSVM.Verify.*`
   imports in `Impl/` or `Audit/`).
2. Reach walk from `<ProgPrefix>.Audit.*` AND `AllPromises` (walking theorem values
   for forbidden-constant leak detection, and theorem types only for `SvmAud` sizing).
3. `<ProgPrefix>.Proofs.audit_complete : <ProgPrefix>.Audit.AllPromises` provenance
   and standard axiom whitelist (`[propext, Classical.choice, Quot.sound]`).
4. Strict 1-to-1 witness bijection with Astra-hardened outermost-`∃` checks (rejecting
   missing, duplicate, unpaired, `True`, `False →`, `∀`-wrapped, and non-`∃` witnesses).
5. Exact code-line surface table (`AUDIT_SURFACE[<ProgPrefix>]`) via
   `LeanSVM.Svm.Checker.{codeMask, sumAuditedRanges}` with strict span checks.

TODO(next `lean-svm` pin): Retire this wrapper once `LeanSVM.Svm.Checker`'s
`svmDeclSurfaceMods` includes the runtime/layout modules referenced by `LeanSVM.Svm.Decl`
and `Percolator.Core.Dispatch` (`LeanSVM.Verify.{Memory, Layout, Specs, HandlerScaffolding,
TypedAccounts, TypedArray, TypedArrayExt, TypedTrail, AccountRegion, ChainExt, CommitLift,
DoStep, MessageLayer, QueryUpdate, QueryCpiUpdate}`).
-/
open Lean Elab Command Meta
open LeanSVM.Svm.Checker (codeMask countCode isAuditOrigin sumAuditedRanges)

namespace Percolator.AuditChecker

private def nameParts (n : Name) : List String :=
  n.components.map fun c => match c with
    | .str _ s => s
    | _ => ""

private def isPrefixParts : List String → List String → Bool
  | [], _ => true
  | x :: xs, y :: ys => x == y && isPrefixParts xs ys
  | _ :: _, [] => false

private def subDirOf (pfx m : Name) : Option String :=
  let pp := nameParts pfx
  let mp := nameParts m
  if isPrefixParts pp mp then (mp.drop pp.length).head? else none

private def isCoreMod (m : Name) : Bool :=
  match nameParts m with
  | s :: _ => ["Init", "Lean", "Std"].contains s
  | [] => false

/-- Exact whitelist of audited SDK modules directly importable by `Impl/` or `Audit/`. -/
private def auditedSdkImportMods : List Name :=
  [ `LeanSVM.Svm.Spec
  , `LeanSVM.Svm.Decl
  , `LeanSVM.Svm.DeclExt
  , `LeanSVM.Svm.Chain ]

/-- Exact whitelist of audited LeanSVM runtime/spec modules reachable from `Impl/` or `Audit/`
    (strictly excludes `LeanSVM.Verify.Hygiene`, `LeanSVM.Compiler.*`, and `Percolator.Verify.*`). -/
private def auditedSdkReachMods : List Name :=
  [ `LeanSVM.Svm.Spec
  , `LeanSVM.Svm.Decl
  , `LeanSVM.Svm.DeclExt
  , `LeanSVM.Svm.Chain
  , `LeanSVM.Svm.WitnessKit
  , `LeanSVM.CPI
  , `LeanSVM.Ed25519
  , `LeanSVM.Input
  , `LeanSVM.Math
  , `LeanSVM.RecordAction
  , `LeanSVM.Runtime
  , `LeanSVM.Sha256
  , `LeanSVM.Token2022
  , `LeanSVM.Types
  , `LeanSVM.Verify.AccountRegion
  , `LeanSVM.Verify.ChainExt
  , `LeanSVM.Verify.CommitLift
  , `LeanSVM.Verify.ConstructiveChainAutoCore
  , `LeanSVM.Verify.ConstructiveChainAuto
  , `LeanSVM.Verify.Cpi
  , `LeanSVM.Verify.CpiInvokeAuto
  , `LeanSVM.Verify.CryptoPda
  , `LeanSVM.Verify.DoStep
  , `LeanSVM.Verify.DslArith
  , `LeanSVM.Verify.DslBranch
  , `LeanSVM.Verify.DslCloseSilent
  , `LeanSVM.Verify.DslCpiBind
  , `LeanSVM.Verify.DslCpiEffect
  , `LeanSVM.Verify.DslCpiEffectExt
  , `LeanSVM.Verify.DslCpiPostCheck
  , `LeanSVM.Verify.DslCpiTraceErr
  , `LeanSVM.Verify.DslEvent
  , `LeanSVM.Verify.DslFeeds
  , `LeanSVM.Verify.DslFeedsChainlink
  , `LeanSVM.Verify.DslGenericEntry
  , `LeanSVM.Verify.DslIxOpt
  , `LeanSVM.Verify.DslIxSysvar
  , `LeanSVM.Verify.DslLedger
  , `LeanSVM.Verify.DslLedgerExt
  , `LeanSVM.Verify.DslLifecycle
  , `LeanSVM.Verify.DslLiveness
  , `LeanSVM.Verify.DslLoop
  , `LeanSVM.Verify.DslMultiWrite
  , `LeanSVM.Verify.DslPdaAndDelta
  , `LeanSVM.Verify.DslPlanRefine
  , `LeanSVM.Verify.DslPubkeyQuery
  , `LeanSVM.Verify.DslSpecN
  , `LeanSVM.Verify.DslSplForwardCore
  , `LeanSVM.Verify.DslSplForwardBridge
  , `LeanSVM.Verify.DslSplForwardCall
  , `LeanSVM.Verify.DslSplForward
  , `LeanSVM.Verify.DslSplSelfAuthCore
  , `LeanSVM.Verify.DslSplSelfAuthV1
  , `LeanSVM.Verify.DslSplSelfAuth2022
  , `LeanSVM.Verify.DslSplSelfAuthCall
  , `LeanSVM.Verify.DslSplSelfAuthV1Iff
  , `LeanSVM.Verify.DslSplSelfAuth
  , `LeanSVM.Verify.DslSubWordAndSize
  , `LeanSVM.Verify.DslTrailAndMatcher
  , `LeanSVM.Verify.DslTrailAndMatcherExt
  , `LeanSVM.Verify.HandlerContract
  , `LeanSVM.Verify.HandlerCpiValidate
  , `LeanSVM.Verify.HandlerScaffolding
  , `LeanSVM.Verify.HandlerStore
  , `LeanSVM.Verify.Layout
  , `LeanSVM.Verify.MathAuto
  , `LeanSVM.Verify.Memory
  , `LeanSVM.Verify.MessageLayer
  , `LeanSVM.Verify.Query
  , `LeanSVM.Verify.QueryByte
  , `LeanSVM.Verify.QueryClose
  , `LeanSVM.Verify.QueryCpiUpdate
  , `LeanSVM.Verify.QueryDecode
  , `LeanSVM.Verify.QueryMultiUpdate
  , `LeanSVM.Verify.QueryUpdate
  , `LeanSVM.Verify.Simd0460
  , `LeanSVM.Verify.Simd0460Bridge
  , `LeanSVM.Verify.Specs
  , `LeanSVM.Verify.Token2022Cpi
  , `LeanSVM.Verify.TypedAccounts
  , `LeanSVM.Verify.TypedArray
  , `LeanSVM.Verify.TypedArrayAuto
  , `LeanSVM.Verify.TypedArrayExt
  , `LeanSVM.Verify.TypedCodec
  , `LeanSVM.Verify.TypedProgramCore
  , `LeanSVM.Verify.TypedProgram
  , `LeanSVM.Verify.TypedStruct
  , `LeanSVM.Verify.TypedTrail
  , `LeanSVM.Verify.VerifiedHandler
  , `LeanSVM.Verify.VerifiedCpiHandler
  , `LeanSVM.Verify.World ]

/-- Read-only compiled program & layout modules importable by `Impl/` & `Audit/`. -/
private def allowedProgImportMods : List Name :=
  [ `Percolator.Layout
  , `Percolator.Core.Kernels
  , `Percolator.Core.Dispatch ]

/-- Read-only compiled program modules reachable through `Percolator.Core.Dispatch`. -/
private def allowedProgReachMods : List Name :=
  allowedProgImportMods ++
  [ `Percolator.TypedAccounts
  , `Percolator.Core.SimpleOps
  , `Percolator.Core.VaultOps
  , `Percolator.Core.TradeAndLiqOps ]

private def isAllowedImport (pfx : Name) (dir : String) (imp : Name) : Bool :=
  if isCoreMod imp || auditedSdkImportMods.contains imp || allowedProgImportMods.contains imp then
    true
  else match dir, subDirOf pfx imp with
    | "Impl", some "Impl" => true
    | "Audit", some "Impl" => true
    | "Audit", some "Audit" => true
    | _, _ => false

private def isAllowedReachMod (pfx m : Name) : Bool :=
  isCoreMod m || auditedSdkReachMods.contains m || allowedProgReachMods.contains m ||
    subDirOf pfx m == some "Impl" || subDirOf pfx m == some "Audit"

private def isForbiddenLocalConst (pfx d : Name) : Bool :=
  let u := (privateToUserName? d).getD d
  subDirOf pfx u == some "Proofs" ||
    match nameParts u with
    | "Percolator" :: "Verify" :: _ => true
    | _ => false

/-- Resolve a Lean module name to its source file path, including `.lake/packages/lean-svm/`. -/
def srcPath (m : Name) : System.FilePath :=
  let rel := String.intercalate "/" (m.components.map toString) ++ ".lean"
  match nameParts m with
  | "LeanSVM" :: _ => System.FilePath.mk (".lake/packages/lean-svm/" ++ rel)
  | _ => System.FilePath.mk rel

private def modOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Walk all constants reachable from `roots`. For non-theorems this walks BOTH type and value,
    and for theorems it walks `t.type` unless `thmValues = true`. -/
partial def walkReach (env : Environment) (pfx : Name) (roots : List Name)
    (thmValues : Bool) : NameSet × List (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  let mut bad := []
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let deps := match ci with
        | .thmInfo t => if thmValues then ci.getUsedConstantsAsSet else t.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      for d in deps.toList do
        match modOf env d with
        | some m =>
          if isCoreMod m then pure ()
          else if isAllowedReachMod pfx m then stack := d :: stack
          else bad := (n, d) :: bad
        | none =>
          if isForbiddenLocalConst pfx d then bad := (n, d) :: bad
          else stack := d :: stack
  return (seen, bad)

private partial def rangeOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
  match ← findDeclarationRanges? n with
  | some r => return some (r.range.pos.line, r.range.endPos.line)
  | none =>
    let u := (privateToUserName? n).getD n
    if u != n then
      if let some r ← findDeclarationRanges? u then
        return some (r.range.pos.line, r.range.endPos.line)
    if n.getPrefix.isAnonymous then return none
    else rangeOf n.getPrefix

private partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .letE _ _ _ b _ => stripForalls b
  | .mdata _ e => stripForalls e
  | e => e

private partial def hasLeadingForall : Expr → Bool
  | .forallE _ _ _ _ => true
  | .letE _ _ _ b _ => hasLeadingForall b
  | .mdata _ e => hasLeadingForall e
  | _ => false

private partial def collectAndExprs (e : Expr) : List Expr :=
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    collectAndExprs e'.appFn!.appArg! ++ collectAndExprs e'.appArg!
  else
    [e']

private partial def hasFalseBinder (e : Expr) : MetaM Bool := do
  match e.consumeMData with
  | .forallE n dom body bi =>
    let dom' ← whnf dom
    if dom'.consumeMData.isConstOf ``False then return true
    withLocalDecl n bi dom fun x => hasFalseBinder (body.instantiate1 x)
  | .letE n ty val body _ =>
    withLetDecl n ty val fun x => hasFalseBinder (body.instantiate1 x)
  | _ => return false

private partial def checkExistsBody (e : Expr) : MetaM Bool := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isConstOf ``True then return false
  if e.isAppOfArity ``Exists 2 then
    let α := e.appFn!.appArg!
    let α' ← whnf α
    if α'.consumeMData.isConstOf ``False then return false
    withLocalDeclD `x α fun x => checkExistsBody (mkApp e.appArg! x)
  else if e.isAppOfArity ``And 2 then
    return (← checkExistsBody e.appFn!.appArg!) && (← checkExistsBody e.appArg!)
  else if let .forallE n dom body bi := e then
    let dom' ← whnf dom
    if dom'.consumeMData.isConstOf ``False then return false
    withLocalDecl n bi dom fun x => checkExistsBody (body.instantiate1 x)
  else
    return true

/-- Verify that a witness proposition has outermost `∃` (or `∧` of outermost `∃`),
    after `whnf`, with no `True` stubs or vacuous `False →`/`∃ _ : False` wrappers. -/
private partial def isOuterExistential (e : Expr) : MetaM Bool := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← isOuterExistential e.appFn!.appArg!) && (← isOuterExistential e.appArg!)
  else if e.isAppOfArity ``Exists 2 then
    let α := e.appFn!.appArg!
    let α' ← whnf α
    if α'.consumeMData.isConstOf ``False then return false
    withLocalDeclD `x α fun x => checkExistsBody (mkApp e.appArg! x)
  else
    return false

private def lastSeg (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def isWitnessName (s : String) : Bool :=
  s.endsWith "NV" || s.endsWith "Witness"

private def fmtRatio (num den : Nat) : String :=
  if den == 0 then "n/a"
  else
    let scaled := (num * 100 + den / 2) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}x"

private def checkWitnessBody (pfx : Name) (w : Name) : CommandElabM (List String) := do
  let env ← getEnv
  let mut errs : List String := []
  unless isAuditOrigin env pfx w do
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} must originate in {pfx}.Audit.*"]
  match env.find? w with
  | some (.defnInfo d) =>
    let ok ← liftTermElabM (isOuterExistential d.value)
    unless ok do
      errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} has trivial/non-existential body"]
  | _ =>
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} must be a definition in {pfx}.Audit.*"]
  return errs

private def appendNameAfter (n : Name) (suf : String) : Name :=
  match n with
  | .str pre s => .str pre (s ++ suf)
  | _ => n

private def autoDeclSuffixes : List String :=
  ["inj", "injEq", "sizeOf_spec", "ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx",
   "eq_def", "below", "ibelow", "brecOn", "binductionOn", "casesOn", "recOn",
   "ndrec", "ndrecOn", "noConfusion", "noConfusionType", "mk", "default", "splitter"]

private def declSubDir (env : Environment) (pfx n : Name) : Option String :=
  match modOf env n with
  | some m => subDirOf pfx m
  | none => subDirOf pfx ((privateToUserName? n).getD n)

private def isUnderEnv (env : Environment) (pfx n : Name) : Bool :=
  match modOf env n with
  | some m => isPrefixParts (nameParts pfx) (nameParts m)
  | none => isPrefixParts (nameParts pfx) (nameParts ((privateToUserName? n).getD n))

private partial def walkProofReach (env : Environment) (pfx : Name)
    (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      for d in ci.getUsedConstantsAsSet.toList do
        if !seen.contains d && isUnderEnv env pfx d then
          stack := d :: stack
  return seen

private def isUserDecl (env : Environment) (instNames : PHashMap Name Meta.InstanceEntry)
    (n : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
  | _ =>
    let u := (privateToUserName? n).getD n
    if u.isInternalDetail then false
    else if isAuxRecursor env n || isNoConfusion env n || isRecCore env n ||
            isMatcherCore env n || env.isConstructor n || env.isProjectionFn n then false
    else if autoDeclSuffixes.contains (lastSeg u) then false
    else !instNames.contains n

private def collectDeadDecls (env : Environment) (pfx : Name) (dir : String)
    (reached : NameSet) (exclude : NameSet := {}) : Array Name := Id.run do
  let instNames := (Meta.instanceExtension.getState env).instanceNames
  let mut dead : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if declSubDir env pfx n == some dir && isUserDecl env instNames n ci &&
       !exclude.contains n && !reached.contains n then
      dead := dead.push ((privateToUserName? n).getD n)
  return dead.qsort fun a b => a.toString < b.toString

/-- Run all 5 `#247` audit rules on `pfx` and return `(errors, deadImpl, deadProofs, summary)`. -/
def collectAuditReport (pfx : Name) : CommandElabM (List String × Array Name × Array Name × String) := do
  let env ← getEnv
  let mut errs : List String := []
  let mods := env.header.moduleNames
  -- (1) Directory import rules
  for i in [0:mods.size] do
    let m := mods[i]!
    match subDirOf pfx m with
    | some "Impl" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Impl" imp.module do
          errs := errs ++ [s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"]
    | some "Audit" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Audit" imp.module do
          errs := errs ++ [s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"]
    | _ => pure ()
  -- (2) Reach walk from `<pfx>.Audit.*` AND `AllPromises`
  let allName := pfx ++ `Audit ++ `AllPromises
  let auditConsts := env.constants.toList.filterMap fun (n, _) =>
    match modOf env n with
    | some m => if subDirOf pfx m == some "Audit" then some n else none
    | none => none
  if auditConsts.isEmpty then
    errs := errs ++ [s!"REACH RULE [{pfx}]: no declarations found under {pfx}.Audit.*"]
  unless isAuditOrigin env pfx allName do
    errs := errs ++ [s!"REACH RULE [{pfx}]: {allName} must originate in {pfx}.Audit.*"]
  let roots := allName :: auditConsts
  let (reachAll, badReach) := walkReach env pfx roots true
  for (a, b) in badReach do
    errs := errs ++ [s!"REACH RULE [{pfx}]: {a} reaches forbidden constant {b}"]
  let (reachStmt, _) := walkReach env pfx roots false
  -- (3) `audit_complete` existence, type equality to `AllPromises`, and axiom whitelist
  let completeName := pfx ++ `Proofs ++ `audit_complete
  let deadImpl := collectDeadDecls env pfx "Impl" reachAll
  let deadProofs :=
    if env.contains completeName then
      let proofReach := walkProofReach env pfx [completeName]
      collectDeadDecls env pfx "Proofs" proofReach (({} : NameSet).insert completeName)
    else #[]
  match env.find? completeName, env.find? allName with
  | none, _ => errs := errs ++ [s!"AXIOM RULE [{pfx}]: missing {completeName}"]
  | _, none => errs := errs ++ [s!"AXIOM RULE [{pfx}]: missing {allName}"]
  | some ciComp, some _ =>
    let tyOk ← liftTermElabM (isDefEq ciComp.type (mkConst allName))
    unless tyOk do
      errs := errs ++ [s!"AXIOM RULE [{pfx}]: {completeName} does not have type {allName}"]
    let axs ← liftCoreM (collectAxioms completeName)
    let okAx := [``propext, ``Classical.choice, ``Quot.sound]
    let badAx := axs.toList.filter fun a => !okAx.contains a
    unless badAx.isEmpty do
      errs := errs ++ [s!"AXIOM RULE [{pfx}]: {completeName} uses forbidden axioms {badAx}"]
  -- (4) Strict 1-to-1 witness bijection & outermost-∃ witness check over `AllPromises`
  let mut numPromises := 0
  let mut numWitnesses := 0
  match env.find? allName with
  | some (.defnInfo d) =>
    let conjs := collectAndExprs d.value
    let mut headNames : List Name := []
    for c in conjs do
      if ← liftTermElabM (hasFalseBinder c) then
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: conjunct in {allName} has vacuous False hypothesis"]
      match (stripForalls c).getAppFn.consumeMData with
      | .const n _ => headNames := headNames ++ [n]
      | _ => errs := errs ++ [s!"WITNESS RULE [{pfx}]: unrecognized conjunct in {allName}"]
    let mut seenHeads : NameSet := {}
    for n in headNames do
      if seenHeads.contains n then
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: duplicate conjunct {n} in {allName}"]
      seenHeads := seenHeads.insert n
    let witNames := headNames.filter fun n => isWitnessName (lastSeg n)
    let promNames := headNames.filter fun n => !isWitnessName (lastSeg n)
    if promNames.isEmpty then
      errs := errs ++ [s!"WITNESS RULE [{pfx}]: {allName} contains 0 promise conjuncts"]
    let witPool : Std.HashSet Name := witNames.foldl (fun s w => s.insert w) {}
    let mut seenProms : Std.HashSet Name := {}
    let mut usedWits : Std.HashSet Name := {}
    let mut pairedWits : List Name := []
    for p in promNames do
      if seenProms.contains p then continue
      seenProms := seenProms.insert p
      unless isAuditOrigin env pfx p do
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: promise `{p}` must originate in {pfx}.Audit.*"]
      let candNV := appendNameAfter p "NV"
      let candWit := appendNameAfter p "Witness"
      let matchedWit? : Option Name :=
        if witPool.contains candNV && !usedWits.contains candNV then some candNV
        else if witPool.contains candWit && !usedWits.contains candWit then some candWit
        else none
      match matchedWit? with
      | some w =>
        usedWits := usedWits.insert w
        pairedWits := w :: pairedWits
      | none =>
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: promise `{p}` in {allName} lacks paired `{candNV}` or `{candWit}`"]
    for w in witNames.eraseDups do
      unless usedWits.contains w do
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: unmatched or surplus witness `{w}` in {allName}"]
    for w in pairedWits.eraseDups do
      let wErrs ← checkWitnessBody pfx w
      errs := errs ++ wErrs
    numPromises := seenProms.size
    numWitnesses := usedWits.size
    let witSet : NameSet := pairedWits.foldl (fun s w => s.insert w) {}
    for c in conjs do
      match (stripForalls c).getAppFn.consumeMData with
      | .const h _ =>
        if witSet.contains h && hasLeadingForall c then
          errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness `{h}` in {allName} cannot be wrapped in ∀/→"]
      | _ => pure ()
  | _ =>
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: {allName} must be a definition bundling promises and witnesses"]
  -- (5) Surface report table via `LeanSVM.Svm.Checker.{codeMask, sumAuditedRanges}`
  let mut perDir : Std.HashMap String Nat := {}
  let mut masks : Std.HashMap Name (Array Bool) := {}
  let mut svmRanges : Array (Name × Name × Nat × Nat) := #[]
  let mut progRanges : Array (Name × Name × Nat × Nat) := #[]
  let mut trackedModSet : NameSet := {}
  for n in reachStmt.toList do
    if let some m := modOf env n then
      if auditedSdkReachMods.contains m then
        trackedModSet := trackedModSet.insert m
        match ← rangeOf n with
        | some (a, b) => svmRanges := svmRanges.push (n, m, a, b)
        | none =>
          errs := errs ++ [s!"SURFACE RULE [{pfx}]: missing declaration range for reachable {n} in {m}"]
      else if allowedProgReachMods.contains m then
        trackedModSet := trackedModSet.insert m
        match ← rangeOf n with
        | some (a, b) => progRanges := progRanges.push (n, m, a, b)
        | none =>
          errs := errs ++ [s!"SURFACE RULE [{pfx}]: missing declaration range for reachable {n} in {m}"]
  for m in mods do
    let inProgDir := match subDirOf pfx m with
      | some d => ["Impl", "Audit", "Proofs", "Abi"].contains d
      | none => false
    if inProgDir || trackedModSet.contains m then
      let fp := srcPath m
      if ← fp.pathExists then
        let src ← IO.FS.readFile fp
        let mask := codeMask src
        masks := masks.insert m mask
        if let some d := subDirOf pfx m then
          perDir := perDir.insert d (perDir.getD d 0 + countCode mask)
      else
        errs := errs ++ [s!"SURFACE RULE [{pfx}]: missing source file {fp} for tracked module {m}"]
  let (svmAud, rangeErrs) := sumAuditedRanges pfx masks svmRanges.toList
  errs := errs ++ rangeErrs
  let (progImplLoc, progErrs) := sumAuditedRanges pfx masks progRanges.toList
  errs := errs ++ progErrs
  let implLoc := perDir.getD "Impl" 0
  let audLoc := perDir.getD "Audit" 0
  let proofsLoc := perDir.getD "Proofs" 0
  let abiLoc := perDir.getD "Abi" 0
  let effImpl := implLoc + progImplLoc
  let r1 := fmtRatio audLoc effImpl
  let r2 := fmtRatio (effImpl + audLoc) effImpl
  let summary :=
    s!"AUDIT_SURFACE[{pfx}]: Impl={implLoc} ProgImpl={progImplLoc} Audit={audLoc} " ++
    s!"SvmAud={svmAud} Proofs={proofsLoc} Abi={abiLoc} Audit/Impl={r1} (Impl+Audit)/Impl={r2} " ++
    s!"promises={numPromises}/{numWitnesses}"
  return (errs, deadImpl, deadProofs, summary)

def collectAuditErrors (pfx : Name) : CommandElabM (List String × String) := do
  let (errs, _, _, summary) ← collectAuditReport pfx
  return (errs, summary)

def runAudit (pfx : Name) (strict : Bool) : CommandElabM Unit := do
  let (errs, deadImpl, deadProofs, summary) ← collectAuditReport pfx
  for e in errs do
    if strict then logError e else logWarning e
  unless deadImpl.isEmpty do
    logInfo s!"DEAD IMPL [{pfx}]: {deadImpl}"
  unless deadProofs.isEmpty do
    logInfo s!"DEAD PROOFS [{pfx}]: {deadProofs}"
  logInfo summary

elab "#core_audit_check " pfx:ident : command =>
  runAudit pfx.getId true

elab "#core_audit_report " pfx:ident : command =>
  runAudit pfx.getId false

/-! ### Negative Self-Tests: Rules 1, 2 (Imported Def + Thm Leak), 3, 4 & `codeMask` -/

#eval show CommandElabM Unit from do
  -- (A) `LeanSVM.Svm.Checker.codeMask` mixed code, comment, and multiline string tests
  let sample := String.intercalate "\n"
    [ "-- pure comment"
    , "def x := 1 -- trailing comment"
    , "/- block comment -/"
    , "/- block -/ def y := 2"
    , "def z := \"-- not a comment\""
    , "/- multi"
    , "   nested /- inner -/ still comment"
    , "   end -/ def w := 3" ]
  let expected := #[false, true, false, true, true, false, false, true]
  let got := codeMask sample
  unless got == expected do
    throwError s!"codeMask self-test FAILED: expected {expected}, got {got}"
  -- (B) Imported-module negative fixture covering Rules 1, 2 (def & thm), 3, and 4
  let (errs, _) ← collectAuditErrors `Percolator.AuditCheckerNeg
  let hasSub (sub : String) : Bool :=
    errs.any fun e => (e.splitOn sub).length > 1
  let required :=
    [ ("Rule 1 (forbidden import)", "IMPORT RULE")
    , ("Rule 2a (imported def proof leak)", "leakyDef reaches forbidden constant")
    , ("Rule 2b (imported thm-value proof leak)", "leakyThm reaches forbidden constant")
    , ("Rule 3 (wrong audit_complete type)", "does not have type")
    , ("Rule 4a (missing witness)", "lacks paired")
    , ("Rule 4b (trivial True witness)", "TrueWitPromNV has trivial/non-existential body")
    , ("Rule 4c (vacuous False → witness)", "FalseWitPromNV has trivial/non-existential body")
    , ("Rule 4d (non-∃ witness)", "NoExistsPromNV has trivial/non-existential body") ]
  for (label, pat) in required do
    unless hasSub pat do
      throwError s!"AuditChecker negative test FAILED for {label} (missing `{pat}` in {errs})"

end Percolator.AuditChecker
