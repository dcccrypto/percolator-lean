import Percolator.Verify.PromiseMasterIndex
import Percolator.Verify.ClaimHaircut
import Percolator.Verify.InsPoolNav
import Percolator.Verify.InsPoolRuns
import Percolator.Verify.InsMinShares
import Percolator.Verify.VaultRedemptions
import Percolator.Verify.ResolveWinnerHaircut
import Percolator.Verify.ResolvedClaims
import Percolator.Verify.AdlDustBoundary
import Percolator.Verify.InsFirstDeposit
import Percolator.Verify.RewardResolvedDrain
import Percolator.Verify.VaultAmmExitTrigger
import Percolator.Verify.OracleAmmExit
import Percolator.Verify.RiskArith
import Percolator.Verify.RiskTradeArith
import LeanSVM.Verify.Hygiene

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

The `AbstractKernelSpecs*.lean` modules declare their theorems in `Percolator.Core.Kernels.Specs`
(plus five helper theorems in `Percolator.Verify.KernelSpecs`). All other proof modules live under
`Percolator.Verify.*`. Auditing `"Percolator.Core.Kernels.Specs."` and `"Percolator.Verify."` covers
the transitive imports of this module. The two live counts are printed by the audit below.
-/

namespace Percolator.Verify.TypedHygieneCheck

open Lean Elab Command

/-- Attach source locations to the names printed by LeanSVM's audit. Its existential
findings use the user name, while its axiom findings use the environment name. -/
private def locateFindings (nsPrefix report : String) : MetaM String := do
  let env ← getEnv
  let mut declarations : Std.HashMap String Name := {}
  for (name, info) in env.constants do
    let userName := (privateToUserName? name).getD name
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo _ := info then
        declarations := declarations.insert name.toString name
        declarations := declarations.insert userName.toString name

  let mut lines := #[]
  for line in report.splitOn "\n" do
    let theoremName := (line.splitOn ": ").head!
    let mut diagnostic := line
    if let some name := declarations[theoremName]? then
      if let some ranges ← findDeclarationRanges? name then
        let moduleName := (← findModuleOf? name).getD env.mainModule
        let file := moduleName.toString.replace "." "/"
        diagnostic := s!"{file}.lean:{ranges.selectionRange.pos.line}: {line}"
    lines := lines.push diagnostic
  return String.intercalate "\n" lines.toList

private def parseHygieneShards : IO Nat := do
  match ← IO.getEnv "PERCOLATOR_HYGIENE_SHARDS" with
  | none => return 8
  | some raw =>
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      return 8
    match trimmed.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid PERCOLATOR_HYGIENE_SHARDS value '{raw}'")

private def verifySubPrefix (userString : String) : Option String :=
  match userString.splitOn "." with
  | "Percolator" :: "Verify" :: seg :: _ :: _ =>
    some ("Percolator.Verify." ++ seg ++ ".")
  | "Percolator" :: "Verify" :: seg :: [] =>
    some ("Percolator.Verify." ++ seg)
  | _ => none

private def heavyPriority (pfx : String) : Nat :=
  match pfx with
  | "Percolator.Verify.AbstractInsuranceSpecs." => 0
  | "Percolator.Verify.AbstractIncentivesSpecs." => 1
  | "Percolator.Verify.PromiseGovernanceAndIncentives." => 2
  | "Percolator.Verify.PromiseInsBufWithdrawCpi." => 3
  | "Percolator.Verify.AbstractMarginSpecs." => 4
  | "Percolator.Verify.AbstractFundingSpecs." => 5
  | "Percolator.Verify.AbstractMatcherSpecs." => 6
  | "Percolator.Verify.AbstractVaultSpecs." => 7
  | _ => 8

private def collectVerifyWork (env : Environment) :
    Except String (Nat × Array (String × Nat)) := do
  let verifyPfx := "Percolator.Verify."
  let mut counts : Std.HashMap String Nat := {}
  let mut expectedTotal := 0
  for (n, info) in env.constants do
    if let .thmInfo _ := info then
      let userName := (Lean.privateToUserName? n).getD n
      let userString := userName.toString
      if userString.startsWith verifyPfx then
        expectedTotal := expectedTotal + 1
        let some sub := verifySubPrefix userString
          | throw s!"Unable to derive sub-prefix for `{userString}`"
        counts := counts.insert sub (counts.getD sub 0 + 1)
  if expectedTotal == 0 then
    throw s!"Statement hygiene audit: 0 theorems matched prefix `{verifyPfx}`."
  let sorted := counts.toArray.qsort fun a b =>
    let pa := heavyPriority a.1
    let pb := heavyPriority b.1
    if pa != pb then pa < pb
    else if a.2 != b.2 then a.2 > b.2
    else a.1 < b.1
  let mut partitionSum := 0
  for (_, cnt) in sorted do
    partitionSum := partitionSum + cnt
  if partitionSum != expectedTotal then
    throw s!"Partition theorem count mismatch: {partitionSum} != {expectedTotal}"
  return (expectedTotal, sorted)

private def parsePassedCounts (stdout : String) : Except String (Nat × Nat) := do
  let passedPfx := "[Hygiene & Axiom Audit PASSED] "
  let mut lineCount := 0
  let mut thmSum := 0
  for line in stdout.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    if !trimmed.startsWith passedPfx then
      throw s!"Unexpected hygiene audit output line: {trimmed}"
    let rest := (trimmed.drop passedPfx.length).toString
    let countTok := (rest.splitOn " ").head!
    let some cnt := countTok.toNat?
      | throw s!"Failed to parse audited theorem count from: {trimmed}"
    lineCount := lineCount + 1
    thmSum := thmSum + cnt
  return (lineCount, thmSum)

private def runSequentialAudit (nsPrefix : String) : TermElabM Bool := do
  try
    LeanSVM.Verify.Hygiene.auditNamespace nsPrefix
    return true
  catch ex =>
    let report ← ex.toMessageData.toString
    let located ← locateFindings nsPrefix report
    logError m!"{nsPrefix}\n{located}"
    return false

private def spawnAuditTask (prefixes : List String)
    (coreCtx : Core.Context) (coreState : Core.State) (metaCtx : Meta.Context) :
    IO (Task (Except IO.Error (String × Unit))) :=
  IO.asTask do
    IO.FS.withIsolatedStreams (isolateStderr := false) do
      let ((), _, _) ← (LeanSVM.Verify.Hygiene.auditNamespaces prefixes).toIO
        coreCtx coreState metaCtx {}
      pure ()

private def spawnWorkQueueTask (work : Array (String × Nat)) (nextIdx : IO.Ref Nat)
    (coreCtx : Core.Context) (coreState : Core.State) (metaCtx : Meta.Context) :
    IO (Task (Except IO.Error (Nat × Nat × Nat × Option String))) :=
  IO.asTask do
    let mut auditedThms := 0
    let mut expectedThms := 0
    let mut auditedPfxs := 0
    let mut countErr : Option String := none
    while true do
      let idx ← nextIdx.modifyGet fun i => (i, i + 1)
      if h : idx < work.size then
        let (pfx, expectedCnt) := work[idx]
        let (out, ()) ← IO.FS.withIsolatedStreams (isolateStderr := false) do
          let ((), _, _) ← (LeanSVM.Verify.Hygiene.auditNamespaces [pfx]).toIO
            coreCtx coreState metaCtx {}
          pure ()
        auditedPfxs := auditedPfxs + 1
        expectedThms := expectedThms + expectedCnt
        match parsePassedCounts out with
        | .ok (lineCount, thmSum) =>
          if lineCount != 1 then
            countErr := countErr.orElse fun _ =>
              some s!"Shard line count mismatch for `{pfx}`: expected 1, got {lineCount}"
          else if thmSum != expectedCnt then
            countErr := countErr.orElse fun _ =>
              some s!"Shard theorem count mismatch for `{pfx}`: audited {thmSum} != expected {expectedCnt}"
          auditedThms := auditedThms + thmSum
        | .error msg =>
          countErr := countErr.orElse fun _ => some msg
      else
        break
    return (auditedThms, expectedThms, auditedPfxs, countErr)

-- Log each failed audit as a build error and continue so all namespaces are checked.
#eval show CommandElabM Unit from liftTermElabM do
  let shards ← parseHygieneShards
  if shards ≤ 1 then
    for nsPrefix in [
      "Percolator.Core.Kernels.Specs.",
      "Percolator.Verify."
    ] do
      let _ ← runSequentialAudit nsPrefix
  else
    let env := (← getEnv).setExporting false
    let (expectedTotal, work) ← IO.ofExcept <| (collectVerifyWork env).mapError IO.userError
    let coreCtx ← readThe Core.Context
    let coreState ← getThe Core.State
    let cleanCoreState : Core.State :=
      { coreState with messages := {}, traceState := {}, cache := {}, infoState := {} }
    let metaCtx ← readThe Meta.Context
    let coreTask ← spawnAuditTask ["Percolator.Core.Kernels.Specs."] coreCtx cleanCoreState metaCtx
    let workerCount := Nat.min shards work.size
    let nextIdx ← IO.mkRef 0
    let mut workerTasks := #[]
    for _ in [0:workerCount] do
      let t ← spawnWorkQueueTask work nextIdx coreCtx cleanCoreState metaCtx
      workerTasks := workerTasks.push t
    let coreRes ← IO.wait coreTask
    match coreRes with
    | .ok (coreOut, ()) =>
      let trimmed := coreOut.trimAscii.toString
      if !trimmed.isEmpty then
        IO.println trimmed
    | .error err =>
      let ok ← runSequentialAudit "Percolator.Core.Kernels.Specs."
      if ok then
        logError m!"Sharded core hygiene audit task failed: {err.toString}"
    let mut firstErr : Option IO.Error := none
    let mut auditedTotal := 0
    let mut expectedSum := 0
    let mut auditedPfxs := 0
    let mut countErr : Option String := none
    for t in workerTasks do
      match ← IO.wait t with
      | .ok (thmSum, expSum, pfxCnt, errOpt) =>
        auditedTotal := auditedTotal + thmSum
        expectedSum := expectedSum + expSum
        auditedPfxs := auditedPfxs + pfxCnt
        countErr := countErr.orElse fun _ => errOpt
      | .error err =>
        firstErr := firstErr.orElse fun _ => some err
    if let some err := firstErr then
      let ok ← runSequentialAudit "Percolator.Verify."
      if ok then
        logError m!"Sharded verify hygiene audit task failed: {err.toString}"
    else if let some msg := countErr then
      logError m!"Sharded verify hygiene audit verification failed: {msg}"
    else if auditedPfxs != work.size then
      logError m!"Sharded verify prefix count mismatch: audited {auditedPfxs} != total {work.size}"
    else if expectedSum != expectedTotal || auditedTotal != expectedTotal then
      logError m!"Sharded verify theorem count mismatch: audited {auditedTotal} != total {expectedTotal}"
    else
      IO.println (s!"[Hygiene & Axiom Audit PASSED] {auditedTotal} theorems under `Percolator.Verify.` " ++
        s!"({workerCount} shards): 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].")

end Percolator.Verify.TypedHygieneCheck
