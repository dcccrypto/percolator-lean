import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedProofBAndD
import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.TypedMatcherSpecs
import Percolator.Verify.TypedRewardModuleSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedWindDownAndLiveness
import Percolator.Verify.TypedWindDownTrace
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqEnv4
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire2
import Percolator.Verify.TypedTradeWire3
import Percolator.Verify.TypedComposition
import Percolator.Verify.TypedInsCpiNonVacuity
import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.TypedFrozenAndGenesis
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.AbstractCompanionOco
import Percolator.Verify.AbstractCompanionLimitRetrace
import Percolator.Verify.AbstractCompanionEwmaCrank
import Percolator.Verify.AbstractCompanionEwmaState
import Percolator.Verify.AbstractCompanionMatchers
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedCoreExactRules
import Percolator.Verify.TypedVaultAmmRewards
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedGovernanceSpecs
import Percolator.Verify.TypedIncentivesSpecs
import Percolator.Verify.TypedIncentivesGenesisSpecs
import Percolator.Verify.TypedMigrationBounty
import Percolator.Verify.TypedVaultExitLiveness
import Percolator.Verify.TypedInsExitLiveness
import Percolator.Verify.TypedIncentivesNotice
import Percolator.Verify.TypedMarketCreateRules
import Percolator.Verify.TypedPortfolioSumsSV
import Percolator.Verify.TypedPortfolioSumsT1
import Percolator.Verify.TypedPortfolioSumsT2
import Percolator.Verify.TypedUnwindStutter
import Percolator.Verify.TypedRewardExitLiveness
import Percolator.Verify.TypedWithdrawQueueNi
import Percolator.Verify.TypedReduceOnlyAdmission
import Percolator.Verify.TypedReduceOnlyForwardPrefix
import Percolator.Verify.TypedReduceOnlyForwardStep
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedWithdrawQueueNiAgave
import Percolator.Verify.TypedPortfolioSumsTrace
import Percolator.Verify.TypedLiqChainCommit
import Percolator.Verify.TypedLiquidationExists
import Percolator.Verify.TypedLiqForwardHelpers
import Percolator.Verify.TypedLiqMode1Helpers
import Percolator.Verify.TypedLiqMode1StackFrame
import Percolator.Verify.TypedLiqMode1Exists
import Percolator.Verify.TypedLiqMode1Chain
import Percolator.Verify.TypedMarketSumsSV
import Percolator.Verify.TypedMarketSumsT2
import Percolator.Verify.TypedMarketSumsT1
import Percolator.Verify.TypedMarketSumsT3
import Percolator.Verify.TypedMarketSumsT4
import Percolator.Verify.TypedMarketSumsTrace
import Percolator.Verify.TypedMarketSumsTransport
import Percolator.Verify.TypedGovCpiDisjoint
import Percolator.Verify.TypedGenesisFlatExit
import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedWindDownMulti
import Percolator.Verify.TypedCoreOwnerScopedNi
import Percolator.Verify.TypedPortfolioSumsT3
import Percolator.Verify.AbstractMultiDexIsolation
import Percolator.Verify.TypedBufferExitLiveness
import Percolator.Verify.TypedVetoComposition
import Percolator.Verify.TypedLiqAdlExports
import Percolator.Verify.TypedSequentialShortfall
import Percolator.Verify.TypedRewardClaimExists
import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedRewardTraceInv
import Percolator.Verify.TypedRewardCompiledTrace
import Percolator.Verify.TypedRewardFullTrace
import Percolator.Verify.AbstractRewardAccountDb
import Percolator.Verify.AbstractRewardAccountReadback
import Percolator.Verify.AbstractRewardAccountTrace
import Percolator.Verify.AbstractRewardAccountWitnesses
import Percolator.Verify.AbstractTokenOwnerPin
import Percolator.Verify.AbstractRewardAccountComplete
import Percolator.Verify.AbstractRewardAccountDbWitness
import Percolator.Verify.AbstractRewardAccountCpiInputs
import Percolator.Verify.AbstractRewardAccountNativePost
import Percolator.Verify.AbstractRewardAccountBurnSettle
import Percolator.Verify.AbstractRewardAccountNativeStage
import Percolator.Verify.AbstractRewardAccountNativeSettle
import Percolator.Verify.AbstractRewardAccountOpStart
import Percolator.Verify.AbstractRewardAccountOpBid
import Percolator.Verify.AbstractRewardAccountOpSettle
import Percolator.Verify.AbstractRewardAccountOpClaim
import Percolator.Verify.AbstractRewardAccountVerifiedTrace
import Percolator.Verify.AbstractRewardAccountLiveness
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedInsWithdrawExists
import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.AbstractInsWithdrawMinPayout
import Percolator.Verify.TypedCoreCpiDischarge
import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedInsCoreLiveOpsLaw
import Percolator.Verify.TypedBufferNavAndBounty
import Percolator.Verify.AbstractVaultWithdrawPricing
import Percolator.Verify.AbstractVaultWithdrawMarket
import Percolator.Verify.AbstractVaultWithdrawFlat
import Percolator.Verify.AbstractVaultWithdrawWitness
import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedVaultWithdrawCpi
import Percolator.Verify.TypedVaultWithdrawFinal
import Percolator.Verify.TypedDustRouting
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedVaultWithdrawSpotSafety
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.AbstractToken2022VaultBase
import Percolator.Verify.AbstractToken2022VaultOps
import Percolator.Verify.AbstractToken2022OpLiqFee
import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractToken2022Lifecycle
import Percolator.Verify.AbstractToken2022Vault
import Percolator.Verify.AbstractToken2022Dmp
import Percolator.Verify.AbstractToken2022Trade
import Percolator.Verify.AbstractToken2022LiqFee
import Percolator.Verify.AbstractToken2022LiqTail
import Percolator.Verify.AbstractToken2022Chain
import Percolator.Verify.AbstractToken2022Witness
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.TypedEntrypointDispatch
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedReduceOnlyOffMark
import Percolator.Verify.TypedWindDownLosingLeg
import Percolator.Verify.TypedLiqMultiLegMode1
import Percolator.Verify.TypedWindDownLosingComplete
import Percolator.Verify.TypedWindDownClearClaim
import Percolator.Verify.TypedLiveRefresh
import Percolator.Verify.TypedResolveFrontedDebt
import Percolator.Verify.TypedReduceOnlyMultiLegDispatch
import Percolator.Verify.TypedCorePoolHistoryProjection
import Percolator.Verify.AbstractLiqBankruptcyFee
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractOpenOwnerMatcherDefs
import Percolator.Verify.AbstractOpenOwnerKernelRules
import Percolator.Verify.AbstractOpenOwnerTxRulesA
import Percolator.Verify.AbstractOpenOwnerTxRulesB
import Percolator.Verify.AbstractOpenOwnerTxRulesC
import Percolator.Verify.AbstractOpenOwnerDelta
import Percolator.Verify.AbstractOpenOwnerBandFrame
import Percolator.Verify.AbstractOpenOwnerQuadFrame
import Percolator.Verify.AbstractOpenOwnerTradeCore
import Percolator.Verify.AbstractOpenOwnerTrade
import Percolator.Verify.AbstractOpenOwnerMatcherBand
import Percolator.Verify.AbstractOpenOwnerMatcherPrefix
import Percolator.Verify.AbstractOpenOwnerTok22
import Percolator.Verify.AbstractOpenOwnerInitDex
import Percolator.Verify.AbstractOpenOwnerVaultKeep
import Percolator.Verify.AbstractOpenOwnerVaultOps
import Percolator.Verify.AbstractOpenOwnerSimpleVault
import Percolator.Verify.AbstractOpenOwnerSettle
import Percolator.Verify.AbstractOpenOwnerLiqFee
import Percolator.Verify.AbstractOpenOwnerLiq
import Percolator.Verify.AbstractOpenOwnerMatcherStep
import Percolator.Verify.AbstractOpenOwnerHistory
import Percolator.Verify.AbstractVaultOpenMargin
import Percolator.Verify.AbstractVaultOpenFresh
import Percolator.Verify.AbstractVaultOpenCore
import Percolator.Verify.AbstractVaultOpenTrailBase
import Percolator.Verify.AbstractVaultOpenCpi
import Percolator.Verify.AbstractVaultOpenPay
import Percolator.Verify.AbstractVaultOpenCompose
import Percolator.Verify.AbstractVaultOpenDispatch
import Percolator.Verify.AbstractVaultOpenDelayedData
import Percolator.Verify.AbstractVaultOpenDelayedSafety
import Percolator.Verify.AbstractVaultOpenTrailGeom
import Percolator.Verify.AbstractVaultOpenTrailCodec
import Percolator.Verify.AbstractVaultOpenTrailAccess
import Percolator.Verify.AbstractVaultOpenTrailReloc
import Percolator.Verify.AbstractVaultOpenTrailHelpers
import Percolator.Verify.AbstractVaultOpenTrailFresh
import Percolator.Verify.AbstractVaultOpenTrailMeta
import Percolator.Verify.AbstractVaultOpenTrailSpl
import Percolator.Verify.AbstractVaultOpenTrailCallee
import Percolator.Verify.AbstractVaultOpenTrailFinal
import Percolator.Verify.TypedCloseAccountExists
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import Percolator.Verify.TypedRewardSettleAndTrace
import Percolator.Verify.TypedCorePoolNavComplete
import Percolator.Verify.TypedLiqMultiLegComplete
import Percolator.Verify.TypedCoreLiveOpsDischarge
import Percolator.Verify.AbstractVaultDepositPre
import Percolator.Verify.AbstractVaultDepositCpi
import Percolator.Verify.AbstractVaultDepositWitness
import Percolator.Verify.AbstractVaultCancelUnlockedGuard
import Percolator.Verify.AbstractVaultCancelPendingGuard
import Percolator.Verify.AbstractVaultDustSettleGuard
import Percolator.Verify.AbstractVaultDustSettleAccounting
import Percolator.Verify.AbstractVaultDustSettleWitness
import Percolator.Verify.TypedShareLedgerInsWithdraw
import Percolator.Verify.TypedShareLedgerVaultDeposit
import Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
import Percolator.Verify.TypedShareLedgerVaultTrace
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractLiqLiveSelected
import Percolator.Verify.AbstractLiqLiveFixture
import Percolator.Verify.AbstractLiqLiveWitness
import Percolator.Verify.TypedAuthenticPoolWitness
import Percolator.Verify.TypedCertifiedCore
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.TypedCertifiedEvilMatcher
import Percolator.Verify.TypedCertifiedEwmaOracle
import Percolator.Verify.TypedCertifiedGovernanceModule
import Percolator.Verify.TypedCertifiedIncentivesModule
import Percolator.Verify.TypedCertifiedInsuranceModule
import Percolator.Verify.TypedCertifiedLimitMatcher
import Percolator.Verify.TypedCertifiedMatcher
import Percolator.Verify.TypedCertifiedOracleAdapter
import Percolator.Verify.TypedCertifiedOracleAmmMatcher
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedCertifiedRewardModule
import Percolator.Verify.TypedCertifiedIndex
import Percolator.Verify.AbstractClearDeadLegWitness
import Percolator.Verify.AbstractGenesisNonFlatExits
import Percolator.Verify.AbstractIncClaimWitness
import Percolator.Verify.AbstractIncSafetyWitness
import Percolator.Verify.AbstractIncInitPoolExists
import Percolator.Verify.AbstractIncSubmitExists
import Percolator.Verify.TypedInsDelayedExitAuthExec
import Percolator.Verify.AbstractPoolDelayedExitGenesis
import Percolator.Verify.TypedBufDelayedExitWitness
import Percolator.Verify.AbstractInsDelayedExitWitness
import Percolator.Verify.AbstractCpiWitnessMarshal
import Percolator.Verify.AbstractCpiWitnessFrame
import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.AbstractInsResolvedExitWitness
import Percolator.Verify.AbstractLiqSameMktWitness
import Percolator.Verify.AbstractLiqSlotFeeBound
import Percolator.Verify.AbstractOp23CloseShortCor
import Percolator.Verify.TypedOp23LpGrowWitness
import Percolator.Verify.TypedOp23SettledCloseLongCor
import Percolator.Verify.TypedOp23SettledCloseShortCor
import Percolator.Verify.TypedOp23SettledWitness
import Percolator.Verify.AbstractOpenStepOracleMatcher
import Percolator.Verify.AbstractOpenStepClearTx
import Percolator.Verify.AbstractOpenStepClaimTx
import Percolator.Verify.AbstractOpenStepDelta
import Percolator.Verify.AbstractOpenStepIndexedDelta
import Percolator.Verify.AbstractOracleFieldFrameFinal
import Percolator.Verify.AbstractRewardOpenWitnessFull
import Percolator.Verify.AbstractResolveDebtWitness
import Percolator.Verify.AbstractVaultQueueLiveWitness
import Percolator.Verify.AbstractWindDownFlatWitness
import Percolator.Verify.AbstractWinnerFrontedWitness
import Percolator.Verify.AbstractWinnerFrontedMultiLegWitness
import Percolator.Verify.AbstractWinnerFrontedShortWitness
import Percolator.Verify.AbstractWinnerDeferredChain
import Percolator.Verify.AbstractWinnerDeferredWitness
import Percolator.Verify.AbstractWinnerMode4Chain
import Percolator.Verify.AbstractWinnerMode4Witness
import Percolator.Verify.AbstractWinnerPayoutWitness
import Percolator.Verify.AbstractWinnerPayoutGeneral
import Percolator.Verify.AbstractWinnerPayoutStage1
import Percolator.Verify.AbstractWinnerPayoutWithdraw
import Percolator.Verify.TypedResolveWinnerClaim
import Percolator.Verify.TypedResolveWinnerGenesisWitness
import Percolator.Verify.AbstractCoreProofDemo
import Percolator.Verify.AbstractCoreExecWitness
import Percolator.Verify.AbstractCorePoolDemo
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintDemo
import Percolator.Verify.AbstractCoreTradeDemo
import Percolator.Verify.AbstractCore21ForeignFrame
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCore21ForeignInflowData
import Percolator.Verify.AbstractCore21ForeignInflowWitness
import Percolator.Verify.AbstractCompLpDemo
import Percolator.Verify.AbstractComp6Demo
import Percolator.Verify.AbstractBufferShortfall
import Percolator.Verify.AbstractBufferShortfallCoexist
import Percolator.Verify.AbstractInsSlippageAndNoSat
import Percolator.Verify.AbstractLiveWinnerOpenSeq
import Percolator.Verify.AbstractResolveAndRewardWitnesses
import Percolator.Verify.AbstractInsAndVaultDelayedExit
import Percolator.Verify.AbstractLiveWinnerHaircut
import Percolator.Verify.AbstractInsPoolWitnesses
import Percolator.Verify.AbstractMode4BothImDispatch
import Percolator.Verify.AbstractWindDownReachablePlan
import Percolator.Verify.AbstractVaultWitnessPack
import Percolator.Verify.AbstractTradeLiqDispatch
import Percolator.Verify.TypedVaultLpPosPnlWitness
import Percolator.Verify.TypedVaultLpRequestWitness
import Percolator.Verify.AbstractVaultOpenDelayedFixture
import Percolator.Verify.AbstractVaultOpenDelayedFinal
import Percolator.Verify.AbstractGovToIncApplyWitness
import Percolator.Verify.AbstractGovUnlockCpiPre
import Percolator.Verify.AbstractGovUnlockCpiPost
import Percolator.Verify.AbstractGovUnlockStep
import Percolator.Verify.AbstractGovVaultOpsA
import Percolator.Verify.AbstractGovVaultOp3
import Percolator.Verify.AbstractGovVaultOp4
import Percolator.Verify.AbstractGovVaultOp6
import Percolator.Verify.AbstractGovVaultClose
import Percolator.Verify.AbstractGovVaultCloseB
import Percolator.Verify.AbstractGovSafetyTrace
import Percolator.Verify.AbstractGovPropAuthBase
import Percolator.Verify.AbstractGovPropAuthClose
import Percolator.Verify.AbstractGovPropAuthCloseB
import Percolator.Verify.AbstractGovPropAuthOp3
import Percolator.Verify.AbstractGovPropAuthOp4
import Percolator.Verify.AbstractGovPropAuthOp5
import Percolator.Verify.AbstractGovPropAuthOp10
import Percolator.Verify.AbstractGovPropAuthTrace
import Percolator.Verify.AbstractGovIncApplyTgt
import Percolator.Verify.AbstractGovIncApplyAuth
import Percolator.Verify.AbstractGovSafetyWitness
import Percolator.Verify.AbstractVaultLpWdFlatRun
import Percolator.Verify.AbstractSameSlotPool
import Percolator.Verify.AbstractInsPostResolveExit
import Percolator.Verify.AbstractInsPostResolveWitnessHyps
import Percolator.Verify.AbstractInsPostResolveWitnessPre
import Percolator.Verify.AbstractInsPostResolveWitnessSteps
import Percolator.Verify.AbstractInsPostResolveWitness
import Percolator.Verify.AbstractSealevelLts
import Percolator.Verify.AbstractJustMustExit
import Percolator.Verify.AbstractReadySim
import Percolator.Verify.AbstractEconPotential
import Percolator.Verify.AbstractVaultSovereignModel
import Percolator.Verify.AbstractVaultSovereignMustExit
import Percolator.Verify.AbstractVaultSovereignNav
import Percolator.Verify.AbstractVaultSovereignDispatch
import Percolator.Verify.AbstractVaultSovereignOpenDispatch
import Percolator.Verify.AbstractVaultSovereignConcState
import Percolator.Verify.AbstractVaultSovereignConcTx
import Percolator.Verify.AbstractVaultSovereignConcWd
import Percolator.Verify.AbstractVaultSovereignExit
import Percolator.Verify.AbstractVaultSovereignTrace
import Percolator.Verify.AbstractVaultSovereignWitnessHdr
import Percolator.Verify.AbstractVaultSovereignWitnessCore
import Percolator.Verify.AbstractVaultSovereignWitnessCpi
import Percolator.Verify.AbstractVaultSovereignWitnessBase
import Percolator.Verify.AbstractVaultSovereignWitness
import Percolator.Verify.AbstractVaultSovereignOpenWitness
import Percolator.Verify.AbstractExitTactics
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractResolvedExitStep
import Percolator.Verify.AbstractResolvedExitGameBase
import Percolator.Verify.AbstractResolvedExitGame
import Percolator.Verify.AbstractResolvedExitFixture
import Percolator.Verify.AbstractResolvedExitFixtureInv
import Percolator.Verify.AbstractResolvedExitCases
import Percolator.Verify.AbstractCoreDustClear

/-!
# Typed Core proof hygiene

Run LeanSVM's pinned audit on the source theorems and the facade. The audit includes
private declarations and checks both statement hygiene and transitive kernel axioms.
The trailing dot on each prefix delimits the namespace.

`TypedKernelSpecs.lean` declares its theorems in `Percolator.Core.Kernels.Specs` and
`TypedKernelInvMkt.lean` in `Percolator.Core.Kernels.Specs.InvMkt`. All other proof modules
live under `Percolator.Verify.*`. Auditing `"Percolator.Core.Kernels.Specs."` and
`"Percolator.Verify."` dynamically covers every theorem across every imported module.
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

private def collectVerifyBins (env : Environment) (numShards : Nat) :
    Except String (Nat × Array (Nat × Array String)) := do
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
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let mut partitionSum := 0
  for (_, cnt) in sorted do
    partitionSum := partitionSum + cnt
  if partitionSum != expectedTotal then
    throw s!"Partition theorem count mismatch: {partitionSum} != {expectedTotal}"
  let binCount := Nat.min numShards sorted.size
  let mut bins : Array (Nat × Array String) := Array.replicate binCount (0, #[])
  for (sub, cnt) in sorted do
    let mut bestIdx := 0
    let mut bestLoad := (bins[0]!).1
    for i in [1:binCount] do
      let load := (bins[i]!).1
      if load < bestLoad then
        bestIdx := i
        bestLoad := load
    bins := bins.modify bestIdx fun (load, pfxs) => (load + cnt, pfxs.push sub)
  return (expectedTotal, bins)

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
    let (expectedTotal, bins) ← IO.ofExcept <| (collectVerifyBins env shards).mapError IO.userError
    let coreCtx ← readThe Core.Context
    let coreState ← getThe Core.State
    let cleanCoreState : Core.State :=
      { coreState with messages := {}, traceState := {}, cache := {}, infoState := {} }
    let metaCtx ← readThe Meta.Context
    let coreTask ← spawnAuditTask ["Percolator.Core.Kernels.Specs."] coreCtx cleanCoreState metaCtx
    let mut shardTasks := #[]
    for (expectedLoad, pfxs) in bins do
      let t ← spawnAuditTask pfxs.toList coreCtx cleanCoreState metaCtx
      shardTasks := shardTasks.push (expectedLoad, pfxs.size, t)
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
    let mut countErr : Option String := none
    for (expectedLoad, pfxCount, t) in shardTasks do
      match ← IO.wait t with
      | .ok (shardOut, ()) =>
        match parsePassedCounts shardOut with
        | .ok (lineCount, thmSum) =>
          if lineCount != pfxCount then
            countErr := countErr.orElse fun _ =>
              some s!"Shard line count mismatch: expected {pfxCount}, got {lineCount}"
          else if thmSum != expectedLoad then
            countErr := countErr.orElse fun _ =>
              some s!"Shard theorem count mismatch: audited {thmSum} != expected {expectedLoad}"
          auditedTotal := auditedTotal + thmSum
        | .error msg =>
          countErr := countErr.orElse fun _ => some msg
      | .error err =>
        firstErr := firstErr.orElse fun _ => some err
    if let some err := firstErr then
      let ok ← runSequentialAudit "Percolator.Verify."
      if ok then
        logError m!"Sharded verify hygiene audit task failed: {err.toString}"
    else if let some msg := countErr then
      logError m!"Sharded verify hygiene audit verification failed: {msg}"
    else if auditedTotal != expectedTotal then
      logError m!"Sharded verify theorem count mismatch: audited {auditedTotal} != total {expectedTotal}"
    else
      IO.println (s!"[Hygiene & Axiom Audit PASSED] {auditedTotal} theorems under `Percolator.Verify.` " ++
        s!"({bins.size} shards): 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].")

end Percolator.Verify.TypedHygieneCheck
