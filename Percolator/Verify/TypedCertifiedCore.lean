import LeanSVM.Verify.CheckedDispatch
import Percolator.Core.Program
import Percolator.Core.Proofs.ApartRows
import Percolator.Core.Proofs.BufferRows
import Percolator.Core.Proofs.ClosedDex
import Percolator.Core.Proofs.CoveredRows
import Percolator.Core.Proofs.CrossMarginFull
import Percolator.Core.Proofs.GrowthRows
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.InTime
import Percolator.Core.Proofs.InsurersRows
import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.Margin
import Percolator.Core.Proofs.OwnerOnlyRows
import Percolator.Core.Proofs.RowTables
import LeanSVM.Verify.PromiseHistory

/- Checked Core handlers. Commit lifting is shared in PromiseCertifiedForward. What a call does is said in
`Percolator/Core/Audit` about `Percolator.Core.program`, the program of this file. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedCore
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.Core
open LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
def expectedElfSize : Nat := 254608
def expectedSha256Hex : String := "9b9039207a8c86e3ba671c2215b41b2c43368c0c39640887df68a6de1123f557"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (Core.program input) s = (0, post) ↔ Core.program input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := Core.rows
checked_dispatch dispatch_eq_of_opcode for Core.program with rows else Err.invalidInstructionData
  cursor_replay certified_core_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 27 as certified_core_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- A call that succeeds in the program succeeds in the checked ELF, with the same state. -/
theorem certified_core_refines_dispatch_ok
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (ok : Core.program x.ptr s = .ok () post) :
    SolanaM.runEntry (Core.program x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr ok, checked_cursor_refines_dispatch_ok art obs ok⟩

/-- A call that the program refuses is refused by the checked ELF. -/
theorem certified_core_refines_dispatch_err {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (refused : Core.program x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 :=
  checked_cursor_refines_dispatch_err art obs refused

theorem certified_core_chain_txn_commit : CursorChainCommit art Core.program :=
  lift_chain_txn_cursor_to_checked_elf art

/-- Every sentence of `Core/Audit/Never.lean`, `Headline.lean` and `ClosedDex.lean`, about every history of `Core.program`. -/
structure HistorySentences : Prop where
  vaultFallsOnlyForSigners : Audit.Never.VaultFallsOnlyForSigners
  rulesNeverChange : Audit.Never.RulesNeverChange
  aDexStays : Audit.Never.ADexStays
  numbersAreNew : Audit.Never.NumbersAreNew
  aMarketStays : Audit.Never.AMarketStaysUntilItHasEnded
  onlyMeTakesOut : Audit.Never.OnlyMeTakesOutAndNamesAMatcher
  dexesAreApart : Audit.Never.DexesAreApart
  recordsFollowTheVault : Audit.Never.RecordsFollowTheVault
  positionsGrowOnlyWithConsent : Audit.Never.PositionsGrowOnlyWithConsent
  lendsOnlyUpToTheLimit : Audit.Never.LendsOnlyUpToTheLimit
  pricesMoveOnlyInAPriceUpdate : Audit.Never.PricesMoveOnlyInAPriceUpdate
  onlyItsKeyLetsIn : Audit.ClosedDex.OnlyItsKeyLetsIn
  closedForGood : Audit.ClosedDex.ClosedForGood
  everybodyWasLetIn : Audit.ClosedDex.EverybodyWasLetIn
  everyPositionIsOfSomebodyLetIn : Audit.ClosedDex.EveryPositionIsOfSomebodyLetIn
  staysSane : Audit.Headline.StaysSane
  nobodyTakesWhatIsCovered : Audit.Headline.NobodyTakesWhatIsCovered
  everyGainBecomesCash : Audit.Headline.EveryGainBecomesCash
  untouched : Audit.Headline.Untouched
  paysOnlyItsOwn : Audit.Headline.PaysOnlyItsOwn
  bufferPaysOnlyPriceRisk : Audit.Headline.BufferPaysOnlyPriceRisk
  lentInsuranceComesBack : Audit.Headline.LentInsuranceComesBack
  lockStaysWithUnits : Audit.Headline.LockStaysWithUnits
  marginCoversMoves : Audit.Headline.MarginCoversMoves
  insuranceFallsOnlyByItsKey : Audit.Headline.InsuranceFallsOnlyByItsKey
  settledInTimeLosesInFull : Audit.Headline.SettledInTimeLosesInFull

theorem historySentences : HistorySentences :=
  { vaultFallsOnlyForSigners := Proofs.Never.vaultFallsOnlyForSigners,
    rulesNeverChange := Proofs.Never.rulesStay.1,
    aDexStays := Proofs.Never.rulesStay.2.1,
    numbersAreNew := Proofs.Never.rulesStay.2.2,
    aMarketStays := Proofs.MarketEach.aMarketStaysUntilItHasEnded,
    onlyMeTakesOut := Proofs.Never.onlyMeTakesOutAndNamesAMatcher,
    dexesAreApart := Proofs.Never.dexesAreApart,
    recordsFollowTheVault := Proofs.Never.recordsFollowTheVault,
    positionsGrowOnlyWithConsent := Proofs.Growth.positionsGrowOnlyWithConsent,
    lendsOnlyUpToTheLimit := Proofs.Lend.lendsOnlyUpToTheLimit,
    pricesMoveOnlyInAPriceUpdate := Proofs.Lend.pricesMoveOnlyInAPriceUpdate,
    onlyItsKeyLetsIn := Proofs.ClosedDex.onlyItsKeyLetsIn,
    closedForGood := Proofs.ClosedDex.closedForGood,
    everybodyWasLetIn := Proofs.ClosedDex.everybodyWasLetIn,
    everyPositionIsOfSomebodyLetIn := Proofs.ClosedDex.everyPositionIsOfSomebodyLetIn,
    staysSane := Proofs.Never.staysSane,
    nobodyTakesWhatIsCovered := Proofs.Covered.nobodyTakesWhatIsCovered,
    everyGainBecomesCash := Proofs.CrossMarginFull.everyGainBecomesCash,
    untouched := Proofs.Untouch.untouched_holds,
    paysOnlyItsOwn := Proofs.Pays.paysOnlyItsOwn_holds,
    bufferPaysOnlyPriceRisk := Proofs.Buffer.bufferPaysOnlyPriceRisk_holds,
    lentInsuranceComesBack := Proofs.Lent.lentInsuranceComesBack_holds,
    lockStaysWithUnits := Proofs.Lock.lockStaysWithUnits_holds,
    marginCoversMoves := Proofs.Margin.marginCoversMoves,
    insuranceFallsOnlyByItsKey := Proofs.Insurers.insuranceFallsOnlyByItsKey_holds,
    settledInTimeLosesInFull := Proofs.InTime.settledInTimeLosesInFull }

private theorem path_snoc {R : Chain → TxEntry → Chain → Prop} {c₀ c c' c'' : Chain} {es : List TxEntry}
    {e : TxEntry} (path : HistoryPath R c₀ es c) (step : R c e c') (last : HistoryPath R c' [] c'') :
    HistoryPath R c₀ (es ++ [e]) c'' := by
  induction path with
  | nil => exact .entry step last
  | entry first _ ih => exact .entry first (ih step)
  | reap _ ih => exact .reap (ih step)
  | time slot accts _ ih => exact .time slot accts (ih step)

/-- One instruction of its own, run by the checked ELF on a chain that the program can be in, is a step of a history of
`Core.program` (`EntryStep`, then the end of the transaction) and leaves a chain that the program can be in. So every
sentence of `Never` and `Headline` speaks of it. `live` says that no account without lamports is left over from
before the transaction, as on a real chain. -/
theorem certified_core_chain_step_history {lowerPriv : Input → Ptr → Prop} {dep : Deployment} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {sPost : SvmState} (reached : Reached Core.program dep c) (live : LiveChain c)
    (atInput : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x
      (serializeTxWithCpiSp c metas signers ix dep.progId cpi initSp))
    (stack : StackSpAccAgreement Core.program ACC_MEM_LO (serializeTxWithCpi c metas signers ix dep.progId cpi)
      (serializeTxWithCpiSp c metas signers ix dep.progId cpi initSp))
    (policy : CpiPolicyNested dep.progId cpi)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (ok : Core.program ACC_MEM_LO (serializeTxWithCpi c metas signers ix dep.progId cpi) = .ok () sPost)
    (fit : CommitSlotsInAccMem c metas signers sPost) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      let cZ := commitTx c metas signers (machineSvmState z)
      EntryStep dep c (.ours metas signers ix sPost.cpiCalls) (commitIx c metas signers sPost) ∧
        cZ = reapZeroLamportAccounts (commitIx c metas signers sPost) ∧
        Reached Core.program dep cZ ∧ HistorySentences := by
  obtain ⟨sPostSp, runSp, same⟩ := stack sPost ok
  obtain ⟨a, z, hBytes, hSize, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (atInput ▸ runSp)
  refine ⟨a, z, ⟨hBytes, hSize, hSha, hBind, hHalts, hRc, hFault, hDet⟩, ?_⟩
  intro cZ
  have committed : cZ = commitTx c metas signers sPost := (hMem.trans same).commitTx_eq fit
  have step : EntryStep dep c (.ours metas signers ix sPost.cpiCalls) (commitIx c metas signers sPost) := by
    refine EntryStep.ours (cpi := cpi) (linked := (serializeTxWithCpi c metas signers ix dep.progId cpi).linkedCalleeProgs)
      (returns := (serializeTxWithCpi c metas signers ix dep.progId cpi).cpiReturnDataHandler)
      policy signed bounds unlinked_nil ?_ rfl
    rw [reached.1]
    exact ok
  have reaped : cZ = reapZeroLamportAccounts (commitIx c metas signers sPost) := by
    rw [reapZeroLamportAccounts_commitIx_eq_commitTx c metas signers sPost live]
    exact committed
  have now : Reached Core.program dep cZ := by
    obtain ⟨program, notSystem, c₀, history, fresh, path⟩ := reached
    have last : HistoryPath (EntryStep dep) (commitIx c metas signers sPost) [] cZ := by
      refine .reap ?_
      rw [← reaped]
      exact .nil _
    exact ⟨program, notSystem, c₀, _, fresh, path_snoc path step last⟩
  exact ⟨step, reaped, now, historySentences⟩

/-- A call with no instruction data is refused by the checked ELF. -/
theorem certified_core_empty_ix_rejects {lowerPriv : Input → Ptr → Prop} {t : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (parsed : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) t) (empty : ¬ 1 ≤ ix.len.toNat) :
    CheckedCursorMachineOutcome art x Err.invalidInstructionData t ∧ Err.invalidInstructionData ≠ 0 := by
  have short : ¬ ix.len >= 1 := fun h => empty (UInt64.le_iff_toNat_le.mp h)
  have refused : Core.program x.ptr s = .err Err.invalidInstructionData t := by
    change dispatchRows Core.rows Err.invalidInstructionData x.ptr s = _
    unfold dispatchRows
    simp [bind, SolanaM.bind, parsed, SolanaM.require, short, SolanaM.fail]
  have := checked_cursor_refines_dispatch_err art obs refused
  simpa [Err.invalidInstructionData] using this

end Percolator.Verify.TypedCertifiedCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
