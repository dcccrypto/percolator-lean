import Percolator.Oracles.Audit.OraclesAll
import Percolator.Oracles.Proofs.OracleAdapterNV
import Percolator.Oracles.Proofs.EwmaOracleInit
import Percolator.Oracles.Proofs.EwmaOracleCrankPost
import Percolator.Oracles.Proofs.EwmaOracleSettle
import Percolator.Oracles.Proofs.EwmaPythNV
import Percolator.Oracles.Abi.EwmaOracle

/-!
# Percolator.Oracles.Proofs.EwmaOracleNV

Concrete 1-to-1 non-vacuity witnesses (`*NV`) for all 7 `EwmaOracle` promises
(using `decide +kernel` + universal promises), plus `ewmaOracle_complete`,
combined `oracles_all_complete`, and strict namespace hygiene/axiom verification.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.Decl
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit Percolator.Oracles.Abi

private theorem ewo_step_ok_of_succeeded {st : SvmStep Unit}
    (h : Contract.succeeded st = true) : ∃ post, st = .ok () post := by
  cases st with
  | ok a post =>
    cases a
    exact ⟨post, rfl⟩
  | err _ _ => simp [Contract.succeeded] at h

private theorem ewoInitBoundsSigned :
    AgaveTxBounds ewoInitChain ewoInitMetas [ewoCfgKey] ewoInitIxHappy := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoInitMetas, initEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoInitBoundsUnsigned :
    AgaveTxBounds ewoInitChain ewoInitMetas [] ewoInitIxHappy := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoInitMetas, initEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoInitLive : EwmaLive ewoInitChain ewoInitMetas := by
  intro k hW a hA
  simp only [ewoInitMetas, initEwmaMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hW
  subst hW
  have h1 : a.lamports = 1 := by
    have hEq : ewoInitChain.accts ewoCfgKey = some mkFreshEwmaAcct := rfl
    rw [hEq] at hA
    cases hA
    rfl
  rw [h1]
  decide

private theorem ewoInit_ok :
    ewmaOk ewoInitChain ewoPid ewoInitMetas [ewoCfgKey] ewoInitIxHappy = true := by
  decide +kernel

private def ewoInitIxPinned : ByteArray :=
  let fid1 : Pubkey := ⟨0xB1C2D3E4F5061728, 0x8877665544332211, 3, 4⟩
  let fid2 : Pubkey := ⟨0x1122334455667788, 0xAABBCCDDEEFF0011, 5, 6⟩
  patchFieldList 136
    [ (0,   [0, ewoPdaBump, MODE_TERMINAL, FEED_CUSTOM, FEED_CUSTOM])
    , (5,   Abi.u16ToLeBytes 500)
    , (8,   u64ToLeBytes 100)
    , (16,  u64ToLeBytes 500)
    , (24,  u64ToLeBytes 100_000)
    , (32,  u64ToLeBytes 500)
    , (40,  u64ToLeBytes 10_000)
    , (48,  u64ToLeBytes 500_000)
    , (56,  u64ToLeBytes 100)
    , (64,  u64ToLeBytes 500)
    , (72,  pubkeyToBytes fid1)
    , (104, pubkeyToBytes fid2) ]

private theorem ewoInitBoundsSignedPinned :
    AgaveTxBounds ewoInitChain ewoInitMetas [ewoCfgKey] ewoInitIxPinned := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoInitMetas, initEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoInitPinned_ok :
    ewmaOk ewoInitChain ewoPid ewoInitMetas [ewoCfgKey] ewoInitIxPinned = true := by
  decide +kernel

theorem ewmaInitAuthAndBudgetNV_proved : EwmaInitAuthAndBudgetNV := by
  obtain ⟨cfg, ewoPda, percProg, mkt, liveFeed, rest, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hAccts, hMag, hSt, _, _, _, _, hFl, _, _, hMkt, _, _, hLFid,
    _, _, hSFid, _⟩ :=
    ewmaInitAuthAndBudget_proved ewoInitChain ewoPid ewoInitMetas [ewoCfgKey] ewoInitIxPinned
      ewoInitBoundsSignedPinned ewoInitLive (by decide +kernel) (by decide +kernel) ewoInitPinned_ok
  simp only [ewoInitMetas, initEwmaMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hFlEq : (readEwma a'.data).flags = (FLAG_PIN_LIVE_FID ||| FLAG_PIN_SETTLE_FID) := by
    rw [hFl]
    decide +kernel
  have hLFidNe : (readEwma a'.data).liveFeedId ≠ Pubkey.zero := by
    rw [hLFid]
    decide +kernel
  have hSFidNe : (readEwma a'.data).settleFeedId ≠ Pubkey.zero := by
    rw [hSFid]
    decide +kernel
  exact ⟨ewoInitChain, ewoPid, ewoCfgKey, ewoPdaKey, ewoPercKey, ewoMktKey, ewoLiveKey,
    ewoInitIxPinned, a', ewoInitBoundsSignedPinned, ewoInitLive, by decide +kernel,
    by decide +kernel, by decide +kernel, ewoInitPinned_ok, hAccts, hMag, hSt, hMkt,
    hFlEq, hLFidNe, hSFidNe⟩

theorem ewmaInitRejectsBadAuthOrBudgetNV_proved : EwmaInitRejectsBadAuthOrBudgetNV := by
  have ⟨hFalse, hAccts⟩ := ewmaInitRejectsBadAuthOrBudget_proved ewoInitChain ewoPid
    ⟨ewoCfgKey, true⟩ ⟨ewoPdaKey, false⟩ ⟨ewoPercKey, false⟩ ⟨ewoMktKey, false⟩
    ⟨ewoLiveKey, false⟩ [] [] ewoInitIxHappy ewoInitBoundsUnsigned (by decide) rfl
    (Or.inl (by simp))
  exact ⟨ewoInitChain, ewoPid, ewoCfgKey, ewoPdaKey, ewoPercKey, ewoMktKey, ewoLiveKey,
    ewoInitIxHappy, ewoInitBoundsUnsigned, ewoInitBoundsSigned, by decide, rfl,
    hFalse, hAccts, ewoInit_ok⟩

private def ewoCrankLiveChain : Chain :=
  ewoCrankChain 200 0 MODE_TERMINAL 500 0 100_000 100_500

private def ewoCrankTermChain : Chain :=
  ewoCrankChain 600 2 MODE_TERMINAL 500 105_000 105_000 105_000

private theorem ewoCrankLiveBounds (ix : ByteArray) (hSz : ix.size ≤ 1) :
    AgaveTxBounds ewoCrankLiveChain ewoCrankMetas [] ix := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hTot : ACC_MEM_LO.toNat + 8 +
        totalAccsBytes (txAccSpecs ewoCrankLiveChain ewoCrankMetas []) + 8 + 1 + 32 < 2 ^ 64 := by
      decide +kernel
    omega

private theorem ewoCrankTermBounds :
    AgaveTxBounds ewoCrankTermChain ewoCrankMetas [] ewoCrankIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoCrankMetas, crankEwmaMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoCrankLive_ok :
    ∃ post, ewmaDispatchWith ewoCrankLiveChain ewoPid ewoCrankMetas [] ewoCrankIx
      acceptOracleCpi = .ok () post :=
  ewo_step_ok_of_succeeded
    (st := ewmaDispatchWith ewoCrankLiveChain ewoPid ewoCrankMetas [] ewoCrankIx acceptOracleCpi)
    (by decide +kernel)

theorem ewmaCrankGuardAndBoundsNV_proved : EwmaCrankGuardAndBoundsNV := by
  obtain ⟨post, hOk⟩ := ewoCrankLive_ok
  exact ⟨ewoCrankLiveChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPdaKey, ewoPercKey,
    acceptOracleCpi, post, ewoCrankLiveBounds ewoCrankIx (by decide), by decide, rfl,
    by decide +kernel, hOk⟩

theorem ewmaCrankRejectsTerminatedOrSpoofedNV_proved : EwmaCrankRejectsTerminatedOrSpoofedNV := by
  obtain ⟨post, hLiveOk⟩ := ewoCrankLive_ok
  have hTermSt : (readEwma (ewoCrankTermChain.acctOrEmpty ewoCfgKey).data).state =
      STATE_TERMINATED := by decide +kernel
  have hLiveSt : (readEwma (ewoCrankLiveChain.acctOrEmpty ewoCfgKey).data).state =
      STATE_LIVE := by decide +kernel
  obtain ⟨⟨e, t, hErr, hTr⟩, hFalse, hAccts⟩ :=
    ewmaCrankRejectsTerminatedOrSpoofed_proved ewoCrankTermChain ewoPid
      ⟨ewoCfgKey, true⟩ ⟨ewoMktKey, true⟩ ⟨ewoLiveKey, false⟩ ⟨ewoPdaKey, false⟩
      ⟨ewoPercKey, false⟩ [] [] ewoCrankIx acceptOracleCpi ewoCrankTermBounds (by decide) rfl
      (Or.inl ⟨by rw [hTermSt]
                  decide,
               by rw [hTermSt]
                  decide⟩)
  exact ⟨ewoCrankTermChain, ewoCrankLiveChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey,
    ewoPdaKey, ewoPercKey, acceptOracleCpi, e, t, post, ewoCrankTermBounds,
    ewoCrankLiveBounds ewoCrankIx (by decide), by decide, rfl, hTermSt, hLiveSt,
    hErr, hTr, hFalse, hAccts, hLiveOk⟩

private def ewoSettleTermChain : Chain :=
  ewoSettleChain 220 STATE_LIVE MODE_TERMINAL 200 110_000 210

private def ewoSettleAhChain : Chain :=
  ewoSettleChain 220 STATE_LIVE MODE_AFTER_HOURS 200 110_000 210

private theorem ewoSettleTermBounds :
    AgaveTxBounds ewoSettleTermChain ewoSettleMetas [] ewoSettleIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoSettleMetas, triggerSettleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettleAhBounds :
    AgaveTxBounds ewoSettleAhChain ewoSettleMetas [] ewoSettleIx := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [ewoSettleMetas, triggerSettleMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem ewoSettleTermLive : EwmaLive ewoSettleTermChain ewoSettleMetas := by
  intro k hW a hA
  simp only [ewoSettleMetas, triggerSettleMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hW
  subst hW
  have h1 : a.lamports = 1 := by
    have hEq : ewoSettleTermChain.accts ewoCfgKey =
        some (mkInitEwmaAcct STATE_LIVE MODE_TERMINAL 200 0 100 500 100 500 10_000 500_000 100_000) := rfl
    rw [hEq] at hA
    cases hA
    rfl
  rw [h1]
  decide

private theorem ewoSettleTerm_ok :
    ewmaOk ewoSettleTermChain ewoPid ewoSettleMetas [] ewoSettleIx = true := by
  decide +kernel

theorem ewmaTriggerSettleMonotonicAndFrameNV_proved : EwmaTriggerSettleMonotonicAndFrameNV := by
  obtain ⟨cfg, mkt, settleFeed, percProg, rest, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAccts, hImm, _, _, _, _, _, _, hCust, _, _⟩ :=
    ewmaTriggerSettleMonotonicAndFrame_proved ewoSettleTermChain ewoPid ewoSettleMetas []
      ewoSettleIx ewoSettleTermBounds ewoSettleTermLive (by decide) rfl ewoSettleTerm_ok
  simp only [ewoSettleMetas, triggerSettleMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hCustK : (readEwma (ewoSettleTermChain.acctOrEmpty ewoCfgKey).data).settleFeedKind =
      FEED_CUSTOM := by decide +kernel
  have hStSettling : (readEwma a'.data).state = STATE_SETTLING := by
    rw [(hCust hCustK).2.2.2]
    decide +kernel
  exact ⟨ewoSettleTermChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey, ewoPercKey, a',
    ewoSettleTermBounds, ewoSettleTermLive, by decide, rfl,
    by decide +kernel, by decide +kernel, ewoSettleTerm_ok, hAccts, hImm, hStSettling⟩

theorem ewmaTriggerSettleRejectsAfterHoursOrPrematureNV_proved :
    EwmaTriggerSettleRejectsAfterHoursOrPrematureNV := by
  have hAhMode : (readEwma (ewoSettleAhChain.acctOrEmpty ewoCfgKey).data).mode =
      MODE_AFTER_HOURS := by decide +kernel
  have hTermMode : (readEwma (ewoSettleTermChain.acctOrEmpty ewoCfgKey).data).mode =
      MODE_TERMINAL := by decide +kernel
  have ⟨hFalse, hAccts⟩ := ewmaTriggerSettleRejectsAfterHoursOrPremature_proved ewoSettleAhChain
    ewoPid ⟨ewoCfgKey, true⟩ ⟨ewoMktKey, false⟩ ⟨ewoLiveKey, false⟩ ⟨ewoPercKey, false⟩
    [] [] ewoSettleIx ewoSettleAhBounds (by decide) rfl
    (Or.inl (by rw [hAhMode]
                decide))
  exact ⟨ewoSettleAhChain, ewoSettleTermChain, ewoPid, ewoCfgKey, ewoMktKey, ewoLiveKey,
    ewoPercKey, ewoSettleAhBounds, ewoSettleTermBounds, by decide, rfl, hAhMode, hTermMode,
    hFalse, hAccts, ewoSettleTerm_ok⟩

theorem ewmaUnknownOpRejectsNV_proved : EwmaUnknownOpRejectsNV := by
  obtain ⟨post, hGood⟩ := ewoCrankLive_ok
  let ixBad : ByteArray := ⟨#[3]⟩
  obtain ⟨⟨e, t, hErr, hTr⟩, hFalse, hAccts⟩ :=
    ewmaUnknownOpRejects_proved ewoCrankLiveChain ewoPid ewoCrankMetas [] ixBad acceptOracleCpi
      (ewoCrankLiveBounds ixBad (by decide)) (Or.inr (by decide))
  exact ⟨ewoCrankLiveChain, ewoPid, ewoCrankMetas, ixBad, ewoCrankIx, acceptOracleCpi,
    e, t, post, ewoCrankLiveBounds ixBad (by decide),
    ewoCrankLiveBounds ewoCrankIx (by decide), by decide, by decide,
    hErr, hTr, hFalse, hAccts, hGood⟩

/-- Complete Half 2 `EwmaOracle` master bundle: all 7 universal promises + 11 `*NV` witnesses. -/
theorem ewmaOracle_complete : EwmaOraclePromises := by
  unfold EwmaOraclePromises
  exact ⟨ewmaInitAuthAndBudget_proved,
    ewmaInitRejectsBadAuthOrBudget_proved,
    ewmaCrankGuardAndBounds_proved,
    ewmaCrankRejectsTerminatedOrSpoofed_proved,
    ewmaTriggerSettleMonotonicAndFrame_proved,
    ewmaTriggerSettleRejectsAfterHoursOrPremature_proved,
    ewmaUnknownOpRejects_proved,
    ewmaInitAuthAndBudgetNV_proved,
    ewmaInitRejectsBadAuthOrBudgetNV_proved,
    ewmaCrankGuardAndBoundsNV_proved,
    ewmaCrankRejectsTerminatedOrSpoofedNV_proved,
    ewmaCrankPythLoadedNV_proved,
    ewmaCrankSettlingNV_proved,
    ewmaCrankAfterHoursNV_proved,
    ewmaTriggerSettleMonotonicAndFrameNV_proved,
    ewmaTriggerSettlePythNV_proved,
    ewmaTriggerSettleRejectsAfterHoursOrPrematureNV_proved,
    ewmaUnknownOpRejectsNV_proved⟩

/-- Combined Phase 6 Companion Oracles master bundle (`OracleAdapter` + `EwmaOracle`). -/
theorem oracles_all_complete : OraclesAllPromises := by
  unfold OraclesAllPromises
  exact ⟨oracleAdapter_complete, ewmaOracle_complete⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.")

end Percolator.Oracles.Proofs
