import Percolator.Oracles.Proofs.OracleAdapterInit
import Percolator.Oracles.Proofs.OracleAdapterCrankPost
import Percolator.Oracles.Proofs.OraclesPythNV
import Percolator.Oracles.Abi.OracleAdapter

/-!
# Percolator.Oracles.Proofs.OracleAdapterNV

Concrete 1-to-1 non-vacuity witnesses (`*NV`) for all 5 `OracleAdapter` promises
(using `decide +kernel` + universal promises), plus `oracleAdapter_complete` and
strict namespace hygiene/axiom verification.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit Percolator.Oracles.Abi

private theorem step_ok_of_succeeded {st : SvmStep Unit}
    (h : Contract.succeeded st = true) : ∃ post, st = .ok () post := by
  cases st with
  | ok a post =>
    cases a
    exact ⟨post, rfl⟩
  | err _ _ => simp [Contract.succeeded] at h

private theorem oaInitBoundsSigned :
    AgaveTxBounds oaInitChain oaInitMetas [oaAdpKey] oaInitIxHappy := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [oaInitMetas, initAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem oaInitBoundsUnsigned :
    AgaveTxBounds oaInitChain oaInitMetas [] oaInitIxHappy := by
  refine ⟨by decide, ?_, by decide +kernel⟩
  intro m hm
  simp only [oaInitMetas, initAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem oaInitLive : AdapterLive oaInitChain oaInitMetas := by
  intro k hW a hA
  simp only [oaInitMetas, initAdapterMetas, metaIsWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hW
  subst hW
  have h1 : a.lamports = 1 := by
    have hEq : oaInitChain.accts oaAdpKey = some mkFreshAdapterAcct := rfl
    rw [hEq] at hA
    cases hA
    rfl
  rw [h1]
  decide

private theorem oaInit_ok :
    adapterOk oaInitChain oaPid oaInitMetas [oaAdpKey] oaInitIxHappy = true := by
  decide +kernel

theorem adapterInitAuthAndPinNV_proved : AdapterInitAuthAndPinNV := by
  obtain ⟨adp, admin, percProg, mkt, feed, rest, a', hMs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAccts, hMag, _, _, hMkt, hFeed, _⟩ :=
    adapterInitAuthAndPin_proved oaInitChain oaPid oaInitMetas [oaAdpKey] oaInitIxHappy
      oaInitBoundsSigned oaInitLive (by decide) rfl oaInit_ok
  simp only [oaInitMetas, initAdapterMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  exact ⟨oaInitChain, oaPid, oaAdpKey, oaAdminKey, oaPercKey, oaMktKey, oaFeedKey, a',
    oaInitBoundsSigned, oaInitLive, by decide, rfl, by decide +kernel,
    oaInit_ok, hAccts, hMag, hMkt, hFeed⟩

theorem adapterInitRejectsBadAuthOrParamsNV_proved : AdapterInitRejectsBadAuthOrParamsNV := by
  have ⟨hFalse, hAccts⟩ := adapterInitRejectsBadAuthOrParams_proved oaInitChain oaPid
    ⟨oaAdpKey, true⟩ ⟨oaAdminKey, false⟩ ⟨oaPercKey, false⟩ ⟨oaMktKey, false⟩ ⟨oaFeedKey, false⟩
    [] [] oaInitIxHappy oaInitBoundsUnsigned (by decide) rfl (Or.inl (by simp))
  exact ⟨oaInitChain, oaPid, oaAdpKey, oaAdminKey, oaPercKey, oaMktKey, oaFeedKey,
    oaInitBoundsUnsigned, oaInitBoundsSigned, by decide, rfl, hFalse, hAccts, oaInit_ok⟩

private def oaCrankGoodChain : Chain := oaCrankChain 200 150 100_000 0 0
private def oaCrankStaleChain : Chain := oaCrankChain 300 150 100_000 0 0

private theorem oaCrankGoodBounds (ix : ByteArray) (hSz : ix.size ≤ 1) :
    AgaveTxBounds oaCrankGoodChain oaCrankMetas [] ix := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [oaCrankMetas, crankAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hTot : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs oaCrankGoodChain oaCrankMetas []) +
        8 + 1 + 32 < 2 ^ 64 := by decide +kernel
    omega

private theorem oaCrankStaleBounds :
    AgaveTxBounds oaCrankStaleChain oaCrankMetas [] crankAdapterIx := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [oaCrankMetas, crankAdapterMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · decide +kernel

private theorem oaCrankGood_ok :
    ∃ post, adapterDispatchWith oaCrankGoodChain oaPid oaCrankMetas [] crankAdapterIx
      acceptOracleCpi = .ok () post :=
  step_ok_of_succeeded
    (st := adapterDispatchWith oaCrankGoodChain oaPid oaCrankMetas [] crankAdapterIx acceptOracleCpi)
    (by decide +kernel)

theorem adapterCrankGuardAndClampNV_proved : AdapterCrankGuardAndClampNV := by
  obtain ⟨post, hOk⟩ := oaCrankGood_ok
  exact ⟨oaCrankGoodChain, oaPid, oaAdpKey, oaMktKey, oaFeedKey, oaOracPda, oaPercKey,
    acceptOracleCpi, post, oaCrankGoodBounds crankAdapterIx (by decide), by decide, rfl,
    by decide +kernel, by decide +kernel, hOk⟩

theorem adapterCrankRejectsStaleOrBadFeedNV_proved : AdapterCrankRejectsStaleOrBadFeedNV := by
  obtain ⟨post, hGood⟩ := oaCrankGood_ok
  have hStale : (readAdapter (oaCrankStaleChain.acctOrEmpty oaAdpKey).data).maxFeedAge <
      oaCrankStaleChain.slot - (readCustomFeed (oaCrankStaleChain.acctOrEmpty oaFeedKey).data).publishSlot := by
    decide +kernel
  have hFresh : oaCrankGoodChain.slot -
      (readCustomFeed (oaCrankGoodChain.acctOrEmpty oaFeedKey).data).publishSlot ≤
      (readAdapter (oaCrankGoodChain.acctOrEmpty oaAdpKey).data).maxFeedAge := by
    decide +kernel
  have hBad : (readAdapter (oaCrankStaleChain.acctOrEmpty oaAdpKey).data).feedType = FEED_CUSTOM ∧
      ((readAdapter (oaCrankStaleChain.acctOrEmpty oaAdpKey).data).flags &&& FLAG_HYBRID_AH) = 0 := by
    decide +kernel
  obtain ⟨⟨e, t, hErr, hTr⟩, hFalse, hAccts⟩ :=
    adapterCrankRejectsStaleOrBadFeed_proved oaCrankStaleChain oaPid
      ⟨oaAdpKey, true⟩ ⟨oaMktKey, true⟩ ⟨oaFeedKey, false⟩ ⟨oaOracPda, false⟩ ⟨oaPercKey, false⟩
      [] [] crankAdapterIx acceptOracleCpi oaCrankStaleBounds (by decide) rfl
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hBad.1, hBad.2, Or.inr (Or.inl hStale)⟩)))))
  exact ⟨oaCrankStaleChain, oaCrankGoodChain, oaPid, oaAdpKey, oaMktKey, oaFeedKey, oaOracPda,
    oaPercKey, acceptOracleCpi, e, t, post, oaCrankStaleBounds,
    oaCrankGoodBounds crankAdapterIx (by decide), by decide, rfl,
    hBad.1, hBad.2, hStale, hFresh, hErr, hTr, hFalse, hAccts, hGood⟩

theorem adapterUnknownOpRejectsNV_proved : AdapterUnknownOpRejectsNV := by
  obtain ⟨post, hGood⟩ := oaCrankGood_ok
  let ixBad : ByteArray := ⟨#[2]⟩
  obtain ⟨⟨e, t, hErr, hTr⟩, hFalse, hAccts⟩ :=
    adapterUnknownOpRejects_proved oaCrankGoodChain oaPid oaCrankMetas [] ixBad acceptOracleCpi
      (oaCrankGoodBounds ixBad (by decide)) (Or.inr (by decide))
  exact ⟨oaCrankGoodChain, oaPid, oaCrankMetas, ixBad, crankAdapterIx, acceptOracleCpi,
    e, t, post, oaCrankGoodBounds ixBad (by decide),
    oaCrankGoodBounds crankAdapterIx (by decide), by decide, by decide,
    hErr, hTr, hFalse, hAccts, hGood⟩

/-- Complete Half 1 `OracleAdapter` master bundle: all 5 universal promises + all 5 paired `*NV` witnesses. -/
theorem oracleAdapter_complete : OracleAdapterPromises := by
  unfold OracleAdapterPromises
  exact ⟨adapterInitAuthAndPin_proved,
    adapterInitRejectsBadAuthOrParams_proved,
    adapterCrankGuardAndClamp_proved,
    adapterCrankRejectsStaleOrBadFeed_proved,
    adapterUnknownOpRejects_proved,
    adapterInitAuthAndPinNV_proved,
    adapterInitRejectsBadAuthOrParamsNV_proved,
    adapterCrankGuardAndClampNV_proved,
    adapterCrankRejectsStaleOrBadFeedNV_proved,
    adapterCrankPythLoadedNV_proved,
    adapterCrankHybridNV_proved,
    adapterUnknownOpRejectsNV_proved⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.")

end Percolator.Oracles.Proofs
