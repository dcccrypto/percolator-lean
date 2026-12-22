import Percolator.Matchers.Proofs.OracleAmmMatcherNVKit

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherNV

Concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) paired 1-to-1 with all 4
universal security promises for `Percolator.OracleAmmMatcher`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.AccountView (dataPtr)
open Percolator Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Abi

private def aInitAcctsNV : List ChainAcct :=
  [mkFreshAmmCtx, mkAmmPflAcct, mkAmmPercProgAcct,
   mkAmmFeedAcct 1_000_000 0 10, mkAmmMktAcct, mkAmmAdpAcct]

private def aInitChainNV : Chain := WitnessAuto.mkChain 10 aInitAcctsNV

private def aInitIxNV : ByteArray := initAmmIx 50

private def aInitS0NV : SvmState := serializeTx aInitChainNV aInitMetas [aCtxKey] aInitIxNV aPid

private def stepIsOk {α : Type} : SvmStep α → Bool
  | .ok _ _ => true
  | .err _ _ => false

private theorem aInitB : AgaveTxBounds aInitChainNV aInitMetas [aCtxKey] aInitIxNV := by
  refine mkABounds (by decide) ?_ (by decide +kernel)
  intro m hm
  simp only [aInitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def aInitD : Ptr := dataPtr (ACC_MEM_LO + 8)
private def aInitIxPtr : Ptr :=
  afterAccsPtr ACC_MEM_LO (txAccSpecs aInitChainNV aInitMetas [aCtxKey]) + 8
private def aInitPercKey : Ptr :=
  AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs aInitChainNV aInitMetas [aCtxKey]) 2)
private def aInitFeed0 : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs aInitChainNV aInitMetas [aCtxKey]) 3

private def aInitPreCheckOf (step : SvmStep (Ptr × Ptr × Ptr × Ptr × UInt64)) : Bool :=
  match step with
  | .ok r _ =>
    r.1 == aInitD && r.2.1 == aInitIxPtr && r.2.2.1 == aInitPercKey &&
      r.2.2.2.1 == aInitFeed0 && r.2.2.2.2 == 1
  | .err _ _ => false

private def aInitMidFlatOf (step : SvmStep (Ptr × Ptr × Ptr × Ptr × UInt64)) : SvmState :=
  match step with
  | .ok _ s => flattenMem aInitS0NV aInitD s
  | .err _ s => s

private theorem aInitPreOk : aInitPreCheckOf (aInitFastPre ACC_MEM_LO aInitS0NV) = true := by
  decide +kernel

private theorem aInitLoopOk :
    stepIsOk (initAmmMarketsLoop aInitD aInitIxPtr aInitPercKey aInitFeed0 0 1
      (aInitMidFlatOf (aInitFastPre ACC_MEM_LO aInitS0NV))) = true := by
  decide +kernel

private theorem aInitFastOk_of (m : SolanaM (Ptr × Ptr × Ptr × Ptr × UInt64)) (s : SvmState)
    (hP : aInitPreCheckOf (m s) = true)
    (hL : stepIsOk (initAmmMarketsLoop aInitD aInitIxPtr aInitPercKey aInitFeed0 0 1
      (aInitMidFlatOf (m s))) = true) :
    stepIsOk ((m >>= aInitFastPost aInitS0NV) s) = true := by
  simp only [Bind.bind, SolanaM.bind]
  generalize m s = step at hP hL ⊢
  cases step with
  | err e s' => cases hP
  | ok r s' =>
    simp only [aInitPreCheckOf, Bool.and_eq_true, beq_iff_eq] at hP
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hP
    simp only [aInitFastPost, aInitMidFlatOf] at hL ⊢
    rw [h1, h2, h3, h4, h5]
    exact hL

private theorem aInitFastOk :
    stepIsOk (handleInitOracleAmmFast aInitS0NV ACC_MEM_LO aInitS0NV) = true :=
  aInitFastOk_of (aInitFastPre ACC_MEM_LO) aInitS0NV aInitPreOk aInitLoopOk

private theorem exists_ok_of_stepIsOk {step : SvmStep Unit} (h : stepIsOk step = true) :
    ∃ post, step = .ok () post := by
  cases step with
  | err _ _ => cases h
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩

private theorem aInitNd0Spec :
    ((txAccSpecs aInitChainNV aInitMetas [aCtxKey])[0]'(by
      rw [txAccSpecs_length]
      decide)).isDup = false := by
  unfold txAccSpecs aInitMetas txAccSpecsAux
  rfl

private theorem aInitAcct0Data :
    ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).acct 0).data =
      mkFreshAmmCtx.data := by
  have hFind : aInitChainNV.acctOrEmpty aCtxKey = mkFreshAmmCtx := by
    unfold aInitChainNV aInitAcctsNV WitnessAuto.mkChain Chain.acctOrEmpty
    have hK : (mkFreshAmmCtx.key == aCtxKey) = true := by decide
    simp only [List.find?_cons, hK]
  exact congrArg ChainAcct.data hFind

private theorem aInitAcct0Size :
    ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).acct 0).data.size = 1856 := by
  rw [aInitAcct0Data]
  change (List.replicate AmmOff.size.toNat 0).length = 1856
  rw [List.length_replicate]
  rfl

private theorem aInitD0 :
    (mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).dataPtr 0 =
      dataPtr (ACC_MEM_LO + 8) := rfl

private theorem aInitAcct0Val (k : Nat) (hk : k < 1856) :
    byteArrayRead ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).acct 0).data k = 0 := by
  rw [aInitAcct0Data]
  exact byteArrayRead_replicate_zero AmmOff.size.toNat k hk

private theorem aInitAcct0Read (k : Nat)
    (hk : k < ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).acct 0).data.size) :
    aInitS0NV.mem ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).dataPtr 0 +
      UInt64.ofNat k) =
      byteArrayRead ((mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)).acct 0).data k :=
  sPre_readU8_data (mkBundle1 aInitB (by decide) aInitNd0Spec (pid := aPid)) (i := 0) rfl hk

private theorem aInitZero :
    ∀ x : Ptr, inSpanNat (dataPtr (ACC_MEM_LO + 8)) 1856 x → aInitS0NV.mem x = 0 := by
  intro x hx
  obtain ⟨hxLo, hxHi⟩ := hx
  have hA : (dataPtr (ACC_MEM_LO + 8)).toNat = ACC_MEM_LO.toNat + 8 + 88 := by decide
  have hLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  let k := x.toNat - (dataPtr (ACC_MEM_LO + 8)).toNat
  have hk : k < 1856 := by omega
  have hXEq : x = dataPtr (ACC_MEM_LO + 8) + UInt64.ofNat k := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [hXEq, ← aInitD0]
  exact (aInitAcct0Read k (aInitAcct0Size ▸ hk)).trans (aInitAcct0Val k hk)

theorem oracleAmmInitPinsPortfolioMarketsAndFrameNV_proved :
    OracleAmmInitPinsPortfolioMarketsAndFrameNV := by
  have hB := aInitB
  have hL : Live aInitChainNV aInitMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [aInitAcctsNV, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hPos : 0 < aInitIxNV.size := by decide +kernel
  have hOp : byteArrayRead aInitIxNV 0 = 0 := by decide +kernel
  have hOk : oracleAmmOk aInitChainNV aPid aInitMetas [aCtxKey] aInitIxNV = true := by
    apply exec_ok_iff_dispatch.mpr
    rw [oracleAmm_dispatch_eq hB hPos, hOp]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hParse := parseIxOnly_of_bounds hB (pid := aPid)
    have hEq := handleInitOracleAmm_eq_fast (input := ACC_MEM_LO) (ctx := ACC_MEM_LO + 8)
      (s := aInitS0NV) (by decide) (by decide) (by
        show 41 ≤ STACK_MEM_HI.toNat
        decide) (by
        show STACK_MEM_HI - 40 ≠ 0
        decide) (by
        show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
        decide) aInitZero
      (fun r s' hP => by
        cases hParse.symm.trans hP
        exact ⟨rfl, rfl⟩)
    change ∃ post, handleInitOracleAmm ACC_MEM_LO aInitS0NV = .ok () post
    rw [hEq]
    exact exists_ok_of_stepIsOk aInitFastOk
  exact ⟨aInitChainNV, aPid, aInitMetas, [aCtxKey], aInitIxNV, hB, hL, hPos, hOp, hOk⟩

theorem oracleAmmExitControlAuthCooldownAndFrameNV_proved :
    OracleAmmExitControlAuthCooldownAndFrameNV := by
  let c3 := WitnessAuto.mkChain 10 [mkInitAmmCtx 0 50 0 0, mkAmmPflAcct]
  let c4 := WitnessAuto.mkChain 20 [mkInitAmmCtx 0 50 10 60, mkAmmPflAcct]
  let ix3 : ByteArray := ⟨#[3]⟩
  let ix4 : ByteArray := ⟨#[4]⟩
  have hB3 : AgaveTxBounds c3 aExitMetas [aOwnerKey] ix3 := by
    refine mkABounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [aExitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hB4 : AgaveTxBounds c4 aExitMetas [aOwnerKey] ix4 := by
    refine mkABounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [aExitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hL3 : Live c3 aExitMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · decide
    · decide
  have hL4 : Live c4 aExitMetas := by
    refine live_of_lamports_pos ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · decide
    · decide
  exact ⟨c3, c4, aPid, aExitMetas, [aOwnerKey], ix3, ix4,
    hB3, hL3, by decide, by decide, by decide +kernel,
    hB4, hL4, by decide, by decide, by decide +kernel⟩

theorem oracleAmmRejectsBadAuthOrInvalidOpNV_of_reject
    (hRej : OracleAmmRejectsBadAuthOrInvalidOp) :
    OracleAmmRejectsBadAuthOrInvalidOpNV := by
  let c := WitnessAuto.mkChain 10 [mkInitAmmCtx 0 50 0 0, mkAmmPflAcct]
  let ix : ByteArray := ⟨#[3]⟩
  have hBGood : AgaveTxBounds c aExitMetas [aOwnerKey] ix := by
    refine mkABounds (by decide) ?_ (by decide +kernel)
    intro m hm
    simp only [aExitMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hBBad : AgaveTxBounds c aExitMetas [] ix := ⟨hBGood.1, hBGood.2.1, by decide +kernel⟩
  have hBad := hRej c aPid aExitMetas [] ix hBBad (by decide)
    (Or.inr (Or.inr (Or.inl ⟨by decide, fun ctx lpPfl lpOwner rest hEq => by
      cases hEq
      exact Or.inl (by simp)⟩)))
  exact ⟨c, aPid, ⟨aCtxKey, true⟩, ⟨aPflKey, false⟩, ⟨aOwnerKey, false⟩, [], [aOwnerKey], ix, ix,
    hBGood, hBBad, by decide, by decide, by decide, by decide, by decide +kernel, hBad.1, hBad.2⟩

end Percolator.Matchers.Proofs
