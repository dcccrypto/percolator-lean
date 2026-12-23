import Percolator.Core.Audit.TradeAndLiq
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.PromiseCoreWindDownFwd

/-!
# Percolator.Core.Proofs.TradeAndLiqHelpers

Shared algebraic, margin-sync, dispatch-routing, and commit-frame helpers
used across the split Op 10 / Op 11 / Op 23 proof leaves.
-/
namespace Percolator.Core.Proofs.TradeHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade

/-! ### 1. Shared Algebraic Helpers (Zero `TypedWorld` Required) -/

theorem slotFit {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) :
    sz.toNat ≤ (b.acct i).data.size := by
  rw [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup ha, hs]
  exact Nat.le_refl _

theorem slotFitPfl {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = PflOff.size.toNat) :
    PortfolioHeader.size.toNat ≤ (b.acct i).data.size :=
  Nat.le_trans (by decide) (slotFit b ha hs)

private theorem dexStep_bucketSum_eq {k : DexOp} {d0 d1 : Dex}
    (hStep : DexStep k d0 d1) (hOk : k = .pnl ∨ k = .loser ∨ k = .fee) :
    dexBucketSum d1 = dexBucketSum d0 := by
  rcases hOk with rfl | rfl | rfl
  · cases hStep with
    | realizePnl fromR fromIns _ hR hI hFit =>
      unfold dexBucketSum
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hI]
      have hR' := UInt64.le_iff_toNat_le.mp hR
      have hI' := UInt64.le_iff_toNat_le.mp hI
      have hAdd1 : (fromR + fromIns).toNat = fromR.toNat + fromIns.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hAdd2 : (d0.totalCapital + (fromR + fromIns)).toNat =
          d0.totalCapital.toNat + (fromR + fromIns).toNat :=
        u64_add_toNat_noWrap (by omega)
      rw [hAdd2, hAdd1]
      omega
  · cases hStep with
    | settleLoser rep toR _ hCap hI hR =>
      unfold dexBucketSum
      dsimp only
      have hAdd0 : (rep + toR).toNat = rep.toNat + toR.toNat :=
        u64_add_toNat_noWrap (by
          have := d0.totalCapital.toNat_lt
          omega)
      have hLe : rep + toR ≤ d0.totalCapital := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd0, u64_add_toNat_noWrap hI, u64_add_toNat_noWrap hR]
      omega
  · cases hStep with
    | chargeFee f _ hCap hRew =>
      unfold dexBucketSum
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ hCap, u64_add_toNat_noWrap hRew]
      have hCap' := UInt64.le_iff_toNat_le.mp hCap
      omega

private theorem dexTrace_bucketSum_eq {ok : DexOp → Prop} {d0 d1 : Dex}
    (h : DexTrace ok d0 d1) (hOk : ∀ k, ok k → k = .pnl ∨ k = .loser ∨ k = .fee) :
    dexBucketSum d1 = dexBucketSum d0 := by
  induction h with
  | refl => rfl
  | snoc _ hSt ih =>
    obtain ⟨k, hk, hStep⟩ := hSt
    exact (dexStep_bucketSum_eq hStep (hOk k hk)).trans ih

theorem dm_to_dexIdentFrozen {ok : DexOp → Prop} {bad buf : Bool}
    {d0 d1 : Dex} {m0 m1 : Market} (h : DM ok bad buf d0 d1 m0 m1) :
    dexIdentFrozen d0 d1 := by
  obtain ⟨h1, h2, h3, h4⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h.dex
  exact ⟨h1, h2, h3, h4⟩

theorem dm_to_dexSolvent {ok : DexOp → Prop} {bad buf : Bool}
    {d0 d1 : Dex} {m0 m1 : Market} (h : DM ok bad buf d0 d1 m0 m1)
    (hOk : ∀ k, ok k → k = .pnl ∨ k = .loser ∨ k = .fee) :
    dexBucketSum d1 = dexBucketSum d0 ∧ (dexSolvent d0 → dexSolvent d1) := by
  have hSum := dexTrace_bucketSum_eq h.dexStep hOk
  have hVb := (dm_to_dexIdentFrozen h).2.2.2
  refine ⟨hSum, fun hSol => ?_⟩
  unfold dexSolvent at hSol ⊢
  change dexBucketSum d1 ≤ d1.vaultBalance.toNat
  change dexBucketSum d0 ≤ d0.vaultBalance.toNat at hSol
  rw [hSum, hVb]
  exact hSol

theorem dm_to_mktRulesFrozen {ok : DexOp → Prop} {bad buf : Bool}
    {d0 d1 : Dex} {m0 m1 : Market} (h : DM ok bad buf d0 d1 m0 m1) :
    mktRulesFrozen m0 m1 := by
  obtain ⟨hMag, hDex, hFrz, _⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h.mkt
  have hAuth : mktAuthKeys m1 = mktAuthKeys m0 := congrArg Prod.fst hFrz
  have hRules : marketRules m1 = marketRules m0 := congrArg Prod.snd hFrz
  obtain ⟨hOA, hIA, hBA, hRR⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa only [mktAuthKeys, Prod.mk.injEq] using hAuth
  exact ⟨hMag, hDex, hOA, hIA, hBA, hRR,
    congrArg MarketRules.marketId hRules,
    congrArg MarketRules.imBps hRules,
    congrArg MarketRules.mmBps hRules,
    congrArg MarketRules.liqFeeBps hRules,
    congrArg MarketRules.tradeFeeBps hRules,
    congrArg MarketRules.maxMoveBps hRules,
    congrArg MarketRules.maxOi hRules,
    congrArg MarketRules.minMm hRules,
    congrArg MarketRules.fundingCfg hRules,
    congrArg MarketRules.maxStaleness hRules,
    congrArg MarketRules.maxFrontBps hRules⟩

private theorem sumActiveLegField_eq_fieldSum (f : Leg → UInt64) (d : ByteArray) :
    sumActiveLegField f d = fieldSum f (fun j => Impl.legAt d j) := by
  have hRange : List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold sumActiveLegField fieldSum legVal
  rw [hRange]
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hStep (acc : Nat) (j : Nat) :
      (if (Impl.legAt d j).active = 0 then acc else acc + (f (Impl.legAt d j)).toNat) =
      acc + (if (Impl.legAt d j).active = 0 then 0 else (f (Impl.legAt d j)).toNat) := by
    split
    · omega
    · omega
  simp only [hStep]
  omega

theorem pflTotalsExact_iff_pflExact (d : ByteArray) :
    pflTotalsExact d ↔ PflExact (PortfolioHeader.readBytes d) (fun j => Impl.legAt d j) := by
  unfold pflTotalsExact PflExact LegFlatZero
  have h8 : MAX_LEGS.toNat = 8 := by decide
  simp only [sumActiveLegField_eq_fieldSum, h8]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun j hj h0 => ?_⟩
    obtain ⟨a, b, c⟩ := h4 j hj h0
    exact ⟨b, c, a⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun j hj h0 => ?_⟩
    obtain ⟨b, c, a⟩ := h4 j hj h0
    exact ⟨a, b, c⟩

theorem coreOk_true_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    coreOk c pid ms sg ix = true ↔
      ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    simp
  | err e post =>
    simp

theorem coreFail_of_no_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (hNo : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd h (hNo post)
  | err e post =>
    exact ⟨by simp [coreOk, Contract.succeeded, h], by simp [runCore, executeChainTxn, h]⟩

private theorem legAt_eq_readBytes_slice (d : ByteArray) (j : Nat) :
    Impl.legAt d j = Leg.readBytes (sliceBytes d (144 + j * 104) Leg.size.toNat) := rfl

private theorem legPtrAt_eq_add_off (p : Ptr) (j : Nat) (hj : j < 8) :
    legPtrAt p (UInt64.ofNat j) = p + UInt64.ofNat (144 + j * 104) := by
  have hjN : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      change j < 2 ^ 64
      omega)]
  change p + (144 : UInt64) + UInt64.ofNat j * (104 : UInt64) = p + UInt64.ofNat (144 + j * 104)
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
    rw [UInt64.toNat_mul, hjN]
    have h104 : (104 : UInt64).toNat = 104 := rfl
    rw [h104, Nat.mod_eq_of_lt (by
      change j * 104 < 2 ^ 64
      omega)]
  have h144 : (144 : UInt64).toNat = 144 := rfl
  rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by
    change 144 + j * 104 < 2 ^ 64
    omega)]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    change 144 + j * 104 < 2 ^ 64
    omega)]

theorem readLegBytes_eq_read_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (nd : b.nonDup i = true)
    (hSpan : SpanValid (b.dataPtr i.val) PflOff.size)
    {a : ChainAcct} (ha : c.accts (b.key i) = some a) (hSz : a.data.size = PflOff.size.toNat)
    (j : Nat) (hj : j < 8) :
    Impl.legAt a.data j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hAc : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have hEnd : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := hSpan.2
  have h1 : PflOff.size.toNat = 976 := by decide
  have h2 : codec.size.toNat = 104 := by decide
  have hPtr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104) (by omega)
  rw [legAt_eq_readBytes_slice, legPtrAt_eq_add_off _ j hj]
  have hLegSpan : SpanValid (b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) codec.size := by
    refine ⟨?_, ?_⟩
    · rw [hPtr]
      have := hSpan.1
      omega
    · rw [hPtr]
      omega
  apply codec.readBytes_eq hLegSpan
  intro k hk
  have hIdx : 144 + j * 104 + k < (b.acct i).data.size := by
    rw [hAc, hSz]
    omega
  rw [byteArrayRead_sliceBytes _ _ _ _ hk]
  have hB := (b.slot_info nd).2.2.2.2.2.2.2.2.2 (144 + j * 104 + k) hIdx
  have hPtrK : b.dataPtr i.val + UInt64.ofNat (144 + j * 104) + UInt64.ofNat k =
      b.dataPtr i.val + UInt64.ofNat (144 + j * 104 + k) := by
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    have hMod1 : (144 + j * 104) % UInt64.size = 144 + j * 104 :=
      Nat.mod_eq_of_lt (by
        have : UInt64.size = 2 ^ 64 := rfl
        omega)
    have hMod2 : k % UInt64.size = k :=
      Nat.mod_eq_of_lt (by
        have : UInt64.size = 2 ^ 64 := rfl
        omega)
    have hMod3 : (144 + j * 104 + k) % UInt64.size = 144 + j * 104 + k :=
      Nat.mod_eq_of_lt (by
        have : UInt64.size = 2 ^ 64 := rfl
        omega)
    rw [hMod1, hMod2, hMod3]
  rw [hPtrK]
  exact (hAc ▸ hB).symm

theorem readLegBytes_eq_read_post {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n}
    (rb : TxCommitFrame.SlotReadback b sPost i)
    {a : ChainAcct} (ha : c.accts (b.key i) = some a) (hSz : a.data.size = PflOff.size.toNat)
    (j : Nat) (hj : j < 8) :
    Impl.legAt ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data j =
      Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hFit : 144 + j * 104 + codec.size.toNat ≤ (b.acct i).data.size := by
    rw [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup ha, hSz]
    have h1 : PflOff.size.toNat = 976 := by decide
    have h2 : codec.size.toNat = 104 := by decide
    omega
  rw [legAt_eq_readBytes_slice, legPtrAt_eq_add_off _ j hj]
  exact rb.readStructAt codec (144 + j * 104) hFit

theorem commitTx_eq_of_inDirtyDataSlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    (hLive : Live c ms)
    (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots dirty))
    {key : Pubkey} (hNotDirty : ∀ i : Fin n, b.nonDup i = true → b.key i = key → i.val ∉ dirty) :
    (commitTx c ms sg sPost).accts key = c.accts key := by
  cases hC : c.accts key with
  | some a =>
    exact (b.commitTx_untouched_of_memStackOr rfl
      (hFrame.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
      hNotDirty (fun h => nomatch hC.symm.trans h) (hLive key)).trans hC
  | none =>
    cases hw : metaIsWritable ms key with
    | false =>
      rw [commitTx_readOnly_eq c ms sg sPost hw, hC]
    | true =>
      have hEx : ∃ m ∈ ms, m.key = key := by
        rcases List.any_eq_true.mp hw with ⟨m, hm, hc⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨m, hm, hc.1⟩
      obtain ⟨j, hj, hkj, hnd⟩ := txAccSpecs_exists_nonDup_of_mem c ms sg hEx
      refine commitTx_slot_reaped_of_mem_agree c ms sg ix pid sPost b.hB hC hw hj hkj hnd ?_
      intro x hxLo hxHi
      have hInfoJ := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      apply hFrame x
      rintro (hLt | ⟨i, _, hndi, hInData⟩)
      · omega
      · have hiLt : i.val < ms.length := Nat.lt_of_lt_of_le i.isLt b.hLen
        have hSpI : ((txAccSpecs c ms sg)[i.val]'(by
            rw [txAccSpecs_length]
            exact hiLt)).isDup = false :=
          b.hNonDup i hndi
        have hInfoI := serializeTx_slot_info c ms sg ix pid b.hB hiLt hSpI
        have hPtrI : b.slotPtr i.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val := rfl
        have hDataI : b.dataPtr i.val = b.slotPtr i.val + 88 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hP88 : (b.slotPtr i.val + 88).toNat = (b.slotPtr i.val).toNat + 88 := by
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by
            have := hInfoI.2.1
            rw [hPtrI]
            change _ < 2 ^ 64
            omega)]
        by_cases hIJ : i.val = j
        · unfold inSpanNat at hInData
          rw [hDataI, hP88, hPtrI, hIJ] at hInData
          omega
        · have hDisj := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB hiLt hj hIJ hSpI hnd (x := x)
          have hInI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val)
              (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size x := by
            have hEqSz : (b.acct i).data.size = (c.acctOrEmpty (ms[i.val]'hiLt).key).data.size := rfl
            unfold inSlotFull
            unfold inSpanNat at hInData ⊢
            rw [hDataI, hP88, hPtrI, hEqSz] at hInData
            exact ⟨by omega, by omega⟩
          have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
              (c.acctOrEmpty (ms[j]'hj).key).data.size x := by
            unfold inSlotFull inSpanNat
            exact ⟨by omega, by omega⟩
          exact hDisj hInJ hInI


theorem dispatch_route_op_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) =
      Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
        (serializeTxWithCpi c ms sg ix pid hCpi) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid hCpi hB
  have hLen : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hB.2.2
      change ix.size < 2 ^ 64
      omega)]
    exact hPos
  rw [dispatch_eq_route hv.parseIxOnly_valid hLen]
  have hByte : (serializeTxWithCpi c ms sg ix pid hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = byteArrayRead ix 0 := by
    have h0 := serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos
    change (serializeTx c ms sg ix pid).mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) =
      byteArrayRead ix 0 at h0
    rw [u64_add_0] at h0
    exact h0
  rw [hByte]

theorem coreOkWithCpi_true_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} :
    coreOkWithCpi c pid ms sg ix hCpi = true ↔
      ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () post := by
  unfold coreOkWithCpi Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
  | ok u post =>
    cases u
    simp
  | err e post =>
    simp

theorem coreFailWithCpi_of_no_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hNo : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok () post) :
    coreOkWithCpi c pid ms sg ix hCpi = false ∧ (runCoreWithCpi c pid ms sg ix hCpi).accts = c.accts := by
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) with
  | ok u post =>
    cases u
    exact absurd h (hNo post)
  | err e post =>
    exact ⟨by simp [coreOkWithCpi, Contract.succeeded, h],
      by simp [runCoreWithCpi, executeChainTxnWithCpi, h]⟩

theorem commitTx_eq_of_inDirtySlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (hFull : ∀ j (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      b.nonDup ⟨j, hj⟩ = true)
    {dirty : List Nat} (hLive : Live c ms)
    (hFrame : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    {key : Pubkey}
    (hNotDirty : ∀ i : Fin ms.length, b.nonDup i = true → b.key i = key → i.val ∉ dirty) :
    (commitTx c ms sg sPost).accts key = c.accts key := by
  cases hC : c.accts key with
  | some a =>
    exact (b.commitTx_untouched_of_memStackOr rfl hFrame
      hNotDirty (fun h => nomatch hC.symm.trans h) (hLive key)).trans hC
  | none =>
    cases hw : metaIsWritable ms key with
    | false =>
      rw [commitTx_readOnly_eq c ms sg sPost hw, hC]
    | true =>
      have hEx : ∃ m ∈ ms, m.key = key := by
        rcases List.any_eq_true.mp hw with ⟨m, hm, hc⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨m, hm, hc.1⟩
      obtain ⟨j, hj, hkj, hnd⟩ := txAccSpecs_exists_nonDup_of_mem c ms sg hEx
      have hNdJ : b.nonDup ⟨j, hj⟩ = true := hFull j hj hnd
      have hNotJ : j ∉ dirty := hNotDirty ⟨j, hj⟩ hNdJ hkj
      refine commitTx_slot_reaped_of_mem_agree c ms sg ix pid sPost b.hB hC hw hj hkj hnd ?_
      intro x hxLo hxHi
      have hInfoJ := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      apply hFrame x
      rintro (hLt | ⟨i, hiDirty, hndi, hInSlot⟩)
      · omega
      · have hNe : i.val ≠ j := fun hEq => hNotJ (hEq ▸ hiDirty)
        have hSpI : ((txAccSpecs c ms sg)[i.val]'(by
            rw [txAccSpecs_length]
            exact i.isLt)).isDup = false :=
          b.hNonDup i hndi
        have hDisj := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB i.isLt hj hNe hSpI hnd (x := x)
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
            (c.acctOrEmpty (ms[j]'hj).key).data.size x := by
          unfold inSlotFull
          exact ⟨by omega, by omega⟩
        exact hDisj hInJ hInSlot


end Percolator.Core.Proofs.TradeHelpers
