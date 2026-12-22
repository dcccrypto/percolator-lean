import Percolator.Matchers.Proofs.LimitMatcherFillSvm
import Percolator.Matchers.Proofs.SvmKit

/-!
# Percolator.Matchers.Proofs.LimitMatcherSvm

Abstract `SvmState` handler lemmas for `Percolator.LimitMatcher` (Ops 0..5).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.LimitMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Dispatch Routing, Slot Clearing & Caller Auth -/

theorem limit_dispatch_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} (hB : AgaveTxBounds c ms sg ixData) (hPos : 0 < ixData.size) :
    Percolator.LimitMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) =
      let op := byteArrayRead ixData 0
      (if op == 0 then handleInitBook ACC_MEM_LO
       else if op == 1 then handlePlaceOrder ACC_MEM_LO
       else if op == 2 then handleFillOrders ACC_MEM_LO
       else if op == 3 then handleCancelOrder ACC_MEM_LO
       else if op == 4 then handleCancelAll ACC_MEM_LO
       else if op == 5 then handleCrankTrailing ACC_MEM_LO
       else SolanaM.fail PErr.invalidInstruction) (serializeTx c ms sg ixData pid) := by
  unfold Percolator.LimitMatcher.dispatch
  have h1 : (1 : UInt64) ≤ UInt64.ofNat ixData.size := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [ixLen_toNat_of_bounds hB]
    exact hPos
  have hB0 : (serializeTx c ms sg ixData pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ixData 0 := by
    simpa [SvmState.readU8] using ixByte_of_bounds hB (pid := pid) (off := 0) hPos
  simp only [Bind.bind, SolanaM.bind, parseIxOnly_of_bounds hB, SolanaM.require, ge_iff_le,
    h1, decide_true, ↓reduceIte, SolanaM.pure, loadU8, rawLoadU8, SvmState.readU8, hB0]

theorem flags_mask_clears_triggered (f : UInt8) : ((f &&& 0x1F) &&& OrdFlag.triggered) = 0 := by
  revert f
  decide

theorem clearOrderSlot_spec {d slotIdx : Ptr} {s post : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64) (hs : slotIdx.toNat < 8)
    (hRun : clearOrderSlot d slotIdx s = .ok () post) :
    post.stackSp = s.stackSp ∧
    post.readU8 (orderPtrAt d slotIdx + OrdOff.active) = 0 ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
      post.readU8 (orderPtrAt d j + OrdOff.active) = s.readU8 (orderPtrAt d j + OrdOff.active)) ∧
    memEqOutside post.mem s.mem (inSpanNat (d + 256) 640) := by
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have hD256 : (d + 256).toNat = d.toNat + 256 := by
    rw [u64_add_toNat_noWrap (by
      rw [h256]
      omega), h256]
  have hOp : (orderPtrAt d slotIdx).toNat = d.toNat + 256 + slotIdx.toNat * 80 :=
    orderPtrAt_toNat hd hs
  unfold clearOrderSlot at hRun
  have hMid : ∃ mid : SvmState,
      mid.stackSp = s.stackSp ∧
      (∀ j : UInt64, j.toNat < 8 →
        mid.readU8 (orderPtrAt d j + OrdOff.active) = s.readU8 (orderPtrAt d j + OrdOff.active)) ∧
      memEqOutside mid.mem s.mem (inSpanNat (d + 256) 640) ∧
      CPI.zeroWords (orderPtrAt d slotIdx) 0 (BookOff.orderStride >>> 3) mid = .ok () post := by
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, storeU8] at hRun
    split at hRun
    · simp only [SolanaM.bind, rawLoadU8] at hRun
      split at hRun
      · rename_i hAct hOco
        simp only [SolanaM.bind, rawLoadU8] at hRun
        split at hRun
        · rename_i hMatch
          have hOcoLt : (s.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink)).toUInt64.toNat < 8 := by
            have h1 := (Bool.and_eq_true ..).mp hOco
            exact UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp h1.1)
          have hPP := orderPtrAt_toNat hd hOcoLt
          have h4 : OrdOff.ocoLink.toNat = 4 := rfl
          have hW : (orderPtrAt d (s.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink)).toUInt64 +
              OrdOff.ocoLink).toNat =
              d.toNat + 256 + (s.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink)).toUInt64.toNat * 80 + 4 := by
            rw [u64_add_toNat_noWrap (by
              rw [hPP, h4]
              omega), hPP, h4]
          simp only [SolanaM.bind, rawStoreU8] at hRun
          refine ⟨s.writeU8 (orderPtrAt d (s.readU8 (orderPtrAt d slotIdx + OrdOff.ocoLink)).toUInt64 +
              OrdOff.ocoLink) OCO_NONE, rfl, ?_, ?_, hRun⟩
          · intro j hj
            apply readU8_writeU8_other
            intro heq
            have hJ := orderPtrAt_toNat hd hj
            have h0 : (orderPtrAt d j + OrdOff.active).toNat = (orderPtrAt d j).toNat := by
              simp [OrdOff.active]
            have hEq := congrArg UInt64.toNat heq
            rw [h0, hJ, hW] at hEq
            omega
          · intro x hx
            apply writeU8_mem_other
            intro heq
            subst heq
            exact hx ⟨by omega, by omega⟩
        · exact ⟨s, rfl, fun _ _ => rfl, fun _ _ => rfl, hRun⟩
      · exact ⟨s, rfl, fun _ _ => rfl, fun _ _ => rfl, hRun⟩
    · exact ⟨s, rfl, fun _ _ => rfl, fun _ _ => rfl, hRun⟩
  obtain ⟨mid, hSpM, hActM, hOutM, hZero⟩ := hMid
  have hN10 : (BookOff.orderStride >>> 3).toNat = 10 := by decide
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have hZ := zeroWords_mem_spec (by omega) hZero
  have hZ0 : (orderPtrAt d slotIdx + 0).toNat = (orderPtrAt d slotIdx).toNat := by simp
  refine ⟨hZ.1.trans hSpM, ?_, ?_, ?_⟩
  · have hIn : inSpanNat (orderPtrAt d slotIdx + 0) ((BookOff.orderStride >>> 3).toNat * 8)
        (orderPtrAt d slotIdx + OrdOff.active) := by
      have h0 : (orderPtrAt d slotIdx + OrdOff.active).toNat = (orderPtrAt d slotIdx).toNat := by
        simp [OrdOff.active]
      unfold inSpanNat
      omega
    exact hZ.2.1 _ hIn
  · intro j hj hNe
    have hJ := orderPtrAt_toNat hd hj
    have h0 : (orderPtrAt d j + OrdOff.active).toNat = (orderPtrAt d j).toNat := by
      simp [OrdOff.active]
    have hNeN : j.toNat ≠ slotIdx.toNat := fun h => hNe (UInt64.toNat_inj.mp h)
    have hOut : ¬ inSpanNat (orderPtrAt d slotIdx + 0) ((BookOff.orderStride >>> 3).toNat * 8)
        (orderPtrAt d j + OrdOff.active) := by
      unfold inSpanNat
      omega
    exact (hZ.2.2 _ hOut).trans (hActM j hj)
  · intro x hx
    have hOut : ¬ inSpanNat (orderPtrAt d slotIdx + 0) ((BookOff.orderStride >>> 3).toNat * 8) x := by
      intro hIn
      unfold inSpanNat at hIn
      exact hx ⟨by omega, by omega⟩
    exact (hZ.2.2 x hOut).trans (hOutM x hx)

theorem clearAllOrdersLoop_spec {d : Ptr} (hd : d.toNat + 896 < 2 ^ 64) :
    ∀ {i : UInt64} {s post : SvmState},
    clearAllOrdersLoop d i s = .ok () post →
    post.stackSp = s.stackSp ∧
    (∀ j : UInt64, j < i → j.toNat < 8 →
      post.readU8 (orderPtrAt d j + OrdOff.active) = s.readU8 (orderPtrAt d j + OrdOff.active)) ∧
    (∀ j : UInt64, i ≤ j → j.toNat < 8 → post.readU8 (orderPtrAt d j + OrdOff.active) = 0) ∧
    memEqOutside post.mem s.mem (inSpanNat (d + 256) 640) := by
  intro i
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    intro s post hRun
    rw [clearAllOrdersLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨_, mid, hClr, hRest⟩ := step_bind hRun
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    obtain ⟨hSp1, hActI, hActOther, hOut1⟩ := clearOrderSlot_spec hd hi8 hClr
    obtain ⟨hSp2, hKeepPre, hActTail, hOut2⟩ := ih hRest
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hI1 : (i + 1).toNat = i.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by
        rw [h1]
        omega), h1]
    refine ⟨hSp2.trans hSp1, ?_, ?_, fun x hx => (hOut2 x hx).trans (hOut1 x hx)⟩
    · intro j hji hj8
      have hLt : j < i + 1 := UInt64.lt_iff_toNat_lt.mpr (by
        have := UInt64.lt_iff_toNat_lt.mp hji
        omega)
      have hNe : j ≠ i := fun h => by
        subst h
        exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hji)
      exact (hKeepPre j hLt hj8).trans (hActOther j hj8 hNe)
    · intro j hij hj8
      by_cases hEq : j = i
      · subst hEq
        have hLt : j < j + 1 := UInt64.lt_iff_toNat_lt.mpr (by omega)
        exact (hKeepPre j hLt hj8).trans hActI
      · exact hActTail j (UInt64.le_iff_toNat_le.mpr (by
          have hLe := UInt64.le_iff_toNat_le.mp hij
          have hNeN : j.toNat ≠ i.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
          omega)) hj8
  | case2 i hi =>
    intro s post hRun
    rw [clearAllOrdersLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    refine ⟨rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl⟩
    intro j hij hj8
    have hLe := UInt64.le_iff_toNat_le.mp hij
    have hM8 : MAX_ORDERS.toNat = 8 := rfl
    have hGe : 8 ≤ i.toNat := Classical.byContradiction fun h =>
      hi (UInt64.lt_iff_toNat_lt.mpr (by omega))
    omega

private theorem checkCaller_readOnly (ctx sysvarAcc lpPfl pProg dex : Ptr) :
    ReadOnly (checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc lpPfl pProg dex) := by
  unfold checkCallerIsPercolatorTradeWithMatcher
  exact ReadOnly.bind (ReadOnly.loadU64 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU64 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU64 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU64 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.dataLen _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU16 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU16 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU16 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU16 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.pubkeyEq' _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.pubkeyEq' _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.pubkeyEq' _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.pubkeyEq' _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU16 _ _) fun _ =>
    ReadOnly.bind (ReadOnly.require _ _) fun _ =>
    ReadOnly.bind (ReadOnly.loadU8 _ _) fun _ =>
    ReadOnly.require _ _

theorem checkCaller_spec {ctx sysvarAcc lpPfl pProg dex : Ptr} {s post : SvmState}
    (hRun : checkCallerIsPercolatorTradeWithMatcher ctx sysvarAcc lpPfl pProg dex s = .ok () post) :
    post = s ∧ readPubkey s (keyPtr sysvarAcc) = sysvarIxPubkey := by
  have hPost : post = s := checkCaller_readOnly ctx sysvarAcc lpPfl pProg dex hRun
  refine ⟨hPost, ?_⟩
  unfold checkCallerIsPercolatorTradeWithMatcher at hRun
  obtain ⟨w0, s0, h0, hRun⟩ := step_bind hRun
  cases h0
  obtain ⟨w1, s1, h1, hRun⟩ := step_bind hRun
  cases h1
  obtain ⟨w2, s2, h2, hRun⟩ := step_bind hRun
  cases h2
  obtain ⟨w3, s3, h3, hRun⟩ := step_bind hRun
  cases h3
  obtain ⟨_, s4, hReq, _⟩ := step_bind hRun
  unfold SolanaM.require at hReq
  split at hReq
  · rename_i hSys
    simp only [Bool.and_eq_true, beq_iff_eq] at hSys
    unfold readPubkey sysvarIxPubkey
    simp only [AccountView.keyPtr, keyPtr, u64_add_0] at hSys ⊢
    simp only [hSys.1.1.1, hSys.1.1.2, hSys.1.2, hSys.2]
  · cases hReq

/-! ### 2. Abstract `SvmState` Handler Lemmas (`initBook`, `placeOrder`, `fillOrders`, `cancel*`, `crankTrailing`) -/

private theorem initBook_tail_svm
    {d kOwn kProg kDex : Ptr} {s s₁ s₂ s₃ s₄ s₅ post : SvmState}
    (hd : d.toNat + 896 < 2 ^ 64)
    (hOwnFit : kOwn.toNat + 32 ≤ 2 ^ 64)
    (hProgFit : kProg.toNat + 32 ≤ 2 ^ 64)
    (hDexFit : kDex.toNat + 32 ≤ 2 ^ 64)
    (hOwnDisj : spansDisjoint d BookOff.size kOwn 32)
    (hProgDisj : spansDisjoint d BookOff.size kProg 32)
    (hDexDisj : spansDisjoint d BookOff.size kDex 32)
    (hzero : CPI.zeroWords d 0 (BookOff.size >>> 3) s = .ok () s₁)
    (hs₂ : s₂ = s₁.writeU32 (d + BookOff.magic) MAGIC_MRET)
    (hs₃ : s₃ = s₂.writeU32 (d + BookOff.status) 0)
    (hcopy : pubkeyCopy (d + BookOff.owner) kOwn s₃ = .ok () s₄)
    (hcopy_1 : pubkeyCopy (d + BookOff.percolatorProg) kProg s₄ = .ok () s₅)
    (hcopy_2 : pubkeyCopy (d + BookOff.dex) kDex s₅ = .ok () post) :
    post.readU32 (d + BookOff.magic) = MAGIC_MRET ∧
    post.readU32 (d + BookOff.status) = 0 ∧
    readPubkey post (d + BookOff.owner) = readPubkey s kOwn ∧
    readPubkey post (d + BookOff.percolatorProg) = readPubkey s kProg ∧
    readPubkey post (d + BookOff.dex) = readPubkey s kDex ∧
    post.readU8 (d + BookOff.paused) = 0 ∧
    (∀ i : UInt64, i.toNat < 8 → post.readU8 (orderPtrAt d i + OrdOff.active) = 0) ∧
    memEqOutside post.mem s.mem (inSpanNat d 896) := by
  have hZ112 : (BookOff.size >>> 3).toNat = 112 := by decide
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have hZ := zeroWords_mem_spec (by omega) hzero
  have hB896 : BookOff.size.toNat = 896 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hOff0 : (d + BookOff.magic).toNat = d.toNat + 0 := by simp [BookOff.magic]
  have hOff4 : (d + BookOff.status).toNat = d.toNat + 4 := by
    have : BookOff.status.toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff144 : (d + BookOff.owner).toNat = d.toNat + 144 := by
    have : BookOff.owner.toNat = 144 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff176 : (d + BookOff.percolatorProg).toNat = d.toNat + 176 := by
    have : BookOff.percolatorProg.toNat = 176 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff208 : (d + BookOff.dex).toNat = d.toNat + 208 := by
    have : BookOff.dex.toNat = 208 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff240 : (d + BookOff.paused).toNat = d.toNat + 240 := by
    have : BookOff.paused.toNat = 240 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hS3Out : ∀ x : Ptr, ¬ inSpanNat d 896 x → s₃.mem x = s.mem x := by
    intro x hx
    have h1 : s₃.mem x = s₂.mem x := by
      rw [hs₃]
      exact writeU32_mem_outside' (by omega) (not_inSpanNat_sub hOff4 (by decide) hx)
    have h2 : s₂.mem x = s₁.mem x := by
      rw [hs₂]
      exact writeU32_mem_outside' (by omega) (not_inSpanNat_sub hOff0 (by decide) hx)
    have h3 : s₁.mem x = s.mem x := hZ.2.2 x (fun hIn => by
      unfold inSpanNat at hIn
      have : (d + 0).toNat = d.toNat := by simp
      exact hx ⟨by omega, by omega⟩)
    exact h1.trans (h2.trans h3)
  have hDisjOwn : spansDisjoint (d + BookOff.owner) 32 kOwn 32 := by
    unfold spansDisjoint at hOwnDisj ⊢
    omega
  have hDisjProg : spansDisjoint (d + BookOff.percolatorProg) 32 kProg 32 := by
    unfold spansDisjoint at hProgDisj ⊢
    omega
  have hDisjDex : spansDisjoint (d + BookOff.dex) 32 kDex 32 := by
    unfold spansDisjoint at hDexDisj ⊢
    omega
  have hNW144 : (d + BookOff.owner).toNat + 32 ≤ 2 ^ 64 := by omega
  have hNW176 : (d + BookOff.percolatorProg).toNat + 32 ≤ 2 ^ 64 := by omega
  have hNW208 : (d + BookOff.dex).toNat + 32 ≤ 2 ^ 64 := by omega
  have hS4Out : ∀ x : Ptr, ¬ inSpanNat d 896 x → s₄.mem x = s.mem x := fun x hx =>
    (pubkeyCopy_mem_outside hDisjOwn hNW144 hOwnFit (not_inSpanNat_sub hOff144 (by decide) hx) hcopy).trans
      (hS3Out x hx)
  have hS5Out : ∀ x : Ptr, ¬ inSpanNat d 896 x → s₅.mem x = s.mem x := fun x hx =>
    (pubkeyCopy_mem_outside hDisjProg hNW176 hProgFit (not_inSpanNat_sub hOff176 (by decide) hx) hcopy_1).trans
      (hS4Out x hx)
  have hPostOut : memEqOutside post.mem s.mem (inSpanNat d 896) := fun x hx =>
    (pubkeyCopy_mem_outside hDisjDex hNW208 hDexFit (not_inSpanNat_sub hOff208 (by decide) hx) hcopy_2).trans
      (hS5Out x hx)
  have hOwnEq : readPubkey s₃ kOwn = readPubkey s kOwn :=
    readPubkey_eq_of_mem_outside hS3Out hOwnFit hOwnDisj
  have hProgEq : readPubkey s₄ kProg = readPubkey s kProg :=
    readPubkey_eq_of_mem_outside hS4Out hProgFit hProgDisj
  have hDexEq : readPubkey s₅ kDex = readPubkey s kDex :=
    readPubkey_eq_of_mem_outside hS5Out hDexFit hDexDisj
  have hPostMemBelow144 : ∀ x : Ptr, x.toNat < d.toNat + 144 → post.mem x = s₃.mem x := fun x hx =>
    (pubkeyCopy_mem_outside hDisjDex hNW208 hDexFit (Or.inl (by omega)) hcopy_2).trans
      ((pubkeyCopy_mem_outside hDisjProg hNW176 hProgFit (Or.inl (by omega)) hcopy_1).trans
        (pubkeyCopy_mem_outside hDisjOwn hNW144 hOwnFit (Or.inl (by omega)) hcopy))
  have hPostMemAbove240 : ∀ x : Ptr, d.toNat + 240 ≤ x.toNat → x.toNat < d.toNat + 896 → post.mem x = 0 := by
    intro x hxLo hxHi
    rw [pubkeyCopy_mem_outside hDisjDex hNW208 hDexFit (Or.inr (by omega)) hcopy_2,
        pubkeyCopy_mem_outside hDisjProg hNW176 hProgFit (Or.inr (by omega)) hcopy_1,
        pubkeyCopy_mem_outside hDisjOwn hNW144 hOwnFit (Or.inr (by omega)) hcopy,
        hs₃, writeU32_mem_outside' (by omega) (Or.inr (by omega)),
        hs₂, writeU32_mem_outside' (by omega) (Or.inr (by omega))]
    have h0 : (d + 0).toNat = d.toNat := by simp
    exact hZ.2.1 x ⟨by omega, by omega⟩
  have hDjDexOwn : spansDisjoint (d + BookOff.dex) 32 (d + BookOff.owner) 32 := by
    unfold spansDisjoint
    omega
  have hDjProgOwn : spansDisjoint (d + BookOff.percolatorProg) 32 (d + BookOff.owner) 32 := by
    unfold spansDisjoint
    omega
  have hDjDexProg : spansDisjoint (d + BookOff.dex) 32 (d + BookOff.percolatorProg) 32 := by
    unfold spansDisjoint
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hPostOut⟩
  · have hEq : post.readU32 (d + BookOff.magic) = s₃.readU32 (d + BookOff.magic) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      apply hPostMemBelow144
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hEq, hs₃]
    have hEq2 : (s₂.writeU32 (d + BookOff.status) 0).readU32 (d + BookOff.magic) =
        s₂.readU32 (d + BookOff.magic) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      apply writeU32_mem_outside' (by omega)
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hEq2, hs₂]
    exact readU32_writeU32_same ..
  · have hEq : post.readU32 (d + BookOff.status) = s₃.readU32 (d + BookOff.status) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      apply hPostMemBelow144
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hEq, hs₃]
    exact readU32_writeU32_same ..
  · rw [pubkeyCopy_read_disjoint hDisjDex hNW208 hDexFit hNW144 hDjDexOwn hcopy_2,
        pubkeyCopy_read_disjoint hDisjProg hNW176 hProgFit hNW144 hDjProgOwn hcopy_1,
        pubkeyCopy_read_same hDisjOwn hNW144 hOwnFit hcopy, hOwnEq]
  · rw [pubkeyCopy_read_disjoint hDisjDex hNW208 hDexFit hNW176 hDjDexProg hcopy_2,
        pubkeyCopy_read_same hDisjProg hNW176 hProgFit hcopy_1, hProgEq]
  · rw [pubkeyCopy_read_same hDisjDex hNW208 hDexFit hcopy_2, hDexEq]
  · exact hPostMemAbove240 (d + BookOff.paused) (by omega) (by omega)
  · intro i hi
    have hI := orderPtrAt_toNat (d := d) (by omega) hi
    have h0 : (orderPtrAt d i + OrdOff.active).toNat = (orderPtrAt d i).toNat := by simp [OrdOff.active]
    exact hPostMemAbove240 (orderPtrAt d i + OrdOff.active) (by omega) (by omega)

theorem initBook_svm
    {input : Ptr} {s post : SvmState} {ctx owner percProg dex : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict4 input PErr.aliasedAccounts s = .ok (ctx, owner, percProg, dex, ix, progId) s)
    (hOk : handleInitBook input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64)
    (hOwnFit : (keyPtr owner).toNat + 32 ≤ 2 ^ 64)
    (hProgFit : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64)
    (hDexFit : (keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hOwnDisj : spansDisjoint (dataPtr ctx) BookOff.size (keyPtr owner) 32)
    (hProgDisj : spansDisjoint (dataPtr ctx) BookOff.size (keyPtr percProg) 32)
    (hDexDisj : spansDisjoint (dataPtr ctx) BookOff.size (keyPtr dex) 32) :
    s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = 0 ∧
    readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧
    s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
    s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧
    post.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    post.readU32 (dataPtr ctx + BookOff.status) = 0 ∧
    readPubkey post (dataPtr ctx + BookOff.owner) = readPubkey s (keyPtr owner) ∧
    readPubkey post (dataPtr ctx + BookOff.percolatorProg) = readPubkey s (keyPtr percProg) ∧
    readPubkey post (dataPtr ctx + BookOff.dex) = readPubkey s (keyPtr dex) ∧
    post.readU8 (dataPtr ctx + BookOff.paused) = 0 ∧
    (∀ i : UInt64, i.toNat < 8 → post.readU8 (orderPtrAt (dataPtr ctx) i + OrdOff.active) = 0) ∧
    memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx) 896) := by
  unfold handleInitBook at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : (dataPtr ctx).toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  exact ⟨hreq, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8,
    initBook_tail_svm (by omega) hOwnFit hProgFit hDexFit hOwnDisj hProgDisj hDexDisj
      hzero hs₂ hs₃ hcopy hcopy_1 hcopy_2⟩

theorem placeOrder_svm
    {input : Ptr} {s post : SvmState} {ctx owner : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s)
    (hOk : handlePlaceOrder input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + BookOff.owner) ∧
    54 ≤ ix.len.toNat ∧
    (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 ∧
    s.readU8 (ix.ptr + 2) ≤ OrdType.twap ∧
    0 < s.readU64 (ix.ptr + 6) ∧
    0 < s.readU64 (ix.ptr + 30) ∧
    s.readU64 (ix.ptr + 14) ≤ MAX_PRICE ∧
    (let op := orderPtrAt (dataPtr ctx) (s.readU8 (ix.ptr + 1)).toUInt64
     post.readU8 (op + OrdOff.active) = 1 ∧
     post.readU8 (op + OrdOff.orderType) = s.readU8 (ix.ptr + 2) ∧
     post.readU8 (op + OrdOff.makerIsBuy) = (if s.readU8 (ix.ptr + 3) != 0 then 1 else 0) ∧
     post.readU8 (op + OrdOff.flags) = (s.readU8 (ix.ptr + 4) &&& 0x1F) ∧
     (post.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) = 0 ∧
     post.readU64 (op + OrdOff.marketId) = s.readU64 (ix.ptr + 6) ∧
     post.readU64 (op + OrdOff.limitPrice) = s.readU64 (ix.ptr + 14) ∧
     post.readU64 (op + OrdOff.triggerPrice) = s.readU64 (ix.ptr + 22) ∧
     post.readU64 (op + OrdOff.remainingQty) = s.readU64 (ix.ptr + 30) ∧
     post.readU64 (op + OrdOff.expirySlot) = s.readU64 (ix.ptr + 38) ∧
     post.readU64 (op + OrdOff.paramA) = s.readU64 (ix.ptr + 46)) ∧
    memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx + 256) 640) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have hD256 : (d + 256).toNat = d.toNat + 256 := by
    rw [u64_add_toNat_noWrap (by
      rw [h256]
      omega), h256]
  unfold handlePlaceOrder at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
-- Peel the order-type validation and optional OCO check join points (both pure read-only!)
  have hAfterOtype :
      (if (s.readU8 (ix.ptr + 5) != OCO_NONE) = true then
        do
          let ocoU64 := (s.readU8 (ix.ptr + 5)).toUInt64
          SolanaM.require (ocoU64 < MAX_ORDERS && ocoU64 != (s.readU8 (ix.ptr + 1)).toUInt64) LErr.badSlot
          let pPtr := orderPtrAt d ocoU64
          SolanaM.require ((← loadU8 pPtr OrdOff.active) != 0 &&
                           (← loadU64 pPtr OrdOff.marketId) == s.readU64 (ix.ptr + 6)) LErr.badSlot
          let pOco ← loadU8 pPtr OrdOff.ocoLink
          SolanaM.require (pOco == OCO_NONE || pOco.toUInt64 == (s.readU8 (ix.ptr + 1)).toUInt64) LErr.badSlot
          clearOrderSlot d (s.readU8 (ix.ptr + 1)).toUInt64
          let op := orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64
          storeU8  op OrdOff.active       1
          storeU8  op OrdOff.orderType    (s.readU8 (ix.ptr + 2))
          storeU8  op OrdOff.makerIsBuy   (if s.readU8 (ix.ptr + 3) != 0 then 1 else 0)
          storeU8  op OrdOff.flags        (s.readU8 (ix.ptr + 4) &&& 0x1F)
          storeU8  op OrdOff.ocoLink      (s.readU8 (ix.ptr + 5))
          storeU64 op OrdOff.marketId     (s.readU64 (ix.ptr + 6))
          storeU64 op OrdOff.limitPrice   (s.readU64 (ix.ptr + 14))
          storeU64 op OrdOff.triggerPrice (s.readU64 (ix.ptr + 22))
          storeU64 op OrdOff.remainingQty (s.readU64 (ix.ptr + 30))
          storeU64 op OrdOff.expirySlot   (s.readU64 (ix.ptr + 38))
          storeU64 op OrdOff.paramA       (s.readU64 (ix.ptr + 46))
          storeU64 op OrdOff.lastFillSlot 0
          if s.readU8 (ix.ptr + 5) != OCO_NONE then
            storeU8 (orderPtrAt d (s.readU8 (ix.ptr + 5)).toUInt64) OrdOff.ocoLink
              (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8
      else
        do
          clearOrderSlot d (s.readU8 (ix.ptr + 1)).toUInt64
          let op := orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64
          storeU8  op OrdOff.active       1
          storeU8  op OrdOff.orderType    (s.readU8 (ix.ptr + 2))
          storeU8  op OrdOff.makerIsBuy   (if s.readU8 (ix.ptr + 3) != 0 then 1 else 0)
          storeU8  op OrdOff.flags        (s.readU8 (ix.ptr + 4) &&& 0x1F)
          storeU8  op OrdOff.ocoLink      (s.readU8 (ix.ptr + 5))
          storeU64 op OrdOff.marketId     (s.readU64 (ix.ptr + 6))
          storeU64 op OrdOff.limitPrice   (s.readU64 (ix.ptr + 14))
          storeU64 op OrdOff.triggerPrice (s.readU64 (ix.ptr + 22))
          storeU64 op OrdOff.remainingQty (s.readU64 (ix.ptr + 30))
          storeU64 op OrdOff.expirySlot   (s.readU64 (ix.ptr + 38))
          storeU64 op OrdOff.paramA       (s.readU64 (ix.ptr + 46))
          storeU64 op OrdOff.lastFillSlot 0
          if s.readU8 (ix.ptr + 5) != OCO_NONE then
            storeU8 (orderPtrAt d (s.readU8 (ix.ptr + 5)).toUInt64) OrdOff.ocoLink
              (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8) s = .ok () post := by
    split at hOk
    · obtain ⟨_, s1, h1, h2⟩ := step_bind hOk
      rw [ReadOnly.require _ _ h1] at h2
      exact h2
    · split at hOk
      · obtain ⟨_, s1, h1, h2⟩ := step_bind hOk
        rw [ReadOnly.require _ _ h1] at h2
        exact h2
      · split at hOk
        · obtain ⟨_, s1, h1, h2⟩ := step_bind hOk
          rw [ReadOnly.require _ _ h1] at h2
          exact h2
        · split at hOk
          · obtain ⟨_, s1, h1, h2⟩ := step_bind hOk
            rw [ReadOnly.require _ _ h1] at h2
            exact h2
          · exact hOk
  have hOcoBound : s.readU8 (ix.ptr + 5) ≠ OCO_NONE →
      (s.readU8 (ix.ptr + 5)).toUInt64.toNat < 8 ∧
      (s.readU8 (ix.ptr + 5)).toUInt64 ≠ (s.readU8 (ix.ptr + 1)).toUInt64 := by
    intro hNe
    have hNeB : (s.readU8 (ix.ptr + 5) != OCO_NONE) = true := bne_iff_ne.mpr hNe
    have hTmp := hAfterOtype
    simp only [hNeB, ↓reduceIte] at hTmp
    obtain ⟨_, _, hReqOco, _⟩ := step_bind hTmp
    unfold SolanaM.require at hReqOco
    split at hReqOco
    · rename_i hB
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hB
      exact ⟨UInt64.lt_iff_toNat_lt.mp hB.1, hB.2⟩
    · cases hReqOco
  have hClearAndRest :
      (do
        clearOrderSlot d (s.readU8 (ix.ptr + 1)).toUInt64
        let op := orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64
        storeU8  op OrdOff.active       1
        storeU8  op OrdOff.orderType    (s.readU8 (ix.ptr + 2))
        storeU8  op OrdOff.makerIsBuy   (if s.readU8 (ix.ptr + 3) != 0 then 1 else 0)
        storeU8  op OrdOff.flags        (s.readU8 (ix.ptr + 4) &&& 0x1F)
        storeU8  op OrdOff.ocoLink      (s.readU8 (ix.ptr + 5))
        storeU64 op OrdOff.marketId     (s.readU64 (ix.ptr + 6))
        storeU64 op OrdOff.limitPrice   (s.readU64 (ix.ptr + 14))
        storeU64 op OrdOff.triggerPrice (s.readU64 (ix.ptr + 22))
        storeU64 op OrdOff.remainingQty (s.readU64 (ix.ptr + 30))
        storeU64 op OrdOff.expirySlot   (s.readU64 (ix.ptr + 38))
        storeU64 op OrdOff.paramA       (s.readU64 (ix.ptr + 46))
        storeU64 op OrdOff.lastFillSlot 0
        if s.readU8 (ix.ptr + 5) != OCO_NONE then
          storeU8 (orderPtrAt d (s.readU8 (ix.ptr + 5)).toUInt64) OrdOff.ocoLink
            (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8) s = .ok () post := by
    split at hAfterOtype
    · rename_i hNe
      obtain ⟨_, _, h1, hAfterOtype⟩ := step_bind hAfterOtype
      rw [ReadOnly.require _ _ h1] at hAfterOtype
      obtain ⟨_, _, h2, hAfterOtype⟩ := step_bind hAfterOtype
      cases h2
      obtain ⟨_, _, h3, hAfterOtype⟩ := step_bind hAfterOtype
      cases h3
      obtain ⟨_, _, h4, hAfterOtype⟩ := step_bind hAfterOtype
      rw [ReadOnly.require _ _ h4] at hAfterOtype
      obtain ⟨_, _, h5, hAfterOtype⟩ := step_bind hAfterOtype
      cases h5
      obtain ⟨_, _, h6, hAfterOtype⟩ := step_bind hAfterOtype
      rw [ReadOnly.require _ _ h6] at hAfterOtype
      simpa only [hNe, ↓reduceIte] using hAfterOtype
    · rename_i hEq
      simpa only [hEq, Bool.false_eq_true, ↓reduceIte] using hAfterOtype
  obtain ⟨_, s3, hClr, hOk⟩ := step_bind hClearAndRest
  have hSlot8 : (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_7
  obtain ⟨_, _, _, hOutClr⟩ := clearOrderSlot_spec (by omega) hSlot8 hClr
  have hOp : (orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64).toNat =
      d.toNat + 256 + (s.readU8 (ix.ptr + 1)).toUInt64.toNat * 80 :=
    orderPtrAt_toNat (by omega) hSlot8
-- Now 12 stores into `op` followed by optional `storeU8 (orderPtrAt d oco) ocoLink slotIdx`
  simp only [Bind.bind, SolanaM.bind, storeU8, storeU64, rawStoreU8, rawStoreU64,
    Pure.pure] at hOk
  let op := orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64
  have hOp' : op.toNat = d.toNat + 256 + (s.readU8 (ix.ptr + 1)).toUInt64.toNat * 80 := hOp
  let sMid := (((((((((((s3.writeU8 (op + OrdOff.active) 1).writeU8
    (op + OrdOff.orderType) (s.readU8 (ix.ptr + 2))).writeU8
    (op + OrdOff.makerIsBuy) (if (s.readU8 (ix.ptr + 3) != 0) = true then 1 else 0)).writeU8
    (op + OrdOff.flags) (s.readU8 (ix.ptr + 4) &&& 0x1F)).writeU8
    (op + OrdOff.ocoLink) (s.readU8 (ix.ptr + 5))).writeU64
    (op + OrdOff.marketId) (s.readU64 (ix.ptr + 6))).writeU64
    (op + OrdOff.limitPrice) (s.readU64 (ix.ptr + 14))).writeU64
    (op + OrdOff.triggerPrice) (s.readU64 (ix.ptr + 22))).writeU64
    (op + OrdOff.remainingQty) (s.readU64 (ix.ptr + 30))).writeU64
    (op + OrdOff.expirySlot) (s.readU64 (ix.ptr + 38))).writeU64
    (op + OrdOff.paramA) (s.readU64 (ix.ptr + 46))).writeU64
    (op + OrdOff.lastFillSlot) 0
  have hPostCase : (post = sMid) ∨
      ∃ oco : UInt64, oco.toNat < 8 ∧ oco ≠ (s.readU8 (ix.ptr + 1)).toUInt64 ∧
        post = sMid.writeU8 (orderPtrAt d oco + OrdOff.ocoLink)
          (s.readU8 (ix.ptr + 1)).toUInt64.toUInt8 := by
    split at hOk
    · rename_i hNe
      cases hOk
      have ⟨hOco8, hOcoNe⟩ := hOcoBound (bne_iff_ne.mp hNe)
      exact Or.inr ⟨(s.readU8 (ix.ptr + 5)).toUInt64, hOco8, hOcoNe, rfl⟩
    · cases hOk
      exact Or.inl rfl
  have hOffEq : ∀ off : UInt64, off.toNat < 80 → (op + off).toNat = op.toNat + off.toNat :=
    fun off hoff => u64_add_toNat_noWrap (by omega)
  have hPostInOp : ∀ x : Ptr, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → post.mem x = sMid.mem x := by
    intro x hxLo hxHi
    rcases hPostCase with rfl | ⟨oco, hOco8, hOcoNe, rfl⟩
    · rfl
    · apply writeU8_mem_other
      intro heq
      have hOcoP := orderPtrAt_toNat (d := d) (by omega) hOco8
      have h4 : OrdOff.ocoLink.toNat = 4 := rfl
      have hW : (orderPtrAt d oco + OrdOff.ocoLink).toNat = d.toNat + 256 + oco.toNat * 80 + 4 := by
        rw [u64_add_toNat_noWrap (by
          rw [hOcoP, h4]
          omega), hOcoP, h4]
      have hNeN : oco.toNat ≠ (s.readU8 (ix.ptr + 1)).toUInt64.toNat :=
        fun h => hOcoNe (UInt64.toNat_inj.mp h)
      have := congrArg UInt64.toNat heq
      omega
  have hOutMid : memEqOutside sMid.mem s3.mem (inSpanNat (d + 256) 640) := by
    intro x hx
    have hNotOp : x.toNat < op.toNat ∨ op.toNat + 80 ≤ x.toNat :=
      Classical.byContradiction fun h => hx ⟨by omega, by omega⟩
    have hW64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 80 →
        (st.writeU64 (op + off) v).mem x = st.mem x := fun st off v hoff => by
      have := hOffEq off (by omega)
      exact writeU64_mem_outside (by omega) (by omega)
    have hW8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 80 →
        (st.writeU8 (op + off) v).mem x = st.mem x := fun st off v hoff => by
      have := hOffEq off (by omega)
      exact writeU8_mem_other (fun heq => absurd (congrArg UInt64.toNat heq) (by omega))
    change _ = s3.mem x
    dsimp only [sMid]
    rw [hW64 _ OrdOff.lastFillSlot _ (by decide), hW64 _ OrdOff.paramA _ (by decide),
        hW64 _ OrdOff.expirySlot _ (by decide), hW64 _ OrdOff.remainingQty _ (by decide),
        hW64 _ OrdOff.triggerPrice _ (by decide), hW64 _ OrdOff.limitPrice _ (by decide),
        hW64 _ OrdOff.marketId _ (by decide), hW8 _ OrdOff.ocoLink _ (by decide),
        hW8 _ OrdOff.flags _ (by decide), hW8 _ OrdOff.makerIsBuy _ (by decide),
        hW8 _ OrdOff.orderType _ (by decide), hW8 _ OrdOff.active _ (by decide)]
  have hOutPost : memEqOutside post.mem s.mem (inSpanNat (d + 256) 640) := by
    intro x hx
    have h1 : post.mem x = sMid.mem x := by
      rcases hPostCase with rfl | ⟨oco, hOco8, _, rfl⟩
      · rfl
      · apply writeU8_mem_other
        intro heq
        have hOcoP := orderPtrAt_toNat (d := d) (by omega) hOco8
        have h4 : OrdOff.ocoLink.toNat = 4 := rfl
        have hW : (orderPtrAt d oco + OrdOff.ocoLink).toNat = d.toNat + 256 + oco.toNat * 80 + 4 := by
          rw [u64_add_toNat_noWrap (by
            rw [hOcoP, h4]
            omega), hOcoP, h4]
        subst heq
        exact hx ⟨by omega, by omega⟩
    exact h1.trans ((hOutMid x hx).trans (hOutClr x hx))
  have hRead8 : ∀ off : UInt64, off.toNat < 80 → post.readU8 (op + off) = sMid.readU8 (op + off) := by
    intro off hoff
    have := hOffEq off hoff
    exact hPostInOp _ (by omega) (by omega)
  have hRead64 : ∀ off : UInt64, off.toNat + 8 ≤ 80 → post.readU64 (op + off) = sMid.readU64 (op + off) := by
    intro off hoff
    apply readU64_eq_of_mem_eq
    intro k hk
    have hO := hOffEq off (by omega)
    have hX := u64_add_ofNat_toNat_noWrap (a := op + off) (k := k) (by omega)
    exact hPostInOp _ (by omega) (by omega)
  have hW64Skip8 : ∀ (st : SvmState) (offW offR : UInt64) (v : UInt64),
      offW.toNat + 8 ≤ 80 → offR.toNat < offW.toNat →
      (st.writeU64 (op + offW) v).readU8 (op + offR) = st.readU8 (op + offR) := fun st offW offR v hw hr => by
    have := hOffEq offW (by omega)
    have := hOffEq offR (by omega)
    exact writeU64_mem_outside (by omega) (by omega)
  have hW8Skip8 : ∀ (st : SvmState) (offW offR : UInt64) (v : UInt8),
      offW.toNat < 80 → offR.toNat < 80 → offW.toNat ≠ offR.toNat →
      (st.writeU8 (op + offW) v).readU8 (op + offR) = st.readU8 (op + offR) := fun st offW offR v hw hr hne => by
    have := hOffEq offW hw
    have := hOffEq offR hr
    apply readU8_writeU8_other
    intro heq
    have := congrArg UInt64.toNat heq
    omega
  have hW64Skip64 : ∀ (st : SvmState) (offW offR : UInt64) (v : UInt64),
      offW.toNat + 8 ≤ 80 → offR.toNat + 8 ≤ offW.toNat →
      (st.writeU64 (op + offW) v).readU64 (op + offR) = st.readU64 (op + offR) := fun st offW offR v hw hr => by
    have h1 := hOffEq offW (by omega)
    have h2 := hOffEq offR (by omega)
    apply readU64_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := op + offR) (k := k) (by omega)
    exact writeU64_mem_outside (by omega) (by omega)
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, UInt64.le_iff_toNat_le.mp hreq,
    hSlot8, hreq_8, hreq_9.1.1, hreq_9.1.2, hreq_9.2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hOutPost⟩
  · rw [hRead8 OrdOff.active (by decide)]
    dsimp only [sMid]
    rw [hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact readU8_writeU8_same ..
  · rw [hRead8 OrdOff.orderType (by decide)]
    dsimp only [sMid]
    rw [hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact readU8_writeU8_same ..
  · rw [hRead8 OrdOff.makerIsBuy (by decide)]
    dsimp only [sMid]
    rw [hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact readU8_writeU8_same ..
  · rw [hRead8 OrdOff.flags (by decide)]
    dsimp only [sMid]
    rw [hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide)]
    exact readU8_writeU8_same ..
  · rw [hRead8 OrdOff.flags (by decide)]
    dsimp only [sMid]
    rw [hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide), hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW64Skip8 _ _ _ _ (by decide) (by decide),
        hW8Skip8 _ _ _ _ (by decide) (by decide) (by decide),
        readU8_writeU8_same]
    exact flags_mask_clears_triggered _
  · rw [hRead64 OrdOff.marketId (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · rw [hRead64 OrdOff.limitPrice (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · rw [hRead64 OrdOff.triggerPrice (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · rw [hRead64 OrdOff.remainingQty (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide),
        hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · rw [hRead64 OrdOff.expirySlot (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide), hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..
  · rw [hRead64 OrdOff.paramA (by decide)]
    dsimp only [sMid]
    rw [hW64Skip64 _ _ _ _ (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same ..

theorem fillOrders_svm
    {input : Ptr} {s post : SvmState} {ctx sysvarIx lpPfl : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s)
    (hOk : handleFillOrders input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hIxDisj : (dataPtr ctx).toNat + 896 ≤ ix.ptr.toNat)
    (hLo : 1536 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    s.readU8 (dataPtr ctx + BookOff.paused) = 0 ∧
    readPubkey s (ownerPtr lpPfl) = readPubkey s (dataPtr ctx + BookOff.percolatorProg) ∧
    s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
    readPubkey s (dataPtr lpPfl + PflOff.dex) = readPubkey s (dataPtr ctx + BookOff.dex) ∧
    readPubkey s (dataPtr lpPfl + PflOff.owner) = readPubkey s (dataPtr ctx + BookOff.owner) ∧
    readPubkey s (dataPtr lpPfl + PflOff.matcherCtx) = readPubkey s (keyPtr ctx) ∧
    readPubkey s (keyPtr sysvarIx) = sysvarIxPubkey ∧
    1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧
    (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
    32 + (s.readU8 (ix.ptr + 1)).toUInt64.toNat * 48 ≤ ix.len.toNat ∧
    post.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    post.readU32 (dataPtr ctx + BookOff.status) = 0 ∧
    post.readU64 (dataPtr ctx + BookOff.seq) = s.readU64 (ix.ptr + 24) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      let o := ix.ptr + 32 + j * 48
      let mode := s.readU8 o
      let side := s.readU8 (o + 1)
      let maxQty := s.readU64 (o + 16)
      let takerLim := s.readU64 (o + 24)
      let markP := s.readU64 (o + 32)
      let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
      let execP := post.readU64 (dataPtr ctx + (BookOff.quotesBase + j * 16))
      let fillQ := post.readU64 (dataPtr ctx + ((BookOff.quotesBase + j * 16) + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
      0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
      (takerLim ≠ 0 →
        (takerIsBuying = true → execP ≤ takerLim) ∧
        (takerIsBuying = false → takerLim ≤ execP))) ∧
    (∀ x : Ptr, (dataPtr ctx).toNat + 144 ≤ x.toNat → x.toNat < (dataPtr ctx).toNat + 256 →
      post.mem x = s.mem x) ∧
    MemStackOr s post (inSpanNat (dataPtr ctx) 896) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold handleFillOrders at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  obtain ⟨_, s1, hCall, hOk⟩ := step_bind hOk
  obtain ⟨hS1, hSys⟩ := checkCaller_spec hCall
  rw [hS1] at hOk
  svm_symexec hOk
  obtain ⟨_, q, hLoop, hTail⟩ := step_bind hOk
  let k := (s.readU8 (ix.ptr + 1)).toUInt64
  have hKn : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_12.1.2
  have hFits : 32 + k.toNat * 48 ≤ ix.len.toNat := by
    have h : (32 + k * 48).toNat ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp hreq_12.2
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hMul : (k * 48).toNat = k.toNat * 48 := MathAuto.toNat_mul_eq (by
      rw [h48]
      omega)
    rw [u64_add_toNat_noWrap (by
      rw [h32, hMul]
      omega), h32, hMul] at h
    exact h
  have hD88' : (dataPtr ctx).toNat = ctx.toNat + 88 := hD88
  have hKn' : (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 := hKn
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have hLegs := fillBatchOffersLoop_bounds (d := d) (by omega) (by omega) hKn hIxA hIxDisj
    (by omega) (i := 0) (by omega) hHi hLoop
  have ⟨hFrLoop, _⟩ := of_act (fillBatch_Foot hreq_12.1.2 0) (by omega) hLoop
  simp only [Bind.bind, SolanaM.bind, storeU32, storeU64, rawStoreU32, rawStoreU64] at hTail
  cases hTail
  let q1 := q.writeU32 (d + BookOff.magic) MAGIC_MRET
  let q2 := q1.writeU32 (d + BookOff.status) 0
  let post' := q2.writeU64 (d + BookOff.seq) (s.readU64 (ix.ptr + 24))
  have hOff0 : (d + BookOff.magic).toNat = d.toNat := by simp [BookOff.magic]
  have hOff4 : (d + BookOff.status).toNat = d.toNat + 4 := by
    have : BookOff.status.toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff8 : (d + BookOff.seq).toNat = d.toNat + 8 := by
    have : BookOff.seq.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have hD16 : (d + 16).toNat = d.toNat + 16 := by rw [u64_add_toNat_noWrap (by
    rw [h16]
    omega), h16]
  have hD16' : (dataPtr ctx + 16).toNat = (dataPtr ctx).toNat + 16 := hD16
  have hD256 : (d + 256).toNat = d.toNat + 256 := by rw [u64_add_toNat_noWrap (by
    rw [h256]
    omega), h256]
  have hD256' : (dataPtr ctx + 256).toNat = (dataPtr ctx).toNat + 256 := hD256
  have hPostOutHdr : ∀ x : Ptr, ¬ inSpanNat d 16 x → post'.mem x = q.mem x := by
    intro x hx
    have hNot8 : x.toNat < (d + BookOff.seq).toNat ∨ (d + BookOff.seq).toNat + 8 ≤ x.toNat :=
      Classical.byContradiction fun h => hx ⟨by omega, by omega⟩
    have hNot4 : x.toNat < (d + BookOff.status).toNat ∨ (d + BookOff.status).toNat + 4 ≤ x.toNat :=
      Classical.byContradiction fun h => hx ⟨by omega, by omega⟩
    have hNot0 : x.toNat < (d + BookOff.magic).toNat ∨ (d + BookOff.magic).toNat + 4 ≤ x.toNat :=
      Classical.byContradiction fun h => hx ⟨by omega, by omega⟩
    dsimp only [post', q2, q1]
    rw [writeU64_mem_outside (by omega) hNot8,
        writeU32_mem_outside' (by omega) hNot4,
        writeU32_mem_outside' (by omega) hNot0]
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11,
    hSys, UInt64.le_iff_toNat_le.mp hreq_12.1.1, hKn, hFits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : post'.readU32 (d + BookOff.magic) = q1.readU32 (d + BookOff.magic) := by
      apply readU32_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + BookOff.magic) (k := m) (by omega)
      dsimp only [post', q2]
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU32_mem_outside' (by omega) (by omega)]
    rw [hEq]
    exact readU32_writeU32_same ..
  · have hEq : post'.readU32 (d + BookOff.status) = q2.readU32 (d + BookOff.status) := by
      apply readU32_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + BookOff.status) (k := m) (by omega)
      dsimp only [post']
      rw [writeU64_mem_outside (by omega) (by omega)]
    rw [hEq]
    exact readU32_writeU32_same ..
  · exact SvmState.readU64_writeU64_same ..
  · intro j hj
    have hLeg := hLegs j UInt64.zero_le hj
    have hj8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) hKn
    have hQ : (BookOff.quotesBase + j * 16).toNat = 16 + j.toNat * 16 := by
      have hB : BookOff.quotesBase.toNat = 16 := rfl
      have hM : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (by
        rw [h16]
        omega)
      rw [u64_add_toNat_noWrap (by
        rw [hB, hM]
        omega), hB, hM]
    have hDQ : (d + (BookOff.quotesBase + j * 16)).toNat = d.toNat + (16 + j.toNat * 16) := by
      rw [u64_add_toNat_noWrap (by
        rw [hQ]
        omega), hQ]
    have hQ8 : ((BookOff.quotesBase + j * 16) + 8).toNat = 16 + j.toNat * 16 + 8 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by
        rw [hQ, h8]
        omega), hQ, h8]
    have hDQ8 : (d + ((BookOff.quotesBase + j * 16) + 8)).toNat = d.toNat + (16 + j.toNat * 16) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hQ8]
        omega), hQ8]
      omega
    have hE1 : post'.readU64 (d + (BookOff.quotesBase + j * 16)) =
        q.readU64 (d + (BookOff.quotesBase + j * 16)) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      apply hPostOutHdr
      have hX := u64_add_ofNat_toNat_noWrap (a := d + (BookOff.quotesBase + j * 16)) (k := m) (by omega)
      intro hIn
      unfold inSpanNat at hIn
      omega
    have hE2 : post'.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) =
        q.readU64 (d + ((BookOff.quotesBase + j * 16) + 8)) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      apply hPostOutHdr
      have hX := u64_add_ofNat_toNat_noWrap (a := d + ((BookOff.quotesBase + j * 16) + 8)) (k := m) (by omega)
      intro hIn
      unfold inSpanNat at hIn
      omega
    dsimp only at hLeg ⊢
    rw [hE1, hE2]
    exact hLeg
  · intro x hxLo hxHi
    rw [hPostOutHdr x (fun ⟨h1, h2⟩ => by omega)]
    apply hFrLoop.mem x
    rintro (hSt | hQ | hO)
    · omega
    · have hIn := rec_imp_inSpanNat (by omega) hQ
      unfold inSpanNat at hIn
      omega
    · have hIn := rec_imp_inSpanNat (by omega) hO
      unfold inSpanNat at hIn
      omega
  · intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat d 896 x := fun h => hx (Or.inr h)
    rw [hPostOutHdr x (fun ⟨h1, h2⟩ => hOut ⟨h1, by omega⟩)]
    apply hFrLoop.mem x
    rintro (hSt | hQ | hO)
    · omega
    · have hIn := rec_imp_inSpanNat (by omega) hQ
      unfold inSpanNat at hIn
      exact hOut ⟨by omega, by omega⟩
    · have hIn := rec_imp_inSpanNat (by omega) hO
      unfold inSpanNat at hIn
      exact hOut ⟨by omega, by omega⟩

theorem cancelOrder_svm
    {input : Ptr} {s post : SvmState} {ctx owner : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s)
    (hOk : handleCancelOrder input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + BookOff.owner) ∧
    2 ≤ ix.len.toNat ∧
    (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 ∧
    post.readU8 (orderPtrAt (dataPtr ctx) (s.readU8 (ix.ptr + 1)).toUInt64 + OrdOff.active) = 0 ∧
    memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx + 256) 640) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : (dataPtr ctx).toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  unfold handleCancelOrder at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have hSlot8 : (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_7
  obtain ⟨_, hAct0, _, hOut⟩ := clearOrderSlot_spec (by omega) hSlot8 hOk
  exact ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, UInt64.le_iff_toNat_le.mp hreq,
    hSlot8, hAct0, hOut⟩

theorem cancelAll_svm
    {input : Ptr} {s post : SvmState} {ctx owner : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s)
    (hOk : handleCancelAll input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + BookOff.owner) ∧
    (∀ i : UInt64, i.toNat < 8 → post.readU8 (orderPtrAt (dataPtr ctx) i + OrdOff.active) = 0) ∧
    memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx + 256) 640) := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : (dataPtr ctx).toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  unfold handleCancelAll at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  obtain ⟨_, _, hAll0, hOut⟩ := clearAllOrdersLoop_spec (by omega) hOk
  exact ⟨hreq, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5,
    fun i hi => hAll0 i UInt64.zero_le hi, hOut⟩

theorem crankTrailing_svm
    {input : Ptr} {s post : SvmState} {ctx mkt : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, mkt, ix, progId) s)
    (hOk : handleCrankTrailing input s = .ok () post)
    (hCtx : ctx.toNat + 984 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hMktA : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktFit : mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxFit : ix.ptr.toNat + 2 ≤ 2 ^ 64)
    (hLo : 41 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
    s.readU32 (dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
    2 ≤ ix.len.toNat ∧
    (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 ∧
    readPubkey s (ownerPtr mkt) = readPubkey s (dataPtr ctx + BookOff.percolatorProg) ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
    s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
    readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (dataPtr ctx + BookOff.dex) ∧
    s.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
    s.readU64 (dataPtr mkt + MktOff.lastOracleSlot) ≤ s.slot ∧
    s.slot - s.readU64 (dataPtr mkt + MktOff.lastOracleSlot) ≤ s.readU64 (dataPtr mkt + MktOff.maxStaleness) ∧
    (let op := orderPtrAt (dataPtr ctx) (s.readU8 (ix.ptr + 1)).toUInt64
     let markP := s.readU64 (dataPtr mkt + MktOff.markPrice)
     let oldWm := s.readU64 (op + OrdOff.triggerPrice)
     let newWm := post.readU64 (op + OrdOff.triggerPrice)
     s.readU8 (op + OrdOff.active) ≠ 0 ∧
     s.readU8 (op + OrdOff.orderType) = OrdType.trailingStop ∧
     s.readU64 (op + OrdOff.marketId) = s.readU64 (dataPtr mkt + MktOff.marketId) ∧
     (s.readU8 (op + OrdOff.flags) &&& OrdFlag.triggered) = 0 ∧
     (if s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 then
        newWm ≤ oldWm ∧ newWm ≤ markP
      else
        oldWm ≤ newWm ∧ markP ≤ newWm) ∧
     MemStackOr s post (inSpanNat (op + OrdOff.triggerPrice) 8)) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hMktSz : 0 < MktOff.size.toNat := by decide
  have hMD : (dataPtr mkt).toNat = mkt.toNat + 88 := by
    change (mkt + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold handleCrankTrailing at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have hClkRes := getClockSlot_ok_spec _ s s₁ (by omega) hSpNe (by assumption)
  have hClkMem := hClkRes.2.2
  have hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₁.mem x = s.mem x := by
    intro x hx
    apply hClkMem x
    intro hIn
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h40]
        omega)), h40]
    have ⟨_, hHiIn⟩ : (s.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 40).toNat + 40 := hIn
    omega
  have hIx1Eq : s₁.readU8 (ix.ptr + 1) = s.readU8 (ix.ptr + 1) := by
    apply hClkAbove
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [h1]
      omega), h1]
    omega
  rw [hIx1Eq] at hreq_11 hreq_12 hreq_13 hreq_14 hOk
  have hSlot8 : (s.readU8 (ix.ptr + 1)).toUInt64.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_11
  let op := orderPtrAt d (s.readU8 (ix.ptr + 1)).toUInt64
  have hOp : op.toNat = d.toNat + 256 + (s.readU8 (ix.ptr + 1)).toUInt64.toNat * 80 :=
    orderPtrAt_toNat (by omega) hSlot8
  have hOp8Eq : ∀ off : UInt64, off.toNat < 80 → s₁.readU8 (op + off) = s.readU8 (op + off) := by
    intro off hoff
    apply hClkAbove
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hOp64Eq : ∀ off : UInt64, off.toNat + 8 ≤ 80 → s₁.readU64 (op + off) = s.readU64 (op + off) := by
    intro off hoff
    apply readU64_eq_of_mem_eq
    intro k hk
    apply hClkAbove
    have hA : (op + off).toNat = op.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), hA]
    omega
  have hMkt64Eq : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      s₁.readU64 (dataPtr mkt + off) = s.readU64 (dataPtr mkt + off) := by
    intro off hoff
    apply readU64_eq_of_mem_eq
    intro k hk
    apply hClkAbove
    have hA : (dataPtr mkt + off).toNat = (dataPtr mkt).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), hA]
    omega
  have hTrigOff : (op + OrdOff.triggerPrice).toNat = op.toNat + 24 := by
    have : OrdOff.triggerPrice.toNat = 24 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  rw [hOp8Eq OrdOff.active (by decide), hOp8Eq OrdOff.orderType (by decide)] at hreq_12
  rw [hOp64Eq OrdOff.marketId (by decide), hMkt64Eq MktOff.marketId (by decide)] at hreq_13
  rw [hOp8Eq OrdOff.flags (by decide)] at hreq_14
  rw [hMkt64Eq MktOff.markPrice (by decide), hOp64Eq OrdOff.triggerPrice (by decide),
      hOp8Eq OrdOff.makerIsBuy (by decide)] at hOk
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, UInt64.le_iff_toNat_le.mp hreq, hSlot8,
    hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, hreq_10.1, hreq_10.2,
    hreq_12.1, hreq_12.2, hreq_13, hreq_14, ?_, ?_⟩
  · simp only [storeU64, Pure.pure] at hOk
    split at hOk
    · rename_i hBuy
      have hBuyNe : s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 := bne_iff_ne.mp hBuy
      split
      · split at hOk
        · rename_i hLt
          cases hOk
          rw [SvmState.readU64_writeU64_same]
          exact ⟨UInt64.le_of_lt hLt, UInt64.le_refl _⟩
        · rename_i hNotLt
          cases hOk
          rw [hOp64Eq OrdOff.triggerPrice (by decide)]
          exact ⟨UInt64.le_refl _, UInt64.not_lt.mp hNotLt⟩
      · exact absurd hBuyNe ‹_›
    · rename_i hNotBuy
      have hBuyEq : ¬ s.readU8 (op + OrdOff.makerIsBuy) ≠ 0 := fun h => hNotBuy (bne_iff_ne.mpr h)
      split
      · exact absurd ‹_› hBuyEq
      · split at hOk
        · rename_i hGt
          cases hOk
          rw [SvmState.readU64_writeU64_same]
          exact ⟨UInt64.le_of_lt hGt, UInt64.le_refl _⟩
        · rename_i hNotGt
          cases hOk
          rw [hOp64Eq OrdOff.triggerPrice (by decide)]
          exact ⟨UInt64.le_refl _, UInt64.not_lt.mp hNotGt⟩
  · intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hNotTrig : ¬ inSpanNat (op + OrdOff.triggerPrice) 8 x := fun h => hx (Or.inr h)
    have hOut : x.toNat < (op + OrdOff.triggerPrice).toNat ∨ (op + OrdOff.triggerPrice).toNat + 8 ≤ x.toNat :=
      Classical.byContradiction fun h => hNotTrig ⟨by omega, by omega⟩
    simp only [storeU64, Pure.pure] at hOk
    split at hOk
    · split at hOk
      · cases hOk
        exact (writeU64_mem_outside (by omega) hOut).trans (hClkAbove x (by omega))
      · cases hOk
        exact hClkAbove x (by omega)
    · split at hOk
      · cases hOk
        exact (writeU64_mem_outside (by omega) hOut).trans (hClkAbove x (by omega))
      · cases hOk
        exact hClkAbove x (by omega)

end Percolator.Matchers.Proofs
