import Percolator.Matchers.Proofs.OracleAmmMatcherInitSvm
import Percolator.Matchers.Proofs.OracleAmmMatcherQuoteSvm
import Percolator.Matchers.Proofs.OracleAmmQuoteTx

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherInitQuote

Agave-level proofs of Promises A1 (`InitOracleAmm`) and A2 (`OracleAmmQuote`)
directly over compiled `Percolator.OracleAmmMatcher.dispatch`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### Shared Readback Helpers for `OracleAmmCtx` (1856 B) -/

theorem require_ok {cond : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond err s = .ok () s') : cond = true ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · exact ⟨‹_›, (SvmStep.ok.inj h).2.symm⟩
  · cases h

theorem nonDup_of_marker {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixData : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ixData)
    {idx : Nat} (hi : idx < (txAccSpecs c ms sg).length)
    (hMk : (serializeTx c ms sg ixData pid).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx) = ABI.nonDupMarker) :
    (txAccSpecs c ms sg)[idx].isDup = false := by
  have hSlot := (hB.valid_input pid).slotsValid idx hi
  unfold ValidAccSlot at hSlot
  cases hDup : (txAccSpecs c ms sg)[idx].isDup with
  | false => rfl
  | true =>
    simp only [hDup, ↓reduceIte] at hSlot
    exact absurd (hSlot.1.symm.trans hMk) hSlot.2

theorem amm_pres_u8 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixData : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) {post : SvmState}
    {h0 : 0 < n} (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = AmmOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩) {off : UInt64}
    (hFit : off.toNat < 1856)
    (hMem : post.mem (b.dataPtr 0 + off) = b.sPre.mem (b.dataPtr 0 + off)) :
    byteArrayRead ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data off.toNat =
      byteArrayRead (b.acct ⟨0, h0⟩).data off.toNat := by
  have hS : AmmOff.size.toNat = 1856 := rfl
  rw [slotReadback_readU8_u64 rb (by omega)]
  change post.mem (b.dataPtr 0 + off) = _
  rw [hMem]
  exact sPre_readU8_u64 b hNd0 (by omega)

theorem amm_pres_u32 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixData : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) {post : SvmState}
    {h0 : 0 < n} (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = AmmOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩) {off : UInt64}
    (hFit : off.toNat + 4 ≤ 1856)
    (hD : (b.dataPtr 0).toNat + 1856 < 2 ^ 64)
    (hMem : ∀ x : Ptr, (b.dataPtr 0).toNat + off.toNat ≤ x.toNat →
      x.toNat < (b.dataPtr 0).toNat + off.toNat + 4 → post.mem x = b.sPre.mem x) :
    byteArrayReadU32 ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data off.toNat =
      byteArrayReadU32 (b.acct ⟨0, h0⟩).data off.toNat := by
  have hS : AmmOff.size.toNat = 1856 := rfl
  have hR : post.readU32 (b.dataPtr 0 + off) = b.sPre.readU32 (b.dataPtr 0 + off) := by
    apply readU32_eq_of_mem_eq
    intro k hk
    have hA : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hX := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 0 + off) (k := k) (by omega)
    exact hMem _ (by omega) (by omega)
  rw [slotReadback_readU32_u64 rb (by omega), hR, sPre_readU32_u64 b hNd0 (by omega)]

theorem amm_pres_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixData : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) {post : SvmState}
    {h0 : 0 < n} (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = AmmOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩) {off : UInt64}
    (hFit : off.toNat + 8 ≤ 1856)
    (hD : (b.dataPtr 0).toNat + 1856 < 2 ^ 64)
    (hMem : ∀ x : Ptr, (b.dataPtr 0).toNat + off.toNat ≤ x.toNat →
      x.toNat < (b.dataPtr 0).toNat + off.toNat + 8 → post.mem x = b.sPre.mem x) :
    byteArrayReadU64 ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data off.toNat =
      byteArrayReadU64 (b.acct ⟨0, h0⟩).data off.toNat := by
  have hS : AmmOff.size.toNat = 1856 := rfl
  have hR : post.readU64 (b.dataPtr 0 + off) = b.sPre.readU64 (b.dataPtr 0 + off) := by
    apply readU64_eq_of_mem_eq
    intro k hk
    have hA : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hX := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 0 + off) (k := k) (by omega)
    exact hMem _ (by omega) (by omega)
  rw [slotReadback_readU64_u64 rb (by omega), hR, sPre_readU64_u64 b hNd0 (by omega)]

theorem amm_pres_pubkey {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixData : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ixData pid n) {post : SvmState}
    {h0 : 0 < n} (hNd0 : b.nonDup ⟨0, h0⟩ = true)
    (hSz : (b.acct ⟨0, h0⟩).data.size = AmmOff.size.toNat)
    (rb : SlotReadback b post ⟨0, h0⟩) {off : UInt64}
    (hFit : off.toNat + 32 ≤ 1856)
    (hD : (b.dataPtr 0).toNat + 1856 < 2 ^ 64)
    (hMem : ∀ x : Ptr, (b.dataPtr 0).toNat + off.toNat ≤ x.toNat →
      x.toNat < (b.dataPtr 0).toNat + off.toNat + 32 → post.mem x = b.sPre.mem x) :
    byteArrayReadPubkey ((commitTx c ms sg post).acctOrEmpty (b.key ⟨0, h0⟩)).data off.toNat =
      byteArrayReadPubkey (b.acct ⟨0, h0⟩).data off.toNat := by
  have hS : AmmOff.size.toNat = 1856 := rfl
  have hA : (b.dataPtr 0 + off).toNat = (b.dataPtr 0).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hR : readPubkey post (b.dataPtr 0 + off) = readPubkey b.sPre (b.dataPtr 0 + off) := by
    apply readPubkey_eq_of_memEqRange (by omega)
    intro x hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have ⟨hxLo, hxHi⟩ : (b.dataPtr 0 + off).toNat ≤ x.toNat ∧
        x.toNat < (b.dataPtr 0 + off).toNat + 32 := hx
    exact hMem x (by omega) (by omega)
  rw [slotReadback_readPubkey_u64 rb (by omega), hR, sPre_readPubkey_u64 b hNd0 (by omega)]

/-! ### Promise A1: `InitOracleAmm` (Op 0) -/

theorem oracleAmmInitPinsPortfolioMarketsAndFrame_proved :
    OracleAmmInitPinsPortfolioMarketsAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [oracleAmm_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParseIx := parseIxOnly_of_bounds hB (pid := pid)
  have hAcc0Eq : accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 = ACC_MEM_LO + 8 := by
    have hOff0 : accOffsetNat (txAccSpecs c ms sg) 0 = 0 := by
      cases txAccSpecs c ms sg with
      | nil => rfl
      | cons _ _ => rfl
    unfold accPtr
    rw [hOff0]
    exact UInt64.add_zero _
  -- Extract `6 ≤ ms.length` and `nonDup` markers on slots 0, 1, 2
  have hPreExtract : 6 ≤ ms.length ∧ 64 ≤ ixData.size ∧
      ∃ lpV percV feedV,
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
            (serializeTx c ms sg ixData pid) =
          .ok lpV (serializeTx c ms sg ixData pid) ∧
        AccountView.nextCursor lpV (serializeTx c ms sg ixData pid) =
          .ok percV (serializeTx c ms sg ixData pid) ∧
        AccountView.nextCursor percV (serializeTx c ms sg ixData pid) =
          .ok feedV (serializeTx c ms sg ixData pid) ∧
        (serializeTx c ms sg ixData pid).readU8
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) = ABI.nonDupMarker ∧
        (serializeTx c ms sg ixData pid).readU8 lpV = ABI.nonDupMarker ∧
        (serializeTx c ms sg ixData pid).readU8 percV = ABI.nonDupMarker := by
    have hCopy := hDisp
    unfold handleInitOracleAmm at hCopy
    obtain ⟨⟨n', ctx', ix', pid'⟩, s0, hP, hCopy⟩ := step_bind hCopy
    cases hParseIx.symm.trans hP
    obtain ⟨_, sR1, hR1, hCopy⟩ := step_bind hCopy
    have hSR1 := ReadOnly.require _ _ hR1
    rw [hSR1] at hR1 hCopy
    have ⟨hN6, hIx64⟩ : 6 ≤ ms.length ∧ 64 ≤ ixData.size := by
      obtain ⟨hb, _⟩ := require_ok hR1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have h1 := UInt64.le_iff_toNat_le.mp hb.1
      have h2 := UInt64.le_iff_toNat_le.mp hb.2
      have hMs := msLen_toNat_of_bounds hB
      have hIx := ixLen_toNat_of_bounds hB
      have h6 : (6 : UInt64).toNat = 6 := rfl
      have h64 : (64 : UInt64).toNat = 64 := rfl
      exact ⟨by omega, by omega⟩
    obtain ⟨lpV, sN1, hN1, hCopy⟩ := step_bind hCopy
    have hNextRo : ∀ (p : Ptr) {s a t}, AccountView.nextCursor p s = .ok a t → t = s := by
      intro p s a t h
      unfold AccountView.nextCursor at h
      obtain ⟨_, _, h1, h⟩ := step_bind h
      cases h1
      split at h
      · obtain ⟨_, _, h2, h⟩ := step_bind h
        cases h2
        cases h
        rfl
      · cases h
        rfl
    have hSN1 := hNextRo _ hN1
    rw [hSN1] at hN1 hCopy
    obtain ⟨percV, sN2, hN2, hCopy⟩ := step_bind hCopy
    have hSN2 := hNextRo _ hN2
    rw [hSN2] at hN2 hCopy
    obtain ⟨feedV, sN3, hN3, hCopy⟩ := step_bind hCopy
    have hSN3 := hNextRo _ hN3
    rw [hSN3] at hN3 hCopy
    obtain ⟨_, _, hL0, hCopy⟩ := step_bind hCopy
    cases hL0
    obtain ⟨_, _, hL1, hCopy⟩ := step_bind hCopy
    cases hL1
    obtain ⟨_, _, hL2, hCopy⟩ := step_bind hCopy
    cases hL2
    obtain ⟨_, _, hR2, _⟩ := step_bind hCopy
    obtain ⟨hb, _⟩ := require_ok hR2
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hN6, hIx64, lpV, percV, feedV, hN1, hN2, hN3, hb.1.1, hb.1.2, hb.2⟩
  obtain ⟨hLen6, hIx64, lpV, percV, feedV, hN1, hN2, hN3, hM0, hM1, hM2⟩ := hPreExtract
  have hLen3 : 3 ≤ ms.length := by omega
  -- Connect cursor steps to `accPtr` via trivial raw bundle `b0`
  let b0 : TxSlotBundle c ms sg ixData pid 3 :=
    { hB := hB
      hLen := hLen3
      nonDup := fun _ => false
      hNonDup := fun _ h => by cases h }
  have hChain0 := b0.nextCursor_chain_ok.1
  have hSlot0 : b0.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := rfl
  have hLpEq : lpV = b0.slotPtr 1 := by
    have h := hChain0 0 (by decide)
    exact (SvmStep.ok.inj (hN1.symm.trans h)).1
  have hPercEq : percV = b0.slotPtr 2 := by
    have h := hChain0 1 (by decide)
    rw [← hLpEq] at h
    exact (SvmStep.ok.inj (hN2.symm.trans h)).1
  have hNd0Spec : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false :=
    nonDup_of_marker hB (by
      rw [txAccSpecs_length]
      omega) hM0
  have hNd1Spec : ((txAccSpecs c ms sg)[1]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false :=
    nonDup_of_marker hB (by
      rw [txAccSpecs_length]
      omega) (hLpEq ▸ hM1)
  have hNd2Spec : ((txAccSpecs c ms sg)[2]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false :=
    nonDup_of_marker hB (by
      rw [txAccSpecs_length]
      omega) (hPercEq ▸ hM2)
  cases ms with
  | nil => simp at hLen3
  | cons ctx r0 =>
    cases r0 with
    | nil => simp at hLen3
    | cons lpPfl r1 =>
      cases r1 with
      | nil => simp at hLen3
      | cons percProg rest =>
        let b := mkBundle3 hB hLen3 hNd0Spec hNd1Spec hNd2Spec (pid := pid)
        have hNd0 : b.nonDup 0 = true := rfl
        have hNd1 : b.nonDup 1 = true := rfl
        have hNd2 : b.nonDup 2 = true := rfl
        have hInfo0 := b.slot_info hNd0
        have hInfo1 := b.slot_info hNd1
        have hInfo2 := b.slot_info hNd2
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
        have hBSlot0 : b.slotPtr 0 = accPtr ACC_MEM_LO
            (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 0 := rfl
        have hBSlot1 : b.slotPtr 1 = lpV := hLpEq.symm
        have hBSlot2 : b.slotPtr 2 = percV := hPercEq.symm
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hA1856 : AmmOff.size.toNat = 1856 := rfl
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        -- Extract `dataLen == 1856` first so we know `slotPtr 0 + 88 + 1856 < slotPtr 1`
        have hSz0Pre : (c.acctOrEmpty ctx.key).data.size = 1856 := by
          have hCopy := hDisp
          unfold handleInitOracleAmm at hCopy
          obtain ⟨_, _, hP, hCopy⟩ := step_bind hCopy
          cases hParseIx.symm.trans hP
          obtain ⟨_, _, hR1, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.require _ _ hR1] at hCopy
          obtain ⟨_, _, h1, hCopy⟩ := step_bind hCopy
          cases hN1.symm.trans h1
          obtain ⟨_, _, h2, hCopy⟩ := step_bind hCopy
          cases hN2.symm.trans h2
          obtain ⟨_, _, h3, hCopy⟩ := step_bind hCopy
          cases hN3.symm.trans h3
          obtain ⟨_, _, h4, hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h4).2.symm] at hCopy
          obtain ⟨_, _, h5, hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h5).2.symm] at hCopy
          obtain ⟨_, _, h6, hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h6).2.symm] at hCopy
          obtain ⟨_, _, hR2, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.require _ _ hR2] at hCopy
          obtain ⟨_, _, h7, hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h7).2.symm] at hCopy
          obtain ⟨_, _, hR3, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.require _ _ hR3] at hCopy
          obtain ⟨_, _, h8', hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h8').2.symm] at hCopy
          obtain ⟨_, _, hR4, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.require _ _ hR4] at hCopy
          obtain ⟨_, _, h9, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.pubkeyEq' _ _ h9] at hCopy
          obtain ⟨_, _, hR5, hCopy⟩ := step_bind hCopy
          rw [ReadOnly.require _ _ hR5] at hCopy
          obtain ⟨_, _, h10, hCopy⟩ := step_bind hCopy
          rw [(SvmStep.ok.inj h10).2.symm] at hCopy
          obtain ⟨_, _, hR6, _⟩ := step_bind hCopy
          obtain ⟨hb, _⟩ := require_ok hR6
          have hLenU64 : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU64
              (b.slotPtr 0 + ABI.accDataLenOffset) = AmmOff.size := by
            have hEq := (SvmStep.ok.inj h10).1
            exact hEq.trans (beq_iff_eq.mp hb)
          have hE := hInfo0.2.2.2.2.2.2.1.symm.trans hLenU64
          have hN := congrArg UInt64.toNat hE
          have hL := hB.2.1 ctx (by simp)
          have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          rw [u64_ofNat_small_toNat (by omega)] at hN
          exact hN
        have hSz0B : (b.acct 0).data.size = 1856 := hSz0Pre
        have hSz0F : (b.acct ⟨0, by decide⟩).data.size = 1856 := hSz0Pre
        -- Slot ordering gives disjointness of `keyPtr lpV` and `keyPtr percV` from `[d, d+1856)`
        have hEnd0Le1 : (b.slotPtr 0).toNat + 88 + 1856 ≤ (b.slotPtr 1).toNat := by
          have hLt : 0 < (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg).length := by
            rw [txAccSpecs_length]
            omega
          have hP0 := (hB.valid_input pid).accPtr_toNat (Nat.le_of_lt hLt)
          have hP1 := (hB.valid_input pid).accPtr_toNat (Nat.succ_le_of_lt hLt)
          have hSucc := accOffsetNat_succ hLt
          change (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1).toNat =
            ACC_MEM_LO.toNat + 8 +
              accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1 at hP1
          change accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1 =
            accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 0 + _ at hSucc
          have hDL0 : ((txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg)[0]'hLt).dataLen =
              (1856 : UInt64) := by
            show UInt64.ofNat (c.acctOrEmpty ctx.key).data.size = 1856
            rw [hSz0Pre]
            rfl
          have hStr : ((txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg)[0]'hLt).stride.toNat =
              12192 := by
            simp only [SerializedAccSpec.stride, hNd0Spec, Bool.false_eq_true, ↓reduceIte, hDL0]
            decide
          change (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 0).toNat +
              88 + 1856 ≤
            (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1).toNat
          omega
        have hEnd1Le2 : (b.slotPtr 1).toNat ≤ (b.slotPtr 2).toNat := by
          have hLt : 1 < (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg).length := by
            rw [txAccSpecs_length]
            omega
          have hP1 := (hB.valid_input pid).accPtr_toNat (Nat.le_of_lt hLt)
          have hP2 := (hB.valid_input pid).accPtr_toNat (Nat.succ_le_of_lt hLt)
          have hSucc := accOffsetNat_succ hLt
          change (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 2).toNat =
            ACC_MEM_LO.toNat + 8 +
              accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 2 at hP2
          change accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 2 =
            accOffsetNat (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1 + _ at hSucc
          change (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 1).toNat ≤
            (accPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) 2).toNat
          omega
        have hKey1 : (keyPtr lpV).toNat = (b.slotPtr 1).toNat + 8 := by
          rw [← hBSlot1]
          change (b.slotPtr 1 + 8).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h8]
            omega), h8]
        have hKey2 : (keyPtr percV).toNat = (b.slotPtr 2).toNat + 8 := by
          rw [← hBSlot2]
          change (b.slotPtr 2 + 8).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h8]
            omega), h8]
        have hStackHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have hAccLo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := by
          rw [hBSlot0, hAcc0Eq]
          decide
        have hSpLo : 1200 ≤ (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).stackSp.toNat := by
          show 1200 ≤ STACK_MEM_HI.toNat
          decide
        have hSpNe : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).stackSp - 40 ≠ 0 := by
          show STACK_MEM_HI - 40 ≠ 0
          decide
        have hSpHi : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).stackSp.toNat ≤
            STACK_MEM_HI.toNat := by
          show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
          decide
        have hDjLp : spansDisjoint (dataPtr (b.slotPtr 0)) 1856 (keyPtr lpV) 32 := by
          unfold spansDisjoint
          have h1856 : (1856 : UInt64).toNat = 1856 := rfl
          change (b.dataPtr 0).toNat + _ ≤ _ ∨ _
          omega
        have hDjPerc : spansDisjoint (dataPtr (b.slotPtr 0)) 1856 (keyPtr percV) 32 := by
          unfold spansDisjoint
          have h1856 : (1856 : UInt64).toNat = 1856 := rfl
          change (b.dataPtr 0).toNat + _ ≤ _ ∨ _
          omega
        obtain ⟨hSig, hWr, hOwn, hLen, hMag0, hLpNz, hExec, hPercNe,
          hNM1, hNM8, hIxLen, hBase1, hRedLe, hBaseDen, hCrossLe, hSkewDen, hEvPlus, hUtil1, hUtilMax,
          hPMag, hPStat, hPLp, hPPerc, hPAllow, hPBase, hPRed, hPSkew, hPCd, hPStart,
          hPExReq, hPExUnl, hFrame⟩ :=
          initOracleAmm_svm hParseIx hN1 hN2 hN3 hDisp (by
            change (b.dataPtr 0).toNat + 1856 < 2 ^ 64
            omega) hAccLo0 (by omega) (by omega) hDjLp hDjPerc (by omega) (by omega)
            hSpLo hSpNe hSpHi
        -- Translate pre-state properties & frame
        have hCtxSig : ctx.key ∈ sg := hInfo0.2.2.2.2.2.2.2.1.mp hSig
        have hCtxWr : metaIsWritable (ctx :: lpPfl :: percProg :: rest) ctx.key = true :=
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr
        have hCtxOwn : (c.acctOrEmpty ctx.key).owner = pid :=
          hInfo0.2.2.2.2.1.symm.trans (hOwn.trans b.lift_progId)
        have hC0Mag : (readAmmCtx (c.acctOrEmpty ctx.key).data).ret.magic = 0 := by
          change byteArrayReadU32 (b.acct 0).data 0 = 0
          have hRd := sPre_readU32_data b hNd0 (off := 0) (by
            rw [hSz0B]
            decide)
          have hZ : b.dataPtr 0 + UInt64.ofNat 0 = b.dataPtr 0 := UInt64.add_zero _
          change b.sPre.readU32 (b.dataPtr 0 + UInt64.ofNat 0) = _ at hRd
          rw [hZ] at hRd
          exact hRd.symm.trans hMag0
        have hLpKeyNz : lpPfl.key ≠ Pubkey.zero := by
          have h1 := hInfo1.2.2.2.1
          rw [hBSlot1] at h1
          intro hEq
          exact hLpNz (h1.trans hEq)
        have hPercExec : (c.acctOrEmpty percProg.key).executable = true := by
          have hLt2 : 2 < (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg).length := by
            rw [txAccSpecs_length]
            omega
          have hSlot2 := (hB.valid_input pid).slotsValid 2 hLt2
          unfold ValidAccSlot at hSlot2
          rw [hNd2Spec] at hSlot2
          simp only [Bool.false_eq_true, ↓reduceIte] at hSlot2
          have hExByte : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU8
              (b.slotPtr 2 + ABI.accIsExecutableOffset) =
              ((txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg)[2]'hLt2).isExecutable :=
            hSlot2.2.2.2.1
          have hSpecEx : ((txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg)[2]'hLt2).isExecutable =
              if (c.acctOrEmpty percProg.key).executable then 1 else 0 := by
            have hNd2' := hNd2Spec
            unfold txAccSpecs at hNd2' ⊢
            simp only [txAccSpecsAux, List.reverse_nil, List.reverse_cons, List.nil_append,
              List.cons_append, findKeyIdx, List.getElem_cons_succ, List.getElem_cons_zero] at hNd2' ⊢
            cases h2 : (ctx.key == percProg.key)
            · cases h3 : (lpPfl.key == percProg.key)
              · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
              · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, Option.map_some] at hNd2'
                cases hNd2'
            · simp only [h2, ↓reduceIte] at hNd2'
              cases hNd2'
          rw [← hBSlot2] at hExec
          have hNe0 : (if (c.acctOrEmpty percProg.key).executable then (1 : UInt8) else 0) ≠ 0 := by
            rw [← hSpecEx, ← hExByte]
            exact hExec
          cases hEx : (c.acctOrEmpty percProg.key).executable
          · rw [hEx] at hNe0
            exact absurd rfl hNe0
          · rfl
        have hPercNePid : percProg.key ≠ pid := by
          have h2 := hInfo2.2.2.2.1
          rw [hBSlot2] at h2
          intro hEq
          exact hPercNe (h2.trans (hEq.trans b.lift_progId.symm))
        -- Ix field readbacks
        have hIxSize := ixLen_toNat_of_bounds hB
        have hNMEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU8
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 2) =
            byteArrayRead ixData 2 := ixByte_u64 hB (off := 2) (by
              change 2 < _
              omega)
        have hBaseEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 4) =
            byteArrayReadU64 ixData 4 := ixU64_u64 hB (off := 4) (by
              change 4 + 8 ≤ _
              omega)
        have hRedEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 12) =
            byteArrayReadU64 ixData 12 := ixU64_u64 hB (off := 12) (by
              change 12 + 8 ≤ _
              omega)
        have hSkewEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 20) =
            byteArrayReadU64 ixData 20 := ixU64_u64 hB (off := 20) (by
              change 20 + 8 ≤ _
              omega)
        have hUtilEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU64
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 44) =
            byteArrayReadU64 ixData 44 := ixU64_u64 hB (off := 44) (by
              change 44 + 8 ≤ _
              omega)
        have hCrossEq : (serializeTx c (ctx :: lpPfl :: percProg :: rest) sg ixData pid).readU16
            (afterAccsPtr ACC_MEM_LO (txAccSpecs c (ctx :: lpPfl :: percProg :: rest) sg) + 8 + 52) =
            byteArrayReadU16 ixData 52 := ixU16_u64 hB (off := 52) (by
              change 52 + 2 ≤ _
              omega)
        rw [hNMEq] at hNM1 hNM8 hIxLen hPAllow
        rw [hIxSize] at hIxLen
        rw [hBaseEq] at hBase1 hRedLe hBaseDen hCrossLe hEvPlus hPBase
        rw [hRedEq] at hRedLe hEvPlus hPRed
        rw [hSkewEq] at hSkewDen hEvPlus hPSkew
        rw [hUtilEq] at hUtil1 hUtilMax
        rw [hCrossEq] at hCrossLe hEvPlus
        have hFrameM : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
          intro x hx
          apply hFrame x
          rintro (hSt | hIn)
          · exact hx (Or.inl hSt)
          · exact hx (Or.inr ⟨hIn.1, by
              change x.toNat < (b.dataPtr 0).toNat + (c.acctOrEmpty ctx.key).data.size
              rw [hSz0Pre]
              exact hIn.2⟩)
        have hrb := slot0_readback_of_frame b (by decide) hLive hNd0 hCtxWr (by
          change 0 < (c.acctOrEmpty ctx.key).data.size
          omega) hFrameM
        let ctx' := (commitTx c (ctx :: lpPfl :: percProg :: rest) sg post).acctOrEmpty
          (b.key ⟨0, by decide⟩)
        have hCtxEq : (commitTx c (ctx :: lpPfl :: percProg :: rest) sg post).accts ctx.key =
            some ctx' := hrb.lookup
        have hFrameAll : ∀ k, k ≠ ctx.key →
            (commitTx c (ctx :: lpPfl :: percProg :: rest) sg post).accts k = c.accts k :=
          fun k hNe => commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrameM hNe
        rw [runOracleAmm, hChain]
        refine ⟨ctx, lpPfl, percProg, rest, ctx', rfl,
          hCtxSig, hCtxWr, hCtxOwn, hSz0Pre, hC0Mag, hLpKeyNz, hPercExec, hPercNePid,
          hNM1, hNM8, hIxLen, hBase1, hRedLe, hBaseDen, hCrossLe, hSkewDen, hEvPlus, hUtil1, hUtilMax,
          hCtxEq, hrb.owner_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFrameAll⟩
        · change byteArrayReadU32 ctx'.data AmmOff.magic.toNat = MAGIC_MRET
          rw [slotReadback_readU32_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPMag
        · change byteArrayReadU32 ctx'.data AmmOff.status.toNat = 0
          rw [slotReadback_readU32_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPStat
        · change byteArrayReadPubkey ctx'.data AmmOff.lpPfl.toNat = lpPfl.key
          rw [slotReadback_readPubkey_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPLp.trans (hBSlot1 ▸ hInfo1.2.2.2.1)
        · change byteArrayReadPubkey ctx'.data AmmOff.percolatorProg.toNat = percProg.key
          rw [slotReadback_readPubkey_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPPerc.trans (hBSlot2 ▸ hInfo2.2.2.2.1)
        · change byteArrayRead ctx'.data AmmOff.allowedCount.toNat = byteArrayRead ixData 2
          rw [slotReadback_readU8_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPAllow
        · change byteArrayReadU64 ctx'.data AmmOff.baseSpreadBps.toNat = byteArrayReadU64 ixData 4
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPBase
        · change byteArrayReadU64 ctx'.data AmmOff.reduceSpreadBps.toNat = byteArrayReadU64 ixData 12
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPRed
        · change byteArrayReadU64 ctx'.data AmmOff.maxSkewBps.toNat = byteArrayReadU64 ixData 20
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPSkew
        · change byteArrayReadU64 ctx'.data AmmOff.cooldownSlots.toNat ≤ MAX_AMM_COOLDOWN
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPCd
        · change byteArrayReadU64 ctx'.data AmmOff.startSlot.toNat = c.slot
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPStart
        · change byteArrayReadU64 ctx'.data AmmOff.exitRequestSlot.toNat = 0
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPExReq
        · change byteArrayReadU64 ctx'.data AmmOff.exitUnlockSlot.toNat = 0
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPExUnl

/-! ### Promise A2: `OracleAmmQuote` (Op 2) -/

theorem oracleAmmQuoteAuthRiskReturnAndFrame_proved :
    OracleAmmQuoteAuthRiskReturnAndFrame := by
  intro c pid ms sg ixData hB hLive hPos hOp hOk
  obtain ⟨post, hDisp⟩ := exec_ok_iff_dispatch.mp hOk
  have hChain := exec_ok_chain hDisp
  rw [oracleAmm_dispatch_eq hB hPos, hOp] at hDisp
  simp only [beq_self_eq_true, ↓reduceIte] at hDisp
  have hParse : ∃ ctxV feedV lpV ixS pidV,
      Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ixData pid) =
        .ok (ctxV, feedV, lpV, ixS, pidV) (serializeTx c ms sg ixData pid) := by
    unfold handleOracleAmmQuote at hDisp
    obtain ⟨⟨ctxV, feedV, lpV, ixS, pidV⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctxV, feedV, lpV, ixS, pidV,
      by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, feedV, lpV, ixS, pidV, hParse⟩ := hParse
  have hv := hB.valid_input pid
  obtain ⟨_, hLenS, hA0, hA1, hA2, hIxEq, hPidEq, hNd0', hNd1', hNd2'⟩ := hv.parseStrict3_ok hParse
  have hLen3 : 3 ≤ ms.length := by simpa [txAccSpecs_length] using hLenS
  cases ms with
  | nil => simp at hLen3
  | cons ctx r0 =>
    cases r0 with
    | nil => simp at hLen3
    | cons feedAcc r1 =>
      cases r1 with
      | nil => simp at hLen3
      | cons lpPfl rest =>
        let b := mkBundle3 hB hLen3 hNd0' hNd1' hNd2' (pid := pid)
        have hNd0 : b.nonDup 0 = true := rfl
        have hNd1 : b.nonDup 1 = true := rfl
        have hNd2 : b.nonDup 2 = true := rfl
        change ctxV = b.slotPtr 0 at hA0
        change feedV = b.slotPtr 1 at hA1
        change lpV = b.slotPtr 2 at hA2
        have hInfo0 := b.slot_info hNd0
        have hInfo1 := b.slot_info hNd1
        have hInfo2 := b.slot_info hNd2
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hInfo0 hInfo1 hInfo2
        have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h40 : (40 : UInt64).toNat = 40 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hStackHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        have hFeedK : (keyPtr feedV).toNat = (b.slotPtr 1).toNat + 8 := by
          rw [hA1]
          change (b.slotPtr 1 + 8).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h8]
            omega), h8]
        have hFeedO : (ownerPtr feedV).toNat = (b.slotPtr 1).toNat + 40 := by
          rw [hA1]
          change (b.slotPtr 1 + 40).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h40]
            omega), h40]
        obtain ⟨mSlot, hIx80, hWr, hOwn, hLen, hMag, hK1, hMode, hQtyPos, hMarkPos,
          hNAGe1, hNALe8, hMSlotNat, hMidEq, hLpOwn, hLpLen, hLpMag, hLpDex, hLpCtx, hLpKey,
          hFK, hFO, hPMag, hPStat, hPSeq, hPPos, hPMax, hFQty, hFMax, hMidPres, hFrame, hBody⟩ :=
          quoteOracleAmm_svm hParse hDisp (by
            rw [hA0]
            omega) (by
            rw [hA0]
            omega) (by omega) (by omega) (by omega) (by omega) (by
            show 384 ≤ STACK_MEM_HI.toNat
            decide) (by
            show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
            decide)
        -- Account sizes
        have hSz0 : (c.acctOrEmpty ctx.key).data.size = AmmOff.size.toNat := by
          rw [hA0] at hLen
          have hE := hInfo0.2.2.2.2.2.2.1.symm.trans hLen
          have hN := congrArg UInt64.toNat hE
          have hL := hB.2.1 ctx (by simp)
          have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          rw [u64_ofNat_small_toNat (by omega)] at hN
          exact hN
        have hSz2 : (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat := by
          rw [hA2] at hLpLen
          have hE := hInfo2.2.2.2.2.2.2.1.symm.trans hLpLen
          have hN := congrArg UInt64.toNat hE
          have hL := hB.2.1 lpPfl (by simp)
          have hRd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
          rw [u64_ofNat_small_toNat (by omega)] at hN
          exact hN
        have hA1856 : AmmOff.size.toNat = 1856 := rfl
        have hPflSz : PflOff.size.toNat = 976 := rfl
        have hSz0B : (b.acct 0).data.size = 1856 := hSz0
        have hSz0F : (b.acct ⟨0, by decide⟩).data.size = 1856 := hSz0
        have hSz2B : (b.acct 2).data.size = 976 := hSz2
        have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
          change (b.slotPtr 0 + 88).toNat = _
          rw [u64_add_toNat_noWrap (by
            rw [h88]
            omega), h88]
        -- Ix readbacks
        have hIxSize : ixS.len.toNat = ixData.size := by
          rw [hIxEq]
          exact ixLen_toNat_of_bounds hB
        have hIx80' : 80 ≤ ixData.size := hIxSize ▸ hIx80
        have hIxPtrSpan := ixPtr_span_of_bounds hB
        have hIxPtrEq : ixS.ptr = afterAccsPtr ACC_MEM_LO
            (txAccSpecs c (ctx :: feedAcc :: lpPfl :: rest) sg) + 8 := by
          rw [hIxEq]
        have hIx1 : b.sPre.readU8 (ixS.ptr + 1) = byteArrayRead ixData 1 := by
          rw [hIxPtrEq]
          exact ixByte_u64 hB (off := 1) (by
            change 1 < _
            omega)
        have hIx24 : b.sPre.readU64 (ixS.ptr + 24) = byteArrayReadU64 ixData 24 := by
          rw [hIxPtrEq]
          exact ixU64_u64 hB (off := 24) (by
            change 24 + 8 ≤ _
            omega)
        have hIx32 : b.sPre.readU8 (ixS.ptr + 32) = byteArrayRead ixData 32 := by
          rw [hIxPtrEq]
          exact ixByte_u64 hB (off := 32) (by
            change 32 < _
            omega)
        have hIx33 : b.sPre.readU8 (ixS.ptr + 32 + 1) = byteArrayRead ixData 33 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixByte_u64 hB (off := 33) (by
            change 33 < _
            omega)
        have hIx34 : b.sPre.readU8 (ixS.ptr + 32 + 2) = byteArrayRead ixData 34 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixByte_u64 hB (off := 34) (by
            change 34 < _
            omega)
        have hIx40 : b.sPre.readU64 (ixS.ptr + 32 + 8) = byteArrayReadU64 ixData 40 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixU64_u64 hB (off := 40) (by
            change 40 + 8 ≤ _
            omega)
        have hIx48 : b.sPre.readU64 (ixS.ptr + 32 + 16) = byteArrayReadU64 ixData 48 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixU64_u64 hB (off := 48) (by
            change 48 + 8 ≤ _
            omega)
        have hIx64 : b.sPre.readU64 (ixS.ptr + 32 + 32) = byteArrayReadU64 ixData 64 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixU64_u64 hB (off := 64) (by
            change 64 + 8 ≤ _
            omega)
        have hIx72 : b.sPre.readU64 (ixS.ptr + 32 + 40) = byteArrayReadU64 ixData 72 := by
          rw [hIxPtrEq, UInt64.add_assoc]
          exact ixU64_u64 hB (off := 72) (by
            change 72 + 8 ≤ _
            omega)
        -- Pre-state slot0 & slot2 readbacks
        rw [hA0] at hWr hOwn hMag hNAGe1 hNALe8 hMSlotNat hMidEq hLpOwn hLpDex hLpCtx hLpKey
        rw [hA0] at hFK hFO hPMag hPStat hPSeq hPPos hPMax hFQty hFMax hMidPres hFrame hBody
        have hDpEq : dataPtr (b.slotPtr 0) = b.dataPtr 0 := rfl
        rw [hDpEq] at hMidPres
        rw [hA1] at hFK hFO hBody
        rw [hA2] at hLpOwn hLpMag hLpDex hLpCtx hLpKey hBody
        rw [hPidEq] at hOwn
        have hC0Allow : b.sPre.readU8 (b.dataPtr 0 + AmmOff.allowedCount) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).allowedCount :=
          sPre_readU8_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hC0Mag : (readAmmCtx (c.acctOrEmpty ctx.key).data).ret.magic = MAGIC_MRET := by
          change byteArrayReadU32 (b.acct ⟨0, by decide⟩).data AmmOff.magic.toNat = MAGIC_MRET
          exact (sPre_readU32_u64 b hNd0 (by
            rw [hSz0B]
            decide)).symm.trans hMag
        have hC0LpPfl : readPubkey b.sPre (b.dataPtr 0 + AmmOff.lpPfl) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).lpPfl :=
          sPre_readPubkey_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hC0Dex : readPubkey b.sPre (b.dataPtr 0 + AmmOff.dex) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).dex :=
          sPre_readPubkey_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hC0Perc : readPubkey b.sPre (b.dataPtr 0 + AmmOff.percolatorProg) =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).percolatorProg :=
          sPre_readPubkey_u64 b hNd0 (by
            rw [hSz0B]
            decide)
        have hMSlot8 : mSlot.toNat < 8 := by
          have h8L : MAX_LEGS.toNat = 8 := rfl
          omega
        have hMidS : readAmmAllowed (c.acctOrEmpty ctx.key).data mSlot.toNat = byteArrayReadU64 ixData 40 := by
          unfold readAmmAllowed
          have hOffEq : AmmOff.allowedMarkets + mSlot * 8 =
              UInt64.ofNat (AmmOff.allowedMarkets.toNat + mSlot.toNat * 8) := by
            apply UInt64.toNat_inj.mp
            have h176 : AmmOff.allowedMarkets.toNat = 176 := rfl
            have hM : (mSlot * 8).toNat = mSlot.toNat * 8 := by
              rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
            rw [u64_add_toNat_noWrap (by omega), u64_ofNat_small_toNat (by omega), hM]
          have hRd := sPre_readU64_data b hNd0 (off := AmmOff.allowedMarkets.toNat + mSlot.toNat * 8)
            (by
              rw [hSz0B]
              change 176 + mSlot.toNat * 8 + 8 ≤ 1856
              omega)
          rw [← hOffEq] at hRd
          exact hRd.symm.trans (hMidEq.trans hIx40)
        -- Slot `mSlot` field readbacks
        have hSlotOffEq : ∀ (fOff : UInt64), fOff.toNat < 184 →
            b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride + fOff =
              b.dataPtr 0 + UInt64.ofNat (AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
                fOff.toNat) := by
          intro fOff hf
          rw [UInt64.add_assoc, UInt64.add_assoc]
          apply congrArg (b.dataPtr 0 + ·)
          apply UInt64.toNat_inj.mp
          have h384 : AmmOff.slotsBase.toNat = 384 := rfl
          have h184 : AmmOff.slotStride.toNat = 184 := rfl
          have hM : (mSlot * AmmOff.slotStride).toNat = mSlot.toNat * 184 := by
            rw [UInt64.toNat_mul, h184, Nat.mod_eq_of_lt (by omega)]
          have hA : (mSlot * AmmOff.slotStride + fOff).toNat = mSlot.toNat * 184 + fOff.toNat := by
            rw [u64_add_toNat_noWrap (by omega), hM]
          rw [u64_add_toNat_noWrap (by
            rw [h384, hA]
            omega),
            u64_ofNat_small_toNat (by
              rw [h384, h184]
              omega), h384, h184, hA]
          omega
        have hFeedKey : feedAcc.key = readAmmSlotFeedAccount (c.acctOrEmpty ctx.key).data mSlot.toNat := by
          unfold readAmmSlotFeedAccount
          have hRd := sPre_readPubkey_data b hNd0
            (off := AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
              AmmSlotOff.feedAccount.toNat)
            (by
              have hFA : AmmSlotOff.feedAccount.toNat + 32 ≤ 184 := by decide
              have h384 : AmmOff.slotsBase.toNat = 384 := rfl
              have h184 : AmmOff.slotStride.toNat = 184 := rfl
              rw [hSz0B, h384, h184]
              omega)
          change readPubkey b.sPre (b.dataPtr 0 + _) = _ at hRd
          rw [← hSlotOffEq AmmSlotOff.feedAccount (by decide)] at hRd
          exact hInfo1.2.2.2.1.symm.trans (hFK.trans hRd)
        have hFeedOwn : (c.acctOrEmpty feedAcc.key).owner =
            readAmmSlotFeedOwner (c.acctOrEmpty ctx.key).data mSlot.toNat := by
          unfold readAmmSlotFeedOwner
          have hRd := sPre_readPubkey_data b hNd0
            (off := AmmOff.slotsBase.toNat + mSlot.toNat * AmmOff.slotStride.toNat +
              AmmSlotOff.feedOwner.toNat)
            (by
              have hFO : AmmSlotOff.feedOwner.toNat + 32 ≤ 184 := by decide
              have h384 : AmmOff.slotsBase.toNat = 384 := rfl
              have h184 : AmmOff.slotStride.toNat = 184 := rfl
              rw [hSz0B, h384, h184]
              omega)
          change readPubkey b.sPre (b.dataPtr 0 + _) = _ at hRd
          rw [← hSlotOffEq AmmSlotOff.feedOwner (by decide)] at hRd
          exact hInfo1.2.2.2.2.1.symm.trans (hFO.trans hRd)
        have hMaxFillS : b.sPre.readU64
            (b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.maxFillQty) =
            readAmmSlotMaxFill (c.acctOrEmpty ctx.key).data mSlot.toNat := by
          unfold readAmmSlotMaxFill
          rw [hSlotOffEq AmmSlotOff.maxFillQty (by decide)]
          exact sPre_readU64_data b hNd0 (by
            have hMF : AmmSlotOff.maxFillQty.toNat + 8 ≤ 184 := by decide
            have h384 : AmmOff.slotsBase.toNat = 384 := rfl
            have h184 : AmmOff.slotStride.toNat = 184 := rfl
            rw [hSz0B, h384, h184]
            omega)
        -- `lpPfl` header fields
        have hP0Mag : (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).magic = MAGIC_PORTFOLIO := by
          change byteArrayReadU32 (b.acct 2).data PflOff.magic.toNat = MAGIC_PORTFOLIO
          exact (sPre_readU32_u64 b hNd2 (by
            rw [hSz2B]
            decide)).symm.trans hLpMag
        have hP0Dex : (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).dex =
            (readAmmCtx (c.acctOrEmpty ctx.key).data).dex := by
          change byteArrayReadPubkey (b.acct 2).data PflOff.dex.toNat = _
          exact (sPre_readPubkey_u64 b hNd2 (by
            rw [hSz2B]
            decide)).symm.trans (hLpDex.trans hC0Dex)
        have hP0Ctx : (PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data).matcherCtx = ctx.key := by
          change byteArrayReadPubkey (b.acct 2).data PflOff.matcherCtx.toNat = ctx.key
          exact (sPre_readPubkey_u64 b hNd2 (by
            rw [hSz2B]
            decide)).symm.trans
            (hLpCtx.trans hInfo0.2.2.2.1)
        -- Commit frame & slot 0 readback
        have hFrameM : MemStackOr b.sPre post (inSpanNat (b.dataPtr 0) (b.acct 0).data.size) := by
          intro x hx
          apply hFrame x
          rintro (hSt | hIn)
          · exact hx (Or.inl hSt)
          · exact hx (Or.inr ⟨hIn.1, by
              change x.toNat < (b.dataPtr 0).toNat + (c.acctOrEmpty ctx.key).data.size
              rw [hSz0]
              exact hIn.2⟩)
        have hrb := slot0_readback_of_frame b (by decide) hLive hNd0
          (hInfo0.2.2.2.2.2.2.2.2.1.mp hWr) (by
            change 0 < (c.acctOrEmpty ctx.key).data.size
            omega) hFrameM
        let ctx' := (commitTx c (ctx :: feedAcc :: lpPfl :: rest) sg post).acctOrEmpty
          (b.key ⟨0, by decide⟩)
        have hCtxEq : (commitTx c (ctx :: feedAcc :: lpPfl :: rest) sg post).accts ctx.key =
            some ctx' := hrb.lookup
        have hFrameAll : ∀ k, k ≠ ctx.key →
            (commitTx c (ctx :: feedAcc :: lpPfl :: rest) sg post).accts k = c.accts k :=
          fun k hNe => commitTx_eq_of_slot0_data b (by decide) hLive hNd0 hFrameM hNe
        rw [runOracleAmm, hChain]
        refine ⟨ctx, feedAcc, lpPfl, rest, ctx', mSlot.toNat, rfl,
          hInfo0.2.2.2.2.2.2.2.2.1.mp hWr,
          hInfo0.2.2.2.2.1.symm.trans (hOwn.trans b.lift_progId),
          hC0Mag, hIx80', hIx1 ▸ hK1, hIx32 ▸ hMode, hIx48 ▸ hQtyPos, hIx64 ▸ hMarkPos,
          hC0Allow ▸ hNAGe1, hC0Allow ▸ hNALe8, hC0Allow ▸ hMSlotNat, hMidS,
          hInfo2.2.2.2.1.symm.trans (hLpKey.trans hC0LpPfl),
          hInfo2.2.2.2.2.1.symm.trans (hLpOwn.trans hC0Perc),
          hSz2, hP0Mag, hP0Dex, hP0Ctx, hFeedKey, hFeedOwn, hCtxEq, hrb.owner_eq,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFrameAll⟩
        · -- c'.ret = ⟨MAGIC_MRET, 0, reqSeq⟩
          have h1 : byteArrayReadU32 ctx'.data AmmOff.magic.toNat = MAGIC_MRET := by
            rw [slotReadback_readU32_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPMag
          have h2 : byteArrayReadU32 ctx'.data AmmOff.status.toNat = 0 := by
            rw [slotReadback_readU32_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPStat
          have h3 : byteArrayReadU64 ctx'.data AmmOff.seq.toNat = byteArrayReadU64 ixData 24 := by
            rw [slotReadback_readU64_u64 hrb (by
              rw [hSz0F]
              decide)]
            exact hPSeq.trans hIx24
          change MatcherReturnView.mk (byteArrayReadU32 ctx'.data AmmOff.magic.toNat)
            (byteArrayReadU32 ctx'.data AmmOff.status.toNat)
            (byteArrayReadU64 ctx'.data AmmOff.seq.toNat) =
            ⟨MAGIC_MRET, 0, byteArrayReadU64 ixData 24⟩
          rw [h1, h2, h3]
        · change 0 < byteArrayReadU64 ctx'.data AmmOff.quotesBase.toNat
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPPos
        · change byteArrayReadU64 ctx'.data AmmOff.quotesBase.toNat ≤ MAX_PRICE
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hPMax
        · change byteArrayReadU64 ctx'.data (AmmOff.quotesBase + 8).toNat ≤ byteArrayReadU64 ixData 48
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hIx48 ▸ hFQty
        · change byteArrayReadU64 ctx'.data (AmmOff.quotesBase + 8).toNat ≤ _
          rw [slotReadback_readU64_u64 hrb (by
            rw [hSz0F]
            decide)]
          exact hMaxFillS ▸ hFMax
        · have hBody' : oracleAmmQuoteBody (b.dataPtr 0)
              (b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride)
              (b.dataPtr 2) (b.slotPtr 1) (byteArrayReadU64 ixData 24)
              (byteArrayReadU64 ixData 40) (byteArrayReadU64 ixData 48)
              (byteArrayReadU64 ixData 64) (byteArrayReadU64 ixData 72) mSlot
              (b.sPre.readU8 (b.dataPtr 0 + AmmOff.allowedCount)).toUInt64
              (byteArrayRead ixData 32) (byteArrayRead ixData 33) (byteArrayRead ixData 34)
              b.sPre = .ok () post := by
            change oracleAmmQuoteBody (b.dataPtr 0)
              (b.dataPtr 0 + AmmOff.slotsBase + mSlot * AmmOff.slotStride)
              (b.dataPtr 2) (b.slotPtr 1) (b.sPre.readU64 (ixS.ptr + 24))
              (b.sPre.readU64 (ixS.ptr + 32 + 8)) (b.sPre.readU64 (ixS.ptr + 32 + 16))
              (b.sPre.readU64 (ixS.ptr + 32 + 32)) (b.sPre.readU64 (ixS.ptr + 32 + 40)) mSlot
              (b.sPre.readU8 (b.dataPtr 0 + AmmOff.allowedCount)).toUInt64
              (b.sPre.readU8 (ixS.ptr + 32)) (b.sPre.readU8 (ixS.ptr + 32 + 1))
              (b.sPre.readU8 (ixS.ptr + 32 + 2)) b.sPre = .ok () post at hBody
            rw [hIx24, hIx32, hIx33, hIx34, hIx40, hIx48, hIx64, hIx72] at hBody
            exact hBody
          exact oracleAmmQuoteContent_of_tx b hNd0 hNd1 hNd2 hSz0B hSz2 hMSlot8
            (hIx64 ▸ hMarkPos) hBody' hrb
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.lpPfl) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 80 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 80 + 32 at h2
                omega))
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.dex) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 112 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 112 + 32 at h2
                omega))
        · exact amm_pres_pubkey b hNd0 hSz0 hrb (off := AmmOff.percolatorProg) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 272 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 272 + 32 at h2
                omega))
        · exact amm_pres_u64 b hNd0 hSz0 hrb (off := AmmOff.baseSpreadBps) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 144 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 144 + 8 at h2
                omega))
        · exact amm_pres_u64 b hNd0 hSz0 hrb (off := AmmOff.reduceSpreadBps) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 152 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 152 + 8 at h2
                omega))
        · exact amm_pres_u64 b hNd0 hSz0 hrb (off := AmmOff.maxSkewBps) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 160 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 160 + 8 at h2
                omega))
        · exact amm_pres_u8 b hNd0 hSz0 hrb (off := AmmOff.paused) (by decide) (hMidPres _ (by
            have hA : (b.dataPtr 0 + AmmOff.paused).toNat = (b.dataPtr 0).toNat + 168 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 168 < 2 ^ 64
                omega)
            omega) (by
            have hA : (b.dataPtr 0 + AmmOff.paused).toNat = (b.dataPtr 0).toNat + 168 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 168 < 2 ^ 64
                omega)
            omega))
        · exact amm_pres_u8 b hNd0 hSz0 hrb (off := AmmOff.allowedCount) (by decide) (hMidPres _ (by
            have hA : (b.dataPtr 0 + AmmOff.allowedCount).toNat = (b.dataPtr 0).toNat + 169 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 169 < 2 ^ 64
                omega)
            omega) (by
            have hA : (b.dataPtr 0 + AmmOff.allowedCount).toNat = (b.dataPtr 0).toNat + 169 :=
              u64_add_toNat_noWrap (by
                change (b.dataPtr 0).toNat + 169 < 2 ^ 64
                omega)
            omega))
        · exact amm_pres_u64 b hNd0 hSz0 hrb (off := AmmOff.cooldownSlots) (by decide) (by omega)
            (fun x h1 h2 => hMidPres x (by
              change (b.dataPtr 0).toNat + 304 ≤ _ at h1
              omega)
              (by
                change _ < (b.dataPtr 0).toNat + 304 + 8 at h2
                omega))
        · intro i hi
          unfold readAmmAllowed
          have h8L : MAX_LEGS.toNat = 8 := rfl
          have h176 : AmmOff.allowedMarkets.toNat = 176 := rfl
          have hO : (UInt64.ofNat (176 + i * 8)).toNat = 176 + i * 8 :=
            u64_ofNat_small_toNat (by omega)
          have hPres := amm_pres_u64 b hNd0 hSz0 hrb (off := UInt64.ofNat (176 + i * 8))
            (by omega) (by omega) (fun x h1 h2 => hMidPres x (by omega) (by omega))
          rw [hO] at hPres
          exact hPres


end Percolator.Matchers.Proofs
