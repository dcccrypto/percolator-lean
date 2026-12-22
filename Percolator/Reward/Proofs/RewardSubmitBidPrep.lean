import Percolator.Reward.Proofs.RewardClaimLivenessPrep
import LeanSVM.Verify.ConstructiveAuto

/-!
# Percolator.Reward.Proofs.RewardSubmitBidPrep

Core-free helper lemmas for symbolic forward execution of `RewardModule.dispatch` Op 2
(`SubmitBid`) on a fresh uninitialized `BidReceipt`: `pubkeyCopy_plain`, `fresh_rec_init_step`,
instruction u64 decoding, and slot-disjointness / SPL transfer input transport across the receipt
initialization writes. ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

theorem pubkeyCopy_plain (dst src : Ptr) (s : SvmState)
    (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    ∃ m, pubkeyCopy dst src s = .ok () { s with mem := m } ∧
      ∀ x, ¬ inSpanNat dst 32 x → m x = s.mem x := by
  have hOk : pubkeyCopy dst src s = .ok () (writePubkey s dst (readPubkey s src)) :=
    (pubkeyCopy_ok_iff dst src s (writePubkey s dst (readPubkey s src)) hDisj hd hs).mpr rfl
  refine ⟨(writePubkey s dst (readPubkey s src)).mem, hOk, fun x hNot => ?_⟩
  unfold writePubkey
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hd8 := u64_add_toNat_noWrap (a := dst) (b := 8) (by omega)
  have hd16 := u64_add_toNat_noWrap (a := dst) (b := 16) (by omega)
  have hd24 := u64_add_toNat_noWrap (a := dst) (b := 24) (by omega)
  have hOut (k : UInt64) (hk : k.toNat ≤ 24) (hA : (dst + k).toNat = dst.toNat + k.toNat) :
      ¬ inSpan (dst + k) 8 x := fun hi =>
    hNot (by
      unfold inSpan at hi
      unfold inSpanNat
      omega)
  rw [mem_writeU64_outside_span _ _ x _ (by omega) (hOut 24 (by decide) hd24),
    mem_writeU64_outside_span _ _ x _ (by omega) (hOut 16 (by decide) hd16),
    mem_writeU64_outside_span _ _ x _ (by omega) (hOut 8 (by decide) hd8),
    mem_writeU64_outside_span _ _ x _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi
      unfold inSpanNat
      omega))]

theorem readU64_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hFit : p.toNat + 8 < 2 ^ 64)
    (hZ : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s.mem x = 0) :
    s.readU64 p = 0 := by
  have hEq : s.readU64 p = ({ mem := fun _ => 0 } : SvmState).readU64 p :=
    readU64_eq_of_memEqRange (a := p) (by omega) fun x hx => by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      exact hZ x (by omega) (by omega)
  rw [hEq]
  unfold SvmState.readU64 SvmState.readU32
  dsimp only
  decide

theorem fresh_rec_init_step (cfg ep rec bidder : AccountView) (epId : UInt64) (s : SvmState)
    (hFit : (dataPtr rec).toNat + 120 < 2 ^ 64)
    (hK0 : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64) (hK1 : (keyPtr ep).toNat + 32 ≤ 2 ^ 64)
    (hK3 : (keyPtr bidder).toNat + 32 ≤ 2 ^ 64)
    (hD0 : spansDisjoint (dataPtr rec + BidOff.cfg) 32 (keyPtr cfg) 32)
    (hD1 : spansDisjoint (dataPtr rec + BidOff.epochAcc) 32 (keyPtr ep) 32)
    (hD3 : spansDisjoint (dataPtr rec + BidOff.bidder) 32 (keyPtr bidder) 32) :
    ∃ m,
      (∀ (f : SolanaM Unit),
        (do
          CPI.zeroWords (dataPtr rec) 0 (BidOff.size >>> 3)
          storeU32 (dataPtr rec) BidOff.magic MAGIC_BID
          pubkeyCopy (dataPtr rec + BidOff.cfg) (keyPtr cfg)
          pubkeyCopy (dataPtr rec + BidOff.epochAcc) (keyPtr ep)
          pubkeyCopy (dataPtr rec + BidOff.bidder) (keyPtr bidder)
          storeU64 (dataPtr rec) BidOff.epochId epId
          f) s = f { s with mem := m }) ∧
      (∀ x, ¬ inSpanNat (dataPtr rec) 120 x → m x = s.mem x) ∧
      ({ s with mem := m }).readU64 (dataPtr rec + BidOff.amount) = 0 := by
  have hO (k : UInt64) (hk : k.toNat ≤ 112) : (dataPtr rec + k).toNat = (dataPtr rec).toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨m1, hZw, hFr1⟩ := fwd_zeroWords_plain (dataPtr rec) 15 0 (BidOff.size >>> 3) s rfl (by omega)
  let s1 : SvmState := { s with mem := m1 }
  let s2 : SvmState := s1.writeU32 (dataPtr rec + BidOff.magic) MAGIC_BID
  obtain ⟨m3, hPc3, hFr3⟩ := pubkeyCopy_plain (dataPtr rec + BidOff.cfg) (keyPtr cfg) s2 hD0 (by
    have := hO BidOff.cfg (by decide)
    have : BidOff.cfg.toNat = 8 := rfl
    omega) hK0
  let s3 : SvmState := { s2 with mem := m3 }
  obtain ⟨m4, hPc4, hFr4⟩ := pubkeyCopy_plain (dataPtr rec + BidOff.epochAcc) (keyPtr ep) s3 hD1 (by
    have := hO BidOff.epochAcc (by decide)
    have : BidOff.epochAcc.toNat = 40 := rfl
    omega) hK1
  let s4 : SvmState := { s3 with mem := m4 }
  obtain ⟨m5, hPc5, hFr5⟩ := pubkeyCopy_plain (dataPtr rec + BidOff.bidder) (keyPtr bidder) s4 hD3 (by
    have := hO BidOff.bidder (by decide)
    have : BidOff.bidder.toNat = 72 := rfl
    omega) hK3
  let s5 : SvmState := { s4 with mem := m5 }
  let s6 : SvmState := s5.writeU64 (dataPtr rec + BidOff.epochId) epId
  have hSt2 : storeU32 (dataPtr rec) BidOff.magic MAGIC_BID s1 = .ok () s2 := rfl
  have hSt6 : storeU64 (dataPtr rec) BidOff.epochId epId s5 = .ok () s6 := rfl
  have hFit104 : (dataPtr rec + BidOff.epochId).toNat + 8 ≤ 2 ^ 64 := by
    have := hO BidOff.epochId (by decide)
    have : BidOff.epochId.toNat = 104 := rfl
    omega
  have hFit0 : (dataPtr rec + BidOff.magic).toNat + 4 ≤ 2 ^ 64 := by
    have : BidOff.magic = 0 := rfl
    rw [this, UInt64.add_zero]
    omega
  have hAfterS1 (x : Ptr) (hx : ¬ inSpanNat (dataPtr rec) 112 x) : s6.mem x = s1.mem x := by
    have hOut6 : ¬ inSpan (dataPtr rec + BidOff.epochId) 8 x := fun hIn => hx (by
      unfold inSpan at hIn
      unfold inSpanNat
      have := hO BidOff.epochId (by decide)
      have : BidOff.epochId.toNat = 104 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have hOut5 : ¬ inSpanNat (dataPtr rec + BidOff.bidder) 32 x := fun hIn => hx (by
      unfold inSpanNat at hIn ⊢
      have := hO BidOff.bidder (by decide)
      have : BidOff.bidder.toNat = 72 := rfl
      omega)
    have hOut4 : ¬ inSpanNat (dataPtr rec + BidOff.epochAcc) 32 x := fun hIn => hx (by
      unfold inSpanNat at hIn ⊢
      have := hO BidOff.epochAcc (by decide)
      have : BidOff.epochAcc.toNat = 40 := rfl
      omega)
    have hOut3 : ¬ inSpanNat (dataPtr rec + BidOff.cfg) 32 x := fun hIn => hx (by
      unfold inSpanNat at hIn ⊢
      have := hO BidOff.cfg (by decide)
      have : BidOff.cfg.toNat = 8 := rfl
      omega)
    have hOut2 : ¬ inSpan (dataPtr rec + BidOff.magic) 4 x := fun hIn => hx (by
      unfold inSpan at hIn
      unfold inSpanNat
      have : BidOff.magic = 0 := rfl
      rw [this, UInt64.add_zero] at hIn
      have : (4 : UInt64).toNat = 4 := rfl
      omega)
    have e6 : s6.mem x = s5.mem x := mem_writeU64_outside_span s5 _ x _ hFit104 hOut6
    have e5 : s5.mem x = s4.mem x := hFr5 x hOut5
    have e4 : s4.mem x = s3.mem x := hFr4 x hOut4
    have e3 : s3.mem x = s2.mem x := hFr3 x hOut3
    have e2 : s2.mem x = s1.mem x := mem_writeU32_outside_span s1 _ x _ hFit0 hOut2
    exact e6.trans (e5.trans (e4.trans (e3.trans e2)))
  refine ⟨s6.mem, ?_, ?_, ?_⟩
  · intro f
    rw [bind_ok hZw, bind_ok hSt2, bind_ok hPc3, bind_ok hPc4, bind_ok hPc5, bind_ok hSt6]
    rfl
  · intro x hx
    have hNot112 : ¬ inSpanNat (dataPtr rec) 112 x := fun hIn => hx (by
      unfold inSpanNat at hIn ⊢
      omega)
    have hOut1 : ¬ inSpanNat (dataPtr rec + 0) (15 * 8) x := by
      simpa [UInt64.add_zero] using hx
    exact (hAfterS1 x hNot112).trans (hFr1 x hOut1)
  · have hZwEx := (CPI.zeroWords_exact (dataPtr rec) 0 (BidOff.size >>> 3) s s1 (by
      have : (BidOff.size >>> 3).toNat = 15 := rfl
      omega) hZw).2.1
    have hAmtN := hO BidOff.amount (by decide)
    have hAmt112 : BidOff.amount.toNat = 112 := rfl
    have hAmtS1 : s1.readU64 (dataPtr rec + BidOff.amount) = 0 :=
      readU64_zero_of_mem_zero (by omega) fun x h1 h2 =>
        hZwEx x (by omega) (by
          have : (BidOff.size >>> 3).toNat = 15 := rfl
          omega)
    have hEq := readU64_eq_of_memEqRange (s1 := { s with mem := s6.mem }) (s2 := s1)
      (a := dataPtr rec + BidOff.amount) (by omega) fun x hx =>
      hAfterS1 x (by
        unfold inSpan at hx
        unfold inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
    exact hEq.trans hAmtS1

theorem readU64_of_bytes {s : SvmState} {p : Ptr} {ix : ByteArray} {off : Nat}
    (hFit : p.toNat + 8 < 2 ^ 64)
    (hB : ∀ k, k < 8 → s.mem (p + UInt64.ofNat k) = byteArrayRead ix (off + k)) :
    s.readU64 p = byteArrayReadU64 ix off := by
  have hAdd (a b : Nat) (hab : a + b < 8) : p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
    apply UInt64.toNat_inj.mp
    have hPa : (p + UInt64.ofNat a).toNat = p.toNat + a := u64_add_ofNat_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), hPa, u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have h0 : s.mem p = byteArrayRead ix off := by
    have h := hB 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h
    exact h
  have h1 : s.mem (p + 1) = byteArrayRead ix (off + 1) := hB 1 (by decide)
  have h2 : s.mem (p + 2) = byteArrayRead ix (off + 2) := hB 2 (by decide)
  have h3 : s.mem (p + 3) = byteArrayRead ix (off + 3) := hB 3 (by decide)
  have h4 : s.mem (p + 4) = byteArrayRead ix (off + 4) := hB 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = byteArrayRead ix (off + 5) :=
    (congrArg s.mem (hAdd 4 1 (by decide))).trans (hB 5 (by decide))
  have h6 : s.mem (p + 4 + 2) = byteArrayRead ix (off + 6) :=
    (congrArg s.mem (hAdd 4 2 (by decide))).trans (hB 6 (by decide))
  have h7 : s.mem (p + 4 + 3) = byteArrayRead ix (off + 7) :=
    (congrArg s.mem (hAdd 4 3 (by decide))).trans (hB 7 (by decide))
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem ixSlice_readU64_at1 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : ix.size = 9) :
    S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1 := by
  have hB2 : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 :=
    S.bounds.2.2
  have hAft : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs := by
    unfold afterAccsPtr
    exact (S.bounds.valid_input pid).accPtr_toNat (k := S.slots.specs.length) (Nat.le_refl _)
  have hIxPtrNat : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hAft, h8]
  have hO1 : ((TxBuilderAuto.ixSlice S.slots).ptr + 1).toNat = (TxBuilderAuto.ixSlice S.slots).ptr.toNat + 1 :=
    u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  exact readU64_of_bytes (by omega) fun k hk => by
    have hEq : (TxBuilderAuto.ixSlice S.slots).ptr + 1 + UInt64.ofNat k =
        (TxBuilderAuto.ixSlice S.slots).ptr + UInt64.ofNat (1 + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega), hO1, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hEq]
    exact TxBuilderAuto.readIxByte S.slots (1 + k) (by omega)

theorem submitBid_slot_disjoint {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : ms.length = 8)
    (a b : Nat) (ha : a < 8) (hb : b < 8) (hne : a ≠ b) (wa wb : UInt64)
    (hwa : wa.toNat = 88 + (S.slots.acct ⟨a, by omega⟩).data.size)
    (hwb : wb.toNat = 88 + (S.slots.acct ⟨b, by omega⟩).data.size) :
    spansDisjoint (S.slots.slotPtr a) wa (S.slots.slotPtr b) wb := by
  have hIa := S.slots.slot_info (S.nonDup ⟨a, by omega⟩)
  have hIb := S.slots.slot_info (S.nonDup ⟨b, by omega⟩)
  dsimp only at hIa hIb
  have hNot := fun x (h1 : inSlotFull (S.slots.slotPtr a) (S.slots.acct ⟨a, by omega⟩).data.size x)
      (h2 : inSlotFull (S.slots.slotPtr b) (S.slots.acct ⟨b, by omega⟩).data.size x) =>
    slot_inSlotFull_disjoint S (i := a) (j := b) (by omega) (by omega) hne (x := x) h1 h2
  unfold spansDisjoint
  by_cases hLt : (S.slots.slotPtr a).toNat ≤ (S.slots.slotPtr b).toNat
  · left
    exact Classical.byContradiction fun hGt =>
      hNot (S.slots.slotPtr b)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)
  · right
    exact Classical.byContradiction fun hGt =>
      hNot (S.slots.slotPtr a)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)

theorem submitBid_transfer_inputs_of_general {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sRec : SvmState} {amount : UInt64} {dec : UInt8}
    (S : LocalTxSetup c ms sg ix pid) (hLen : ms.length = 8)
    (hTr0 : ConstructiveAuto.TransferInputs S.slots.sPre (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) amount dec)
    (hTrGen : ConstructiveAuto.TransferInputsGeneral sRec (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) amount dec)
    (hRecSlotEq : ∀ {j : Nat} (hj : j < 8), j ≠ 2 →
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x) :
    ConstructiveAuto.TransferInputs sRec (S.slots.slotPtr 7) (S.slots.slotPtr 4)
      (S.slots.slotPtr 6) (S.slots.slotPtr 5) (S.slots.slotPtr 3) amount dec :=
  { handler := hTrGen.handler, budget := hTrGen.budget
    tokenSpan := hTrGen.tokenSpan, sourceSpan := hTrGen.sourceSpan
    mintSpan := hTrGen.mintSpan, destSpan := hTrGen.destSpan, authoritySpan := hTrGen.authoritySpan
    tokenKey := hTrGen.tokenKey, sourceOwner := hTrGen.sourceOwner
    mintOwner := hTrGen.mintOwner, destOwner := hTrGen.destOwner
    sourceSize := hTrGen.sourceSize, mintSize := hTrGen.mintSize, destSize := hTrGen.destSize
    sourceWritable := hTrGen.sourceWritable, destWritable := hTrGen.destWritable
    mintInitialized := hTrGen.mintInitialized, mintDecimals := hTrGen.mintDecimals
    sourceInitialized := hTrGen.sourceInitialized, destInitialized := hTrGen.destInitialized
    sourceMint := hTrGen.sourceMint, destMint := hTrGen.destMint
    sourceNonNative := hTrGen.sourceNonNative, destNonNative := hTrGen.destNonNative
    sourceAuthority := hTrGen.sourceAuthority, noMatchingDelegate := hTrGen.noMatchingDelegate
    distinct := hTrGen.distinct
    canonical := fun a ha b hb hEq => by
      have hK (j : Fin 8) (hne2 : j.val ≠ 2) :
          accKey sRec (S.slots.slotPtr j.val) = accKey S.slots.sPre (S.slots.slotPtr j.val) := by
        have hIj := S.slots.slot_info (S.nonDup ⟨j.val, by omega⟩)
        dsimp only at hIj
        have h8 : (keyPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hRecSlotEq j.isLt hne2 x (by
          unfold inSpanNat at hx
          unfold inSlotFull inSpanNat
          omega)
      have hKa : accKey sRec a = accKey S.slots.sPre a := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact hK ⟨4, by decide⟩ (by decide)
        · exact hK ⟨6, by decide⟩ (by decide)
        · exact hK ⟨5, by decide⟩ (by decide)
        · exact hK ⟨3, by decide⟩ (by decide)
      have hKb : accKey sRec b = accKey S.slots.sPre b := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact hK ⟨4, by decide⟩ (by decide)
        · exact hK ⟨6, by decide⟩ (by decide)
        · exact hK ⟨5, by decide⟩ (by decide)
        · exact hK ⟨3, by decide⟩ (by decide)
      rw [hKa, hKb] at hEq
      exact hTr0.canonical a ha b hb hEq
    balanceDisjoint := hTrGen.balanceDisjoint, srcDstDisjoint := hTrGen.srcDstDisjoint
    debit := hTrGen.debit, credit := hTrGen.credit
    baseline := hTrGen.baseline, directMode := hTrGen.directMode
    callerSlots := hTrGen.callerSlots, sourceSlotOk := hTrGen.sourceSlotOk
    mintSlotOk := hTrGen.mintSlotOk, destSlotOk := hTrGen.destSlotOk
    authSlotOk := hTrGen.authSlotOk }

end Percolator.Reward.Proofs
