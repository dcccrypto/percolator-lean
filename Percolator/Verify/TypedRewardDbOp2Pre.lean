import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardDbOp2Tail

/-!
Prefix inversion for `op2` (`handleSubmitBid`): extracts slots `0..7`, peels `getSlot` and the
fresh-vs-topup receipt branch, and yields the `bidCreditTail` continuation state `z1`.
-/
namespace Percolator.Verify.TypedRewardDbOp2Pre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp2Tail

/-- Extracted slot bindings and post-branch state `z1` entering `bidCreditTail`. -/
structure Op2Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e r : Pubkey) (u z1 : SvmState) : Prop where
  hl : 8 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k2 : (t.metas[2]'(by omega)).key = r
  k5 : (t.metas[5]'(by omega)).key = L.targetEscrowKey
  k7 : (t.metas[7]'(by omega)).key = dbPubkey c L.cfgKey RewOff.targetTokProg
  k4ne5 : (t.metas[4]'(by omega)).key ≠ L.targetEscrowKey
  nd : ∀ j : Nat, (hj : j < 8) →
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup =
      false
  sig3 : (t.metas[3]'(by omega)).key ∈ t.signers
  w1 : metaIsWritable t.metas e = true
  w2 : metaIsWritable t.metas r = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  sz2 : (dbData c r).size = 120
  own2 : dbOwner c r = L.progId
  z1Room : StackRoom z1 377
  z1Hand : z1.cpiHandler = defaultCpiHandler
  z1Priv : z1.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  z1Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (V t c 2).dataPtr 120 x →
    z1.mem x = (t.serialize L c).mem x
  preRc : magic c r = 0 ∨ RewardReceiptBound L c r e (dbWord c e EpochOff.epochId)
  z1Mg : z1.readU32 ((V t c 2).dataPtr + BidOff.magic) = MAGIC_BID
  z1Cfg : readPubkey z1 ((V t c 2).dataPtr + BidOff.cfg) = L.cfgKey
  z1Ep : readPubkey z1 ((V t c 2).dataPtr + BidOff.epochAcc) = e
  z1Id : z1.readU64 ((V t c 2).dataPtr + BidOff.epochId) = dbWord c e EpochOff.epochId
  z1Amt : (z1.readU64 ((V t c 2).dataPtr + BidOff.amount)).toNat =
    if magic c r = 0 then 0 else amt c r
  tail : ∃ amount : UInt64, bidCreditTail (V t c 0) (V t c 1) (V t c 2) (V t c 3) (V t c 4)
    (V t c 5) (V t c 6) (V t c 7) amount (dbWord c e EpochOff.epochId) z1 = .ok () u

private theorem add_const {p c : UInt64} {n : Nat} (hc : c.toNat = n)
    (hnw : p.toNat + n < 2 ^ 64) : (p + c).toNat = p.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

theorem op2_pre {a e r : Pubkey} {L : RewardDbLayout} {c d : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 2) (ep : AtKey t 1 e) (rc : AtKey t 2 r)
    (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z1 : SvmState, Op2Pre L c t e r u z1 := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_bid_iff j).mp ok
  unfold handleSubmitBid checkRewardCfg checkEpochAcc at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hl : 8 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq.1
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have j2 : 2 < t.metas.length := by omega
  have j3 : 3 < t.metas.length := by omega
  have j4 : 4 < t.metas.length := by omega
  have j5 : 5 < t.metas.length := by omega
  have j6 : 6 < t.metas.length := by omega
  have j7 : 7 < t.metas.length := by omega
  cases (slot_nextCursor hb j0).symm.trans hcursor
  cases (slot_nextCursor hb j1).symm.trans hcursor_1
  cases (slot_nextCursor hb j2).symm.trans hcursor_2
  cases (slot_nextCursor hb j3).symm.trans hcursor_3
  cases (slot_nextCursor hb j4).symm.trans hcursor_4
  cases (slot_nextCursor hb j5).symm.trans hcursor_5
  cases (slot_nextCursor hb j6).symm.trans hcursor_6
  have nd0 := slot_nonDup hb j0 hrequireNonDup
  have nd1 := slot_nonDup hb j1 hrequireNonDup_1
  have nd2 := slot_nonDup hb j2 hrequireNonDup_2
  have nd3 := slot_nonDup hb j3 hrequireNonDup_3
  have nd4 := slot_nonDup hb j4 hrequireNonDup_4
  have nd5 := slot_nonDup hb j5 hrequireNonDup_5
  have nd6 := slot_nonDup hb j6 hrequireNonDup_6
  have nd7 := slot_nonDup hb j7 hrequireNonDup_7
  have hnd : ∀ idx : Nat, (hi : idx < 8) →
      ((txAccSpecs c t.metas t.signers)[idx]'(txAccSpecs_length c t.metas t.signers ▸ by omega)).isDup
        = false := by
    intro idx hi
    match idx with
    | 0 => exact nd0
    | 1 => exact nd1
    | 2 => exact nd2
    | 3 => exact nd3
    | 4 => exact nd4
    | 5 => exact nd5
    | 6 => exact nd6
    | 7 => exact nd7
  obtain ⟨m0, hm0, hk0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨_, eq0⟩ := List.getElem?_eq_some_iff.mp hm0
  have k0 : (t.metas[0]'j0).key = L.cfgKey := eq0 ▸ hk0
  obtain ⟨m1, hm1, hk1⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨_, eq1⟩ := List.getElem?_eq_some_iff.mp hm1
  have k1 : (t.metas[1]'j1).key = e := eq1 ▸ hk1
  obtain ⟨m2, hm2, hk2⟩ := Option.map_eq_some_iff.mp rc
  obtain ⟨_, eq2⟩ := List.getElem?_eq_some_iff.mp hm2
  have k2 : (t.metas[2]'j2).key = r := eq2 ▸ hk2
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb j0 nd0 hreq_5
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb j1 nd1 hreq_8
  have sig3 := slot_isSigner hb j3 nd3 hreq_1
  have w1 : metaIsWritable t.metas e = true := k1 ▸ slot_writable hb j1 nd1 hreq_2
  have w2 : metaIsWritable t.metas r = true := k2 ▸ slot_writable hb j2 nd2 hreq_3
  obtain ⟨_, z, hClk, hg⟩ := SymExec.step_bind hg
  have room0 : StackRoom (t.serialize L c) 41 :=
    ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  obtain ⟨⟨hZHand, _, hZPriv⟩, hZStep, hZMem⟩ := getSlot_props room0 hClk
  have hZRoom : StackRoom z 377 := by
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
    have hSp0 : (t.serialize L c).stackSp = STACK_MEM_HI := rfl
    refine ⟨?_, ?_⟩
    · have := hZStep.1
      rw [hSp0, hHi] at this
      omega
    · have := hZStep.2
      rw [hSp0] at this
      exact this
  svm_symexec hg
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  obtain ⟨hLo2, hHi2⟩ := slot_bounds hb j2 nd2
  have k5 : (t.metas[5]'j5).key = L.targetEscrowKey := by
    have h1 := z_slot_key hb j5 nd5 hZMem
    have h2 := z_slot_pk (off := RewOff.targetEscrow) hb j0 nd0 (by
      rw [k0, sz0]
      decide) (by decide) hZMem
    rw [k0] at h2
    exact h1.symm.trans (hreq_15.trans (h2.trans inv.accounting.binding.targetKey))
  have k7 : (t.metas[7]'j7).key = dbPubkey c L.cfgKey RewOff.targetTokProg := by
    have h1 := z_slot_key hb j7 nd7 hZMem
    have h2 := z_slot_pk (off := RewOff.targetTokProg) hb j0 nd0 (by
      rw [k0, sz0]
      decide) (by decide) hZMem
    rw [k0] at h2
    exact h1.symm.trans (hreq_17.trans h2)
  have k4ne5 : (t.metas[4]'j4).key ≠ L.targetEscrowKey := by
    rw [← z_slot_key hb j4 nd4 hZMem, ← k5, ← z_slot_key hb j5 nd5 hZMem]
    exact hreq_18
  have sz2 : (dbData c r).size = 120 := by
    have h80 : (V t c 2 + 80).toNat = (V t c 2).toNat + 80 := add_const rfl (by omega)
    have h1 : z.readU64 (V t c 2 + 80) = (t.serialize L c).readU64 (V t c 2 + 80) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hZMem x (by
        unfold inSpanNat at hx
        omega)
    exact k2 ▸ slot_size_eq hb j2 nd2 (h1.symm.trans hreq_21)
  have own2 : dbOwner c r = L.progId := by
    have h40 : ((V t c 2).ownerPtr).toNat = (V t c 2).toNat + 40 := add_const rfl (by omega)
    have hO : readPubkey z (V t c 2).ownerPtr = dbOwner c r :=
      (readPubkey_eq_of_mem_agree (by omega) fun x hx => hZMem x (by
        unfold inSpanNat at hx
        omega)).trans (k2 ▸ slot_owner hb j2 nd2)
    have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
      defaultCpiHandler hb.bounds
    have hpid : j.pid = afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 +
        UInt64.ofNat t.ix.size :=
      (congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans j.parse)).1).symm
    have hno := hb.bounds.2.2
    have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c t.metas t.signers) :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hAdd1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8).toNat =
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers)).toNat + 8 :=
      add_const rfl (by omega)
    have hIx : (UInt64.ofNat t.ix.size).toNat = t.ix.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd2 : j.pid.toNat =
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers)).toNat + 8 + t.ix.size := by
      rw [hpid, u64_add_toNat_noWrap (by omega), hAdd1, hIx]
    have hP : readPubkey z j.pid = L.progId :=
      (readPubkey_eq_of_mem_agree (by omega) fun x hx => hZMem x (by
        unfold inSpanNat at hx
        omega)).trans (slot_progId hb j.parse)
    exact hO.symm.trans (hreq_20.trans hP)
  have hEpIdZ : z.readU64 ((V t c 1).dataPtr + EpochOff.epochId) = dbWord c e EpochOff.epochId := by
    have h1 := z_slot_u64 (off := EpochOff.epochId) hb j1 nd1 (by
      rw [k1, sz1]
      decide) hZMem
    rw [k1] at h1
    exact h1
  have hD2 : ((V t c 2).dataPtr).toNat = (V t c 2).toNat + 88 := add_const rfl (by omega)
  have hRcMgZ : z.readU32 ((V t c 2).dataPtr + BidOff.magic) = magic c r := by
    have h1 : z.readU32 ((V t c 2).dataPtr + BidOff.magic) =
        (t.serialize L c).readU32 (V t c 2).dataPtr := by
      change z.readU32 ((V t c 2).dataPtr + 0) = _
      rw [UInt64.add_zero]
      exact readU32_eq_of_mem_agree (by omega) fun x hx => hZMem x (by
        unfold inSpanNat at hx
        omega)
    exact h1.trans (k2 ▸ slot_magic_eq hb j2 nd2 (by
      rw [k2, sz2]
      decide))
  rcases (do_ite_ok_iff ..).mp hg with ⟨hFr, hg⟩ | ⟨hTop, hg⟩
  · have hMg0 : magic c r = 0 := hRcMgZ.symm.trans (eq_of_beq hFr)
    svm_symexec hg 2
    obtain ⟨_, a1, h1, hg⟩ := SymExec.step_bind hg
    obtain ⟨_, a2, h2, hg⟩ := SymExec.step_bind hg
    obtain ⟨_, a3, h3, hg⟩ := SymExec.step_bind hg
    obtain ⟨_, a4, h4, hg⟩ := SymExec.step_bind hg
    obtain ⟨_, a5, h5, hg⟩ := SymExec.step_bind hg
    obtain ⟨_, z1, h6, hTail⟩ := SymExec.step_bind hg
    have hFresh : (do
        zeroWords (V t c 2).dataPtr 0 (BidOff.size >>> 3)
        storeU32 (V t c 2).dataPtr BidOff.magic MAGIC_BID
        pubkeyCopy ((V t c 2).dataPtr + BidOff.cfg) (V t c 0).keyPtr
        pubkeyCopy ((V t c 2).dataPtr + BidOff.epochAcc) (V t c 1).keyPtr
        pubkeyCopy ((V t c 2).dataPtr + BidOff.bidder) (V t c 3).keyPtr
        storeU64 (V t c 2).dataPtr BidOff.epochId
          (z.readU64 ((V t c 1).dataPtr + EpochOff.epochId))) z = .ok () z1 :=
      (bind_ok_iff ..).mpr ⟨(), a1, h1, (bind_ok_iff ..).mpr ⟨(), a2, h2,
        (bind_ok_iff ..).mpr ⟨(), a3, h3, (bind_ok_iff ..).mpr ⟨(), a4, h4,
          (bind_ok_iff ..).mpr ⟨(), a5, h5, h6⟩⟩⟩⟩⟩
    have hK0 : ((V t c 0).keyPtr).toNat = (V t c 0).toNat + 8 := add_const rfl (by omega)
    have hK1 : ((V t c 1).keyPtr).toNat = (V t c 1).toNat + 8 := add_const rfl (by omega)
    have d20 : (V t c 2).toNat + 88 + (dbData c (t.metas[2]'j2).key).size + 10240 ≤ (V t c 0).toNat ∨
        (V t c 0).toNat + 88 + (dbData c (t.metas[0]'j0).key).size + 10240 ≤ (V t c 2).toNat :=
      serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds j2 j0 (by decide) nd2 nd0
    have d21 : (V t c 2).toNat + 88 + (dbData c (t.metas[2]'j2).key).size + 10240 ≤ (V t c 1).toNat ∨
        (V t c 1).toNat + 88 + (dbData c (t.metas[1]'j1).key).size + 10240 ≤ (V t c 2).toNat :=
      serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds j2 j1 (by decide) nd2 nd1
    have h120 : (120 : UInt64).toNat = 120 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have dCK : spansDisjoint (V t c 2).dataPtr 120 (V t c 0).keyPtr 32 := by
      unfold spansDisjoint
      omega
    have dEK : spansDisjoint (V t c 2).dataPtr 120 (V t c 1).keyPtr 32 := by
      unfold spansDisjoint
      omega
    have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    obtain ⟨hFMem, hFSt, ⟨hFHand, hFPriv⟩, hFMg, hFCfg, hFEp, hFId, hFAmt⟩ :=
      freshReceipt_spec ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ dCK dEK hFresh
    have hF1 := hFSt.1
    have hZR1 := hZRoom.1
    refine ⟨z1, hl, k0, k1, k2, k5, k7, k4ne5, hnd, sig3, w1, w2, sz0, sz1, sz2, own2,
      ⟨by omega, Nat.le_trans hFSt.2 hZRoom.2⟩,
      hFHand.trans hZHand, hFPriv.trans hZPriv, ?_, Or.inl hMg0, hFMg,
      hFCfg.trans ((z_slot_key hb j0 nd0 hZMem).trans k0),
      hFEp.trans ((z_slot_key hb j1 nd1 hZMem).trans k1), hFId.trans hEpIdZ,
      (by
        rw [ite_eq_left hMg0, hFAmt]
        rfl), ⟨_, hEpIdZ ▸ hTail⟩⟩
    · intro x hx hN
      refine (hFMem x ?_).trans (hZMem x hx)
      rintro (hSt | hIn)
      · have := hZRoom.2
        omega
      · exact hN hIn
  · have hMgNe0 : magic c r ≠ 0 := fun h0 => hTop (by
      rw [hRcMgZ, h0]
      rfl)
    svm_symexec hg 9
    have hSz2K : (dbData c (t.metas[2]'j2).key).size = 120 := k2 ▸ sz2
    have hCfgEq : dbPubkey c r BidOff.cfg = L.cfgKey :=
      (k2 ▸ z_slot_pk (off := BidOff.cfg) hb j2 nd2 (hSz2K.symm ▸ by decide)
        (by decide) hZMem).symm.trans (hreq_24.trans ((z_slot_key hb j0 nd0 hZMem).trans k0))
    have hEpEq : dbPubkey c r BidOff.epochAcc = e :=
      (k2 ▸ z_slot_pk (off := BidOff.epochAcc) hb j2 nd2 (hSz2K.symm ▸ by decide)
        (by decide) hZMem).symm.trans (hreq_25.trans ((z_slot_key hb j1 nd1 hZMem).trans k1))
    have hIdEq : dbWord c r BidOff.epochId = dbWord c e EpochOff.epochId :=
      (k2 ▸ z_slot_u64 (off := BidOff.epochId) hb j2 nd2 (hSz2K.symm ▸ by decide)
        hZMem).symm.trans (hreq_27.trans hEpIdZ)
    have hAmtZ : z.readU64 ((V t c 2).dataPtr + BidOff.amount) = dbWord c r BidOff.amount :=
      k2 ▸ z_slot_u64 (off := BidOff.amount) hb j2 nd2 (hSz2K.symm ▸ by decide) hZMem
    exact ⟨z, hl, k0, k1, k2, k5, k7, k4ne5, hnd, sig3, w1, w2, sz0, sz1, sz2, own2, hZRoom,
      hZHand, hZPriv, fun x hx _ => hZMem x hx, Or.inr ⟨own2, hRcMgZ.symm.trans hreq_23, hCfgEq, hEpEq,
      hIdEq⟩, hreq_23, hreq_24.trans ((z_slot_key hb j0 nd0 hZMem).trans k0),
      hreq_25.trans ((z_slot_key hb j1 nd1 hZMem).trans k1), hreq_27.trans hEpIdZ,
      by rw [ite_eq_right hMgNe0, hAmtZ], ⟨_, hEpIdZ ▸ hg⟩⟩

end Percolator.Verify.TypedRewardDbOp2Pre

#print axioms Percolator.Verify.TypedRewardDbOp2Pre.op2_pre
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardDbOp2Pre."
