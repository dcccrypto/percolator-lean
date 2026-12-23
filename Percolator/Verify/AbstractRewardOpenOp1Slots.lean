import Percolator.Verify.TypedRewardDbSlotHelpers
import Percolator.Verify.TypedRewardDbOp1Tail
import Percolator.Verify.AbstractRewardOpenCpiEq2

/-!
Slot inversion (`Op1LinkedSlots`, `op1_linked_slots`), byte write mask (`edits1Linked`),
and persistent effects (`D1Linked`) for linked `op1` (`handleStartEpoch`).
-/
namespace Percolator.Verify.AbstractRewardOpenOp1Slots

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.AccountView
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbLocal
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbOp1Tail
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenCpiEq
open Percolator.Verify.AbstractRewardOpenCpiEq2

def edits1Pull (L : RewardDbLayout) (c : AccountDb) : Mask := fun k i =>
  (dbOwner c k ≠ L.progId ∧ k ≠ L.quoteVaultKey ∧ k ≠ L.targetEscrowKey) ∨
  (k = L.quoteVaultKey ∧ 64 ≤ i ∧ i < 72) ∨
  (k = L.targetEscrowKey ∧ 64 ≤ i ∧ i < 72)

def edits1Linked (L : RewardDbLayout) (c : AccountDb) (e : Pubkey) : Mask := fun k i =>
  edits1Pull L c k i ∨ (k = L.cfgKey ∧ 296 ≤ i ∧ i < 376) ∨ k = e

def D1Linked (L : RewardDbLayout) (c d : AccountDb) (e : Pubkey) : Prop :=
  dbOwner c e = L.progId ∧ magic c e = 0 ∧ magic d e = MAGIC_EPOCH ∧
  dbPubkey d e EpochOff.cfg = L.cfgKey ∧ dbByte d e EpochOff.settled = 0 ∧
  dbPubkey d L.cfgKey RewOff.activeEpochAcc = e ∧
  N d e EpochOff.quotePot = A L d ∧ N d e EpochOff.totalBids = 0 ∧
  N d e EpochOff.claimedBids = 0 ∧ N d e EpochOff.claimedQuote = 0 ∧
  bal c L.quoteVaultKey ≤ bal d L.quoteVaultKey ∧
  A L d + R L d + bal c L.quoteVaultKey = R L c + bal d L.quoteVaultKey

structure Op1LinkedSlots (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn)
    (e : Pubkey) : Prop where
  j0 : 0 < t.metas.length
  j1 : 1 < t.metas.length
  k0 : (t.metas[0]'j0).key = L.cfgKey
  k1 : (t.metas[1]'j1).key = e
  nd0 : ((txAccSpecs c t.metas t.signers)[0]'(txAccSpecs_length c t.metas t.signers ▸ j0)).isDup = false
  nd1 : ((txAccSpecs c t.metas t.signers)[1]'(txAccSpecs_length c t.metas t.signers ▸ j1)).isDup = false
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  own1 : dbOwner c e = L.progId
  blank1 : magic c e = 0

theorem slot_nonDup_linked {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} {j : Nat} (hb : t.Bound L c) (hj : j < t.metas.length)
    (nd : RewardModule.requireNonDup (V t c j) (serializeLinked t L coreProgId c) =
      .ok () (serializeLinked t L coreProgId c)) :
    ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup = false := by
  have hm : (serializeLinked t L coreProgId c).mem (V t c j) = ABI.nonDupMarker :=
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd).1
  exact nonDup_of_marker_on_validInput (validInput_linked (coreProgId := coreProgId) hb)
    (k := j) (txAccSpecs_length c t.metas t.signers ▸ hj) hm

theorem op1_linked_slots {a e coreProgId : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {u : SvmState}
    (_inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 1)
    (ep : AtKey t 1 e)
    (ok : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) = .ok () u) :
    Op1LinkedSlots L c t e := by
  obtain ⟨j⟩ := entryLinked hb ho ok
  have hg := (compiled_start_iff j).mp ok
  unfold handleStartEpoch checkRewardCfg at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hv := validInput_linked (coreProgId := coreProgId) hb
  have hMem := serializeLinked_mem t L coreProgId c
  obtain ⟨m0, hm0, hk0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨j0, eq0⟩ := List.getElem?_eq_some_iff.mp hm0
  obtain ⟨m1, hm1, hk1⟩ := Option.map_eq_some_iff.mp ep
  obtain ⟨j1, eq1⟩ := List.getElem?_eq_some_iff.mp hm1
  have k0 : (t.metas[0]'j0).key = L.cfgKey := eq0 ▸ hk0
  have k1 : (t.metas[1]'j1).key = e := eq1 ▸ hk1
  cases (hv.nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ j0)).symm.trans hcursor
  have nd0 := slot_nonDup_linked hb j0 hrequireNonDup
  have nd1 := slot_nonDup_linked hb j1 hrequireNonDup_1
  have hU64Eq (p : Ptr) : (serializeLinked t L coreProgId c).readU64 p = (t.serialize L c).readU64 p :=
    readU64_eq_of_mem_eq fun _ _ => congrFun hMem _
  have hPkEq (p : Ptr) : readPubkey (serializeLinked t L coreProgId c) p = readPubkey (t.serialize L c) p := by
    unfold readPubkey
    rw [hU64Eq, hU64Eq, hU64Eq, hU64Eq]
  have hW0 : metaIsWritable t.metas L.cfgKey = true := by
    rw [← k0]
    exact slot_writable hb j0 nd0 (by rwa [← congrFun hMem _])
  have hW1 : metaIsWritable t.metas e = true := by
    rw [← k1]
    exact slot_writable hb j1 nd1 (by rwa [← congrFun hMem _])
  have hSz0 : (dbData c L.cfgKey).size = 400 := by
    have h1 := slot_size_eq hb j0 nd0 ((hU64Eq _).symm.trans hreq_4)
    rwa [k0] at h1
  have hSz1 : (dbData c e).size = 112 := by
    have h1 := slot_size_eq hb j1 nd1 ((hU64Eq _).symm.trans hreq_7)
    rwa [k1] at h1
  have hOwn1 : dbOwner c e = L.progId := by
    have hpid2 : j.pid = afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 +
        UInt64.ofNat t.ix.size :=
      (congrArg (fun x => x.2.2.2) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans j.parse)).1).symm
    have hp : readPubkey (t.serialize L c) j.pid = L.progId := by
      rw [hpid2, RewardDbTxn.serialize, serializeTxWithCpi_default]
      exact serializeTx_progId_eq c t.metas t.signers t.ix L.progId hb.bounds
    have ho1 := slot_owner hb j1 nd1
    rw [k1] at ho1
    exact ho1.symm.trans (((hPkEq _).symm.trans (hreq_6.trans (hPkEq _))).trans hp)
  have hBlank1 : magic c e = 0 := by
    have h32Eq : (serializeLinked t L coreProgId c).readU32 (V t c 1).dataPtr =
        (t.serialize L c).readU32 (V t c 1).dataPtr := by
      unfold SvmState.readU32
      rw [congrFun hMem, congrFun hMem, congrFun hMem, congrFun hMem]
    have hMg := slot_magic_eq hb j1 nd1 (by
      rw [k1, hSz1]
      decide)
    rw [k1] at hMg
    exact hMg.symm.trans (h32Eq.symm.trans (by simpa only [UInt64.add_zero] using hreq_8))
  exact ⟨j0, j1, k0, k1, nd0, nd1, hW0, hW1, hSz0, hSz1, hOwn1, hBlank1⟩

theorem z_agrees_owned {a : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {z : SvmState} {j : Nat}
    (inv : CompleteRewardDbInv a L c) (hb : t.Bound L c) (hj : j < t.metas.length)
    (ndj : ((txAccSpecs c t.metas t.signers)[j]'(txAccSpecs_length c t.metas t.signers ▸ hj)).isDup = false)
    (hOwn : dbOwner c (t.metas[j]'hj).key = L.progId)
    (hZ : ∀ x : Ptr, ¬ AllowedByte t c (edits1Pull L c) x → z.mem x = (t.serialize L c).mem x)
    {x : Ptr} (hx1 : (V t c j).toNat ≤ x.toNat)
    (hx2 : x.toNat < (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size)
    (hNotLam : ¬ ((V t c j).toNat + 72 ≤ x.toNat ∧ x.toNat < (V t c j).toNat + 80)) :
    z.mem x = (t.serialize L c).mem x := by
  obtain ⟨hLo, hHi⟩ := slot_bounds hb hj ndj
  have hNv := inv.accounting.binding.not_vault hOwn
  apply hZ x
  rintro (hlt | ⟨j', hj', ndj', hCase⟩)
  · omega
  · by_cases hEq : j' = j
    · subst hEq
      rcases hCase with hL | ⟨_, _, hW, _⟩
      · exact hNotLam hL
      · rcases hW with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1 hOwn
        · exact hNv.1 h1
        · exact hNv.2 h1
    · have disj := serializeTx_nonDup_disj_slots c t.metas t.signers t.ix L.progId hb.bounds
        hj hj' (Ne.symm hEq) ndj ndj'
      change (V t c j).toNat + 88 + (dbData c (t.metas[j]'hj).key).size +
          ABI.maxPermittedDataIncrease.toNat ≤ (V t c j').toNat ∨
        (V t c j').toNat + 88 + (dbData c (t.metas[j']'hj').key).size +
          ABI.maxPermittedDataIncrease.toNat ≤ (V t c j).toNat at disj
      rcases hCase with ⟨a1, a2⟩ | ⟨i, hi, _, hxeq⟩
      · omega
      · omega

theorem tail_local_of_pre {e : Pubkey} {L : RewardDbLayout} {c : AccountDb}
    {t : RewardDbTxn} {z u : SvmState} {W0 : Mask}
    (hb : t.Bound L c) (sl : Op1LinkedSlots L c t e)
    (hZ : ∀ x : Ptr, ¬ AllowedByte t c W0 x → z.mem x = (t.serialize L c).mem x)
    (hTail : MemStackOr z u (fun x => inSpan ((V t c 0).dataPtr + 296) 80 x ∨
      inSpan (V t c 1).dataPtr 112 x)) :
    Local t c u (fun k i => W0 k i ∨ (k = L.cfgKey ∧ 296 ≤ i ∧ i < 376) ∨ k = e) := by
  obtain ⟨_, hHi0⟩ := slot_bounds hb sl.j0 sl.nd0
  obtain ⟨_, hHi1⟩ := slot_bounds hb sl.j1 sl.nd1
  rw [sl.k0, sl.sz0] at hHi0
  rw [sl.k1, sl.sz1] at hHi1
  have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hD0 : (V t c 0).dataPtr.toNat = (V t c 0).toNat + 88 := add_nat_of 88 (by omega)
  have hD1 : (V t c 1).dataPtr.toNat = (V t c 1).toNat + 88 := add_nat_of 88 (by omega)
  apply local_of_allowed hb
  intro x hx
  have hU : u.mem x = z.mem x := by
    apply hTail x
    rintro (hSt | hC | hE)
    · exact hx (Or.inl (by omega))
    · unfold inSpan at hC
      have h296Nw : (V t c 0).dataPtr.toNat + (296 : UInt64).toNat < 2 ^ 64 := by
        simp only [UInt64.reduceToNat]
        omega
      have h296 : ((V t c 0).dataPtr + 296).toNat = (V t c 0).toNat + 88 + 296 := by
        rw [u64_add_toNat_noWrap h296Nw, hD0]
        simp only [UInt64.reduceToNat]
      simp only [UInt64.reduceToNat] at hC
      exact hx (Or.inr ⟨0, sl.j0, sl.nd0, Or.inr ⟨x.toNat - ((V t c 0).toNat + 88),
        by rw [sl.k0, sl.sz0]
           omega, Or.inr (Or.inl ⟨sl.k0, by omega, by omega⟩), by omega⟩⟩)
    · unfold inSpan at hE
      simp only [UInt64.reduceToNat] at hE
      exact hx (Or.inr ⟨1, sl.j1, sl.nd1, Or.inr ⟨x.toNat - ((V t c 1).toNat + 88),
        by rw [sl.k1, sl.sz1]
           omega, Or.inr (Or.inr sl.k1), by omega⟩⟩)
  refine hU.trans (hZ x ?_)
  rintro (h1 | ⟨j', hj', nd', hC⟩)
  · exact hx (Or.inl h1)
  · rcases hC with hL | ⟨i, hi, hW, hEq⟩
    · exact hx (Or.inr ⟨j', hj', nd', Or.inl hL⟩)
    · exact hx (Or.inr ⟨j', hj', nd', Or.inr ⟨i, hi, Or.inl hW, hEq⟩⟩)

theorem linkedStartPrefix {s t : SvmState} {cfg : AccountView}
    (j : DispatchAt ACC_MEM_LO s cfg 1) (room : MathSpecs.StackRoom s 745)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep dex mkt auth mint vault dest tok prog : AccountView) (z : SvmState)
      (pulled : UInt64) (terminal : Bool),
      nextCursor cfg s = .ok ep s ∧ nextCursor ep s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
      nextCursor vault s = .ok dest s ∧ nextCursor dest s = .ok tok s ∧
      nextCursor tok s = .ok prog s ∧
      (∀ v ∈ [cfg, ep, dex, mkt, auth, mint, vault, dest, tok, prog],
        RewardModule.requireNonDup v s = .ok () s) ∧
      10 ≤ j.n ∧
      accKey s dest = readPubkey s (cfg.dataPtr + RewOff.quoteVault) ∧
      startEpochTail cfg ep terminal pulled z = .ok () t ∧
      ((z = s ∧ pulled = 0) ∨
        ∃ (prep : SvmState) (table amount : UInt64) (bump : UInt8),
          prep.cpiHandler = s.cpiHandler ∧
          prep.callerSlotPrivileges = s.callerSlotPrivileges ∧
          StackStep s prep 56 ∧
          (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → prep.mem x = s.mem x) ∧
          [prep.readU64 (table + 0), prep.readU64 (table + 8), prep.readU64 (table + 16),
            prep.readU64 (table + 24), prep.readU64 (table + 32), prep.readU64 (table + 40),
            prep.readU64 (table + 48)] = [dex, mkt, auth, mint, vault, dest, tok] ∧
          cpiClaimReward prog table amount cfg.keyPtr bump prep = .ok () z ∧
          (splBalance z dest).toNat = (splBalance s dest).toNat + pulled.toNat) := by
  have h := (compiled_start_iff j).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases j.parse.symm.trans hparse
  have nd : ∀ v ∈ [cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault,
      quoteTokProg, percProg], RewardModule.requireNonDup v s = .ok () s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals assumption
  have hDestKey : accKey s quoteVault = readPubkey s (cfg.dataPtr + RewOff.quoteVault) :=
    hreq_15
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        refine ⟨_, _, _, _, _, _, _, _, _, z, _, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
          h, Or.inr ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, claim, ?_⟩⟩
        · subst_vars
          rfl
        · subst_vars
          rfl
        · svm_pres_close
        · intro x hx
          have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
          have hSpLo : 56 ≤ s.stackSp.toNat := by
            have := room.1
            omega
          svm_pres_close
        · congr 1
          all_goals svm_pres_close
        · change (z.readU64 (AccountView.dataPtr quoteVault + 64)).toNat =
            (s.readU64 (AccountView.dataPtr quoteVault + 64)).toNat +
              (z.readU64 (AccountView.dataPtr quoteVault + 64) -
                s.readU64 (AccountView.dataPtr quoteVault + 64)).toNat
          rw [u64_sub_toNat_noWrap hsub]
          omega
      · exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
          h, Or.inl ⟨rfl, rfl⟩⟩
    · svm_symexec h
      exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
        h, Or.inl ⟨rfl, rfl⟩⟩
  · svm_symexec h
    exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
      h, Or.inl ⟨rfl, rfl⟩⟩

end Percolator.Verify.AbstractRewardOpenOp1Slots

#print axioms Percolator.Verify.AbstractRewardOpenOp1Slots.op1_linked_slots
#print axioms Percolator.Verify.AbstractRewardOpenOp1Slots.linkedStartPrefix
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenOp1Slots."
