import Percolator.Incentives.Proofs.IncentivesEpochInvOps
import Percolator.Incentives.Proofs.IncentivesClose

/-!
# IncentivesModule — Per-Opcode Preservation Specs for `EpochCapSumInv` (Ops 6, 7 & 8)

Compact pre/post account header, size, magic, field, and frame specifications for
Op 6 (`CloseReceiptCheckpoint`), Op 7 (`CloseAppliedProposal`), and
Op 8 (`VetoPendingActivation`) on real `Percolator.IncentivesModule.dispatch`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem list_extract3_op68 {α : Type} {l : List α} (h : 3 ≤ l.length) :
    ∃ a b c r, l = a :: b :: c :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, r, rfl⟩

private theorem list_extract4_op68 {α : Type} {l : List α} (h : 4 ≤ l.length) :
    ∃ a b c d r, l = a :: b :: c :: d :: r := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, d, r, rfl⟩

private theorem len_ge_of_parse_op68 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : UInt64} {cfg : AccountView}
    {ixS : LeanSVM.ByteSlice} {prog : Ptr}
    (S : LocalTxSetup c ms sg ix pid)
    (hp : parseIxOnly ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok (n, cfg, ixS, prog)
      (serializeTx c ms sg ix pid)) :
    n.toNat = ms.length ∧ ixS.len.toNat = ix.size := by
  obtain ⟨rfl, _, rfl, _⟩ := parse_eq_of_bounds S.bounds hp
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hLen := hv.lenLt64
  rw [txAccSpecs_length] at hLen
  have hIx := S.bounds.2.2
  refine ⟨?_, ?_⟩
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLen]
  · dsimp only
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem writesOnly_mono_op68 {s0 s1 : SvmState} {w1 w2 : List (Ptr × UInt64)}
    (h : WritesOnly s0 s1 w1) (hSub : ∀ w ∈ w1, w ∈ w2) : WritesOnly s0 s1 w2 :=
  fun x hx hNot => h x hx fun w hw => hNot w (hSub w hw)

/-! ### Op 6 (`CloseReceiptCheckpoint`) & Op 7 (`CloseAppliedProposal`) -/

private theorem drain_dest_keeps_owner_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {pre post : SvmState} {jC jD : Nat} {szC : UInt64}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hjC : jC < ms.length) (hjD : jD < ms.length) (hNe : jC ≠ jD)
    (hSzC : (c.acctOrEmpty (ms[jC]'hjC).key).data.size = szC.toNat)
    (hSzCPos : 0 < szC.toNat) (hWrC : metaIsWritable ms (ms[jC]'hjC).key = true)
    (hPreSp : pre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPreWO : WritesOnly (serializeTx c ms sg ix pid) pre
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC), szC)])
    (hSzLePad : szC.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (hDrain : IncentivesModule.drainClosedAccount
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD) pre = .ok () post) :
    ((c.accts (ms[jD]'hjD).key).isSome →
      ((commitTx c ms sg post).accts (ms[jD]'hjD).key).isSome) ∧
    ((commitTx c ms sg post).acctOrEmpty (ms[jD]'hjD).key).owner =
      (c.acctOrEmpty (ms[jD]'hjD).key).owner ∧
    ((commitTx c ms sg post).acctOrEmpty (ms[jD]'hjD).key).data =
      (c.acctOrEmpty (ms[jD]'hjD).key).data := by
  have hDrCopy := hDrain
  unfold IncentivesModule.drainClosedAccount at hDrCopy
  svm_symexec hDrCopy
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hIC := serializeTx_slot_info c ms sg ix pid S.bounds hjC (nonDup_of_local S hjC)
  have hID := serializeTx_slot_info c ms sg ix pid S.bounds hjD (nonDup_of_local S hjD)
  have h1C := hIC.1
  have h2C := hIC.2.1
  have h1D := hID.1
  have h2D := hID.2.1
  have hDPC := dataPtr_toNat_eq pid S.bounds hjC (nonDup_of_local S hjC)
  have hDPD := dataPtr_toNat_eq pid S.bounds hjD (nonDup_of_local S hjD)
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hC72 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hD72 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hPreMemD : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 88 +
        (c.acctOrEmpty (ms[jD]'hjD).key).data.size →
      pre.mem x = (serializeTx c ms sg ix pid).mem x := by
    intro x hx1 hx2
    exact hPreWO x (by omega) fun w hw hIn => by
      simp only [List.mem_singleton] at hw
      rw [hw] at hIn
      dsimp only at hIn
      unfold inSpan at hIn
      rcases slot_disjoint_ne S hjC hjD hNe with hlt | hgt
      · omega
      · omega
  have hPreMemC72 : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC).toNat + 72 ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC).toNat + 80 →
      pre.mem x = (serializeTx c ms sg ix pid).mem x := by
    intro x hx1 hx2
    exact hPreWO x (by omega) fun w hw hIn => by
      simp only [List.mem_singleton] at hw
      rw [hw] at hIn
      dsimp only at hIn
      unfold inSpan at hIn
      omega
  have hPostEqPreD : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 88 +
        (c.acctOrEmpty (ms[jD]'hjD).key).data.size →
      (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 72 ∨
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 80 ≤ x.toNat) →
      post.mem x = pre.mem x := by
    intro x hx1 hx2 hNotLam
    apply hframe.mem x
    intro hBad
    rcases hBad with hSt | ((hW1 | hW2) | hW3)
    · omega
    · unfold SymExec.WSpan at hW1
      rw [hD72] at hW1
      omega
    · unfold SymExec.WSpan at hW2
      rw [hC72] at hW2
      rcases slot_disjoint_ne S hjC hjD hNe with hlt | hgt
      · omega
      · omega
    · unfold SymExec.WSpan at hW3
      rw [u64_add_0] at hW3
      rcases slot_disjoint_ne S hjC hjD hNe with hlt | hgt
      · omega
      · omega
  have hWrD : metaIsWritable ms (ms[jD]'hjD).key = true := by
    have hWrS0 : (serializeTx c ms sg ix pid).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accIsWritableOffset) ≠ 0 := by
      have hWOff : ABI.accIsWritableOffset.toNat = 2 := rfl
      have h2Eq : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accIsWritableOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 2 := by
        rw [u64_add_toNat_noWrap (by omega), hWOff]
      have hEq : pre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accIsWritableOffset) =
          (serializeTx c ms sg ix pid).readU8
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accIsWritableOffset) :=
        hPreMemD _ (by omega) (by omega)
      rw [← hEq]
      exact hreq
    exact slot_writable_meta S hjD hWrS0
  have hLamCPre : pre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[jC]'hjC).key).lamports :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hPreMemC72 x (by omega) (by omega)).trans hIC.2.2.2.2.2.1
  have hLamCPos : 0 < (c.acctOrEmpty (ms[jC]'hjC).key).lamports.toNat := by
    cases hc : c.accts (ms[jC]'hjC).key with
    | none =>
      simp [Chain.acctOrEmpty, hc] at hSzC
      omega
    | some aC =>
      have hNe0 := hLive (ms[jC]'hjC).key hWrC aC hc
      unfold Chain.acctOrEmpty
      rw [hc]
      exact Nat.pos_of_ne_zero fun h0 => hNe0 (UInt64.toNat_inj.mp h0)
  have hAccMagicDisj : spansDisjoint
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC + ABI.accLamportsOffset) 8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC)) 4 := by
    unfold spansDisjoint
    exact Or.inl (by omega)
  have hLamDisj : spansDisjoint
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC + ABI.accLamportsOffset) 8
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accLamportsOffset) 8 := by
    unfold spansDisjoint
    rcases slot_disjoint_ne S hjC hjD hNe with hlt | hgt
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDestMagicDisj : spansDisjoint
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accLamportsOffset) 8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jC)) 4 := by
    unfold spansDisjoint
    rcases slot_disjoint_ne S hjC hjD hNe with hlt | hgt
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hEff := incentives_drainClosedAccount_effect hDrain (by omega) (by omega) (by omega)
    hAccMagicDisj hLamDisj hDestMagicDisj
  have hPostLamNe : post.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accLamportsOffset) ≠ 0 := by
    intro h0
    have hTo := congrArg UInt64.toNat h0
    rw [hEff.2.2, MathAuto.toNat_add_eq hadd, hLamCPre] at hTo
    change _ = 0 at hTo
    omega
  have hPostLive := commitTx_slot_live c ms sg post hWrD hjD rfl (nonDup_of_local S hjD) hPostLamNe
  have hDlEq : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accDataLenOffset) := by
    have hD80 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact (hPostEqPreD x (by omega) (by omega) (Or.inr (by omega))).trans
        (hPreMemD x (by omega) (by omega))
  have hOwnEq : readPubkey post (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD)) =
      (c.acctOrEmpty (ms[jD]'hjD).key).owner := by
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hOP : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact (hPostEqPreD x (by omega) (by omega) (Or.inl (by omega))).trans
        (hPreMemD x (by omega) (by omega))).trans hID.2.2.2.2.1
  have hDataEq : readByteArray post
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD))
      (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (ms[jD]'hjD).key).data := by
    have hSzD := slot_dataLen_toNat S hjD
    rw [hDlEq, hSzD]
    have hBM0 := bytesMatch_pre S hjD
    apply ByteArray.ext
    apply Array.ext
    · exact readByteArray_size post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD))
        (c.acctOrEmpty (ms[jD]'hjD).key).data.size
    · intro k _ hk2
      have hk1 : k < (c.acctOrEmpty (ms[jD]'hjD).key).data.size := hk2
      have hR := byteArrayRead_readByteArray post
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD))
        (c.acctOrEmpty (ms[jD]'hjD).key).data.size k hk1
      have hK : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD) +
          UInt64.ofNat k).toNat =
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD)).toNat + k := by
        rw [u64_add_toNat_noWrap (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hEqByte : post.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD) +
          UInt64.ofNat k) =
          (serializeTx c ms sg ix pid).mem
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD) + UInt64.ofNat k) :=
        (hPostEqPreD _ (by omega) (by omega) (Or.inr (by omega))).trans
          (hPreMemD _ (by omega) (by omega))
      have hPreByte : (serializeTx c ms sg ix pid).mem
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) jD) + UInt64.ofNat k) =
          (c.acctOrEmpty (ms[jD]'hjD).key).data.data[k]'hk2 := by
        have hB := hID.2.2.2.2.2.2.2.2.2 k hk1
        unfold byteArrayRead at hB
        simp only [hk1, ↓reduceDIte] at hB
        exact hB
      unfold byteArrayRead at hR
      simp only [readByteArray_size, hk1, ↓reduceDIte] at hR
      exact hR.trans (hEqByte.trans hPreByte)
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · rw [hPostLive]
    rfl
  · change ((match (commitTx c ms sg post).accts (ms[jD]'hjD).key with
      | some a => a
      | none => _)).owner = _
    rw [hPostLive]
    exact hOwnEq
  · change ((match (commitTx c ms sg post).accts (ms[jD]'hjD).key with
      | some a => a
      | none => _)).data = _
    rw [hPostLive]
    exact hDataEq

private theorem op6_meta {input : Ptr} {s s' : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseReceiptCheckpoint input s = .ok () s') :
    ∃ n cfg ix progId chk owner dest pre, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok chk s ∧ AccountView.nextCursor chk s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dest s ∧ 4 ≤ n.toNat ∧
      s.readU64 (chk + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      s.readU8 (chk + ABI.accIsWritableOffset) ≠ 0 ∧
      pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (SpanValid (AccountView.dataPtr chk) ReceiptCheckpoint.size →
        WritesOnly s pre [(AccountView.dataPtr chk, ReceiptCheckpoint.size)]) ∧
      ((pre.mem dest = 0xFF ∧ IncentivesModule.drainClosedAccount chk dest pre = .ok () s') ∨
       (pre.mem dest = 2 ∧ IncentivesModule.drainClosedAccount chk owner pre = .ok () s')) := by
  unfold handleCloseReceiptCheckpoint claimOpenSlot checkRec AccountView.requireNonDup
    IncentivesModule.resolveDrainDest at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      UInt64.le_iff_toNat_le.mp hreq, hreq_7, hreq_10, Nat.le_trans hframe.spLe hHi,
      fun valid => by close_writes_only hframe,
      Or.inl ⟨by simpa [SvmState.readU8, u64_add_0] using hc_1, h⟩⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      UInt64.le_iff_toNat_le.mp hreq, hreq_7, hreq_10, Nat.le_trans hframe.spLe hHi,
      fun valid => by close_writes_only hframe,
      Or.inr ⟨by
        simp only [SvmState.readU8, u64_add_0] at *
        assumption, h⟩⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      UInt64.le_iff_toNat_le.mp hreq, hreq_7, hreq_10, Nat.le_trans hframe.spLe hHi,
      fun valid => by close_writes_only hframe,
      Or.inl ⟨by simpa [SvmState.readU8, u64_add_0] using hc_1, h⟩⟩
  · exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, chk, owner, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
      UInt64.le_iff_toNat_le.mp hreq, hreq_7, hreq_10, Nat.le_trans hframe.spLe hHi,
      fun valid => by close_writes_only hframe,
      Or.inr ⟨by
        simp only [SvmState.readU8, u64_add_0] at *
        assumption, h⟩⟩

theorem op6_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 6) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg chk owner dest rest, ms = cfg :: chk :: owner :: dest :: rest ∧
      let c' := runInc c pid ms sg ix
      (c.acctOrEmpty chk.key).data.size = 160 ∧ c'.accts chk.key = none ∧
      ((c.accts dest.key).isSome → (c'.accts dest.key).isSome) ∧
      (c'.acctOrEmpty dest.key).owner = (c.acctOrEmpty dest.key).owner ∧
      (c'.acctOrEmpty dest.key).data = (c.acctOrEmpty dest.key).data ∧
      (∀ k, k ≠ chk.key → k ≠ dest.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleCloseReceiptCheckpoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 6) (opcodeInput_of_bounds S.bounds 6 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, chkV, ownV, dstV, pre, hp, hc1, hc2, hc3, hN4,
    hChkLen, hChkWrS, hPreSp, hPreWO, hBr⟩ := op6_meta (sp_ge 41 (by decide)) sp_le hRun
  obtain ⟨hNeq, _⟩ := len_ge_of_parse_op68 S hp
  obtain ⟨cfg, chk, owner, dest, rest, rfl⟩ := list_extract4_op68 (hNeq ▸ hN4)
  let ms' := cfg :: chk :: owner :: dest :: rest
  change LocalTxSetup c ms' sg ix pid at S
  change IncLive c ms' at hLive
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hK := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1
  have hO := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hK ▸ hc2)
  have hD := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms']) (hO ▸ hc3)
  subst hK
  subst hO
  subst hD
  have hChkSz : (c.acctOrEmpty chk.key).data.size = 160 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp [ms'])
    rw [hChkLen] at h
    exact h.symm
  have hChkWr := slot_writable_meta S (j := 1) (by simp [ms']) hChkWrS
  have hWO := hPreWO (slot_spanValid S (j := 1) (by simp [ms']) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide)))
  have hDrain : IncentivesModule.drainClosedAccount
      (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)
      (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) pre = .ok () post := by
    rcases hBr with ⟨_, hDr⟩ | ⟨hDup2, _⟩
    · exact hDr
    · exfalso
      have hI1 := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 1) (by simp [ms'])
        (nonDup_of_local S (j := 1) (by simp [ms']))
      have hID := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 3) (by simp [ms'])
        (nonDup_of_local S (j := 3) (by simp [ms']))
      have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      have h1C := hI1.1
      have h1D := hID.1
      have hDP1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by simp [ms'])
        (nonDup_of_local S (j := 1) (by simp [ms']))
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
      have hEq : pre.mem (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) =
          (serializeTx c ms' sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) :=
        hWO _ (by omega) fun w hw hIn => by
          simp only [List.mem_singleton] at hw
          rw [hw] at hIn
          change inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1))
            ReceiptCheckpoint.size (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) at hIn
          unfold inSpan at hIn
          rcases slot_disjoint_ne S (i := 1) (j := 3) (by simp [ms']) (by simp [ms']) (by decide)
            with hlt | hgt
          · omega
          · omega
      have hFF := (serializeTx_valid_input_of_bounds c ms' sg ix pid S.bounds).slotsValid 3 (by
        rw [txAccSpecs_length]
        simp [ms'])
      have hnd3 : ((txAccSpecs c ms' sg)[3]'(by
        rw [txAccSpecs_length]
        simp [ms'])).isDup = false := nonDup_of_local S (j := 3) (by simp [ms'])
      unfold ValidAccSlot at hFF
      rw [hnd3] at hFF
      simp only [Bool.false_eq_true, ↓reduceIte] at hFF
      have hM0 : (serializeTx c ms' sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 3) = 0xFF :=
        by simpa [SvmState.readU8, u64_add_0] using hFF.1
      rw [hEq, hM0] at hDup2
      exact absurd hDup2 (by decide)
  have hDestKeep := drain_dest_keeps_owner_data S hLive (jC := 1) (jD := 3)
    (szC := ReceiptCheckpoint.size) (by simp [ms']) (by simp [ms']) (by decide)
    hChkSz (by decide) hChkWr hPreSp hWO (by decide) hDrain
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  obtain ⟨_, _, _, _, _, hNone, _, hFr⟩ :=
    op6_closeReceiptCheckpoint_proved.1 c pid cfg chk owner dest rest sg ix S hLive hLen hTag hOk
  refine ⟨cfg, chk, owner, dest, rest, rfl, hChkSz, hNone, ?_, ?_, ?_, hFr⟩
  · rw [hRunEq]
    exact hDestKeep.1
  · rw [hRunEq]
    exact hDestKeep.2.1
  · rw [hRunEq]
    exact hDestKeep.2.2

private theorem op7_meta {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseAppliedProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied dest pre, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok prop s ∧ AccountView.nextCursor prop s = .ok applied s ∧
      AccountView.nextCursor applied s = .ok dest s ∧ 4 ≤ n.toNat ∧
      s.readU64 (applied + ABI.accDataLenOffset) = AppliedProposal.size ∧
      s.readU8 (applied + ABI.accIsWritableOffset) ≠ 0 ∧
      pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (SpanValid (AccountView.dataPtr applied) AppliedProposal.size →
        WritesOnly s pre [(AccountView.dataPtr applied, AppliedProposal.size)]) ∧
      IncentivesModule.drainClosedAccount applied dest pre = .ok () s' := by
  unfold handleCloseAppliedProposal applyDeadlineSlot checkRec AccountView.requireNonDup
    checkPdaKey at h
  simp only [bind_assoc] at h
  have h4 : (4 : UInt64).toNat = 4 := rfl
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, dest, _, hparse, hcursor, hcursor_1, hcursor_2,
    ?_, hreq_8, hreq_10, Nat.le_trans hframe.spLe hHi,
    fun valid => by close_writes_only hframe, h⟩
  rw [← h4]
  exact UInt64.le_iff_toNat_le.mp hreq

theorem op7_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 7) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg prop applied dest rest, ms = cfg :: prop :: applied :: dest :: rest ∧
      let c' := runInc c pid ms sg ix
      (c.acctOrEmpty applied.key).data.size = 80 ∧ c'.accts applied.key = none ∧
      ((c.accts dest.key).isSome → (c'.accts dest.key).isSome) ∧
      (c'.acctOrEmpty dest.key).owner = (c.acctOrEmpty dest.key).owner ∧
      (c'.acctOrEmpty dest.key).data = (c.acctOrEmpty dest.key).data ∧
      (∀ k, k ≠ applied.key → k ≠ dest.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleCloseAppliedProposal ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 7) (opcodeInput_of_bounds S.bounds 7 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, propV, appV, dstV, pre, hp, hc1, hc2, hc3, hN4,
    hAppLen, hAppWrS, hPreSp, hPreWO, hDrain⟩ := op7_meta (sp_ge 145 (by decide)) sp_le hRun
  obtain ⟨hNeq, _⟩ := len_ge_of_parse_op68 S hp
  obtain ⟨cfg, prop, applied, dest, rest, rfl⟩ := list_extract4_op68 (hNeq ▸ hN4)
  let ms' := cfg :: prop :: applied :: dest :: rest
  change LocalTxSetup c ms' sg ix pid at S
  change IncLive c ms' at hLive
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1
  have hA := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hP ▸ hc2)
  have hD := nextCursor_eq_of_bounds S.bounds (j := 2) (by simp [ms']) (hA ▸ hc3)
  subst hP
  subst hA
  subst hD
  have hAppSz : (c.acctOrEmpty applied.key).data.size = 80 := by
    have h := slot_dataLen_toNat S (j := 2) (by simp [ms'])
    rw [hAppLen] at h
    exact h.symm
  have hAppWr := slot_writable_meta S (j := 2) (by simp [ms']) hAppWrS
  have hWO := hPreWO (slot_spanValid S (j := 2) (by simp [ms']) (sz := AppliedProposal.size)
    (le_size_add_pad (by decide)))
  have hDestKeep := drain_dest_keeps_owner_data S hLive (jC := 2) (jD := 3)
    (szC := AppliedProposal.size) (by simp [ms']) (by simp [ms']) (by decide)
    hAppSz (by decide) hAppWr hPreSp hWO (by decide) hDrain
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  obtain ⟨_, _, _, _, _, _, hNone, _, hFr⟩ :=
    op7_closeAppliedProposal_proved.1 c pid cfg prop applied dest rest sg ix S hLive hLen hTag hOk
  refine ⟨cfg, prop, applied, dest, rest, rfl, hAppSz, hNone, ?_, ?_, ?_, hFr⟩
  · rw [hRunEq]
    exact hDestKeep.1
  · rw [hRunEq]
    exact hDestKeep.2.1
  · rw [hRunEq]
    exact hDestKeep.2.2

/-! ### Op 8 (`VetoPendingActivation`) -/

private theorem op8_meta {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleVetoPendingActivation input s = .ok () s') :
    ∃ n cfg ix progId origProp target s1, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok origProp s ∧
      AccountView.nextCursor origProp s = .ok target s ∧ 3 ≤ n.toNat ∧
      SymExec.SymFrame (fun _ => False) s s1 ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = INC_CFG_MAGIC ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (origProp + ABI.accDataLenOffset) = GovProposal.size ∧
      let p0 := GovProposal.read s (AccountView.dataPtr origProp)
      (p0.actionKind = 0 →
        s1.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
        s1.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
        (IncentiveTarget.read s1 (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC ∧
        (SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
          SpanValid (AccountView.dataPtr target) IncentiveTarget.size →
          WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size),
            (AccountView.dataPtr target, IncentiveTarget.size)])) ∧
      (p0.actionKind = 1 →
        s1.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
        s1.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
        (IncentiveTarget.read s1 (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC ∧
        (SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
          SpanValid (AccountView.dataPtr target) IncentiveTarget.size →
          spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size
            (AccountView.dataPtr cfg) IncentiveConfig.size →
          WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size),
            (AccountView.dataPtr target, IncentiveTarget.size)] ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).magic = INC_TARGET_MAGIC ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
            (IncentiveTarget.read s (AccountView.dataPtr target)).cfg ∧
          (IncentiveTarget.read s' (AccountView.dataPtr target)).activeWeight =
            (IncentiveTarget.read s (AccountView.dataPtr target)).activeWeight)) ∧
      (p0.actionKind = 2 →
        SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
        WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size)]) := by
  unfold handleVetoPendingActivation checkRec checkPdaKey at h
  simp only [bind_assoc] at h
  have h3 : (3 : UInt64).toNat = 3 := rfl
  svm_symexec +split h
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, ?_,
      hF₁, by assumption, by assumption, by assumption, by assumption,
      fun h0 => absurd (hc.symm.trans h0) (by decide),
      fun h1 => absurd (hc.symm.trans h1) (by decide),
      fun _ validCfg => by close_writes_only hframe⟩
    rw [← h3]
    exact UInt64.le_iff_toNat_le.mp (by assumption)
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, ?_,
      hF₁, by assumption, by assumption, by assumption, by assumption,
      fun _ => ⟨by assumption, by assumption, by assumption,
        fun validCfg validTgt => by close_writes_only hframe⟩,
      fun h1 => absurd (hc_2.symm.trans h1) (by decide),
      fun h2 => absurd (hc_2.symm.trans h2) (by decide)⟩
    rw [← h3]
    exact UInt64.le_iff_toNat_le.mp (by assumption)
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, s₁, hparse, hcursor, hcursor_1, ?_,
      hF₁, by assumption, by assumption, by assumption, by assumption,
      fun h0 => absurd h0 hc_2,
      fun _ => ⟨by assumption, by assumption, by assumption, fun validCfg validTgt hTC => ?_⟩,
      fun h2 => absurd h2 hc⟩
    · rw [← h3]
      exact UInt64.le_iff_toNat_le.mp (by assumption)
    · have hWO : WritesOnly s s' [(AccountView.dataPtr v.2.1, IncentiveConfig.size),
          (AccountView.dataPtr target, IncentiveTarget.size)] := by close_writes_only hframe
      have hPenW := validTgt.field_noWrap (off := IncentiveTarget.pendingWeightOff) (w := 8) (by decide)
      have hPenA := validTgt.field_noWrap (off := IncentiveTarget.pendingActivateEpochOff) (w := 8) (by decide)
      have hPenP := validTgt.field_noWrap (off := IncentiveTarget.pendingPropIdOff) (w := 8) (by decide)
      have hPenWO : IncentiveTarget.pendingWeightOff.toNat = 112 := rfl
      have hPenAO : IncentiveTarget.pendingActivateEpochOff.toNat = 120 := rfl
      have hPenPO : IncentiveTarget.pendingPropIdOff.toNat = 136 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hNotLow : ∀ x, inSpan (AccountView.dataPtr target) IncentiveTarget.size x →
          x.toNat < (AccountView.dataPtr target).toNat + 112 → s'.mem x = s.mem x := by
        intro x hx hLt
        apply hframe.mem x
        intro hBad
        rcases hBad with hSt | hw
        · have := validTgt.1
          unfold inSpan at hx
          omega
        · rcases hw with ((w | w) | w) | w
          · unfold SymExec.WSpan at w
            omega
          · unfold SymExec.WSpan at w
            omega
          · unfold SymExec.WSpan at w
            omega
          · have hIn := inSpan_of_field validCfg (by decide) w
            unfold spansDisjoint at hTC
            unfold inSpan at hx hIn
            omega
      refine ⟨hWO, ?_, ?_, ?_⟩
      · have hP := validTgt.field_noWrap (off := IncentiveTarget.magicOff) (w := 4) (by decide)
        have hEq : s'.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) =
            s.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) :=
          readU32_eq_of_memEqRange hP.2.1 fun x hx =>
            hNotLow x (by
              have h4 : (4 : UInt64).toNat = 4 := rfl
              have hOff : IncentiveTarget.magicOff.toNat = 0 := rfl
              have h144 : IncentiveTarget.size.toNat = 144 := rfl
              unfold inSpan at hx ⊢
              omega) (by
              have h4 : (4 : UInt64).toNat = 4 := rfl
              have hOff : IncentiveTarget.magicOff.toNat = 0 := rfl
              unfold inSpan at hx
              omega)
        have hMagS : s₁.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) =
            s.readU32 (AccountView.dataPtr target + IncentiveTarget.magicOff) :=
          readU32_eq_of_memEqRange hP.2.1 fun x hx =>
            hF₁.mem x (by
              intro hBad
              rcases hBad with hSt | hF
              · have := validTgt.1
                have hOff : IncentiveTarget.magicOff.toNat = 0 := rfl
                unfold inSpan at hx
                omega
              · exact hF)
        exact hEq.trans (hMagS.symm.trans (by assumption))
      · have hP := validTgt.field_noWrap (off := IncentiveTarget.cfgOff) (w := 32) (by decide)
        exact readPubkey_eq_of_memEqRange hP.2.1 fun x hx =>
          hNotLow x (by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hOff : IncentiveTarget.cfgOff.toNat = 8 := rfl
            have h144 : IncentiveTarget.size.toNat = 144 := rfl
            unfold inSpan at hx ⊢
            omega) (by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hOff : IncentiveTarget.cfgOff.toNat = 8 := rfl
            unfold inSpan at hx
            omega)
      · have hP := validTgt.field_noWrap (off := IncentiveTarget.activeWeightOff) (w := 8) (by decide)
        exact readU64_eq_of_memEqRange hP.2.1 fun x hx =>
          hNotLow x (by
            have hOff : IncentiveTarget.activeWeightOff.toNat = 104 := rfl
            have h144 : IncentiveTarget.size.toNat = 144 := rfl
            unfold inSpan at hx ⊢
            omega) (by
            have hOff : IncentiveTarget.activeWeightOff.toNat = 104 := rfl
            unfold inSpan at hx
            omega)
  · cases h

theorem op8_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 8) (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg origProp target rest, ms = cfg :: origProp :: target :: rest ∧
      let c0 := cfgOf c cfg.key
      let p0 := propOf c origProp.key
      let t0 := tgtOf c target.key
      let c' := runInc c pid ms sg ix
      let cfg' := cfgOf c' cfg.key
      let t' := tgtOf c' target.key
      let cur := (c.slot.toNat - c0.genesisSlot.toNat) / c0.epochLenSlots.toNat
      (c.acctOrEmpty cfg.key).owner = pid ∧ (c.acctOrEmpty cfg.key).data.size = 208 ∧
      c0.magic = INC_CFG_MAGIC ∧ 0 < c0.epochLenSlots.toNat ∧ c0.genesisSlot.toNat ≤ c.slot.toNat ∧
      (c'.accts cfg.key).isSome ∧ (c'.acctOrEmpty cfg.key).owner = pid ∧
      (c'.acctOrEmpty cfg.key).data.size = 208 ∧ incFrozenEq c0 cfg' ∧
      (p0.actionKind = 2 ∨ p0.actionKind = 0 ∨ p0.actionKind = 1) ∧
      (p0.actionKind = 0 →
        (c.acctOrEmpty target.key).owner = pid ∧ (c.acctOrEmpty target.key).data.size = 144 ∧
        t0.magic = INC_TARGET_MAGIC ∧ t0.cfg = cfg.key ∧ t0.activeWeight = 0 ∧
        cur < t0.pendingActivateEpoch.toNat ∧ (c'.acctOrEmpty target.key).data.size = 144 ∧
        t'.magic = 0 ∧ tgtBound t0 ≤ c0.weightReserve.toNat ∧
        cfg'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat) ∧
      (p0.actionKind = 1 →
        (c.acctOrEmpty target.key).owner = pid ∧ (c.acctOrEmpty target.key).data.size = 144 ∧
        t0.magic = INC_TARGET_MAGIC ∧ t0.cfg = cfg.key ∧ cur < t0.pendingActivateEpoch.toNat ∧
        (c'.accts target.key).isSome ∧ (c'.acctOrEmpty target.key).owner = pid ∧
        (c'.acctOrEmpty target.key).data.size = 144 ∧ t'.magic = INC_TARGET_MAGIC ∧
        t'.cfg = cfg.key ∧ t'.activeWeight = t0.activeWeight ∧
        t'.pendingWeight = 0 ∧ t'.pendingActivateEpoch = 0 ∧
        tgtBound t0 ≤ c0.weightReserve.toNat ∧ tgtBound t' = t0.activeWeight.toNat ∧
        cfg'.weightReserve.toNat + tgtBound t0 = c0.weightReserve.toNat + tgtBound t') ∧
      (p0.actionKind = 2 →
        cfg'.weightReserve = c0.weightReserve ∧ c'.accts target.key = c.accts target.key) ∧
      (∀ k, k ≠ cfg.key → k ≠ target.key → c'.accts k = c.accts k) := by
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleVetoPendingActivation ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post :=
    (dispatch_eq_of_opcode (op := 8) (opcodeInput_of_bounds S.bounds 8 (by omega) hTag)).symm.trans hDisp
  obtain ⟨n, cfgV, ixS, progV, propV, tgtV, s1, hp, hc1, hc2, hN3, hF1,
    hCfgLen, hCfgMagS, hCfgWrS, hPropLen, hK0, hK1, hK2⟩ :=
    op8_meta (sp_ge 145 (by decide)) sp_le hRun
  obtain ⟨hNeq, _⟩ := len_ge_of_parse_op68 S hp
  obtain ⟨cfg, origProp, target, rest, rfl⟩ := list_extract3_op68 (hNeq ▸ hN3)
  let ms' := cfg :: origProp :: target :: rest
  change LocalTxSetup c ms' sg ix pid at S
  change IncLive c ms' at hLive
  change SymExec.SymFrame (fun _ => False) (serializeTx c ms' sg ix pid) s1 at hF1
  obtain ⟨_, rfl, _, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hP := nextCursor_eq_of_bounds S.bounds (j := 0) (by simp [ms']) hc1
  have hT := nextCursor_eq_of_bounds S.bounds (j := 1) (by simp [ms']) (hP ▸ hc2)
  subst hP
  subst hT
  have hS1Mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c ms' sg ix pid).mem x := by
    intro x hx
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hSpHi : (serializeTx c ms' sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := sp_le
    exact hF1.mem x (by
      intro hBad
      rcases hBad with hSt | hF
      · omega
      · exact hF)
  obtain ⟨hCfgOwn, _, _, _, _, hEpPos, hGenLe, hFrz, hKinds, hOp8K2, hOp8K0, hOp8K1, hFr⟩ :=
    op8_vetoPendingActivation_proved.1 c pid cfg origProp target rest sg ix S hLive hLen hTag hOk
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
    have h := slot_dataLen_toNat S (j := 0) (by simp [ms'])
    rw [hCfgLen] at h
    exact h.symm
  have hPropSz : (c.acctOrEmpty origProp.key).data.size = 144 := by
    have h := slot_dataLen_toNat S (j := 1) (by simp [ms'])
    rw [hPropLen] at h
    exact h.symm
  have hCfgMag : (cfgOf c cfg.key).magic = INC_CFG_MAGIC :=
    (congrArg IncentiveConfig.magic ((bytesMatch_pre S (j := 0) (by simp [ms'])).cfg hCfgSz)).trans hCfgMagS
  have hPropPre : GovProposal.read (serializeTx c ms' sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 1)) = propOf c origProp.key :=
    ((bytesMatch_pre S (j := 1) (by simp [ms'])).prop hPropSz).symm
  rw [hPropPre] at hK0 hK1 hK2
  have hCfgWr := slot_writable_meta S (j := 0) (by simp [ms']) hCfgWrS
  have hSpan0 := slot_spanValid S (j := 0) (by simp [ms']) (sz := IncentiveConfig.size)
    (le_size_add_pad (by decide))
  have hSpan2 := slot_spanValid S (j := 2) (by simp [ms']) (sz := IncentiveTarget.size)
    (le_size_add_pad (by decide))
  have hDisj20 := slot_data_disjoint S (i := 2) (j := 0) (by simp [ms']) (by simp [ms'])
    (by decide) (sz1 := IncentiveTarget.size) (sz2 := IncentiveConfig.size)
    (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  have hWOAll : WritesOnly (serializeTx c ms' sg ix pid) post
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0), IncentiveConfig.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2), IncentiveTarget.size)] := by
    rcases hKinds with hk2 | hk0 | hk1
    · exact writesOnly_mono_op68 (hK2 hk2 hSpan0) fun w hw => by
        simp only [List.mem_cons] at hw ⊢
        rcases hw with rfl | hN
        · exact Or.inl rfl
        · exact False.elim (List.not_mem_nil hN)
    · exact (hK0 hk0).2.2.2 hSpan0 hSpan2
    · exact ((hK1 hk1).2.2.2 hSpan0 hSpan2 hDisj20).1
  have hI2 := serializeTx_slot_info c ms' sg ix pid S.bounds (j := 2) (by simp [ms'])
    (nonDup_of_local S (j := 2) (by simp [ms']))
  have hS1Len2 : s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accDataLenOffset) =
      (serializeTx c ms' sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accDataLenOffset) := by
    have h1 := hI2.1
    have h2 := hI2.2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hS1Mem x (by
        unfold inSpan at hx
        omega)
  have hS1Wr2 : s1.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accIsWritableOffset) =
      (serializeTx c ms' sg ix pid).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accIsWritableOffset) := by
    have h1 := hI2.1
    have h2 := hI2.2.1
    have h2O : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2 + ABI.accIsWritableOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2).toNat + 2 := by
      rw [u64_add_toNat_noWrap (by omega), h2O]
    exact hS1Mem _ (by omega)
  have hS1Tgt2 : IncentiveTarget.read s1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) =
      IncentiveTarget.read (serializeTx c ms' sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) := by
    have hDP2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by simp [ms'])
      (nonDup_of_local S (j := 2) (by simp [ms']))
    have h1 := hI2.1
    exact IncentiveTarget.read_eq_of_mem_agree hSpan2 fun x hx =>
      (hS1Mem x (by
        unfold inSpan at hx
        omega)).symm
  have hInW : ∀ w ∈ [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0), IncentiveConfig.size),
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2), IncentiveTarget.size)],
      ∃ (i : Nat) (hi : i < ms'.length),
        ((ms'[i]'hi).key = cfg.key ∨ (ms'[i]'hi).key = target.key) ∧
        w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) i) ∧
        w.2.toNat ≤ (c.acctOrEmpty (ms'[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨0, by simp [ms'], Or.inl rfl, rfl,
        le_size_add_pad (n := IncentiveConfig.size.toNat) (by decide)⟩
    · exact ⟨2, by simp [ms'], Or.inr rfl, rfl,
        le_size_add_pad (n := IncentiveTarget.size.toNat) (by decide)⟩
  have hHdr0 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
    (DirtyKeys := fun k => k = cfg.key ∨ k = target.key) hInW
    (j := 0) (by simp [ms']) hCfgWr (by simp [ms', hCfgSz])
  have hRunEq : runInc c pid ms' sg ix = commitTx c ms' sg post := runInc_of_ok hDisp
  refine ⟨cfg, origProp, target, rest, rfl, hCfgOwn, hCfgSz, hCfgMag, hEpPos, hGenLe,
    ?_, ?_, ?_, hFrz, hKinds, ?_, ?_, ?_, hFr⟩
  · rw [hRunEq]
    exact hHdr0.1
  · rw [hRunEq]
    exact hHdr0.2.1.trans hCfgOwn
  · rw [hRunEq]
    exact hHdr0.2.2.1.trans hCfgSz
  · intro hk0
    obtain ⟨hTgtLen, hTgtWrS, hTgtMagS, _⟩ := hK0 hk0
    rw [hS1Len2] at hTgtLen
    rw [hS1Wr2] at hTgtWrS
    rw [hS1Tgt2] at hTgtMagS
    obtain ⟨hTgtOwn, hTgtCfg0, _, hCurLt, _, hAct0, _, _, hMag0, _, _, _, hBndLe, hBnd0, hResCons⟩ :=
      hOp8K0 hk0
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms'])
      rw [hTgtLen] at h
      exact h.symm
    have hTgtMag : (tgtOf c target.key).magic = INC_TARGET_MAGIC :=
      (congrArg IncentiveTarget.magic ((bytesMatch_pre S (j := 2) (by simp [ms'])).target hTgtSz)).trans hTgtMagS
    have hTgtWr := slot_writable_meta S (j := 2) (by simp [ms']) hTgtWrS
    have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
      (DirtyKeys := fun k => k = cfg.key ∨ k = target.key) hInW
      (j := 2) (by simp [ms']) hTgtWr (by simp [ms', hTgtSz])
    refine ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg0, hAct0, hCurLt, ?_, hMag0, hBndLe, by omega⟩
    rw [hRunEq]
    exact hHdr2.2.2.1.trans hTgtSz
  · intro hk1
    obtain ⟨hTgtLen, hTgtWrS, hTgtMagS, hPost1⟩ := hK1 hk1
    rw [hS1Len2] at hTgtLen
    rw [hS1Wr2] at hTgtWrS
    rw [hS1Tgt2] at hTgtMagS
    obtain ⟨_, hMagPost, hCfgKept, hActKept⟩ := hPost1 hSpan0 hSpan2 hDisj20
    obtain ⟨hTgtOwn, hTgtCfg0, _, hCurLt, _, hPW0, hPA0, _, hBndLe, hBnd', hResCons⟩ := hOp8K1 hk1
    have hTgtSz : (c.acctOrEmpty target.key).data.size = 144 := by
      have h := slot_dataLen_toNat S (j := 2) (by simp [ms'])
      rw [hTgtLen] at h
      exact h.symm
    have hTgtPre : tgtOf c target.key = IncentiveTarget.read (serializeTx c ms' sg ix pid)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) :=
      (bytesMatch_pre S (j := 2) (by simp [ms'])).target hTgtSz
    have hTgtMag : (tgtOf c target.key).magic = INC_TARGET_MAGIC := by
      rw [hTgtPre]
      exact hTgtMagS
    have hTgtWr := slot_writable_meta S (j := 2) (by simp [ms']) hTgtWrS
    have hHdr2 := slot_hdr_kept_of_data_writesOnly S hLive hWOAll
      (DirtyKeys := fun k => k = cfg.key ∨ k = target.key) hInW
      (j := 2) (by simp [ms']) hTgtWr (by simp [ms', hTgtSz])
    have hTgtPost : tgtOf (commitTx c ms' sg post) target.key =
        IncentiveTarget.read post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 2)) :=
      hHdr2.2.2.2.target (hHdr2.2.2.1.trans hTgtSz)
    refine ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg0, hCurLt, ?_, ?_, ?_, ?_, ?_, ?_,
      hPW0, hPA0, hBndLe, hBnd', hResCons⟩
    · rw [hRunEq]
      exact hHdr2.1
    · rw [hRunEq]
      exact hHdr2.2.1.trans hTgtOwn
    · rw [hRunEq]
      exact hHdr2.2.2.1.trans hTgtSz
    · rw [hRunEq, hTgtPost]
      exact hMagPost
    · rw [hRunEq, hTgtPost, hCfgKept, ← hTgtPre]
      exact hTgtCfg0
    · rw [hRunEq, hTgtPost, hActKept, ← hTgtPre]
  · intro hk2
    obtain ⟨_, _, _, _, _, hResEq, hTgtFr, _⟩ := hOp8K2 hk2
    exact ⟨hResEq, hTgtFr⟩

end Percolator.Incentives.Proofs
