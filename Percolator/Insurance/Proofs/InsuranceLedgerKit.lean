/-
  Percolator.Insurance.Proofs.InsuranceLedgerKit — Shared list-sum algebra, `isInsReceipt`
  helpers, and `op3_lamports_no_wrap` for `InsuranceShareLedger` and `InsuranceOwnerFrame`.
-/
import Percolator.Insurance.Proofs.InsuranceCpiFrames
import Percolator.Insurance.Proofs.InsuranceOp2Frame
import Percolator.Insurance.Proofs.InsuranceOp0Frame

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### `liveReceiptSum` List Algebra -/

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem liveReceiptSum_cons (c : Chain) (pid pk k : Pubkey) (ks : List Pubkey) :
    liveReceiptSum c pid pk (k :: ks) = receiptSharesOf c pid pk k + liveReceiptSum c pid pk ks := by
  unfold liveReceiptSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift (receiptSharesOf c pid pk) ks (receiptSharesOf c pid pk k)

theorem liveReceiptSum_le_of_pointwise {c1 c2 : Chain} {pid pk : Pubkey} {ks : List Pubkey}
    (h : ∀ k ∈ ks, receiptSharesOf c1 pid pk k ≤ receiptSharesOf c2 pid pk k) :
    liveReceiptSum c1 pid pk ks ≤ liveReceiptSum c2 pid pk ks := by
  induction ks with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    rw [liveReceiptSum_cons, liveReceiptSum_cons]
    exact Nat.add_le_add (h k (List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem k hx))

theorem liveReceiptSum_update_mem {c1 c2 : Chain} {pid pk r : Pubkey} {ks : List Pubkey}
    (hNd : ks.Nodup) (hMem : r ∈ ks)
    (hOther : ∀ k ∈ ks, k ≠ r → receiptSharesOf c2 pid pk k ≤ receiptSharesOf c1 pid pk k) :
    liveReceiptSum c2 pid pk ks + receiptSharesOf c1 pid pk r ≤
      liveReceiptSum c1 pid pk ks + receiptSharesOf c2 pid pk r := by
  induction ks with
  | nil => cases hMem
  | cons k ks ih =>
    rw [List.nodup_cons] at hNd
    rw [liveReceiptSum_cons, liveReceiptSum_cons]
    rcases List.mem_cons.mp hMem with rfl | hIn
    · have hRest : liveReceiptSum c2 pid pk ks ≤ liveReceiptSum c1 pid pk ks :=
        liveReceiptSum_le_of_pointwise fun x hx =>
          hOther x (List.mem_cons_of_mem r hx) (fun hEq => hNd.1 (hEq ▸ hx))
      omega
    · have hK : receiptSharesOf c2 pid pk k ≤ receiptSharesOf c1 pid pk k :=
        hOther k List.mem_cons_self (fun hEq => hNd.1 (hEq ▸ hIn))
      have hRest := ih hNd.2 hIn fun x hx hne => hOther x (List.mem_cons_of_mem k hx) hne
      omega

theorem receiptSharesOf_le_liveReceiptSum {c : Chain} {pid pk r : Pubkey} {ks : List Pubkey}
    (hMem : r ∈ ks) :
    receiptSharesOf c pid pk r ≤ liveReceiptSum c pid pk ks := by
  induction ks with
  | nil => cases hMem
  | cons k ks ih =>
    rw [liveReceiptSum_cons]
    rcases List.mem_cons.mp hMem with rfl | hIn
    · omega
    · have := ih hIn
      omega

theorem liveReceiptSum_eq_zero_of_all_zero {c : Chain} {pid pk : Pubkey} {ks : List Pubkey}
    (h : ∀ k ∈ ks, receiptSharesOf c pid pk k = 0) :
    liveReceiptSum c pid pk ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [liveReceiptSum_cons, h k List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem k hx)]

theorem isInsReceipt_eq_of_accts {c1 c2 : Chain} {pid pk k : Pubkey}
    (h : c1.accts k = c2.accts k) :
    isInsReceipt c1 pid pk k = isInsReceipt c2 pid pk k := by
  unfold isInsReceipt
  rw [h]

theorem receiptSharesOf_eq_of_accts {c1 c2 : Chain} {pid pk k : Pubkey}
    (h : c1.accts k = c2.accts k) :
    receiptSharesOf c1 pid pk k = receiptSharesOf c2 pid pk k := by
  unfold receiptSharesOf Chain.acctOrEmpty
  rw [isInsReceipt_eq_of_accts h, h]

theorem isInsReceipt_true_iff {c : Chain} {pid pk k : Pubkey} :
    isInsReceipt c pid pk k = true ↔
      ∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data.size = InsRecOff.size.toNat ∧
        (InsReceiptView.readBytes a.data).magic = MAGIC_INS_RECPT ∧
        (InsReceiptView.readBytes a.data).pool = pk := by
  unfold isInsReceipt
  cases h : c.accts k with
  | none =>
    simp
  | some a =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem isInsReceipt_false_of_ne_pool {c : Chain} {pid pk k : Pubkey} {a : ChainAcct}
    (hLk : c.accts k = some a) (hNe : (InsReceiptView.readBytes a.data).pool ≠ pk) :
    isInsReceipt c pid pk k = false := by
  cases h : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a', hLk', _, _, _, hPool⟩ := isInsReceipt_true_iff.mp h
    rw [hLk] at hLk'
    obtain rfl := Option.some.inj hLk'
    exact absurd hPool hNe

theorem isInsReceipt_false_of_ne_magic {c : Chain} {pid pk k : Pubkey} {a : ChainAcct}
    (hLk : c.accts k = some a) (hNe : (InsReceiptView.readBytes a.data).magic ≠ MAGIC_INS_RECPT) :
    isInsReceipt c pid pk k = false := by
  cases h : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a', hLk', _, _, hMag, _⟩ := isInsReceipt_true_iff.mp h
    rw [hLk] at hLk'
    obtain rfl := Option.some.inj hLk'
    exact absurd hMag hNe

theorem isInsReceipt_false_of_owner_ne {c : Chain} {pid pk k : Pubkey}
    (h : ∀ a, c.accts k = some a → a.owner ≠ pid) :
    isInsReceipt c pid pk k = false := by
  cases hR : isInsReceipt c pid pk k with
  | false => rfl
  | true =>
    obtain ⟨a, hLk, hOwn, _, _, _⟩ := isInsReceipt_true_iff.mp hR
    exact absurd hOwn (h a hLk)

theorem magic_pool_ne_recpt : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT := by decide

theorem acct_some_of_owner_ne_zero {c : Chain} {pid k : Pubkey}
    (hPidNz : pid ≠ Pubkey.zero) (hOwn : (c.acctOrEmpty k).owner = pid) :
    ∃ a, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty at hOwn ⊢
  cases h : c.accts k with
  | none =>
    rw [h] at hOwn
    exact absurd hOwn.symm hPidNz
  | some a => exact ⟨a, rfl, rfl⟩

/-! ### Op 3 (`CloseReceipt`) Lamports No-Wrap Helper -/

theorem op3_lamports_no_wrap {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hOk : insOk c pid ms sg ix = true)
    {receipt owner : TxAccMeta} {rest : List TxAccMeta} (hMs : ms = receipt :: owner :: rest) :
    (c.acctOrEmpty owner.key).lamports.toNat + (c.acctOrEmpty receipt.key).lamports.toNat < 2 ^ 64 ∧
    metaIsWritable ms receipt.key = true := by
  let s0 := serializeTx c ms sg ix pid
  have hStepEx : ∃ sPost, InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPost := by
    unfold insOk Contract.succeeded at hOk
    cases hD : InsuranceModule.dispatch ACC_MEM_LO s0 with
    | err _ _ =>
      rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hD] at hOk
      cases hOk
    | ok u sPost =>
      cases u
      exact ⟨sPost, rfl⟩
  obtain ⟨sPost, hDisp⟩ := hStepEx
  have hv := S.bounds.valid_input pid
  have hOp3 : InsuranceModule.dispatch ACC_MEM_LO s0 = handleCloseReceipt ACC_MEM_LO s0 := by
    have hIxLt64 : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := by
      apply decide_eq_true
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    unfold InsuranceModule.dispatch
    rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
    dsimp only
    have hReq : SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s0 =
        .ok () s0 := by
      unfold SolanaM.require
      rw [hGe1]
      rfl
    rw [CheckedDispatch.bind_ok hReq]
    have hByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 3 := by
      have hB := S.ixByte 0 hIx
      have h0 : (serializeTx c ms sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
        simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
          UInt64.toNat_zero] using hB
      exact h0.trans hOp
    have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 3 s0 := by
      show SvmStep.ok (s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s0 =
        .ok 3 s0
      rw [hByte]
    rw [CheckedDispatch.bind_ok hLd]
    rfl
  rw [hOp3] at hDisp
  unfold handleCloseReceipt at hDisp
  have h2 : 2 ≤ ms.length := by
    rw [hMs]
    simp
  have hK0 : (ms[0]'(by omega)).key = receipt.key := by simp [hMs]
  have hK1 : (ms[1]'(by omega)).key = owner.key := by simp [hMs]
  obtain ⟨⟨a0, a1, ixSl, pidPtr⟩, sP2, hP2, hDisp⟩ := (bind_ok_iff ..).mp hDisp
  have hSlots2 : sP2 = s0 ∧ a0 = S.slots.slotPtr 0 ∧ a1 = S.slots.slotPtr 1 := by
    unfold Input.parseStrict2 Input.parse2 Input.numAccounts at hP2
    obtain ⟨w, sP2a, hP2a, hP2b⟩ := (bind_ok_iff ..).mp hP2
    have hsP2a := ro_bind (ro_rawLoadU64 _) (fun _ => ro_bind (ro_require _ _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_skipAccounts _ _) fun _ => ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _) _ _ _ hP2a
    rw [hsP2a] at hP2a hP2b
    have hNum : rawLoadU64 ACC_MEM_LO s0 = .ok (UInt64.ofNat (txAccSpecs c ms sg).length) s0 := by
      show SvmStep.ok (s0.readU64 ACC_MEM_LO) s0 = _
      rw [hv.numAccsEq]
    rw [CheckedDispatch.bind_ok hNum] at hP2a
    dsimp only at hP2a
    obtain ⟨_, _, hP2a⟩ := ro_peel (ro_require _ _) hP2a
    have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := by
      unfold Input.firstAccount accPtr accOffsetNat
      cases txAccSpecs c ms sg with
      | nil => exact (UInt64.add_zero _).symm
      | cons _ _ => exact (UInt64.add_zero _).symm
    rw [hFirst] at hP2a
    have hNext0 : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) s0 :=
      hv.nextCursor_at (by
        rw [txAccSpecs_length]
        omega)
    rw [CheckedDispatch.bind_ok hNext0] at hP2a
    obtain ⟨_, _, hP2a⟩ := ro_peel (ro_nextCursor _) hP2a
    obtain ⟨_, _, hP2a⟩ := ro_peel (ro_skipAccounts _ _) hP2a
    obtain ⟨_, _, hP2a⟩ := ro_peel (ro_rawLoadU64 _) hP2a
    obtain ⟨hTupA, _⟩ := SvmStep.ok.inj hP2a
    subst hTupA
    obtain ⟨_, _, hP2b⟩ := ro_peel (ro_requireNonDup _ _) hP2b
    obtain ⟨_, _, hP2b⟩ := ro_peel (ro_requireNonDup _ _) hP2b
    obtain ⟨hTup, hsP2⟩ := SvmStep.ok.inj hP2b
    exact ⟨hsP2.symm, (congrArg Prod.fst hTup).symm, (congrArg (fun x => x.2.1) hTup).symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := hSlots2
  unfold Query.Close.runNoClock Query.Close.run closeAction at hDisp
  dsimp only at hDisp
  obtain ⟨_, _, hDisp⟩ := ro_peel (ro_require _ _) hDisp
  obtain ⟨_, sQ, hQ, hDisp⟩ := (bind_ok_iff ..).mp hDisp
  have hQFacts : sQ = s0 ∧ metaIsWritable ms receipt.key = true := by
    simp only [closeQuery, Query.bind, Query.check, Query.same, Query.writable, Query.signer,
      Query.size, Query.tag, Query.word, Query.Key.ptr, Bind.bind] at hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_pubkeyEq _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨wRec, hWRec, hQ⟩ := ro_peel (ro_isWritable _) hQ
    obtain ⟨_, hReqW, hQ⟩ := ro_peel (ro_require _ _) hQ
    have hWr0 : metaIsWritable ms receipt.key = true := by
      have hbT : wRec = true := by
        unfold SolanaM.require at hReqW
        cases wRec with
        | false => cases hReqW
        | true => rfl
      subst hbT
      unfold AccountView.isWritable at hWRec
      obtain ⟨w, _, hW, hP⟩ := (bind_ok_iff ..).mp hWRec
      obtain ⟨hWVal, rfl⟩ := SvmStep.ok.inj hW
      obtain ⟨hBne, _⟩ := SvmStep.ok.inj hP
      have hNe : w ≠ 0 := by
        intro h0
        rw [h0] at hBne
        cases hBne
      have hF := (S.facts 0 (by omega)).writable
      have hS0 : s0.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) =
          S.slots.sPre.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) := rfl
      change s0.readU8 (S.slots.slotPtr 0 + ABI.accIsWritableOffset) = w at hWVal
      rw [← hWVal, hS0] at hNe
      have hW0 := hF.mp hNe
      unfold TxSlotBundle.key TxSlotBundle.accMeta at hW0
      rw [hK0] at hW0
      exact hW0
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_isWritable _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_isSigner _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_pubkeyEq _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_dataLen _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_loadU32 _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_pubkeyEq _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_require _ _) hQ
    obtain ⟨_, _, hQ⟩ := ro_peel (ro_loadU64 _ _) hQ
    exact ⟨ro_require _ _ _ _ _ hQ, hWr0⟩
  obtain ⟨rfl, hWr0⟩ := hQFacts
  obtain ⟨_, _, hDisp⟩ := ro_peel (ro_pure _) hDisp
  obtain ⟨_, _, hDisp⟩ := ro_peel (ro_pure _) hDisp
  obtain ⟨lam, hLam, hDisp⟩ := ro_peel (ro_lamports _) hDisp
  obtain ⟨dstLam, hDstLam, hDisp⟩ := ro_peel (ro_lamports _) hDisp
  obtain ⟨total, hAdd, _⟩ := ro_peel (ro_checkedAdd64 _ _) hDisp
  have hLamEq : lam = (c.acctOrEmpty receipt.key).lamports := by
    obtain ⟨h1, _⟩ := SvmStep.ok.inj hLam
    have hF := (S.facts 0 (by omega)).lamports
    have hA : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK0
    rw [hA] at hF
    exact h1.symm.trans hF
  have hDstEq : dstLam = (c.acctOrEmpty owner.key).lamports := by
    obtain ⟨h1, _⟩ := SvmStep.ok.inj hDstLam
    have hF := (S.facts 1 (by omega)).lamports
    have hA : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty owner.key := congrArg c.acctOrEmpty hK1
    rw [hA] at hF
    exact h1.symm.trans hF
  have hNoWrap : dstLam.toNat + lam.toNat < 2 ^ 64 := by
    unfold checkedAdd64 at hAdd
    obtain ⟨_, hReq, _⟩ := ro_peel (ro_require _ _) hAdd
    obtain ⟨hGe, _⟩ := (require_ok_iff ..).mp hReq
    have hLe : dstLam.toNat ≤ (dstLam + lam).toNat :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    exact Classical.byContradiction fun hOv => by
      have hGe64 : 2 ^ 64 ≤ dstLam.toNat + lam.toNat := Nat.not_lt.mp hOv
      have hMod : (dstLam + lam).toNat = dstLam.toNat + lam.toNat - 2 ^ 64 := by
        have hSum : (dstLam + lam).toNat = (dstLam.toNat + lam.toNat) % 2 ^ 64 := rfl
        rw [hSum, Nat.mod_eq_sub_mod hGe64, Nat.mod_eq_of_lt (by
          have := dstLam.toNat_lt
          have := lam.toNat_lt
          omega)]
      have := lam.toNat_lt
      omega
  rw [hLamEq, hDstEq] at hNoWrap
  exact ⟨hNoWrap, hWr0⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
