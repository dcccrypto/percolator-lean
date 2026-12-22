import Percolator.Insurance.Audit.Insurance
import Percolator.Insurance.Abi.Insurance
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.AbstractInsuranceSpecs
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.Insurance

Kernel-pure proofs of all `Percolator.Insurance.Audit` promises and concrete outer-existential (`∃`)
non-vacuity witnesses directly over REAL compiled `Percolator.InsuranceModule.dispatch`.
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open LeanSVM.Verify.HandlerContract.Contract (byteArrayReadU64_patch_u64)
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)
open scoped LeanSVM.Verify.Query

/-! ### Shared Contract, Patch & View Bridge Helpers -/

private theorem commit_unchanged_of_apply {a : Contract} {s : Scope} {c : Chain} {k : Pubkey}
    (hLive : InsLive c s.metas) (hApp : a.apply c.acctOrEmpty k = c.acctOrEmpty k) :
    a.commit s c k = c.accts k := by
  simp only [Contract.commit, hApp]
  split
  · next hWr =>
    cases hLk : c.accts k with
    | none => simp [Chain.acctOrEmpty, hLk]
    | some acc =>
      have hNz : acc.lamports ≠ 0 := hLive k hWr acc hLk
      simp [Chain.acctOrEmpty, hLk, beq_false_of_ne hNz]
  · rfl

private theorem acct_some_of_size_pos {c : Chain} {k : Pubkey}
    (hSz : 0 < (c.acctOrEmpty k).data.size) :
    ∃ a, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  cases h : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, h] at hSz
  | some a =>
    exact ⟨a, rfl, by simp [Chain.acctOrEmpty, h]⟩

private theorem insOk_false_of_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {s' : SvmState}
    (hErr : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e s') :
    insOk c pid ms sg ix = false ∧ (runIns c pid ms sg ix).accts = c.accts := by
  simp [insOk, runIns, executeChainTxn, Contract.succeeded, hErr]

private theorem insOk_false_iff_outcome {a : Contract} {pda : Pubkey → Pubkey → Prop}
    {s : Scope} {c : Chain} {ok : Bool} {accts : Pubkey → Option ChainAcct}
    (out : a.Outcome pda s c ok accts) (hDis : ¬ a.Enabled pda s c.acctOrEmpty) :
    ok = false ∧ accts = c.accts := by
  have hF : ok = false := by
    cases h : ok with
    | false => rfl
    | true => exact absurd (out.1.mp h) hDis
  refine ⟨hF, ?_⟩
  rw [out.2, hF]
  rfl

private theorem poolNav_eq_requestCash (c : Chain) (pool mkt : Pubkey) :
    insPoolNav c pool mkt = requestCash c pool mkt := rfl

private theorem floorMulDivNat_eq (a b d : Nat) :
    floorMulDivNat a b d = floorMulDiv a b d := by
  unfold floorMulDivNat floorMulDiv
  by_cases h : d = 0
  · simp [h]
  · simp [h]

private theorem parseStrict2_too_short {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (hLt : ms.length < 2)
    (err : UInt64) :
    Input.parseStrict2 ACC_MEM_LO err (serializeTx c ms sg ix pid) =
      .err Err.notEnoughAccountKeys (serializeTx c ms sg ix pid) := by
  have hv := S.bounds.valid_input pid
  have hLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hLtU : ¬ (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 2) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hLen, h2]
    omega
  unfold Input.parseStrict2 Input.parse2 Input.numAccounts rawLoadU64
  simp only [Bind.bind, SolanaM.bind, hv.numAccsEq, SolanaM.require, SolanaM.fail,
    decide_eq_false hLtU, Bool.false_eq_true, ↓reduceIte]

private theorem parseStrict4_too_short {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (hLt : ms.length < 4)
    (err : UInt64) :
    Input.parseStrict4 ACC_MEM_LO err (serializeTx c ms sg ix pid) =
      .err Err.notEnoughAccountKeys (serializeTx c ms sg ix pid) := by
  have hv := S.bounds.valid_input pid
  have hLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hLtU : ¬ (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 4) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hLen, h4]
    omega
  unfold Input.parseStrict4 Input.parse4 Input.numAccounts rawLoadU64
  simp only [Bind.bind, SolanaM.bind, hv.numAccsEq, SolanaM.require, SolanaM.fail,
    decide_eq_false hLtU, Bool.false_eq_true, ↓reduceIte]

private theorem dispatch_op3_short_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hTag : byteArrayRead ix 0 = 3) (hLt : ms.length < 2) :
    insOk c pid ms sg ix = false := by
  have hOp := StrictInput.opcode S.bounds hTag (by decide) pid STACK_MEM_HI
  have hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCloseReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) := dispatch_eq_of_opcode hOp
  have hErr := parseStrict2_too_short S hLt PErr.aliasedAccounts
  have hRun : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .err Err.notEnoughAccountKeys (serializeTx c ms sg ix pid) := by
    rw [hD]
    unfold handleCloseReceipt
    exact StrictInput.bind_error hErr
  exact (insOk_false_of_err hRun).1

private theorem dispatch_op5_short_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hTag : byteArrayRead ix 0 = 5) (hLt : ms.length < 2) :
    insOk c pid ms sg ix = false := by
  have hOp := StrictInput.opcode S.bounds hTag (by decide) pid STACK_MEM_HI
  have hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) := dispatch_eq_of_opcode hOp
  have hErr := parseStrict2_too_short S hLt PErr.aliasedAccounts
  have hRun : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .err Err.notEnoughAccountKeys (serializeTx c ms sg ix pid) := by
    rw [hD]
    unfold handleCancelWithdraw RecordAction.runEntry
    exact StrictInput.bind_error hErr
  exact (insOk_false_of_err hRun).1

private theorem dispatch_op4_short_err {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hTag : byteArrayRead ix 0 = 4) (hLt : ms.length < 4) :
    insOk c pid ms sg ix = false := by
  have hOp := StrictInput.opcode S.bounds hTag (by decide) pid STACK_MEM_HI
  have hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) := dispatch_eq_of_opcode hOp
  have hv := S.bounds.valid_input pid
  have hPeek : ∃ k, peekPoolKind ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok k (serializeTx c ms sg ix pid) := by
    unfold peekPoolKind
    rw [bind_ok hv.parseIxOnly_valid]
    dsimp only
    rw [bind_ok (TxForward.fwd_dataLen ..).run]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨k, hK⟩ := hPeek
  have hErr := parseStrict4_too_short S hLt PErr.aliasedAccounts
  have hRun : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .err Err.notEnoughAccountKeys (serializeTx c ms sg ix pid) := by
    rw [hD]
    unfold handleRequestWithdraw
    rw [bind_ok hK]
    unfold handleRequestWithdrawK
    exact StrictInput.bind_error hErr
  exact (insOk_false_of_err hRun).1

private theorem words_apply_other {k x : Pubkey} (ws : Contract.Words) (db : AccountDb) (hne : x ≠ k) :
    (Contract.words k ws).apply db x = db x := by
  induction ws generalizing db with
  | nil => rfl
  | cons w ws ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp [hne]

private theorem words_apply_lamports {k : Pubkey} (ws : Contract.Words) (db : AccountDb) :
    ((Contract.words k ws).apply db k).lamports = (db k).lamports := by
  induction ws generalizing db with
  | nil => rfl
  | cons w ws ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp

private theorem readBytes_patch_u64_receipt (ba : ByteArray) (hSz : ba.size = InsRecOff.size.toNat)
    (pending reqSlot unlock exitCap startSlot : UInt64) :
    let ba1 := patch ba InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes pending)
    let ba2 := patch ba1 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes reqSlot)
    let ba3 := patch ba2 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes unlock)
    let ba4 := patch ba3 InsRecOff.exitCapPayout.toNat (u64ToLeBytes exitCap)
    let ba5 := patch ba4 InsRecOff.startSlot.toNat (u64ToLeBytes startSlot)
    InsReceiptView.readBytes ba4 =
      { InsReceiptView.readBytes ba with
        pending := pending, requestSlot := reqSlot, unlock := unlock, exitCap := exitCap } ∧
    InsReceiptView.readBytes ba5 =
      { InsReceiptView.readBytes ba with
        pending := pending, requestSlot := reqSlot, unlock := unlock,
        exitCap := exitCap, startSlot := startSlot } := by
  intro ba1 ba2 ba3 ba4 ba5
  have s0 : ba.size = 136 := by simpa [InsRecOff.size] using hSz
  have s1 : ba1.size = 136 := by simp [ba1, patch_size, s0]
  have s2 : ba2.size = 136 := by simp [ba2, patch_size, s1]
  have s3 : ba3.size = 136 := by simp [ba3, patch_size, s2]
  have s4 : ba4.size = 136 := by simp [ba4, patch_size, s3]
  have h4_0 : byteArrayReadU32 ba4 0 = byteArrayReadU32 ba 0 := by
    rw [patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide),
      patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide)]
  have h4_4 : byteArrayReadU32 ba4 4 = byteArrayReadU32 ba 4 := by
    rw [patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide),
      patch_u32_disjoint (by omega) (by decide), patch_u32_disjoint (by omega) (by decide)]
  have h4_8 : byteArrayReadU64 ba4 8 = byteArrayReadU64 ba 8 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_16 : byteArrayReadPubkey ba4 16 = byteArrayReadPubkey ba 16 := by
    rw [patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
      patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide)]
  have h4_48 : byteArrayReadPubkey ba4 48 = byteArrayReadPubkey ba 48 := by
    rw [patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide),
      patch_pk_disjoint (by omega) (by decide), patch_pk_disjoint (by omega) (by decide)]
  have h4_80 : byteArrayReadU64 ba4 80 = byteArrayReadU64 ba 80 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_88 : byteArrayReadU64 ba4 88 = pending := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact byteArrayReadU64_patch_u64 (ba := ba) (off := 88) (v := pending) (by omega)
  have h4_96 : byteArrayReadU64 ba4 96 = unlock := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact byteArrayReadU64_patch_u64 (ba := ba2) (off := 96) (v := unlock) (by omega)
  have h4_104 : byteArrayReadU64 ba4 104 = byteArrayReadU64 ba 104 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4_112 : byteArrayReadU64 ba4 112 = reqSlot := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
    exact byteArrayReadU64_patch_u64 (ba := ba1) (off := 112) (v := reqSlot) (by omega)
  have h4_120 : byteArrayReadU64 ba4 120 = exitCap :=
    byteArrayReadU64_patch_u64 (ba := ba3) (off := 120) (v := exitCap) (by omega)
  have h4_128 : byteArrayReadU64 ba4 128 = byteArrayReadU64 ba 128 := by
    rw [byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide),
      byteArrayReadU64_patch_disjoint (by omega) (by decide)]
  have h4 : InsReceiptView.readBytes ba4 =
      { InsReceiptView.readBytes ba with
        pending := pending, requestSlot := reqSlot, unlock := unlock, exitCap := exitCap } := by
    unfold InsReceiptView.readBytes
    simp only [InsReceiptView.magicOff, InsReceiptView.bucketOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff,
      InsReceiptView.pendingOff, InsReceiptView.unlockOff, InsReceiptView.startSlotOff,
      InsReceiptView.requestSlotOff, InsReceiptView.exitCapOff, InsReceiptView.minSharesOff,
      UInt64.reduceToNat]
    rw [h4_0, h4_4, h4_8, h4_16, h4_48, h4_80, h4_88, h4_96, h4_104, h4_112, h4_120, h4_128]
  refine ⟨h4, ?_⟩
  have h5_0 : byteArrayReadU32 ba5 0 = byteArrayReadU32 ba4 0 := patch_u32_disjoint (by omega) (by decide)
  have h5_4 : byteArrayReadU32 ba5 4 = byteArrayReadU32 ba4 4 := patch_u32_disjoint (by omega) (by decide)
  have h5_8 : byteArrayReadU64 ba5 8 = byteArrayReadU64 ba4 8 := byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_16 : byteArrayReadPubkey ba5 16 = byteArrayReadPubkey ba4 16 := patch_pk_disjoint (by omega) (by decide)
  have h5_48 : byteArrayReadPubkey ba5 48 = byteArrayReadPubkey ba4 48 := patch_pk_disjoint (by omega) (by decide)
  have h5_80 : byteArrayReadU64 ba5 80 = byteArrayReadU64 ba4 80 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_88 : byteArrayReadU64 ba5 88 = byteArrayReadU64 ba4 88 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_96 : byteArrayReadU64 ba5 96 = byteArrayReadU64 ba4 96 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_104 : byteArrayReadU64 ba5 104 = startSlot :=
    byteArrayReadU64_patch_u64 (ba := ba4) (off := 104) (v := startSlot) (by omega)
  have h5_112 : byteArrayReadU64 ba5 112 = byteArrayReadU64 ba4 112 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_120 : byteArrayReadU64 ba5 120 = byteArrayReadU64 ba4 120 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5_128 : byteArrayReadU64 ba5 128 = byteArrayReadU64 ba4 128 :=
    byteArrayReadU64_patch_disjoint (by omega) (by decide)
  have h5 : InsReceiptView.readBytes ba5 = { InsReceiptView.readBytes ba4 with startSlot := startSlot } := by
    unfold InsReceiptView.readBytes
    simp only [InsReceiptView.magicOff, InsReceiptView.bucketOff, InsReceiptView.sharesOff,
      InsReceiptView.poolOff, InsReceiptView.ownerOff, InsReceiptView.depositSlotOff,
      InsReceiptView.pendingOff, InsReceiptView.unlockOff, InsReceiptView.startSlotOff,
      InsReceiptView.requestSlotOff, InsReceiptView.exitCapOff, InsReceiptView.minSharesOff,
      UInt64.reduceToNat]
    rw [h5_0, h5_4, h5_8, h5_16, h5_48, h5_80, h5_88, h5_96, h5_104, h5_112, h5_120, h5_128]
  rw [h5, h4]

private theorem mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hMem := List.mem_of_find?_eq_some hFind
  have hMap := List.mem_map.mp hMem
  obtain ⟨orig, hOrig, hPair⟩ := hMap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hEqOrig : orig = a := by
    cases orig
    exact hEq
  exact hEqOrig ▸ hOrig

/-! ### Op 3 (`CloseReceipt`): Proofs -/

private theorem closeContract_apply_other {c : Chain} {pid receipt owner k : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {q : QueueShape}
    (hneR : k ≠ receipt) (hneO : k ≠ owner) :
    (closeContract c pid receipt owner sg ix q).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  dsimp only [closeContract, Query.Close.model]
  cases h : closeAction.eval (closeInput c pid receipt owner sg ix q) 0 with
  | error _ => rfl
  | ok fs =>
    change (Query.Close.contract receipt owner (c.acctOrEmpty receipt).lamports (.ok fs)).apply
      c.acctOrEmpty k = c.acctOrEmpty k
    simp only [Query.Close.contract, Contract.apply, hneR, hneO, ↓reduceIte]
    exact words_apply_other fs c.acctOrEmpty hneR

theorem closeReceiptReapsEmptyAndRefundsRent_proved : CloseReceiptReapsEmptyAndRefundsRent := by
  constructor
  · intro c pid receiptKey ownerKey ix rec0
    dsimp only
    intro S hLive hIx hTag hRec hOwn hSz hMag hRecOwn hSh hFit hNz
    let q : QueueShape := ⟨true, true, [], false, false⟩
    have hMs : closeReceiptMetas receiptKey ownerKey = cancelMetas receiptKey ownerKey q := rfl
    rw [hMs] at S hLive ⊢
    have hP : StrictInput.Prefix 2 c (cancelMetas receiptKey ownerKey q) [ownerKey] ix pid :=
      StrictInput.Prefix.ofLocal 2 S
    have hOut := close_refines (q := q) hP hTag
    have hAccEq : c.acctOrEmpty receiptKey = rec0 := by simp [Chain.acctOrEmpty, hRec]
    have hNe : receiptKey ≠ ownerKey :=
      S.key_ne (i := ⟨0, by simp [cancelMetas]⟩) (j := ⟨1, by simp [cancelMetas]⟩)
        (Fin.ne_of_val_ne Nat.zero_ne_one)
    have hEn : (closeContract c pid receiptKey ownerKey [ownerKey] ix q).Enabled (fun _ _ => False)
        ⟨pid, cancelMetas receiptKey ownerKey q, [ownerKey]⟩ c.acctOrEmpty := by
      refine (close_enabled hP).mpr ⟨hIx, by rwa [hAccEq], hNe, ?_, ?_, List.mem_cons_self,
        by rwa [hAccEq], by rwa [hAccEq],
        by simpa [recOf, hAccEq] using (show (InsReceipt.readBytes rec0.data).magic = MAGIC_INS_RECPT from hMag),
        by simpa [recOf, hAccEq] using (show (InsReceipt.readBytes rec0.data).owner = ownerKey from hRecOwn),
        by simpa [recOf, hAccEq] using (show (InsReceipt.readBytes rec0.data).shares = 0 from hSh)⟩
      · exact S.metaWritable ⟨0, by simp [cancelMetas]⟩ rfl
      · exact S.metaWritable ⟨1, by simp [cancelMetas]⟩ rfl
    have hOk : insOk c pid (cancelMetas receiptKey ownerKey q) [ownerKey] ix = true := hOut.1.mpr hEn
    have hEval : ∃ fs, closeAction.eval (closeInput c pid receiptKey ownerKey [ownerKey] ix q) 0 = .ok fs :=
      (Query.Close.enabled closeAction close_layout (c := c) (ms := cancelMetas receiptKey ownerKey q)
        (sg := [ownerKey]) (ix := ix) (pid := pid) (closeIndex q) 0).mp hEn
    have hAccts : (runIns c pid (cancelMetas receiptKey ownerKey q) [ownerKey] ix).accts =
        (closeContract c pid receiptKey ownerKey [ownerKey] ix q).commit
          ⟨pid, cancelMetas receiptKey ownerKey q, [ownerKey]⟩ c := by
      rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
      rfl
    refine ⟨hOk, ?_, ?_, ?_⟩
    · rw [hAccts]
      exact close_reaped hEval
    · rw [hAccts]
      simpa only [hAccEq] using close_credit hEval (by rwa [hAccEq])
    · intro k hneR hneO
      rw [hAccts]
      exact commit_unchanged_of_apply hLive (closeContract_apply_other hneR hneO)
  · intro c pid ms sg ix S hLive _ hTag hOk
    cases ms with
    | nil =>
      have hF := dispatch_op3_short_err S hTag (by simp)
      exact absurd (hF.symm.trans hOk) (by decide)
    | cons receipt rest1 =>
      cases rest1 with
      | nil =>
        have hF := dispatch_op3_short_err S hTag (by simp)
        exact absurd (hF.symm.trans hOk) (by decide)
      | cons owner rest =>
        let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, false, false⟩
        have hMs : receipt :: owner :: rest = cancelMetas receipt.key owner.key q := rfl
        rw [hMs] at S hLive hOk ⊢
        have hP : StrictInput.Prefix 2 c (cancelMetas receipt.key owner.key q) sg ix pid :=
          StrictInput.Prefix.ofLocal 2 S
        have hOut := close_refines (q := q) hP hTag
        have hEn := hOut.1.mp hOk
        obtain ⟨_, _, hNe, _, _, hSig, hOwn, hSz, hMag, hRecOwn, hSh⟩ := (close_enabled hP).mp hEn
        have hEval : ∃ fs, closeAction.eval (closeInput c pid receipt.key owner.key sg ix q) 0 = .ok fs :=
          (Query.Close.enabled closeAction close_layout (c := c) (ms := cancelMetas receipt.key owner.key q)
            (sg := sg) (ix := ix) (pid := pid) (closeIndex q) 0).mp hEn
        have hAccts : (runIns c pid (cancelMetas receipt.key owner.key q) sg ix).accts =
            (closeContract c pid receipt.key owner.key sg ix q).commit
              ⟨pid, cancelMetas receipt.key owner.key q, sg⟩ c := by
          rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
          rfl
        refine ⟨receipt, owner, rest, rfl, hNe, hSig, hOwn, hSz, hMag, hRecOwn, hSh, ?_, ?_, ?_⟩
        · rw [hAccts]
          exact close_reaped hEval
        · intro hNz
          rw [hAccts]
          exact close_credit hEval hNz
        · intro k hneR hneO
          rw [hAccts]
          exact commit_unchanged_of_apply hLive (closeContract_apply_other hneR hneO)

theorem closeReceiptRejectsNonEmptyOrUnsigned_proved : CloseReceiptRejectsNonEmptyOrUnsigned := by
  intro c pid receipt owner rest sg ix
  dsimp only
  intro S _ hTag hBad
  let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, false, false⟩
  have hMs : receipt :: owner :: rest = cancelMetas receipt.key owner.key q := rfl
  rw [hMs] at S ⊢
  have hP : StrictInput.Prefix 2 c (cancelMetas receipt.key owner.key q) sg ix pid :=
    StrictInput.Prefix.ofLocal 2 S
  have hOut := close_refines (q := q) hP hTag
  refine insOk_false_iff_outcome hOut fun hEn => ?_
  obtain ⟨_, _, _, _, _, hSig, _, _, _, hRecOwn, hSh⟩ := (close_enabled hP).mp hEn
  rcases hBad with hNS | hBO | hNZ
  · exact hNS hSig
  · exact hBO hRecOwn
  · exact hNZ hSh

/-! ### Op 5 (`CancelWithdraw`): Proofs -/

private theorem cancelContract_apply_other {c : Chain} {receipt owner k : Pubkey} (hne : k ≠ receipt) :
    (cancelContract c receipt owner).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  simp only [cancelContract, Record.model, Contract.apply]
  exact words_apply_other _ c.acctOrEmpty hne

private theorem cancelContract_commit_receipt {c : Chain} {pid receipt owner : Pubkey}
    {sg : List Pubkey} {q : QueueShape}
    (hLive : InsLive c (cancelMetas receipt owner q))
    (hWr : metaIsWritable (cancelMetas receipt owner q) receipt = true)
    (hSz : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat) :
    ∃ rec', (cancelContract c receipt owner).commit ⟨pid, cancelMetas receipt owner q, sg⟩ c receipt = some rec' ∧
      InsReceiptView.readBytes rec'.data =
        cancelledReceipt c.slot (InsReceiptView.readBytes (c.acctOrEmpty receipt).data) := by
  have hPos : 0 < (c.acctOrEmpty receipt).data.size := by
    rw [hSz]
    decide
  obtain ⟨acc0, hLk, hEq0⟩ := acct_some_of_size_pos hPos
  have hNz : acc0.lamports ≠ 0 := hLive receipt hWr acc0 hLk
  let res := (cancelContract c receipt owner).apply c.acctOrEmpty receipt
  have hLam : res.lamports = acc0.lamports := by
    have := words_apply_lamports (k := receipt) (cancelAction.fields c.slot).words c.acctOrEmpty
    simpa [res, cancelContract, Record.model, Contract.apply, hEq0] using this
  have hCom : (cancelContract c receipt owner).commit ⟨pid, cancelMetas receipt owner q, sg⟩ c receipt = some res := by
    simp only [Contract.commit, hWr, ↓reduceIte]
    change (if res.lamports == 0 then none else some res) = some res
    rw [hLam, beq_false_of_ne hNz]
    rfl
  refine ⟨res, hCom, ?_⟩
  have hData : res.data =
      patch (patch (patch (patch (patch (c.acctOrEmpty receipt).data
        InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes 0))
        InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes 0))
        InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes 0))
        InsRecOff.exitCapPayout.toNat (u64ToLeBytes 0))
        InsRecOff.startSlot.toNat (u64ToLeBytes c.slot) := by
    simp only [res, cancelContract, Record.model, cancelAction, Writes.put, Writes.nil,
      Contract.words, Contract.apply, ↓reduceIte]
  rw [hData]
  exact (readBytes_patch_u64_receipt (c.acctOrEmpty receipt).data hSz 0 0 0 0 c.slot).2

theorem cancelWithdrawClearsQueueAndResetsClock_proved : CancelWithdrawClearsQueueAndResetsClock := by
  constructor
  · intro c pid receiptKey ownerKey ix rec0
    dsimp only
    intro S hLive _ hTag hRec hOwn hSz hMag hRecOwn
    let q : QueueShape := ⟨true, false, [], false, false⟩
    have hMs : cancelWithdrawMetas receiptKey ownerKey = cancelMetas receiptKey ownerKey q := rfl
    rw [hMs] at S hLive ⊢
    have hP : StrictInput.Prefix 2 c (cancelMetas receiptKey ownerKey q) [ownerKey] ix pid :=
      StrictInput.Prefix.ofLocal 2 S
    have hOut := cancel_refines (q := q) hP hTag
    have hAccEq : c.acctOrEmpty receiptKey = rec0 := by simp [Chain.acctOrEmpty, hRec]
    have hWr : metaIsWritable (cancelMetas receiptKey ownerKey q) receiptKey = true :=
      S.metaWritable ⟨0, by simp [cancelMetas]⟩ rfl
    have hEn : (cancelContract c receiptKey ownerKey).Enabled (fun _ _ => False)
        ⟨pid, cancelMetas receiptKey ownerKey q, [ownerKey]⟩ c.acctOrEmpty :=
      cancel_enabled.mpr ⟨hWr, List.mem_cons_self, by rwa [hAccEq], by rwa [hAccEq],
        by simpa [recOf, hAccEq] using (show (InsReceipt.readBytes rec0.data).magic = MAGIC_INS_RECPT from hMag),
        by simpa [recOf, hAccEq] using (show (InsReceipt.readBytes rec0.data).owner = ownerKey from hRecOwn)⟩
    have hOk : insOk c pid (cancelMetas receiptKey ownerKey q) [ownerKey] ix = true := hOut.1.mpr hEn
    have hAccts : (runIns c pid (cancelMetas receiptKey ownerKey q) [ownerKey] ix).accts =
        (cancelContract c receiptKey ownerKey).commit
          ⟨pid, cancelMetas receiptKey ownerKey q, [ownerKey]⟩ c := by
      rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
      rfl
    obtain ⟨rec', hCom, hRead⟩ := cancelContract_commit_receipt (pid := pid) (sg := [ownerKey]) hLive hWr
      (by rwa [hAccEq])
    refine ⟨hOk, ⟨rec', ?_, by simpa only [hAccEq] using hRead⟩, ?_⟩
    · rw [hAccts]
      exact hCom
    · intro k hne
      rw [hAccts]
      exact commit_unchanged_of_apply hLive (cancelContract_apply_other hne)
  · intro c pid ms sg ix S hLive _ hTag hOk
    cases ms with
    | nil =>
      have hF := dispatch_op5_short_err S hTag (by simp)
      exact absurd (hF.symm.trans hOk) (by decide)
    | cons receipt rest1 =>
      cases rest1 with
      | nil =>
        have hF := dispatch_op5_short_err S hTag (by simp)
        exact absurd (hF.symm.trans hOk) (by decide)
      | cons owner rest =>
        let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, false, false⟩
        have hMs : receipt :: owner :: rest = cancelMetas receipt.key owner.key q := rfl
        rw [hMs] at S hLive hOk ⊢
        have hP : StrictInput.Prefix 2 c (cancelMetas receipt.key owner.key q) sg ix pid :=
          StrictInput.Prefix.ofLocal 2 S
        have hOut := cancel_refines (q := q) hP hTag
        have hEn := hOut.1.mp hOk
        obtain ⟨hWr, hSig, hOwn, hSz, hMag, hRecOwn⟩ := cancel_enabled.mp hEn
        have hAccts : (runIns c pid (cancelMetas receipt.key owner.key q) sg ix).accts =
            (cancelContract c receipt.key owner.key).commit
              ⟨pid, cancelMetas receipt.key owner.key q, sg⟩ c := by
          rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
          rfl
        obtain ⟨rec', hCom, hRead⟩ := cancelContract_commit_receipt (pid := pid) (sg := sg) hLive hWr hSz
        refine ⟨receipt, owner, rest, rec', rfl, hSig, hOwn, hSz, hMag, hRecOwn, ?_, hRead, ?_⟩
        · rw [hAccts]
          exact hCom
        · intro k hne
          rw [hAccts]
          exact commit_unchanged_of_apply hLive (cancelContract_apply_other hne)

theorem cancelWithdrawRejectsUnauthorized_proved : CancelWithdrawRejectsUnauthorized := by
  intro c pid receipt owner rest sg ix
  dsimp only
  intro S _ hTag hBad
  let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, false, false⟩
  have hMs : receipt :: owner :: rest = cancelMetas receipt.key owner.key q := rfl
  rw [hMs] at S ⊢
  have hP : StrictInput.Prefix 2 c (cancelMetas receipt.key owner.key q) sg ix pid :=
    StrictInput.Prefix.ofLocal 2 S
  have hOut := cancel_refines (q := q) hP hTag
  refine insOk_false_iff_outcome hOut fun hEn => ?_
  obtain ⟨_, hSig, _, _, _, hRecOwn⟩ := cancel_enabled.mp hEn
  rcases hBad with hNS | hBO
  · exact hNS hSig
  · exact hBO hRecOwn

/-! ### Op 4 (`RequestWithdraw`): Proofs -/

private theorem requestContract_apply_other {c : Chain} {pid pool receipt owner mkt k : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {q : QueueShape} (hne : k ≠ receipt) :
    (requestContract c pid pool receipt owner mkt sg ix q).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  dsimp only [requestContract, Query.Update.model]
  cases h : (requestAction (poolOf c pool).kind).eval (requestInput c pid pool receipt owner mkt sg ix q) c.slot with
  | error _ => rfl
  | ok fs => exact words_apply_other fs c.acctOrEmpty hne

private theorem requestContract_eval_facts {c : Chain} {pid pool receipt owner mkt : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {q : QueueShape} {fs : Contract.Words}
    (S : StrictInput.Prefix 4 c (requestMetas pool receipt owner mkt q) sg ix pid)
    (hEval : (requestAction (poolOf c pool).kind).eval
      (requestInput c pid pool receipt owner mkt sg ix q) c.slot = .ok fs) :
    let reqShares := byteArrayReadU64 ix 1
    let p0 := InsPoolView.readBytes (c.acctOrEmpty pool).data
    let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt).data
    9 ≤ ix.size ∧ metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true ∧
    owner ∈ sg ∧
    (c.acctOrEmpty pool).owner = pid ∧ InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
    p0.magic = MAGIC_INS_POOL ∧ p0.market = mkt ∧ 0 < p0.delay ∧ 0 < p0.totalShares ∧
    (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat ∧
    r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool ∧ r0.owner = owner ∧
    r0.pending = 0 ∧ 0 < reqShares ∧ reqShares ≤ r0.shares ∧
    c.slot.toNat + p0.delay.toNat < 2 ^ 64 ∧
    fs = queueFields reqShares c.slot (c.slot + p0.delay)
      (UInt64.ofNat (floorMulDivNat reqShares.toNat (insPoolNav c pool mkt).toNat p0.totalShares.toNat)) := by
  obtain ⟨hLen, ⟨reqShares, delay, cap⟩, hRead, unlock, hComp, rfl⟩ := (Query.Update.eval_ok ..).mp hEval
  svm_query_ok [requestAction, quote] at hRead
  obtain ⟨hWr, hSig, ⟨hPoolOwn, hPoolSz, hPoolMag⟩, hRecOwn, hRecSz, hRecMag, hRecPool, hRecOwnF,
    hReqPos, hDelPos, hMktEq, hTotPos, hReqLe, hPend0, nav, hNav, cap', hCap, hTup⟩ := hRead
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hTup
  have hPoolLen : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool).data.size := by
    have hlt : (c.acctOrEmpty pool).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨pool, q.pool⟩ List.mem_cons_self)
    have hLe : InsPoolOff.size.toNat ≤ (UInt64.ofNat (c.acctOrEmpty pool).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp hPoolSz
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hLe
  have hRecLen : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat := by
    have hlt : (c.acctOrEmpty receipt).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨receipt, q.receipt⟩ (by simp [requestMetas]))
    have hEq : (UInt64.ofNat (c.acctOrEmpty receipt).data.size).toNat = InsRecOff.size.toNat :=
      congrArg UInt64.toNat hRecSz
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hEq
  simp only [requestAction, Query.Scalar.add, Query.succeeds_test] at hComp
  obtain ⟨hSlotFit, hUnlock⟩ := hComp
  subst hUnlock
  have hNavEq : nav = insPoolNav c pool mkt := by
    rw [poolNav_eq_requestCash]
    have hMktLt : (c.acctOrEmpty mkt).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨mkt, q.market⟩ (by simp [requestMetas]))
    have hMktSzEq : decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size) =
        decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMktLt]
    simp only [Query.branch] at hNav
    change (if (decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
        decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size)) = true then
      if ((mktOf c mkt).magic == MAGIC_MARKET && (mktOf c mkt).marketId == (poolOf c pool).marketId) = true then
        (navQuote (poolOf c pool).kind).eval (requestInput c pid pool receipt owner mkt sg ix q)
      else .ok 0 else .ok 0) = .ok nav at hNav
    rw [hMktSzEq] at hNav
    unfold requestCash matching
    by_cases h1 : (decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
        decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size)) = true
    · rw [h1] at hNav ⊢
      simp only [↓reduceIte, Bool.true_and] at hNav ⊢
      by_cases h2 : ((mktOf c mkt).magic == MAGIC_MARKET &&
          (mktOf c mkt).marketId == (poolOf c pool).marketId) = true
      · rw [h2] at hNav ⊢
        simp only [↓reduceIte] at hNav ⊢
        have hNavEval : (navQuote (poolOf c pool).kind).eval
            (requestInput c pid pool receipt owner mkt sg ix q) =
            .ok (navRec (poolOf c pool).kind (mktOf c mkt)) := by
          unfold navQuote navRec
          by_cases hk : (poolOf c pool).kind = 0
          · simp only [Query.branch, beq_iff_eq.mpr hk, ↓reduceIte, Bind.bind, Query.bind,
              Query.word, Pure.pure, Query.pure, Except.bind]
            rfl
          · simp only [Query.branch, beq_iff_eq, hk, ↓reduceIte]
            rfl
        exact (Except.ok.inj (hNav.symm.trans hNavEval))
      · rw [Bool.eq_false_iff.mpr h2] at hNav ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hNav ⊢
        exact (Except.ok.inj hNav).symm
    · rw [Bool.eq_false_iff.mpr h1] at hNav ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hNav ⊢
      exact (Except.ok.inj hNav).symm
  simp only [Query.mulDiv, Query.Scalar.query, Query.Scalar.mulDiv, Query.succeeds_test] at hCap
  obtain ⟨_, hCapEq⟩ := hCap
  subst hCapEq
  refine ⟨hLen, hWr, of_decide_eq_true hSig, of_decide_eq_true hPoolOwn, hPoolLen,
    hPoolMag, (of_decide_eq_true hMktEq).symm, hDelPos, hTotPos,
    of_decide_eq_true hRecOwn, hRecLen, hRecMag, of_decide_eq_true hRecPool, of_decide_eq_true hRecOwnF,
    hPend0, hReqPos, hReqLe, hSlotFit, ?_⟩
  subst hNavEq
  simp only [floorMulDivNat_eq]
  rfl

private theorem requestContract_commit_receipt {c : Chain} {pid pool receipt owner mkt : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {q : QueueShape} {fs : Contract.Words}
    (S : StrictInput.Prefix 4 c (requestMetas pool receipt owner mkt q) sg ix pid)
    (hLive : InsLive c (requestMetas pool receipt owner mkt q))
    (hEval : (requestAction (poolOf c pool).kind).eval
      (requestInput c pid pool receipt owner mkt sg ix q) c.slot = .ok fs) :
    ∃ rec', (requestContract c pid pool receipt owner mkt sg ix q).commit
        ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c receipt = some rec' ∧
      InsReceiptView.readBytes rec'.data =
        requestedReceipt c pool mkt (byteArrayReadU64 ix 1)
          (InsReceiptView.readBytes (c.acctOrEmpty receipt).data) := by
  have hf := requestContract_eval_facts S hEval
  obtain ⟨_, hWr, _, _, _, _, _, _, _, _, hRecLen, _, _, _, _, _, _, _, hFsEq⟩ := hf
  have hPos : 0 < (c.acctOrEmpty receipt).data.size := by
    rw [hRecLen]
    decide
  obtain ⟨acc0, hLk, hEq0⟩ := acct_some_of_size_pos hPos
  have hNz : acc0.lamports ≠ 0 := hLive receipt hWr acc0 hLk
  let res := (requestContract c pid pool receipt owner mkt sg ix q).apply c.acctOrEmpty receipt
  have hResEq : res = (Contract.words receipt fs).apply c.acctOrEmpty receipt := by
    simp only [res, requestContract, Query.Update.model, hEval, Query.Update.contract]
    rfl
  have hLam : res.lamports = acc0.lamports := by
    rw [hResEq, words_apply_lamports, hEq0]
  have hCom : (requestContract c pid pool receipt owner mkt sg ix q).commit
      ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c receipt = some res := by
    simp only [Contract.commit, hWr, ↓reduceIte]
    change (if res.lamports == 0 then none else some res) = some res
    rw [hLam, beq_false_of_ne hNz]
    rfl
  refine ⟨res, hCom, ?_⟩
  rw [hResEq, hFsEq]
  have hData : ((Contract.words receipt (queueFields (byteArrayReadU64 ix 1) c.slot
      (c.slot + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay)
      (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 ix 1).toNat
        (insPoolNav c pool mkt).toNat
        (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat)))).apply
        c.acctOrEmpty receipt).data =
      patch (patch (patch (patch (c.acctOrEmpty receipt).data
        InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes (byteArrayReadU64 ix 1)))
        InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes c.slot))
        InsRecOff.withdrawUnlockSlot.toNat
          (u64ToLeBytes (c.slot + (InsPoolView.readBytes (c.acctOrEmpty pool).data).delay)))
        InsRecOff.exitCapPayout.toNat
          (u64ToLeBytes (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 ix 1).toNat
            (insPoolNav c pool mkt).toNat
            (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares.toNat))) := by
    simp only [queueFields, Contract.words, Contract.apply, ↓reduceIte]
  rw [hData]
  exact (readBytes_patch_u64_receipt (c.acctOrEmpty receipt).data hRecLen _ _ _ _ 0).1

private theorem requestWithdrawIx_read (reqShares : UInt64) :
    byteArrayRead (requestWithdrawIx reqShares) 0 = 4 ∧
    (requestWithdrawIx reqShares).size = 9 ∧
    byteArrayReadU64 (requestWithdrawIx reqShares) 1 = reqShares := by
  refine ⟨rfl, by simp [requestWithdrawIx, ByteArray.size, u64ToLeBytes], ?_⟩
  let ba0 : ByteArray := ⟨#[4, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  have hPt : ∀ j, j < 9 →
      byteArrayRead (requestWithdrawIx reqShares) j =
        byteArrayRead (patch ba0 1 (u64ToLeBytes reqShares)) j := by
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have hEq : byteArrayReadU64 (requestWithdrawIx reqShares) 1 =
      byteArrayReadU64 (patch ba0 1 (u64ToLeBytes reqShares)) 1 := by
    unfold byteArrayReadU64 byteArrayReadU32
    rw [hPt 1 (by decide), hPt 2 (by decide), hPt 3 (by decide), hPt 4 (by decide),
      hPt 5 (by decide), hPt 6 (by decide), hPt 7 (by decide), hPt 8 (by decide)]
  exact hEq.trans (byteArrayReadU64_patch_u64 (ba := ba0) (off := 1) (v := reqShares) (by decide))

theorem requestWithdrawLocksQueueAndExitCap_proved : RequestWithdrawLocksQueueAndExitCap := by
  constructor
  · intro c pid poolKey receiptKey ownerKey mktKey reqShares p rec0
    dsimp only
    intro S hLive hPool hPoolOwn hPoolSz hPoolMag hPoolMkt hDel hTot
      hRec hRecOwn hRecSz hRecMag hRecPool hRecOwner hPend0 hPos hLe hCapFit hSlotFit
    let q : QueueShape := ⟨true, false, [], false, false⟩
    have hMs : requestWithdrawMetas poolKey receiptKey ownerKey mktKey =
        requestMetas poolKey receiptKey ownerKey mktKey q := rfl
    rw [hMs] at S hLive ⊢
    obtain ⟨hTag, hIxSz, hIxReq⟩ := requestWithdrawIx_read reqShares
    have hP : StrictInput.Prefix 4 c (requestMetas poolKey receiptKey ownerKey mktKey q) [ownerKey]
        (requestWithdrawIx reqShares) pid := StrictInput.Prefix.ofLocal 4 S
    have hOut := request_refines (q := q) hP hTag
    have hPEq : c.acctOrEmpty poolKey = p := by simp [Chain.acctOrEmpty, hPool]
    have hREq : c.acctOrEmpty receiptKey = rec0 := by simp [Chain.acctOrEmpty, hRec]
    have hReady : RequestReady c pid poolKey receiptKey ownerKey mktKey (requestWithdrawIx reqShares) := by
      refine ⟨hTag, by omega, by rwa [hPEq], by rwa [hPEq],
        by simpa [poolOf, hPEq] using (show (InsPool.readBytes p.data).magic = MAGIC_INS_POOL from hPoolMag),
        by simpa [poolOf, hPEq] using (show (InsPool.readBytes p.data).market = mktKey from hPoolMkt),
        by simpa [poolOf, hPEq] using (show 0 < (InsPool.readBytes p.data).delay from hDel),
        by simpa [poolOf, hPEq] using (show 0 < (InsPool.readBytes p.data).totalShares from hTot),
        by rwa [hREq], by rwa [hREq],
        by simpa [recOf, hREq] using (show (InsReceipt.readBytes rec0.data).magic = MAGIC_INS_RECPT from hRecMag),
        by simpa [recOf, hREq] using (show (InsReceipt.readBytes rec0.data).pool = poolKey from hRecPool),
        by simpa [recOf, hREq] using (show (InsReceipt.readBytes rec0.data).owner = ownerKey from hRecOwner),
        ?_, ?_, ?_, ?_⟩
      · simpa [Percolator.Verify.PromiseDelayedExitFwdKit.ixReq, hIxReq] using hPos
      · simpa [Percolator.Verify.PromiseDelayedExitFwdKit.ixReq, hIxReq, recOf, hREq] using
          (show reqShares ≤ (InsReceipt.readBytes rec0.data).shares from hLe)
      · simpa [Percolator.Verify.PromiseDelayedExitFwdKit.ixReq, hIxReq, poolOf, hPEq,
          ← poolNav_eq_requestCash, ← floorMulDivNat_eq] using
          (show floorMulDivNat reqShares.toNat (insPoolNav c poolKey mktKey).toNat
            (InsPool.readBytes p.data).totalShares.toNat < 2 ^ 64 from hCapFit)
      · simpa [poolOf, hPEq] using
          (show c.slot.toNat + (InsPool.readBytes p.data).delay.toNat < 2 ^ 64 from hSlotFit)
    have hWr : metaIsWritable (requestMetas poolKey receiptKey ownerKey mktKey q) receiptKey = true :=
      S.metaWritable ⟨1, by simp [requestMetas]⟩ rfl
    have hEn : (requestContract c pid poolKey receiptKey ownerKey mktKey [ownerKey]
        (requestWithdrawIx reqShares) q).Enabled (fun _ _ => False)
        ⟨pid, requestMetas poolKey receiptKey ownerKey mktKey q, [ownerKey]⟩ c.acctOrEmpty :=
      (request_enabled hP hReady).mpr ⟨hWr, List.mem_cons_self,
        by simpa [recOf, hREq] using (show (InsReceipt.readBytes rec0.data).pending = 0 from hPend0)⟩
    have hOk : insOk c pid (requestMetas poolKey receiptKey ownerKey mktKey q) [ownerKey]
        (requestWithdrawIx reqShares) = true := hOut.1.mpr hEn
    have hAccts : (runIns c pid (requestMetas poolKey receiptKey ownerKey mktKey q) [ownerKey]
        (requestWithdrawIx reqShares)).accts =
        (requestContract c pid poolKey receiptKey ownerKey mktKey [ownerKey]
          (requestWithdrawIx reqShares) q).commit
          ⟨pid, requestMetas poolKey receiptKey ownerKey mktKey q, [ownerKey]⟩ c := by
      rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
      rfl
    obtain ⟨fs, hEval⟩ := (Query.Update.enabled (requestAction (poolOf c poolKey).kind)
      (request_layout _) (c := c) (ms := requestMetas poolKey receiptKey ownerKey mktKey q)
      (sg := [ownerKey]) (ix := requestWithdrawIx reqShares) (pid := pid)
      (requestIndex q) c.slot).mp hEn
    obtain ⟨rec', hCom, hRead⟩ := requestContract_commit_receipt hP hLive hEval
    refine ⟨hOk, ⟨rec', ?_, by simpa only [hREq, hIxReq] using hRead⟩, ?_⟩
    · rw [hAccts]
      exact hCom
    · intro k hne
      rw [hAccts]
      exact commit_unchanged_of_apply hLive (requestContract_apply_other hne)
  · intro c pid ms sg ix S hLive _ hTag hOk
    cases ms with
    | nil =>
      have hF := dispatch_op4_short_err S hTag (by simp)
      exact absurd (hF.symm.trans hOk) (by decide)
    | cons pool r1 =>
      cases r1 with
      | nil =>
        have hF := dispatch_op4_short_err S hTag (by simp)
        exact absurd (hF.symm.trans hOk) (by decide)
      | cons receipt r2 =>
        cases r2 with
        | nil =>
          have hF := dispatch_op4_short_err S hTag (by simp)
          exact absurd (hF.symm.trans hOk) (by decide)
        | cons owner r3 =>
          cases r3 with
          | nil =>
            have hF := dispatch_op4_short_err S hTag (by simp)
            exact absurd (hF.symm.trans hOk) (by decide)
          | cons mkt rest =>
            let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, pool.isWritable, mkt.isWritable⟩
            have hMs : pool :: receipt :: owner :: mkt :: rest =
                requestMetas pool.key receipt.key owner.key mkt.key q := rfl
            rw [hMs] at S hLive hOk ⊢
            have hP : StrictInput.Prefix 4 c (requestMetas pool.key receipt.key owner.key mkt.key q) sg ix pid :=
              StrictInput.Prefix.ofLocal 4 S
            have hOut := request_refines (q := q) hP hTag
            have hEn := hOut.1.mp hOk
            obtain ⟨fs, hEval⟩ := (Query.Update.enabled (requestAction (poolOf c pool.key).kind)
              (request_layout _) (c := c) (ms := requestMetas pool.key receipt.key owner.key mkt.key q)
              (sg := sg) (ix := ix) (pid := pid) (requestIndex q) c.slot).mp hEn
            obtain ⟨hLen, _, hSig, hPoolOwn, hPoolSz, hPoolMag, hPoolMkt, hDel, hTot,
              hRecOwn, hRecSz, hRecMag, hRecPool, hRecOwner, hPend0, hPos, hLe, hSlotFit, _⟩ :=
              requestContract_eval_facts hP hEval
            have hAccts : (runIns c pid (requestMetas pool.key receipt.key owner.key mkt.key q) sg ix).accts =
                (requestContract c pid pool.key receipt.key owner.key mkt.key sg ix q).commit
                  ⟨pid, requestMetas pool.key receipt.key owner.key mkt.key q, sg⟩ c := by
              rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk]
              rfl
            obtain ⟨rec', hCom, hRead⟩ := requestContract_commit_receipt hP hLive hEval
            refine ⟨pool, receipt, owner, mkt, rest, rec', rfl, hLen, hSig,
              hPoolOwn, hPoolSz, hPoolMag, hPoolMkt, hDel, hTot,
              hRecOwn, hRecSz, hRecMag, hRecPool, hRecOwner, hPend0, hPos, hLe, hSlotFit,
              ?_, hRead, ?_, ?_⟩
            · rw [hAccts]
              exact hCom
            · intro hStale
              rw [hRead]
              simp [requestedReceipt, insPoolNav, hStale, floorMulDivNat]
            · intro k hne
              rw [hAccts]
              exact commit_unchanged_of_apply hLive (requestContract_apply_other hne)

theorem requestWithdrawRejectsInvalidQueue_proved : RequestWithdrawRejectsInvalidQueue := by
  intro c pid pool receipt owner mkt rest sg ix
  dsimp only
  intro S _ hTag hBad
  let q : QueueShape := ⟨receipt.isWritable, owner.isWritable, rest, pool.isWritable, mkt.isWritable⟩
  have hMs : pool :: receipt :: owner :: mkt :: rest =
      requestMetas pool.key receipt.key owner.key mkt.key q := rfl
  rw [hMs] at S ⊢
  have hP : StrictInput.Prefix 4 c (requestMetas pool.key receipt.key owner.key mkt.key q) sg ix pid :=
    StrictInput.Prefix.ofLocal 4 S
  have hOut := request_refines (q := q) hP hTag
  refine insOk_false_iff_outcome hOut fun hEn => ?_
  obtain ⟨fs, hEval⟩ := (Query.Update.enabled (requestAction (poolOf c pool.key).kind)
    (request_layout _) (c := c) (ms := requestMetas pool.key receipt.key owner.key mkt.key q)
    (sg := sg) (ix := ix) (pid := pid) (requestIndex q) c.slot).mp hEn
  obtain ⟨_, _, hSig, _, _, _, _, hDel, _, _, _, _, _, _, hPend0, hPos, hLe, _, _⟩ :=
    requestContract_eval_facts hP hEval
  rcases hBad with hNS | hPend | hDel0 | ⟨_, hZero | hOver⟩
  · exact hNS hSig
  · exact hPend hPend0
  · rw [hDel0] at hDel
    exact absurd hDel (by decide)
  · rw [hZero] at hPos
    exact absurd hPos (by decide)
  · exact absurd hLe (by
      rw [UInt64.le_iff_toNat_le]
      have := UInt64.lt_iff_toNat_lt.mp hOver
      omega)

/-! ### Non-Vacuity Witnesses for Ops 3, 4, 5 -/

private theorem closeChain_localSetup (sg : List Pubkey) :
    LocalTxSetup (mkInsChain 20 closeReceiptAccts) (closeReceiptMetas insReceiptKey insOwnerKey)
      sg closeReceiptIx insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [closeReceiptAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · decide +kernel
  · decide +kernel

private theorem closeChain_live : InsLive (mkInsChain 20 closeReceiptAccts)
    (closeReceiptMetas insReceiptKey insOwnerKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem ha
  simp only [closeReceiptAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · decide
  · decide

theorem closeReceiptReapsEmptyAndRefundsRentNV_proved : CloseReceiptReapsEmptyAndRefundsRentNV := by
  let c := mkInsChain 20 closeReceiptAccts
  let rec0 := mkInsReceiptAcct insOwnerKey 0 0 0 0 0 10 1_500_000
  have hS := closeChain_localSetup [insOwnerKey]
  have hRec : c.accts insReceiptKey = some rec0 := rfl
  have hProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey ∧
      (InsReceiptView.readBytes rec0.data).shares = 0 := by
    decide +kernel
  have hOwnLam : (c.acctOrEmpty insOwnerKey).lamports = 500_000 := by decide +kernel
  have hFit : (c.acctOrEmpty insOwnerKey).lamports.toNat + rec0.lamports.toNat < 2 ^ 64 := by
    rw [hOwnLam]
    decide
  have hNz : (c.acctOrEmpty insOwnerKey).lamports + rec0.lamports ≠ 0 := by
    rw [hOwnLam]
    decide
  obtain ⟨hOk, hNone, hOwn, _⟩ := closeReceiptReapsEmptyAndRefundsRent_proved.1
    c insPid insReceiptKey insOwnerKey closeReceiptIx rec0 hS closeChain_live
    (by decide) rfl hRec rfl hProps.1 hProps.2.1 hProps.2.2.1 hProps.2.2.2 hFit hNz
  exact ⟨c, insPid, insReceiptKey, insOwnerKey, rec0,
    { c.acctOrEmpty insOwnerKey with lamports := (c.acctOrEmpty insOwnerKey).lamports + rec0.lamports },
    hS, closeChain_live, by decide, rfl, hRec, by decide, hProps.2.2.2, hOk, hNone, hOwn, rfl⟩

theorem closeReceiptRejectsNonEmptyOrUnsignedNV_proved : CloseReceiptRejectsNonEmptyOrUnsignedNV := by
  let c := mkInsChain 20 closeReceiptAccts
  let rec0 := mkInsReceiptAcct insOwnerKey 0 0 0 0 0 10 1_500_000
  have hS0 := closeChain_localSetup []
  have hS1 := closeChain_localSetup [insOwnerKey]
  have hRec : c.accts insReceiptKey = some rec0 := rfl
  have hProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey ∧
      (InsReceiptView.readBytes rec0.data).shares = 0 := by
    decide +kernel
  have hOwnLam : (c.acctOrEmpty insOwnerKey).lamports = 500_000 := by decide +kernel
  have hFit : (c.acctOrEmpty insOwnerKey).lamports.toNat + rec0.lamports.toNat < 2 ^ 64 := by
    rw [hOwnLam]
    decide
  have hNz : (c.acctOrEmpty insOwnerKey).lamports + rec0.lamports ≠ 0 := by
    rw [hOwnLam]
    decide
  obtain ⟨hFail, hKeep⟩ := closeReceiptRejectsNonEmptyOrUnsigned_proved
    c insPid ⟨insReceiptKey, true⟩ ⟨insOwnerKey, true⟩ [] [] closeReceiptIx hS0
    (by decide) rfl (Or.inl (by simp))
  obtain ⟨hOk, _, _, _⟩ := closeReceiptReapsEmptyAndRefundsRent_proved.1
    c insPid insReceiptKey insOwnerKey closeReceiptIx rec0 hS1 closeChain_live
    (by decide) rfl hRec rfl hProps.1 hProps.2.1 hProps.2.2.1 hProps.2.2.2 hFit hNz
  exact ⟨c, insPid, insReceiptKey, insOwnerKey, rec0,
    hS0, hS1, by decide, rfl, hRec, hProps.2.2.2, hFail, hKeep, hOk⟩

private theorem reqChain_localSetup (sg : List Pubkey) :
    LocalTxSetup (mkInsChain 50 requestWithdrawAccts)
      (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey)
      sg (requestWithdrawIx 400) insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [requestWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem reqChain_live : InsLive (mkInsChain 50 requestWithdrawAccts)
    (requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem ha
  simp only [requestWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  all_goals decide

theorem requestWithdrawLocksQueueAndExitCapNV_proved : RequestWithdrawLocksQueueAndExitCapNV := by
  let c := mkInsChain 50 requestWithdrawAccts
  let p := mkInsPoolAcct 2_000 insPoolDelay insMktId
  let rec0 := mkInsReceiptAcct insOwnerKey 1_000 0 0 0 0 10
  have hS := reqChain_localSetup [insOwnerKey]
  have hP : c.accts insPoolKey = some p := rfl
  have hR : c.accts insReceiptKey = some rec0 := rfl
  have hPProps : InsPoolOff.size.toNat ≤ p.data.size ∧
      (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes p.data).market = insMktKey ∧
      0 < (InsPoolView.readBytes p.data).delay ∧
      0 < (InsPoolView.readBytes p.data).totalShares := by
    decide +kernel
  have hRProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).pool = insPoolKey ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey ∧
      (InsReceiptView.readBytes rec0.data).pending = 0 ∧
      (400 : UInt64) ≤ (InsReceiptView.readBytes rec0.data).shares := by
    decide +kernel
  have hFit : floorMulDivNat (400 : UInt64).toNat (insPoolNav c insPoolKey insMktKey).toNat
      (InsPoolView.readBytes p.data).totalShares.toNat < 2 ^ 64 ∧
      c.slot.toNat + (InsPoolView.readBytes p.data).delay.toNat < 2 ^ 64 ∧
      0 < (requestedReceipt c insPoolKey insMktKey 400 (InsReceiptView.readBytes rec0.data)).exitCap := by
    decide +kernel
  obtain ⟨hOk, ⟨rec', hFound, hRead⟩, _⟩ := requestWithdrawLocksQueueAndExitCap_proved.1
    c insPid insPoolKey insReceiptKey insOwnerKey insMktKey 400 p rec0 hS reqChain_live
    hP rfl hPProps.1 hPProps.2.1 hPProps.2.2.1 hPProps.2.2.2.1 hPProps.2.2.2.2
    hR rfl hRProps.1 hRProps.2.1 hRProps.2.2.1 hRProps.2.2.2.1 hRProps.2.2.2.2.1
    (by decide) hRProps.2.2.2.2.2 hFit.1 hFit.2.1
  have hPend' : (InsReceiptView.readBytes rec'.data).pending = 400 := by
    rw [hRead]
    rfl
  have hSh' : (InsReceiptView.readBytes rec'.data).shares = (InsReceiptView.readBytes rec0.data).shares := by
    rw [hRead]
    rfl
  have hCap' : 0 < (InsReceiptView.readBytes rec'.data).exitCap := by
    rw [hRead]
    exact hFit.2.2
  exact ⟨c, insPid, insPoolKey, insReceiptKey, insOwnerKey, insMktKey, 400, rec0, rec',
    hS, reqChain_live, by decide, rfl, by decide, hR, hRProps.2.2.2.2.1, hOk, hFound,
    hPend', hSh', hCap'⟩

theorem requestWithdrawRejectsInvalidQueueNV_proved : RequestWithdrawRejectsInvalidQueueNV := by
  let c := mkInsChain 50 requestWithdrawAccts
  let p := mkInsPoolAcct 2_000 insPoolDelay insMktId
  let rec0 := mkInsReceiptAcct insOwnerKey 1_000 0 0 0 0 10
  have hS0 := reqChain_localSetup []
  have hS1 := reqChain_localSetup [insOwnerKey]
  have hP : c.accts insPoolKey = some p := rfl
  have hR : c.accts insReceiptKey = some rec0 := rfl
  have hPProps : InsPoolOff.size.toNat ≤ p.data.size ∧
      (InsPoolView.readBytes p.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes p.data).market = insMktKey ∧
      0 < (InsPoolView.readBytes p.data).delay ∧
      0 < (InsPoolView.readBytes p.data).totalShares := by
    decide +kernel
  have hRProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).pool = insPoolKey ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey ∧
      (InsReceiptView.readBytes rec0.data).pending = 0 ∧
      (400 : UInt64) ≤ (InsReceiptView.readBytes rec0.data).shares := by
    decide +kernel
  have hFit : floorMulDivNat (400 : UInt64).toNat (insPoolNav c insPoolKey insMktKey).toNat
      (InsPoolView.readBytes p.data).totalShares.toNat < 2 ^ 64 ∧
      c.slot.toNat + (InsPoolView.readBytes p.data).delay.toNat < 2 ^ 64 := by
    decide +kernel
  obtain ⟨hFail, hKeep⟩ := requestWithdrawRejectsInvalidQueue_proved
    c insPid ⟨insPoolKey, false⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ ⟨insMktKey, false⟩ []
    [] (requestWithdrawIx 400) hS0 (by decide) rfl (Or.inl (by simp))
  obtain ⟨hOk, _, _⟩ := requestWithdrawLocksQueueAndExitCap_proved.1
    c insPid insPoolKey insReceiptKey insOwnerKey insMktKey 400 p rec0 hS1 reqChain_live
    hP rfl hPProps.1 hPProps.2.1 hPProps.2.2.1 hPProps.2.2.2.1 hPProps.2.2.2.2
    hR rfl hRProps.1 hRProps.2.1 hRProps.2.2.1 hRProps.2.2.2.1 hRProps.2.2.2.2.1
    (by decide) hRProps.2.2.2.2.2 hFit.1 hFit.2
  exact ⟨c, insPid, insPoolKey, insReceiptKey, insOwnerKey, insMktKey, 400, rec0,
    hS0, hS1, by decide, rfl, hR, hRProps.2.2.2.2.1, hFail, hKeep, hOk⟩

private theorem cancelChain_localSetup (sg : List Pubkey) :
    LocalTxSetup (mkInsChain 77 cancelWithdrawAccts)
      (cancelWithdrawMetas insReceiptKey insOwnerKey)
      sg cancelWithdrawIx insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [cancelWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  all_goals decide +kernel

private theorem cancelChain_live : InsLive (mkInsChain 77 cancelWithdrawAccts)
    (cancelWithdrawMetas insReceiptKey insOwnerKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem ha
  simp only [cancelWithdrawAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  all_goals decide

theorem cancelWithdrawClearsQueueAndResetsClockNV_proved : CancelWithdrawClearsQueueAndResetsClockNV := by
  let c := mkInsChain 77 cancelWithdrawAccts
  let rec0 := mkInsReceiptAcct insOwnerKey 1_000 400 150 50 2_400 10
  have hS := cancelChain_localSetup [insOwnerKey]
  have hR : c.accts insReceiptKey = some rec0 := rfl
  have hProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey ∧
      0 < (InsReceiptView.readBytes rec0.data).pending := by
    decide +kernel
  obtain ⟨hOk, ⟨rec', hFound, hRead⟩, _⟩ := cancelWithdrawClearsQueueAndResetsClock_proved.1
    c insPid insReceiptKey insOwnerKey cancelWithdrawIx rec0 hS cancelChain_live
    (by decide) rfl hR rfl hProps.1 hProps.2.1 hProps.2.2.1
  have hPend' : (InsReceiptView.readBytes rec'.data).pending = 0 := by
    rw [hRead]
    rfl
  have hStart' : (InsReceiptView.readBytes rec'.data).startSlot = c.slot := by
    rw [hRead]
    rfl
  exact ⟨c, insPid, insReceiptKey, insOwnerKey, rec0, rec',
    hS, cancelChain_live, by decide, rfl, hR, hProps.2.2.2, hOk, hFound, hPend', hStart'⟩

theorem cancelWithdrawRejectsUnauthorizedNV_proved : CancelWithdrawRejectsUnauthorizedNV := by
  let c := mkInsChain 77 cancelWithdrawAccts
  let rec0 := mkInsReceiptAcct insOwnerKey 1_000 400 150 50 2_400 10
  have hS0 := cancelChain_localSetup []
  have hS1 := cancelChain_localSetup [insOwnerKey]
  have hR : c.accts insReceiptKey = some rec0 := rfl
  have hProps : rec0.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes rec0.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes rec0.data).owner = insOwnerKey := by
    decide +kernel
  obtain ⟨hFail, hKeep⟩ := cancelWithdrawRejectsUnauthorized_proved
    c insPid ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩ [] [] cancelWithdrawIx hS0
    (by decide) rfl (Or.inl (by simp))
  obtain ⟨hOk, _, _⟩ := cancelWithdrawClearsQueueAndResetsClock_proved.1
    c insPid insReceiptKey insOwnerKey cancelWithdrawIx rec0 hS1 cancelChain_live
    (by decide) rfl hR rfl hProps.1 hProps.2.1 hProps.2.2
  exact ⟨c, insPid, insReceiptKey, insOwnerKey, rec0,
    hS0, hS1, by decide, rfl, hR, hFail, hKeep, hOk⟩

/-! ### Op 0 (`InitPool`): Prefix Peel & Rejection Proof -/

private theorem dispatch_op0_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 0) :
    InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleInitPool ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hv := S.bounds.valid_input pid
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := S.bounds.2.2
    omega
  have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hLen]
    exact hIx
  have hOp0 : (serializeTx c ms sg ix pid).readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = 0 := by
    have h0 := TxBuilderAuto.readIxByte S.slots 0 hIx
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs, TxBuilderAuto.ixSlice,
      show (UInt64.ofNat 0) = 0 from rfl, u64_add_0, hTag] using h0
  unfold InsuranceModule.dispatch
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, hGe1, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure,
    loadU8, rawLoadU8, u64_add_0, hOp0, beq_self_eq_true]

private theorem initPool_body_peel {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {s' : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    (bump poolKind : UInt8) (cooldown rent delay : UInt64)
    (hSysKey : (ms[6]'(by omega)).key = Pubkey.zero)
    (hRun : (do
        SolanaM.require (decide (poolKind ≤ 1)) PErr.invalidParams
        SolanaM.require (decide (cooldown ≤ MAX_COOLDOWN_SLOTS)) PErr.invalidParams
        SolanaM.require (decide (delay ≤ MAX_WITHDRAW_DELAY_SLOTS)) PErr.invalidParams
        SolanaM.require (decide (rent ≥ 2_060_160)) PErr.invalidParams
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 0))
          (AccountView.keyPtr (S.slots.slotPtr 6))) Err.accountAlreadyInitialized
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 0)) == 0) Err.accountAlreadyInitialized
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 2))
          (AccountView.keyPtr (S.slots.slotPtr 5))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 2)) >= MktOff.size) Err.invalidAccountData
        let mData := AccountView.dataPtr (S.slots.slotPtr 2)
        SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let marketId ← loadU64 mData MktOff.marketId
        SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr (S.slots.slotPtr 3))) IErr.dexMismatch
        SolanaM.require (← pubkeyEq (mData + poolAuthOff poolKind)
          (AccountView.keyPtr (S.slots.slotPtr 0))) IErr.authMismatch
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 3))
          (AccountView.keyPtr (S.slots.slotPtr 5))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 3)) >= DexOff.size) Err.invalidAccountData
        let dData := AccountView.dataPtr (S.slots.slotPtr 3)
        SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint)
          (AccountView.keyPtr (S.slots.slotPtr 4))) IErr.mintMismatch
        let curLam ← AccountView.lamports (S.slots.slotPtr 0)
        if curLam < rent then
          CPI.systemTransfer (S.slots.slotPtr 6) (S.slots.slotPtr 1) (S.slots.slotPtr 0) (rent - curLam)
        systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delay bump (poolTag poolKind)
        systemAssignInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) S.slots.progIdPtr
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delay bump (poolTag poolKind)
        let pData := AccountView.dataPtr (S.slots.slotPtr 0)
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump bump
        storeU8 pData InsPoolOff.poolKind poolKind
        storeU64 pData InsPoolOff.cooldownSlots cooldown
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delay
        storeU64 pData InsPoolOff.marketId marketId
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr (S.slots.slotPtr 5))
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr (S.slots.slotPtr 3))
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr (S.slots.slotPtr 2))
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr (S.slots.slotPtr 4))
        log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0) (serializeTx c ms sg ix pid) = .ok () s') :
    ∃ (sTop sAlloc sAssign : SvmState),
      let b := S.slots
      let m0 := Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data
      let d0 := Dex.readBytes (c.acctOrEmpty (ms[3]'(by omega)).key).data
      poolKind ≤ 1 ∧ cooldown ≤ MAX_COOLDOWN_SLOTS ∧
      delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧ 2_060_160 ≤ rent ∧
      (c.acctOrEmpty (ms[0]'(by omega)).key).owner = Pubkey.zero ∧
      (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = 0 ∧
      (c.acctOrEmpty (ms[2]'(by omega)).key).owner = (ms[5]'(by omega)).key ∧
      Market.size.toNat ≤ (c.acctOrEmpty (ms[2]'(by omega)).key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.dex = (ms[3]'(by omega)).key ∧
      (if poolKind = 0 then m0.insuranceAuth else m0.bufferAuth) = (ms[0]'(by omega)).key ∧
      (c.acctOrEmpty (ms[3]'(by omega)).key).owner = (ms[5]'(by omega)).key ∧
      Dex.size.toNat ≤ (c.acctOrEmpty (ms[3]'(by omega)).key).data.size ∧
      d0.magic = MAGIC_DEX ∧ d0.quoteMint = (ms[4]'(by omega)).key ∧
      ((if b.sPre.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) < rent then
          CPI.systemTransfer (b.slotPtr 6) (b.slotPtr 1) (b.slotPtr 0)
            (rent - b.sPre.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))
        else pure ()) b.sPre = .ok () sTop) ∧
      systemAllocateInsPoolSigned (b.slotPtr 6) (b.slotPtr 0) InsPoolOff.size (AccountView.keyPtr (b.slotPtr 2))
        ((TxBuilderAuto.ixSlice b).ptr + 2) delay bump (poolTag poolKind) sTop = .ok () sAlloc ∧
      systemAssignInsPoolSigned (b.slotPtr 6) (b.slotPtr 0) b.progIdPtr (AccountView.keyPtr (b.slotPtr 2))
        ((TxBuilderAuto.ixSlice b).ptr + 2) delay bump (poolTag poolKind) sAlloc = .ok () sAssign ∧
      (do
        let pData := AccountView.dataPtr (b.slotPtr 0)
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump bump
        storeU8 pData InsPoolOff.poolKind poolKind
        storeU64 pData InsPoolOff.cooldownSlots cooldown
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delay
        storeU64 pData InsPoolOff.marketId m0.marketId
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr (b.slotPtr 5))
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr (b.slotPtr 3))
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr (b.slotPtr 2))
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr (b.slotPtr 4))
        log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0) sAssign = .ok () s' := by
  let s0 := serializeTx c ms sg ix pid
  have f0 := S.facts 0 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  svm_symexec hRun
  have hTopStep : ∃ sTop,
      (if s0.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) < rent then
        CPI.systemTransfer (S.slots.slotPtr 6) (S.slots.slotPtr 1) (S.slots.slotPtr 0)
          (rent - s0.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset))
      else pure ()) s0 = .ok () sTop ∧
      (do
        systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delay bump (poolTag poolKind)
        systemAssignInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) S.slots.progIdPtr
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delay bump (poolTag poolKind)
        let pData := AccountView.dataPtr (S.slots.slotPtr 0)
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump bump
        storeU8 pData InsPoolOff.poolKind poolKind
        storeU64 pData InsPoolOff.cooldownSlots cooldown
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delay
        storeU64 pData InsPoolOff.marketId (s0.readU64 (AccountView.dataPtr (S.slots.slotPtr 2) + MktOff.marketId))
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr (S.slots.slotPtr 5))
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr (S.slots.slotPtr 3))
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr (S.slots.slotPtr 2))
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr (S.slots.slotPtr 4))
        log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0) sTop = .ok () s' := by
    by_cases hLt : s0.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) < rent
    · rw [ite_eq_left hLt] at hRun
      obtain ⟨⟨⟩, sTop, hT, hR⟩ := (bind_ok_iff ..).mp hRun
      refine ⟨sTop, ?_, hR⟩
      rw [ite_eq_left hLt]
      exact hT
    · rw [ite_eq_right hLt] at hRun
      refine ⟨s0, ?_, hRun⟩
      rw [ite_eq_right hLt]
      rfl
  obtain ⟨sTop, hTop, hRest3⟩ := hTopStep
  obtain ⟨⟨⟩, sAlloc, hAlloc, hRest4⟩ := (bind_ok_iff ..).mp hRest3
  obtain ⟨⟨⟩, sAssign, hAssign, hTail⟩ := (bind_ok_iff ..).mp hRest4
  have hPoolOwn : (c.acctOrEmpty (ms[0]'(by omega)).key).owner = Pubkey.zero :=
    (f0.owner.symm.trans hreq_4).trans (f6.key.trans hSysKey)
  have hPoolSz : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = 0 := by
    have hlt : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hEq : (UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size).toNat = 0 :=
      congrArg UInt64.toNat (f0.dataLen.symm.trans hreq_5)
    simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hEq
  have hMktOwn : (c.acctOrEmpty (ms[2]'(by omega)).key).owner = (ms[5]'(by omega)).key :=
    (f2.owner.symm.trans hreq_6).trans f5.key
  have hMktSz : Market.size.toNat ≤ (c.acctOrEmpty (ms[2]'(by omega)).key).data.size := by
    have hlt : (c.acctOrEmpty (ms[2]'(by omega)).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hLe : Market.size.toNat ≤ (UInt64.ofNat (c.acctOrEmpty (ms[2]'(by omega)).key).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (f2.dataLen ▸ hreq_7)
    simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hLe
  have hDexOwn : (c.acctOrEmpty (ms[3]'(by omega)).key).owner = (ms[5]'(by omega)).key :=
    (f3.owner.symm.trans hreq_11).trans f5.key
  have hDexSz : Dex.size.toNat ≤ (c.acctOrEmpty (ms[3]'(by omega)).key).data.size := by
    have hlt : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hLe : Dex.size.toNat ≤ (UInt64.ofNat (c.acctOrEmpty (ms[3]'(by omega)).key).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (f3.dataLen ▸ hreq_12)
    simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] using hLe
  have hMktRead := f2.readStruct (svm_codec Market) hMktSz
  have hDexRead := f3.readStruct (svm_codec Dex) hDexSz
  have hMktMag : (Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data).magic = MAGIC_MARKET :=
    (congrArg Market.magic hMktRead).symm.trans hreq_8
  have hMktId : s0.readU64 (AccountView.dataPtr (S.slots.slotPtr 2) + MktOff.marketId) =
      (Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data).marketId :=
    congrArg Market.marketId hMktRead
  have hMktDex : (Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data).dex = (ms[3]'(by omega)).key :=
    ((congrArg Market.dex hMktRead).symm.trans hreq_9).trans f3.key
  have hMktAuth :
      (if poolKind = 0 then
          (Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data).insuranceAuth
        else (Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data).bufferAuth) =
      (ms[0]'(by omega)).key := by
    by_cases hk : poolKind = 0
    · rw [ite_eq_left hk]
      have hOff : poolAuthOff poolKind = MktOff.insuranceAuth := by simp [poolAuthOff, hk]
      rw [hOff] at hreq_10
      exact ((congrArg Market.insuranceAuth hMktRead).symm.trans hreq_10).trans f0.key
    · rw [ite_eq_right hk]
      have hOff : poolAuthOff poolKind = MktOff.bufferAuth := by simp [poolAuthOff, hk]
      rw [hOff] at hreq_10
      exact ((congrArg Market.bufferAuth hMktRead).symm.trans hreq_10).trans f0.key
  have hDexMag : (Dex.readBytes (c.acctOrEmpty (ms[3]'(by omega)).key).data).magic = MAGIC_DEX :=
    (congrArg Dex.magic hDexRead).symm.trans hreq_13
  have hDexMint : (Dex.readBytes (c.acctOrEmpty (ms[3]'(by omega)).key).data).quoteMint = (ms[4]'(by omega)).key :=
    ((congrArg Dex.quoteMint hDexRead).symm.trans hreq_14).trans f4.key
  refine ⟨sTop, sAlloc, sAssign, hreq, hreq_1, hreq_2, hreq_3,
    hPoolOwn, hPoolSz, hMktOwn, hMktSz, hMktMag, hMktDex, hMktAuth,
    hDexOwn, hDexSz, hDexMag, hDexMint, hTop, hAlloc, hAssign, ?_⟩
  simpa only [hMktId] using hTail

private theorem initPool_peel_prefix {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {s' : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    (hRun : handleInitPool ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s') :
    ∃ (h7 : 7 ≤ ms.length) (sTop sAlloc sAssign : SvmState),
      let b := S.slots
      let pool := b.slotPtr 0
      let payer := b.slotPtr 1
      let mkt := b.slotPtr 2
      let dex := b.slotPtr 3
      let quoteMint := b.slotPtr 4
      let percProg := b.slotPtr 5
      let sysProg := b.slotPtr 6
      let bump := byteArrayRead ix 1
      let cooldown := byteArrayReadU64 ix 2
      let rent := byteArrayReadU64 ix 10
      let delay := if 26 ≤ ix.size then byteArrayReadU64 ix 18 else 0
      let poolKind := if 27 ≤ ix.size then byteArrayRead ix 26 else 0
      let m0 := Market.readBytes (c.acctOrEmpty (ms[2]'(by omega)).key).data
      let d0 := Dex.readBytes (c.acctOrEmpty (ms[3]'(by omega)).key).data
      18 ≤ ix.size ∧
      (ms[1]'(by omega)).key ∈ sg ∧ (ms[0]'(by omega)).key ∉ sg ∧
      (ms[6]'(by omega)).key = Pubkey.zero ∧
      poolKind ≤ 1 ∧ cooldown ≤ MAX_COOLDOWN_SLOTS ∧
      delay ≤ MAX_WITHDRAW_DELAY_SLOTS ∧ 2_060_160 ≤ rent ∧
      (c.acctOrEmpty (ms[0]'(by omega)).key).owner = Pubkey.zero ∧
      (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = 0 ∧
      (c.acctOrEmpty (ms[2]'(by omega)).key).owner = (ms[5]'(by omega)).key ∧
      Market.size.toNat ≤ (c.acctOrEmpty (ms[2]'(by omega)).key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.dex = (ms[3]'(by omega)).key ∧
      (if poolKind = 0 then m0.insuranceAuth else m0.bufferAuth) = (ms[0]'(by omega)).key ∧
      (c.acctOrEmpty (ms[3]'(by omega)).key).owner = (ms[5]'(by omega)).key ∧
      Dex.size.toNat ≤ (c.acctOrEmpty (ms[3]'(by omega)).key).data.size ∧
      d0.magic = MAGIC_DEX ∧ d0.quoteMint = (ms[4]'(by omega)).key ∧
      ((if b.sPre.readU64 (pool + ABI.accLamportsOffset) < rent then
          CPI.systemTransfer sysProg payer pool (rent - b.sPre.readU64 (pool + ABI.accLamportsOffset))
        else pure ()) b.sPre = .ok () sTop) ∧
      systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt)
        ((TxBuilderAuto.ixSlice b).ptr + 2) delay bump (poolTag poolKind) sTop = .ok () sAlloc ∧
      systemAssignInsPoolSigned sysProg pool b.progIdPtr (AccountView.keyPtr mkt)
        ((TxBuilderAuto.ixSlice b).ptr + 2) delay bump (poolTag poolKind) sAlloc = .ok () sAssign ∧
      (do
        let pData := AccountView.dataPtr pool
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump bump
        storeU8 pData InsPoolOff.poolKind poolKind
        storeU64 pData InsPoolOff.cooldownSlots cooldown
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delay
        storeU64 pData InsPoolOff.marketId m0.marketId
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr dex)
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr mkt)
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr quoteMint)
        log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0) sAssign = .ok () s' := by
  let s0 := serializeTx c ms sg ix pid
  have hv := S.bounds.valid_input pid
  have hLenSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold handleInitPool at hRun
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixSl, pidPtr⟩, sP, hParse, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, h7s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    hv.parseStrict7_ok hParse
  have h7 : 7 ≤ ms.length := by omega
  have hIxLt : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hIxLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  svm_symexec hRest
  have h18 : 18 ≤ ix.size := by
    have := UInt64.le_iff_toNat_le.mp hreq
    rwa [hIxLenNat] at this
  have f6 := S.facts 6 (by omega)
  have hPaySig : (ms[1]'(by omega)).key ∈ sg :=
    (serializeTx_isSigner_iff c ms sg ix pid S.bounds.1 S.bounds.2.1 S.bounds.2.2 (by omega) nd1).mp hreq_1
  have hPoolNoSig : (ms[0]'(by omega)).key ∉ sg := by
    intro hIn
    have hT := (serializeTx_isSigner_iff c ms sg ix pid S.bounds.1 S.bounds.2.1 S.bounds.2.2 (by omega) nd0).mpr hIn
    simp [hT] at hreq_4
  have hSysKey : (ms[6]'(by omega)).key = Pubkey.zero :=
    f6.key.symm.trans (by assumption)
  have hBump : s0.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayRead ix 1 :=
    TxBuilderAuto.readIxByte S.slots 1 (by omega)
  have hCd : s0.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 2) = byteArrayReadU64 ix 2 :=
    TxBuilderAuto.readIxWord S.slots 2 (by
      show (2 : Nat) + 8 ≤ ix.size
      omega)
  have hRent : s0.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 10) = byteArrayReadU64 ix 10 :=
    TxBuilderAuto.readIxWord S.slots 10 (by
      show (10 : Nat) + 8 ≤ ix.size
      omega)
  have hD26 : (UInt64.ofNat ix.size ≥ 26) ↔ 26 ≤ ix.size := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hIxLenNat]
    rfl
  have hD27 : (UInt64.ofNat ix.size ≥ 27) ↔ 27 ≤ ix.size := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hIxLenNat]
    rfl
  have hBody :
      let delayVal := if 26 ≤ ix.size then byteArrayReadU64 ix 18 else 0
      let kindVal := if 27 ≤ ix.size then byteArrayRead ix 26 else 0
      (do
        SolanaM.require (decide (kindVal ≤ 1)) PErr.invalidParams
        SolanaM.require (decide (byteArrayReadU64 ix 2 ≤ MAX_COOLDOWN_SLOTS)) PErr.invalidParams
        SolanaM.require (decide (delayVal ≤ MAX_WITHDRAW_DELAY_SLOTS)) PErr.invalidParams
        SolanaM.require (decide (byteArrayReadU64 ix 10 ≥ 2_060_160)) PErr.invalidParams
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 0))
          (AccountView.keyPtr (S.slots.slotPtr 6))) Err.accountAlreadyInitialized
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 0)) == 0) Err.accountAlreadyInitialized
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 2))
          (AccountView.keyPtr (S.slots.slotPtr 5))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 2)) >= MktOff.size) Err.invalidAccountData
        let mData := AccountView.dataPtr (S.slots.slotPtr 2)
        SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
        let marketId ← loadU64 mData MktOff.marketId
        SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr (S.slots.slotPtr 3))) IErr.dexMismatch
        SolanaM.require (← pubkeyEq (mData + poolAuthOff kindVal)
          (AccountView.keyPtr (S.slots.slotPtr 0))) IErr.authMismatch
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 3))
          (AccountView.keyPtr (S.slots.slotPtr 5))) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 3)) >= DexOff.size) Err.invalidAccountData
        let dData := AccountView.dataPtr (S.slots.slotPtr 3)
        SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint)
          (AccountView.keyPtr (S.slots.slotPtr 4))) IErr.mintMismatch
        let curLam ← AccountView.lamports (S.slots.slotPtr 0)
        if curLam < byteArrayReadU64 ix 10 then
          CPI.systemTransfer (S.slots.slotPtr 6) (S.slots.slotPtr 1) (S.slots.slotPtr 0)
            (byteArrayReadU64 ix 10 - curLam)
        systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delayVal (byteArrayRead ix 1) (poolTag kindVal)
        systemAssignInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) S.slots.progIdPtr
          (AccountView.keyPtr (S.slots.slotPtr 2)) ((TxBuilderAuto.ixSlice S.slots).ptr + 2)
          delayVal (byteArrayRead ix 1) (poolTag kindVal)
        let pData := AccountView.dataPtr (S.slots.slotPtr 0)
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump (byteArrayRead ix 1)
        storeU8 pData InsPoolOff.poolKind kindVal
        storeU64 pData InsPoolOff.cooldownSlots (byteArrayReadU64 ix 2)
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delayVal
        storeU64 pData InsPoolOff.marketId marketId
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr (S.slots.slotPtr 5))
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr (S.slots.slotPtr 3))
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr (S.slots.slotPtr 2))
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr (S.slots.slotPtr 4))
        log64 EVT_INS_INIT (byteArrayReadU64 ix 2) (byteArrayRead ix 1).toUInt64 delayVal 0) s0 = .ok () s' := by
    by_cases h26 : 26 ≤ ix.size
    · rw [ite_eq_left (hD26.mpr h26)] at hRest
      svm_symexec hRest 1
      have hW18 : s0.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 18) = byteArrayReadU64 ix 18 :=
        TxBuilderAuto.readIxWord S.slots 18 (by
          show (18 : Nat) + 8 ≤ ix.size
          omega)
      by_cases h27 : 27 ≤ ix.size
      · rw [ite_eq_left (hD27.mpr h27)] at hRest
        svm_symexec hRest 1
        have hB26 : s0.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 26) = byteArrayRead ix 26 :=
          TxBuilderAuto.readIxByte S.slots 26 (by omega)
        dsimp only
        rw [ite_eq_left h26, ite_eq_left h27]
        rw [← hBump, ← hCd, ← hRent, ← hW18, ← hB26]
        exact hRest
      · rw [ite_eq_right (mt hD27.mp h27)] at hRest
        svm_symexec hRest 1
        dsimp only
        rw [ite_eq_left h26, ite_eq_right h27]
        rw [← hBump, ← hCd, ← hRent, ← hW18]
        exact hRest
    · rw [ite_eq_right (mt hD26.mp h26)] at hRest
      svm_symexec hRest 1
      have h27 : ¬ 27 ≤ ix.size := by omega
      rw [ite_eq_right (mt hD27.mp h27)] at hRest
      svm_symexec hRest 1
      dsimp only
      rw [ite_eq_right h26, ite_eq_right h27]
      rw [← hBump, ← hCd, ← hRent]
      exact hRest
  obtain ⟨sTop, sAlloc, sAssign, hRestOut⟩ := initPool_body_peel S h7
    (byteArrayRead ix 1) (if 27 ≤ ix.size then byteArrayRead ix 26 else 0)
    (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10)
    (if 26 ≤ ix.size then byteArrayReadU64 ix 18 else 0) hSysKey hBody
  exact ⟨h7, sTop, sAlloc, sAssign, h18, hPaySig, hPoolNoSig, hSysKey, hRestOut⟩

theorem initPoolRejectsBadSetup_proved : InitPoolRejectsBadSetup := by
  intro c pid pool payer mkt dex quoteMint percProg sysProg rest sg ix
  dsimp only
  intro S hIx hTag hBad
  have hD := dispatch_op0_eq S hIx hTag
  cases hStep : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTx c (pool :: payer :: mkt :: dex :: quoteMint :: percProg :: sysProg :: rest) sg ix pid) with
  | err e s' => exact insOk_false_of_err hStep
  | ok u s' =>
    exfalso
    rw [hD] at hStep
    obtain ⟨_, _, _, _, h18, hPaySig, hPoolNoSig, _, _, hCdLe, _, hRentGe, hPoolOwn, hPoolSz, _⟩ :=
      initPool_peel_prefix S hStep
    rcases hBad with hNS | hPS | hOwn | hSz | ⟨_, hLowRent | hHighCd⟩
    · exact hNS hPaySig
    · exact hPoolNoSig hPS
    · exact hOwn hPoolOwn
    · exact hSz hPoolSz
    · exact absurd hRentGe (by
        rw [UInt64.le_iff_toNat_le]
        have := UInt64.lt_iff_toNat_lt.mp hLowRent
        omega)
    · exact absurd hCdLe (by
        rw [UInt64.le_iff_toNat_le]
        have := UInt64.lt_iff_toNat_lt.mp hHighCd
        omega)

/-! ### Op 0 (`InitPool`): SystemProgram CPI Effects & Positive Promise -/

private theorem defaultCpi_policy (pid : Pubkey) : CpiPolicyAgave pid defaultCpiHandler := by
  refine ⟨fun _ _ _ => rfl, fun mem mem' inv hTok hSys _ h0 => ?_⟩
  unfold defaultCpiHandler at h0
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [hRes] at h0
    cases h0
  | some resolved =>
    rw [hRes] at h0
    have hS : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
      Bool.eq_false_iff.mpr hSys
    have hT : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
        memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
        memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
        memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
      rw [Bool.eq_false_iff]
      intro hB
      simp only [Bool.and_eq_true, beq_iff_eq] at hB
      exact hTok ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩
    simp only [hS, hT, Bool.false_eq_true, ↓reduceIte] at h0
    cases h0

private theorem cpiMetaAllowsWrite_of_one {mem : Ptr → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} {m : CpiAccountMeta}
    (hWr : cpiCalleeIsWritable mem inv 0 info = true)
    (hList : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m])
    (hKey : memEq32 mem info.keyPtr m.pubkeyPtr = true) :
    cpiMetaAllowsWrite mem inv info = true := by
  unfold cpiCalleeIsWritable at hWr
  rw [hList] at hWr
  unfold cpiMetaAllowsWrite
  rw [hList]
  simp only [List.getElem?_cons_zero, List.any_cons, List.any_nil,
    Bool.or_false, hKey, Bool.and_true, Bool.true_and] at hWr ⊢
  exact hWr

private theorem u64_or_eq_zero_split {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  have hbv : (a.toBitVec ||| b.toBitVec) = 0 := by
    have := congrArg UInt64.toBitVec h
    simpa [UInt64.toBitVec_or] using this
  have h2 := BitVec.or_eq_zero_iff.mp hbv
  exact ⟨UInt64.eq_of_toBitVec_eq h2.1, UInt64.eq_of_toBitVec_eq h2.2⟩

private theorem memEq32_of_both_zero {s : SvmState} {p : Ptr} {inv : CpiInvocation}
    (hp : memIsZero32 s.mem p = true) (hq : isSystemProgInv s.mem inv) :
    memEq32 s.mem p inv.progKeyPtr = true := by
  rw [memEq32_iff_readPubkey s p inv.progKeyPtr]
  have hZ1 : readPubkey s p = Pubkey.zero := by
    unfold memIsZero32 at hp
    simp only [memReadU64_eq_readU64, beq_iff_eq] at hp
    have h4 := u64_or_eq_zero_split hp
    have h3 := u64_or_eq_zero_split h4.1
    have h2 := u64_or_eq_zero_split h3.1
    unfold readPubkey Pubkey.zero
    simp only [h2.1, h2.2, h3.2, h4.2]
  have hZ2 : readPubkey s inv.progKeyPtr = Pubkey.zero :=
    (isSystemProgInv_iff_readPubkey s inv).mp hq
  exact hZ1.trans hZ2.symm

private theorem readPubkey_memCopyBytes (s : SvmState) (dst src : Ptr)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    readPubkey { s with mem := memCopyBytes s.mem dst src 32 } dst = readPubkey s src := by
  have hB : ∀ j < 32, memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat j) = s.mem (src + UInt64.ofNat j) := by
    intro j hj
    have hSub : (dst + UInt64.ofNat j - dst).toNat = j := by
      have hAdd : (dst + UInt64.ofNat j).toNat = dst.toNat + j := by
        rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAdd]
      omega
    unfold memCopyBytes
    dsimp only
    rw [hSub, ite_eq_left hj]
  have hW : ∀ o : Nat, o + 8 ≤ 32 →
      ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + UInt64.ofNat o) =
      s.readU64 (src + UInt64.ofNat o) := by
    intro o ho
    unfold SvmState.readU64 SvmState.readU32
    have ha : ∀ k < 8, dst + UInt64.ofNat o + UInt64.ofNat k = dst + UInt64.ofNat (o + k) := by
      intro k hk
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap, u64_add_toNat_noWrap]
      · simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : o + k < 2 ^ 64)]
        omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
    have hb : ∀ k < 8, src + UInt64.ofNat o + UInt64.ofNat k = src + UInt64.ofNat (o + k) := by
      intro k hk
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap, u64_add_toNat_noWrap]
      · simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : o + k < 2 ^ 64)]
        omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
    have hc : ∀ k < 8, memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + UInt64.ofNat k) =
        s.mem (src + UInt64.ofNat o + UInt64.ofNat k) := by
      intro k hk
      rw [ha k hk, hb k hk]
      exact hB (o + k) (by omega)
    have c0 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o) = s.mem (src + UInt64.ofNat o) := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hc 0 (by decide)
    have c1 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 1) =
        s.mem (src + UInt64.ofNat o + 1) := hc 1 (by decide)
    have c2 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 2) =
        s.mem (src + UInt64.ofNat o + 2) := hc 2 (by decide)
    have c3 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 3) =
        s.mem (src + UInt64.ofNat o + 3) := hc 3 (by decide)
    have c4 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4) =
        s.mem (src + UInt64.ofNat o + 4) := hc 4 (by decide)
    have c5 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 1) =
        s.mem (src + UInt64.ofNat o + 4 + 1) := by
      simpa only [u64_add_assoc, show (4 : UInt64) + 1 = UInt64.ofNat 5 from rfl] using hc 5 (by decide)
    have c6 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 2) =
        s.mem (src + UInt64.ofNat o + 4 + 2) := by
      simpa only [u64_add_assoc, show (4 : UInt64) + 2 = UInt64.ofNat 6 from rfl] using hc 6 (by decide)
    have c7 : memCopyBytes s.mem dst src 32 (dst + UInt64.ofNat o + 4 + 3) =
        s.mem (src + UInt64.ofNat o + 4 + 3) := by
      simpa only [u64_add_assoc, show (4 : UInt64) + 3 = UInt64.ofNat 7 from rfl] using hc 7 (by decide)
    dsimp only
    rw [c0, c1, c2, c3, c4, c5, c6, c7]
  unfold readPubkey
  have w0 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 dst = s.readU64 src := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hW 0 (by decide)
  have w1 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 8) = s.readU64 (src + 8) :=
    hW 8 (by decide)
  have w2 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 16) = s.readU64 (src + 16) :=
    hW 16 (by decide)
  have w3 : ({ s with mem := memCopyBytes s.mem dst src 32 }).readU64 (dst + 24) = s.readU64 (src + 24) :=
    hW 24 (by decide)
  rw [w0, w1, w2, w3]

private theorem systemAllocateInsPoolSigned_effect {sysProg pool : AccountView} {mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 312 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : WireAuto.CpiBufAuto.inAccMem sysProg 88) (hSysId : accKey s sysProg = systemProgId)
    (hPoolAcc : ACC_MEM_LO.toNat ≤ pool.toNat)
    (hPool : WireAuto.CpiBufAuto.inAccMem pool 256)
    (hMk : WireAuto.CpiBufAuto.inAccMem mk 32) (hCd : WireAuto.CpiBufAuto.inAccMem cd 8)
    (hRun : systemAllocateInsPoolSigned sysProg pool InsPoolOff.size mk cd delay bump tag s = .ok () s') :
    s'.stackSp = s.stackSp - 312 ∧ s'.cpiHandler = defaultCpiHandler ∧
    SplTokenSpecs.accCallerWritable s pool = true ∧
    s'.readU64 (pool + ABI.accDataLenOffset) = InsPoolOff.size ∧
    MemStackOr s s' (fun x =>
      inSpan (pool + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat x) := by
  have hPoolLo : STACK_MEM_HI.toNat ≤ pool.toNat := hPool.1
  have hPoolHi : pool.toNat + 256 < 2 ^ 64 := hPool.2
  have hSysLo : STACK_MEM_HI.toNat ≤ sysProg.toNat := hSys.1
  have hSysHi : sysProg.toNat + 88 < 2 ^ 64 := hSys.2
  unfold systemAllocateInsPoolSigned at hRun
  svm_symexec hRun 4
  obtain ⟨⟨⟩, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s7, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s8, h8, hCpi⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sp5, hd5, -, -, m5k, -, -, (f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hd6, -, -, -, -, -, -, -, -, -, (f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51))⟩ :=
    writeAccountInfo_ok_spec (buf + 56) pool s5 s6 (by svm_frame_arith) h6
  obtain ⟨sp7, hd7, -, -, k0, k8, k16, k24, k32, (f7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40))⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨-, -, f8, -⟩ := Percolator.Verify.TypedInsCpiForward.poolSeedGroup
    (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
  simp only [u64_add_0] at hs₂ hs₃
  simp only [u64_add_assoc, UInt64.reduceAdd] at hs₄
  have hCpiCall : sysInvokeSignedC buf (buf + 56) 1 (buf + 128 + 80) 1 s8 = .ok 0 s' := by
    obtain ⟨rc, sC, hCall, hReq⟩ := (bind_ok_iff ..).mp hCpi
    have hZ : rc = 0 ∧ sC = s' := by
      unfold SolanaM.require at hReq
      split at hReq
      · next hEq =>
        cases hReq
        exact ⟨beq_iff_eq.mp hEq, rfl⟩
      · cases hReq
    rw [hZ.1, hZ.2] at hCall
    exact hCall
  obtain ⟨hHand4, hSp4⟩ : s₄.cpiHandler = defaultCpiHandler ∧ s₄.stackSp = s.stackSp - 312 := by
    subst hs₄ hs₃ hs₂ hs₁
    exact ⟨hHand, hbuf⟩
  have hHand8 : s8.cpiHandler = defaultCpiHandler := by
    have hP8 : s8.cpiHandler = s7.cpiHandler := by
      unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64
        storeU64 rawStoreU64 storeU8 rawStoreU8 at h8
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h8
      split at h8
      all_goals
        cases h8
        rfl
    exact hP8.trans (hd7.trans (hd6.trans (hd5.trans hHand4)))
  have hSp8 : s8.stackSp = s.stackSp - 312 := by
    have hP8 : s8.stackSp = s7.stackSp := by
      unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64
        storeU64 rawStoreU64 storeU8 rawStoreU8 at h8
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h8
      split at h8
      all_goals
        cases h8
        rfl
    exact hP8.trans (sp7.trans (sp6.trans (sp5.trans hSp4)))
  have hMemPre : MemStackOr s s8 (fun _ => False) := by
    intro x hx
    exact (by svm_frame_close : memEqOutside s8.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x
      (fun hlt => hx (Or.inl hlt))
  obtain ⟨-, -, hPrivValid, propMem, hDef, hSpOut, hHandOut, -, -, hMemOut, -, -⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s8 s' hCpiCall
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 128 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
    s8.slot s8.epochStartTimestamp s8.epoch s8.leaderScheduleEpoch s8.unixTimestamp s8.rent
    s8.callerSlotOrigDataLens
  change s8.cpiHandler s8.mem inv = (0, propMem) at hDef
  change ∀ a : UInt64, s'.mem a =
    if cpiAddrWritable s8.mem propMem inv a (cpiModeOf s8 inv) then propMem a else s8.mem a at hMemOut
  rw [hHand8] at hDef
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 s8.mem buf = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 buf = s7.readU64 buf).trans k0
  have hInvMPtr : inv.metasPtr = buf + 40 := by
    show memReadU64 s8.mem (buf + 8) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 8) = s7.readU64 (buf + 8)).trans k8
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 s8.mem (buf + 16) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 16) = s7.readU64 (buf + 16)).trans k16
  have hInvDP : inv.dataPtr = buf + 112 := by
    show memReadU64 s8.mem (buf + 24) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 24) = s7.readU64 (buf + 24)).trans k24
  have hInvDL : inv.dataLen = 12 := by
    show memReadU64 s8.mem (buf + 32) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 32) = s7.readU64 (buf + 32)).trans k32
  have hOp8 : memReadU32 s8.mem (buf + 112) = 8 := by
    rw [memReadU32_eq_readU32]
    have h3 : s₃.readU32 (buf + 112) = 8 := by
      subst hs₃
      exact readU32_writeU32_same s₂ (buf + 112) 8
    have h4o : s₄.readU32 (buf + 112) = s₃.readU32 (buf + 112) := by svm_frame_close
    exact ((by svm_frame_close : s8.readU32 (buf + 112) = s₄.readU32 (buf + 112)).trans h4o).trans h3
  have hSpace : memReadU64 s8.mem (buf + 112 + 4) = InsPoolOff.size := by
    rw [memReadU64_eq_readU64]
    have h4 : s₄.readU64 (buf + 116) = InsPoolOff.size := by
      subst hs₄
      exact SvmState.readU64_writeU64_same s₃ (buf + 116) InsPoolOff.size
    have hEqA : buf + 112 + 4 = buf + 116 := by
      rw [u64_add_assoc]
      rfl
    rw [hEqA]
    exact (by svm_frame_close : s8.readU64 (buf + 116) = s₄.readU64 (buf + 116)).trans h4
  have hOrig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (.of_inAccMem ⟨hPoolLo, by omega⟩)
    fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x
      (Nat.not_lt.mpr hx)
  have hInf := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close) hOrig (n := 0) rfl
  have hInvInfos : inv.infos = [expectedCpiInfo s (buf + 56) pool] := by
    show decodeCpiInfos s8.mem (buf + 56) 1 = [expectedCpiInfo s (buf + 56) pool]
    exact hInf
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    svm_frame_arith
  have hMeta0 : memReadU64 s8.mem inv.metasPtr = AccountView.keyPtr pool := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 40) = s5.readU64 (buf + 40)).trans m5k
  have hInvRes : resolveDefaultCpiInfos s8.mem inv = some [expectedCpiInfo s (buf + 56) pool] :=
    resolveDefaultCpiInfos_metas1 s8.mem inv _ [] hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hMeta0]
        exact memEq32_self s8.mem (AccountView.keyPtr pool))
  have hProgSys : isSystemProgInv s8.mem inv := by
    rw [isSystemProgInv_iff_readPubkey s8 inv, hInvProg]
    have hKP : readPubkey s8 (AccountView.keyPtr sysProg) = readPubkey s (AccountView.keyPtr sysProg) := by
      svm_frame_close
    exact hKP.trans hSysId
  have hLam8 : pool + ABI.accLamportsOffset + 8 = pool + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  obtain ⟨_, hCalleeWr, _, hOwnZero, _, _, _, hFr⟩ :=
    defaultCpiHandler_systemAllocate_frame_ok s8.mem propMem inv _ [] hProgSys
      (by
        rw [hInvDL]
        decide) (by
          rw [hInvDP]
          exact hOp8) hInvRes
      (by
        dsimp only [expectedCpiInfo]
        svm_frame_arith)
      (by
        dsimp only [expectedCpiInfo]
        rw [hLam8]
        svm_frame_arith)
      (by
        dsimp only [expectedCpiInfo]
        rw [hInvDP, hSpace]
        svm_frame_arith) hDef
  rw [hInvDP, hSpace] at hFr
  have hMem : MemStackOr s s' (fun x =>
      inSpan (pool + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat x) := by
    intro x hx
    have hPreX : s8.mem x = s.mem x := hMemPre x (fun h => hx (Or.imp_right False.elim h))
    rw [hMemOut x]
    split
    · refine (hFr x ?_).trans hPreX
      rintro (h1 | h2 | h3)
      · unfold inSpan at h1
        dsimp only [expectedCpiInfo] at h1
        have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.not_lt.mp (fun hlt => hx (Or.inl hlt))
        svm_frame_arith
      · dsimp only [expectedCpiInfo] at h2
        rw [hLam8] at h2
        exact hx (Or.inr (Or.inl h2))
      · exact hx (Or.inr (Or.inr h3))
    · exact hPreX
  have hLenProp : memReadU64 propMem (pool + ABI.accDataLenOffset) = InsPoolOff.size := by
    have hSysB : ((memReadU64 s8.mem inv.progKeyPtr ||| memReadU64 s8.mem (inv.progKeyPtr + 8) |||
        memReadU64 s8.mem (inv.progKeyPtr + 16) ||| memReadU64 s8.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
    unfold defaultCpiHandler at hDef
    simp only [hSysB, hInvDL, hInvDP, hOp8, hInvRes, hSpace, Bool.false_eq_true, ↓reduceIte,
      show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
      show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hDef
    split at hDef
    · cases hDef
    · cases hDef
      dsimp only [expectedCpiInfo]
      rw [hLam8]
      have hDisj : ∀ x, inSpan (pool + ABI.accDataLenOffset) 8 x →
          ¬ inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat x := by
        intro x hx hd
        unfold inSpan at hx
        unfold inSpanNat at hd
        svm_frame_arith
      let m1 := memWriteU64 (memWriteU64 s8.mem (buf + 56 + 16) InsPoolOff.size)
        (pool + ABI.accDataLenOffset) InsPoolOff.size
      have hEq1 : ({ s8 with mem := memZeroBytes m1 (AccountView.dataPtr pool) InsPoolOff.size.toNat }).readU64
          (pool + ABI.accDataLenOffset) = ({ s8 with mem := m1 }).readU64 (pool + ABI.accDataLenOffset) := by
        apply readU64_eq_of_memEqRange (by svm_frame_arith)
        intro x hx
        exact memZeroBytes_outside m1 (AccountView.dataPtr pool) x InsPoolOff.size.toNat
          (by svm_frame_arith) (hDisj x hx)
      let sZMem : SvmState := { s8 with mem := memZeroBytes m1 (AccountView.dataPtr pool) InsPoolOff.size.toNat }
      rw [memReadU64_eq_readU64 (s := sZMem), hEq1]
      let sTmp := { s8 with mem := memWriteU64 s8.mem (buf + 56 + 16) InsPoolOff.size }
      have hM1 : ({ s8 with mem := m1 } : SvmState).mem =
          (sTmp.writeU64 (pool + ABI.accDataLenOffset) InsPoolOff.size).mem :=
        memWriteU64_eq_writeU64_fun sTmp (pool + ABI.accDataLenOffset) InsPoolOff.size
      have hReadEq : ({ s8 with mem := m1 } : SvmState).readU64 (pool + ABI.accDataLenOffset) =
          (sTmp.writeU64 (pool + ABI.accDataLenOffset) InsPoolOff.size).readU64 (pool + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by svm_frame_arith) (fun x _ => congrFun hM1 x)
      rw [hReadEq]
      exact SvmState.readU64_writeU64_same sTmp (pool + ABI.accDataLenOffset) InsPoolOff.size
  have hDataLenOut : s'.readU64 (pool + ABI.accDataLenOffset) = InsPoolOff.size := by
    have hList : decodeCpiMetas s8.mem inv.metasPtr inv.metasLen.toNat =
        [expectedCpiMeta pool 1 1] := by
      rw [hInvMPtr, hInvMLen, show (1 : UInt64).toNat = 1 from rfl]
      exact CpiInvokeAuto.metaCons (u := s8) h5 (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
    have hWrInfo : cpiMetaAllowsWrite s8.mem inv (expectedCpiInfo s (buf + 56) pool) = true :=
      cpiMetaAllowsWrite_of_one hCalleeWr hList (memEq32_self _ _)
    have hOwned : memEq32 s8.mem (expectedCpiInfo s (buf + 56) pool).ownerPtr inv.progKeyPtr = true :=
      memEq32_of_both_zero (s := s8) hOwnZero hProgSys
    have hInMem : ∀ x, inSpan (pool + ABI.accDataLenOffset) 8 x → s'.mem x = propMem x := by
      intro x hx
      rw [hMemOut x]
      have hSub : x - (pool + ABI.accDataLenOffset) < 8 := by
        unfold inSpan at hx
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.1)]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hAct : expectedCpiInfo s (buf + 56) pool ∈ cpiActiveInfos s8.mem inv :=
        mem_cpiActiveInfos_of_writable_head s8.mem inv _ [] hInvInfos hPrivValid hWrInfo
      have hAny : cpiAddrWritable s8.mem propMem inv x (cpiModeOf s8 inv) = true := by
        unfold cpiAddrWritable
        refine List.any_eq_true.mpr ⟨expectedCpiInfo s (buf + 56) pool, hAct, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        rw [hWrInfo]
        dsimp only [CpiWriteWindow.contains]
        rw [hOwned]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and,
          expectedCpiInfo, hLam8, decide_eq_true hSub, Bool.or_true]
      rw [hAny]
      rfl
    exact (readU64_eq_of_memEqRange (s1 := s') (s2 := { s8 with mem := propMem })
      (by svm_frame_arith) hInMem).trans
      ((memReadU64_eq_readU64 { s8 with mem := propMem } (pool + ABI.accDataLenOffset)).symm.trans hLenProp)
  have hPoolWrt : SplTokenSpecs.accCallerWritable s pool = true := by
    have hPriv8 : s8.callerSlotPrivileges = s.callerSlotPrivileges := by
      have hP8 : s8.callerSlotPrivileges = s7.callerSlotPrivileges := by
        unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64
          storeU64 rawStoreU64 storeU8 rawStoreU8 at h8
        simp only [Bind.bind, SolanaM.bind, Pure.pure] at h8
        split at h8
        all_goals
          cases h8
          rfl
      have hP4 : s₄.callerSlotPrivileges = s.callerSlotPrivileges := by
        subst hs₄ hs₃ hs₂ hs₁
        rfl
      rw [hP8, SplTokenSpecs.writeInstruction_callerSlotPrivileges h7,
        SplTokenSpecs.writeAccountInfo_callerSlotPrivileges h6,
        SplTokenSpecs.writeMeta_callerSlotPrivileges h5, hP4]
    have hW := SplTokenSpecs.writable_nz_of_cpi hCalleeWr
    change (cpiCallerPrivileges s8.callerSlotPrivileges s8.mem (expectedCpiInfo s (buf + 56) pool)).2 = true at hW
    rw [hPriv8] at hW
    have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact SplTokenSpecs.accCallerWritable_of_cpi rfl rfl hPoolAcc (by omega)
      (fun x hx => hMemPre x (fun h => h.elim (by omega) False.elim)) hW
  exact ⟨hSpOut.trans hSp8, hHandOut.trans hHand8, hPoolWrt, hDataLenOut, hMem⟩

private theorem systemAssignInsPoolSigned_effect {sysProg pool : AccountView} {newOwn mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 336 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : WireAuto.CpiBufAuto.inAccMem sysProg 88) (hSysId : accKey s sysProg = systemProgId)
    (hPool : WireAuto.CpiBufAuto.inAccMem pool 256)
    (hNewOwn : WireAuto.CpiBufAuto.inAccMem newOwn 32)
    (hMk : WireAuto.CpiBufAuto.inAccMem mk 32) (hCd : WireAuto.CpiBufAuto.inAccMem cd 8)
    (hRun : systemAssignInsPoolSigned sysProg pool newOwn mk cd delay bump tag s = .ok () s') :
    s'.stackSp = s.stackSp - 336 ∧
    readPubkey s' (AccountView.ownerPtr pool) = readPubkey s newOwn ∧
    MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr pool) 32 x) := by
  have hPoolLo : STACK_MEM_HI.toNat ≤ pool.toNat := hPool.1
  have hPoolHi : pool.toNat + 256 < 2 ^ 64 := hPool.2
  have hSysLo : STACK_MEM_HI.toNat ≤ sysProg.toNat := hSys.1
  have hSysHi : sysProg.toNat + 88 < 2 ^ 64 := hSys.2
  have hNoLo : STACK_MEM_HI.toNat ≤ newOwn.toNat := hNewOwn.1
  have hNoHi : newOwn.toNat + 32 < 2 ^ 64 := hNewOwn.2
  unfold systemAssignInsPoolSigned at hRun
  svm_symexec hRun 4
  obtain ⟨⟨⟩, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s7, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s8, h8, hCpi⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sp5, hd5, -, -, m5k, -, -, (f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hd6, -, -, -, -, -, -, -, -, -, (f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51))⟩ :=
    writeAccountInfo_ok_spec (buf + 56) pool s5 s6 (by svm_frame_arith) h6
  obtain ⟨sp7, hd7, -, -, k0, k8, k16, k24, k32, (f7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40))⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨-, -, f8, -⟩ := Percolator.Verify.TypedInsCpiForward.poolSeedGroup
    (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
  simp only [u64_add_0] at hs₂ hs₃
  have hCpiCall : sysInvokeSignedC buf (buf + 56) 1 (buf + 152 + 80) 1 s8 = .ok 0 s' := by
    obtain ⟨rc, sC, hCall, hReq⟩ := (bind_ok_iff ..).mp hCpi
    have hZ : rc = 0 ∧ sC = s' := by
      unfold SolanaM.require at hReq
      split at hReq
      · next hEq =>
        cases hReq
        exact ⟨beq_iff_eq.mp hEq, rfl⟩
      · cases hReq
    rw [hZ.1, hZ.2] at hCall
    exact hCall
  have h4eq : s₄ = writePubkey s₃ (buf + 112 + 4) (readPubkey s₃ newOwn) :=
    (pubkeyCopy_ok_iff (buf + 112 + 4) newOwn s₃ s₄
      (by svm_frame_arith) (by svm_frame_arith) (by svm_frame_arith)).mp hcopy
  obtain ⟨hHand4, hSp4⟩ : s₄.cpiHandler = defaultCpiHandler ∧ s₄.stackSp = s.stackSp - 336 := by
    subst h4eq hs₃ hs₂ hs₁
    exact ⟨hHand, hbuf⟩
  have hHand8 : s8.cpiHandler = defaultCpiHandler := by
    have hP8 : s8.cpiHandler = s7.cpiHandler := by
      unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64
        storeU64 rawStoreU64 storeU8 rawStoreU8 at h8
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h8
      split at h8
      all_goals
        cases h8
        rfl
    exact hP8.trans (hd7.trans (hd6.trans (hd5.trans hHand4)))
  have hSp8 : s8.stackSp = s.stackSp - 336 := by
    have hP8 : s8.stackSp = s7.stackSp := by
      unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64
        storeU64 rawStoreU64 storeU8 rawStoreU8 at h8
      simp only [Bind.bind, SolanaM.bind, Pure.pure] at h8
      split at h8
      all_goals
        cases h8
        rfl
    exact hP8.trans (sp7.trans (sp6.trans (sp5.trans hSp4)))
  have hMemPre : MemStackOr s s8 (fun _ => False) := by
    intro x hx
    exact (by svm_frame_close : memEqOutside s8.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x
      (fun hlt => hx (Or.inl hlt))
  obtain ⟨-, -, hPrivValid, propMem, hDef, hSpOut, -, -, -, hMemOut, -, -⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s8 s' hCpiCall
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 152 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
    s8.slot s8.epochStartTimestamp s8.epoch s8.leaderScheduleEpoch s8.unixTimestamp s8.rent
    s8.callerSlotOrigDataLens
  change s8.cpiHandler s8.mem inv = (0, propMem) at hDef
  change ∀ a : UInt64, s'.mem a =
    if cpiAddrWritable s8.mem propMem inv a (cpiModeOf s8 inv) then propMem a else s8.mem a at hMemOut
  rw [hHand8] at hDef
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    show memReadU64 s8.mem buf = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 buf = s7.readU64 buf).trans k0
  have hInvMPtr : inv.metasPtr = buf + 40 := by
    show memReadU64 s8.mem (buf + 8) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 8) = s7.readU64 (buf + 8)).trans k8
  have hInvMLen : inv.metasLen = 1 := by
    show memReadU64 s8.mem (buf + 16) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 16) = s7.readU64 (buf + 16)).trans k16
  have hInvDP : inv.dataPtr = buf + 112 := by
    show memReadU64 s8.mem (buf + 24) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 24) = s7.readU64 (buf + 24)).trans k24
  have hInvDL : inv.dataLen = 36 := by
    show memReadU64 s8.mem (buf + 32) = _
    rw [memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 32) = s7.readU64 (buf + 32)).trans k32
  have hOp1 : memReadU32 s8.mem (buf + 112) = 1 := by
    rw [memReadU32_eq_readU32]
    have h3 : s₃.readU32 (buf + 112) = 1 := by
      subst hs₃
      exact readU32_writeU32_same s₂ (buf + 112) 1
    have h4o : s₄.readU32 (buf + 112) = s₃.readU32 (buf + 112) := by svm_frame_close
    exact ((by svm_frame_close : s8.readU32 (buf + 112) = s₄.readU32 (buf + 112)).trans h4o).trans h3
  have hOrig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (.of_inAccMem ⟨hPoolLo, by omega⟩)
    fun x hx => (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x
      (Nat.not_lt.mpr hx)
  have hInf := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close) hOrig (n := 0) rfl
  have hInvInfos : inv.infos = [expectedCpiInfo s (buf + 56) pool] := by
    show decodeCpiInfos s8.mem (buf + 56) 1 = [expectedCpiInfo s (buf + 56) pool]
    exact hInf
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    rw [hInvMPtr]
    intro h0
    have := congrArg UInt64.toNat h0
    svm_frame_arith
  have hMeta0 : memReadU64 s8.mem inv.metasPtr = AccountView.keyPtr pool := by
    rw [hInvMPtr, memReadU64_eq_readU64]
    exact (by svm_frame_close : s8.readU64 (buf + 40) = s5.readU64 (buf + 40)).trans m5k
  have hInvRes : resolveDefaultCpiInfos s8.mem inv = some [expectedCpiInfo s (buf + 56) pool] :=
    resolveDefaultCpiInfos_metas1 s8.mem inv _ [] hInvInfos hInvMLen hMPtrNe0
      (by
        rw [hMeta0]
        exact memEq32_self s8.mem (AccountView.keyPtr pool))
  have hProgSys : isSystemProgInv s8.mem inv := by
    rw [isSystemProgInv_iff_readPubkey s8 inv, hInvProg]
    have hKP : readPubkey s8 (AccountView.keyPtr sysProg) = readPubkey s (AccountView.keyPtr sysProg) := by
      svm_frame_close
    exact hKP.trans hSysId
  have hDataOwn : readPubkey s8 (buf + 112 + 4) = readPubkey s newOwn := by
    have hEq4 : readPubkey s₄ (buf + 112 + 4) = readPubkey s₃ newOwn := by
      rw [h4eq]
      exact readPubkey_writePubkey_same s₃ (buf + 112 + 4) (readPubkey s₃ newOwn) (by svm_frame_arith)
    have h3s : readPubkey s₃ newOwn = readPubkey s newOwn := by svm_frame_close
    exact ((by svm_frame_close : readPubkey s8 (buf + 112 + 4) = readPubkey s₄ (buf + 112 + 4)).trans hEq4).trans h3s
  rcases defaultCpiHandler_systemAssign_exact_ok s8.mem propMem inv _ [] hProgSys
      (by
        rw [hInvDL]
        decide) (by
          rw [hInvDP]
          exact hOp1) hInvRes hDef with
    ⟨hSame, hPropEq⟩ | ⟨_, hCalleeWr, hOwnZero, _, hFrOwn⟩
  · have hMemEq : MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr pool) 32 x) := by
      intro x hx
      rw [hMemOut x, hPropEq]
      simp [hMemPre x (fun h => hx (Or.imp_right False.elim h))]
    have hOwnEq : readPubkey s' (AccountView.ownerPtr pool) = readPubkey s newOwn := by
      have hS8Own : readPubkey s8 (AccountView.ownerPtr pool) = readPubkey s8 (buf + 112 + 4) := by
        rw [hInvDP] at hSame
        exact (memEq32_iff_readPubkey s8 (AccountView.ownerPtr pool) (buf + 112 + 4)).mp hSame
      have hOut8 : readPubkey s' (AccountView.ownerPtr pool) = readPubkey s8 (AccountView.ownerPtr pool) := by
        apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
        intro x _
        rw [hMemOut x, hPropEq]
        simp
      exact (hOut8.trans hS8Own).trans hDataOwn
    exact ⟨hSpOut.trans hSp8, hOwnEq, hMemEq⟩
  · have hFr := hFrOwn (by
    dsimp only [expectedCpiInfo]
    svm_frame_arith)
    have hMem : MemStackOr s s' (fun x => inSpanNat (AccountView.ownerPtr pool) 32 x) := by
      intro x hx
      have hPreX : s8.mem x = s.mem x := hMemPre x (fun h => hx (Or.imp_right False.elim h))
      rw [hMemOut x]
      split
      · exact (hFr x (fun hp => hx (Or.inr hp))).trans hPreX
      · exact hPreX
    have hPropOwn : readPubkey { s8 with mem := propMem } (AccountView.ownerPtr pool) = readPubkey s newOwn := by
      have hSysB : ((memReadU64 s8.mem inv.progKeyPtr ||| memReadU64 s8.mem (inv.progKeyPtr + 8) |||
          memReadU64 s8.mem (inv.progKeyPtr + 16) ||| memReadU64 s8.mem (inv.progKeyPtr + 24)) == 0) = true := hProgSys
      unfold defaultCpiHandler at hDef
      simp only [hSysB, hInvDL, hInvDP, hOp1, hInvRes, Bool.false_eq_true, ↓reduceIte,
        show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
        show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
        show ((1 : UInt32) == 1) = true by decide] at hDef
      split at hDef
      · next hEq =>
        cases hDef
        have hS8Own : readPubkey s8 (AccountView.ownerPtr pool) = readPubkey s8 (buf + 112 + 4) :=
          (memEq32_iff_readPubkey s8 (AccountView.ownerPtr pool) (buf + 112 + 4)).mp hEq
        exact hS8Own.trans hDataOwn
      · split at hDef
        · cases hDef
        · cases hDef
          exact (readPubkey_memCopyBytes s8 (AccountView.ownerPtr pool) (buf + 112 + 4)
            (by svm_frame_arith) (by svm_frame_arith)).trans hDataOwn
    have hList : decodeCpiMetas s8.mem inv.metasPtr inv.metasLen.toNat =
        [expectedCpiMeta pool 1 1] := by
      rw [hInvMPtr, hInvMLen, show (1 : UInt64).toNat = 1 from rfl]
      exact CpiInvokeAuto.metaCons (u := s8) h5 (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
    have hWrInfo : cpiMetaAllowsWrite s8.mem inv (expectedCpiInfo s (buf + 56) pool) = true :=
      cpiMetaAllowsWrite_of_one hCalleeWr hList (memEq32_self _ _)
    have hOwned : memEq32 s8.mem (expectedCpiInfo s (buf + 56) pool).ownerPtr inv.progKeyPtr = true :=
      memEq32_of_both_zero (s := s8) hOwnZero hProgSys
    have hInMem : ∀ x, inSpan (AccountView.ownerPtr pool) 32 x → s'.mem x = propMem x := by
      intro x hx
      rw [hMemOut x]
      have hSub : x - AccountView.ownerPtr pool < 32 := by
        unfold inSpan at hx
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.1)]
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega
      have hAct : expectedCpiInfo s (buf + 56) pool ∈ cpiActiveInfos s8.mem inv :=
        mem_cpiActiveInfos_of_writable_head s8.mem inv _ [] hInvInfos hPrivValid hWrInfo
      have hAny : cpiAddrWritable s8.mem propMem inv x (cpiModeOf s8 inv) = true := by
        unfold cpiAddrWritable
        refine List.any_eq_true.mpr ⟨expectedCpiInfo s (buf + 56) pool, hAct, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        rw [hWrInfo]
        dsimp only [CpiWriteWindow.contains]
        rw [hOwned]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and,
          expectedCpiInfo, decide_eq_true hSub, Bool.or_true]
      rw [hAny]
      rfl
    have hOwnEq : readPubkey s' (AccountView.ownerPtr pool) = readPubkey s newOwn :=
      (readPubkey_eq_of_memEqRange (s1 := s') (s2 := { s8 with mem := propMem })
        (by svm_frame_arith) hInMem).trans hPropOwn
    exact ⟨hSpOut.trans hSp8, hOwnEq, hMem⟩

private theorem initPool_tail_effect {pool percProg dex mkt quoteMint : AccountView}
    {bump poolKind : UInt8} {cooldown delay marketId : UInt64} {s s' : SvmState}
    (hPool : WireAuto.CpiBufAuto.inAccMem pool 256)
    (hPerc : WireAuto.CpiBufAuto.inAccMem percProg 88)
    (hDex : WireAuto.CpiBufAuto.inAccMem dex 88)
    (hMkt : WireAuto.CpiBufAuto.inAccMem mkt 88)
    (hQm : WireAuto.CpiBufAuto.inAccMem quoteMint 88)
    (hD1 : spansDisjoint (AccountView.dataPtr pool) 168 (AccountView.keyPtr percProg) 32)
    (hD2 : spansDisjoint (AccountView.dataPtr pool) 168 (AccountView.keyPtr dex) 32)
    (hD3 : spansDisjoint (AccountView.dataPtr pool) 168 (AccountView.keyPtr mkt) 32)
    (hD4 : spansDisjoint (AccountView.dataPtr pool) 168 (AccountView.keyPtr quoteMint) 32)
    (hTail :
      (do
        let pData := AccountView.dataPtr pool
        CPI.zeroWords pData 0 (InsPoolOff.size >>> 3)
        storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
        storeU8 pData InsPoolOff.bump bump
        storeU8 pData InsPoolOff.poolKind poolKind
        storeU64 pData InsPoolOff.cooldownSlots cooldown
        storeU64 pData InsPoolOff.totalShares 0
        storeU64 pData InsPoolOff.withdrawDelaySlots delay
        storeU64 pData InsPoolOff.marketId marketId
        pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
        pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr dex)
        pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr mkt)
        pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr quoteMint)
        log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0) s = .ok () s') :
    let pData := AccountView.dataPtr pool
    MemStackOr s s' (inSpanNat pData InsPoolOff.size.toNat) ∧
    s'.readU32 (pData + 0) = MAGIC_INS_POOL ∧
    s'.readU8 (pData + 4) = bump ∧
    s'.readU8 (pData + 5) = poolKind ∧
    s'.readU64 (pData + 8) = cooldown ∧
    s'.readU64 (pData + 16) = 0 ∧
    readPubkey s' (pData + 24) = accKey s percProg ∧
    readPubkey s' (pData + 56) = accKey s dex ∧
    readPubkey s' (pData + 88) = accKey s mkt ∧
    readPubkey s' (pData + 120) = accKey s quoteMint ∧
    s'.readU64 (pData + 152) = delay ∧
    s'.readU64 (pData + 160) = marketId := by
  have hPoolLo : STACK_MEM_HI.toNat ≤ pool.toNat := hPool.1
  have hPoolHi : pool.toNat + 256 < 2 ^ 64 := hPool.2
  have hPercLo : STACK_MEM_HI.toNat ≤ percProg.toNat := hPerc.1
  have hPercHi : percProg.toNat + 88 < 2 ^ 64 := hPerc.2
  have hDexLo : STACK_MEM_HI.toNat ≤ dex.toNat := hDex.1
  have hDexHi : dex.toNat + 88 < 2 ^ 64 := hDex.2
  have hMktLo : STACK_MEM_HI.toNat ≤ mkt.toNat := hMkt.1
  have hMktHi : mkt.toNat + 88 < 2 ^ 64 := hMkt.2
  have hQmLo : STACK_MEM_HI.toNat ≤ quoteMint.toNat := hQm.1
  have hQmHi : quoteMint.toNat + 88 < 2 ^ 64 := hQm.2
  obtain ⟨⟨⟩, sZ, hZ, hRest⟩ := (bind_ok_iff ..).mp hTail
  have hZMem : MemStackOr s sZ (inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat) := by
    have hz := PeelFrameAuto.zeroWords_memStackOr
      (base := AccountView.dataPtr pool) (off := 0) (nWords := InsPoolOff.size >>> 3)
      (by svm_frame_arith) (by decide) hZ
    simpa only [u64_add_0, show (InsPoolOff.size >>> 3).toNat * 8 = InsPoolOff.size.toNat by decide] using hz
  obtain ⟨⟨⟩, s1, hs1', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s2, hs2', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s3, hs3', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s4, hs4', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s5, hs5', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s6, hs6', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, s7, hs7', hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, sC1, hC1, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, sC2, hC2, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, sC3, hC3, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, sC4, hC4, hLog⟩ := (bind_ok_iff ..).mp hRest
  have hs1 : s1 = sZ.writeU32 (AccountView.dataPtr pool + InsPoolOff.magic) MAGIC_INS_POOL := by
    unfold storeU32 rawStoreU32 at hs1'
    cases hs1'
    rfl
  have hs2 : s2 = s1.writeU8 (AccountView.dataPtr pool + InsPoolOff.bump) bump := by
    unfold storeU8 rawStoreU8 at hs2'
    cases hs2'
    rfl
  have hs3 : s3 = s2.writeU8 (AccountView.dataPtr pool + InsPoolOff.poolKind) poolKind := by
    unfold storeU8 rawStoreU8 at hs3'
    cases hs3'
    rfl
  have hs4 : s4 = s3.writeU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) cooldown := by
    unfold storeU64 rawStoreU64 at hs4'
    cases hs4'
    rfl
  have hs5 : s5 = s4.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) 0 := by
    unfold storeU64 rawStoreU64 at hs5'
    cases hs5'
    rfl
  have hs6 : s6 = s5.writeU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) delay := by
    unfold storeU64 rawStoreU64 at hs6'
    cases hs6'
    rfl
  have hs7 : s7 = s6.writeU64 (AccountView.dataPtr pool + InsPoolOff.marketId) marketId := by
    unfold storeU64 rawStoreU64 at hs7'
    cases hs7'
    rfl
  have hLogMem : s'.mem = sC4.mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  have hF7 : memEqOutside s7.mem sZ.mem (inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat) := by
    svm_frame_close
  have hM1 : memEqOutside sC1.mem s7.mem (inSpanNat (AccountView.dataPtr pool + 24) 32) :=
    fun x hx => PeelFrameAuto.pubkeyCopy_preserves_outside (by svm_frame_arith) hC1
      (fun hi => hx (by
        unfold inSpan at hi
        unfold inSpanNat
        have h24 : InsPoolOff.percolatorProg = 24 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [h24] at hi
        omega))
  have hM2 : memEqOutside sC2.mem sC1.mem (inSpanNat (AccountView.dataPtr pool + 56) 32) :=
    fun x hx => PeelFrameAuto.pubkeyCopy_preserves_outside (by svm_frame_arith) hC2
      (fun hi => hx (by
        unfold inSpan at hi
        unfold inSpanNat
        have h56 : InsPoolOff.dex = 56 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [h56] at hi
        omega))
  have hM3 : memEqOutside sC3.mem sC2.mem (inSpanNat (AccountView.dataPtr pool + 88) 32) :=
    fun x hx => PeelFrameAuto.pubkeyCopy_preserves_outside (by svm_frame_arith) hC3
      (fun hi => hx (by
        unfold inSpan at hi
        unfold inSpanNat
        have h88 : InsPoolOff.market = 88 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [h88] at hi
        omega))
  have hM4 : memEqOutside sC4.mem sC3.mem (inSpanNat (AccountView.dataPtr pool + 120) 32) :=
    fun x hx => PeelFrameAuto.pubkeyCopy_preserves_outside (by svm_frame_arith) hC4
      (fun hi => hx (by
        unfold inSpan at hi
        unfold inSpanNat
        have h120 : InsPoolOff.quoteMint = 120 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [h120] at hi
        omega))
  have hMem : MemStackOr s s' (inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat) := by
    intro x hx
    have hOut : ¬ inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat x := fun hi => hx (Or.inr hi)
    rw [hLogMem]
    have h4 : sC4.mem x = sC3.mem x := hM4 x (by
      unfold inSpanNat at hOut ⊢
      svm_frame_arith)
    have h3 : sC3.mem x = sC2.mem x := hM3 x (by
      unfold inSpanNat at hOut ⊢
      svm_frame_arith)
    have h2 : sC2.mem x = sC1.mem x := hM2 x (by
      unfold inSpanNat at hOut ⊢
      svm_frame_arith)
    have h1 : sC1.mem x = s7.mem x := hM1 x (by
      unfold inSpanNat at hOut ⊢
      svm_frame_arith)
    exact h4.trans (h3.trans (h2.trans (h1.trans ((hF7 x hOut).trans (hZMem x hx)))))
  have hNotData : ∀ {a : Ptr}, spansDisjoint (AccountView.dataPtr pool) 168 a 32 →
      ∀ x, inSpan a 32 x → ¬ inSpanNat (AccountView.dataPtr pool) InsPoolOff.size.toNat x := by
    intro a hD x hx
    unfold spansDisjoint at hD
    unfold inSpan at hx
    unfold inSpanNat
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h168u : (168 : UInt64).toNat = 168 := rfl
    omega
  have hK1 : readPubkey s7 (AccountView.keyPtr percProg) = accKey s percProg := by
    apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
    intro x hx
    have hDis := hNotData hD1 x hx
    exact (hF7 x hDis).trans (hZMem x (fun h => h.elim (by
      unfold inSpan at hx
      svm_frame_arith) hDis))
  have hK2 : readPubkey sC1 (AccountView.keyPtr dex) = accKey s dex := by
    apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
    intro x hx
    have hDis := hNotData hD2 x hx
    have h1 : sC1.mem x = s7.mem x := hM1 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    exact h1.trans ((hF7 x hDis).trans (hZMem x (fun h => h.elim (by
      unfold inSpan at hx
      svm_frame_arith) hDis)))
  have hK3 : readPubkey sC2 (AccountView.keyPtr mkt) = accKey s mkt := by
    apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
    intro x hx
    have hDis := hNotData hD3 x hx
    have h2 : sC2.mem x = sC1.mem x := hM2 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    have h1 : sC1.mem x = s7.mem x := hM1 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    exact h2.trans (h1.trans ((hF7 x hDis).trans (hZMem x (fun h => h.elim (by
      unfold inSpan at hx
      svm_frame_arith) hDis))))
  have hK4 : readPubkey sC3 (AccountView.keyPtr quoteMint) = accKey s quoteMint := by
    apply readPubkey_eq_of_memEqRange (by svm_frame_arith)
    intro x hx
    have hDis := hNotData hD4 x hx
    have h3 : sC3.mem x = sC2.mem x := hM3 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    have h2 : sC2.mem x = sC1.mem x := hM2 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    have h1 : sC1.mem x = s7.mem x := hM1 x (by
      unfold inSpanNat at hDis ⊢
      svm_frame_arith)
    exact h3.trans (h2.trans (h1.trans ((hF7 x hDis).trans
      (hZMem x (fun h => h.elim (by
        unfold inSpan at hx
        svm_frame_arith) hDis)))))
  have hEq1 : sC1 = writePubkey s7 (AccountView.dataPtr pool + 24)
      (readPubkey s7 (AccountView.keyPtr percProg)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by
      unfold spansDisjoint at hD1 ⊢
      svm_frame_arith)
      (by svm_frame_arith) (by svm_frame_arith)).mp hC1
  have hEq2 : sC2 = writePubkey sC1 (AccountView.dataPtr pool + 56)
      (readPubkey sC1 (AccountView.keyPtr dex)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by
      unfold spansDisjoint at hD2 ⊢
      svm_frame_arith)
      (by svm_frame_arith) (by svm_frame_arith)).mp hC2
  have hEq3 : sC3 = writePubkey sC2 (AccountView.dataPtr pool + 88)
      (readPubkey sC2 (AccountView.keyPtr mkt)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by
      unfold spansDisjoint at hD3 ⊢
      svm_frame_arith)
      (by svm_frame_arith) (by svm_frame_arith)).mp hC3
  have hEq4 : sC4 = writePubkey sC3 (AccountView.dataPtr pool + 120)
      (readPubkey sC3 (AccountView.keyPtr quoteMint)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by
      unfold spansDisjoint at hD4 ⊢
      svm_frame_arith)
      (by svm_frame_arith) (by svm_frame_arith)).mp hC4
  have hAfter7 : ∀ x, ¬ inSpanNat (AccountView.dataPtr pool + 24) 128 x → s'.mem x = s7.mem x := by
    intro x hx
    rw [hLogMem]
    have h4 : sC4.mem x = sC3.mem x := hM4 x (by
      unfold inSpanNat at hx ⊢
      svm_frame_arith)
    have h3 : sC3.mem x = sC2.mem x := hM3 x (by
      unfold inSpanNat at hx ⊢
      svm_frame_arith)
    have h2 : sC2.mem x = sC1.mem x := hM2 x (by
      unfold inSpanNat at hx ⊢
      svm_frame_arith)
    have h1 : sC1.mem x = s7.mem x := hM1 x (by
      unfold inSpanNat at hx ⊢
      svm_frame_arith)
    exact h4.trans (h3.trans (h2.trans h1))
  refine ⟨hMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : s'.readU32 (AccountView.dataPtr pool + 0) = s7.readU32 (AccountView.dataPtr pool + 0) :=
      readU32_eq_of_memEqRange (by svm_frame_arith)
        (fun x hx => hAfter7 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith))
    exact h0.trans ((by svm_frame_close : s7.readU32 (AccountView.dataPtr pool + 0) = s1.readU32 _).trans
      (by
        rw [hs1]
        exact readU32_writeU32_same sZ _ _))
  · have h0 : s'.readU8 (AccountView.dataPtr pool + 4) = s7.readU8 (AccountView.dataPtr pool + 4) :=
      hAfter7 _ (by
        unfold inSpanNat
        svm_frame_arith)
    exact h0.trans ((by svm_frame_close : s7.readU8 (AccountView.dataPtr pool + 4) = s2.readU8 _).trans
      (by
        rw [hs2]
        simp [SvmState.readU8, SvmState.writeU8, InsPoolOff.bump]))
  · have h0 : s'.readU8 (AccountView.dataPtr pool + 5) = s7.readU8 (AccountView.dataPtr pool + 5) :=
      hAfter7 _ (by
        unfold inSpanNat
        svm_frame_arith)
    exact h0.trans ((by svm_frame_close : s7.readU8 (AccountView.dataPtr pool + 5) = s3.readU8 _).trans
      (by
        rw [hs3]
        simp [SvmState.readU8, SvmState.writeU8, InsPoolOff.poolKind]))
  · have h0 : s'.readU64 (AccountView.dataPtr pool + 8) = s7.readU64 (AccountView.dataPtr pool + 8) :=
      readU64_eq_of_memEqRange (by svm_frame_arith)
        (fun x hx => hAfter7 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith))
    exact h0.trans ((by svm_frame_close : s7.readU64 (AccountView.dataPtr pool + 8) = s4.readU64 _).trans
      (by
        rw [hs4]
        exact SvmState.readU64_writeU64_same s3 _ _))
  · have h0 : s'.readU64 (AccountView.dataPtr pool + 16) = s7.readU64 (AccountView.dataPtr pool + 16) :=
      readU64_eq_of_memEqRange (by svm_frame_arith)
        (fun x hx => hAfter7 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith))
    exact h0.trans ((by svm_frame_close : s7.readU64 (AccountView.dataPtr pool + 16) = s5.readU64 _).trans
      (by
        rw [hs5]
        exact SvmState.readU64_writeU64_same s4 _ _))
  · have h0 : readPubkey s' (AccountView.dataPtr pool + 24) = readPubkey sC1 (AccountView.dataPtr pool + 24) :=
      readPubkey_eq_of_memEqRange (by svm_frame_arith) fun x hx => by
        rw [hLogMem]
        have h4 : sC4.mem x = sC3.mem x := hM4 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
        have h3 : sC3.mem x = sC2.mem x := hM3 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
        have h2 : sC2.mem x = sC1.mem x := hM2 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
        exact h4.trans (h3.trans h2)
    exact (h0.trans (by
      rw [hEq1]
      exact readPubkey_writePubkey_same s7 _ _ (by svm_frame_arith))).trans hK1
  · have h0 : readPubkey s' (AccountView.dataPtr pool + 56) = readPubkey sC2 (AccountView.dataPtr pool + 56) :=
      readPubkey_eq_of_memEqRange (by svm_frame_arith) fun x hx => by
        rw [hLogMem]
        have h4 : sC4.mem x = sC3.mem x := hM4 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
        have h3 : sC3.mem x = sC2.mem x := hM3 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
        exact h4.trans h3
    exact (h0.trans (by
      rw [hEq2]
      exact readPubkey_writePubkey_same sC1 _ _ (by svm_frame_arith))).trans hK2
  · have h0 : readPubkey s' (AccountView.dataPtr pool + 88) = readPubkey sC3 (AccountView.dataPtr pool + 88) :=
      readPubkey_eq_of_memEqRange (by svm_frame_arith) fun x hx => by
        rw [hLogMem]
        exact hM4 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith)
    exact (h0.trans (by
      rw [hEq3]
      exact readPubkey_writePubkey_same sC2 _ _ (by svm_frame_arith))).trans hK3
  · have h0 : readPubkey s' (AccountView.dataPtr pool + 120) = readPubkey sC4 (AccountView.dataPtr pool + 120) :=
      readPubkey_eq_of_memEqRange (by svm_frame_arith) (fun x _ => congrFun hLogMem x)
    exact (h0.trans (by
      rw [hEq4]
      exact readPubkey_writePubkey_same sC3 _ _ (by svm_frame_arith))).trans hK4
  · have h0 : s'.readU64 (AccountView.dataPtr pool + 152) = s7.readU64 (AccountView.dataPtr pool + 152) :=
      readU64_eq_of_memEqRange (by svm_frame_arith)
        (fun x hx => hAfter7 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith))
    exact h0.trans ((by svm_frame_close : s7.readU64 (AccountView.dataPtr pool + 152) = s6.readU64 _).trans
      (by
        rw [hs6]
        exact SvmState.readU64_writeU64_same s5 _ _))
  · have h0 : s'.readU64 (AccountView.dataPtr pool + 160) = s7.readU64 (AccountView.dataPtr pool + 160) :=
      readU64_eq_of_memEqRange (by svm_frame_arith)
        (fun x hx => hAfter7 x (by
          unfold inSpan at hx
          unfold inSpanNat
          svm_frame_arith))
    exact h0.trans (by
      rw [hs7]
      exact SvmState.readU64_writeU64_same s6 _ _)

private theorem sysInvokeSignedC_privs {ip ap al sp sl rc : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ip ap al sp sl s = .ok rc s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  cases h1 : (ip == 0 || al != 0 && ap == 0 || decide (al > 255))
  · rw [h1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    generalize hInv : decodeCpiInvocation s.mem ip ap al sp sl s.callerProgramId s.txDataAllocated
      s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens = inv at h
    cases h2 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv)
    · rw [h2] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (s.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId s.cpiBaselineSlots)
      · rw [h3] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h5 : ((s.cpiHandler s.mem inv).1 != 0)
        · change (if ((s.cpiHandler s.mem inv).1 != 0) = true then _ else _) = SvmStep.ok rc s' at h
          rw [h5] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h6 : (cpiModeOf s inv == CpiWritebackMode.committed &&
              !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv)
          · change (if (cpiModeOf s inv == CpiWritebackMode.committed &&
                !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true then _ else _) =
              SvmStep.ok rc s' at h
            rw [h6] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases h7 : (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv (cpiActiveInfos s.mem inv))
            · change (if (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv
                  (cpiActiveInfos s.mem inv)) = true then _ else _) = SvmStep.ok rc s' at h
              rw [h7] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases h8 : (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                    (cpiActiveInfos s.mem inv) < s.txDataAllocated) ||
                  decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                    (cpiActiveInfos s.mem inv) > MAX_TX_DATA_ALLOC))
              · change (if (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                      (cpiActiveInfos s.mem inv) < s.txDataAllocated) ||
                    decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                      (cpiActiveInfos s.mem inv) > MAX_TX_DATA_ALLOC)) = true then _ else _) =
                  SvmStep.ok rc s' at h
                rw [h8] at h
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                cases h
                exact ⟨rfl, rfl⟩
              · change (if (decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                      (cpiActiveInfos s.mem inv) < s.txDataAllocated) ||
                    decide (s.txDataAllocated + cpiTotalDataIncrease s.mem (s.cpiHandler s.mem inv).2 inv
                      (cpiActiveInfos s.mem inv) > MAX_TX_DATA_ALLOC)) = true then _ else _) =
                  SvmStep.ok rc s' at h
                rw [h8] at h
                simp only [↓reduceIte] at h
                cases h
            · change (if (!cpiDataLensValid s.mem (s.cpiHandler s.mem inv).2 inv
                  (cpiActiveInfos s.mem inv)) = true then _ else _) = SvmStep.ok rc s' at h
              rw [h7] at h
              simp only [↓reduceIte] at h
              cases h
          · change (if (cpiModeOf s inv == CpiWritebackMode.committed &&
                !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true then _ else _) =
              SvmStep.ok rc s' at h
            rw [h6] at h
            simp only [↓reduceIte] at h
            cases h
        · change (if ((s.cpiHandler s.mem inv).1 != 0) = true then _ else _) = SvmStep.ok rc s' at h
          rw [h5] at h
          simp only [↓reduceIte] at h
          cases h
      · rw [h3] at h
        simp only [↓reduceIte] at h
        cases h
    · rw [h2] at h
      simp only [↓reduceIte] at h
      cases h
  · rw [h1] at h
    simp only [↓reduceIte] at h
    cases h

private theorem systemTransfer_privs {sysProg fromAcc toAcc : AccountView} {lamports : UInt64}
    {s s' : SvmState} (h : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold CPI.systemTransfer at h
  obtain ⟨_, sA, hA, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sD0, hD0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sD1, hD1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sM0, hM0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sM1, hM1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sI0, hI0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sI1, hI1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sIx, hIx, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, sPost, hCpi, hReq⟩ := (bind_ok_iff ..).mp h
  have hReqEq : s' = sPost := by
    unfold SolanaM.require at hReq
    split at hReq
    · cases hReq
      rfl
    · cases hReq
  subst hReqEq
  have hP := sysInvokeSignedC_privs hCpi
  have hIxP : sIx.callerSlotPrivileges = sI1.callerSlotPrivileges ∧
      sIx.callerSlotOrigDataLens = sI1.callerSlotOrigDataLens := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at hIx
    simp only [Bind.bind, SolanaM.bind] at hIx
    cases hIx
    exact ⟨rfl, rfl⟩
  have hI1P : sI1.callerSlotPrivileges = sI0.callerSlotPrivileges ∧
      sI1.callerSlotOrigDataLens = sI0.callerSlotOrigDataLens := by
    unfold CPI.writeAccountInfo storeU64 rawStoreU64 storeU8 rawStoreU8 at hI1
    simp only [Bind.bind, SolanaM.bind] at hI1
    cases hI1
    exact ⟨rfl, rfl⟩
  have hI0P : sI0.callerSlotPrivileges = sM1.callerSlotPrivileges ∧
      sI0.callerSlotOrigDataLens = sM1.callerSlotOrigDataLens := by
    unfold CPI.writeAccountInfo storeU64 rawStoreU64 storeU8 rawStoreU8 at hI0
    simp only [Bind.bind, SolanaM.bind] at hI0
    cases hI0
    exact ⟨rfl, rfl⟩
  have hM1P : sM1.callerSlotPrivileges = sM0.callerSlotPrivileges ∧
      sM1.callerSlotOrigDataLens = sM0.callerSlotOrigDataLens := by
    unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at hM1
    simp only [Bind.bind, SolanaM.bind] at hM1
    cases hM1
    exact ⟨rfl, rfl⟩
  have hM0P : sM0.callerSlotPrivileges = sD1.callerSlotPrivileges ∧
      sM0.callerSlotOrigDataLens = sD1.callerSlotOrigDataLens := by
    unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at hM0
    simp only [Bind.bind, SolanaM.bind] at hM0
    cases hM0
    exact ⟨rfl, rfl⟩
  have hD1P : sD1.callerSlotPrivileges = sD0.callerSlotPrivileges ∧
      sD1.callerSlotOrigDataLens = sD0.callerSlotOrigDataLens := by
    unfold storeU64 rawStoreU64 at hD1
    cases hD1
    exact ⟨rfl, rfl⟩
  have hD0P : sD0.callerSlotPrivileges = sA.callerSlotPrivileges ∧
      sD0.callerSlotOrigDataLens = sA.callerSlotOrigDataLens := by
    unfold storeU32 rawStoreU32 at hD0
    cases hD0
    exact ⟨rfl, rfl⟩
  have hAP : sA.callerSlotPrivileges = s.callerSlotPrivileges ∧
      sA.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    unfold stackAlloc rawStackAlloc at hA
    cases hA
    exact ⟨rfl, rfl⟩
  exact ⟨hP.1.trans (hIxP.1.trans (hI1P.1.trans (hI0P.1.trans
      (hM1P.1.trans (hM0P.1.trans (hD1P.1.trans (hD0P.1.trans hAP.1))))))),
    hP.2.trans (hIxP.2.trans (hI1P.2.trans (hI0P.2.trans
      (hM1P.2.trans (hM0P.2.trans (hD1P.2.trans (hD0P.2.trans hAP.2)))))))⟩

private theorem spec_nonDup_stride_ge {spec : SerializedAccSpec} (hnd : spec.isDup = false)
    (hNW : spec.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    88 + spec.dataLen.toNat + ABI.maxPermittedDataIncrease.toNat ≤ spec.stride.toNat := by
  unfold SerializedAccSpec.stride
  rw [hnd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hB := accStride_bounds spec.dataLen hNW
  omega

private theorem accPtr_sep_of_lt {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    {i j : Nat} (hij : i < j) (hj : j < accs.length)
    (hnd : (accs[i]'(by omega)).isDup = false) :
    (accPtr ACC_MEM_LO accs i).toNat + 88 + (accs[i]'(by omega)).dataLen.toNat +
      ABI.maxPermittedDataIncrease.toNat ≤ (accPtr ACC_MEM_LO accs j).toNat := by
  have hi : i < accs.length := by omega
  have hI := hv.accPtr_toNat (k := i) (Nat.le_of_lt hi)
  have hJ := hv.accPtr_toNat (k := j) (Nat.le_of_lt hj)
  have hStep : accOffsetNat accs i + (accs[i]'hi).stride.toNat ≤ accOffsetNat accs j := by
    rw [← accOffsetNat_succ hi]
    exact accOffsetNat_mono (by omega) (Nat.le_of_lt hj)
  have hSlot := hv.slotsValid i hi
  unfold ValidAccSlot at hSlot
  rw [hnd] at hSlot
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
  have hStr := spec_nonDup_stride_ge hnd hSlot.2.2.2.2.2.2.2.2
  omega

private theorem slot0_callerSlotConsistent {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sTop : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (h1 : 1 ≤ ms.length)
    (hNum : ∀ x, inSpanNat ACC_MEM_LO 8 x → sTop.mem x = (serializeTx c ms sg ix pid).mem x)
    (hDup0 : sTop.mem (ACC_MEM_LO + 8) = (serializeTx c ms sg ix pid).mem (ACC_MEM_LO + 8)) :
    AgaveAuto.CallerSlotConsistent sTop (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) false := by
  let s0 := serializeTx c ms sg ix pid
  let specs := txAccSpecs c ms sg
  have hLen : specs.length = ms.length := txAccSpecs_length c ms sg
  have hSpPos : 0 < specs.length := by omega
  have hv := hB.valid_input pid
  have hP0 : accPtr ACC_MEM_LO specs 0 = ACC_MEM_LO + 8 := by
    unfold accPtr
    have hOff : accOffsetNat specs 0 = 0 := by
      cases specs with
      | nil => rfl
      | cons _ _ => rfl
    rw [hOff]
    exact u64_add_0 (ACC_MEM_LO + 8)
  have hNd0 : (specs[0]'hSpPos).isDup = false := by
    have hM : ∃ m rest, ms = m :: rest := by
      cases ms with
      | nil => simp at h1
      | cons m rest => exact ⟨m, rest, rfl⟩
    rcases hM with ⟨m, rest, hms⟩
    simp [specs, txAccSpecs, hms, txAccSpecsAux, findKeyIdx]
  have hSlot0 := hv.slotsValid 0 hSpPos
  unfold ValidAccSlot at hSlot0
  rw [hNd0, hP0] at hSlot0
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat + 128 < 2 ^ 64 := by decide
  have hLenB : specs.length ≤ 255 := by
    have := hB.1
    omega
  have hNumTop : memReadU64 sTop.mem ACC_MEM_LO = UInt64.ofNat specs.length := by
    rw [memReadU64_eq_readU64 sTop]
    have hEq : sTop.readU64 ACC_MEM_LO = s0.readU64 ACC_MEM_LO :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hNum x (by
          unfold inSpan at hx
          unfold inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
    exact hEq.trans hv.numAccsEq
  have hDupTop : sTop.mem (ACC_MEM_LO + 8) = ABI.nonDupMarker := hDup0.trans hSlot0.1
  let cs : CpiCallerSlot :=
    { info :=
        { infoPtr := ACC_MEM_LO + 8 + 64
          keyPtr := ACC_MEM_LO + 8 + ABI.accKeyOffset
          lamportsPtr := ACC_MEM_LO + 8 + ABI.accLamportsOffset
          dataLen := memReadU64 sTop.mem (ACC_MEM_LO + 8 + ABI.accDataLenOffset)
          dataPtr := ACC_MEM_LO + 8 + ABI.accDataOffset
          ownerPtr := ACC_MEM_LO + 8 + ABI.accOwnerOffset
          isSigner := sTop.mem (ACC_MEM_LO + 8 + ABI.accIsSignerOffset) != 0
          isWritable := sTop.mem (ACC_MEM_LO + 8 + ABI.accIsWritableOffset) != 0 }
      isExecutable := sTop.mem (ACC_MEM_LO + 8 + ABI.accIsExecutableOffset) != 0 }
  have hFindMem : ∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = sTop.mem x) →
      (decodeCpiCallerSlots mem sTop.callerSlotOrigDataLens).find?
        (fun c => memEq32 mem c.info.keyPtr (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))) = some cs := by
    intro mem hAgree
    have hReadNum : memReadU64 mem ACC_MEM_LO = UInt64.ofNat specs.length := by
      rw [memReadU64_eq_readU64 { sTop with mem := mem },
        readU64_eq_of_memEqRange (s1 := { sTop with mem := mem }) (s2 := sTop) (by omega)
          (fun x hx => hAgree x (by
            unfold inSpan at hx
            omega)),
        ← memReadU64_eq_readU64 sTop, hNumTop]
    have hReadLen : memReadU64 mem (ACC_MEM_LO + 8 + ABI.accDataLenOffset) =
        memReadU64 sTop.mem (ACC_MEM_LO + 8 + ABI.accDataLenOffset) := by
      rw [memReadU64_eq_readU64 { sTop with mem := mem },
        readU64_eq_of_memEqRange (s1 := { sTop with mem := mem }) (s2 := sTop) (by decide)
          (fun x hx => hAgree x (by
            unfold inSpan at hx
            have : (ACC_MEM_LO + 8 + ABI.accDataLenOffset).toNat = ACC_MEM_LO.toNat + 88 := by decide
            omega)),
        ← memReadU64_eq_readU64 sTop]
    have hDupM : mem (ACC_MEM_LO + 8) = ABI.nonDupMarker :=
      (hAgree (ACC_MEM_LO + 8) (by decide)).trans hDupTop
    have hSigM : mem (ACC_MEM_LO + 8 + ABI.accIsSignerOffset) = sTop.mem (ACC_MEM_LO + 8 + ABI.accIsSignerOffset) :=
      hAgree _ (by decide)
    have hWrtM : mem (ACC_MEM_LO + 8 + ABI.accIsWritableOffset) = sTop.mem (ACC_MEM_LO + 8 + ABI.accIsWritableOffset) :=
      hAgree _ (by decide)
    have hExeM : mem (ACC_MEM_LO + 8 + ABI.accIsExecutableOffset) =
        sTop.mem (ACC_MEM_LO + 8 + ABI.accIsExecutableOffset) :=
      hAgree _ (by decide)
    have hLenNat : (UInt64.ofNat specs.length).toNat = specs.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hNe0 : ((UInt64.ofNat specs.length) == 0) = false := by
      apply beq_false_of_ne
      intro h0
      have := congrArg UInt64.toNat h0
      rw [hLenNat] at this
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    have hLe255 : ¬ ((UInt64.ofNat specs.length) > 255) := by
      intro hgt
      have := UInt64.lt_iff_toNat_lt.mp hgt
      rw [hLenNat] at this
      have : (255 : UInt64).toNat = 255 := rfl
      omega
    unfold decodeCpiCallerSlots
    dsimp only
    rw [hReadNum, hNe0, decide_eq_false hLe255]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hLenNat]
    cases hSp : specs.length with
    | zero => omega
    | succ k' =>
      unfold decodeCpiCallerSlotsLoop
      simp only [hDupM, beq_self_eq_true, ↓reduceIte, hReadLen, hSigM, hWrtM, hExeM]
      show (cs :: decodeCpiCallerSlotsLoop mem _ k' sTop.callerSlotOrigDataLens).find?
        (fun c => memEq32 mem c.info.keyPtr (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))) = some cs
      have hK0 : AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) = ACC_MEM_LO + 8 + ABI.accKeyOffset := by
        rw [hP0]
        rfl
      rw [hK0]
      dsimp only [cs, List.find?]
      simp only [memEq32_self]
  right
  refine ⟨cs, hFindMem sTop.mem (fun _ _ => rfl), rfl, ?_, ?_, hFindMem⟩
  · show ACC_MEM_LO + 8 + ABI.accKeyOffset = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)
    rw [hP0]
    rfl
  · show ACC_MEM_LO + 8 + ABI.accLamportsOffset = accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset
    rw [hP0]

theorem initPoolCreatesBoundPool_proved : InitPoolCreatesBoundPool := by
  intro c pid ms sg ix S hLive hIx hTag hOk
  have hStepEx : ∃ s', InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s' := by
    cases hS : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err _ _ => simp [insOk, Contract.succeeded, hS] at hOk
    | ok u s' =>
      cases u
      exact ⟨s', rfl⟩
  obtain ⟨s', hStep⟩ := hStepEx
  have hD := dispatch_op0_eq S hIx hTag
  rw [hD] at hStep
  obtain ⟨h7, sTop, sAlloc, sAssign, h18, hPaySig, hPoolNoSig, hSysKey, hKind, hCd, hDelay, hRent,
    hPoolOwn, hPoolLen, hMktOwn, hMktLen, hMktMag, hMktDex, hMktAuth, hDexOwn, hDexLen, hDexMag, hDexMint,
    hTop, hAlloc, hAssign, hTail⟩ := initPool_peel_prefix S hStep
  rcases ms with _ | ⟨pool, _ | ⟨payer, _ | ⟨mkt, _ | ⟨dex, _ | ⟨quoteMint, _ | ⟨percProg, _ | ⟨sysProg, rest⟩⟩⟩⟩⟩⟩⟩
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  · simp at h7
  let ms := pool :: payer :: mkt :: dex :: quoteMint :: percProg :: sysProg :: rest
  have h7 : 7 ≤ ms.length := by
    show 7 ≤ rest.length + 7
    omega
  let b := S.slots
  let s0 := serializeTx c ms sg ix pid
  let bump := byteArrayRead ix 1
  let cooldown := byteArrayReadU64 ix 2
  let rent := byteArrayReadU64 ix 10
  let delay := if 26 ≤ ix.size then byteArrayReadU64 ix 18 else 0
  let poolKind := if 27 ≤ ix.size then byteArrayRead ix 26 else 0
  let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
  let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
  have hv := S.bounds.valid_input pid
  have hLenSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlotPtrEq : ∀ j, b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j := fun _ => rfl
  have hNdOf : ∀ j (hj : j < ms.length),
      ((txAccSpecs c ms sg)[j]'(hLenSpecs.symm ▸ hj)).isDup = false := by
    intro j hj
    have hMk := (S.facts j hj).marker
    have hSl := hv.slotsValid j (hLenSpecs.symm ▸ hj)
    unfold ValidAccSlot at hSl
    cases hD : ((txAccSpecs c ms sg)[j]'(hLenSpecs.symm ▸ hj)).isDup with
    | false => rfl
    | true =>
      rw [hD] at hSl
      simp only [↓reduceIte] at hSl
      exact absurd (hSl.1.symm.trans hMk) hSl.2
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f2 := S.facts 2 (by omega)
  have f3 := S.facts 3 (by omega)
  have f4 := S.facts 4 (by omega)
  have f5 := S.facts 5 (by omega)
  have f6 := S.facts 6 (by omega)
  have hSlotLo : ∀ j (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := by
    intro j hj
    have hPj := hv.accPtr_toNat (k := j) (by
      rw [hLenSpecs]
      omega)
    rw [hSlotPtrEq j, hPj]
    omega
  have hSlot0Lo : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := hSlotLo 0 (by omega)
  have hSlot1Lo : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hSlotLo 1 (by omega)
  have hSlot6Lo : ACC_MEM_LO.toNat ≤ (b.slotPtr 6).toNat := hSlotLo 6 (by omega)
  have hSlotIn88 : ∀ j (hj : j < ms.length),
      (((txAccSpecs c ms sg)[j]'(hLenSpecs.symm ▸ hj)).isDup = false) →
      WireAuto.CpiBufAuto.inAccMem (b.slotPtr j) 88 := by
    intro j hj hnd
    have hLo := hSlotLo j hj
    have hI := (serializeTx_slot_info c ms sg ix pid S.bounds hj hnd).2.1
    change (b.slotPtr j).toNat + 88 + (c.acctOrEmpty (ms[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI
    exact ⟨Nat.le_trans hStkAcc hLo, by omega⟩
  have hPoolIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 0) 256 := by
    have hI := (serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by omega) (hNdOf 0 (by omega))).2.1
    change (b.slotPtr 0).toNat + 88 + (c.acctOrEmpty pool.key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨Nat.le_trans hStkAcc hSlot0Lo, by omega⟩
  have hSysIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 6) 88 := hSlotIn88 6 (by omega) (hNdOf 6 (by omega))
  have hPayerIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 1) 88 := hSlotIn88 1 (by omega) (hNdOf 1 (by omega))
  have hMktIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 2) 88 := hSlotIn88 2 (by omega) (hNdOf 2 (by omega))
  have hDexIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 3) 88 := hSlotIn88 3 (by omega) (hNdOf 3 (by omega))
  have hQmIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 4) 88 := hSlotIn88 4 (by omega) (hNdOf 4 (by omega))
  have hPercIn : WireAuto.CpiBufAuto.inAccMem (b.slotPtr 5) 88 := hSlotIn88 5 (by omega) (hNdOf 5 (by omega))
  have hSep0 : ∀ j (hj : 1 ≤ j) (hjLen : j < ms.length),
      (b.slotPtr 0).toNat + 88 + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j).toNat := by
    intro j hj hjLen
    have hS := accPtr_sep_of_lt hv (i := 0) (j := j) (by omega) (by
      rw [hLenSpecs]
      omega) (hNdOf 0 (by omega))
    rw [← hSlotPtrEq 0, ← hSlotPtrEq j] at hS
    omega
  have hSep1 : ∀ j (hj : 2 ≤ j) (hjLen : j < ms.length),
      (b.slotPtr 1).toNat + 88 ≤ (b.slotPtr j).toNat := by
    intro j hj hjLen
    have hS := accPtr_sep_of_lt hv (i := 1) (j := j) (by omega) (by
      rw [hLenSpecs]
      omega) (hNdOf 1 (by omega))
    rw [← hSlotPtrEq 1, ← hSlotPtrEq j] at hS
    omega
  have hIxLt : ix.size < 2 ^ 64 := by
    have := S.bounds.2.2
    omega
  have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have hAfterNat : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    have := hv.accPtr_toNat (k := (txAccSpecs c ms sg).length) (Nat.le_refl _)
    simpa [totalAccsBytes] using this
  have hIxPtrNat : (TxBuilderAuto.ixSlice b).ptr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    have hIxPtr : (TxBuilderAuto.ixSlice b).ptr = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 := rfl
    have hNoW := hv.noWrap
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 +
      (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at hNoW
    rw [hIxLen] at hNoW
    rw [hIxPtr, u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega), hAfterNat]
    rfl
  have hIxPtrLo : STACK_MEM_HI.toNat ≤ (TxBuilderAuto.ixSlice b).ptr.toNat ∧
      (TxBuilderAuto.ixSlice b).ptr.toNat + ix.size < 2 ^ 64 := by
    have hNoW := hv.noWrap
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 +
      (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at hNoW
    rw [hIxLen] at hNoW
    exact ⟨by omega, by omega⟩
  have hProgIdNat : b.progIdPtr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
    have hNoW := hv.noWrap
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 +
      (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at hNoW
    rw [hIxLen] at hNoW
    have hEq : b.progIdPtr = (TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat ix.size := rfl
    rw [hEq, u64_add_toNat_noWrap (by
      rw [hIxLen]
      omega), hIxPtrNat, hIxLen]
  have hProgIdIn : WireAuto.CpiBufAuto.inAccMem b.progIdPtr 32 := by
    have hNoW := hv.noWrap
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 +
      (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at hNoW
    rw [hIxLen] at hNoW
    exact ⟨by omega, by omega⟩
  have hCdIn : WireAuto.CpiBufAuto.inAccMem ((TxBuilderAuto.ixSlice b).ptr + 2) 8 := by
    have h2 : ((TxBuilderAuto.ixSlice b).ptr + 2).toNat = (TxBuilderAuto.ixSlice b).ptr.toNat + 2 :=
      u64_add_toNat_noWrap (by
        have : (2 : UInt64).toNat = 2 := rfl
        omega)
    exact ⟨by omega, by omega⟩
  have hMkIn : WireAuto.CpiBufAuto.inAccMem (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    have hK := keyPtr_toNat_of_lt (a := b.slotPtr 2) (by
      have := hMktIn.2
      omega)
    exact ⟨by
      have := hMktIn.1
      omega, by
        have := hMktIn.2
        omega⟩
  have hSep0_1 := hSep0 1 (by decide) (by omega)
  have hMax10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPoolPayerNe : pool.key ≠ payer.key := fun h => hPoolNoSig (h ▸ hPaySig)
  have hTopPost :
      sTop.stackSp.toNat ≥ STACK_MEM_HI.toNat - 200 ∧
      sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      sTop.cpiHandler = defaultCpiHandler ∧
      sTop.callerProgramId = pubkeyToBytes pid ∧
      sTop.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sTop.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      rent ≤ sTop.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ∧
      MemStackOr s0 sTop (fun x =>
        inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x) := by
    have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
    have hHand0 : s0.cpiHandler = defaultCpiHandler := rfl
    have hCid0 : s0.callerProgramId = pubkeyToBytes pid := rfl
    change (if s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) < rent then
        CPI.systemTransfer (b.slotPtr 6) (b.slotPtr 1) (b.slotPtr 0)
          (rent - s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset))
      else pure ()) s0 = .ok () sTop at hTop
    by_cases hLt : s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) < rent
    · rw [ite_eq_left hLt] at hTop
      have hDisj01 : spansDisjoint (b.slotPtr 1 + ABI.accLamportsOffset) 8 (b.slotPtr 0 + ABI.accLamportsOffset) 8 := by
        unfold spansDisjoint
        have hP0L : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (by
            have : ABI.accLamportsOffset.toNat = 72 := rfl
            have := hPoolIn.2
            omega)
        have hP1L : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
          u64_add_toNat_noWrap (by
            have : ABI.accLamportsOffset.toNat = 72 := rfl
            have := hPayerIn.2
            omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        right
        omega
      have hDist : accKey s0 (b.slotPtr 1) ≠ accKey s0 (b.slotPtr 0) := by
        have hk1 : accKey s0 (b.slotPtr 1) = payer.key := f1.key
        have hk0 : accKey s0 (b.slotPtr 0) = pool.key := f0.key
        rw [hk1, hk0]
        exact Ne.symm hPoolPayerNe
      have hSysId0 : accKey s0 (b.slotPtr 6) = systemProgId := by
        have hk6 : accKey s0 (b.slotPtr 6) = sysProg.key := f6.key
        rw [hk6]
        exact hSysKey
      obtain ⟨hSpT, hHandT, hCidT, -, -, -, -, -, -, -, hToLam, hMemT, -⟩ :=
        systemTransfer_ok (defaultCpi_policy pid) hHand0
          (by
            rw [hSp0]
            decide) (by
              rw [hSp0]
              decide)
          hSlot6Lo (by
            have := hSysIn.2
            omega) hSysId0
          hSlot1Lo (by
            have := hPayerIn.2
            omega)
          hSlot0Lo (by
            have := hPoolIn.2
            omega) hDisj01 hDist hTop
      have hPrivT := systemTransfer_privs hTop
      have hRentEq : s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) +
          (rent - s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)) = rent := by
        apply UInt64.toNat_inj.mp
        have hLtN := UInt64.lt_iff_toNat_lt.mp hLt
        rw [u64_add_toNat_noWrap, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        · omega
        · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
          have : rent.toNat < 2 ^ 64 := rent.toNat_lt
          omega
      have hSpSub : (STACK_MEM_HI - 200).toNat = STACK_MEM_HI.toNat - 200 := by decide
      refine ⟨by
        rw [hSpT, hSp0, hSpSub]
        exact Nat.le_refl _, by
          rw [hSpT, hSp0, hSpSub]
          omega,
        hHandT.trans hHand0, hCidT.trans hCid0, hPrivT.1, hPrivT.2, ?_, hMemT⟩
      rw [hToLam, hRentEq]
      exact UInt64.le_refl rent
    · rw [ite_eq_right hLt] at hTop
      have hEq : sTop = s0 := ((pure_ok_iff ..).mp hTop).2
      subst hEq
      have hGe : rent ≤ s0.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := UInt64.not_lt.mp hLt
      exact ⟨by
        rw [hSp0]
        omega, by
          rw [hSp0]
          omega, hHand0, hCid0, rfl, rfl, hGe,
        fun _ _ => rfl⟩
  obtain ⟨hSpTopLo, hSpTopHi, hHandTop, hCidTop, hPrivTop, hOrigTop, hLamTop, hMemTop⟩ := hTopPost
  have hNotLamSpan : ∀ (a : Ptr) (n : Nat),
      STACK_MEM_HI.toNat ≤ a.toNat →
      (a.toNat + n ≤ (b.slotPtr 0).toNat + 72 ∨ (b.slotPtr 0).toNat + 80 ≤ a.toNat) →
      (a.toNat + n ≤ (b.slotPtr 1).toNat + 72 ∨ (b.slotPtr 1).toNat + 80 ≤ a.toNat) →
      ∀ x, inSpanNat a n x → sTop.mem x = s0.mem x := by
    intro a n hLo hD0 hD1 x hx
    apply hMemTop x
    have hP0L : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        have := hPoolIn.2
        omega)
    have hP1L : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        have := hPayerIn.2
        omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpanNat at hx
    rintro (hStk | hIn1 | hIn0)
    · omega
    · unfold inSpan at hIn1
      omega
    · unfold inSpan at hIn0
      omega
  have hP0Eq : b.slotPtr 0 = ACC_MEM_LO + 8 := by
    rw [hSlotPtrEq 0]
    unfold accPtr accOffsetNat
    simp [txAccSpecs, ms, txAccSpecsAux]
  have hP0Nat : (b.slotPtr 0).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [hP0Eq]
    decide
  have hTopNum : ∀ x, inSpanNat ACC_MEM_LO 8 x → sTop.mem x = s0.mem x := by
    apply hNotLamSpan ACC_MEM_LO 8 hStkAcc
    · left
      omega
    · left
      omega
  have hTopDup0 : sTop.mem (ACC_MEM_LO + 8) = s0.mem (ACC_MEM_LO + 8) := by
    have hIn : inSpanNat (ACC_MEM_LO + 8) 1 (ACC_MEM_LO + 8) := by
      unfold inSpanNat
      omega
    have hA8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by decide
    exact hNotLamSpan (ACC_MEM_LO + 8) 1 (by decide)
      (by
        left
        omega) (by
          left
          omega) _ hIn
  have hSlotTop : AgaveAuto.CallerSlotConsistent sTop (b.slotPtr 0) false :=
    slot0_callerSlotConsistent S.bounds (by omega) hTopNum hTopDup0
  have hPoolNoSigTop : SplTokenSpecs.accCallerSigner sTop (b.slotPtr 0) = false := by
    by_cases hT : SplTokenSpecs.accCallerSigner sTop (b.slotPtr 0) = true
    · exfalso
      have hInSg := (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.bounds
        hPrivTop (j := 0) (by omega) (hNdOf 0 (by omega))).mp hT
      exact hPoolNoSig hInSg
    · exact Bool.eq_false_iff.mpr hT
  have hSlot0LeAfter : (b.slotPtr 0).toNat + 256 ≤ (TxBuilderAuto.ixSlice b).ptr.toNat := by
    have hS0 := accOffsetNat_add_stride_le_total (accs := txAccSpecs c ms sg) (k := 0) (by
      rw [hLenSpecs]
      omega)
    have hStr0 := spec_nonDup_stride_ge (hNdOf 0 (by omega)) (by
      have hs := hv.slotsValid 0 (by
        rw [hLenSpecs]
        omega)
      unfold ValidAccSlot at hs
      rw [hNdOf 0 (by omega)] at hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact hs.2.2.2.2.2.2.2.2)
    have hP0 := hv.accPtr_toNat (k := 0) (by
      rw [hLenSpecs]
      omega)
    rw [← hSlotPtrEq 0] at hP0
    omega
  have hSlot1LeAfter : (b.slotPtr 1).toNat + 88 ≤ (TxBuilderAuto.ixSlice b).ptr.toNat := by
    have hS1 := accOffsetNat_add_stride_le_total (accs := txAccSpecs c ms sg) (k := 1) (by
      rw [hLenSpecs]
      omega)
    have hStr1 := spec_nonDup_stride_ge (hNdOf 1 (by omega)) (by
      have hs := hv.slotsValid 1 (by
        rw [hLenSpecs]
        omega)
      unfold ValidAccSlot at hs
      rw [hNdOf 1 (by omega)] at hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exact hs.2.2.2.2.2.2.2.2)
    have hP1 := hv.accPtr_toNat (k := 1) (by
      rw [hLenSpecs]
      omega)
    change (b.slotPtr 1).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) 1 at hP1
    omega
  have hStkHiVal : 1000 < STACK_MEM_HI.toNat := by decide
  have hPdaEq : pdaDerive (insPoolSeedBytes poolKind mkt.key cooldown delay bump) (pubkeyToBytes pid) =
      pubkeyToBytes pool.key := by
    have hPdaRaw := Percolator.Verify.AbstractInsuranceSpecs.systemAllocateInsPoolSigned_pda
      (by omega) hSpTopHi
      ⟨hPoolIn.1, by
        have := hPoolIn.2
        omega⟩ hMkIn hCdIn hPoolNoSigTop hSlotTop hAlloc
    have hMkRead : readPubkey sTop (AccountView.keyPtr (b.slotPtr 2)) = mkt.key := by
      have hSep1_2 := hSep1 2 (by decide) (by omega)
      have hEq : readPubkey sTop (AccountView.keyPtr (b.slotPtr 2)) =
          readPubkey s0 (AccountView.keyPtr (b.slotPtr 2)) := by
        apply readPubkey_eq_of_memEqRange (by
          have := hMkIn.2
          omega)
        intro x hx
        exact hNotLamSpan (AccountView.keyPtr (b.slotPtr 2)) 32 hMkIn.1
          (by
            right
            have hK := keyPtr_toNat_of_lt (a := b.slotPtr 2) (by
              have := hMktIn.2
              omega)
            omega)
          (by
            right
            have hK := keyPtr_toNat_of_lt (a := b.slotPtr 2) (by
              have := hMktIn.2
              omega)
            omega)
          x (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (32 : UInt64).toNat = 32 := rfl
            omega)
      exact hEq.trans f2.key
    have hCdRead : sTop.readU64 ((TxBuilderAuto.ixSlice b).ptr + 2) = cooldown := by
      have h2 : ((TxBuilderAuto.ixSlice b).ptr + 2).toNat = (TxBuilderAuto.ixSlice b).ptr.toNat + 2 :=
        u64_add_toNat_noWrap (by
          have : (2 : UInt64).toNat = 2 := rfl
          omega)
      have hEq : sTop.readU64 ((TxBuilderAuto.ixSlice b).ptr + 2) =
          s0.readU64 ((TxBuilderAuto.ixSlice b).ptr + 2) := by
        apply readU64_eq_of_memEqRange (by
          have := hCdIn.2
          omega)
        intro x hx
        exact hNotLamSpan ((TxBuilderAuto.ixSlice b).ptr + 2) 8 hCdIn.1
          (by
            right
            omega) (by
              right
              omega)
          x (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
      exact hEq.trans (TxBuilderAuto.readIxWord b 2 (by
        show (2 : Nat) + 8 ≤ ix.size
        omega))
    have hPoolKeyTop : accKey sTop (b.slotPtr 0) = pool.key := by
      have hEq : readPubkey sTop (AccountView.keyPtr (b.slotPtr 0)) =
          readPubkey s0 (AccountView.keyPtr (b.slotPtr 0)) := by
        have hK := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by
          have := hPoolIn.2
          omega)
        apply readPubkey_eq_of_memEqRange (by
          have := hPoolIn.2
          omega)
        intro x hx
        exact hNotLamSpan (AccountView.keyPtr (b.slotPtr 0)) 32 (by
          have := hPoolIn.1
          omega)
          (by
            left
            omega) (by
              left
              omega)
          x (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (32 : UInt64).toNat = 32 := rfl
            omega)
      exact hEq.trans f0.key
    rw [hMkRead, hCdRead, hCidTop, hPoolKeyTop] at hPdaRaw
    exact hPdaRaw
  have hSysIdTop : accKey sTop (b.slotPtr 6) = systemProgId := by
    have hSep1_6 := hSep1 6 (by decide) (by omega)
    have hK6 := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by
      have := hSysIn.2
      omega)
    have hEq : readPubkey sTop (AccountView.keyPtr (b.slotPtr 6)) =
        readPubkey s0 (AccountView.keyPtr (b.slotPtr 6)) := by
      apply readPubkey_eq_of_memEqRange (by
        have := hSysIn.2
        omega)
      intro x hx
      exact hNotLamSpan (AccountView.keyPtr (b.slotPtr 6)) 32 (by
        have := hSysIn.1
        omega)
        (by
          right
          omega) (by
            right
            omega)
        x (by
          unfold inSpan at hx
          unfold inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
    exact (hEq.trans f6.key).trans hSysKey
  obtain ⟨hSpAlloc, hHandAlloc, hPoolWrtTop, hAllocLen, hMemAlloc⟩ :=
    systemAllocateInsPoolSigned_effect hHandTop
      (by omega) hSpTopHi
      hSysIn hSysIdTop hSlot0Lo hPoolIn hMkIn hCdIn hAlloc
  have hPoolWrt : metaIsWritable ms pool.key = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds
      hPrivTop (j := 0) (by omega) (hNdOf 0 (by omega))).mp hPoolWrtTop
  have hSpAllocNat : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 312 := by
    rw [hSpAlloc, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (312 : UInt64).toNat = 312 := rfl
      omega))]
    rfl
  have hAllocPresOutside0 : ∀ (a : Ptr) (n : Nat),
      STACK_MEM_HI.toNat ≤ a.toNat →
      (a.toNat + n ≤ (b.slotPtr 0).toNat + 80 ∨ (b.slotPtr 0).toNat + 256 ≤ a.toNat) →
      ∀ x, inSpanNat a n x → sAlloc.mem x = sTop.mem x := by
    intro a n hLo hD x hx
    apply hMemAlloc x
    have hP0D : (b.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.slotPtr 0).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        have := hPoolIn.2
        omega)
    have hP0Data := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    unfold inSpanNat at hx
    rintro (hStk | hInL | hInD)
    · omega
    · unfold inSpan at hInL
      omega
    · unfold inSpanNat at hInD
      omega
  have hSysIdAlloc : accKey sAlloc (b.slotPtr 6) = systemProgId := by
    have hSep0_6 := hSep0 6 (by decide) (by omega)
    have hK6 := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by
      have := hSysIn.2
      omega)
    have hEq : readPubkey sAlloc (AccountView.keyPtr (b.slotPtr 6)) =
        readPubkey sTop (AccountView.keyPtr (b.slotPtr 6)) :=
      readPubkey_eq_of_memEqRange (by
        have := hSysIn.2
        omega) fun x hx =>
        hAllocPresOutside0 (AccountView.keyPtr (b.slotPtr 6)) 32 (by
          have := hSysIn.1
          omega)
          (by
            right
            omega) x (by
              unfold inSpan at hx
              unfold inSpanNat
              have : (32 : UInt64).toNat = 32 := rfl
              omega)
    exact hEq.trans hSysIdTop
  obtain ⟨-, hAssignOwn, hMemAssign⟩ :=
    systemAssignInsPoolSigned_effect hHandAlloc
      (by omega) (by omega)
      hSysIn hSysIdAlloc hPoolIn hProgIdIn hMkIn hCdIn hAssign
  have hProgIdRead : readPubkey sAlloc b.progIdPtr = pid := by
    have hEqA : readPubkey sAlloc b.progIdPtr = readPubkey sTop b.progIdPtr :=
      readPubkey_eq_of_memEqRange (by
        have := hProgIdIn.2
        omega) fun x hx =>
        hAllocPresOutside0 b.progIdPtr 32 hProgIdIn.1 (by
          right
          omega) x
          (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (32 : UInt64).toNat = 32 := rfl
            omega)
    have hEqT : readPubkey sTop b.progIdPtr = readPubkey s0 b.progIdPtr :=
      readPubkey_eq_of_memEqRange (by
        have := hProgIdIn.2
        omega) fun x hx =>
        hNotLamSpan b.progIdPtr 32 hProgIdIn.1 (by
          right
          omega) (by
            right
            omega) x
          (by
            unfold inSpan at hx
            unfold inSpanNat
            have : (32 : UInt64).toNat = 32 := rfl
            omega)
    exact (hEqA.trans hEqT).trans S.progIdRead
  have hOwnAssignPid : readPubkey sAssign (AccountView.ownerPtr (b.slotPtr 0)) = pid :=
    hAssignOwn.trans hProgIdRead
  have hDisjDataKey : ∀ j (hj : 2 ≤ j) (hjLen : j < ms.length),
      (((txAccSpecs c ms sg)[j]'(hLenSpecs.symm ▸ hjLen)).isDup = false) →
      spansDisjoint (AccountView.dataPtr (b.slotPtr 0)) 168
        (AccountView.keyPtr (b.slotPtr j)) 32 := by
    intro j hj hjLen hnd
    have hSep := hSep0 j (by omega) hjLen
    have hInJ := hSlotIn88 j hjLen hnd
    have hD0 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hKJ := keyPtr_toNat_of_lt (a := b.slotPtr j) (by
      have := hInJ.2
      omega)
    unfold spansDisjoint
    have h168 : (168 : UInt64).toNat = 168 := rfl
    left
    omega
  obtain ⟨hMemTail, hRMagic, hRBump, hRKind, hRCd, hRShares, hRCore, hRDex, hRMkt, hRQm, hRDelay, hRMktId⟩ :=
    initPool_tail_effect hPoolIn hPercIn hDexIn hMktIn hQmIn
      (hDisjDataKey 5 (by decide) (by omega) (hNdOf 5 (by omega)))
      (hDisjDataKey 3 (by decide) (by omega) (hNdOf 3 (by omega)))
      (hDisjDataKey 2 (by decide) (by omega) (hNdOf 2 (by omega)))
      (hDisjDataKey 4 (by decide) (by omega) (hNdOf 4 (by omega))) hTail
  have hMemAll : MemStackOr s0 s' (fun x =>
      inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpanNat (b.slotPtr 0 + 40) 216 x) := by
    intro x hx
    have hP0_40 : (b.slotPtr 0 + 40).toNat = (b.slotPtr 0).toNat + 40 :=
      u64_add_toNat_noWrap (by
        have : (40 : UInt64).toNat = 40 := rfl
        have := hPoolIn.2
        omega)
    have hP0_O := ownerPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hP0_L : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        have := hPoolIn.2
        omega)
    have hP0_DL : (b.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.slotPtr 0).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        have := hPoolIn.2
        omega)
    have hP0_D := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    have hNot0 : ¬ inSpanNat (b.slotPtr 0 + 40) 216 x := fun hi => hx (Or.inr (Or.inr hi))
    have hNotStk : ¬ x.toNat < STACK_MEM_HI.toNat := fun hs => hx (Or.inl hs)
    have h4 : s'.mem x = sAssign.mem x := hMemTail x (by
      rintro (hs | hd)
      · exact hNotStk hs
      · apply hNot0
        unfold inSpanNat at hd ⊢
        omega)
    have h3 : sAssign.mem x = sAlloc.mem x := hMemAssign x (by
      rintro (hs | ho)
      · exact hNotStk hs
      · apply hNot0
        unfold inSpanNat at ho ⊢
        omega)
    have h2 : sAlloc.mem x = sTop.mem x := hMemAlloc x (by
      rintro (hs | hl | hd)
      · exact hNotStk hs
      · apply hNot0
        unfold inSpan at hl
        unfold inSpanNat
        omega
      · apply hNot0
        unfold inSpanNat at hd ⊢
        omega)
    have h1 : sTop.mem x = s0.mem x := hMemTop x (by
      rintro (hs | hp1 | hp0)
      · exact hNotStk hs
      · exact hx (Or.inr (Or.inl hp1))
      · apply hNot0
        unfold inSpan at hp0
        unfold inSpanNat
        omega)
    exact h4.trans (h3.trans (h2.trans h1))
  have hAssignKey : ∀ j (hj : 2 ≤ j) (hjLen : j < ms.length)
      (hnd : ((txAccSpecs c ms sg)[j]'(hLenSpecs.symm ▸ hjLen)).isDup = false),
      accKey sAssign (b.slotPtr j) = (ms[j]'hjLen).key := by
    intro j hj hjLen hnd
    have hInJ := hSlotIn88 j hjLen hnd
    have hSep0J := hSep0 j (by omega) hjLen
    have hSep1J := hSep1 j hj hjLen
    have hKJ := keyPtr_toNat_of_lt (a := b.slotPtr j) (by
      have := hInJ.2
      omega)
    have hP0O := ownerPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hEqA : readPubkey sAssign (AccountView.keyPtr (b.slotPtr j)) =
        readPubkey s0 (AccountView.keyPtr (b.slotPtr j)) := by
      apply readPubkey_eq_of_memEqRange (by
        have := hInJ.2
        omega)
      intro x hx
      have h3 : sAssign.mem x = sAlloc.mem x := hMemAssign x (by
        unfold inSpan at hx
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rintro (hs | ho)
        · have := hInJ.1
          omega
        · unfold inSpanNat at ho
          omega)
      have h2 : sAlloc.mem x = sTop.mem x := hAllocPresOutside0 (AccountView.keyPtr (b.slotPtr j)) 32
        (by
          have := hInJ.1
          omega) (by
            right
            omega) x
        (by
          unfold inSpan at hx
          unfold inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      have h1 : sTop.mem x = s0.mem x := hNotLamSpan (AccountView.keyPtr (b.slotPtr j)) 32
        (by
          have := hInJ.1
          omega) (by
            right
            omega) (by
              right
              omega) x
        (by
          unfold inSpan at hx
          unfold inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      exact h3.trans (h2.trans h1)
    exact hEqA.trans (S.facts j hjLen).key
  have hPostLam : s'.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
      sTop.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
    have hP0O := ownerPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hP0L : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 :=
      u64_add_toNat_noWrap (by
        have : ABI.accLamportsOffset.toNat = 72 := rfl
        have := hPoolIn.2
        omega)
    have hP0D := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    apply readU64_eq_of_memEqRange (by
      have := hPoolIn.2
      omega)
    intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h4 : s'.mem x = sAssign.mem x := hMemTail x (by
      unfold inSpan at hx
      rintro (hs | hd)
      · have := hPoolIn.1
        omega
      · unfold inSpanNat at hd
        omega)
    have h3 : sAssign.mem x = sAlloc.mem x := hMemAssign x (by
      unfold inSpan at hx
      rintro (hs | ho)
      · have := hPoolIn.1
        omega
      · unfold inSpanNat at ho
        omega)
    have h2 : sAlloc.mem x = sTop.mem x := hAllocPresOutside0 (b.slotPtr 0 + ABI.accLamportsOffset) 8
      (by
        have := hPoolIn.1
        omega) (by
          left
          omega) x
      (by
        unfold inSpan at hx
        unfold inSpanNat
        omega)
    exact h4.trans (h3.trans h2)
  have hPostOwn : readPubkey s' (AccountView.ownerPtr (b.slotPtr 0)) = pid := by
    have hP0O := ownerPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hP0D := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hEq : readPubkey s' (AccountView.ownerPtr (b.slotPtr 0)) =
        readPubkey sAssign (AccountView.ownerPtr (b.slotPtr 0)) :=
      readPubkey_eq_of_memEqRange (by
        have := hPoolIn.2
        omega) fun x hx =>
        hMemTail x (by
          unfold inSpan at hx
          have h32 : (32 : UInt64).toNat = 32 := rfl
          rintro (hs | hd)
          · have := hPoolIn.1
            omega
          · unfold inSpanNat at hd
            omega)
    exact hEq.trans hOwnAssignPid
  have hPostLen : s'.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = InsPoolOff.size := by
    have hP0O := ownerPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hP0DL : (b.slotPtr 0 + ABI.accDataLenOffset).toNat = (b.slotPtr 0).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        have := hPoolIn.2
        omega)
    have hP0D := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have hEq : s'.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        sAlloc.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by
        have := hPoolIn.2
        omega) fun x hx => by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h4 : s'.mem x = sAssign.mem x := hMemTail x (by
          unfold inSpan at hx
          rintro (hs | hd)
          · have := hPoolIn.1
            omega
          · unfold inSpanNat at hd
            omega)
        have h3 : sAssign.mem x = sAlloc.mem x := hMemAssign x (by
          unfold inSpan at hx
          rintro (hs | ho)
          · have := hPoolIn.1
            omega
          · unfold inSpanNat at ho
            omega)
        exact h4.trans h3
    exact hEq.trans hAllocLen
  have hLamNz : s'.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0 := by
    rw [hPostLam]
    intro h0
    have hLe : rent.toNat ≤ (sTop.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)).toNat :=
      UInt64.le_iff_toNat_le.mp hLamTop
    have hRentGe : (2_060_160 : UInt64).toNat ≤ rent.toNat := UInt64.le_iff_toNat_le.mp hRent
    rw [h0] at hLe
    have h0N : (0 : UInt64).toNat = 0 := rfl
    have hRN : (2_060_160 : UInt64).toNat = 2_060_160 := rfl
    omega
  have hRunEq : runIns c pid ms sg ix = commitTx c ms sg s' := by
    unfold runIns executeChainTxn
    dsimp only
    have hD' : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s' := by
      rw [hD]
      exact hStep
    rw [hD']
  let p' := readChainAcctFromSlot s' pool.key (b.slotPtr 0) (c.acctOrEmpty pool.key).executable
  have hPoolCommit : (runIns c pid ms sg ix).accts pool.key = some p' := by
    rw [hRunEq]
    exact commitTx_slot_live c ms sg s' hPoolWrt (j := 0) (by omega) rfl (hNdOf 0 (by omega)) hLamNz
  have hDataSize : p'.data.size = InsPoolOff.size.toNat := by
    unfold p' readChainAcctFromSlot
    dsimp only
    rw [readByteArray_size, hPostLen]
  have hDataNW : (AccountView.dataPtr (b.slotPtr 0)).toNat +
      (s'.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hPostLen]
    have hD0 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by
      have := hPoolIn.2
      omega)
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    have := hPoolIn.2
    omega
  have hPoolView : InsPoolView.readBytes p'.data =
      { magic := MAGIC_INS_POOL
        bump := bump
        kind := poolKind
        cooldown := cooldown
        totalShares := 0
        core := percProg.key
        dex := dex.key
        market := mkt.key
        quoteMint := quoteMint.key
        delay := delay
        marketId := m0.marketId } := by
    have hD0NW : (AccountView.dataPtr (b.slotPtr 0)).toNat + 168 < 2 ^ 64 := by
      have h168 : InsPoolOff.size.toNat = 168 := rfl
      rw [hPostLen, h168] at hDataNW
      exact hDataNW
    have hM0 : byteArrayReadU32 p'.data 0 = MAGIC_INS_POOL := by
      rw [readChainAcctFromSlot_readU32 _ _ _ _ 0 (by
        rw [hPostLen]
        decide) hDataNW]
      exact hRMagic
    have hB4 : byteArrayRead p'.data 4 = bump := by
      unfold p' readChainAcctFromSlot
      dsimp only
      rw [byteArrayRead_readByteArray _ _ _ 4 (by
        rw [hPostLen]
        decide)]
      exact hRBump
    have hK5 : byteArrayRead p'.data 5 = poolKind := by
      unfold p' readChainAcctFromSlot
      dsimp only
      rw [byteArrayRead_readByteArray _ _ _ 5 (by
        rw [hPostLen]
        decide)]
      exact hRKind
    have hC8 : byteArrayReadU64 p'.data 8 = cooldown := by
      rw [readChainAcctFromSlot_readU64 _ _ _ _ 8 (by
        rw [hPostLen]
        decide) (by omega)]
      exact hRCd
    have hS16 : byteArrayReadU64 p'.data 16 = 0 := by
      rw [readChainAcctFromSlot_readU64 _ _ _ _ 16 (by
        rw [hPostLen]
        decide) (by omega)]
      exact hRShares
    have hCore24 : byteArrayReadPubkey p'.data 24 = percProg.key := by
      rw [readChainAcctFromSlot_readPubkey _ _ _ _ 24 (by
        rw [hPostLen]
        decide) hDataNW]
      exact hRCore.trans (hAssignKey 5 (by decide) (by omega) (hNdOf 5 (by omega)))
    have hDex56 : byteArrayReadPubkey p'.data 56 = dex.key := by
      rw [readChainAcctFromSlot_readPubkey _ _ _ _ 56 (by
        rw [hPostLen]
        decide) hDataNW]
      exact hRDex.trans (hAssignKey 3 (by decide) (by omega) (hNdOf 3 (by omega)))
    have hMkt88 : byteArrayReadPubkey p'.data 88 = mkt.key := by
      rw [readChainAcctFromSlot_readPubkey _ _ _ _ 88 (by
        rw [hPostLen]
        decide) hDataNW]
      exact hRMkt.trans (hAssignKey 2 (by decide) (by omega) (hNdOf 2 (by omega)))
    have hQm120 : byteArrayReadPubkey p'.data 120 = quoteMint.key := by
      rw [readChainAcctFromSlot_readPubkey _ _ _ _ 120 (by
        rw [hPostLen]
        decide) hDataNW]
      exact hRQm.trans (hAssignKey 4 (by decide) (by omega) (hNdOf 4 (by omega)))
    have hDel152 : byteArrayReadU64 p'.data 152 = delay := by
      rw [readChainAcctFromSlot_readU64 _ _ _ _ 152 (by
        rw [hPostLen]
        decide) (by omega)]
      exact hRDelay
    have hId160 : byteArrayReadU64 p'.data 160 = m0.marketId := by
      rw [readChainAcctFromSlot_readU64 _ _ _ _ 160 (by
        rw [hPostLen]
        decide) (by omega)]
      exact hRMktId
    unfold InsPoolView.readBytes
    congr 1
  have hFrame : ∀ k, k ≠ pool.key → k ≠ payer.key → (runIns c pid ms sg ix).accts k = c.accts k := by
    intro k hk0 hk1
    rw [hRunEq]
    have hAgreeSlot : ∀ (j : Nat) (hj : j < ms.length),
        (ms[j]'hj).key = k →
        ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
        ∀ x : UInt64, inSpanNat (b.slotPtr j + 40) (48 + (c.acctOrEmpty k).data.size) x →
          s'.mem x = s0.mem x := by
      intro j hj hkj hnd x hx
      have hjGe2 : 2 ≤ j := by
        cases j with
        | zero => exact absurd hkj.symm hk0
        | succ j1 =>
          cases j1 with
          | zero => exact absurd hkj.symm hk1
          | succ _ => omega
      have hSep0J := hSep0 j (by omega) hj
      have hSep1J := hSep1 j hjGe2 hj
      have hInJ := hSlotIn88 j hj hnd
      have hP40 : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have : (40 : UInt64).toNat = 40 := rfl
          have := hInJ.2
          omega)
      have hP0_40 : (b.slotPtr 0 + 40).toNat = (b.slotPtr 0).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have : (40 : UInt64).toNat = 40 := rfl
          have := hPoolIn.2
          omega)
      have hP1L : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
        u64_add_toNat_noWrap (by
          have : ABI.accLamportsOffset.toNat = 72 := rfl
          have := hPayerIn.2
          omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      apply hMemAll x
      unfold inSpanNat at hx
      rintro (hStk | hIn1 | hIn0)
      · have := hInJ.1
        omega
      · unfold inSpan at hIn1
        omega
      · unfold inSpanNat at hIn0
        omega
    cases hC : c.accts k with
    | some a =>
      have hOrA : c.acctOrEmpty k = a := by
        unfold Chain.acctOrEmpty
        rw [hC]
      refine commitTx_acct_unchanged_of_mem_agree c ms sg ix pid s' k a S.bounds hC
        (fun hWrt => hLive k hWrt a hC) ?_
      intro j hj hkj hnd
      have hA := hAgreeSlot j hj hkj hnd
      rw [hOrA, hSlotPtrEq j] at hA
      exact hA
    | none =>
      by_cases hWrt : metaIsWritable ms k = true
      · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c ms sg s' hWrt
        have hCmt := commitTx_writable_at_slot c ms sg s' hWrt hj hkj hnd
        have hLam0 : s'.readU64 (b.slotPtr j + ABI.accLamportsOffset) = 0 := by
          have hInJ := hSlotIn88 j hj hnd
          have hP40 : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 :=
            u64_add_toNat_noWrap (by
              have : (40 : UInt64).toNat = 40 := rfl
              have := hInJ.2
              omega)
          have hPL : (b.slotPtr j + ABI.accLamportsOffset).toNat = (b.slotPtr j).toNat + 72 :=
            u64_add_toNat_noWrap (by
              have : ABI.accLamportsOffset.toNat = 72 := rfl
              have := hInJ.2
              omega)
          have hEq : s'.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
              s0.readU64 (b.slotPtr j + ABI.accLamportsOffset) :=
            readU64_eq_of_memEqRange (by
              have := hInJ.2
              omega) fun x hx =>
              hAgreeSlot j hj hkj hnd x (by
                unfold inSpan at hx
                unfold inSpanNat
                have : (8 : UInt64).toNat = 8 := rfl
                omega)
          have hPre0 : s0.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
              (c.acctOrEmpty k).lamports := by
            have hFj := S.facts j hj
            rw [← hkj]
            exact hFj.lamports
          have hOrE : (c.acctOrEmpty k).lamports = 0 := by
            unfold Chain.acctOrEmpty
            rw [hC]
          exact hEq.trans (hPre0.trans hOrE)
        have hReap : (readChainAcctFromSlot s' k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
            (c.acctOrEmpty k).executable).lamports = 0 := hLam0
        rw [hCmt]
        simp [hReap]
      · rw [commitTx_readOnly_eq c ms sg s' (Bool.eq_false_iff.mpr hWrt), hC]
  exact ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p',
    rfl, h18, hPaySig, hPoolNoSig, hSysKey, hKind, hCd, hDelay, hRent,
    hPoolOwn, hPoolLen, hMktOwn, hMktLen, hMktMag, hMktDex, hMktAuth,
    hDexOwn, hDexLen, hDexMag, hDexMint, hPdaEq, hPoolCommit,
    hPostOwn, hDataSize, by
      rw [readChainAcctFromSlot_lamports, hPostLam]
      exact hLamTop,
    hPoolView, hFrame⟩

private theorem initPool_prefunded_insOk :
    insOk (mkInsChain 10 initPoolPreFundedAccts) insPid
      (initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey)
      [insPayerKey] (initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0) = true := by
  decide +kernel

private theorem initChain_localSetup (sg : List Pubkey) :
    LocalTxSetup (mkInsChain 10 initPoolPreFundedAccts)
      (initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey)
      sg (initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0) insPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem initChain_live :
    InsLive (mkInsChain 10 initPoolPreFundedAccts)
      (initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey) := by
  intro k _ a ha
  have hMem := mkInsChain_mem ha
  simp only [initPoolPreFundedAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem initPoolCreatesBoundPoolNV_proved : InitPoolCreatesBoundPoolNV := by
  let c := mkInsChain 10 initPoolPreFundedAccts
  let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
  let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
  have hS : LocalTxSetup c ms [insPayerKey] ix insPid := initChain_localSetup [insPayerKey]
  have hL : InsLive c ms := initChain_live
  have hOk : insOk c insPid ms [insPayerKey] ix = true := initPool_prefunded_insOk
  obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p',
    hMs, -, -, -, -, -, -, -, -, hPoolOwn, hPoolLen, -, -, -, -, -, -, -, -, -, -,
    hPCommit, hPOwn, hPSize, -, hPView, -⟩ :=
    initPoolCreatesBoundPool_proved c insPid ms [insPayerKey] ix hS hL (by decide) (by decide) hOk
  have hPoolEq : pool.key = insPoolKey := by
    have := congrArg (fun l => l[0]?.map TxAccMeta.key) hMs
    simpa [ms, initPoolMetas] using this.symm
  have hMktEq : mkt.key = insMktKey := by
    have := congrArg (fun l => l[2]?.map TxAccMeta.key) hMs
    simpa [ms, initPoolMetas] using this.symm
  rw [hPoolEq] at hPCommit hPoolOwn hPoolLen
  rw [hMktEq] at hPView
  refine ⟨c, insPid, insPoolKey, insPayerKey, insMktKey, insDexKey, insMintKey, insCoreProgKey,
    insPoolBump, insPoolCooldown, insPoolRent, insPoolDelay, 0, p',
    hS, hL, by decide, by decide, hPoolOwn, hPoolLen, hOk, hPCommit, hPOwn, hPSize, ?_, ?_, ?_⟩
  · rw [hPView]
  · rw [hPView]
  · rw [hPView]

theorem initPoolRejectsBadSetupNV_proved : InitPoolRejectsBadSetupNV := by
  let c := mkInsChain 10 initPoolPreFundedAccts
  let ms := initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey
  let ix := initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0
  have hS0 : LocalTxSetup c ms [] ix insPid := initChain_localSetup []
  have hS1 : LocalTxSetup c ms [insPayerKey] ix insPid := initChain_localSetup [insPayerKey]
  have hRej := initPoolRejectsBadSetup_proved c insPid
    ⟨insPoolKey, true⟩ ⟨insPayerKey, true⟩ ⟨insMktKey, false⟩ ⟨insDexKey, false⟩
    ⟨insMintKey, false⟩ ⟨insCoreProgKey, false⟩ ⟨Pubkey.zero, false⟩ [] [] ix
    hS0 (by decide) (by decide) (Or.inl (by simp))
  exact ⟨c, insPid, insPoolKey, insPayerKey, insMktKey, insDexKey, insMintKey, insCoreProgKey,
    insPoolBump, insPoolCooldown, insPoolRent, insPoolDelay, 0,
    hS0, hS1, by decide, by decide, hRej.1, hRej.2, initPool_prefunded_insOk⟩

/-- Master Half-1 certification theorem: ALL 8 positive/negative promises + ALL 8 concrete
    outer-existential non-vacuity witnesses for `InitPool`, `CloseReceipt`, `RequestWithdraw`,
    and `CancelWithdraw` directly over REAL compiled `Percolator.InsuranceModule.dispatch`. -/
theorem insurance_complete : InsurancePromises :=
  ⟨initPoolCreatesBoundPool_proved,
   initPoolRejectsBadSetup_proved,
   closeReceiptReapsEmptyAndRefundsRent_proved,
   closeReceiptRejectsNonEmptyOrUnsigned_proved,
   requestWithdrawLocksQueueAndExitCap_proved,
   requestWithdrawRejectsInvalidQueue_proved,
   cancelWithdrawClearsQueueAndResetsClock_proved,
   cancelWithdrawRejectsUnauthorized_proved,
   initPoolCreatesBoundPoolNV_proved,
   initPoolRejectsBadSetupNV_proved,
   closeReceiptReapsEmptyAndRefundsRentNV_proved,
   closeReceiptRejectsNonEmptyOrUnsignedNV_proved,
   requestWithdrawLocksQueueAndExitCapNV_proved,
   requestWithdrawRejectsInvalidQueueNV_proved,
   cancelWithdrawClearsQueueAndResetsClockNV_proved,
   cancelWithdrawRejectsUnauthorizedNV_proved⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."

end Percolator.Insurance.Proofs
