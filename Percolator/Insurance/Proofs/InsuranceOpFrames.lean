/-
  Percolator.Insurance.Proofs.InsuranceOpFrames
  1. `ops345_cpi_agnostic`: Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), and 5 (`CancelWithdraw`)
     make ZERO CPI calls, so `insCpiOk` and `runInsCpi` agree identically with `insOk` and `runIns`.
  2. `SlotFrameInv` / `SlotPostInv`: reusable memory-level slot-frame invariant threading a
     non-target slot across direct-mode CPI calls (`sysInvokeSignedC`) and straight into `commitTx`.
-/
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Proofs.Insurance
import Percolator.Insurance.Proofs.InsuranceDirectFrame

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### Part 1: Ops 3, 4, 5 Are CPI-Agnostic (Zero CPI Calls) -/

private theorem sw_log64 (a b c d e : UInt64) : SwapCpiFree (log64 a b c d e) := by
  intro hCpi linked s
  cases s
  rfl

private theorem sw_checkInsPool (pool : AccountView) (progId : Ptr) :
    SwapCpiFree (checkInsPool pool progId) := by
  unfold checkInsPool
  exact SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU32 _ _) fun _ => SwapCpiFree.require _ _

private theorem sw_parse2 (input : Ptr) : SwapCpiFree (Input.parse2 input) := by
  unfold Input.parse2
  exact SwapCpiFree.bind (SwapCpiFree.numAccounts input) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.skipAccounts _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.rawLoadU64 _) fun _ => SwapCpiFree.pure _

private theorem sw_parseStrict2 (input err : UInt64) :
    SwapCpiFree (Input.parseStrict2 input err) := by
  unfold Input.parseStrict2
  exact SwapCpiFree.bind (sw_parse2 input) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ => SwapCpiFree.pure _

private theorem sw_parse4 (input : Ptr) : SwapCpiFree (Input.parse4 input) := by
  unfold Input.parse4
  exact SwapCpiFree.bind (SwapCpiFree.numAccounts input) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.skipAccounts _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.rawLoadU64 _) fun _ => SwapCpiFree.pure _

private theorem sw_parseStrict4 (input err : UInt64) :
    SwapCpiFree (Input.parseStrict4 input err) := by
  unfold Input.parseStrict4
  exact SwapCpiFree.bind (sw_parse4 input) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ => SwapCpiFree.pure _

private theorem sw_wordStores (base : Ptr) (ws : List (UInt64 × UInt64)) {done : SolanaM Unit}
    (hDone : SwapCpiFree done) : SwapCpiFree (wordStores base ws done) := by
  induction ws with
  | nil => exact hDone
  | cons w ws ih =>
    unfold wordStores
    exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => ih

private theorem sw_scalar {β : Type} (sc : Query.Scalar β) : SwapCpiFree sc.run := by
  intro hCpi linked s
  rw [sc.valid, sc.valid]
  cases sc.eval
  all_goals rfl

private theorem sw_getClockSlot : SwapCpiFree InsuranceModule.getClockSlot := by
  unfold InsuranceModule.getClockSlot
  exact SwapCpiFree.bind (SwapCpiFree.stackAlloc _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.sysGetClock _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.loadU64 _ _

private theorem sw_qBind {ι : Type} {l : Nat} {α β : Type}
    {q : Query ι l α} {f : α → Query ι l β} {cur : Query.Cursor ι}
    (hq : SwapCpiFree (q.run cur)) (hf : ∀ a, SwapCpiFree ((f a).run cur)) :
    SwapCpiFree ((q >>= f).run cur) :=
  SwapCpiFree.bind hq hf

private theorem sw_qBind' {ι : Type} {l : Nat} {α β : Type}
    {q : Query ι l α} {f : α → Query ι l β} {cur : Query.Cursor ι}
    (hq : SwapCpiFree (q.run cur)) (hf : ∀ a, SwapCpiFree ((f a).run cur)) :
    SwapCpiFree ((Query.bind q f).run cur) :=
  SwapCpiFree.bind hq hf

private theorem sw_closeQuery (cur : Query.Cursor ClosePos) :
    SwapCpiFree (closeQuery.run cur) := by
  unfold closeQuery
  refine sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.isSigner _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.dataLen _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU32 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.require _ _

private theorem sw_requestNav (kind : UInt8) (mData : Ptr) :
    SwapCpiFree (requestNav kind mData) := by
  unfold requestNav
  split
  · exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.pure _
  · exact SwapCpiFree.loadU64 _ _

private theorem sw_quote (kind : UInt8) (cur : Query.Cursor Pos) :
    SwapCpiFree ((quote kind).run cur) := by
  unfold quote
  refine sw_qBind' (SwapCpiFree.isWritable _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.isSigner _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (sw_checkInsPool _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.dataLen _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU32 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
    sw_qBind' (SwapCpiFree.require _ _) fun _ =>
    sw_qBind' (SwapCpiFree.pubkeyEq _ _) fun _ =>
    sw_qBind' (SwapCpiFree.dataLen _) fun _ =>
    sw_qBind' (SwapCpiFree.cond _
      (fun _ => sw_qBind' (SwapCpiFree.loadU32 _ _) fun _ =>
        sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
        sw_qBind' (SwapCpiFree.loadU64 _ _) fun _ =>
        SwapCpiFree.cond _ (fun _ => sw_requestNav kind _) (fun _ => SwapCpiFree.pure 0))
      (fun _ => SwapCpiFree.pure 0)) fun _ =>
    sw_qBind' (SwapCpiFree.mulDiv64 _ _ _) fun _ => SwapCpiFree.pure _

private theorem sw_peekPoolKind (input : Ptr) : SwapCpiFree (peekPoolKind input) := by
  unfold peekPoolKind
  exact SwapCpiFree.bind (SwapCpiFree.parseIxOnly _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.cond _ (fun _ => SwapCpiFree.loadU8 _ _) (fun _ => SwapCpiFree.pure 0)

private theorem sw_op3 (input : Ptr) : SwapCpiFree (handleCloseReceipt input) := by
  unfold handleCloseReceipt
  refine SwapCpiFree.bind (sw_parseStrict2 _ _) fun _ => ?_
  unfold Query.Close.runNoClock Query.Close.run
  refine SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (sw_closeQuery _) fun a =>
    SwapCpiFree.bind (SwapCpiFree.pure 0) fun sl =>
    SwapCpiFree.bind (sw_scalar _) fun b =>
    SwapCpiFree.bind (SwapCpiFree.lamports _) fun lam =>
    SwapCpiFree.bind (SwapCpiFree.lamports _) fun dstLam =>
    SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun total => ?_
  rw [(closeAction.fields a sl b).valid]
  refine sw_wordStores _ _ ?_
  unfold Query.Close.tail AccountView.setLamports rawStoreU64
  exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => sw_log64 _ _ _ _ _

private theorem sw_op4 (input : Ptr) : SwapCpiFree (handleRequestWithdraw input) := by
  unfold handleRequestWithdraw
  refine SwapCpiFree.bind (sw_peekPoolKind _) fun kind => ?_
  unfold handleRequestWithdrawK
  refine SwapCpiFree.bind (sw_parseStrict4 _ _) fun _ => ?_
  unfold Query.Update.run
  refine SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (sw_quote kind _) fun a =>
    SwapCpiFree.bind sw_getClockSlot fun sl =>
    SwapCpiFree.bind (sw_scalar _) fun b => ?_
  rw [((requestAction kind).fields a sl b).valid]
  exact sw_wordStores _ _ (sw_log64 _ _ _ _ _)

private theorem sw_op5 (input : Ptr) : SwapCpiFree (handleCancelWithdraw input) := by
  unfold handleCancelWithdraw RecordAction.runEntry signedRecord
  refine SwapCpiFree.bind (sw_parseStrict2 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.isWritable _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.isSigner _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.dataLen _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU32 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind sw_getClockSlot fun sl => ?_
  rw [(cancelAction.fields sl).valid]
  exact sw_wordStores _ _ (sw_log64 _ _ _ _ _)

/-- Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), and 5 (`CancelWithdraw`) make ZERO CPI calls:
    `insCpiOkL` and `runInsCpiL` agree identically with `insOk` and `runIns` for ANY `cpi`/`linked`. -/
theorem ops345_linked_cpi_agnostic {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5) :
    insCpiOkL c pid ms sg ix cpi linked = insOk c pid ms sg ix ∧
    (runInsCpiL c pid ms sg ix cpi linked).accts = (runIns c pid ms sg ix).accts := by
  let sL : SvmState := { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked }
  have hSwS0 : swapCpi cpi linked (serializeTx c ms sg ix pid) = sL := rfl
  have hDisp (s : SvmState)
      (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size))
      (op : UInt8) (hByte : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = op) :
      InsuranceModule.dispatch ACC_MEM_LO s =
        (if op == 0 then handleInitPool ACC_MEM_LO
         else if op == 1 then handleDeposit ACC_MEM_LO
         else if op == 2 then handleWithdraw ACC_MEM_LO
         else if op == 3 then handleCloseReceipt ACC_MEM_LO
         else if op == 4 then handleRequestWithdraw ACC_MEM_LO
         else if op == 5 then handleCancelWithdraw ACC_MEM_LO
         else SolanaM.fail PErr.invalidInstruction) s := by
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
    have hReq : SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s = .ok () s := by
      unfold SolanaM.require
      rw [hGe1]
      rfl
    rw [CheckedDispatch.bind_ok hReq]
    have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s = .ok op s := by
      show SvmStep.ok (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s = .ok op s
      rw [hByte]
    rw [CheckedDispatch.bind_ok hLd]
  have hOp0 : (serializeTx c ms sg ix pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
    have hB := S.ixByte 0 hIx
    simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre, UInt64.toNat_zero] using hB
  have hOpC : sL.readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := hOp0
  have hSw : ∀ (m : SolanaM Unit), SwapCpiFree m →
      InsuranceModule.dispatch ACC_MEM_LO sL = m sL →
      InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        m (serializeTx c ms sg ix pid) →
      insCpiOkL c pid ms sg ix cpi linked = insOk c pid ms sg ix ∧
      (runInsCpiL c pid ms sg ix cpi linked).accts = (runIns c pid ms sg ix).accts := by
    intro m hm hDC hD0
    unfold insCpiOkL insOk runInsCpiL runIns executeChainTxn
    dsimp only
    change Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO sL) = _ ∧
      (match InsuranceModule.dispatch ACC_MEM_LO sL with
        | .ok () sPost => commitTx c ms sg sPost
        | .err _ _ => c).accts = _
    rw [hDC, hD0]
    cases hRes : m (serializeTx c ms sg ix pid) with
    | err e s' =>
      have hC := hm.err cpi linked hRes
      rw [hSwS0] at hC
      rw [hC]
      exact ⟨rfl, rfl⟩
    | ok u s' =>
      have hC := hm.ok cpi linked hRes
      rw [hSwS0] at hC
      rw [hC]
      refine ⟨rfl, ?_⟩
      exact congrArg Chain.accts (commitTx_eq_of_mem_eq c ms sg (s1 := swapCpi cpi linked s') (s2 := s') rfl)
  have hValidL : ValidSerializedInput sL ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq (s1 := serializeTx c ms sg ix pid) (s2 := sL) rfl
      (S.bounds.valid_input pid)
  have hC0 := hDisp sL hValidL _ hOpC
  have hD0 := hDisp _ (S.bounds.valid_input pid) _ hOp0
  rcases hOp with h3 | h4 | h5
  · rw [h3] at hC0 hD0
    exact hSw (handleCloseReceipt ACC_MEM_LO) (sw_op3 ACC_MEM_LO) hC0 hD0
  · rw [h4] at hC0 hD0
    exact hSw (handleRequestWithdraw ACC_MEM_LO) (sw_op4 ACC_MEM_LO) hC0 hD0
  · rw [h5] at hC0 hD0
    exact hSw (handleCancelWithdraw ACC_MEM_LO) (sw_op5 ACC_MEM_LO) hC0 hD0

/-- Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), and 5 (`CancelWithdraw`) make ZERO CPI calls:
    `insCpiOk` and `runInsCpi` agree identically with `insOk` and `runIns` for ANY `cpi`. -/
theorem ops345_cpi_agnostic {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5) :
    insCpiOk c pid ms sg ix cpi = insOk c pid ms sg ix ∧
    (runInsCpi c pid ms sg ix cpi).accts = (runIns c pid ms sg ix).accts := by
  have h := ops345_linked_cpi_agnostic (cpi := cpi) (linked := []) S hIx hOp
  have hEq : { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := [] } =
      serializeTxWithCpi c ms sg ix pid cpi := rfl
  unfold insCpiOkL runInsCpiL at h
  rw [hEq] at h
  exact h

/-! ### Part 2: Reusable Direct-Mode CPI Slot Frame Invariant -/

private theorem op_readPubkey_eq_of_bytes {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ k, k < 32 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadPubkey m1 p = memReadPubkey m2 p := by
  have hW (off : Nat) (hOff : off + 8 ≤ 32) :
      memReadU64 m1 (p + UInt64.ofNat off) = memReadU64 m2 (p + UInt64.ofNat off) := by
    let s1 : SvmState := { SvmState.empty with mem := m1 }
    let s2 : SvmState := { SvmState.empty with mem := m2 }
    have hEq : s1.readU64 (p + UInt64.ofNat off) = s2.readU64 (p + UInt64.ofNat off) := by
      refine readU64_eq_of_mem_eq fun k hk => ?_
      change m1 (p + UInt64.ofNat off + UInt64.ofNat k) =
        m2 (p + UInt64.ofNat off + UInt64.ofNat k)
      have hAdd : p + UInt64.ofNat off + UInt64.ofNat k = p + UInt64.ofNat (off + k) := by
        rw [UInt64.add_assoc, UInt64.ofNat_add]
      rw [hAdd]
      exact h (off + k) (by omega)
    rw [memReadU64_eq_readU64 (s := s1), memReadU64_eq_readU64 (s := s2)]
    exact hEq
  have h0 : memReadU64 m1 p = memReadU64 m2 p := by
    have h0' := hW 0 (by omega)
    change memReadU64 m1 (p + 0) = memReadU64 m2 (p + 0) at h0'
    rwa [UInt64.add_zero] at h0'
  have h8 : memReadU64 m1 (p + 8) = memReadU64 m2 (p + 8) := hW 8 (by omega)
  have h16 : memReadU64 m1 (p + 16) = memReadU64 m2 (p + 16) := hW 16 (by omega)
  have h24 : memReadU64 m1 (p + 24) = memReadU64 m2 (p + 24) := hW 24 (by omega)
  unfold memReadPubkey
  simp only [h0, h8, h16, h24]

/-- Post-state slot preservation properties for slot `i` relative to `serializeTxWithCpi`:
    1. If slot `i` initially has `owner = pid` and `pid ≠ calleeKey`, its `owner`, `dataLen`, and
       initial `data` bytes are unchanged and its `lamports` are non-decreasing.
    2. Under `CpiNoForgePid pid cpi`, if slot `i` initially had `owner ≠ pid`, it stays `≠ pid`. -/
structure SlotPostInv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (calleeKey : Pubkey) (i : Fin ms.length)
    (s : SvmState) : Prop where
  foreign :
    memReadPubkey (serializeTxWithCpi c ms sg ix pid cpi).mem
        (S.slots.slotPtr i.val + ABI.accOwnerOffset) = pid →
    pid ≠ calleeKey →
    AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) s
        (S.slots.slotPtr i.val + ABI.accOwnerOffset) 32 ∧
      AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) s
        (S.slots.slotPtr i.val + ABI.accDataLenOffset) 8 ∧
      AccMemUnchanged (serializeTxWithCpi c ms sg ix pid cpi) s
        (S.slots.dataPtr i.val) (UInt64.ofNat (S.slots.acct i).data.size) ∧
      (serializeTxWithCpi c ms sg ix pid cpi).readU64
        (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≤
      s.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset)
  noForge :
    CpiNoForgePid pid cpi →
    memReadPubkey (serializeTxWithCpi c ms sg ix pid cpi).mem
        (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid →
    memReadPubkey s.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid

/-- Pre-CPI invariant extending `SlotPostInv` with the Agave runtime metadata needed to step
    through `direct_cpi_slot_frame`. -/
structure SlotFrameInv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (calleeKey : Pubkey) (i : Fin ms.length)
    (s : SvmState) : Prop where
  direct : s.linkedCalleeProgs = []
  cpiEq : s.cpiHandler = cpi
  priv : s.callerSlotPrivileges =
    (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges
  dataLens : ∀ j : Fin ms.length,
    s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct j).data.size
  markers : ∀ j : Fin ms.length, s.mem (S.slots.slotPtr j.val) = ABI.nonDupMarker
  post : SlotPostInv (cpi := cpi) S calleeKey i s

theorem slotFrameInv_init {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (calleeKey : Pubkey) (i : Fin ms.length) :
    SlotFrameInv (cpi := cpi) S calleeKey i (serializeTxWithCpi c ms sg ix pid cpi) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro j
    have hF := (S.facts j.val j.isLt).dataLen
    exact hF
  · intro j
    exact (S.facts j.val j.isLt).marker
  · intro _ _
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, UInt64.le_refl _⟩
  · intro _ hNot
    exact hNot

theorem slotFrameInv_of_memDisj {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} {calleeKey : Pubkey} {i : Fin ms.length}
    {s t : SvmState} (hInv : SlotFrameInv (cpi := cpi) S calleeKey i s)
    (hDirect : t.linkedCalleeProgs = s.linkedCalleeProgs)
    (hCpi : t.cpiHandler = s.cpiHandler)
    (hPriv : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (hHeaders : ∀ j : Fin ms.length, ∀ x : Ptr,
      (S.slots.slotPtr j.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr j.val).toNat + 88 →
      t.mem x = s.mem x)
    (hSlotI : ∀ x : Ptr,
      (S.slots.dataPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.dataPtr i.val).toNat + (S.slots.acct i).data.size →
      t.mem x = s.mem x) :
    SlotFrameInv (cpi := cpi) S calleeKey i t := by
  have hInf : ∀ j : Fin ms.length,
      (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size < 2 ^ 64 := by
    intro j
    have := (S.slots.slot_info (S.nonDup j)).2.1
    omega
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hOwnNW : ∀ j : Fin ms.length,
      (S.slots.slotPtr j.val + ABI.accOwnerOffset).toNat = (S.slots.slotPtr j.val).toNat + 40 := by
    intro j
    have := hInf j
    exact u64_add_toNat_noWrap (by omega)
  have hLamNW : ∀ j : Fin ms.length,
      (S.slots.slotPtr j.val + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j.val).toNat + 72 := by
    intro j
    have := hInf j
    exact u64_add_toNat_noWrap (by omega)
  have hLenNW : ∀ j : Fin ms.length,
      (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 := by
    intro j
    have := hInf j
    exact u64_add_toNat_noWrap (by omega)
  have hDataSizeLt : (S.slots.acct i).data.size < 2 ^ 64 := by
    have := hInf i
    omega
  have hDataSizeToNat : (UInt64.ofNat (S.slots.acct i).data.size).toNat =
      (S.slots.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hDataSizeLt]
  have hU64Hdr : ∀ (j : Fin ms.length) (off : UInt64), off.toNat + 8 ≤ 88 →
      t.readU64 (S.slots.slotPtr j.val + off) = s.readU64 (S.slots.slotPtr j.val + off) := by
    intro j off hOff
    have hInfJ := hInf j
    have hBaseNW : (S.slots.slotPtr j.val + off).toNat =
        (S.slots.slotPtr j.val).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + off) (b := UInt64.ofNat k)
      (by omega)
    exact hHeaders j _ (by omega) (by omega)
  refine ⟨hDirect.trans hInv.direct, hCpi.trans hInv.cpiEq, hPriv.trans hInv.priv, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro j
    rw [hU64Hdr j ABI.accDataLenOffset (by decide)]
    exact hInv.dataLens j
  · intro j
    exact (hHeaders j _ (Nat.le_refl _) (by omega)).trans (hInv.markers j)
  · intro hOwn hNe
    obtain ⟨h1, h2, h3, h4⟩ := hInv.post.foreign hOwn hNe
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    refine ⟨fun x hx => (h1 x hx).trans (hHeaders i x (by
        unfold inSpan at hx
        have := hOwnNW i
        omega) (by
        unfold inSpan at hx
        have := hOwnNW i
        omega)).symm,
      fun x hx => (h2 x hx).trans (hHeaders i x (by
        unfold inSpan at hx
        have := hLenNW i
        omega) (by
        unfold inSpan at hx
        have := hLenNW i
        omega)).symm,
      fun x hx => (h3 x hx).trans (hSlotI x (by
        unfold inSpan at hx
        omega) (by
        unfold inSpan at hx
        omega)).symm, ?_⟩
    rw [hU64Hdr i ABI.accLamportsOffset (by decide)]
    exact h4
  · intro hNF hNot
    have hPkEq : memReadPubkey t.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) =
        memReadPubkey s.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) := by
      refine op_readPubkey_eq_of_bytes fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOwnI := hOwnNW i
      have hInfI := hInf i
      have hNW := u64_add_toNat_noWrap (a := S.slots.slotPtr i.val + ABI.accOwnerOffset)
        (b := UInt64.ofNat k) (by omega)
      exact hHeaders i _ (by omega) (by omega)
    rw [hPkEq]
    exact hInv.post.noForge hNF hNot

theorem slotFrameInv_of_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} {calleeKey : Pubkey} {i : Fin ms.length}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hInv : SlotFrameInv (cpi := cpi) S calleeKey i s)
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hInfosStack : infosPtr.toNat + 56 * infosLen.toNat ≤ STACK_MEM_HI.toNat)
    (hCallee : memReadPubkey s.mem (memReadU64 s.mem ixPtr) = calleeKey)
    (hLen9 : memReadU64 s.mem (ixPtr + 32) = 9)
    (hOpLiq : let dp := memReadU64 s.mem (ixPtr + 24)
      s.mem dp = IxOp.depositInsurance ∨ s.mem dp = IxOp.withdrawInsurance ∨
      s.mem dp = IxOp.depositBuffer ∨ s.mem dp = IxOp.withdrawBuffer)
    (hClean : CpiInfosClean s.mem (decodeCpiInfos s.mem infosPtr infosLen.toNat)) :
    SlotPostInv (cpi := cpi) S calleeKey i t := by
  have hFrame := direct_cpi_slot_frame S hRun hInv.direct hInv.priv hInfosStack hInv.dataLens i
  refine ⟨?_, ?_⟩
  · intro hOwn hNe
    obtain ⟨h1, h2, h3, h4⟩ := hInv.post.foreign hOwn hNe
    have hOwnS : memReadPubkey s.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) = pid := by
      have hEq : memReadPubkey s.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) =
          memReadPubkey (serializeTxWithCpi c ms sg ix pid cpi).mem
            (S.slots.slotPtr i.val + ABI.accOwnerOffset) := by
        have hInfI := (S.slots.slot_info (S.nonDup i)).2.1
        have hOwnNWI : (S.slots.slotPtr i.val + ABI.accOwnerOffset).toNat =
            (S.slots.slotPtr i.val).toNat + 40 :=
          u64_add_toNat_noWrap (by
            have : ABI.accOwnerOffset.toNat = 40 := rfl
            omega)
        refine op_readPubkey_eq_of_bytes fun k hk => ?_
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hIn : inSpan (S.slots.slotPtr i.val + ABI.accOwnerOffset) 32
            (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat k) := by
          unfold inSpan
          have hNW := u64_add_toNat_noWrap (a := S.slots.slotPtr i.val + ABI.accOwnerOffset)
            (b := UInt64.ofNat k) (by omega)
          have : (32 : UInt64).toNat = 32 := rfl
          omega
        exact (h1 _ hIn).symm
      exact hEq.trans hOwn
    obtain ⟨f1, f2, f3, f4⟩ := hFrame.1 (by
      rw [hOwnS, hCallee]
      exact hNe)
    exact ⟨fun x hx => (h1 x hx).trans (f1 x hx),
      fun x hx => (h2 x hx).trans (f2 x hx),
      fun x hx => (h3 x hx).trans (f3 x hx),
      UInt64.le_trans h4 f4⟩
  · intro hNF hNot
    exact hFrame.2 (hInv.cpiEq.symm ▸ hNF) hLen9 hOpLiq hClean (hInv.post.noForge hNF hNot)

theorem slotPostInv_of_memEq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} {calleeKey : Pubkey} {i : Fin ms.length}
    {s t : SvmState} (hPost : SlotPostInv (cpi := cpi) S calleeKey i s) (hMem : t.mem = s.mem) :
    SlotPostInv (cpi := cpi) S calleeKey i t := by
  refine ⟨?_, ?_⟩
  · intro hOwn hNe
    obtain ⟨h1, h2, h3, h4⟩ := hPost.foreign hOwn hNe
    refine ⟨fun x hx => (h1 x hx).trans (congrFun hMem.symm x),
      fun x hx => (h2 x hx).trans (congrFun hMem.symm x),
      fun x hx => (h3 x hx).trans (congrFun hMem.symm x), ?_⟩
    have hR : t.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) =
        s.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) :=
      readU64_eq_of_mem_eq (fun _ _ => congrFun hMem _)
    rw [hR]
    exact h4
  · intro hNF hNot
    rw [hMem]
    exact hPost.noForge hNF hNot

theorem slotPostInv_commit_live {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} {calleeKey : Pubkey} {i : Fin ms.length}
    {sPost : SvmState} (hPost : SlotPostInv (cpi := cpi) S calleeKey i sPost)
    {a : ChainAcct} (hLk : c.accts (ms[i.val]'i.isLt).key = some a)
    (hOwn : a.owner = pid) (hLive : a.lamports ≠ 0) (hNe : pid ≠ calleeKey) :
    ∃ a', (commitTx c ms sg sPost).accts (ms[i.val]'i.isLt).key = some a' ∧
      a'.owner = pid ∧ a'.data = a.data := by
  have hAcctEq : S.slots.acct i = a := by
    unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
    rw [hLk]
  have hS0Mem : (serializeTxWithCpi c ms sg ix pid cpi).mem = S.slots.sPre.mem := rfl
  have hOwn0 : memReadPubkey (serializeTxWithCpi c ms sg ix pid cpi).mem
      (S.slots.slotPtr i.val + ABI.accOwnerOffset) = pid := by
    rw [hS0Mem]
    have hF := (S.facts i.val i.isLt).owner
    rw [hAcctEq, hOwn] at hF
    exact hF
  obtain ⟨h1, h2, h3, h4⟩ := hPost.foreign hOwn0 hNe
  rw [hAcctEq] at h3
  have h1' : AccMemUnchanged S.slots.sPre sPost
      (S.slots.slotPtr i.val + ABI.accOwnerOffset) 32 :=
    fun x hx => (congrFun hS0Mem.symm x).trans (h1 x hx)
  have h2' : AccMemUnchanged S.slots.sPre sPost
      (S.slots.slotPtr i.val + ABI.accDataLenOffset) 8 :=
    fun x hx => (congrFun hS0Mem.symm x).trans (h2 x hx)
  have h3' : AccMemUnchanged S.slots.sPre sPost
      (S.slots.dataPtr i.val) (UInt64.ofNat a.data.size) :=
    fun x hx => (congrFun hS0Mem.symm x).trans (h3 x hx)
  have h4' : S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≤
      sPost.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) := by
    have hR : S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) =
        (serializeTxWithCpi c ms sg ix pid cpi).readU64
          (S.slots.slotPtr i.val + ABI.accLamportsOffset) :=
      readU64_eq_of_mem_eq (fun _ _ => congrFun hS0Mem.symm _)
    rw [hR]
    exact h4
  obtain ⟨a', hA', hO', hD'⟩ := commitTx_slot_preserve_live S i hLk hLive h1' h2' h3' h4'
  exact ⟨a', hA', hO'.trans hOwn, hD'⟩

theorem slotPostInv_commit_non_pid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    {S : LocalTxSetup c ms sg ix pid} {calleeKey : Pubkey} {i : Fin ms.length}
    {sPost : SvmState} (hPost : SlotPostInv (cpi := cpi) S calleeKey i sPost)
    (hNF : CpiNoForgePid pid cpi) (hPidNz : pid ≠ Pubkey.zero)
    (hPre : ∀ a, c.accts (ms[i.val]'i.isLt).key = some a → a.owner ≠ pid) :
    ∀ a', (commitTx c ms sg sPost).accts (ms[i.val]'i.isLt).key = some a' → a'.owner ≠ pid := by
  have hS0Mem : (serializeTxWithCpi c ms sg ix pid cpi).mem = S.slots.sPre.mem := rfl
  have hOwn0Ne : memReadPubkey (serializeTxWithCpi c ms sg ix pid cpi).mem
      (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid := by
    rw [hS0Mem]
    have hF := (S.facts i.val i.isLt).owner
    have hA : (S.slots.acct i).owner ≠ pid := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty
      cases hLk : c.accts (ms[i.val]'i.isLt).key with
      | none => exact hPidNz.symm
      | some a => exact hPre a hLk
    exact fun hEq => hA (hF.symm.trans hEq)
  exact commitTx_slot_preserve_non_pid S i hPre (hPost.noForge hNF hOwn0Ne)

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
