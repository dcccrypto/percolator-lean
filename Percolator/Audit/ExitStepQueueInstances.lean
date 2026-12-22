import Percolator.Audit.ExitStepCorollaries
import Percolator.Insurance.Audit.Insurance
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Vault.Proofs.Vault
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ExitStepQueueInstances

`ExitStepIff … (eff := none)` instances (`percolator-lean#330` B1, queue ops) over the real dispatchers:
Insurance Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), 5 (`CancelWithdraw`) and Vault Op 6
(`CancelWithdrawVault`). Each takes only the distinct-prefix premise, with alias and short-account-list
rejection. Vault Op 5 is in `Percolator.Audit.ExitStepVaultRequest`, the cancel then re-request chains are
in `Percolator.Audit.ExitStepQueueChains`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-! ### 1. Generic glue -/

/-- A non-CPI `ExitStepIff` from the raw dispatcher: success iff `En`, the exact commit on success, and no
    success on an aliased or short prefix. Rollback follows from `commitStep`. -/
theorem exitStep_of_queue {n : Nat} (prog : Ptr → SolanaM Unit) (op : UInt8)
    (Pre En : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct))
    (main : ∀ c pid ms sg ix (_ : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length),
      0 < ix.size → byteArrayRead ix 0 = op →
      let x := Query.inputs c ms sg ix pid (prefixIndex n hLen)
      Pre x ⟨pid, ms, sg⟩ c →
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔ En x ⟨pid, ms, sg⟩ c) ∧
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
        (executeChainTxn c pid prog ms sg ix).accts = Eff x ⟨pid, ms, sg⟩ c))
    (dup : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      n ≤ ms.length → StrictInput.Aliased n ms →
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false)
    (short : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      ms.length < n → Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false) :
    ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) Pre En none Eff := by
  have hok : ∀ c pid ms sg ix, ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix =
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) := fun c pid ms sg ix => by
    simp only [ProgramDispatch.ok, ProgramDispatch.exec, serializeTxWithCpi_default]
  have hrun : ∀ c pid ms sg ix, ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix =
      executeChainTxn c pid prog ms sg ix := fun c pid ms sg ix => by
    simp only [ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]
    rfl
  have back : ∀ c pid ms sg ix, Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false →
      (executeChainTxn c pid prog ms sg ix).accts = c.accts := fun c pid ms sg ix h => by
    cases hr : prog ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u t =>
      rw [hr] at h
      cases h
    | err e t => simp only [executeChainTxn, hr]
  have reject : ∀ c pid ms sg ix, Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false →
      ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = false ∧
        (ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix).accts = c.accts := fun c pid ms sg ix h =>
    ⟨(hok ..).trans h, (congrArg Chain.accts (hrun ..)).trans (back _ _ _ _ _ h)⟩
  refine ⟨?_, fun c pid ms sg ix hB hPos hOp hDup => ?_,
    fun c pid ms sg ix hB hPos hOp h => reject _ _ _ _ _ (short c pid ms sg ix hB hPos hOp h)⟩
  · intro c pid ms sg ix S hPos hOp idx x s hPre
    have h := main c pid ms sg ix S.toStrict S.lenLe hPos hOp hPre
    simp only [SplPre, and_true, hok, hrun]
    refine ⟨h.1, ?_, fun hN => back _ _ _ _ _ (Bool.eq_false_iff.mpr (mt h.1.mp hN)), fun hE => h.2 (h.1.mpr hE)⟩
    rw [Bool.eq_false_iff]
    exact not_congr h.1
  · obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    exact reject _ _ _ _ _ (dup c pid ms sg ix hB hPos hOp hLen hAl)

theorem of_outcome {K : Contract} {s : Scope} {c : Chain} {ok : Bool} {acc : Pubkey → Option ChainAcct}
    {En : Prop} (h : K.Outcome (fun _ _ => False) s c ok acc)
    (hEn : K.Enabled (fun _ _ => False) s c.acctOrEmpty ↔ En) :
    (ok = true ↔ En) ∧ (ok = true → acc = K.commit s c) :=
  ⟨h.1.trans hEn, fun ht => h.2.trans (by simp only [ht, ↓reduceIte])⟩

/-- Restrict transaction inputs to a handler's account positions. -/
def reIdx {ι κ : Type} (f : ι → κ) (x : Query.Inputs κ) : Query.Inputs ι :=
  ⟨fun i => x.key (f i), fun i => x.acct (f i), fun i => x.writable (f i), fun i => x.signer (f i), x.ix, x.pid⟩

/-! ### 3. Insurance queue ops (`InsuranceModule.dispatch`) -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)

/-- The compiled insurance program with the classic CPI runtime. -/
def insDispatch : ProgramDispatch := ⟨InsuranceModule.dispatch, defaultCpiHandler⟩

/-- Exact Op 5 guard. -/
def InsCancelEnabled (x : Query.Inputs (Fin 2)) (c : Chain) : Prop :=
  x.writable 0 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧ (recOf c (x.key 0)).magic = MAGIC_INS_RECPT ∧
    (recOf c (x.key 0)).owner = x.key 1

/-- **Insurance Op 5** `CancelWithdraw`. -/
theorem insCancel_exitStep :
    ExitStepIff insDispatch 5 (fun _ : Fin 2 => .distinct) (fun _ _ _ => True) (fun x _ c => InsCancelEnabled x c) none
      (fun x s c => (cancelContract c (x.key 0) (x.key 1)).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · match ms, hLen, S with
    | r :: o :: rest, _, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, false, false⟩
      have out := cancel_refines (receipt := r.key) (owner := o.key) (q := q) S hOp
      refine of_outcome (K := cancelContract c r.key o.key) out
        ((cancel_enabled (receipt := r.key) (owner := o.key) (q := q)).trans ?_)
      exact ⟨fun h => ⟨h.1, decide_eq_true h.2.1, h.2.2⟩, fun h => ⟨h.1, of_decide_eq_true h.2.1, h.2.2⟩⟩
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCancelWithdraw RecordAction.runEntry
    exact succeeded_false_of_parse (parseStrict2_alias hB hLen hAl _)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCancelWithdraw RecordAction.runEntry
    exact succeeded_false_of_parse (parseStrict2_short hB short _ rfl)

private def closePos : ClosePos → Fin 2 | .receipt => 0 | .owner => 1

/-- Exact Op 3 guard. -/
def InsCloseEnabled (x : Query.Inputs (Fin 2)) (c : Chain) : Prop :=
  1 ≤ x.ix.size ∧ (x.acct 1).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64 ∧ x.key 0 ≠ x.key 1 ∧
    x.writable 0 = true ∧ x.writable 1 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧ (recOf c (x.key 0)).magic = MAGIC_INS_RECPT ∧
    (recOf c (x.key 0)).owner = x.key 1 ∧ (recOf c (x.key 0)).shares = 0

/-- **Insurance Op 3** `CloseReceipt`. -/
theorem insClose_exitStep :
    ExitStepIff insDispatch 3 (fun _ : Fin 2 => .distinct) (fun _ _ _ => True) (fun x _ c => InsCloseEnabled x c) none
      (fun x s c => (closeAction.model (reIdx closePos x) 0).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · match ms, hLen, S with
    | r :: o :: rest, hLen, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, false, false⟩
      have hIn : reIdx closePos x = closeInput c pid r.key o.key sg ix q := by
        have h : closeIndex q = fun i => prefixIndex 2 hLen (closePos i) := funext fun i => by
            cases i
            all_goals rfl
        unfold closeInput
        rw [h]
        rfl
      have out := close_refines (receipt := r.key) (owner := o.key) (q := q) S hOp
      rw [hIn]
      refine of_outcome out ((close_enabled S).trans ?_)
      exact ⟨fun ⟨a, b, d, e, f, g, h⟩ => ⟨a, b, d, e, f, decide_eq_true g, h⟩,
        fun ⟨a, b, d, e, f, g, h⟩ => ⟨a, b, d, e, f, of_decide_eq_true g, h⟩⟩
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCloseReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCloseReceipt
    exact succeeded_false_of_parse (parseStrict2_alias hB hLen hAl _)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCloseReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCloseReceipt
    exact succeeded_false_of_parse (parseStrict2_short hB short _ rfl)

def insReqPos : Percolator.InsuranceModule.Pos → Fin 4 | .pool => 0 | .receipt => 1 | .owner => 2 | .mkt => 3

/-- Op 4's query at the pool's own kind. -/
abbrev insReqAction (x : Query.Inputs (Fin 4)) (c : Chain) := requestAction (poolOf c (x.key 0)).kind

/-- Exact Op 4 guard: the handler's own query and arithmetic accept. -/
def InsRequestEnabled (x : Query.Inputs (Fin 4)) (c : Chain) : Prop :=
  ∃ fs, (insReqAction x c).eval (reIdx insReqPos x) c.slot = .ok fs

theorem insReq_input (c : Chain) (pid : Pubkey) (p r o m : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (h4 : 4 ≤ (p :: r :: o :: m :: rest).length) :
    reIdx insReqPos (Query.inputs c (p :: r :: o :: m :: rest) sg ix pid (prefixIndex 4 h4)) =
      requestInput c pid p.key r.key o.key m.key sg ix
        ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩ := by
  have h : requestIndex ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩ =
      fun i => prefixIndex 4 h4 (insReqPos i) := funext fun i => by
    cases i
    all_goals rfl
  unfold requestInput
  rw [h]
  rfl

/-- Op 4 peeks at the pool kind before it parses, so both rejection arms reduce to the parser. -/
private theorem insReq_reject {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (hOp : byteArrayRead ix 0 = 4)
    (hFail : ∀ r t, Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c ms sg ix pid) ≠ .ok r t) :
    Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = false := by
  have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hPeek : ∃ k, peekPoolKind ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok k (serializeTx c ms sg ix pid) := by
    unfold peekPoolKind
    rw [bind_ok hv.parseIxOnly_valid]
    dsimp only
    rw [bind_ok (TxForward.fwd_dataLen ..).run]
    split
    all_goals exact ⟨_, rfl⟩
  obtain ⟨k, hK⟩ := hPeek
  rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    handleRequestWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
  unfold handleRequestWithdraw
  rw [bind_ok hK]
  unfold handleRequestWithdrawK
  exact succeeded_false_of_parse hFail

/-- **Insurance Op 4** `RequestWithdraw`. -/
theorem insRequest_exitStep :
    ExitStepIff insDispatch 4 (fun _ : Fin 4 => .distinct) (fun _ _ _ => True) (fun x _ c => InsRequestEnabled x c) none
      (fun x s c => ((insReqAction x c).model (reIdx insReqPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · match ms, hLen, S with
    | p :: r :: o :: m :: rest, hLen, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩
      have hIn : reIdx insReqPos x = requestInput c pid p.key r.key o.key m.key sg ix q :=
        insReq_input c pid p r o m rest sg ix hLen
      have out := request_refines (pool := p.key) (receipt := r.key) (owner := o.key) (mkt := m.key) (q := q) S hOp
      unfold InsRequestEnabled
      rw [hIn]
      refine of_outcome out ?_
      exact Query.Update.enabled (requestAction (poolOf c p.key).kind) (request_layout _) (c := c)
        (ms := requestMetas p.key r.key o.key m.key q) (sg := sg) (ix := ix) (pid := pid) (requestIndex q) c.slot
  · exact insReq_reject hB hOp (parseStrict4_alias hB hLen hAl _)
  · exact insReq_reject hB hOp (parseStrict4_short hB short _ rfl)

end Insurance

/-! ### 4. Vault queue ops (`PercolatorVault.dispatch`) -/

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs

/-- The compiled vault program with the classic CPI runtime. -/
def pvDispatch : ProgramDispatch := ⟨PercolatorVault.dispatch, defaultCpiHandler⟩

def pvCanPos : CancelPos → Fin 3 | .vault => 0 | .receipt => 1 | .owner => 2

/-- Exact Op 6 guard. -/
def PvCancelEnabled (x : Query.Inputs (Fin 3)) (c : Chain) : Prop :=
  ∃ fs, PercolatorVault.cancelAction.eval (reIdx pvCanPos x) c.slot = .ok fs

/-- **Vault Op 6** `CancelWithdrawVault`. -/
theorem pvCancel_exitStep : ExitStepIff pvDispatch 6 (fun _ : Fin 3 => .distinct) (fun _ _ _ => True)
      (fun x _ c => PvCancelEnabled x c) none
      (fun x s c => (PercolatorVault.cancelAction.model (reIdx pvCanPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · intro x _
    let index : CancelPos → Fin ms.length := fun i => prefixIndex 3 hLen (pvCanPos i)
    have op := StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI
    have route : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
        PercolatorVault.cancelAction.run PercolatorVault.getClockSlot (Query.slotCursor S.slots index)
          S.slots.sPre := by
      refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op).trans ?_
      change handleCancelWithdrawVault ACC_MEM_LO S.slots.sPre = _
      unfold handleCancelWithdrawVault
      rw [bind_ok (TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts hLen (fun j hj => S.full j hj)).run]
      dsimp only
      exact congrArg (fun cur => PercolatorVault.cancelAction.run PercolatorVault.getClockSlot cur S.slots.sPre) (by
        congr 1
        funext i
        cases i
        all_goals rfl)
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
    have ver := Query.Update2.verifySlots PercolatorVault.cancelAction cancelWithdrawVault_safe
      cancelWithdrawVault_bounded S.slots index (fun i => S.full _ (pvCanPos i).isLt) STACK_MEM_HI c.slot
      ck.1 route
    exact of_outcome (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)
      (PercolatorVault.cancelAction.enabled cancelWithdrawVault_safe index c.slot)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    unfold handleCancelWithdrawVault
    exact succeeded_false_of_parse (parseStrict3_alias hB hLen hAl _)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    unfold handleCancelWithdrawVault
    exact succeeded_false_of_parse (parseStrict3_short hB short _ rfl)

end Vault

end Percolator.Audit
