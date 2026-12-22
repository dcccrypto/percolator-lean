import Percolator.Audit.ExitStepVaultRequest
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.TypedCertifiedPercolatorVault

/-!
# Percolator.Audit.ExitStepReadback

Short readings of the queue-op `ExitStepIff` instances (`percolator-lean#343`). The success direction
passes both rejection arms, so each corollary reads the signer, the key bindings and the written fields
from `ProgramDispatch.ok = true` alone.
-/

set_option autoImplicit false

namespace Percolator.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.HandlerCpiWriteback (words_apply_other)
open LeanSVM.Verify.MathSpecs
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-! ### 1. Generic readback -/

/-- A successful run of an instance with no extra precondition satisfies `Enabled` and commits `Eff`. -/
theorem ExitStepIff.ok_exit {n : Nat} {P : ProgramDispatch} {op : UInt8} {roles : Fin n → DupRole}
    {Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIff P op roles (fun _ _ _ => True) Enabled none Eff) (hwf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hOk : P.ok c pid ms sg ix = true) :
    ∃ S : PrefixWithDup n roles c ms sg ix pid,
      let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
      Enabled x ⟨pid, ms, sg⟩ c ∧ (P.run c pid ms sg ix).accts = Eff x ⟨pid, ms, sg⟩ c := by
  have S := h.prefix_of_ok hwf hB hPos hOp hOk
  have main := h.1 c pid ms sg ix S hPos hOp trivial
  have en := main.1.mp hOk
  exact ⟨S, en.1, main.2.2.2 en⟩

/-- A surviving writable account holds the working database's value. -/
theorem commit_apply {K : Contract} {s : Scope} {c : Chain} {k : Pubkey} {a : ChainAcct}
    (wr : metaIsWritable s.metas k = true) (h : K.commit s c k = some a) : a = K.apply c.acctOrEmpty k := by
  simp only [Contract.commit, wr, ↓reduceIte] at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- A surviving account the contract does not touch keeps its value. -/
theorem commit_frame {K : Contract} {s : Scope} {c : Chain} {k : Pubkey} {a : ChainAcct}
    (same : K.apply c.acctOrEmpty k = c.acctOrEmpty k) (h : K.commit s c k = some a) : a = c.acctOrEmpty k := by
  cases wr : metaIsWritable s.metas k
  · simp only [Contract.commit, wr, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Chain.acctOrEmpty, h]
  · exact (commit_apply wr h).trans same

/-! ### 2. Insurance Ops 5 and 4 -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- The receipt after `CancelWithdraw`, read back from the committed bytes. -/
theorem insCancel_rec (c : Chain) (r o : Pubkey) (size : (c.acctOrEmpty r).data.size = 136) :
    InsReceipt.readBytes ((cancelContract c r o).apply c.acctOrEmpty r).data =
      { recOf c r with pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  simp (disch := first | omega | (simp [patch_size, size])) [recOf, InsReceipt.readBytes, cancelContract,
    Record.model, cancelAction, Writes.put, Writes.nil, Contract.words, Contract.apply,
    InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
    InsRecOff.exitCapPayout, InsRecOff.startSlot, InsReceipt.magicOff, InsReceipt.bucketOff,
    InsReceipt.sharesOff, InsReceipt.poolOff, InsReceipt.ownerOff, InsReceipt.depositSlotOff,
    InsReceipt.pendingOff, InsReceipt.unlockOff, InsReceipt.startSlotOff, InsReceipt.requestSlotOff,
    InsReceipt.exitCapOff, InsReceipt.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- The checks and writes behind an accepted `RequestWithdraw`. -/
theorem insReq_inv {x : Query.Inputs (Fin 4)} {c : Chain} (h : InsRequestEnabled x c) :
    x.writable 1 = true ∧ x.signer 2 = true ∧ 136 ≤ (x.acct 1).data.size ∧
      byteArrayReadPubkey (x.acct 1).data 48 = x.key 2 ∧
      ∃ delay cap, ((insReqAction x c).model (reIdx insReqPos x) c.slot) =
        .words (x.key 1) [(88, ixReq x.ix), (112, c.slot), (96, delay), (120, cap)] := by
  obtain ⟨fs, en⟩ := h
  have en' := en
  obtain ⟨_, q, read, unlock, _, rfl⟩ := (Query.Update.eval_ok ..).mp en
  svm_query_ok [requestAction, quote] at read
  obtain ⟨wr, sig, _, _, size, _, _, bound, _, _, _, _, _, _, _, _, cap, _, rfl⟩ := read
  refine ⟨wr, sig, ?_, of_decide_eq_true bound, unlock, cap, ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat size).symm) (UInt64.toNat_ofNat' .. ▸ Nat.mod_le ..)
  · simp only [Query.Update.model, en', Query.Update.contract]
    rfl

/-- The receipt after `RequestWithdraw`, read back from the committed bytes. -/
theorem insReq_rec (db : AccountDb) (r : Pubkey) (req slot delay cap : UInt64) (size : 136 ≤ (db r).data.size) :
    InsReceipt.readBytes ((Contract.words r [(88, req), (112, slot), (96, delay), (120, cap)]).apply db r).data =
      { InsReceipt.readBytes (db r).data with
        pending := req, requestSlot := slot, unlock := delay, exitCap := cap } := by
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [InsReceipt.readBytes, Contract.words, Contract.apply,
    InsReceipt.magicOff, InsReceipt.bucketOff, InsReceipt.sharesOff, InsReceipt.poolOff, InsReceipt.ownerOff,
    InsReceipt.depositSlotOff, InsReceipt.pendingOff, InsReceipt.unlockOff, InsReceipt.startSlotOff,
    InsReceipt.requestSlotOff, InsReceipt.exitCapOff, InsReceipt.minSharesOff, patch_pk_disjoint,
    patch_u32_disjoint, HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- Op 5: the owner signs for their own receipt, the queue is cleared and `startSlot` reset. -/
theorem ins_cancel_effect {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hOk : insDispatch.ok c pid ms sg ix = true) :
    ∃ r o rest, ms = r :: o :: rest ∧ o.key ∈ sg ∧ (c.acctOrEmpty r.key).owner = pid ∧
      (recOf c r.key).owner = o.key ∧ ∀ a, (insDispatch.run c pid ms sg ix).accts r.key = some a →
        InsReceipt.readBytes a.data =
          { recOf c r.key with pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  obtain ⟨S, ⟨wr, sig, own, size, _, bound⟩, eff⟩ :=
    insCancel_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
  match ms, S.lenLe, wr, sig, own, size, bound, eff with
  | r :: o :: rest, _, wr, sig, own, size, bound, eff =>
    refine ⟨r, o, rest, rfl, of_decide_eq_true sig, own, bound, fun a ha => ?_⟩
    rw [commit_apply (s := ⟨pid, r :: o :: rest, sg⟩) (k := r.key) wr (eff ▸ ha :)]
    exact insCancel_rec c r.key o.key (size.trans (by decide))

/-- Op 4: the owner signs, only the receipt changes, and it records the request. -/
theorem insRequest_receipt_ni {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hOk : insDispatch.ok c pid ms sg ix = true) :
    ∃ p r o m rest, ms = p :: r :: o :: m :: rest ∧ o.key ∈ sg ∧ (recOf c r.key).owner = o.key ∧
      (∀ k, k ≠ r.key → ∀ a, (insDispatch.run c pid ms sg ix).accts k = some a → a = c.acctOrEmpty k) ∧
      ∀ a, (insDispatch.run c pid ms sg ix).accts r.key = some a →
        (InsReceipt.readBytes a.data).owner = o.key ∧ (InsReceipt.readBytes a.data).pending = ixReq ix ∧
        (InsReceipt.readBytes a.data).requestSlot = c.slot := by
  obtain ⟨S, en, eff⟩ := insRequest_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
  match ms, S.lenLe, en, eff with
  | p :: r :: o :: m :: rest, _, en, eff =>
    obtain ⟨wr, sig, size, bound, delay, cap, model⟩ := insReq_inv en
    have eff := eff.trans (congrArg (fun K : Contract => K.commit ⟨pid, p :: r :: o :: m :: rest, sg⟩ c) model)
    refine ⟨p, r, o, m, rest, rfl, of_decide_eq_true sig, bound, fun k ne a ha => ?_, fun a ha => ?_⟩
    · exact commit_frame (HandlerCpiWriteback.words_apply_other _ _ _ _ ne) (eff ▸ ha :)
    · rw [commit_apply (s := ⟨pid, p :: r :: o :: m :: rest, sg⟩) (k := r.key) wr (eff ▸ ha :)]
      have e := insReq_rec c.acctOrEmpty r.key (ixReq ix) c.slot delay cap size
      exact ⟨(congrArg (·.owner) e).trans bound, congrArg (·.pending) e, congrArg (·.requestSlot) e⟩

end Insurance

/-! ### 3. Vault Op 6 -/

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd

/-- The checks and writes behind an accepted `CancelWithdrawVault`. -/
theorem pvCancel_inv {x : Query.Inputs (Fin 3)} {c : Chain} (h : PvCancelEnabled x c) :
    x.writable 1 = true ∧ x.signer 2 = true ∧ x.key 0 ≠ x.key 1 ∧ 152 ≤ (x.acct 1).data.size ∧
      byteArrayReadPubkey (x.acct 1).data 8 = x.key 0 ∧ byteArrayReadPubkey (x.acct 1).data 40 = x.key 2 ∧
      ∃ total cum, (PercolatorVault.cancelAction.model (reIdx pvCanPos x) c.slot) =
        .seq (.words (x.key 0) [(296, total)])
          (.words (x.key 1) [(136, cum), (144, c.slot), (88, 0), (112, 0), (96, 0), (120, 0), (104, c.slot)]) := by
  obtain ⟨⟨f1, f2⟩, en⟩ := h
  have en' := en
  obtain ⟨_, q, read, b, _, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp en
  svm_query_ok [cancelAction, cancelQuery] at read
  obtain ⟨ne, _, wr, sig, _, _, size, _, vault, owner, rfl⟩ := read
  refine ⟨wr, sig, ?_, ?_, of_decide_eq_true vault, of_decide_eq_true owner, b.newPend, b.newCum, ?_⟩
  · exact of_decide_eq_false (Bool.not_eq_true' _ ▸ ne)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat size).symm) (UInt64.toNat_ofNat' .. ▸ Nat.mod_le ..)
  · simp only [Query.Update2.model, en', Query.Update2.contract]
    rfl

/-- The receipt after the writes of an exit-queue transaction on the vault and receipt. -/
theorem pvQueue_rec (db : AccountDb) (v r : Pubkey) (total cum slot : UInt64) (ne : r ≠ v)
    (size : 152 ≤ (db r).data.size) :
    PvRec.readBytes ((Contract.seq (.words v [(296, total)]) (.words r
      [(136, cum), (144, slot), (88, 0), (112, 0), (96, 0), (120, 0), (104, slot)])).apply db r).data =
      { PvRec.readBytes (db r).data with
        cum := cum, lastAccrual := slot, pending := 0, requestSlot := 0, unlock := 0, exitCap := 0,
        startSlot := slot } := by
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [PvRec.readBytes, Contract.words, Contract.apply, ne,
    PvRec.magicOff, PvRec.vaultOff, PvRec.ownerOff, PvRec.sharesOff, PvRec.lastDepositOff, PvRec.pendingOff,
    PvRec.unlockOff, PvRec.startSlotOff, PvRec.requestSlotOff, PvRec.exitCapOff, PvRec.minSharesOff,
    PvRec.cumOff, PvRec.lastAccrualOff, Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_pk_disjoint,
    Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- Op 6: the owner signs for their own receipt on this vault, the queue is cleared and `startSlot` reset. -/
theorem compiled_pv_cancelWithdraw_resets_start_slot {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 6) (hOk : pvDispatch.ok c pid ms sg ix = true) :
    ∃ v r o rest, ms = v :: r :: o :: rest ∧ o.key ∈ sg ∧ (recOf c r.key).owner = o.key ∧
      (recOf c r.key).vault = v.key ∧ ∀ a, (pvDispatch.run c pid ms sg ix).accts r.key = some a →
        (PvRec.readBytes a.data).pending = 0 ∧ (PvRec.readBytes a.data).requestSlot = 0 ∧
        (PvRec.readBytes a.data).unlock = 0 ∧ (PvRec.readBytes a.data).exitCap = 0 ∧
        (PvRec.readBytes a.data).startSlot = c.slot := by
  obtain ⟨S, en, eff⟩ := pvCancel_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
  match ms, S.lenLe, en, eff with
  | v :: r :: o :: rest, _, en, eff =>
    obtain ⟨wr, sig, ne, size, vault, owner, total, cum, model⟩ := pvCancel_inv en
    have eff := eff.trans (congrArg (fun K : Contract => K.commit ⟨pid, v :: r :: o :: rest, sg⟩ c) model)
    refine ⟨v, r, o, rest, rfl, of_decide_eq_true sig, owner, vault, fun a ha => ?_⟩
    rw [commit_apply (s := ⟨pid, v :: r :: o :: rest, sg⟩) (k := r.key) wr (eff ▸ ha :)]
    have e := pvQueue_rec c.acctOrEmpty v.key r.key total cum c.slot (Ne.symm ne) size
    exact ⟨congrArg PvRec.pending e, congrArg PvRec.requestSlot e, congrArg PvRec.unlock e, congrArg PvRec.exitCap e,
      congrArg PvRec.startSlot e⟩

/-! ### 4. Vault Op 5 -/

/-- The vault's `totalPendingShares` after the writes of an exit-queue transaction. -/
theorem pvTotal_rec (db : AccountDb) (v r : Pubkey) (total : UInt64) (fs : Contract.Words) (ne : v ≠ r)
    (size : 304 ≤ (db v).data.size) :
    PvVault.readBytes ((Contract.seq (.words v [(296, total)]) (.words r fs)).apply db v).data =
      { PvVault.readBytes (db v).data with totalPending := total } := by
  have e : (Contract.seq (.words v [(296, total)]) (.words r fs)).apply db v =
      { db v with data := patch (db v).data 296 (u64ToLeBytes total) } :=
    (words_apply_other _ _ _ _ ne).trans (by simp [Contract.words, Contract.apply])
  rw [e]
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [PvVault.readBytes, PvVault.magicOff,
    PvVault.percProgOff, PvVault.portfolioOff, PvVault.totalSharesOff, PvVault.delayOff, PvVault.totalPendingOff,
    Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_pk_disjoint,
    Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- The receipt after the writes of `RequestWithdrawVault`. -/
theorem pvRequest_rec (db : AccountDb) (v r : Pubkey) (total cum slot req unlock cap : UInt64) (ne : r ≠ v)
    (size : 152 ≤ (db r).data.size) :
    PvRec.readBytes ((Contract.seq (.words v [(296, total)]) (.words r
      [(136, cum), (144, slot), (88, req), (112, slot), (96, unlock), (120, cap)])).apply db r).data =
      { PvRec.readBytes (db r).data with
        cum := cum, lastAccrual := slot, pending := req, requestSlot := slot, unlock := unlock,
        exitCap := cap } := by
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [PvRec.readBytes, Contract.words, Contract.apply, ne,
    PvRec.magicOff, PvRec.vaultOff, PvRec.ownerOff, PvRec.sharesOff, PvRec.lastDepositOff, PvRec.pendingOff,
    PvRec.unlockOff, PvRec.startSlotOff, PvRec.requestSlotOff, PvRec.exitCapOff, PvRec.minSharesOff,
    PvRec.cumOff, PvRec.lastAccrualOff, Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_pk_disjoint,
    Percolator.Verify.PromiseInsBufDelayedExitFwd.patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint,
    Contract.byteArrayReadU64_patch_u64]

theorem add_eval_ok {a b r : UInt64} (h : (Query.Scalar.add a b).eval = .ok r) : r = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error Err.arithmeticOverflow) = _ at h
  split at h
  · exact (Except.ok.inj h).symm
  · cases h

theorem mulDiv_eval_ok {a b d r : UInt64} (h : (Query.Scalar.mulDiv a b d).eval = .ok r) :
    d ≠ 0 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
    else Except.error Err.arithmeticOverflow) = _ at h
  split at h
  · next fit => exact ⟨fit.1, (Except.ok.inj h).symm⟩
  · cases h

/-- The checks and writes behind an accepted `RequestWithdrawVault`. -/
theorem pvRequest_inv {x : Query.Inputs (Fin 5)} {s : Scope} {c : Chain} (h : PvRequestEnabled x s c)
    (self : x.acct = fun i => c.acctOrEmpty (x.key i)) :
    x.writable 1 = true ∧ x.signer 2 = true ∧ x.key 0 ≠ x.key 1 ∧ (recOf c (x.key 1)).owner = x.key 2 ∧
      152 ≤ (x.acct 1).data.size ∧ 304 ≤ (x.acct 0).data.size ∧
      let new := requested c (x.key 0) (x.key 3) x.ix (recOf c (x.key 1))
      PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot =
        .seq (.words (x.key 0) [(296, (vaultOf c (x.key 0)).totalPending + ixReq x.ix)])
          (.words (x.key 1) [(136, new.cum), (144, c.slot), (88, ixReq x.ix), (112, c.slot), (96, new.unlock),
            (120, new.exitCap)]) := by
  obtain ⟨⟨⟨f1, f2⟩, en⟩, _⟩ := h
  have en' := en
  obtain ⟨_, a, read, b, comp, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp en
  svm_query_ok [requestAction, requestQuery] at read
  obtain ⟨ne, _, wr, sig, ⟨_, vsz, _⟩, _, _, rsz, _, _, mine, amt, idle, _, _, _, _, hA⟩ := read
  subst hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at amt
  have rec₁ : (x.acct 1) = c.acctOrEmpty (x.key 1) := congrFun self 1
  have vlt : (x.acct 0) = c.acctOrEmpty (x.key 0) := congrFun self 0
  have pfl : (x.acct 3) = c.acctOrEmpty (x.key 3) := congrFun self 3
  simp only [requestAction, requestCompute, requestComputeSpec, Query.Scalar.eval_ok_bind,
    Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure] at comp
  obtain ⟨unlock, hu, eq, heq, cap, hcap, pend, hp, rfl⟩ := comp
  cases add_eval_ok hu
  cases add_eval_ok hp
  have owner₁ : (recOf c (x.key 1)).owner = x.key 2 := by
    change (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).owner = x.key 2
    rw [← rec₁]
    exact of_decide_eq_true mine
  refine ⟨wr, sig, of_decide_eq_false (Bool.not_eq_true' _ ▸ ne), owner₁, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat rsz).symm) (UInt64.toNat_ofNat' .. ▸ Nat.mod_le ..)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat vsz).symm) (UInt64.toNat_ofNat' .. ▸ Nat.mod_le ..)
  · intro new
    have eqv : eq = equity (pflOf c (x.key 3)) := by
      rw [add_eval_ok heq]
      change _ = equity (PortfolioHeader.readBytes (c.acctOrEmpty (x.key 3)).data)
      rw [← pfl]
      rfl
    have capv : cap = new.exitCap := by
      change cap = UInt64.ofNat (floorMulDiv (ixReq x.ix).toNat (equity (pflOf c (x.key 3))).toNat
        (byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data PvOff.totalShares.toNat).toNat)
      rw [← vlt, ← eqv]
      rcases hcap with ⟨z, rfl⟩ | ⟨_, m⟩
      · rw [beq_iff_eq] at z
        simp [z, floorMulDiv]
      · exact (mulDiv_eval_ok m).2
    have idle' : (recOf c (x.key 1)).pending = 0 := by
      change (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).pending = 0
      rw [← rec₁]
      exact idle
    rw [Query.Update2.model, en]
    refine congr (congrArg Contract.seq (congrArg (Contract.words (x.key 0)) ?_))
      (congrArg (Contract.words (x.key 1)) ?_)
    · change _ = [(296, byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data PvOff.totalPendingShares.toNat + ixReq x.ix)]
      rw [← vlt]
      rfl
    · have active : (if (recOf c (x.key 1)).shares ≥ (recOf c (x.key 1)).pending then
          (recOf c (x.key 1)).shares - (recOf c (x.key 1)).pending else 0) = (recOf c (x.key 1)).shares := by
        simp [idle']
      simp only [new, requested] at capv ⊢
      simp only [accrued, active, ← capv]
      change _ = [(136, PercolatorVault.satAdd64 (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).cum
          (PercolatorVault.satMul64 (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).shares
            (if c.slot > (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).lastAccrual then
              c.slot - (PvRec.readBytes (c.acctOrEmpty (x.key 1)).data).lastAccrual else 0))),
        (144, c.slot), (88, ixReq x.ix), (112, c.slot),
        (96, c.slot + byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data PvOff.withdrawDelaySlots.toNat), (120, cap)]
      rw [← vlt, ← rec₁]
      rfl

/-- **Op 5 read-off** (locked timer and cap): a success passed the leg checks and queued exactly `requested`,
    with `unlock` one delay after the request slot and `exitCap` priced at the portfolio equity. -/
theorem compiled_pv_requestWithdraw_locks_timer_and_cap {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 5) (hOk : pvDispatch.ok c pid ms sg ix = true) :
    ∃ v r o p q mkts, ms = v :: r :: o :: p :: q :: mkts ∧ o.key ∈ sg ∧ (recOf c r.key).owner = o.key ∧
      (∃ pnl, PvLegs c ms p.key q.key pnl) ∧
      ∀ a, (pvDispatch.run c pid ms sg ix).accts r.key = some a →
        PvRec.readBytes a.data = requested c v.key p.key ix (recOf c r.key) := by
  have len := (pvRequest_exitStep.prefix_of_ok (fun _ => trivial) hB hPos hOp hOk).lenLe
  match ms, len, hB, hOk with
  | v :: r :: o :: p :: q :: mkts, _, hB, hOk =>
    obtain ⟨S, en, eff⟩ := pvRequest_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
    obtain ⟨wr, sig, ne, owner, size, _, model⟩ := pvRequest_inv (c := c) en rfl
    obtain ⟨pnl, legs, _⟩ := en.2
    have eff := eff.trans (congrArg (fun K : Contract => K.commit ⟨pid, v :: r :: o :: p :: q :: mkts, sg⟩ c) model)
    refine ⟨v, r, o, p, q, mkts, rfl, of_decide_eq_true sig, owner, ⟨pnl, legs⟩, fun a ha => ?_⟩
    rw [commit_apply (s := ⟨pid, v :: r :: o :: p :: q :: mkts, sg⟩) (k := r.key) wr (eff ▸ ha :)]
    exact pvRequest_rec _ _ _ _ _ _ _ _ _ ne.symm size

/-- **Op 5 forward**: from `PrefixWithDup` and `PvRequestEnabled` the request succeeds with its exact commit. -/
theorem vault_request_delayed_exists {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (S : PrefixWithDup 5 (fun _ : Fin 5 => .distinct) c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 5)
    (en : let x := Query.inputs c ms sg ix pid (resolvedSlotIdx (fun _ : Fin 5 => .distinct) ms S.lenLe)
      PvRequestEnabled x ⟨pid, ms, sg⟩ c) :
    let x := Query.inputs c ms sg ix pid (resolvedSlotIdx (fun _ : Fin 5 => .distinct) ms S.lenLe)
    pvDispatch.ok c pid ms sg ix = true ∧ (pvDispatch.run c pid ms sg ix).accts =
      (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit ⟨pid, ms, sg⟩ c := by
  have main := pvRequest_exitStep.1 c pid ms sg ix S hPos hOp trivial
  exact ⟨main.1.mpr ⟨en, trivial⟩, main.2.2.2 ⟨en, trivial⟩⟩

/-- On an Op 5 instruction the dispatch is `handleRequestWithdrawVault` on the serialized transaction. -/
theorem pvExec_request {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (hOp : byteArrayRead ix 0 = 5) :
    pvDispatch.exec c pid ms sg ix =
      PercolatorVault.handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  change PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _
  rw [serializeTxWithCpi_default]
  exact Percolator.Verify.TypedCertifiedPercolatorVault.dispatch_eq_of_opcode
    (StrictInput.opcode bounds hOp (by decide) pid (serializeTx c ms sg ix pid).stackSp)

/-- **Op 5 forward, raw handler**: `handleRequestWithdrawVault` itself succeeds on the serialized transaction. -/
theorem handleRequestWithdrawVault_delayed_exists {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : PrefixWithDup 5 (fun _ : Fin 5 => .distinct) c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (en : let x := Query.inputs c ms sg ix pid (resolvedSlotIdx (fun _ : Fin 5 => .distinct) ms S.lenLe)
      PvRequestEnabled x ⟨pid, ms, sg⟩ c) :
    ∃ s1, PercolatorVault.handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () s1 := by
  have ok := (vault_request_delayed_exists S hPos hOp en).1
  unfold ProgramDispatch.ok at ok
  rw [pvExec_request S.bounds hOp] at ok
  match h : PercolatorVault.handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid), ok with
  | .ok () s1, _ => exact ⟨s1, rfl⟩
  | .err _ _, _ =>
    rw [h] at ok
    cases ok

end Vault

end Percolator.Audit
