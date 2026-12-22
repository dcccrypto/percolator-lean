import Percolator.Verify.AbstractVaultCancelPendingGuard

/-!
Issue #194 concrete compiled witness (`PercolatorVault.dispatch`, Op 9 then Op 8) on a flat vault with
`totalShares = 1500`, realized equity `2000` and ONE queued dust share whose owner (`pk 403`) never signs.

* `concrete_dust_blocks_op8_then_settle_reopens`: while the dust share is queued Op 8 fails `515` (the
  Issue #189 guard). The keeper's Op 9 (NO account signs) succeeds at `slot = 10 = withdrawUnlockSlot`, sends
  the `1` unit payout through the Core withdrawal CPI, burns the share and leaves `totalPendingShares = 0`.
  Op 8 on the resulting vault and portfolio values then succeeds and clears the armed AMM exit.
* `concrete_settle_rejects_early_and_foreign_payee`: one slot before the unlock slot Op 9 fails `514`, with a
  payout token account owned by anyone else it fails `111`, and without a queued request it fails `512`.
* `op8_still_rejects_while_any_request_queued`: the universal Issue #189 guard over the new `dispatch`.
The vault has `withdrawDelaySlots = 0`, so the maturity gate shown here is the unconditional Op 9 gate.
-/

open LeanSVM LeanSVM.AccountView LeanSVM.Verify
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractVaultCancelUnlockedGuard

namespace Percolator.Verify.AbstractVaultDustSettleWitness

private def slotStride (dlen : UInt64) : UInt64 := (dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
private inductive WordTree where | empty | node (off : Nat) (val : UInt64) (lo hi : WordTree)
private def WordTree.lookup : WordTree → Nat → UInt64
  | .empty, _ => 0
  | .node off val lo hi, a => if a < off then lo.lookup a else if a = off then val else hi.lookup a
private def WordTree.insert : WordTree → Nat → UInt64 → WordTree
  | .empty, a, v => .node a v .empty .empty
  | .node off val lo hi, a, v =>
    if a < off then .node off val (lo.insert a v) hi
    else if a = off then .node off v lo hi else .node off val lo (hi.insert a v)
private def treeMem (t : WordTree) (addr : Ptr) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else LeanSVM.Verify.u64Byte (t.lookup ((addr.toNat - ACC_MEM_LO.toNat) / 8)) ((addr.toNat - ACC_MEM_LO.toNat) % 8)
private def tPut64 (t : WordTree) (p v : UInt64) : WordTree := t.insert ((p.toNat - ACC_MEM_LO.toNat) / 8) v
private def tPutPub (t : WordTree) (p : Ptr) (k : LeanSVM.Verify.Pubkey) : WordTree :=
  tPut64 (tPut64 (tPut64 (tPut64 t p k.w0) (p + 8) k.w1) (p + 16) k.w2) (p + 24) k.w3
private def tPutHdr (t : WordTree) (slot : Ptr) (wr sg : UInt8)
    (key own : LeanSVM.Verify.Pubkey) (dlen : UInt64) : WordTree :=
  let w0 := ABI.nonDupMarker.toUInt64 ||| (sg.toUInt64 <<< 8) ||| (wr.toUInt64 <<< 16)
  tPut64 (tPutPub (tPutPub (tPut64 t slot w0) (slot + 8) key) (slot + 40) own) (slot + 80) dlen
private def tPutList (t : WordTree) (ps : List (Ptr × UInt64)) : WordTree :=
  ps.foldl (fun acc kv => tPut64 acc kv.1 kv.2) t
private def pk (n : UInt64) : LeanSVM.Verify.Pubkey := ⟨n, 0, 0, 0⟩
private def kAuth : LeanSVM.Verify.Pubkey :=
  ⟨13172416110784217661, 17147057411228562355, 16368728175085738031, 4405839489221343403⟩
private def accPtrs (p : Ptr) : List UInt64 → List Ptr
  | [] => []
  | d :: ds => p :: accPtrs (p + slotStride d) ds

/-- Op 9 account slots: `vault`, `receipt`, `owner`, `destTok`, `dex`, `vaultPfl`, `vaultAuthPda`, `mint`,
    `dexVault`, `tokProg`, `percProg`. -/
def settleAccs : List Ptr :=
  accPtrs (ACC_MEM_LO + 8) [PvOff.size, PvRecOff.size, 0, 165, DexOff.size, PflOff.size, 0, 82, 165, 0, 0]

/-- Flat vault (`totalShares = 1500`, equity `1000 + 1000`), receipt of `pk 403` holding `400` shares with
    `pend` queued (unlock slot `10`, `exitCapPayout = 1`), and a payout token account owned by `payee`. -/
private def settleTree (pend : UInt64) (payee : LeanSVM.Verify.Pubkey) : WordTree :=
  let a := settleAccs
  let ix := a[10]! + slotStride 0
  let dV := a[0]! + 88
  let mw := MAGIC_PVAULT.toUInt64 ||| ((254 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)
  let t := tPutPub (tPutPub (tPutPub (tPutHdr (tPut64 .empty ACC_MEM_LO 11) a[0]! 1 0 (pk 401) (pk 404) PvOff.size)
    (dV + PvOff.percProg) (pk 409)) (dV + PvOff.dex) (pk 411)) (dV + PvOff.vaultPortfolio) (pk 405)
  let d1 := a[1]! + 88
  let t := tPutPub (tPutPub (tPutHdr t a[1]! 1 0 (pk 402) (pk 404) PvRecOff.size)
    (d1 + PvRecOff.vault) (pk 401)) (d1 + PvRecOff.owner) (pk 403)
  let d3 := a[3]! + 88
  let t := tPutPub (tPutPub (tPutHdr (tPutHdr t a[2]! 1 0 (pk 403) (pk 404) 0)
    a[3]! 1 0 (pk 415) LeanSVM.Verify.splTokenProgId 165) d3 (pk 413)) (d3 + 32) payee
  let t := tPutPub (tPutHdr t a[4]! 1 0 (pk 411) (pk 409) DexOff.size) (a[4]! + 88 + DexOff.quoteMint) (pk 413)
  let dP := a[5]! + 88
  let t := tPutPub (tPutPub (tPutHdr t a[5]! 1 0 (pk 405) (pk 409) PflOff.size)
    (dP + PflOff.dex) (pk 411)) (dP + PflOff.owner) kAuth
  let t := tPutHdr (tPutHdr (tPutHdr (tPutHdr (tPutHdr t a[6]! 0 0 kAuth (pk 404) 0)
    a[7]! 0 0 (pk 413) LeanSVM.Verify.splTokenProgId 82) a[8]! 1 0 (pk 414) LeanSVM.Verify.splTokenProgId 165)
    a[9]! 0 0 LeanSVM.Verify.splTokenProgId (pk 404) 0) a[10]! 0 0 (pk 409) (pk 404) 0
  tPutList (tPutPub t (ix + 16) (pk 404)) [(dV + PvOff.magic, mw), (dV + PvOff.totalShares, 1500),
    (dV + PvOff.totalPendingShares, pend), (d1 + PvRecOff.magic, MAGIC_PVREC.toUInt64),
    (d1 + PvRecOff.shares, 400), (d1 + PvRecOff.pendingWithdrawShares, pend),
    (d1 + PvRecOff.withdrawUnlockSlot, 10), (d1 + PvRecOff.exitCapPayout, 1),
    (d3 + 64, 5000), (d3 + 104, (1 : UInt64) <<< 32), (dP + PflOff.magic, MAGIC_PORTFOLIO.toUInt64),
    (dP + PflOff.capital, 1000), (dP + PflOff.totalLockedMm, 1000), (ix, 8), (ix + 8, 9)]

/-- Core `WithdrawCollateral` model: debit `vaultPfl.capital` by the instruction amount. It FAILS unless
    the payout account handed to Core (CPI account 3) is exactly the Op 9 `destTok` slot and CPI account 1
    is the `vaultPfl` slot, so a successful run routes the payout to the validated owner token account. -/
private def payOwnerCpi (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match inv.infos[1]?, inv.infos[3]? with
  | some p, some d =>
    if p.dataPtr == settleAccs[5]! + 88 && d.dataPtr == settleAccs[3]! + 88 then
      (0, memWriteU64 mem (p.dataPtr + PflOff.capital)
        (memReadU64 mem (p.dataPtr + PflOff.capital) - memReadU64 mem (inv.dataPtr + 1)))
    else (1, mem)
  | _, _ => (1, mem)

/-- Keeper-sent Op 9 state: NO account is a signer. `pend` queued shares, payout account owned by `payee`. -/
def settleState (slot : UInt64 := 10) (payee : UInt64 := 403) (pend : UInt64 := 1) : SvmState :=
  { mem := treeMem (settleTree pend (pk payee)), slot := slot,
    callerProgramId := LeanSVM.Verify.pubkeyToBytes (pk 404),
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((settleAccs.zip [(false, true), (false, true), (false, true), (false, true), (false, true),
        (false, true), (false, false), (false, false), (false, true), (false, false),
        (false, false)]).map fun (q, f) => (q + 72, f)).lookup p,
    cpiHandler := payOwnerCpi }

private theorem settle_vault_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO settleState with
     | .err _ _ => false
     | .ok () p => p.readU64 (settleAccs[0]! + 88 + PvOff.totalShares) == 1499 &&
       p.readU64 (settleAccs[0]! + 88 + PvOff.totalPendingShares) == 0 &&
       p.readU64 (settleAccs[5]! + 88 + PflOff.capital) == 999 &&
       p.readU64 (settleAccs[5]! + 88 + PflOff.totalLockedMm) == 1000) = true := by decide +kernel
private theorem settle_receipt_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO settleState with
     | .err _ _ => false
     | .ok () p => p.readU64 (settleAccs[1]! + 88 + PvRecOff.shares) == 399 &&
       p.readU64 (settleAccs[1]! + 88 + PvRecOff.pendingWithdrawShares) == 0) = true := by decide +kernel
private theorem settle_early_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (settleState 9) with
     | .err c _ => c == VErr.withdrawTimerActive | .ok _ _ => false) = true := by decide +kernel
private theorem settle_foreign_payee_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (settleState 10 499) with
     | .err c _ => c == PErr.ownerMismatch | .ok _ _ => false) = true := by decide +kernel
private theorem settle_no_request_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (settleState 10 403 0) with
     | .err c _ => c == VErr.withdrawNotRequested | .ok _ _ => false) = true := by decide +kernel
private theorem op8_dust_blocked :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 1 1000 1000) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true := by decide +kernel
private theorem op8_reopened :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1499 0 999 1000) with
     | .ok () p => p.readU64 (op8Accs[4]! + 88 + AmmOff.exitRequestSlot) == 0 &&
       p.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true := by decide +kernel

private theorem err_of_check {s : SvmState} {e : UInt64}
    (h : (match PercolatorVault.dispatch ACC_MEM_LO s with
      | .err c _ => c == e | .ok _ _ => false) = true) :
    ∃ errSt, PercolatorVault.dispatch ACC_MEM_LO s = .err e errSt := by
  cases hr : PercolatorVault.dispatch ACC_MEM_LO s with
  | ok _ _ => simp [hr] at h
  | err c errSt =>
    simp only [hr, beq_iff_eq] at h
    exact ⟨errSt, congrArg (fun x => SvmStep.err x errSt) h⟩

/-- **Concrete reopen witness (Issue #194)**:
    1. With the dust share queued (`totalPendingShares = 1`), Op 8 fails `515` (Issue #189 guard intact).
    2. Op 9, sent by a keeper with NO signing account at `slot = 10 = withdrawUnlockSlot`, succeeds: it burns
       the share (`1500 -> 1499`, receipt `400 -> 399`), clears the queue (`totalPendingShares = 0`, receipt
       pending `0`) and debits exactly the `1` unit payout from `vaultPfl.capital` (`1000 -> 999`). The
       Core CPI model rejects any payout account other than the validated `destTok` slot, so success
       also shows the payout is routed to the owner-pinned token account.
    3. Op 8 on those post-settle vault and portfolio values succeeds and clears the armed AMM exit. -/
theorem concrete_dust_blocks_op8_then_settle_reopens :
    (∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 1 1000 1000) =
      .err VErr.withdrawAlreadyPending errSt) ∧
    (∃ post, PercolatorVault.dispatch ACC_MEM_LO settleState = .ok () post ∧
      let totSh := post.readU64 (settleAccs[0]! + 88 + PvOff.totalShares)
      let pend := post.readU64 (settleAccs[0]! + 88 + PvOff.totalPendingShares)
      let cap := post.readU64 (settleAccs[5]! + 88 + PflOff.capital)
      let lockMm := post.readU64 (settleAccs[5]! + 88 + PflOff.totalLockedMm)
      totSh = 1499 ∧ pend = 0 ∧ cap = 999 ∧ lockMm = 1000 ∧
      post.readU64 (settleAccs[1]! + 88 + PvRecOff.shares) = 399 ∧
      post.readU64 (settleAccs[1]! + 88 + PvRecOff.pendingWithdrawShares) = 0 ∧
      ∃ reopened, PercolatorVault.dispatch ACC_MEM_LO (op8State totSh pend cap lockMm) = .ok () reopened ∧
        reopened.readU64 (op8Accs[4]! + 88 + AmmOff.exitRequestSlot) = 0 ∧
        reopened.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) = 0) := by
  refine ⟨err_of_check op8_dust_blocked, ?_⟩
  have h1 := settle_vault_ok
  have h2 := settle_receipt_ok
  cases hr : PercolatorVault.dispatch ACC_MEM_LO settleState with
  | err _ _ => simp [hr] at h1
  | ok u post =>
    cases u
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at h1 h2
    obtain ⟨⟨⟨hSh, hPend⟩, hCap⟩, hMm⟩ := h1
    refine ⟨post, rfl, hSh, hPend, hCap, hMm, h2.1, h2.2, ?_⟩
    rw [hSh, hPend, hCap, hMm]
    have h3 := op8_reopened
    cases hr3 : PercolatorVault.dispatch ACC_MEM_LO (op8State 1499 0 999 1000) with
    | err _ _ => simp [hr3] at h3
    | ok u3 reopened =>
      cases u3
      simp only [hr3, Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨reopened, rfl, h3.1, h3.2⟩

/-- **Concrete Op 9 guards (Issue #194)**: one slot before `withdrawUnlockSlot` the settle fails `514`, a
    payout token account owned by anyone but the receipt owner fails `111`, and a receipt with no queued
    request fails `512`. -/
theorem concrete_settle_rejects_early_and_foreign_payee :
    (∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (settleState 9) = .err VErr.withdrawTimerActive errSt) ∧
    (∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (settleState 10 499) = .err PErr.ownerMismatch errSt) ∧
    (∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (settleState 10 403 0) =
      .err VErr.withdrawNotRequested errSt) :=
  ⟨err_of_check settle_early_rejects, err_of_check settle_foreign_payee_rejects,
    err_of_check settle_no_request_rejects⟩

/-- **Issue #189 guard through the ten-opcode dispatch**: Op 8 still returns `515` whenever any request is
    queued, for every slot and every balance (re-export of the universal guard over the new `dispatch`). -/
theorem op8_still_rejects_while_any_request_queued {input : Ptr} {s : SvmState}
    {n : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hIxLen : 1 ≤ ix.len.toNat) (hOp : s.readU8 ix.ptr = 8)
    (hCursors : AccountView.nextCursor vault s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok ammCtx s)
    (hValid : AbstractVaultCancelPendingGuard.Op8ValidAccounts n s vault vaultPfl vaultAuthPda matcherProg
      ammCtx progId)
    (hPend : 0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat) :
    PercolatorVault.dispatch input s = .err VErr.withdrawAlreadyPending s :=
  AbstractVaultCancelPendingGuard.compiled_cancelVaultAmmExit_rejects_while_pending hParse hIxLen hOp hCursors
    hValid hPend

end Percolator.Verify.AbstractVaultDustSettleWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleWitness."
