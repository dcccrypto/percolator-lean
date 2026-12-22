import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.HandlerGuard
import LeanSVM.Verify.VerifiedHandler
/-
  Percolator.Verify.PromiseVaultDelayedExitFwd (#200 G3, #203)
  Compiled forward liveness of the `PercolatorVault` exit queue over any chain and `LocalTxSetup`, as committed
  `ConstructiveExitAuto.ExitStep`s of `PercolatorVault.dispatch`, using `ExitViewAuto`. Account bytes
  are read through the typed views `PvVault` / `PvRec` / `PortfolioHeader` and the handlers' own `PvOff` / `PvRecOff` /
  `PflOff` accessors, and each postcondition is one record equation on the receipt and one on the vault:
    1. `vault_request_withdraw_exists`: `RequestWithdrawVault` on an OPEN vault portfolio (any legs, any `totalIm`, any
       trailing markets) queues the request and snapshots the exit cap `floor(req * (capital + totalLockedMm) /
       totalShares)`, the most the delayed withdrawal can pay for those shares.
    2. `vault_request_matures_after_delay`: that step, then a wait of the delay, opens `WithdrawVault`'s timer gate.
    3. `vault_cancel_withdraw_exists` (`S99`) and `vault_cancel_and_rerequest_exists`: cancel, then a fresh request.
  `PortfolioReady` records account facts for each active nonflat leg and the sum of active positive PnL.
  `reqFresh_of_ready` runs the scan from those facts. Cancellation preserves them by the account frame.
  A positive payout requires Core's collateral CPI, which the default handler rejects. The backward theorem
  `PromiseCompBackwardSafety.handleWithdrawVault_payout_le_spot_equity` bounds any successful payout.
-/
import Percolator.PercolatorVault
import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit

import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.TypedCertifiedPercolatorVault
import LeanSVM.Verify.MonadPres

namespace Percolator.Verify.PromiseVaultDelayedExitFwd
open LeanSVM.Verify.ExitViewAuto (Funded)
open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.PercolatorVault Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.HandlerContract
open scoped LeanSVM.Verify.Query
/-- Typed view of the `PercolatorVault` fields the exit queue reads (`PvOff`). -/
svm_struct PvVault where
  | magic : u32 @ 0
  | percProg : pubkey @ 8
  | portfolio : pubkey @ 72
  | totalShares : u64 @ 152
  | delay : u64 @ 264
  | totalPending : u64 @ 296
/-- Typed view of the `VaultReceipt` account (`PvRecOff`). -/
svm_struct PvRec where
  | magic : u32 @ 0
  | vault : pubkey @ 8
  | owner : pubkey @ 40
  | shares : u64 @ 72
  | lastDeposit : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128
  | cum : u64 @ 136
  | lastAccrual : u64 @ 144
view_write wr_total PvVault.read PvVault.size PvOff.totalPendingShares totalPending PvVault.set_totalPending_succeeds
view_write wr_pending PvRec.read PvRec.size PvRecOff.pendingWithdrawShares pending PvRec.set_pending_succeeds
view_write wr_unlock PvRec.read PvRec.size PvRecOff.withdrawUnlockSlot unlock PvRec.set_unlock_succeeds
view_write wr_start PvRec.read PvRec.size PvRecOff.startSlot startSlot PvRec.set_startSlot_succeeds
view_write wr_request PvRec.read PvRec.size PvRecOff.withdrawRequestSlot requestSlot PvRec.set_requestSlot_succeeds
view_write wr_cap PvRec.read PvRec.size PvRecOff.exitCapPayout exitCap PvRec.set_exitCap_succeeds
view_write wr_cum PvRec.read PvRec.size PvRecOff.cumShareSlots cum PvRec.set_cum_succeeds
view_write wr_last PvRec.read PvRec.size PvRecOff.lastAccrualSlot lastAccrual PvRec.set_lastAccrual_succeeds
variable {P : AgavePolicy} {pid vault receipt owner pfl perc : Pubkey} {ow : Bool} {tail mkts ms : List TxAccMeta}
  {c : Chain} {ix : ByteArray} {sg : List Pubkey}
/-- Exit-queue accounts: `vault (W)`, `receipt (W)`, `owner (S, writable iff `ow`)`, then the handler's tail. -/
def exitMetas (vault receipt owner : Pubkey) (ow : Bool) (tail : List TxAccMeta) : List TxAccMeta :=
  ⟨vault, true⟩ :: ⟨receipt, true⟩ :: ⟨owner, ow⟩ :: tail
local macro "slot!" : term => `(by simp [exitMetas])
local notation "σ" S:max => TxSlotBundle.sPre (LocalTxSetup.slots S)
local notation "sp" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
local notation "pd" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
local notation "vd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "rd" S:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)
/-- `RequestWithdrawVault` accounts: the exit-queue head, the vault portfolio, Core, then the legs' markets. -/
local notation "RM" => exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
/-- The slots an exit-queue transaction writes: vault and receipt. -/
abbrev exitD {vault receipt owner : Pubkey} {ow : Bool} {tail : List TxAccMeta} :
    List (Fin (exitMetas vault receipt owner ow tail).length) := [⟨0, slot!⟩, ⟨1, slot!⟩]
/-- The decoded vault, receipt and portfolio header of an account. -/
abbrev vaultOf (c : Chain) (k : Pubkey) : PvVault := PvVault.readBytes (c.acctOrEmpty k).data
abbrev recOf (c : Chain) (k : Pubkey) : PvRec := PvRec.readBytes (c.acctOrEmpty k).data
abbrev pflOf (c : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (c.acctOrEmpty k).data
/-- An initialized vault and a live receipt of `owner` on it, both owned by the vault program. -/
structure Bound (pid vault receipt owner : Pubkey) (c : Chain) : Prop where
  vOwner : (c.acctOrEmpty vault).owner = pid
  vSize : (c.acctOrEmpty vault).data.size = PvVault.size.toNat
  vMagic : (vaultOf c vault).magic = MAGIC_PVAULT
  rOwner : (c.acctOrEmpty receipt).owner = pid
  rSize : (c.acctOrEmpty receipt).data.size = PvRec.size.toNat
  rMagic : (recOf c receipt).magic = MAGIC_PVREC
  rVault : (recOf c receipt).vault = vault
  rMine : (recOf c receipt).owner = owner
/-- The vault's pinned portfolio on chain data: owned by the Core program `perc` the vault names, initialized, with a
    realized equity that fits. Its legs, `totalIm` and unclaimed PnL are unconstrained: the portfolio may be open. -/
structure Pinned (vault pfl perc : Pubkey) (c : Chain) : Prop where
  percKey : (vaultOf c vault).percProg = perc
  pflKey : (vaultOf c vault).portfolio = pfl
  owner : (c.acctOrEmpty pfl).owner = perc
  size : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat
  magic : (pflOf c pfl).magic = MAGIC_PORTFOLIO
  fits : (pflOf c pfl).capital.toNat + (pflOf c pfl).totalLockedMm.toNat < 2 ^ 64
/-- Realized equity a queued exit is priced at: free `capital` plus the legs' `totalLockedMm`. -/
def equity (h : PortfolioHeader) : UInt64 := h.capital + h.totalLockedMm
/-- The receipt after `accruePvReceipt` at `slot`: active share-slots accrued and the accrual slot stamped. -/
def accrued (r : PvRec) (slot : UInt64) : PvRec :=
  { r with
    cum := PercolatorVault.satAdd64 r.cum (PercolatorVault.satMul64
      (if r.shares ≥ r.pending then r.shares - r.pending else 0)
      (if slot > r.lastAccrual then slot - r.lastAccrual else 0)),
    lastAccrual := slot }
/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, vault and portfolio equity. -/
def requested (c : Chain) (vault pfl : Pubkey) (ix : ByteArray) (r : PvRec) : PvRec :=
  { accrued r c.slot with
    pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (vaultOf c vault).delay,
    exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat (equity (pflOf c pfl)).toNat
      (vaultOf c vault).totalShares.toNat) }
/-- The receipt after a cancel at `slot`: the request cleared and the risk clock restarted. -/
def cancelled (r : PvRec) (slot : UInt64) : PvRec :=
  { accrued r slot with pending := 0, requestSlot := 0, unlock := 0, exitCap := 0, startSlot := slot }
/-- The serialized header of a slot is a valid span. -/
theorem hdrSpan {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n} (f : SlotFacts b k hk) :
    SpanValid (b.slotPtr k) ABI.accDataOffset := by
  have ⟨hf, ha⟩ : _ ∧ _ := ⟨f.fits, f.above⟩
  change _ ≤ _ ∧ _ + 88 < _
  omega
/-- The trailing-market cursor `RequestWithdrawVault` takes after its clock read: the slot after `percProg` when
    markets follow (`k > 0`), else `0`. -/
theorem fwd_mktStart_of (b : TxSlotBundle c ms sg ix pid ms.length) {i : Nat} (hi : i < ms.length)
    (f : SlotFacts b i hi) {w : SvmState} (acc : MemStackOr b.sPre w (fun _ => False)) (k : UInt64) :
    TxForward.TxExecState (fun _ => False) (if k > 0 then AccountView.nextCursor (b.slotPtr i) else pure 0) w
      (if k > 0 then b.slotPtr (i + 1) else 0) w := by
  have run := b.nextCursor_at hi
  have e1 := u64_add_0 (b.slotPtr i) ▸ acc.readU8_outside (hdrSpan f) (off := 0) (by decide) (fun h => h)
  have e2 := acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)
  split
  · apply TxForward.fwd_of_eq
    unfold AccountView.nextCursor at run ⊢
    by_cases hm : (b.sPre.readU8 (b.slotPtr i) == ABI.nonDupMarker) = true
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm, ↓reduceIte, rawLoadU64, e2] at run ⊢
      injection run with h1
      exact h1 ▸ rfl
    · simp only [Bind.bind, SolanaM.bind, rawLoadU8, e1, hm] at run ⊢
      injection run with h1
      exact h1 ▸ rfl
  · exact TxForward.fwd_pure w 0
theorem fwd_mktStart (S : LocalTxSetup c ms sg ix pid) {i : Nat} (hi : i < ms.length) {w : SvmState}
    (acc : MemStackOr (σ S) w (fun _ => False)) (k : UInt64) :
    TxForward.TxExecState (fun _ => False) (if k > 0 then AccountView.nextCursor (sp S i) else pure 0) w
      (if k > 0 then sp S (i + 1) else 0) w :=
  fwd_mktStart_of S.slots hi (S.facts i hi) acc k

/-- The handlers' 24-byte stack market context `[mktStart, percProg key pointer, nMkts]`, at state `t`. -/
def CtxAt (t : SvmState) (m start key k : UInt64) : Prop :=
  t.readU64 (m + 0) = start ∧ t.readU64 (m + 8) = key ∧ t.readU64 (m + 16) = k
/-- **Fresh legs**, the open-portfolio premise: at this chain state and slot, the handler's own leg scan of the
    portfolio in slot `ip` (freshness `mode`, market context `[start, key, k]` at the stack top) passes from every
    state that differs from the serialized one on the stack only, returns the unclaimed PnL `pnl`, and leaves the
    stack word the payout division needs. `fresh_of_idle` discharges it when no leg is active. -/
def FreshOn (b : TxSlotBundle c ms sg ix pid ms.length) (ip : Nat) (mode : UInt8)
    (start key k pnl : UInt64) : Prop :=
  ∀ (t : SvmState) (m : Ptr), MemStackOr b.sPre t (fun _ => False) → t.stackSp = m → CtxAt t m start key k →
    StackRoom t 200 → TxForward.TxExecution (fun _ => False)
      (scanPvPflPosPnlLoop (AccountView.dataPtr (b.slotPtr ip)) m c.slot 0 0 mode) t
      fun r u => r = pnl ∧ StackRoom u 8

/-- `FreshOn` at the slots of a local setup. -/
abbrev Fresh (S : LocalTxSetup c ms sg ix pid) (ip : Nat) (mode : UInt8) (start key k pnl : UInt64) : Prop :=
  FreshOn S.slots ip mode start key k pnl
/-- The `active` byte of leg `i` of a portfolio account (`PflOff`, `LegOff`). -/
def legActive (i : Nat) : UInt64 := PflOff.headerSize + UInt64.ofNat i * PflOff.legStride + LegOff.active
/-- A portfolio with no active leg scans to its accumulator, at any state. -/
theorem scan_idle {f m slot : UInt64} {mode : UInt8} {t : SvmState}
    (idle : ∀ i : UInt64, i < MAX_LEGS →
      t.readU8 (f + PflOff.headerSize + i * PflOff.legStride + LegOff.active) = 0) :
    ∀ (k : Nat) (i acc : UInt64), i.toNat + k = 8 → scanPvPflPosPnlLoop f m slot i acc mode t = .ok acc t := by
  intro k
  induction k with
  | zero =>
    intro i acc h
    rw [scanPvPflPosPnlLoop, dite_eq_right fun lt => absurd (UInt64.lt_iff_toNat_lt.mp lt) (by
      change ¬ i.toNat < 8
      omega)]
    rfl
  | succ k ih =>
    intro i acc h
    have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
      change i.toNat < 8
      omega)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have next : (i + 1).toNat + k = 8 := by
      rw [u64_add_toNat_noWrap (h1 ▸ by omega), h1]
      omega
    rw [scanPvPflPosPnlLoop, dite_eq_left lt]
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, idle i lt]
    exact ih (i + 1) acc next
/-- **A leg-free portfolio is fresh**, in every mode and under any market context, with no unclaimed PnL. -/
theorem fresh_of_idle_on (b : TxSlotBundle c ms sg ix pid ms.length) {ip : Nat} (hp : ip < ms.length)
    (fp : SlotFacts b ip hp) (size : (b.acct ⟨ip, hp⟩).data.size = PflOff.size.toNat)
    (idle : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (b.acct ⟨ip, hp⟩).data (legActive i).toNat = 0)
    (mode : UInt8) (start key k : UInt64) : FreshOn b ip mode start key k 0 := by
  intro t m acc _ _ room
  have span := fp.spanValid (w := PflOff.size) (Nat.le_of_eq size.symm)
  refine ⟨0, t, TxForward.fwd_of_eq (scan_idle (fun i lt => ?_) 8 0 0 rfl), rfl, room.mono (by decide)⟩
  have hlt := UInt64.lt_iff_toNat_lt.mp lt
  have e := idle ⟨i.toNat, hlt⟩
  have hb := (by decide : ∀ j : Fin MAX_LEGS.toNat, (legActive j).toNat + 1 ≤ PflOff.size.toNat) ⟨i.toNat, hlt⟩
  simp only [legActive, UInt64.ofNat_toNat] at e hb
  rw [show AccountView.dataPtr (b.slotPtr ip) + PflOff.headerSize + i * PflOff.legStride + LegOff.active =
    AccountView.dataPtr (b.slotPtr ip) + (PflOff.headerSize + i * PflOff.legStride + LegOff.active) from by
      simp only [UInt64.add_assoc],
    acc.readU8_outside span hb (fun h => h), fp.readU8 _ (size ▸ hb)]
  exact e

theorem fresh_of_idle (S : LocalTxSetup c ms sg ix pid) {ip : Nat} (hp : ip < ms.length)
    (size : (S.slots.acct ⟨ip, hp⟩).data.size = PflOff.size.toNat)
    (idle : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (S.slots.acct ⟨ip, hp⟩).data (legActive i).toNat = 0)
    (mode : UInt8) (start key k : UInt64) : Fresh S ip mode start key k 0 :=
  fresh_of_idle_on S.slots hp (S.facts ip hp) size idle mode start key k

/-- **Fresh NAV**: where the vault still pins the portfolio and its legs are `Fresh`, `loadFreshPvNav` returns the
    realized equity `capital + totalLockedMm` (and the NAV with the unclaimed PnL), touching only the stack. -/
theorem fwd_nav_on {ms : List TxAccMeta} (b : TxSlotBundle c ms sg ix pid ms.length) {iv ip iq : Nat}
    (hv : iv < ms.length) (hp : ip < ms.length) (hq : iq < ms.length) (fv : SlotFacts b iv hv)
    (fp : SlotFacts b ip hp) (fq : SlotFacts b iq hq)
    (ha : ∀ i, b.acct i = c.acctOrEmpty (b.key i)) (kv : b.key ⟨iv, hv⟩ = vault)
    (kp : b.key ⟨ip, hp⟩ = pfl) (kq : b.key ⟨iq, hq⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {mode : UInt8} {start key k pnl : UInt64}
    (F : FreshOn b ip mode start key k pnl) (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    {t : SvmState} {m : Ptr} (acc : MemStackOr b.sPre t (fun _ => False)) (top : t.stackSp = m)
    (ctx : CtxAt t m start key k) (room : StackRoom t 200) :
    TxForward.TxExecution (fun _ => False)
      (loadFreshPvNav (AccountView.dataPtr (b.slotPtr iv)) (b.slotPtr ip) (b.slotPtr iq) m c.slot mode) t
      fun r u => r = (equity (pflOf c pfl), equity (pflOf c pfl) + pnl) ∧ StackRoom u 8 := by
  subst kv kp kq
  have pfit : PortfolioHeader.size.toNat ≤ (b.acct ⟨ip, hp⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq N.size.symm)
  have eV := (fv.readStruct (svm_codec PvVault) vfit).trans (by rw [ha])
  have eP := (fp.readStruct (svm_codec PortfolioHeader) pfit).trans (by rw [ha])
  have pSpan := fp.spanValid pfit
  have keyT : decide (readPubkey t (AccountView.keyPtr (b.slotPtr ip)) =
      readPubkey t (AccountView.dataPtr (b.slotPtr iv) + PvOff.vaultPortfolio)) =
      true := decide_eq_true (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accKeyOffset) (by decide)
    fun _ _ h => h).trans fp.key).trans (((acc.readPubkey_outside (fv.spanValid vfit) (off := PvOff.vaultPortfolio)
    (by decide) fun _ _ h => h).trans ((congrArg PvVault.portfolio eV).trans N.pflKey)).symm))
  have ownT : decide (readPubkey t (AccountView.ownerPtr (b.slotPtr ip)) =
      readPubkey t (AccountView.keyPtr (b.slotPtr iq))) =
      true := decide_eq_true (((acc.readPubkey_outside (hdrSpan fp) (off := ABI.accOwnerOffset) (by decide)
    fun _ _ h => h).trans (fp.owner.trans N.owner)).trans ((acc.readPubkey_outside (hdrSpan fq)
    (off := ABI.accKeyOffset) (by decide) fun _ _ h => h).trans fq.key).symm)
  have lenT : (t.readU64 (b.slotPtr ip + ABI.accDataLenOffset) == PflOff.size) = true := beq_iff_eq.mpr
    ((acc.readU64_outside (hdrSpan fp) (off := ABI.accDataLenOffset) (by decide) (fun _ _ h => h)).trans
      (fp.dataLen.trans (congrArg UInt64.ofNat N.size)))
  have magT : (t.readU32 (AccountView.dataPtr (b.slotPtr ip) + PflOff.magic) == MAGIC_PORTFOLIO) = true :=
    beq_iff_eq.mpr
      ((acc.readU32_outside pSpan (off := PflOff.magic) (by decide) (fun _ _ h => h)).trans
        ((congrArg PortfolioHeader.magic eP).trans N.magic))
  unfold loadFreshPvNav
  show TxForward.TxExecution _ _ _ _
  repeat svm_fwd_step
  svm_fwd_step using [F t m acc top ctx room]
  rename_i pnl' u _ _ hr room8 fS
  subst hr
  have accU := acc.trans_same fS
  have capU := (accU.readU64_outside pSpan (off := PflOff.capital) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.capital eP)
  have lockU := (accU.readU64_outside pSpan (off := PflOff.totalLockedMm) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.totalLockedMm eP)
  have ⟨sum, nav⟩ :
      (u.readU64 (AccountView.dataPtr (b.slotPtr ip) + PflOff.capital)).toNat +
        (u.readU64 (AccountView.dataPtr (b.slotPtr ip) + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      (u.readU64 (AccountView.dataPtr (b.slotPtr ip) + PflOff.capital) +
        u.readU64 (AccountView.dataPtr (b.slotPtr ip) + PflOff.totalLockedMm)).toNat +
      pnl'.toNat < 2 ^ 64 := ⟨capU ▸ lockU ▸ N.fits, capU ▸ lockU ▸ navFit⟩
  show TxForward.TxExecution _ _ _ _
  iterate 4 svm_fwd_step
  exact ⟨_, u, TxForward.fwd_pure u _, by rw [capU, lockU, equity], room8⟩

theorem fwd_nav {ms : List TxAccMeta} (S : LocalTxSetup c ms sg ix pid) {iv ip iq : Nat} (hv : iv < ms.length)
    (hp : ip < ms.length) (hq : iq < ms.length) (kv : S.slots.key ⟨iv, hv⟩ = vault)
    (kp : S.slots.key ⟨ip, hp⟩ = pfl) (kq : S.slots.key ⟨iq, hq⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {mode : UInt8} {start key k pnl : UInt64}
    (F : Fresh S ip mode start key k pnl) (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    {t : SvmState} {m : Ptr} (acc : MemStackOr (σ S) t (fun _ => False)) (top : t.stackSp = m)
    (ctx : CtxAt t m start key k) (room : StackRoom t 200) :
    TxForward.TxExecution (fun _ => False) (loadFreshPvNav (pd S iv) (sp S ip) (sp S iq) m c.slot mode) t
      fun r u => r = (equity (pflOf c pfl), equity (pflOf c pfl) + pnl) ∧ StackRoom u 8 :=
  fwd_nav_on S.slots hv hp hq (S.facts iv hv) (S.facts ip hp) (S.facts iq hq)
    (fun _ => rfl) kv kp kq N vfit F navFit
    acc top ctx room

/-- `Fresh` as `RequestWithdrawVault` runs the scan: portfolio in slot 3, active-market-strict mode, and the
    market context of the accounts trailing Core (slot 4). -/
abbrev ReqFresh (S : LocalTxSetup c ms sg ix pid) (pnl : UInt64) : Prop :=
  Fresh S 3 2 (if UInt64.ofNat ms.length - 5 > 0 then sp S 5 else 0) (AccountView.keyPtr (sp S 4))
    (UInt64.ofNat ms.length - 5) pnl
section
open SymExec Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open PromiseCoreKernelFwd PromiseCoreKernelFootprints TypedChainComposition

/-- Live maintenance margin and the two checked bounds in its computation. -/
def MarginReady (L : Leg) (M : Market) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64 ∧
  L.cachedMm.toNat = newMarginNat L M M.mmBps

/-- Active markets require a current oracle. Every current oracle requires a post-oracle leg. -/
def MarketReady (slot : UInt64) (L : Leg) (M : Market) : Prop :=
  M.magic = MAGIC_MARKET ∧ L.entryK = Specs.kSideOf M L.side ∧
  (M.status = STATUS_ACTIVE → M.lastOracleSlot = slot) ∧
  (M.lastOracleSlot = slot → L.postOracle = 1) ∧ MarginReady L M

def OpenLegReady (c : Chain) (ms : List TxAccMeta) (perc : Pubkey) (L : Leg) : Prop :=
  let a := c.acctOrEmpty L.market
  L.lastRefreshSlot = c.slot ∧ L.bankruptMark = 0 ∧
  (∃ j, ∃ hj : j < ms.length, 5 ≤ j ∧ (ms[j]'hj).key = L.market) ∧
  a.owner = perc ∧ a.data.size = Market.size.toNat ∧ MarketReady c.slot L (Market.readBytes a.data)

/-- The active-leg PnL fits, including flat legs. Only active nonflat legs need a market. -/
def PortfolioReady (c : Chain) (ms : List TxAccMeta) (pfl perc : Pubkey) (pnl : UInt64) : Prop :=
  let a := c.acctOrEmpty pfl
  pnl.toNat = TypedChainComposition.legSum Leg.posPnl a ∧
  ∀ i < 8, let L := legOf a i
           L.active ≠ 0 → L.side ≠ SIDE_FLAT → OpenLegReady c ms perc L

theorem pvMargin_eq (e oi raw mark bps lo : UInt64) :
    pvComputeMarginWithAdlFloor e oi raw mark bps lo = computeMarginWithAdlFloor e oi raw mark bps lo := by
  unfold pvComputeMarginWithAdlFloor computeMarginWithAdlFloor computeMarginReq
  split
  · rfl
  · simp only [bind_assoc]
    rfl

private theorem margin_run {L : Leg} {M : Market} {s : SvmState}
    (side : L.side ≠ SIDE_FLAT) (ok : MarginReady L M) (room : StackRoom s 24) :
    ∃ e a r t, effQtyCeil L.rawBasis (oiOf L M) (rawOf L M) s = .ok e a ∧
      pvComputeMarginWithAdlFloor e (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm a = .ok r t ∧
      L.cachedMm = (if L.rawBasis > 0 && r < M.minMm then M.minMm else r) ∧ StackCheck s t 24 := by
  obtain ⟨e, a, he⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (rawOf L M) (room.mono (by decide))
  obtain ⟨ve, se⟩ := effQtyCeil_spec (room.mono (by decide)) he
  have eq : e.toNat = effNat L M := by
    rw [ve, effNat]
    by_cases h : L.rawBasis = 0
    · simp [h]
      grind [UInt64.pos_iff_ne_zero]
    · rw [ite_eq_right (not_or.mpr ⟨side, h⟩)]
  have ra := se.1.room_after (need := 16) room
  obtain ⟨r, t, hr⟩ := marginAdlFloor_ok e (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm ra
    (eq ▸ ok.1) (eq ▸ ok.2.1)
  have vr := (computeMarginWithAdlFloor_spec ra hr).1
  refine ⟨e, a, r, t, he, by rw [pvMargin_eq, hr], ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    exact ok.2.2.trans (newMargin_toNat eq vr (by simp [side])).symm
  · refine StackCheck.trans
      (StackCheck.of_meta he (effQty_foot (act := true) (room.mono (show 8 ≤ 24 by decide)).1 he) ?_)
      (StackCheck.of_meta hr (computeMarginWithAdlFloor_foot ra.1 hr) ?_)
    · exact SvmMetaPres.ite _ (.pure _) (.ite _ (.pure _) (.mdc _ _ _))
    · unfold computeMarginWithAdlFloor computeMarginReq
      exact SvmMetaPres.ite _ (.pure _) (.bind (.ite _ (.pure _) (.bind (.mdc _ _ _) (fun _ => .mdc _ _ _)))
        (fun _ => .bind (.cadd _ _) (fun _ => .pure _)))

open LeanSVM.Verify.CheckedDispatch (bind_ok)

private theorem nonDup_ok {p : Ptr} {s : SvmState} (nd : s.readU8 p = ABI.nonDupMarker) :
    PercolatorVault.requireNonDup p s = .ok () s := by
  simp [PercolatorVault.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8, nd, SolanaM.require, SolanaM.pure]

private theorem checkEq {α β : Type} [BEq α] [LawfulBEq α] {x y : α} {s : SvmState}
    {f : Unit → SolanaM β} {err : UInt64} (h : x = y) : (SolanaM.require (x == y) err >>= f) s = f () s :=
  bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨beq_iff_eq.mpr h, rfl⟩)

private theorem hit {s : SvmState} {lp p key slot rem : UInt64} (room : StackRoom s 24)
    (v : SpanValid lp Leg.size) (nd : s.readU8 p = ABI.nonDupMarker) (pos : rem > 0)
    (eq : readPubkey s (AccountView.keyPtr p) = readPubkey s (lp + LegOff.market))
    (ow : readPubkey s (AccountView.ownerPtr p) = readPubkey s key)
    (dl : s.readU64 (p + ABI.accDataLenOffset) = MktOff.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT)
    (ready : MarketReady slot (Leg.read s lp) (Market.read s (AccountView.dataPtr p))) :
    ∃ t, verifyLegMarketEntryKLoop p lp key slot rem 2 s = .ok () t ∧ StackCheck s t 24 := by
  obtain ⟨magic, entry, oracle, post, hm⟩ := ready
  obtain ⟨e, a, r, t, he, hr, cache, cost⟩ := margin_run side hm room
  refine ⟨t, ?_, cost⟩
  rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok (nonDup_ok nd),
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true eq).symm, rfl⟩), ite_eq_left rfl,
    bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true ow).symm, rfl⟩)]
  erw [bind_ok (rfl : SolanaM.require true _ s = .ok () s),
    bind_ok (rfl : AccountView.dataLen p s = _), checkEq dl, bind_ok (rfl : loadU32 _ _ s = _), checkEq magic,
    bind_ok (rfl : loadU8 _ _ s = _), bind_ok (rfl : loadU64 _ _ s = _), bind_ok (rfl : loadU64 _ _ s = _)]
  let L := Leg.read s lp
  let d := AccountView.dataPtr p
  let M := Market.read s d
  have pick (x y : UInt64) :
      s.readU64 (d + if (s.readU8 (lp + LegOff.side) == SIDE_LONG) then x else y) =
      if L.side = SIDE_LONG then s.readU64 (d + x) else s.readU64 (d + y) := by
    change s.readU64 (d + if L.side == SIDE_LONG then x else y) = _
    simp only [beq_iff_eq]
    exact apply_ite (fun o => s.readU64 (d + o)) _ _ _
  rw [pick]
  simp only [Specs.kSideOf, beq_iff_eq] at entry
  erw [checkEq entry, bind_ok (rfl : loadU64 _ _ s = _), bind_ok (rfl : loadU8 _ _ s = _)]
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  split
  case' isTrue h =>
    have k := oracle (beq_iff_eq.mp h)
    erw [checkEq k, bind_ok (rfl : loadU8 _ _ s = _), checkEq (post k)]
  case' isFalse =>
    have k : (M.lastOracleSlot != slot || L.postOracle == 1) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
      exact (Classical.em _).elim (fun h => Or.inr (post h)) Or.inl
    erw [bind_ok (rfl : loadU8 _ _ s = _), bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨k, rfl⟩)]
  all_goals
    repeat rw [bind_ok (rfl : loadU64 _ _ s = _)]
    rw [pick, pick]
    have cp := (cost.fr.to_memStackOr room.2).readU64_outside v (off := LegOff.cachedMm)
      (by decide) (fun _ _ h => h)
    erw [bind_ok he, bind_ok hr, bind_ok (rfl : loadU64 _ _ t = _), cp, checkEq cache]
    rfl

/-- The accounts the request scan walks to reach `market`: a trailing slot `j` holds it, and every slot from the
    first trailing one up to `j` is a full (non-duplicate) record. -/
def WalkSlots (b : TxSlotBundle c ms sg ix pid ms.length) (market : Pubkey) : Prop :=
  ∃ j, ∃ hj : j < ms.length, 5 ≤ j ∧ (ms[j]'hj).key = market ∧
    ∀ k (hk : k < ms.length), 5 ≤ k → k ≤ j → SlotFacts b k hk

theorem legSearch_ok (b : TxSlotBundle c ms sg ix pid ms.length) (hn : 5 ≤ ms.length)
    (f4 : SlotFacts b 4 (by omega)) {s : SvmState} {lp : Ptr} (room : StackRoom s 24)
    (acc : MemStackOr b.sPre s (fun _ => False)) (v : SpanValid lp Leg.size)
    (side : (Leg.read s lp).side ≠ SIDE_FLAT)
    (ready : OpenLegReady c ms (ms[4]'(by omega)).key (Leg.read s lp))
    (walk : WalkSlots b (Leg.read s lp).market) :
    let k := UInt64.ofNat ms.length - 5
    ∃ t, verifyLegMarketEntryKLoop (if k > 0 then b.slotPtr 5 else 0) lp
      (AccountView.keyPtr (b.slotPtr 4)) c.slot k 2 s = .ok () t ∧ StackCheck s t 24 := by
  have v0 : (0 : UInt64).toNat = 0 := rfl
  have v1 : (1 : UInt64).toNat = 1 := rfl
  obtain ⟨_, _, _, owner, sz, market⟩ := ready
  obtain ⟨j, hj, lo, target, full⟩ := walk
  have keyAt (i : Nat) (hi : i < ms.length) (f : SlotFacts b i hi) :
      readPubkey s (AccountView.keyPtr (b.slotPtr i)) = (ms[i]'hi).key :=
    (acc.readPubkey_outside (hdrSpan f) (off := ABI.accKeyOffset) (by decide) (fun _ _ h => h)).trans f.key
  have len : (UInt64.ofNat ms.length - 5).toNat + 5 = ms.length := by
    have v5 : (5 : UInt64).toNat = 5 := rfl
    have e : (UInt64.ofNat ms.length).toNat = ms.length :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b.hB.1 (by decide))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    omega
  dsimp only
  rw [ite_eq_left (show UInt64.ofNat ms.length - 5 > 0 from UInt64.lt_iff_toNat_lt.mpr (by omega))]
  suffices ∀ (n i : Nat) (k : UInt64), 5 ≤ i → i + n = j → k.toNat + i = ms.length →
      ∃ t, verifyLegMarketEntryKLoop (b.slotPtr i) lp (AccountView.keyPtr (b.slotPtr 4)) c.slot k 2 s =
        .ok () t ∧ StackCheck s t 24 from this (j - 5) 5 _ (Nat.le_refl 5) (by omega) len
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i k start dist count
    have hi : i < ms.length := by omega
    have pos : k > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have f := full i hi start (by omega)
    have nd := u64_add_0 (b.slotPtr i) ▸ acc.readU8_outside (hdrSpan f) (off := 0) (by decide) (fun h => h)
    have marker : s.readU8 (b.slotPtr i) = ABI.nonDupMarker := nd.trans f.marker
    have key := keyAt i hi f
    by_cases matchKey : (ms[i]'hi).key = (Leg.read s lp).market
    · have a : b.acct ⟨i, hi⟩ = c.acctOrEmpty (Leg.read s lp).market := congrArg c.acctOrEmpty matchKey
      have size : (b.acct ⟨i, hi⟩).data.size = Market.size.toNat := a ▸ sz
      have fit := Nat.le_of_eq size.symm
      refine hit room v marker pos (key.trans matchKey) ?_ ?_ side ?_
      · rw [← a] at owner
        exact ((acc.readPubkey_outside (hdrSpan f) (off := ABI.accOwnerOffset) (by decide)
          (fun _ _ h => h)).trans f.owner).trans (owner.trans (keyAt 4 (by omega) f4).symm)
      · exact ((acc.readU64_outside (hdrSpan f) (off := ABI.accDataLenOffset) (by decide)
          (fun _ _ h => h)).trans f.dataLen).trans (congrArg UInt64.ofNat size)
      · have m : Market.read s (AccountView.dataPtr (b.slotPtr i)) = Market.readBytes (b.acct ⟨i, hi⟩).data :=
          (Market.read_eq_of_memStackOr (f.spanValid fit) acc (fun _ _ h => h)).trans
            (f.readStruct (svm_codec Market) fit)
        rw [m, a]
        exact market
    have ne : i ≠ j := fun e => matchKey (e ▸ target)
    have miss : readPubkey s (AccountView.keyPtr (b.slotPtr i)) ≠ readPubkey s (lp + LegOff.market) :=
      fun h => matchKey (key.symm.trans h)
    obtain ⟨t, run, cost⟩ := ih (n - 1) (by omega) (i + 1) (k - 1) (by omega) (by omega) (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega)
    have nxt : AccountView.nextCursor (b.slotPtr i) s = .ok (b.slotPtr (i + 1)) s :=
      (fwd_mktStart_of b hi f acc 1).run
    refine ⟨t, ?_, cost⟩
    rw [verifyLegMarketEntryKLoop, dite_eq_left pos, bind_ok (nonDup_ok marker),
      bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false miss).symm, rfl⟩),
      ite_eq_right (by decide), bind_ok nxt, run]

theorem keepCtx {s t : SvmState} {m start key k : Ptr} {n : Nat}
    (cost : StackCheck s t n) (spLe : s.stackSp.toNat ≤ m.toNat) (hi : m.toNat ≤ STACK_MEM_HI.toNat)
    (ctx : CtxAt s m start key k) : CtxAt t m start key k := by
  have keep (o : UInt64) (h : o.toNat ≤ 16) : t.readU64 (m + o) = s.readU64 (m + o) := by
    have max : m.toNat + 24 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hi 24) (by decide)
    have add : (m + o).toNat = m.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cost.fr.readU64_preserved (by omega) (by omega) (fun _ _ h => h)
  exact ⟨(keep 0 (by decide)).trans ctx.1, (keep 8 (by decide)).trans ctx.2.1,
    (keep 16 (by decide)).trans ctx.2.2⟩

/-- Chain-data conditions discharge the request scan from the slots it reads: the portfolio, Core and, per
    active nonflat leg, the walk to its market. -/
theorem reqFresh_of_walk (b : TxSlotBundle c ms sg ix pid ms.length) (hn : 5 ≤ ms.length)
    (nd3 : b.nonDup ⟨3, by omega⟩ = true) (f4 : SlotFacts b 4 (by omega))
    {pnl : UInt64} (size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl)
    (walk : ∀ i < 8, let L := legOf (c.acctOrEmpty (ms[3]'(by omega)).key) i
      L.active ≠ 0 → L.side ≠ SIDE_FLAT → WalkSlots b L.market) :
    FreshOn b 3 2 (if UInt64.ofNat ms.length - 5 > 0 then b.slotPtr 5 else 0) (AccountView.keyPtr (b.slotPtr 4))
      (UInt64.ofNat ms.length - 5) pnl := by
  intro t m mem spEq context room
  let a := c.acctOrEmpty (ms[3]'(by omega)).key
  let due (i : Nat) := if (legOf a i).active = 0 then 0 else (legOf a i).posPnl.toNat
  let k := UInt64.ofNat ms.length - 5
  have hi : m.toNat ≤ STACK_MEM_HI.toNat := spEq ▸ room.2
  -- Each leg spends at most 24 bytes, with eight more reserved for the payout division.
  have step (n : Nat) (s : SvmState) (i x : UInt64) (count : i.toNat + n = 8)
      (acc : MemStackOr b.sPre s (fun _ => False)) (le : s.stackSp.toNat ≤ m.toNat)
      (ctx : CtxAt s m (if k > 0 then b.slotPtr 5 else 0) (AccountView.keyPtr (b.slotPtr 4)) k)
      (space : StackRoom s (8 + n * 24))
      (sum : x.toNat + ((List.range' i.toNat n).map due).sum = pnl.toNat) :
      ∃ u, scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot i x 2 s = .ok pnl u ∧ StackCheck s u (n * 24) := by
    induction n generalizing s i x with
    | zero =>
      have eq : x = pnl := UInt64.toNat_inj.mp (by simpa using sum)
      refine ⟨s, ?_, StackCheck.refl ..⟩
      rw [scanPvPflPosPnlLoop, dite_eq_right (fun h => absurd (UInt64.lt_iff_toNat_lt.mp h)
        (show ¬ i.toNat < 8 by omega)), eq]
      rfl
    | succ n ih =>
      have ht : i.toNat < 8 := by omega
      have lt : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr ht
      have next : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (show i.toNat + 1 < 2 ^ 64 by omega)
      have slot : 3 < ms.length := by omega
      have fit : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨3, slot⟩).data.size := Nat.le_of_eq size.symm
      let lp := legPtrAt (b.dataPtr 3) i
      let L := legOf a i.toNat
      have valid : SpanValid lp Leg.size := portfolioLayout.slot_spanValid
        (portfolioLayout.frame_of_spanValid ((slotFacts b (by omega) nd3).spanValid fit)) ht
      have view : Leg.read s lp = L := by
        have e := (portfolioLayout.readBytes_pre b (i := ⟨3, slot⟩) nd3 fit).2.1 i.toNat ht
        rw [UInt64.ofNat_toNat] at e
        exact (Leg.read_eq_of_memStackOr valid acc (fun _ _ h => h)).trans e.symm
      simp only [List.range', List.map_cons, List.sum_cons] at sum
      suffices ∃ u d, StackCheck s u 24 ∧ d.toNat = x.toNat + due i.toNat ∧
          scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot i x 2 s =
            scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) d 2 u by
        obtain ⟨u, d, cost, subtotal, run⟩ := this
        obtain ⟨w, tail, rest⟩ := ih u (i + 1) d (by omega)
          (acc.trans_same (cost.fr.to_memStackOr space.2)) (Nat.le_trans cost.fr.spLe le)
          (keepCtx cost le hi ctx) (cost.step.room_after (space.mono (by omega)))
          (by rw [subtotal, next, Nat.add_assoc, sum])
        exact ⟨w, run.trans tail, (show 24 + n * 24 = (n + 1) * 24 by omega) ▸ cost.trans rest⟩
      rw [scanPvPflPosPnlLoop, dite_eq_left lt, bind_ok (rfl : loadU8 _ _ s = _)]
      by_cases act : L.active = 0
      · refine ⟨s, x, StackCheck.refl .., by simp [due, show (legOf a i.toNat).active = 0 from act], ?_⟩
        erw [ite_eq_right (mt bne_iff_ne.mp (fun h => h ((congrArg Leg.active view).trans act)))]
      have value : due i.toNat = L.posPnl.toNat := ite_eq_right act
      have fitP : x.toNat + L.posPnl.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) pnl.toNat_lt
      have active := bne_iff_ne.mpr (show (Leg.read s lp).active ≠ 0 by simpa only [view] using act)
      erw [ite_eq_left active, bind_ok (rfl : loadU8 _ _ s = _)]
      have total : (x + L.posPnl).toNat = x.toNat + due i.toNat := value ▸ u64_add_toNat_noWrap fitP
      have pay (u : SvmState) (cost : StackCheck s u 24) :
          (loadU64 lp LegOff.posPnl >>= fun p => checkedAdd64 x p >>= fun d =>
            scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) d 2) u =
          scanPvPflPosPnlLoop (b.dataPtr 3) m c.slot (i + 1) (x + L.posPnl) 2 u := by
        have read := (cost.fr.to_memStackOr space.2).readU64_outside valid (off := LegOff.posPnl)
          (by decide) (fun _ _ h => h)
        rw [bind_ok (rfl : loadU64 _ _ u = _), read.trans (congrArg Leg.posPnl view),
          bind_ok (checkedAdd64_succeeds _ _ u fitP)]
      by_cases flat : (Leg.read s lp).side = SIDE_FLAT
      · refine ⟨s, x + L.posPnl, StackCheck.refl .., total, ?_⟩
        erw [ite_eq_right (fun h => bne_iff_ne.mp h flat)]
        exact pay s (StackCheck.refl ..)
      have openLeg := ready.2 i.toNat ht act (show L.side ≠ SIDE_FLAT from view ▸ flat)
      have ok : OpenLegReady c ms (ms[4]'(by omega)).key (Leg.read s lp) := view ▸ openLeg
      have reach : WalkSlots b (Leg.read s lp).market :=
        view ▸ walk i.toNat ht act (show L.side ≠ SIDE_FLAT from view ▸ flat)
      obtain ⟨u, check, cost⟩ := legSearch_ok b hn f4 (space.mono (by omega)) acc valid flat ok reach
      refine ⟨u, x + L.posPnl, cost, total, ?_⟩
      erw [ite_eq_left (bne_iff_ne.mpr flat), bind_ok (rfl : loadU64 _ _ s = _),
        checkEq ok.1, bind_ok (rfl : loadU8 _ _ s = _), checkEq ok.2.1]
      repeat rw [bind_ok (rfl : loadU64 _ _ s = _)]
      erw [ctx.1, ctx.2.1, ctx.2.2, bind_ok check]
      exact pay u cost
  have sum := ready.1
  rw [TypedChainComposition.legSum, List.range_eq_range'] at sum
  obtain ⟨u, run, cost⟩ := step 8 t 0 0 rfl mem (Nat.le_of_eq (congrArg UInt64.toNat spEq)) context room
    ((Nat.zero_add _).trans sum.symm)
  exact ⟨pnl, u, ⟨run, cost.fr.to_memStackOr room.2, cost.fr.spLe, cost.fr.slotEq, cost.unix, cost.epoch⟩,
    rfl, cost.step.room_after room⟩

/-- Chain-data conditions discharge the request scan for arbitrary mixtures of open and flat legs. -/
theorem reqFresh_of_ready (S : LocalTxSetup c ms sg ix pid) (hn : 5 ≤ ms.length)
    {pnl : UInt64} (size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat)
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl) : ReqFresh S pnl :=
  reqFresh_of_walk S.slots hn (S.nonDup ⟨3, by omega⟩) (S.facts 4 (by omega)) size ready fun i hi act side =>
    have ⟨j, hj, lo, key⟩ := (ready.2 i hi act side).2.2.1
    ⟨j, hj, lo, key, fun k hk _ _ => S.facts k hk⟩

/-- Cancel writes only the vault and receipt. The portfolio and every supplied market remain fresh. -/
theorem PortfolioReady.after_cancel {c' : Chain} (S : LocalTxSetup c' ms sg ix pid) (hn : 5 ≤ ms.length)
    {pnl : UInt64}
    (ready : PortfolioReady c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl)
    (slot : c'.slot = c.slot)
    (same : ∀ k ∉ [(ms[0]'(by omega)).key, (ms[1]'(by omega)).key], c'.acctOrEmpty k = c.acctOrEmpty k) :
    PortfolioReady c' ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl := by
  have keep (j : Nat) (hj : j < ms.length) (lo : 3 ≤ j) :
      c'.acctOrEmpty (ms[j]'hj).key = c.acctOrEmpty (ms[j]'hj).key := by
    apply same
    simp
    exact ⟨S.key_ne (i := ⟨j, hj⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (show j ≠ 0 by omega)),
      S.key_ne (i := ⟨j, hj⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show j ≠ 1 by omega))⟩
  have h := keep 3 (by omega) (by decide)
  rw [PortfolioReady, h]
  refine ⟨ready.1, ?_⟩
  intro i hi L act side
  have ok := ready.2 i hi act side
  obtain ⟨j, hj, lo, e⟩ := ok.2.2.1
  have market : c'.acctOrEmpty L.market = c.acctOrEmpty L.market := e ▸ keep j hj (by omega)
  rw [OpenLegReady, market, slot]
  exact ok
end

/-- **Market context**: after the clock read (`w.stackSp = s₀.stackSp - 40`), the 24-byte allocation and its three
    stores touch no account memory, and leave the context at the stack top with room for the leg scan. -/
theorem fwd_ctx {α : Type} {W : Ptr → Prop} {Q : α → SvmState → Prop} {k : Ptr → SolanaM α} {s₀ w : SvmState}
    {x y z : UInt64} (room : StackRoom s₀ 264) (ha : w.stackSp = s₀.stackSp - 40)
    (next : ∀ m t, MemStackOr w t (fun _ => False) → t.stackSp = m → CtxAt t m x y z → StackRoom t 200 →
      TxForward.TxExecution W (k m) t Q) :
    TxForward.TxExecution W (stackAlloc 24 >>= fun m => storeU64 m 0 x >>= fun _ => storeU64 m 8 y >>= fun _ =>
      storeU64 m 16 z >>= fun _ => k m) w Q := by
  have ⟨lo, hi⟩ := room
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have aN : w.stackSp.toNat = s₀.stackSp.toNat - 40 := ha ▸ u64_sub_toNat_noWrap (Nat.le_trans (by decide) lo)
  have h24 : (24 + 7 &&& 18446744073709551608 : UInt64).toNat = 24 := rfl
  have mN : (w.stackSp - (24 + 7 &&& 18446744073709551608)).toNat = s₀.stackSp.toNat - 64 := by
    rw [u64_sub_toNat_noWrap (aN ▸ h24 ▸ (by omega : 24 ≤ s₀.stackSp.toNat - 40)), aN, h24]
    omega
  have roomW : StackRoom w (24 + 7 &&& 18446744073709551608 : UInt64).toNat :=
    ⟨h24 ▸ (by omega : 24 ≤ w.stackSp.toNat), by omega⟩
  have dj {a b : UInt64} (h : a.toNat + 8 ≤ b.toNat) : spansDisjoint b 8 a 8 := .inr h
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step
  rename_i fA
  generalize w.stackSp - (24 + 7 &&& 18446744073709551608) = m at *
  have ⟨n0, n8, n16⟩ : (m + 0).toNat = m.toNat ∧ (m + 8).toNat = m.toNat + 8 ∧ (m + 16).toNat = m.toNat + 16 :=
    ⟨congrArg UInt64.toNat (u64_add_0 m), u64_add_toNat_noWrap (show m.toNat + 8 < 2 ^ 64 from by omega),
      u64_add_toNat_noWrap (show m.toNat + 16 < 2 ^ 64 from by omega)⟩
  have ⟨k0, k8, k16⟩ : (m + 0).toNat + 8 ≤ STACK_MEM_HI.toNat ∧ (m + 8).toNat + 8 ≤ STACK_MEM_HI.toNat ∧
      (m + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := ⟨by omega, by omega, by omega⟩
  show TxForward.TxExecution _ _ _ _
  svm_fwd_step using [fwd_stackStore]
  rename_i fS0
  svm_fwd_step using [fwd_stackStore]
  rename_i fS1
  svm_fwd_step using [fwd_stackStore]
  rename_i fS2
  refine next m _ (((fA.trans_same fS0).trans_same fS1).trans_same fS2) rfl ⟨?_, ?_, ?_⟩
    ⟨show 200 ≤ m.toNat from by omega, show m.toNat ≤ STACK_MEM_HI.toNat from by omega⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)), SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (dj (by omega)), SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same _ _ _
section QueryContracts

/-- Every read executed by `RequestWithdrawVault`'s fixed-account query (`requestQuery`) stays inside
    the serialized account data, including on every rejection branch (SIMD-0460), while the dynamic
    trailing-market `loadFreshPvNav` scan inside `requestClock` is separately guarded by runtime
    `dataLen` checks. -/
theorem requestWithdrawVault_bounded : PercolatorVault.requestAction.Bounded := by
  intro x _
  svm_query_bounds [PercolatorVault.requestAction, requestQuery]

/-- Every successful `RequestWithdrawVault` update writes distinct, writable, program-owned, in-bounds accounts. -/
theorem requestWithdrawVault_safe : PercolatorVault.requestAction.Safe := by
  intro x slot fs₁ fs₂ h
  obtain ⟨_, a, read, b, _, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp h
  svm_query_ok [PercolatorVault.requestAction, requestQuery] at read
  obtain ⟨ne, wrV, wrR, _, ⟨ownV, szV, _⟩, _, ownR, szR, _⟩ := read
  refine PromiseDelayedExitFwdKit.twoAcct_safe ne wrV ownV szV wrR ownR szR ?_ ?_
  all_goals intro f hf
  all_goals simp only [PercolatorVault.requestAction, Writes.put, Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  all_goals rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide

/-- Every read executed by `CancelWithdrawVault`'s query stays inside the serialized account data,
    including on every rejection branch (SIMD-0460). -/
theorem cancelWithdrawVault_bounded : PercolatorVault.cancelAction.Bounded := by
  intro x _
  svm_query_bounds [PercolatorVault.cancelAction, cancelQuery]

/-- Every successful `CancelWithdrawVault` update writes distinct, writable, program-owned, in-bounds accounts. -/
theorem cancelWithdrawVault_safe : PercolatorVault.cancelAction.Safe := by
  intro x slot fs₁ fs₂ h
  obtain ⟨_, a, read, b, _, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp h
  svm_query_ok [PercolatorVault.cancelAction, cancelQuery] at read
  obtain ⟨ne, wrV, wrR, _, ⟨ownV, szV, _⟩, ownR, szR, _⟩ := read
  refine PromiseDelayedExitFwdKit.twoAcct_safe ne wrV ownV szV wrR ownR szR ?_ ?_
  all_goals intro f hf
  all_goals simp only [PercolatorVault.cancelAction, Writes.put, Writes.nil, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  all_goals rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide

def requestIndex : RequestPos → Fin (RM).length
  | .vault => ⟨0, slot!⟩
  | .receipt => ⟨1, slot!⟩
  | .owner => ⟨2, slot!⟩
  | .vaultPfl => ⟨3, slot!⟩
  | .percProg => ⟨4, slot!⟩

def cancelIndex : CancelPos → Fin (exitMetas vault receipt owner ow tail).length
  | .vault => ⟨0, slot!⟩
  | .receipt => ⟨1, slot!⟩
  | .owner => ⟨2, slot!⟩

private theorem commit_exit_update2 {ι α β : Type} {len : UInt64} {u : Query.Update2 ι len α β}
    {S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid}
    {index : ι → Fin (exitMetas vault receipt owner ow tail).length}
    {newPend : UInt64} {fs₂ : Contract.Words} {res : PvRec}
    (hi : index u.first = ⟨0, slot!⟩) (hj : index u.second = ⟨1, slot!⟩)
    (safe : u.Safe) (signed : P.Signed [owner])
    (funded : Funded c (exitMetas vault receipt owner ow tail)) (R : Bound pid vault receipt owner c)
    (ver : Verified (u.model (Query.inputs c (exitMetas vault receipt owner ow tail) [owner] ix pid index) c.slot)
      (fun _ _ => False) ⟨pid, exitMetas vault receipt owner ow tail, [owner]⟩ c
      { S.slots.sPre with stackSp := STACK_MEM_HI } (PercolatorVault.dispatch ACC_MEM_LO)
      (dirtyData S.slots [index u.first, index u.second])
      (u.Written (Query.inputs c (exitMetas vault receipt owner ow tail) [owner] ix pid index) c.slot
        (S.slots.dataPtr (index u.first)) (S.slots.dataPtr (index u.second)) S.slots.sPre))
    (hEval : u.eval (Query.inputs c (exitMetas vault receipt owner ow tail) [owner] ix pid index) c.slot =
      .ok ([(PvOff.totalPendingShares, newPend)], fs₂))
    (hRec : ∀ st : SvmState, SpanValid (rd S) PvRec.size → PvRec.read st (rd S) = recOf c receipt →
      PvRec.read (Contract.writeWords (rd S) st fs₂) (rd S) = res) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) receipt = res ∧
      vaultOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) vault =
        { vaultOf c vault with totalPending := newPend } := by
  have fit₂ : ∀ f ∈ fs₂, f.1.toNat + 8 ≤ PvRec.size.toNat := by
    have hFit := (safe _ _ _ _ hEval).2.2.2.2.2.2
    intro f hf
    have hf' := hFit f hf
    simp only [Query.inputs, hj, exitMetas, List.getElem_cons_succ, List.getElem_cons_zero] at hf'
    exact R.rSize ▸ hf'
  have ⟨fv, fr⟩ : _ ∧ _ := ⟨S.facts 0 slot!, S.facts 1 slot!⟩
  have ⟨vfit, rfit⟩ : PvVault.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size ∧
      PvRec.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size := ⟨Nat.le_of_eq R.vSize.symm, Nat.le_of_eq R.rSize.symm⟩
  have vSpan := fv.spanValid vfit
  have rSpan := fr.spanValid rfit
  have d : spansDisjoint (rd S + 0) PvRec.size (vd S + 0) PvVault.size := S.dataDisjoint (i := ⟨1, slot!⟩)
    (j := ⟨0, slot!⟩) (Fin.ne_of_val_ne Nat.one_ne_zero) (Nat.le_trans rfit (Nat.le_add_right _ _))
    (Nat.le_trans vfit (Nat.le_add_right _ _))
  rw [u64_add_0, u64_add_0] at d
  have cross : ∀ x, inSpan (rd S) PvRec.size x → ¬ inSpan (vd S) PvVault.size x :=
    fun _ => not_inSpan_of_spansDisjoint (spansDisjoint_symm d)
  have eV : PvVault.read (σ S) (vd S) = vaultOf c vault := pre_view S ⟨0, slot!⟩ vault (svm_codec PvVault) vfit
  have eR : PvRec.read (σ S) (rd S) = recOf c receipt := pre_view S ⟨1, slot!⟩ receipt (svm_codec PvRec) rfit
  have ok := (u.enabled safe index c.slot).mpr ⟨_, hEval⟩
  obtain ⟨t, p, wr⟩ := exists_exit_step_of_txExecution (P := P) (dirty := exitD) S signed (ver.forward ok)
    (fun _ h => by
      rw [hi, hj] at h
      exact h) (by svm_slots_writable) funded
  obtain ⟨fs₁, fs₂', w, eqW, memW, postMem⟩ := wr
  rw [hEval, Except.ok.injEq, Prod.mk.injEq] at eqW
  obtain ⟨rfl, rfl⟩ := eqW
  rw [hi, hj] at postMem
  dsimp only [TxSlotBundle.dataPtr] at postMem
  have keepV : ∀ (st : SvmState) (fs : Contract.Words), (∀ f ∈ fs, f.1.toNat + 8 ≤ PvRec.size.toNat) →
      PvVault.read (Contract.writeWords (rd S) st fs) (vd S) = PvVault.read st (vd S) := by
    intro st fs hfs
    induction fs generalizing st with
    | nil => rfl
    | cons f rest ih =>
      refine (ih _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg))).trans ?_
      have fn := rSpan.field_noWrap (off := f.1) (w := 8) (hfs f List.mem_cons_self)
      exact PvVault.read_eq_of_memStackOr vSpan (TxForward.fwd_storeU64 (rd S) f.1 f.2 st fn.2.1).mem
        fun x hv hr => cross x ⟨Nat.le_trans (fn.1 ▸ Nat.le_add_right _ _) hr.1,
          Nat.lt_of_lt_of_le hr.2 (fn.1 ▸ Nat.add_assoc (rd S).toNat f.1.toNat 8 ▸
            Nat.add_le_add_left (hfs f List.mem_cons_self) _)⟩ hv
  have rV : PvVault.read t (vd S) = { vaultOf c vault with totalPending := newPend } := by
    refine (PvVault.read_eq_of_memStackOr vSpan (fun x _ => congrFun postMem x) (fun _ _ h => h)).trans ?_
    rw [keepV _ fs₂ fit₂]
    simp only [Contract.writeWords, wr_total vSpan, PvVault.read_eq_of_memStackOr vSpan memW (fun _ _ h => h), eV]
  have rR : PvRec.read t (rd S) = res := by
    refine (PvRec.read_eq_of_memStackOr rSpan (fun x _ => congrFun postMem x) (fun _ _ h => h)).trans ?_
    apply hRec _ rSpan
    dsimp only [Contract.writeWords]
    have fn := vSpan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)
    have hKeep : PvRec.read (w.writeU64 (vd S + PvOff.totalPendingShares) newPend) (rd S) = PvRec.read w (rd S) :=
      PvRec.read_eq_of_memStackOr rSpan
        (TxForward.fwd_storeU64 (vd S) PvOff.totalPendingShares newPend w fn.2.1).mem fun x hr hv =>
        cross x hr ⟨Nat.le_trans (fn.1 ▸ Nat.le_add_right _ _) hv.1,
          Nat.lt_of_lt_of_le hv.2 (fn.1 ▸ Nat.add_assoc (vd S).toNat PvOff.totalPendingShares.toNat 8 ▸
            Nat.add_le_add_left (by decide) _)⟩
    exact hKeep.trans ((PvRec.read_eq_of_memStackOr rSpan memW (fun _ _ h => h)).trans eR)
  exact ⟨t, p, (post_view p ⟨1, slot!⟩ receipt (svm_codec PvRec) (Nat.le_of_eq R.rSize.symm)).trans rR,
    (post_view p ⟨0, slot!⟩ vault (svm_codec PvVault) (Nat.le_of_eq R.vSize.symm)).trans rV⟩

end QueryContracts

private def parseVault5Raw (input : Ptr) :
    SolanaM (UInt64 × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr) := do
  let (n, a0, ix, progId) ← LeanSVM.Input.parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  PercolatorVault.requireNonDup a0
  PercolatorVault.requireNonDup a1
  PercolatorVault.requireNonDup a2
  PercolatorVault.requireNonDup a3
  PercolatorVault.requireNonDup a4
  pure (n, a0, a1, a2, a3, a4, ix, progId)

private theorem parseVault5Raw_ok (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    {s : SvmState} (hMem : s.mem = (σ S).mem) :
    parseVault5Raw ACC_MEM_LO s =
      .ok (UInt64.ofNat ms.length, sp S 0, sp S 1, sp S 2, sp S 3, sp S 4,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) s := by
  have hv := validSerializedInput_of_mem_eq (s1 := σ S) (s2 := s) hMem S.slots.validInput
  have h5s : 5 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h5
  have g5 : decide (UInt64.ofNat S.slots.specs.length ≥ 5) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h5s))
  have nc (j : Nat) (hj : j < 4) : AccountView.nextCursor (sp S j) s = .ok (sp S (j + 1)) s :=
    hv.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h5s)
  have nd (j : Nat) (hj : j < 5) : PercolatorVault.requireNonDup (sp S j) s = .ok () s :=
    nonDup_ok (s := s) (by
      change s.mem (sp S j) = _
      rw [hMem]
      exact (S.facts j (by omega)).marker)
  unfold parseVault5Raw
  have hLenEq : S.slots.specs.length = ms.length := by simp [TxSlotBundle.specs, txAccSpecs_length]
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  rw [CheckedDispatch.bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨g5, rfl⟩)]
  exact (CheckedDispatch.bind_ok (nc 0 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 1 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 2 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 3 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 0 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 1 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 2 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 3 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 4 (by decide))).trans (by
      rw [hLenEq]
      rfl)))))))))

private def parseVault5 {ι : Type}
    (mkSlot : AccountView → AccountView → AccountView → AccountView → AccountView → ι → AccountView)
    (input : Ptr) : SolanaM (Query.Cursor ι) :=
  parseVault5Raw input >>= fun (_, a0, a1, a2, a3, a4, ix, progId) => pure ⟨mkSlot a0 a1 a2 a3 a4, ix, progId⟩

private theorem parseVault5_ok {ι : Type}
    (mkSlot : AccountView → AccountView → AccountView → AccountView → AccountView → ι → AccountView)
    (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length) {s : SvmState} (hMem : s.mem = (σ S).mem)
    (idx : ι → Fin ms.length)
    (hIdx : ∀ i, mkSlot (sp S 0) (sp S 1) (sp S 2) (sp S 3) (sp S 4) i = S.slots.slotPtr (idx i)) :
    parseVault5 mkSlot ACC_MEM_LO s = .ok (Query.slotCursor S.slots idx) s := by
  simp only [parseVault5, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, parseVault5Raw_ok S h5 hMem]
  exact congrArg (fun slot => SvmStep.ok (Query.Cursor.mk slot (TxBuilderAuto.ixSlice S.slots) S.slots.progIdPtr) s)
    (funext hIdx)

/-- **`RequestWithdrawVault` exists on an open portfolio**: for the receipt owner with `0 < req ≤ shares ≤
    totalShares`, no pending request and `PortfolioReady`, `dispatch` commits. The receipt queues `req` with its
    request slot, unlock slot `c.slot + withdrawDelaySlots` and the exit cap `floor(req * (capital + totalLockedMm) /
    totalShares)` (`requested`), and the vault's pending total grows by `req`. -/
theorem vault_request_withdraw_exists (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (funded : Funded c RM)
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c RM [owner] t) receipt = requested c vault pfl ix (recOf c receipt) ∧
      vaultOf (commitTx c RM [owner] t) vault =
        { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } := by
  have vNeR : vault ≠ receipt := S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have lenPos : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) len
  have hOp : CheckedDispatch.OpcodeInput 5 ACC_MEM_LO (σ S) :=
    ⟨_, _, _, _, TxBuilderAuto.parseIxOnly_ok S.slots, S.ixLen ▸ lenPos,
      (u64_add_0 _ ▸ S.ixByte 0 lenPos).trans tag⟩
  have route : PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      PercolatorVault.requestAction.run
        (requestClock (UInt64.ofNat (RM).length) (sp S 0) (sp S 3) (sp S 4))
        (Query.cursor S requestIndex) (σ S) := by
    refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).trans ?_
    change handleRequestWithdrawVault ACC_MEM_LO (σ S) = _
    have hEq : handleRequestWithdrawVault ACC_MEM_LO (σ S) =
        (parseVault5Raw ACC_MEM_LO >>= fun (n, v, r, o, p, q, ix, pid) =>
          PercolatorVault.requestAction.run (requestClock n v p q)
            ⟨fun i : RequestPos => match i with
              | .vault => v | .receipt => r | .owner => o | .vaultPfl => p | .percProg => q, ix, pid⟩) (σ S) := by
      simp only [handleRequestWithdrawVault, parseVault5Raw, bind_assoc, pure_bind]
      rfl
    rw [hEq, CheckedDispatch.bind_ok (parseVault5Raw_ok S slot! rfl)]
    exact congrArg (fun cur => PercolatorVault.requestAction.run
        (requestClock (UInt64.ofNat (RM).length) (sp S 0) (sp S 3) (sp S 4)) cur (σ S)) (by
      congr 1
      funext i
      cases i
      all_goals rfl)
  have clockExec : TxForward.TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat (RM).length) (sp S 0) (sp S 3) (sp S 4)) (σ S) fun r _ => r = c.slot := by
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) (σ S) (S.room (by decide)) (stack_aligned S)
    have room64 : StackRoom (σ S) 264 := S.room (by decide)
    unfold requestClock
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [ck.1]
    have hmem := ck.1.mem
    simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_mktStart S (i := 4) slot! hmem (UInt64.ofNat (RM).length - 5)]
    refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
    have acc5 := hmem.trans_same fS
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_nav S (iv := 0) (ip := 3) (iq := 4) slot! slot! slot! rfl rfl rfl N
      (Nat.le_of_eq R.vSize.symm) (reqFresh_of_ready S slot! N.size F) navFit acc5 top ctx room5]
    exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩
  obtain ⟨_, wClk, time, rfl⟩ := clockExec
  let res := requested c vault pfl ix (recOf c receipt)
  refine commit_exit_update2 (fs₂ :=
      [(PvRecOff.cumShareSlots, res.cum), (PvRecOff.lastAccrualSlot, res.lastAccrual),
       (PvRecOff.pendingWithdrawShares, res.pending), (PvRecOff.withdrawRequestSlot, res.requestSlot),
       (PvRecOff.withdrawUnlockSlot, res.unlock), (PvRecOff.exitCapPayout, res.exitCap)])
    rfl rfl requestWithdrawVault_safe signed funded R
    (PercolatorVault.requestAction.verify requestWithdrawVault_safe requestWithdrawVault_bounded S requestIndex
      STACK_MEM_HI c.slot time route) ?_ ?_
  · have hEqCap : (if equity (pflOf c pfl) == 0 then
        (Pure.pure (f := Query.Scalar) 0) else
        Query.Scalar.mulDiv (ixReq ix) (equity (pflOf c pfl)) (vaultOf c vault).totalShares).eval =
        .ok res.exitCap := by
      by_cases hz : equity (pflOf c pfl) = 0
      · simp [hz, res, requested, floorMulDiv]
        rfl
      · have hne : (vaultOf c vault).totalShares ≠ 0 := fun h =>
          Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos)
            (h ▸ UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))
        have hq : (ixReq ix).toNat * (equity (pflOf c pfl)).toNat /
            (vaultOf c vault).totalShares.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _
            (UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))) (UInt64.toNat_lt _)
        simp only [beq_iff_eq, hz, ↓reduceIte, Query.Scalar.mulDiv, hne, hq, ne_eq, not_false_eq_true,
          and_self, res, requested, floorMulDiv]
    refine (Query.Update2.eval_ok ..).mpr ⟨len,
      ⟨ixReq ix, (recOf c receipt).shares, (vaultOf c vault).totalShares, (vaultOf c vault).delay,
       (vaultOf c vault).totalPending, (recOf c receipt).lastAccrual, (recOf c receipt).cum,
       (pflOf c pfl).capital, (pflOf c pfl).totalLockedMm⟩, ?_,
      ⟨c.slot + (vaultOf c vault).delay, res.exitCap, (vaultOf c vault).totalPending + ixReq ix, res.cum⟩, ?_,
      rfl, rfl⟩
    · svm_query_ok [PercolatorVault.requestAction, requestQuery]
      refine ⟨by simp [Query.inputs, requestIndex, exitMetas, vNeR], S.metaWritable ⟨0, slot!⟩ rfl,
        S.metaWritable ⟨1, slot!⟩ rfl, decide_eq_true (List.mem_singleton_self _),
        ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
        decide_eq_true N.percKey.symm, decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
        decide_eq_true R.rVault, decide_eq_true R.rMine, ?_, idle,
        decide_eq_true N.pflKey.symm, decide_eq_true N.owner, congrArg UInt64.ofNat N.size, N.magic, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
    · simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec, Query.Scalar.eval_ok_bind,
        Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure, Query.Scalar.add, due, N.fits, fitPend,
        ↓reduceIte, Except.ok.injEq]
      refine ⟨c.slot + (vaultOf c vault).delay, rfl, equity (pflOf c pfl), rfl, res.exitCap, ?_,
        (vaultOf c vault).totalPending + ixReq ix, rfl, ?_⟩
      · by_cases hz : equity (pflOf c pfl) = 0
        · exact Or.inl ⟨beq_iff_eq.mpr hz, by simp [hz, res, requested, floorMulDiv]⟩
        · exact Or.inr ⟨beq_eq_false_iff_ne.mpr hz, by simpa [hz] using hEqCap⟩
      · have hAct : (if (recOf c receipt).shares ≥ (recOf c receipt).pending then
            (recOf c receipt).shares - (recOf c receipt).pending else 0) = (recOf c receipt).shares := by
          simp [idle]
        simp only [res, requested, accrued, hAct]
  · intro st rSpan hSt
    simp only [Contract.writeWords, wr_cap rSpan, wr_unlock rSpan, wr_request rSpan, wr_pending rSpan,
      wr_last rSpan, wr_cum rSpan, hSt]
    rfl
/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`WithdrawVault`'s timer gate),
    priced at the exit cap `requested` snapshots. -/
theorem vault_request_matures_after_delay (S : LocalTxSetup c RM [owner] ix pid) (signed : P.Signed [owner])
    (funded : Funded c RM)
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    ∃ t c', ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      c' = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ c'.slot.toNat ∧ recOf c' receipt = requested c vault pfl ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot :=
  PromiseDelayedExitFwdKit.request_matures_of_step
    (let ⟨t, p, q, _⟩ := vault_request_withdraw_exists (P := P) S signed funded
      R N F navFit tag len pos le tot dead idle due fitPend
     ⟨t, p, q⟩)
    (fun _ _ => rfl) due pos rfl
/-- **`CancelWithdrawVault` exists** (`S99`): for the receipt owner, compiled `dispatch` commits on any chain whose
    vault pending total covers the receipt's request, whatever the portfolio holds. It clears the request, restarts
    the risk clock (`cancelled`) and subtracts the receipt's pending shares from `totalPending`. -/
theorem vault_cancel_withdraw_exists (S : LocalTxSetup c (exitMetas vault receipt owner ow tail) [owner] ix pid)
    (funded : Funded c (exitMetas vault receipt owner ow tail))
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c) (tag : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending) :
    ∃ t, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      recOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) receipt =
        cancelled (recOf c receipt) c.slot ∧
      vaultOf (commitTx c (exitMetas vault receipt owner ow tail) [owner] t) vault = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending } := by
  have vNeR : vault ≠ receipt := S.key_ne (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have hOp : CheckedDispatch.OpcodeInput 6 ACC_MEM_LO (σ S) :=
    ⟨_, _, _, _, TxBuilderAuto.parseIxOnly_ok S.slots, S.ixLen ▸ packet,
      (u64_add_0 _ ▸ S.ixByte 0 packet).trans tag⟩
  have route : PercolatorVault.dispatch ACC_MEM_LO (σ S) =
      PercolatorVault.cancelAction.run PercolatorVault.getClockSlot (Query.cursor S cancelIndex) (σ S) := by
    refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).trans ?_
    change handleCancelWithdrawVault ACC_MEM_LO (σ S) = _
    unfold handleCancelWithdrawVault
    rw [CheckedDispatch.bind_ok
      (TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts slot! (fun j _ => S.nonDup j)).run]
    dsimp only
    exact congrArg (fun cur => PercolatorVault.cancelAction.run PercolatorVault.getClockSlot cur (σ S)) (by
      congr 1
      funext i
      cases i
      all_goals rfl)
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) (σ S) (S.room (by decide)) (stack_aligned S)
  let res := cancelled (recOf c receipt) c.slot
  refine commit_exit_update2 (fs₂ :=
      [(PvRecOff.cumShareSlots, res.cum), (PvRecOff.lastAccrualSlot, res.lastAccrual),
       (PvRecOff.pendingWithdrawShares, 0), (PvRecOff.withdrawRequestSlot, 0),
       (PvRecOff.withdrawUnlockSlot, 0), (PvRecOff.exitCapPayout, 0),
       (PvRecOff.startSlot, c.slot)])
    rfl rfl cancelWithdrawVault_safe signed funded R
    (PercolatorVault.cancelAction.verify cancelWithdrawVault_safe cancelWithdrawVault_bounded S cancelIndex
      STACK_MEM_HI c.slot ck.1 route) ?_ ?_
  · refine (Query.Update2.eval_ok ..).mpr ⟨packet,
      ⟨(recOf c receipt).pending, (vaultOf c vault).totalPending, (recOf c receipt).shares,
       (recOf c receipt).lastAccrual, (recOf c receipt).cum⟩, ?_,
      ⟨(vaultOf c vault).totalPending - (recOf c receipt).pending, res.cum⟩, ?_, rfl, rfl⟩
    · svm_query_ok [PercolatorVault.cancelAction, cancelQuery]
      exact ⟨by simp [Query.inputs, cancelIndex, exitMetas, vNeR], S.metaWritable ⟨0, slot!⟩ rfl,
        S.metaWritable ⟨1, slot!⟩ rfl, decide_eq_true (List.mem_singleton_self _),
        ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
        decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
        decide_eq_true R.rVault, decide_eq_true R.rMine, rfl⟩
    · simp only [PercolatorVault.cancelAction, cancelCompute, Query.Scalar.bind, Query.Scalar.sub,
        Pure.pure, Query.Scalar.pure, Bind.bind, Except.bind, pend, ↓reduceIte]
      rfl
  · intro st rSpan hSt
    simp only [Contract.writeWords, wr_start rSpan, wr_cap rSpan, wr_unlock rSpan, wr_request rSpan,
      wr_pending rSpan, wr_last rSpan, wr_cum rSpan, hSt]
    rfl
/-- **Cancel, then re-request on an open portfolio** (`S99`): the owner's cancel commits (`ExitStep` at `S₁`), and
    a fresh `RequestWithdrawVault` commits from the cancelled chain in the same slot (`ExitStep` at the transported
    setup). The original portfolio and market data suffice for both steps.
    The receipt ends queuing exactly the new request at its new exit cap. -/
theorem vault_cancel_and_rerequest_exists {ix₂ : ByteArray}
    (S₁ : LocalTxSetup c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : LocalTxSetup c RM [owner] ix₂ pid) (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c)
    (fc : Funded c (exitMetas vault receipt owner false [])) (fr : Funded c RM)
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c RM pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag₁ : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    ∃ t₁ t₂, ExitStep P pid PercolatorVault.dispatch S₁ exitD t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] ix₂ pid,
        ExitStep P pid PercolatorVault.dispatch S₂' exitD t₂ ∧
        recOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) receipt =
          requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
        vaultOf (commitTx (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) RM [owner] t₂) vault =
          { vaultOf c vault with
            totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ } := by
  obtain ⟨t₁, p₁, q₁, v₁⟩ := vault_cancel_withdraw_exists (P := P) S₁ fc signed R tag₁ packet pend
  have ⟨nv, nr⟩ : pfl ≠ vault ∧ pfl ≠ receipt := ⟨S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨0, slot!⟩)
    (Fin.ne_of_val_ne (show 3 ≠ 0 by decide)), S₂.key_ne (i := ⟨3, slot!⟩) (j := ⟨1, slot!⟩)
      (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))⟩
  have hp := p₁.view pfl (show pfl ∉ [vault, receipt] by simp [nv, nr])
  have hP : pflOf (commitTx c (exitMetas vault receipt owner false []) [owner] t₁) pfl = pflOf c pfl :=
    congrArg (fun a : ChainAcct => PortfolioHeader.readBytes a.data) hp
  obtain ⟨t₂, p₂, q₂, v₂⟩ := vault_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed
    (fr.after p₁.toLocalStepPost) ⟨(p₁.shape
    vault).owner.trans R.vOwner, (p₁.shape vault).size.trans R.vSize, v₁ ▸ R.vMagic, (p₁.shape receipt).owner.trans
    R.rOwner, (p₁.shape receipt).size.trans R.rSize, q₁ ▸ R.rMagic, q₁ ▸ R.rVault, q₁ ▸ R.rMine⟩ ⟨v₁ ▸ N.percKey,
    v₁ ▸ N.pflKey, hp ▸ N.owner, hp ▸ N.size, hP ▸ N.magic, hP ▸ N.fits⟩
    (F.after_cancel (p₁.chain.setup S₂) slot! rfl fun k hk => p₁.view k hk)
    (hP ▸ navFit) tag₂ len pos (q₁ ▸ le) (q₁ ▸ v₁ ▸ tot) (v₁ ▸ dead) (q₁ ▸ rfl) (v₁ ▸ due) (v₁ ▸ fitPend)
  refine ⟨t₁, t₂, p₁, _, p₂, q₂.trans ?_, v₂.trans (by rw [v₁])⟩
  unfold requested
  rw [q₁, v₁, hP]
  rfl
/-- Keep the residual stack budget when capping a matured withdrawal before a signed transfer. -/
theorem fwd_queuedPayout_room {n : Nat} {rData : Ptr} {s : SvmState} {delay burn live slot : UInt64} (hd : 0 < delay)
    (pos : 0 < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (le : burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (due : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ slot) (room : StackRoom s (n + 8)) :
    ∃ t, TxForward.TxExecState (fun _ => False) (pvQueuedPayout rData delay burn live slot) s
      (min live (UInt64.ofNat (floorMulDiv burn.toNat (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat))) t ∧ StackRoom t n := by
  have md := fwd_md burn (s.readU64 (rData + PvRecOff.exitCapPayout)) (s.readU64 (rData +
      PvRecOff.pendingWithdrawShares)) s (fun h => UInt64.lt_irrefl 0 (h ▸ pos)) (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le))) (UInt64.toNat_lt _))
    (room.mono (by omega))
  refine ⟨_, ?_, md.2.2.1 n room⟩
  unfold pvQueuedPayout pvExitCapLimit
  rw [ite_eq_left hd]
  iterate 6 svm_fwd_step
  exact (TxForward.fwd_bind md.1 (TxForward.fwd_pure _ (if live ≤ _ then live else _))).weaken fun _ hx =>
    hx.elim id id

/-- **Payout of a matured request** (`WithdrawVault`'s queue gate): with a delay set, a pending request covering
    `burn` and the unlock slot reached, `pvQueuedPayout` returns exactly `min(live, floor(burn * exitCap /
    pending))`, the live pro-rata share capped by the request-time snapshot (`exitCap` itself when `burn = pending`).
    The handler sends this amount through Core's `WithdrawCollateral` CPI, a step this file does not prove. -/
theorem fwd_queuedPayout {rData : Ptr} {s : SvmState} {delay burn live slot : UInt64} (hd : 0 < delay)
    (pos : 0 < s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (le : burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (due : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ slot) (room : StackRoom s 8) :
    TxForward.TxExecution (fun _ => False) (pvQueuedPayout rData delay burn live slot) s fun r _ =>
      r = min live (UInt64.ofNat (floorMulDiv burn.toNat (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)) := by
  obtain ⟨t, run, _⟩ := fwd_queuedPayout_room (n := 0) (live := live) hd pos le due room
  exact ⟨_, t, run, rfl⟩
section AmmExitQuery

/-- Account-role index for Ops 7 & 8 (`RequestVaultAmmExit`, `CancelVaultAmmExit`). -/
def ammExitIndex {ms : List TxAccMeta} (h5 : 5 ≤ ms.length) : AmmExitPos → Fin ms.length
  | .vault => ⟨0, by omega⟩
  | .vaultPfl => ⟨1, by omega⟩
  | .vaultAuthPda => ⟨2, by omega⟩
  | .matcherProg => ⟨3, by omega⟩
  | .ammCtx => ⟨4, by omega⟩

/-- Every read executed by Op 7 (`RequestVaultAmmExit`) stays inside account data, including on rejection. -/
theorem requestVaultAmmExit_bounded (x : Query.Inputs AmmExitPos) :
    PercolatorVault.requestAmmExitQuery.bounded x := by
  svm_query_bounds [PercolatorVault.requestAmmExitQuery, PercolatorVault.ammExitBaseQuery]

/-- Every read executed by Op 8 (`CancelVaultAmmExit`) stays inside account data, including on rejection. -/
theorem cancelVaultAmmExit_bounded (x : Query.Inputs AmmExitPos) :
    PercolatorVault.cancelAmmExitQuery.bounded x := by
  svm_query_bounds [PercolatorVault.cancelAmmExitQuery, PercolatorVault.ammExitBaseQuery]

/-- Decoded 5-account isolation postcondition enforced by both Op 7 and Op 8 before any CPI. -/
def AmmExitAccountsOk (x : Query.Inputs AmmExitPos) : Prop :=
  (x.acct .vault).owner = x.pid ∧
  UInt64.ofNat (x.acct .vault).data.size = PvOff.size ∧
  byteArrayReadU32 (x.acct .vault).data PvOff.magic.toNat = MAGIC_PVAULT ∧
  x.key .matcherProg = byteArrayReadPubkey (x.acct .vault).data PvOff.allowedMatcherProg.toNat ∧
  x.key .vaultPfl = byteArrayReadPubkey (x.acct .vault).data PvOff.vaultPortfolio.toNat ∧
  (x.acct .vaultPfl).owner = byteArrayReadPubkey (x.acct .vault).data PvOff.percProg.toNat ∧
  UInt64.ofNat (x.acct .vaultPfl).data.size = PflOff.size ∧
  byteArrayReadU32 (x.acct .vaultPfl).data PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
  byteArrayReadPubkey (x.acct .vaultPfl).data PflOff.owner.toNat = x.key .vaultAuthPda ∧
  (x.acct .ammCtx).owner = byteArrayReadPubkey (x.acct .vault).data PvOff.allowedMatcherProg.toNat ∧
  x.writable .ammCtx = true

private theorem ammExitBaseQuery_ok_sound {x : Query.Inputs AmmExitPos}
    (h : PercolatorVault.ammExitBaseQuery.eval x = .ok ()) : AmmExitAccountsOk x := by
  svm_query_ok [PercolatorVault.ammExitBaseQuery] at h
  obtain ⟨⟨hOwnV, hSzV, hMagV⟩, hMatch, hPflK, hPflO, hPflSz, hPflM, hAuth, hCtxO, hCtxW⟩ := h
  exact ⟨of_decide_eq_true hOwnV, hSzV, hMagV, of_decide_eq_true hMatch, of_decide_eq_true hPflK,
    of_decide_eq_true hPflO, hPflSz, hPflM, of_decide_eq_true hAuth, of_decide_eq_true hCtxO, hCtxW⟩

/-- Op 7 (`RequestVaultAmmExit`) liquidity-shortfall and account-isolation guard. -/
def RequestAmmExitOk (x : Query.Inputs AmmExitPos) : Prop :=
  let vData := (x.acct .vault).data
  let pData := (x.acct .vaultPfl).data
  let totSh := byteArrayReadU64 vData PvOff.totalShares.toNat
  let pendSh := byteArrayReadU64 vData PvOff.totalPendingShares.toNat
  let freeCap := byteArrayReadU64 pData PflOff.capital.toNat
  let lockedMm := byteArrayReadU64 pData PflOff.totalLockedMm.toNat
  let totIm := byteArrayReadU64 pData PflOff.totalIm.toNat
  let totCap := freeCap + lockedMm
  let pendVal := UInt64.ofNat (pendSh.toNat * totCap.toNat / totSh.toNat)
  let remEq := if totCap ≥ pendVal then totCap - pendVal else 0
  AmmExitAccountsOk x ∧ 0 < totSh ∧ 0 < pendSh ∧ pendSh ≤ totSh ∧
  freeCap.toNat + lockedMm.toNat < 2 ^ 64 ∧
  (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5))

/-- Op 7 (`RequestVaultAmmExit`) query soundness: acceptance guarantees `RequestAmmExitOk` and the
    vault's PDA bump. -/
theorem requestVaultAmmExit_sound {x : Query.Inputs AmmExitPos} {bump : UInt8}
    (h : PercolatorVault.requestAmmExitQuery.eval x = .ok bump) :
    RequestAmmExitOk x ∧ bump = byteArrayRead (x.acct .vault).data PvOff.pdaBump.toNat := by
  svm_query_ok [PercolatorVault.requestAmmExitQuery] at h
  obtain ⟨hBase, hSh, totCap, hAdd, pendVal, hMd, hLiq, hBump⟩ := h
  simp only [Query.add, Query.mulDiv, Query.Scalar.query, Query.Scalar.add, Query.Scalar.mulDiv] at hAdd hMd
  split at hAdd
  · rename_i hFit
    obtain rfl := Except.ok.inj hAdd
    split at hMd
    · obtain rfl := Except.ok.inj hMd
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hSh hLiq
      exact ⟨⟨ammExitBaseQuery_ok_sound hBase, hSh.1.1, hSh.1.2, hSh.2, hFit, hLiq⟩, hBump.symm⟩
    · simp at hMd
  · simp at hAdd

/-- Op 8 (`CancelVaultAmmExit`) query soundness (Issue #189): acceptance guarantees full 5-account
    isolation, `vault.totalPendingShares == 0`, and the vault's PDA bump. -/
theorem cancelVaultAmmExit_sound {x : Query.Inputs AmmExitPos} {bump : UInt8}
    (h : PercolatorVault.cancelAmmExitQuery.eval x = .ok bump) :
    AmmExitAccountsOk x ∧
    byteArrayReadU64 (x.acct .vault).data PvOff.totalPendingShares.toNat = 0 ∧
    bump = byteArrayRead (x.acct .vault).data PvOff.pdaBump.toNat := by
  svm_query_ok [PercolatorVault.cancelAmmExitQuery] at h
  obtain ⟨hBase, hZero, hBump⟩ := h
  exact ⟨ammExitBaseQuery_ok_sound hBase, hZero, hBump.symm⟩

/-- State with an arbitrary CPI handler (e.g. a matcher-capable handler for Ops 7 & 8's 1-byte CPI). -/
abbrev sPreCpi (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler) : SvmState :=
  { σ S with cpiHandler := cpiH }

private theorem ammExit_op (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (op : UInt8) (tag : byteArrayRead ix 0 = op) (packet : 0 < ix.size) :
    CheckedDispatch.OpcodeInput op ACC_MEM_LO (sPreCpi S cpiH) := by
  have hv := validSerializedInput_of_mem_eq (s1 := σ S) (s2 := sPreCpi S cpiH) rfl S.slots.validInput
  have hInj := SvmStep.ok.inj (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
  exact ⟨_, _, _, _, hInj.1 ▸ hv.parseIxOnly_valid, S.ixLen ▸ packet, (u64_add_0 _ ▸ S.ixByte 0 packet).trans tag⟩

private theorem runVaultAmmExit_eq_query (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (cpiH : VerifyCpiHandler) (q : Query AmmExitPos 0 UInt8) (bound : ∀ x, q.bounded x) (op : UInt8) :
    runVaultAmmExit q op ACC_MEM_LO (sPreCpi S cpiH) =
      match q.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
      | .error e => .err e (sPreCpi S cpiH)
      | .ok bump =>
        cpiVaultAmmExit (sp S 3) (sp S 4) (sp S 1) (sp S 2)
          (AccountView.keyPtr (sp S 0)) bump op (sPreCpi S cpiH) := by
  let mkSlot (v p a m x : AccountView) : AmmExitPos → AccountView
    | .vault => v | .vaultPfl => p | .vaultAuthPda => a | .matcherProg => m | .ammCtx => x
  have hEq : runVaultAmmExit q op ACC_MEM_LO (sPreCpi S cpiH) =
      (parseVault5 mkSlot ACC_MEM_LO >>= fun cur => q.run cur >>= fun bump =>
        cpiVaultAmmExit (cur.slot .matcherProg) (cur.slot .ammCtx) (cur.slot .vaultPfl)
          (cur.slot .vaultAuthPda) (AccountView.keyPtr (cur.slot .vault)) bump op) (sPreCpi S cpiH) := by
    simp only [runVaultAmmExit, parseVault5, parseVault5Raw, mkSlot, bind_assoc, pure_bind]
    rfl
  rw [hEq, VerifiedHandler.cursor_query_bind_eq (s := sPreCpi S cpiH) S.slots (ammExitIndex h5) q
    (fun cur bump => cpiVaultAmmExit (cur.slot .matcherProg) (cur.slot .ammCtx) (cur.slot .vaultPfl)
      (cur.slot .vaultAuthPda) (AccountView.keyPtr (cur.slot .vault)) bump op)
    (parseVault5_ok mkSlot S h5 (s := sPreCpi S cpiH) rfl (ammExitIndex h5) fun i => by
      cases i
      all_goals rfl)
    (fun _ => S.nonDup _) (Query.Update.memStackOr_of_mem_eq rfl) (Nat.zero_le _) (bound _)]
  cases q.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
  | error e => rfl
  | ok bump => rfl

/-- Compiled `PercolatorVault.dispatch` for Op 7 (`RequestVaultAmmExit`) under an arbitrary CPI
    handler `cpiH` reduces directly to `requestAmmExitQuery.eval`: rejecting with the exact query
    error code on `.error`, and handing off to `cpiVaultAmmExit` (op 3) with `vault.pdaBump` on `.ok`. -/
theorem vault_request_amm_exit_dispatch (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (cpiH : VerifyCpiHandler) (tag : byteArrayRead ix 0 = 7) (packet : 0 < ix.size) :
    PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) =
      match PercolatorVault.requestAmmExitQuery.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
      | .error e => .err e (sPreCpi S cpiH)
      | .ok bump =>
        cpiVaultAmmExit (sp S 3) (sp S 4) (sp S 1) (sp S 2)
          (AccountView.keyPtr (sp S 0)) bump 3 (sPreCpi S cpiH) :=
  (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (ammExit_op S cpiH 7 tag packet)).trans
    (runVaultAmmExit_eq_query S h5 cpiH _ requestVaultAmmExit_bounded 3)

/-- Any succeeding `PercolatorVault.dispatch` Op 7 (`RequestVaultAmmExit`) under any CPI handler
    `cpiH` passed `RequestAmmExitOk` (5-account isolation, positive bounded pending shares, and
    liquidity shortfall). -/
theorem vault_request_amm_exit_ok_sound (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (cpiH : VerifyCpiHandler) (tag : byteArrayRead ix 0 = 7) (packet : 0 < ix.size) {post : SvmState}
    (hOk : PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) = .ok () post) :
    RequestAmmExitOk (Query.inputs c ms sg ix pid (ammExitIndex h5)) := by
  rw [vault_request_amm_exit_dispatch S h5 cpiH tag packet] at hOk
  cases hEv : PercolatorVault.requestAmmExitQuery.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
  | error e => simp [hEv] at hOk
  | ok bump => exact (requestVaultAmmExit_sound hEv).1

/-- Compiled `PercolatorVault.dispatch` for Op 8 (`CancelVaultAmmExit`) under an arbitrary CPI
    handler `cpiH` reduces directly to `cancelAmmExitQuery.eval`: rejecting with the exact query
    error code on `.error`, and handing off to `cpiVaultAmmExit` (op 4) with `vault.pdaBump` on `.ok`. -/
theorem vault_cancel_amm_exit_dispatch (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (cpiH : VerifyCpiHandler) (tag : byteArrayRead ix 0 = 8) (packet : 0 < ix.size) :
    PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) =
      match PercolatorVault.cancelAmmExitQuery.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
      | .error e => .err e (sPreCpi S cpiH)
      | .ok bump =>
        cpiVaultAmmExit (sp S 3) (sp S 4) (sp S 1) (sp S 2)
          (AccountView.keyPtr (sp S 0)) bump 4 (sPreCpi S cpiH) :=
  (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode (ammExit_op S cpiH 8 tag packet)).trans
    (runVaultAmmExit_eq_query S h5 cpiH _ cancelVaultAmmExit_bounded 4)

/-- Any succeeding `PercolatorVault.dispatch` Op 8 (`CancelVaultAmmExit`, Issue #189) under any
    CPI handler `cpiH` passed full 5-account isolation and requires `vault.totalPendingShares == 0`. -/
theorem vault_cancel_amm_exit_ok_sound (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length)
    (cpiH : VerifyCpiHandler) (tag : byteArrayRead ix 0 = 8) (packet : 0 < ix.size) {post : SvmState}
    (hOk : PercolatorVault.dispatch ACC_MEM_LO (sPreCpi S cpiH) = .ok () post) :
    let x := Query.inputs c ms sg ix pid (ammExitIndex h5)
    AmmExitAccountsOk x ∧
    byteArrayReadU64 (x.acct .vault).data PvOff.totalPendingShares.toNat = 0 := by
  rw [vault_cancel_amm_exit_dispatch S h5 cpiH tag packet] at hOk
  cases hEv : PercolatorVault.cancelAmmExitQuery.eval (Query.inputs c ms sg ix pid (ammExitIndex h5)) with
  | error e => simp [hEv] at hOk
  | ok bump =>
    have hS := cancelVaultAmmExit_sound hEv
    exact ⟨hS.1, hS.2.1⟩

end AmmExitQuery

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultDelayedExitFwd.")
end Percolator.Verify.PromiseVaultDelayedExitFwd
