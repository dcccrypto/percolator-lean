import Percolator.Audit.ExitStepVaultScan

/-!
# Percolator.Audit.ExitStepVaultRequest

Vault Op 5 (`RequestWithdrawVault`) as an `ExitStepIff` instance with no setup premise. Its handler scans the
trailing market accounts before the queue update, so the guard `PvRequestEnabled` reads them from the `Scope`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs
open Percolator.Core.Kernels Percolator.Verify.TypedChainComposition SymExec
open LeanSVM.Verify.MathSpecs Percolator.Verify.PromiseCoreKernelFwd

def pvReqPos : RequestPos → Fin 5 | .vault => 0 | .receipt => 1 | .owner => 2 | .vaultPfl => 3 | .percProg => 4

/-- The typed `active` field of leg `i` is the byte at `legActive i`. -/
private theorem legOf_idle (a : ChainAcct) (i : Nat) (hi : i < 8)
    (idle : byteArrayRead a.data (legActive i).toNat = 0) : (legOf a i).active = 0 := by
  have off : (legActive i).toNat = portfolioLayout.slotOffNat i + Leg.activeOff.toNat :=
    (by decide : ∀ x : Fin 8, (legActive x.val).toNat = portfolioLayout.slotOffNat x.val + Leg.activeOff.toNat)
      ⟨i, hi⟩
  rw [show legOf a i = Leg.readBytes (sliceBytes a.data (portfolioLayout.slotOffNat i) Leg.size.toNat) from rfl]
  dsimp only [Leg.readBytes]
  rw [byteArrayRead_sliceBytes _ _ _ _ (by decide), ← off]
  exact idle

/-- A portfolio with no active leg passes the leg checks with no unclaimed PnL. -/
theorem PvLegs.of_idle {c : Chain} {ms : List TxAccMeta} {pfl perc : Pubkey}
    (idle : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (c.acctOrEmpty pfl).data (legActive i).toNat = 0) :
    PvLegs c ms pfl perc 0 := by
  have off : ∀ i < 8, (legOf (c.acctOrEmpty pfl) i).active = 0 := fun i hi =>
    legOf_idle (c.acctOrEmpty pfl) i hi (idle ⟨i, hi⟩)
  have zero : legSum Leg.posPnl (c.acctOrEmpty pfl) = 0 := by
    unfold legSum
    rw [show List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, off 0 (by decide), off 1 (by decide),
      off 2 (by decide), off 3 (by decide), off 4 (by decide), off 5 (by decide), off 6 (by decide),
      off 7 (by decide), ↓reduceIte, Nat.add_zero]
  refine ⟨⟨?_, fun i hi act _ => absurd (off i hi) act⟩, fun i hi act _ => absurd (off i hi) act⟩
  rw [zero]
  exact UInt64.toNat_zero

/-- Exact Op 5 guard: the queue update's own checks, then the leg scan of the vault portfolio with an
    unclaimed PnL whose NAV fits. -/
def PvRequestEnabled (x : Query.Inputs (Fin 5)) (s : Scope) (c : Chain) : Prop :=
  (∃ fs, PercolatorVault.requestAction.eval (reIdx pvReqPos x) c.slot = .ok fs) ∧
    ∃ pnl, PvLegs c s.metas (x.key 3) (x.key 4) pnl ∧ (equity (pflOf c (x.key 3))).toNat + pnl.toNat < 2 ^ 64

/-- A query update that evaluates has pinned the vault portfolio and Core program. -/
private theorem pinned_of_eval {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length)
    (h : ∃ fs, PercolatorVault.requestAction.eval
      (reIdx pvReqPos (Query.inputs c ms sg ix pid (prefixIndex 5 h5))) c.slot = .ok fs) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 5 h5)
    Pinned (x.key 0) (x.key 3) (x.key 4) c ∧ PvVault.size.toNat ≤ (c.acctOrEmpty (x.key 0)).data.size := by
  intro x
  obtain ⟨fs, hEval⟩ := h
  obtain ⟨_, a, read, b, comp, _, _⟩ := (Query.Update2.eval_ok ..).mp hEval
  svm_query_ok [PercolatorVault.requestAction, requestQuery] at read
  obtain ⟨_, _, _, _, ⟨_, vsz, _⟩, percK, _, _, _, _, _, _, _, pflK, pflOwn, pflSz, pflMag, hA⟩ := read
  subst hA
  have sizeEq : ∀ (k : Fin 5) (w : UInt64), UInt64.ofNat (x.acct k).data.size = w →
      (x.acct k).data.size = w.toNat := by
    intro k w h
    have lt : (x.acct k).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (hB.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le k.isLt h5)))
    rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
  have fits : (pflOf c (x.key 3)).capital.toNat + (pflOf c (x.key 3)).totalLockedMm.toNat < 2 ^ 64 := by
    simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
      Query.Scalar.eval_ok_bind, Query.Scalar.add, Query.succeeds_test] at comp
    obtain ⟨_, _, _, tot, _⟩ := comp
    exact tot.1
  exact ⟨⟨(of_decide_eq_true percK).symm, (of_decide_eq_true pflK).symm, of_decide_eq_true pflOwn,
    sizeEq 3 _ pflSz, pflMag, fits⟩, Nat.le_of_eq (sizeEq 0 _ vsz).symm⟩

/-- The clock-and-NAV prefix of Op 5 succeeds on a pinned portfolio that passes the leg checks. -/
private theorem open_clock {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {vault pfl perc : Pubkey}
    (kv : S.slots.key ⟨0, by omega⟩ = vault) (kp : S.slots.key ⟨3, by omega⟩ = pfl)
    (kq : S.slots.key ⟨4, by omega⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) {pnl : UInt64}
    (legs : PvLegs c ms (ms[3]'(by omega)).key (ms[4]'(by omega)).key pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) :
    TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre fun r _ => r = c.slot := by
  have f (i : Nat) (h : i < 5) := S.facts i (by omega) h
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
    change STACK_MEM_HI.toNat % 8 = 0
    decide)
  have room64 := S.room (by decide : 264 ≤ STACK_MEM_HI.toNat)
  have size : (c.acctOrEmpty (ms[3]'(by omega)).key).data.size = PflOff.size.toNat := by
    have e : (ms[3]'(by omega)).key = pfl := kp
    exact e ▸ N.size
  have fresh := reqFresh_of_walk S.slots h5 (S.full ⟨3, by omega⟩ (show 3 < 5 by decide)) (f 4 (by decide)) size legs.1
    fun i hi act side => by
      obtain ⟨j, hj, lo, key, firsts⟩ := legs.2 i hi act side
      exact ⟨j, hj, lo, key, fun k hk h1 h2 =>
        slotFacts S.slots hk ((canonical_nonDup S.bounds hk).mpr (firsts k hk h1 h2))⟩
  unfold requestClock
  show TxExecution _ _ _ _
  svm_fwd_step using [ck.1]
  have hmem := ck.1.mem
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_mktStart_of S.slots (i := 4) (by omega) (f 4 (by decide)) hmem
    (UInt64.ofNat ms.length - 5)]
  refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
  have acc5 := hmem.trans_same fS
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_nav_on S.slots (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega)
    (f 0 (by decide)) (f 3 (by decide)) (f 4 (by decide)) (fun _ => rfl) kv kp kq N vfit fresh navFit
    acc5 top ctx room5]
  exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩

/-- The market-context setup of `requestClock`, split off from its continuation. -/
private theorem ctx_assoc {α : Type} (x y z : UInt64) (k : Ptr → SolanaM α) :
    ((stackAlloc 24 >>= fun m => storeU64 m 0 x >>= fun _ => storeU64 m 8 y >>= fun _ => storeU64 m 16 z >>=
      fun _ => pure m) >>= k) = (stackAlloc 24 >>= fun m => storeU64 m 0 x >>= fun _ => storeU64 m 8 y >>=
      fun _ => storeU64 m 16 z >>= fun _ => k m) := by
  simp only [bind_assoc, pure_bind]

/-- A successful clock prefix has run the leg scan, so the leg checks hold and the NAV fits. -/
private theorem legs_of_clock {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {pfl : Pubkey}
    (kp : S.slots.key ⟨3, by omega⟩ = pfl) (size : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat)
    {slot : UInt64} {wClk : SvmState}
    (h : requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4)
      S.slots.sPre = .ok slot wClk) :
    ∃ pnl, PvLegs c ms pfl (ms[4]'(by omega)).key pnl ∧ (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64 := by
  have h3 : 3 < ms.length := by omega
  have key : ms[3].key = pfl := kp
  rw [← key] at size ⊢
  clear kp key
  have f4 := S.facts 4 (by omega) (by decide)
  have nd3 : S.slots.nonDup ⟨3, by omega⟩ = true := S.full ⟨3, by omega⟩ (show 3 < 5 by decide)
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
    change STACK_MEM_HI.toNat % 8 = 0
    decide)
  unfold requestClock at h
  rw [bind_ok ck.1.run] at h
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  rw [bind_ok (fwd_mktStart_of S.slots (i := 4) (by omega) f4 ck.1.mem (UInt64.ofNat ms.length - 5)).run] at h
  obtain ⟨m, t, alloc, acc, top, ctx, room⟩ := fwd_ctx (k := fun m => pure m)
    (Q := fun m t => MemStackOr S.slots.sPre t (fun _ => False) ∧ t.stackSp = m ∧
      CtxAt t m (if UInt64.ofNat ms.length - 5 > 0 then S.slots.slotPtr 5 else 0)
        (AccountView.keyPtr (S.slots.slotPtr 4)) (UInt64.ofNat ms.length - 5) ∧ StackRoom t 200)
    (S.room (by decide : 264 ≤ STACK_MEM_HI.toNat)) ck.2
    fun m t fS top ctx room => ⟨m, t, TxForward.fwd_pure t m, ck.1.mem.trans_same fS, top, ctx, room⟩
  replace h := (congrFun (ctx_assoc (if UInt64.ofNat ms.length - 5 > 0 then S.slots.slotPtr 5 else 0)
    (AccountView.keyPtr (S.slots.slotPtr 4)) (UInt64.ofNat ms.length - 5) fun m =>
      loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 3) (S.slots.slotPtr 4) m c.slot 2
        >>= fun _ => pure c.slot) _).trans h
  replace h := (bind_ok alloc.run).symm.trans h
  obtain ⟨_, _, nav, _⟩ := (bind_ok_iff ..).mp h
  unfold loadFreshPvNav at nav
  obtain ⟨_, _, q, nav⟩ := (bind_ok_iff ..).mp nav
  obtain ⟨_, e⟩ := (pubkeyEq_ok_iff ..).mp q
  rw [e] at nav
  obtain ⟨_, nav⟩ := bind_require_ok nav
  obtain ⟨_, _, q, nav⟩ := (bind_ok_iff ..).mp nav
  obtain ⟨_, e⟩ := (pubkeyEq_ok_iff ..).mp q
  rw [e] at nav
  obtain ⟨_, nav⟩ := bind_require_ok nav
  rw [bind_ok (rfl : AccountView.dataLen _ _ = _)] at nav
  obtain ⟨_, nav⟩ := bind_require_ok nav
  rw [bind_ok (rfl : loadU32 _ _ _ = _)] at nav
  obtain ⟨_, nav⟩ := bind_require_ok nav
  obtain ⟨pnl, u, scan, nav⟩ := (bind_ok_iff ..).mp nav
  have legs := scan_inv S.bounds h5 f4 ((canonical_nonDup S.bounds (by omega)).mp nd3) size acc top ctx room scan
  have fresh := reqFresh_of_walk S.slots h5 nd3 f4 size legs.1 fun i hi act side => by
    obtain ⟨j, hj, lo, key, firsts⟩ := legs.2 i hi act side
    exact ⟨j, hj, lo, key, fun k hk h1 h2 =>
      slotFacts S.slots hk ((canonical_nonDup S.bounds hk).mpr (firsts k hk h1 h2))⟩
  obtain ⟨_, _, run, _⟩ := fresh t m acc top ctx room
  obtain ⟨_, same⟩ := SvmStep.ok.inj (scan.symm.trans run.run)
  have fit : PortfolioHeader.size.toNat ≤ (S.slots.acct ⟨3, by omega⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq size.symm)
  have f3 := slotFacts S.slots (by omega) nd3
  have view := f3.readStruct (svm_codec PortfolioHeader) fit
  have accU : MemStackOr S.slots.sPre u (fun _ => False) := same ▸ acc.trans_same run.mem
  have cap := (accU.readU64_outside (f3.spanValid fit) (off := PflOff.capital) (by decide) (fun _ _ h => h)).trans
    (congrArg PortfolioHeader.capital view)
  have locked := (accU.readU64_outside (f3.spanValid fit) (off := PflOff.totalLockedMm) (by decide)
    (fun _ _ h => h)).trans (congrArg PortfolioHeader.totalLockedMm view)
  rw [bind_ok (rfl : loadU64 _ _ u = _), bind_ok (rfl : loadU64 _ _ u = _)] at nav
  obtain ⟨tot, _, add, nav⟩ := (bind_ok_iff ..).mp nav
  obtain ⟨_, val, _, st⟩ := (checkedAdd64_ok_iff ..).mp add
  obtain ⟨_, _, add, _⟩ := (bind_ok_iff ..).mp nav
  have sum := ((checkedAdd64_ok_iff ..).mp add).1
  rw [val] at sum
  refine ⟨pnl, legs, ?_⟩
  have e : equity (pflOf c (ms[3]'(by omega)).key) =
      u.readU64 (AccountView.dataPtr (S.slots.slotPtr 3) + PflOff.capital) +
        u.readU64 (AccountView.dataPtr (S.slots.slotPtr 3) + PflOff.totalLockedMm) := by
    rw [cap, locked]
    rfl
  rw [e]
  exact sum

/-- A successful run of Op 5's query update has executed the clock prefix at the chain slot. -/
private theorem clock_of_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots fun i => prefixIndex 5 h5 (pvReqPos i)) S.slots.sPre = .ok u t) :
    ∃ wClk, TxExecState (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre c.slot wClk := by
  let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 h5 (pvReqPos i)
  unfold Query.Update2.run at h
  obtain ⟨_, wReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  have len : 9 ≤ ix.size ∧ wReq = S.slots.sPre := by
    simp only [SolanaM.require] at hReq
    split at hReq
    · rename_i hG
      obtain ⟨_, hW⟩ := SvmStep.ok.inj hReq
      have lt : ix.size < 2 ^ 64 := by
        have := S.bounds.2.2
        omega
      simp only [ge_iff_le, UInt64.le_iff_toNat_le, Query.slotCursor, TxBuilderAuto.ixSlice,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt] at hG
      exact ⟨of_decide_eq_true hG, hW.symm⟩
    · cases hReq
  obtain ⟨len, rfl⟩ := len
  obtain ⟨_, _, hQ, h⟩ := (bind_ok_iff ..).mp h
  have dec := Query.decodeSlots S.slots index (fun i => S.full _ (pvReqPos i).isLt)
    (MemStackOr.refl S.slots.sPre _) len
  have run := PercolatorVault.requestAction.read.valid dec
    (requestWithdrawVault_bounded (Query.inputs c ms sg ix pid index) len)
  rw [run] at hQ
  cases hE : PercolatorVault.requestAction.read.eval (Query.inputs c ms sg ix pid index) with
  | error e => simp [hE, Query.result] at hQ
  | ok a =>
    simp only [hE, Query.result, SvmStep.ok.injEq] at hQ
    obtain ⟨_, rfl⟩ := hQ
    obtain ⟨slot, wClk, hClk, _⟩ := (bind_ok_iff ..).mp h
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
    have mkt := fwd_mktStart_of S.slots (i := 4) (by omega) (S.facts 4 (by omega) (by decide)) ck.1.mem
      (UInt64.ofNat ms.length - 5)
    have room : 320 ≤ STACK_MEM_HI.toNat := (S.room (k := 320) (by decide)).1
    obtain ⟨_, time⟩ := requestClock_step_ok rfl room ck.1 ck.2 mkt hClk
    exact ⟨_, time⟩

private theorem take_pv_marker {α : Type} {p : AccountView} {f : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (PercolatorVault.requireNonDup p >>= f) s = .ok r t) : s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨_, _, h0, h⟩ := (bind_ok_iff ..).mp h
  unfold PercolatorVault.requireNonDup at h0
  obtain ⟨b, _, hl, hr⟩ := (bind_ok_iff ..).mp h0
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hl
  simp only [SolanaM.require] at hr
  split at hr
  · rename_i hm
    exact ⟨beq_iff_eq.mp hm, (SvmStep.ok.inj hr).2 ▸ h⟩
  · cases hr

/-- A successful Op 5 has checked the marker of each of its five accounts. -/
private theorem request_markers {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 5, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleRequestWithdrawVault ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleRequestWithdrawVault at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_pv_marker h
  obtain ⟨m1, h⟩ := take_pv_marker h
  obtain ⟨m2, h⟩ := take_pv_marker h
  obtain ⟨m3, h⟩ := take_pv_marker h
  obtain ⟨m4, h⟩ := take_pv_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | k + 5, hk => absurd hk (by omega)

/-- Op 5 rejects fewer than five accounts. -/
private theorem request_short {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (short : ms.length < 5) :
    Contract.succeeded (handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid)) = false := by
  cases hr : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t => rfl
  | ok u t =>
    let b := canonical hB pid
    change handleRequestWithdrawVault ACC_MEM_LO b.sPre = .ok u t at hr
    unfold handleRequestWithdrawVault at hr
    rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at hr
    dsimp only at hr
    obtain ⟨_, _, hReq, _⟩ := (bind_ok_iff ..).mp hr
    have no : decide (UInt64.ofNat ms.length ≥ 5) = false := by
      rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide))]
      change ¬ 5 ≤ ms.length
      omega
    simp only [SolanaM.require, no, Bool.false_eq_true, ↓reduceIte] at hReq
    cases hReq

/-- **Vault Op 5** `RequestWithdrawVault`, on open or flat portfolios. -/
theorem pvRequest_exitStep : ExitStepIff pvDispatch 5 (fun _ : Fin 5 => .distinct) (fun _ _ _ => True)
      PvRequestEnabled none
      (fun x s c => (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · intro x _
    let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 hLen (pvReqPos i)
    let run := PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots index)
    have op := StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI
    have msNat : (UInt64.ofNat ms.length).toNat = ms.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.bounds.1 (by decide))]
    have route : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = run S.slots.sPre := by
      refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op).trans ?_
      change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = _
      unfold handleRequestWithdrawVault
      rw [bind_ok (TxBuilderAuto.parseIxOnly_ok S.slots)]
      dsimp only
      have req : (SolanaM.require (decide (UInt64.ofNat ms.length ≥ 5)) Err.invalidInstructionData)
          S.slots.sPre = .ok () S.slots.sPre := by
        have ge : decide (UInt64.ofNat ms.length ≥ 5) = true :=
          decide_eq_true (UInt64.le_iff_toNat_le.mpr (msNat.symm ▸ hLen))
        simp only [SolanaM.require, ge, ↓reduceIte]
        rfl
      rw [bind_ok req, bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega)),
        bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega))]
      have nd : ∀ k (hk : k < ms.length), k < 5 →
          PercolatorVault.requireNonDup (S.slots.slotPtr k) S.slots.sPre = .ok () S.slots.sPre := by
        intro k hk h
        unfold PercolatorVault.requireNonDup
        change (rawLoadU8 (S.slots.slotPtr k) >>= fun b =>
          SolanaM.require (b == ABI.nonDupMarker) PErr.aliasedAccounts) S.slots.sPre = .ok () S.slots.sPre
        have load : rawLoadU8 (S.slots.slotPtr k) S.slots.sPre = .ok ABI.nonDupMarker S.slots.sPre := by
          simp only [rawLoadU8, SvmState.readU8]
          rw [(S.facts k hk h).marker]
        rw [bind_ok load]
        simp only [BEq.rfl, SolanaM.require, ↓reduceIte]
        rfl
      rw [bind_ok (nd 0 (by omega) (by decide)), bind_ok (nd 1 (by omega) (by decide)),
        bind_ok (nd 2 (by omega) (by decide)), bind_ok (nd 3 (by omega) (by decide)),
        bind_ok (nd 4 (by omega) (by decide))]
      exact congrArg (fun cur => PercolatorVault.requestAction.run
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          cur S.slots.sPre) (by
        congr 1
        funext i
        cases i
        all_goals rfl)
    have verified : ∀ wClk, TxExecState (fun _ => False)
        (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        S.slots.sPre c.slot wClk →
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
          ∃ fs, PercolatorVault.requestAction.eval (reIdx pvReqPos x) c.slot = .ok fs) ∧
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
          (executeChainTxn c pid PercolatorVault.dispatch ms sg ix).accts =
            (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit ⟨pid, ms, sg⟩ c) := by
      intro wClk time
      have ver := Query.Update2.verifySlots PercolatorVault.requestAction requestWithdrawVault_safe
        requestWithdrawVault_bounded S.slots index (fun i => S.full _ (pvReqPos i).isLt) STACK_MEM_HI
        c.slot time route
      exact of_outcome (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)
        (PercolatorVault.requestAction.enabled requestWithdrawVault_safe index c.slot)
    have run_clock : Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true →
        ∃ wClk, TxExecState (fun _ => False)
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          S.slots.sPre c.slot wClk := by
      intro hOk
      rw [route] at hOk
      cases hr : run S.slots.sPre with
      | err e t =>
        rw [hr] at hOk
        cases hOk
      | ok u t => exact clock_of_run S hLen hr
    have checks : Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
        PvRequestEnabled x ⟨pid, ms, sg⟩ c := by
      constructor
      · intro h
        obtain ⟨w, time⟩ := run_clock h
        have hEval := (verified w time).1.mp h
        have N := (pinned_of_eval S.bounds hLen hEval).1
        exact ⟨hEval, legs_of_clock S hLen rfl N.size time.run⟩
      · rintro ⟨hEval, pnl, legs, navSum⟩
        obtain ⟨N, vfit⟩ := pinned_of_eval S.bounds hLen hEval
        obtain ⟨_, w, time, rfl⟩ := open_clock S hLen rfl rfl rfl N vfit legs navSum
        exact (verified w time).1.mpr hEval
    refine ⟨checks, fun h => ?_⟩
    obtain ⟨w, time⟩ := run_clock h
    exact (verified w time).2 h
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    cases hr : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err e t => rfl
    | ok u t => exact absurd hAl (not_aliased_of_markers hB hLen (request_markers hB hLen hr))
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    exact request_short hB short

end Vault

end Percolator.Audit
