import Percolator.Verify.TypedShareLedgerVaultOps

/-!
Composition support for the vault takeover's two direct CPIs and counter update.

The original-slot capacity and protected-byte results below compose actual successful
CPI specifications. The compiled dispatch composition remains explicitly conditional
on the successful takeover handler-to-commit refinement.
-/

namespace Percolator.Verify.TypedShareLedgerVaultTakeover

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps

/-- The syscall facts needed to reuse one immutable transaction layout. -/
structure OriginalSlotCall {ι : Type} (L : OriginalSlotLayout ι)
    (call : CpiCallArgs) (s t : SvmState) : Prop where
  ok : CpiInvokeAuto.SignedCpiCallSpec call s t
  direct : cpiModeOf s (call.inv s) = .direct
  bounded : CpiTxReallocBounded L s.cpiHandler
  binding : ∀ info ∈ (call.inv s).infos, ∃ i, L.Binds info i

/-- Both successful CPIs and the final counter update retain entry-slot capacities. -/
theorem takeover_two_cpis_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {first second : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s0) : L.Capacity t := by
  have capacity := originalSlot_two_cpis_preserve_capacity call1.ok call2.ok
    call1.direct call2.direct call1.bounded call2.bounded call1.binding call2.binding scratch before
  exact originalSlot_capacity_of_takeover_counter_frame vault counter capacity

/-- The branch without a fee sweep also retains entry-slot capacities. -/
theorem takeover_one_cpi_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s u t : SvmState} (vault : ι)
    (step : OriginalSlotCall L call s u)
    (counter : MemStackOr u t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s) : L.Capacity t := by
  have capacity := (originalSlot_cpi_preserves step.ok step.direct step.bounded step.binding before).1
  exact originalSlot_capacity_of_takeover_counter_frame vault counter capacity

/-- A stack-only interval preserves every byte in an original account window. -/
theorem originalSlot_stack_bytes {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (frame : MemStackOr s t (fun _ => False)) (i : ι) :
    ∀ x, L.inWindow i x → t.mem x = s.mem x :=
  fun x inside => frame x fun hit => hit.elim
    (Nat.not_lt_of_ge (Nat.le_trans (L.above i) inside.1)) False.elim

/-- An original slot absent from both writable info sets survives both calls unchanged. -/
theorem takeover_two_cpis_readonly_frame {ι : Type} {L : OriginalSlotLayout ι}
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (readonly1 : ∀ info ∈ (first.inv s0).infos, L.Binds info i →
      cpiMetaAllowsWrite s0.mem (first.inv s0) info ≠ true)
    (readonly2 : ∀ info ∈ (second.inv s2).infos, L.Binds info i →
      cpiMetaAllowsWrite s2.mem (second.inv s2) info ≠ true) :
    ∀ x, L.inWindow i x → s3.mem x = s0.mem x := by
  have cap2 := originalSlot_capacity_of_stack_frame scratch
    (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding before).1
  have f1 := originalSlot_cpi_readonly_frame call1.ok call1.direct call1.bounded
    call1.binding before readonly1
  have f2 := originalSlot_cpi_readonly_frame call2.ok call2.direct call2.bounded
    call2.binding cap2 readonly2
  exact fun x h => (f2 x h).trans ((originalSlot_stack_bytes scratch i x h).trans (f1 x h))

/-- Owner bytes lie in their original window and outside its lamports cell. -/
theorem originalSlot_owner_region {ι : Type} (L : OriginalSlotLayout ι) (i : ι)
    {x : Ptr} (hit : inSpan (L.ownerPtr i) 32 x) :
    L.inWindow i x ∧ ¬ inSpan (L.lamportsPtr i) 8 x := by
  have owner := L.ownerPtr_toNat i
  have lamports := L.lamportsPtr_toNat i
  have h32 : (32 : Ptr).toNat = 32 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  unfold inSpan OriginalSlotLayout.inWindow OriginalSlotLayout.capacity at *
  exact ⟨by omega, fun h => by omega⟩

private theorem originalSlot_owner_of_mem {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {s t : SvmState} (i : ι)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x)
    (owner : readPubkey s (L.ownerPtr i) = progId) :
    readPubkey t (L.ownerPtr i) = progId :=
  (readPubkey_eq_of_memEqRange (by
    rw [L.ownerPtr_toNat]
    have := L.fits i
    omega) fun x hit =>
    let r := originalSlot_owner_region L i hit
    frame x r.1 r.2).trans owner

/-- One external CPI preserves the owner of a caller-owned original slot. -/
theorem originalSlot_cpi_owned_owner {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    readPubkey t (L.ownerPtr i) = progId :=
  originalSlot_owner_of_mem i
    (originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner) owner

/-- Caller-owned bytes survive both calls, except for independently creditable lamports. -/
theorem takeover_two_cpis_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState} (i : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → s3.mem x = s0.mem x := by
  have cap2 := originalSlot_capacity_of_stack_frame scratch
    (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding before).1
  have owner2 := originalSlot_owner_of_mem i (fun x hx _ => originalSlot_stack_bytes scratch i x hx)
    (originalSlot_cpi_owned_owner i env1 call1 before owner)
  exact fun x inside noLamports =>
    (originalSlot_cpi_owned_frame env2 call2.ok call2.direct call2.bounded call2.binding cap2
      owner2 x inside noLamports).trans ((originalSlot_stack_bytes scratch i x inside).trans
      (originalSlot_cpi_owned_frame env1 call1.ok call1.direct call1.bounded call1.binding before
        owner x inside noLamports))

/-- A single external call preserves caller-owned bytes outside the lamports cell. -/
theorem takeover_one_cpi_owned_frame {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState} (i : ι)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (before : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x :=
  originalSlot_cpi_owned_frame env step.ok step.direct step.bounded step.binding before owner

/-- Counter writes preserve every share-ledger field read from the vault data span. -/
theorem takeover_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (span : SpanValid (L.dataPtr i) PvOff.size)
    (counter : MemStackOr s t (inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16)) :
    t.readU32 (L.dataPtr i + PvOff.magic) = s.readU32 (L.dataPtr i + PvOff.magic) ∧
    t.readU64 (L.dataPtr i + PvOff.totalShares) = s.readU64 (L.dataPtr i + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) =
      s.readU64 (L.dataPtr i + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr i + PvOff.totalPendingShares) =
      s.readU64 (L.dataPtr i + PvOff.totalPendingShares) :=
  vault_takeover_counter_reads span counter

private theorem takeover_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  unfold OracleAdapter.parseOracleFeed OracleAdapter.scaleU128ToE6
    OracleAdapter.scaleU64ToE6Ceil OracleAdapter.scaleU64ToE6
    OracleAdapter.divU128By64Ceil OracleAdapter.divU128By64
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

private instance (d mid i n) :
    SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
  ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩

private instance (feed : AccountView) (a b c : Ptr) (ft : UInt8) (p q : Bool) (m cs ct : Ptr) :
    SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
  ⟨takeover_parse_feed_pure feed a b c ft p q m cs ct⟩

private instance (d mid i) : SvmPeel.PureOp (pvLegRawByMid d mid i) :=
  ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩

/-- The live-spot prefix preserves runtime CPI configuration. -/
theorem takeover_spot_config_core {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  let Cfg {α : Type} (m : SolanaM α) : Prop :=
    ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs
  have cPure {α : Type} {m : SolanaM α} (h : PureM m) : Cfg m := fun s a t r => by
    rw [h s a t r]
    exact ⟨rfl, rfl⟩
  have cBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (h1 : Cfg m) (h2 : ∀ a, Cfg (f a)) : Cfg (m >>= f) := fun s b t r => by
    obtain ⟨a, u, r1, r2⟩ := (bind_ok_iff ..).mp r
    exact ⟨(h2 a u b t r2).1.trans (h1 s a u r1).1, (h2 a u b t r2).2.trans (h1 s a u r1).2⟩
  have cIte {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
      (h1 : p → Cfg m) (h2 : ¬ p → Cfg n) : Cfg (if p then m else n) := by
    split
    · exact h1 ‹p›
    · exact h2 ‹¬ p›
  have cMulDiv (a b d : UInt64) : Cfg (Math.mulDiv64 a b d) := fun s q t r => by
    rcases MathSpecs.mulDiv64_state_eq a b d q s t r with rfl | rfl
    all_goals exact ⟨rfl, rfl⟩
  have cClock (p : Ptr) : Cfg (sysGetClock p) := fun _ _ _ r => by
    unfold sysGetClock at r
    repeat' split at r
    all_goals cases r
    all_goals exact ⟨rfl, rfl⟩
  have cCfg : Cfg (pvTakeoverSpotGap ammData mData feed mid) := by
    unfold pvTakeoverSpotGap OracleAdapter.getClockSlotAndTs Math.mulDiv64Ceil
    repeat'
      first
      | exact cPure SvmPeel.PureOp.pureM
      | exact cClock _
      | exact cMulDiv _ _ _
      | exact fun _ _ _ r => by
          cases r
          exact ⟨rfl, rfl⟩
      | refine cBind ?_ (fun _ => ?_)
      | refine cIte _ (fun _ => ?_) (fun _ => ?_)
  exact cCfg s gap t run

/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_stack {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (room : 128 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 128 := by
  unfold pvTakeoverSpotGap at run
  svm_symexec +split run using [OracleAdapter.getClockSlotAndTs]
  all_goals
    refine ⟨?_, hstack.mono (by decide)⟩
    svm_frame_close

/-- The liquidation helper reaches its signed syscall, including the trailing-account branch. -/
theorem takeover_liquidate_signed_call {perc : AccountView} {accs : Ptr} {qty : UInt64}
    {vk : Ptr} {bump : UInt8} {trail : AccountView} {count : UInt64} {s t : SvmState}
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      CpiInvokeAuto.SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t := by
  unfold cpiTakeoverLiquidateSigned at run
  iterate 10
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 21
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  split at run
  · iterate 2
      obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩
  · obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩

/-- A successful fee sweep reaches an actual signed syscall with a zero return code. -/
theorem takeover_deposit_signed_call {perc : AccountView} {accs : Ptr} {amount : UInt64}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ (buf seed : Ptr) (u : SvmState),
      CpiInvokeAuto.SignedCpiCallSpec ⟨buf, buf + 280, 7, seed, 1⟩ u t := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, u, _, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  iterate 17
    obtain ⟨_, u, _, run⟩ := (bind_ok_iff ..).mp run
    try dsimp only at run
  obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨buf, seed, u, CpiInvokeAuto.signedCall_of_checked tail⟩

/-- The successful handler suffix writes only the two adjacent takeover counters. -/
theorem takeover_finish_frame {vault : AccountView} {fData : Ptr} {preFee postFee : UInt64}
    {s t : SvmState} (_span : SpanValid (AccountView.dataPtr vault) PvOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      if (← AccountView.isWritable vault) then
        let gained := if postFee > preFee then postFee - preFee else 0
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount) 1)
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees) gained)
      let postCap ← loadU64 fData PflOff.capital
      let postLock ← loadU64 fData PflOff.totalLockedMm
      let postIm ← loadU64 fData PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s = .ok () t) :
    MemStackOr s t (inSpan (AccountView.dataPtr vault + PvOff.totalTakeoverFees) 16) := by
  svm_symexec +split run
  all_goals svm_frame_close

/-- Decoded infos retain their caller slot pointers even when current data lengths change. -/
theorem originalSlot_expected_infos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views, ∃ i, L.Binds info i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      have h16 : (16 : Ptr).toNat = 16 := rfl
      refine ⟨i, rfl, rfl, rfl, rfl, ?_⟩
      change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
      rw [u64_add_toNat_noWrap (by omega), h16]
      omega
    · have h56 : (56 : Ptr).toNat = 56 := rfl
      have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      exact ih (p := p + 56) (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail

/-- A concrete marshaling specification supplies all original-slot bindings. -/
theorem originalSlot_wire_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ (call.inv u).infos, ∃ i, L.Binds info i :=
  wire.infos ▸ originalSlot_expected_infos_bind wire.infosEnd slots

private theorem stack_frame_of_wire {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec s u call program ix entries views) :
    MemStackOr s u (fun _ => False) := fun x outside =>
  wire.above x (by
    have := Nat.le_of_not_gt fun low => outside (Or.inl low)
    omega)

private theorem accWindow_of_originalSlot {ι : Type} {L : OriginalSlotLayout ι}
    {a : AccountView} (slot : ∃ i, a = L.slotPtr i) : AccWindow a := by
  obtain ⟨i, rfl⟩ := slot
  have := L.fits i
  exact ⟨L.above i, by omega⟩

/-- Marshaling and signed invocation preserve the original capacity without reparsing slots. -/
theorem originalSlot_wire_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler)
    (before : L.Capacity s) : L.Capacity t :=
  (originalSlot_cpi_preserves ok direct bounded (originalSlot_wire_bind wire slots)
    (originalSlot_capacity_of_stack_frame (stack_frame_of_wire hi wire) before)).1

private theorem cpi_budget_of_alloc {s s1 : SvmState} {reserve buf : Ptr}
    (room : reserve.toNat + 1 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (alloc : stackAlloc reserve s = .ok buf s1) :
    CpiScratchBudget s reserve buf ∧ CpiScratchFrame buf s.stackSp s s1 ∧
      buf.toNat + reserve.toNat = s.stackSp.toNat := by
  have le := Nat.le_trans (Nat.le_succ _) room
  have bg : CpiScratchBudget s reserve buf :=
    ⟨⟨le, hi⟩, UInt64.lt_iff_toNat_lt.mpr room, (SplTokenSpecs.stackAlloc_ok aligned le alloc).1⟩
  exact ⟨bg, CpiScratchFrame.of_alloc aligned alloc, by
    have := bg.bNat
    omega⟩

private theorem ptr_off_mul (p : Ptr) (d k : Nat) :
    p + UInt64.ofNat d + UInt64.ofNat (d * k) = p + UInt64.ofNat (d * (k + 1)) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mul_succ, Nat.add_comm]

private theorem decode_metas_split (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) :
    decodeCpiMetas mem p (a + b) =
      decodeCpiMetas mem p a ++ decodeCpiMetas mem (p + UInt64.ofNat (16 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiMetas]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiMetas, decodeCpiMetas, List.cons_append,
      ih (p + 16), show (16 : Ptr) = UInt64.ofNat 16 from rfl, ptr_off_mul]

private theorem decode_infos_split (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) :
    decodeCpiInfos mem p (a + b) =
      decodeCpiInfos mem p a ++ decodeCpiInfos mem (p + UInt64.ofNat (56 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiInfos]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiInfos, decodeCpiInfos, List.cons_append,
      ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_off_mul]

private theorem expected_metas_append (xs ys : List MetaEntry) :
    expectedCpiMetasList (xs ++ ys) = expectedCpiMetasList xs ++ expectedCpiMetasList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, w, sg⟩ := x
    simp only [List.cons_append, expectedCpiMetasList, ih]

private theorem expected_infos_append (s : SvmState) (p : Ptr) (xs ys : List AccountView) :
    expectedCpiInfosList s p (xs ++ ys) =
      expectedCpiInfosList s p xs ++ expectedCpiInfosList s (p + UInt64.ofNat (56 * xs.length)) ys := by
  induction xs generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons x xs ih =>
    simp only [List.cons_append, expectedCpiInfosList, List.length_cons]
    rw [ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_off_mul]

private theorem metas_ready_append {s : SvmState} {p : Ptr} {xs ys : List MetaEntry}
    (bound : p.toNat + 16 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : MetasReady s p xs) (right : MetasReady s (p + UInt64.ofNat (16 * xs.length)) ys) :
    MetasReady s p (xs ++ ys) :=
  ⟨bound, by rw [List.length_append, decode_metas_split, left.2, right.2, expected_metas_append]⟩

private theorem infos_ready_append {s u : SvmState} {p : Ptr} {xs ys : List AccountView}
    (bound : p.toNat + 56 * (xs ++ ys).length ≤ STACK_MEM_HI.toNat)
    (left : InfosReady s u p xs) (right : InfosReady s u (p + UInt64.ofNat (56 * xs.length)) ys) :
    InfosReady s u p (xs ++ ys) :=
  ⟨bound, by rw [List.length_append, decode_infos_split, left.2, right.2, expected_infos_append]⟩

private theorem vault_stage_append {s v z w : SvmState} {buf : Ptr}
    {entries newEntries : List MetaEntry} {views newViews : List AccountView}
    {budget infoBase payOff : Ptr} {maxTotal n k : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = n) (nv : views.length = n)
    (ne' : newEntries.length = k) (nv' : newViews.length = k) (bound : n + k ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat) (windows : ∀ a ∈ newViews, AccWindow a)
    (rM : writeMetasList (buf + UInt64.ofNat (40 + 16 * n)) newEntries v = .ok () z)
    (rI : writeInfosList (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) newViews z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ newEntries) ∧
    InfosReady s w (buf + infoBase) (views ++ newViews) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have h40 : (40 : Ptr).toNat = 40 := rfl
  have hlt : budget.toNat < 2 ^ 64 := budget.toNat_lt
  have hi := bg.room.2
  let mOff := UInt64.ofNat (40 + 16 * n)
  let iOff := UInt64.ofNat (infoBase.toNat + 56 * n)
  have hmOff : mOff.toNat = 40 + 16 * n := Nat.mod_eq_of_lt (by omega)
  have hiOff : iOff.toNat = infoBase.toNat + 56 * n := Nat.mod_eq_of_lt (by omega)
  have scZ := sc.step_writeMetasList (bg.fit (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have scW := scZ.step_writeInfosList
    (bg.fit (k := iOff) (w := 56 * newViews.length) (by omega)) hi windows rI
  have ms := writeMetasList_ok_spec newEntries (buf + mOff) v z
    (bg.lim (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have ispec := writeInfosList_accMem_spec
    (bg.hi (k := iOff) (w := 56 * newViews.length) (by omega)) windows (scZ.agreeAccMem hi) rI
  have allM : MetasReady z (buf + 40) (entries ++ newEntries) := by
    apply metas_ready_append (by
      rw [List.length_append, ne, ne']
      exact bg.hi (k := 40) (w := 16 * (n + k)) (by omega))
      (metas.preserve ms.2.2.2.2.2.2 (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx))
    rw [ne, show buf + 40 + UInt64.ofNat (16 * n) = buf + mOff by
      rw [u64_add_assoc, show (40 : Ptr) = UInt64.ofNat 40 from rfl, ← UInt64.ofNat_add]]
    exact MetasReady.of_write (bg.hi (k := mOff) (w := 16 * newEntries.length) (by omega)) rM
  have lenNK : (entries ++ newEntries).length = n + k := by simp [ne, ne']
  have infosZ := infos.preserve ms.2.2.2.2.2.2
    (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inr (by omega)) hx)
  refine ⟨allM.preserve ispec.2.2.2.2.2.2.2
    (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx), ?_, scW, ?_⟩
  · apply infos_ready_append (by
      rw [List.length_append, nv, nv']
      exact bg.hi (k := infoBase) (w := 56 * (n + k)) (by omega))
      (infosZ.preserve ispec.2.2.2.2.2.2.2
        (fun _ hx => bg.disjNat (by omega) (by omega) (Or.inl (by omega)) hx))
    rw [nv, show buf + infoBase + UInt64.ofNat (56 * n) = buf + iOff by
      rw [u64_add_assoc, ← UInt64.ofNat_toNat (x := infoBase), ← UInt64.ofNat_add]]
    exact ⟨bg.hi (k := iOff) (w := 56 * newViews.length) (by omega), ispec.2.2.2.2.2.2.1⟩
  · have bm := bg.off_toNat (k := mOff) (by omega)
    have bi := bg.off_toNat (k := iOff) (by omega)
    have bp := bg.off_toNat hP
    intro x above
    rw [ispec.2.2.2.2.2.2.2 x (fun hx => by
      unfold inSpanNat at hx
      rw [bi, nv'] at hx
      omega), ms.2.2.2.2.2.2 x (fun hx => by
      unfold inSpanNat at hx
      rw [bm, ne'] at hx
      omega)]

theorem vault_trail_finish
    {s v w u t : SvmState} {buf seed vk totalAccs : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff payLen seedOff : Ptr} {maxTotal : Nat}
    (bg : CpiScratchBudget s budget buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length ≤ maxTotal) (nv : views.length ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hPS : payOff.toNat < seedOff.toNat)
    (hSB : seedOff.toNat + 72 ≤ budget.toNat)
    (ec : UInt64.ofNat entries.length = totalAccs)
    (vc : UInt64.ofNat views.length = totalAccs)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) totalAccs (buf + payOff) payLen v = .ok () w)
    (seeds : writePvPdaSeeds (buf + seedOff) vk bump w = .ok seed u)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + infoBase) totalAccs seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ perc ⟨buf + payOff, payLen⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + payOff) = v.mem (buf + payOff) := by
  have h0 : (0 : Ptr).toNat = 0 := rfl
  have h40 : (40 : Ptr).toNat = 40 := rfl
  have hdr := IxHdrReady.of_write (bg.hi0 (w := 40) (by omega)) hdrRun
  have hs := writeInstruction_ok_spec buf perc.keyPtr (buf + 40) totalAccs
    (buf + payOff) payLen v w (Nat.le_of_lt (bg.lim0 (w := 40) (by omega))) hdrRun
  have disJ0 {k : Ptr} {n : Nat} (hk : 40 ≤ k.toNat) (hw : k.toNat + n ≤ budget.toNat)
      {x : Ptr} (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat buf 40 x :=
    u64_add_0 buf ▸ bg.disjNat hw (by omega) (Or.inr hk) hx
  obtain ⟨ret, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + seedOff) TAG_PV_AUTH vk bump w u seed
      (Nat.le_of_lt (bg.lim (k := seedOff) (w := 72) hSB)) seeds
  subst seed
  have hSS : u.cpiTrace = w.cpiTrace ∧ u.callerSlotPrivileges = w.callerSlotPrivileges := by
    cases seeds
    exact ⟨rfl, rfl⟩
  have scU := (sc.step_writeInstruction (bg.fit0 (w := 40) (by omega)) hdrRun).stepSpan
    (bg.fit (k := seedOff) (w := 72) hSB) spEq handlerEq callerEq allocEq slotEq hSS.1 hSS.2 outside
  have disJS {k : Ptr} {n : Nat} (hk : k.toNat + n ≤ seedOff.toNat)
      {x : Ptr} (hx : inSpanNat (buf + k) n x) : ¬ inSpanNat (buf + seedOff) 72 x :=
    bg.disjNat (by omega) hSB (Or.inl hk) hx
  have metasU := (metas.preserve hs.2.2.2.2.2.2.2.2.2 (fun _ hx => disJ0 (by omega) (by omega) hx)).preserve
    outside (fun _ hx => disJS (k := 40) (by omega) hx)
  have infosU := (infos.preserve hs.2.2.2.2.2.2.2.2.2 (fun _ hx => disJ0 (by omega) (by omega) hx)).preserve
    outside (fun _ hx => disJS (by omega) hx)
  have hdrU := hdr.preserve outside (fun _ hx =>
    disJS (k := 0) (n := 40) (by omega) (by simpa only [u64_add_0] using hx))
  let layout : CpiBufLayout := ⟨buf, buf + 40, buf + infoBase, entries, views, buf + seedOff + 56, 1⟩
  have bp := bg.off_toNat (k := payOff) (by omega)
  have bs := bg.off_toNat (k := seedOff) (by omega)
  have byteW : w.mem (buf + payOff) = v.mem (buf + payOff) := hs.2.2.2.2.2.2.2.2.2 _ (by
    unfold inSpanNat
    omega)
  have byteU : u.mem (buf + payOff) = w.mem (buf + payOff) := outside _ (by
    unfold inSpanNat
    omega)
  refine ⟨?_, signedCall_of_checked tail, scU, byteU.trans byteW⟩
  simpa only [layout, CpiBufLayout.call, vc] using
    CpiInvokeSpec.of_slices (L := layout) (program := perc) (ix := ⟨buf + payOff, payLen⟩)
      scU metasU infosU (ec ▸ hdrU)

private theorem vault_trail_finish_do
    {s v t : SvmState} {buf vk totalAccs : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff payLen seedOff : Ptr} {maxTotal : Nat} {op : UInt8}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length ≤ maxTotal) (nv : views.length ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hPS : payOff.toNat < seedOff.toNat) (hSB : seedOff.toNat + 72 ≤ budget.toNat)
    (ec : UInt64.ofNat entries.length = totalAccs) (vc : UInt64.ofNat views.length = totalAccs)
    (payV : v.mem (buf + payOff) = op) (bn : buf.toNat + budget.toNat = s.stackSp.toNat)
    (run : (do
      writeInstruction buf perc.keyPtr (buf + 40) totalAccs (buf + payOff) payLen
      let seed ← writePvPdaSeeds (buf + seedOff) vk bump
      let rc ← sysInvokeSignedC buf (buf + infoBase) totalAccs seed 1
      SolanaM.require (rc == 0) rc) v = .ok () t) :
    ∃ u, CpiInvokeSpec s u ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ perc
        ⟨buf + payOff, payLen⟩ entries views ∧
      SignedCpiCallSpec ⟨buf, buf + infoBase, totalAccs, buf + seedOff + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + payOff) = op ∧
      buf.toNat + budget.toNat = s.stackSp.toNat := by
  obtain ⟨_, w, hdrRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish bg sc metas infos ne nv hM hI hPS hSB ec vc
    hdrRun seeds tail
  exact ⟨u, wire, ok, scU, payU.trans payV, bn⟩

private theorem vault_stage_base {s v z w : SvmState} {buf : Ptr}
    {newEntries : List MetaEntry} {newViews : List AccountView}
    {budget infoBase payOff : Ptr} {maxTotal k : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (ne' : newEntries.length = k) (nv' : newViews.length = k) (bound : k ≤ maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat) (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat) (windows : ∀ a ∈ newViews, AccWindow a)
    (rM : writeMetasList (buf + 40) newEntries v = .ok () z)
    (rI : writeInfosList (buf + infoBase) newViews z = .ok () w) :
    MetasReady w (buf + 40) newEntries ∧
    InfosReady s w (buf + infoBase) newViews ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  have m0 : MetasReady v (buf + 40) [] :=
    ⟨by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using
      bg.hi (k := 40) (w := 0) (by
        change 40 ≤ budget.toNat
        omega), rfl⟩
  have i0 : InfosReady s v (buf + infoBase) [] :=
    ⟨by simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using
      bg.hi (k := infoBase) (w := 0) (by omega), rfl⟩
  have rM' : writeMetasList (buf + UInt64.ofNat (40 + 16 * 0)) newEntries v = .ok () z := rM
  have rI' : writeInfosList (buf + UInt64.ofNat (infoBase.toNat + 56 * 0)) newViews z = .ok () w := by
    simpa only [Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat] using rI
  exact vault_stage_append bg sc m0 i0 rfl rfl ne' nv' (by
    rw [List.length_nil]
    omega) hM hI hP windows rM' rI'

theorem takeover_deposit_tail_payload_wire_core
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail at run
  obtain ⟨buf, s₁, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s₂, opRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s₃, amtRun, run⟩ := (bind_ok_iff ..).mp run
  have run' : (writeMetasList (buf + 40)
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0), (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] >>= fun _ =>
      writeInfosList (buf + 280) [dex, pfl, auth, fee, mint, dv, tok] >>= fun _ =>
      (do writeInstruction buf perc.keyPtr (buf + 40) 7 (buf + 1120) 9
          let seed ← writePvPdaSeeds (buf + 1136) vk bump
          let rc ← sysInvokeSignedC buf (buf + 280) 7 seed 1
          SolanaM.require (rc == 0) rc)) s₃ = .ok () t := by
    simpa only [writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using run
  obtain ⟨_, s₁₀, metas, run'⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨_, s₁₇, infos, run⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨bg, sc1, bn⟩ := cpi_budget_of_alloc (reserve := 1208) room hi (by decide) alloc
  obtain ⟨sc3, ready3, _⟩ := bg.step_op_u64 sc1 (k := 1120) (by decide) opRun amtRun
  have pay3 : s₃.mem (buf + 1120) = IxOp.depositCollateral :=
    (List.cons.inj (show s₃.mem (buf + 1120) :: _ = IxOp.depositCollateral :: _ from ready3.2)).1
  obtain ⟨metas17, infos17, sc17, pay17⟩ := vault_stage_base (budget := 1208) (infoBase := 280)
    (payOff := 1120) (maxTotal := 7) (k := 7)
    bg sc3 rfl rfl (by decide) (by decide) (by decide) (by decide) windows metas infos
  exact ⟨buf, vault_trail_finish_do (budget := 1208) (infoBase := 280) (payOff := 1120)
    (payLen := 9) (seedOff := 1136) (maxTotal := 7) bg sc17 metas17 infos17
    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) rfl rfl
    ((pay17 (buf + 1120) (Nat.le_refl _)).trans pay3) bn run⟩

/-- The actual seven-account fee-sweep preparation, including the PDA signer bytes. -/
theorem takeover_deposit_tail_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, sc, _, _⟩ := takeover_deposit_tail_payload_wire_core room hi windows run
  exact ⟨buf, u, wire, ok, sc⟩

/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32))
          (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  apply takeover_deposit_tail_wire room hi _ run
  intro a member
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk

private theorem takeover_clean_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
  refine ⟨?_, fun ⟨a, old, owner, size, magic, binding⟩ =>
    let ⟨b, post, ho, hd, _⟩ := frame.present k a clean old
    ⟨b, post, ho.trans owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩⟩
  rintro ⟨a', post, owner, size, magic, binding⟩
  cases old : c.accts k with
  | none =>
    have zero := (frame.absent k clean old a' post).2
    change a'.data.size = PvRecOff.size.toNat at size
    rw [zero] at size
    contradiction
  | some a =>
    obtain ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
    obtain rfl := Option.some.inj (post.symm.trans hb)
    exact ⟨a, old, ho ▸ owner, hd ▸ size, hd ▸ magic, hd ▸ binding⟩

/-- Committing a counter-only frame preserves the complete vault share ledger. -/
theorem takeover_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {a : ChainAcct} {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (old : c.accts (b.key j) = some a)
    (size : a.data.size = PvOff.size.toNat)
    (writable : metaIsWritable metas (b.key j) = true)
    (frame : MemStackOr b.sPre t (inSpan (b.dataPtr j.val + PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have acct : b.acct j = a := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have span : SpanValid (b.dataPtr j.val) PvOff.size := by
    have span := (b.slot_spanValid nd).1
    rw [acct, size] at span
    exact span
  have dataFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [j.val]) := frame.weaken fun x hit => by
    have inside := span.inSpan_sub (by decide :
      PvOff.totalTakeoverFees.toNat + (16 : UInt64).toNat ≤ PvOff.size.toNat) hit
    refine ⟨j, List.mem_cons_self, nd, ?_⟩
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x
    rw [acct, size]
    exact ⟨inside.1, Nat.lt_trans inside.2 (by
      change (b.dataPtr j.val).toNat + 304 < (b.dataPtr j.val).toNat + (304 + 10240)
      omega)⟩
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl
      (dataFrame.weaken fun _ hit => b.inDirtyDataSlots_sub_inDirtySlots hit)
      (AgaveAuto.SlotsAvoid.of_dirtySlots fun i member =>
        congrArg b.key (Fin.ext (by simpa only [List.mem_singleton] using member)))
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame nd old writable
  have notRec {c0 : Chain} {acct0 : ChainAcct} (lk : c0.accts (b.key j) = some acct0)
      (sz0 : acct0.data.size = PvOff.size.toNat) : ¬ VaultRecBound progId vault c0 (b.key j) := by
    rintro ⟨r, lookup, _, rs, _, _⟩
    cases Option.some.inj (lk.symm.trans lookup)
    rw [sz0] at rs
    exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
  have notOld := notRec old size
  have receipts (k : Pubkey) :
      VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k := by
    by_cases eq : k = b.key j
    · exact eq ▸ iff_of_false (notRec post (sizeEq.trans size)) notOld
    · exact takeover_clean_receipt_iff accounts eq
  have keep := vault_takeover_counter_reads span frame
  have magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 := by
    have pre32 := ChainLiveness.serializeTx_slot_readU32_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old 0 (size ▸ by decide)
    rw [read32 0 (size ▸ by decide)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, UInt64.reduceToNat, PvOff.magic,
      TxSlotBundle.sPre, TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using
      keep.1.trans pre32
  have wordEq (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat)
      (same : t.readU64 (b.dataPtr j.val + off) = b.sPre.readU64 (b.dataPtr j.val + off)) :
      byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat := by
    rw [read64 off.toNat (size ▸ fit), UInt64.ofNat_toNat, same]
    exact ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j nd) old off (size ▸ fit)
  have cleanData (k : Pubkey) (different : k ≠ b.key j) {a0 : ChainAcct} (lookup : c.accts k = some a0) :
      ((commitTx c metas signers t).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a1, lookup', _, dataEq, _⟩ := accounts.present k a0 different lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup lookup']
    exact dataEq
  have vaultWord (off : UInt64) (eq : byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat) :
      (byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty vault).data off.toNat).toNat =
        (byteArrayReadU64 (c.acctOrEmpty vault).data off.toNat).toNat := by
    by_cases same : vault = b.key j
    · subst vault
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup post, AgaveAuto.acctOrEmpty_eq_of_lookup old, eq]
    · obtain ⟨v0, hv0⟩ := inv.vaultPresent
      exact congrArg (fun d => (byteArrayReadU64 d off.toNat).toNat) (cleanData vault same hv0)
  have recWord (off : UInt64) (k : Pubkey) (member : k ∈ keys) :
      (byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty k).data off.toNat).toNat =
        (byteArrayReadU64 (c.acctOrEmpty k).data off.toNat).toNat := by
    obtain ⟨r, lookup, _⟩ := inv.receipts.sound k member
    exact congrArg (fun d => (byteArrayReadU64 d off.toNat).toNat)
      (cleanData k (fun eq => notOld (eq ▸ inv.receipts.sound k member)) lookup)
  have live : isLiveVault progId (commitTx c metas signers t) vault := by
    obtain ⟨v, lookup, vo, vs, vm⟩ := inv.vaultLive
    by_cases eq : vault = b.key j
    · subst vault
      obtain rfl := Option.some.inj (old.symm.trans lookup)
      exact ⟨a', post, ownerEq.trans vo, sizeEq.trans vs, magicEq.trans vm⟩
    · obtain ⟨v', lookup', ownerEq, dataEq, _⟩ := accounts.present vault v eq lookup
      exact ⟨v', lookup', ownerEq.trans vo, dataEq ▸ vs, dataEq ▸ vm⟩
  exact vault_ledger_of_fields receipts live
    (vaultWord PvOff.totalShares (wordEq PvOff.totalShares (by decide) keep.2.1))
    (vaultWord PvOff.totalPendingShares (wordEq PvOff.totalPendingShares (by decide) keep.2.2.2))
    (recWord PvRecOff.shares) (recWord PvRecOff.pendingWithdrawShares) inv

/-- Concrete marshaling binds every forwarded account to the immutable transaction layout. -/
theorem originalSlot_call_of_wire {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i)
    (ok : SignedCpiCallSpec call u t)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler) :
    OriginalSlotCall L call u t :=
  ⟨ok, direct, bounded, originalSlot_wire_bind wire slots⟩

/-- The successful fee sweep supplies an original-slot call and its stack-only preparation. -/
theorem takeover_deposit_original_call {ι : Type} {L : OriginalSlotLayout ι}
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      OriginalSlotCall L ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      MemStackOr s u (fun _ => False) ∧ CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, scratch⟩ :=
    takeover_deposit_wire room hi (fun k hk => accWindow_of_originalSlot (slots k hk)) run
  refine ⟨buf, u, originalSlot_call_of_wire wire (fun a ha => ?_) ok (direct _ _ ok)
    (scratch.handler ▸ bounded), stack_frame_of_wire hi wire, scratch⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  exact slots k hk

/-- The actual fee sweep reuses the transaction's entry-slot capacities. -/
theorem takeover_deposit_original_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8} {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (before : L.Capacity s)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    L.Capacity t := by
  obtain ⟨_, _, call, prep, _⟩ := takeover_deposit_original_call room hi slots direct bounded run
  exact (originalSlot_cpi_preserves call.ok call.direct call.bounded call.binding
    (originalSlot_capacity_of_stack_frame prep before)).1

theorem vault_trail_append {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView}
    {budget infoBase payOff : Ptr} {maxTotal n : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < maxTotal)
    (hM : 40 + 16 * maxTotal ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * maxTotal ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat)
    (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (infoBase.toNat + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + infoBase) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x :=
  vault_stage_append bg sc metas infos ne nv rfl rfl bound hM hI hP
    (fun a ha => by simpa only [List.mem_singleton.mp ha] using window)
    (bind_unit_ok rM rfl) (bind_unit_ok rI rfl)

/-- The readonly trail follows the original account cursors before any CPI writeback. -/
inductive TakeoverTrailPath (s : SvmState) : AccountView → List AccountView → Prop where
  | nil (cur) : TakeoverTrailPath s cur []
  | last (cur) (window : AccWindow cur) : TakeoverTrailPath s cur [cur]
  | step {cur next rest} (window : AccWindow cur)
      (cursor : AccountView.nextCursor cur s = .ok next s)
      (tail : TakeoverTrailPath s next (next :: rest)) :
      TakeoverTrailPath s cur (cur :: next :: rest)

/-- The immutable layout includes every nonduplicate transaction slot, including trailing markets. -/
def originalSlotLayoutOfBundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid (b.validInputWithCpi hCpi)

/-- A bounded suffix of a bundle supplies the exact original cursor path used by liquidation. -/
theorem takeover_bundle_trail_path {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    TakeoverTrailPath (b.sPreCpi hCpi) (b.slotPtr start)
      ((List.range' start count).map b.slotPtr) := by
  induction count generalizing start with
  | zero => exact .nil _
  | succ count ih =>
    have inside : start < n := by omega
    have nondup : b.nonDup ⟨start, inside⟩ = true :=
      nd ⟨start, inside⟩ (Nat.le_refl _) (by
        dsimp
        omega)
    have slot := b.slot_info (i := ⟨start, inside⟩) nondup
    dsimp only at slot
    have window : AccWindow (b.slotPtr start) :=
      ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) slot.1, by
        have := slot.2.1
        omega⟩
    cases count with
    | zero => exact .last _ window
    | succ count =>
      simp only [List.range'_succ, List.map_cons]
      have := b.hLen
      exact TakeoverTrailPath.step window (b.nextCursor_at_cpi hCpi (by omega))
        (ih (start + 1) (by omega) (fun j lo upper => nd j (by omega) (by omega)))

/-- Each trailing view refers to its nonduplicate slot in the same immutable layout. -/
theorem takeover_bundle_trail_slots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler)
    (start count : Nat) (fit : start + count ≤ n)
    (nd : ∀ j : Fin n, start ≤ j.val → j.val < start + count → b.nonDup j = true) :
    ∀ a ∈ (List.range' start count).map b.slotPtr,
      ∃ j, a = (originalSlotLayoutOfBundle b hCpi).slotPtr j := by
  intro a member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  obtain ⟨offset, upper, eq⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] at eq
  have lower : start ≤ i := by omega
  have upper : i < start + count := by omega
  have inside : i < n := by omega
  have := b.hLen
  exact ⟨⟨⟨i, by
    rw [txAccSpecs_length]
    omega⟩, b.hNonDup ⟨i, inside⟩ (nd ⟨i, inside⟩ lower upper)⟩, rfl⟩

theorem vault_cursor_scratch {s v : SvmState} {buf cur next : Ptr}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sc : CpiScratchFrame buf s.stackSp s v) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have agree := sc.agreeAccMem hi
  have byte : v.readU8 cur = s.readU8 cur := agree cur window.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hw := window.2
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hit => agree x (by
      unfold inSpan at hit
      omega)
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]

private theorem trail_ptr_off {buf off idx : Ptr} {b nBase stride : Nat}
    (h : off = UInt64.ofNat (b + stride * nBase)) :
    buf + off + idx * UInt64.ofNat stride =
      buf + UInt64.ofNat (b + stride * (nBase + idx.toNat)) := by
  rw [h]
  simp only [Nat.mul_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, u64_add_assoc]
  rw [UInt64.mul_comm idx]

private theorem trail_idx_lt (i count : Ptr) {maxTrail : Nat}
    (hcb : count.toNat ≤ maxTrail) (hm : maxTrail ≤ 16) (hlt : i.toNat < count.toNat) :
    i < 16 ∧ i < count ∧ (i + 1).toNat = i.toNat + 1 := by
  have h16 : (16 : Ptr).toNat = 16 := rfl
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr hlt,
    u64_add_ofNat_toNat_noWrap (k := 1) (by omega)⟩

private theorem trail_step_unfold {cur mPtr iPtr i count : Ptr} {v w : SvmState}
    (ilt : i < 16) (more : i < count)
    (run : appendTrailReadonlyLoop cur mPtr iPtr i count v = .ok () w) :
    v.readU8 cur = ABI.nonDupMarker ∧
    ∃ z u, CPI.writeMeta (mPtr + i * 16) cur 0 0 v = .ok () z ∧
      CPI.writeAccountInfo (iPtr + i * 56) cur z = .ok () u ∧
      (if i + 1 < count then
        (do let next ← AccountView.nextCursor cur
            appendTrailReadonlyLoop next mPtr iPtr (i + 1) count) u = .ok () w
       else w = u) := by
  rw [appendTrailReadonlyLoop] at run
  simp only [ilt, more, dite_true, ite_true] at run
  obtain ⟨_, z0, req, run⟩ := (bind_ok_iff ..).mp run
  have ⟨marker, unchanged⟩ : v.readU8 cur = ABI.nonDupMarker ∧ z0 = v := by
    unfold PercolatorVault.requireNonDup at req
    svm_symexec req
    exact ⟨by assumption, by assumption⟩
  subst z0
  obtain ⟨_, z, rm, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, u, ri, run⟩ := (bind_ok_iff ..).mp run
  refine ⟨marker, z, u, rm, ri, ?_⟩
  split
  · next h =>
    simp only [h, ite_true] at run
    exact run
  · next h =>
    simp only [h, ite_false] at run
    exact ((pure_ok_iff ..).mp run).2

theorem vault_trail_loop
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {budget infoBase mOff iOff payOff i count : UInt64} {nBase maxTrail : Nat}
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + infoBase) views)
    (ne : entries.length = nBase + i.toNat) (nv : views.length = nBase + i.toNat)
    (hMax : maxTrail ≤ 16) (countBound : count.toNat ≤ maxTrail)
    (remaining : i.toNat + trail.length = count.toNat)
    (hMO : mOff = UInt64.ofNat (40 + 16 * nBase))
    (hIO : iOff = UInt64.ofNat (infoBase.toNat + 56 * nBase))
    (hM : 40 + 16 * (nBase + maxTrail) ≤ infoBase.toNat)
    (hI : infoBase.toNat + 56 * (nBase + maxTrail) ≤ payOff.toNat)
    (hP : payOff.toNat ≤ budget.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + mOff) (buf + iOff) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + infoBase) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      ∀ x, (buf + payOff).toNat ≤ x.toNat → w.mem x = v.mem x := by
  induction path generalizing i entries views v with
  | nil cur =>
    have le : ¬ i < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by
      simp only [List.length_nil, Nat.add_zero] at remaining
      omega))
    rw [appendTrailReadonlyLoop] at run
    split at run
    all_goals
      try simp only [le, ite_false] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨by simpa only [List.map_nil, List.append_nil] using metas,
        by simpa only [List.append_nil] using infos, sc, fun _ _ => rfl⟩
  | last cur window =>
    simp only [List.length_singleton] at remaining
    obtain ⟨lt16, lt, inc⟩ := trail_idx_lt i count countBound hMax (by omega)
    have stop : ¬ i + 1 < count := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by
      rw [inc]
      omega))
    obtain ⟨_, z, u, rm, ri, tail⟩ := trail_step_unfold lt16 lt run
    simp only [stop, ite_false] at tail
    subst w
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl, trail_ptr_off hMO] at rm
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl, trail_ptr_off hIO] at ri
    exact vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
  | @step cur next rest window cursor path ih =>
    simp only [List.length_cons] at remaining
    obtain ⟨lt16, lt, inc⟩ := trail_idx_lt i count countBound hMax (by omega)
    have more : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by
      rw [inc]
      omega)
    obtain ⟨_, z, u, rm, ri, tail⟩ := trail_step_unfold lt16 lt run
    simp only [more, ite_true] at tail
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl, trail_ptr_off hMO] at rm
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl, trail_ptr_off hIO] at ri
    obtain ⟨mz, iz, scz, payZ⟩ :=
      vault_trail_append bg sc metas infos ne nv (by omega) hM hI hP window rm ri
    obtain ⟨next0, z2, nc, restRun⟩ := (bind_ok_iff ..).mp tail
    rw [vault_cursor_scratch bg.room.2 scz window cursor] at nc
    cases nc
    have result := ih scz mz iz (by simp [ne, inc, Nat.add_assoc]) (by simp [nv, inc, Nat.add_assoc])
      (by
        simp only [List.length_cons] at remaining ⊢
        omega) restRun
    simp only [List.map_cons, List.append_assoc, List.singleton_append] at result
    exact ⟨result.1, result.2.1, result.2.2.1, fun x hx => (result.2.2.2 x hx).trans (payZ x hx)⟩

private theorem trail_step_scratch {s v z u : SvmState} {buf cur budget mOff iOff i : Ptr}
    {maxTrail : Nat} (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (hM : mOff.toNat + maxTrail * 16 ≤ budget.toNat)
    (hI : iOff.toNat + maxTrail * 56 ≤ budget.toNat)
    (hi_lt : i.toNat < maxTrail) (window : AccWindow cur)
    (rm : CPI.writeMeta (buf + mOff + i * 16) cur 0 0 v = .ok () z)
    (ri : CPI.writeAccountInfo (buf + iOff + i * 56) cur z = .ok () u) :
    CpiScratchFrame buf s.stackSp s u := by
  have := bg.room.1
  have := bg.room.2
  have : STACK_MEM_HI.toNat < UInt64.size := by decide
  have hmLT : mOff.toNat + 16 * i.toNat < UInt64.size := by omega
  have hiLT : iOff.toNat + 56 * i.toNat < UInt64.size := by omega
  have rmList : writeMetasList (buf + mOff + i * 16) [(cur, 0, 0)] v = .ok () z :=
    bind_unit_ok rm rfl
  have riList : writeInfosList (buf + iOff + i * 56) [cur] z = .ok () u :=
    bind_unit_ok ri rfl
  have scZ := sc.step_writeMetasList (by
    rw [show (16 : Ptr) = UInt64.ofNat 16 from rfl,
      trail_ptr_off (b := mOff.toNat) (nBase := 0) (stride := 16) (by simp), Nat.zero_add]
    exact bg.fit (k := UInt64.ofNat (mOff.toNat + 16 * i.toNat)) (w := 16) (by
      rw [UInt64.toNat_ofNat_of_lt' hmLT]
      omega)) rmList
  exact scZ.step_writeInfosList (by
    rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl,
      trail_ptr_off (b := iOff.toNat) (nBase := 0) (stride := 56) (by simp), Nat.zero_add]
    exact bg.fit (k := UInt64.ofNat (iOff.toNat + 56 * i.toNat)) (w := 56) (by
      rw [UInt64.toNat_ofNat_of_lt' hiLT]
      omega)) bg.room.2
    (fun a member => by simpa only [List.mem_singleton.mp member] using window) riList

theorem vault_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf budget mOff iOff i count : UInt64} {maxTrail lowBound : Nat}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (headers : ∀ j, j < specs.length → lowBound ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (bg : CpiScratchBudget s budget buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (hMax : maxTrail ≤ 16)
    (hM : mOff.toNat + maxTrail * 16 ≤ budget.toNat)
    (hI : iOff.toNat + maxTrail * 56 ≤ budget.toNat)
    (start remaining : Nat) (lower : lowBound ≤ start) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ maxTrail) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + mOff) (buf + iOff)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  induction remaining generalizing start i v with
  | zero =>
    intro j _ _
    omega
  | succ remaining ih =>
    have startFit : start < specs.length := by omega
    obtain ⟨ilt, more, inc⟩ := trail_idx_lt i count bound hMax (by omega)
    obtain ⟨marker, z, u, rm, ri, tail⟩ := trail_step_unfold ilt more run
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs start).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt startFit)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have nd := nonDup_of_marker_on_validInput valid startFit
      ((headers start startFit lower).1.symm.trans ((sc.agreeAccMem bg.room.2 _ above).symm.trans marker))
    have window : AccWindow (accPtr ACC_MEM_LO specs start) :=
      accWindow_of_originalSlot (L := originalSlotLayoutOfValid valid) ⟨⟨⟨start, startFit⟩, nd⟩, rfl⟩
    have scU := trail_step_scratch bg sc hM hI (by omega) window rm ri
    intro j low high
    by_cases same : j = start
    · exact same ▸ nd
    · have next : i + 1 < count := UInt64.lt_iff_toNat_lt.mpr (by
        rw [inc]
        omega)
      simp only [next, ite_true] at tail
      obtain ⟨cur, z2, cursor, restRun⟩ := (bind_ok_iff ..).mp tail
      rw [vault_cursor_scratch bg.room.2 scU window (headers start startFit lower).2] at cursor
      cases cursor
      exact ih (i := i + 1) scU (start + 1) (by omega) (by omega) (by omega) restRun j (by omega) (by omega)

/-- Every successful iteration extends the two arrays inside the 25-account scratch layout. -/
theorem takeover_liquidate_trail_loop_wire
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 440) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w := by
  obtain ⟨m, i', sc', _⟩ := vault_trail_loop (budget := 1928) (infoBase := 440) (mOff := 184)
    (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run
  exact ⟨m, i', sc'⟩

/-- The complete loop binds every decoded info to the original transaction slots. -/
theorem takeover_liquidate_trail_loop_binding {ι : Type} {L : OriginalSlotLayout ι}
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (baseSlots : ∀ a ∈ views, ∃ j, a = L.slotPtr j)
    (trailSlots : ∀ a ∈ trail, ∃ j, a = L.slotPtr j)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    (∀ info ∈ decodeCpiInfos w.mem (buf + 440) (views ++ trail).length, ∃ j, L.Binds info j) ∧
      CpiScratchFrame buf s.stackSp s w := by
  obtain ⟨_, ready, scratch⟩ := takeover_liquidate_trail_loop_wire bg sc metas infos
    ne nv countBound remaining path run
  refine ⟨?_, scratch⟩
  rw [ready.2]
  exact originalSlot_expected_infos_bind ready.1 fun a member =>
    (List.mem_append.mp member).elim (baseSlots a) (trailSlots a)

private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

private def liquidateCpiFinish (perc : AccountView) (buf vk count : Ptr) (bump : UInt8) : SolanaM Unit := do
  writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
  let seed ← writePvPdaSeeds (buf + 1856) vk bump
  let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
  SolanaM.require (rc == 0) rc

private def liquidateCpiTail (perc trail : AccountView) (buf vk count : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  if 0 < count then
    appendTrailReadonlyLoop trail (buf + 184) (buf + 944) 0 count
  liquidateCpiFinish perc buf vk count bump

private theorem stage_liquidate_payload {s0 s1 s2 s3 s4 : SvmState} {buf budget qty : Ptr}
    (bg : CpiScratchBudget s0 budget buf) (sc1 : CpiScratchFrame buf s0.stackSp s0 s1)
    (hB : 1850 ≤ budget.toNat)
    (w2 : storeU8 (buf + 1840) 0 IxOp.liquidate s1 = .ok () s2)
    (w3 : storeU8 (buf + 1840) 1 1 s2 = .ok () s3)
    (w4 : storeU64 (buf + 1840) 2 qty s3 = .ok () s4) :
    CpiScratchFrame buf s0.stackSp s0 s4 ∧ s4.mem (buf + 1840) = IxOp.liquidate := by
  have h1840 : (1840 : Ptr).toNat = 1840 := rfl
  have h1841 : (1841 : Ptr).toNat = 1841 := rfl
  have h1842 : (1842 : Ptr).toNat = 1842 := rfl
  have h1 : (1 : Ptr).toNat = 1 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have h0 := bg.off_toNat (k := 1840) (by omega)
  have sc2 := sc1.step_storeU8 (by
    rw [u64_add_0]
    exact bg.fit (k := 1840) (w := 1) (by omega)) w2
  have sc3 := sc2.step_storeU8 (by
    rw [u64_add_assoc]
    exact bg.fit (k := 1841) (w := 1) (by omega)) w3
  have nw4 : (buf + 1840 + 2).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_assoc]
    exact Nat.le_of_lt (bg.lim (k := 1842) (w := 8) (by omega))
  have sc4 := sc3.step_storeU64 (by
    rw [u64_add_assoc]
    exact bg.fit (k := 1842) (w := 8) (by omega)) w4
  have h1840 : inSpanNat (buf + 1840) 1 (buf + 1840) := ⟨Nat.le_refl _, by omega⟩
  have m2 : s2.mem (buf + 1840) = IxOp.liquidate := by
    cases w2
    simp only [u64_add_0, SvmState.writeU8, beq_self_eq_true, ite_true]
  have m3 := WritesWithin.storeU8 (buf + 1840) 1 1 s2 () s3 w3 (buf + 1840) (by
    rw [u64_add_assoc]
    exact bg.disjSpan (k1 := 1840) (k2 := 1841) (w1 := 1) (w2 := 1)
      (by omega) (by omega) (Or.inl (by omega)) h1840)
  have m4 := WritesWithin.storeU64 (buf + 1840) 2 qty nw4 s3 () s4 w4 (buf + 1840) (by
    rw [u64_add_assoc]
    exact bg.disjSpan (k1 := 1840) (k2 := 1842) (w1 := 1) (w2 := 8)
      (by omega) (by omega) (Or.inl (by omega)) h1840)
  exact ⟨sc4, m4.trans (m3.trans m2)⟩

/-- Shared prefix of `cpiTakeoverLiquidateSigned` before the optional trailing-account loop. -/
theorem takeover_liquidate_prefix
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf s22,
      count.toNat ≤ 16 ∧
      CpiScratchBudget s 1928 buf ∧
      CpiScratchFrame buf s.stackSp s s22 ∧
      MetasReady s22 (buf + 40) (takeoverBaseEntries s accs) ∧
      InfosReady s s22 (buf + 440) (takeoverBaseViews s accs) ∧
      s22.mem (buf + 1840) = IxOp.liquidate ∧
      buf.toNat + 1928 = s.stackSp.toNat ∧
      (do
        if 0 < count then
          appendTrailReadonlyLoop trail ((buf + 40) + 144) ((buf + 440) + 504) 0 count
        writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10
        let seed ← writePvPdaSeeds (buf + 1856) vk bump
        let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
        SolanaM.require (rc == 0) rc) s22 = .ok () t := by
  unfold cpiTakeoverLiquidateSigned at run
  obtain ⟨_, z, req, run⟩ := (bind_ok_iff ..).mp run
  have required := (require_ok_iff ..).mp req
  have bound : count.toNat ≤ 16 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true required.1)
  have same : z = s := required.2
  subst z
  iterate 9
    rw [Percolator.Verify.TypedVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨buf, s1, alloc, run⟩ := (bind_ok_iff ..).mp run
  try dsimp only at run
  obtain ⟨_, s2, w2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, w3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, w4, run⟩ := (bind_ok_iff ..).mp run
  have run' : (writeMetasList (buf + 40) (takeoverBaseEntries s accs) >>= fun _ =>
      writeInfosList (buf + 440) (takeoverBaseViews s accs) >>= fun _ =>
      liquidateCpiTail perc trail buf vk count bump) s4 = .ok () t := by
    simpa only [writeMetasList, writeInfosList, liquidateCpiTail, liquidateCpiFinish,
      takeoverBaseEntries, takeoverBaseViews, List.map_cons, List.map_nil,
      bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using run
  obtain ⟨_, s13, metasRun, run'⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨_, s22, infosRun, tail⟩ := (bind_ok_iff ..).mp run'
  obtain ⟨bg, sc1, bn⟩ := cpi_budget_of_alloc (reserve := 1928) room hi (by decide) alloc
  obtain ⟨sc4, pay4⟩ := stage_liquidate_payload bg sc1 (by decide) w2 w3 w4
  obtain ⟨mReady22, iReady, sc22, pay22⟩ := vault_stage_base (budget := 1928) (infoBase := 440)
    (payOff := 1840) (maxTotal := 9) (k := 9)
    bg sc4 (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews]) (by decide)
    (by decide) (by decide) (by decide) (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact windows k hk)
    metasRun infosRun
  refine ⟨buf, s22, bound, bg, sc22, mReady22, iReady,
    (pay22 (buf + 1840) (Nat.le_refl _)).trans pay4, bn, ?_⟩
  simpa only [liquidateCpiTail, liquidateCpiFinish, u64_add_assoc, UInt64.reduceAdd] using tail

theorem takeover_liquidate_payload_wire_core
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧
      buf.toNat + 1928 = s.stackSp.toNat := by
  obtain ⟨buf, s22, _, bg, sc22, mReady22, iReady, payload22, bn, run⟩ :=
    takeover_liquidate_prefix room hi windows run
  have lengthE : (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))).length =
      9 + count.toNat := by
    simp only [List.length_append, List.length_map, takeoverBaseEntries, List.length_cons,
      List.length_nil, trailLength]
  have lengthV : (takeoverBaseViews s accs ++ trails).length = 9 + count.toNat := by
    simp only [List.length_append, takeoverBaseViews, List.length_map, List.length_cons,
      List.length_nil, trailLength]
  have castLength : UInt64.ofNat (9 + count.toNat) = 9 + count := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  suffices ∃ (v : SvmState), CpiScratchFrame buf s.stackSp s v ∧
      MetasReady v (buf + 40) (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0))) ∧
      InfosReady s v (buf + 440) (takeoverBaseViews s accs ++ trails) ∧
      v.mem (buf + 1840) = IxOp.liquidate ∧ liquidateCpiFinish perc buf vk count bump v = .ok () t by
    obtain ⟨v, scV, mf, ifinal, payV, run⟩ := this
    exact ⟨buf, vault_trail_finish_do (budget := 1928) (infoBase := 440) (payOff := 1840)
      (payLen := 10) (seedOff := 1856) (maxTotal := 25) bg scV mf ifinal (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by rw [lengthE, castLength])
      (by rw [lengthV, castLength]) payV bn run⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd] at trailRun
    obtain ⟨mf, ifinal, scV, payV⟩ := vault_trail_loop (budget := 1928) (infoBase := 440)
      (mOff := 184) (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
      bg sc22 mReady22 iReady (by simp [takeoverBaseEntries]) (by simp [takeoverBaseViews])
      (by decide) trailing (by simpa only [UInt64.reduceToNat, Nat.zero_add] using trailLength)
      rfl rfl (by decide) (by decide) (by decide) trailPath trailRun
    exact ⟨v, scV, mf, ifinal, (payV (buf + 1840) (Nat.le_refl _)).trans payload22, run⟩
  · simp only [positive, ite_false] at run
    have zero : count.toNat = 0 := by
      have bound : count.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    have empty : trails = [] := List.eq_nil_of_length_eq_zero (trailLength.trans zero)
    exact ⟨s22, sc22, by simpa only [empty, List.map_nil, List.append_nil] using mReady22,
      by simpa only [empty, List.append_nil] using iReady, payload22, run⟩

/-- Successful liquidation marshals the base accounts and all sixteen possible trailing accounts. -/
theorem takeover_liquidate_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, sc, _, _⟩ :=
    takeover_liquidate_payload_wire_core room hi windows trailing trailLength trailPath run
  exact ⟨buf, u, wire, ok, sc⟩

/-- A prepared liquidation includes every trailing account in its original-slot binding. -/
theorem takeover_liquidate_original_call_of_wire {ι : Type} {L : OriginalSlotLayout ι}
    {s u t : SvmState} {buf seed count : Ptr} {perc : AccountView}
    {dex mkt victim fee mint dv tok pfl auth : AccountView} {trail : List AccountView}
    (wire : CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, seed, 1⟩ perc ⟨buf + 1840, 10⟩
      ([(dex, 1, 0), (mkt, 1, 0), (victim, 1, 0), (fee, 1, 0), (mint, 0, 0),
        (dv, 1, 0), (tok, 0, 0), (pfl, 1, 0), (auth, 0, 1)] ++
          trail.map (fun a => (a, 0, 0)))
      ([dex, mkt, victim, fee, mint, dv, tok, pfl, auth] ++ trail))
    (baseSlots : ∀ a ∈ [dex, mkt, victim, fee, mint, dv, tok, pfl, auth],
      ∃ i, a = L.slotPtr i)
    (trailSlots : ∀ a ∈ trail, ∃ i, a = L.slotPtr i)
    (ok : SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t)
    (direct : cpiModeOf u ((⟨buf, buf + 440, 9 + count, seed, 1⟩ : CpiCallArgs).inv u) = .direct)
    (bounded : CpiTxReallocBounded L u.cpiHandler) :
    OriginalSlotCall L ⟨buf, buf + 440, 9 + count, seed, 1⟩ u t := by
  apply originalSlot_call_of_wire wire _ ok direct bounded
  intro a member
  rcases List.mem_append.mp member with base | trailing
  · exact baseSlots a base
  · exact trailSlots a trailing

/-- The actual liquidation call binds its base and trailing infos to the entry layout. -/
theorem takeover_liquidate_original_call {ι : Type} {L : OriginalSlotLayout ι}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u t → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      OriginalSlotCall L ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      MemStackOr s u (fun _ => False) ∧ CpiScratchFrame buf s.stackSp s u := by
  obtain ⟨buf, u, wire, ok, scratch⟩ := takeover_liquidate_wire room hi
    (fun k hk => accWindow_of_originalSlot (slots k hk)) trailing trailLength trailPath run
  refine ⟨buf, u, originalSlot_call_of_wire wire ?_ ok (direct _ _ ok)
    (scratch.handler ▸ bounded), stack_frame_of_wire hi wire, scratch⟩
  intro a member
  rcases List.mem_append.mp member with base | extra
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
    exact slots k hk
  · exact trailSlots a extra

/-- The actual fee sweep composes with liquidation and the final counter writes. -/
theorem takeover_liquidate_deposit_counter_capacity {ι : Type} {L : OriginalSlotLayout ι}
    {first : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    (liquidate : OriginalSlotCall L first s0 s1)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (room : 1209 ≤ s2.stackSp.toNat) (hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s2.readU64 (accs + k) = L.slotPtr i)
    (direct : ∀ call u, SignedCpiCallSpec call u s3 → cpiModeOf u (call.inv u) = .direct)
    (bounded : CpiTxReallocBounded L s2.cpiHandler)
    (deposit : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s2 = .ok () s3)
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (before : L.Capacity s0) : L.Capacity t := by
  obtain ⟨_, _, sweep, prep, _⟩ := takeover_deposit_original_call room hi slots direct bounded deposit
  exact takeover_two_cpis_counter_capacity vault liquidate sweep
    ((scratch.trans prep).weaken fun _ hit => hit.elim id id) counter before

/-- Caller-owned vault ledger words survive both original-slot calls and the counter suffix. -/
theorem takeover_two_cpis_counter_ledger_reads {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 t : SvmState} (vault : ι)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (before : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr vault) = progId)
    (span : SpanValid (L.dataPtr vault) PvOff.size)
    (counter : MemStackOr s3 t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    (size : PvOff.size.toNat ≤ L.capacity vault) :
    t.readU32 (L.dataPtr vault + PvOff.magic) = s0.readU32 (L.dataPtr vault + PvOff.magic) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalShares) = s0.readU64 (L.dataPtr vault + PvOff.totalShares) ∧
    t.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) =
      s0.readU64 (L.dataPtr vault + PvOff.withdrawDelaySlots) ∧
    t.readU64 (L.dataPtr vault + PvOff.totalPendingShares) =
      s0.readU64 (L.dataPtr vault + PvOff.totalPendingShares) := by
  have frame := takeover_two_cpis_owned_frame vault env1 env2 call1 call2 scratch before owner
  have dp := L.dataPtr_toNat vault
  have lp := L.lamportsPtr_toNat vault
  have h304 : PvOff.size.toNat = 304 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have data {off width : UInt64} (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
      {x : Ptr} (hit : inSpan (L.dataPtr vault + off) width x) : s3.mem x = s0.mem x := by
    have sub := span.inSpan_sub fit hit
    unfold inSpan OriginalSlotLayout.inWindow OriginalSlotLayout.capacity at *
    change 304 ≤ L.origLen vault + 10240 at size
    exact frame x (by omega) fun hL => by omega
  have read32 := readU32_eq_of_memEqRange (span.field_noWrap (by decide)).2.1
    (fun x hx => data (off := PvOff.magic) (width := 4) (by decide) hx)
  have read64 (off : UInt64) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :
      s3.readU64 (L.dataPtr vault + off) = s0.readU64 (L.dataPtr vault + off) :=
    readU64_eq_of_memEqRange (span.field_noWrap fit).2.1 (fun x hx => data fit hx)
  obtain ⟨magic, total, delay, pending⟩ := takeover_counter_ledger_reads vault span counter
  exact ⟨magic.trans read32, total.trans (read64 _ (by decide)),
    delay.trans (read64 _ (by decide)), pending.trans (read64 _ (by decide))⟩

/-- The thirteen fixed views are retained with their original parse and cursor witnesses. -/
structure TakeoverEntry (input : Ptr) (s : SvmState)
    (vault pfl perc fee victim : AccountView) where
  count : UInt64
  slice : LeanSVM.ByteSlice
  program : Ptr
  (amm dex market mint dexVault token auth feed : AccountView)
  parsed : Input.parseIxOnly input s = .ok (count, vault, slice, program) s
  enough : 13 ≤ count ∧ 9 ≤ slice.len
  cursor0 : AccountView.nextCursor vault s = .ok amm s
  cursor1 : AccountView.nextCursor amm s = .ok dex s
  cursor2 : AccountView.nextCursor dex s = .ok market s
  cursor3 : AccountView.nextCursor market s = .ok victim s
  cursor4 : AccountView.nextCursor victim s = .ok fee s
  cursor5 : AccountView.nextCursor fee s = .ok mint s
  cursor6 : AccountView.nextCursor mint s = .ok dexVault s
  cursor7 : AccountView.nextCursor dexVault s = .ok token s
  cursor8 : AccountView.nextCursor token s = .ok pfl s
  cursor9 : AccountView.nextCursor pfl s = .ok auth s
  cursor10 : AccountView.nextCursor auth s = .ok perc s
  cursor11 : AccountView.nextCursor perc s = .ok feed s
  markers : ∀ a ∈ [vault, amm, dex, market, victim, fee, mint, dexVault, token, pfl, auth, perc, feed],
    s.readU8 a = ABI.nonDupMarker
  owner : readPubkey s vault.ownerPtr = readPubkey s program
  size : s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size
  magic : s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT

/-- Exact stack preparation of the seven-account fee sweep. -/
def takeoverSweepAccounts (dex pfl auth fee mint dexVault token : AccountView) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 dex
  storeU64 accs 8 pfl
  storeU64 accs 16 auth
  storeU64 accs 24 fee
  storeU64 accs 32 mint
  storeU64 accs 40 dexVault
  storeU64 accs 48 token
  pure accs

/-- Sweep preparation preserves account memory and spends precisely its stack allocation budget. -/
theorem takeover_sweep_accounts_stack {dex pfl auth fee mint dexVault token accs : AccountView}
    {s t : SvmState} (room : 56 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : takeoverSweepAccounts dex pfl auth fee mint dexVault token s = .ok accs t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 56 ∧
      ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => t.readU64 (accs + k)) =
        [dex, pfl, auth, fee, mint, dexVault, token] := by
  unfold takeoverSweepAccounts at run
  svm_symexec run
  refine ⟨?_, hstack, ?_⟩
  · svm_frame_close
  · rw [hret]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals svm_pres_close

private abbrev takeoverFinishBody (vault pfl : AccountView) (preFee postFee : UInt64) :
    SolanaM Unit := do
  if (← AccountView.isWritable vault) then
    let gained := if postFee > preFee then postFee - preFee else 0
    storeU64 vault.dataPtr PvOff.totalTakeoverCount
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
    storeU64 vault.dataPtr PvOff.totalTakeoverFees
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
  let postCap ← loadU64 pfl.dataPtr PflOff.capital
  let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
  let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
  let postEq ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded

private theorem takeover_sweep_branch
    {vault pfl perc fee : AccountView} {dex auth mint dexVault token : AccountView}
    {vk : Ptr} {bump : UInt8} {preFee postFee : UInt64} {s2 t : SvmState}
    (run : (do
      if postFee > preFee then
        let gained := postFee - preFee
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 pfl
        storeU64 accs7 16 auth
        storeU64 accs7 24 fee
        storeU64 accs7 32 mint
        storeU64 accs7 40 dexVault
        storeU64 accs7 48 token
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral gained vk bump 1
      takeoverFinishBody vault pfl preFee postFee) s2 = .ok () t) :
    ∃ s3,
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts dex pfl auth fee mint dexVault token s2 = .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      takeoverFinishBody vault pfl preFee postFee s3 = .ok () t := by
  split at run
  · rename_i gained
    have run' : (takeoverSweepAccounts dex pfl auth fee mint dexVault token >>= fun accs7 =>
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 >>=
        fun _ => takeoverFinishBody vault pfl preFee postFee) s2 = .ok () t := by
      simpa only [takeoverSweepAccounts, bind_assoc, pure_bind] using run
    obtain ⟨accs7, u, prep, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run'
    exact ⟨s3, Or.inl ⟨gained, accs7, u, prep, sweep⟩, finish⟩
  · exact ⟨s2, Or.inr ⟨‹_›, rfl⟩, run⟩

/-- Shared phase decomposition including runtime CPI config and market size. -/
theorem takeover_handler_commit_phases_core {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl :=
    ⟨n, ix, progId, ammCtx, dex, mkt, mint, dexVault, tokProg, vaultAuthPda, feedAcc,
      hparse, hreq, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
      hcursor_7, hcursor_8, hcursor_9, hcursor_10, hcursor_11, fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals assumption, hreq_14, hreq_15, hreq_16⟩
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gapHandler, gapLinked⟩ := takeover_spot_config_core (by omega) hi gapRun
  have ⟨gapFrame, gapStack⟩ := takeover_spot_stack (by omega) hi gapRun
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := ⟨by
      have := gapStack.1
      have := hstack.1
      omega, by
      have := gapStack.2
      have := hstack.2
      omega⟩
    first
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok trailStart g₁₀) ∨
          (¬ 0 < n - 13 ∧ trailStart = 0)) := Or.inl ⟨hc, hcursor_12⟩
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok 0 g₁₀) ∨
          (¬ 0 < n - 13 ∧ (0 : Ptr) = 0)) := Or.inr ⟨hc, rfl⟩
    have pointers : ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
        (fun k => g₁₀.readU64 (accs9 + k)) =
        [dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals svm_pres_close
    obtain ⟨_, s1, liquidate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, feeRun, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨s3, sweepBranch, finish⟩ := takeover_sweep_branch run
    refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, _, _, gap, _, _, _,
      postFee, _, s1, s2, s3, entry, rfl, prefixStack, trailing, pointers,
      by svm_frame_close, ?_, ?_, by assumption, liquidate, feeRun, sweepBranch, finish⟩
    · simp only [*]
      exact gapHandler
    · simp only [*]
      exact gapLinked

/-- A successful handler reaches liquidation after an account-memory-preserving prefix. -/
theorem takeover_handler_liquidate_prefix {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (perc : AccountView) (accs qty vk : Ptr) (bump : UInt8)
      (trail : AccountView) (count : UInt64) (u v : SvmState),
      MemStackOr s u (fun _ => False) ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count u = .ok () v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s0, s1, _, _, _, _, _, _, _, mem, _, _, _,
    liq, _⟩ := takeover_handler_commit_phases_core room hi run
  exact ⟨_, _, _, _, _, _, _, s0, s1, mem, liq⟩

/-- Successful takeover execution separates both CPI phases from the counter suffix. -/
theorem takeover_handler_execution_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  obtain ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, _, _, _, h6, h7, h8, h9⟩ :=
    takeover_handler_commit_phases_core room hi run
  exact ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The realized-fee check changes only stack scratch and spends at most eight bytes. -/
theorem takeover_fee_check_stack {fee : AccountView} {victim mid gap preFee preRaw postFee : Ptr}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvCheckTakeoverFee fee victim mid gap preFee preRaw s = .ok postFee t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers at run
  svm_symexec run
  refine ⟨?_, hstack.mono (by decide)⟩
  svm_frame_close

/-- Reverting the compiled takeover handler rolls back its CPI and counter effects. -/
theorem vault_compiled_takeover_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {error : UInt64} {post : SvmState}
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId handleVaultTakeoverLiquidate metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  rw [run]
  exact inv

/-- Dispatch composition, with the successful takeover refinement stated explicitly. -/
theorem vault_compiled_nonliquidity_preserves_of_takeover {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (takeover : ∀ t, handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t))
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 9)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  by_cases op4 : byteArrayRead ix 0 = 4
  · have nonempty : 0 < ix.size := by omega
    have parsed :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, op4] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error post => exact inv
    | ok result t =>
      cases result
      exact takeover t (vault_dispatch_takeover_run parsed read run)
  · exact vault_compiled_nontrading_preserves bounds env (Or.inr ⟨opcode.1, opcode.2.1, op4, opcode.2.2⟩) inv

end Percolator.Verify.TypedShareLedgerVaultTakeover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTakeover."
