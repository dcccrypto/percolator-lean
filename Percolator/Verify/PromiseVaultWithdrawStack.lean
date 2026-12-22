import Percolator.Verify.PromiseCompanionFootprints
import LeanSVM.Verify.TxCpiFrameAuto

/-!
# Vault `Withdraw` stack budget

`stackAlloc` never fails in the model, so every `mulDiv64` value fact needs `8 ≤ stackSp`. This file bounds the stack
the vault withdraw path uses ahead of its payout division via `TxCpiFrameAuto.ActFrame` (`Uses k m` specializes
`ActFrame` to an empty write footprint: `m` lowers `stackSp` by at most `k`, keeps memory at or above the entry
`stackSp`, and preserves CPI/privilege configuration). `withdraw_room` turns one entry premise on `stackSp` into
the room the payout division needs.
-/

namespace Percolator.Verify.PromiseVaultWithdrawStack

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto
open Percolator Percolator.PercolatorVault

/-- With `k` bytes of room, `m` lowers `stackSp` by at most `k`, keeps memory at or above entry `stackSp`,
    and preserves CPI/privilege config (`TxCpiFrameAuto.ActFrame` with empty write footprint). -/
abbrev Uses {α : Type} (k : Nat) (m : SolanaM α) : Prop := ActFrame (fun _ => False) k m

private theorem subNat (a b : UInt64) (k : Nat) (hk : b.toNat = k) (le : k ≤ a.toNat) : (a - b).toNat = a.toNat - k :=
  hk ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hk ▸ le))

local macro "uses_step" : tactic => `(tactic| with_reducible first
  | exact ActFrame.pureOp _ | exact PromiseCompanionFootprints.act_mulDiv
  | exact PromiseCompanionFootprints.act_mulDivCeil
  | apply ActFrame.bind | apply ActFrame.ite | apply ActFrame.dite | intro _ | dsimp only | split)

private theorem legUses (lp key cur : UInt64) (mode : UInt8) (m rem : UInt64) :
    Uses 24 (verifyLegMarketEntryKLoop m lp key cur rem mode) := by
  induction m, rem using verifyLegMarketEntryKLoop.induct with
  | case1 m rem _ ih =>
    rw [verifyLegMarketEntryKLoop]
    unfold pvComputeMarginWithAdlFloor
    apply ActFrame.start
    repeat' with_reducible first | exact ih _ | uses_step
    omega
  | case2 m rem h =>
    rw [verifyLegMarketEntryKLoop, dite_eq_right h]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)

private theorem scanUses (f mCtx cur : UInt64) (mode : UInt8) (idx acc : UInt64) :
    Uses (24 * (8 - idx.toNat)) (scanPvPflPosPnlLoop f mCtx cur idx acc mode) := by
  induction idx, acc using scanPvPflPosPnlLoop.induct f with
  | case1 idx acc lt ih ih' =>
    have lt8 : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
    have next : (idx + 1).toNat = idx.toNat + 1 :=
      (UInt64.toNat_add idx 1).trans (Nat.mod_eq_of_lt (show idx.toNat + 1 < 2 ^ 64 by omega))
    rw [scanPvPflPosPnlLoop]
    apply ActFrame.start
    repeat' with_reducible first | exact ih _ | exact ih' | exact legUses _ _ _ _ _ _ | uses_step
    omega
  | case2 idx acc h =>
    rw [scanPvPflPosPnlLoop, dite_eq_right h]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)

/-- `loadFreshPvNav` scans `8` legs, and each leg check runs at most three ceiling divisions. -/
theorem navUses (v : Ptr) (pfl perc : AccountView) (mCtx : Ptr) (cur : UInt64) (mode : UInt8) :
    Uses 192 (loadFreshPvNav v pfl perc mCtx cur mode) := by
  unfold loadFreshPvNav
  apply ActFrame.start
  repeat' with_reducible first | exact scanUses _ _ _ _ _ _ | uses_step
  decide

private theorem feedPure (feed : AccountView) (k o f : Ptr) (ty : UInt8) (pin stale : Bool) (age cur ts : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed k o f ty pin stale age cur ts) := by
  unfold OracleAdapter.parseOracleFeed OracleAdapter.scaleU64ToE6Ceil OracleAdapter.scaleU128ToE6
    OracleAdapter.divU128By64Ceil OracleAdapter.scaleU64ToE6 OracleAdapter.divU128By64
  dsimp only
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | intro _ | split

private theorem pairUses (v amm : Ptr) (perc mkt feed : AccountView) (cur ts : UInt64) (w : Bool) :
    Uses 8 (pvDepositPairAligned v amm perc mkt feed cur ts w) := by
  unfold pvDepositPairAligned
  apply ActFrame.start
  repeat' with_reducible first
    | exact ActFrame.of_pureM (TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop _ _ _ _)
    | exact ActFrame.of_pureM (feedPure _ _ _ _ _ _ _ _ _ _) | uses_step
  omega

private theorem pairsUses (v amm : Ptr) (perc : AccountView) (cur ts : UInt64) (w : Bool) (mc fc rem : UInt64) :
    Uses (8 * rem.toNat) (pvDepositPairsLoop v amm perc mc fc rem cur ts w) := by
  induction mc, fc, rem using pvDepositPairsLoop.induct with
  | case1 mc fc rem pos ih =>
    have pos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp pos
    have prev := subNat rem 1 1 rfl pos'
    rw [pvDepositPairsLoop]
    apply ActFrame.start
    repeat' with_reducible first | exact ih _ _ | exact pairUses _ _ _ _ _ _ _ _ | uses_step
    omega
  | case2 mc fc rem h =>
    rw [pvDepositPairsLoop, dite_eq_right h]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)

private theorem skipPure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  induction cur, rem using pvSkipAccounts.induct with
  | case1 cur rem pos ih =>
    rw [pvSkipAccounts, dite_eq_left pos]
    exact PureM.bind (PureM.nextCursor _) ih
  | case2 cur rem h =>
    rw [pvSkipAccounts, dite_eq_right h]
    exact PureM.pure _

/-- The live-spot check costs one clock frame plus one division per trailing market, `mCtx[16]` of them. -/
theorem spotCheck_sp {v mCtx : Ptr} {pfl perc : AccountView} {w : Bool} {s t : SvmState}
    (run : pvCheckDepositSpotAligned v pfl perc mCtx w s = .ok () t)
    (room : 40 + 8 * (s.readU64 (mCtx + 16)).toNat ≤ s.stackSp.toNat) :
    s.stackSp.toNat ≤ t.stackSp.toNat + (40 + 8 * (s.readU64 (mCtx + 16)).toNat) := by
  unfold pvCheckDepositSpotAligned OracleAdapter.getClockSlotAndTs at run
  replace run := SvmPeel.bind_loadU64_ok run
  rcases (do_ite_ok_iff ..).mp run with ⟨-, run⟩ | ⟨-, run⟩
  · dsimp only at run
    replace run := SvmPeel.bind_loadU64_ok run
    replace run := SvmPeel.bind_loadU64_ok run
    have key {m : SolanaM Unit} (u : Uses (40 + 8 * (s.readU64 (mCtx + 16)).toNat) m) (r : m s = .ok () t) :=
      (u s () t room r).stack.1
    have hClock : Uses 40 (stackAlloc 40 >>= fun buf => sysGetClock buf >>= fun rc =>
        SolanaM.require (rc == 0) Err.invalidAccountData >>= fun _ =>
        loadU64 buf 0 >>= fun sl => loadU64 buf 32 >>= fun ts => pure (sl, ts)) :=
      ActFrame.clockWrap fun _ _ => PureM.bind PureOp.pureM fun _ => PureM.bind PureOp.pureM fun _ =>
        PureM.bind PureOp.pureM fun _ => PureOp.pureM
    have sp := key ?_ run
    · omega
    apply ActFrame.start
    repeat' with_reducible first
      | exact ActFrame.of_pureM (skipPure _ _) | exact hClock
      | exact pairsUses _ _ _ _ _ _ _ _ _ | uses_step
    omega
  · cases ((pure_ok_iff ..).mp run).2
    omega

private theorem mktCount_le {v : Ptr} {pfl : AccountView} {n k : UInt64} {s t : SvmState} (hn : 11 ≤ n)
    (run : pvDepositMktCount v pfl (n - 1) s = .ok k t) : k.toNat + 11 ≤ n.toNat := by
  have hn' : 11 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hn
  have one := subNat n 1 1 rfl (by omega)
  unfold pvDepositMktCount at run
  svm_peel_ext_all run
  rcases (do_ite_ok_iff ..).mp run with ⟨-, run⟩ | ⟨-, run⟩
  · cases ((pure_ok_iff ..).mp run).1
    have := subNat (n - 1) 10 10 rfl (by omega)
    omega
  · obtain ⟨hr, run⟩ := SvmPeel.bind_require_ok run
    cases ((pure_ok_iff ..).mp run).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have h13 : 13 ≤ (n - 1).toNat := UInt64.le_iff_toNat_le.mp hr.1
    have := subNat (n - 1) 11 11 rfl (by omega)
    have sh := UInt64.toNat_shiftRight (n - 1 - 11) 1
    have := Nat.shiftRight_le (n - 1 - 11).toNat ((1 : UInt64).toNat % 64)
    omega

/-- **Stack room at the payout division of vault `Withdraw`.** From the entry state `s`, the handler's own steps up
    to `priceIn` lower `stackSp` by at most `208 + 8 * n` bytes, leaving room for both divisions: the clock
    frame (`40`), the market-context frame (`24`), `loadFreshPvNav` (`192`) and the live-spot check
    (`40 + 8 * nMk`, `nMk + 11 ≤ n`). `n` is the account count the handler read at `input`. -/
theorem withdraw_room {input v mCtx a b prog : Ptr} {vault pfl perc : AccountView} {ix : LeanSVM.ByteSlice}
    {n slot nMk : UInt64} {r : UInt64 × UInt64} {s c navIn spotIn priceIn : SvmState}
    (hSp : 304 + 8 * (s.readU64 input).toNat ≤ s.stackSp.toNat)
    (hp : parseIxOnly input s = .ok (n, vault, ix, prog) s) (hn : 11 ≤ n)
    (hClock : PercolatorVault.getClockSlot s = .ok slot c)
    (hMk : pvDepositMktCount v pfl (n - 1) c = .ok nMk c)
    (hCtx : (do let m ← stackAlloc 24
                storeU64 m 0 a
                storeU64 m 8 b
                storeU64 m 16 nMk
                pure m) c = .ok mCtx navIn)
    (hNav : loadFreshPvNav v pfl perc mCtx slot 0 navIn = .ok r spotIn)
    (hSpot : pvCheckDepositSpotAligned v pfl perc mCtx true spotIn = .ok () priceIn) :
    16 ≤ priceIn.stackSp.toNat := by
  have hN : n = s.readU64 input := by
    unfold parseIxOnly numAccounts at hp
    replace hp := SvmPeel.bind_rawLoadU64_ok hp
    svm_peel_ext_all hp
    exact (Prod.mk.inj ((pure_ok_iff ..).mp hp).1).1
  subst hN
  have le := mktCount_le hn hMk
  have clock : Uses 40 PercolatorVault.getClockSlot := by
    unfold PercolatorVault.getClockSlot
    simpa only [bind_assoc] using ActFrame.clockWrap fun _ _ => PureM.bind PureOp.pureM fun _ => PureOp.pureM
  have c1 := (clock s slot c (by omega) hClock).stack.1
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, pure_ok_iff] at hCtx
  obtain ⟨m, _, ⟨em, rfl⟩, _, _, rfl, _, _, rfl, _, navIn, e3, rfl, rfl⟩ := hCtx
  have rd : navIn.readU64 (mCtx + 16) = nMk := e3 ▸ SvmState.readU64_writeU64_same _ _ _
  have sp3 : navIn.stackSp.toNat = mCtx.toNat := e3 ▸ rfl
  clear e3
  have lt := c.stackSp.toNat_lt
  have sub : mCtx.toNat = c.stackSp.toNat - 24 := em ▸ subNat _ _ 24 rfl (by omega)
  have at16 : (mCtx + 16).toNat = mCtx.toNat + 16 :=
    (UInt64.toNat_add mCtx 16).trans (Nat.mod_eq_of_lt (show mCtx.toNat + 16 < 2 ^ 64 by omega))
  have nP := navUses v pfl perc mCtx slot 0 navIn r spotIn (by omega) hNav
  have n1 := nP.stack.1
  have rd' : spotIn.readU64 (mCtx + 16) = nMk :=
    rd ▸ readU64_eq_of_mem_agree (by omega) fun x hx => nP.mem_out (fun f => f) (Nat.le_trans (by omega) hx.1)
  subst rd'
  have spot := spotCheck_sp hSpot (by omega)
  omega

/-- The pre-pricing clock, market-context setup, and `loadFreshPvNav` scan only touch stack memory
    strictly below `s.stackSp`, leaving every address `≥ s.stackSp` (including all serialized account
    buffers when `s.stackSp ≤ STACK_MEM_HI ≤ ACC_MEM_LO`) untouched. -/
theorem withdraw_nav_mem_above {v mCtx a b : Ptr} {pfl perc : AccountView}
    {slot nMk : UInt64} {r : UInt64 × UInt64} {s c navIn spotIn : SvmState}
    (hSp : 256 ≤ s.stackSp.toNat)
    (hClock : PercolatorVault.getClockSlot s = .ok slot c)
    (hCtx : (do let m ← stackAlloc 24
                storeU64 m 0 a
                storeU64 m 8 b
                storeU64 m 16 nMk
                pure m) c = .ok mCtx navIn)
    (hNav : loadFreshPvNav v pfl perc mCtx slot 0 navIn = .ok r spotIn) :
    ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → spotIn.mem x = s.mem x := by
  have clock : Uses 40 PercolatorVault.getClockSlot := by
    unfold PercolatorVault.getClockSlot
    simpa only [bind_assoc] using ActFrame.clockWrap fun _ _ => PureM.bind PureOp.pureM fun _ => PureOp.pureM
  have cP := clock s slot c (by omega) hClock
  have c1 := cP.stack.1
  have c2 := cP.stack.2
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, pure_ok_iff] at hCtx
  obtain ⟨m, _, ⟨em, rfl⟩, _, _, rfl, _, _, rfl, _, navIn, e3, rfl, rfl⟩ := hCtx
  have sp3 : navIn.stackSp.toNat = mCtx.toNat := e3 ▸ rfl
  have sub : mCtx.toNat = c.stackSp.toNat - 24 := em ▸ subNat _ _ 24 rfl (by omega)
  have nP := navUses v pfl perc mCtx slot 0 navIn r spotIn (by omega) hNav
  intro x hx
  have h1 : spotIn.mem x = navIn.mem x := nP.mem_out (fun f => f) (by omega)
  have h2 : navIn.mem x = c.mem x := by
    rw [e3]
    have hStep (st : SvmState) (off val : UInt64) (ho : off.toNat ≤ 16) :
        (st.writeU64 (mCtx + off) val).mem x = st.mem x := by
      have hAdd : (mCtx + off).toNat = mCtx.toNat + off.toNat := by
        rw [u64_add_toNat_noWrap]
        have := c.stackSp.toNat_lt
        omega
      have hFit : (mCtx + off).toNat + 8 ≤ 2 ^ 64 := by
        have := c.stackSp.toNat_lt
        omega
      have hNot : ¬SymExec.WSpan (mCtx + off) 8 x := by
        intro hw
        unfold SymExec.WSpan at hw
        have := x.toNat_lt
        omega
      exact SymExec.mem_writeU64_of_not_wspan _ _ hNot
    rw [hStep _ 16 nMk (by decide), hStep _ 8 b (by decide), hStep _ 0 a (by decide)]
  exact h1.trans (h2.trans (cP.mem_out (fun f => f) hx))

end Percolator.Verify.PromiseVaultWithdrawStack

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultWithdrawStack."
