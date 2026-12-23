/-
  Percolator.Verify.PromiseCoreKernelFootprints
  Write-footprint layer for the Core program: kernels, trade kernels and the prep loop of `TradeWithMatcher`.
  The `PromiseCoreWaveHandlers*` step proofs use these bounds to place each kernel's writes inside the data of
  the accounts it was handed.
  PROVED here, each from a successful run and the stack room written in its statement:
  * Kernels. Every settlement kernel of `Percolator.Core.Kernels` used by a handler, `tradeCore` (modes 0, 1, 2,
    3) and the netted `tradeNettedCore` preserve all memory at or above the caller's stack pointer outside an
    explicit wall (`SymFrame W s t`) and lower the stack pointer by at most the stated budget
    (`StackStep s t n`). The market part of a wall is `SolventW` or `BankruptW` (also `buffer` and
    `cumBadDebtPaid`). Both stay inside `AcctB` (the `status` byte and offsets 176 and up) and outside the four
    oracle fields. The `Dex` record (136 bytes) and a portfolio record (976 bytes) are bounded as whole records.
  * Prep loop. `prep_mkt`: `prepOffersLoopDsl` writes only between `req + 32` and `arr + 64`, keeps the CPI
    handler and every `arr[j]`, `j < i`, returns the cursor of account `6 + k`, and leaves every `arr[j]`,
    `i ≤ j < k`, holding the cursor of account `6 + j`, a non-duplicate, writable account owned by the key at
    `pidPtr`, of `Market` size and with the market magic (`EntM`).
  The walls are UPPER BOUNDS on the written bytes (offset intervals relative to the record base), not the exact
  field list: inside `AcctB` they still allow fields such as `rewardRecipient` that no kernel writes. A kernel
  wall is a union over the kernel's pointer arguments, so it bounds the market by `M` only under POINTER
  SEPARATION (no `Dex` or portfolio record overlapping the `Market`). On a raw state with overlapping pointers
  the `Dex` or portfolio component (and the independent `lp` span in `settleFirewallLoss_foot`, or arbitrary
  offsets passed to `closeSingleLegSide_foot`) can alias market bytes.
  Every bound is a `SymFrame`: bytes BELOW the entry stack pointer (callee scratch) are not constrained.
  ASSUMED: the stack room and layout facts in each statement (the buffer order, `ValidSerializedInput`).
  NOT proved here: anything about the values written, no commit lift, and no handler or `Core.dispatch`
  statement. The market-field frame of `Core.dispatch` (#139, #178 / #182) is `core_dispatch_market_fields_kept`
  in `PromiseCoreWaveHandlersLiq`, derived from the typed step proofs and not from these walls.
-/
import Percolator.Verify.AbstractTradeAndLiqSpecs
import LeanSVM.Verify.TxCpiFrameAuto

namespace Percolator.Verify.PromiseCoreKernelFootprints

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto (ActFrame)
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Impl (checkDistinctMarketIdDsl prepOffersLoopDsl)

/-! ### Walls -/

export LeanSVM.Verify.TxCpiFrameAuto (Rec)
/-- `x` is one of the four frozen oracle fields `markPrice`, `lastOracleSlot`, `kLong`, `kShort` of `m`. -/
@[irreducible] def OracleB (m x : Ptr) : Prop :=
  (80 ≤ (x - m).toNat ∧ (x - m).toNat < 96) ∨ (256 ≤ (x - m).toNat ∧ (x - m).toNat < 272)
/-- `x` is the `status` byte or lies at or after `realizedPool`: the mutable accounting region of `m`. The
    magic, market id, `dex` key, oracle authority and every risk parameter (offsets 5..176) lie outside. -/
@[irreducible] def AcctB (m x : Ptr) : Prop := (x - m).toNat = 4 ∨ 176 ≤ (x - m).toNat
/-- Market bytes a solvent kernel path may write: accounting bytes below `cumBadDebtPaid`, never an oracle
    field or `buffer`. -/
@[irreducible] def SolventW (m x : Ptr) : Prop :=
  AcctB m x ∧ (x - m).toNat < 456 ∧ ¬ OracleB m x ∧ ¬ (400 ≤ (x - m).toNat ∧ (x - m).toNat < 408)
/-- Solvent bytes plus `buffer` and `cumBadDebtPaid` (the bankruptcy write-off). -/
@[irreducible] def BankruptW (m x : Ptr) : Prop := AcctB m x ∧ (x - m).toNat < 464 ∧ ¬ OracleB m x
/-- Wall of a kernel on `(dex, market)`: the whole `Dex` record and the market bytes `M`. The wall is a union,
    so it bounds the market by `M` only where the `Dex` record at `d` does not overlap the record at `m`. -/
@[irreducible] def DMW (M : Ptr → Ptr → Prop) (d m x : Ptr) : Prop := Rec d 136 x ∨ M m x
/-- Wall of a kernel on `(dex, market, portfolio)`: `DMW` plus the whole 976-byte portfolio. -/
@[irreducible] def CoreW (M : Ptr → Ptr → Prop) (d m p x : Ptr) : Prop := Rec d 136 x ∨ M m x ∨ Rec p 976 x
/-- Wall of a bilateral kernel: `CoreW` on both portfolios. As for `DMW`, the market bound `M` is exact only
    under pointer separation of the four records, which the serialized dispatch lift guarantees. -/
@[irreducible] def TradeW (M : Ptr → Ptr → Prop) (d m p q x : Ptr) : Prop :=
  Rec d 136 x ∨ M m x ∨ Rec p 976 x ∨ Rec q 976 x

/-- A field write at `m + c` in offset form. -/
theorem wspan_off {m c x : Ptr} {k : Nat} (le : c.toNat + k ≤ 2 ^ 64) :
    WSpan (m + c) k x ↔ c.toNat ≤ (x - m).toNat ∧ (x - m).toNat < c.toNat + k := by
  have := m.toNat_lt
  simp only [WSpan, UInt64.toNat_add, UInt64.toNat_sub]
  omega
/-- A field write in leg slot `i < 8`, as an offset into the 976-byte portfolio record. -/
theorem wspan_leg {p i c x : Ptr} {k : Nat} (hi : i < MAX_LEGS) (le : c.toNat + k ≤ 104) :
    WSpan (legPtrAt p i + c) k x ↔ i.toNat < 8 ∧ 144 + 104 * i.toNat + c.toNat ≤ (x - p).toNat ∧
      (x - p).toNat < 144 + 104 * i.toNat + c.toNat + k := by
  have e : legPtrAt p i + c = p + (PortfolioHeader.size + i * Leg.size + c) := by
    simp only [legPtrAt, slotAddr, UInt64.add_assoc]
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have n : (PortfolioHeader.size + i * Leg.size + c).toNat = 144 + 104 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg]
    omega
  rw [e, wspan_off (by omega), n]
  omega
/-- A zero-offset write into a field span is a write at the field offset. -/
theorem add_add_zero (m c : UInt64) : m + c + 0 = m + c := UInt64.add_zero _

/-- Place a footprint inside a wall: goal `∀ x, W x → V x` (or `→ x.toNat < sp ∨ V x`). Every written span
    becomes an offset interval and `omega` places it. `extra` adds rewrite lemmas for stack buffers. -/
macro "foot_sub" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro x hx
  have := x.toNat_lt
  first
    | exact hx.elim
    | (set_option linter.unusedSimpArgs false in
       try simp (disch := first | assumption | decide) only [↓add_add_zero, ↓wspan_leg, wspan_off,
         UInt64.toNat_ofNat] at hx ⊢
       set_option linter.unusedSimpArgs false in
       simp only [TradeW, CoreW, DMW, BankruptW, SolventW, OracleB, AcctB, TxCpiFrameAuto.Rec.iff_sub,
         Bool.cond_true, Bool.cond_false, $extra,*] at hx ⊢
       omega)))

/-- Close `SymFrame W s t ∧ StackStep s t n` from the engine's accumulated frame and stack step. -/
macro "foot_done" : tactic => `(tactic| first
  | exact ⟨SymFrame.weaken (by assumption) (by foot_sub []),
      Percolator.Verify.KernelSpecs.stackStep_mono (by assumption) (by decide)⟩
  | exact (show _ = _ from by assumption) ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩)

/-- The standard footprint proof: unfold the kernel in `h`, run the engine with the callee footprints `ls`, and
    close every path with `foot_done`. -/
macro "foot_run " h:ident " unfolding " ks:ident+ " using " "[" ls:term,* "]" : tactic => `(tactic| (
  unfold $ks* at $h:ident
  svm_symexec +split $h:ident using [$ls,*]
  all_goals foot_done))

/-- Hide the `u64::MAX` literal of the saturating kernels from the engine's evaluator. -/
macro "hide_top " h:ident : tactic => `(tactic| (
  obtain ⟨top, e⟩ : ∃ top : UInt64, top = 0xFFFFFFFFFFFFFFFF := ⟨_, rfl⟩
  rw [← e] at $h:ident
  clear e))

instance (p : Ptr) : PureOp (pubkeyIsZero p) := ⟨PeelFrameAuto.pureM_pubkeyIsZero p⟩
instance (p mid idx : UInt64) : PureOp (findLegLoop p mid idx) :=
  ⟨fun s r t h => (Specs.findLegLoop_spec p mid idx r s t h).1⟩
instance (p idx : UInt64) : PureOp (findEmptySlotLoop p idx) :=
  ⟨fun s r t h => (Specs.findEmptySlotLoop_spec p idx r s t h).1⟩

/-! ### Read-only arithmetic kernels: no account byte written, bounded stack use -/
theorem mulDiv64Sat_foot {a b c r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Sat a b c s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold mulDiv64Sat at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done
theorem mulDiv64CeilSat_foot {a b c r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64CeilSat a b c s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  unfold mulDiv64CeilSat at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done
theorem deriveAdlU64_foot {oi rb r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : deriveAdlU64 oi rb s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  foot_run h unfolding deriveAdlU64 using []
theorem computeMarginWithAdlFloor_foot {e oi rw mk bps fl r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : computeMarginWithAdlFloor e oi rw mk bps fl s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  foot_run h unfolding computeMarginWithAdlFloor using [computeMarginReq]

/-! ### Settlement kernels
  Each wall below is a union over the kernel's pointer arguments. It preserves a market field outside `M` only
  when the `Dex` and portfolio records do not overlap the `Market` (pointer separation). -/
theorem creditMarketFromLoser_foot {d m c : UInt64} {s t : SvmState}
    (h : creditMarketFromLoser d m c s = .ok () t) : SymFrame (DMW SolventW d m) s t ∧ StackStep s t 0 := by
  foot_run h unfolding creditMarketFromLoser using []

theorem writeOffShortfall_foot {d m sf r : UInt64} {ab : Bool} {s t : SvmState}
    (h : writeOffShortfall d m sf ab s = .ok r t) :
    SymFrame (DMW (bif ab then BankruptW else SolventW) d m) s t ∧ StackStep s t 0 := by
  unfold writeOffShortfall at h
  cases ab
  all_goals svm_symexec +split h using [creditMarketFromLoser_foot]
  all_goals first | cases hfail | foot_done

theorem creditSatGain_foot {m pos g r : UInt64} {s t : SvmState} (h : creditSatGain m pos g s = .ok r t) :
    SymFrame (SolventW m) s t ∧ StackStep s t 0 := by
  unfold creditSatGain satAddGain at h
  hide_top h
  svm_symexec +split h
  all_goals foot_done

theorem realizeFrontedPnl_foot {d m p pos rp tp av r : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pos rp tp av s = .ok r t) :
    SymFrame (CoreW SolventW d m p) s t ∧ StackStep s t 0 := by
  foot_run h unfolding realizeFrontedPnl using []

theorem realizeWinnerPnl_foot {d m p pos r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : realizeWinnerPnl d m p pos s = .ok r t) : SymFrame (CoreW SolventW d m p) s t ∧ StackStep s t 8 := by
  foot_run h unfolding realizeWinnerPnl using [realizeFrontedPnl_foot]

theorem effQty_foot {act : Bool} {rb oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : activeEffQty act rb oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  foot_run h unfolding activeEffQty effQtyCeil using []

theorem syncLegMargins_foot {m p i cur : UInt64} {s t : SvmState} (hi : i < MAX_LEGS) (hr : 64 ≤ s.stackSp.toNat)
    (h : syncLegMargins m p i cur s = .ok () t) : SymFrame (Rec p 976) s t ∧ StackStep s t 64 := by
  foot_run h unfolding syncLegMargins using [effQty_foot, computeMarginWithAdlFloor_foot]

theorem settleFirewallLoss_foot {d m p lp pos loss : UInt64} {ab : Bool} {r : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pos loss ab s = .ok r t) :
    SymFrame (fun x => CoreW (bif ab then BankruptW else SolventW) d m p x ∨ WSpan (lp + Leg.lockedMmOff) 8 x) s t ∧
      StackStep s t 0 := by
  unfold settleFirewallLoss at h
  cases ab
  all_goals svm_symexec +split h using [@writeOffShortfall_foot, creditMarketFromLoser_foot]
  all_goals foot_done

theorem settleAndRefreshLeg_foot {d m p i cur r : UInt64} {ab : Bool} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 96 ≤ s.stackSp.toNat) (h : settleAndRefreshLeg d m p i cur ab s = .ok r t) :
    SymFrame (CoreW (bif ab then BankruptW else SolventW) d m p) s t ∧ StackStep s t 96 := by
  unfold settleAndRefreshLeg at h
  cases ab
  all_goals svm_symexec +split h using [mulDiv64Sat_foot, mulDiv64CeilSat_foot, creditSatGain_foot,
    settleFirewallLoss_foot, realizeWinnerPnl_foot, syncLegMargins_foot]
  all_goals foot_done

theorem getClockSlot_foot {r : UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 :=
  have p := ActFrame.clockWrap (W := fun _ => False)
    (fun _ _ => PureM.bind PureOp.pureM fun _ => PureOp.pureM) s r t hr (by
      unfold getClockSlot at h
      simpa only [bind_assoc] using h)
  ⟨p.toSymFrame, p.stack⟩

theorem findOrAllocLegSlot_foot {p key mid r : UInt64} {s t : SvmState}
    (h : findOrAllocLegSlot p key mid s = .ok r t) :
    r < MAX_LEGS ∧ SymFrame (Rec p 976) s t ∧ StackStep s t 0 := by
  unfold findOrAllocLegSlot at h
  svm_symexec +split h
  all_goals refine ⟨by first | exact hret ▸ hc | exact hret ▸ hreq, ?_⟩
  all_goals foot_done

theorem freeLegIfEmpty_foot {p i : UInt64} {s t : SvmState} (hi : i < MAX_LEGS)
    (h : freeLegIfEmpty p i s = .ok () t) : SymFrame (Rec p 976) s t ∧ StackStep s t 0 := by
  unfold freeLegIfEmpty at h
  rw [Specs.zeroWordsLoop_eq _ _ _ _ rfl, show Leg.size >>> 3 = 13 from rfl] at h
  svm_symexec +split h
  all_goals foot_done

theorem closeSingleLegSide_foot {m oi rw adl rb : UInt64} {wd : Bool} {s t : SvmState} (hr : 24 ≤ s.stackSp.toNat)
    (h : closeSingleLegSide m oi rw adl rb wd s = .ok () t) :
    SymFrame (fun x => WSpan (m + oi) 8 x ∨ WSpan (m + rw) 8 x ∨ WSpan (m + adl) 8 x) s t ∧ StackStep s t 24 := by
  unfold closeSingleLegSide at h
  svm_symexec +split h using [legCloseCap, deriveAdlU64_foot]
  all_goals exact ⟨hframe.weaken fun x hx => by grind, KernelSpecs.stackStep_mono hstack (by decide)⟩

/-! ### Trade kernels -/
theorem applyExecSpread_foot {m p q qty px : UInt64} {c : Bool} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : applyExecSpread m p q qty px c s = .ok () t) :
    SymFrame (fun x => Rec p 976 x ∨ Rec q 976 x) s t ∧ StackStep s t 16 := by
  foot_run h unfolding applyExecSpread using []

theorem creditTradeFee_foot {d m fee : UInt64} {s t : SvmState} (h : creditTradeFee d m fee s = .ok () t) :
    SymFrame (DMW SolventW d m) s t ∧ StackStep s t 0 := by
  foot_run h unfolding creditTradeFee using []

theorem updatePremiumEwma_foot {m qty px mk oi : UInt64} {s t : SvmState}
    (h : updatePremiumEwma m qty px mk oi s = .ok () t) : SymFrame (SolventW m) s t ∧ StackStep s t 0 := by
  foot_run h unfolding updatePremiumEwma using []

theorem creditLegRaw_foot {m p i add cur : UInt64} {sd : UInt8} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 64 ≤ s.stackSp.toNat) (h : creditLegRaw m p i sd add cur s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  foot_run h unfolding creditLegRaw using [syncLegMargins_foot]

theorem debitLegRaw_foot {m p i sub cur : UInt64} {s t : SvmState} (hi : i < MAX_LEGS)
    (hr : 64 ≤ s.stackSp.toNat) (h : debitLegRaw m p i sub cur s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x) s t ∧ StackStep s t 64 := by
  foot_run h unfolding debitLegRaw using [syncLegMargins_foot]

theorem legCloseCap_foot {rb oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : legCloseCap rb oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  foot_run h unfolding legCloseCap using []
theorem postAdlRawAddU64_foot {q oi rw r : UInt64} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : postAdlRawAddU64 q oi rw s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  foot_run h unfolding postAdlRawAddU64 using []
theorem sideCapAndRedU64_foot {oi rm rl q r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : sideCapAndRedU64 oi rm rl q s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  foot_run h unfolding sideCapAndRedU64 using [proportionalRawRedU64]
theorem computeMarginReq_foot {e mk bps r : UInt64} {s t : SvmState} (hr : 16 ≤ s.stackSp.toNat)
    (h : computeMarginReq e mk bps s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 16 := by
  foot_run h unfolding computeMarginReq using []
theorem legCloseCapU64_foot {m p mid r : UInt64} {sd : UInt8} {s t : SvmState} (hr : 8 ≤ s.stackSp.toNat)
    (h : legCloseCapU64 m p mid sd s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  foot_run h unfolding legCloseCapU64 using []

theorem bilateralReduceCore_foot {m p q i j qty rl rs cur : UInt64} {rq : Bool} {s t : SvmState}
    (hi : i < MAX_LEGS) (hj : j < MAX_LEGS) (hr : 160 ≤ s.stackSp.toNat)
    (h : bilateralReduceCore m p q i j qty rl rs cur rq s = .ok () t) :
    SymFrame (fun x => SolventW m x ∨ Rec p 976 x ∨ Rec q 976 x) s t ∧ StackStep s t 160 := by
  foot_run h unfolding bilateralReduceCore using [deriveAdlU64_foot, legCloseCap_foot, debitLegRaw_foot]

theorem verifyLegFreshAgainstMkt_foot {pf lp mk pid cur : UInt64} {rl : Bool} {s t : SvmState}
    (hr : 48 ≤ s.stackSp.toNat) (h : verifyLegFreshAgainstMkt pf lp mk pid cur rl s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 48 := by
  foot_run h unfolding verifyLegFreshAgainstMkt using [effQtyCeil, computeMarginWithAdlFloor_foot, mulDiv64CeilSat_foot]

instance (a k i c : UInt64) : PureOp (findMktInArrLoop a k i c) :=
  ⟨AbstractTradeAndLiqSpecs.findMktInArrLoop_pure a k i c⟩
instance (cur k rem : UInt64) : PureOp (findMktInTrailLoop cur k rem) :=
  ⟨fun _ _ _ h => (AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback h).1⟩

theorem verifyLegMktFresh_foot {pf lp fc cur : UInt64} {rl : Bool} {s t : SvmState} (hr : 48 ≤ s.stackSp.toNat)
    (h : verifyLegMktFresh pf lp fc cur rl s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 48 := by
  foot_run h unfolding verifyLegMktFresh using [verifyLegFreshAgainstMkt_foot]

theorem checkAllLegsFreshLoop_foot (pf fc cur idx : UInt64) (rl : Bool) (s t : SvmState)
    (hr : (48 * (8 - idx.toNat) ≤ s.stackSp.toNat)) (h : checkAllLegsFreshLoop pf fc cur idx rl s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t (48 * (8 - idx.toNat)) := by
  rw [checkAllLegsFreshLoop] at h
  svm_symexec +split h using [verifyLegMktFresh_foot]
  · exact hpost ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩
  all_goals
    have i8 := Specs.lt8_of_not_ge hc
    have e := Specs.succ_toNat i8
    have room : 48 * (8 - (idx + 1).toNat) ≤ (by first | exact s₁ | exact s : SvmState).stackSp.toNat := by
      first
        | (simp only [StackStep] at hstack
           omega)
        | omega
    obtain ⟨f, st⟩ := checkAllLegsFreshLoop_foot pf fc cur (idx + 1) rl _ t room h
    refine ⟨by first | exact hframe.trans_false_left f | exact f, ?_⟩
    simp only [StackStep] at *
    omega
termination_by 8 - idx.toNat
decreasing_by
  all_goals omega

theorem requirePortfolioIm_foot {p fc cur : UInt64} {s t : SvmState} (hr : 384 ≤ s.stackSp.toNat)
    (h : requirePortfolioIm p fc cur s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 384 := by
  foot_run h unfolding requirePortfolioIm using [checkAllLegsFreshLoop_foot]

theorem tradeCore_foot {d m p q a : UInt64} {s t : SvmState} (hr : 2048 ≤ s.stackSp.toNat)
    (h : tradeCore d m p q a s = .ok () t) : SymFrame (TradeW SolventW d m p q) s t ∧ StackStep s t 2048 := by
  unfold tradeCore at h
  svm_symexec +split h using [getClockSlot_foot, checkOracleFresh, findOrAllocLegSlot_foot,
    @settleAndRefreshLeg_foot, @applyExecSpread_foot, postAdlRawAddU64_foot, deriveAdlU64_foot, legCloseCap_foot,
    computeMarginReq_foot, creditTradeFee_foot, updatePremiumEwma_foot, creditLegRaw_foot, debitLegRaw_foot,
    requirePortfolioIm_foot, sideCapAndRedU64_foot, bilateralReduceCore_foot, freeLegIfEmpty_foot]
  all_goals first | cases h | foot_done

theorem tradeNettedCore_foot {d m p q a : UInt64} {s t : SvmState} (hr : 6400 ≤ s.stackSp.toNat)
    (h : tradeNettedCore d m p q a s = .ok () t) : SymFrame (TradeW SolventW d m p q) s t ∧ StackStep s t 6400 := by
  unfold tradeNettedCore at h
  svm_symexec +split h using [legCloseCapU64_foot, tradeCore_foot]
  all_goals
    have := hF₁.spLe
    have := hF₂.spLe
    rw [show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at halloc
    exact ⟨hframe.weaken_below (by foot_sub [UInt64.toNat_sub _ subArgs]),
      KernelSpecs.stackStep_mono hstack (by decide)⟩

/-! ### The prep loop of op 23 (`TradeWithMatcher`), by induction on the leg index -/

/-- A non-duplicate serialized account slot lies in account memory, and its header, data and growth room do
    not wrap. -/
theorem slot_room {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {n : Nat} (hn : n < specs.length)
    (nd : (specs[n]).isDup = false) : ACC_MEM_LO.toNat ≤ (accPtr input specs n).toNat ∧
      (accPtr input specs n).toNat + 88 + (s.readU64 (accPtr input specs n + ABI.accDataLenOffset)).toNat +
        10240 + 8 < 2 ^ 64 := by
  have hslot := hv.slotsValid n hn
  unfold ValidAccSlot at hslot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hn)
  have hTot := accOffsetNat_add_stride_le_total hn
  have hStride : (specs[n]).stride.toNat = ((specs[n]).dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat := by
    simp only [SerializedAccSpec.stride, nd, Bool.false_eq_true, ↓reduceIte]
  have hBnd := accStride_bounds (specs[n]).dataLen hslot.2.2.2.2.2.2.2.2
  have hNoWrap := hv.noWrap
  have hLo := hv.aboveAccLo
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [hslot.2.2.2.2.2.2.2.1]
  dsimp only at hBnd
  omega

theorem wspan_range {a x : Ptr} {n : Nat} (h : WSpan a n x) (nw : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  have := x.toNat_lt
  simp only [WSpan] at h
  omega

/-- The address of cell `j < 8` of a 64-byte `u64` array at `arr` does not wrap. -/
theorem cell_toNat {arr j : UInt64} (j8 : j.toNat < 8) (nw : arr.toNat + 64 ≤ 2 ^ 64) :
    (arr + j * 8).toNat = arr.toNat + j.toNat * 8 := by
  have : (j * 8).toNat = j.toNat * 8 := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), this]

theorem tradeW_swap {M : Ptr → Ptr → Prop} {d m tk lp x : Ptr} {c : Prop} [Decidable c]
    (h : TradeW M d m (if c then tk else lp) (if c then lp else tk) x) :
    M m x ∨ Rec d 136 x ∨ Rec tk 976 x ∨ Rec lp 976 x := by
  simp only [TradeW] at h
  split at h
  · exact h.elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr
  · exact h.elim (fun h => .inr (.inl h)) fun h => h.imp_right fun h => .inr h.symm

theorem distinct_pure (arr mid j n : UInt64) (s t : SvmState)
    (h : checkDistinctMarketIdDsl arr mid j n s = .ok () t) : t = s := by
  rw [checkDistinctMarketIdDsl] at h
  svm_symexec +split h
  · exact distinct_pure arr mid (j + 1) n _ t h
  · exact hpost
termination_by n.toNat - j.toNat
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp hc
  have := n.toNat_lt
  have : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega
instance (arr mid j n : UInt64) : PureOp (checkDistinctMarketIdDsl arr mid j n) :=
  ⟨fun s _ t h => distinct_pure arr mid j n s t h⟩

/-- The cells at offsets 8, 24, 32 and 40 of a 56-byte stack buffer do not wrap (shared by both loops). -/
theorem ctx_cells {ctx : UInt64} (h : ctx.toNat + 56 ≤ STACK_MEM_HI.toNat) : (ctx + 8).toNat = ctx.toNat + 8 ∧
    (ctx + 24).toNat = ctx.toNat + 24 ∧ (ctx + 32).toNat = ctx.toNat + 32 ∧ (ctx + 40).toNat = ctx.toNat + 40 := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ca (c : UInt64) (hc : c.toNat ≤ 48) : (ctx + c).toNat = ctx.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  exact ⟨ca 8 (by decide), ca 24 (by decide), ca 32 (by decide), ca 40 (by decide)⟩
/-- Array cell `arr[j]` in state `s` holds the cursor of serialized account `6 + j`, a non-duplicate account that
    some state `u` agreeing with the serialized state `s0` on account memory showed to be writable, owned by the
    key at `pidPtr`, of `Market` size and with the `Market` magic. -/
def EntM (s0 s : SvmState) (input : Ptr) (specs : List SerializedAccSpec) (pidPtr arr j : UInt64) : Prop :=
  ∃ h : 6 + j.toNat < specs.length, (specs[6 + j.toNat]).isDup = false ∧
    s.readU64 (arr + j * 8) = accPtr input specs (6 + j.toNat) ∧
    ∃ u : SvmState, (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x) ∧
      u.readU8 (accPtr input specs (6 + j.toNat) + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner u (accPtr input specs (6 + j.toNat)) = readPubkey u pidPtr ∧
      u.readU64 (accPtr input specs (6 + j.toNat) + ABI.accDataLenOffset) = Percolator.MktOff.size ∧
      u.readU32 (accPtr input specs (6 + j.toNat) + ABI.accDataOffset) = Percolator.MAGIC_MARKET

/-- **Prep loop with market facts.** Starting at the cursor of account `6 + i`, `prepOffersLoopDsl` only
    writes inside the interval from `req + 32` to `arr + 64` and below its entry stack pointer, returns the cursor of
    account `6 + k`, keeps the earlier entries `arr[j]`, `j < i`, and leaves every `arr[j]`, `i ≤ j < k`, holding
    the cursor of account `6 + j` with the ownership, size, magic and writability facts the loop checked (`EntM`).
    The CPI handler is unchanged. -/
theorem prep_mkt {input : Ptr} {specs : List SerializedAccSpec} {ixLen arr req k pidPtr : UInt64} (cur ctx i : UInt64)
    (s0 s t : SvmState) (r : Ptr) (hv : ValidSerializedInput s0 input specs ixLen)
    (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (geo : ctx.toNat + 56 ≤ req.toNat ∧ req.toNat + 416 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (sp : s.stackSp.toNat ≤ ctx.toNat) (c8 : s.readU64 (ctx + 8) = pidPtr) (c24 : s.readU64 (ctx + 24) = arr)
    (c32 : s.readU64 (ctx + 32) = req)
    (c40 : s.readU64 (ctx + 40) = k) (hk : k ≤ MAX_LEGS) (hn : 6 + k.toNat ≤ specs.length)
    (hcur : cur = accPtr input specs (6 + i.toNat)) (hi : i ≤ k) (h : prepOffersLoopDsl cur ctx i s = .ok r t) :
    SymFrame (fun x => req.toNat + 32 ≤ x.toNat ∧ x.toNat < arr.toNat + 64) s t ∧ t.stackSp = s.stackSp ∧
      r = accPtr input specs (6 + k.toNat) ∧ (∀ j, j < i → t.readU64 (arr + j * 8) = s.readU64 (arr + j * 8)) ∧
      (∀ j, i ≤ j → j < k → EntM s0 t input specs pidPtr arr j) ∧ t.cpiHandler = s.cpiHandler := by
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  have ik := UInt64.le_iff_toNat_le.mp hi
  rw [prepOffersLoopDsl] at h
  svm_symexec +split h using [isNonDupAcc]
  · have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Specs.succ_toNat i8
    have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have lt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (c40 ▸ hc_1)
    rw [c24] at hs₁
    rw [c32] at hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
    have m48 : (i * 48).toNat = i.toNat * 48 := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
    have t32 : (32 : UInt64).toNat = 32 := rfl
    have r32 := u64_add_toNat_noWrap (a := req) (b := 32) (by omega)
    have ri := u64_add_toNat_noWrap (a := req + 32) (b := i * 48) (by omega)
    have inreq (c : UInt64) (n : Nat) (x : Ptr) (cn : c.toNat + n ≤ 48)
        (hx : WSpan (req + 32 + i * 48 + c) n x) : req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416 := by
      have e := u64_add_toNat_noWrap (a := req + 32 + i * 48) (b := c) (by omega)
      have h := wspan_range hx (by omega)
      exact ⟨by omega, by omega⟩
    have f19 : SymFrame (fun x => req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416) s₁ s₉ :=
      (show SymFrame (fun x => WSpan (req + 32 + i * 48 + 0) 1 x ∨ WSpan (req + 32 + i * 48 + 1) 1 x ∨
        WSpan (req + 32 + i * 48 + 2) 1 x ∨ WSpan (req + 32 + i * 48 + 8) 8 x ∨ WSpan (req + 32 + i * 48 + 16) 8 x ∨
        WSpan (req + 32 + i * 48 + 24) 8 x ∨ WSpan (req + 32 + i * 48 + 32) 8 x ∨
        WSpan (req + 32 + i * 48 + 40) 8 x) s₁ s₉ by svm_frame_close).weaken fun x hx => by
          rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
          all_goals exact inreq _ _ x (by decide) hx
    have mi := cell_toNat (arr := arr) i8 (by omega)
    have step : SymFrame (fun x => (req.toNat + 32 ≤ x.toNat ∧ x.toNat < req.toNat + 416) ∨
        inSpanNat (arr + i * 8) 8 x) s s₉ :=
      ((SymFrame.of_eq_writeU64 hs₁).trans f19).weaken fun x hx =>
        hx.elim (fun h => .inr (wspan_range h (by omega))) .inl
    subst hcur
    have hlt : 6 + i.toNat < specs.length := by omega
    have ag9 (x : Ptr) (lo : ACC_MEM_LO.toNat ≤ x.toNat) : s₉.mem x = s0.mem x :=
      (step.mem x fun hc => by
        rcases hc with hc | hc | hc
        · omega
        · have := hc.2
          omega
        · have := hc.2
          omega).trans (ag x lo)
    have lo0 := hv.aboveAccLo
    have pk := hv.accPtr_toNat (Nat.le_of_lt hlt)
    have nd := nonDup_of_marker_on_validInput hv hlt ((ag _ (by omega)).symm.trans hreq)
    have room := slot_room hv hlt nd
    have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have c80 := u64_add_toNat_noWrap (a := accPtr input specs (6 + i.toNat)) (b := ABI.accDataLenOffset) (by omega)
    have hnx : nxt = accPtr input specs (6 + (i + 1).toNat) := by
      have a := ((nextCursor_ok_iff ..).mp hcursor).2
      have b := ((nextCursor_ok_iff ..).mp (hv.nextCursor_at hlt)).2
      rw [e, ← Nat.add_assoc, b, a, show s₉.readU8 _ = s0.readU8 _ from ag9 _ (by omega),
        readU64_eq_of_memEqRange (s1 := s₉) (s2 := s0) (by omega) fun x hx => ag9 x (by
          have := hx.1
          omega)]
    have keep (p : Ptr) (lo : s.stackSp.toNat ≤ p.toNat) (up : p.toNat + 8 ≤ req.toNat ∨ (arr.toNat ≤ p.toNat ∧
        p.toNat + 8 ≤ arr.toNat + 64 ∧ (p.toNat + 8 ≤ (arr + i * 8).toNat ∨ (arr + i * 8).toNat + 8 ≤ p.toNat))) :
        s₉.readU64 p = s.readU64 p :=
      step.readU64_preserved lo (by omega) fun x hx hw => by
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hw with hw | hw
        · have := hw.1
          omega
        · have := hw.1
          have := hw.2
          omega
    obtain ⟨a8, a24, a32, a40⟩ := ctx_cells (ctx := ctx) (by omega)
    simp only [StackStep] at hstack
    have hh9 : s₉.cpiHandler = s.cpiHandler := by svm_frame_close
    obtain ⟨f, spT, hr, oldT, entT, hhT⟩ := prep_mkt nxt ctx (i + 1) s0 s₉ t r hv ag9 geo (by omega)
      ((keep _ (by omega) (.inl (by omega))).trans c8) ((keep _ (by omega) (.inl (by omega))).trans c24)
      ((keep _ (by omega) (.inl (by omega))).trans c32)
      ((keep _ (by omega) (.inl (by omega))).trans c40) hk hn hnx (UInt64.le_iff_toNat_le.mpr (by omega)) h
    have cellI : t.readU64 (arr + i * 8) = accPtr input specs (6 + i.toNat) :=
      (oldT i (UInt64.lt_iff_toNat_lt.mpr (by omega))).trans ((f19.readU64_preserved (by
        rw [hs₁]
        exact Nat.le_trans sp (by omega)) (by omega) fun x hx hw => by
          simp only [inSpan, UInt64.reduceToNat] at hx
          omega).trans (hs₁ ▸ SvmState.readU64_writeU64_same ..))
    refine ⟨(step.trans f).weaken fun x hx => ?_, spT.trans (UInt64.toNat_inj.mp (by omega)), hr, fun j hj => ?_,
      fun j ij hj => ?_, hhT.trans hh9⟩
    · rcases hx with (hx | hx) | hx
      · have := hx.1
        exact ⟨by omega, by omega⟩
      · have := hx.1
        have := hx.2
        exact ⟨by omega, by omega⟩
      · exact hx
    · have jl := UInt64.lt_iff_toNat_lt.mp hj
      have mj := cell_toNat (arr := arr) (j := j) (by omega) (by omega)
      exact (oldT j (UInt64.lt_iff_toNat_lt.mpr (by omega))).trans
        (keep _ (by omega) (.inr ⟨by omega, by omega, by omega⟩))
    · by_cases je : j = i
      · exact je ▸ ⟨hlt, nd, cellI, s, ag, hrequireWritable, c8 ▸ howned, howned_1, howned_2⟩
      · have := UInt64.le_iff_toNat_le.mp ij
        exact entT j (UInt64.le_iff_toNat_le.mpr (by
          have : j.toNat ≠ i.toNat := fun h => je (UInt64.toNat_inj.mp h)
          omega)) hj
  all_goals
    have ie : i = k := UInt64.toNat_inj.mp (by
      first
        | (have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (c40 ▸ hc_1))
           omega)
        | (have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
           have : MAX_LEGS.toNat = 8 := rfl
           omega))
    subst ie
    subst hpost
    exact ⟨SymFrame.refl _ _, rfl, hret.trans hcur, fun _ _ => rfl,
      fun j ij hj => absurd hj (UInt64.not_lt.mpr ij), rfl⟩
termination_by 8 - i.toNat
decreasing_by
  all_goals omega
end Percolator.Verify.PromiseCoreKernelFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFootprints."
