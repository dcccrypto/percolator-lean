import Percolator.Verify.TypedPnlSolvent
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedCorePoolNavComplete

/-!
Historical debt accounting at resolution. The cash ledger used here is `poolNet`,
not insurance NAV: withdrawing insurance cash does not change this ledger.

`FrontedDebtStep` is an accounting certificate. Its settlement constructor records
uncovered shortfall and saturation excess separately. The trace theorem below is
conditional on these certificates. Compiled refresh, oracle and cash-operation
bridges below construct the relevant accounting facts directly from execution.
-/
namespace Percolator.Verify.TypedResolveFrontedDebt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent Percolator.TypedAccounts

abbrev D : Nat := D_PNL

def PotMutex (m : Market) : Prop := m.realizedPool = 0 ∨ m.insFronted = 0

theorem globalInv_potMutex {m : Market} (h : MktGlobalInv m) : PotMutex m := h.2.2.2.1

/-- The numerator is the value installed by resolution, not the old unused field. -/
theorem resolveMarket_fronted_implies_zero_realized {m : Market}
    (mutex : PotMutex m) (fronted : 0 < m.insFronted.toNat) :
    m.realizedPool = 0 ∧ (resolvedMarketOf m).resolvedNum = 0 ∧
      min m.realizedPool m.insFronted = 0 := by
  have zero : m.realizedPool = 0 := mutex.resolve_right (by
    intro h
    simp [h] at fronted)
  have minZero (x : UInt64) : min (0 : UInt64) x = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64ArithAuto.toNat_min]
    simp
  exact ⟨zero, by simpa only [resolvedMarketOf, zero] using minZero m.totalPosPnl,
    by simpa only [zero] using minZero m.insFronted⟩

/-- U counts atoms of historical uncovered loss, including explicit saturation excess. -/
def FrontedDebtInv (m : Market) (legs : List Leg) (U : Nat) : Prop :=
  ((m.realizedPool.toNat : Int) + U) * D + unrealLong m legs + unrealShort m legs ≥
    ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D

def debtPotential (m : Market) (legs : List Leg) : Int :=
  poolNet m * D + unrealLong m legs + unrealShort m legs

theorem frontedDebtInv_iff {m : Market} {legs : List Leg} {U : Nat} :
    FrontedDebtInv m legs U ↔ 0 ≤ debtPotential m legs + (U : Int) * D := by
  unfold FrontedDebtInv debtPotential poolNet
  simp only [Int.add_mul, Int.sub_mul]
  omega

theorem solvent_initializes_debt {m : Market} {legs : List Leg}
    (h : MarketPnlSolvent m legs) : FrontedDebtInv m legs 0 := by
  simpa [FrontedDebtInv] using h.solvent

/-- Gross shortfall includes the buffer-covered part. Only the remainder accrues. -/
def uncovered (shortfall buffer : Nat) : Nat := shortfall - min shortfall buffer

/-- Extra atoms needed when the compiled loss quotient saturates at u64::MAX. -/
def satExcess (raw diff charged : Nat) : Nat :=
  TypedAdlSafety.ceilDivN (raw * diff) D - charged

def NoSatLoss (raw diff : Nat) : Prop := raw * diff ≤ (UInt64.size - 1) * D

theorem compiled_loss_satExcess_zero {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (noSat : NoSatLoss raw.toNat diff.toNat)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    satExcess raw.toNat diff.toNat loss.toNat = 0 := by
  have bound := TypedAdlSafety.ceilDivN_le_of_le_mul (show 0 < D by decide) noSat
  have value : loss.toNat = min (UInt64.size - 1)
      (TypedAdlSafety.ceilDivN (raw.toNat * diff.toNat) D) :=
    (mulDiv64CeilSat_spec (by decide) room run).1
  rw [Nat.min_eq_right bound] at value
  simp [satExcess, D, value]

theorem compiled_loss_with_excess_covers {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤
      (loss.toNat + satExcess raw.toNat diff.toNat loss.toNat) * D := by
  have value := (mulDiv64CeilSat_spec (by decide) room run).1
  have le : loss.toNat ≤ TypedAdlSafety.ceilDivN (raw.toNat * diff.toNat) D := by
    rw [value]
    exact Nat.min_le_right _ _
  rw [satExcess, Nat.add_sub_of_le le]
  exact TypedAdlSafety.le_ceilDivN_mul (by decide)

theorem compiled_loss_noSat_covers {raw diff loss : UInt64} {s t : SvmState}
    (room : StackRoom s 8) (noSat : NoSatLoss raw.toNat diff.toNat)
    (run : mulDiv64CeilSat raw diff (POS_SCALE * K_SCALE) s = .ok loss t) :
    raw.toNat * diff.toNat ≤ loss.toNat * D :=
  settle_loss_covers_exact room noSat run

theorem compiled_gain_le_exact {raw diff gain : UInt64} {s t : SvmState}
    (room : StackRoom s 8)
    (run : mulDiv64Sat raw diff (POS_SCALE * K_SCALE) s = .ok gain t) :
    gain.toNat * D ≤ raw.toNat * diff.toNat := settle_gain_le_exact room run

theorem sideUnreal_append (side : UInt8) (k : Nat) (xs ys : List Leg) :
    sideUnreal side k (xs ++ ys) = sideUnreal side k xs + sideUnreal side k ys := by
  simp [sideUnreal, List.sum_append]

theorem settled_unreal_zero {m : Market} {legs : List Leg}
    (settled : ∀ l ∈ legs, l.entryK.toNat = TypedChainComposition.kSideOf m l.side) :
    unrealLong m legs = 0 ∧ unrealShort m legs = 0 := by
  have zero (side : UInt8) (k : Nat)
      (hk : ∀ l ∈ legs, l.side = side → l.entryK.toNat = k) : sideUnreal side k legs = 0 := by
    unfold sideUnreal
    have hm : (List.map (legUnreal k) (List.filter (fun l => l.side == side) legs)) =
        List.map (fun _ => (0 : Int)) (List.filter (fun l => l.side == side) legs) := by
      apply List.map_congr_left
      intro l hl
      have mem := List.mem_filter.mp hl
      simp [legUnreal, hk l mem.1 (beq_iff_eq.mp mem.2)]
    rw [hm]
    induction legs.filter (fun l => l.side == side) with
    | nil => rfl
    | cons l ls ih => simpa using ih
  constructor
  · apply zero SIDE_LONG m.kLong.toNat
    intro l hl hs
    simpa [TypedChainComposition.kSideOf, hs] using settled l hl
  · apply zero SIDE_SHORT m.kShort.toNat
    intro l hl hs
    simpa [TypedChainComposition.kSideOf, hs, show (SIDE_SHORT == SIDE_LONG) = false from rfl] using settled l hl

theorem replace_potential {m n : Market} {xs ys old fresh : List Leg}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort) :
    debtPotential n (xs ++ fresh ++ ys) - debtPotential m (xs ++ old ++ ys) =
      (poolNet n - poolNet m) * D + unrealLong n fresh + unrealShort n fresh -
        (unrealLong m old + unrealShort m old) := by
  simp only [debtPotential, unrealLong, unrealShort, sideUnreal_append, long, short, Int.sub_mul]
  omega

structure DebtState where
  market : Market
  legs : List Leg
  debt : Nat

/-- Local posting certificates. No constructor assumes the desired post invariant.
The loss constructor separates burn, cash collection, buffer coverage, and excess.
The position constructor permits one-sided wind-down OI changes.
-/
inductive FrontedDebtStep : DebtState → DebtState → Prop
  | unchanged {a b : DebtState}
      (net : poolNet a.market ≤ poolNet b.market)
      (unreal : unrealLong a.market a.legs + unrealShort a.market a.legs ≤
        unrealLong b.market b.legs + unrealShort b.market b.legs)
      (debt : b.debt = a.debt) : FrontedDebtStep a b
  | settlement {a b : DebtState} {xs ys old fresh : List Leg}
      (before : a.legs = xs ++ old ++ ys) (after : b.legs = xs ++ fresh ++ ys)
      (long : b.market.kLong = a.market.kLong) (short : b.market.kShort = a.market.kShort)
      (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf b.market l.side)
      (burn cash sf buffer credited loss excess : Nat)
      (lossSplit : loss = burn + cash + sf)
      (posting : poolNet b.market - poolNet a.market =
        (burn : Int) + cash + min sf buffer - credited)
      (exposure : unrealLong a.market old + unrealShort a.market old ≤
        ((loss : Int) + excess - credited) * D)
      (debt : b.debt = a.debt + uncovered sf buffer + excess) : FrontedDebtStep a b
  | positions {a b : DebtState} {xs ys old fresh : List Leg}
      (before : a.legs = xs ++ old ++ ys) (after : b.legs = xs ++ fresh ++ ys)
      (long : b.market.kLong = a.market.kLong) (short : b.market.kShort = a.market.kShort)
      (net : poolNet b.market = poolNet a.market)
      (oldSettled : ∀ l ∈ old, l.entryK.toNat = TypedChainComposition.kSideOf a.market l.side)
      (newSettled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf b.market l.side)
      (debt : b.debt = a.debt) : FrontedDebtStep a b

theorem frontedDebtInv_preserved_step {a b : DebtState} (step : FrontedDebtStep a b)
    (inv : FrontedDebtInv a.market a.legs a.debt) : FrontedDebtInv b.market b.legs b.debt := by
  rw [frontedDebtInv_iff] at inv ⊢
  have delta : 0 ≤ debtPotential b.market b.legs - debtPotential a.market a.legs +
      ((b.debt : Int) - a.debt) * D := by
    cases step with
    | unchanged net unreal debt =>
      have scaled := Int.mul_le_mul_of_nonneg_right net (show (0 : Int) ≤ D by decide)
      simp only [debt, Int.sub_self, Int.zero_mul, Int.add_zero, debtPotential]
      omega
    | settlement before after long short settled burn cash sf buffer credited loss excess
        lossSplit posting exposure debt =>
      have zero := settled_unreal_zero settled
      rw [before, after, replace_potential long short, zero.1, zero.2, posting, debt]
      have covered : min sf buffer ≤ sf := Nat.min_le_left _ _
      simp only [uncovered, Int.natCast_add, Int.ofNat_sub covered, Int.add_mul, Int.sub_mul,
        lossSplit, Int.natCast_add] at exposure ⊢
      omega
    | positions before after long short net oldSettled newSettled debt =>
      have oldZero := settled_unreal_zero oldSettled
      have newZero := settled_unreal_zero newSettled
      rw [before, after, replace_potential long short, net, oldZero.1, oldZero.2,
        newZero.1, newZero.2, debt]
      simp
  simp only [Int.sub_mul] at delta
  omega

inductive FrontedDebtTrace : DebtState → DebtState → Prop
  | refl (a : DebtState) : FrontedDebtTrace a a
  | snoc {a b c : DebtState} (trace : FrontedDebtTrace a b) (step : FrontedDebtStep b c) :
      FrontedDebtTrace a c

theorem frontedDebtInv_trace {a b : DebtState} (trace : FrontedDebtTrace a b)
    (inv : FrontedDebtInv a.market a.legs a.debt) : FrontedDebtInv b.market b.legs b.debt := by
  induction trace with
  | refl => exact inv
  | snoc trace step ih => exact frontedDebtInv_preserved_step step ih

theorem singleton_unreal {m : Market} {l : Leg} (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) :
    unrealLong m [l] + unrealShort m [l] =
      (l.rawBasis.toNat : Int) * ((l.entryK.toNat : Int) - TypedChainComposition.kSideOf m l.side) := by
  rcases side with side | side
  all_goals simp [unrealLong, unrealShort, sideUnreal, legUnreal, side,
    TypedChainComposition.kSideOf, SIDE_LONG, SIDE_SHORT]

/-- Loss-side settlement accounting, with the saturation excess fixed by the compiled quotient.
`posting` and `lossSplit` are local accounting obligations, not solvency assumptions.
-/
theorem compiled_loss_posting_preserves_debt
    {m n : Market} {xs ys fresh : List Leg} {l : Leg} {U burn cash sf buffer : Nat}
    {diff loss : UInt64} {s t : SvmState}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf n l.side)
    (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT)
    (losing : TypedChainComposition.kSideOf m l.side ≤ l.entryK.toNat)
    (difference : diff.toNat = l.entryK.toNat - TypedChainComposition.kSideOf m l.side)
    (room : StackRoom s 8)
    (run : mulDiv64CeilSat l.rawBasis diff (POS_SCALE * K_SCALE) s = .ok loss t)
    (lossSplit : loss.toNat = burn + cash + sf)
    (posting : poolNet n - poolNet m = (burn : Int) + cash + min sf buffer) :
    FrontedDebtInv n (xs ++ fresh ++ ys)
      (U + uncovered sf buffer + satExcess l.rawBasis.toNat diff.toNat loss.toNat) := by
  have rounded := Int.ofNat_le.mpr (compiled_loss_with_excess_covers room run)
  simp only [Int.natCast_mul, Int.natCast_add] at rounded
  have amount : (diff.toNat : Int) = (l.entryK.toNat : Int) -
      TypedChainComposition.kSideOf m l.side := by
    rw [difference, Int.ofNat_sub losing]
  have exposure : unrealLong m [l] + unrealShort m [l] ≤
      ((loss.toNat : Int) + satExcess l.rawBasis.toNat diff.toNat loss.toNat - 0) * D := by
    rw [singleton_unreal side, ← amount, Int.sub_zero]
    exact rounded
  apply frontedDebtInv_preserved_step (a := ⟨m, xs ++ [l] ++ ys, U⟩)
    (b := ⟨n, xs ++ fresh ++ ys,
      U + uncovered sf buffer + satExcess l.rawBasis.toNat diff.toNat loss.toNat⟩) _ inv
  exact .settlement rfl rfl long short settled burn cash sf buffer 0 loss.toNat
    (satExcess l.rawBasis.toNat diff.toNat loss.toNat) lossSplit
    (by simpa only [Int.natCast_zero, Int.sub_zero] using posting) exposure rfl

/-- Under NoSatLoss the historical increment is exactly the shortfall beyond buffer. -/
theorem compiled_loss_noSat_posting_preserves_debt
    {m n : Market} {xs ys fresh : List Leg} {l : Leg} {U burn cash sf buffer : Nat}
    {diff loss : UInt64} {s t : SvmState}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : ∀ l ∈ fresh, l.entryK.toNat = TypedChainComposition.kSideOf n l.side)
    (side : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT)
    (losing : TypedChainComposition.kSideOf m l.side ≤ l.entryK.toNat)
    (difference : diff.toNat = l.entryK.toNat - TypedChainComposition.kSideOf m l.side)
    (room : StackRoom s 8) (noSat : NoSatLoss l.rawBasis.toNat diff.toNat)
    (run : mulDiv64CeilSat l.rawBasis diff (POS_SCALE * K_SCALE) s = .ok loss t)
    (lossSplit : loss.toNat = burn + cash + sf)
    (posting : poolNet n - poolNet m = (burn : Int) + cash + min sf buffer) :
    FrontedDebtInv n (xs ++ fresh ++ ys) (U + uncovered sf buffer) := by
  have result := compiled_loss_posting_preserves_debt inv long short settled side losing difference
    room run lossSplit posting
  simpa only [compiled_loss_satExcess_zero room noSat run, Nat.add_zero] using result

/-- Cash insurance and buffer withdrawals leave R, P, F, and U unchanged. -/
theorem cash_edit_preserves_debt {m : Market} {legs : List Leg} {U : Nat}
    (insurance buffer : UInt64) (inv : FrontedDebtInv m legs U) :
    FrontedDebtInv {m with insurance := insurance, buffer := buffer} legs U := inv

/-- Exact compiled loser/buffer payments include senior repayment automatically. -/
theorem compiled_loser_payment_net {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    (frame : Frame d m p lp) (run : creditMarketFromLoser d m pay s = .ok () t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) + pay.toNat :=
  loser_payment_poolNet frame run

theorem compiled_loser_payment_preserves_debt {d m p lp : Ptr} {s t : SvmState} {pay : UInt64}
    {legs : List Leg} {U : Nat} (frame : Frame d m p lp)
    (run : creditMarketFromLoser d m pay s = .ok () t)
    (inv : FrontedDebtInv (Market.read s m) legs U) : FrontedDebtInv (Market.read t m) legs U := by
  have posting := compiled_loser_payment_net frame run
  obtain ⟨_, mt, ctx, _, update, _, _⟩ :=
    creditMarketFromLoser_spec frame pay s t rfl rfl rfl rfl run
  have unreal : unrealLong (Market.read s m) legs + unrealShort (Market.read s m) legs =
      unrealLong (Market.read t m) legs + unrealShort (Market.read t m) legs := by
    rw [ctx.rm, update]
    rfl
  apply frontedDebtInv_preserved_step (a := ⟨Market.read s m, legs, U⟩)
    (b := ⟨Market.read t m, legs, U⟩) _ inv
  refine .unchanged ?_ (Int.le_of_eq unreal) rfl
  change poolNet (Market.read s m) ≤ poolNet (Market.read t m)
  rw [posting]
  omega

theorem compiled_fronting_net {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (frame : Frame d m p lp) (room : StackRoom s 8)
    (bound : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    poolNet (Market.read t m) = poolNet (Market.read s m) :=
  winner_realization_poolNet frame room bound run

theorem compiled_fronting_preserves_debt {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    {legs : List Leg} {U : Nat} (frame : Frame d m p lp) (room : StackRoom s 8)
    (bound : (Market.read s m).insFronted.toNat + pos.toNat < 2 ^ 64)
    (run : realizeWinnerPnl d m p pos s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) legs U) : FrontedDebtInv (Market.read t m) legs U := by
  have posting := compiled_fronting_net frame room bound run
  have unreal : unrealLong (Market.read s m) legs + unrealShort (Market.read s m) legs =
      unrealLong (Market.read t m) legs + unrealShort (Market.read t m) legs := by
    rcases realizeWinnerPnl_spec frame pos ret s t rfl rfl rfl rfl room run with
      ⟨_, ctx⟩ | ⟨_, _, _, mt, _, ctx, _, _, _, _, paid⟩
    · rw [ctx.rm]
    · rw [ctx.rm]
      rcases paid with ⟨_, _, update, _⟩ | ⟨_, update, _⟩
      all_goals rw [update]
      all_goals rfl
  apply frontedDebtInv_preserved_step (a := ⟨Market.read s m, legs, U⟩)
    (b := ⟨Market.read t m, legs, U⟩) _ inv
  exact .unchanged (Int.le_of_eq posting.symm) (Int.le_of_eq unreal) rfl

/-- The compiled buffer write-off posts exactly the covered part to the debt ledger. -/
theorem debt_writeOff_posting {d m p lp : Ptr} {s t : SvmState} {sf ret : UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : writeOffShortfall d m sf ab s = .ok ret t) :
    poolNet (Market.read t m) - poolNet (Market.read s m) =
      min sf.toNat (Market.read s m).buffer.toNat := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold writeOffShortfall at h
  by_cases hz : (sf == 0) = true
  · simp only [hz, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    simp [eq_of_beq hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    cases ab
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize hc : (if sf < (Market.read s m).buffer then sf else (Market.read s m).buffer) = cv at h
      have amount : cv.toNat = min sf.toNat (Market.read s m).buffer.toNat := by
        rw [← hc]
        exact minU_toNat _ _
      by_cases hp : cv > 0
      · simp only [hp, ↓reduceIte] at h
        ctx_peel h
        bdn v sb hk
        have posting := loser_payment_poolNet f hk
        rw [c.rm] at posting
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
        simp only [poolNet] at posting ⊢
        rw [← amount]
        omega
      · simp only [hp, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
        have zero := congrArg UInt64.toNat (u64_eq_zero_of_not_pos hp)
        simp only [UInt64.toNat_zero, amount] at zero
        simp [zero]

/-- The capital collection step also repays senior fronting before growing realizedPool. -/
theorem debt_capStep_posting {d m p lp : Ptr} {s t : SvmState} {cash : UInt64}
    (f : Frame d m p lp) (h : capStep d m cash s = .ok () t) :
    poolNet (Market.read t m) - poolNet (Market.read s m) = cash.toNat := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold capStep at h
  split at h
  · ctx_peel h
    have post := loser_payment_poolNet f h
    rw [c.rm] at post
    omega
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    simp [u64_eq_zero_of_not_pos (by assumption)]

/-- Exact loss splitting and posting, obtained by peeling the actual compiled firewall. -/
theorem debt_firewall_posting {d m p lp : Ptr} {s t : SvmState}
    {pos loss : UInt64} {ret : UInt64 × UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    let burn := (minU loss pos).toNat
    let cash := (minU (loss - minU loss pos) (PortfolioHeader.read s p).capital).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat
    loss.toNat = burn + cash + ret.2.toNat ∧
      poolNet (Market.read t m) - poolNet (Market.read s m) =
        (burn : Int) + cash + min ret.2.toNat (Market.read s m).buffer.toNat := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  rw [sfl_eq_model] at h
  unfold sflModel at h
  bdn v s1 hb
  obtain ⟨M1, c, eqM, bound⟩ := burnStep_spec f _ c hb
  ctx_peel h
  bdn v s2 hf
  obtain ⟨H2, c, eqH⟩ := freeStep_spec f _ _ c rfl hf
  ctx_peel h
  bdn v s3 hl
  obtain ⟨H3, L3, c, eqH3, eqL3, -⟩ := lockStep_spec f _ _ c rfl hl
  bdn sf s4 hw
  have postW := debt_writeOff_posting f hw
  obtain ⟨hr, hab, D4, M4, c4, -, -, -, -, -⟩ := writeOff_unified f _ _ ab c hw
  bdn v s5 hc
  have postC := debt_capStep_posting f hc
  obtain ⟨hrRet, rfl⟩ := (pure_ok_iff ..).mp h
  subst ret
  rw [c.rm, eqM] at postW
  rw [c4.rm] at postC postW
  have splitLoss : loss.toNat = (minU loss pos).toNat +
      (minU (loss - minU loss pos) (PortfolioHeader.read s p).capital).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat + sf.toNat := by
    change sf = loss - minU loss pos -
      minU (loss - minU loss pos) (PortfolioHeader.read s p).capital -
      minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm at hr
    have a := u64_sub_toNat (show (minU loss pos).toNat ≤ loss.toNat by
      simp only [minU_toNat]
      omega)
    have b := u64_sub_toNat (show (minU (loss - minU loss pos)
        (PortfolioHeader.read s p).capital).toNat ≤ (loss - minU loss pos).toNat by
      simp only [minU_toNat]
      omega)
    have c := u64_sub_toNat (show (minU (loss - minU loss pos -
        minU (loss - minU loss pos) (PortfolioHeader.read s p).capital) (Leg.read s lp).lockedMm).toNat ≤
        (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital).toNat by
      simp only [minU_toNat]
      omega)
    have pa := minU_toNat loss pos
    have fa := minU_toNat (loss - minU loss pos) (PortfolioHeader.read s p).capital
    have la := minU_toNat
      (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
      (Leg.read s lp).lockedMm
    rw [a] at fa
    rw [b, a] at la
    rw [hr, c, b, a]
    omega
  refine ⟨by simpa only [Nat.add_assoc] using splitLoss, ?_⟩
  have sumCash : ((minU (loss - minU loss pos) (PortfolioHeader.read s p).capital) +
      minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat =
      (minU (loss - minU loss pos) (PortfolioHeader.read s p).capital).toNat +
      (minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat := by
    have lim := loss.toNat_lt
    u64_arith
  change poolNet (Market.read t m) - poolNet M4 =
    (((minU (loss - minU loss pos) (PortfolioHeader.read s p).capital) +
      minU (loss - minU loss pos - minU (loss - minU loss pos) (PortfolioHeader.read s p).capital)
        (Leg.read s lp).lockedMm).toNat : Int) at postC
  rw [sumCash] at postC
  simp only [poolNet, u64_sub_toNat bound] at postW postC ⊢
  simp only [minU] at postC postW hr ⊢
  simp only [← hr] at postW ⊢
  omega

/-- Winner realization cannot decrease the debt potential, even at the word boundary. -/
theorem debt_winner_effect {d m p lp : Ptr} {s t : SvmState} {pos ret : UInt64}
    (f : Frame d m p lp) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pos s = .ok ret t) :
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort ∧
    poolNet (Market.read s m) ≤ poolNet (Market.read t m) ∧ Leg.read t lp = Leg.read s lp := by
  rcases realizeWinnerPnl_spec f pos ret s t rfl rfl rfl rfl room run with
    ⟨_, ctx⟩ | ⟨_, hpos, _, mt, _, ctx, _, _, _, _, paid⟩
  · rw [ctx.rm, ctx.rl]
    exact ⟨rfl, rfl, Int.le_refl _, rfl⟩
  · rw [ctx.rm, ctx.rl]
    rcases paid with ⟨hpool, _, update, _⟩ | ⟨_, update, _⟩
    · rw [update]
      refine ⟨rfl, rfl, ?_, rfl⟩
      simp only [poolNet, u64_sub_toNat (Nat.le_trans hpos hpool), u64_sub_toNat hpos]
      omega
    · rw [update]
      refine ⟨rfl, rfl, ?_, rfl⟩
      have hm := minU_toNat pos (Market.read s m).realizedPool
      have hR := u64_sub_toNat (show (minU pos (Market.read s m).realizedPool).toNat ≤
          (Market.read s m).realizedPool.toNat by omega)
      have hrest := u64_sub_toNat (show (minU pos (Market.read s m).realizedPool).toNat ≤ pos.toNat by omega)
      have hF : ((Market.read s m).insFronted + (pos - minU pos (Market.read s m).realizedPool)).toNat ≤
          (Market.read s m).insFronted.toNat + (pos - minU pos (Market.read s m).realizedPool).toNat := by
        rw [UInt64.toNat_add]
        exact Nat.mod_le _ _
      simp only [poolNet, hR, u64_sub_toNat hpos]
      omega

theorem debt_same_exposure {m n : Market} {l q : Leg} {xs ys : List Leg} {U : Nat}
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (net : poolNet m ≤ poolNet n) (side : q.side = l.side)
    (raw : q.rawBasis = l.rawBasis) (entry : q.entryK = l.entryK)
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U) : FrontedDebtInv n (xs ++ [q] ++ ys) U := by
  apply frontedDebtInv_preserved_step (a := ⟨m, xs ++ [l] ++ ys, U⟩)
    (b := ⟨n, xs ++ [q] ++ ys, U⟩) _ inv
  refine .unchanged net ?_ rfl
  simp only [unrealLong, unrealShort, sideUnreal_append, long, short]
  by_cases hl : (l.side == SIDE_LONG) = true
  all_goals by_cases hs : (l.side == SIDE_SHORT) = true
  all_goals simp [sideUnreal, side, raw, entry, hl, hs, legUnreal]

/-- Realization and margin synchronization preserve marks and the leg's unrealized exposure. -/
theorem debt_tailK_preserves {d m p : Ptr} {idx slot pp r0 ret : UInt64} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p idx slot pp r0 s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    ret = r0 ∧ FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) U := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  unfold tailK at h
  bdn v s1 hw
  have effect := debt_winner_effect f (room.mono (by decide)) hw
  obtain ⟨dw, mw, pw, cw, -, -, -, -⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s s1 rfl rfl rfl rfl (room.mono (by decide)) hw)
  have c := c.trans cw
  setL Leg.read_after_set_posPnl
  bdn v s3 hs
  have room3 : StackRoom _ 40 := StackRoom.of_sp_eq
    ((winner _ _ _ _ (room.mono (by decide)) hw).room_after (room.mono (by decide)))
    (storeU64_sp hk)
  obtain ⟨_, _, _, _, cm, -⟩ := syncLegMargins_spec pf hi slot _ s3 c.rd c.rm c.rh c.rl room3 hs
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hr, ?_⟩
  rw [cm.rm, cm.rl]
  have longs := effect.1
  have shorts := effect.2.1
  rw [cw.rm] at longs shorts
  have net := effect.2.2.1
  rw [cw.rm] at net
  exact debt_same_exposure (l := Leg.read s (legPtrAt p idx)) longs shorts net rfl rfl rfl inv

theorem debt_finK_preserves {d m p : Ptr} {idx slot k pp r0 ret : UInt64} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 48)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p idx slot k pp r0 s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m)
      (xs ++ [{Leg.read s (legPtrAt p idx) with entryK := k}] ++ ys) U) :
    ret = r0 ∧ FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) U := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p idx) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  apply debt_tailK_preserves pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) winner h
  rw [c.rm, c.rl]
  exact inv

theorem debt_firewall_marks {d m p lp : Ptr} {s t : SvmState}
    {pos loss : UInt64} {ret : UInt64 × UInt64} {ab : Bool}
    (f : Frame d m p lp) (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    (Market.read t m).kLong = (Market.read s m).kLong ∧
    (Market.read t m).kShort = (Market.read s m).kShort := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  rw [sfl_eq_model] at h
  unfold sflModel at h
  bdn v s1 hb
  obtain ⟨M1, c, eqM, -⟩ := burnStep_spec f _ c hb
  ctx_peel h
  bdn v s2 hf
  obtain ⟨H2, c, -⟩ := freeStep_spec f _ _ c rfl hf
  ctx_peel h
  bdn v s3 hl
  obtain ⟨H3, L3, c, -, -, -⟩ := lockStep_spec f _ _ c rfl hl
  bdn sf s4 hw
  obtain ⟨_, _, D4, M4, c, _, eq4, -⟩ := writeOff_unified f _ _ ab c hw
  bdn v s5 hc
  obtain ⟨D5, M5, c, _, _, eq5, -⟩ := capStep_spec f _ c hc
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  rw [c.rm, eq5, eq4, eqM]
  exact ⟨rfl, rfl⟩

/-- The excess is fixed by the pre-state and the compiled saturating quotient. -/
def refreshSatExcess (m : Market) (l : Leg) : Nat :=
  if l.side = SIDE_FLAT ∨ l.rawBasis = 0 then 0 else
    let diff := l.entryK.toNat - TypedChainComposition.kSideOf m l.side
    satExcess l.rawBasis.toNat diff
      (min (UInt64.size - 1) (TypedAdlSafety.ceilDivN (l.rawBasis.toNat * diff) D))

theorem refreshSatExcess_noSat {m : Market} {l : Leg}
    (bound : NoSatLoss l.rawBasis.toNat
      (l.entryK.toNat - TypedChainComposition.kSideOf m l.side)) : refreshSatExcess m l = 0 := by
  unfold refreshSatExcess
  split
  · rfl
  · have le := TypedAdlSafety.ceilDivN_le_of_le_mul (show 0 < D by decide) bound
    dsimp only
    unfold satExcess
    rw [Nat.min_eq_right le]
    exact Nat.sub_self _

theorem debt_kSide_read (m : Ptr) (s : SvmState) (side : UInt8) :
    s.readU64 (m + if (side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s m) side := by
  unfold Percolator.Core.Kernels.Specs.kSideOf
  cases side == SIDE_LONG
  all_goals rfl

theorem debt_kSide_nat (m : Market) (side : UInt8) :
    (Percolator.Core.Kernels.Specs.kSideOf m side).toNat = TypedChainComposition.kSideOf m side := by
  unfold Percolator.Core.Kernels.Specs.kSideOf TypedChainComposition.kSideOf
  split
  all_goals rfl

theorem debt_gain_posting {m n : Market} {l q : Leg} {xs ys : List Leg} {U credit : Nat}
    (inv : FrontedDebtInv m (xs ++ [l] ++ ys) U)
    (long : n.kLong = m.kLong) (short : n.kShort = m.kShort)
    (settled : q.entryK.toNat = TypedChainComposition.kSideOf n q.side)
    (posting : poolNet n - poolNet m = -(credit : Int))
    (exposure : unrealLong m [l] + unrealShort m [l] ≤ -(credit : Int) * D) :
    FrontedDebtInv n (xs ++ [q] ++ ys) U := by
  apply frontedDebtInv_preserved_step (a := ⟨m, xs ++ [l] ++ ys, U⟩)
    (b := ⟨n, xs ++ [q] ++ ys, U⟩) _ inv
  refine .settlement rfl rfl long short ?_ 0 0 0 0 credit 0 0 rfl ?_ ?_ (by simp [uncovered])
  · intro fresh mem
    have eq := List.mem_singleton.mp mem
    subst fresh
    exact settled
  · simpa only [Nat.zero_min, Int.natCast_zero, Int.zero_add, Int.zero_sub] using posting
  · simpa only [Int.natCast_zero, Int.zero_add, Int.zero_sub] using exposure

/-- Direct bridge from the successful compiled refresh, with no accounting-certificate premises. -/
theorem compiled_settleAndRefreshLeg_preserves_debt
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
      (U + uncovered ret.toNat (Market.read s m).buffer.toNat +
        refreshSatExcess (Market.read s m) (Leg.read s (legPtrAt p idx))) := by
  let M := Market.read s m
  let L := Leg.read s (legPtrAt p idx)
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p idx) (Dex.read s d) M (PortfolioHeader.read s p) L := Ctx.init
  change FrontedDebtInv M (xs ++ [L] ++ ys) U at inv
  change L.side = SIDE_LONG ∨ L.side = SIDE_SHORT ∨ L.side = SIDE_FLAT at validSide
  change FrontedDebtInv _ _ (U + uncovered ret.toNat M.buffer.toNat + refreshSatExcess M L)
  have finish {sa : SvmState} {Da : Dex} {Ma : Market} {Ha : PortfolioHeader} {La : Leg}
      {k pp r0 : UInt64} {debt : Nat} (ca : Ctx s sa d m p (legPtrAt p idx) Da Ma Ha La)
      (roomAt : StackRoom sa 48)
      (ha : finK d m p idx slot k pp r0 sa = .ok ret t)
      (ia : FrontedDebtInv Ma (xs ++ [{La with entryK := k}] ++ ys) debt) :
      ret = r0 ∧ FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys) debt := by
    apply debt_finK_preserves pf hi roomAt winner ha
    rw [ca.rm, ca.rl]
    exact ia
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    ctx_peel h
    generalize hks : s.readU64
      (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = ks at h
    have ksDef : ks = Percolator.Core.Kernels.Specs.kSideOf M L.side :=
      hks.symm.trans (debt_kSide_read _ _ _)
    have side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      rcases validSide with hl | hs | hf
      · exact Or.inl hl
      · exact Or.inr hs
      · exact (hc.1 hf).elim
    have active : ¬ (L.side = SIDE_FLAT ∨ L.rawBasis = 0) := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      exact not_or.mpr ⟨hc.1, UInt64.pos_iff_ne_zero.mp hc.2⟩
    have mark : ks.toNat = TypedChainComposition.kSideOf M L.side := by
      rw [ksDef]
      exact debt_kSide_nat _ _
    by_cases hg : ks > L.entryK
    · simp only [hg, ↓reduceIte] at h
      have gainOrder := UInt64.lt_iff_toNat_lt.mp hg
      bdn rg sA hk1
      have rounded := compiled_gain_le_exact (room.mono (by decide)) hk1
      obtain ⟨_, hstep⟩ := mulDiv64Sat_spec (by decide) (room.mono (by decide)) hk1
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨_, hspB, hgain, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have limit : M.totalPosPnl.toNat + (satAddGain rg L.posPnl M.totalPosPnl).toNat < 2 ^ 64 := by omega
      have diff := u64_sub_toNat (show L.entryK.toNat ≤ ks.toNat by omega)
      have leGain := (satAddGain_toNat rg L.posPnl M.totalPosPnl).2
      have cover := Int.ofNat_le.mpr (Nat.le_trans
        (Nat.mul_le_mul_right D leGain) rounded)
      rw [diff, mark] at cover
      have ia : FrontedDebtInv
          {M with totalPosPnl := M.totalPosPnl + satAddGain rg L.posPnl M.totalPosPnl}
          (xs ++ [{L with entryK := ks}] ++ ys) U := by
        refine debt_gain_posting (m := M) (l := L) (xs := xs) (ys := ys) (U := U)
          (n := {M with totalPosPnl := M.totalPosPnl + satAddGain rg L.posPnl M.totalPosPnl})
          (q := {L with entryK := ks}) (credit := (satAddGain rg L.posPnl M.totalPosPnl).toNat)
          inv rfl rfl ?_ ?_ ?_
        · simpa only [TypedChainComposition.kSideOf] using mark
        · simp only [poolNet, u64_add_toNat limit]
          omega
        · rw [singleton_unreal side]
          simp only [Int.natCast_mul, Int.ofNat_sub (show TypedChainComposition.kSideOf M L.side ≥
            L.entryK.toNat by omega)] at cover
          simp only [Int.neg_mul]
          simp only [D, D_PNL, Int.natCast_mul, Int.mul_sub] at cover ⊢
          omega
      have result := finish c ((StackStep.of_sp hstep.1 hspB).room_after (room.mono (by decide))) h ia
      rw [result.1]
      have zero : refreshSatExcess M L = 0 := by
        apply refreshSatExcess_noSat
        simp only [NoSatLoss, show L.entryK.toNat - TypedChainComposition.kSideOf M L.side = 0 by omega,
          Nat.mul_zero, Nat.zero_le]
      simpa only [zero, UInt64.toNat_zero, uncovered, Nat.zero_min, Nat.zero_sub, Nat.add_zero] using result.2
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > ks
      · simp only [hl, ↓reduceIte] at h
        have lossOrder := UInt64.lt_iff_toNat_lt.mp hl
        bdn loss sA hk1
        obtain ⟨value, hstep⟩ := mulDiv64CeilSat_spec (by decide) (room.mono (by decide)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        have posting := debt_firewall_posting f hk2
        have marks := debt_firewall_marks f hk2
        obtain ⟨_, _, _, _, D1, M1, H1, L1, cB, _, eqL, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        rw [c.rm, c.rh, c.rl] at posting
        rw [c.rm, cB.rm] at marks
        rw [cB.rm] at posting
        have c := c.trans cB
        have diff := u64_sub_toNat (show ks.toNat ≤ L.entryK.toNat by omega)
        have extra : refreshSatExcess M L = satExcess L.rawBasis.toNat
            (L.entryK - ks).toNat loss.toNat := by
          unfold refreshSatExcess
          rw [ite_eq_right active, value, diff, mark]
          rfl
        have ia : FrontedDebtInv M1 (xs ++ [{L1 with entryK := ks}] ++ ys)
            (U + uncovered x.2.toNat M.buffer.toNat + refreshSatExcess M L) := by
          rw [extra]
          apply compiled_loss_posting_preserves_debt inv marks.1 marks.2
            (fresh := [{L1 with entryK := ks}]) _ side (by omega) (by omega)
            (room.mono (by decide)) hk1 posting.1 posting.2
          intro l hm
          have eq := List.mem_singleton.mp hm
          subst l
          simp only [eqL, TypedChainComposition.kSideOf, marks.1, marks.2]
          exact mark
        have roomAt : StackRoom sB 48 :=
          (StackStep.of_sp hstep.1 (firewall _ _ _ _ _ hk2)).room_after (room.mono (by decide))
        have close {sa : SvmState} {Ma : Market}
            (ca : Ctx s sa d m p (legPtrAt p idx) D1 Ma H1 L1) (spa : StackRoom sa 48)
            (ha : finK d m p idx slot ks x.1 x.2 sa = .ok ret t)
            (ia : FrontedDebtInv Ma (xs ++ [{L1 with entryK := ks}] ++ ys)
              (U + uncovered x.2.toNat M.buffer.toNat + refreshSatExcess M L)) :
            FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
              (U + uncovered ret.toNat M.buffer.toNat + refreshSatExcess M L) := by
          have result := finish ca spa ha ia
          rw [result.1]
          exact result.2
        by_cases hs : x.2 > 0
        · simp only [hs, ↓reduceIte] at h
          ctx_peel h
          split at h
          · setM Market.read_after_set_status
            exact close c (StackRoom.of_sp_eq roomAt (storeU8_sp hk)) h ia
          · exact close c roomAt h ia
        · simp only [hs, ↓reduceIte] at h
          exact close c roomAt h ia
      · simp only [hl, ↓reduceIte] at h
        have equal : ks = L.entryK := by
          apply UInt64.toNat_inj.mp
          have ng : ¬ L.entryK.toNat < ks.toNat := fun h => hg (UInt64.lt_iff_toNat_lt.mpr h)
          have nl : ¬ ks.toNat < L.entryK.toNat := fun h => hl (UInt64.lt_iff_toNat_lt.mpr h)
          omega
        have ia : FrontedDebtInv M (xs ++ [{L with entryK := ks}] ++ ys) U := by
          simpa only [equal] using inv
        have result := finish c (room.mono (by decide)) h ia
        rw [result.1]
        have zero : refreshSatExcess M L = 0 := by
          apply refreshSatExcess_noSat
          simp only [NoSatLoss, ← mark, equal, Nat.sub_self, Nat.mul_zero, Nat.zero_le]
        simpa only [zero, UInt64.toNat_zero, uncovered, Nat.zero_min, Nat.zero_sub, Nat.add_zero] using result.2
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have result := debt_tailK_preserves pf hi (room.mono (by decide)) winner h inv
    rw [result.1]
    have zero : refreshSatExcess M L = 0 := by
      have flat : L.side = SIDE_FLAT ∨ L.rawBasis = 0 := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        by_cases hf : L.side = SIDE_FLAT
        · exact Or.inl hf
        · exact Or.inr (u64_eq_zero_of_not_pos (fun hp => hc ⟨hf, hp⟩))
      simp [refreshSatExcess, flat]
    simpa only [zero, UInt64.toNat_zero, uncovered, Nat.zero_min, Nat.zero_sub, Nat.add_zero] using result.2

/-- With an unsaturated loss quotient the only new historical debt is uncovered shortfall. -/
theorem compiled_settleAndRefreshLeg_noSat_preserves_debt
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    {xs ys : List Leg} {U : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (validSide : (Leg.read s (legPtrAt p idx)).side = SIDE_LONG ∨
      (Leg.read s (legPtrAt p idx)).side = SIDE_SHORT ∨ (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT)
    (noSat : NoSatLoss (Leg.read s (legPtrAt p idx)).rawBasis.toNat
      ((Leg.read s (legPtrAt p idx)).entryK.toNat -
        TypedChainComposition.kSideOf (Market.read s m) (Leg.read s (legPtrAt p idx)).side))
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (inv : FrontedDebtInv (Market.read s m) (xs ++ [Leg.read s (legPtrAt p idx)] ++ ys) U) :
    FrontedDebtInv (Market.read t m) (xs ++ [Leg.read t (legPtrAt p idx)] ++ ys)
      (U + uncovered ret.toNat (Market.read s m).buffer.toNat) := by
  have result := compiled_settleAndRefreshLeg_preserves_debt pf hi room firewall winner validSide run inv
  simpa only [refreshSatExcess_noSat noSat, Nat.add_zero] using result

/-- Non-bankruptcy settlement rejects every positive gross shortfall before charging the buffer. -/
theorem compiled_settleAndRefreshLeg_uncovered_zero
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8) (room : StackRoom s 56)
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t)
    (covered : ab = false ∨ ret.toNat ≤ (Market.read s m).buffer.toNat) :
    uncovered ret.toNat (Market.read s m).buffer.toNat = 0 := by
  rcases covered with disabled | enough
  · have bankrupt := (settleAndRefreshLeg_spec pf hi slot ab s t ret rfl rfl rfl rfl
      room firewall winner run).2.1
    have zero : ret = 0 := by
      by_cases hz : ret = 0
      · exact hz
      · have impossible := bankrupt hz
        simp [disabled] at impossible
    simp [uncovered, zero]
  · simp [uncovered, Nat.min_eq_left enough]

theorem refreshSatExcess_gain_flat_zero {m : Market} {l : Leg}
    (nonloss : l.side = SIDE_FLAT ∨ l.rawBasis = 0 ∨
      l.entryK.toNat ≤ TypedChainComposition.kSideOf m l.side) : refreshSatExcess m l = 0 := by
  rcases nonloss with flat | raw | gain
  · simp [refreshSatExcess, flat]
  · simp [refreshSatExcess, raw]
  · apply refreshSatExcess_noSat
    simp only [NoSatLoss, Nat.sub_eq_zero_of_le gain, Nat.mul_zero, Nat.zero_le]

theorem debt_tailK_return {d m p idx slot pp r0 ret : UInt64} {s t : SvmState}
    (h : tailK d m p idx slot pp r0 s = .ok ret t) : ret = r0 := by
  unfold tailK at h
  bdn v s1 hw
  bdn v s2 hl
  bdn v s3 hs
  exact ((pure_ok_iff ..).mp h).1

theorem debt_finK_return {d m p idx slot k pp r0 ret : UInt64} {s t : SvmState}
    (h : finK d m p idx slot k pp r0 s = .ok ret t) : ret = r0 := by
  unfold finK at h
  bdn v s1 hl
  exact debt_tailK_return h

/-- Gain, equal-mark, flat and zero-basis refreshes return no gross shortfall. -/
theorem compiled_settleAndRefreshLeg_nonloss_shortfall_zero
    {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : idx.toNat < 8)
    (nonloss : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT ∨
      (Leg.read s (legPtrAt p idx)).rawBasis = 0 ∨
      (Leg.read s (legPtrAt p idx)).entryK.toNat ≤ TypedChainComposition.kSideOf
        (Market.read s m) (Leg.read s (legPtrAt p idx)).side)
    (h : settleAndRefreshLeg d m p idx slot ab s = .ok ret t) :
    ret = 0 ∧ uncovered ret.toNat (Market.read s m).buffer.toNat = 0 := by
  let M := Market.read s m
  let L := Leg.read s (legPtrAt p idx)
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p idx) (Dex.read s d) M (PortfolioHeader.read s p) L := Ctx.init
  change L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
    L.entryK.toNat ≤ TypedChainComposition.kSideOf M L.side at nonloss
  have zero : ret = 0 := by
    unfold settleAndRefreshLeg at h
    ctx_peel h
    by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
    · simp only [hc, ↓reduceIte] at h
      ctx_peel h
      generalize hks : s.readU64
        (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = ks at h
      have mark : ks.toNat = TypedChainComposition.kSideOf M L.side := by
        rw [← hks, debt_kSide_read]
        exact debt_kSide_nat _ _
      have order : L.entryK.toNat ≤ ks.toNat := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        rcases nonloss with flat | raw | gain
        · exact (hc.1 flat).elim
        · exact (UInt64.pos_iff_ne_zero.mp hc.2 raw).elim
        · omega
      by_cases hg : ks > L.entryK
      · simp only [hg, ↓reduceIte] at h
        bdn rg s1 hgain
        bdn pn s2 hcredit
        exact debt_finK_return h
      · simp only [hg, ↓reduceIte] at h
        have hn : ¬ L.entryK > ks := fun hh => by
          have less := UInt64.lt_iff_toNat_lt.mp hh
          omega
        simp only [hn, ↓reduceIte] at h
        exact debt_finK_return h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact debt_tailK_return h
  exact ⟨zero, by simp [uncovered, zero]⟩

/-- Changing the two marks changes each side by its complete raw basis. -/
theorem debt_sideUnreal_shift (side : UInt8) (legs : List Leg) (k k' : Nat) :
    sideUnreal side k' legs = sideUnreal side k legs + (sideRaw side legs : Int) * ((k : Int) - k') := by
  unfold sideUnreal sideRaw PureChainInvariants.sumBy
  induction legs.filter (·.side == side) with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, legUnreal, ih, Int.mul_sub]
    omega

/-- The rounded loser payment covers the winner payment for balanced open interest. -/
theorem debt_oracle_rounding (oi rw rl delta : Nat) (_hw : oi ≤ rw) (hl : oi ≤ rl) :
    rw * TypedCoreExactRules.gainK oi rw delta ≤ rl * TypedCoreExactRules.lossK oi rl delta := by
  apply Nat.le_trans (m := oi * delta)
  · unfold TypedCoreExactRules.gainK
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_comm rw _ ▸ Nat.div_mul_le_self _ _
  · unfold TypedCoreExactRules.lossK
    split
    · exact Nat.mul_le_mul_right _ hl
    · exact Nat.mul_comm rl _ ▸ TypedAdlSafety.le_ceilDivN_mul (by omega)

/-- Direct handler bridge. Completeness connects the supplied legs to the kernel's raw totals. -/
theorem compiled_updateOracle_preserves_debt {input : Ptr} {s t : SvmState}
    {legs : List Leg} {U : Nat}
    (lo : 400 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ne : s.stackSp - 40 ≠ 0)
    (run : Core.SimpleOps.handleUpdateOracle input s = .ok () t) :
    ∃ (acct auth : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (acct, auth, ix, program) s ∧
      (let m := Market.read s acct.dataPtr
       SpanValid acct.dataPtr Market.size → SpanValid ix.ptr ix.len →
       m.oiLong = m.oiShort → m.oiLong.toNat ≤ m.rawBasisLong.toNat →
       m.oiShort.toNat ≤ m.rawBasisShort.toNat →
       m.rawBasisLong.toNat = sideRaw SIDE_LONG legs →
       m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs →
       FrontedDebtInv m legs U → FrontedDebtInv (Market.read t acct.dataPtr) legs U) := by
  obtain ⟨acct, auth, ix, program, parsed, rules⟩ :=
    TypedCoreExactRules.handleUpdateOracle_funding_and_snap input s t lo hi ne run
  refine ⟨acct, auth, ix, program, parsed, ?_⟩
  dsimp only
  intro hv hix balanced longBound shortBound longRaw shortRaw inv
  have r := rules hv hix
  have marks := r.2.2.2.2.2.2.2.2.2.1
  have keep := r.2.2.2.2.2.2.2.2.2.2
  have net : poolNet (Market.read t acct.dataPtr) = poolNet (Market.read s acct.dataPtr) := by
    have eqR := congrArg Market.realizedPool keep
    have eqP := congrArg Market.totalPosPnl keep
    have eqF := congrArg Market.insFronted keep
    simp only at eqR eqP eqF
    simp only [poolNet, eqR, eqP, eqF]
  apply frontedDebtInv_preserved_step (a := ⟨Market.read s acct.dataPtr, legs, U⟩)
    (b := ⟨Market.read t acct.dataPtr, legs, U⟩) _ inv
  refine .unchanged (Int.le_of_eq net.symm) ?_ rfl
  dsimp only
  unfold unrealLong unrealShort
  rw [debt_sideUnreal_shift SIDE_LONG legs (Market.read s acct.dataPtr).kLong.toNat
      (Market.read t acct.dataPtr).kLong.toNat,
    debt_sideUnreal_shift SIDE_SHORT legs (Market.read s acct.dataPtr).kShort.toNat
      (Market.read t acct.dataPtr).kShort.toNat,
    ← longRaw, ← shortRaw]
  let price := s.readU64 (ix.ptr + 1)
  let pre := Market.read s acct.dataPtr
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let n := TypedCoreExactRules.oracleNet price pre.markPrice (diff * K_SCALE)
    (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))
  change TypedCoreExactRules.KUpdate pre n.1 n.2 _ _ at marks
  rcases marks with ⟨zero, long, short⟩
  by_cases hz : n.2 = 0
  · obtain ⟨hl, hs⟩ := zero hz
    rw [hl, hs]
    simp only [pre, Int.sub_self, Int.mul_zero, Int.add_zero]
    exact Int.le_refl _
  · cases hd : n.1
    · obtain ⟨hs, hl, bound⟩ := short hz hd
      have rounded := Int.ofNat_le.mpr (debt_oracle_rounding
        (Market.read s acct.dataPtr).oiShort.toNat _ _ n.2.toNat
        shortBound (balanced ▸ longBound))
      dsimp only [pre] at hs hl bound
      rw [hs, hl, Int.ofNat_sub bound]
      simp only [balanced, Int.natCast_add, Int.natCast_mul] at rounded ⊢
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      omega
    · obtain ⟨hl, hs, bound⟩ := long hz hd
      have rounded := Int.ofNat_le.mpr (debt_oracle_rounding
        (Market.read s acct.dataPtr).oiLong.toNat _ _ n.2.toNat
        longBound (balanced.symm ▸ shortBound))
      dsimp only [pre] at hs hl bound
      rw [hl, hs, Int.ofNat_sub bound]
      simp only [balanced, Int.natCast_add, Int.natCast_mul] at rounded ⊢
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      omega

/-- The four compiled cash handlers preserve debt, including historical U, at transaction commit. -/
theorem compiled_insBufCashOp_preserves_debt
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {t : SvmState} {legs : List Leg} {U : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (ne22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleDepositBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t ∨
      Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () t) :
    ∃ (b : TxSlotBundle c metas sg ix pid 7) (after : ChainAcct),
      c.accts (b.key 1) = some (b.acct 1) ∧
      (commitTx c metas sg t).accts (b.key 1) = some after ∧
      (FrontedDebtInv (mktOf (b.acct 1)) legs U → FrontedDebtInv (mktOf after) legs U) := by
  rcases run with run | run | run | run
  · obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
      TypedVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    refine ⟨b, after, pre.stPresent, post, ?_⟩
    intro inv
    change FrontedDebtInv (Market.readBytes after.data) legs U
    change Market.readBytes after.data = _ at read
    rw [read]
    exact inv
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ :=
      TypedVaultSpecs.handleWithdrawInsurance_gen bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    refine ⟨b, after, pre.stPresent, post, ?_⟩
    intro inv
    change FrontedDebtInv (Market.readBytes after.data) legs U
    change Market.readBytes after.data = _ at read
    rw [read]
    exact inv
  · obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
      TypedVaultSpecs.handleDepositBuffer_gen_noWrap bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    refine ⟨b, after, pre.stPresent, post, ?_⟩
    intro inv
    change FrontedDebtInv (Market.readBytes after.data) legs U
    change Market.readBytes after.data = _ at read
    rw [read]
    exact inv
  · obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ :=
      TypedVaultSpecs.handleWithdrawBuffer_gen bounds policy ne22 run
    obtain ⟨after, post, -, -, read⟩ := result.stateCommit
    refine ⟨b, after, pre.stPresent, post, ?_⟩
    intro inv
    change FrontedDebtInv (Market.readBytes after.data) legs U
    change Market.readBytes after.data = _ at read
    rw [read]
    exact inv

/-- The existing compiled refresh invariant supplies the seniority mutex after settlement. -/
theorem compiled_refresh_potMutex {d m p : Ptr} {idx slot ret : UInt64} {ab : Bool}
    {s t : SvmState} (pf : PFrame d m p) (hi : idx.toNat < 8)
    (room : StackRoom s (40 + 8 + 8))
    (firewall : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p idx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (winner : ∀ pp sa sb x, StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok x sb → StackStep sa sb 8)
    (inv : MktGlobalInv (Market.read s m)) (buckets : DexBucketsConserved (Dex.read s d))
    (run : settleAndRefreshLeg d m p idx slot ab s = .ok ret t) : PotMutex (Market.read t m) := by
  obtain ⟨dex, market, header, leg, ctx, keep, -⟩ :=
    InvMkt.settleAndRefreshLeg_preserves_inv pf hi slot ab s t ret rfl rfl rfl rfl
      room firewall winner inv buckets run
  rw [ctx.rm]
  exact globalInv_potMutex keep.1

/-- Fronting caps are event bounds, independent of the historical bad-debt invariant. -/
theorem compiled_fronting_event_cap {pid : Pubkey} {signers : List Pubkey} {m n : ChainAcct}
    (law : TypedInsuranceSpecs.MktInsStepLaw pid signers m n)
    (before : TypedInsuranceSpecs.isLiveMktAcct pid m) (after : TypedInsuranceSpecs.isLiveMktAcct pid n)
    (zero : TypedCoreLiveOpsDischarge.ResolvedFrontedZero m)
    (fronting : (TypedInsuranceSpecs.acctMktInsFronted m).toNat <
      (TypedInsuranceSpecs.acctMktInsFronted n).toNat) :
    (TypedInsuranceSpecs.acctMktInsFronted n).toNat * 10000 ≤
      ((TypedInsuranceSpecs.acctMktInsurance n).toNat + (TypedInsuranceSpecs.acctMktInsFronted n).toNat) *
        (TypedInsuranceSpecs.acctMktMaxFrontBps m).toNat :=
  TypedCorePoolNavComplete.mktInsStepLaw_fronting_event_cap law before after zero fronting

/-- Raw-basis completeness, rather than balanced OI, suffices at wind-down exit. -/
theorem zero_raw_unreal {m : Market} {legs : List Leg}
    (longRaw : m.rawBasisLong.toNat = sideRaw SIDE_LONG legs)
    (shortRaw : m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs)
    (longZero : m.rawBasisLong = 0) (shortZero : m.rawBasisShort = 0) :
    unrealLong m legs = 0 ∧ unrealShort m legs = 0 := by
  have zero (side : UInt8) (k : Nat) (raw : sideRaw side legs = 0) : sideUnreal side k legs = 0 := by
    unfold sideUnreal
    have each : ∀ l ∈ legs.filter (fun l => l.side == side), l.rawBasis.toNat = 0 := by
      intro l hl
      have mem : l.rawBasis.toNat ∈ (legs.filter (fun l => l.side == side)).map
          (fun l => l.rawBasis.toNat) := List.mem_map.mpr ⟨l, hl, rfl⟩
      unfold sideRaw PureChainInvariants.sumBy at raw
      exact (List.sum_eq_zero_iff_forall_eq_nat.mp raw) _ mem
    have hm := List.map_congr_left (l := legs.filter (fun l => l.side == side))
      (f := legUnreal k) (g := fun _ => (0 : Int)) (fun l hl => by
      simp [legUnreal, each l hl])
    rw [hm]
    induction legs.filter (fun l => l.side == side) with
    | nil => rfl
    | cons l ls ih => simpa using ih
  exact ⟨zero SIDE_LONG _ (by simpa [longZero] using longRaw.symm),
    zero SIDE_SHORT _ (by simpa [shortZero] using shortRaw.symm)⟩

theorem resolve_fronted_bound {m : Market} {legs : List Leg} {U : Nat}
    (inv : FrontedDebtInv m legs U) (mutex : PotMutex m)
    (unreal : unrealLong m legs = 0 ∧ unrealShort m legs = 0) :
    m.insFronted.toNat ≤ U ∧
      (0 < m.insFronted.toNat → m.insFronted.toNat + m.totalPosPnl.toNat ≤ U ∧
        (resolvedMarketOf m).resolvedNum = 0) := by
  have positive (h : 0 < m.insFronted.toNat) :
      m.insFronted.toNat + m.totalPosPnl.toNat ≤ U ∧ (resolvedMarketOf m).resolvedNum = 0 := by
    obtain ⟨zero, num, -⟩ := resolveMarket_fronted_implies_zero_realized mutex h
    have scaled := inv
    simp only [FrontedDebtInv, zero, UInt64.toNat_zero, Int.natCast_zero, Int.zero_add,
      unreal.1, unreal.2, Int.add_zero] at scaled
    have unscaled := Int.le_of_mul_le_mul_right scaled (show (0 : Int) < D by decide)
    exact ⟨by omega, num⟩
  refine ⟨?_, positive⟩
  by_cases h : 0 < m.insFronted.toNat
  · have bound := (positive h).1
    omega
  · omega

/-- A chain-level historical invariant also binds each raw-basis aggregate to its legs. -/
def MarketDebtHistory (c : Chain) (pid : Pubkey) (legs : Pubkey → List Leg) (U : Pubkey → Nat) : Prop :=
  ∀ key a, c.accts key = some a → IsMktAcct pid a →
    FrontedDebtInv (mktOf a) (legs key) (U key) ∧ PotMutex (mktOf a) ∧
      (mktOf a).rawBasisLong.toNat = sideRaw SIDE_LONG (legs key) ∧
      (mktOf a).rawBasisShort.toNat = sideRaw SIDE_SHORT (legs key)

theorem dustSweep_num_fronted (a b c : Bool) (dex : Dex) (m : Market) :
    (TypedDustRouting.dustSweepSpec a b c dex m).2.resolvedNum = m.resolvedNum ∧
      (TypedDustRouting.dustSweepSpec a b c dex m).2.insFronted = 0 := by
  have residual (d : Dex) (n : Market) :
      (TypedDustRouting.stageResidual a c d n).2.resolvedNum = n.resolvedNum := by
    unfold TypedDustRouting.stageResidual
    repeat' split
    all_goals rfl
  have insurance (d : Dex) (n : Market) :
      (TypedDustRouting.stageOrphanIns a c d n).2.resolvedNum = n.resolvedNum ∧
        (TypedDustRouting.stageOrphanIns a c d n).2.insFronted = 0 := by
    unfold TypedDustRouting.stageOrphanIns
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have buffer (d : Dex) (n : Market) :
      (TypedDustRouting.stageOrphanBuf a b c d n).2.resolvedNum = n.resolvedNum ∧
        (TypedDustRouting.stageOrphanBuf a b c d n).2.insFronted = n.insFronted := by
    unfold TypedDustRouting.stageOrphanBuf
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  unfold TypedDustRouting.dustSweepSpec
  exact ⟨(buffer _ _).1.trans ((insurance _ _).1.trans (residual _ _)),
    (buffer _ _).2.trans (insurance _ _).2⟩

theorem compiled_sweep_num_fronted {d m p : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (resolved : (Market.read s m).status = STATUS_RESOLVED)
    (zero : (Market.read s m).insFronted = 0)
    (run : sweepResolvedDust d m s = .ok () t) :
    (Market.read t m).resolvedNum = (Market.read s m).resolvedNum ∧
      (Market.read t m).insFronted = 0 := by
  by_cases pos : (Market.read s m).totalPosPnl = 0
  · have eqM := (TypedDustRouting.resolved_dust_routing_exhaustive pf rfl rfl rfl pos resolved run).1.2
    rw [eqM]
    exact dustSweep_num_fronted _ _ _ _ _
  · have f := pf.leg (i := 0) (by decide)
    have c := (Ctx.init : Ctx s s d m p (legPtrAt p 0) _ _ _ _)
    unfold sweepResolvedDust at run
    ctx_peel run
    split at run
    · rename_i h
      exact (pos (eq_of_beq h)).elim
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨rfl, zero⟩

/-- The actual compiled write-off, including the zero-claim sweep branch.
The intermediate state is the real state immediately before `sweepResolvedDust`.
-/
theorem resolveMarket_fronted_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    ∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix pid) (d m : ChainAcct) (mid : SvmState),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
      (mktOf m).insFronted.toNat ≤ U b.mktKey ∧
      (0 < (mktOf m).insFronted.toNat →
        (mktOf m).insFronted.toNat + (mktOf m).totalPosPnl.toNat ≤ U b.mktKey ∧
        (Market.read t b.mktData).resolvedNum = 0) ∧
      Market.read mid b.mktData = resolvedMarketOf (mktOf m) ∧
      (Market.read t b.mktData).insFronted = 0 ∧
      sweepResolvedDust b.dexData b.mktData mid = .ok () t := by
  have effect := TypedSimpleSpecs.resolveMarket_effect bounds run
  obtain ⟨v, d0, m0, -, hm0, -, -, -, -, rawLong, rawShort, -⟩ := effect.1
  obtain ⟨b, d, m, mid, hd, hm, -, market, -, pf, -, -, read, sweep⟩ := effect.2
  have same : m0 = m := Option.some.inj (hm0.symm.trans hm)
  subst m0
  obtain ⟨inv, mutex, longRaw, shortRaw⟩ := history b.mktKey m hm market
  have zero := zero_raw_unreal longRaw shortRaw rawLong rawShort
  have bound := resolve_fronted_bound inv mutex zero
  change Market.read mid b.mktData = resolvedMarketOf (mktOf m) at read
  have status : (Market.read mid b.mktData).status = STATUS_RESOLVED := by
    rw [read]
    rfl
  have frontZero : (Market.read mid b.mktData).insFronted = 0 := by
    rw [read]
    rfl
  have swept := compiled_sweep_num_fronted pf status frontZero sweep
  refine ⟨b, d, m, mid, hd, hm, bound.1, ?_, read, swept.2, sweep⟩
  intro fronted
  exact ⟨(bound.2 fronted).1, swept.1.trans ((congrArg Market.resolvedNum read).trans (bound.2 fronted).2)⟩

/-- Direct dispatch version: opcode 16 selects the same compiled handler. -/
theorem dispatch_resolveMarket_fronted_le_uncovered_debt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {t : SvmState} {legs : Pubkey → List Leg} {U : Pubkey → Nat}
    {n : UInt64} {first : AccountView} {slice : LeanSVM.ByteSlice} {program : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parse : LeanSVM.Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix pid) =
      .ok (n, first, slice, program) (serializeTx c metas signers ix pid))
    (length : 1 ≤ slice.len.toNat)
    (opcode : (serializeTx c metas signers ix pid).readU8 slice.ptr = 16)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t)
    (history : MarketDebtHistory c pid legs U) :
    type_of% (resolveMarket_fronted_le_uncovered_debt bounds
      (show Core.SimpleOps.handleResolveMarket ACC_MEM_LO
        (serializeTx c metas signers ix pid) = .ok () t from by
          rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
          exact run) history) := by
  rw [TypedChainComposition.dispatch_eq_route parse length, opcode] at run
  exact resolveMarket_fronted_le_uncovered_debt bounds run history

end Percolator.Verify.TypedResolveFrontedDebt

#print axioms Percolator.Verify.TypedResolveFrontedDebt.resolveMarket_fronted_implies_zero_realized
#print axioms Percolator.Verify.TypedResolveFrontedDebt.frontedDebtInv_preserved_step
#print axioms Percolator.Verify.TypedResolveFrontedDebt.frontedDebtInv_trace
#print axioms Percolator.Verify.TypedResolveFrontedDebt.resolveMarket_fronted_le_uncovered_debt
#print axioms Percolator.Verify.TypedResolveFrontedDebt.dispatch_resolveMarket_fronted_le_uncovered_debt

#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_settleAndRefreshLeg_preserves_debt
#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_settleAndRefreshLeg_noSat_preserves_debt
#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_settleAndRefreshLeg_uncovered_zero
#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_settleAndRefreshLeg_nonloss_shortfall_zero
#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_updateOracle_preserves_debt
#print axioms Percolator.Verify.TypedResolveFrontedDebt.compiled_insBufCashOp_preserves_debt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveFrontedDebt."
