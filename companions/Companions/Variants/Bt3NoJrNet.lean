/-
  Companions.BufferTranche
  Creator first-loss tranche INSIDE a market's buffer (risk-v22.md §5.4; Khubair PROD-005: required, not optional).
  A companion over UNMODIFIED Toly Core (`percolator-lean` d8dee78) and UNMODIFIED Toly InsuranceModule (IM).

  Facts it builds on (all read at the pin):
  - Bad debt beyond a liquidated trader's capital is charged to `Market.buffer` (`B_m`) and nothing else
    (`Core/Kernels.lean:697-707`); an empty buffer winds the market down (`:810-813`).
  - `B_m` is owned by the market's immutable `bufferAuth`, which the launcher pins to Toly's IM kind-1 pool
    PDA (IM:444). That pool is a plain pro-rata share pool: it cannot know about tranches.
  - So the tranche sits ABOVE the pool as a DEPOSITOR: the tranche PDA `["btrn", cfg, bump]` is the only IM
    depositor of this program (one IM receipt) and keeps a ledger of two classes over the NAV of that receipt:
      senior = stakers (per-user `TrancheReceipt`, shares), junior = the market creator (no shares, a value).
  - NAV is never trusted from our own books: `V = floor(receiptShares * Market.buffer / pool.totalShares)` is
    read live from IM + Core state, and the ledger is re-settled to it (`settle`) before and after every op,
    so `sv + jv = V` holds after every instruction (theorem `settle_conserves`).

  Waterfall (the creator's first loss):
  - a loss (V below the books) hits JUNIOR first, down to 0, and only then SENIOR (`settle_junior_first`,
    `settle_loss_within_junior`);
  - a gain first restores the senior deficit (`claim - sv`), then the junior deficit (`jclaim - jv`, v2), then
    `seniorGainBps` of the rest goes to senior (staker yield) and the remainder to junior (the creator's pay);
  - senior deposits need `(jv - jPending) * 10000 >= juniorMinBps * (sv + d)` (a real cushion, `ratio_iff`), and a
    junior ticket may not break the same ratio, at request or at completion;
  - every exit is a TICKET: request, wait `exitDelay` (`juniorDelay >= exitDelay` for the junior) slots, complete
    within `exitWindow` slots or the ticket expires (v2). The shares keep absorbing losses while pending; the moment a
    leaver stops being exposed is fixed `delay` slots ahead to within `exitWindow` slots (`ticket_no_standing_option`), so
    a matured ticket cannot be held as a standing option and fired when bad debt becomes visible. A senior exit pays
    `min(value now, value at request)` (`senior_exit_capped`); a junior request must already leave the cushion intact.

  v2 (council lean-buffertranche-r1, all 7 findings): ticket expiry window + value cap (#1, #2); Init floors
  `juniorMinBps >= 1000`, `exitDelay >= 20`, `juniorDelay >= exitDelay`, `1 <= exitWindow <= exitDelay/4` (#1); the
  DepositSenior cushion ignores junior capital queued to leave; no senior deposit while the senior class has an open
  deficit (#3); Core / IM / launcher program ids pinned once per cluster by the upgrade authority (`InitPins`, #4);
  direct IM stakers in the same pool never leave the tranche below a tranche-only pool (`foreign_stakers_never_hurt`, #5);
  multi-step and exit-timing theorems (#6); gains restore the junior after the senior deficit, and no longer accrue to the
  dead shares once every staker left (#7).

  v3 (council lean-buffertranche-r2, veto: a FRESH ticket opened after bad debt is visible still exited before Core charged it).
  Core charges a bankrupt leg's shortfall to `Market.buffer` only when the leg is settled by Liquidate mode 0 / ClearDeadLeg
  (`Core/Kernels.lean:793-822`), and nothing bounds how long that takes. So no delay can protect the stayers, and v3 stops reading
  the uncharged buffer as the value. Every payout and every cushion check (CompleteExit, JuniorRequest, JuniorComplete,
  DepositSenior) uses the NET view: the books as they will be once Core charges the market's pending shortfall, junior first
  (`netView`, theorems `net_view_junior_first`, `senior_exit_commutes_with_charge`, `junior_exit_commutes_with_charge`,
  `net_cushion_survives_charge`). The pending shortfall is Core's own figure: per open leg `max(0, loss - posPnl - capital -
  lockedMm)` (`settleFirewallLoss`, `Kernels.lean:761-781`), summed over trailing Core portfolios that must hold ALL of the market's
  open legs (`== Market.activeLegs`, else 1084). A pending loss never blocks an exit, it only prices it. Exits complete only on a
  fresh oracle while the market is ACTIVE (1086); anyone can wind down a stale market (`Core/SimpleOps.lean:272-284`). Also: a
  senior deposit is refused while the pending loss reaches into the senior class (1085); the exit cap is the claim share at
  request (r2 #6); a junior deposit first fills the open junior deficit (r2 #2); InitPins and InitTranche accept only the canonical
  pins PDA (r2 #5).

  Limits (documented, not hidden): the IM pool must have cooldown 0 and withdraw delay 0 (its single receipt per depositor
  cannot queue many users; the delay lives here), so direct IM stakers exit instantly (they are never counted as
  protection); the sweep must fit in one transaction (about 45 portfolios on CompleteExit, 64 account keys minus the fixed
  ones), so above that many open legs exits and senior deposits wait until legs close; shared free capital is counted in full
  as in Core's bankrupt probe (`TradeAndLiqOps.lean:97-111`), so a loss another market's leg later takes from that capital is
  priced when that leg settles; a price move not yet cranked inside the ticket delay is still the leaver's exposure (bounded by
  exitWindow / (delay + exitWindow)); one pending exit per receipt; cfg is immutable after init; the junior is exactly the
  launcher record's creator; no proof that the UInt64 runtime equals the Nat model (tested).

  Instructions (1-byte opcode):
   0 InitTranche   1 DepositSenior   2 DepositJunior   3 Sync (permissionless)
   4 RequestExit   5 CompleteExit    6 CancelExit
   7 JuniorRequestExit   8 JuniorCompleteExit   9 JuniorCancelExit   10 CloseReceipt   11 InitPins (v2)
  v3 trailing accounts (the sweep): CompleteExit `15..`, JuniorRequest `5..`, JuniorComplete `14..`, DepositSenior `15..`.
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.InsuranceModule

/-! ### Pure ledger model and its proofs (0 `sorry`, 0 custom axioms)

  Mirrors the runtime in `applySettle`, `seniorMint`, `seniorRedeem` over `Nat`. All numbers are token atoms. -/
namespace Companions.Variants.Bt3NoJrNet

structure Led where
  sv : Nat      -- senior class value
  claim : Nat   -- senior claim (restore target): sv ≤ claim
  jv : Nat      -- junior value
  jclaim : Nat  -- junior restore target (v2, council r1 #7): jv ≤ jclaim
deriving Repr

/-- Senior part (bps `g`) of a gain remainder `rem`, rounded down. -/
def sgOf (rem g : Nat) : Nat := rem * g / 10000

theorem sgOf_le (rem g : Nat) (h : g ≤ 10000) : sgOf rem g ≤ rem := by
  unfold sgOf
  apply Nat.div_le_of_le_mul
  calc rem * g ≤ rem * 10000 := Nat.mul_le_mul_left rem h
    _ = 10000 * rem := Nat.mul_comm rem 10000

/-- Re-attribute the live NAV `V` to the two classes. `g` = senior share (bps) of gains above the deficits.
    `hasSenior` = REAL senior shares exist (more than the dead shares; otherwise a gain has no senior holder and goes to
    junior, council r1 #7). Gain order (v2): restore the senior deficit `claim - sv`, then the junior deficit
    `jclaim - jv`, then split the rest `g` / `10000 - g`. -/
def settle (hasSenior : Bool) (g : Nat) (L : Led) (V : Nat) : Led :=
  if V < L.sv + L.jv then
    let loss := L.sv + L.jv - V
    let dj := min L.jv loss
    { sv := L.sv - (loss - dj), claim := L.claim, jv := L.jv - dj, jclaim := L.jclaim }
  else
    let gain := V - (L.sv + L.jv)
    if hasSenior then
      let r1 := min gain (L.claim - L.sv)
      let r2 := min (gain - r1) (L.jclaim - L.jv)
      let rem := gain - r1 - r2
      let sg := sgOf rem g
      { sv := L.sv + r1 + sg, claim := L.claim + sg, jv := L.jv + r2 + (rem - sg), jclaim := L.jclaim + (rem - sg) }
    else
      let r2 := min gain (L.jclaim - L.jv)
      { sv := L.sv, claim := L.claim, jv := L.jv + gain, jclaim := L.jclaim + (gain - r2) }

/-- **THEOREM 1 (`settle_conserves`)**: after settling, the two classes add up to exactly the live NAV. -/
theorem settle_conserves (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000) :
    (settle hs g L V).sv + (settle hs g L V).jv = V := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- **THEOREM 2 (`settle_sv_le_claim`)**: the senior value never exceeds the senior claim. -/
theorem settle_sv_le_claim (hs : Bool) (g : Nat) (L : Led) (V : Nat) (_hg : g ≤ 10000)
    (hinv : L.sv ≤ L.claim) :
    (settle hs g L V).sv ≤ (settle hs g L V).claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      omega

/-- **THEOREM 2b (`settle_jv_le_jclaim`)**: the junior value never exceeds its restore target. -/
theorem settle_jv_le_jclaim (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hinv : L.jv ≤ L.jclaim) :
    (settle hs g L V).jv ≤ (settle hs g L V).jclaim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- **THEOREM 3 (`settle_junior_first`)**: the creator's first loss. If the senior value goes down, the junior
    value is already 0: seniors lose only after the junior is wiped out. -/
theorem settle_junior_first (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hlt : (settle hs g L V).sv < L.sv) :
    (settle hs g L V).jv = 0 := by
  unfold settle at *
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte] at hlt ⊢
    omega
  · simp only [h, ↓reduceIte] at hlt
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlt; omega
    · simp only [↓reduceIte] at hlt
      omega

/-- **THEOREM 4 (`settle_loss_within_junior`)**: a loss no bigger than the junior value leaves the senior
    value and claim untouched. -/
theorem settle_loss_within_junior (hs : Bool) (g : Nat) (L : Led) (V : Nat)
    (hv : V ≤ L.sv + L.jv) (hl : L.sv + L.jv - V ≤ L.jv) :
    (settle hs g L V).sv = L.sv ∧ (settle hs g L V).claim = L.claim := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · simp only [h, ↓reduceIte]
    constructor <;> first | omega | trivial
  · simp only [h, ↓reduceIte]
    have h0 : V - (L.sv + L.jv) = 0 := by omega
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> first | omega | trivial
    · simp only [↓reduceIte]
      simp [h0, sgOf]

/-- **THEOREM 5 (`settle_gain_monotone`)**: a gain never lowers either class. -/
theorem settle_gain_monotone (hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000)
    (hv : L.sv + L.jv ≤ V) :
    L.sv ≤ (settle hs g L V).sv ∧ L.jv ≤ (settle hs g L V).jv := by
  unfold settle
  by_cases h : V < L.sv + L.jv
  · omega
  · simp only [h, ↓reduceIte]
    cases hs
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have := sgOf_le (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv) -
        min (V - (L.sv + L.jv) - min (V - (L.sv + L.jv)) (L.claim - L.sv)) (L.jclaim - L.jv)) g hg
      omega

/-- **THEOREM 6 (`settle_idem`)**: settling to the books themselves changes nothing. -/
theorem settle_idem (hs : Bool) (g : Nat) (L : Led) :
    settle hs g L (L.sv + L.jv) = L := by
  unfold settle
  have h0 : ¬ (L.sv + L.jv < L.sv + L.jv) := Nat.lt_irrefl _
  simp only [h0, ↓reduceIte, Nat.sub_self]
  cases hs <;> simp [sgOf]

/-- **THEOREM 6b (`settle_round_trip_restores_junior`, council r1 #7 / Risk R3)**: with no senior deficit, a loss that stays
    within the junior followed by an equal recovery gives the junior back exactly what it lost, and the seniors get
    nothing of it (the junior is made whole before any split). -/
theorem settle_round_trip_restores_junior (hs : Bool) (g : Nat) (L : Led) (d : Nat)
    (hc : L.sv = L.claim) (hj : L.jv = L.jclaim) (hd : d ≤ L.jv) :
    settle hs g (settle hs g L (L.sv + L.jv - d)) (L.sv + L.jv) = L := by
  have h1 : settle hs g L (L.sv + L.jv - d) = { sv := L.sv, claim := L.claim, jv := L.jv - d, jclaim := L.jclaim } := by
    unfold settle
    by_cases h : L.sv + L.jv - d < L.sv + L.jv
    · simp only [h, ↓reduceIte]
      have e1 : L.sv + L.jv - (L.sv + L.jv - d) = d := by omega
      simp only [e1]
      have e2 : min L.jv d = d := Nat.min_eq_right hd
      simp only [e2, Nat.sub_self, Nat.sub_zero]
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [Nat.sub_zero, h, ↓reduceIte, Nat.sub_self]
      cases hs <;> simp [sgOf]
  rw [h1]
  unfold settle
  have hn : ¬ (L.sv + L.jv < L.sv + (L.jv - d)) := by omega
  simp only [hn, ↓reduceIte]
  have eg : L.sv + L.jv - (L.sv + (L.jv - d)) = d := by omega
  simp only [eg]
  cases hs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : min d (L.jclaim - (L.jv - d)) = d := Nat.min_eq_left (by omega)
    simp only [this, Nat.sub_self, Nat.add_zero]
    cases L; simp_all
  · simp only [↓reduceIte]
    have e0 : L.claim - L.sv = 0 := by omega
    simp only [e0, Nat.min_zero, Nat.sub_zero]
    have : min d (L.jclaim - (L.jv - d)) = d := Nat.min_eq_left (by omega)
    simp only [this, Nat.sub_self]
    cases L; simp_all [sgOf]

/-- Settle along a sequence of NAV observations (multi-op model: e.g. a run of charges and Syncs). -/
def settleSeq (hs : Bool) (g : Nat) : Led → List Nat → Led
  | L, [] => L
  | L, V :: Vs => settleSeq hs g (settle hs g L V) Vs

/-- **THEOREM 6c (`settleSeq_invariants`)**: along any sequence of NAV observations the ledger keeps
    `sv ≤ claim` and `jv ≤ jclaim`, and after a non-empty sequence `sv + jv` is the LAST observed NAV. -/
theorem settleSeq_invariants (hs : Bool) (g : Nat) (hg : g ≤ 10000) :
    ∀ (Vs : List Nat) (L : Led), L.sv ≤ L.claim → L.jv ≤ L.jclaim →
      (settleSeq hs g L Vs).sv ≤ (settleSeq hs g L Vs).claim ∧
      (settleSeq hs g L Vs).jv ≤ (settleSeq hs g L Vs).jclaim ∧
      (∀ v, Vs.getLast? = some v → (settleSeq hs g L Vs).sv + (settleSeq hs g L Vs).jv = v)
  | [], L, h1, h2 => by simp [settleSeq, h1, h2]
  | V :: Vs, L, h1, h2 => by
    have a := settle_sv_le_claim hs g L V hg h1
    have b := settle_jv_le_jclaim hs g L V hg h2
    obtain ⟨i1, i2, i3⟩ := settleSeq_invariants hs g hg Vs (settle hs g L V) a b
    refine ⟨i1, i2, ?_⟩
    intro v hv
    cases Vs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      simp only [settleSeq]
      exact settle_conserves hs g L V hg
    | cons W Ws =>
      simp only [settleSeq]
      apply i3
      simpa [List.getLast?_cons_cons] using hv

/-- **THEOREM 6d (`settleSeq_losses_within_junior`)**: a run of losses (each NAV at most the previous books) whose total
    stays within the junior never touches the senior value or claim: multi-step junior-first. -/
theorem settleSeq_losses_within_junior (hs : Bool) (g : Nat) :
    ∀ (Vs : List Nat) (L : Led), (∀ v ∈ Vs, L.sv ≤ v) →
      (∀ (i : Nat) (h : i + 1 < Vs.length), Vs[i + 1] ≤ Vs[i]) →
      (∀ v ∈ Vs.head?, v ≤ L.sv + L.jv) →
      (settleSeq hs g L Vs).sv = L.sv ∧ (settleSeq hs g L Vs).claim = L.claim
  | [], L, _, _, _ => by simp [settleSeq]
  | V :: Vs, L, hall, hdec, hhead => by
    have hV : V ≤ L.sv + L.jv := hhead V (by simp)
    have hsv : L.sv ≤ V := hall V (by simp)
    obtain ⟨e1, e2⟩ := settle_loss_within_junior hs g L V hV (by omega)
    have hconsv : (settle hs g L V).sv + (settle hs g L V).jv = V := by
      unfold settle
      have : V < L.sv + L.jv ∨ V = L.sv + L.jv := by omega
      rcases this with h | h
      · simp only [h, ↓reduceIte]; omega
      · have hn : ¬ V < L.sv + L.jv := by omega
        simp only [hn, ↓reduceIte]
        have : V - (L.sv + L.jv) = 0 := by omega
        cases hs <;> simp [this, sgOf] <;> omega
    have ih := settleSeq_losses_within_junior hs g Vs (settle hs g L V)
      (by intro v hv; rw [e1]; exact hall v (by simp [hv]))
      (by intro i hi; have := hdec (i + 1) (by simp; omega); simpa using this)
      (by
        intro v hv
        cases Vs with
        | nil => simp at hv
        | cons W Ws =>
          simp at hv; subst hv
          have := hdec 0 (by simp)
          simp at this
          omega)
    simp only [settleSeq]
    rw [ih.1, ih.2, e1, e2]
    exact ⟨rfl, rfl⟩

/-! #### Senior share and exit math -/

/-- Senior shares minted for `credit` at class value `sv` over `SS` shares (round down: no dilution). -/
def seniorMint (SS sv credit : Nat) : Nat := credit * SS / sv
/-- Value redeemed by burning `x` of `SS` senior shares at class value `sv` (round down). -/
def seniorRedeem (x SS sv : Nat) : Nat := x * sv / SS
/-- Claim removed by burning `x` of `SS` shares. -/
def claimOut (x SS claim : Nat) : Nat := x * claim / SS

/-- **THEOREM 7 (`mint_no_dilution`)**: a deposit never takes value from existing seniors. -/
theorem mint_no_dilution (SS sv credit : Nat) :
    seniorMint SS sv credit * sv ≤ credit * SS := by
  unfold seniorMint
  exact Nat.div_mul_le_self (credit * SS) sv

/-- **THEOREM 8 (`redeem_le_sv`)**: an exit never pays more than the class holds. -/
theorem redeem_le_sv (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) : seniorRedeem x SS sv ≤ sv := by
  unfold seniorRedeem
  have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
  have := Nat.div_le_div_right (c := SS) h
  rwa [Nat.mul_div_cancel_left sv hSS] at this

/-- **THEOREM 9 (`exit_stayers_nondecreasing`)**: staying seniors' value per share never falls on an exit. -/
theorem exit_stayers_nondecreasing (x SS sv : Nat) (hx : x ≤ SS) (hSS : 0 < SS) :
    (sv - seniorRedeem x SS sv) * SS ≥ sv * (SS - x) := by
  unfold seniorRedeem
  have hle : x * sv / SS ≤ sv := by
    have h : x * sv ≤ SS * sv := Nat.mul_le_mul_right sv hx
    have := Nat.div_le_div_right (c := SS) h
    rwa [Nat.mul_div_cancel_left sv hSS] at this
  have hDm : x * sv / SS * SS ≤ x * sv := Nat.div_mul_le_self (x * sv) SS
  have h1 : (sv - x * sv / SS) * SS + x * sv / SS * SS = sv * SS := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have h2 : sv * (SS - x) + sv * x = sv * SS := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx]
  have h3 : sv * x = x * sv := Nat.mul_comm sv x
  omega

/-- **THEOREM 10 (`exit_keeps_sv_le_claim`)**: burning shares keeps `sv ≤ claim` (the claim is cut pro rata, rounded down). -/
theorem exit_keeps_sv_le_claim (x SS sv claim : Nat) (hx : x ≤ SS) (hSS : 0 < SS) (h : sv ≤ claim) :
    sv - seniorRedeem x SS sv ≤ claim - claimOut x SS claim := by
  unfold seniorRedeem claimOut
  obtain ⟨d, hd⟩ : ∃ d, claim = sv + d := ⟨claim - sv, by omega⟩
  subst hd
  have h1 : x * (sv + d) / SS ≤ x * sv / SS + d := by
    have hxd : x * d ≤ SS * d := Nat.mul_le_mul_right d hx
    have : x * (sv + d) ≤ x * sv + d * SS := by
      rw [Nat.mul_add]; rw [Nat.mul_comm d SS]; exact Nat.add_le_add_left hxd _
    calc x * (sv + d) / SS ≤ (x * sv + d * SS) / SS := Nat.div_le_div_right this
      _ = x * sv / SS + d := Nat.add_mul_div_right _ _ hSS
  omega

/-! #### Junior cushion ratio -/

/-- The cushion rule: `jv` is at least `minBps` basis points of the senior value. -/
def ratioOk (jv sv minBps : Nat) : Prop := sv * minBps ≤ jv * 10000

/-- **THEOREM 11 (`ratio_iff`)**: the runtime test `sv ≤ floor(jv * 10000 / minBps)` is exactly the cushion rule,
    so the senior side is capped at `jv * 10000 / minBps` (`minBps > 0`). -/
theorem ratio_iff (jv sv minBps : Nat) (hm : 0 < minBps) :
    ratioOk jv sv minBps ↔ sv ≤ jv * 10000 / minBps := by
  unfold ratioOk
  exact (Nat.le_div_iff_mul_le hm).symm

/-- **THEOREM 12 (`senior_cap`)**: with a cushion `minBps > 0` the senior value never exceeds `jv * 10000 / minBps`. -/
theorem senior_cap (jv sv minBps : Nat) (hm : 0 < minBps) (h : ratioOk jv sv minBps) :
    sv ≤ jv * 10000 / minBps := (ratio_iff jv sv minBps hm).mp h

/-! #### v2 (council lean-buffertranche-r1): exit tickets that bind, capped exits, deposits with no open deficit -/

/-- A ticket requested at a slot that gives `unlock` may complete only in `[unlock, unlock + window]` (findings #1, #2). -/
def ticketLive (unlock window slot : Nat) : Prop := unlock ≤ slot ∧ slot ≤ unlock + window

/-- **THEOREM 13 (`ticket_no_standing_option`)**: a ticket requested at slot `r` with delay `D` and window `W` can only be
    completed at a slot in `[r + D, r + D + W]`. The moment a leaver stops being exposed is fixed `D` slots ahead to within
    `W` slots, so a matured ticket cannot be held as a standing option and fired when a loss becomes visible. -/
theorem ticket_no_standing_option (r D W s : Nat) (h : ticketLive (r + D) W s) : r + D ≤ s ∧ s - r ≤ D + W := by
  unfold ticketLive at h; omega

/-- **THEOREM 14 (`ticket_expired`)**: after the window the ticket is dead; a new one needs the full delay again. -/
theorem ticket_expired (unlock W s : Nat) (h : unlock + W < s) : ¬ ticketLive unlock W s := by
  unfold ticketLive; omega

/-- Init floors (v2): a real cushion, a delay, the junior never faster than the seniors, a window a quarter of the delay at most. -/
def paramsOk (minBps exitDelay juniorDelay window : Nat) : Prop :=
  1000 ≤ minBps ∧ minBps ≤ 10000 ∧ 20 ≤ exitDelay ∧ exitDelay ≤ juniorDelay ∧ 1 ≤ window ∧ 4 * window ≤ exitDelay

/-- **THEOREM 15 (`params_junior_not_faster`)**: under the Init floors the junior's earliest exit is never earlier, and its
    latest never later relative to its own unlock, than a senior ticket requested in the same slot. -/
theorem params_junior_not_faster (m e j w r : Nat) (h : paramsOk m e j w) : r + e ≤ r + j ∧ 0 < m ∧ 0 < e := by
  unfold paramsOk at h; omega

/-- Senior exit (v2): pay the smaller of the live value and the value snapshotted at request (`cap`); the claim is cut pro
    rata and never left below the value that stays (a capped exit leaves its surplus to the stayers). -/
def seniorExit (x SS sv claim cap : Nat) : Nat × Nat × Nat :=
  let out := min (x * sv / SS) cap
  let sv' := sv - out
  let claim' := max (claim - x * claim / SS) sv'
  (out, sv', claim')

/-- **THEOREM 16 (`senior_exit_capped`)**: a leaver never gets more than the value at request (gains while pending stay with
    the stayers) nor more than the live value (losses while pending are fully taken); the class conserves value and keeps
    `sv ≤ claim`. -/
theorem senior_exit_capped (x SS sv claim cap : Nat) (hx : x ≤ SS) (hSS : 0 < SS) :
    (seniorExit x SS sv claim cap).1 ≤ cap ∧ (seniorExit x SS sv claim cap).1 ≤ seniorRedeem x SS sv ∧
    (seniorExit x SS sv claim cap).1 + (seniorExit x SS sv claim cap).2.1 = sv ∧
    (seniorExit x SS sv claim cap).2.1 ≤ (seniorExit x SS sv claim cap).2.2 := by
  have hr := redeem_le_sv x SS sv hx hSS
  unfold seniorRedeem at hr
  unfold seniorExit seniorRedeem
  simp only
  refine ⟨Nat.min_le_right _ _, Nat.min_le_left _ _, ?_, Nat.le_max_right _ _⟩
  have : min (x * sv / SS) cap ≤ sv := Nat.le_trans (Nat.min_le_left _ _) hr
  omega

/-- **THEOREM 17 (`deposit_no_deficit`, finding #3)**: deposits are only taken while the senior class has no open deficit
    (`claim ≤ sv`), and then they leave none: every later restoration repays a loss the depositor's shares carried. -/
theorem deposit_no_deficit (sv claim credit : Nat) (hinv : sv ≤ claim) (hno : claim ≤ sv) :
    claim + credit - (sv + credit) = 0 := by omega

/-- **THEOREM 18 (`junior_exit_keeps_cushion`)**: a junior exit pays at most `min(pending, jv)` and, when it lands, the
    cushion still holds against the senior value (the runtime refuses it otherwise). -/
theorem junior_exit_keeps_cushion (pend jv sv minBps : Nat) (h : ratioOk (jv - min pend jv) sv minBps) :
    min pend jv ≤ jv ∧ sv * minBps ≤ (jv - min pend jv) * 10000 := ⟨Nat.min_le_right _ _, h⟩

/-- **THEOREM 19 (`foreign_stakers_never_hurt`, finding #5)**: direct IM stakers in the same pool never leave the tranche worse
    off than a tranche-only pool. `n` shares (tranche + dead) back `B`; `f` foreign shares back `Bf` at the same price
    (`Bf * n = f * B`); a charge `c ≤ B` lands. If the foreigners stayed, the tranche's `t` shares are worth at least what they
    are worth in a pool without them (if they ran before the charge, the pool IS the tranche-only pool). -/
theorem foreign_stakers_never_hurt (t n f B Bf c : Nat) (hn : 0 < n) (hp : Bf * n = f * B) (hc : c ≤ B) :
    t * (B - c) / n ≤ t * (B + Bf - c) / (n + f) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have key : (B - c) * (n + f) ≤ (B + Bf - c) * n := by
    have e1 : (B + Bf - c) * n = (B - c) * n + Bf * n := by
      rw [show B + Bf - c = (B - c) + Bf by omega, Nat.add_mul]
    rw [e1, hp, Nat.mul_add]
    have : (B - c) * f ≤ f * B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left f (Nat.sub_le B c)
    omega
  calc t * (B - c) / n * (n + f) ≤ t * (B - c) * (n + f) / n := by
        rw [Nat.le_div_iff_mul_le hn, Nat.mul_assoc, Nat.mul_comm (n + f) n, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = t * ((B - c) * (n + f)) / n := by rw [Nat.mul_assoc]
    _ ≤ t * ((B + Bf - c) * n) / n := Nat.div_le_div_right (Nat.mul_le_mul_left t key)
    _ = t * (B + Bf - c) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hn]

/-! #### v3 (council lean-buffertranche-r2): value every payout and cushion on the NET view, net of the pending bad debt

  Core charges bad debt to `Market.buffer` only when a bankrupt leg is settled by Liquidate mode 0 / ClearDeadLeg
  (`Core/Kernels.lean:793-822`), so between "the loss exists on chain" and "the buffer is charged" the gross NAV overstates
  both classes. v3 keeps the books on the gross NAV (`sv + jv = V`) and prices every exit, every junior request and every
  cushion check on `netView L p = settle L (V - p)`, where `p` is the tranche's share of the market's pending shortfall
  (proven complete against `Market.activeLegs`, runtime `pendingDebt`). -/

/-- The books as they will be once Core charges a pending loss `p` (junior first). -/
def netView (hs : Bool) (g : Nat) (L : Led) (p : Nat) : Led := settle hs g L (L.sv + L.jv - p)

/-- Closed form of a settle on a loss `p` (`p = 0` included). -/
theorem settle_loss_eq (hs : Bool) (g : Nat) (L : Led) (p : Nat) (hp : p ≤ L.sv + L.jv) :
    settle hs g L (L.sv + L.jv - p) =
      { sv := L.sv - (p - min L.jv p), claim := L.claim, jv := L.jv - min L.jv p, jclaim := L.jclaim } := by
  by_cases h0 : p = 0
  · subst h0
    have e : L.sv + L.jv - 0 = L.sv + L.jv := Nat.sub_zero _
    rw [e, settle_idem]
    cases L; simp
  · unfold settle
    have h : L.sv + L.jv - p < L.sv + L.jv := by omega
    simp only [h, ↓reduceIte]
    have e1 : L.sv + L.jv - (L.sv + L.jv - p) = p := by omega
    simp only [e1]

/-- **THEOREM 20 (`net_view_junior_first`)**: the net view takes a pending loss from the junior first. A pending loss that fits in
    the junior leaves the senior value untouched; otherwise the junior is 0 in the net view. -/
theorem net_view_junior_first (hs : Bool) (g : Nat) (L : Led) (p : Nat) (hp : p ≤ L.sv + L.jv) :
    (netView hs g L p).sv + (netView hs g L p).jv = L.sv + L.jv - p ∧
    (p ≤ L.jv → (netView hs g L p).sv = L.sv ∧ (netView hs g L p).jv = L.jv - p) ∧
    (L.jv < p → (netView hs g L p).jv = 0) := by
  unfold netView; rw [settle_loss_eq hs g L p hp]; simp only
  refine ⟨by omega, fun h => ⟨by omega, by omega⟩, fun h => by omega⟩

/-- **THEOREM 21 (`senior_exit_commutes_with_charge`, r2 veto)**: a senior who leaves BEFORE Core charges a pending loss `p` and a
    senior who leaves AFTER get exactly the same, and so do the stayers. The leaver burns `x` of `SS` shares at the net value
    (`out = x * netSv / SS`, the runtime's `min` with the cap only lowers it further); the books drop `out` from `sv`; then the
    charge lands (`settle` to the lower NAV). The result equals "charge first, then exit": nobody exits ahead of a loss that is on
    chain, fresh or held ticket alike. -/
theorem senior_exit_commutes_with_charge (hs : Bool) (g : Nat) (L : Led) (p out : Nat) (hp : p ≤ L.sv + L.jv)
    (hout : out ≤ (netView hs g L p).sv) :
    (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - p)).sv = (netView hs g L p).sv - out ∧
    (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - p)).jv = (netView hs g L p).jv := by
  have hN := settle_loss_eq hs g L p hp
  unfold netView at hout ⊢; rw [hN] at hout ⊢; simp only at hout ⊢
  have hp2 : p ≤ (⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ : Led).sv + (⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ : Led).jv := by
    show p ≤ (L.sv - out) + L.jv; omega
  have := settle_loss_eq hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ p hp2
  simp only at this; rw [this]; simp only
  have m1 := Nat.min_le_left L.jv p; have m2 := Nat.min_le_right L.jv p
  have m3 : min L.jv p = L.jv ∨ min L.jv p = p := by omega
  have m4 := Nat.min_le_left (L.jv - out) p; have m5 := Nat.min_le_right (L.jv - out) p
  have m6 : min (L.jv - out) p = L.jv - out ∨ min (L.jv - out) p = p := by omega
  generalize min L.jv p = m at *
  generalize min (L.jv - out) p = m' at *
  constructor <;> first | omega | trivial

/-- **THEOREM 22 (`junior_exit_commutes_with_charge`, r2 veto / Risk R2)**: the same for the creator. The junior pays out
    `out <= netJv` (the runtime pays `min(pending, netJv)`); then the charge lands. Seniors end exactly where they would if Core had
    charged first: the creator can never take value that a pending loss already claims. -/
theorem junior_exit_commutes_with_charge (hs : Bool) (g : Nat) (L : Led) (p out : Nat) (hp : p ≤ L.sv + L.jv)
    (hout : out ≤ (netView hs g L p).jv) :
    (settle hs g ⟨L.sv, L.claim, L.jv - out, L.jclaim⟩ (L.sv + (L.jv - out) - p)).sv = (netView hs g L p).sv ∧
    (settle hs g ⟨L.sv, L.claim, L.jv - out, L.jclaim⟩ (L.sv + (L.jv - out) - p)).jv = (netView hs g L p).jv - out := by
  have hN := settle_loss_eq hs g L p hp
  unfold netView at hout ⊢; rw [hN] at hout ⊢; simp only at hout ⊢
  have hp2 : p ≤ (⟨L.sv, L.claim, L.jv - out, L.jclaim⟩ : Led).sv + (⟨L.sv, L.claim, L.jv - out, L.jclaim⟩ : Led).jv := by
    show p ≤ L.sv + (L.jv - out); omega
  have := settle_loss_eq hs g ⟨L.sv, L.claim, L.jv - out, L.jclaim⟩ p hp2
  simp only at this; rw [this]; simp only
  have m1 := Nat.min_le_left L.jv p; have m2 := Nat.min_le_right L.jv p
  have m3 : min L.jv p = L.jv ∨ min L.jv p = p := by omega
  have m4 := Nat.min_le_left (L.jv - out) p; have m5 := Nat.min_le_right (L.jv - out) p
  have m6 : min (L.jv - out) p = L.jv - out ∨ min (L.jv - out) p = p := by omega
  generalize min L.jv p = m at *
  generalize min (L.jv - out) p = m' at *
  constructor <;> first | omega | trivial

/-- **THEOREM 23 (`net_cushion_survives_charge`)**: a cushion check passed on the net view still holds after the charge lands
    (the net view IS the post-charge books), so a senior deposit or junior exit admitted by v3 cannot leave the seniors with
    less protection than `juniorMinBps` once Core catches up. -/
theorem net_cushion_survives_charge (hs : Bool) (g : Nat) (L : Led) (p minBps : Nat)
    (h : ratioOk (netView hs g L p).jv (netView hs g L p).sv minBps) :
    ratioOk (settle hs g L (L.sv + L.jv - p)).jv (settle hs g L (L.sv + L.jv - p)).sv minBps := h

/-- Junior deposit (v3, council r2 #2): the credit first fills the open junior deficit, `jclaim' = max(jclaim, jv + credit)`. -/
def juniorDeposit (L : Led) (credit : Nat) : Led :=
  { L with jv := L.jv + credit, jclaim := max L.jclaim (L.jv + credit) }

/-- **THEOREM 24 (`junior_deposit_no_pump`, r2 #2)**: a re-deposit can never grow the restoration the junior is owed: the deficit
    after the deposit is the old deficit minus the credit (floored at 0). Self-dealt bad debt followed by a re-deposit therefore
    buys no priority on later gains. -/
theorem junior_deposit_no_pump (L : Led) (credit : Nat) :
    (juniorDeposit L credit).jclaim - (juniorDeposit L credit).jv = L.jclaim - L.jv - credit ∧
    (juniorDeposit L credit).jv ≤ (juniorDeposit L credit).jclaim := by
  unfold juniorDeposit; simp only
  constructor <;> first | omega | trivial

/-- Senior exit cap (v3, council r2 #6): the cap is the claim share at request, so restoring a loss the leaver's shares carried is
    paid to the leaver, while any gain above the claim at request stays with the stayers. -/
def claimCap (x SS claim : Nat) : Nat := x * claim / SS

/-- **THEOREM 25 (`claim_cap_keeps_restoration`, r2 #6)**: with no open deficit the claim cap is the value at request (gains while
    pending stay with the stayers); during a deficit it is at least the value at request, so a restoration while pending reaches the
    leaver, and the payout never exceeds the live value (losses while pending are fully taken, `senior_exit_capped`). -/
theorem claim_cap_keeps_restoration (x SS sv claim : Nat) (h : sv ≤ claim) :
    seniorRedeem x SS sv ≤ claimCap x SS claim ∧ (sv = claim → claimCap x SS claim = seniorRedeem x SS sv) := by
  unfold seniorRedeem claimCap
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_left x h), fun e => by rw [e]⟩

/-! ### Constants, error band 1060-1079, events 141-149 (specs/README.md) -/

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_BCFG : UInt32 := 0x46435442 -- "BTCF"
def MAGIC_BREC : UInt32 := 0x52525442 -- "BTRR"
def TAG_BTRN   : UInt32 := 0x6e727462 -- "btrn"
def MAGIC_PLMR : UInt32 := 0x524D4C50 -- "PLMR": the launcher's MarketRecord (Launcher.lean RecOff.magic)
def DEAD_SHARES : UInt64 := 1_000     -- first senior deposit locks these (anti-inflation, as IM:149)
def MAX_DELAY : UInt64 := 1_512_000
-- v2 Init floors (council lean-buffertranche-r1 #1; model `paramsOk`)
def MIN_JUNIOR_BPS : UInt64 := 1_000  -- the creator's cushion is at least 10% of the senior value
def MIN_EXIT_DELAY : UInt64 := 20     -- slots; and juniorDelay >= exitDelay, 1 <= exitWindow, 4 * exitWindow <= exitDelay
def MAGIC_BPIN : UInt32 := 0x4E495042 -- "BPIN": the program-id pins singleton
def TAG_BPIN   : UInt32 := 0x6e707462 -- "btpn"
/-- Rent-exempt minimum for the 104 B pins account: (128 + 104) * 3480 * 2 (CFG_RENT style of PositionCustody). -/
def PINS_RENT : UInt64 := 1_614_720
/-- `BPFLoaderUpgradeab1e11111111111111111111111` as 4 LE `UInt64` words (copy of PositionCustody). -/
def LOADER_UP_W0 : UInt64 := 0xb0a1884e91f6a802
def LOADER_UP_W1 : UInt64 := 0x2bae63f73e1510e2
def LOADER_UP_W2 : UInt64 := 0xd224c1163db9c200
def LOADER_UP_W3 : UInt64 := 0x00008004107a53c0

def EVT_INIT       : UInt64 := 141
def EVT_DEP_SENIOR : UInt64 := 142
def EVT_DEP_JUNIOR : UInt64 := 143
def EVT_SYNC       : UInt64 := 144
def EVT_REQ        : UInt64 := 145
def EVT_EXIT       : UInt64 := 146
def EVT_JR_REQ     : UInt64 := 147
def EVT_JR_EXIT    : UInt64 := 148
def EVT_CANCEL     : UInt64 := 149
-- v2: event 149 is also used for InitPins (tag 2 in the second word); the 141-149 band is full

namespace BErr
  def progMismatch   : UInt64 := 1060 -- percProg / imProg / launcher pins
  def pinMismatch    : UInt64 := 1061 -- an account differs from the one pinned in cfg
  def badPda         : UInt64 := 1062 -- tranchePda is not PDA["btrn", cfg, bump] (or signs at top level)
  def badStaging     : UInt64 := 1063 -- staging token account not fresh/ours/clean
  def badImReceipt   : UInt64 := 1064 -- IM receipt not fresh / not ours
  def badPool        : UInt64 := 1065 -- IM pool is not the market's kind-1 bufferAuth with cooldown 0 and delay 0
  def badRecord      : UInt64 := 1066 -- launcher record missing / not verified / other market
  def notJuniorOwner : UInt64 := 1067 -- junior must be the launcher record's creator
  def badParams      : UInt64 := 1068
  def ratioBreached  : UInt64 := 1069 -- the creator's cushion would fall below juniorMinBps
  def notOwner       : UInt64 := 1070 -- receipt owner / junior owner mismatch
  def timerActive    : UInt64 := 1071 -- exit ticket not matured
  def exitPending    : UInt64 := 1072 -- one pending exit per receipt
  def nothingPending : UInt64 := 1073
  def belowMin       : UInt64 := 1074 -- amount < minDeposit, or credit 0
  def wipedOut       : UInt64 := 1075 -- senior class value is 0 while shares exist: no new senior deposits
  def insufficient   : UInt64 := 1076
  def dustExit       : UInt64 := 1077 -- value too small to burn a whole IM share
  def birthMismatch  : UInt64 := 1078 -- read-back after a CPI disagrees / ledger invariant broken
  def minSharesNotMet : UInt64 := 1079
  -- v2 (band extension 1080-1089, council lean-buffertranche-r1)
  def ticketExpired  : UInt64 := 1080 -- exit ticket past unlock + exitWindow: request again
  def deficitOpen    : UInt64 := 1081 -- senior deposit while the senior class has an open deficit (claim > sv)
  def notUpgradeAuth : UInt64 := 1082 -- InitPins not signed by this program's upgrade authority
  def badPins        : UInt64 := 1083 -- pins account missing / not ours / not initialised / not the canonical PDA (v3)
  -- v3 (council lean-buffertranche-r2)
  def sweepIncomplete : UInt64 := 1084 -- the trailing portfolios do not hold ALL of the market's open legs (Market.activeLegs)
  def lossPending    : UInt64 := 1085 -- senior deposit while a pending (uncharged) loss reaches into the senior class
  def staleOracle    : UInt64 := 1086 -- exit completion while the ACTIVE market's oracle is stale (anyone may wind it down)
  def badPortfolio   : UInt64 := 1087 -- a trailing account is not a Core portfolio of this dex (or is a duplicate)
end BErr

/-! ### Exact byte offsets: `TrancheCfg` (480 B), `TrancheReceipt` (104 B), `Pins` (104 B); v2 appended fields -/

namespace CfgOff
  def size          : UInt64 := 480
  def magic         : UInt64 := 0   -- u32 "BTCF"
  def bump          : UInt64 := 4   -- u8 (PDA bump)
  def version       : UInt64 := 5   -- u8 (1)
  def percProg      : UInt64 := 8
  def imProg        : UInt64 := 40
  def pool          : UInt64 := 72
  def mkt           : UInt64 := 104
  def dex           : UInt64 := 136
  def mint          : UInt64 := 168
  def juniorOwner   : UInt64 := 200
  def launcherProg  : UInt64 := 232
  def mrec          : UInt64 := 264
  def staging       : UInt64 := 296
  def imReceipt     : UInt64 := 328
  def seniorGainBps : UInt64 := 360
  def juniorMinBps  : UInt64 := 368
  def exitDelay     : UInt64 := 376
  def juniorDelay   : UInt64 := 384
  def minDeposit    : UInt64 := 392
  def sv            : UInt64 := 400 -- senior class value (tokens)
  def claim         : UInt64 := 408 -- senior claim (restore target), sv <= claim
  def jv            : UInt64 := 416 -- junior value
  def seniorShares  : UInt64 := 424 -- includes DEAD_SHARES once seeded
  def jPending      : UInt64 := 432 -- junior exit ticket amount
  def jUnlock       : UInt64 := 440
  def lastSync      : UInt64 := 448 -- slot
  -- v2
  def exitWindow    : UInt64 := 456 -- slots a matured ticket stays completable (senior and junior)
  def jclaim        : UInt64 := 464 -- junior restore target, jv <= jclaim
  def jReqSlot      : UInt64 := 472 -- slot of the junior ticket request
end CfgOff

namespace RecOff
  def size      : UInt64 := 104
  def magic     : UInt64 := 0   -- u32 "BTRR" ("DEAD" once closed)
  def cfg       : UInt64 := 8
  def owner     : UInt64 := 40
  def shares    : UInt64 := 72  -- senior tranche shares
  def pending   : UInt64 := 80  -- shares in the exit ticket (not burned: still exposed)
  def unlock    : UInt64 := 88  -- slot the ticket matures
  def capVal    : UInt64 := 96  -- v2: value of the pending shares at request (the exit never pays more)
end RecOff

namespace PinsOff
  def size         : UInt64 := 104
  def magic        : UInt64 := 0   -- u32 "BPIN"
  def bump         : UInt64 := 4   -- u8
  def percProg     : UInt64 := 8   -- Toly's Core on this cluster
  def imProg       : UInt64 := 40  -- Toly's InsuranceModule on this cluster
  def launcherProg : UInt64 := 72  -- our Launcher on this cluster
end PinsOff

-- Launcher `MarketRecord` fields read here (Launcher.lean RecOff v3): verified u8@5, market@40, creator@72, size 256.
namespace LrecOff
  def minSize  : UInt64 := 208
  def verified : UInt64 := 5
  def market   : UInt64 := 40
  def creator  : UInt64 := 72
end LrecOff

theorem tranche_layout_sizes_valid :
    CfgOff.jReqSlot + 8 = CfgOff.size ∧ CfgOff.size % 8 == 0 ∧ CfgOff.lastSync + 8 = CfgOff.exitWindow ∧
    RecOff.capVal + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧ RecOff.unlock + 8 = RecOff.capVal ∧
    PinsOff.launcherProg + 32 = PinsOff.size ∧ PinsOff.size % 8 == 0 ∧
    CfgOff.percProg + 32 = CfgOff.imProg ∧ CfgOff.imReceipt + 32 = CfgOff.seniorGainBps ∧
    CfgOff.minDeposit + 8 = CfgOff.sv ∧ CfgOff.jUnlock + 8 = CfgOff.lastSync ∧
    RecOff.owner + 32 = RecOff.shares := by
  decide

/-! ### Runtime helpers -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["btrn", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array (shape of `Launcher.writeSplitSeeds`). -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_BTRN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (copy of `Launcher.verifyPda3`). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-- `acc`'s key equals the key stored in cfg at `off`. -/
@[noinline] def pin (acc : AccountView) (cData : Ptr) (off : UInt64) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (cData + off)) err

@[noinline] def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_BCFG) PErr.invalidMagic

@[noinline] def checkPda (cfg tranchePda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.bump) progId
    (AccountView.keyPtr tranchePda) BErr.badPda

@[noinline] def checkRecv (rec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr rec) RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr rec + RecOff.cfg) (AccountView.keyPtr cfg) BErr.pinMismatch

/-- Live NAV of the tranche's IM position: `floor(receiptShares * (Market.buffer - min(charge, buffer)) / pool.totalShares)`
    (v3: `charge` = the market's pending shortfall for the net view, 0 for the gross NAV).
    0 if the receipt is not yet initialised, or the market account is not a live Core market of the pool's id
    (the IM rule, IM:703-711: worthless shares can always be burnt). -/
@[noinline] def liveNavNet (pool imRec mkt : AccountView) (charge : UInt64) : SolanaM UInt64 := do
  let pData := AccountView.dataPtr pool
  let rData := AccountView.dataPtr imRec
  if (← loadU32 rData 0) != InsuranceModule.MAGIC_INS_RECPT then return 0
  let recSh ← loadU64 rData InsuranceModule.InsRecOff.shares
  let totSh ← loadU64 pData InsuranceModule.InsPoolOff.totalShares
  if recSh == 0 || totSh == 0 then return 0
  let mData := AccountView.dataPtr mkt
  if (← pubkeyEq (AccountView.ownerPtr mkt) (pData + InsuranceModule.InsPoolOff.percolatorProg)) &&
     (← AccountView.dataLen mkt) >= MktOff.size &&
     (← loadU32 mData MktOff.magic) == MAGIC_MARKET &&
     (← loadU64 mData MktOff.marketId) == (← loadU64 pData InsuranceModule.InsPoolOff.marketId) then
    let buf ← loadU64 mData MktOff.buffer
    mulDiv64 recSh (buf - (if charge <= buf then charge else buf)) totSh
  else return 0

/-- The gross live NAV (v1/v2 `liveNav`): nothing taken out of the buffer. -/
@[inline] def liveNav (pool imRec mkt : AccountView) : SolanaM UInt64 := liveNavNet pool imRec mkt 0

/-- Runtime mirror of `settle` (the proven model above). `hasSenior` = real senior shares exist (`seniorShares > DEAD_SHARES`,
    council r1 #7: once every staker has left, gains no longer accrue to the dead shares). Gain order: senior deficit, junior
    deficit (`jclaim - jv`), then the `seniorGainBps` split. -/
@[noinline] def applySettle (cData : Ptr) (v : UInt64) : SolanaM Unit := do
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let jv ← loadU64 cData CfgOff.jv
  let jclaim ← loadU64 cData CfgOff.jclaim
  let tot ← checkedAdd64 sv jv
  if v < tot then
    let loss := tot - v
    let dj := if jv <= loss then jv else loss
    storeU64 cData CfgOff.jv (jv - dj)
    storeU64 cData CfgOff.sv (← checkedSub64 sv (loss - dj))
  else
    let gain := v - tot
    let jdef := if jclaim > jv then jclaim - jv else 0
    if (← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES then
      let r2 := if gain <= jdef then gain else jdef
      storeU64 cData CfgOff.jv (← checkedAdd64 jv gain)
      storeU64 cData CfgOff.jclaim (← checkedAdd64 jclaim (gain - r2))
    else
      let deficit := if claim > sv then claim - sv else 0
      let r1 := if gain <= deficit then gain else deficit
      let rem1 := gain - r1
      let r2 := if rem1 <= jdef then rem1 else jdef
      let rem := rem1 - r2
      let sg ← mulDiv64 rem (← loadU64 cData CfgOff.seniorGainBps) BPS_DEN
      storeU64 cData CfgOff.sv (← checkedAdd64 (← checkedAdd64 sv r1) sg)
      storeU64 cData CfgOff.claim (← checkedAdd64 claim sg)
      storeU64 cData CfgOff.jv (← checkedAdd64 (← checkedAdd64 jv r2) (rem - sg))
      storeU64 cData CfgOff.jclaim (← checkedAdd64 jclaim (rem - sg))

/-- Read live NAV, settle the ledger to it, stamp the slot. Returns the NAV. -/
@[noinline] def syncNow (cData : Ptr) (pool imRec mkt : AccountView) : SolanaM UInt64 := do
  let v ← liveNav pool imRec mkt
  applySettle cData v
  storeU64 cData CfgOff.lastSync (← getSlot)
  return v

/-! #### v3: the market's pending (visible, uncharged) shortfall, proven complete against `Market.activeLegs`

  A leg's loss is `ceil(rawB * (entryK - kSide) / (POS_SCALE * K_SCALE))` and Core charges the buffer
  `max(0, loss - posPnl - capital - lockedMm)` when it is settled bankrupt (`settleFirewallLoss`, `Core/Kernels.lean:761-781`;
  the same test as the permissionless bankrupt probe, `Core/TradeAndLiqOps.lean:97-111`). `Market.activeLegs` counts every
  non-flat leg of the market (`creditLegRaw` / `debitLegRaw`, `Kernels.lean:862-884`; `ClearDeadLeg`, `TradeAndLiqOps.lean:425`)
  and a portfolio holds at most one leg per market (`findOrAllocLegSlot`, `Kernels.lean:425-429`). So when the distinct trailing
  portfolios hold exactly `activeLegs` open legs of this market, the sum below is the full pending charge. -/

/-- Copy of Core `mulHi64` (`Kernels.lean:215`). -/
@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let m : UInt64 := 0xFFFFFFFF
  let aLo := a &&& m; let aHi := a >>> 32
  let bLo := b &&& m; let bHi := b >>> 32
  let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& m) + (p2 &&& m)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

/-- Copy of Core `mulDiv64CeilSat` (`Kernels.lean:226-233`): the leg loss exactly as `settleAndRefreshLeg` computes it. -/
@[noinline] def mulDiv64CeilSat (a b denom : UInt64) : SolanaM UInt64 := do
  if mulHi64 a b >= denom then return 0xFFFFFFFFFFFFFFFF
  let q ← mulDiv64 a b denom
  if q == 0xFFFFFFFFFFFFFFFF then return 0xFFFFFFFFFFFFFFFF
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q else return q + 1
  else
    if q * denom == a * b then return q else return q + 1

/-- Saturating add (a hostile market can never make the sweep overflow and so block exits). -/
@[inline] def satAdd (a b : UInt64) : UInt64 := if a + b < a then 0xFFFFFFFFFFFFFFFF else a + b

/-! Sweep context `ctx` (56 B, stack): `0 legs`, `8 sf` (running sums), `16 mid`, `24 kLong`, `32 kShort`, `40 mktKeyPtr`,
    `48 cData`. Loops carry only pointers and counters (lean-svm trace-spill friendly), one outlined step per leg / portfolio. -/

/-- One leg slot `lp` of a portfolio with free capital `cap`: if it is an open leg of the market, count it and add its pending
    shortfall `max(0, loss - posPnl - capital - lockedMm)` (Core's charge, `Kernels.lean:761-781`). -/
@[noinline] def sweepLeg (ctx lp cap : Ptr) : SolanaM Unit := do
  let act ← loadU8 lp LegOff.active
  let side ← loadU8 lp LegOff.side
  if act != 0 && side != SIDE_FLAT then
    if (← loadU64 lp LegOff.marketId) == (← loadU64 ctx 16) then
      SolanaM.require (← pubkeyEq (lp + LegOff.market) (← loadU64 ctx 40)) BErr.badPortfolio
      storeU64 ctx 0 ((← loadU64 ctx 0) + 1)
      let rawB ← loadU64 lp LegOff.rawBasis
      let kSide ← loadU64 ctx (if side == SIDE_LONG then 24 else 32)
      let entryK ← loadU64 lp LegOff.entryK
      if rawB > 0 && entryK > kSide then
        let loss ← mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
        let avail := satAdd (satAdd (← loadU64 lp LegOff.posPnl) cap) (← loadU64 lp LegOff.lockedMm)
        if loss > avail then
          storeU64 ctx 8 (satAdd (← loadU64 ctx 8) (loss - avail))

/-- All 8 leg slots of one portfolio (`fData`), from slot `idx` on. -/
def sweepLegsLoop (ctx fData cap idx : UInt64) : SolanaM Unit := do
  if h : idx >= MAX_LEGS then
    return ()
  else
    sweepLeg ctx (fData + 144 + idx * 104) cap
    sweepLegsLoop ctx fData cap (idx + 1)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := by
    have : ¬ (idx >= MAX_LEGS) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- One trailing account: a distinct Core portfolio (owner = the cfg's pinned Core, 976 B, magic PFLO, the cfg's dex); sweep its
    legs. -/
@[noinline] def sweepPfl (ctx : Ptr) (cur : AccountView) : SolanaM Unit := do
  let cData ← loadU64 ctx 48
  AccountView.requireNonDup cur BErr.badPortfolio
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cur) (cData + CfgOff.percProg)) BErr.badPortfolio
  SolanaM.require ((← AccountView.dataLen cur) == PflOff.size) BErr.badPortfolio
  let fData := AccountView.dataPtr cur
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) BErr.badPortfolio
  SolanaM.require (← pubkeyEq (fData + PflOff.dex) (cData + CfgOff.dex)) BErr.badPortfolio
  sweepLegsLoop ctx fData (← loadU64 fData PflOff.capital) 0

/-- The `rem` trailing accounts from `cur`. -/
def sweepLoop (ctx cur rem : UInt64) : SolanaM Unit := do
  if h : rem > 0 then
    sweepPfl ctx cur
    let nxt ← AccountView.nextCursor cur
    sweepLoop ctx nxt (rem - 1)
  else
    return ()
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- The market's pending shortfall over the `cnt` trailing portfolios from `cur`; refused (1084) unless they hold ALL of its
    open legs (`== Market.activeLegs`). With no open leg, `cnt = 0` is a complete (empty) sweep. -/
@[noinline] def pendingDebt (cData : Ptr) (mkt : AccountView) (cur : Ptr) (cnt : UInt64) : SolanaM UInt64 := do
  let mData := AccountView.dataPtr mkt
  let ctx ← stackAlloc 56
  storeU64 ctx 0 0
  storeU64 ctx 8 0
  storeU64 ctx 16 (← loadU64 mData MktOff.marketId)
  storeU64 ctx 24 (← loadU64 mData MktOff.kLong)
  storeU64 ctx 32 (← loadU64 mData MktOff.kShort)
  storeU64 ctx 40 (AccountView.keyPtr mkt)
  storeU64 ctx 48 cData
  sweepLoop ctx cur cnt
  SolanaM.require ((← loadU64 ctx 0) == (← loadU64 mData MktOff.activeLegs)) BErr.sweepIncomplete
  loadU64 ctx 8

/-- Runtime mirror of `netView` (books already settled to the gross NAV `sv + jv`): the class values once Core charges the
    pending shortfall `d`, junior first. Returns `(svNet, jvNet)`; the books are not changed. -/
@[noinline] def netSplit (cData : Ptr) (pool imRec mkt : AccountView) (d : UInt64) : SolanaM (UInt64 × UInt64) := do
  let sv ← loadU64 cData CfgOff.sv
  let jv ← loadU64 cData CfgOff.jv
  let v ← checkedAdd64 sv jv
  let vNet ← liveNavNet pool imRec mkt d
  let loss := if vNet < v then v - vNet else 0
  let dj := if jv <= loss then jv else loss
  let ds := loss - dj
  return (if ds <= sv then sv - ds else 0, jv - dj)

/-- Settle the books to the gross NAV, then the net view over a complete sweep of the trailing portfolios. -/
@[noinline] def syncNet (cData : Ptr) (pool imRec mkt : AccountView) (cur : Ptr) (cnt : UInt64) : SolanaM (UInt64 × UInt64) := do
  let _ ← syncNow cData pool imRec mkt
  let d ← pendingDebt cData mkt cur cnt
  netSplit cData pool imRec mkt d

/-- v3: an exit completes only on a fresh oracle while the market is ACTIVE (a loss hidden by a stale crank is not priced in).
    Never blocks for good: anyone can wind down a stale market (`Core/SimpleOps.lean:272-284`), after which exits go ahead. -/
@[noinline] def requireOracleFresh (mkt : AccountView) : SolanaM Unit := do
  let mData := AccountView.dataPtr mkt
  if (← loadU8 mData MktOff.status) == STATUS_ACTIVE then
    let now ← getSlot
    let last ← loadU64 mData MktOff.lastOracleSlot
    let age := if now >= last then now - last else 0
    SolanaM.require (age <= (← loadU64 mData MktOff.maxStaleness)) BErr.staleOracle

/-- Cushion rule at the runtime: `sv' <= floor(jv * 10000 / minBps)` (`ratio_iff`). v2: `minBps >= MIN_JUNIOR_BPS` at Init,
    so the `minBps = 0` skip below is unreachable for any v2 cfg. -/
@[noinline] def requireRatio (jv svAfter minBps : UInt64) : SolanaM Unit := do
  if minBps > 0 then
    SolanaM.require (svAfter <= (← mulDiv64 jv 10_000 minBps)) BErr.ratioBreached

/-- A ticket that matured at `unlock` may complete only up to `unlock + exitWindow` (model `ticketLive`, council r1 #1/#2). -/
@[noinline] def requireTicketLive (cData : Ptr) (unlock : UInt64) : SolanaM Unit := do
  let now ← getSlot
  SolanaM.require (now >= unlock) BErr.timerActive
  SolanaM.require (now <= (← checkedAdd64 unlock (← loadU64 cData CfgOff.exitWindow))) BErr.ticketExpired

/-- An existing ticket blocks a new request unless it has expired (then the new request replaces it). -/
@[noinline] def requireNoLiveTicket (cData : Ptr) (pending unlock : UInt64) : SolanaM Unit := do
  if pending != 0 then
    SolanaM.require ((← getSlot) > (← checkedAdd64 unlock (← loadU64 cData CfgOff.exitWindow))) BErr.exitPending

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The 32 bytes at `p` (4-aligned) equal the key at `q` (8 `u32` loads; copy of PositionCustody.key4Eq). -/
def key4Eq (p q : Ptr) : SolanaM Bool := do
  if (← loadU32 p 0)  != (← loadU32 q 0)  then return false
  if (← loadU32 p 4)  != (← loadU32 q 4)  then return false
  if (← loadU32 p 8)  != (← loadU32 q 8)  then return false
  if (← loadU32 p 12) != (← loadU32 q 12) then return false
  if (← loadU32 p 16) != (← loadU32 q 16) then return false
  if (← loadU32 p 20) != (← loadU32 q 20) then return false
  if (← loadU32 p 24) != (← loadU32 q 24) then return false
  return (← loadU32 p 28) == (← loadU32 q 28)

/-- The 32 bytes at an UNALIGNED `p` equal the key at `q` (copied to an aligned stack slot first). -/
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 32
  memcpy buf p 32
  pubkeyEq buf q

/-- v3 (council r2 #5): the pins account is the PDA of `["btpn"]` with the CANONICAL bump (the first valid bump from 255 down, the
    `sol_try_find_program_address` search; PositionCustody v3 `requireCanonicalCfg`), so there is exactly one pins address per
    tranche program and the upgrade authority cannot mint a second one over other ids. Returns that bump. -/
@[noinline] def requireCanonicalPins (pins : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  let buf ← stackAlloc 72
  let seedsArr := buf + 8
  let addrOut  := buf + 24
  let bumpOut  := buf + 56
  storeU32 buf 0 TAG_BPIN
  storeU64 seedsArr 0 buf
  storeU64 seedsArr 8 4
  let rc ← tryFindProgramAddress seedsArr 1 progId addrOut bumpOut
  SolanaM.require (rc == 0) BErr.badPins
  SolanaM.require (← pubkeyEq addrOut (AccountView.keyPtr pins)) BErr.badPins
  loadU8 bumpOut 0

/-- The initialised pins singleton (owned by this program, 104 B, magic "BPIN"; only `InitPins` writes it, and only the
    upgrade authority can run that). `percProg`, `imProg`, `lProg` must be the pinned ids (council r1 #4); v3: at the canonical address. -/
@[noinline] def checkPins (pins percProg imProg lProg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins
  let _ ← requireCanonicalPins pins progId
  SolanaM.require ((← AccountView.dataLen pins) == PinsOff.size) BErr.badPins
  let d := AccountView.dataPtr pins
  SolanaM.require ((← loadU32 d PinsOff.magic) == MAGIC_BPIN) BErr.badPins
  requireKeyEq (d + PinsOff.percProg) (AccountView.keyPtr percProg) BErr.progMismatch
  requireKeyEq (d + PinsOff.imProg) (AccountView.keyPtr imProg) BErr.progMismatch
  requireKeyEq (d + PinsOff.launcherProg) (AccountView.keyPtr lProg) BErr.progMismatch

/-- Seeds `["btpn", bump]` in `sbuf` (48 B): returns the 1-entry signer array (PositionCustody.writeCfgSeeds shape). -/
def writePinsSeeds (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU32 sbuf 0 TAG_BPIN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (sbuf + 4); storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- System `Allocate` (opcode 8) of the pins PDA, signed by `["btpn", bump]`. -/
@[noinline] def cpiAllocPins (sysProg pins : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 PinsOff.size
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` (opcode 1) of the pins PDA to this program, signed by `["btpn", bump]`. -/
@[noinline] def cpiAssignPins (sysProg pins : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### CPIs (one `@[noinline]` function per call, as in `Launcher.lean`) -/

/-! Account array `accs` (8 B per slot, filled by the handler; Toly's `accs7Ptr` pattern, CPI.lean `cpiExecTransferChecked`):
    0 cfg, 1 staging, 2 tranchePda, 3 imRec, 4 pool, 5 dex, 6 mkt, 7 mint, 8 dexVault, 9 tokProg, 10 imProg, 11 percProg,
    12 payTok (deposit: the payer's source token account; exit: the payee's destination), 13 owner (deposit only). -/

/-- Outlined 10-account PDA-signed CPI into Toly's InsuranceModule `Deposit` (op 1):
    `[pool(w), imRec(w,s?), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImDeposit (accs : Ptr) (amount : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  let rsig : UInt8 := if (← AccountView.isSigner imRec) then 1 else 0
  storeU8  data 0 1
  storeU64 data 1 amount
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 rsig
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 10-account PDA-signed CPI into IM `Withdraw` (op 2): burns `burn` shares of the tranche's receipt and pays
    the cash to the staging account:
    `[pool(w), imRec(w), tranchePda(s), dex(w), mkt(w), staging(w), mint, dexVault(w), tokProg, percProg]`. -/
@[noinline] def cpiImWithdraw (accs : Ptr) (burn : UInt64) (bump : UInt8) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  let buf ← stackAlloc 848
  let metas := buf + 40
  let infos := buf + 200
  let data  := buf + 760
  let sbuf  := buf + 776
  storeU8  data 0 2
  storeU64 data 1 burn
  writeMeta metas         pool       1 0
  writeMeta (metas + 16)  imRec      1 0
  writeMeta (metas + 32)  tranchePda 0 1
  writeMeta (metas + 48)  dex        1 0
  writeMeta (metas + 64)  mkt        1 0
  writeMeta (metas + 80)  staging    1 0
  writeMeta (metas + 96)  mint       0 0
  writeMeta (metas + 112) dexVault   1 0
  writeMeta (metas + 128) tokProg    0 0
  writeMeta (metas + 144) percProg   0 0
  writeAccountInfo infos          pool
  writeAccountInfo (infos + 56)   imRec
  writeAccountInfo (infos + 112)  tranchePda
  writeAccountInfo (infos + 168)  dex
  writeAccountInfo (infos + 224)  mkt
  writeAccountInfo (infos + 280)  staging
  writeAccountInfo (infos + 336)  mint
  writeAccountInfo (infos + 392)  dexVault
  writeAccountInfo (infos + 448)  tokProg
  writeAccountInfo (infos + 504)  percProg
  writeInstruction buf (AccountView.keyPtr imProg) metas 10 data 9
  let signersArr ← writeTrSeeds sbuf (AccountView.keyPtr cfg) bump
  let rc ← sysInvokeSignedC buf infos 10 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Shared checks and flows -/

/-- Bind every account an IM-touching op uses to the cfg pins (accounts in the `accs` array, see above). -/
@[noinline] def checkIm (accs : Ptr) (progId : Ptr) : SolanaM Unit := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let tokProg    ← loadU64 accs 72
  let imProg     ← loadU64 accs 80
  let percProg   ← loadU64 accs 88
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  pin percProg cData CfgOff.percProg BErr.progMismatch
  pin imProg cData CfgOff.imProg BErr.progMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  pin dex cData CfgOff.dex BErr.pinMismatch
  pin mint cData CfgOff.mint BErr.pinMismatch
  pin staging cData CfgOff.staging BErr.pinMismatch
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  checkPda cfg tranchePda progId
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable staging) Err.invalidAccountData

/-- Pull `amount` from the payer's token account into the staging account, deposit it into the IM pool as the tranche, and
    return the MEASURED credit `V1 - V0` (what the tranche position is really worth more, never the nominal amount). -/
@[noinline] def depositIm (accs : Ptr) (amount : UInt64) : SolanaM UInt64 := do
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let srcTok     ← loadU64 accs 96
  let owner      ← loadU64 accs 104
  let cData := AccountView.dataPtr cfg
  SolanaM.require (amount >= (← loadU64 cData CfgOff.minDeposit)) BErr.belowMin
  SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let v0 ← syncNow cData pool imRec mkt
  let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
  tokenTransferChecked tokProg srcTok mint staging owner amount dec
  cpiImDeposit accs amount (← loadU8 cData CfgOff.bump)
  -- IM must now hold a receipt that is the tranche's
  let rData := AccountView.dataPtr imRec
  SolanaM.require ((← loadU32 rData 0) == InsuranceModule.MAGIC_INS_RECPT) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.owner) (AccountView.keyPtr tranchePda) BErr.birthMismatch
  requireKeyEq (rData + InsuranceModule.InsRecOff.pool) (AccountView.keyPtr pool) BErr.birthMismatch
  let v1 ← liveNav pool imRec mkt
  let credit ← checkedSub64 v1 v0 BErr.birthMismatch
  SolanaM.require (credit > 0) BErr.belowMin
  return credit

/-- Burn the IM shares worth `outVal` and pay what IM actually paid to the payee account. IM rounds the payout down, so the
    user may get a few atoms less than `outVal` (they stay in the pool for the others). Returns the cash paid. -/
@[noinline] def exitIm (accs : Ptr) (outVal : UInt64) : SolanaM UInt64 := do
  if outVal == 0 then return 0
  let cfg        ← loadU64 accs 0
  let staging    ← loadU64 accs 8
  let tranchePda ← loadU64 accs 16
  let imRec      ← loadU64 accs 24
  let pool       ← loadU64 accs 32
  let dex        ← loadU64 accs 40
  let mkt        ← loadU64 accs 48
  let mint       ← loadU64 accs 56
  let dexVault   ← loadU64 accs 64
  let tokProg    ← loadU64 accs 72
  let destTok    ← loadU64 accs 96
  SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable dexVault) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  let totSh ← loadU64 (AccountView.dataPtr pool) InsuranceModule.InsPoolOff.totalShares
  let buffer ← loadU64 (AccountView.dataPtr mkt) MktOff.buffer
  let ims ← mulDiv64 outVal totSh buffer
  SolanaM.require (ims > 0) BErr.dustExit
  SolanaM.require (ims <= (← loadU64 (AccountView.dataPtr imRec) InsuranceModule.InsRecOff.shares)) BErr.insufficient
  let bump ← loadU8 cData CfgOff.bump
  let before ← loadU64 (AccountView.dataPtr staging) 64
  cpiImWithdraw accs ims bump
  let after ← loadU64 (AccountView.dataPtr staging) 64
  let paid ← checkedSub64 after before BErr.birthMismatch
  if paid > 0 then
    let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
    tokenTransferCheckedSigned tokProg staging mint destTok tranchePda paid dec TAG_BTRN
      (AccountView.keyPtr cfg) bump
  return paid

/-! ### Instructions -/

/-- Op 0 (`InitTranche`): bind a tranche to ONE launcher market, its IM kind-1 buffer pool, and its creator.
    Accounts (14): `0. cfg (W,S)` fresh 456 B owned by this program, `1. percProg`, `2. imProg`, `3. pool` (IM kind-1 pool,
    cooldown 0, delay 0, the market's bufferAuth), `4. mkt`, `5. dex`, `6. mint`, `7. launcherProg`,
    `8. mrec` (the launcher MarketRecord: verified, this market), `9. juniorOwner (S)` (== record.creator),
    `10. staging (W)` token account of the mint owned by tranchePda, `11. imReceipt (W,S)` fresh 136 B owned by imProg,
    `12. tranchePda` (`["btrn", cfg, bump]`), `13. tokProg`, `14. pins` (v2: the program-id pins singleton; `percProg`, `imProg`
    and `launcherProg` must be the pinned ids, council r1 #4).
    Ix data (56 B): `[0, bump, pad×6, seniorGainBps, juniorMinBps, exitDelay, juniorDelay, minDeposit, exitWindow]` (u64 each).
    v2 floors (model `paramsOk`, council r1 #1): `juniorMinBps >= 1000`, `exitDelay >= 20`, `juniorDelay >= exitDelay`,
    `1 <= exitWindow <= exitDelay / 4`. -/
@[noinline] def handleInit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 56) Err.invalidInstructionData
  let percProg   ← AccountView.nextCursor cfg
  let imProg     ← AccountView.nextCursor percProg
  let pool       ← AccountView.nextCursor imProg
  let mkt        ← AccountView.nextCursor pool
  let dex        ← AccountView.nextCursor mkt
  let mint       ← AccountView.nextCursor dex
  let lProg      ← AccountView.nextCursor mint
  let mrec       ← AccountView.nextCursor lProg
  let jOwner     ← AccountView.nextCursor mrec
  let staging    ← AccountView.nextCursor jOwner
  let imRec      ← AccountView.nextCursor staging
  let tranchePda ← AccountView.nextCursor imRec
  let tokProg    ← AccountView.nextCursor tranchePda
  let pins       ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup percProg; requireNonDup imProg; requireNonDup pool; requireNonDup mkt
  requireNonDup dex; requireNonDup mint; requireNonDup lProg; requireNonDup mrec; requireNonDup jOwner
  requireNonDup staging; requireNonDup imRec; requireNonDup tranchePda; requireNonDup tokProg; requireNonDup pins
  -- cfg: fresh, program-owned, signs its own init
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- params
  let gainBps  ← loadU64 ix.ptr 8
  let minBps   ← loadU64 ix.ptr 16
  let exitDly  ← loadU64 ix.ptr 24
  let jDly     ← loadU64 ix.ptr 32
  let minDep   ← loadU64 ix.ptr 40
  let window   ← loadU64 ix.ptr 48
  SolanaM.require (gainBps <= BPS_DEN && minBps <= BPS_DEN && exitDly <= MAX_DELAY && jDly <= MAX_DELAY && minDep >= 1)
    BErr.badParams
  SolanaM.require (minBps >= MIN_JUNIOR_BPS && exitDly >= MIN_EXIT_DELAY && jDly >= exitDly && window >= 1 &&
    window <= (exitDly >>> 2)) BErr.badParams
  -- the canonical Core / IM / launcher of this cluster (pinned once by the upgrade authority)
  checkPins pins percProg imProg lProg progId
  -- Core: genuine Dex + Market, same dex, mint == the Dex quote mint, percProg is not this program
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) BErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) PErr.dexMismatch
  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) PErr.dexMismatch
  -- the IM kind-1 pool of this market, instant (cooldown 0, delay 0), and it is the market's bufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr imProg)) BErr.badPool
  SolanaM.require ((← AccountView.dataLen pool) == InsuranceModule.InsPoolOff.size) BErr.badPool
  let pData := AccountView.dataPtr pool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) BErr.badPool
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.cooldownSlots) == 0) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.withdrawDelaySlots) == 0) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.percolatorProg) (AccountView.keyPtr percProg) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.dex) (AccountView.keyPtr dex) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) BErr.badPool
  requireKeyEq (pData + InsuranceModule.InsPoolOff.quoteMint) (AccountView.keyPtr mint) BErr.badPool
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == (← loadU64 mData MktOff.marketId)) BErr.badPool
  requireKeyEq (mData + MktOff.bufferAuth) (AccountView.keyPtr pool) BErr.badPool
  -- the creator: the verified launcher record of THIS market names `jOwner` as creator, and jOwner signs
  SolanaM.require (← AccountView.isSigner jOwner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) (AccountView.keyPtr lProg)) BErr.badRecord
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lProg) progId)) BErr.progMismatch
  SolanaM.require ((← AccountView.dataLen mrec) >= LrecOff.minSize) BErr.badRecord
  let lData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU32 lData 0) == MAGIC_PLMR) BErr.badRecord
  SolanaM.require ((← loadU8 lData LrecOff.verified) != 0) BErr.badRecord
  requireKeyEq (lData + LrecOff.market) (AccountView.keyPtr mkt) BErr.badRecord
  requireKeyEq (lData + LrecOff.creator) (AccountView.keyPtr jOwner) BErr.notJuniorOwner
  -- tranche PDA + staging token account
  let bump ← loadU8 ix.ptr 1
  SolanaM.require (!(← AccountView.isSigner tranchePda)) BErr.badPda
  verifyPda3 TAG_BTRN (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr tranchePda) BErr.badPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr staging) (AccountView.keyPtr tokProg)) BErr.badStaging
  SolanaM.require ((← AccountView.dataLen staging) >= 165) BErr.badStaging
  let tData := AccountView.dataPtr staging
  requireKeyEq tData (AccountView.keyPtr mint) BErr.badStaging
  requireKeyEq (tData + 32) (AccountView.keyPtr tranchePda) BErr.badStaging
  SolanaM.require ((← loadU64 tData 64) == 0 && (← loadU8 tData 108) == 1) BErr.badStaging
  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU32 tData 129) == 0) BErr.badStaging -- no delegate, no close authority
  -- the tranche's one IM receipt: fresh, IM-owned, signs (IM requires the fresh receipt to sign its first deposit)
  SolanaM.require (← AccountView.isSigner imRec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable imRec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr imRec) (AccountView.keyPtr imProg)) BErr.badImReceipt
  SolanaM.require ((← AccountView.dataLen imRec) == InsuranceModule.InsRecOff.size) BErr.badImReceipt
  SolanaM.require ((← loadU32 (AccountView.dataPtr imRec) 0) == 0) BErr.badImReceipt

  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_BCFG
  storeU8  cData CfgOff.bump bump
  storeU8  cData CfgOff.version 3
  pubkeyCopy (cData + CfgOff.percProg)     (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.imProg)       (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.pool)         (AccountView.keyPtr pool)
  pubkeyCopy (cData + CfgOff.mkt)          (AccountView.keyPtr mkt)
  pubkeyCopy (cData + CfgOff.dex)          (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.mint)         (AccountView.keyPtr mint)
  pubkeyCopy (cData + CfgOff.juniorOwner)  (AccountView.keyPtr jOwner)
  pubkeyCopy (cData + CfgOff.launcherProg) (AccountView.keyPtr lProg)
  pubkeyCopy (cData + CfgOff.mrec)         (AccountView.keyPtr mrec)
  pubkeyCopy (cData + CfgOff.staging)      (AccountView.keyPtr staging)
  pubkeyCopy (cData + CfgOff.imReceipt)    (AccountView.keyPtr imRec)
  storeU64 cData CfgOff.seniorGainBps gainBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.exitDelay exitDly
  storeU64 cData CfgOff.juniorDelay jDly
  storeU64 cData CfgOff.minDeposit minDep
  storeU64 cData CfgOff.exitWindow window
  storeU64 cData CfgOff.lastSync (← getSlot)
  log64 EVT_INIT (← loadU64 mData MktOff.marketId) gainBps minBps exitDly

/-- Op 3 (`Sync`): permissionless. Re-settle the ledger to the live NAV (loss: junior first; gain: deficit, then split).
    Accounts (4): `0. cfg (W)`, `1. imRec`, `2. pool`, `3. mkt`. Ix data: `[3]`. -/
@[noinline] def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let imRec ← AccountView.nextCursor cfg
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  let v ← syncNow cData pool imRec mkt
  log64 EVT_SYNC v (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.jv) (← loadU64 cData CfgOff.claim)

/-- Op 1 (`DepositSenior`): a staker joins the senior class. The ledger is settled first, the money goes into the IM pool,
    shares are minted at the pre-deposit class price, and the cushion `jv * 10000 >= juniorMinBps * (sv + credit)` is enforced.
    Accounts (15): `0. cfg (W)`, `1. rec (W)` fresh-or-own 96 B receipt (fresh ones sign), `2. owner (S)`, `3. srcTok (W)`,
    `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`, `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`,
    `12. tokProg`, `13. imProg`, `14. percProg`, then (v3) `15..` every Core portfolio holding an open leg of the market (the
    sweep). v3: refused (1085) while the pending shortfall reaches into the senior class (the newcomer would buy at a price bad
    debt is already taking down), and the cushion is checked on the net view (theorem `net_cushion_survives_charge`).
    Ix data (17 B): `[1, amount, minShares]`. -/
@[noinline] def handleDepositSenior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 17) Err.invalidInstructionData
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup srcTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  let fresh := (← loadU32 rData RecOff.magic) == 0
  if fresh then
    SolanaM.require (← AccountView.isSigner rec_) Err.missingRequiredSignature
  else
    checkRecv rec_ cfg progId
    requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let amount    ← loadU64 ix.ptr 1
  let minShares ← loadU64 ix.ptr 9
  -- v3: the market's pending shortfall (complete sweep of the trailing portfolios; read-only, unchanged by the deposit)
  let d ← pendingDebt (AccountView.dataPtr cfg) mkt (← AccountView.nextCursor percProg) (n - 15)
  let credit ← depositIm accs amount
  let cData := AccountView.dataPtr cfg
  let sv ← loadU64 cData CfgOff.sv
  let ss ← loadU64 cData CfgOff.seniorShares
  let claim0 ← loadU64 cData CfgOff.claim
  if ss == 0 then
    SolanaM.require (sv == 0 && claim0 == 0) BErr.birthMismatch
  -- no real senior left (only the dead shares, which have no holder): a fully wiped class is re-seeded like the first
  -- deposit, and an open deficit of the dead shares is forgiven (otherwise no senior could ever join again)
  let reseed := ss <= DEAD_SHARES && sv == 0
  let claim := if reseed then 0 else if ss <= DEAD_SHARES && claim0 > sv then sv else claim0
  let minted ←
    if reseed then do
      SolanaM.require (credit > DEAD_SHARES) BErr.belowMin
      storeU64 cData CfgOff.seniorShares credit
      pure (credit - DEAD_SHARES)
    else do
      SolanaM.require (sv > 0) BErr.wipedOut
      -- council r1 #3: while the class has an open deficit the restoration belongs to the shares that took the loss;
      -- a newcomer would capture part of it, so deposits wait until it is restored (model `deposit_no_deficit`)
      SolanaM.require (claim <= sv) BErr.deficitOpen
      let m ← mulDiv64 credit ss sv
      SolanaM.require (m > 0) BErr.belowMin
      storeU64 cData CfgOff.seniorShares (← checkedAdd64 ss m)
      pure m
  SolanaM.require (minted >= minShares) BErr.minSharesNotMet
  let sv' ← checkedAdd64 sv credit
  storeU64 cData CfgOff.sv sv'
  storeU64 cData CfgOff.claim (← checkedAdd64 claim credit)
  -- v3 net view after the deposit: the pending loss must stay within the junior (nobody joins under a loss already on chain),
  -- and the cushion counts only net junior capital that is not queued to leave (Risk r1 improvement)
  let (svN, jvN) ← netSplit cData pool imRec mkt d
  SolanaM.require (svN == sv') BErr.lossPending
  let jp ← loadU64 cData CfgOff.jPending
  requireRatio (jvN - (if jp <= jvN then jp else jvN)) svN (← loadU64 cData CfgOff.juniorMinBps)
  if fresh then
    zeroWords rData 0 (RecOff.size >>> 3)
    storeU32 rData RecOff.magic MAGIC_BREC
    pubkeyCopy (rData + RecOff.cfg)   (AccountView.keyPtr cfg)
    pubkeyCopy (rData + RecOff.owner) (AccountView.keyPtr owner)
  storeU64 rData RecOff.shares (← checkedAdd64 (← loadU64 rData RecOff.shares) minted)
  log64 EVT_DEP_SENIOR credit minted sv' (← loadU64 cData CfgOff.seniorShares)

/-- v3 (council r2 #2, model `juniorDeposit`, theorem `junior_deposit_no_pump`): the credit first fills the open junior deficit,
    `jclaim' = max(jclaim, jv + credit)`, so a re-deposit after (self-dealt) bad debt buys no priority on later gains. -/
@[noinline] def finishJunior (cData : Ptr) (credit : UInt64) : SolanaM Unit := do
  let jv' ← checkedAdd64 (← loadU64 cData CfgOff.jv) credit
  storeU64 cData CfgOff.jv jv'
  let jc ← loadU64 cData CfgOff.jclaim
  storeU64 cData CfgOff.jclaim (if jc >= jv' then jc else jv')
  log64 EVT_DEP_JUNIOR credit jv' (← loadU64 cData CfgOff.sv) 0

/-- Op 2 (`DepositJunior`): the creator adds first-loss capital (`jv += credit`).
    Accounts (14): `0. cfg (W)`, `1. owner (S)` (== cfg.juniorOwner), `2. srcTok (W)`, `3. staging (W)`, `4. tranchePda`,
    `5. imRec (W)`, `6. pool (W)`, `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`,
    `13. percProg`. Ix data (9 B): `[2, amount]`. -/
@[noinline] def handleDepositJunior (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 14 && ix.len >= 9) Err.invalidInstructionData
  let owner      ← AccountView.nextCursor cfg
  let srcTok     ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor srcTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup srcTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 srcTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let amount ← loadU64 ix.ptr 1
  let credit ← depositIm accs amount
  finishJunior cData credit

/-- Op 4 (`RequestExit`): open the exit ticket. Shares are NOT burned: they keep taking losses until completion. v2: the ledger is
    settled first and the ticket records the pending shares' value (`capVal`); the exit never pays more than that (gains while
    pending stay with the stayers), and the ticket can only be completed within `exitWindow` slots after it unlocks. An
    expired ticket may be replaced by a new request (full delay again).
    v3: the ticket's cap is the shares' claim share (council r2 #6: a restoration of the leaver's own loss while pending reaches
    the leaver, gains above the claim stay with the stayers); CompleteExit pays `min(cap, net value)`.
    Accounts (6): `0. cfg (W)`, `1. rec (W)`, `2. owner (S)`, `3. imRec`, `4. pool`, `5. mkt`. Ix data (9 B): `[4, shares]`. -/
@[noinline] def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 9) Err.invalidInstructionData
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  let imRec ← AccountView.nextCursor owner
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  let cData := AccountView.dataPtr cfg
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let shares ← loadU64 ix.ptr 1
  SolanaM.require (shares > 0) BErr.badParams
  SolanaM.require (shares <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  requireNoLiveTicket cData (← loadU64 rData RecOff.pending) (← loadU64 rData RecOff.unlock)
  let _ ← syncNow cData pool imRec mkt
  let ss ← loadU64 cData CfgOff.seniorShares
  SolanaM.require (shares <= ss) BErr.birthMismatch
  -- v3 (council r2 #6, model `claimCap`): the cap is the claim share at request. Pending losses need no sweep here: the payout is
  -- `min(cap, NET value at completion)`, so every loss on chain at completion is taken whatever happened at request.
  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.claim) ss
  let unlock ← checkedAdd64 (← getSlot) (← loadU64 cData CfgOff.exitDelay)
  storeU64 rData RecOff.pending shares
  storeU64 rData RecOff.unlock unlock
  storeU64 rData RecOff.capVal cap
  log64 EVT_REQ shares unlock cap 0

/-- Op 6 (`CancelExit`). Accounts (3): `0. cfg`, `1. rec (W)`, `2. owner (S)`. Ix data: `[6]`. -/
@[noinline] def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let rec_  ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor rec_
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner
  checkCfg cfg progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.pending) > 0) BErr.nothingPending
  log64 EVT_CANCEL (← loadU64 rData RecOff.pending) 0 0 0
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0
  storeU64 rData RecOff.capVal 0

/-- Op 5 (`CompleteExit`): after the ticket matured, burn the pending shares for their value at the settled class price.
    Accounts (15): `0. cfg (W)`, `1. rec (W)`, `2. owner (S)`, `3. destTok (W)`, `4. staging (W)`, `5. tranchePda`, `6. imRec (W)`,
    `7. pool (W)`, `8. dex (W)`, `9. mkt (W)`, `10. mint`, `11. dexVault (W)`, `12. tokProg`, `13. imProg`, `14. percProg`, then
    (v3) `15..` the sweep: every Core portfolio holding an open leg of the market (else 1084).
    v3 (council r2 veto): pays `min(cap, x * svNet / SS)` where `svNet` is the senior value once Core charges the pending shortfall
    (theorem `senior_exit_commutes_with_charge`: leaving before the charge = leaving after it), on a fresh oracle (1086).
    Ix data: `[5]`. -/
@[noinline] def handleCompleteExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 15) Err.notEnoughAccountKeys
  let rec_       ← AccountView.nextCursor cfg
  let owner      ← AccountView.nextCursor rec_
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup rec_; requireNonDup owner; requireNonDup destTok; requireNonDup staging
  requireNonDup tranchePda; requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  checkRecv rec_ cfg progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  let x ← loadU64 rData RecOff.pending
  SolanaM.require (x > 0) BErr.nothingPending
  let cData := AccountView.dataPtr cfg
  requireTicketLive cData (← loadU64 rData RecOff.unlock)
  SolanaM.require (x <= (← loadU64 rData RecOff.shares)) BErr.insufficient
  requireOracleFresh mkt
  let (svN, _) ← syncNet cData pool imRec mkt (← AccountView.nextCursor percProg) (n - 15)
  let sv ← loadU64 cData CfgOff.sv
  let claim ← loadU64 cData CfgOff.claim
  let ss ← loadU64 cData CfgOff.seniorShares
  SolanaM.require (x <= ss) BErr.birthMismatch
  -- pay min(NET live value, cap) (model `seniorExit` on the net view, theorems `senior_exit_capped`,
  -- `senior_exit_commutes_with_charge`); the books stay gross: sv' = sv - out, the charge later lands on the stayers' books
  let live ← mulDiv64 x svN ss
  let cap ← loadU64 rData RecOff.capVal
  let outVal := if live <= cap then live else cap
  let cOut ← mulDiv64 x claim ss
  let sv' := sv - outVal
  let claimCut := claim - cOut
  -- effects before the CPIs
  storeU64 cData CfgOff.seniorShares (ss - x)
  storeU64 cData CfgOff.sv sv'
  storeU64 cData CfgOff.claim (if claimCut >= sv' then claimCut else sv')
  storeU64 rData RecOff.shares ((← loadU64 rData RecOff.shares) - x)
  storeU64 rData RecOff.pending 0
  storeU64 rData RecOff.unlock 0
  storeU64 rData RecOff.capVal 0
  let paid ← exitIm accs outVal
  -- reconcile the books to the post-exit NAV (IM rounding dust is absorbed by the waterfall)
  let _ ← syncNow cData pool imRec mkt
  log64 EVT_EXIT x outVal paid (← loadU64 cData CfgOff.sv)

/-- Op 7 (`JuniorRequestExit`): the creator opens a ticket for `amount` (value, not shares). v2: the ledger is settled first,
    `amount <= jv`, and (while real seniors exist) the cushion must hold without it; the ticket is completable only within
    `exitWindow` slots after `juniorDelay` (>= the senior `exitDelay`), and an expired ticket may be replaced.
    v3 (council r2 veto, Risk R2): `amount <= jvNet` and the cushion on the net view, over a complete sweep of the market's
    portfolios: the creator can never queue value that a pending loss already claims.
    Accounts (5+): `0. cfg (W)`, `1. owner (S)`, `2. imRec`, `3. pool`, `4. mkt`, then (v3) `5..` the sweep.
    Ix data (9 B): `[7, amount]`. -/
@[noinline] def handleJuniorRequest (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 9) Err.invalidInstructionData
  let owner ← AccountView.nextCursor cfg
  let imRec ← AccountView.nextCursor owner
  let pool  ← AccountView.nextCursor imRec
  let mkt   ← AccountView.nextCursor pool
  requireNonDup cfg; requireNonDup owner; requireNonDup imRec; requireNonDup pool; requireNonDup mkt
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  pin imRec cData CfgOff.imReceipt BErr.pinMismatch
  pin pool cData CfgOff.pool BErr.pinMismatch
  pin mkt cData CfgOff.mkt BErr.pinMismatch
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) BErr.badParams
  requireNoLiveTicket cData (← loadU64 cData CfgOff.jPending) (← loadU64 cData CfgOff.jUnlock)
  let (svN, jvN) ← syncNet cData pool imRec mkt (← AccountView.nextCursor mkt) (n - 5)
  let jvG ← loadU64 cData CfgOff.jv
  SolanaM.require (amount <= jvG + 0 * jvN) BErr.insufficient
  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then
    requireRatio (jvG - amount) ((← loadU64 cData CfgOff.sv) + 0 * svN) (← loadU64 cData CfgOff.juniorMinBps)
  let now ← getSlot
  let unlock ← checkedAdd64 now (← loadU64 cData CfgOff.juniorDelay)
  storeU64 cData CfgOff.jPending amount
  storeU64 cData CfgOff.jUnlock unlock
  storeU64 cData CfgOff.jReqSlot now
  log64 EVT_JR_REQ amount unlock 0 0

/-- Op 9 (`JuniorCancelExit`). Accounts (2): `0. cfg (W)`, `1. owner (S)`. Ix data: `[9]`. -/
@[noinline] def handleJuniorCancel (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let owner ← AccountView.nextCursor cfg
  requireNonDup cfg; requireNonDup owner
  checkCfg cfg progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  SolanaM.require ((← loadU64 cData CfgOff.jPending) > 0) BErr.nothingPending
  storeU64 cData CfgOff.jPending 0
  storeU64 cData CfgOff.jUnlock 0
  storeU64 cData CfgOff.jReqSlot 0

/-- Op 8 (`JuniorCompleteExit`): within `[jUnlock, jUnlock + exitWindow]`, pay `min(pending, jv)` of the settled junior value
    (losses since the request are already in `jv`), if the cushion `jv' * 10000 >= juniorMinBps * sv` still holds (skipped
    while no REAL senior shares exist; theorem `junior_exit_keeps_cushion`).
    v3 (council r2 veto): pays `min(pending, jvNet)` and checks the cushion `jvNet' * 10000 >= juniorMinBps * svNet` on the net view
    (theorems `junior_exit_commutes_with_charge`, `net_cushion_survives_charge`), on a fresh oracle (1086).
    Accounts (14+): `0. cfg (W)`, `1. owner (S)`, `2. destTok (W)`, `3. staging (W)`, `4. tranchePda`, `5. imRec (W)`, `6. pool (W)`,
    `7. dex (W)`, `8. mkt (W)`, `9. mint`, `10. dexVault (W)`, `11. tokProg`, `12. imProg`, `13. percProg`, then (v3) `14..` the sweep.
    Ix data: `[8]`. -/
@[noinline] def handleJuniorComplete (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  let owner      ← AccountView.nextCursor cfg
  let destTok    ← AccountView.nextCursor owner
  let staging    ← AccountView.nextCursor destTok
  let tranchePda ← AccountView.nextCursor staging
  let imRec      ← AccountView.nextCursor tranchePda
  let pool       ← AccountView.nextCursor imRec
  let dex        ← AccountView.nextCursor pool
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let dexVault   ← AccountView.nextCursor mint
  let tokProg    ← AccountView.nextCursor dexVault
  let imProg     ← AccountView.nextCursor tokProg
  let percProg   ← AccountView.nextCursor imProg
  requireNonDup cfg; requireNonDup owner; requireNonDup destTok; requireNonDup staging; requireNonDup tranchePda
  requireNonDup imRec; requireNonDup pool; requireNonDup dex; requireNonDup mkt; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup imProg; requireNonDup percProg
  let accs ← stackAlloc 112
  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec
  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint
  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg
  storeU64 accs 96 destTok
  storeU64 accs 104 owner
  checkIm accs progId
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let cData := AccountView.dataPtr cfg
  pin owner cData CfgOff.juniorOwner BErr.notJuniorOwner
  let pend ← loadU64 cData CfgOff.jPending
  SolanaM.require (pend > 0) BErr.nothingPending
  requireTicketLive cData (← loadU64 cData CfgOff.jUnlock)
  requireOracleFresh mkt
  let (svN, jvN) ← syncNet cData pool imRec mkt (← AccountView.nextCursor percProg) (n - 14)
  let jv ← loadU64 cData CfgOff.jv
  let outVal := if pend <= jvN then pend else jvN
  let jv' := jv - outVal
  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then
    requireRatio (jvN - outVal) svN (← loadU64 cData CfgOff.juniorMinBps)
  -- junior restore target cut pro rata (as the senior claim; exit_keeps_sv_le_claim with SS = jv), never below jv'
  let jclaim ← loadU64 cData CfgOff.jclaim
  let jcOut ← if jv == 0 then pure 0 else mulDiv64 outVal jclaim jv
  let jcCut := jclaim - jcOut
  storeU64 cData CfgOff.jv jv'
  storeU64 cData CfgOff.jclaim (if jcCut >= jv' then jcCut else jv')
  storeU64 cData CfgOff.jPending 0
  storeU64 cData CfgOff.jUnlock 0
  storeU64 cData CfgOff.jReqSlot 0
  let paid ← exitIm accs outVal
  let _ ← syncNow cData pool imRec mkt
  log64 EVT_JR_EXIT outVal paid (← loadU64 cData CfgOff.jv) 0

/-- Op 10 (`CloseReceipt`): reclaim an empty receipt's rent. Accounts (2): `0. rec (W)`, `1. owner (W,S)`. Ix data: `[10]`. -/
@[noinline] def handleCloseReceipt (input : Ptr) : SolanaM Unit := do
  let (rec_, owner, _, progId) ← parseStrict2 input PErr.aliasedAccounts
  SolanaM.require (← AccountView.isWritable rec_) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr rec_) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen rec_) == RecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr rec_
  SolanaM.require ((← loadU32 rData RecOff.magic) == MAGIC_BREC) PErr.invalidMagic
  requireKeyEq (rData + RecOff.owner) (AccountView.keyPtr owner) BErr.notOwner
  SolanaM.require ((← loadU64 rData RecOff.shares) == 0 && (← loadU64 rData RecOff.pending) == 0) BErr.insufficient
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports rec_
  AccountView.setLamports owner (← checkedAdd64 (← AccountView.lamports owner) recLam)
  AccountView.setLamports rec_ 0

/-- Op 11 (`InitPins`, v2, council r1 #4): create the singleton `pins = PDA["btpn", bump]` that pins this cluster's Toly Core,
    Toly InsuranceModule and our Launcher. Only this program's upgrade authority may do it (read from its ProgramData), so
    nobody can front-run the pin after a deploy; one-shot (the PDA must still be an empty system account). Every InitTranche
    checks its `percProg` / `imProg` / `launcherProg` against these pins, so no tranche cfg owned by this program can sit over
    a fake Core, IM or launcher. (PositionCustody v2 `InitConfig` pattern.)
    Accounts (8): `0. pins (W)`, `1. authority (S, W)` payer, `2. selfProg` (this program's account), `3. programData`,
    `4. percProg`, `5. imProg`, `6. launcherProg`, `7. sysProg`. Ix data: `[11, bump]`. -/
@[noinline] def handleInitPins (input : Ptr) : SolanaM Unit := do
  let (n, pins, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor pins
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let imProg    ← AccountView.nextCursor percProg
  let lProg     ← AccountView.nextCursor imProg
  let sysProg   ← AccountView.nextCursor lProg
  requireNonDup pins; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup imProg; requireNonDup lProg; requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pins) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isSigner pins)) BErr.badPins
  -- the upgrade authority: selfProg = this program (`Program { programdata }`), progData = `ProgramData { slot, Some(auth) }`
  requireKeyEq (AccountView.keyPtr selfProg) progId BErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr selfProg)) BErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen selfProg) >= 36) BErr.notUpgradeAuth
  let spData := AccountView.dataPtr selfProg
  SolanaM.require ((← loadU32 spData 0) == 2) BErr.notUpgradeAuth
  SolanaM.require (← key4Eq (spData + 4) (AccountView.keyPtr progData)) BErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr progData)) BErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progData) >= 45) BErr.notUpgradeAuth
  let pdData := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 pdData 0) == 3 && (← loadU8 pdData 12) == 1) BErr.notUpgradeAuth
  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) BErr.notUpgradeAuth
  -- the pins: three distinct executable programs, none of them this one
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) BErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr imProg) progId)) BErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lProg) progId)) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable imProg) BErr.progMismatch
  SolanaM.require (← AccountView.isExecutable lProg) BErr.progMismatch
  -- one-shot creation (IM:453-461 pattern): the runtime derives the PDA from the seeds, so a pins key that is not
  -- PDA["btpn", bump] fails the signed CPIs
  SolanaM.require ((← AccountView.dataLen pins) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  -- v3 (council r2 #5): only the canonical bump, so the pins are a true singleton
  SolanaM.require (bump == (← requireCanonicalPins pins progId)) BErr.badPins
  let curLam ← AccountView.lamports pins
  if curLam < PINS_RENT then
    systemTransfer sysProg authority pins (PINS_RENT - curLam)
  cpiAllocPins sysProg pins bump
  cpiAssignPins sysProg pins progId bump
  let d := AccountView.dataPtr pins
  zeroWords d 0 (PinsOff.size >>> 3)
  storeU32 d PinsOff.magic MAGIC_BPIN
  storeU8  d PinsOff.bump bump
  pubkeyCopy (d + PinsOff.percProg)     (AccountView.keyPtr percProg)
  pubkeyCopy (d + PinsOff.imProg)       (AccountView.keyPtr imProg)
  pubkeyCopy (d + PinsOff.launcherProg) (AccountView.keyPtr lProg)
  log64 EVT_CANCEL 0 2 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleDepositSenior input
  else if op == 2 then handleDepositJunior input
  else if op == 3 then handleSync input
  else if op == 4 then handleRequestExit input
  else if op == 5 then handleCompleteExit input
  else if op == 6 then handleCancelExit input
  else if op == 7 then handleJuniorRequest input
  else if op == 8 then handleJuniorComplete input
  else if op == 9 then handleJuniorCancel input
  else if op == 10 then handleCloseReceipt input
  else if op == 11 then handleInitPins input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.Bt3NoJrNet
