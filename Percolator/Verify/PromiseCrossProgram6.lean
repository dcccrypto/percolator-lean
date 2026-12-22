/-
  Percolator.Verify.PromiseCrossProgram6
  Six-program Rely-Guarantee composition over one auditable ledger model `Percolator6World`.

  Scope: this is a Layer-2 MODEL. Every step below is an explicit money-moving or state-moving ledger delta
  (no identity steps, see `percolator6_no_identity_step`). The link to compiled programs is the conditional
  theorem `percolator6_compiled_safety`, which needs one STUTTERING forward simulation `RefinesStutterStep` per
  program: a compiled tx that leaves the ledger unchanged (a no-op, an unchanged crank) needs no model step.
-/
import Percolator.Verify.AbstractRelyGuarantee

namespace Percolator.Verify.PromiseCrossProgram6

open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractRelyGuarantee

/-- Global cross-program ledger. All amounts are token atoms, `slot` is the cluster clock.
    0. Core: `coreVault` (SPL balance), the five buckets `userCash insurance buffer payout fee`, `rules`
       (frozen parameters), `insFronted` (insurance cash fronted to payouts) and `slot`.
    1. PercolatorVault: LP `vShares`, `vNav` (its claim inside `userCash`), `vQueued` shares awaiting exit.
    2. InsuranceModule: LP `iShares`, `iQueued` shares, `iReserved` cash reserved for queued exits.
    3. RewardModule: `rPool` (quote funded), `rClaimed`, `rAuth` (pinned authority).
    4. GovernanceModule: `gVault` (escrow SPL balance), `gEscrow` (ledger total), `gPassed`, `gUnlockSlot`.
    5. OracleAdapter and matchers: `mark`, `maxMoveBps`, `fundingRate`, `fundingCap`, AMM `ammIm`, `ammEquity`. -/
structure Percolator6World where
  (coreVault userCash insurance buffer payout fee rules insFronted slot : Nat)
  (vShares vNav vQueued iShares iQueued iReserved rPool rClaimed rAuth : Nat)
  (gVault gEscrow gPassed gUnlockSlot mark maxMoveBps fundingRate fundingCap ammIm ammEquity : Nat)
abbrev W := Percolator6World
/-- Sum of the five Core buckets. -/
def bucketSum (s : W) : Nat := s.userCash + s.insurance + s.buffer + s.payout + s.fee

/-! ## 1. The six step relations (every constructor moves state) -/

/-- Program 0, Core: exact per-operation transitions across all 21 live opcodes: collateral/insurance/buffer/reward
    vault transfers, fee charge, loser/bad-debt settlement, insurance fronting/repayment, payout claim, resolved-dust
    sweeps (`payout`/`orphanIns`/`orphanBuf`), clock tick, and vault portfolio PnL. Every move preserves bucket
    conservation, never touches cash backing vault NAV or reserved for queued insurance exits, and changes state. -/
inductive CoreStep : W → W → Prop
  | userDeposit {s : W} (a : Nat) : 0 < a →
      CoreStep s { s with coreVault := s.coreVault + a, userCash := s.userCash + a }
  | userWithdraw {s : W} (a : Nat) : 0 < a → a + s.vNav ≤ s.userCash → a ≤ s.coreVault →
      CoreStep s { s with coreVault := s.coreVault - a, userCash := s.userCash - a }
  | insDeposit {s : W} (a : Nat) : 0 < a →
      CoreStep s { s with coreVault := s.coreVault + a, insurance := s.insurance + a }
  | insWithdraw {s : W} (a : Nat) : 0 < a → a + s.iReserved ≤ s.insurance → a ≤ s.coreVault →
      CoreStep s { s with coreVault := s.coreVault - a, insurance := s.insurance - a }
  | depositBuffer {s : W} (a : Nat) : 0 < a →
      CoreStep s { s with coreVault := s.coreVault + a, buffer := s.buffer + a }
  | withdrawBuffer {s : W} (a : Nat) : 0 < a → a ≤ s.buffer → a ≤ s.coreVault →
      CoreStep s { s with coreVault := s.coreVault - a, buffer := s.buffer - a }
  | liqFee {s : W} (a : Nat) : 0 < a → a + s.vNav ≤ s.userCash → a ≤ s.coreVault →
      CoreStep s { s with coreVault := s.coreVault - a, userCash := s.userCash - a }
  | claimReward {s : W} (a : Nat) : 0 < a → a ≤ s.fee → a ≤ s.coreVault →
      CoreStep s { s with coreVault := s.coreVault - a, fee := s.fee - a }
  | chargeFee {s : W} (a : Nat) : 0 < a → a + s.vNav ≤ s.userCash →
      CoreStep s { s with userCash := s.userCash - a, fee := s.fee + a }
  | front {s : W} (a : Nat) : 0 < a → a + s.iReserved ≤ s.insurance →
      CoreStep s { s with insurance := s.insurance - a, payout := s.payout + a, insFronted := s.insFronted + a }
  | repay {s : W} (a : Nat) : 0 < a → a ≤ s.insFronted → a ≤ s.fee →
      CoreStep s { s with fee := s.fee - a, insurance := s.insurance + a, insFronted := s.insFronted - a }
  | settlePayout {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      CoreStep s { s with payout := s.payout - a, userCash := s.userCash + a }
  | settleLoser {s : W} (rep toR : Nat) : 0 < rep + toR → rep + toR + s.vNav ≤ s.userCash →
      CoreStep s { s with userCash := s.userCash - (rep + toR), insurance := s.insurance + rep,
                          payout := s.payout + toR, insFronted := s.insFronted - min rep s.insFronted }
  | badDebtCover {s : W} (rep toR : Nat) : 0 < rep + toR → rep + toR ≤ s.buffer →
      CoreStep s { s with buffer := s.buffer - (rep + toR), insurance := s.insurance + rep,
                          payout := s.payout + toR, insFronted := s.insFronted - min rep s.insFronted }
  | sweepDustToIns {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      CoreStep s { s with payout := s.payout - a, insurance := s.insurance + a }
  | sweepDustToFee {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      CoreStep s { s with payout := s.payout - a, fee := s.fee + a }
  | sweepOrphanIns {s : W} (a : Nat) : 0 < a → a + s.iReserved ≤ s.insurance →
      CoreStep s { s with insurance := s.insurance - a, fee := s.fee + a }
  | sweepOrphanBufToFee {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      CoreStep s { s with buffer := s.buffer - a, fee := s.fee + a }
  | sweepOrphanBufToIns {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      CoreStep s { s with buffer := s.buffer - a, insurance := s.insurance + a }
  | tick {s : W} : CoreStep s { s with slot := s.slot + 1 }
  | vaultTradePnl {s : W} (nav : Nat) : nav ≠ s.vNav → nav ≤ s.userCash → CoreStep s { s with vNav := nav }

/-- Program 1, PercolatorVault: Deposit CPIs tokens into Core and mints shares, RequestWithdraw queues shares,
    CancelWithdraw unqueues shares without burning them, Withdraw burns queued shares and CPIs `p` out of Core
    (the exit gate is `p ≤ vNav`), Takeover hands `a` of NAV to another Core user. -/
inductive VaultStep : W → W → Prop
  | deposit {s : W} (a m : Nat) : 0 < a → 0 < m → VaultStep s { s with
      coreVault := s.coreVault + a, userCash := s.userCash + a, vNav := s.vNav + a, vShares := s.vShares + m }
  | request {s : W} (q : Nat) : 0 < q → s.vQueued + q ≤ s.vShares → VaultStep s { s with vQueued := s.vQueued + q }
  | cancel {s : W} (q : Nat) : 0 < q → q ≤ s.vQueued → VaultStep s { s with vQueued := s.vQueued - q }
  | withdraw {s : W} (b p : Nat) : 0 < b → b ≤ s.vQueued → p ≤ s.vNav → p ≤ s.coreVault → VaultStep s { s with
      coreVault := s.coreVault - p, userCash := s.userCash - p, vNav := s.vNav - p, vShares := s.vShares - b,
      vQueued := s.vQueued - b }
  | takeover {s : W} (a : Nat) : 0 < a → a ≤ s.vNav → VaultStep s { s with vNav := s.vNav - a }

/-- Program 2, InsuranceModule: Deposit CPIs tokens into Core's insurance bucket, RequestWithdraw queues shares and
    reserves cash `c`, CancelWithdraw unqueues shares without burning them and releases `c` of the reservation,
    Withdraw burns queued shares and CPIs `p` of reserved cash out of Core. -/
inductive InsStep : W → W → Prop
  | deposit {s : W} (a m : Nat) : 0 < a → 0 < m → InsStep s { s with
      coreVault := s.coreVault + a, insurance := s.insurance + a, iShares := s.iShares + m }
  | request {s : W} (q c : Nat) : 0 < q → s.iQueued + q ≤ s.iShares → s.iReserved + c ≤ s.insurance →
      InsStep s { s with iQueued := s.iQueued + q, iReserved := s.iReserved + c }
  | cancel {s : W} (q c : Nat) : 0 < q → q ≤ s.iQueued → c ≤ s.iReserved →
      InsStep s { s with iQueued := s.iQueued - q, iReserved := s.iReserved - c }
  | withdraw {s : W} (b p : Nat) : 0 < b → b ≤ s.iQueued → p ≤ s.iReserved → p ≤ s.coreVault → InsStep s { s with
      coreVault := s.coreVault - p, insurance := s.insurance - p, iShares := s.iShares - b,
      iQueued := s.iQueued - b, iReserved := s.iReserved - p }

/-- Program 3, RewardModule: a fee sweep moves `a` out of Core's fee bucket into the epoch pool, a claim pays
    `a` out of the unclaimed pool. -/
inductive RewardStep : W → W → Prop
  | sweepFees {s : W} (a : Nat) : 0 < a → a ≤ s.fee → a ≤ s.coreVault → RewardStep s { s with
      coreVault := s.coreVault - a, fee := s.fee - a, rPool := s.rPool + a }
  | claim {s : W} (a : Nat) : 0 < a → s.rClaimed + a ≤ s.rPool → RewardStep s { s with rClaimed := s.rClaimed + a }

/-- Program 4, GovernanceModule: Lock credits escrow and vault alike, a vote only extends the time lock,
    Finalize counts a passed proposal, Unlock needs the time lock to have expired and debits both alike. -/
inductive GovStep : W → W → Prop
  | lock {s : W} (a : Nat) : 0 < a → GovStep s { s with gVault := s.gVault + a, gEscrow := s.gEscrow + a }
  | vote {s : W} (votingEnd : Nat) : s.slot < votingEnd → s.gUnlockSlot < votingEnd →
      GovStep s { s with gUnlockSlot := votingEnd }
  | finalize {s : W} : GovStep s { s with gPassed := s.gPassed + 1 }
  | unlock {s : W} (a : Nat) : 0 < a → a ≤ s.gEscrow → s.gUnlockSlot ≤ s.slot →
      GovStep s { s with gVault := s.gVault - a, gEscrow := s.gEscrow - a }

/-- Program 5, OracleAdapter and matchers: the crank CPIs a new positive mark into Core within `maxMoveBps` of
    the old one and below the price cap `cap`, funding stays below its cap, and an AMM fill adds initial margin
    `im` only while total IM stays within a tenth of equity. -/
inductive OracleStep (cap : Nat) : W → W → Prop
  | crank {s : W} (p : Nat) : p ≠ s.mark → 0 < p → p ≤ cap → p * 10000 ≤ s.mark * (10000 + s.maxMoveBps) →
      s.mark * 10000 ≤ p * 10000 + s.mark * s.maxMoveBps → OracleStep cap s { s with mark := p }
  | setFunding {s : W} (r : Nat) : r ≠ s.fundingRate → r ≤ s.fundingCap → OracleStep cap s { s with fundingRate := r }
  | ammFill {s : W} (im : Nat) : 0 < im → 10 * (s.ammIm + im) ≤ s.ammEquity →
      OracleStep cap s { s with ammIm := s.ammIm + im }

/-! ## 2. Invariant, rely and guarantee of each program -/

/-- Step relation of program `i`. -/
def stepOf (cap : Nat) (i : Fin 6) : W → W → Prop :=
  match i.val with
  | 0 => CoreStep | 1 => VaultStep | 2 => InsStep | 3 => RewardStep | 4 => GovStep | _ => OracleStep cap

/-- Invariant of program `i` (`rules₀` and `auth₀` are the genesis rules and reward authority):
    0. five-bucket conservation and frozen rules, 1. vault LP solvency, 2. insurance LP solvency,
    3. reward pool conservation and pinned authority, 4. governance escrow fully reserved,
    5. positive capped mark, capped funding and the 10% AMM entry cap. -/
def invOf (rules₀ auth₀ cap : Nat) (i : Fin 6) (s : W) : Prop :=
  match i.val with
  | 0 => bucketSum s = s.coreVault ∧ s.rules = rules₀
  | 1 => s.vNav ≤ s.userCash ∧ s.vQueued ≤ s.vShares
  | 2 => s.iReserved ≤ s.insurance ∧ s.iQueued ≤ s.iShares
  | 3 => s.rClaimed ≤ s.rPool ∧ s.rAuth = auth₀
  | 4 => s.gEscrow ≤ s.gVault
  | _ => 0 < s.mark ∧ s.mark ≤ cap ∧ s.fundingRate ≤ s.fundingCap ∧ 10 * s.ammIm ≤ s.ammEquity

/-- What program `j` relies on every OTHER program to respect: its private fields are untouched, and where a
    foreign step may move a Core bucket (programs 0, 1, 2) the coupling it needs is kept: Core's surplus
    `coreVault - bucketSum` is unchanged, vault NAV stays backed, reserved insurance cash stays backed. -/
def relyOf (j : Fin 6) (s s' : W) : Prop :=
  match j.val with
  | 0 => s'.rules = s.rules ∧ bucketSum s' + s.coreVault = s'.coreVault + bucketSum s
  | 1 => s'.vShares = s.vShares ∧ s'.vQueued = s.vQueued ∧ (s.vNav ≤ s.userCash → s'.vNav ≤ s'.userCash)
  | 2 => s'.iShares = s.iShares ∧ s'.iQueued = s.iQueued ∧ s'.iReserved = s.iReserved ∧
      (s.iReserved ≤ s.insurance → s'.iReserved ≤ s'.insurance)
  | 3 => s'.rPool = s.rPool ∧ s'.rClaimed = s.rClaimed ∧ s'.rAuth = s.rAuth
  | 4 => s'.gVault = s.gVault ∧ s'.gEscrow = s.gEscrow
  | _ => s'.mark = s.mark ∧ s'.fundingRate = s.fundingRate ∧ s'.fundingCap = s.fundingCap ∧
      s'.ammIm = s.ammIm ∧ s'.ammEquity = s.ammEquity

/-- Guarantee of program `i`: each of its steps respects the rely of every other program. -/
def guarOf (i : Fin 6) (s s' : W) : Prop := ∀ j : Fin 6, j ≠ i → relyOf j s s'

/-- Case split on the six programs, in constructor form so `invOf`, `relyOf` and `stepOf` reduce. -/
theorem fin6_cases (i : Fin 6) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨
    i = ⟨3, by decide⟩ ∨ i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ := by
  rcases i with ⟨n, h⟩
  simp only [Fin.mk.injEq]
  omega

/-- Every step of program `i` taken from a state satisfying its own invariant respects every other rely. -/
theorem step_guar {rules₀ auth₀ cap : Nat} {i : Fin 6} {s s' : W} (hInv : invOf rules₀ auth₀ cap i s)
    (hStep : stepOf cap i s s') : guarOf i s s' := by
  intro j hne
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (cases hStep
       all_goals simp only [relyOf, invOf, bucketSum] at hInv ⊢
       all_goals and_intros
       all_goals first | exact True.intro | omega)

/-- Every step of program `i` preserves its own invariant. -/
theorem step_inv {rules₀ auth₀ cap : Nat} {i : Fin 6} {s s' : W} (hInv : invOf rules₀ auth₀ cap i s)
    (hStep : stepOf cap i s s') : invOf rules₀ auth₀ cap i s' := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases hStep
  all_goals simp only [invOf, bucketSum] at hInv ⊢
  all_goals and_intros
  all_goals first | exact True.intro | omega

/-- The invariant of program `j` is stable under its rely. -/
theorem rely_inv {rules₀ auth₀ cap : Nat} {j : Fin 6} {s s' : W} (hInv : invOf rules₀ auth₀ cap j s)
    (hRely : relyOf j s s') : invOf rules₀ auth₀ cap j s' := by
  rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [invOf, relyOf, bucketSum] at hInv hRely ⊢
  all_goals and_intros
  all_goals first | exact True.intro | omega

/-- The six `RGModule Percolator6World` instances. -/
def percolator6 (rules₀ auth₀ cap : Nat) (i : Fin 6) : RGModule W :=
  { step := stepOf cap i, rely := relyOf i, guar := guarOf i, inv := invOf rules₀ auth₀ cap i,
    guar_sound := fun _ _ => step_guar, inv_step := fun _ _ => step_inv, inv_rely := fun _ _ => rely_inv }

/-- All 30 ordered pairs of distinct programs are rely-guarantee compatible. -/
theorem percolator6_pairwise_compatible (rules₀ auth₀ cap : Nat) :
    PairwiseCompatible (percolator6 rules₀ auth₀ cap) :=
  fun _ j hne _ _ hGuar => hGuar j (Ne.symm hne)

/-! ## 3. Global safety over arbitrary interleavings -/

/-- The global promise, one named field per protocol guarantee. -/
structure GlobalSafe (rules₀ auth₀ cap : Nat) (s : W) : Prop where
  bucketsConserved : s.userCash + s.insurance + s.buffer + s.payout + s.fee = s.coreVault
  rulesFrozen : s.rules = rules₀
  vaultLpSolvent : s.vNav ≤ s.userCash ∧ s.vQueued ≤ s.vShares
  insuranceLpSolvent : s.iReserved ≤ s.insurance ∧ s.iQueued ≤ s.iShares
  rewardConserved : s.rClaimed ≤ s.rPool ∧ s.rAuth = auth₀
  escrowReserved : s.gEscrow ≤ s.gVault
  oracleBounded : 0 < s.mark ∧ s.mark ≤ cap ∧ s.fundingRate ≤ s.fundingCap ∧ 10 * s.ammIm ≤ s.ammEquity

/-- `GlobalSafe` is exactly the conjunction of the six program invariants. -/
theorem globalSafe_iff {rules₀ auth₀ cap : Nat} {s : W} :
    GlobalSafe rules₀ auth₀ cap s ↔ ∀ i, (percolator6 rules₀ auth₀ cap i).inv s := by
  constructor
  · intro h i
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h.bucketsConserved, h.rulesFrozen⟩
    · exact h.vaultLpSolvent
    · exact h.insuranceLpSolvent
    · exact h.rewardConserved
    · exact h.escrowReserved
    · exact h.oracleBounded
  · exact fun h => ⟨(h 0).1, (h 0).2, h 1, h 2, h 3, h 4, h 5⟩

/-- **Six-program global safety.** Any interleaved finite trace of Core, PercolatorVault, InsuranceModule,
    RewardModule, GovernanceModule and OracleAdapter steps preserves five-bucket conservation, frozen Core
    rules, vault and insurance LP solvency, reward pool conservation, escrow reserves and the oracle bounds. -/
theorem percolator6_global_safety {rules₀ auth₀ cap : Nat} {s₀ sₙ : W} (hSafe : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : Star (MultiModuleStep (percolator6 rules₀ auth₀ cap)) s₀ sₙ) : GlobalSafe rules₀ auth₀ cap sₙ :=
  globalSafe_iff.mpr (rg_n_compose _ (percolator6_pairwise_compatible rules₀ auth₀ cap) (globalSafe_iff.mp hSafe) hTr)

/-- **Compiled lift (conditional).** Given a STUTTERING forward simulation of each compiled program by its model
    step (each compiled step either leaves the ledger unchanged or takes one strict model step), every interleaved
    compiled trace ends in a state whose abstraction is `GlobalSafe`. The six `RefinesStutterStep` hypotheses are
    NOT discharged in this file. -/
theorem percolator6_compiled_safety {α : Type} {R : α → W → Prop} {Cs : Fin 6 → α → α → Prop}
    {rules₀ auth₀ cap : Nat} (hRef : ∀ i, RefinesStutterStep R (Cs i) (percolator6 rules₀ auth₀ cap i).step)
    {c₀ cₙ : α} {s₀ : W} (hR₀ : R c₀ s₀) (hSafe : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : Star (MultiCompiledStep Cs) c₀ cₙ) : ∃ sₙ, R cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ := by
  obtain ⟨sₙ, hRₙ, hInv⟩ := rg_lifts_multi_compiled_stutter (percolator6 rules₀ auth₀ cap) hRef
    (percolator6_pairwise_compatible rules₀ auth₀ cap) hR₀ (globalSafe_iff.mp hSafe) hTr
  exact ⟨sₙ, hRₙ, globalSafe_iff.mpr hInv⟩

/-- Multi-step form of `percolator6_compiled_safety` where each step refines a `Star` of model steps. -/
theorem percolator6_compiled_safety_star {α : Type} {R : α → W → Prop} {Cs : Fin 6 → α → α → Prop}
    {rules₀ auth₀ cap : Nat} (hRef : ∀ i, RefinesStep R (Cs i) (Star (percolator6 rules₀ auth₀ cap i).step))
    {c₀ cₙ : α} {s₀ : W} (hR₀ : R c₀ s₀) (hSafe : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : Star (MultiCompiledStep Cs) c₀ cₙ) : ∃ sₙ, R cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ := by
  obtain ⟨sₙ, hRₙ, hATr⟩ := sim_lifts_trace (CStep := MultiCompiledStep Cs)
    (AStep := fun s s' => ∃ i : Fin 6, Star (percolator6 rules₀ auth₀ cap i).step s s')
    (fun c c' s hR ⟨i, hCi⟩ => (hRef i c c' s hR hCi).imp fun _ h => ⟨h.1, i, h.2⟩) hR₀ hTr
  refine ⟨sₙ, hRₙ, globalSafe_iff.mpr (AbstractTrace.preserves_inv
    (I := fun s => ∀ i, (percolator6 rules₀ auth₀ cap i).inv s) ?_ (globalSafe_iff.mp hSafe) hATr)⟩
  rintro a b hInv ⟨i, hSeg⟩
  exact rg_n_compose (percolator6 rules₀ auth₀ cap) (percolator6_pairwise_compatible rules₀ auth₀ cap) hInv
    (by induction hSeg with | refl => exact .refl _ | step _ st ih => exact .step ih (.step i st))

/-! ## 4. Non-triviality: no identity steps, and a concrete trace through all six programs -/

/-- Zero identity-collapse: no step of any of the six programs leaves the world unchanged. -/
theorem percolator6_no_identity_step {cap : Nat} {i : Fin 6} {s s' : W} (hStep : stepOf cap i s s') : s' ≠ s := by
  intro hEq
  cases s
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases hStep
  all_goals simp only [Percolator6World.mk.injEq] at *
  all_goals omega

/-- A safe genesis: 100 atoms of user cash, 50 of insurance, mark 1000 with a 5% move cap. -/
def genesis : W := {
    coreVault := 150, userCash := 100, insurance := 50, buffer := 0, payout := 0, fee := 0, rules := 7,
    insFronted := 0, slot := 0, vShares := 0, vNav := 0, vQueued := 0, iShares := 0, iQueued := 0, iReserved := 0,
    rPool := 0, rClaimed := 0, rAuth := 9, gVault := 0, gEscrow := 0, gPassed := 0, gUnlockSlot := 0,
    mark := 1000, maxMoveBps := 500, fundingRate := 0, fundingCap := 10, ammIm := 0, ammEquity := 1000 }
theorem genesis_safe : GlobalSafe 7 9 2000 genesis := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- **Non-vacuous witness.** From `genesis`, a ten-step trace in which EVERY program moves money or state: a
    vault deposit into Core (+40), a Core fee charge (10), a reward fee sweep out of Core (10) and a claim (4),
    an insurance deposit into Core (+25), a governance lock (30), vote, clock tick and partial unlock (20), and an
    oracle crank (1000 to 1040). The end state has the stated balances and is `GlobalSafe`. -/
theorem percolator6_trace_witness : ∃ sₙ, Star (MultiModuleStep (percolator6 7 9 2000)) genesis sₙ ∧
    GlobalSafe 7 9 2000 sₙ ∧ sₙ.coreVault = 205 ∧ sₙ.userCash = 130 ∧ sₙ.vNav = 40 ∧ sₙ.vShares = 40 ∧
    sₙ.insurance = 75 ∧ sₙ.iShares = 25 ∧ sₙ.rPool = 10 ∧ sₙ.rClaimed = 4 ∧ sₙ.gVault = 10 ∧ sₙ.gEscrow = 10 ∧
    sₙ.gUnlockSlot = 1 ∧ sₙ.mark = 1040 :=
  let t := AbstractTrace.refl genesis
    |>.step (.step (Ms := percolator6 7 9 2000) 1 (.deposit 40 40 (by decide) (by decide)))
    |>.step (.step 0 (.chargeFee 10 (by decide) (by decide)))
    |>.step (.step 3 (.sweepFees 10 (by decide) (by decide) (by decide)))
    |>.step (.step 3 (.claim 4 (by decide) (by decide)))
    |>.step (.step 2 (.deposit 25 25 (by decide) (by decide)))
    |>.step (.step 4 (.lock 30 (by decide)))
    |>.step (.step 4 (.vote 1 (by decide) (by decide)))
    |>.step (.step 0 .tick)
    |>.step (.step 4 (.unlock 20 (by decide) (by decide) (by decide)))
    |>.step (.step 5 (.crank 1040 (by decide) (by decide) (by decide) (by decide) (by decide)))
  ⟨_, t, percolator6_global_safety genesis_safe t, by decide⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCrossProgram6."

end Percolator.Verify.PromiseCrossProgram6
