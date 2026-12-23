/-
  Percolator.Verify.PromiseCoreOutageWindDown
  User promise: an oracle outage can never trap a trader
  (`STATUS_ACTIVE -> STATUS_WINDDOWN -> STATUS_RESOLVED -> claimed / flat`).
  1. `outage_winddown_permissionless_progress`: once the oracle is stale past the timeout, any third
     party can start the wind-down, clear legs, resolve and claim. Only withdrawal needs the owner.
  2. `winddown_bounded_exit_game`: instantiates `AbstractExitGame` (`Game`, `Contract`, `ValueContract`).
     Against every interleaving of other parties a trader exits FLAT (`legs = 0`, resolved, PnL
     claimed) within `legs + 2` cranks and keeps the payout floor (losing, winning, haircut claims).
  3. `censorship_window_health_preservation`: censoring oracle updates for a `K = 4` slot window
     cannot push a position with `mm = 1000` bps (`liqFee = 50` bps) into bad debt, for every
     per-update move cap `m <= 200` bps.
  Honesty note. Sections 1 to 4 are a protocol-level model in generic `Nat` arithmetic. Section 5
  ties its guards to the compiled Core handlers as far as their specs reach. Those specs read
  "success implies effect", so the existence of a permissionless crank is a model statement.
-/
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractTradeAndLiqSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.PromiseCoreOutageWindDown
open Percolator.Verify.AbstractExitGame

/-! ## 1. Lifecycle model -/

inductive Phase where | active | windDown | resolved
  deriving DecidableEq
/-- Who submits a transaction. Third parties hold no key of the trader. -/
inductive Party where | owner | thirdParty
inductive Act where | startWindDown | clearLeg | resolve | claim | withdraw (amt : Nat)

/-- One trader's view of one market. The mark price is frozen during wind-down (oracle updates
    need `STATUS_ACTIVE`), so the loss still `owed` on unsettled legs is a fixed number. -/
structure Trader where
  phase : Phase
  (stale timeout legs equity owed pnl pool tot num den fronted : Nat)

/-- Pro-rata resolved payout `pnl * num / den` (zero when `den = 0`, as in the handler). -/
def payout (s : Trader) : Nat := s.pnl * s.num / s.den
/-- Protocol transitions. `clear` settles one leg: a loss `l` (at most what is owed) leaves
    equity, with truncation modelling the bad-debt write-off, a gain `g` joins the PnL claim, and
    the market pool and total may move. `resolve` freezes `num / den = min pool tot / tot` and
    cancels insurance-fronted debt. `claim` credits the pro-rata payout. -/
inductive Step : Party → Trader → Act → Trader → Prop where
  | start (who : Party) (s : Trader) : s.phase = .active → s.timeout < s.stale →
      Step who s .startWindDown { s with phase := .windDown }
  | clear (who : Party) (s : Trader) (l g pool tot : Nat) : s.phase = .windDown → 0 < s.legs → l ≤ s.owed →
      Step who s .clearLeg { s with
        legs := s.legs - 1, owed := s.owed - l, equity := s.equity - l, pnl := s.pnl + g, pool := pool, tot := tot }
  | resolve (who : Party) (s : Trader) : s.phase = .windDown → s.legs = 0 →
      Step who s .resolve { s with phase := .resolved, num := min s.pool s.tot, den := s.tot, fronted := 0 }
  | claim (who : Party) (s : Trader) : s.phase = .resolved → 0 < s.pnl →
      Step who s .claim { s with pnl := 0, equity := s.equity + payout s }
  | withdraw (s : Trader) (amt : Nat) : amt ≤ s.equity →
      Step .owner s (.withdraw amt) { s with equity := s.equity - amt }

def Enabled : Act → Trader → Prop
  | .startWindDown, s => s.phase = .active ∧ s.timeout < s.stale
  | .clearLeg, s => s.phase = .windDown ∧ 0 < s.legs
  | .resolve, s => s.phase = .windDown ∧ s.legs = 0
  | .claim, s => s.phase = .resolved ∧ 0 < s.pnl
  | .withdraw amt, s => amt ≤ s.equity
/-- A permissionless crank by anybody but the owner. -/
def Crank (s t : Trader) : Prop := ∃ a, Step .thirdParty s a t
/-- Wind-down invariant. A resolved trader is FLAT: `resolve` needs `legs = 0` and no later step
    reopens a leg, so a resolved state with open legs is unreachable and excluded here. -/
def Inv (s : Trader) : Prop := s.phase ≠ .active ∧ (s.phase = .resolved → s.num ≤ s.den ∧ s.legs = 0)
/-- Exit: resolved, every leg cleared (`legs = 0`) and the PnL claim settled. -/
def Goal (s : Trader) : Prop := s.phase = .resolved ∧ s.pnl = 0 ∧ s.legs = 0
/-- The crank a keeper prepares from an observed state. -/
def next (s : Trader) : Act :=
  if s.phase = .resolved then .claim else if s.legs = 0 then .resolve else .clearLeg
/-- Remaining work: one crank per open leg, then resolve, then claim. -/
def rank (s : Trader) : Nat := if s.phase = .resolved then (if s.pnl = 0 then 0 else 1) else s.legs + 2
/-- Guaranteed exit value: equity plus the resolved claim, net of the frozen-mark loss. -/
def floor (s : Trader) : Nat := s.equity + (if s.phase = .resolved then payout s else 0) - s.owed

/-! ## 2. Crank facts -/

theorem crank_exists {s : Trader} {a : Act} (hw : ∀ amt, a ≠ .withdraw amt) (h : Enabled a s) :
    ∃ u, Step .thirdParty s a u := by
  cases a with
  | startWindDown => exact ⟨_, .start _ s h.1 h.2⟩
  | clearLeg => exact ⟨_, .clear _ s 0 0 s.pool s.tot h.1 h.2 (Nat.zero_le _)⟩
  | resolve => exact ⟨_, .resolve _ s h.1 h.2⟩
  | claim => exact ⟨_, .claim _ s h.1 h.2⟩
  | withdraw amt => exact absurd rfl (hw amt)

/-- Every third-party crank keeps the invariant, strictly lowers the rank and never lowers the floor. -/
theorem crank_facts {s u : Trader} {a : Act} (ok : Inv s) (h : Step .thirdParty s a u) :
    Inv u ∧ rank u < rank s ∧ floor s ≤ floor u := by
  cases h
  all_goals grind [Inv, rank, floor, payout, Nat.min_le_right]

theorem env_facts {s t : Trader} (ok : Inv s) (h : EnvStar Crank s t) :
    Inv t ∧ floor s ≤ floor t ∧ (t = s ∨ rank t < rank s) := by
  induction h with
  | refl => exact ⟨ok, Nat.le_refl _, Or.inl rfl⟩
  | tail _ hStep ih =>
    obtain ⟨a, hA⟩ := hStep
    obtain ⟨hI, hR, hF⟩ := crank_facts ih.1 hA
    exact ⟨hI, Nat.le_trans ih.2.1 hF, Or.inr (ih.2.2.elim (fun e => e ▸ hR) (Nat.lt_trans hR))⟩

theorem next_enabled {s : Trader} (ok : Inv s) (live : ¬ Goal s) : Enabled (next s) s := by
  cases hp : s.phase
  all_goals grind [next, Enabled, Goal, Inv]
theorem next_not_withdraw (s : Trader) (amt : Nat) : next s ≠ .withdraw amt := by
  grind [next]

/-! ## 3. The exit game: `Game`, `Contract`, `ValueContract` -/

/-- A turn costs one transaction fee. A crank that went stale because somebody else already
    advanced the market fails as a no-op and still pays its fee. -/
def game : Game Trader Trader Act :=
  { inv := Inv, goal := Goal, observe := id, choose := next, rank := rank, env := EnvStar Crank, cap := 1,
    ready := fun s a => Enabled a s,
    result := fun t a u fee => fee = 1 ∧ (Step .thirdParty t a u ∨ (¬ Enabled a t ∧ u = t)) }

theorem game_turn {s t u : Trader} {fee : Nat} (ok : Inv s) (live : ¬ Goal s) (env : EnvStar Crank s t)
    (h : game.result t (next s) u fee) :
    Inv u ∧ fee ≤ 1 ∧ rank u < rank s ∧ floor t ≤ floor u := by
  obtain ⟨hI, -, hR⟩ := env_facts ok env
  obtain ⟨rfl, hStep | ⟨hOff, rfl⟩⟩ := h
  · obtain ⟨hI', hR', hF'⟩ := crank_facts hI hStep
    exact ⟨hI', Nat.le_refl _, hR.elim (fun e => e ▸ hR') (Nat.lt_trans hR'), hF'⟩
  · exact ⟨hI, Nat.le_refl _, hR.resolve_left fun e =>
      hOff ((congrArg (Enabled (next s)) e).mpr (next_enabled ok live)), Nat.le_refl _⟩

theorem contract : Contract game where
  zero := fun s (ok : Inv s) (h0 : rank s = 0) => show Goal s by grind [rank, Goal, Inv]
  available := fun _ ok live => next_enabled ok live
  quiet := fun s _ => .refl s
  closed := fun _ _ ok env => (env_facts ok env).1
  sticky := fun s t ok (goal : Goal s) env =>
    (env_facts ok env).2.2.elim (fun e => e ▸ goal) fun (h : rank t < rank s) => by grind [rank, Goal]
  decision := fun s t _ _ _ => by
    by_cases hOn : Enabled (next s) t
    · obtain ⟨u, hu⟩ := crank_exists (next_not_withdraw s) hOn
      exact ⟨u, 1, .mk ⟨rfl, Or.inl hu⟩⟩
    · exact ⟨t, 1, .mk ⟨rfl, Or.inr ⟨hOn, rfl⟩⟩⟩
  decrease := fun _ _ _ _ ok live env step =>
    let ⟨hI, hFee, hR, _⟩ := game_turn ok live env step
    ⟨hI, hFee, Or.inr hR⟩

theorem value : ValueContract game (fun s => s.equity) floor where
  env_lb := fun _ _ ok env => (env_facts ok env).2.1
  step_lb := fun _ _ _ _ ok live env step => (game_turn ok live env step).2.2.2
  goal_val := fun s _ (goal : Goal s) => by
    simp only [floor, payout, goal.1, goal.2.1, ↓reduceIte, Nat.zero_mul, Nat.zero_div]
    omega

/-! ## 4. User promises -/

/-- **Permissionless progress.** With the oracle stale past the timeout a third party can start the
    wind-down, and every unfinished state then offers a third-party crank that strictly lowers the
    remaining work. No third party can ever withdraw, the owner can. -/
theorem outage_winddown_permissionless_progress (s : Trader) :
    (s.phase = .active → s.timeout < s.stale → ∃ u, Step .thirdParty s .startWindDown u ∧ Inv u) ∧
    (Inv s → ¬ Goal s → ∃ u, Step .thirdParty s (next s) u ∧ rank u < rank s) ∧
    (∀ amt u, ¬ Step .thirdParty s (.withdraw amt) u) ∧
    (∀ amt, amt ≤ s.equity → ∃ u, Step .owner s (.withdraw amt) u ∧ u.equity = s.equity - amt) := by
  refine ⟨fun hp hs => ⟨_, .start _ s hp hs, by simp [Inv]⟩, fun ok live => ?_, fun _ _ h => (nomatch h),
    fun amt h => ⟨_, .withdraw s amt h, rfl⟩⟩
  obtain ⟨u, hu⟩ := crank_exists (next_not_withdraw s) (next_enabled ok live)
  exact ⟨u, hu, (crank_facts ok hu).2.1⟩

/-- **Bounded exit game.** From any `Inv` state (winding down, or resolved and flat), every play of
    `rank s` turns against arbitrary third-party interleavings ends at `Goal`: resolved, claimed and FLAT
    (`Goal z` contains `z.legs = 0`, every open leg was cleared on the way). It costs at most `legs + 2`
    fees and credits at least the floor. Such a play always exists. -/
theorem winddown_bounded_exit_game {s : Trader} (ok : Inv s) :
    (∃ z cost, Play game s (rank s) z cost) ∧
    ∀ z cost, Play game s (rank s) z cost → Goal z ∧ cost ≤ s.legs + 2 ∧ floor s ≤ z.equity := by
  refine ⟨playable game contract (rank s) s ok, fun z cost p => ?_⟩
  obtain ⟨hGoal, hCost⟩ := bound_at_rank game contract p ok
  have hRank : rank s ≤ s.legs + 2 := by grind [rank]
  exact ⟨hGoal, Nat.le_trans (Nat.mul_one (rank s) ▸ hCost) hRank,
    (valued_play_bound game contract value p ok (Nat.le_refl _)).2.2⟩

/-- The audit counterexample is gone: a resolved trader with open legs satisfies neither `Inv` nor
    `Goal`, so "resolved with settled PnL" can no longer stand in for a flat exit. -/
theorem resolved_with_open_legs_excluded {s : Trader} (hp : s.phase = .resolved) (hl : 0 < s.legs) :
    ¬ Inv s ∧ ¬ Goal s :=
  ⟨fun ok => Nat.ne_of_gt hl (ok.2 hp).2, fun g => Nat.ne_of_gt hl g.2.2⟩

/-- **Payout floor by case.** Losing claim: equity net of the frozen-mark loss survives. Winning
    claim in a solvent market (`num = den`): the full PnL is credited. Haircut claim: the credit
    is pro rata `pnl * num / den`, never more than the PnL itself. -/
theorem exit_value_cases {s z : Trader} {cost : Nat} (ok : Inv s) (p : Play game s (rank s) z cost) :
    s.equity - s.owed ≤ z.equity ∧
    (s.phase = .resolved → s.equity + s.pnl * s.num / s.den - s.owed ≤ z.equity ∧ payout s ≤ s.pnl) ∧
    (s.phase = .resolved → s.num = s.den → 0 < s.den → s.equity + s.pnl - s.owed ≤ z.equity) := by
  have hF := ((winddown_bounded_exit_game ok).2 z cost p).2.2
  unfold floor at hF
  refine ⟨by omega, fun hp => ?_, fun hp hEq hPos => ?_⟩
  · simp only [hp, ↓reduceIte] at hF
    exact ⟨hF, Nat.div_le_of_le_mul (Nat.mul_comm s.den s.pnl ▸ Nat.mul_le_mul_left _ (ok.2 hp).1)⟩
  · simpa only [hp, ↓reduceIte, payout, hEq, Nat.mul_div_cancel _ hPos] using hF

/-- Resolution freezes the haircut ratio at `min pool tot / tot` and cancels fronted debt. -/
theorem resolve_freezes_ratio {who : Party} {s u : Trader} (h : Step who s .resolve u) :
    u.num = min s.pool s.tot ∧ u.den = s.tot ∧ u.fronted = 0 ∧ u.num ≤ s.pool := by
  cases h
  exact ⟨rfl, rfl, rfl, Nat.min_le_left _ _⟩

/-- No unbacked claims: pro-rata payouts of claims totalling at most `den` fit inside `num`. -/
theorem pro_rata_claims_fit_pool (num den : Nat) (claims : List Nat) (hd : 0 < den) (h : claims.sum ≤ den) :
    (claims.map fun c => c * num / den).sum ≤ num := by
  have key : ∀ cs : List Nat, (cs.map fun c => c * num / den).sum * den ≤ cs.sum * num := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (key claims) (Nat.mul_comm num den ▸ Nat.mul_le_mul_right num h)) hd

/-! ## 5. Censorship window and compiled grounding -/

open AbstractCensorshipBounds TypedAdlSafety
private theorem k4_band : ∀ m, m ≤ 200 →
    (M + 2 * m) * Nb m (4 - 1) * (D + 50) ≤ M ^ 4 * (D + 1000) ∧
    M ^ 4 * (D - 1000) ≤ (M - 2 * m) * Lo m (4 - 1) * (D - 50) := by decide +kernel
/-- **Censorship window.** `p -> q` is any legal oracle path over a `K = 4` slot window after a gap
    (`LegalWindow`, each update clamped by the compiled `effMove` rule). A position with `1000` bps
    maintenance margin at `p` covers its loss plus the `50` bps fee at `q` (`window_survival`). -/
theorem censorship_window_health_preservation {m last t p q qty PS eq₀ liqFee : Nat} (hm : m ≤ 200)
    (hPS : 0 < PS) (hl : last + 2 ≤ t) (hW : LegalWindow m last t 4 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival (Nat.le_trans hm (by decide)) hPS (by decide) (by decide) hl (by decide) hW
    (k4_band m hm).1 (k4_band m hm).2 hMm hFee

/-- The model payout is the compiled claim amount (`handleClaimResolved_spec` pays
    `resolvedPayout`, `resolveMarket_effect` stores `min realizedPool totalPosPnl / totalPosPnl`). -/
theorem payout_matches_compiled_claim (m : Percolator.Market) (l : Percolator.Leg) (s : Trader)
    (hp : s.pnl = l.posPnl.toNat) (hn : s.num = m.resolvedNum.toNat) (hd : s.den = m.resolvedDen.toNat) :
    payout s = AbstractTradeAndLiqSpecs.resolvedPayout m l := by
  rw [payout, hp, hn, hd, AbstractTradeAndLiqSpecs.resolvedPayout]

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts in
/-- Compiled `Op StartWindDown` succeeds only on an `ACTIVE` market whose oracle staleness exceeds
    `maxStaleness`, and its whole effect is `status := STATUS_WINDDOWN`. No signer is consulted. -/
theorem compiled_startWindDown_needs_stale_oracle {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix) (funded : ExitViewAuto.ExistingFunded c metas)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : StartWindDownAccs.Bundle c metas signers ix p,
      (Market.readBytes b.mktAcct.data).status = STATUS_ACTIVE ∧
      (Market.readBytes b.mktAcct.data).maxStaleness <
        (if b.tx.sPre.slot ≥ (Market.readBytes b.mktAcct.data).lastOracleSlot
          then b.tx.sPre.slot - (Market.readBytes b.mktAcct.data).lastOracleSlot else 0) ∧
      ∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        Market.readBytes a.data = { Market.readBytes b.mktAcct.data with status := STATUS_WINDDOWN } := by
  obtain ⟨b, hAct, hStale, ⟨a, ha, -, -, hPost⟩, -⟩ :=
    AbstractSimpleSpecs.handleStartWindDown_spec bounds funded run
  exact ⟨b, hAct, hStale, a, ha, hPost⟩

open LeanSVM LeanSVM.Verify Percolator in
/-- Compiled `Op WithdrawCollateral` succeeds only when the portfolio's stored owner signed. -/
theorem compiled_withdraw_needs_owner_signature {c metas signers ix pid hCpi post}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (funds : ExitViewAuto.TransferFunds c metas)
    (h : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7,
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner = b.key 2 ∧ b.key 2 ∈ signers := by
  obtain ⟨b, auth, -, owner, -⟩ := AbstractVaultSpecs.handleWithdrawCollateral_spec hB hPol hNe22 funds h
  exact ⟨b, owner, auth.signer⟩

/-! ## 6. Non-vacuous witness -/

/-- A trader two legs deep in a wind-down, owing `30` at the frozen mark on `100` of equity. -/
def sampleTrader : Trader :=
  { phase := .windDown, stale := 500, timeout := 150, legs := 2, equity := 100, owed := 30, pnl := 0,
    pool := 40, tot := 80, num := 0, den := 0, fronted := 5 }

theorem exit_game_witness :
    Inv sampleTrader ∧ ∃ z cost, Play game sampleTrader 4 z cost ∧ Goal z ∧ cost ≤ 4 ∧ 70 ≤ z.equity := by
  have ok : Inv sampleTrader := ⟨by decide, fun h => nomatch h⟩
  obtain ⟨⟨z, cost, p⟩, hAll⟩ := winddown_bounded_exit_game ok
  exact ⟨ok, z, cost, p, hAll z cost p⟩

end Percolator.Verify.PromiseCoreOutageWindDown

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreOutageWindDown."
