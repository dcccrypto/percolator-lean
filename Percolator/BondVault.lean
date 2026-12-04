/-
  Percolator.BondVault
  **M3 Part G — capacity bonds: ties to the core invariants (abstract footprint model).**

  States and proves Part G of `port-notes/STATEMENTS-M3-bonds.md` (G1–G5, incl. the review-fix-5
  backstop halt) over an ABSTRACT world model in the style of M1 `Percolator.TrancheVault` /
  M4 `Percolator.RescueVault` (pure `Nat` kernels + explicit frame fields), NOT over compiled sBPF
  handlers. Self-contained: the `Core` model and the receipt-sum helpers are re-stated (and
  re-proved) here, M1/M4 being on other branches.

  Model.
    * `Core`: Toly's 5 buckets in his form `C + I + R + S + F = V ∧ V ≤ T_actual`, with `C` split
      into the vault-owned LP portfolio's capital `cVault`, the vault's TWO backing pots `cPot0`
      / `cPot1` (`domain` and its sibling; `cPot := cPot0 + cPot1`) and every other portfolio
      `cOthers`, plus frame witnesses `pfl` (per-portfolio), `insMkt`
      (per-market insurance), `mkt` (per-market digest). The satellite reaches the core ONLY
      through `deposit`/`withdraw` on the vault LP portfolio (tag 108 core Deposit, tag 110 Live
      `withdraw_not_atomic`) and `potWithdraw src` (tag 110 Resolved `vault_pot_principal_withdraw`,
      which debits ONE `source_domain` pot).
    * `BV`: the bond tranche + the vault-LP fields bonds read: senior claim `Cs`, bond claim `K`,
      bond shares `B`, G9 backstop receivable `bs`, senior draw outstanding `sd`, mode `live`,
      coupon receivable `R`, cooldown `cd`. NO admin / strategist field.
    * Bond positions: `posOwner`, `posShares`, `pending` (requested shares), `reqSlot`; user SPL
      balances `tok`.
  Readings. Live bond reading `vLive = cVault − bs` (net of the G9 backstop, GH#561) minus a
  per-exit worse-price discount `wd` (tag 110 prices at `v_worse`); Resolved reading
  `vRes = cPot0 + cPot1` (BOTH pots' physical idle backing, `vault_physical_idle_backing_atoms`).
  Handlers: `deposit` (108, incl. the `sd ≠ 0 ∨ bs ≠ 0` pause guard), `request` (109, `sh = 0`
  cancels), `exitLive` (110 Live, guarded by the RUST-FAITHFUL Live model `bondExitLiveRust` (F1r):
  backstop halt, lag, NAV-flow, matured-resolve, harvest, nav, deficit, cooldown, slippage, OI
  lock, and flat-LP / liquidity ONLY when the payout is non-zero), `exitRes` (110 Resolved, the
  two-pot `bondExitResolvedPot` (F5p) from source pot `src`), `couponSettle` (accrual into `K` and
  `R`), `couponPay` (78 fee-leg relabel, `couponPayFromLeg`).
  Synced with `Percolator.BondMathGfix` after the Gemini post-fix review (4 Dec 2026,
  `port-notes/REVIEW-M3-gfix-gemini.md`, P1-1 / P1-2).

  Headline theorems (G1–G5):
    G1 `g1_conservation_tie`, `g1_conservation_trace`, `g1_bridge` — every handler preserves the
       satellite invariant (Toly's `C+I+R+S+F = V ∧ V ≤ T_actual`, NOT `V == SPL`; positions sum
       ≤ B; pending ≤ position; `B = 0 ↔ K = 0`); value moves only between the signer's token
       account and `T_actual`, 1:1; the bond reading is bounded by vault portfolio + pots.
    G2 `g2_footprint`, `g2_exit_layers`, `g2_deposit_layers` — each handler writes only the
       vault LP portfolio / pots, the tranche, ONE position and the signer's token account;
       `cOthers, I, R, S, F, pfl, insMkt, mkt` are frame; request / coupon ops touch no core
       field. Exits leave the senior value equal and the junior value not lower, deposits change
       only the bond layer.
    G3 `g3_insurance_untouched`, `g3_backstop_halt`, `g3_deposit_paused`, `g3_value_ops_halt`,
       `g3_live_payout_le_net` — no M3 op changes `I`, any market's insurance or the backstop
       receivable; a Live exit AND a tag-108 deposit are REFUSED while a senior draw or a G9
       backstop is outstanding (review fix 5; Gemini post-fix P1-1), and a Live exit pays at
       most the net-of-backstop value.
    G4 `g4a_senior_layer_never_falls`, `g4_claims_untouched`, `g4c_resolved_escape` — the senior
       claim and senior draw are never written, and the senior LAYER at both readings never
       falls under any M3 op (so M3 never blocks a senior redemption Thm 4a / M1-G3 would allow);
       the junior gate is only tightened by bonds (`BondMath.gate_antitone`, D3); bond holders
       get the weaker liveness of Part F plus the Resolved escape at world level — which needs
       the chosen source pot to cover the payout (`g4c_resolved_escape`), is refused from both
       pots when each is short (`g4c_split_pot_refused`, F-M3-RES (b)), and exists for SOME
       pot iff the larger pot covers it (`g4c_resolved_escape_exact`). Live zero-payout exits
       burn shares for 0 (`exitLive_zero_payout_burns`, F1r).
    G5 `g5_holder_only` — no admin field; request / exit admitted only for the position owner;
       a deposit into a non-empty position only by its owner.

  ## SPEC DEPARTURE
  1. **Third tranche / bond-exit liveness** (full text in `Percolator.BondMath`): bond holders do
     NOT get Thm 4a/4b; Live exits are refused by the OI lock, the engine flat-LP requirement
     (one dust leg blocks every Live exit with a POSITIVE payout, review M-3; a zero-payout exit skips it, F1r), the G9 backstop halt, price lag, harvest
     pending, `nav < c_eff`, undrawn deficit; Resolved is the escape. *Alternative:* separate
     flat `PercolatorVault`s per risk class.
  2. **Abstract, not compiled.** Model-level ties; compiled-satellite refinement NOT done.
  3. **Abstractions.** The Live reading is `cVault − bs − wd` (V2.2's `v_worse` also reads pot
     NAV and LP mark; the worse-price discount `wd` is a free per-exit parameter, so every claim
     holds for every such reading). Engine liquidity is modelled as `cVault`; since
     `payLive ≤ vLive ≤ cVault`, the `free < payout` refusal never fires in this model
     (`exitLive_liquidity_never_binds`, Gemini post-fix P2-1). In V2.2 it CAN fire (pot NAV in
     `v_worse`, LP capital alone in `free`), so on that one guard the model admits a superset of
     Rust's Live exits; the safety claims (G1-G3, G4a) quantify over admitted exits and stay
     sound, the liveness claims (G4c) are about Resolved and unaffected. The coupon accrual
     amount `x` is a free parameter (its cap is `BondMath.coupon_settle_cap`, E3). `couponSettle`
     / `couponPay` are UNGATED over-approximations (Rust: Live/draw/whole gates, `coupon_gate_open`,
     and tag 78 reading only `sd`, BondMathGfix G3b): they move no core field, so conservation,
     footprint and G3/G4 hold for any admission policy, and every gate only refuses more (Gemini
     post-fix P2-2). Deposit-side refusals outside the value model (mode/lag/caps GH#574,
     `min_shares`, `vault_lp_draw_then_book` booking before the pause check) only refuse more.
     The out-of-model Live/Resolved refusals (mode, token accounts/balance, A4, the source-domain
     PAIR check, pot status / `source.fresh_reserved_backing` gates, `u64` bound on the Resolved
     payout) only refuse more. The coupon meter `U` is NOT tracked here; its (K, R, U) state
     machine (E4) and the phantom-`U` finding F-M3-U are proved in `Percolator.BondMathGfix`.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps.
-/
import Percolator.BondMath
import Percolator.BondMathGfix

namespace Percolator.BondVault

open Percolator.BondMath

abbrev Key := Nat

/-! ===========================================================================
    SECTION 1: model
    =========================================================================== -/

/-- Abstract core books (Toly's 5 buckets; `T` = `T_actual`); `C = cVault + cPot + cOthers`. -/
structure Core where
  cVault  : Nat
  cPot0   : Nat
  cPot1   : Nat
  cOthers : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
  pfl    : Key → Nat
  insMkt : Nat → Nat
  mkt    : Nat → Nat

/-- Both backing pots of the vault's asset pair (`domain` and its sibling): the combined
    physical idle backing `vault_physical_idle_backing_atoms` (v16_program.rs:37877). -/
def Core.cPot (c : Core) : Nat := c.cPot0 + c.cPot1
/-- The single `source_domain` pot a Resolved exit debits (`false` = even/long domain,
    `true` = odd/short sibling; `vault_pot_principal_withdraw`, v16_program.rs:42358). -/
def Core.pot (c : Core) (src : Bool) : Nat := if src then c.cPot1 else c.cPot0

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Core.Inv (c : Core) : Prop :=
  c.cVault + (c.cPot0 + c.cPot1) + c.cOthers + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

def Core.deposit (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault + a, V := c.V + a, T := c.T + a }
def Core.withdraw (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault - a, V := c.V - a, T := c.T - a }
/-- Resolved single-pot withdrawal: debits ONLY the `src` pot. -/
def Core.potWithdraw (c : Core) (src : Bool) (a : Nat) : Core :=
  { c with cPot0 := (if src then c.cPot0 else c.cPot0 - a),
           cPot1 := (if src then c.cPot1 - a else c.cPot1), V := c.V - a, T := c.T - a }

/-- Bond tranche + the vault-LP fields bonds read. NO admin / strategist field. -/
structure BV where
  Cs   : Nat
  K    : Nat
  B    : Nat
  bs   : Nat
  sd   : Nat
  live : Bool
  R    : Nat
  cd   : Nat

structure World where
  core      : Core
  bv        : BV
  tok       : Key → Nat
  posOwner  : Key → Key
  posShares : Key → Nat
  pending   : Key → Nat
  reqSlot   : Key → Nat

/-- Live bond reading, net of the G9 backstop. -/
def World.vLive (w : World) : Nat := w.core.cVault - w.bv.bs
/-- Resolved bond reading: the pots' physical idle backing. -/
def World.vRes (w : World) : Nat := w.core.cPot
/-- The claim slice removed by exiting the pending shares of position `r`. -/
def World.slice (w : World) (r : Key) : Nat := w.pending r * w.bv.K / w.bv.B
/-- Live payout of the pending shares, priced at the worse reading `vLive − wd`. -/
def World.payLive (w : World) (r : Key) (wd : Nat) : Nat :=
  w.pending r * bnd (w.vLive - wd) w.bv.Cs w.bv.K / w.bv.B
/-- Resolved payout of the pending shares (`resolved_bond_value` over the pots). -/
def World.payRes (w : World) (r : Key) : Nat :=
  w.pending r * resolvedBondValue w.vRes w.bv.Cs w.bv.K / w.bv.B

/-- Satellite invariant: core conservation; positions sum to ≤ B; pending ≤ position;
    the genesis invariant `B = 0 ↔ K = 0` (BondMath C5b). -/
def WInv (w : World) : Prop :=
  w.core.Inv ∧
  (∀ ks : List Key, ks.Nodup → (ks.map w.posShares).sum ≤ w.bv.B) ∧
  (∀ k, w.pending k ≤ w.posShares k) ∧
  (w.bv.B = 0 ↔ w.bv.K = 0)

/-! ### Handlers -/

/-- Tag 108 `BondDeposit` (Live): tokens from the depositor; refused when the seniors are
    impaired or the bonds are impaired at the reading (B4: the mint then prices at exactly `K`);
    zero mint refused; position `r` fresh or owned; REFUSED while a senior draw or a G9 backstop
    is outstanding (`sd ≠ 0 ∨ bs ≠ 0` → `VaultLpPausedForSeniorDraw`, v16_program.rs:43469-43471,
    GH#561; Gemini post-fix P1-1). `sd`/`bs` are the readings AFTER `vault_lp_draw_then_book`
    (out of model: it only books a pending draw before the check). -/
def deposit (w : World) (u r a : Nat) : Option World :=
  if w.bv.live = true ∧ 0 < a ∧ a ≤ w.tok u ∧ (w.posOwner r = u ∨ w.posShares r = 0) ∧
      w.bv.Cs ≤ w.vLive ∧ bondImpaired w.vLive w.bv.Cs w.bv.K = false ∧
      w.bv.sd = 0 ∧ w.bv.bs = 0 then
    match bondMint a w.bv.B w.bv.K with
    | none => none
    | some m =>
      if m = 0 then none else
      some { w with
        core := w.core.deposit a
        bv := { w.bv with K := w.bv.K + a, B := w.bv.B + m }
        tok := upd w.tok u (w.tok u - a)
        posOwner := upd w.posOwner r u
        posShares := upd w.posShares r (w.posShares r + m) }
  else none

/-- Tag 109 `BondRequestWithdraw`: owner-signed; records `sh ≤ position` pending shares and the
    slot. `sh = 0` is admitted and CANCELS the request (v16_program.rs:43681, Gemini P2-2); tag 110
    then refuses (`shares == 0`). -/
def request (w : World) (u r sh now : Nat) : Option World :=
  if w.posOwner r = u ∧ sh ≤ w.posShares r then
    some { w with pending := upd w.pending r sh, reqSlot := upd w.reqSlot r now }
  else none

/-- Shared tranche/position update of an admitted exit paying `p` from `core'`. -/
def World.exitBooks (w : World) (u r p : Nat) (core' : Core) : World :=
  { w with
    core := core'
    bv := { w.bv with K := w.bv.K - w.slice r, B := w.bv.B - w.pending r }
    tok := upd w.tok u (w.tok u + p)
    posShares := upd w.posShares r (w.posShares r - w.pending r)
    pending := upd w.pending r 0 }

/-- Tag 110 Live: owner-signed, pending shares, the RUST-FAITHFUL Live admission
    (`bondExitLiveRust`, F1r: lag, NAV-flow sample, matured-resolve, harvest, nav, deficit,
    cooldown, draw + BACKSTOP halt, `B`/share-count validity, slippage, OI lock, and — ONLY when
    the payout is non-zero — the flat-LP / engine-liquidity `withdraw_not_atomic` refusal, then
    `payout ≤ u64::MAX`); pays from the vault LP portfolio. Synced with `BondMathGfix` (Gemini
    post-fix P1-2): a ZERO-payout exit with active LP legs is admitted and burns the pending shares
    for nothing (v16_program.rs:43993 `if payout != 0`), see `exitLive_zero_payout_burns`. -/
def exitLive (w : World) (u r now wd minOut : Nat) (g : LiveGuardsR) (nAfter : Option Nat)
    (oiL oiS lpEff : Nat) : Option World :=
  if w.bv.live = true ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitLiveRust g now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.pending r) w.bv.B
        (bnd (w.vLive - wd) w.bv.Cs w.bv.K) minOut w.core.cVault nAfter oiL oiS lpEff =
        some (w.payLive r wd) then
    some (w.exitBooks u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd)))
  else none

/-- Tag 110 Resolved: owner-signed, pending shares, the two-pot F5p admission
    `bondExitResolvedPot` (cooldown, senior draw, terminal-flat, residual/stray, authority,
    slippage, and — when the payout is non-zero — the chosen `source_domain` pot `src` must cover
    it; NO OI lock / flat-LP / backstop). The payout is priced on BOTH pots (`vRes = cPot0 +
    cPot1`) but paid from the ONE pot `src` (Gemini post-fix P1-2, F-M3-RES (b)). -/
def exitRes (w : World) (u r now minOut : Nat) (flat resid authOk src : Bool) : Option World :=
  if w.bv.live = false ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitResolvedPot now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs flat resid authOk
        (w.payRes r) minOut (w.core.pot src) = some (w.payRes r) then
    some (w.exitBooks u r (w.payRes r) (w.core.potWithdraw src (w.payRes r)))
  else none

/-- Coupon settlement (GH#571): accrual `x` into the claim `K` and the receivable `R`; only on a
    non-empty claim. No core field moves (the junior fronts it inside the vault). -/
def couponSettle (w : World) (x : Nat) : Option World :=
  if w.bv.K = 0 ∧ 0 < x then none
  else some { w with bv := { w.bv with K := w.bv.K + x, R := w.bv.R + x } }

/-- Tag 78 coupon leg: `couponPayFromLeg avail R` re-labels part of the harvested fee leg as
    coupon INSIDE the vault; only the receivable moves. -/
def couponPay (w : World) (avail : Nat) : Option World :=
  some { w with bv := { w.bv with R := (couponPayFromLeg avail w.bv.R).2.2 } }

inductive Op
  | deposit (u r a : Nat)
  | request (u r sh now : Nat)
  | exitLive (u r now wd minOut : Nat) (g : LiveGuardsR) (nAfter : Option Nat) (oiL oiS lpEff : Nat)
  | exitRes (u r now minOut : Nat) (flat resid authOk src : Bool)
  | couponSettle (u x : Nat)
  | couponPay (u avail : Nat)

def Op.signer : Op → Key
  | .deposit u _ _ => u
  | .request u _ _ _ => u
  | .exitLive u _ _ _ _ _ _ _ _ _ => u
  | .exitRes u _ _ _ _ _ _ _ => u
  | .couponSettle u _ => u
  | .couponPay u _ => u

def step (w : World) : Op → Option World
  | .deposit u r a => deposit w u r a
  | .request u r sh now => request w u r sh now
  | .exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
      exitLive w u r now wd minOut g nAfter oiL oiS lpEff
  | .exitRes u r now minOut flat resid authOk src => exitRes w u r now minOut flat resid authOk src
  | .couponSettle _ x => couponSettle w x
  | .couponPay _ avail => couponPay w avail

def runOps : World → List Op → Option World
  | w, [] => some w
  | w, o :: os => match step w o with
    | none => none
    | some w' => runOps w' os

/-! ===========================================================================
    SECTION 2: helper lemmas (all proved)
    =========================================================================== -/

theorem upd_same {β : Type} (f : Key → β) (k : Key) (v : β) : upd f k v k = v := by simp [upd]
theorem upd_ne {β : Type} (f : Key → β) {k x : Key} (v : β) (h : x ≠ k) : upd f k v x = f x := by
  simp [upd, h]

theorem sum_map_not_mem (f g : Key → Nat) (r : Key) (ks : List Key) (hr : r ∉ ks)
    (hfg : ∀ x, x ≠ r → g x = f x) : (ks.map g).sum = (ks.map f).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at hr
    simp only [List.map_cons, List.sum_cons, hfg k (Ne.symm hr.1), ih hr.2]

/-- Sum over a duplicate-free key list after a single-key update. -/
theorem sum_upd (f : Key → Nat) (r : Key) (v : Nat) (ks : List Key) (hnd : ks.Nodup) :
    (ks.map (upd f r v)).sum + (if r ∈ ks then f r else 0) =
      (ks.map f).sum + (if r ∈ ks then v else 0) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    by_cases hk : k = r
    · subst hk
      have hfr := sum_map_not_mem f (upd f k v) k ks hnd.1 (fun x hx => upd_ne f v hx)
      simp only [List.map_cons, List.sum_cons, upd_same, List.mem_cons, true_or, ↓reduceIte, hfr]
      omega
    · have hmem : (r ∈ k :: ks) ↔ (r ∈ ks) := by
        simp only [List.mem_cons]; constructor
        · rintro (h | h); exact absurd h.symm hk; exact h
        · exact Or.inr
      have := ih hnd.2
      simp only [List.map_cons, List.sum_cons, upd_ne f v hk]
      by_cases hrk : r ∈ ks
      · simp only [hmem.mpr hrk, hrk, ↓reduceIte] at this ⊢; omega
      · have hn : r ∉ k :: ks := fun h => hrk (hmem.mp h)
        simp only [hn, hrk, ↓reduceIte] at this ⊢; omega

theorem pos_le_B (w : World) (hI : WInv w) (r : Key) : w.posShares r ≤ w.bv.B := by
  have := hI.2.1 [r] (by simp)
  simpa using this

theorem core_deposit_inv (c : Core) (a : Nat) (h : c.Inv) : (c.deposit a).Inv := by
  unfold Core.Inv Core.deposit at *; simp only; omega
theorem core_withdraw_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.cVault) :
    (c.withdraw a).Inv := by
  unfold Core.Inv Core.withdraw at *; simp only; omega
theorem core_potWithdraw_inv (c : Core) (src : Bool) (a : Nat) (h : c.Inv) (ha : a ≤ c.pot src) :
    (c.potWithdraw src a).Inv := by
  unfold Core.Inv Core.potWithdraw Core.pot at *
  cases src <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- A pot never exceeds the combined pots. -/
theorem pot_le_cPot (c : Core) (src : Bool) : c.pot src ≤ c.cPot := by
  unfold Core.pot Core.cPot; cases src <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A single-pot withdrawal covered by its pot lowers the combined backing by exactly `a`. -/
theorem potWithdraw_cPot (c : Core) (src : Bool) (a : Nat) (ha : a ≤ c.pot src) :
    (c.potWithdraw src a).cPot = c.cPot - a := by
  unfold Core.potWithdraw Core.cPot Core.pot at *
  cases src <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- F5p admission ⇒ the F5 admission and the chosen pot covers the payout. -/
theorem resolvedPot_some (now req cd sd bs : Nat) (flat resid auth : Bool) (p minOut pot q : Nat)
    (h : bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot = some q) :
    q = p ∧ p ≤ pot ∧ bondExitResolved now req cd sd bs flat resid auth p minOut = some p := by
  have h5 := (resolved_escape now req cd sd bs bs flat resid auth p minOut 0 0 0 0 0).2.2.1
  unfold bondExitResolvedPot at h
  rcases h5 with h5 | h5 <;> rw [h5] at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, by omega, h5⟩

/-- F1r admission ⇒ no senior draw and NO G9 backstop outstanding, and the payout is
    `floor(sh * bv / B)`. -/
theorem liveRust_some (g : LiveGuardsR) (now req cd sd bs sh B bv minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff q : Nat)
    (h : bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = some q) :
    sd = 0 ∧ bs = 0 ∧ q = sh * bv / B ∧
      (q ≠ 0 → g.base.activeLegs = 0 ∧ q ≤ free) := by
  have hi := bondExitLiveRust_eq_none_iff g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff
  have hn : ¬ (bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = none) :=
    by rw [h]; simp
  rw [hi.1] at hn
  have hq : q = sh * bv / B := by
    rcases hi.2 with e | e <;> rw [h] at e
    · cases e
    · simpa using e
  subst hq
  refine ⟨by omega, by omega, rfl, fun hq => ⟨by omega, by omega⟩⟩

/-- Token-flow identity: signer's balance and `T_actual` move oppositely; other accounts frame. -/
def TokFlow (w w' : World) (u : Key) : Prop :=
  w'.tok u + w'.core.T = w.tok u + w.core.T ∧ ∀ k, k ≠ u → w'.tok k = w.tok k

/-- Live payout bounds: `≤ slice`, `≤` the bond layer at the worse reading `≤ vLive ≤ cVault`. -/
theorem payLive_bounds (w : World) (r wd : Nat) (hsh : w.pending r ≤ w.bv.B) :
    w.payLive r wd ≤ w.slice r ∧ w.payLive r wd ≤ w.vLive ∧ w.payLive r wd ≤ w.core.cVault := by
  have h1 := slice_le (w.pending r) w.bv.B (bnd (w.vLive - wd) w.bv.Cs w.bv.K) hsh
  have h2 := (split3_bounds (w.vLive - wd) w.bv.Cs w.bv.K)
  have h3 := exit_payout_le_slice (w.vLive - wd) w.bv.Cs w.bv.K w.bv.B (w.pending r)
  unfold World.payLive World.slice
  unfold World.vLive at *
  refine ⟨h3, ?_, ?_⟩ <;> omega

/-- Resolved payout bounds: `≤ slice`, `≤` the pots. -/
theorem payRes_bounds (w : World) (r : Nat) (hsh : w.pending r ≤ w.bv.B) :
    w.payRes r ≤ w.slice r ∧ w.payRes r ≤ w.core.cPot := by
  have h1 := slice_le (w.pending r) w.bv.B (resolvedBondValue w.vRes w.bv.Cs w.bv.K) hsh
  have h2 := (split3_bounds w.vRes w.bv.Cs w.bv.K)
  have h3 := exit_payout_le_slice_resolved w.vRes w.bv.Cs w.bv.K w.bv.B (w.pending r)
  unfold World.payRes World.slice
  unfold World.vRes resolvedBondValue at *
  refine ⟨h3, ?_⟩; omega

/-- Genesis invariant after removing `sh ≤ B` shares and their floored slice. -/
theorem genInv_exit (K B sh : Nat) (hi : B = 0 ↔ K = 0) (hB : 0 < B) (hsh : sh ≤ B) :
    B - sh = 0 ↔ K - sh * K / B = 0 := by
  by_cases he : sh = B
  · subst he; rw [slice_full _ _ hB]; omega
  · have := slice_lt sh B K (by omega) (by omega)
    omega

/-- Spec of an admitted exit's books (shared by Live and Resolved). -/
theorem exitBooks_spec (w : World) (u r p : Nat) (core' : Core) (hI : WInv w)
    (hpos : 0 < w.pending r) (hC : core'.Inv) (hT : core'.T + p = w.core.T) :
    WInv (w.exitBooks u r p core') ∧ TokFlow w (w.exitBooks u r p core') u := by
  obtain ⟨_, hR, hP, hG⟩ := hI
  have hpr : w.pending r ≤ w.posShares r := hP r
  have hown : w.posShares r ≤ w.bv.B := by have := hR [r] (by simp); simpa using this
  refine ⟨⟨hC, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ks hnd
    have hs := sum_upd w.posShares r (w.posShares r - w.pending r) ks hnd
    simp only [World.exitBooks]
    by_cases hr : r ∈ ks
    · have hk := hR ks hnd
      simp only [hr, ↓reduceIte] at hs; omega
    · have hk := hR (r :: ks) (List.nodup_cons.mpr ⟨hr, hnd⟩)
      simp only [hr, ↓reduceIte, List.map_cons, List.sum_cons] at hs hk; omega
  · intro k
    simp only [World.exitBooks]
    by_cases hk : k = r
    · subst hk; rw [upd_same]; omega
    · rw [upd_ne _ _ hk, upd_ne _ _ hk]; exact hP k
  · simp only [World.exitBooks, World.slice]
    exact genInv_exit w.bv.K w.bv.B (w.pending r) hG (by omega) (by omega)
  · simp only [World.exitBooks, upd_same]; omega
  · intro k hk; simp only [World.exitBooks, upd_ne _ _ hk]

/-! ===========================================================================
    SECTION 3: per-handler specs + G1 conservation
    =========================================================================== -/

theorem deposit_spec (w w' : World) (u r a : Nat) (hI : WInv w) (h : deposit w u r a = some w') :
    ∃ m, bondMint a w.bv.B w.bv.K = some m ∧ 0 < m ∧ w.bv.live = true ∧ 0 < a ∧
      w.bv.Cs ≤ w.vLive ∧ bondImpaired w.vLive w.bv.Cs w.bv.K = false ∧
      (w.posOwner r = u ∨ w.posShares r = 0) ∧
      WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.deposit a ∧
      w'.bv = { w.bv with K := w.bv.K + a, B := w.bv.B + m } ∧
      w'.posShares r = w.posShares r + m ∧ w'.posOwner r = u ∧ w'.pending = w.pending ∧
      (∀ k, k ≠ r → w'.posShares k = w.posShares k ∧ w'.posOwner k = w.posOwner k) := by
  unfold deposit at h
  split at h
  · rename_i hg
    split at h
    · cases h
    · rename_i m hm
      split at h
      · cases h
      · rename_i hm0
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hC, hR, hP, hG⟩ := hI
        refine ⟨m, hm, by omega, hg.1, hg.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.1,
          ⟨core_deposit_inv _ _ hC, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl, upd_same _ _ _,
          upd_same _ _ _, rfl, fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk⟩⟩
        · intro ks hnd
          have hs := sum_upd w.posShares r (w.posShares r + m) ks hnd
          have hk := hR ks hnd
          simp only
          by_cases hr : r ∈ ks
          · simp only [hr, ↓reduceIte] at hs; omega
          · simp only [hr, ↓reduceIte] at hs; omega
        · intro k
          simp only
          by_cases hk : k = r
          · subst hk; rw [upd_same]; have := hP k; omega
          · rw [upd_ne _ _ hk]; exact hP k
        · simp only; omega
        · simp only [Core.deposit, upd_same]; have := hg.2.2.1; omega
        · intro k hk; simp only [upd_ne _ _ hk]
  · cases h

theorem request_spec (w w' : World) (u r sh now : Nat) (hI : WInv w)
    (h : request w u r sh now = some w') :
    w.posOwner r = u ∧ WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core ∧ w'.bv = w.bv ∧
      w'.posShares = w.posShares ∧ w'.posOwner = w.posOwner := by
  unfold request at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hR, hP, hG⟩ := hI
    refine ⟨hg.1, ⟨hC, hR, ?_, hG⟩, ⟨rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, rfl⟩
    intro k
    simp only
    by_cases hk : k = r
    · subst hk; rw [upd_same]; exact hg.2
    · rw [upd_ne _ _ hk]; exact hP k
  · cases h

/-- **P1-1 (Gemini post-fix) `deposit_unpaused`**: an admitted tag-108 deposit sees NO senior draw
    and NO G9 backstop outstanding (v16_program.rs:43469-43471). -/
theorem deposit_unpaused (w w' : World) (u r a : Nat) (h : deposit w u r a = some w') :
    w.bv.sd = 0 ∧ w.bv.bs = 0 := by
  unfold deposit at h
  split at h
  · rename_i hg; exact hg.2.2.2.2.2.2
  · cases h

theorem exitLive_spec (w w' : World) (u r now wd minOut : Nat) (g : LiveGuardsR)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') :
    w.bv.live = true ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitLiveRust g now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.pending r) w.bv.B
        (bnd (w.vLive - wd) w.bv.Cs w.bv.K) minOut w.core.cVault nAfter oiL oiS lpEff =
        some (w.payLive r wd) ∧
      w' = w.exitBooks u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd)) ∧
      WInv w' ∧ TokFlow w w' u := by
  unfold exitLive at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hl, ho, hp, hsh, hx⟩ := hg
    have hb := payLive_bounds w r wd hsh
    have hC := hI.1
    have hW := exitBooks_spec w u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd)) hI hp
      (core_withdraw_inv _ _ hC hb.2.2)
      (by simp only [Core.withdraw]; have := hC.1; have := hC.2; omega)
    exact ⟨hl, ho, hp, hsh, hx, rfl, hW⟩
  · cases h

theorem exitRes_spec (w w' : World) (u r now minOut : Nat) (flat resid authOk src : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk src = some w') :
    w.bv.live = false ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitResolvedPot now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs flat resid authOk
        (w.payRes r) minOut (w.core.pot src) = some (w.payRes r) ∧
      w.payRes r ≤ w.core.pot src ∧
      w' = w.exitBooks u r (w.payRes r) (w.core.potWithdraw src (w.payRes r)) ∧
      WInv w' ∧ TokFlow w w' u := by
  unfold exitRes at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hl, ho, hp, hsh, hx⟩ := hg
    have hpot := (resolvedPot_some _ _ _ _ _ _ _ _ _ _ _ _ hx).2.1
    have hC := hI.1
    have hW := exitBooks_spec w u r (w.payRes r) (w.core.potWithdraw src (w.payRes r)) hI hp
      (core_potWithdraw_inv _ _ _ hC hpot)
      (by
        have := pot_le_cPot w.core src
        simp only [Core.potWithdraw]; unfold Core.cPot at this
        have := hC.1; have := hC.2; omega)
    exact ⟨hl, ho, hp, hsh, hx, hpot, rfl, hW⟩
  · cases h

theorem couponSettle_spec (w w' : World) (x : Nat) (hI : WInv w) (h : couponSettle w x = some w') :
    ¬ (w.bv.K = 0 ∧ 0 < x) ∧
      w' = { w with bv := { w.bv with K := w.bv.K + x, R := w.bv.R + x } } ∧ WInv w' := by
  unfold couponSettle at h
  split at h
  · cases h
  · rename_i hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hR, hP, hG⟩ := hI
    exact ⟨hg, rfl, hC, hR, hP, by simp only; omega⟩

theorem couponPay_spec (w w' : World) (avail : Nat) (hI : WInv w) (h : couponPay w avail = some w') :
    w' = { w with bv := { w.bv with R := (couponPayFromLeg avail w.bv.R).2.2 } } ∧ WInv w' := by
  unfold couponPay at h
  simp only [Option.some.injEq] at h; subst h
  exact ⟨rfl, hI⟩

/-- **G1 `g1_conservation_tie`**: every M3 handler preserves the satellite invariant (which
contains Toly's `C + I + R + S + F = V ∧ V ≤ T_actual`, NOT `V == SPL`); value moves only between
the signer's token account and `T_actual`, 1:1 (request / coupon ops move no value at all). -/
theorem g1_conservation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    WInv w' ∧ w'.core.Inv ∧ TokFlow w w' op.signer := by
  cases op with
  | deposit u r a =>
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2, _⟩ := deposit_spec w w' u r a hI h
    exact ⟨h1, h1.1, h2⟩
  | request u r sh now =>
    obtain ⟨_, h1, h2, _⟩ := request_spec w w' u r sh now hI h; exact ⟨h1, h1.1, h2⟩
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    obtain ⟨_, _, _, _, _, _, h1, h2⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    exact ⟨h1, h1.1, h2⟩
  | exitRes u r now minOut flat resid authOk src =>
    obtain ⟨_, _, _, _, _, _, _, h1, h2⟩ := exitRes_spec w w' u r now minOut flat resid authOk src hI h
    exact ⟨h1, h1.1, h2⟩
  | couponSettle u x =>
    obtain ⟨_, he, h1⟩ := couponSettle_spec w w' x hI h
    subst he; exact ⟨h1, h1.1, rfl, fun _ _ => rfl⟩
  | couponPay u avail =>
    obtain ⟨he, h1⟩ := couponPay_spec w w' avail hI h
    subst he; exact ⟨h1, h1.1, rfl, fun _ _ => rfl⟩

/-- G1 trace form: any finite sequence of M3 handlers preserves the invariant. -/
theorem g1_conservation_trace (ops : List Op) :
    ∀ w w', WInv w → runOps w ops = some w' → WInv w' ∧ w'.core.Inv := by
  induction ops with
  | nil => intro w w' hI h; simp only [runOps, Option.some.injEq] at h; subst h; exact ⟨hI, hI.1⟩
  | cons o os ih =>
    intro w w' hI h
    simp only [runOps] at h
    cases hs : step w o with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      exact ih w1 w' (g1_conservation_tie w w1 o hI hs).1 h

/-- **G1 bridge**: the bond tranche's value (at either reading) is bounded by the vault-owned
    portfolio plus the backing pots, and every admitted exit pays at most its claim slice. -/
theorem g1_bridge (w : World) (wd : Nat) :
    bnd (w.vLive - wd) w.bv.Cs w.bv.K ≤ w.core.cVault + w.core.cPot ∧
    resolvedBondValue w.vRes w.bv.Cs w.bv.K ≤ w.core.cVault + w.core.cPot ∧
    w.vLive ≤ w.core.cVault := by
  have h1 := split3_bounds (w.vLive - wd) w.bv.Cs w.bv.K
  have h2 := split3_bounds w.vRes w.bv.Cs w.bv.K
  unfold resolvedBondValue World.vRes World.vLive at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ===========================================================================
    SECTION 4: G2 footprint / isolation, G3 insurance entitlement
    =========================================================================== -/

/-- Everything an M3 handler must leave alone in the core: every other portfolio, `I`, `R`,
    `S`, `F`, per-portfolio digests, per-market insurance and market digests. -/
def CoreFrame (c c' : Core) : Prop :=
  c'.cOthers = c.cOthers ∧ c'.I = c.I ∧ c'.R = c.R ∧ c'.S = c.S ∧ c'.F = c.F ∧
  c'.pfl = c.pfl ∧ c'.insMkt = c.insMkt ∧ c'.mkt = c.mkt

theorem coreFrame_deposit (c : Core) (a : Nat) : CoreFrame c (c.deposit a) := by
  unfold CoreFrame Core.deposit; simp
theorem coreFrame_withdraw (c : Core) (a : Nat) : CoreFrame c (c.withdraw a) := by
  unfold CoreFrame Core.withdraw; simp
theorem coreFrame_potWithdraw (c : Core) (src : Bool) (a : Nat) :
    CoreFrame c (c.potWithdraw src a) := by
  unfold CoreFrame Core.potWithdraw; simp
theorem coreFrame_refl (c : Core) : CoreFrame c c := by unfold CoreFrame; simp

/-- Positions other than `r` (owner, shares, pending, request slot) are unchanged. -/
def PosFrame (w w' : World) (r : Key) : Prop :=
  ∀ k, k ≠ r → w'.posOwner k = w.posOwner k ∧ w'.posShares k = w.posShares k ∧
    w'.pending k = w.pending k ∧ w'.reqSlot k = w.reqSlot k

/-- The position an op may touch (`0` for position-free ops: then `PosFrame` is stated for all
    keys by `g2_footprint`'s `NoPos` clause). -/
def Op.pos : Op → Option Key
  | .deposit _ r _ => some r
  | .request _ r _ _ => some r
  | .exitLive _ r _ _ _ _ _ _ _ _ => some r
  | .exitRes _ r _ _ _ _ _ _ => some r
  | .couponSettle _ _ => none
  | .couponPay _ _ => none

/-- **G2 `g2_footprint`**: every M3 handler satisfies `CoreFrame` (only the vault LP portfolio /
    pots, `V` and `T` move in the core), touches at most ONE position, and moves at most the
    signer's token balance. Request and coupon ops change no core field at all. -/
theorem g2_footprint (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    CoreFrame w.core w'.core ∧
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
    (match op.pos with
     | some r => PosFrame w w' r
     | none => w'.posOwner = w.posOwner ∧ w'.posShares = w.posShares ∧ w'.pending = w.pending ∧
         w'.reqSlot = w.reqSlot ∧ w'.core = w.core ∧ w'.tok = w.tok) := by
  cases op with
  | deposit u r a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, htok⟩, hc, _, _, _, hpend, hoth⟩ :=
      deposit_spec w w' u r a hI h
    refine ⟨hc ▸ coreFrame_deposit _ _, htok, fun k hk => ⟨(hoth k hk).2, (hoth k hk).1, ?_, ?_⟩⟩
    · rw [hpend]
    · change deposit w u r a = some w' at h
      unfold deposit at h
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · simp only [Option.some.injEq] at h; subst h; rfl
      · cases h
  | request u r sh now =>
    obtain ⟨_, _, ⟨_, htok⟩, hc, _, hps, hpo⟩ := request_spec w w' u r sh now hI h
    change request w u r sh now = some w' at h
    refine ⟨hc ▸ coreFrame_refl _, htok, fun k hk => ⟨by rw [hpo], by rw [hps], ?_, ?_⟩⟩ <;>
    · unfold request at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; simp only [upd_ne _ _ hk]
      · cases h
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    obtain ⟨_, _, _, _, _, he, _, ⟨_, htok⟩⟩ :=
      exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    subst he
    exact ⟨coreFrame_withdraw _ _, htok, fun k hk => by
      simp [World.exitBooks, upd_ne _ _ hk]⟩
  | exitRes u r now minOut flat resid authOk src =>
    obtain ⟨_, _, _, _, _, _, he, _, ⟨_, htok⟩⟩ := exitRes_spec w w' u r now minOut flat resid authOk src hI h
    subst he
    exact ⟨coreFrame_potWithdraw _ _ _, htok, fun k hk => by
      simp [World.exitBooks, upd_ne _ _ hk]⟩
  | couponSettle u x =>
    obtain ⟨_, he, _⟩ := couponSettle_spec w w' x hI h
    subst he; refine ⟨coreFrame_refl _, fun _ _ => rfl, ?_⟩; simp [Op.pos]
  | couponPay u avail =>
    obtain ⟨he, _⟩ := couponPay_spec w w' avail hI h
    subst he; refine ⟨coreFrame_refl _, fun _ _ => rfl, ?_⟩; simp [Op.pos]

/-- **G2 exit layers**: a Live exit (priced at the worse reading `vLive − wd`) leaves the senior
    value at the Live reading EQUAL, the junior value not lower, and the stayers' bond value per
    share not lower (BondMath C2w); a Resolved exit does the same at the Resolved reading and
    leaves the Live reading untouched. -/
theorem g2_exit_layers (w w' : World) (u r now wd minOut : Nat) (g : LiveGuardsR)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') :
    sen w'.vLive w'.bv.Cs = sen w.vLive w.bv.Cs ∧
    jun w.vLive w.bv.Cs w.bv.K ≤ jun w'.vLive w'.bv.Cs w'.bv.K ∧
    bnd w.vLive w.bv.Cs w.bv.K * (w.bv.B - w.pending r) ≤ bnd w'.vLive w'.bv.Cs w'.bv.K * w.bv.B := by
  obtain ⟨_, _, hp, hsh, hx, he, _⟩ :=
    exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  have hbs : w.bv.bs = 0 := (liveRust_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx).2.1
  have hwk := bond_exit_worse_price (w.vLive - wd) w.vLive w.bv.Cs w.bv.K w.bv.B (w.pending r)
    (by omega) hsh (Nat.sub_le _ _)
  subst he
  have hv : (w.exitBooks u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd))).vLive =
      w.vLive - w.payLive r wd := by
    simp only [World.vLive, World.exitBooks, Core.withdraw, hbs, Nat.sub_zero]
  rw [hv]
  simp only [World.exitBooks, World.slice, World.payLive]
  exact ⟨hwk.2.2.1, hwk.2.2.2, hwk.2.1⟩

theorem g2_exit_layers_res (w w' : World) (u r now minOut : Nat) (flat resid authOk src : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk src = some w') :
    sen w'.vRes w'.bv.Cs = sen w.vRes w.bv.Cs ∧
    jun w.vRes w.bv.Cs w.bv.K ≤ jun w'.vRes w'.bv.Cs w'.bv.K ∧
    bnd w.vRes w.bv.Cs w.bv.K * (w.bv.B - w.pending r) ≤ bnd w'.vRes w'.bv.Cs w'.bv.K * w.bv.B ∧
    w'.vLive = w.vLive := by
  obtain ⟨_, _, hp, hsh, _, hpot, he, _⟩ :=
    exitRes_spec w w' u r now minOut flat resid authOk src hI h
  have hwk := bond_exit_worse_price w.vRes w.vRes w.bv.Cs w.bv.K w.bv.B (w.pending r)
    (by omega) hsh (Nat.le_refl _)
  subst he
  have hv : (w.exitBooks u r (w.payRes r) (w.core.potWithdraw src (w.payRes r))).vRes =
      w.vRes - w.payRes r := potWithdraw_cPot w.core src _ hpot
  rw [hv]
  simp only [World.vRes, World.vLive, World.exitBooks, Core.potWithdraw, World.slice,
    World.payRes, resolvedBondValue] at hwk ⊢
  exact ⟨hwk.2.2.1, hwk.2.2.2, hwk.2.1, by first | trivial | rfl⟩

/-- **G2 deposit layers**: an admitted deposit raises ONLY the bond layer at the Live reading, by
    exactly `a`; senior and junior values are unchanged (BondMath C1s/B4). STRENGTHENED (Gemini
    post-fix P1-1): the former side condition `bs ≤ cVault` is dropped — with the tag-108 pause
    guard an admitted deposit sees `bs = 0` (`deposit_unpaused`), so the backstop-saturated
    reading that wiped the new bond layer is refused, not excluded by hypothesis. -/
theorem g2_deposit_layers (w w' : World) (u r a : Nat) (hI : WInv w)
    (h : deposit w u r a = some w') :
    w'.vLive = w.vLive + a ∧
    sen w'.vLive w'.bv.Cs = sen w.vLive w.bv.Cs ∧
    bnd w'.vLive w'.bv.Cs w'.bv.K = bnd w.vLive w.bv.Cs w.bv.K + a ∧
    jun w'.vLive w'.bv.Cs w'.bv.K = jun w.vLive w.bv.Cs w.bv.K := by
  obtain ⟨m, _, _, _, _, hC, hni, _, _, _, hc, hbv, _⟩ := deposit_spec w w' u r a hI h
  have hbs := (deposit_unpaused w w' u r a h).2
  have hK := deposit_prices_at_claim w.vLive w.vLive w.bv.Cs w.bv.K (Nat.le_refl _) hni
  have hv : w'.vLive = w.vLive + a := by
    simp only [World.vLive, hc, hbv, Core.deposit, hbs]; omega
  rw [hv, hbv]
  simp only [bnd, sen, jun] at hK ⊢
  refine ⟨by first | trivial | rfl, ?_, ?_, ?_⟩ <;> omega

/-- **G3 `g3_insurance_untouched`**: no M3 op changes `I`, any market's insurance, or the G9
    backstop receivable (so every insurance entitlement is unchanged; s'.I ≥ s.I holds as `=`). -/
theorem g3_insurance_untouched (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    w'.core.I = w.core.I ∧ w'.core.insMkt = w.core.insMkt ∧ w'.bv.bs = w.bv.bs := by
  have hf := (g2_footprint w w' op hI h).1
  refine ⟨hf.2.1, hf.2.2.2.2.2.2.1, ?_⟩
  cases op with
  | deposit u r a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbv, _⟩ := deposit_spec w w' u r a hI h
    rw [hbv]
  | request u r sh now =>
    obtain ⟨_, _, _, _, hbv, _⟩ := request_spec w w' u r sh now hI h; rw [hbv]
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    obtain ⟨_, _, _, _, _, he, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    subst he; rfl
  | exitRes u r now minOut flat resid authOk src =>
    obtain ⟨_, _, _, _, _, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk src hI h
    subst he; rfl
  | couponSettle u x =>
    obtain ⟨_, he, _⟩ := couponSettle_spec w w' x hI h; subst he; rfl
  | couponPay u avail =>
    obtain ⟨he, _⟩ := couponPay_spec w w' avail hI h; subst he; rfl

/-- **G3 `g3_backstop_halt`** (review fix 5): a Live bond exit is admitted only when NO G9
    backstop is outstanding: bonds are never paid insurance lent to the LP. -/
theorem g3_backstop_halt (w w' : World) (u r now wd minOut : Nat) (g : LiveGuardsR)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') : w.bv.bs = 0 := by
  obtain ⟨_, _, _, _, hx, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  exact (liveRust_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx).2.1

/-- **G3 `g3_deposit_paused`** (Gemini post-fix P1-1, tag 108 `VaultLpPausedForSeniorDraw`): a
    bond deposit is REFUSED whenever a senior draw or a G9 backstop is outstanding. -/
theorem g3_deposit_paused (w : World) (u r a : Nat) (h : w.bv.sd ≠ 0 ∨ w.bv.bs ≠ 0) :
    deposit w u r a = none := by
  cases hd : deposit w u r a with
  | none => rfl
  | some w' => have := deposit_unpaused w w' u r a hd; omega

/-- **G3 `g3_value_ops_halt`** (extends `g3_backstop_halt` to tag-108 deposits): every M3 op that
    moves value through the vault LP portfolio in Live mode (deposit 108, Live exit 110) is admitted
    only with NO senior draw and NO G9 backstop outstanding. -/
theorem g3_value_ops_halt (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    match op with
    | .deposit .. => w.bv.sd = 0 ∧ w.bv.bs = 0
    | .exitLive .. => w.bv.sd = 0 ∧ w.bv.bs = 0
    | _ => True := by
  cases op with
  | deposit u r a => exact deposit_unpaused w w' u r a h
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    obtain ⟨_, _, _, _, hx, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    have := liveRust_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx
    exact ⟨this.1, this.2.1⟩
  | request => trivial
  | exitRes => trivial
  | couponSettle => trivial
  | couponPay => trivial

/-- G3 (pricing): a Live exit pays at most the net-of-backstop value and at most its claim slice;
    a Resolved exit never touches the vault LP portfolio (where lent insurance sits). -/
theorem g3_live_payout_le_net (w : World) (r wd : Nat) (hsh : w.pending r ≤ w.bv.B) :
    w.payLive r wd ≤ w.core.cVault - w.bv.bs ∧ w.payLive r wd ≤ w.slice r := by
  have := payLive_bounds w r wd hsh
  exact ⟨this.2.1, this.1⟩

theorem g3_resolved_spares_lp (w w' : World) (u r now minOut : Nat) (flat resid authOk src : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk src = some w') :
    w'.core.cVault = w.core.cVault ∧ w.payRes r ≤ w.slice r := by
  obtain ⟨_, _, _, hsh, _, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk src hI h
  subst he
  exact ⟨rfl, (payRes_bounds w r hsh).1⟩

/-! ===========================================================================
    SECTION 5: G4 can_always_withdraw tie, G5 zero-key
    =========================================================================== -/

/-- **G4 claims untouched**: no M3 op writes the senior claim `Cs`, the senior draw `sd` or the
    mode — bonds never change what a senior is owed or the senior redemption gates. -/
theorem g4_claims_untouched (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    w'.bv.Cs = w.bv.Cs ∧ w'.bv.sd = w.bv.sd ∧ w'.bv.live = w.bv.live := by
  cases op with
  | deposit u r a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbv, _⟩ := deposit_spec w w' u r a hI h
    rw [hbv]; exact ⟨rfl, rfl, rfl⟩
  | request u r sh now =>
    obtain ⟨_, _, _, _, hbv, _⟩ := request_spec w w' u r sh now hI h; rw [hbv]; exact ⟨rfl, rfl, rfl⟩
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    obtain ⟨_, _, _, _, _, he, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    subst he; exact ⟨rfl, rfl, rfl⟩
  | exitRes u r now minOut flat resid authOk src =>
    obtain ⟨_, _, _, _, _, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk src hI h
    subst he; exact ⟨rfl, rfl, rfl⟩
  | couponSettle u x =>
    obtain ⟨_, he, _⟩ := couponSettle_spec w w' x hI h; subst he; exact ⟨rfl, rfl, rfl⟩
  | couponPay u avail =>
    obtain ⟨he, _⟩ := couponPay_spec w w' avail hI h; subst he; exact ⟨rfl, rfl, rfl⟩

/-- **G4(a) `g4a_senior_layer_never_falls`**: under EVERY M3 op the senior layer at the Live
    reading and at the Resolved reading never decreases (the senior layer is independent of `K`,
    A8b; deposits only add value; exits take value only from the bond layer, C2w). So M3 never
    blocks a senior redemption that Thm 4a / M1-G3 would allow. -/
theorem g4a_senior_layer_never_falls (w w' : World) (op : Op) (hI : WInv w)
    (h : step w op = some w') :
    sen w.vLive w.bv.Cs ≤ sen w'.vLive w'.bv.Cs ∧ sen w.vRes w.bv.Cs ≤ sen w'.vRes w'.bv.Cs := by
  have hcs := (g4_claims_untouched w w' op hI h).1
  cases op with
  | deposit u r a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hc, hbv, _⟩ := deposit_spec w w' u r a hI h
    simp only [sen, World.vLive, World.vRes, hc, hbv, Core.deposit, Core.cPot]
    constructor <;> omega
  | request u r sh now =>
    obtain ⟨_, _, _, hc, hbv, _⟩ := request_spec w w' u r sh now hI h
    simp only [World.vLive, World.vRes, hc, hbv]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    have hl := (g2_exit_layers w w' u r now wd minOut g nAfter oiL oiS lpEff hI h).1
    obtain ⟨_, _, _, _, _, he, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
    refine ⟨Nat.le_of_eq hl.symm, ?_⟩
    subst he
    simp only [World.vRes, World.exitBooks, Core.withdraw]; exact Nat.le_refl _
  | exitRes u r now minOut flat resid authOk src =>
    have hl := g2_exit_layers_res w w' u r now minOut flat resid authOk src hI h
    refine ⟨?_, Nat.le_of_eq hl.1.symm⟩
    rw [hl.2.2.2, hcs]; exact Nat.le_refl _
  | couponSettle u x =>
    obtain ⟨_, he, _⟩ := couponSettle_spec w w' x hI h; subst he
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | couponPay u avail =>
    obtain ⟨he, _⟩ := couponPay_spec w w' avail hI h; subst he
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **G4(b)** junior gate only tighter with bonds (restates BondMath D3 `gate_antitone` at the
    world's claim: a larger bond claim, e.g. after a coupon settlement, never admits a junior
    withdrawal the smaller claim refused). -/
theorem g4b_junior_gate_tighter (w : World) (x V cover a fbps : Nat)
    (h : juniorWithdrawAllowed3 V w.bv.Cs (w.bv.K + x) cover a fbps = true) :
    juniorWithdrawAllowed3 V w.bv.Cs w.bv.K cover a fbps = true :=
  gate_antitone V w.bv.Cs w.bv.K (w.bv.K + x) cover a a fbps (Nat.le_add_right _ _)
    (Nat.le_refl _) h

/-- **G4(c) `g4c_resolved_escape`** (world level, F5p; synced with `BondMathGfix`, Gemini post-fix
    P1-2): in Resolved, the owner of a position with pending shares exits from `source_domain`
    pot `src` — whatever the backstop, OI or LP inventory — once the cooldown has elapsed, no
    senior draw is outstanding, the market is terminal-flat, residual-free, the authority matches,
    `minOut ≤ payout` AND the chosen pot covers the payout (`payRes r ≤ pot src`; automatic when
    the payout is 0). The exit pays at most its claim slice.
    MODEL SYNC (not a weakening of a true statement): the be54a00 form, with one merged pot and
    no `hpot`, is FALSE of V2.2 Rust, which prices on both pots but debits one
    (`g4c_split_pot_refused`, witness `split_pot_world_refused`); this is the faithful form and
    `g4c_resolved_escape_exact` shows the pot condition is exactly what is needed. -/
theorem g4c_resolved_escape (w : World) (u r now minOut : Nat) (src : Bool) (hI : WInv w)
    (hl : w.bv.live = false) (ho : w.posOwner r = u) (hp : 0 < w.pending r)
    (hc : cooldownElapsed now (w.reqSlot r) w.bv.cd = true) (hsd : w.bv.sd = 0)
    (hm : minOut ≤ w.payRes r) (hpot : w.payRes r ≤ w.core.pot src) :
    ∃ w', exitRes w u r now minOut true false true src = some w' ∧ WInv w' ∧
      w'.tok u = w.tok u + w.payRes r ∧ w.payRes r ≤ w.slice r := by
  have hsh : w.pending r ≤ w.bv.B := Nat.le_trans (hI.2.2.1 r) (pos_le_B w hI r)
  have hx := resolved_escape_admits now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.payRes r) minOut
    hc hsd hm
  have hxp : bondExitResolvedPot now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs true false true
      (w.payRes r) minOut (w.core.pot src) = some (w.payRes r) := by
    unfold bondExitResolvedPot
    rw [hx]
    simp only [show ¬ (w.payRes r ≠ 0 ∧ w.core.pot src < w.payRes r) by omega, ↓reduceIte]
  have he : exitRes w u r now minOut true false true src =
      some (w.exitBooks u r (w.payRes r) (w.core.potWithdraw src (w.payRes r))) := by
    unfold exitRes
    simp only [hl, ho, hp, hsh, hxp, and_self, ↓reduceIte]
  refine ⟨_, he, ?_, by simp [World.exitBooks, upd_same], (payRes_bounds w r hsh).1⟩
  exact (exitRes_spec w _ u r now minOut true false true src hI he).2.2.2.2.2.2.2.1

/-- **G4(c) split-pot refusal (F-M3-RES (b) at world level)**: if the payout — priced on BOTH
    pots — exceeds EACH pot, the Resolved exit is refused for EVERY `source_domain` choice and
    every other input (BondMathGfix `resolved_split_pot_deadlock`). -/
theorem g4c_split_pot_refused (w : World) (u r now minOut : Nat) (flat resid authOk : Bool)
    (hI : WInv w) (hpot : max w.core.cPot0 w.core.cPot1 < w.payRes r) (src : Bool) :
    exitRes w u r now minOut flat resid authOk src = none := by
  cases he : exitRes w u r now minOut flat resid authOk src with
  | none => rfl
  | some w' =>
    have h := (exitRes_spec w w' u r now minOut flat resid authOk src hI he).2.2.2.2.2.1
    have := Nat.le_max_left w.core.cPot0 w.core.cPot1
    have := Nat.le_max_right w.core.cPot0 w.core.cPot1
    unfold Core.pot at h
    cases src <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- **G4(c) exact**: on the Resolved escape's other conditions, SOME `source_domain` choice admits
    the exit iff the larger pot covers the payout. -/
theorem g4c_resolved_escape_exact (w : World) (u r now minOut : Nat) (hI : WInv w)
    (hl : w.bv.live = false) (ho : w.posOwner r = u) (hp : 0 < w.pending r)
    (hc : cooldownElapsed now (w.reqSlot r) w.bv.cd = true) (hsd : w.bv.sd = 0)
    (hm : minOut ≤ w.payRes r) :
    (∃ src w', exitRes w u r now minOut true false true src = some w') ↔
      w.payRes r ≤ max w.core.cPot0 w.core.cPot1 := by
  constructor
  · rintro ⟨src, w', h⟩
    by_cases hle : w.payRes r ≤ max w.core.cPot0 w.core.cPot1
    · exact hle
    · rw [g4c_split_pot_refused w u r now minOut true false true hI (by omega) src] at h; cases h
  · intro hle
    by_cases h0 : w.core.cPot1 ≤ w.core.cPot0
    · rw [Nat.max_eq_left h0] at hle
      obtain ⟨w', h, _⟩ := g4c_resolved_escape w u r now minOut false hI hl ho hp hc hsd hm
        (by simp only [Core.pot, Bool.false_eq_true, ↓reduceIte]; exact hle)
      exact ⟨false, w', h⟩
    · rw [Nat.max_eq_right (by omega)] at hle
      obtain ⟨w', h, _⟩ := g4c_resolved_escape w u r now minOut true hI hl ho hp hc hsd hm
        (by simp only [Core.pot, ↓reduceIte]; exact hle)
      exact ⟨true, w', h⟩

/-- **F1r at world level (Gemini post-fix P1-2)**: an admitted Live exit with a ZERO payout
    (e.g. the bond layer at the worse reading is 0) leaves every core field and the holder's
    tokens unchanged but burns the pending shares and their claim slice. With a positive payout
    the vault LP is flat and engine liquidity covers it (`exitLive_pos_payout_flat`). -/
theorem exitLive_zero_payout_burns (w w' : World) (u r now wd minOut : Nat) (g : LiveGuardsR)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') (h0 : w.payLive r wd = 0) :
    w'.tok u = w.tok u ∧ w'.core = w.core.withdraw 0 ∧
      w'.posShares r = w.posShares r - w.pending r ∧ w'.bv.B = w.bv.B - w.pending r ∧
      w'.bv.K = w.bv.K - w.slice r := by
  obtain ⟨_, _, _, _, _, he, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  subst he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [World.exitBooks, upd_same, h0]

theorem exitLive_pos_payout_flat (w w' : World) (u r now wd minOut : Nat) (g : LiveGuardsR)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') (hpos : 0 < w.payLive r wd) :
    g.base.activeLegs = 0 ∧ w.payLive r wd ≤ w.core.cVault := by
  obtain ⟨_, _, _, _, hx, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  exact (liveRust_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx).2.2.2 (by omega)

/-- **P2-1 (Gemini post-fix) model note, proved**: with engine liquidity modelled as `cVault`,
    the `free < payout` refusal NEVER fires in this model (`payLive ≤ vLive ≤ cVault`). In V2.2
    `v_worse` also reads pot NAV while `free` is LP capital only, so there it can fire; this
    model's Live exit therefore admits a superset on that one guard (refusal-only gap). -/
theorem exitLive_liquidity_never_binds (w : World) (r wd : Nat) (hsh : w.pending r ≤ w.bv.B) :
    ¬ w.core.cVault < w.payLive r wd := by
  have := (payLive_bounds w r wd hsh).2.2; omega

/-- **G5 `g5_holder_only`**: there is no admin field; a request or an exit is admitted only for
    the position's owner (the signer), and a deposit into a non-empty position only by its
    owner. -/
theorem g5_holder_only (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    match op with
    | .deposit u r _ => w.posOwner r = u ∨ w.posShares r = 0
    | .request u r _ _ => w.posOwner r = u
    | .exitLive u r _ _ _ _ _ _ _ _ => w.posOwner r = u
    | .exitRes u r _ _ _ _ _ _ => w.posOwner r = u
    | .couponSettle _ _ => True
    | .couponPay _ _ => True := by
  cases op with
  | deposit u r a => exact (deposit_spec w w' u r a hI h).choose_spec.2.2.2.2.2.2.1
  | request u r sh now => exact (request_spec w w' u r sh now hI h).1
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    exact (exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h).2.1
  | exitRes u r now minOut flat resid authOk src =>
    exact (exitRes_spec w w' u r now minOut flat resid authOk src hI h).2.1
  | couponSettle _ _ => trivial
  | couponPay _ _ => trivial

/-! ===========================================================================
    NON-VACUITY: a concrete reachable world and admitted runs of every handler
    =========================================================================== -/

/-- A small world: vault capital 1 200 (no pots, no others), seniors 1 000, empty tranche, Live. -/
def w0 : World :=
  { core := { cVault := 1_200, cPot0 := 0, cPot1 := 0, cOthers := 0, I := 0, R := 0, S := 0, F := 0,
              V := 1_200, T := 1_200, pfl := fun _ => 0, insMkt := fun _ => 0, mkt := fun _ => 0 }
    bv := { Cs := 1_000, K := 0, B := 0, bs := 0, sd := 0, live := true, R := 0, cd := 10 }
    tok := fun k => if k = 7 then 500 else 0
    posOwner := fun _ => 0
    posShares := fun _ => 0
    pending := fun _ => 0
    reqSlot := fun _ => 0 }

theorem sum_zero (ks : List Key) : (ks.map (fun _ : Key => (0 : Nat))).sum = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ih]

theorem w0_inv : WInv w0 := by
  refine ⟨by unfold Core.Inv; decide, ?_, fun _ => Nat.le_refl _, by decide⟩
  intro ks _
  simp only [w0]; rw [sum_zero]; exact Nat.le_refl _

def clr : LiveGuardsR := ⟨⟨false, false, false, false, 0⟩, false, false⟩

/-- Holder 7 deposits 200 (genesis 1:1), requests all, exits Live after the cooldown. -/
def ops0 : List Op :=
  [.deposit 7 3 200, .request 7 3 200 5, .exitLive 7 3 20 0 0 clr (some 1_000) 0 0 0]

example : (runOps w0 ops0).isSome = true := by decide
example : ((runOps w0 ops0).map (fun w => (w.tok 7, w.bv.K, w.bv.B, w.core.cVault))) =
    some (500, 0, 0, 1_200) := by decide
example := g1_conservation_trace ops0 w0 ((runOps w0 ops0).get (by decide)) w0_inv
  (Option.some_get _).symm

/-- After the deposit: a world for Resolved / coupon non-vacuity. -/
def w1 : World := { w0 with
  core := { w0.core with cVault := 1_000, cPot0 := 1_300, V := 2_300, T := 2_300 }
  bv := { w0.bv with K := 200, B := 200, live := false }
  posOwner := fun k => if k = 3 then 7 else 0
  posShares := fun k => if k = 3 then 200 else 0
  pending := fun k => if k = 3 then 100 else 0 }

theorem w1_inv : WInv w1 := by
  refine ⟨by unfold Core.Inv; decide, ?_, ?_, by decide⟩
  · intro ks hnd
    have hs := sum_upd (fun _ => 0) 3 200 ks hnd
    have h0 := sum_zero ks
    have : w1.posShares = upd (fun _ => 0) 3 200 := by
      funext k; simp only [w1, upd]
    rw [this]
    by_cases h3 : (3 : Nat) ∈ ks
    · simp only [h3, ↓reduceIte] at hs; simp only [w1]; omega
    · simp only [h3, ↓reduceIte] at hs; simp only [w1]; omega
  · intro k; simp only [w1]; split <;> omega

example := g4c_resolved_escape w1 7 3 50 0 false w1_inv rfl rfl (by decide) (by decide) rfl (by decide)
  (by decide)
example : (exitRes w1 7 3 50 0 true false true false).map (fun w => (w.tok 7, w.bv.K, w.core.cPot)) =
    some (600, 100, 1_200) := by decide

/-- Per-handler non-vacuity: concrete admitted steps (`Option.get` of a decided `isSome`). -/
def dep0 : World := (deposit w0 7 3 200).get (by decide)
def req0 : World := (request dep0 7 3 200 5).get (by decide)
def exl0 : World := (exitLive req0 7 3 20 0 0 clr (some 1_000) 0 0 0).get (by decide)
def exr1 : World := (exitRes w1 7 3 50 0 true false true false).get (by decide)

theorem dep0_inv : WInv dep0 :=
  (g1_conservation_tie w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm).1
theorem req0_inv : WInv req0 :=
  (g1_conservation_tie dep0 req0 (.request 7 3 200 5) dep0_inv (Option.some_get _).symm).1

example := g1_conservation_tie w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm
example := g2_footprint dep0 req0 (.request 7 3 200 5) dep0_inv (Option.some_get _).symm
example := g2_exit_layers req0 exl0 7 3 20 0 0 clr (some 1_000) 0 0 0 req0_inv
  (Option.some_get _).symm
example := g2_exit_layers_res w1 exr1 7 3 50 0 true false true false w1_inv (Option.some_get _).symm
example := g2_deposit_layers w0 dep0 7 3 200 w0_inv (Option.some_get _).symm
example := g3_insurance_untouched req0 exl0 (.exitLive 7 3 20 0 0 clr (some 1_000) 0 0 0) req0_inv
  (Option.some_get _).symm
example := g3_backstop_halt req0 exl0 7 3 20 0 0 clr (some 1_000) 0 0 0 req0_inv
  (Option.some_get _).symm
example := g3_live_payout_le_net req0 3 0 (by decide)
example := g3_resolved_spares_lp w1 exr1 7 3 50 0 true false true false w1_inv (Option.some_get _).symm
example := g4_claims_untouched w1 exr1 (.exitRes 7 3 50 0 true false true false) w1_inv
  (Option.some_get _).symm
example := g4a_senior_layer_never_falls w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm
example := g4b_junior_gate_tighter w0 0 2_000 1_000 900 1_000 (by decide)
example := g5_holder_only req0 exl0 (.exitLive 7 3 20 0 0 clr (some 1_000) 0 0 0) req0_inv
  (Option.some_get _).symm
example := g1_bridge w0 0
-- coupon ops admitted on a non-empty claim; refused accrual on an empty one
example : (couponSettle w1 5).isSome = true ∧ (couponSettle w0 5).isSome = false := by decide
example := g1_conservation_tie w1 ((couponSettle w1 5).get (by decide)) (.couponSettle 0 5) w1_inv
  (Option.some_get _).symm
example := g1_conservation_tie w1 ((couponPay w1 100).get (by decide)) (.couponPay 0 100) w1_inv
  (Option.some_get _).symm
-- the backstop halt bites at world level: same Live exit, backstop 1 → refused
example : (exitLive { req0 with bv := { req0.bv with bs := 1 } } 7 3 20 0 0 clr (some 1_000) 0 0 0)
    = none := by decide


/-! ### Gemini post-fix review witnesses (4 Dec 2026): P1-1 pause guard, P1-2 F1r / F5p sync -/

/-- `WInv` for a world whose only position is key 3 (helper for the witness worlds; proved). -/
theorem winv_single (w : World) (n : Nat) (hC : w.core.Inv) (hs : w.posShares = upd (fun _ => 0) 3 n)
    (hn : n ≤ w.bv.B) (hp : ∀ k, w.pending k ≤ w.posShares k) (hg : w.bv.B = 0 ↔ w.bv.K = 0) :
    WInv w := by
  refine ⟨hC, ?_, hp, hg⟩
  intro ks hnd
  have hs' := sum_upd (fun _ => 0) 3 n ks hnd
  have h0 := sum_zero ks
  rw [hs]
  by_cases h3 : (3 : Nat) ∈ ks
  · simp only [h3, ↓reduceIte] at hs'; omega
  · simp only [h3, ↓reduceIte] at hs'; omega

-- P1-1: Gemini `wPausedSaturated` (sd 50, backstop 500 > cVault 100) and `wPausedHealthy`
-- (cVault 1200, bs 100, sd 50): the 200-atom deposit is now REFUSED in both.
def wPausedSaturated : World := { w0 with
  core := { w0.core with cVault := 100, V := 100, T := 100 }
  bv := { w0.bv with Cs := 0, sd := 50, bs := 500 } }
def wPausedHealthy : World := { w0 with bv := { w0.bv with sd := 50, bs := 100 } }
example : deposit wPausedSaturated 7 3 200 = none := by decide
example : deposit wPausedHealthy 7 3 200 = none := by decide
example := g3_deposit_paused wPausedSaturated 7 3 200 (Or.inl (by decide))
example := g3_deposit_paused { w0 with bv := { w0.bv with bs := 1 } } 7 3 200 (Or.inr (by decide))
example := deposit_unpaused w0 dep0 7 3 200 (Option.some_get _).symm
example := g3_value_ops_halt w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm
example := g3_value_ops_halt req0 exl0 (.exitLive 7 3 20 0 0 clr (some 1_000) 0 0 0) req0_inv
  (Option.some_get _).symm
-- the same deposit with no draw / backstop is admitted (the guard is not vacuous either way)
example : (deposit w0 7 3 200).isSome = true := by decide

-- P2-2: tag-109 `shares = 0` cancels a request; the Live exit then refuses (`shares == 0`).
example : ((request req0 7 3 0 9).map (fun w => w.pending 3)) = some 0 := by decide
example : exitLive ((request req0 7 3 0 9).get (by decide)) 7 3 20 0 0 clr (some 1_000) 0 0 0
    = none := by decide

-- P1-2 (b): Gemini split-pot world: pots 60 + 60, Cs 0, K = B = 100, all 100 shares pending.
def wSplit : World := { w0 with
  core := { w0.core with cVault := 1_000, cPot0 := 60, cPot1 := 60, V := 1_120, T := 1_120 }
  bv := { w0.bv with Cs := 0, K := 100, B := 100, live := false }
  posOwner := fun k => if k = 3 then 7 else 0
  posShares := upd (fun _ => 0) 3 100
  pending := fun k => if k = 3 then 100 else 0 }

theorem wSplit_inv : WInv wSplit :=
  winv_single wSplit 100 (by unfold Core.Inv; decide) rfl (by decide)
    (by intro k; simp only [wSplit, upd]; split <;> omega) (by decide)

/-- **`split_pot_world_refused`**: on `wSplit` the payout is 100 ≤ 120 combined, the merged
    single-pot F5 admission (the be54a00 `exitRes` guard) admits it, yet the faithful two-pot
    exit is refused from EITHER source pot. -/
theorem split_pot_world_refused :
    wSplit.payRes 3 = 100 ∧ wSplit.vRes = 120 ∧
    bondExitResolved 50 (wSplit.reqSlot 3) wSplit.bv.cd wSplit.bv.sd wSplit.bv.bs true false true
      (wSplit.payRes 3) 0 = some 100 ∧
    exitRes wSplit 7 3 50 0 true false true false = none ∧
    exitRes wSplit 7 3 50 0 true false true true = none := by decide
example := g4c_split_pot_refused wSplit 7 3 50 0 true false true wSplit_inv (by decide) true
example := (g4c_resolved_escape_exact wSplit 7 3 50 0 wSplit_inv rfl rfl (by decide) (by decide)
  rfl (by decide)).2
-- exact form, positive side: on w1 (pot0 1300 covers 100) some source pot admits
example := (g4c_resolved_escape_exact w1 7 3 50 0 w1_inv rfl rfl (by decide) (by decide) rfl
  (by decide)).2 (by decide)
-- the other source pot of w1 is empty: that choice alone is refused, the escape still exists
example : exitRes w1 7 3 50 0 true false true true = none := by decide

-- P1-2 (a): zero-payout Live exit with THREE active LP legs (fully impaired bond layer:
-- Cs = cVault = 1000) is admitted and burns 100 shares for 0 tokens; F1x would refuse it.
def wZero : World := { w0 with
  core := { w0.core with cVault := 1_000, V := 1_000, T := 1_000 }
  bv := { w0.bv with K := 200, B := 200 }
  posOwner := fun k => if k = 3 then 7 else 0
  posShares := upd (fun _ => 0) 3 200
  pending := fun k => if k = 3 then 100 else 0 }
def legs3 : LiveGuardsR := ⟨⟨false, false, false, false, 3⟩, false, false⟩

theorem wZero_inv : WInv wZero :=
  winv_single wZero 200 (by unfold Core.Inv; decide) rfl (by decide)
    (by intro k; simp only [wZero, upd]; split <;> omega) (by decide)

theorem zero_payout_world_burns :
    wZero.payLive 3 0 = 0 ∧
    (exitLive wZero 7 3 20 0 0 legs3 (some 1_000) 0 0 0).map
      (fun w => (w.tok 7, w.posShares 3, w.bv.B, w.bv.K, w.core.cVault)) =
      some (500, 100, 100, 100, 1_000) ∧
    bondExitLiveFull legs3.base 20 0 10 0 0 0 0 1_000 (some 1_000) 0 0 0 = none := by decide
example := exitLive_zero_payout_burns wZero _ 7 3 20 0 0 legs3 (some 1_000) 0 0 0 wZero_inv
  (Option.some_get (by decide)).symm (by decide)
example := exitLive_pos_payout_flat req0 exl0 7 3 20 0 0 clr (some 1_000) 0 0 0 req0_inv
  (Option.some_get _).symm (by decide)
-- positive payout + an active leg: refused at world level
example : exitLive req0 7 3 20 0 0 legs3 (some 1_000) 0 0 0 = none := by
  decide
example := exitLive_liquidity_never_binds req0 3 0 (by decide)
example := liveRust_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (show bondExitLiveRust clr 9_000 0 9_000 0 0 40 100 150 0 100 (some 0) 0 0 0 = some 60 by decide)
example := resolvedPot_some 9_000 0 9_000 0 0 true false true 100 0 120 100 (by decide)
example := core_potWithdraw_inv w1.core false 100 w1_inv.1 (by decide)
example := potWithdraw_cPot w1.core false 100 (by decide)
example := pot_le_cPot w1.core true

end Percolator.BondVault
