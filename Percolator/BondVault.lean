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
      into the vault-owned LP portfolio's capital `cVault`, the vault's backing pots `cPot` and
      every other portfolio `cOthers`, plus frame witnesses `pfl` (per-portfolio), `insMkt`
      (per-market insurance), `mkt` (per-market digest). The satellite reaches the core ONLY
      through `deposit`/`withdraw` on the vault LP portfolio (tag 108 core Deposit, tag 110 Live
      `withdraw_not_atomic`) and `potWithdraw` (tag 110 Resolved `vault_pot_principal_withdraw`).
    * `BV`: the bond tranche + the vault-LP fields bonds read: senior claim `Cs`, bond claim `K`,
      bond shares `B`, G9 backstop receivable `bs`, senior draw outstanding `sd`, mode `live`,
      coupon receivable `R`, cooldown `cd`. NO admin / strategist field.
    * Bond positions: `posOwner`, `posShares`, `pending` (requested shares), `reqSlot`; user SPL
      balances `tok`.
  Readings. Live bond reading `vLive = cVault − bs` (net of the G9 backstop, GH#561) minus a
  per-exit worse-price discount `wd` (tag 110 prices at `v_worse`); Resolved reading
  `vRes = cPot` (the pots' physical idle backing).
  Handlers: `deposit` (108), `request` (109), `exitLive` (110 Live, guarded by the EXTENDED Live
  model `bondExitLiveFull`: backstop halt, flat-LP, lag, harvest, nav, deficit, cooldown, slippage,
  OI lock, liquidity), `exitRes` (110 Resolved, `bondExitResolved`), `couponSettle` (accrual into
  `K` and `R`), `couponPay` (78 fee-leg relabel, `couponPayFromLeg`).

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
    G3 `g3_insurance_untouched`, `g3_backstop_halt`, `g3_live_payout_le_net` — no M3 op changes
       `I`, any market's insurance or the backstop receivable; a Live exit is REFUSED while a G9
       backstop is outstanding (review fix 5), and pays at most the net-of-backstop value.
    G4 `g4a_senior_layer_never_falls`, `g4_claims_untouched`, `g4c_resolved_escape` — the senior
       claim and senior draw are never written, and the senior LAYER at both readings never
       falls under any M3 op (so M3 never blocks a senior redemption Thm 4a / M1-G3 would allow);
       the junior gate is only tightened by bonds (`BondMath.gate_antitone`, D3); bond holders
       get the weaker liveness of Part F plus the Resolved escape at world level.
    G5 `g5_holder_only` — no admin field; request / exit admitted only for the position owner;
       a deposit into a non-empty position only by its owner.

  ## SPEC DEPARTURE
  1. **Third tranche / bond-exit liveness** (full text in `Percolator.BondMath`): bond holders do
     NOT get Thm 4a/4b; Live exits are refused by the OI lock, the engine flat-LP requirement
     (one dust leg blocks every Live exit, review M-3), the G9 backstop halt, price lag, harvest
     pending, `nav < c_eff`, undrawn deficit; Resolved is the escape. *Alternative:* separate
     flat `PercolatorVault`s per risk class.
  2. **Abstract, not compiled.** Model-level ties; compiled-satellite refinement NOT done.
  3. **Abstractions.** The Live reading is `cVault − bs − wd` (V2.2's `v_worse` also reads pot
     NAV and LP mark; the worse-price discount `wd` is a free per-exit parameter, so every claim
     holds for every such reading). Engine liquidity is modelled as `cVault`. The coupon accrual
     amount `x` is a free parameter (its cap is `BondMath.coupon_settle_cap`, E3). Deposit-side
     refusals outside the value model (mode/lag/caps GH#574, `min_shares`) only refuse more. The
     out-of-model Live/Resolved refusals (mode, token accounts/balance, A4, source-domain pair,
     pot-withdraw gates) only refuse more. The coupon meter `U` (E4, deferred) is not modelled.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps.
-/
import Percolator.BondMath

namespace Percolator.BondVault

open Percolator.BondMath

abbrev Key := Nat

/-! ===========================================================================
    SECTION 1: model
    =========================================================================== -/

/-- Abstract core books (Toly's 5 buckets; `T` = `T_actual`); `C = cVault + cPot + cOthers`. -/
structure Core where
  cVault  : Nat
  cPot    : Nat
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

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Core.Inv (c : Core) : Prop :=
  c.cVault + c.cPot + c.cOthers + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

def Core.deposit (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault + a, V := c.V + a, T := c.T + a }
def Core.withdraw (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault - a, V := c.V - a, T := c.T - a }
def Core.potWithdraw (c : Core) (a : Nat) : Core :=
  { c with cPot := c.cPot - a, V := c.V - a, T := c.T - a }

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
    zero mint refused; position `r` fresh or owned. -/
def deposit (w : World) (u r a : Nat) : Option World :=
  if w.bv.live = true ∧ 0 < a ∧ a ≤ w.tok u ∧ (w.posOwner r = u ∨ w.posShares r = 0) ∧
      w.bv.Cs ≤ w.vLive ∧ bondImpaired w.vLive w.bv.Cs w.bv.K = false then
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

/-- Tag 109 `BondRequestWithdraw`: owner-signed; records `sh` pending shares and the slot. -/
def request (w : World) (u r sh now : Nat) : Option World :=
  if w.posOwner r = u ∧ 0 < sh ∧ sh ≤ w.posShares r then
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

/-- Tag 110 Live: owner-signed, pending shares, the EXTENDED Live admission
    (`bondExitLiveFull`: lag, harvest, nav, deficit, active legs, cooldown, draw + BACKSTOP halt,
    slippage, OI lock, engine liquidity `cVault`); pays from the vault LP portfolio. -/
def exitLive (w : World) (u r now wd minOut : Nat) (g : LiveGuards) (nAfter : Option Nat)
    (oiL oiS lpEff : Nat) : Option World :=
  if w.bv.live = true ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitLiveFull g now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.payLive r wd) minOut
        w.core.cVault nAfter oiL oiS lpEff = some (w.payLive r wd) then
    some (w.exitBooks u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd)))
  else none

/-- Tag 110 Resolved: owner-signed, pending shares, `bondExitResolved` (cooldown, senior draw,
    terminal-flat, residual/stray, authority, slippage; NO OI lock / flat-LP / backstop); pays
    from the pots. -/
def exitRes (w : World) (u r now minOut : Nat) (flat resid authOk : Bool) : Option World :=
  if w.bv.live = false ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitResolved now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs flat resid authOk
        (w.payRes r) minOut = some (w.payRes r) then
    some (w.exitBooks u r (w.payRes r) (w.core.potWithdraw (w.payRes r)))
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
  | exitLive (u r now wd minOut : Nat) (g : LiveGuards) (nAfter : Option Nat) (oiL oiS lpEff : Nat)
  | exitRes (u r now minOut : Nat) (flat resid authOk : Bool)
  | couponSettle (u x : Nat)
  | couponPay (u avail : Nat)

def Op.signer : Op → Key
  | .deposit u _ _ => u
  | .request u _ _ _ => u
  | .exitLive u _ _ _ _ _ _ _ _ _ => u
  | .exitRes u _ _ _ _ _ _ => u
  | .couponSettle u _ => u
  | .couponPay u _ => u

def step (w : World) : Op → Option World
  | .deposit u r a => deposit w u r a
  | .request u r sh now => request w u r sh now
  | .exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
      exitLive w u r now wd minOut g nAfter oiL oiS lpEff
  | .exitRes u r now minOut flat resid authOk => exitRes w u r now minOut flat resid authOk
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
theorem core_potWithdraw_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.cPot) :
    (c.potWithdraw a).Inv := by
  unfold Core.Inv Core.potWithdraw at *; simp only; omega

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
        refine ⟨m, hm, by omega, hg.1, hg.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, hg.2.2.2.1,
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
    · subst hk; rw [upd_same]; exact hg.2.2
    · rw [upd_ne _ _ hk]; exact hP k
  · cases h

theorem exitLive_spec (w w' : World) (u r now wd minOut : Nat) (g : LiveGuards)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') :
    w.bv.live = true ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitLiveFull g now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.payLive r wd) minOut
        w.core.cVault nAfter oiL oiS lpEff = some (w.payLive r wd) ∧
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

theorem exitRes_spec (w w' : World) (u r now minOut : Nat) (flat resid authOk : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk = some w') :
    w.bv.live = false ∧ w.posOwner r = u ∧ 0 < w.pending r ∧ w.pending r ≤ w.bv.B ∧
      bondExitResolved now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs flat resid authOk
        (w.payRes r) minOut = some (w.payRes r) ∧
      w' = w.exitBooks u r (w.payRes r) (w.core.potWithdraw (w.payRes r)) ∧
      WInv w' ∧ TokFlow w w' u := by
  unfold exitRes at h
  split at h
  · rename_i hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hl, ho, hp, hsh, hx⟩ := hg
    have hb := payRes_bounds w r hsh
    have hC := hI.1
    have hW := exitBooks_spec w u r (w.payRes r) (w.core.potWithdraw (w.payRes r)) hI hp
      (core_potWithdraw_inv _ _ hC hb.2)
      (by simp only [Core.potWithdraw]; have := hC.1; have := hC.2; omega)
    exact ⟨hl, ho, hp, hsh, hx, rfl, hW⟩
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
  | exitRes u r now minOut flat resid authOk =>
    obtain ⟨_, _, _, _, _, _, h1, h2⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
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
theorem coreFrame_potWithdraw (c : Core) (a : Nat) : CoreFrame c (c.potWithdraw a) := by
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
  | .exitRes _ r _ _ _ _ _ => some r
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
  | exitRes u r now minOut flat resid authOk =>
    obtain ⟨_, _, _, _, _, he, _, ⟨_, htok⟩⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
    subst he
    exact ⟨coreFrame_potWithdraw _ _, htok, fun k hk => by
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
theorem g2_exit_layers (w w' : World) (u r now wd minOut : Nat) (g : LiveGuards)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') :
    sen w'.vLive w'.bv.Cs = sen w.vLive w.bv.Cs ∧
    jun w.vLive w.bv.Cs w.bv.K ≤ jun w'.vLive w'.bv.Cs w'.bv.K ∧
    bnd w.vLive w.bv.Cs w.bv.K * (w.bv.B - w.pending r) ≤ bnd w'.vLive w'.bv.Cs w'.bv.K * w.bv.B := by
  obtain ⟨_, _, hp, hsh, hx, he, _⟩ :=
    exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  have hbs : w.bv.bs = 0 := by
    by_cases hne : w.bv.bs = 0
    · exact hne
    · rw [live_exit_refused_backstop g _ _ _ _ _ _ _ _ _ _ _ _ (by omega)] at hx; cases hx
  have hwk := bond_exit_worse_price (w.vLive - wd) w.vLive w.bv.Cs w.bv.K w.bv.B (w.pending r)
    (by omega) hsh (Nat.sub_le _ _)
  subst he
  have hv : (w.exitBooks u r (w.payLive r wd) (w.core.withdraw (w.payLive r wd))).vLive =
      w.vLive - w.payLive r wd := by
    simp only [World.vLive, World.exitBooks, Core.withdraw, hbs, Nat.sub_zero]
  rw [hv]
  simp only [World.exitBooks, World.slice, World.payLive]
  exact ⟨hwk.2.2.1, hwk.2.2.2, hwk.2.1⟩

theorem g2_exit_layers_res (w w' : World) (u r now minOut : Nat) (flat resid authOk : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk = some w') :
    sen w'.vRes w'.bv.Cs = sen w.vRes w.bv.Cs ∧
    jun w.vRes w.bv.Cs w.bv.K ≤ jun w'.vRes w'.bv.Cs w'.bv.K ∧
    bnd w.vRes w.bv.Cs w.bv.K * (w.bv.B - w.pending r) ≤ bnd w'.vRes w'.bv.Cs w'.bv.K * w.bv.B ∧
    w'.vLive = w.vLive := by
  obtain ⟨_, _, hp, hsh, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
  have hwk := bond_exit_worse_price w.vRes w.vRes w.bv.Cs w.bv.K w.bv.B (w.pending r)
    (by omega) hsh (Nat.le_refl _)
  subst he
  simp only [World.vRes, World.vLive, World.exitBooks, Core.potWithdraw, World.slice,
    World.payRes, resolvedBondValue] at hwk ⊢
  exact ⟨hwk.2.2.1, hwk.2.2.2, hwk.2.1, by first | trivial | rfl⟩

/-- **G2 deposit layers**: an admitted deposit raises ONLY the bond layer at the Live reading, by
    exactly `a`; senior and junior values are unchanged (BondMath C1s/B4). The hypothesis
    `bs ≤ cVault` excludes the degenerate reading where the backstop exceeds the vault capital
    (then `vLive` saturates at 0 and part of the deposit is absorbed by the netting). -/
theorem g2_deposit_layers (w w' : World) (u r a : Nat) (hI : WInv w)
    (hbs : w.bv.bs ≤ w.core.cVault) (h : deposit w u r a = some w') :
    w'.vLive = w.vLive + a ∧
    sen w'.vLive w'.bv.Cs = sen w.vLive w.bv.Cs ∧
    bnd w'.vLive w'.bv.Cs w'.bv.K = bnd w.vLive w.bv.Cs w.bv.K + a ∧
    jun w'.vLive w'.bv.Cs w'.bv.K = jun w.vLive w.bv.Cs w.bv.K := by
  obtain ⟨m, _, _, _, _, hC, hni, _, _, _, hc, hbv, _⟩ := deposit_spec w w' u r a hI h
  have hK := deposit_prices_at_claim w.vLive w.vLive w.bv.Cs w.bv.K (Nat.le_refl _) hni
  have hv : w'.vLive = w.vLive + a := by
    simp only [World.vLive, hc, hbv, Core.deposit]; omega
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
  | exitRes u r now minOut flat resid authOk =>
    obtain ⟨_, _, _, _, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
    subst he; rfl
  | couponSettle u x =>
    obtain ⟨_, he, _⟩ := couponSettle_spec w w' x hI h; subst he; rfl
  | couponPay u avail =>
    obtain ⟨he, _⟩ := couponPay_spec w w' avail hI h; subst he; rfl

/-- **G3 `g3_backstop_halt`** (review fix 5): a Live bond exit is admitted only when NO G9
    backstop is outstanding: bonds are never paid insurance lent to the LP. -/
theorem g3_backstop_halt (w w' : World) (u r now wd minOut : Nat) (g : LiveGuards)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hI : WInv w)
    (h : exitLive w u r now wd minOut g nAfter oiL oiS lpEff = some w') : w.bv.bs = 0 := by
  obtain ⟨_, _, _, _, hx, _⟩ := exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h
  by_cases hne : w.bv.bs = 0
  · exact hne
  · rw [live_exit_refused_backstop g _ _ _ _ _ _ _ _ _ _ _ _ (by omega)] at hx; cases hx

/-- G3 (pricing): a Live exit pays at most the net-of-backstop value and at most its claim slice;
    a Resolved exit never touches the vault LP portfolio (where lent insurance sits). -/
theorem g3_live_payout_le_net (w : World) (r wd : Nat) (hsh : w.pending r ≤ w.bv.B) :
    w.payLive r wd ≤ w.core.cVault - w.bv.bs ∧ w.payLive r wd ≤ w.slice r := by
  have := payLive_bounds w r wd hsh
  exact ⟨this.2.1, this.1⟩

theorem g3_resolved_spares_lp (w w' : World) (u r now minOut : Nat) (flat resid authOk : Bool)
    (hI : WInv w) (h : exitRes w u r now minOut flat resid authOk = some w') :
    w'.core.cVault = w.core.cVault ∧ w.payRes r ≤ w.slice r := by
  obtain ⟨_, _, _, hsh, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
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
  | exitRes u r now minOut flat resid authOk =>
    obtain ⟨_, _, _, _, _, he, _⟩ := exitRes_spec w w' u r now minOut flat resid authOk hI h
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
    simp only [sen, World.vLive, World.vRes, hc, hbv, Core.deposit]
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
  | exitRes u r now minOut flat resid authOk =>
    have hl := g2_exit_layers_res w w' u r now minOut flat resid authOk hI h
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

/-- **G4(c) `g4c_resolved_escape`** (world level, F5): in Resolved, the owner of a position with
    pending shares exits — whatever the backstop, OI or LP inventory — once the cooldown has
    elapsed, no senior draw is outstanding, the market is terminal-flat, residual-free, the
    authority matches and `minOut ≤ payout`; the exit pays at most its claim slice. -/
theorem g4c_resolved_escape (w : World) (u r now minOut : Nat) (hI : WInv w)
    (hl : w.bv.live = false) (ho : w.posOwner r = u) (hp : 0 < w.pending r)
    (hc : cooldownElapsed now (w.reqSlot r) w.bv.cd = true) (hsd : w.bv.sd = 0)
    (hm : minOut ≤ w.payRes r) :
    ∃ w', exitRes w u r now minOut true false true = some w' ∧ WInv w' ∧
      w'.tok u = w.tok u + w.payRes r ∧ w.payRes r ≤ w.slice r := by
  have hsh : w.pending r ≤ w.bv.B := Nat.le_trans (hI.2.2.1 r) (pos_le_B w hI r)
  have hx := resolved_escape_admits now (w.reqSlot r) w.bv.cd w.bv.sd w.bv.bs (w.payRes r) minOut
    hc hsd hm
  have he : exitRes w u r now minOut true false true =
      some (w.exitBooks u r (w.payRes r) (w.core.potWithdraw (w.payRes r))) := by
    unfold exitRes
    simp only [hl, ho, hp, hsh, hx, and_self, ↓reduceIte]
  refine ⟨_, he, ?_, by simp [World.exitBooks, upd_same], (payRes_bounds w r hsh).1⟩
  exact (exitRes_spec w _ u r now minOut true false true hI he).2.2.2.2.2.2.1

/-- **G5 `g5_holder_only`**: there is no admin field; a request or an exit is admitted only for
    the position's owner (the signer), and a deposit into a non-empty position only by its
    owner. -/
theorem g5_holder_only (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    match op with
    | .deposit u r _ => w.posOwner r = u ∨ w.posShares r = 0
    | .request u r _ _ => w.posOwner r = u
    | .exitLive u r _ _ _ _ _ _ _ _ => w.posOwner r = u
    | .exitRes u r _ _ _ _ _ => w.posOwner r = u
    | .couponSettle _ _ => True
    | .couponPay _ _ => True := by
  cases op with
  | deposit u r a => exact (deposit_spec w w' u r a hI h).choose_spec.2.2.2.2.2.2.1
  | request u r sh now => exact (request_spec w w' u r sh now hI h).1
  | exitLive u r now wd minOut g nAfter oiL oiS lpEff =>
    exact (exitLive_spec w w' u r now wd minOut g nAfter oiL oiS lpEff hI h).2.1
  | exitRes u r now minOut flat resid authOk =>
    exact (exitRes_spec w w' u r now minOut flat resid authOk hI h).2.1
  | couponSettle _ _ => trivial
  | couponPay _ _ => trivial

/-! ===========================================================================
    NON-VACUITY: a concrete reachable world and admitted runs of every handler
    =========================================================================== -/

/-- A small world: vault capital 1 200 (no pots, no others), seniors 1 000, empty tranche, Live. -/
def w0 : World :=
  { core := { cVault := 1_200, cPot := 0, cOthers := 0, I := 0, R := 0, S := 0, F := 0,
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

def clr : LiveGuards := ⟨false, false, false, false, 0⟩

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
  core := { w0.core with cVault := 1_000, cPot := 1_300, V := 2_300, T := 2_300 }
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

example := g4c_resolved_escape w1 7 3 50 0 w1_inv rfl rfl (by decide) (by decide) rfl (by decide)
example : (exitRes w1 7 3 50 0 true false true).map (fun w => (w.tok 7, w.bv.K, w.core.cPot)) =
    some (600, 100, 1_200) := by decide

/-- Per-handler non-vacuity: concrete admitted steps (`Option.get` of a decided `isSome`). -/
def dep0 : World := (deposit w0 7 3 200).get (by decide)
def req0 : World := (request dep0 7 3 200 5).get (by decide)
def exl0 : World := (exitLive req0 7 3 20 0 0 clr (some 1_000) 0 0 0).get (by decide)
def exr1 : World := (exitRes w1 7 3 50 0 true false true).get (by decide)

theorem dep0_inv : WInv dep0 :=
  (g1_conservation_tie w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm).1
theorem req0_inv : WInv req0 :=
  (g1_conservation_tie dep0 req0 (.request 7 3 200 5) dep0_inv (Option.some_get _).symm).1

example := g1_conservation_tie w0 dep0 (.deposit 7 3 200) w0_inv (Option.some_get _).symm
example := g2_footprint dep0 req0 (.request 7 3 200 5) dep0_inv (Option.some_get _).symm
example := g2_exit_layers req0 exl0 7 3 20 0 0 clr (some 1_000) 0 0 0 req0_inv
  (Option.some_get _).symm
example := g2_exit_layers_res w1 exr1 7 3 50 0 true false true w1_inv (Option.some_get _).symm
example := g2_deposit_layers w0 dep0 7 3 200 w0_inv (by decide) (Option.some_get _).symm
example := g3_insurance_untouched req0 exl0 (.exitLive 7 3 20 0 0 clr (some 1_000) 0 0 0) req0_inv
  (Option.some_get _).symm
example := g3_backstop_halt req0 exl0 7 3 20 0 0 clr (some 1_000) 0 0 0 req0_inv
  (Option.some_get _).symm
example := g3_live_payout_le_net req0 3 0 (by decide)
example := g3_resolved_spares_lp w1 exr1 7 3 50 0 true false true w1_inv (Option.some_get _).symm
example := g4_claims_untouched w1 exr1 (.exitRes 7 3 50 0 true false true) w1_inv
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

end Percolator.BondVault
