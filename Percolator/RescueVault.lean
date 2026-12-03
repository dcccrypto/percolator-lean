/-
  Percolator.RescueVault
  **M4 Part D — rescue tranche + insurance units: ties to the core invariants
  (abstract footprint model).**

  States and proves Part D of `port-notes/STATEMENTS-M4-rescue.md` over an ABSTRACT world model in
  the style of M1 `Percolator.TrancheVault` / `Verify/UserLpInvariants` (pure `Nat` kernels +
  explicit frame fields), NOT over compiled sBPF handlers (no satellite program until the
  statements are reviewed — brief). Self-contained: M1's `TrancheVault` is on another branch, so
  the `Core` model and the receipt-sum helper lemmas are re-stated (and re-proved) here verbatim
  in substance.

  Model.
    * `Core`: Toly's 5 buckets in his form `C + I + R + S + F = V ∧ V ≤ T_actual`, with `C` split
      into the vault-owned portfolio's capital `cVault` and every other portfolio `cOthers`, plus
      frame witnesses `pfl` (per-portfolio), `insMkt` (per-market insurance), `mkt` (per-market
      digest). The satellite reaches the core ONLY through `deposit`/`withdraw` on the vault
      portfolio and `insIn`/`insOut` on THIS market's insurance (abstract effects of core
      `DepositCollateral` / `WithdrawCollateral` / `TopUpInsurance` / `WithdrawInsurance`, whose
      compiled forms are proved conservative by `T1.dispatch_preserves_Inv`).
    * `RV`: the vault's bound rescue state `rs : RescueMath.RS` (senior claim, NAV reading, LP
      equity, backstop receivable, senior shares), receipt-owned shares `owned`, core IM locked by
      open legs `lockedIm`, insurance-unit books `U`, per-class units `uCls` (0 = stake,
      1 = creator), per-class owner keys, the junior owner `creator`, and this market id `mk`.
      NO admin / strategist field.
    * Receipts `rcptOwner`/`rcptShares`; user SPL balances `tok`.
  Handlers: `rescue` (tag 112 bound path, via `RescueMath.rescueStep`), `insTopup` / `insWithdraw`
  (item-6 unit hooks), `seniorRedeem` (tag 77 abstracted to M1's rule), `juniorWithdraw`
  (impaired arm of the M1 C1 gate).

  Headline theorems (D1–D5 of the draft):
    D1 `d1_conservation_tie`, `d1_conservation_trace` — every handler preserves
       `C+I+R+S+F = V ∧ V ≤ T_actual` and the satellite invariants; value only moves between the
       signer's token account and `T_actual` 1:1 (`tok' u + T' = tok u + T`).
    D2 `d2_rescue_footprint`, `d2_isolation_tie` — a rescue writes ONLY `cVault, V, T`, the vault's
       rescue books (`nav, c, S, owned`), ONE receipt and the rescuer's token account; `I`, `R`,
       `S`, `F`, `cOthers`, `pfl`, `insMkt`, `mkt`, the unit books and the backstop are frame.
    D3 `d3_rescue_insurance_untouched`, `d3_ins_withdraw_nonparticipant`,
       `d3_ins_topup_nonparticipant` — a rescue never changes `I`, `U`, any class's units or the
       backstop, so every unit holder's entitlement is unchanged; an insurance withdrawal is fully
       backed (`a*U ≤ b*I`) and never lowers a non-participant class's entitlement; a top-up never
       lowers it either (at the free reading AND the mint reading).
    D4 `d4_rescue_adds_no_gate`, `d4_rescue_never_lowers_exit`, `d4_junior_no_new_refusal` —
       redemption after a rescue is refused only by core liquidity (same rule as before; rescue
       shares are ordinary senior shares); free capital only grows; no incumbent's payout falls
       (L5); `d4_rescue_keeps_exit`: every incumbent redemption allowed before a rescue (with a
       1-atom liquidity margin) is still allowed after it; the junior gate was already closed
       whenever a rescue is admitted.
    D5 `d5_zero_key` — no admin field; rescue books are independent of the signer and receipt;
       bond-tranche rescue (`tranche ≠ 0`) is refused.

  ## SPEC DEPARTURE
  1. **Rescue at impaired NAV** (the module's central departure; full text in
     `Percolator.RescueMath` header): Toly's flat vault has no impaired entry and no par claim.
     Here a rescuer buys senior shares at `v < C` and the claim grows by `dC`. Proved:
     Pareto at the rescue reading and on further-loss paths; bounded, strictly positive harm on
     recovery paths (F-M4-1 incumbents, F-M4-2 junior). *Alternative:* plain deposit at NAV into a
     flat vault, no rescue.
  2. **Insurance units (item 6).** Toly's insurance is one bucket `I` with no per-holder units;
     V2.2 adds a unit ledger with two classes so stakers/creator can withdraw their share. The
     ledger is OFF-core bookkeeping: `I` itself still moves only by core top-up/withdraw.
     *Alternative:* no units, insurance non-withdrawable (Toly).
  3. **Abstract, not compiled.** Model-level ties; compiled-satellite refinement NOT done.
  4. **Abstractions.** `nav` (the combined NAV reading) and `cVault` move together by `x` on a
     rescue but are not otherwise coupled (V2.2 NAV also counts pots / LP value). Senior
     redemption prices on the rescue reading `v` (the tag-77 lag/OI/crank-first gates are M1's
     concern, see M1 v3 G1–G4); the junior gate is modelled only by its impaired arm (M1 C1
     proves impaired ⇒ refused; the floor arm only refuses more). The handler's `min_shares`
     slippage guard only refuses more and is not modelled. A unit top-up is refused when the
     mint reading is 0 while units are outstanding (the Rust caller resets the ledger first).

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps.
-/
import Percolator.RescueMath

namespace Percolator.RescueVault

open Percolator.RescueMath

abbrev Key := Nat

/-! ===========================================================================
    SECTION 1: model
    =========================================================================== -/

/-- Abstract core books (Toly's 5 buckets; `T` = `T_actual`). -/
structure Core where
  cVault  : Nat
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
  c.cVault + c.cOthers + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

def Core.deposit (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault + a, V := c.V + a, T := c.T + a }
def Core.withdraw (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault - a, V := c.V - a, T := c.T - a }
def Core.insIn (c : Core) (mk a : Nat) : Core :=
  { c with I := c.I + a, V := c.V + a, T := c.T + a, insMkt := upd c.insMkt mk (c.insMkt mk + a) }
def Core.insOut (c : Core) (mk a : Nat) : Core :=
  { c with I := c.I - a, V := c.V - a, T := c.T - a, insMkt := upd c.insMkt mk (c.insMkt mk - a) }

/-- Vault-owned rescue + insurance-unit books. NO admin / strategist field. -/
structure RV where
  rs       : RS
  owned    : Nat
  lockedIm : Nat
  U        : Nat
  uCls     : Nat → Nat
  clsOwner : Nat → Key
  creator  : Key
  mktId    : Nat

structure World where
  core       : Core
  rv         : RV
  tok        : Key → Nat
  rcptOwner  : Key → Key
  rcptShares : Key → Nat

def World.free (w : World) : Nat := w.core.cVault - w.rv.lockedIm
/-- Senior payout for `sh` shares at the rescue reading. -/
def World.payout (w : World) (sh : Nat) : Nat := sh * w.rv.rs.readings.2 / w.rv.rs.S

/-- Satellite invariant: core conservation, receipts ≤ owned ≤ S, unit classes partition `U`. -/
def WInv (w : World) : Prop :=
  w.core.Inv ∧ w.rv.owned ≤ w.rv.rs.S ∧
  (∀ ks : List Key, ks.Nodup → (ks.map w.rcptShares).sum ≤ w.rv.owned) ∧
  w.rv.uCls 0 + w.rv.uCls 1 = w.rv.U

/-! ### Handlers -/

/-- Tag 112 `RescueDeposit` (bound path): tranche must be 0 (bond rescue refused, RM5); tokens from
the rescuer; the core deposit and `rescueStep` move together; receipt `r` (fresh or own). -/
def rescue (w : World) (u r tr x : Nat) : Option World :=
  if tr = 0 ∧ x ≤ w.tok u ∧ (w.rcptOwner r = u ∨ w.rcptShares r = 0) then
    match rescueStep w.rv.rs x with
    | none => none
    | some (rs', m, _) =>
      some { w with
        core := w.core.deposit x
        rv := { w.rv with rs := rs', owned := w.rv.owned + m }
        tok := upd w.tok u (w.tok u - x)
        rcptOwner := upd w.rcptOwner r u
        rcptShares := upd w.rcptShares r (w.rcptShares r + m) }
  else none

/-- Insurance top-up by the owner of class `cls` (units at the MINT reading `I + backstop`). -/
def insTopup (w : World) (u cls x : Nat) : Option World :=
  if cls ≤ 1 ∧ u = w.rv.clsOwner cls ∧ x ≤ w.tok u ∧ 0 < x ∧
      ¬ (w.rv.U ≠ 0 ∧ w.core.I + w.rv.rs.b = 0) then
    match unitsForTopup x w.rv.U (w.core.I + w.rv.rs.b) with
    | none => none
    | some minted =>
      if mintAdmissible x minted w.rv.U (w.core.I + w.rv.rs.b) = true then
        some { w with
          core := w.core.insIn w.rv.mktId x
          rv := { w.rv with U := w.rv.U + minted,
                            uCls := upd w.rv.uCls cls (w.rv.uCls cls + minted) }
          tok := upd w.tok u (w.tok u - x) }
      else none
  else none

/-- Insurance withdrawal by the owner of class `cls` (burn at the FREE reading `I`). -/
def insWithdraw (w : World) (u cls a : Nat) : Option World :=
  if cls ≤ 1 ∧ u = w.rv.clsOwner cls then
    match unitsToBurn a w.rv.U w.core.I with
    | none => none
    | some b =>
      if b ≤ w.rv.uCls cls ∧ burnAdmissible a b w.rv.U w.core.I (w.rv.uCls cls) = true then
        some { w with
          core := w.core.insOut w.rv.mktId a
          rv := { w.rv with U := w.rv.U - b, uCls := upd w.rv.uCls cls (w.rv.uCls cls - b) }
          tok := upd w.tok u (w.tok u + a) }
      else none
  else none

/-- Senior redemption (M1 rule): owner-gated, `0 < sh ≤ receipt`, refused only by core liquidity. -/
def seniorRedeem (w : World) (u r sh : Nat) : Option World :=
  if w.rcptOwner r = u ∧ 0 < sh ∧ sh ≤ w.rcptShares r ∧ w.payout sh ≤ w.free then
    some { w with
      core := w.core.withdraw (w.payout sh)
      rv := { w.rv with
        rs := { w.rv.rs with nav := w.rv.rs.nav - w.payout sh,
                             c := w.rv.rs.c - sh * w.rv.rs.c / w.rv.rs.S,
                             S := w.rv.rs.S - sh }
        owned := w.rv.owned - sh }
      tok := upd w.tok u (w.tok u + w.payout sh)
      rcptShares := upd w.rcptShares r (w.rcptShares r - sh) }
  else none

/-- Junior (creator) withdrawal: refused while impaired (M1 C1 impaired arm) or illiquid. -/
def juniorWithdraw (w : World) (u a : Nat) : Option World :=
  if u = w.rv.creator ∧ w.rv.rs.c ≤ w.rv.rs.readings.2 ∧ a ≤ w.free then
    some { w with
      core := w.core.withdraw a
      rv := { w.rv with rs := { w.rv.rs with nav := w.rv.rs.nav - a } }
      tok := upd w.tok u (w.tok u + a) }
  else none

inductive Op
  | rescue (u r tr x : Nat)
  | insTopup (u cls x : Nat)
  | insWithdraw (u cls a : Nat)
  | seniorRedeem (u r sh : Nat)
  | juniorWithdraw (u a : Nat)

def Op.signer : Op → Key
  | .rescue u _ _ _ => u
  | .insTopup u _ _ => u
  | .insWithdraw u _ _ => u
  | .seniorRedeem u _ _ => u
  | .juniorWithdraw u _ => u

def step (w : World) : Op → Option World
  | .rescue u r tr x => rescue w u r tr x
  | .insTopup u cls x => insTopup w u cls x
  | .insWithdraw u cls a => insWithdraw w u cls a
  | .seniorRedeem u r sh => seniorRedeem w u r sh
  | .juniorWithdraw u a => juniorWithdraw w u a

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

theorem rcpt_le_owned (w : World) (hI : WInv w) (r : Key) : w.rcptShares r ≤ w.rv.owned := by
  have := hI.2.2.1 [r] (by simp)
  simpa using this

theorem core_deposit_inv (c : Core) (a : Nat) (h : c.Inv) : (c.deposit a).Inv := by
  unfold Core.Inv Core.deposit at *; simp only; omega
theorem core_withdraw_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.cVault) :
    (c.withdraw a).Inv := by
  unfold Core.Inv Core.withdraw at *; simp only; omega
theorem core_insIn_inv (c : Core) (mk a : Nat) (h : c.Inv) : (c.insIn mk a).Inv := by
  unfold Core.Inv Core.insIn at *; simp only; omega
theorem core_insOut_inv (c : Core) (mk a : Nat) (h : c.Inv) (ha : a ≤ c.I) :
    (c.insOut mk a).Inv := by
  unfold Core.Inv Core.insOut at *; simp only; omega

/-- Token-flow identity: signer's balance and `T_actual` move oppositely; other accounts frame. -/
def TokFlow (w w' : World) (u : Key) : Prop :=
  w'.tok u + w'.core.T = w.tok u + w.core.T ∧ ∀ k, k ≠ u → w'.tok k = w.tok k

/-! ===========================================================================
    SECTION 3: per-handler specs + D1 conservation
    =========================================================================== -/

theorem rescue_spec (w w' : World) (u r tr x : Nat) (hI : WInv w) (h : rescue w u r tr x = some w') :
    ∃ m dC, rescueStep w.rv.rs x = some (w'.rv.rs, m, dC) ∧ tr = 0 ∧
      WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.deposit x ∧
      w'.rv = { w.rv with rs := w'.rv.rs, owned := w.rv.owned + m } ∧
      w'.rcptShares r = w.rcptShares r + m ∧ w'.rcptOwner r = u ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold rescue at h
  split at h
  · rename_i hg
    split at h
    · cases h
    · rename_i rs' m dC hst
      simp only [Option.some.injEq] at h; subst h
      have hsp := rescueStep_spec _ _ _ _ _ hst
      obtain ⟨hC, hO, hR, hU⟩ := hI
      refine ⟨m, dC, hst, hg.1, ⟨core_deposit_inv _ _ hC, ?_, ?_, hU⟩, ⟨?_, ?_⟩, rfl, rfl,
        upd_same _ _ _, upd_same _ _ _, fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk⟩⟩
      · simp only; rw [hsp.2.2.2.2]; simp only; omega
      · intro ks hnd
        have hs := sum_upd w.rcptShares r (w.rcptShares r + m) ks hnd
        have hk := hR ks hnd
        simp only
        by_cases hr : r ∈ ks
        · simp only [hr, ↓reduceIte] at hs; omega
        · simp only [hr, ↓reduceIte] at hs; omega
      · simp only [Core.deposit, upd_same]; have := hg.2.1; omega
      · intro k hk; simp only [upd_ne _ _ hk]
  · cases h

theorem insTopup_spec (w w' : World) (u cls x : Nat) (hI : WInv w)
    (h : insTopup w u cls x = some w') :
    ∃ minted, unitsForTopup x w.rv.U (w.core.I + w.rv.rs.b) = some minted ∧ cls ≤ 1 ∧
      u = w.rv.clsOwner cls ∧
      WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.insIn w.rv.mktId x ∧
      w'.rv = { w.rv with U := w.rv.U + minted, uCls := upd w.rv.uCls cls (w.rv.uCls cls + minted) } ∧
      w'.rcptShares = w.rcptShares ∧ w'.rcptOwner = w.rcptOwner := by
  unfold insTopup at h
  split at h
  · rename_i hg
    split at h
    · cases h
    · rename_i minted hmint
      split at h
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨hC, hO, hR, hU⟩ := hI
        refine ⟨minted, hmint, hg.1, hg.2.1, ⟨core_insIn_inv _ _ _ hC, hO, hR, ?_⟩, ⟨?_, ?_⟩,
          rfl, rfl, rfl, rfl⟩
        · simp only
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg.1 with h0 | h1
          · subst h0; rw [upd_same, upd_ne _ _ (by decide)]; omega
          · subst h1; rw [upd_same, upd_ne _ _ (by decide)]; omega
        · simp only [Core.insIn, upd_same]; have := hg.2.2.1; omega
        · intro k hk; simp only [upd_ne _ _ hk]
      · cases h
  · cases h

theorem insWithdraw_spec (w w' : World) (u cls a : Nat) (hI : WInv w)
    (h : insWithdraw w u cls a = some w') :
    ∃ b, unitsToBurn a w.rv.U w.core.I = some b ∧ b ≤ w.rv.uCls cls ∧ cls ≤ 1 ∧
      u = w.rv.clsOwner cls ∧
      WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.insOut w.rv.mktId a ∧
      w'.rv = { w.rv with U := w.rv.U - b, uCls := upd w.rv.uCls cls (w.rv.uCls cls - b) } ∧
      w'.rcptShares = w.rcptShares ∧ w'.rcptOwner = w.rcptOwner := by
  unfold insWithdraw at h
  split at h
  · rename_i hg
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i hb2
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hC, hO, hR, hU⟩ := hI
        have hsp := unitsToBurn_spec _ _ _ _ hb
        refine ⟨b, hb, hb2.1, hg.1, hg.2, ⟨core_insOut_inv _ _ _ hC hsp.2.2.1, hO, hR, ?_⟩,
          ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
        · simp only
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg.1 with h0 | h1
          · subst h0; rw [upd_same, upd_ne _ _ (by decide)]; have := hb2.1; omega
          · subst h1; rw [upd_same, upd_ne _ _ (by decide)]; have := hb2.1; omega
        · have hT : a ≤ w.core.T := by have := hC.1; have := hC.2; have := hsp.2.2.1; omega
          simp only [Core.insOut, upd_same]; omega
        · intro k hk; simp only [upd_ne _ _ hk]
      · cases h
  · cases h

theorem seniorRedeem_spec (w w' : World) (u r sh : Nat) (hI : WInv w)
    (h : seniorRedeem w u r sh = some w') :
    WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.withdraw (w.payout sh) ∧
      w'.tok u = w.tok u + w.payout sh ∧ w'.rv.U = w.rv.U ∧ w'.rv.uCls = w.rv.uCls ∧
      w'.rv.rs.b = w.rv.rs.b ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold seniorRedeem at h
  split at h
  · rename_i hg
    obtain ⟨_, _, hsh, hpay⟩ := hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hO, hR, hU⟩ := hI
    have hpc : w.payout sh ≤ w.core.cVault := by unfold World.free at hpay; omega
    have hown : w.rcptShares r ≤ w.rv.owned := rcpt_le_owned w ⟨hC, hO, hR, hU⟩ r
    refine ⟨⟨core_withdraw_inv _ _ hC hpc, ?_, ?_, hU⟩, ⟨?_, ?_⟩, rfl, upd_same _ _ _, rfl, rfl, rfl,
      fun k hk => ⟨upd_ne _ _ hk, rfl⟩⟩
    · simp only; omega
    · intro ks hnd
      have hs := sum_upd w.rcptShares r (w.rcptShares r - sh) ks hnd
      simp only
      by_cases hr : r ∈ ks
      · have hk := hR ks hnd
        simp only [hr, ↓reduceIte] at hs; omega
      · have hk := hR (r :: ks) (List.nodup_cons.mpr ⟨hr, hnd⟩)
        simp only [hr, ↓reduceIte, List.map_cons, List.sum_cons] at hs hk; omega
    · have hT : w.payout sh ≤ w.core.T := by have := hC.1; have := hC.2; omega
      simp only [Core.withdraw, upd_same]; omega
    · intro k hk; simp only [upd_ne _ _ hk]
  · cases h

theorem juniorWithdraw_spec (w w' : World) (u a : Nat) (hI : WInv w)
    (h : juniorWithdraw w u a = some w') :
    WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.withdraw a ∧ w'.rv.U = w.rv.U ∧
      w'.rv.uCls = w.rv.uCls ∧ w'.rv.rs.b = w.rv.rs.b ∧
      w'.rcptShares = w.rcptShares ∧ w'.rcptOwner = w.rcptOwner := by
  unfold juniorWithdraw at h
  split at h
  · rename_i hg
    obtain ⟨_, _, hfree⟩ := hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hO, hR, hU⟩ := hI
    have ha : a ≤ w.core.cVault := by unfold World.free at hfree; omega
    refine ⟨⟨core_withdraw_inv _ _ hC ha, hO, hR, hU⟩, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hT : a ≤ w.core.T := by have := hC.1; have := hC.2; omega
      simp only [Core.withdraw, upd_same]; omega
    · intro k hk; simp only [upd_ne _ _ hk]
  · cases h

/-- **D1 `d1_conservation_tie`**: every M4 handler preserves the satellite invariant (which
contains Toly's `C + I + R + S + F = V ∧ V ≤ T_actual`, NOT `V == SPL`); value moves only between
the signer's token account and `T_actual`, 1:1. -/
theorem d1_conservation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    WInv w' ∧ w'.core.Inv ∧ TokFlow w w' op.signer := by
  cases op with
  | rescue u r tr x =>
    obtain ⟨_, _, _, _, h1, h2, _⟩ := rescue_spec w w' u r tr x hI h; exact ⟨h1, h1.1, h2⟩
  | insTopup u cls x =>
    obtain ⟨_, _, _, _, h1, h2, _⟩ := insTopup_spec w w' u cls x hI h; exact ⟨h1, h1.1, h2⟩
  | insWithdraw u cls a =>
    obtain ⟨_, _, _, _, _, h1, h2, _⟩ := insWithdraw_spec w w' u cls a hI h; exact ⟨h1, h1.1, h2⟩
  | seniorRedeem u r sh =>
    obtain ⟨h1, h2, _⟩ := seniorRedeem_spec w w' u r sh hI h; exact ⟨h1, h1.1, h2⟩
  | juniorWithdraw u a =>
    obtain ⟨h1, h2, _⟩ := juniorWithdraw_spec w w' u a hI h; exact ⟨h1, h1.1, h2⟩

/-- D1 trace form: any finite sequence of M4 handlers preserves the invariant. -/
theorem d1_conservation_trace (ops : List Op) :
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
      exact ih w1 w' (d1_conservation_tie w w1 o hI hs).1 h

/-! ===========================================================================
    SECTION 4: D2 footprint / isolation, D3 insurance entitlement
    =========================================================================== -/

/-- Everything a VAULT-capital handler (rescue, redeem, junior) must leave alone in the core. -/
def CoreFrame (c c' : Core) : Prop :=
  c'.cOthers = c.cOthers ∧ c'.I = c.I ∧ c'.R = c.R ∧ c'.S = c.S ∧ c'.F = c.F ∧
  c'.pfl = c.pfl ∧ c'.insMkt = c.insMkt ∧ c'.mkt = c.mkt

/-- Everything an INSURANCE handler must leave alone: all portfolios incl. the vault's, `R`,
`S`, `F`, every market digest and every OTHER market's insurance. -/
def InsFrame (mk : Nat) (c c' : Core) : Prop :=
  c'.cVault = c.cVault ∧ c'.cOthers = c.cOthers ∧ c'.R = c.R ∧ c'.S = c.S ∧ c'.F = c.F ∧
  c'.pfl = c.pfl ∧ c'.mkt = c.mkt ∧ ∀ k, k ≠ mk → c'.insMkt k = c.insMkt k

theorem deposit_frame (c : Core) (a : Nat) : CoreFrame c (c.deposit a) := by
  simp [CoreFrame, Core.deposit]
theorem withdraw_frame (c : Core) (a : Nat) : CoreFrame c (c.withdraw a) := by
  simp [CoreFrame, Core.withdraw]
theorem insIn_frame (c : Core) (mk a : Nat) : InsFrame mk c (c.insIn mk a) := by
  simp only [InsFrame, Core.insIn, true_and]; exact fun k hk => upd_ne _ _ hk
theorem insOut_frame (c : Core) (mk a : Nat) : InsFrame mk c (c.insOut mk a) := by
  simp only [InsFrame, Core.insOut, true_and]; exact fun k hk => upd_ne _ _ hk

/-- **D2 `d2_rescue_footprint`**: a rescue writes ONLY {`cVault`, `V`, `T`} in the core, the vault
rescue books (`nav`, `c`, `S`, `owned`), the ONE named receipt and the rescuer's token account.
`I`, `R`, `S`, `F`, every other portfolio, every market + its insurance, the unit books, the
backstop receivable, the LP-equity reading and every other receipt / token account are frame. -/
theorem d2_rescue_footprint (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') :
    CoreFrame w.core w'.core ∧ (∀ k, k ≠ u → w'.tok k = w.tok k) ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) ∧
      w'.rv.U = w.rv.U ∧ w'.rv.uCls = w.rv.uCls ∧ w'.rv.clsOwner = w.rv.clsOwner ∧
      w'.rv.creator = w.rv.creator ∧ w'.rv.lockedIm = w.rv.lockedIm ∧ w'.rv.mktId = w.rv.mktId ∧
      w'.rv.rs.b = w.rv.rs.b ∧ w'.rv.rs.e = w.rv.rs.e ∧ w'.rv.rs.neg = w.rv.rs.neg ∧
      w'.rv.rs.nav = w.rv.rs.nav + x ∧ w'.core.cVault = w.core.cVault + x := by
  obtain ⟨m, dC, hst, _, _, ⟨_, htok⟩, hcore, hrv, _, _, hrc⟩ := rescue_spec w w' u r tr x hI h
  have hb := rescue_leaves_backstop _ _ _ _ _ hst
  rw [hcore]
  refine ⟨deposit_frame _ _, htok, hrc, ?_, ?_, ?_, ?_, ?_, ?_, hb.1, hb.2.1, hb.2.2.1,
    hb.2.2.2.1, rfl⟩ <;> rw [hrv]

/-- **D2 `d2_isolation_tie`** (all handlers): vault-capital handlers satisfy `CoreFrame`;
insurance handlers satisfy `InsFrame` (only `I`, `V`, `T` and THIS market's insurance move);
every handler leaves every non-signer token account unchanged. -/
theorem d2_isolation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
    (match op with
     | .insTopup .. | .insWithdraw .. => InsFrame w.rv.mktId w.core w'.core
     | _ => CoreFrame w.core w'.core) := by
  refine ⟨(d1_conservation_tie w w' op hI h).2.2.2, ?_⟩
  cases op with
  | rescue u r tr x => exact (d2_rescue_footprint w w' u r tr x hI h).1
  | insTopup u cls x =>
    obtain ⟨_, _, _, _, _, _, hc, _⟩ := insTopup_spec w w' u cls x hI h; rw [hc]; exact insIn_frame _ _ _
  | insWithdraw u cls a =>
    obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := insWithdraw_spec w w' u cls a hI h
    rw [hc]; exact insOut_frame _ _ _
  | seniorRedeem u r sh =>
    obtain ⟨_, _, hc, _⟩ := seniorRedeem_spec w w' u r sh hI h; rw [hc]; exact withdraw_frame _ _
  | juniorWithdraw u a =>
    obtain ⟨_, _, hc, _⟩ := juniorWithdraw_spec w w' u a hI h; rw [hc]; exact withdraw_frame _ _

/-- **D3 `d3_rescue_insurance_untouched`**: a rescue never changes `I`, any market's insurance,
`U`, any class's units or the backstop receivable; hence every unit holding's entitlement
`unitsValue` is unchanged (I never drops). -/
theorem d3_rescue_insurance_untouched (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') :
    w'.core.I = w.core.I ∧ w'.core.insMkt = w.core.insMkt ∧ w'.rv.U = w.rv.U ∧
      w'.rv.uCls = w.rv.uCls ∧ w'.rv.rs.b = w.rv.rs.b ∧
      ∀ k, unitsValue (w'.rv.uCls k) w'.rv.U w'.core.I = unitsValue (w.rv.uCls k) w.rv.U w.core.I := by
  have hf := d2_rescue_footprint w w' u r tr x hI h
  refine ⟨hf.1.2.1, hf.1.2.2.2.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro k; rw [hf.1.2.1, hf.2.2.2.1, hf.2.2.2.2.1]

/-- Floored value comparison across a ratio change: `I*U' ≤ I'*U`, `U' > 0` ⇒
`k*I/U ≤ k*I'/U'`. -/
theorem value_mono (k I U I' U' : Nat) (hU : 0 < U) (hU' : 0 < U') (h : I * U' ≤ I' * U) :
    k * I / U ≤ k * I' / U' := by
  rw [Nat.le_div_iff_mul_le hU']
  have h1 : k * I / U * U ≤ k * I := floor_mul_le _ _
  have h2 : k * I / U * U' * U ≤ k * I' * U := by
    calc k * I / U * U' * U = k * I / U * U * U' := by
          rw [Nat.mul_assoc, Nat.mul_comm U' U, ← Nat.mul_assoc]
      _ ≤ k * I * U' := Nat.mul_le_mul_right _ h1
      _ = k * (I * U') := Nat.mul_assoc _ _ _
      _ ≤ k * (I' * U) := Nat.mul_le_mul_left _ h
      _ = k * I' * U := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right h2 hU

/-- Entitlement of class `k`, as a plain number (`unitsValue` on its `some` path; `0` if `U = 0`). -/
def World.ent (w : World) (k : Nat) : Nat :=
  if w.rv.U = 0 then 0 else w.rv.uCls k * w.core.I / w.rv.U

theorem ent_eq_unitsValue (w : World) (hI : WInv w) (k : Nat) (hk : k ≤ 1) :
    unitsValue (w.rv.uCls k) w.rv.U w.core.I = some (w.ent k) := by
  have hU := hI.2.2.2
  unfold unitsValue World.ent
  by_cases h0 : w.rv.U = 0
  · simp [h0]
  · have : ¬ w.rv.U < w.rv.uCls k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h | h <;> subst h <;> omega
    simp [h0, this]

/-- **D3 `d3_ins_withdraw_nonparticipant`**: an insurance withdrawal of `a` burning `b` units is
fully backed (`a*U ≤ b*I`: the withdrawer never takes more than its burned units are worth) and
never lowers the entitlement of the OTHER class (whose units are untouched). -/
theorem d3_ins_withdraw_nonparticipant (w w' : World) (u cls a : Nat) (hI : WInv w)
    (h : insWithdraw w u cls a = some w') (k : Nat) (hk : k ≤ 1) (hkc : k ≠ cls) :
    (∃ b, unitsToBurn a w.rv.U w.core.I = some b ∧ a * w.rv.U ≤ b * w.core.I) ∧
      w'.rv.uCls k = w.rv.uCls k ∧ w.ent k ≤ w'.ent k := by
  obtain ⟨b, hb, _, _, _, hI', _, hc, hrv, _⟩ := insWithdraw_spec w w' u cls a hI h
  have hsp := unitsToBurn_spec _ _ _ _ hb
  have ⟨hnd, _, _⟩ := burn_no_dilution _ _ _ _ hb
  have hk' : w'.rv.uCls k = w.rv.uCls k := by rw [hrv]; exact upd_ne _ _ hkc
  refine ⟨⟨b, hb, hsp.2.2.2.2.1⟩, hk', ?_⟩
  unfold World.ent
  rw [hk', hc, hrv]
  simp only [Core.insOut]
  have hU0 : w.rv.U ≠ 0 := by omega
  simp only [hU0, ite_false]
  by_cases hU' : w.rv.U - b = 0
  · -- the other class must hold 0 units then
    have hU := hI.2.2.2
    have hU2 := hI'.2.2.2
    rw [hrv] at hU2; simp only at hU2
    have hz : w.rv.uCls k = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
      · subst h0
        have : cls = 1 := by omega
        subst this; rw [upd_same, upd_ne _ _ (by decide)] at hU2; omega
      · subst h1
        have : cls = 0 := by omega
        subst this; rw [upd_same, upd_ne _ _ (by decide)] at hU2; omega
    simp [hz]
  · simp only [hU', ite_false]
    exact value_mono _ _ _ _ _ (by omega) (by omega) hnd

/-- **D3 `d3_ins_topup_nonparticipant`**: a top-up never lowers the other class's entitlement
(at the free reading `I`, with units priced at the mint reading `I + backstop ≥ I`). -/
theorem d3_ins_topup_nonparticipant (w w' : World) (u cls x : Nat) (hI : WInv w)
    (h : insTopup w u cls x = some w') (k : Nat) (_hk : k ≤ 1) (hkc : k ≠ cls) :
    w'.rv.uCls k = w.rv.uCls k ∧ w.ent k ≤ w'.ent k := by
  obtain ⟨minted, hmint, _, _, _, _, hc, hrv, _⟩ := insTopup_spec w w' u cls x hI h
  have hk' : w'.rv.uCls k = w.rv.uCls k := by rw [hrv]; exact upd_ne _ _ hkc
  refine ⟨hk', ?_⟩
  unfold World.ent
  rw [hk', hc, hrv]
  simp only [Core.insIn]
  by_cases hU0 : w.rv.U = 0
  · simp [hU0]
  · have hU' : w.rv.U + minted ≠ 0 := by omega
    simp only [hU0, hU', ite_false]
    -- minted * I ≤ x * U  (floor at the mint reading Imint = I + b ≥ I)
    unfold unitsForTopup at hmint
    simp only [hU0, ite_false] at hmint
    by_cases hIm : w.core.I + w.rv.rs.b = 0
    · simp [hIm] at hmint
    · simp only [hIm, ite_false, Option.some.injEq] at hmint
      have hfl := floor_mul_le (x * w.rv.U) (w.core.I + w.rv.rs.b)
      rw [hmint] at hfl
      have hmI : minted * w.core.I ≤ x * w.rv.U := by
        have : minted * w.core.I ≤ minted * (w.core.I + w.rv.rs.b) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      apply value_mono _ _ _ _ _ (by omega) (by omega)
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w.core.I minted]; omega

/-! ===========================================================================
    SECTION 5: D4 can_always_withdraw tie, D5 zero-key
    =========================================================================== -/

/-- **D4 `d4_rescue_adds_no_gate`**: in ANY state (in particular right after a rescue) a receipt
owner's redemption of `0 < sh ≤ receipt shares` is refused ONLY by core liquidity
(`payout ≤ free`, the condition Thm 4a also needs). Rescue shares are ordinary senior shares:
there is no rescue-specific lockup, impairment gate or key. -/
theorem d4_redeem_gate (w : World) (u r sh : Nat) :
    (∃ w', seniorRedeem w u r sh = some w') ↔
      (w.rcptOwner r = u ∧ 0 < sh ∧ sh ≤ w.rcptShares r ∧ w.payout sh ≤ w.free) := by
  unfold seniorRedeem
  constructor
  · intro ⟨w', h⟩; split at h
    · assumption
    · cases h
  · intro hg; simp only [hg, and_self, ite_true]; exact ⟨_, rfl⟩

/-- **D4 `d4_rescue_never_lowers_exit`**: after a rescue, (a) free capital never falls (and grows
by exactly `x` when the locked IM is covered),
(b) every incumbent receipt keeps its shares and owner, (c) the per-`sh` payout of every
incumbent does not fall (L5), (d) the rescuer's receipt is redeemable by the rescuer under the
same rule. -/
theorem d4_rescue_never_lowers_exit (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') :
    w.free ≤ w'.free ∧ (w.rv.lockedIm ≤ w.core.cVault → w'.free = w.free + x) ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) ∧
      (∀ sh, w.payout sh ≤ sh * w'.rv.rs.readings.2 / w'.rv.rs.S) ∧
      w'.rcptOwner r = u := by
  obtain ⟨m, dC, hst, _, _, _, hcore, hrv, _, hown, hrc⟩ := rescue_spec w w' u r tr x hI h
  have hlock : w'.rv.lockedIm = w.rv.lockedIm := by rw [hrv]
  have hS := (rescue_leaves_backstop _ _ _ _ _ hst).2.2.2.2.2
  refine ⟨?_, ?_, hrc, ?_, hown⟩
  · unfold World.free; rw [hcore, hlock]; simp only [Core.deposit]; omega
  · intro hl; unfold World.free; rw [hcore, hlock]; simp only [Core.deposit]; omega
  · intro sh
    unfold World.payout
    rw [hS]
    exact incumbent_redemption_not_lowered _ _ _ _ _ sh hst


/-- On an admitted reading the capped value equals the uncapped one (`v = V_raw`): the cap
(`C` or the pricing claim `C_p`) never binds while impaired. -/
theorem admitted_v_eq_raw (st : RS) (hvc : st.readings.2 < st.c) :
    st.readings.2 = st.readings.1 := by
  obtain ⟨c, nav, e, neg, b, S⟩ := st
  simp only [RS.readings, boundReadings, netOfBackstop, pricingClaim] at hvc ⊢
  cases neg <;> simp at hvc ⊢ <;> omega

/-- A rescue of `x` raises the capped reading by at most `x`. -/
theorem rescue_reading_rise_le (st st' : RS) (x m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) : st'.readings.2 ≤ st.readings.2 + x := by
  have ⟨hadm, _, _, _, hst'⟩ := rescueStep_spec st x st' m dC h
  have ⟨_, _, hvc, _⟩ := admitted_v_pos _ _ _ _ hadm
  have heq := admitted_v_eq_raw st hvc
  subst hst'
  obtain ⟨c, nav, e, neg, b, S⟩ := st
  simp only [RS.readings, boundReadings, netOfBackstop, pricingClaim] at heq ⊢
  cases neg <;> simp at heq ⊢ <;> omega

/-- **D4 `d4_rescue_keeps_exit`** (STRENGTHENING): every incumbent redemption that was allowed
before a rescue with at least a 1-atom liquidity margin is still allowed after it (and pays at
least as much). Proof: the reading rises by at most `x`, so the payout rises by at most `x + 1`
(floor dust) while free capital rises by exactly `x`. -/
theorem d4_rescue_keeps_exit (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') (u' r' sh : Nat) (hr : r' ≠ r)
    (hlock : w.rv.lockedIm ≤ w.core.cVault)
    (hok : w.rcptOwner r' = u' ∧ 0 < sh ∧ sh ≤ w.rcptShares r' ∧ w.payout sh + 1 ≤ w.free) :
    (∃ w'', seniorRedeem w' u' r' sh = some w'') ∧ w.payout sh ≤ w'.payout sh := by
  obtain ⟨m, dC, hst, _, hW', _, _, _, _, _, _⟩ := rescue_spec w w' u r tr x hI h
  have hex := d4_rescue_never_lowers_exit w w' u r tr x hI h
  have hfree := hex.2.1 hlock
  have ⟨hsh', hown'⟩ := hex.2.2.1 r' hr
  have hpay := hex.2.2.2.1 sh
  have hS' := (rescue_leaves_backstop _ _ _ _ _ hst).2.2.2.2.2
  have hadm := (rescueStep_spec _ _ _ _ _ hst).1
  have ⟨_, _, _, hS⟩ := admitted_v_pos _ _ _ _ hadm
  have hshS : sh ≤ w.rv.rs.S := by
    have := rcpt_le_owned w hI r'; have := hI.2.1; omega
  -- payout' ≤ payout + x + 1
  have hrise := rescue_reading_rise_le _ _ _ _ _ hst
  have hSm : 0 < w.rv.rs.S + m := by omega
  have hp' : w'.payout sh ≤ w.payout sh + x + 1 := by
    unfold World.payout
    rw [hS']
    have e1 : sh * w'.rv.rs.readings.2 / (w.rv.rs.S + m) ≤
        sh * (w.rv.rs.readings.2 + x) / (w.rv.rs.S + m) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hrise)
    have ⟨_, e2⟩ := floor_add_split (sh * w.rv.rs.readings.2) (sh * x) (w.rv.rs.S + m) hSm
    rw [← Nat.mul_add] at e2
    have e3 : sh * w.rv.rs.readings.2 / (w.rv.rs.S + m) ≤ sh * w.rv.rs.readings.2 / w.rv.rs.S :=
      Nat.div_le_div_left (by omega) hS
    have e4 : sh * x / (w.rv.rs.S + m) ≤ x := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right x (show sh ≤ w.rv.rs.S + m by omega)
    omega
  refine ⟨(d4_redeem_gate w' u' r' sh).mpr ⟨by rw [hown']; exact hok.1, hok.2.1,
    by rw [hsh']; exact hok.2.2.1, by omega⟩, ?_⟩
  rw [hS'] at hpay
  unfold World.payout; rw [hS']; exact hpay

/-- **D4 `d4_junior_no_new_refusal`**: whenever a rescue is admitted, the junior withdrawal was
ALREADY refused before it (impaired ⇒ junior gate closed, M1 C1), so a rescue never refuses a
junior withdrawal that was allowed. -/
theorem d4_junior_no_new_refusal (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') : ∀ u' a, juniorWithdraw w u' a = none := by
  obtain ⟨m, dC, hst, _⟩ := rescue_spec w w' u r tr x hI h
  have hadm := (rescueStep_spec _ _ _ _ _ hst).1
  have ⟨_, _, hvc, _⟩ := admitted_v_pos _ _ _ _ hadm
  intro u' a
  unfold juniorWithdraw
  have : ¬ (u' = w.rv.creator ∧ w.rv.rs.c ≤ w.rv.rs.readings.2 ∧ a ≤ w.free) := by omega
  simp [this]

/-- **D5 `d5_zero_key`**: the rescue's effect on the core and on the vault books is a function
of `(w, x)` only — independent of the signer and the receipt (permissionless; no admin field
exists in `RV`); a bond-tranche rescue (`tr ≠ 0`) is refused. -/
theorem d5_zero_key (w w₁ w₂ : World) (u₁ r₁ u₂ r₂ x : Nat) (hI : WInv w)
    (h₁ : rescue w u₁ r₁ 0 x = some w₁) (h₂ : rescue w u₂ r₂ 0 x = some w₂) :
    w₁.core = w₂.core ∧ w₁.rv = w₂.rv := by
  obtain ⟨m₁, d₁, hs₁, _, _, _, hc₁, hrv₁, _⟩ := rescue_spec w w₁ u₁ r₁ 0 x hI h₁
  obtain ⟨m₂, d₂, hs₂, _, _, _, hc₂, hrv₂, _⟩ := rescue_spec w w₂ u₂ r₂ 0 x hI h₂
  rw [hs₁] at hs₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hs₂
  obtain ⟨hrs, hm, _⟩ := hs₂
  refine ⟨hc₁.trans hc₂.symm, ?_⟩
  rw [hrv₁, hrv₂, hrs, hm]

theorem d5_bond_rescue_refused (w : World) (u r tr x : Nat) (htr : tr ≠ 0) :
    rescue w u r tr x = none := by
  unfold rescue; simp [htr]

/-! ===========================================================================
    SECTION 6: non-vacuity (a concrete invariant world where every handler fires)
    =========================================================================== -/

/-- Rust-test world: vault at `v = 620e6 < C = 1e9`, `S = 1e9` shares all held by receipt 7
(owner 7); insurance `I = 500e6`, units `U = 500e6` split 300e6 stake (owner 1) / 200e6 creator
(owner 2); rescuer 9 holds `400e6` tokens. -/
def w0 : World where
  core := { cVault := 620_000_000, cOthers := 0, I := 500_000_000, R := 0, S := 0, F := 0,
            V := 1_120_000_000, T := 1_120_000_000, pfl := fun _ => 0, insMkt := fun _ => 0,
            mkt := fun _ => 0 }
  rv := { rs := rustSt, owned := 1_000_000_000, lockedIm := 0, U := 500_000_000,
          uCls := fun k => if k = 0 then 300_000_000 else if k = 1 then 200_000_000 else 0,
          clsOwner := fun k => k + 1, creator := 2, mktId := 0 }
  tok := fun k => if k = 9 then 400_000_000 else if k = 1 then 50_000_000 else 0
  rcptOwner := fun k => k
  rcptShares := fun k => if k = 7 then 1_000_000_000 else 0

theorem sum_le_single (f : Key → Nat) (r : Key) (hf : ∀ k, k ≠ r → f k = 0) (ks : List Key)
    (hnd : ks.Nodup) : (ks.map f).sum ≤ f r := by
  have hs := sum_upd f r 0 ks hnd
  have hz : (ks.map (upd f r 0)).sum = 0 := by
    have : ∀ k, upd f r 0 k = 0 := by
      intro k; by_cases hk : k = r
      · subst hk; exact upd_same _ _ _
      · rw [upd_ne _ _ hk]; exact hf k hk
    clear hs hnd
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons, List.sum_cons, this k, ih]
  rw [hz] at hs
  by_cases hr : r ∈ ks <;> simp only [hr, ite_true, ite_false] at hs <;> omega

theorem w0_inv : WInv w0 := by
  refine ⟨⟨by decide, by decide⟩, by decide, ?_, by decide⟩
  intro ks hnd
  have := sum_le_single w0.rcptShares 7 (fun k hk => by simp [w0, hk]) ks hnd
  simpa [w0] using this

theorem w0_rescue : ∃ w', rescue w0 9 9 0 310_000_000 = some w' := ⟨_, rfl⟩
theorem w0_topup : ∃ w', insTopup w0 1 0 10_000_000 = some w' := ⟨_, rfl⟩
theorem w0_withdraw : ∃ w', insWithdraw w0 1 0 10_000_000 = some w' := ⟨_, rfl⟩
theorem w0_redeem : ∃ w', seniorRedeem w0 7 7 1_000 = some w' := ⟨_, rfl⟩

-- every D theorem's hypotheses are met on `w0`
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ WInv w' ∧
    CoreFrame w0.core w'.core ∧ w'.core.I = w0.core.I := by
  obtain ⟨w', h⟩ := w0_rescue
  obtain ⟨_, _, _, _, hW, _⟩ := rescue_spec _ _ _ _ _ _ w0_inv h
  exact ⟨w', h, hW,
    (d2_rescue_footprint _ _ _ _ _ _ w0_inv h).1, (d3_rescue_insurance_untouched _ _ _ _ _ _ w0_inv h).1⟩
example : ∃ w', insWithdraw w0 1 0 10_000_000 = some w' ∧ w0.ent 1 ≤ w'.ent 1 := by
  obtain ⟨w', h⟩ := w0_withdraw
  exact ⟨w', h, (d3_ins_withdraw_nonparticipant _ _ _ _ _ w0_inv h 1 (by decide) (by decide)).2.2⟩
example : ∃ w', insTopup w0 1 0 10_000_000 = some w' ∧ w0.ent 1 ≤ w'.ent 1 := by
  obtain ⟨w', h⟩ := w0_topup
  exact ⟨w', h, (d3_ins_topup_nonparticipant _ _ _ _ _ w0_inv h 1 (by decide) (by decide)).2⟩
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ ∀ u a, juniorWithdraw w0 u a = none := by
  obtain ⟨w', h⟩ := w0_rescue
  exact ⟨w', h, d4_junior_no_new_refusal _ _ _ _ _ _ w0_inv h⟩
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ w'.free = w0.free + 310_000_000 := by
  obtain ⟨w', h⟩ := w0_rescue
  exact ⟨w', h, (d4_rescue_never_lowers_exit _ _ _ _ _ _ w0_inv h).2.1 (by decide)⟩
example : ∃ w₁ w₂, rescue w0 9 9 0 310_000_000 = some w₁ ∧ rescue w0 9 8 0 310_000_000 = some w₂ ∧
    w₁.core = w₂.core ∧ w₁.rv = w₂.rv := by
  obtain ⟨w₁, h₁⟩ := w0_rescue
  obtain ⟨w₂, h₂⟩ : ∃ w', rescue w0 9 8 0 310_000_000 = some w' := ⟨_, rfl⟩
  exact ⟨w₁, w₂, h₁, h₂, d5_zero_key _ _ _ _ _ _ _ _ w0_inv h₁ h₂⟩
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ ∃ w'', seniorRedeem w' 7 7 1_000 = some w'' := by
  obtain ⟨w', h⟩ := w0_rescue
  exact ⟨w', h, (d4_rescue_keeps_exit _ _ _ _ _ _ w0_inv h 7 7 1_000 (by decide) (by decide)
    ⟨rfl, by decide, by decide, by decide⟩).1⟩
example : (∃ w', seniorRedeem w0 7 7 1_000 = some w') :=
  (d4_redeem_gate w0 7 7 1_000).mpr ⟨rfl, by decide, by decide, by decide⟩
example : ∃ w', runOps w0 [.rescue 9 9 0 310_000_000, .insTopup 1 0 10_000_000] = some w' ∧
    WInv w' ∧ w'.core.Inv := by
  obtain ⟨w', h⟩ : ∃ w', runOps w0 [.rescue 9 9 0 310_000_000, .insTopup 1 0 10_000_000] = some w' :=
    ⟨_, rfl⟩
  exact ⟨w', h, d1_conservation_trace _ _ _ w0_inv h⟩

end Percolator.RescueVault
