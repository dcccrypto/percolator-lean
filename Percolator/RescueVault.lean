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
    * `Core`: Toly's 5 buckets in his form `C + I + R + S + F = V ∧ V ≤ T_actual`, with `C`
      (`Core.C`) split into the vault-LP portfolio's capital `cVault`, every other portfolio
      `cOthers`, and the vault-owned counterparty-backing principal of the vault's OWN backing
      domain `potOwn` and of its SIBLING domain `potSib` (the V2.2 "pots"), plus frame witnesses
      `pfl` (per-portfolio), `insMkt` (per-market insurance), `mkt` (per-market digest), `bkDom`
      (per-backing-domain bucket). The satellite reaches the core ONLY through `potIn`/`potOut`
      on its OWN pot (Rust `rescue_pot_deposit`: `header.vault += x`,
      `add_fresh_counterparty_backing(domain, x·BOUND_SCALE)`, own-ledger principal `+= x`; and
      the tag-77 senior payout), `withdraw` on the vault-LP portfolio (junior), and
      `insIn`/`insOut` on THIS market's insurance. (Review fix 2: earlier drafts booked the
      rescue as `DepositCollateral` into the vault-LP portfolio; that was wrong vs the Rust.)
    * `RV`: the vault's bound rescue state `rs : RescueMath.RS` (senior claim, NAV reading, LP
      equity, backstop receivable, senior shares), receipt-owned shares `owned`, core IM locked by
      open legs `lockedIm`, insurance-unit books `U`, per-class units `uCls` (0 = stake,
      1 = creator), per-class owner keys, the junior owner `creator`, and this market id `mk`.
      NO admin / strategist field.
    * Receipts `rcptOwner`/`rcptShares`; user SPL balances `tok`.
  Handlers: `rescue` (tag 112 bound path AFTER `vault_lp_draw_then_book`, via
  `RescueMath.rescueStep`), `tag112 db` (= `db` (draw/book, a parameter constrained by
  `DrawFrame`) then `rescue`), `insTopup` / `insWithdraw` (item-6 unit hooks), `seniorRedeem`
  (tag 77 abstracted to M1's rule, paid out of the own pot at the WORSE / exit reading),
  `juniorWithdraw` (impaired arm of the M1 C1 gate, out of the vault-LP portfolio).

  SCOPE (review fix 4): Part D models ONLY the BOUND rescue path. The handler's NON-bound path
  (no claim `dC`, `v` = E3 exit NAV, loss-current preconditions) is OUT of D scope; the only
  non-bound facts proved are P7 / P7w (`nonbound_entry_reading_dilution`) and L1
  (`rescue_value_no_dilution`, which holds for any reading) in `Percolator.RescueMath`.

  Headline theorems (D1–D5 of the draft):
    D1 `d1_conservation_tie`, `d1_conservation_trace` — every handler preserves
       `C+I+R+S+F = V ∧ V ≤ T_actual` and the satellite invariants; value only moves between the
       signer's token account and `T_actual` 1:1 (`tok' u + T' = tok u + T`).
    D1' `d1_tag112_conservation` — the same for the composed tag 112 (draw/book ; rescue).
    D2 `d2_rescue_footprint`, `d2_isolation_tie`, `d2_tag112_footprint` — a rescue writes ONLY
       the own pot `potOwn`, its own backing-domain bucket, `V`, `T`, the vault-LP state's senior
       claim, the registry share count, the NAV reading, `owned`, ONE receipt (rescuer LP ATA)
       and the rescuer's token account; the vault-LP portfolio `cVault`, the sibling pot, every
       other backing domain, `I`, `R`, `S`, `F`, `cOthers`, `pfl`, `insMkt`, `mkt`, the unit
       books and the backstop are frame. Tag 112's footprint = footprint(draw/book) ∪ that.
    D3 `d3_rescue_insurance_untouched`, `d3_ins_withdraw_nonparticipant`,
       `d3_ins_topup_nonparticipant` — a rescue never changes `I`, `U`, any class's units or the
       backstop, so every unit holder's entitlement is unchanged; an insurance withdrawal is fully
       backed (`a*U ≤ b*I`) and never lowers a non-participant class's entitlement; a top-up never
       lowers it either (at the free reading AND the mint reading).
    D4 `d4_redeem_gate`, `d4_rescue_never_lowers_exit`, `d4_junior_no_new_refusal` —
       redemption after a rescue is refused only by pot liquidity (same rule as before; rescue
       shares are ordinary senior shares); free pot principal only grows; no incumbent's payout
       falls at the EXIT (worse) reading (L5w) nor at the rescue reading (L5);
       `d4_rescue_keeps_exit`: every incumbent tag-77 redemption (exit reading) allowed before a
       rescue (with a 1-atom liquidity margin) is still allowed after it; the junior gate was
       already closed in the pre-state whenever a rescue is admitted.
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
  5. **Backing pots have no Toly counterpart.** Toly's core has no counterparty-backing domains;
     the port books the vault-owned pot principal inside Toly's `C` (it is principal owed to an
     identified depositor, the vault) as non-portfolio sub-accounts `potOwn`/`potSib`.
     Conservation is bucket-agnostic, so D1 holds for any single-bucket booking; only D2 names
     the bucket. *Alternative:* book the rescue as core `DepositCollateral` into the vault-LP
     portfolio (Toly-native, but not what V2.2 does).
  6. **draw/book is a parameter.** `vault_lp_draw_then_book` is not re-proved here; D1'/D2' for
     tag 112 hold for every draw/book meeting `DrawFrame` (the P3/M1 obligation); non-vacuity
     with the identity (`drawNone`) and a real draw (`drawMove`).
  4. **Abstractions.** `nav` (the combined NAV reading) and `potOwn` move together by `x` on a
     rescue but are not otherwise coupled (V2.2 NAV also counts the sibling pot / LP value).
     Senior redemption prices on the EXIT reading (worse LP equity `(ew, negw)`, assumed
     `≤` the rescue equity, `World.ExitWorse`) and pays from the own pot only (the sibling pot
     and the tag-77 lag/OI/crank-first gates are M1's concern, see M1 v3 G1–G4); the junior gate is modelled only by its impaired arm (M1 C1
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

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

/-- Abstract core books (Toly's 5 buckets; `T` = `T_actual`). -/
structure Core where
  cVault  : Nat
  cOthers : Nat
  potOwn  : Nat
  potSib  : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
  pfl    : Key → Nat
  insMkt : Nat → Nat
  mkt    : Nat → Nat
  bkDom  : Nat → Nat

/-- Toly's `C` bucket in this model: every portfolio's capital (the vault-LP portfolio `cVault`,
all others `cOthers`) PLUS the vault-owned counterparty-backing principal of this vault's own
backing domain (`potOwn`) and of its sibling domain (`potSib`) — the V2.2 "pots" (review fix 2). -/
def Core.C (c : Core) : Nat := c.cVault + c.cOthers + c.potOwn + c.potSib

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Core.Inv (c : Core) : Prop :=
  c.C + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

def Core.deposit (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault + a, V := c.V + a, T := c.T + a }
def Core.withdraw (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault - a, V := c.V - a, T := c.T - a }
/-- Rust `rescue_pot_deposit` (tag 112 phase 3, review fix 2): `header.vault += x`, fresh
vault-owned counterparty backing `x·BOUND_SCALE` in the vault's OWN backing domain `dom`, own
ledger principal `+= x`. NOT a `DepositCollateral` into the vault-LP portfolio. -/
def Core.potIn (c : Core) (dom a : Nat) : Core :=
  { c with potOwn := c.potOwn + a, V := c.V + a, T := c.T + a,
           bkDom := upd c.bkDom dom (c.bkDom dom + a) }
/-- Senior redemption out of the own pot (tag 77 pays from the pots). -/
def Core.potOut (c : Core) (dom a : Nat) : Core :=
  { c with potOwn := c.potOwn - a, V := c.V - a, T := c.T - a,
           bkDom := upd c.bkDom dom (c.bkDom dom - a) }
def Core.insIn (c : Core) (mk a : Nat) : Core :=
  { c with I := c.I + a, V := c.V + a, T := c.T + a, insMkt := upd c.insMkt mk (c.insMkt mk + a) }
def Core.insOut (c : Core) (mk a : Nat) : Core :=
  { c with I := c.I - a, V := c.V - a, T := c.T - a, insMkt := upd c.insMkt mk (c.insMkt mk - a) }

/-- Vault-owned rescue + insurance-unit books. NO admin / strategist field. -/
structure RV where
  rs       : RS
  owned    : Nat
  lockedIm : Nat
  potLocked : Nat
  ownDom   : Nat
  sibDom   : Nat
  ew       : Nat
  negw     : Bool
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

/-- Senior exit liquidity: the own pot's principal less its unavailable (liened/consumed) part
(`backing_unavailable_principal_atoms`). Seniors redeem from the pots (review fix 2). -/
def World.free (w : World) : Nat := w.core.potOwn - w.rv.potLocked
/-- Junior exit liquidity: vault-LP portfolio capital less IM locked by open legs. -/
def World.lpFree (w : World) : Nat := w.core.cVault - w.rv.lockedIm
/-- Tag-77 senior exit reading: the capped bound reading at the WORSE LP equity `(ew, negw)`
(`live_exit_senior_value_net_backstop`, review fix 3). -/
def World.vExit (w : World) : Nat := (w.rv.rs.readingsAt w.rv.ew w.rv.negw).2
/-- Senior payout for `sh` shares at the EXIT (worse) reading. -/
def World.payout (w : World) (sh : Nat) : Nat := sh * w.vExit / w.rv.rs.S
/-- Senior value of `sh` shares at the RESCUE (better) reading (what L4/L5 talk about). -/
def World.payoutR (w : World) (sh : Nat) : Nat := sh * w.rv.rs.readings.2 / w.rv.rs.S
/-- The exit equity is (signed) no better than the rescue's equity (Rust: worse ≤ better). -/
def World.ExitWorse (w : World) : Prop := sgnEq w.rv.ew w.rv.negw ≤ sgnEq w.rv.rs.e w.rv.rs.neg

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
        core := w.core.potIn w.rv.ownDom x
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
      core := w.core.potOut w.rv.ownDom (w.payout sh)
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
  if u = w.rv.creator ∧ w.rv.rs.c ≤ w.rv.rs.readings.2 ∧ a ≤ w.lpFree then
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
  unfold Core.Inv Core.C Core.deposit at *; simp only; omega
theorem core_withdraw_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.cVault) :
    (c.withdraw a).Inv := by
  unfold Core.Inv Core.C Core.withdraw at *; simp only; omega
theorem core_potIn_inv (c : Core) (dom a : Nat) (h : c.Inv) : (c.potIn dom a).Inv := by
  unfold Core.Inv Core.C Core.potIn at *; simp only; omega
theorem core_potOut_inv (c : Core) (dom a : Nat) (h : c.Inv) (ha : a ≤ c.potOwn) :
    (c.potOut dom a).Inv := by
  unfold Core.Inv Core.C Core.potOut at *; simp only; omega
theorem core_insIn_inv (c : Core) (mk a : Nat) (h : c.Inv) : (c.insIn mk a).Inv := by
  unfold Core.Inv Core.C Core.insIn at *; simp only; omega
theorem core_insOut_inv (c : Core) (mk a : Nat) (h : c.Inv) (ha : a ≤ c.I) :
    (c.insOut mk a).Inv := by
  unfold Core.Inv Core.C Core.insOut at *; simp only; omega

/-- Token-flow identity: signer's balance and `T_actual` move oppositely; other accounts frame. -/
def TokFlow (w w' : World) (u : Key) : Prop :=
  w'.tok u + w'.core.T = w.tok u + w.core.T ∧ ∀ k, k ≠ u → w'.tok k = w.tok k

/-! ===========================================================================
    SECTION 3: per-handler specs + D1 conservation
    =========================================================================== -/

theorem rescue_spec (w w' : World) (u r tr x : Nat) (hI : WInv w) (h : rescue w u r tr x = some w') :
    ∃ m dC, rescueStep w.rv.rs x = some (w'.rv.rs, m, dC) ∧ tr = 0 ∧
      WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.potIn w.rv.ownDom x ∧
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
      refine ⟨m, dC, hst, hg.1, ⟨core_potIn_inv _ _ _ hC, ?_, ?_, hU⟩, ⟨?_, ?_⟩, rfl, rfl,
        upd_same _ _ _, upd_same _ _ _, fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk⟩⟩
      · simp only; rw [hsp.2.2.2.2]; simp only; omega
      · intro ks hnd
        have hs := sum_upd w.rcptShares r (w.rcptShares r + m) ks hnd
        have hk := hR ks hnd
        simp only
        by_cases hr : r ∈ ks
        · simp only [hr, ↓reduceIte] at hs; omega
        · simp only [hr, ↓reduceIte] at hs; omega
      · simp only [Core.potIn, upd_same]; have := hg.2.1; omega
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
        · have hT : a ≤ w.core.T := by
            have := hC.1; have := hC.2; have := hsp.2.2.1; unfold Core.C at *; omega
          simp only [Core.insOut, upd_same]; omega
        · intro k hk; simp only [upd_ne _ _ hk]
      · cases h
  · cases h

theorem seniorRedeem_spec (w w' : World) (u r sh : Nat) (hI : WInv w)
    (h : seniorRedeem w u r sh = some w') :
    WInv w' ∧ TokFlow w w' u ∧ w'.core = w.core.potOut w.rv.ownDom (w.payout sh) ∧
      w'.tok u = w.tok u + w.payout sh ∧ w'.rv.U = w.rv.U ∧ w'.rv.uCls = w.rv.uCls ∧
      w'.rv.rs.b = w.rv.rs.b ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold seniorRedeem at h
  split at h
  · rename_i hg
    obtain ⟨_, _, hsh, hpay⟩ := hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hO, hR, hU⟩ := hI
    have hpc : w.payout sh ≤ w.core.potOwn := by unfold World.free at hpay; omega
    have hown : w.rcptShares r ≤ w.rv.owned := rcpt_le_owned w ⟨hC, hO, hR, hU⟩ r
    refine ⟨⟨core_potOut_inv _ _ _ hC hpc, ?_, ?_, hU⟩, ⟨?_, ?_⟩, rfl, upd_same _ _ _, rfl, rfl, rfl,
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
    · have hT : w.payout sh ≤ w.core.T := by
        have := hC.1; have := hC.2; unfold Core.C at *; omega
      simp only [Core.potOut, upd_same]; omega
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
    have ha : a ≤ w.core.cVault := by unfold World.lpFree at hfree; omega
    refine ⟨⟨core_withdraw_inv _ _ hC ha, hO, hR, hU⟩, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hT : a ≤ w.core.T := by have := hC.1; have := hC.2; unfold Core.C at *; omega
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

/-- Common core frame of every vault handler: other portfolios, the SIBLING pot (read-only for a
rescue), `I`, `R`, `S`, `F`, per-portfolio, per-market insurance and per-market digests. -/
def CoreFrame (c c' : Core) : Prop :=
  c'.cOthers = c.cOthers ∧ c'.potSib = c.potSib ∧ c'.I = c.I ∧ c'.R = c.R ∧ c'.S = c.S ∧
  c'.F = c.F ∧ c'.pfl = c.pfl ∧ c'.insMkt = c.insMkt ∧ c'.mkt = c.mkt

/-- Frame of a handler that moves value through the vault's OWN pot (rescue, senior redeem):
additionally the vault-LP portfolio `cVault` and every OTHER backing domain are untouched. -/
def PotFrame (dom : Nat) (c c' : Core) : Prop :=
  CoreFrame c c' ∧ c'.cVault = c.cVault ∧ ∀ d, d ≠ dom → c'.bkDom d = c.bkDom d

/-- Frame of a handler that moves value through the vault-LP portfolio (junior withdraw):
both pots and every backing domain are untouched. -/
def LpFrame (c c' : Core) : Prop :=
  CoreFrame c c' ∧ c'.potOwn = c.potOwn ∧ c'.bkDom = c.bkDom

/-- Everything an INSURANCE handler must leave alone: all portfolios incl. the vault's, both
pots and every backing domain, `R`, `S`, `F`, every market digest and every OTHER market's
insurance. -/
def InsFrame (mk : Nat) (c c' : Core) : Prop :=
  c'.cVault = c.cVault ∧ c'.cOthers = c.cOthers ∧ c'.potOwn = c.potOwn ∧ c'.potSib = c.potSib ∧
  c'.bkDom = c.bkDom ∧ c'.R = c.R ∧ c'.S = c.S ∧ c'.F = c.F ∧
  c'.pfl = c.pfl ∧ c'.mkt = c.mkt ∧ ∀ k, k ≠ mk → c'.insMkt k = c.insMkt k

theorem potIn_frame (c : Core) (dom a : Nat) : PotFrame dom c (c.potIn dom a) := by
  simp only [PotFrame, CoreFrame, Core.potIn, true_and]; exact fun d hd => upd_ne _ _ hd
theorem potOut_frame (c : Core) (dom a : Nat) : PotFrame dom c (c.potOut dom a) := by
  simp only [PotFrame, CoreFrame, Core.potOut, true_and]; exact fun d hd => upd_ne _ _ hd
theorem withdraw_frame (c : Core) (a : Nat) : LpFrame c (c.withdraw a) := by
  simp [LpFrame, CoreFrame, Core.withdraw]
theorem insIn_frame (c : Core) (mk a : Nat) : InsFrame mk c (c.insIn mk a) := by
  simp only [InsFrame, Core.insIn, true_and]; exact fun k hk => upd_ne _ _ hk
theorem insOut_frame (c : Core) (mk a : Nat) : InsFrame mk c (c.insOut mk a) := by
  simp only [InsFrame, Core.insOut, true_and]; exact fun k hk => upd_ne _ _ hk

/-- **D2 `d2_rescue_footprint`** (RESTATED, review fix 2 — rescue proper = tag-112 phases 1, 3,
3b, 4-6, i.e. AFTER `vault_lp_draw_then_book`, see `d2_tag112_footprint`). Core writes are
exactly Rust `rescue_pot_deposit`: the vault's OWN pot principal `potOwn += x` (inside Toly's
`C`), its own backing domain bucket `bkDom ownDom += x`, `V += x` (`header.vault`) and
`T += x` (vault token); the vault-LP portfolio `cVault`, the SIBLING pot/ledger, every other
backing domain, `I`, `R`, `S`, `F`, every portfolio and market are frame. Satellite writes:
the vault-LP state (`c += dC` = `vault_lp_state.senior_claim_atoms`), the registry's
`total_lp_shares_outstanding` (`rs.S += m`), the NAV reading (`nav += x`), `owned`, ONE receipt
(the rescuer's LP ATA / LP mint supply) and the rescuer's source-token account. The unit books,
backstop receivable, both LP-equity readings, IM/pot locks and every other receipt and token
account are frame. -/
theorem d2_rescue_footprint (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') :
    PotFrame w.rv.ownDom w.core w'.core ∧
      w'.core.potOwn = w.core.potOwn + x ∧
      w'.core.bkDom w.rv.ownDom = w.core.bkDom w.rv.ownDom + x ∧
      w'.core.V = w.core.V + x ∧ w'.core.T = w.core.T + x ∧
      (∀ k, k ≠ u → w'.tok k = w.tok k) ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) ∧
      (∃ m dC, w'.rv.rs = { w.rv.rs with nav := w.rv.rs.nav + x, c := w.rv.rs.c + dC, S := w.rv.rs.S + m } ∧
        w'.rv.owned = w.rv.owned + m) ∧
      w'.rv.U = w.rv.U ∧ w'.rv.uCls = w.rv.uCls ∧ w'.rv.clsOwner = w.rv.clsOwner ∧
      w'.rv.creator = w.rv.creator ∧ w'.rv.lockedIm = w.rv.lockedIm ∧
      w'.rv.potLocked = w.rv.potLocked ∧ w'.rv.mktId = w.rv.mktId ∧
      w'.rv.ownDom = w.rv.ownDom ∧ w'.rv.sibDom = w.rv.sibDom ∧
      w'.rv.ew = w.rv.ew ∧ w'.rv.negw = w.rv.negw ∧
      w'.rv.rs.b = w.rv.rs.b ∧ w'.rv.rs.e = w.rv.rs.e ∧ w'.rv.rs.neg = w.rv.rs.neg := by
  obtain ⟨m, dC, hst, _, _, ⟨_, htok⟩, hcore, hrv, _, _, hrc⟩ := rescue_spec w w' u r tr x hI h
  have hb := rescue_leaves_backstop _ _ _ _ _ hst
  have hsp := (rescueStep_spec _ _ _ _ _ hst).2.2.2.2
  rw [hcore]
  refine ⟨potIn_frame _ _ _, rfl, by simp [Core.potIn, upd_same], rfl, rfl, htok, hrc,
    ⟨m, dC, hsp, by rw [hrv]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb.1, hb.2.1,
    hb.2.2.1⟩ <;> rw [hrv]

/-- **D2 `d2_isolation_tie`** (all handlers): pot handlers (rescue, senior redeem) satisfy
`PotFrame` at the vault's own domain; the junior withdraw satisfies `LpFrame`; insurance handlers
satisfy `InsFrame` (only `I`, `V`, `T` and THIS market's insurance move); every handler leaves
every non-signer token account unchanged. -/
theorem d2_isolation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
    (match op with
     | .insTopup .. | .insWithdraw .. => InsFrame w.rv.mktId w.core w'.core
     | .juniorWithdraw .. => LpFrame w.core w'.core
     | _ => PotFrame w.rv.ownDom w.core w'.core) := by
  refine ⟨(d1_conservation_tie w w' op hI h).2.2.2, ?_⟩
  cases op with
  | rescue u r tr x => exact (d2_rescue_footprint w w' u r tr x hI h).1
  | insTopup u cls x =>
    obtain ⟨_, _, _, _, _, _, hc, _⟩ := insTopup_spec w w' u cls x hI h; rw [hc]; exact insIn_frame _ _ _
  | insWithdraw u cls a =>
    obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := insWithdraw_spec w w' u cls a hI h
    rw [hc]; exact insOut_frame _ _ _
  | seniorRedeem u r sh =>
    obtain ⟨_, _, hc, _⟩ := seniorRedeem_spec w w' u r sh hI h; rw [hc]; exact potOut_frame _ _ _
  | juniorWithdraw u a =>
    obtain ⟨_, _, hc, _⟩ := juniorWithdraw_spec w w' u a hI h; rw [hc]; exact withdraw_frame _ _

/-! ### Tag 112 = `vault_lp_draw_then_book` ; rescue proper (review fix 2)

The bound handler first runs `vault_lp_draw_then_book` (physical draw of an insolvent vault LP
from the pots + booking of any pending draw into the vault-LP state). Its own conservation and
footprint belong to the P3 draw/book machinery (M1 TrancheVault / P3), which this module does NOT
re-prove: it is a PARAMETER `db` here, constrained only by `DrawFrame` (the footprint P3/M1 must
discharge for it). We prove: tag 112's footprint = footprint(draw_then_book) ∪ footprint(rescue
proper), and conservation of the composition. -/

/-- The draw/book footprint (obligation on P3/M1): a value relabel INSIDE this vault's market
between its two pots and its vault-LP portfolio (`cVault + potOwn + potSib` and `V`, `T`
unchanged); only this vault's two backing domains (`ownDom`, `sibDom`) and the vault-LP state /
NAV / equity readings (`rs` except the share count `S`) and the IM / pot locks may change; every
other core bucket, every other portfolio / market / backing domain, the unit books, receipts and
all token accounts are frame. -/
def DrawFrame (w w1 : World) : Prop :=
  w1.core.cVault + w1.core.potOwn + w1.core.potSib = w.core.cVault + w.core.potOwn + w.core.potSib ∧
  w1.core.cOthers = w.core.cOthers ∧ w1.core.I = w.core.I ∧ w1.core.R = w.core.R ∧
  w1.core.S = w.core.S ∧ w1.core.F = w.core.F ∧ w1.core.V = w.core.V ∧ w1.core.T = w.core.T ∧
  w1.core.pfl = w.core.pfl ∧ w1.core.insMkt = w.core.insMkt ∧ w1.core.mkt = w.core.mkt ∧
  (∀ d, d ≠ w.rv.ownDom → d ≠ w.rv.sibDom → w1.core.bkDom d = w.core.bkDom d) ∧
  w1.rv.rs.S = w.rv.rs.S ∧ w1.rv.owned = w.rv.owned ∧ w1.rv.U = w.rv.U ∧
  w1.rv.uCls = w.rv.uCls ∧ w1.rv.clsOwner = w.rv.clsOwner ∧ w1.rv.creator = w.rv.creator ∧
  w1.rv.mktId = w.rv.mktId ∧ w1.rv.ownDom = w.rv.ownDom ∧ w1.rv.sibDom = w.rv.sibDom ∧
  w1.tok = w.tok ∧ w1.rcptOwner = w.rcptOwner ∧ w1.rcptShares = w.rcptShares

/-- Tag 112 (bound path) as the composition: `db` = `vault_lp_draw_then_book`, then the rescue
proper (which requires the draw to be booked, RM9). -/
def tag112 (db : World → Option World) (w : World) (u r tr x : Nat) : Option World :=
  match db w with
  | none => none
  | some w1 => rescue w1 u r tr x

theorem drawFrame_inv (w w1 : World) (hI : WInv w) (hd : DrawFrame w w1) : WInv w1 := by
  obtain ⟨hsum, hO, hI', hR, hS, hF, hV, hT, _, _, _, _, hSS, how, hU, hcls, _, _, _, _, _, _,
    _, hrs⟩ := hd
  obtain ⟨⟨hC1, hC2⟩, hown, hrc, hu⟩ := hI
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold Core.C at *; omega
  · omega
  · rw [hSS, how]; exact hown
  · intro ks hnd; rw [hrs, how]; exact hrc ks hnd
  · rw [hcls, hU]; exact hu

/-- **D1 for tag 112** (`d1_tag112_conservation`): if the draw/book phase meets its footprint
obligation, the whole tag-112 handler preserves Toly's `C + I + R + S + F = V ∧ V ≤ T_actual` and
the satellite invariant, and value moves only rescuer-token → `T_actual`, 1:1. -/
theorem d1_tag112_conservation (db : World → Option World)
    (hdb : ∀ w w1, db w = some w1 → DrawFrame w w1)
    (w w' : World) (u r tr x : Nat) (hI : WInv w) (h : tag112 db w u r tr x = some w') :
    WInv w' ∧ w'.core.Inv ∧ TokFlow w w' u := by
  unfold tag112 at h
  split at h
  · cases h
  · rename_i w1 hw1
    have hd := hdb w w1 hw1
    have hI1 := drawFrame_inv w w1 hI hd
    obtain ⟨_, _, _, _, hW', ⟨htf1, htf2⟩, _⟩ := rescue_spec w1 w' u r tr x hI1 h
    have htok : w1.tok = w.tok := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT : w1.core.T = w.core.T := hd.2.2.2.2.2.2.2.1
    refine ⟨hW', hW'.1, ?_, ?_⟩
    · rw [htok, hT] at htf1; exact htf1
    · intro k hk; rw [htf2 k hk, htok]

/-- **D2 for tag 112** (`d2_tag112_footprint`): the composed handler's footprint is the UNION of
the draw/book footprint and the rescue-proper footprint: every core bucket outside this vault's
two pots / vault-LP portfolio / `V` / `T` (`cOthers`, `I`, `R`, `S`, `F`, every portfolio,
market and insurance), every backing domain other than this vault's two, the unit books, every
non-rescuer token account and every receipt other than the rescuer's are frame. -/
theorem d2_tag112_footprint (db : World → Option World)
    (hdb : ∀ w w1, db w = some w1 → DrawFrame w w1)
    (w w' : World) (u r tr x : Nat) (hI : WInv w) (h : tag112 db w u r tr x = some w') :
    w'.core.cOthers = w.core.cOthers ∧ w'.core.I = w.core.I ∧ w'.core.R = w.core.R ∧
      w'.core.S = w.core.S ∧ w'.core.F = w.core.F ∧ w'.core.pfl = w.core.pfl ∧
      w'.core.insMkt = w.core.insMkt ∧ w'.core.mkt = w.core.mkt ∧
      w'.core.V = w.core.V + x ∧ w'.core.T = w.core.T + x ∧
      (∀ d, d ≠ w.rv.ownDom → d ≠ w.rv.sibDom → w'.core.bkDom d = w.core.bkDom d) ∧
      w'.rv.U = w.rv.U ∧ w'.rv.uCls = w.rv.uCls ∧ w'.rv.clsOwner = w.rv.clsOwner ∧
      w'.rv.creator = w.rv.creator ∧ w'.rv.mktId = w.rv.mktId ∧
      (∀ k, k ≠ u → w'.tok k = w.tok k) ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold tag112 at h
  split at h
  · cases h
  · rename_i w1 hw1
    have hd := hdb w w1 hw1
    have hI1 := drawFrame_inv w w1 hI hd
    obtain ⟨_, hO, hI', hR, hS, hF, hV, hT, hpfl, hins, hmkt, hbk, _, _, hU, hcls, hco, hcr, hmk,
      hod, hsd, htok, hro, hrs⟩ := hd
    have hf := d2_rescue_footprint w1 w' u r tr x hI1 h
    obtain ⟨⟨⟨hO', _, hI'', hR', hS', hF', hpfl', hins', hmkt'⟩, _, hbk'⟩, _, _, hV', hT', htok',
      hrc', _, hU', hcls', hco', hcr', _, _, hmk', _⟩ := hf
    refine ⟨by rw [hO', hO], by rw [hI'', hI'], by rw [hR', hR], by rw [hS', hS], by rw [hF', hF],
      by rw [hpfl', hpfl], by rw [hins', hins], by rw [hmkt', hmkt], by rw [hV', hV],
      by rw [hT', hT], ?_, by rw [hU', hU], by rw [hcls', hcls], by rw [hco', hco],
      by rw [hcr', hcr], by rw [hmk', hmk], ?_, ?_⟩
    · intro d h1 h2
      rw [hbk' d (by rw [hod]; exact h1), hbk d h1 h2]
    · intro k hk; rw [htok' k hk, htok]
    · intro k hk; rw [(hrc' k hk).1, (hrc' k hk).2, hrs, hro]; exact ⟨rfl, rfl⟩

/-- `db` with nothing pending (the RM9 precondition already holds): the identity. -/
def drawNone : World → Option World := some
theorem drawNone_frame : ∀ w w1, drawNone w = some w1 → DrawFrame w w1 := by
  intro w w1 h; simp only [drawNone, Option.some.injEq] at h; subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A NON-trivial draw (non-vacuity of `DrawFrame`): an insolvent vault LP draws `d` atoms from
the own pot into its portfolio and the booking lowers the senior claim by `d`. -/
def drawMove (d : Nat) (w : World) : Option World :=
  if d ≤ w.core.potOwn then
    some { w with
      core := { w.core with
                potOwn := w.core.potOwn - d
                cVault := w.core.cVault + d
                bkDom := upd w.core.bkDom w.rv.ownDom (w.core.bkDom w.rv.ownDom - d) }
      rv := { w.rv with rs := { w.rv.rs with c := w.rv.rs.c - d } } }
  else none
theorem drawMove_frame (d : Nat) : ∀ w w1, drawMove d w = some w1 → DrawFrame w w1 := by
  intro w w1 h
  unfold drawMove at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h; subst h
    refine ⟨by simp only; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro d' h1 _; exact upd_ne _ _ h1
  · cases h

/-- **D3 `d3_rescue_insurance_untouched`**: a rescue never changes `I`, any market's insurance,
`U`, any class's units or the backstop receivable; hence every unit holding's entitlement
`unitsValue` is unchanged (I never drops). -/
theorem d3_rescue_insurance_untouched (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') :
    w'.core.I = w.core.I ∧ w'.core.insMkt = w.core.insMkt ∧ w'.rv.U = w.rv.U ∧
      w'.rv.uCls = w.rv.uCls ∧ w'.rv.rs.b = w.rv.rs.b ∧
      ∀ k, unitsValue (w'.rv.uCls k) w'.rv.U w'.core.I = unitsValue (w.rv.uCls k) w.rv.U w.core.I := by
  obtain ⟨⟨⟨_, _, hI', _, _, _, _, hins, _⟩, _, _⟩, _, _, _, _, _, _, _, hU, hcls, _, _, _, _, _,
    _, _, _, _, hb, _⟩ := d2_rescue_footprint w w' u r tr x hI h
  refine ⟨hI', hins, hU, hcls, hb, ?_⟩
  intro k; rw [hI', hU, hcls]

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

/-- A rescue leaves both LP-equity readings untouched, so "exit equity ≤ rescue equity" is
preserved. -/
theorem rescue_preserves_exitWorse (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') (hW : w.ExitWorse) : w'.ExitWorse := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hew, hnw, _, he, hn⟩ :=
    d2_rescue_footprint w w' u r tr x hI h
  unfold World.ExitWorse at *; rw [hew, hnw, he, hn]; exact hW

/-- **D4 `d4_rescue_never_lowers_exit`** (RESTATED at the EXIT reading, review fix 3): after a
rescue, (a) senior exit liquidity (own pot, free principal) never falls, and grows by exactly `x`
when the pot lock is covered; (b) every incumbent receipt keeps its shares and owner; (c) the
per-`sh` payout of every incumbent at the tag-77 EXIT (worse) reading does not fall (L5w);
(c') nor at the rescue (better) reading (L5); (d) the rescuer owns its receipt. -/
theorem d4_rescue_never_lowers_exit (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') (hW : w.ExitWorse) :
    w.free ≤ w'.free ∧ (w.rv.potLocked ≤ w.core.potOwn → w'.free = w.free + x) ∧
      (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) ∧
      (∀ sh, w.payout sh ≤ w'.payout sh) ∧ (∀ sh, w.payoutR sh ≤ w'.payoutR sh) ∧
      w'.rcptOwner r = u := by
  obtain ⟨m, dC, hst, _, _, _, hcore, hrv, _, hown, hrc⟩ := rescue_spec w w' u r tr x hI h
  have hlock : w'.rv.potLocked = w.rv.potLocked := by rw [hrv]
  have hew : w'.rv.ew = w.rv.ew := by rw [hrv]
  have hnw : w'.rv.negw = w.rv.negw := by rw [hrv]
  have hS := (rescue_leaves_backstop _ _ _ _ _ hst).2.2.2.2.2
  refine ⟨?_, ?_, hrc, ?_, ?_, hown⟩
  · unfold World.free; rw [hcore, hlock]; simp only [Core.potIn]; omega
  · intro hl; unfold World.free; rw [hcore, hlock]; simp only [Core.potIn]; omega
  · intro sh
    unfold World.payout World.vExit
    rw [hS, hew, hnw]
    exact incumbent_redemption_not_lowered_worse _ _ _ _ _ sh hst _ _ hW
  · intro sh
    unfold World.payoutR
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

/-- **D4 `d4_rescue_keeps_exit`** (STRENGTHENING, RESTATED at the EXIT reading, review fix 3):
every incumbent redemption that was allowed before a rescue — tag 77 at the worse reading, out
of the own pot — with at least a 1-atom liquidity margin is still allowed after it, and pays at
least as much. Proof: the exit reading rises by at most `x` (the cap never binds below `C` at
any equity, `reading_rise_le_at`), so the payout rises by at most `x + 1` (floor dust) while the
own pot's free principal rises by exactly `x`. Excludes the rescuer's own receipt (`r' ≠ r`). -/
theorem d4_rescue_keeps_exit (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') (hW : w.ExitWorse) (u' r' sh : Nat) (hr : r' ≠ r)
    (hlock : w.rv.potLocked ≤ w.core.potOwn)
    (hok : w.rcptOwner r' = u' ∧ 0 < sh ∧ sh ≤ w.rcptShares r' ∧ w.payout sh + 1 ≤ w.free) :
    (∃ w'', seniorRedeem w' u' r' sh = some w'') ∧ w.payout sh ≤ w'.payout sh := by
  obtain ⟨m, dC, hst, _, hW', _, _, hrv, _, _, _⟩ := rescue_spec w w' u r tr x hI h
  have hex := d4_rescue_never_lowers_exit w w' u r tr x hI h hW
  have hfree := hex.2.1 hlock
  have ⟨hsh', hown'⟩ := hex.2.2.1 r' hr
  have hpay := hex.2.2.2.1 sh
  have hS' := (rescue_leaves_backstop _ _ _ _ _ hst).2.2.2.2.2
  have hew : w'.rv.ew = w.rv.ew := by rw [hrv]
  have hnw : w'.rv.negw = w.rv.negw := by rw [hrv]
  have hadm := (rescueStep_spec _ _ _ _ _ hst).1
  have ⟨_, _, _, hS⟩ := admitted_v_pos _ _ _ _ hadm
  -- payout' ≤ payout + x + 1
  have hrise := rescue_reading_rise_le_worse _ _ _ _ _ hst _ _ hW
  have hSm : 0 < w.rv.rs.S + m := by omega
  have hp' : w'.payout sh ≤ w.payout sh + x + 1 := by
    unfold World.payout World.vExit
    rw [hS', hew, hnw]
    generalize hv0 : (w.rv.rs.readingsAt w.rv.ew w.rv.negw).2 = v0 at hrise
    have e1 : sh * (w'.rv.rs.readingsAt w.rv.ew w.rv.negw).2 / (w.rv.rs.S + m) ≤
        sh * (v0 + x) / (w.rv.rs.S + m) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ hrise)
    have ⟨_, e2⟩ := floor_add_split (sh * v0) (sh * x) (w.rv.rs.S + m) hSm
    rw [← Nat.mul_add] at e2
    have e3 : sh * v0 / (w.rv.rs.S + m) ≤ sh * v0 / w.rv.rs.S :=
      Nat.div_le_div_left (by omega) hS
    have e4 : sh * x / (w.rv.rs.S + m) ≤ x := by
      apply Nat.div_le_of_le_mul
      have hshS : sh ≤ w.rv.rs.S := by
        have := rcpt_le_owned w hI r'; have := hI.2.1; omega
      exact Nat.mul_le_mul_right x (show sh ≤ w.rv.rs.S + m by omega)
    omega
  exact ⟨(d4_redeem_gate w' u' r' sh).mpr ⟨by rw [hown']; exact hok.1, hok.2.1,
    by rw [hsh']; exact hok.2.2.1, by omega⟩, hpay⟩

/-- **D4 `d4_junior_no_new_refusal`**: whenever a rescue is admitted, the junior withdrawal was
ALREADY refused in the PRE-state (impaired ⇒ junior gate closed, M1 C1), so a rescue never refuses
a junior withdrawal that was allowed. NOTE (review optional): this says nothing about the
post-rescue state `w'`; the junior gate may stay closed after the rescue (C grows by `dC`). -/
theorem d4_junior_no_new_refusal (w w' : World) (u r tr x : Nat) (hI : WInv w)
    (h : rescue w u r tr x = some w') : ∀ u' a, juniorWithdraw w u' a = none := by
  obtain ⟨m, dC, hst, _⟩ := rescue_spec w w' u r tr x hI h
  have hadm := (rescueStep_spec _ _ _ _ _ hst).1
  have ⟨_, _, hvc, _⟩ := admitted_v_pos _ _ _ _ hadm
  intro u' a
  unfold juniorWithdraw
  have : ¬ (u' = w.rv.creator ∧ w.rv.rs.c ≤ w.rv.rs.readings.2 ∧ a ≤ w.lpFree) := by omega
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
  core := { cVault := 100_000_000, cOthers := 0, potOwn := 620_000_000, potSib := 0,
            I := 500_000_000, R := 0, S := 0, F := 0,
            V := 1_220_000_000, T := 1_220_000_000, pfl := fun _ => 0, insMkt := fun _ => 0,
            mkt := fun _ => 0, bkDom := fun d => if d = 0 then 620_000_000 else 0 }
  rv := { rs := rustSt, owned := 1_000_000_000, lockedIm := 0, potLocked := 0, ownDom := 0,
          sibDom := 1, ew := 50_000_000, negw := true, U := 500_000_000,
          uCls := fun k => if k = 0 then 300_000_000 else if k = 1 then 200_000_000 else 0,
          clsOwner := fun k => k + 1, creator := 2, mktId := 0 }
  tok := fun k => if k = 9 then 400_000_000 else if k = 1 then 50_000_000 else 0
  rcptOwner := fun k => k
  rcptShares := fun k => if k = 7 then 1_000_000_000 else 0

/-- The exit equity of `w0` (`-50e6`) is strictly worse than the rescue equity (`0`). -/
theorem w0_exitWorse : w0.ExitWorse := by
  show sgnEq 50_000_000 true ≤ sgnEq 0 false; decide
theorem w0_exit_strictly_worse : w0.vExit < w0.rv.rs.readings.2 := by decide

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
    PotFrame w0.rv.ownDom w0.core w'.core ∧ w'.core.I = w0.core.I := by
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
  exact ⟨w', h, (d4_rescue_never_lowers_exit _ _ _ _ _ _ w0_inv h w0_exitWorse).2.1 (by decide)⟩
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ w0.payout 1_000 ≤ w'.payout 1_000 ∧
    w'.ExitWorse := by
  obtain ⟨w', h⟩ := w0_rescue
  exact ⟨w', h, (d4_rescue_never_lowers_exit _ _ _ _ _ _ w0_inv h w0_exitWorse).2.2.2.1 _,
    rescue_preserves_exitWorse _ _ _ _ _ _ w0_inv h w0_exitWorse⟩
example : ∃ w₁ w₂, rescue w0 9 9 0 310_000_000 = some w₁ ∧ rescue w0 9 8 0 310_000_000 = some w₂ ∧
    w₁.core = w₂.core ∧ w₁.rv = w₂.rv := by
  obtain ⟨w₁, h₁⟩ := w0_rescue
  obtain ⟨w₂, h₂⟩ : ∃ w', rescue w0 9 8 0 310_000_000 = some w' := ⟨_, rfl⟩
  exact ⟨w₁, w₂, h₁, h₂, d5_zero_key _ _ _ _ _ _ _ _ w0_inv h₁ h₂⟩
example : ∃ w', rescue w0 9 9 0 310_000_000 = some w' ∧ ∃ w'', seniorRedeem w' 7 7 1_000 = some w'' := by
  obtain ⟨w', h⟩ := w0_rescue
  exact ⟨w', h, (d4_rescue_keeps_exit _ _ _ _ _ _ w0_inv h w0_exitWorse 7 7 1_000 (by decide)
    (by decide) ⟨rfl, by decide, by decide, by decide⟩).1⟩
example : (∃ w', seniorRedeem w0 7 7 1_000 = some w') :=
  (d4_redeem_gate w0 7 7 1_000).mpr ⟨rfl, by decide, by decide, by decide⟩
example : ∃ w', runOps w0 [.rescue 9 9 0 310_000_000, .insTopup 1 0 10_000_000] = some w' ∧
    WInv w' ∧ w'.core.Inv := by
  obtain ⟨w', h⟩ : ∃ w', runOps w0 [.rescue 9 9 0 310_000_000, .insTopup 1 0 10_000_000] = some w' :=
    ⟨_, rfl⟩
  exact ⟨w', h, d1_conservation_trace _ _ _ w0_inv h⟩

-- tag 112 = draw_then_book ; rescue proper: both with nothing pending and with a real draw
theorem w0_tag112_none : ∃ w', tag112 drawNone w0 9 9 0 310_000_000 = some w' := ⟨_, rfl⟩
theorem w0_tag112_move : ∃ w', tag112 (drawMove 20_000_000) w0 9 9 0 310_000_000 = some w' :=
  ⟨_, rfl⟩
example : ∃ w', tag112 (drawMove 20_000_000) w0 9 9 0 310_000_000 = some w' ∧ WInv w' ∧
    w'.core.Inv ∧ TokFlow w0 w' 9 ∧ w'.core.I = w0.core.I ∧ w'.core.V = w0.core.V + 310_000_000 := by
  obtain ⟨w', h⟩ := w0_tag112_move
  have hc := d1_tag112_conservation _ (drawMove_frame _) _ _ _ _ _ _ w0_inv h
  have hf := d2_tag112_footprint _ (drawMove_frame _) _ _ _ _ _ _ w0_inv h
  exact ⟨w', h, hc.1, hc.2.1, hc.2.2, hf.2.1, hf.2.2.2.2.2.2.2.2.1⟩
example : ∃ w', tag112 drawNone w0 9 9 0 310_000_000 = some w' ∧ WInv w' := by
  obtain ⟨w', h⟩ := w0_tag112_none
  exact ⟨w', h, (d1_tag112_conservation _ drawNone_frame _ _ _ _ _ _ w0_inv h).1⟩
-- the draw in the witness really moves value (DrawFrame is not the identity)
example : ∃ w1, drawMove 20_000_000 w0 = some w1 ∧ w1.core.cVault ≠ w0.core.cVault ∧
    w1.rv.rs.c ≠ w0.rv.rs.c := ⟨_, rfl, by decide, by decide⟩

end Percolator.RescueVault
