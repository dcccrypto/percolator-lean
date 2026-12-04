/-
  Percolator.TrancheVault
  **M1 Part D — senior/junior tranche vault satellite: ties to the core invariants
  (abstract footprint model).**

  This module states and proves Part D of `port-notes/STATEMENTS-M1-tranche.md` over an ABSTRACT
  world model in the style of `Verify/T6ShareMath` / `Verify/UserLpInvariants` (pure `Nat`
  kernels + explicit frame/footprint fields), NOT over compiled sBPF handlers. The model:
    * `Core`: Toly's 5 buckets in his form `C + I + R + S + F = V ∧ V ≤ T_actual`, with `C` split
      into the vault-owned portfolio's capital `cVault` and all other portfolios `cOthers`, plus
      frame witnesses: per-portfolio capital `pfl`, per-market insurance `insMkt`, per-market
      state digest `mkt`.
    * The satellite reaches the core ONLY through `Core.deposit` / `Core.withdraw` on the vault
      portfolio — the abstract effect of core `DepositCollateral` / `WithdrawCollateral` CPIs
      (the compiled ops are proved conservative by `T1.dispatch_preserves_Inv`).
    * `TV`: vault-owned tranche books (senior claim `C`, senior shares `S` incl. dead shares,
      receipt-owned shares `owned`, junior floor bps, the junior owner `creator`, and the core IM
      held by the vault's open legs `lockedIm`). There is NO admin / strategist field.
    * Receipts: `rcptOwner`, `rcptShares`; user SPL balances `tok`.
  Handlers: `seniorDeposit`, `seniorRedeem`, `juniorDeposit`, `juniorWithdraw`.

  Headline theorems (frozen D1–D5):
    D1 `d1_conservation_tie`      — every handler preserves `C+I+R+S+F = V ∧ V ≤ T` and the
                                    satellite invariants; value only moves between `cVault` and
                                    the signer's token account (`tok' u + T' = tok u + T`).
    D2 `d2_isolation_tie`         — footprint: only the vault portfolio (`cVault`, `V`, `T`), the
                                    vault books, ONE receipt and the signer's token account are
                                    written; `cOthers`, `pfl`, `I`, `R`, `S`, `F`, `insMkt`, `mkt`,
                                    every other receipt and every other token account are frame.
    D3 `d3_insurance_untouched`   — `I` and every per-market insurance are unchanged; no M1 path
                                    draws insurance. (V2.2 differs: tag 77 credits the stub
                                    `gross_consumed - earnings_portion` to `header.insurance` and
                                    tag 78 moves the LP fee share out of it; the satellite reaches
                                    the core only via Op 6/7, so those flows are not modelled.)
    D4 (v2, SUPERSEDED by v3 G1–G4 for the shipped handler; proved for the ungated core)
       `d4_senior_can_always_redeem`, `d4_senior_redeem_near_max` — a receipt owner's redemption
                                    is refused ONLY by the core WithdrawCollateral liquidity
                                    condition (`payout ≤ free`); the junior floor / impairment never
                                    gate seniors; and the holder can always take within one share's
                                    value (+1 atom) of `min(entitlement, free)`.
    D5 `d5_zero_key`              — no admin field; senior handlers are independent of the
                                    `creator` key and the junior floor; the creator's handlers never
                                    touch senior books or receipts; every handler is owner-gated.

  ## SPEC DEPARTURE
  1. **Senior/junior waterfall in one vault** (see `Percolator.TrancheMath`): Toly's
     `PercolatorVault` has one flat share class and no creator-owned junior. Here a `creator` key
     owns the junior tranche. *Alternative:* separate flat vault instances (no waterfall).
  2. **`creator` is an owner key, not an admin key.** It gates ONLY the junior's own capital
     (like `receipt.owner` gates a receipt) and is proved unable to change any senior book
     (`d5_zero_key`). Flat `PercolatorVault` has no such key at all.
  3. **Abstract, not compiled.** These are model-level ties; the compiled-satellite refinement
     (an sBPF `TrancheVault` program + `lean-svm build --certify`) is NOT done — see
     `seats/m1-tranche/D-STATUS.md`.
  4. **AMENDMENT v3 / Decision 2 — the V2.2 OI-reservation gate is KEPT (departure from Toly
     Thm 4a `can_always_withdraw`).** The shipped redemption is `seniorRedeemG` = tag-77
     `execute_redemption_oi_reservation_check` (v16_program.rs:33508, call :34301) in front of the
     core: it refuses iff `thr ≠ 0 ∧ ¬boundResolved ∧ nav_post·SCALE·thr/10000 <
     valid_liened_backing`. *Why:* V2.2 product rule — seniors may not pull NAV out from under
     live liened OI. *Proved instead of Thm 4a:* exact failure condition (G1
     `oi_gate_exact`), binds only with real OI (G2), weaker liveness + counter-witness that Thm 4a
     FAILS (G3 `weaker_withdraw_liveness`, `oi_gate_refuses_thm4a_allowed`), and recovery (G4
     `partial_exit_always_available` — which may be `0` shares, `oi_gate_blocks_every_exit` —
     and `full_exit_after_oi_unwind`). v2's D4 (`d4_senior_*`) is SUPERSEDED: still proved, but
     only for the ungated core. *Spec-compliant alternative:* threshold 0 disables the gate and
     restores the Thm-4a handler (`seniorRedeemG_thr0`). V2.2's crank-first refusals (pending
     draw, harvest pending, price lag) remain unmodelled.
     fix1 (independent review): `gross` is Rust `gross_consumed = ceil(ep·10000/fee_share)`
     (P0-1, v3 used `earnings_portion`, recreating bug 89382f1); the redemption guard now carries
     V2.2's zero-payout, supply-range and earnings refusals (P1-2, `World.liquid`), so G1 reads
     "liquidity/recall shortfall OR gate" (`oi_gate_exact`; frozen shape under positive payout +
     admissible earnings: `oi_gate_exact_frozen`). G1's "nothing else" is scoped to this
     satellite model; tag-77 refusals not modelled are listed in Section 5b.
  4'. **AMENDMENT v3 / Decision 3 + gfloor = 1000 DECISION (Khubair, 4 Dec 2026 05:06 GMT).**
     The vault's senior mint is the V2.2 processor rule `seniorDepositV22 gfloor` (pure 1:1
     genesis + zero-mint refusal + genesis floor). The port SHIPS `gfloor = GFLOOR = 1000` =
     V2.2 `LP_VAULT_MINIMUM_LIQUIDITY` (v16_program.rs:1045; tag-75 genesis carve-out :32541-32559);
     all witness worlds use it (`w0`, `wFresh`, `wGen`). This SUPERSEDES "port ships gfloor = 0".
     All D1–D5/G theorems remain GENERIC in `gfloor` (hold for every value).
     *Relation to Toly's spec:* with `gfloor = 1000` the no-dead-shares departure DISAPPEARS at
     senior genesis — 1000 unowned, never-redeemable shares are created at the first senior
     deposit, matching V2.2 and equal in size/effect to `PercolatorVault`'s `DEAD_PV_SHARES` on a
     fresh vault (`TrancheMath` header item 2' states the residual formula difference). The OI
     reservation gate departure (item 4, G1–G4) is UNCHANGED by this decision.
     Proved here (Section 8): every invariant/reachable gfloor-1000 state has `S = 0 ∨
     S ≥ 1000 + owned` (`gfloor_supply_floor`, trace `gfloor_supply_floor_run`), so the
     self-ratchet's sole-holder start `S = 1` is unreachable (`ratchet_start_unreachable`,
     `wRatchet_not_inv_gfloor`); dead shares are never redeemed (`dead_shares_never_redeemed`,
     `dead_shares_unowned`); after ANY run from genesis a victim's loss is ≤ `(C - S)/1001 + 2`
     (`gfloor_victim_bound_run`, `victim_loss_vault`); `runRatchetV` from a gfloor-1000 state is
     refused or harmless (`runRatchetV_gfloor_blocked`; the review's 5-cycle trace leaves the
     price exactly 1 and the 25-atom victim whole). RESIDUAL: the attacker/first depositor loses
     the dead shares' value (witness: exits with 999_000 of 1_000_000) — cost, not theft.
     *REJECTED VARIANT `gfloor = 0` (kept as proved facts):* Decision 3 read literally; a donor
     can skim (`TrancheMath.n2b_profitable_skim_floor0`) and a sole `S = 1` holder can
     SELF-RATCHET (review P1-4; `runRatchetV` on `wRatchet`, `C = 2 → 13` in 5 cycles, victim
     `25 → 19`; bounds `TrancheMath.self_ratchet_*`).
     Genesis fix (P1-1): a deposit at `S = 0` RESETS the claim to the deposit (tag 75,
     v16_program.rs:32676) and `WInv` has `S = 0 → C = 0` (`genesis_deposit_reset`); a senior
     deposit grows the pot's available principal (P1-3).
  5. **Flat vault value.** The vault value `V_v` is the vault portfolio's capital `cVault` (the
     multi-pot backing / harvestable leg / LP-value decomposition of V2.2 is abstracted; the
     harvestable leg is assumed cranked, cf. `TrancheMath.crank_*`), and junior backing cover is
     `V_v` itself, which satisfies the `backing ≤ V` relation of `juniorWithdrawAllowed_eq_v22`.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`,
  no heartbeat bumps.
-/
import Percolator.TrancheMath

namespace Percolator.TrancheVault

open Percolator.TrancheMath

abbrev Key := Nat

/-! ===========================================================================
    SECTION 1: model
    =========================================================================== -/

/-- Abstract core books (Toly's 5 buckets; `T` = `T_actual`, the core vault token balance). -/
structure Core where
  cVault  : Nat          -- capital of the vault-owned portfolio
  cOthers : Nat          -- Σ capital of every other portfolio
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
  pfl    : Key → Nat     -- per-portfolio capital of other portfolios (frame witness)
  insMkt : Nat → Nat     -- per-market insurance (frame witness)
  mkt    : Nat → Nat     -- per-market state digest (frame witness)

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual` (`C = cVault + cOthers`). -/
def Core.Inv (c : Core) : Prop :=
  c.cVault + c.cOthers + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

/-- Abstract effect of core `DepositCollateral` into the vault portfolio (tokens in). -/
def Core.deposit (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault + a, V := c.V + a, T := c.T + a }

/-- Abstract effect of core `WithdrawCollateral` from the vault portfolio (tokens out). -/
def Core.withdraw (c : Core) (a : Nat) : Core :=
  { c with cVault := c.cVault - a, V := c.V - a, T := c.T - a }

/-- Vault-owned tranche books. NO admin / strategist field. -/
structure TV where
  lockedIm : Nat   -- core IM requirement of the vault portfolio's open legs
  claim    : Nat   -- senior claim `C` (C_eff: harvest assumed cranked)
  S        : Nat   -- senior shares incl. dead shares
  owned    : Nat   -- Σ receipt-owned senior shares
  floorBps : Nat   -- junior floor
  creator  : Key   -- junior owner (owner key, NOT admin; SPEC DEPARTURE 2)
  gfloor   : Nat   -- senior genesis dead-share floor; SHIPPED = GFLOOR = 1000 (= V2.2
                   -- processor; Khubair 4 Dec 05:06). 0 = rejected variant (Decision 3 literal)
  -- v3 Decision 2: tag-77 OI-reservation gate inputs (registry + backing ledger readings)
  thr         : Nat   -- registry.oi_reservation_threshold_bps
  bResolved   : Bool  -- bound tail ∧ group mode 1 (bound resolved withdraw)
  potAvail    : Nat   -- pot AVAILABLE principal the payout is priced on (available_pre)
  earn        : Nat   -- ledger.total_earnings_atoms
  earnW       : Nat   -- ledger.total_earnings_withdrawn_atoms
  feeShare    : Nat   -- registry.fee_share_bps (≤ 10000, registry-validated)
  outstanding : Nat   -- bucket.valid_liened_backing_num (liened OI backing, scaled)
  scale       : Nat   -- BOUND_SCALE

structure World where
  core      : Core
  tv        : TV
  tok       : Key → Nat     -- user SPL token balances
  rcptOwner : Key → Key
  rcptShares : Key → Nat

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

/-- Vault value (flat model, SPEC DEPARTURE 5). -/
def World.Vv (w : World) : Nat := w.core.cVault
/-- Core-withdrawable free capital of the vault portfolio (WithdrawCollateral liquidity). -/
def World.free (w : World) : Nat := w.core.cVault - w.tv.lockedIm
/-- Senior tranche value. -/
def World.senior (w : World) : Nat := (split w.Vv w.tv.claim).1

/-- Satellite invariants: core conservation, genesis dead-share floor (`gfloor`), receipts sum
    ≤ owned, no orphaned senior claim without shares (fix1, review P1-1: `S = 0 → C = 0`),
    earnings ledger never over-withdrawn (fix1, review P1-2: `earnW ≤ earn`). -/
def WInv (w : World) : Prop :=
  w.core.Inv ∧
  ((w.tv.S = 0 ∧ w.tv.owned = 0) ∨ w.tv.owned + w.tv.gfloor ≤ w.tv.S) ∧
  (∀ ks : List Key, ks.Nodup → (ks.map w.rcptShares).sum ≤ w.tv.owned) ∧
  (w.tv.S = 0 → w.tv.claim = 0) ∧
  w.tv.earnW ≤ w.tv.earn

/-! ### Handlers -/

/-- V2.2 tag-75 senior deposit admission (v3): refuse if impaired, else the PROCESSOR mint
    (`seniorMintProc`: pure 1:1 genesis, zero-mint refusal, genesis floor `F`).
    Returns `(minted to depositor, new supply)`. -/
def seniorDepositV22 (F V Ceff amount S : Nat) : Option (Nat × Nat) :=
  if seniorImpaired V Ceff then none else seniorMintProc F amount S Ceff

/-- Senior (Earn) deposit: tokens from `u`, CPI core deposit, `seniorDepositV22` with the vault's
    genesis floor, credit receipt `r` (fresh or owned by `u`). fix1: at genesis (`S = 0`) the
    senior claim RESETS to `a` (tag 75, v16_program.rs:32676 — orphaned claim dust stays with the
    junior; review P1-1), and the deposit grows the pot's available principal (review P1-3). -/
def seniorDeposit (w : World) (u r : Key) (a : Nat) : Option World :=
  if a ≤ w.tok u ∧ (w.rcptOwner r = u ∨ w.rcptShares r = 0) then
    match seniorDepositV22 w.tv.gfloor w.Vv w.tv.claim a w.tv.S with
    | none => none
    | some (m, S') =>
        some { w with
          core := w.core.deposit a
          tv := { w.tv with claim := (if w.tv.S = 0 then a else w.tv.claim + a), S := S',
                            owned := w.tv.owned + m, potAvail := w.tv.potAvail + a }
          tok := upd w.tok u (w.tok u - a)
          rcptOwner := upd w.rcptOwner r u
          rcptShares := upd w.rcptShares r (w.rcptShares r + m) }
  else none

/-- Senior payout for burning `sh` shares. -/
def World.payout (w : World) (sh : Nat) : Nat := sh * w.senior / w.tv.S

/-- Principal portion drawn from the pot (`live_bound_principal_portion = min(payout, avail)`). -/
def World.principal (w : World) (sh : Nat) : Nat := min (w.payout sh) w.tv.potAvail
/-- Rust `earnings_portion = atoms - principal_portion` (the LP's slice of the payout). -/
def World.earningsPortion (w : World) (sh : Nat) : Nat := w.payout sh - w.principal sh

/-- Rust `gross_consumed = ceil(earnings_portion * 10_000 / fee_share_bps)` (0 when
    `earnings_portion = 0`; v16_program.rs:34062-34108, bug-fix of 89382f1). fix1 (review P0-1):
    v3 used `earnings_portion` here. With `fee_share = 0` and `ep > 0` Rust refuses
    (`VaultLpRedeemNeedsRecall`); that case is excluded by `earnOk`, so the value is irrelevant. -/
def World.gross (w : World) (sh : Nat) : Nat :=
  if w.earningsPortion sh = 0 then 0
  else (w.earningsPortion sh * BPS + w.tv.feeShare - 1) / w.tv.feeShare

/-- Earnings-side admission (fix1, review P1-2): `ep > 0 → fee_share > 0` (else refused, needs
    recall), `fee_share ≤ 10000` (`lp_vault_nav_atoms_floored` fails closed), and the gross chunk
    is available (`earnW + gross ≤ earn`: the earnings availability gate / checked_sub). -/
abbrev World.earnOk (w : World) (sh : Nat) : Prop :=
  (w.earningsPortion sh = 0 ∨ 0 < w.tv.feeShare) ∧ w.tv.feeShare ≤ BPS ∧
  w.tv.earnW + w.gross sh ≤ w.tv.earn

/-- Liquidity / recall condition of a redemption: positive payout (`atoms == 0` refused,
    `LpVaultZeroAmount`, v16:34035), core liquidity `payout ≤ free`, earnings admission. -/
abbrev World.liquid (w : World) (sh : Nat) : Prop :=
  0 < w.payout sh ∧ w.payout sh ≤ w.free ∧ w.earnOk sh

/-- Full guard of the core redemption (fix1: adds `0 < S ∧ sh ≤ S` — `senior_atoms_for_redemption`
    fails closed, vault_lp_v18.rs:145 — and `liquid`). -/
abbrev World.redeemGuard (w : World) (u r : Key) (sh : Nat) : Prop :=
  w.rcptOwner r = u ∧ 0 < sh ∧ sh ≤ w.rcptShares r ∧ 0 < w.tv.S ∧ sh ≤ w.tv.S ∧ w.liquid sh

/-- UNGATED senior redemption core (V2.2 has no dead-share redemption guard — dead supply is
    unowned): payout `floor(sh * senior / S)`, refused only by `redeemGuard`. Books the pot
    reading (principal out, GROSS earnings withdrawn). -/
def seniorRedeem (w : World) (u r : Key) (sh : Nat) : Option World :=
  if w.redeemGuard u r sh then
    some { w with
      core := w.core.withdraw (w.payout sh)
      tv := { w.tv with claim := w.tv.claim - sh * w.tv.claim / w.tv.S, S := w.tv.S - sh,
                        owned := w.tv.owned - sh, potAvail := w.tv.potAvail - w.principal sh,
                        earnW := w.tv.earnW + w.gross sh }
      tok := upd w.tok u (w.tok u + w.payout sh)
      rcptShares := upd w.rcptShares r (w.rcptShares r - sh) }
  else none

/-! ### v3 Decision 2 — tag-77 OI-reservation gate (`execute_redemption_oi_reservation_check`,
    v16_program.rs:33508, call :34301) -/

/-- `nav_post = lp_vault_nav_atoms_floored(available_pre - principal, earnings,
    earnings_withdrawn + gross_consumed, 0, 0, fee_share_bps)` = available principal after the
    exit + floor(net earnings * fee_share / 10000). The subtractions cannot truncate on an
    admitted redemption: principal ≤ available by `min`, `earnW + gross ≤ earn` by `earnOk`. -/
def World.navPost (w : World) (sh : Nat) : Nat :=
  (w.tv.potAvail - w.principal sh) + (w.tv.earn - (w.tv.earnW + w.gross sh)) * w.tv.feeShare / BPS

/-- `covered = nav_post * BOUND_SCALE * threshold_bps / 10000`. -/
def World.covered (w : World) (sh : Nat) : Nat := w.navPost sh * w.tv.scale * w.tv.thr / BPS

/-- `outstanding_post = bucket.valid_liened_backing_num` (independent of the redemption). -/
abbrev World.outstandingPost (w : World) (_sh : Nat) : Nat := w.tv.outstanding

/-- Gate evaluated iff `threshold ≠ 0 ∧ ¬bound_resolved_withdraw`. -/
abbrev World.gateActive (w : World) : Prop := w.tv.thr ≠ 0 ∧ w.tv.bResolved = false

/-- The gate refuses iff active and `covered < outstanding_post`. -/
abbrev World.gateBinds (w : World) (sh : Nat) : Prop :=
  w.gateActive ∧ w.covered sh < w.outstandingPost sh

/-- **The shipped V2.2 senior redemption** (v3): the OI-reservation gate, then the core. -/
def seniorRedeemG (w : World) (u r : Key) (sh : Nat) : Option World :=
  if w.gateBinds sh then none else seniorRedeem w u r sh

/-- Junior (creator) top-up: tokens from the creator into the vault portfolio; claim unchanged. -/
def juniorDeposit (w : World) (u : Key) (a : Nat) : Option World :=
  if u = w.tv.creator ∧ a ≤ w.tok u then
    some { w with core := w.core.deposit a, tok := upd w.tok u (w.tok u - a) }
  else none

/-- Junior (creator) withdrawal: port gate `juniorWithdrawAllowed` (backing cover = `V_v`) plus
    core liquidity. -/
def juniorWithdraw (w : World) (u : Key) (a : Nat) : Option World :=
  if u = w.tv.creator ∧ juniorWithdrawAllowed w.Vv w.tv.claim w.Vv a w.tv.floorBps = true ∧
      a ≤ w.free then
    some { w with core := w.core.withdraw a, tok := upd w.tok u (w.tok u + a) }
  else none

inductive Op
  | seniorDeposit (u r : Key) (a : Nat)
  | seniorRedeem (u r : Key) (sh : Nat)
  | juniorDeposit (u : Key) (a : Nat)
  | juniorWithdraw (u : Key) (a : Nat)

def Op.signer : Op → Key
  | .seniorDeposit u _ _ => u
  | .seniorRedeem u _ _ => u
  | .juniorDeposit u _ => u
  | .juniorWithdraw u _ => u

/-- The single receipt an op may write (`none` for junior ops: they write no receipt). -/
def Op.rcpt? : Op → Option Key
  | .seniorDeposit _ r _ => some r
  | .seniorRedeem _ r _ => some r
  | _ => none

def step (w : World) : Op → Option World
  | .seniorDeposit u r a => seniorDeposit w u r a
  | .seniorRedeem u r sh => seniorRedeemG w u r sh
  | .juniorDeposit u a => juniorDeposit w u a
  | .juniorWithdraw u a => juniorWithdraw w u a

/-! ===========================================================================
    SECTION 2: helper lemmas (all proved)
    =========================================================================== -/

/-- Non-deprecated `if`-elimination helper (proved). -/
theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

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

theorem rcpt_le_owned (w : World) (hI : WInv w) (r : Key) : w.rcptShares r ≤ w.tv.owned := by
  have := hI.2.2.1 [r] (by simp)
  simpa using this

theorem payout_le_free_le_cVault (w : World) (sh : Nat) (h : w.payout sh ≤ w.free) :
    w.payout sh ≤ w.core.cVault := by
  unfold World.free at h; omega

/-! ===========================================================================
    SECTION 3: D1 — conservation tie
    =========================================================================== -/

theorem core_deposit_inv (c : Core) (a : Nat) (h : c.Inv) : (c.deposit a).Inv := by
  unfold Core.Inv Core.deposit at *; simp only; omega

theorem core_withdraw_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.cVault) :
    (c.withdraw a).Inv := by
  unfold Core.Inv Core.withdraw at *; simp only; omega

/-- Token-flow identity for one handler: the signer's token balance and `T_actual` move by
    exactly opposite amounts and every other token account is untouched. -/
def TokFlow (w w' : World) (u : Key) : Prop :=
  w'.tok u + w'.core.T = w.tok u + w.core.T ∧ ∀ k, k ≠ u → w'.tok k = w.tok k

/-- Value only moves between the vault portfolio's capital and `T_actual` 1:1. -/
def VaultFlow (w w' : World) : Prop :=
  w'.core.T + w.core.cVault = w.core.T + w'.core.cVault ∧
  w'.core.V + w.core.cVault = w.core.V + w'.core.cVault

/-- Supply bookkeeping of the V2.2 processor mint: `S' = S + minted (+ F dead at genesis)`. -/
theorem seniorDepositV22_supply (F V C a S m S' : Nat)
    (h : seniorDepositV22 F V C a S = some (m, S')) :
    S' = S + m + (if S = 0 then F else 0) ∧ 0 < m := by
  unfold seniorDepositV22 at h
  by_cases hi : seniorImpaired V C = true
  · simp [hi] at h
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    unfold seniorMintProc at h
    cases hv : seniorMintV22 a S C with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨sh, x⟩ := p
      simp only [hv] at h
      by_cases h0 : sh = 0
      · simp [h0] at h
      · by_cases hS : S = 0
        · by_cases hF : F < sh
          · simp only [h0, hS, hF, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; simp only [hS, ↓reduceIte]; omega
          · simp [h0, hS, hF] at h
        · simp only [h0, hS, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp [hS], Nat.pos_of_ne_zero h0⟩

theorem seniorDeposit_spec (w w' : World) (u r : Key) (a : Nat) (hI : WInv w)
    (h : seniorDeposit w u r a = some w') :
    WInv w' ∧ TokFlow w w' u ∧ VaultFlow w w' ∧ w'.core = w.core.deposit a ∧
    (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold seniorDeposit at h
  split at h
  · rename_i hg
    have hga := hg.1
    split at h
    · exact absurd h (by simp)
    · rename_i m S' hdep
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hC, hS, hR, _, hE⟩ := hI
      have hsup2 := seniorDepositV22_supply _ _ _ _ _ _ _ hdep
      refine ⟨⟨core_deposit_inv _ _ hC, ?_, ?_, fun h0 => ?_, hE⟩, ⟨?_, ?_⟩, ?_, rfl,
        fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk⟩⟩
      · -- genesis dead-share floor (`gfloor`)
        have hsup := hsup2.1
        right; simp only
        by_cases hS0 : w.tv.S = 0
        · simp only [hS0, ↓reduceIte] at hsup
          rcases hS with ⟨_, ho⟩ | ho <;> omega
        · simp only [hS0, ↓reduceIte] at hsup
          rcases hS with ⟨h0, _⟩ | ho
          · exact absurd h0 hS0
          · omega
      · intro ks hnd
        have hs := sum_upd w.rcptShares r (w.rcptShares r + m) ks hnd
        have hk := hR ks hnd
        simp only
        by_cases hr : r ∈ ks
        · simp only [hr, ↓reduceIte] at hs; omega
        · simp only [hr, ↓reduceIte] at hs; omega
      · -- a deposit leaves S' > 0, so the orphan-claim clause is vacuous
        simp only at h0; have := hsup2.1; have := hsup2.2; omega
      · simp only [Core.deposit, upd_same]; omega
      · intro k hk; simp only [upd_ne _ _ hk]
      · simp only [VaultFlow, Core.deposit]; omega
  · exact absurd h (by simp)

theorem seniorRedeem_spec (w w' : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (h : seniorRedeem w u r sh = some w') :
    WInv w' ∧ TokFlow w w' u ∧ VaultFlow w w' ∧ w'.core = w.core.withdraw (w.payout sh) ∧
    w'.tok u = w.tok u + w.payout sh ∧
    (∀ k, k ≠ r → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  unfold seniorRedeem at h
  split at h
  · rename_i hg
    obtain ⟨_, hpos, hsh, hS0, hshS, _, hpay, _, _, hE3⟩ := hg
    simp only [Option.some.injEq] at h; subst h
    have hown : w.rcptShares r ≤ w.tv.owned := rcpt_le_owned w hI r
    obtain ⟨hC, hS, hR, _, _⟩ := hI
    have hpc := payout_le_free_le_cVault w sh hpay
    refine ⟨⟨core_withdraw_inv _ _ hC hpc, ?_, ?_, fun h0 => ?_, hE3⟩, ⟨?_, ?_⟩, ?_, rfl,
      upd_same _ _ _, fun k hk => ⟨upd_ne _ _ hk, rfl⟩⟩
    · right; simp only
      rcases hS with ⟨h0, h1⟩ | ho
      · omega
      · omega
    · intro ks hnd
      have hs := sum_upd w.rcptShares r (w.rcptShares r - sh) ks hnd
      simp only
      by_cases hr : r ∈ ks
      · have hk := hR ks hnd
        simp only [hr, ↓reduceIte] at hs; omega
      · have hk := hR (r :: ks) (List.nodup_cons.mpr ⟨hr, hnd⟩)
        simp only [hr, ↓reduceIte, List.map_cons, List.sum_cons] at hs hk; omega
    · -- full exit (sh = S) removes the whole claim: no orphaned claim
      simp only at h0 ⊢
      have hshe : sh = w.tv.S := by omega
      rw [hshe, Nat.mul_div_cancel_left _ hS0, Nat.sub_self]
    · have hT : w.payout sh ≤ w.core.T := by
        have := hC.1; have := hC.2; omega
      simp only [Core.withdraw, upd_same]; omega
    · intro k hk; simp only [upd_ne _ _ hk]
    · have := hC.1; have := hC.2; simp only [VaultFlow, Core.withdraw]; omega
  · exact absurd h (by simp)

theorem juniorDeposit_spec (w w' : World) (u : Key) (a : Nat) (hI : WInv w)
    (h : juniorDeposit w u a = some w') :
    WInv w' ∧ TokFlow w w' u ∧ VaultFlow w w' ∧ w'.tv = w.tv ∧
    w'.rcptShares = w.rcptShares ∧ w'.rcptOwner = w.rcptOwner ∧ w'.core = w.core.deposit a := by
  unfold juniorDeposit at h
  split at h
  · rename_i hg
    have hga := hg.2
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hS, hR, hZ, hE⟩ := hI
    refine ⟨⟨core_deposit_inv _ _ hC, hS, hR, hZ, hE⟩, ⟨?_, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
    · simp only [Core.deposit, upd_same]; omega
    · intro k hk; simp only [upd_ne _ _ hk]
    · simp only [VaultFlow, Core.deposit]; omega
  · exact absurd h (by simp)

theorem juniorWithdraw_spec (w w' : World) (u : Key) (a : Nat) (hI : WInv w)
    (h : juniorWithdraw w u a = some w') :
    WInv w' ∧ TokFlow w w' u ∧ VaultFlow w w' ∧ w'.tv = w.tv ∧
    w'.rcptShares = w.rcptShares ∧ w'.rcptOwner = w.rcptOwner ∧ w'.core = w.core.withdraw a ∧
    -- C1 tie: the junior cannot pull below the senior claim + floor; the senior stays whole
    w.tv.claim + w.tv.claim * w.tv.floorBps / BPS ≤ w'.Vv ∧ (split w'.Vv w'.tv.claim).1 = w'.tv.claim := by
  unfold juniorWithdraw at h
  split at h
  · rename_i hg
    obtain ⟨_, hgate, hfree⟩ := hg
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hC, hS, hR, hZ, hE⟩ := hI
    have hc1 := junior_withdraw_keeps_floor _ _ _ _ _ hgate
    have ha : a ≤ w.core.cVault := by unfold World.free at hfree; omega
    refine ⟨⟨core_withdraw_inv _ _ hC ha, hS, hR, hZ, hE⟩, ⟨?_, ?_⟩, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have hT : a ≤ w.core.T := by have := hC.1; have := hC.2; omega
      simp only [Core.withdraw, upd_same]; omega
    · intro k hk; simp only [upd_ne _ _ hk]
    · have := hC.1; have := hC.2; simp only [VaultFlow, Core.withdraw]; omega
    · simp only [World.Vv, Core.withdraw]; exact hc1.2.2.2.1
    · simp only [World.Vv, Core.withdraw]; exact hc1.2.2.2.2
  · exact absurd h (by simp)

/-- The core redemption succeeds whenever its guard holds, paying exactly `payout sh`. -/
theorem seniorRedeem_ok (w : World) (u r : Key) (sh : Nat) (hg : w.redeemGuard u r sh) :
    ∃ w', seniorRedeem w u r sh = some w' ∧ w'.tok u = w.tok u + w.payout sh := by
  unfold seniorRedeem
  rw [ite_pos' hg]
  exact ⟨_, rfl, upd_same _ _ _⟩

/-- Under the invariant, a burn `0 < sh ≤ receipt shares` satisfies the supply range guard. -/
theorem S_guards (w : World) (hI : WInv w) (r : Key) (sh : Nat) (hPos : 0 < sh)
    (hLe : sh ≤ w.rcptShares r) : 0 < w.tv.S ∧ sh ≤ w.tv.S := by
  have h1 := rcpt_le_owned w hI r
  rcases hI.2.1 with ⟨_, h0⟩ | ho <;> omega

/-- Guard from the invariant + owner/range + liquidity. -/
theorem redeemGuard_of (w : World) (hI : WInv w) (u r : Key) (sh : Nat)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r) (hLiq : w.liquid sh) :
    w.redeemGuard u r sh :=
  let h := S_guards w hI r sh hPos hLe
  ⟨hOwn, hPos, hLe, h.1, h.2, hLiq⟩

theorem payout_mono (w : World) {a b : Nat} (h : a ≤ b) : w.payout a ≤ w.payout b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem earningsPortion_mono (w : World) {a b : Nat} (h : a ≤ b) :
    w.earningsPortion a ≤ w.earningsPortion b := by
  have hp := payout_mono w h
  unfold World.earningsPortion World.principal; omega

/-- `gross_consumed` is monotone in the burn (ceil of a monotone quantity). -/
theorem gross_mono (w : World) {a b : Nat} (h : a ≤ b) : w.gross a ≤ w.gross b := by
  have he := earningsPortion_mono w h
  unfold World.gross
  by_cases ha : w.earningsPortion a = 0
  · simp only [ha, ↓reduceIte]; exact Nat.zero_le _
  · have hb : w.earningsPortion b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_right BPS he
    omega

/-- Earnings admission is downward closed in the burn. -/
theorem earnOk_mono (w : World) {a b : Nat} (h : a ≤ b) (hb : w.earnOk b) : w.earnOk a := by
  obtain ⟨h1, h2, h3⟩ := hb
  have he := earningsPortion_mono w h
  have hg := gross_mono w h
  refine ⟨?_, h2, by omega⟩
  rcases h1 with h1 | h1
  · left; omega
  · exact Or.inr h1

/-- A successful GATED redemption is the ungated core redemption (the gate only refuses). -/
theorem seniorRedeemG_some {w w' : World} {u r : Key} {sh : Nat}
    (h : seniorRedeemG w u r sh = some w') : seniorRedeem w u r sh = some w' := by
  unfold seniorRedeemG at h
  by_cases hb : w.gateBinds sh
  · simp [hb] at h
  · rwa [ite_neg' hb] at h

/-- **D1 `d1_conservation_tie`**: every M1 handler, from a state satisfying the satellite
    invariant (which contains Toly's `C + I + R + S + F = V ∧ V ≤ T_actual`), produces a state
    satisfying it again; value moves only between the vault portfolio's capital and the signer's
    token account, 1:1 through `T_actual`. -/
theorem d1_conservation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    WInv w' ∧ w'.core.Inv ∧ TokFlow w w' op.signer ∧ VaultFlow w w' := by
  cases op with
  | seniorDeposit u r a =>
    obtain ⟨h1, h2, h3, _⟩ := seniorDeposit_spec w w' u r a hI h; exact ⟨h1, h1.1, h2, h3⟩
  | seniorRedeem u r sh =>
    obtain ⟨h1, h2, h3, _⟩ := seniorRedeem_spec w w' u r sh hI (seniorRedeemG_some h)
    exact ⟨h1, h1.1, h2, h3⟩
  | juniorDeposit u a =>
    obtain ⟨h1, h2, h3, _⟩ := juniorDeposit_spec w w' u a hI h; exact ⟨h1, h1.1, h2, h3⟩
  | juniorWithdraw u a =>
    obtain ⟨h1, h2, h3, _⟩ := juniorWithdraw_spec w w' u a hI h; exact ⟨h1, h1.1, h2, h3⟩

/-- Trace form of D1: any finite sequence of M1 handlers preserves the invariant. -/
def runOps : World → List Op → Option World
  | w, [] => some w
  | w, o :: os => match step w o with
    | none => none
    | some w' => runOps w' os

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
    SECTION 4: D2 / D3 — footprint, isolation, insurance
    =========================================================================== -/

/-- Everything a handler must leave alone: all core fields except the vault portfolio's
    capital, `V`, `T`; every other portfolio; every market and its insurance. -/
def CoreFrame (c c' : Core) : Prop :=
  c'.cOthers = c.cOthers ∧ c'.I = c.I ∧ c'.R = c.R ∧ c'.S = c.S ∧ c'.F = c.F ∧
  c'.pfl = c.pfl ∧ c'.insMkt = c.insMkt ∧ c'.mkt = c.mkt

theorem deposit_frame (c : Core) (a : Nat) : CoreFrame c (c.deposit a) := by
  simp [CoreFrame, Core.deposit]
theorem withdraw_frame (c : Core) (a : Nat) : CoreFrame c (c.withdraw a) := by
  simp [CoreFrame, Core.withdraw]

/-- **D2 `d2_isolation_tie`** (WritesWithin, Thm-5 style): an M1 handler writes only
    {vault portfolio capital, `V`, `T`} in the core, the vault books, the ONE receipt named by the
    instruction (none for junior handlers), and the signer's token account. Every other portfolio,
    every market and per-market insurance, every other receipt and every other token account is
    byte-for-byte (field-for-field) unchanged. -/
theorem d2_isolation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    CoreFrame w.core w'.core ∧
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
    (∀ k, op.rcpt? ≠ some k → w'.rcptShares k = w.rcptShares k ∧ w'.rcptOwner k = w.rcptOwner k) := by
  have hTok := (d1_conservation_tie w w' op hI h).2.2.1.2
  refine ⟨?_, hTok, ?_⟩
  · cases op with
    | seniorDeposit u r a => rw [(seniorDeposit_spec w w' u r a hI h).2.2.2.1]; exact deposit_frame _ _
    | seniorRedeem u r sh => rw [(seniorRedeem_spec w w' u r sh hI (seniorRedeemG_some h)).2.2.2.1]; exact withdraw_frame _ _
    | juniorDeposit u a => rw [(juniorDeposit_spec w w' u a hI h).2.2.2.2.2.2]; exact deposit_frame _ _
    | juniorWithdraw u a =>
      rw [(juniorWithdraw_spec w w' u a hI h).2.2.2.2.2.2.1]; exact withdraw_frame _ _
  · intro k hk
    cases op with
    | seniorDeposit u r a =>
      exact (seniorDeposit_spec w w' u r a hI h).2.2.2.2 k (fun e => hk (by simp [Op.rcpt?, e]))
    | seniorRedeem u r sh =>
      exact (seniorRedeem_spec w w' u r sh hI (seniorRedeemG_some h)).2.2.2.2.2 k (fun e => hk (by simp [Op.rcpt?, e]))
    | juniorDeposit u a =>
      have := (juniorDeposit_spec w w' u a hI h); rw [this.2.2.2.2.1, this.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩
    | juniorWithdraw u a =>
      have := (juniorWithdraw_spec w w' u a hI h); rw [this.2.2.2.2.1, this.2.2.2.2.2.1]; exact ⟨rfl, rfl⟩

/-- **D3 `d3_insurance_untouched`**: no M1 handler changes aggregate insurance `I` or any
    market's insurance, along any trace. M1 has NO path that draws insurance. -/
theorem d3_insurance_untouched (ops : List Op) :
    ∀ w w', WInv w → runOps w ops = some w' → w'.core.I = w.core.I ∧ w'.core.insMkt = w.core.insMkt := by
  induction ops with
  | nil => intro w w' _ h; simp only [runOps, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | cons o os ih =>
    intro w w' hI h
    simp only [runOps] at h
    cases hs : step w o with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      have hf := (d2_isolation_tie w w1 o hI hs).1
      have := ih w1 w' (d1_conservation_tie w w1 o hI hs).1 h
      exact ⟨this.1.trans hf.2.1, this.2.trans hf.2.2.2.2.2.2.1⟩

/-! ===========================================================================
    SECTION 5: D4 — can_always_withdraw tie
    =========================================================================== -/

/-- **D4 (v2) `d4_senior_can_always_redeem` — SUPERSEDED by v3 G3 for the shipped handler.**
    Still PROVED, but now about the UNGATED core `seniorRedeem` (= the Thm-4a-compliant
    alternative, OI threshold 0, cf. `seniorRedeemG_thr0`): a receipt owner burning
    `0 < sh ≤ receipt shares` is refused ONLY if the payout exceeds the vault portfolio's free
    capital; the junior floor / senior impairment are NOT gates on seniors. -/
theorem d4_senior_can_always_redeem (w : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r)
    (hLiq : w.liquid sh) :
    ∃ w', seniorRedeem w u r sh = some w' ∧ w'.tok u = w.tok u + w.payout sh ∧
      w.payout sh * w.tv.S ≤ sh * w.senior := by
  obtain ⟨w', h1, h2⟩ := seniorRedeem_ok w u r sh (redeemGuard_of w hI u r sh hOwn hPos hLe hLiq)
  exact ⟨w', h1, h2, Nat.div_mul_le_self _ _⟩

/-- Pure lemma: a maximal admissible burn exists. -/
theorem max_burn (v S f : Nat) : ∀ sh, ∃ sh' ≤ sh, sh' * v / S ≤ f ∧ (sh' = sh ∨ f < (sh' + 1) * v / S) := by
  intro sh
  induction sh with
  | zero => exact ⟨0, Nat.le_refl 0, by simp, Or.inl rfl⟩
  | succ k ih =>
    by_cases hk : (k + 1) * v / S ≤ f
    · exact ⟨k + 1, Nat.le_refl _, hk, Or.inl rfl⟩
    · obtain ⟨sh', hle, hf, hor⟩ := ih
      refine ⟨sh', Nat.le_succ_of_le hle, hf, Or.inr ?_⟩
      rcases hor with rfl | hlt
      · omega
      · exact hlt

/-- **D4 `d4_senior_redeem_near_max`**: a receipt owner can ALWAYS take (in one redemption, or
    nothing if a single share is worth more than the free capital) a payout `p` with
    `p ≤ min(entitlement, free)` and `min(entitlement, free) ≤ p + senior/S + 1`, where
    `entitlement` is the payout of the whole receipt. -/
theorem d4_senior_redeem_near_max (w : World) (u r : Key) (hI : WInv w) (hOwn : w.rcptOwner r = u)
    (hE : w.earnOk (w.rcptShares r)) :
    ∃ sh ≤ w.rcptShares r,
      (sh = 0 ∨ w.payout sh = 0 ∨
        ∃ w', seniorRedeem w u r sh = some w' ∧ w'.tok u = w.tok u + w.payout sh) ∧
      w.payout sh ≤ min (w.payout (w.rcptShares r)) w.free ∧
      min (w.payout (w.rcptShares r)) w.free ≤ w.payout sh + w.senior / w.tv.S + 1 := by
  obtain ⟨sh, hle, hf, hor⟩ := max_burn w.senior w.tv.S w.free (w.rcptShares r)
  have hmono : w.payout sh ≤ w.payout (w.rcptShares r) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ hle)
  refine ⟨sh, hle, ?_, ?_, ?_⟩
  · by_cases h0 : sh = 0
    · exact Or.inl h0
    · by_cases hp0 : w.payout sh = 0
      · exact Or.inr (Or.inl hp0)
      · obtain ⟨w', h1, h2, _⟩ := d4_senior_can_always_redeem w u r sh hI hOwn (by omega) hle
          ⟨Nat.pos_of_ne_zero hp0, hf, earnOk_mono w hle hE⟩
        exact Or.inr (Or.inr ⟨w', h1, h2⟩)
  · exact Nat.le_min.mpr ⟨hmono, hf⟩
  · rcases hor with rfl | hlt
    · have : min (w.payout (w.rcptShares r)) w.free ≤ w.payout (w.rcptShares r) :=
        Nat.min_le_left _ _
      exact Nat.le_trans this (Nat.le_succ_of_le (Nat.le_add_right _ _))
    · -- one more share overshoots free; (sh+1)*v/S ≤ sh*v/S + v/S + 1
      have hS : 0 < w.tv.S ∨ w.tv.S = 0 := by omega
      rcases hS with hS | hS
      · have hb := (floor_add_bounds (sh * w.senior) w.senior w.tv.S hS).2
        rw [show sh * w.senior + w.senior = (sh + 1) * w.senior by
          rw [Nat.add_mul, Nat.one_mul]] at hb
        have : min (w.payout (w.rcptShares r)) w.free ≤ w.free := Nat.min_le_right _ _
        unfold World.payout at *; omega
      · simp [hS] at hlt

/-! ===========================================================================
    SECTION 5b: AMENDMENT v3 DECISION 2 — OI-reservation gate (G1–G4)
    DEPARTURE from Toly Thm 4a `can_always_withdraw`.
    fix1: `gross` is Rust `gross_consumed` (review P0-1); the redemption guard carries V2.2's
    zero-payout / supply-range / earnings refusals (review P1-2), collected in `World.liquid`
    ("liquidity / recall condition"). SCOPE (review P2-5): "nothing else refuses" is within this
    4-op satellite model. Full V2.2 tag 77 also refuses on cooldown, market mode / terminal-flat,
    harvest / residual / price-lag / pending-draw prerequisites, Wave-A `min_payout` and
    `dip_floor`, and the post-gate source-credit watermark (`EarnExitWouldUnderBackClaims`);
    Toly's core replaces those buckets here. Unmodelled, not claimed.
    =========================================================================== -/

/-- **G1 `oi_gate_exact`** (fix1 restatement, logged): for a receipt owner burning
    `0 < sh ≤ receipt shares` in an invariant state, the shipped redemption fails EXACTLY for a
    liquidity/recall shortfall (`¬ liquid`: zero payout, `payout > free`, or earnings not
    admissible) OR the OI gate binding. -/
theorem oi_gate_exact (w : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r) :
    seniorRedeemG w u r sh = none ↔
      ¬ w.liquid sh ∨ (w.gateActive ∧ w.covered sh < w.outstandingPost sh) := by
  unfold seniorRedeemG
  by_cases hb : w.gateBinds sh
  · rw [ite_pos' hb]; exact ⟨fun _ => Or.inr hb, fun _ => rfl⟩
  · rw [ite_neg' hb]
    by_cases hl : w.liquid sh
    · obtain ⟨w', h1, _⟩ := seniorRedeem_ok w u r sh (redeemGuard_of w hI u r sh hOwn hPos hLe hl)
      rw [h1]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro (h | h)
        · exact absurd hl h
        · exact absurd h hb
    · unfold seniorRedeem
      rw [ite_neg' (fun hg => hl hg.2.2.2.2.2)]
      exact ⟨fun _ => Or.inl hl, fun _ => rfl⟩

/-- **G1 in the frozen shape**: when the payout is positive and the earnings leg is admissible,
    the refusal is EXACTLY `payout > free` or the gate binding (Amendment v3 wording). -/
theorem oi_gate_exact_frozen (w : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r)
    (hP : 0 < w.payout sh) (hE : w.earnOk sh) :
    seniorRedeemG w u r sh = none ↔
      ¬ (w.payout sh ≤ w.free) ∨ (w.gateActive ∧ w.covered sh < w.outstandingPost sh) := by
  rw [oi_gate_exact w u r sh hI hOwn hPos hLe]
  constructor
  · rintro (h | h)
    · left; intro hf; exact h ⟨hP, hf, hE⟩
    · exact Or.inr h
  · rintro (h | h)
    · left; intro hl; exact h hl.2.1
    · exact Or.inr h

/-- **G2 `oi_gate_binds_only_with_real_oi`**: the gate binds only with real liened OI
    (`outstanding_post > 0`) and a nonzero threshold. -/
theorem oi_gate_binds_only_with_real_oi (w : World) (sh : Nat)
    (h : w.gateActive ∧ w.covered sh < w.outstandingPost sh) :
    0 < w.outstandingPost sh ∧ w.tv.thr ≠ 0 :=
  ⟨by omega, h.1.1⟩

/-- G2 corollary: with zero liened OI the gated redemption IS the ungated core. -/
theorem seniorRedeemG_no_oi (w : World) (u r : Key) (sh : Nat) (h0 : w.tv.outstanding = 0) :
    seniorRedeemG w u r sh = seniorRedeem w u r sh := by
  unfold seniorRedeemG
  rw [ite_neg' (fun hb => by have := (oi_gate_binds_only_with_real_oi w sh hb).1; simp_all)]

/-- Spec-compliant alternative: threshold 0 disables the gate (restores the Thm-4a handler). -/
theorem seniorRedeemG_thr0 (w : World) (u r : Key) (sh : Nat) (h0 : w.tv.thr = 0) :
    seniorRedeemG w u r sh = seniorRedeem w u r sh := by
  unfold seniorRedeemG
  rw [ite_neg' (fun hb => hb.1.1 h0)]

/-- **G3 `weaker_withdraw_liveness`** (DEPARTURE): a receipt owner whose redemption is liquid
    (positive payout ≤ free, earnings admissible) redeems, UNLESS the OI gate binds. -/
theorem weaker_withdraw_liveness (w : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r)
    (hLiq : w.liquid sh) :
    (∃ w', seniorRedeemG w u r sh = some w' ∧ w'.tok u = w.tok u + w.payout sh) ∨
      (w.gateActive ∧ w.covered sh < w.outstandingPost sh) := by
  by_cases hb : w.gateBinds sh
  · exact Or.inr hb
  · left
    unfold seniorRedeemG
    rw [ite_neg' hb]
    exact seniorRedeem_ok w u r sh (redeemGuard_of w hI u r sh hOwn hPos hLe hLiq)

/-! ### Monotonicity of the gate in the burn size -/

theorem navPost_antitone (w : World) {a b : Nat} (h : a ≤ b) : w.navPost b ≤ w.navPost a := by
  have hp := payout_mono w h
  have hg := gross_mono w h
  unfold World.navPost World.principal
  apply Nat.add_le_add
  · omega
  · apply Nat.div_le_div_right
    apply Nat.mul_le_mul_right
    omega

/-- **G4a (part 1)**: `covered` is non-increasing in `sh`; `outstanding_post` does not depend on
    `sh`. -/
theorem covered_antitone (w : World) {a b : Nat} (h : a ≤ b) :
    w.covered b ≤ w.covered a ∧ w.outstandingPost a = w.outstandingPost b :=
  ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (navPost_antitone w h))),
   rfl⟩

/-- Binding is upward closed in the burn size. -/
theorem gateBinds_mono (w : World) {a b : Nat} (h : a ≤ b) (hb : w.gateBinds a) :
    w.gateBinds b :=
  ⟨hb.1, Nat.lt_of_le_of_lt (covered_antitone w h).1 hb.2⟩

/-- Pure lemma: a first point where a predicate holds (no `Nat.find` needed). -/
theorem first_true (p : Nat → Prop) [DecidablePred p] :
    ∀ n, p n → ∃ m ≤ n, p m ∧ (m = 0 ∨ ¬ p (m - 1)) := by
  intro n
  induction n with
  | zero => intro h; exact ⟨0, Nat.le_refl 0, h, Or.inl rfl⟩
  | succ k ih =>
    intro h
    by_cases hk : p k
    · obtain ⟨m, hm, hpm, hor⟩ := ih hk
      exact ⟨m, Nat.le_succ_of_le hm, hpm, hor⟩
    · exact ⟨k + 1, Nat.le_refl _, h, Or.inr (by simpa using hk)⟩

/-- **G4a `partial_exit_always_available`** (fix1: strengthened per review P2-3, and adjusted for
    the zero-payout refusal per P1-2; logged). If the gate binds at `sh` (redemption otherwise
    liquid), there is `sh' < sh` such that
      * EVERY burn `k > sh'` is refused by the gate (not only those `≤ sh`);
      * if `sh' > 0`, the gate binds at NO `k ≤ sh'`;
      * `sh' > 0` whenever the gate does not bind at one share;
      * and `sh' = 0`, or the payout at `sh'` is 0 (dust: V2.2 refuses), or the owner CAN redeem
        `sh'` now.
    `sh' = 0` is real: `oi_gate_blocks_every_exit`. -/
theorem partial_exit_always_available (w : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hOwn : w.rcptOwner r = u) (hPos : 0 < sh) (hLe : sh ≤ w.rcptShares r)
    (hLiq : w.liquid sh) (hBind : w.gateBinds sh) :
    ∃ sh' < sh, (∀ k, sh' < k → seniorRedeemG w u r k = none) ∧
      (0 < sh' → ∀ k ≤ sh', ¬ w.gateBinds k) ∧
      (¬ w.gateBinds 1 → 0 < sh') ∧
      (sh' = 0 ∨ w.payout sh' = 0 ∨ ∃ w', seniorRedeemG w u r sh' = some w' ∧
        w'.tok u = w.tok u + w.payout sh') := by
  obtain ⟨m, hm, hbm, hor⟩ := first_true (fun k => w.gateBinds k) sh hBind
  have hrefuse : ∀ k, m ≤ k → seniorRedeemG w u r k = none := fun k hk => by
    unfold seniorRedeemG; rw [ite_pos' (gateBinds_mono w hk hbm)]
  rcases hor with h0 | hprev
  · subst h0
    exact ⟨0, hPos, fun k _ => hrefuse k (Nat.zero_le k), fun h => absurd h (Nat.lt_irrefl 0),
      fun h1 => absurd (gateBinds_mono w (Nat.zero_le 1) hbm) h1, Or.inl rfl⟩
  · have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exact absurd hbm hprev
      · exact h
    refine ⟨m - 1, by omega, fun k hk => hrefuse k (by omega),
      fun _ k hk hbk => hprev (gateBinds_mono w hk hbk), fun h1 => ?_, ?_⟩
    · -- m ≥ 2, else the gate would bind at 1
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · exact absurd (gateBinds_mono w (show m ≤ 1 by omega) hbm) h1
      · omega
    · by_cases hz : m - 1 = 0
      · exact Or.inl hz
      · by_cases hp0 : w.payout (m - 1) = 0
        · exact Or.inr (Or.inl hp0)
        · right; right
          have hle : m - 1 ≤ sh := by omega
          have hl : w.liquid (m - 1) :=
            ⟨Nat.pos_of_ne_zero hp0, Nat.le_trans (payout_mono w hle) hLiq.2.1,
             earnOk_mono w hle hLiq.2.2⟩
          unfold seniorRedeemG
          rw [ite_neg' hprev]
          exact seniorRedeem_ok w u r (m - 1)
            (redeemGuard_of w hI u r (m - 1) hOwn (by omega) (by omega) hl)

/-- **G4b `full_exit_after_oi_unwind`**: once the liened OI is gone (`outstanding_post = 0`), the
    gate never binds and the FULL entitlement is withdrawable whenever it is liquid (Thm 4a's
    condition plus V2.2's zero-payout / earnings admission). -/
theorem full_exit_after_oi_unwind (w : World) (u r : Key) (hI : WInv w)
    (hOut : w.tv.outstanding = 0) (hOwn : w.rcptOwner r = u) (hPos : 0 < w.rcptShares r)
    (hLiq : w.liquid (w.rcptShares r)) :
    (∀ sh, ¬ w.gateBinds sh) ∧
    ∃ w', seniorRedeemG w u r (w.rcptShares r) = some w' ∧
      w'.tok u = w.tok u + w.payout (w.rcptShares r) := by
  refine ⟨fun sh hb => by have := (oi_gate_binds_only_with_real_oi w sh hb).1; simp_all, ?_⟩
  rw [seniorRedeemG_no_oi w u r _ hOut]
  exact seniorRedeem_ok w u r _ (redeemGuard_of w hI u r _ hOwn hPos (Nat.le_refl _) hLiq)

/-! ===========================================================================
    SECTION 6: D5 — zero key
    =========================================================================== -/

/-- Replace the junior owner and the junior floor (the only creator-controlled parameters). -/
def World.withCreator (w : World) (c : Key) (fb : Nat) : World :=
  { w with tv := { w.tv with creator := c, floorBps := fb } }

/-- Core redemption is independent of the creator key and the junior floor. -/
theorem seniorRedeem_creator_indep (w : World) (c : Key) (fb : Nat) (u r : Key) (sh : Nat) :
    seniorRedeem (w.withCreator c fb) u r sh = (seniorRedeem w u r sh).map (·.withCreator c fb) := by
  have hg : (w.withCreator c fb).redeemGuard u r sh ↔ w.redeemGuard u r sh := Iff.rfl
  unfold seniorRedeem
  by_cases h : w.redeemGuard u r sh
  · rw [ite_pos' (hg.mpr h), ite_pos' h]; rfl
  · rw [ite_neg' (fun h' => h (hg.mp h')), ite_neg' h]; rfl

/-- Configuration fields no M1 handler can change (no admin path; review P2-3). -/
def TV.config (t : TV) : Nat × Nat × Nat × Nat × Key × Nat × Bool × Nat :=
  (t.thr, t.feeShare, t.gfloor, t.floorBps, t.creator, t.scale, t.bResolved, t.lockedIm)

/-- **D5 strengthening `d5_config_immutable`**: every successful M1 handler leaves the OI
    threshold, fee share, genesis floor, junior floor, creator, scale, resolved flag and IM
    requirement unchanged — in particular nobody can raise `thr` to freeze senior exits. -/
theorem d5_config_immutable (w w' : World) (op : Op) (h : step w op = some w') :
    w'.tv.config = w.tv.config := by
  cases op with
  | seniorDeposit u r a =>
    change seniorDeposit w u r a = some w' at h
    unfold seniorDeposit at h
    split at h
    · split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq] at h; subst h; rfl
    · exact absurd h (by simp)
  | seniorRedeem u r sh =>
    have h := seniorRedeemG_some h
    unfold seniorRedeem at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · exact absurd h (by simp)
  | juniorDeposit u a =>
    change juniorDeposit w u a = some w' at h
    unfold juniorDeposit at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · exact absurd h (by simp)
  | juniorWithdraw u a =>
    change juniorWithdraw w u a = some w' at h
    unfold juniorWithdraw at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · exact absurd h (by simp)

/-- **D5 `d5_zero_key`** (v3: stated for the SHIPPED gated redemption `seniorRedeemG`):
    1. senior handlers are INDEPENDENT of the creator key and the junior floor: running them on
       a world with a different creator/floor gives the same result with that creator/floor (the
       OI gate reads only registry/ledger fields, never the creator);
    2. the creator's handlers never change the senior claim, senior supply, receipt books, or
       any receipt (the creator has no power over seniors);
    3. owner gating: a successful redemption was signed by the receipt owner; a successful junior
       handler was signed by the creator. -/
theorem d5_zero_key (w : World) (c : Key) (fb : Nat) :
    (∀ u r a, seniorDeposit (w.withCreator c fb) u r a =
        (seniorDeposit w u r a).map (·.withCreator c fb)) ∧
    (∀ u r sh, seniorRedeemG (w.withCreator c fb) u r sh =
        (seniorRedeemG w u r sh).map (·.withCreator c fb)) ∧
    (∀ u a w', (juniorDeposit w u a = some w' ∨ juniorWithdraw w u a = some w') →
        u = w.tv.creator ∧ w'.tv = w.tv ∧ w'.rcptShares = w.rcptShares ∧
        w'.rcptOwner = w.rcptOwner) ∧
    (∀ u r sh w', seniorRedeemG w u r sh = some w' → w.rcptOwner r = u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u r a
    unfold seniorDeposit
    simp only [World.withCreator, World.Vv]
    by_cases hg : a ≤ w.tok u ∧ (w.rcptOwner r = u ∨ w.rcptShares r = 0)
    · cases hd : seniorDepositV22 w.tv.gfloor w.core.cVault w.tv.claim a w.tv.S with
      | none => simp [hg]
      | some p => obtain ⟨m, S'⟩ := p; by_cases hS0 : w.tv.S = 0 <;> simp [hg, hS0]
    · simp [hg]
  · intro u r sh
    have hb : (w.withCreator c fb).gateBinds sh ↔ w.gateBinds sh := Iff.rfl
    unfold seniorRedeemG
    by_cases h : w.gateBinds sh
    · rw [ite_pos' (hb.mpr h), ite_pos' h]; rfl
    · rw [ite_neg' (fun h' => h (hb.mp h')), ite_neg' h]
      exact seniorRedeem_creator_indep w c fb u r sh
  · intro u a w' h
    rcases h with h | h
    · unfold juniorDeposit at h; split at h
      · rename_i hg; simp only [Option.some.injEq] at h; subst h; exact ⟨hg.1, rfl, rfl, rfl⟩
      · exact absurd h (by simp)
    · unfold juniorWithdraw at h; split at h
      · rename_i hg; simp only [Option.some.injEq] at h; subst h; exact ⟨hg.1, rfl, rfl, rfl⟩
      · exact absurd h (by simp)
  · intro u r sh w' h
    have h := seniorRedeemG_some h
    unfold seniorRedeem at h; split at h
    · rename_i hg; exact hg.1
    · exact absurd h (by simp)

/-! ===========================================================================
    SECTION 7: non-vacuity witnesses
    =========================================================================== -/

/-- A concrete invariant-satisfying world: core with 10_000 vault capital and other buckets,
    senior claim 8_000 over 8_000 shares, of which 1_000 are the genesis DEAD shares (shipped
    floor `gfloor = GFLOOR = 1000`, Khubair 4 Dec 05:06) and 7_000 are owned by receipt 1
    (owner 7); OI gate ACTIVE (threshold 50%) but zero liened OI. -/
def w0 : World where
  core := { cVault := 10_000, cOthers := 5_000, I := 300, R := 200, S := 100, F := 50,
            V := 15_650, T := 16_000, pfl := fun _ => 0, insMkt := fun _ => 300, mkt := fun _ => 0 }
  tv := { lockedIm := 1_000, claim := 8_000, S := 8_000, owned := 7_000, floorBps := 1_000,
          creator := 9, gfloor := GFLOOR,
          thr := 5_000, bResolved := false, potAvail := 8_000, earn := 0, earnW := 0,
          feeShare := 0, outstanding := 0, scale := 1 }
  tok := fun _ => 5_000
  rcptOwner := fun k => if k = 1 then 7 else 0
  rcptShares := fun k => if k = 1 then 7_000 else 0

theorem w0_inv : WInv w0 := by
  refine ⟨by simp [w0, Core.Inv], Or.inr (by simp [w0, GFLOOR, LP_VAULT_MINIMUM_LIQUIDITY]), ?_, by simp [w0], by simp [w0]⟩
  intro ks hnd
  have hz : ∀ l : List Key, (l.map fun _ => (0 : Nat)).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => simp [ih]
  have heq : w0.rcptShares = upd (fun _ => 0) 1 7_000 := by funext k; simp [w0, upd]
  have h := sum_upd (fun _ => 0) 1 7_000 ks hnd
  rw [heq]
  show _ ≤ 7_000
  rw [hz] at h
  by_cases hr : (1 : Key) ∈ ks
  · simp only [hr, ↓reduceIte] at h; omega
  · simp only [hr, ↓reduceIte] at h; omega

-- every handler fires on `w0` (hypotheses of D1–D5 are satisfiable)
example : (seniorRedeem w0 7 1 1_000).isSome = true := by decide
example : (seniorDeposit w0 7 1 800).isSome = true := by decide
example : (juniorDeposit w0 9 500).isSome = true := by decide
example : (juniorWithdraw w0 9 1_000).isSome = true := by decide
example : ∃ w', step w0 (.seniorRedeem 7 1 1_000) = some w' := ⟨_, rfl⟩
-- and the gates bite: wrong owner, junior below floor, non-creator
example : (seniorRedeem w0 8 1 1_000).isSome = false := by decide
example : (juniorWithdraw w0 9 1_201).isSome = false := by decide
example : (juniorWithdraw w0 7 1).isSome = false := by decide
-- impaired senior (C = 12_000 > V_v = 10_000): seniors still redeem pro-rata on min(V, C);
-- the junior is refused outright
example : (seniorRedeem { w0 with tv := { w0.tv with claim := 12_000 } } 7 1 1_000).isSome = true := by
  decide
example : (juniorWithdraw { w0 with tv := { w0.tv with claim := 12_000 } } 9 1).isSome = false := by
  decide
-- D4 hypotheses satisfiable on an invariant world
example : ∃ w', seniorRedeem w0 7 1 1_000 = some w' ∧ w'.tok 7 = w0.tok 7 + w0.payout 1_000 :=
  let ⟨w', h1, h2, _⟩ := d4_senior_can_always_redeem w0 7 1 1_000 w0_inv rfl (by decide) (by decide)
    (by decide)
  ⟨w', h1, h2⟩
example : w0.earnOk (w0.rcptShares 1) := by decide
-- D5 strengthening hypothesis satisfiable
example : ∃ w', step w0 (.seniorDeposit 7 1 800) = some w' := ⟨_, rfl⟩

/-! ### v3 Decision 2 witnesses (G1–G4 non-vacuity + Thm 4a counter-witness) -/

/-- `w0` with 5_000 of liened OI against the pot (fix1, review P2-1: PHYSICAL — 5_000 ≤
    potAvail·scale = 8_000; v3 used an unreachable 100_000): covered(0) = 4_000 < 5_000, so the
    gate binds at every burn. -/
def w1 : World := { w0 with tv := { w0.tv with outstanding := 5_000 } }
/-- `w0` with 3_000 of liened OI: covered(sh) = (8_000 - sh)/2, binds iff sh > 2_000. -/
def w2 : World := { w0 with tv := { w0.tv with outstanding := 3_000 } }

theorem w1_inv : WInv w1 := w0_inv
theorem w2_inv : WInv w2 := w0_inv

example : w1.tv.outstanding ≤ w1.tv.potAvail * w1.tv.scale := by decide

/-- **G3 counter-witness `oi_gate_refuses_thm4a_allowed`**: a PHYSICAL invariant state where the
    owner's exit is liquid (passes Toly's Thm-4a condition; the ungated core pays it) but the
    shipped V2.2 handler REFUSES it. Thm 4a does NOT hold for TrancheVault as shipped. -/
theorem oi_gate_refuses_thm4a_allowed :
    ∃ w u r sh, WInv w ∧ w.rcptOwner r = u ∧ 0 < sh ∧ sh ≤ w.rcptShares r ∧
      w.liquid sh ∧ w.tv.outstanding ≤ w.tv.potAvail * w.tv.scale ∧
      (seniorRedeem w u r sh).isSome = true ∧ seniorRedeemG w u r sh = none :=
  ⟨w1, 7, 1, 1_000, w1_inv, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The `sh' = 0` branch of G4a is real (physical state): with liened OI above `thr`-coverage of
    the whole pot, EVERY senior exit is refused until the OI unwinds. -/
theorem oi_gate_blocks_every_exit : ∀ sh, seniorRedeemG w1 7 1 sh = none := by
  intro sh
  have h0 : w1.gateBinds 0 := by decide
  unfold seniorRedeemG
  rw [ite_pos' (gateBinds_mono w1 (Nat.zero_le sh) h0)]

-- G1 / G3 / G4a: a positive partial exit exists on `w2` (2_000 passes, 2_001 refused)
example : (seniorRedeemG w2 7 1 2_000).isSome = true := by decide
example : seniorRedeemG w2 7 1 2_001 = none := by decide
example : w2.gateBinds 3_000 ∧ w2.liquid 3_000 := by decide
example : ¬ w2.gateBinds 1 := by decide
example := partial_exit_always_available w2 7 1 3_000 w2_inv rfl (by decide) (by decide)
  (by decide) (by decide)
-- G1 both directions are inhabited; frozen-shape G1 hypotheses satisfiable
example : seniorRedeemG w1 7 1 1_000 = none ∧ (seniorRedeemG w0 7 1 1_000).isSome = true := by
  decide
example : 0 < w0.payout 1_000 ∧ w0.earnOk 1_000 := by decide
-- G2 hypothesis satisfiable
example : w1.gateActive ∧ w1.covered 1 < w1.outstandingPost 1 := by decide
-- G4b on `w0` (gate active, zero liened OI): full exit of the 7_000-share receipt
example : ∃ w', seniorRedeemG w0 7 1 7_000 = some w' ∧ w'.tok 7 = w0.tok 7 + w0.payout 7_000 :=
  (full_exit_after_oi_unwind w0 7 1 w0_inv rfl rfl (by decide) (by decide)).2
-- Genesis in the vault: the SHIPPED floor 1_000 (Khubair 05:06) vs the REJECTED floor 0
example : seniorDepositV22 GFLOOR 0 0 5_000 0 = some (4_000, 5_000) := by decide
example : seniorDepositV22 0 0 0 5_000 0 = some (5_000, 5_000) := by decide

/-! ### fix1 — the review's machine-checked counterexamples, re-run against the fixed model -/

/-- P0-1: `potAvail 1_000, earn 2_000, feeShare 5_000, thr 10_000, outstanding 600`, burn 1_500
    (payout 1_500, principal 1_000, earnings_portion 500). Rust: `gross_consumed = 1_000`,
    `nav_post = 500`, `covered = 500 < 600` ⇒ REFUSE. The fixed model agrees. -/
def wP0 : World :=
  { w0 with tv := { w0.tv with potAvail := 1_000, earn := 2_000, earnW := 0, feeShare := 5_000,
                               thr := 10_000, scale := 1, outstanding := 600 } }
example : wP0.earningsPortion 1_500 = 500 ∧ wP0.gross 1_500 = 1_000 ∧ wP0.navPost 1_500 = 500 ∧
    wP0.covered 1_500 = 500 ∧ seniorRedeemG wP0 7 1 1_500 = none := by decide
/-- …and with the OI satisfied the redemption books the GROSS chunk (`earnW` += 1_000). -/
example : (seniorRedeemG { wP0 with tv := { wP0.tv with outstanding := 500 } } 7 1 1_500).map
    (·.tv.earnW) = some 1_000 := by decide

/-- P1-2: dust burn (payout 0) refused; `feeShare = 0` with earnings refused; `S = 0` refused. -/
example : seniorRedeemG { w0 with tv := { w0.tv with claim := 100 } } 7 1 1 = none := by decide
example : seniorRedeemG { w0 with tv := { w0.tv with potAvail := 1_000, feeShare := 0 } } 7 1 1_500
    = none := by decide
example : seniorRedeemG { w0 with tv := { w0.tv with S := 0, owned := 0 } } 7 1 1 = none := by decide

/-- P1-1: orphaned claim at `S = 0` is RESET by a genesis deposit (now also excluded by `WInv`):
    deposit 2_000 at `S = 0, C = 10_000` ⇒ `C' = 2_000, S' = 2_000`; redeeming all 2_000 shares
    pays ≤ 2_000 (no theft). -/
def wOrphan : World :=
  { w0 with tv := { w0.tv with claim := 10_000, S := 0, owned := 0 },
            rcptShares := fun _ => 0 }
example : ((seniorDeposit wOrphan 7 3 2_000).map fun w' => (w'.tv.claim, w'.tv.S, w'.payout 2_000))
    = some (2_000, 2_000, 2_000) := by decide

/-- P1-1 as a theorem: after ANY genesis deposit the claim is the deposit, the supply is the
    deposit, and no burn pays more than its share count (price ≤ 1). -/
theorem genesis_deposit_reset (w w' : World) (u r : Key) (a : Nat) (hS : w.tv.S = 0)
    (h : seniorDeposit w u r a = some w') :
    w'.tv.claim = a ∧ w'.tv.S = a ∧ ∀ sh, w'.payout sh ≤ sh := by
  unfold seniorDeposit at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · rename_i m S' hdep
      simp only [Option.some.injEq] at h; subst h
      have hS' : S' = a := by
        unfold seniorDepositV22 at hdep
        by_cases hi : seniorImpaired w.Vv w.tv.claim = true
        · simp [hi] at hdep
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hdep
          rw [hS] at hdep
          exact (seniorMintProc_genesis_roundtrip _ _ _ 0 _ _ hdep (Nat.zero_le _)).1
      refine ⟨by simp, hS', fun sh => ?_⟩
      simp only [World.payout, World.senior, World.Vv, split, hS']
      exact Nat.div_le_of_le_mul
        (by rw [Nat.mul_comm a sh]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
  · exact absurd h (by simp)

example : ∃ w', seniorDeposit wOrphan 7 3 2_000 = some w' := ⟨_, rfl⟩

/-- P1-3: a deposit grows the pot; from a fresh genesis (shipped floor 1_000) with 1 unit of
    liened OI the depositor can redeem (v3 falsely refused). -/
def wFresh : World where
  core := { cVault := 0, cOthers := 0, I := 0, R := 0, S := 0, F := 0, V := 0, T := 0,
            pfl := fun _ => 0, insMkt := fun _ => 0, mkt := fun _ => 0 }
  tv := { lockedIm := 0, claim := 0, S := 0, owned := 0, floorBps := 0, creator := 9,
          gfloor := GFLOOR, thr := 5_000, bResolved := false, potAvail := 0, earn := 0, earnW := 0,
          feeShare := 0, outstanding := 1, scale := 1 }
  tok := fun _ => 10_000
  rcptOwner := fun _ => 0
  rcptShares := fun _ => 0
example : ((seniorDeposit wFresh 1 1 5_000).bind fun w' => seniorRedeemG w' 1 1 1).isSome = true := by
  decide

/-- P1-4 — REJECTED VARIANT `gfloor = 0` (kept as a fact, not shipped): the review's trace runs
    on the vault with floor 0 — from `S = 1, C = 2` five deposit/redeem cycles reach `C = 13`; a
    victim depositing 25 gets 1 share redeemable for 19 and the sole holder exits with 19.
    Bounds: `TrancheMath.self_ratchet_*`. At the SHIPPED floor 1_000 the start state is not an
    invariant state (`wRatchet_not_inv_gfloor`) and the cycle is harmless (section below). -/
def ratchetCycleV (w : World) (u r : Key) : Option World :=
  (seniorDeposit w u r (2 * w.tv.claim - 1)).bind fun w1 => seniorRedeemG w1 u r 1

def runRatchetV : Nat → World → Key → Key → Option World
  | 0, w, _, _ => some w
  | n + 1, w, u, r => (ratchetCycleV w u r).bind fun w1 => runRatchetV n w1 u r

def wRatchet : World :=
  { wFresh with
    core := wFresh.core.deposit 2
    tv := { wFresh.tv with claim := 2, S := 1, owned := 1, potAvail := 2, thr := 0, outstanding := 0,
                           gfloor := 0 }
    tok := fun k => if k = 1 then 998 else 1_000
    rcptOwner := fun k => if k = 1 then 1 else 0
    rcptShares := fun k => if k = 1 then 1 else 0 }

example : ((runRatchetV 5 wRatchet 1 1).map fun w => (w.tv.S, w.tv.claim, w.tok 1))
    = some (1, 13, 987) := by decide
example : (((runRatchetV 5 wRatchet 1 1).bind fun w => seniorDeposit w 2 2 25).bind
    fun w => seniorRedeemG w 1 1 1).map (·.tok 1) = some 1_006 := by decide
example : ratchetIter 2 5 = 13 := by decide

/-! ===========================================================================
    SECTION 8: gfloor = 1000 DECISION (Khubair, 4 Dec 2026 05:06 GMT) — self-ratchet BLOCKED
    The port's genesis floor is `GFLOOR = LP_VAULT_MINIMUM_LIQUIDITY = 1000` (shipped V2.2,
    v16_program.rs:1045, tag-75 genesis carve-out :32541-32559). All D1–D5/G theorems above are
    generic in `gfloor`; the theorems below are specific to the shipped value.
    =========================================================================== -/

/-- **Supply floor**: in every invariant state with the shipped floor, either no senior shares
    exist or the supply exceeds the receipt-owned shares by at least the 1000 dead shares. -/
theorem gfloor_supply_floor (w : World) (hI : WInv w) (hg : w.tv.gfloor = GFLOOR) :
    w.tv.S = 0 ∨ 1_000 + w.tv.owned ≤ w.tv.S := by
  rcases hI.2.1 with ⟨h0, _⟩ | h
  · exact Or.inl h0
  · right; rw [hg, GFLOOR_eq] at h; omega

/-- **The ratchet's start state is unreachable**: no invariant gfloor-1000 state has
    `S ∈ [1, 999]`; in particular never the sole-holder `S = 1` the self-ratchet needs. -/
theorem ratchet_start_unreachable (w : World) (hI : WInv w) (hg : w.tv.gfloor = GFLOOR) :
    w.tv.S ≠ 1 ∧ (0 < w.tv.S → 1_000 ≤ w.tv.S) := by
  rcases gfloor_supply_floor w hI hg with h | h <;> omega

/-- The review's `S = 1, C = 2` ratchet start, re-labelled with the shipped floor, violates the
    invariant (it cannot arise from any run). -/
theorem wRatchet_not_inv_gfloor : ¬ WInv { wRatchet with tv := { wRatchet.tv with gfloor := GFLOOR } } :=
  fun hI => (ratchet_start_unreachable _ hI rfl).1 rfl

/-- The genesis floor is configuration: every run keeps it. -/
theorem runOps_gfloor (ops : List Op) :
    ∀ w w', runOps w ops = some w' → w'.tv.gfloor = w.tv.gfloor := by
  induction ops with
  | nil => intro w w' h; simp only [runOps, Option.some.injEq] at h; subst h; rfl
  | cons o os ih =>
    intro w w' h
    simp only [runOps] at h
    cases hs : step w o with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      rw [ih w1 w' h]
      exact congrArg (fun t => t.2.2.1) (d5_config_immutable w w1 o hs)

/-- **Dead shares are never redeemable**: an admitted (gated) redemption in a gfloor-1000
    invariant state burns at most `S - 1000` shares and leaves at least 1000 shares outstanding. -/
theorem dead_shares_never_redeemed (w w' : World) (u r : Key) (sh : Nat) (hI : WInv w)
    (hg : w.tv.gfloor = GFLOOR) (h : seniorRedeemG w u r sh = some w') :
    sh + 1_000 ≤ w.tv.S ∧ w'.tv.S = w.tv.S - sh ∧ 1_000 ≤ w'.tv.S := by
  have h := seniorRedeemG_some h
  have hown := rcpt_le_owned w hI r
  unfold seniorRedeem at h
  split at h
  · rename_i hgd
    obtain ⟨_, hpos, hsh, hS0, _⟩ := hgd
    simp only [Option.some.injEq] at h; subst h
    rcases gfloor_supply_floor w hI hg with h0 | h0
    · omega
    · exact ⟨by omega, rfl, by simp only; omega⟩
  · exact absurd h (by simp)

/-- One step from a state with senior shares keeps the floor (`S' ≥ 1000 + owned'`). -/
theorem step_supply_persist (w w' : World) (op : Op) (hI : WInv w) (hg : w.tv.gfloor = GFLOOR)
    (hS : 0 < w.tv.S) (h : step w op = some w') : 1_000 + w'.tv.owned ≤ w'.tv.S := by
  have hI' := (d1_conservation_tie w w' op hI h).1
  have hg' : w'.tv.gfloor = GFLOOR := by
    rw [← hg]; exact congrArg (fun t => t.2.2.1) (d5_config_immutable w w' op h)
  have hS' : w'.tv.S ≠ 0 := by
    cases op with
    | seniorDeposit u r a =>
      change seniorDeposit w u r a = some w' at h
      unfold seniorDeposit at h
      split at h
      · split at h
        · exact absurd h (by simp)
        · rename_i m S' hdep
          simp only [Option.some.injEq] at h; subst h
          have := (seniorDepositV22_supply _ _ _ _ _ _ _ hdep).1
          simp only; omega
      · exact absurd h (by simp)
    | seniorRedeem u r sh =>
      have := (dead_shares_never_redeemed w w' u r sh hI hg h).2.2; omega
    | juniorDeposit u a =>
      rw [(juniorDeposit_spec w w' u a hI h).2.2.2.1]; omega
    | juniorWithdraw u a =>
      rw [(juniorWithdraw_spec w w' u a hI h).2.2.2.1]; omega
  rcases gfloor_supply_floor w' hI' hg' with h0 | h0
  · exact absurd h0 hS'
  · exact h0

/-- **Trace form (any run from genesis)**: from ANY invariant gfloor-1000 state — in particular a
    fresh genesis `S = 0` — every finite run of senior deposits/redemptions and junior ops ends in
    an invariant gfloor-1000 state that is never the ratchet start (`S ≠ 1`, `S ∉ [1, 999]`), and
    once senior shares exist they never fall below `1000 + owned` again. -/
theorem gfloor_supply_floor_run (ops : List Op) :
    ∀ w w', WInv w → w.tv.gfloor = GFLOOR → runOps w ops = some w' →
      WInv w' ∧ w'.tv.gfloor = GFLOOR ∧ w'.tv.S ≠ 1 ∧ (w'.tv.S = 0 ∨ 1_000 + w'.tv.owned ≤ w'.tv.S) ∧
      (0 < w.tv.S → 1_000 + w'.tv.owned ≤ w'.tv.S) := by
  induction ops with
  | nil =>
    intro w w' hI hg h; simp only [runOps, Option.some.injEq] at h; subst h
    refine ⟨hI, hg, (ratchet_start_unreachable _ hI hg).1, gfloor_supply_floor _ hI hg, ?_⟩
    intro hS; rcases gfloor_supply_floor _ hI hg with h0 | h0 <;> omega
  | cons o os ih =>
    intro w w' hI hg h
    simp only [runOps] at h
    cases hs : step w o with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      have hI1 := (d1_conservation_tie w w1 o hI hs).1
      have hg1 : w1.tv.gfloor = GFLOOR := by
        rw [← hg]; exact congrArg (fun t => t.2.2.1) (d5_config_immutable w w1 o hs)
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih w1 w' hI1 hg1 h
      refine ⟨a1, a2, a3, a4, fun hS => a5 ?_⟩
      have := step_supply_persist w w1 o hI hg hS hs; omega

/-- Incumbent senior deposit, unfolded (helper, proved). -/
theorem seniorDeposit_incumbent (w w' : World) (u r : Key) (a : Nat) (hS : 0 < w.tv.S)
    (h : seniorDeposit w u r a = some w') :
    0 < w.tv.claim ∧ w.tv.claim ≤ w.Vv ∧ 0 < a * w.tv.S / w.tv.claim ∧
      w'.tv.S = w.tv.S + a * w.tv.S / w.tv.claim ∧ w'.tv.claim = w.tv.claim + a ∧
      w'.Vv = w.Vv + a ∧ w'.rcptShares r = w.rcptShares r + a * w.tv.S / w.tv.claim := by
  unfold seniorDeposit at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · rename_i m S' hdep
      simp only [Option.some.injEq] at h; subst h
      unfold seniorDepositV22 seniorImpaired at hdep
      have hS0 : w.tv.S ≠ 0 := by omega
      by_cases hi : w.Vv < w.tv.claim
      · simp [hi] at hdep
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hdep
        unfold seniorMintProc seniorMintV22 at hdep
        by_cases hc : w.tv.claim = 0
        · simp [hS0, hc] at hdep
        · simp only [hS0, hc, ↓reduceIte] at hdep
          by_cases hm : a * w.tv.S / w.tv.claim = 0
          · simp [hm] at hdep
          · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdep
            obtain ⟨rfl, rfl⟩ := hdep
            exact ⟨Nat.pos_of_ne_zero hc, by omega, Nat.pos_of_ne_zero hm, rfl,
              by simp [hS0], rfl, upd_same _ _ _⟩
  · exact absurd h (by simp)

/-- **Victim unharmed beyond `1/1001` of the inflation (vault form, any reachable state)**: in
    every invariant gfloor-1000 state with senior shares, a victim's admitted deposit of `av`
    mints `mv = ⌊av·S/C⌋ ≥ 1` shares into their receipt, and the redemption value of exactly
    those shares is at least `av - ((C - S)/1001 + 2)`, where `C - S` is the claim inflation
    above the 1:1 genesis price — however it arose (fee cranks, donations, any run of
    ratchet cycles; reuses `TrancheMath.n2c_worst_case_processor`). -/
theorem victim_loss_vault (w w' : World) (v rv : Key) (av : Nat) (hI : WInv w)
    (hg : w.tv.gfloor = GFLOOR) (hS : 0 < w.tv.S) (h : seniorDeposit w v rv av = some w') :
    w'.rcptShares rv = w.rcptShares rv + av * w.tv.S / w.tv.claim ∧ 0 < av * w.tv.S / w.tv.claim ∧
    av - w'.payout (av * w.tv.S / w.tv.claim) ≤ (w.tv.claim - w.tv.S) / 1_001 + 2 := by
  obtain ⟨hc, hcV, hm0, hS', hC', hV', hr⟩ := seniorDeposit_incumbent w w' v rv av hS h
  have hfl : 1_000 ≤ w.tv.S := (ratchet_start_unreachable w hI hg).2 hS
  refine ⟨hr, hm0, ?_⟩
  have hpay : w'.payout (av * w.tv.S / w.tv.claim) = (n2Victim w.tv.S w.tv.claim av).2 := by
    have hmin : min w'.Vv w'.tv.claim = w.tv.claim + av := by rw [hV', hC']; omega
    simp only [World.payout, World.senior, split, hmin, hS', n2Victim]
  rw [hpay]
  exact victim_loss_gfloor _ _ _ hfl hc (by simp only [n2Victim]; exact hm0)

/-- **Over any run from genesis** (the exact ratchet-blocked statement): for any start state
    satisfying the invariant with the shipped floor (e.g. a fresh `S = 0` genesis) and ANY run
    `ops` (any interleaving of senior deposits, gated redemptions, junior ops — including any
    number of rejected-variant ratchet cycles), every later victim deposit is harmed by at most
    `(C - S)/1001 + 2` atoms. -/
theorem gfloor_victim_bound_run (ops : List Op) (w w1 w2 : World) (v rv : Key) (av : Nat)
    (hI : WInv w) (hg : w.tv.gfloor = GFLOOR) (hrun : runOps w ops = some w1)
    (hS : 0 < w1.tv.S) (hd : seniorDeposit w1 v rv av = some w2) :
    av - w2.payout (av * w1.tv.S / w1.tv.claim) ≤ (w1.tv.claim - w1.tv.S) / 1_001 + 2 := by
  obtain ⟨hI1, hg1, _⟩ := gfloor_supply_floor_run ops w w1 hI hg hrun
  exact (victim_loss_vault w1 w2 v rv av hI1 hg1 hS hd).2.2

/-- `runRatchetV` is a run of `step`s (helper, proved). -/
theorem runRatchetV_runOps (n : Nat) :
    ∀ w u r w1, runRatchetV n w u r = some w1 → ∃ ops, runOps w ops = some w1 := by
  induction n with
  | zero => intro w u r w1 h; exact ⟨[], h⟩
  | succ n ih =>
    intro w u r w1 h
    simp only [runRatchetV] at h
    cases hc : ratchetCycleV w u r with
    | none => simp [hc] at h
    | some wa =>
      simp only [hc, Option.bind_some] at h
      obtain ⟨ops, hops⟩ := ih wa u r w1 h
      unfold ratchetCycleV at hc
      cases hd : seniorDeposit w u r (2 * w.tv.claim - 1) with
      | none => simp [hd] at hc
      | some wb =>
        simp only [hd, Option.bind_some] at hc
        refine ⟨.seniorDeposit u r (2 * w.tv.claim - 1) :: .seniorRedeem u r 1 :: ops, ?_⟩
        simp only [runOps, step, hd, hc, hops]

/-- **Trace-level P1-4 closure (`runRatchetV` at the shipped floor)**: from any invariant
    gfloor-1000 state, any number of rejected-variant ratchet cycles either is refused or ends in
    an invariant gfloor-1000 state that is never the sole-holder `S = 1`, and the next victim's
    redemption value is within `(C - S)/1001 + 2` of their deposit. -/
theorem runRatchetV_gfloor_blocked (n : Nat) (w : World) (u r : Key) (hI : WInv w)
    (hg : w.tv.gfloor = GFLOOR) :
    runRatchetV n w u r = none ∨
    (∃ w1', runRatchetV n w u r = some w1' ∧ WInv w1' ∧ w1'.tv.S ≠ 1 ∧
      ∀ v rv av w2, 0 < w1'.tv.S → seniorDeposit w1' v rv av = some w2 →
        av - w2.payout (av * w1'.tv.S / w1'.tv.claim) ≤ (w1'.tv.claim - w1'.tv.S) / 1_001 + 2) := by
  cases h : runRatchetV n w u r with
  | none => exact Or.inl rfl
  | some w1' =>
    right
    obtain ⟨ops, hops⟩ := runRatchetV_runOps n w u r w1' h
    obtain ⟨hI1, _, hS1, _⟩ := gfloor_supply_floor_run ops w w1' hI hg hops
    exact ⟨w1', rfl, hI1, hS1, fun v rv av w2 hS hd =>
      gfloor_victim_bound_run ops w w1' w2 v rv av hI hg hops hS hd⟩

/-! ### Non-vacuity + the review's trace at the shipped floor -/

/-- A fresh gfloor-1000 genesis world (no OI, ample tokens). -/
def wGen : World :=
  { wFresh with tv := { wFresh.tv with outstanding := 0 }, tok := fun _ => 1_000_000 }

theorem wGen_inv : WInv wGen := by
  refine ⟨by simp [wGen, wFresh, Core.Inv], Or.inl ⟨rfl, rfl⟩, ?_, fun _ => rfl, Nat.le_refl _⟩
  intro ks _
  have hz : ∀ l : List Key, (l.map wGen.rcptShares).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  rw [hz]; exact Nat.zero_le _

-- the rejected variant's 1/2-atom genesis is refused at the shipped floor
example : seniorDeposit wGen 1 1 1 = none ∧ seniorDeposit wGen 1 1 2 = none := by decide
/-- Attacker genesis (1001 atoms: 1 share to the attacker, 1000 dead) then FIVE ratchet cycles:
    the price stays EXACTLY 1 (`S = C = 243_001`), the attacker owns 242_001 shares. -/
def wAtk : Option World := (seniorDeposit wGen 1 1 1_001).bind fun w => runRatchetV 5 w 1 1
example : wAtk.map (fun w => (w.tv.S, w.tv.claim, w.tv.owned, w.tok 1)) =
    some (243_001, 243_001, 242_001, 756_999) := by decide
/-- The victim depositing 25 gets 25 shares and redeems all 25 (UNHARMED; vs `25 → 19` at floor 0). -/
example : ((wAtk.bind fun w => seniorDeposit w 2 2 25).bind
    fun w => seniorRedeemG w 2 2 25).map (·.tok 2) = some 1_000_000 := by decide
/-- RESIDUAL (cost, not theft): the attacker exits with `999_000` of their `1_000_000` — exactly the
    1_000 atoms locked behind the dead shares are lost. -/
example : (wAtk.bind fun w => seniorRedeemG w 1 1 242_001).map (·.tok 1) = some 999_000 := by decide
-- non-vacuity for the trace theorems' hypotheses (`runOps`/`runRatchetV` succeed from genesis)
example : ((seniorDeposit wGen 1 1 1_001).bind fun w => runRatchetV 5 w 1 1).isSome = true := by
  decide
example : (runOps wGen [.seniorDeposit 1 1 1_001, .seniorDeposit 1 1 2_001,
    .seniorRedeem 1 1 1]).map (fun w => decide (0 < w.tv.S)) = some true := by decide
example : ((runOps wGen [.seniorDeposit 1 1 1_001]).bind fun w => seniorDeposit w 2 2 25).isSome
    = true := by decide
example : ∀ w', seniorRedeemG w0 7 1 1_000 = some w' → 1_000 ≤ w'.tv.S :=
  fun w' h => (dead_shares_never_redeemed w0 w' 7 1 1_000 w0_inv rfl h).2.2

/-- **Dead-share residual (any state)**: with the shipped floor, the receipt-owned shares of any
    distinct receipts sum to at most `S - 1000`, so the 1000 dead shares' pro-rata slice of the
    senior tranche is claimable by NO receipt — the genesis depositor's cost, never a third
    party's loss. -/
theorem dead_shares_unowned (w : World) (hI : WInv w) (hg : w.tv.gfloor = GFLOOR)
    (hS : 0 < w.tv.S) :
    (∀ ks : List Key, ks.Nodup → (ks.map w.rcptShares).sum + 1_000 ≤ w.tv.S) ∧
    ∀ r, w.payout (w.rcptShares r) ≤ w.payout (w.tv.S - 1_000) := by
  have hfl := gfloor_supply_floor w hI hg
  refine ⟨fun ks hnd => ?_, fun r => payout_mono w ?_⟩
  · have := hI.2.2.1 ks hnd; omega
  · have := rcpt_le_owned w hI r; omega

example := dead_shares_unowned w0 w0_inv rfl (by decide)

end Percolator.TrancheVault
