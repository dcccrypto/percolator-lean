/-
  Percolator.StakeVault
  **M2 satellite — first-loss insurance stake pool over an abstract footprint world.**

  ## STATUS (gfix, 4 Dec 2026 GMT): LEGACY PRE-v5 MODEL, SUPERSEDED by `Percolator.StakeVaultV5`
  Gemini REVIEW-M2 (claim-checked in `seats/m2-gfix/CLAIM-CHECK.md`) showed this model is NOT the
  V2.2 stake line: in `percolator-stake` @c83fc2d `FlushToInsurance` (tag 3) and
  `RecoverFlushedInsurance` (tag 23) return `DeprecatedV5` (processor.rs:432, :464), a legacy
  mode-0 pool cannot be created (processor.rs:546), FIRST_LOSS prices on `liquid + deployed`, and
  deployment is the permissionless `SyncInsuranceDeployment`. The theorems below remain TRUE
  statements about this abstract pre-v5 model, which is kept unchanged (no statement weakened).
  They are NOT V2.2 claims. In particular this model admits the recovery snipe and the C9 orphan brick
  (it lacks both v5 pricing and the legacy A-H2 deposit gate, processor.rs:1110-1140), and its
  `ZeroKeyW` omits the insurance operator. The V2.2 SV1-SV5 statements are in `StakeVaultV5`.
  Corrections to the prose below:
    * "Source semantics … @c83fc2d" is wrong: the handlers follow the pre-v5 stake. The wrapper's Live
      insurance withdrawal in V2.2 is tag 57 `WithdrawInsuranceAsset`, not tag 23.
    * SPEC DEPARTURE 4: Rust does NOT refuse a worthless ledger (`U ≠ 0 ∧ I = 0`). It RESETS it
      (`ins_units_reset_needed`, p4_rescue_ins.rs:42), so this model refuses MORE, and
      `sv3_creator_flush`'s `uc` clause does not cover the reset path (handled in V5).
    * `rv_w1_flush_dos` is NOT "liveness only": with `U` small the R-2 class exemption
      (`burned == class_units`, p4_rescue_ins.rs:154) lets one recovery burn the whole stake class
      and the excess value goes to the creator class (finding F-M2-R2; V5 `rv_r2_sync_forfeit`,
      `rv_r2_gh654_forfeit`, size bound `r2_exempt_overpay_le_one_unit`).

  Builds the M2 stake pool as a satellite world in the style of M1 `TrancheVault`, M3 `BondVault`
  and M4 `RescueVault` (pure `Nat` kernels + explicit frame fields, NOT compiled sBPF), and proves
  the five core-invariant ties at world level. Re-uses the frozen M2 kernel `Percolator.StakeMath`
  (share math `stakeMint`/`stakeRedeem`, authority machine `authStep`/`authRun`, zero-key D3
  `burned_absorbing`, first-loss B6 `first_loss_uncovered_zero_iff`).

  Source semantics: V2.2 stake line `percolator-stake` @c83fc2d (v2.2, 790-byte header) — NOT the
  older @50bf3d2 the kernel header cites (finding F-M2-SRC, see SPEC DEPARTURE 5) — and the V2.2
  wrapper insurance-units hook (`prog-wt/src/p4_rescue_ins.rs` `ins_units_genesis_due`,
  `ins_units_for_topup`, `ins_units_to_burn`, `ins_mint_admissible`, `ins_burn_admissible`;
  `v16_program.rs::ins_units_pre_op`, TopUpInsurance tag 9, WithdrawInsuranceLimited tag 23).

  Model.
    * `Core`: the bound market's five buckets in Toly's form `C + I + R + S + F = V ∧ V ≤ T_actual`
      plus the per-portfolio frame `pfl`. Every OTHER market is the frame `World.others`.
    * `Units`: the wrapper's insurance-units ledger of the bound market (`U` total, `uc` creator
      class, `us` stake class; the stake class is the pool's `vault_auth` PDA).
    * `SP`: stake pool books — `total_deposited/withdrawn/flushed/returned`, LP supply, stake vault
      SPL balance `sv`, cooldown, resolved flag, insurance-operator binding, the M2 authority
      record `Auth`. NO strategist field; the pool admin is the M2 `Auth.poolAdmin` key.
    * Pool value: V2.2 `total_pool_value` (#169, i128): `dep + ret − wd − fl`, `none` only if the
      FINAL value is negative (`pvV22`).
  Handlers (`Op`): `deposit`, `withdraw` (stake 1/2), `flush` (FlushToInsurance → core tag 9 with
  the units hook: GH#654 genesis then stake-class mint at the entry reading), `recover`
  (RecoverFlushedInsurance, permissionless → core tag 23 burning stake-class units at the exit
  reading), `returnIns` (ReturnInsurance from the admin's ATA), `setResolved`, `bindOperator`,
  `rotateOperator`, `auth` (every `StakeMath.AuthOp`), and two ENVIRONMENT core events that are
  not stake ops but must be interleavable: `feeIn` (a budget inflow into `I` that mints no
  units — the GH#654 source) and `absorb` (insurance absorbs a loss).

  Headline theorems (the five core ties):
    SV1 `sv1_conservation_tie`, `sv1_conservation_trace`, `sv1_value_flow`,
        `sv1_pool_value_is_vault` — Toly's `C+I+R+S+F = V ∧ V ≤ T_actual` step + trace; value
        moves 1:1 between the signer's token account, the stake vault and `T_actual`; the V2.2
        pool value is always defined and equals the stake vault balance (no phantom value).
    SV2 `sv2_footprint`, `sv2_isolation_trace` — every op leaves every other market, `R/S/F`,
        the portfolios and every non-signer's balances untouched; stake ops never touch `C`;
        only `flush`/`recover` touch the core, and only `I, V, T` of the bound market.
    SV3 `sv3_creator_flush`, `sv3_gh654_genesis_credit`, `sv3_creator_recover`,
        `sv3_recover_backed`, `sv3_first_loss_order` — insurance entitlement of
        NON-participants: the creator class's units are never written by a stake op except the
        GH#654 genesis credit, its value never falls under a flush or a recover, pre-existing
        ununitised insurance is credited to the creator (the stake gets exactly its top-up), a
        recovery burns only stake units worth at least what it takes, and a loss is charged to
        insurance (both classes pro rata) before any trader capital.
    SV4 `sv4_withdraw_exact`, `sv4_withdraw_guards`, `sv4_trader_backing` — can_always_withdraw
        for stakers with the EXACT refusal set (zero amount, over balance, cooldown, zero payout —
        never liquidity, never auth burns, never resolution); no zero-payout burn, `S > 0`, no
        `Nat` truncation; traders' Thm 4a/4b backing `C ≤ V ≤ T_actual` is kept.
    SV5 `sv5_zero_key_step`, `sv5_zero_key_trace`, `sv5_flush_needs_bound_admin` — per frozen D3:
        with BOTH keys burned and `insAuth` bound to the pool PDA, no op changes any authority,
        the operator binding or the resolved flag, and every admin-gated op is refused.
  Review cross-checks (REVIEW-M4-gemini P0-2, P1-4, P1-5 applied to M2): `rv_*` theorems.

  ## SPEC DEPARTURE
  1. **Authority-bound pool** (as `StakeMath` 1): Toly's core is adminless; V2.2 binds the
     market's `insurance_authority` and `insurance_operator` to the pool's `vault_auth` PDA and
     keeps a pool admin. Zero-key ONLY under frozen D3 (`ZeroKeyW`: both burns + `insAuth` bound).
     *Alternative:* T4 insurance receipts as the stake, no authority.
  2. **First loss = insurance before traders, pro rata inside `I`.** V2.2 FIRST_LOSS deploys the
     stake INTO the market's insurance as stake-class units; a loss is borne by insurance before
     any trader capital and pro rata between the creator and stake classes. This is closer to
     Toly than the subordination of frozen Part B (`firstLoss st ins`), which remains true as pure
     math but is NOT V2.2's FIRST_LOSS allocation (finding F-M2-B). *Alternative:* plain T4
     receipts (upstream 9a1eedf4: `InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`).
  3. **Units ledger with a genesis rule** (GH#654) and the W-1 1-bp admissibility gate instead of
     dead units; the W-1 minimum is enforced at genesis only, so a permissionless recovery can
     leave `U = 1` (finding F-M2-W1, `rv_w1_bypass_to_U1`, `rv_w1_flush_dos`).
     *Alternative:* a dead-unit floor at genesis (PercolatorVault `DEAD_PV_SHARES` style).
  4. **Abstract, not compiled.** Model-level ties; refinement to a compiled sBPF satellite is NOT
     done (plan: `seats/m2-next/SATELLITE-PLAN.md`). Abstractions that only REFUSE MORE in Rust:
     deposit cap / HWM floor / consent bytes / account checks / bps cap (`capOk`) / the reset of a
     worthless ledger (`U ≠ 0 ∧ I = 0` is refused here). Readings: entry = exit = `I` (no G9
     backstop receivable outstanding; with one the entry reading is higher and mints fewer).
     Out of model (stated): junior tranche (DepositJunior), mode-1 trading pools and fee accrual,
     SyncInsuranceDeployment / deploy target, terminal recovery and the close-out rule.
  5. **Source pin.** The frozen kernel cites stake @50bf3d2 (a fix branch not on the V2.2 line).
     There `total_pool_value` subtracts left-to-right and BRICKS a pool after flush → return →
     partial withdraw (`rv_old_pool_value_brick`, historical F-M2-1, fixed by #169 in V2.2). The
     satellite uses the V2.2 order-free value `pvV22`; frozen A10 is untouched (it is a true
     statement about the 50bf3d2 formula) and `pvV22_extends` shows V2.2 only adds successes.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps.
-/
import Percolator.StakeMath

namespace Percolator.StakeVault

open Percolator.StakeMath

abbrev Key := Nat

def upd {β : Type} (f : Key → β) (k : Key) (v : β) : Key → β := fun x => if x = k then v else f x

/-! ===========================================================================
    SECTION 1: insurance-units kernel (V2.2 `p4_rescue_ins.rs`)
    =========================================================================== -/

/-- W-1 `INS_UNITS_GENESIS_MIN_ATOMS`. -/
def GEN_MIN : Nat := 1000000

/-- GH#654 `ins_units_genesis_due(U, I_mint, live, x)`. -/
def genesisDue (U I : Nat) (live : Bool) (x : Nat) : Bool :=
  decide (U = 0) && decide (I ≠ 0) && (!live || decide (GEN_MIN ≤ I + x))

/-- The bound market's units ledger: total, creator class, stake class. -/
structure Units where
  U  : Nat
  uc : Nat
  us : Nat

/-- `ins_units_pre_op` genesis step: value that exists while no unit does is creator class 1:1. -/
def Units.pre (u : Units) (I : Nat) (live : Bool) (x : Nat) : Units :=
  if genesisDue u.U I live x = true then { u with U := I, uc := I } else u

/-- `ins_units_for_topup`: `floor(x*U/I_mint)`, genesis 1:1. -/
def unitsForTopup (x U Im : Nat) : Option Nat :=
  if U = 0 then some x else if Im = 0 then none else some (x * U / Im)

/-- `ins_mint_admissible` (W-1). -/
def mintAdmissible (x minted U Im : Nat) : Bool :=
  if x = 0 then true else if minted = 0 then false
  else if U = 0 then decide (GEN_MIN ≤ x)
  else decide (x - minted * Im / U ≤ x / 10000 + 1)

/-- `mul_div_ceil` numerator form. -/
def ceilDiv (p d : Nat) : Nat := p / d + (if p % d = 0 then 0 else 1)

/-- `ins_units_to_burn`: `ceil(a*U/I_free)`. -/
def unitsToBurn (a U If : Nat) : Option Nat :=
  if U = 0 ∨ If = 0 ∨ If < a then none
  else if U < ceilDiv (a * U) If then none else some (ceilDiv (a * U) If)

/-- `ins_burn_admissible` (R-2). -/
def burnAdmissible (a b U If cls : Nat) : Bool :=
  if a = 0 ∨ b = cls then true else if U = 0 then false
  else decide (b * If / U - a ≤ a / 10000 + 1)

/-! ===========================================================================
    SECTION 2: world model
    =========================================================================== -/

/-- The bound market's core books (Toly's 5 buckets; `T` = `T_actual`) + portfolio frame. -/
structure Core where
  C : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
  pfl : Key → Nat

/-- Toly's conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Core.Inv (c : Core) : Prop := c.C + c.I + c.R + c.S + c.F = c.V ∧ c.V ≤ c.T

/-- Core tag 9 TopUpInsurance (asset 0): tokens into the market vault and `I`. -/
def Core.insIn (c : Core) (a : Nat) : Core := { c with I := c.I + a, V := c.V + a, T := c.T + a }
/-- Core tag 23 WithdrawInsuranceLimited: `a` out of `I` and the market vault. -/
def Core.insOut (c : Core) (a : Nat) : Core := { c with I := c.I - a, V := c.V - a, T := c.T - a }

/-- Stake pool books (V2.2 `StakePool`, mode 0 FIRST_LOSS, senior class). -/
structure SP where
  dep      : Nat
  wd       : Nat
  fl       : Nat
  ret      : Nat
  supply   : Nat
  sv       : Nat
  cooldown : Nat
  pool     : Nat
  resolved : Bool
  opBound  : Bool
  auth     : Auth

structure World where
  core   : Core
  others : Nat → Nat
  live   : Bool
  un     : Units
  sp     : SP
  pda    : Nat → Nat
  tok    : Key → Nat
  lp     : Key → Nat
  slot   : Key → Nat

/-- V2.2 `total_pool_value` (#169: order-free, `none` only when the final value is negative). -/
def pvV22 (dep wd fl ret : Nat) : Option Nat :=
  if wd + fl ≤ dep + ret then some (dep + ret - wd - fl) else none

/-- The pool value (meaningful under `WInv`, where it does not underflow). -/
def World.pv (w : World) : Nat := w.sp.dep + w.sp.ret - w.sp.wd - w.sp.fl

/-- Value of the creator class at the `I` reading (`ins_units_value`). -/
def World.creatorEnt (w : World) : Nat := if w.un.U = 0 then 0 else w.un.uc * w.core.I / w.un.U
/-- Value of the stake class at the `I` reading. -/
def World.stakeEnt (w : World) : Nat := if w.un.U = 0 then 0 else w.un.us * w.core.I / w.un.U

/-- Satellite invariant. -/
def WInv (w : World) : Prop :=
  w.core.Inv ∧ w.sp.wd + w.sp.fl ≤ w.sp.dep + w.sp.ret ∧ w.sp.sv = w.pv ∧
  w.sp.ret ≤ w.sp.fl ∧ w.un.uc + w.un.us = w.un.U ∧
  (∀ ks : List Key, ks.Nodup → (ks.map w.lp).sum ≤ w.sp.supply)

/-! ### Handlers -/

/-- Stake `Deposit`: not resolved, nonzero, funded; `stakeMint` at the pool value; zero mint refused
(`ZeroSharesMinted`). Core untouched (the stake vault is its own SPL account). -/
def deposit (w : World) (u amt now : Nat) : Option World :=
  if w.sp.resolved = false ∧ 0 < amt ∧ amt ≤ w.tok u then
    match stakeMint w.sp.supply w.pv amt with
    | none => none
    | some m =>
      if m = 0 then none else
      some { w with
        sp := { w.sp with dep := w.sp.dep + amt, supply := w.sp.supply + m, sv := w.sp.sv + amt }
        tok := upd w.tok u (w.tok u - amt)
        lp := upd w.lp u (w.lp u + m)
        slot := upd w.slot u now }
  else none

/-- Stake `Withdraw`: nonzero, within the depositor's LP, cooldown elapsed; `stakeRedeem` at the
pool value; zero payout refused (`ZeroAmount`); paid from the stake vault. -/
def withdraw (w : World) (u l now : Nat) : Option World :=
  if 0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown ≤ now then
    match stakeRedeem w.sp.supply w.pv l with
    | none => none
    | some c =>
      if 0 < c ∧ c ≤ w.sp.sv then
        some { w with
          sp := { w.sp with wd := w.sp.wd + c, supply := w.sp.supply - l, sv := w.sp.sv - c }
          tok := upd w.tok u (w.tok u + c)
          lp := upd w.lp u (w.lp u - l) }
      else none
  else none

/-- `FlushToInsurance` (pool-admin-gated) → core tag 9 signed by the bound PDA (`insAuth = pda pool`)
on a Live market; the units hook runs the GH#654 genesis, mints stake-class units at the entry
reading and applies the W-1 gate. A worthless ledger with units outstanding is refused. -/
def flush (w : World) (u amt : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.auth.insAuth = w.pda w.sp.pool ∧
      w.live = true ∧ 0 < amt ∧ amt ≤ w.sp.sv ∧ ¬ (w.un.U ≠ 0 ∧ w.core.I = 0) then
    match unitsForTopup amt (w.un.pre w.core.I true amt).U w.core.I with
    | none => none
    | some m =>
      if mintAdmissible amt m (w.un.pre w.core.I true amt).U w.core.I = true then
        some { w with
          core := w.core.insIn amt
          un := { (w.un.pre w.core.I true amt) with
                  U := (w.un.pre w.core.I true amt).U + m,
                  us := (w.un.pre w.core.I true amt).us + m }
          sp := { w.sp with fl := w.sp.fl + amt, sv := w.sp.sv - amt } }
      else none
  else none

/-- `RecoverFlushedInsurance` (permissionless caller `u`, destination forced to the stake vault)
→ core tag 23 signed by the bound operator PDA, capped by the outstanding flushed amount and the
wrapper's per-call bps cap (`capOk`); burns stake-class units at the exit reading (R-2 gate). -/
def recover (w : World) (_u amt : Nat) (capOk : Bool) : Option World :=
  if w.sp.opBound = true ∧ capOk = true ∧ 0 < amt ∧ amt + w.sp.ret ≤ w.sp.fl then
    match unitsToBurn amt (w.un.pre w.core.I w.live 0).U w.core.I with
    | none => none
    | some b =>
      if b ≤ (w.un.pre w.core.I w.live 0).us ∧
          burnAdmissible amt b (w.un.pre w.core.I w.live 0).U w.core.I
            (w.un.pre w.core.I w.live 0).us = true then
        some { w with
          core := w.core.insOut amt
          un := { (w.un.pre w.core.I w.live 0) with
                  U := (w.un.pre w.core.I w.live 0).U - b,
                  us := (w.un.pre w.core.I w.live 0).us - b }
          sp := { w.sp with ret := w.sp.ret + amt, sv := w.sp.sv + amt } }
      else none
  else none

/-- `ReturnInsurance` (pool-admin-gated): the admin's own tokens into the stake vault, capped by the
outstanding flushed amount. No core write. -/
def returnIns (w : World) (u amt : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ 0 < amt ∧ amt + w.sp.ret ≤ w.sp.fl ∧
      amt ≤ w.tok u then
    some { w with sp := { w.sp with ret := w.sp.ret + amt, sv := w.sp.sv + amt }
                  tok := upd w.tok u (w.tok u - amt) }
  else none

/-- `SetMarketResolved` (pool-admin-gated, once): blocks deposits only. -/
def setResolved (w : World) (u : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.resolved = false then
    some { w with sp := { w.sp with resolved := true } }
  else none

/-- `BindInsuranceOperator` (pool-admin-gated). -/
def bindOperator (w : World) (u : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin then
    some { w with sp := { w.sp with opBound := true } }
  else none

/-- `RotateInsuranceOperator` (pool-admin-gated): the PDA gives the operator role away. -/
def rotateOperator (w : World) (u : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin then
    some { w with sp := { w.sp with opBound := false } }
  else none

/-- Every M2 authority transition (`StakeMath.authStep`, frozen Part D). -/
def authOp (w : World) (op : AuthOp) : Option World :=
  match authStep w.pda w.sp.pool w.sp.auth op with
  | none => none
  | some a' => some { w with sp := { w.sp with auth := a' } }

/-- ENVIRONMENT: a core budget inflow into `I` from trader capital that mints no units
(maintenance fee, crank insurance delta, ...): the GH#654 source of ununitised insurance. -/
def feeIn (w : World) (x : Nat) : Option World :=
  if x ≤ w.core.C then some { w with core := { w.core with C := w.core.C - x, I := w.core.I + x } }
  else none

/-- ENVIRONMENT: insurance absorbs a loss `L` (bankruptcy shortfall) before any trader capital;
the covered part `min I L` goes to the counterparties' capital, the residual to ADL (out of
model). Units are unchanged (pro rata across classes). -/
def absorb (w : World) (L : Nat) : Option World :=
  some { w with core := { w.core with I := w.core.I - min w.core.I L,
                                       C := w.core.C + min w.core.I L } }

inductive Op
  | deposit (u amt now : Nat)
  | withdraw (u l now : Nat)
  | flush (u amt : Nat)
  | recover (u amt : Nat) (capOk : Bool)
  | returnIns (u amt : Nat)
  | setResolved (u : Nat)
  | bindOperator (u : Nat)
  | rotateOperator (u : Nat)
  | auth (u : Nat) (op : AuthOp)
  | feeIn (x : Nat)
  | absorb (L : Nat)

/-- The account whose token balance an op may move (`0` for ops that move none). -/
def Op.signer : Op → Key
  | .deposit u _ _ => u
  | .withdraw u _ _ => u
  | .flush u _ => u
  | .recover u _ _ => u
  | .returnIns u _ => u
  | .setResolved u => u
  | .bindOperator u => u
  | .rotateOperator u => u
  | .auth u _ => u
  | .feeIn _ => 0
  | .absorb _ => 0

/-- Environment (core) events, not stake instructions. -/
def Op.isEnv : Op → Bool
  | .feeIn _ => true
  | .absorb _ => true
  | _ => false

/-- Stake ops that reach the core (`flush`, `recover`). -/
def Op.reachesCore : Op → Bool
  | .flush _ _ => true
  | .recover _ _ _ => true
  | _ => false

def step (w : World) : Op → Option World
  | .deposit u amt now => deposit w u amt now
  | .withdraw u l now => withdraw w u l now
  | .flush u amt => flush w u amt
  | .recover u amt capOk => recover w u amt capOk
  | .returnIns u amt => returnIns w u amt
  | .setResolved u => setResolved w u
  | .bindOperator u => bindOperator w u
  | .rotateOperator u => rotateOperator w u
  | .auth _ op => authOp w op
  | .feeIn x => feeIn w x
  | .absorb L => absorb w L

def runOps : World → List Op → Option World
  | w, [] => some w
  | w, o :: os => match step w o with
    | none => none
    | some w' => runOps w' os

/-! ===========================================================================
    SECTION 3: helper lemmas (all proved)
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

/-- A depositor's LP never exceeds the supply. -/
theorem lp_le_supply (w : World) (hI : WInv w) (u : Key) : w.lp u ≤ w.sp.supply := by
  have := hI.2.2.2.2.2 [u] (by simp)
  simpa using this

/-- Sum bound after crediting `m` LP to `u` and `m` to the supply. -/
theorem sum_credit (f : Key → Nat) (S u m : Nat)
    (h : ∀ ks : List Key, ks.Nodup → (ks.map f).sum ≤ S) :
    ∀ ks : List Key, ks.Nodup → (ks.map (upd f u (f u + m))).sum ≤ S + m := by
  intro ks hnd
  have he := sum_upd f u (f u + m) ks hnd
  have hs := h ks hnd
  by_cases hu : u ∈ ks
  · simp only [hu, ↓reduceIte] at he; omega
  · simp only [hu, ↓reduceIte] at he; omega

/-- Sum bound after debiting `l ≤ f u` LP from `u` and `l` from the supply. -/
theorem sum_debit (f : Key → Nat) (S u l : Nat) (hl : l ≤ f u)
    (h : ∀ ks : List Key, ks.Nodup → (ks.map f).sum ≤ S) :
    ∀ ks : List Key, ks.Nodup → (ks.map (upd f u (f u - l))).sum ≤ S - l := by
  intro ks hnd
  have he := sum_upd f u (f u - l) ks hnd
  by_cases hu : u ∈ ks
  · have hs := h ks hnd
    simp only [hu, ↓reduceIte] at he; omega
  · have hs := h (u :: ks) (List.nodup_cons.mpr ⟨hu, hnd⟩)
    simp only [List.map_cons, List.sum_cons] at hs
    simp only [hu, ↓reduceIte] at he; omega

theorem ceilDiv_spec (p d : Nat) (hd : 0 < d) : p ≤ ceilDiv p d * d ∧ ceilDiv p d * d < p + d := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod p d
  have h2 := Nat.mod_lt p hd
  by_cases h : p % d = 0
  · simp only [h, ↓reduceIte, Nat.add_zero]
    rw [Nat.mul_comm] at h1
    constructor <;> omega
  · simp only [h, ↓reduceIte]
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm] at h1
    constructor <;> omega

theorem unitsForTopup_spec (x U Im m : Nat) (h : unitsForTopup x U Im = some m) :
    (U = 0 ∧ m = x) ∨ (U ≠ 0 ∧ Im ≠ 0 ∧ m = x * U / Im) := by
  unfold unitsForTopup at h
  by_cases hU : U = 0
  · simp only [hU, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hU, h.symm⟩
  · by_cases hI : Im = 0
    · simp [hU, hI] at h
    · simp only [hU, hI, ↓reduceIte, Option.some.injEq] at h; exact Or.inr ⟨hU, hI, h.symm⟩

/-- `unitsToBurn` succeeds only on a funded ledger, within the free reading, burning a nonzero
number of units that is worth at least the withdrawal (`a*U ≤ b*I`). -/
theorem unitsToBurn_spec (a U If b : Nat) (h : unitsToBurn a U If = some b) :
    U ≠ 0 ∧ If ≠ 0 ∧ a ≤ If ∧ b ≤ U ∧ a * U ≤ b * If ∧ (0 < a → 0 < b) := by
  unfold unitsToBurn at h
  by_cases hc : U = 0 ∨ If = 0 ∨ If < a
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    by_cases hc2 : U < ceilDiv (a * U) If
    · simp [hc2] at h
    · simp only [hc2, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hU : U ≠ 0 := fun e => hc (Or.inl e)
      have hIf : If ≠ 0 := fun e => hc (Or.inr (Or.inl e))
      have haI : a ≤ If := Nat.le_of_not_lt (fun e => hc (Or.inr (Or.inr e)))
      have hs := ceilDiv_spec (a * U) If (Nat.pos_of_ne_zero hIf)
      refine ⟨hU, hIf, haI, Nat.le_of_not_lt hc2, hs.1, fun ha => ?_⟩
      have hpos : 0 < a * U := Nat.mul_pos ha (Nat.pos_of_ne_zero hU)
      rcases Nat.eq_zero_or_pos (ceilDiv (a * U) If) with h0 | h0
      · rw [h0, Nat.zero_mul] at hs; omega
      · exact h0

theorem pre_inv (u : Units) (I : Nat) (live : Bool) (x : Nat) (h : u.uc + u.us = u.U) :
    (u.pre I live x).uc + (u.pre I live x).us = (u.pre I live x).U := by
  unfold Units.pre genesisDue
  by_cases hg : (decide (u.U = 0) && decide (I ≠ 0) && (!live || decide (GEN_MIN ≤ I + x))) = true
  · simp only [hg, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    omega
  · simp only [hg]; exact h

/-- The genesis step either does nothing, or fires on an empty ledger and credits `I` to the
creator class (the stake class holding nothing). -/
theorem pre_cases (u : Units) (I : Nat) (live : Bool) (x : Nat) (h : u.uc + u.us = u.U) :
    (genesisDue u.U I live x = false ∧ u.pre I live x = u) ∨
    (genesisDue u.U I live x = true ∧ u.U = 0 ∧ I ≠ 0 ∧ u.us = 0 ∧
      u.pre I live x = { u with U := I, uc := I }) := by
  unfold Units.pre
  by_cases hg : genesisDue u.U I live x = true
  · right
    simp only [hg, ↓reduceIte, true_and]
    have hg' := hg
    unfold genesisDue at hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
    exact ⟨hg'.1.1, hg'.1.2, by omega, trivial⟩
  · left; simp only [Bool.not_eq_true] at hg; simp [hg]

/-- Floored value comparison across a ratio change (as M4 `value_mono`). -/
theorem value_mono (k I U I' U' : Nat) (hU : 0 < U) (hU' : 0 < U') (h : I * U' ≤ I' * U) :
    k * I / U ≤ k * I' / U' := by
  rw [Nat.le_div_iff_mul_le hU']
  have h1 : k * I / U * U ≤ k * I := Nat.div_mul_le_self _ _
  have h2 : k * I / U * U' * U ≤ k * I' * U := by
    calc k * I / U * U' * U = k * I / U * U * U' := by
          rw [Nat.mul_assoc, Nat.mul_comm U' U, ← Nat.mul_assoc]
      _ ≤ k * I * U' := Nat.mul_le_mul_right _ h1
      _ = k * (I * U') := Nat.mul_assoc _ _ _
      _ ≤ k * (I' * U) := Nat.mul_le_mul_left _ h
      _ = k * I' * U := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right h2 hU

/-- Burn-side ratio fact: `a*U ≤ b*I`, `a ≤ I`, `b ≤ U` ⇒ `I*(U−b) ≤ (I−a)*U`. -/
theorem burn_ratio (a b I U : Nat) (hb : b ≤ U) (h : a * U ≤ b * I) :
    I * (U - b) ≤ (I - a) * U := by
  rw [Nat.mul_sub, Nat.sub_mul]
  have e1 : I * b = b * I := Nat.mul_comm _ _
  rw [e1]
  have : b * I ≤ I * U := by rw [Nat.mul_comm I U]; exact Nat.mul_le_mul_right _ hb
  omega

theorem core_insIn_inv (c : Core) (a : Nat) (h : c.Inv) : (c.insIn a).Inv := by
  unfold Core.Inv Core.insIn at *; simp only; omega
theorem core_insOut_inv (c : Core) (a : Nat) (h : c.Inv) (ha : a ≤ c.I) : (c.insOut a).Inv := by
  unfold Core.Inv Core.insOut at *; simp only; omega

/-! ### Handler specs -/

theorem deposit_spec {w w' : World} {u amt now : Nat} (h : deposit w u amt now = some w') :
    ∃ m, w.sp.resolved = false ∧ 0 < amt ∧ amt ≤ w.tok u ∧
      stakeMint w.sp.supply w.pv amt = some m ∧ 0 < m ∧
      w' = { w with
        sp := { w.sp with dep := w.sp.dep + amt, supply := w.sp.supply + m, sv := w.sp.sv + amt }
        tok := upd w.tok u (w.tok u - amt)
        lp := upd w.lp u (w.lp u + m)
        slot := upd w.slot u now } := by
  unfold deposit at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i m hm
      split at h
      · exact absurd h (by simp)
      · rename_i hm0
        simp only [Option.some.injEq] at h
        exact ⟨m, hc.1, hc.2.1, hc.2.2, hm, Nat.pos_of_ne_zero hm0, h.symm⟩
  · exact absurd h (by simp)

theorem withdraw_spec {w w' : World} {u l now : Nat} (h : withdraw w u l now = some w') :
    ∃ c, 0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown ≤ now ∧
      stakeRedeem w.sp.supply w.pv l = some c ∧ 0 < c ∧ c ≤ w.sp.sv ∧
      w' = { w with
        sp := { w.sp with wd := w.sp.wd + c, supply := w.sp.supply - l, sv := w.sp.sv - c }
        tok := upd w.tok u (w.tok u + c)
        lp := upd w.lp u (w.lp u - l) } := by
  unfold withdraw at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i c hcr
      split at h
      · rename_i hc2
        simp only [Option.some.injEq] at h
        exact ⟨c, hc.1, hc.2.1, hc.2.2, hcr, hc2.1, hc2.2, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem flush_spec {w w' : World} {u amt : Nat} (h : flush w u amt = some w') :
    ∃ m, w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
      w.sp.auth.insAuth = w.pda w.sp.pool ∧ w.live = true ∧ 0 < amt ∧ amt ≤ w.sp.sv ∧
      ¬ (w.un.U ≠ 0 ∧ w.core.I = 0) ∧
      unitsForTopup amt (w.un.pre w.core.I true amt).U w.core.I = some m ∧
      mintAdmissible amt m (w.un.pre w.core.I true amt).U w.core.I = true ∧
      w' = { w with
          core := w.core.insIn amt
          un := { (w.un.pre w.core.I true amt) with
                  U := (w.un.pre w.core.I true amt).U + m,
                  us := (w.un.pre w.core.I true amt).us + m }
          sp := { w.sp with fl := w.sp.fl + amt, sv := w.sp.sv - amt } } := by
  unfold flush at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i m hm
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        exact ⟨m, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2, hm, ha, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem recover_spec {w w' : World} {u amt : Nat} {capOk : Bool} (h : recover w u amt capOk = some w') :
    ∃ b, w.sp.opBound = true ∧ capOk = true ∧ 0 < amt ∧ amt + w.sp.ret ≤ w.sp.fl ∧
      unitsToBurn amt (w.un.pre w.core.I w.live 0).U w.core.I = some b ∧
      b ≤ (w.un.pre w.core.I w.live 0).us ∧
      w' = { w with
          core := w.core.insOut amt
          un := { (w.un.pre w.core.I w.live 0) with
                  U := (w.un.pre w.core.I w.live 0).U - b,
                  us := (w.un.pre w.core.I w.live 0).us - b }
          sp := { w.sp with ret := w.sp.ret + amt, sv := w.sp.sv + amt } } := by
  unfold recover at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i b hb
      split at h
      · rename_i hb2
        simp only [Option.some.injEq] at h
        exact ⟨b, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hb, hb2.1, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem returnIns_spec {w w' : World} {u amt : Nat} (h : returnIns w u amt = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ 0 < amt ∧ amt + w.sp.ret ≤ w.sp.fl ∧
      amt ≤ w.tok u ∧
      w' = { w with sp := { w.sp with ret := w.sp.ret + amt, sv := w.sp.sv + amt }
                    tok := upd w.tok u (w.tok u - amt) } := by
  unfold returnIns at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, h.symm⟩
  · exact absurd h (by simp)

theorem setResolved_spec {w w' : World} {u : Nat} (h : setResolved w u = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
      w' = { w with sp := { w.sp with resolved := true } } := by
  unfold setResolved at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc.1, hc.2.1, h.symm⟩
  · exact absurd h (by simp)

theorem bindOperator_spec {w w' : World} {u : Nat} (h : bindOperator w u = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
      w' = { w with sp := { w.sp with opBound := true } } := by
  unfold bindOperator at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc.1, hc.2, h.symm⟩
  · exact absurd h (by simp)

theorem rotateOperator_spec {w w' : World} {u : Nat} (h : rotateOperator w u = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
      w' = { w with sp := { w.sp with opBound := false } } := by
  unfold rotateOperator at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc.1, hc.2, h.symm⟩
  · exact absurd h (by simp)

theorem authOp_spec {w w' : World} {op : AuthOp} (h : authOp w op = some w') :
    ∃ a', authStep w.pda w.sp.pool w.sp.auth op = some a' ∧
      w' = { w with sp := { w.sp with auth := a' } } := by
  unfold authOp at h
  split at h
  · exact absurd h (by simp)
  · rename_i a' ha
    simp only [Option.some.injEq] at h
    exact ⟨a', ha, h.symm⟩

theorem feeIn_spec {w w' : World} {x : Nat} (h : feeIn w x = some w') :
    x ≤ w.core.C ∧ w' = { w with core := { w.core with C := w.core.C - x, I := w.core.I + x } } := by
  unfold feeIn at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc, h.symm⟩
  · exact absurd h (by simp)

theorem absorb_spec {w w' : World} {L : Nat} (h : absorb w L = some w') :
    w' = { w with core := { w.core with I := w.core.I - min w.core.I L,
                                        C := w.core.C + min w.core.I L } } := by
  unfold absorb at h; simp only [Option.some.injEq] at h; exact h.symm

/-! ===========================================================================
    SECTION 4: SV1 — conservation (Toly form) step + trace, value flow
    =========================================================================== -/

theorem deposit_inv {w w' : World} {u amt now : Nat} (hI : WInv w)
    (h : deposit w u amt now = some w') : WInv w' := by
  obtain ⟨m, _, _, _, _, _, rfl⟩ := deposit_spec h
  obtain ⟨hc, hb, hsv, hr, hu, hs⟩ := hI
  unfold World.pv at hsv
  refine ⟨hc, ?_, ?_, hr, hu, sum_credit w.lp w.sp.supply u m hs⟩
  · simp only; omega
  · simp only [World.pv]; omega

theorem withdraw_inv {w w' : World} {u l now : Nat} (hI : WInv w)
    (h : withdraw w u l now = some w') : WInv w' := by
  obtain ⟨c, _, hl, _, hred, _, hcsv, rfl⟩ := withdraw_spec h
  have hS := Nat.le_trans hl (lp_le_supply w hI u)
  obtain ⟨hc, hb, hsv, hr, hu, hs⟩ := hI
  unfold World.pv at hsv
  refine ⟨hc, ?_, ?_, hr, hu, sum_debit w.lp w.sp.supply u l hl hs⟩
  · simp only; omega
  · simp only [World.pv]; omega

theorem flush_inv {w w' : World} {u amt : Nat} (hI : WInv w) (h : flush w u amt = some w') :
    WInv w' := by
  obtain ⟨m, _, _, _, _, _, hasv, _, _, _, rfl⟩ := flush_spec h
  obtain ⟨hc, hb, hsv, hr, hu, hs⟩ := hI
  have hp := pre_inv w.un w.core.I true amt hu
  unfold World.pv at hsv
  refine ⟨core_insIn_inv _ _ hc, ?_, ?_, ?_, ?_, hs⟩
  · simp only; omega
  · simp only [World.pv]; omega
  · simp only; omega
  · simp only; omega

theorem recover_inv {w w' : World} {u amt : Nat} {capOk : Bool} (hI : WInv w)
    (h : recover w u amt capOk = some w') : WInv w' := by
  obtain ⟨b, _, _, _, hout, hb, hbus, rfl⟩ := recover_spec h
  have hsp := unitsToBurn_spec _ _ _ _ hb
  obtain ⟨hc, hbk, hsv, hr, hu, hs⟩ := hI
  have hp := pre_inv w.un w.core.I w.live 0 hu
  unfold World.pv at hsv
  refine ⟨core_insOut_inv _ _ hc hsp.2.2.1, ?_, ?_, ?_, ?_, hs⟩
  · simp only; omega
  · simp only [World.pv]; omega
  · simp only; omega
  · simp only; omega

theorem returnIns_inv {w w' : World} {u amt : Nat} (hI : WInv w) (h : returnIns w u amt = some w') :
    WInv w' := by
  obtain ⟨_, _, _, hout, _, rfl⟩ := returnIns_spec h
  obtain ⟨hc, hb, hsv, hr, hu, hs⟩ := hI
  unfold World.pv at hsv
  refine ⟨hc, ?_, ?_, ?_, hu, hs⟩
  · simp only; omega
  · simp only [World.pv]; omega
  · simp only; omega

/-- **SV1 `sv1_conservation_tie`**: every op (stake instruction or environment event) preserves the
satellite invariant, in particular Toly's `C + I + R + S + F = V ∧ V ≤ T_actual` for the bound
market, the stake books (`pool value = stake vault`, `returned ≤ flushed`), the unit-class
partition `uc + us = U` and `Σ LP ≤ supply`. -/
theorem sv1_conservation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    WInv w' := by
  cases op with
  | deposit u amt now => exact deposit_inv hI h
  | withdraw u l now => exact withdraw_inv hI h
  | flush u amt => exact flush_inv hI h
  | recover u amt capOk => exact recover_inv (u := u) hI h
  | returnIns u amt => exact returnIns_inv hI h
  | setResolved u => obtain ⟨_, _, rfl⟩ := setResolved_spec h; exact hI
  | bindOperator u => obtain ⟨_, _, rfl⟩ := bindOperator_spec h; exact hI
  | rotateOperator u => obtain ⟨_, _, rfl⟩ := rotateOperator_spec h; exact hI
  | auth u op => obtain ⟨_, _, rfl⟩ := authOp_spec h; exact hI
  | feeIn x =>
    obtain ⟨hx, rfl⟩ := feeIn_spec h
    obtain ⟨⟨hE, hT⟩, hrest⟩ := hI
    exact ⟨⟨by simp only; omega, hT⟩, hrest⟩
  | absorb L =>
    have h' := absorb_spec h; subst h'
    obtain ⟨⟨hE, hT⟩, hrest⟩ := hI
    exact ⟨⟨by simp only; omega, hT⟩, hrest⟩

/-- **SV1 `sv1_conservation_trace`**: trace form. -/
theorem sv1_conservation_trace (ops : List Op) :
    ∀ w w', WInv w → runOps w ops = some w' → WInv w' := by
  induction ops with
  | nil => intro w w' hI h; simp only [runOps, Option.some.injEq] at h; subst h; exact hI
  | cons o os ih =>
    intro w w' hI h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 => rw [hs] at h; exact ih w1 w' (sv1_conservation_tie w w1 o hI hs) h

/-- **SV1 `sv1_value_flow`**: value moves only between the signer's token account, the stake vault
and the market vault `T_actual`, 1:1 (no mint, no burn of value); every other balance is frame. -/
theorem sv1_value_flow (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
      w'.tok op.signer + w'.sp.sv + w'.core.T = w.tok op.signer + w.sp.sv + w.core.T := by
  cases op with
  | deposit u amt now =>
    obtain ⟨m, _, _, hat, _, _, rfl⟩ := deposit_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | withdraw u l now =>
    obtain ⟨c, _, _, _, _, _, hcsv, rfl⟩ := withdraw_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | flush u amt =>
    obtain ⟨m, _, _, _, _, _, hasv, _, _, _, rfl⟩ := flush_spec h
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [Core.insIn]; omega
  | recover u amt capOk =>
    obtain ⟨b, _, _, _, _, hb, _, rfl⟩ := recover_spec (u := u) h
    have hsp := unitsToBurn_spec _ _ _ _ hb
    have hE := hI.1
    unfold Core.Inv at hE
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [Core.insOut]; omega
  | returnIns u amt =>
    obtain ⟨_, _, _, _, hat, rfl⟩ := returnIns_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | setResolved u => obtain ⟨_, _, rfl⟩ := setResolved_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | bindOperator u => obtain ⟨_, _, rfl⟩ := bindOperator_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | rotateOperator u => obtain ⟨_, _, rfl⟩ := rotateOperator_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | auth u op => obtain ⟨_, _, rfl⟩ := authOp_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | feeIn x => obtain ⟨_, rfl⟩ := feeIn_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | absorb L => have h' := absorb_spec h; subst h'; exact ⟨fun _ _ => rfl, rfl⟩

/-- **SV1 `sv1_pool_value_is_vault`**: under the invariant the V2.2 pool value is always defined
(no brick) and equals the stake vault balance (no phantom value). -/
theorem sv1_pool_value_is_vault (w : World) (hI : WInv w) :
    pvV22 w.sp.dep w.sp.wd w.sp.fl w.sp.ret = some w.sp.sv := by
  obtain ⟨_, hb, hsv, _⟩ := hI
  unfold World.pv at hsv
  unfold pvV22
  simp only [hb, ↓reduceIte, Option.some.injEq]
  omega

/-- `pvV22_extends`: V2.2's order-free pool value succeeds wherever the 50bf3d2 formula (frozen
`StakeMath.poolValue`, A10) does, with the same value. -/
theorem pvV22_extends {dep wd fl ret v : Nat} (h : poolValue dep wd fl ret = some v) :
    pvV22 dep wd fl ret = some v := by
  obtain ⟨hle, hv⟩ := (pool_value_some_iff dep wd fl ret v).mp h
  unfold pvV22
  have : wd + fl ≤ dep + ret := by omega
  simp only [this, ↓reduceIte, Option.some.injEq]
  omega

/-! ===========================================================================
    SECTION 5: SV2 — footprint / per-market isolation
    =========================================================================== -/

/-- **SV2 `sv2_footprint`**: every op leaves every OTHER market, the PDA map, `R`, `S`, `F` and all
portfolios untouched, and every non-signer's token / LP / cooldown entry untouched. Stake
instructions never touch trader capital `C`; only `flush` / `recover` reach the core at all, and
then only `I, V, T` of the bound market. Environment events touch neither the stake books, the
units ledger nor any token account. -/
theorem sv2_footprint (w w' : World) (op : Op) (h : step w op = some w') :
    w'.others = w.others ∧ w'.pda = w.pda ∧ w'.core.R = w.core.R ∧ w'.core.S = w.core.S ∧
    w'.core.F = w.core.F ∧ w'.core.pfl = w.core.pfl ∧
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k ∧ w'.lp k = w.lp k ∧ w'.slot k = w.slot k) ∧
    (op.isEnv = false → w'.core.C = w.core.C) ∧
    (op.isEnv = false → op.reachesCore = false → w'.core = w.core) ∧
    (op.isEnv = true → w'.sp = w.sp ∧ w'.un = w.un ∧ w'.tok = w.tok) := by
  cases op with
  | deposit u amt now =>
    obtain ⟨m, _, _, _, _, _, rfl⟩ := deposit_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk, upd_ne _ _ hk⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | withdraw u l now =>
    obtain ⟨c, _, _, _, _, _, _, rfl⟩ := withdraw_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | flush u amt =>
    obtain ⟨m, _, _, _, _, _, _, _, _, _, rfl⟩ := flush_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ hr => absurd hr (by simp [Op.reachesCore]),
      fun he => absurd he (by simp [Op.isEnv])⟩
  | recover u amt capOk =>
    obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recover_spec (u := u) h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ hr => absurd hr (by simp [Op.reachesCore]),
      fun he => absurd he (by simp [Op.isEnv])⟩
  | returnIns u amt =>
    obtain ⟨_, _, _, _, _, rfl⟩ := returnIns_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ⟨upd_ne _ _ hk, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | setResolved u =>
    obtain ⟨_, _, rfl⟩ := setResolved_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | bindOperator u =>
    obtain ⟨_, _, rfl⟩ := bindOperator_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | rotateOperator u =>
    obtain ⟨_, _, rfl⟩ := rotateOperator_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | auth u op =>
    obtain ⟨_, _, rfl⟩ := authOp_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => rfl, fun he => absurd he (by simp [Op.isEnv])⟩
  | feeIn x =>
    obtain ⟨_, rfl⟩ := feeIn_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun he => absurd he (by simp [Op.isEnv]), fun he => absurd he (by simp [Op.isEnv]),
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | absorb L =>
    have h' := absorb_spec h; subst h'
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun he => absurd he (by simp [Op.isEnv]), fun he => absurd he (by simp [Op.isEnv]),
      fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- **SV2 `sv2_isolation_trace`**: over any trace, every other market, `R`, `S`, `F`, the
portfolios and the PDA map are untouched. -/
theorem sv2_isolation_trace (ops : List Op) :
    ∀ w w', runOps w ops = some w' →
      w'.others = w.others ∧ w'.core.R = w.core.R ∧ w'.core.S = w.core.S ∧
      w'.core.F = w.core.F ∧ w'.core.pfl = w.core.pfl ∧ w'.pda = w.pda := by
  induction ops with
  | nil => intro w w' h; simp only [runOps, Option.some.injEq] at h; subst h; simp
  | cons o os ih =>
    intro w w' h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 =>
      rw [hs] at h
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih w1 w' h
      obtain ⟨f1, f2, f3, f4, f5, f6, _⟩ := sv2_footprint w w1 o hs
      exact ⟨e1.trans f1, e2.trans f3, e3.trans f4, e4.trans f5, e5.trans f6, e6.trans f2⟩

/-! ===========================================================================
    SECTION 6: SV3 — insurance entitlement of non-participants, first-loss order
    =========================================================================== -/

/-- **SV3 `sv3_creator_flush`**: a flush never lowers the creator class's insurance value, and
never writes the creator units except by the GH#654 genesis credit of pre-existing insurance. -/
theorem sv3_creator_flush (w w' : World) (u amt : Nat) (hI : WInv w) (h : flush w u amt = some w') :
    w.creatorEnt ≤ w'.creatorEnt ∧
      (w'.un.uc = w.un.uc ∨ (w.un.U = 0 ∧ 0 < w.core.I ∧ w'.un.uc = w.core.I)) := by
  obtain ⟨m, _, _, _, _, _, _, hnz, hm, _, rfl⟩ := flush_spec h
  have hu := hI.2.2.2.2.1
  rcases pre_cases w.un w.core.I true amt hu with ⟨_, hp⟩ | ⟨_, hU0, hI0, _, hp⟩
  · rw [hp] at hm ⊢
    refine ⟨?_, Or.inl rfl⟩
    unfold World.creatorEnt
    simp only [Core.insIn]
    by_cases hU : w.un.U = 0
    · simp [hU]
    · rcases unitsForTopup_spec _ _ _ _ hm with ⟨h0, _⟩ | ⟨_, hIm, hmeq⟩
      · exact absurd h0 hU
      · have hU' : w.un.U + m ≠ 0 := by omega
        simp only [hU, hU', ↓reduceIte]
        have hmI : m * w.core.I ≤ amt * w.un.U := by rw [hmeq]; exact Nat.div_mul_le_self _ _
        apply value_mono _ _ _ _ _ (by omega) (by omega)
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w.core.I m]; omega
  · rw [hp]
    refine ⟨?_, Or.inr ⟨hU0, Nat.pos_of_ne_zero hI0, rfl⟩⟩
    unfold World.creatorEnt
    simp [hU0]

/-- **SV3 `sv3_gh654_genesis_credit`** (REVIEW-M4 P0-2 applied to M2, CLOSED): when insurance
exists with no unit outstanding (`U = 0 < I`, e.g. fee inflows after an empty genesis), any
successful flush first credits ALL of it to the creator class 1:1, and the stake class ends with
exactly its own top-up: the stake can never capture pre-existing insurance. -/
theorem sv3_gh654_genesis_credit (w w' : World) (u amt : Nat) (hI : WInv w)
    (hU : w.un.U = 0) (hIpos : 0 < w.core.I) (h : flush w u amt = some w') :
    w'.un.uc = w.core.I ∧ w'.creatorEnt = w.core.I ∧ w'.un.us = amt ∧ w'.stakeEnt = amt := by
  obtain ⟨m, _, _, _, _, _, _, _, hm, hadm, rfl⟩ := flush_spec h
  have hu := hI.2.2.2.2.1
  rcases pre_cases w.un w.core.I true amt hu with ⟨hg, hp⟩ | ⟨_, _, hI0, hus0, hp⟩
  · exfalso
    rw [hp, hU] at hm hadm
    unfold genesisDue at hg
    simp only [hU, Nat.ne_of_gt hIpos, decide_true, Bool.true_and, Bool.not_true,
      Bool.false_or, decide_eq_false_iff_not, Nat.not_le, ne_eq, not_false_eq_true] at hg
    unfold unitsForTopup at hm
    simp only [↓reduceIte, Option.some.injEq] at hm
    subst hm
    unfold mintAdmissible at hadm
    have ha0 : amt ≠ 0 := by
      intro e; subst e; omega
    simp only [ha0, ↓reduceIte, decide_eq_true_eq] at hadm
    omega
  · rw [hp] at hm ⊢
    unfold unitsForTopup at hm
    simp only [Nat.ne_of_gt hIpos, ↓reduceIte, Option.some.injEq,
      Nat.mul_div_cancel _ hIpos] at hm
    subst hm
    have hpos : 0 < w.core.I + amt := by omega
    have hne : w.core.I + amt ≠ 0 := by omega
    refine ⟨rfl, ?_, by simp only; omega, ?_⟩
    · unfold World.creatorEnt
      simp only [Core.insIn, hne, ↓reduceIte]
      exact Nat.mul_div_cancel _ hpos
    · unfold World.stakeEnt
      simp only [Core.insIn, hne, ↓reduceIte, hus0, Nat.zero_add]
      exact Nat.mul_div_cancel _ hpos

/-- A successful recovery never runs the genesis (the stake class would hold nothing to burn). -/
theorem recover_no_genesis {w w' : World} {u amt : Nat} {capOk : Bool} (hI : WInv w)
    (h : recover w u amt capOk = some w') : w.un.pre w.core.I w.live 0 = w.un := by
  obtain ⟨b, _, _, ha0, _, hb, hbus, _⟩ := recover_spec h
  rcases pre_cases w.un w.core.I w.live 0 hI.2.2.2.2.1 with ⟨_, hp⟩ | ⟨_, _, _, hus0, hp⟩
  · exact hp
  · exfalso
    have hb0 := (unitsToBurn_spec _ _ _ _ hb).2.2.2.2.2 ha0
    rw [hp] at hbus; simp only at hbus; omega

/-- **SV3 `sv3_recover_backed`**: a recovery is capped by the outstanding flushed amount, burns
only STAKE-class units (a nonzero number of them), and those units are worth at least what it
takes (`amt*U ≤ b*I`); the creator class's units are untouched. -/
theorem sv3_recover_backed (w w' : World) (u amt : Nat) (capOk : Bool) (hI : WInv w)
    (h : recover w u amt capOk = some w') :
    ∃ b, 0 < b ∧ b ≤ w.un.us ∧ amt * w.un.U ≤ b * w.core.I ∧ amt + w.sp.ret ≤ w.sp.fl ∧
      w'.un.us = w.un.us - b ∧ w'.un.U = w.un.U - b ∧ w'.un.uc = w.un.uc := by
  have hng := recover_no_genesis hI h
  obtain ⟨b, _, _, ha0, hout, hb, hbus, rfl⟩ := recover_spec h
  rw [hng] at hb hbus ⊢
  have hsp := unitsToBurn_spec _ _ _ _ hb
  exact ⟨b, hsp.2.2.2.2.2 ha0, hbus, hsp.2.2.2.2.1, hout, rfl, rfl, rfl⟩

/-- **SV3 `sv3_creator_recover`**: a recovery never lowers the creator class's insurance value. -/
theorem sv3_creator_recover (w w' : World) (u amt : Nat) (capOk : Bool) (hI : WInv w)
    (h : recover w u amt capOk = some w') : w.creatorEnt ≤ w'.creatorEnt := by
  obtain ⟨b, hb0, hbus, hback, _, _, hU', huc'⟩ := sv3_recover_backed w w' u amt capOk hI h
  have hu := hI.2.2.2.2.1
  have hcI : w'.core.I = w.core.I - amt := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := recover_spec (u := u) h; rfl
  unfold World.creatorEnt
  rw [hU', huc', hcI]
  have hU0 : w.un.U ≠ 0 := by omega
  simp only [hU0, ↓reduceIte]
  by_cases hUb : w.un.U - b = 0
  · have : w.un.uc = 0 := by omega
    simp [this]
  · simp only [hUb, ↓reduceIte]
    exact value_mono _ _ _ _ _ (by omega) (by omega)
      (burn_ratio amt b w.core.I w.un.U (by omega) hback)

/-- **SV3 `sv3_first_loss_order`**: a loss is charged to the insurance fund before any trader
capital (`C` never falls; the covered part is exactly `min I L`), the uncovered residual is the
frozen kernel's `firstLoss` residual and is zero iff the loss fits in `I` (B6), and inside `I` the
loss is pro rata: units are unchanged and neither class's value rises. -/
theorem sv3_first_loss_order (w w' : World) (L : Nat) (h : absorb w L = some w') :
    w.core.C ≤ w'.core.C ∧ w.core.I - w'.core.I = min w.core.I L ∧
      L - (w.core.I - w'.core.I) = (firstLoss w.core.I 0 L).2.2 ∧
      (L - (w.core.I - w'.core.I) = 0 ↔ L ≤ w.core.I) ∧
      w'.un = w.un ∧ w'.creatorEnt ≤ w.creatorEnt ∧ w'.stakeEnt ≤ w.stakeEnt := by
  have h' := absorb_spec h; subst h'
  have hres : L - (w.core.I - (w.core.I - min w.core.I L)) = (firstLoss w.core.I 0 L).2.2 := by
    simp only [firstLoss]; omega
  have hB6 := first_loss_uncovered_zero_iff w.core.I 0 L
  rw [Nat.add_zero] at hB6
  refine ⟨by simp only; omega, by simp only; omega, hres, by rw [hres]; exact hB6, rfl, ?_, ?_⟩
  · unfold World.creatorEnt
    by_cases hU : w.un.U = 0
    · simp [hU]
    · simp only [hU, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  · unfold World.stakeEnt
    by_cases hU : w.un.U = 0
    · simp [hU]
    · simp only [hU, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-! ===========================================================================
    SECTION 7: SV4 — can_always_withdraw for stakers (exact refusal set), trader backing
    =========================================================================== -/

/-- **SV4 `sv4_withdraw_exact`**: under the invariant a staker's withdrawal of `l` LP is refused
EXACTLY when the amount is zero, exceeds its LP, the cooldown has not elapsed, or the pro-rata
payout `l * pv / supply` rounds to zero. Liquidity is never a refusal (pool value = stake vault),
and the set mentions no key, no binding, no resolution flag and no core state. -/
theorem sv4_withdraw_exact (w : World) (u l now : Nat) (hI : WInv w) :
    withdraw w u l now ≠ none ↔
      (0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown ≤ now ∧ 0 < l * w.pv / w.sp.supply) := by
  constructor
  · intro hne
    cases hw : withdraw w u l now with
    | none => exact absurd hw hne
    | some w' =>
      obtain ⟨c, h0, hl, hcd, hred, hc0, _, _⟩ := withdraw_spec hw
      obtain ⟨_, hc⟩ := stakeRedeem_some hred
      exact ⟨h0, hl, hcd, hc ▸ hc0⟩
  · rintro ⟨h0, hl, hcd, hpos⟩
    have hS : l ≤ w.sp.supply := Nat.le_trans hl (lp_le_supply w hI u)
    have hS0 : w.sp.supply ≠ 0 := by omega
    have hr : stakeRedeem w.sp.supply w.pv l = some (l * w.pv / w.sp.supply) := by
      simp [stakeRedeem, hS0]
    have hle := stake_redeem_le_pool hS hr
    have hsv := hI.2.2.1
    unfold withdraw
    simp only [show (0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown ≤ now) from ⟨h0, hl, hcd⟩, hr]
    simp only [show (0 < l * w.pv / w.sp.supply ∧ l * w.pv / w.sp.supply ≤ w.sp.sv) from
      ⟨hpos, by omega⟩]
    simp

/-- **SV4 `sv4_full_exit`**: after the cooldown, a staker holding LP can always withdraw ALL of it
unless its whole position is worth less than one atom. -/
theorem sv4_full_exit (w : World) (u now : Nat) (hI : WInv w) (hl : 0 < w.lp u)
    (hcd : w.slot u + w.sp.cooldown ≤ now) (hv : 0 < w.lp u * w.pv / w.sp.supply) :
    withdraw w u (w.lp u) now ≠ none :=
  (sv4_withdraw_exact w u (w.lp u) now hI).mpr ⟨hl, Nat.le_refl _, hcd, hv⟩

/-- **SV4 `sv4_withdraw_guards`** (REVIEW-M4 P1-5 applied to M2, CLOSED): a successful withdrawal
pays a POSITIVE amount (no zero-payout burn), runs only with `0 < supply` and `l ≤ supply`, pays
exactly the pro-rata floor `l * pv / supply ≤ pv`, and debits the stake vault and the books by
exactly the payout (no `Nat` truncation anywhere). -/
theorem sv4_withdraw_guards (w w' : World) (u l now : Nat) (hI : WInv w)
    (h : withdraw w u l now = some w') :
    ∃ c, 0 < c ∧ 0 < w.sp.supply ∧ l ≤ w.sp.supply ∧ c = l * w.pv / w.sp.supply ∧ c ≤ w.pv ∧
      w'.sp.sv + c = w.sp.sv ∧ w'.sp.supply + l = w.sp.supply ∧ w'.tok u = w.tok u + c ∧
      w'.pv + c = w.pv := by
  obtain ⟨c, _, hl, _, hred, hc0, hcsv, rfl⟩ := withdraw_spec h
  have hS := Nat.le_trans hl (lp_le_supply w hI u)
  obtain ⟨hsp, hc⟩ := stakeRedeem_some hred
  have hle := stake_redeem_le_pool hS hred
  have hb := hI.2.1
  refine ⟨c, hc0, hsp, hS, hc, hle, ?_, ?_, upd_same _ _ _, ?_⟩
  · simp only; omega
  · simp only; omega
  · unfold World.pv at hle ⊢; simp only; omega

/-- **SV4 `sv4_trader_backing`** (Thm 4a/4b tie): every stake instruction leaves trader capital `C`
unchanged and fully backed, `C ≤ V ≤ T_actual`, so any withdrawal the core allows before the op is
still backed after it; stake ops write no market risk state (SV2). -/
theorem sv4_trader_backing (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w')
    (hst : op.isEnv = false) :
    w'.core.C = w.core.C ∧ w'.core.C ≤ w'.core.V ∧ w'.core.V ≤ w'.core.T := by
  have hI' := sv1_conservation_tie w w' op hI h
  obtain ⟨_, _, _, _, _, _, _, hC, _⟩ := sv2_footprint w w' op h
  obtain ⟨hE, hT⟩ := hI'.1
  exact ⟨hC hst, by omega, hT⟩

/-! ===========================================================================
    SECTION 8: SV5 — zero-key per frozen D3 (both burns + insAuth bound to the pool PDA)
    =========================================================================== -/

/-- Frozen D3 `ZeroKey` lifted to the world: asset admin, pool admin and pending admin burned,
and the insurance authority bound to this pool's `vault_auth` PDA. -/
def ZeroKeyW (w : World) : Prop :=
  w.sp.auth.assetAdmin = 0 ∧ w.sp.auth.poolAdmin = 0 ∧ w.sp.auth.pending = 0 ∧
    w.sp.auth.insAuth = w.pda w.sp.pool

/-- **SV5 `sv5_admin_ops_refused`**: in the zero-key state every pool-admin-gated op is refused. -/
theorem sv5_admin_ops_refused (w : World) (hz : ZeroKeyW w) (u amt : Nat) :
    flush w u amt = none ∧ returnIns w u amt = none ∧ setResolved w u = none ∧
      bindOperator w u = none ∧ rotateOperator w u = none := by
  have hP := hz.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [flush, returnIns, setResolved, bindOperator, rotateOperator, hP]

/-- **SV5 `sv5_zero_key_step`**: in the zero-key state NO op (stake instruction, authority op or
environment event) changes the authority record, the operator binding, the resolved flag, the
pool id or the PDA map (via frozen D3 `burned_absorbing`). -/
theorem sv5_zero_key_step (w w' : World) (op : Op) (hz : ZeroKeyW w) (h : step w op = some w') :
    w'.sp.auth = w.sp.auth ∧ w'.sp.opBound = w.sp.opBound ∧ w'.sp.resolved = w.sp.resolved ∧
      w'.sp.pool = w.sp.pool ∧ w'.pda = w.pda := by
  obtain ⟨hA, hP, hPend, hB⟩ := hz
  cases op with
  | deposit u amt now => obtain ⟨m, _, _, _, _, _, rfl⟩ := deposit_spec h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | withdraw u l now => obtain ⟨c, _, _, _, _, _, _, rfl⟩ := withdraw_spec h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | flush u amt => obtain ⟨_, hp, _⟩ := flush_spec h; exact absurd hP hp
  | recover u amt capOk =>
    obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recover_spec (u := u) h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | returnIns u amt => obtain ⟨hp, _⟩ := returnIns_spec h; exact absurd hP hp
  | setResolved u => obtain ⟨hp, _⟩ := setResolved_spec h; exact absurd hP hp
  | bindOperator u => obtain ⟨hp, _⟩ := bindOperator_spec h; exact absurd hP hp
  | rotateOperator u => obtain ⟨hp, _⟩ := rotateOperator_spec h; exact absurd hP hp
  | auth u op =>
    obtain ⟨a', ha, rfl⟩ := authOp_spec h
    have hd := burned_absorbing hA hP hPend hB [op]
    simp only [authRun, ha, Option.getD_some] at hd
    exact ⟨hd, rfl, rfl, rfl, rfl⟩
  | feeIn x => obtain ⟨_, rfl⟩ := feeIn_spec h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | absorb L => have h' := absorb_spec h; subst h'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **SV5 `sv5_zero_key_trace`**: the zero-key state is absorbing over any trace: the authority
record and the operator binding never change again. -/
theorem sv5_zero_key_trace (ops : List Op) :
    ∀ w w', ZeroKeyW w → runOps w ops = some w' →
      ZeroKeyW w' ∧ w'.sp.auth = w.sp.auth ∧ w'.sp.opBound = w.sp.opBound := by
  induction ops with
  | nil => intro w w' hz h; simp only [runOps, Option.some.injEq] at h; subst h; exact ⟨hz, rfl, rfl⟩
  | cons o os ih =>
    intro w w' hz h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 =>
      rw [hs] at h
      obtain ⟨e1, e2, _, e4, e5⟩ := sv5_zero_key_step w w1 o hz hs
      have hz1 : ZeroKeyW w1 := by
        obtain ⟨hA, hP, hPend, hB⟩ := hz
        refine ⟨e1 ▸ hA, e1 ▸ hP, e1 ▸ hPend, ?_⟩
        rw [e1, e4, e5]; exact hB
      obtain ⟨hz', f1, f2⟩ := ih w1 w' hz1 h
      exact ⟨hz', f1.trans e1, f2.trans e2⟩

/-- **SV5 `sv5_flush_needs_bound_admin`**: insurance is deployed only by the live pool admin, on a
Live market, through the PDA-bound insurance authority. -/
theorem sv5_flush_needs_bound_admin (w w' : World) (u amt : Nat) (h : flush w u amt = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.auth.insAuth = w.pda w.sp.pool ∧
      w.live = true := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := flush_spec h
  exact ⟨h1, h2, h3, h4⟩

/-- **SV5 `sv5_zero_key_exit`**: zero-key never strands stakers: in the zero-key state the exact
refusal set of SV4 still applies (no key is needed to exit). -/
theorem sv5_zero_key_exit (w : World) (u l now : Nat) (_hz : ZeroKeyW w) (hI : WInv w)
    (h0 : 0 < l) (hl : l ≤ w.lp u) (hcd : w.slot u + w.sp.cooldown ≤ now)
    (hv : 0 < l * w.pv / w.sp.supply) : withdraw w u l now ≠ none :=
  (sv4_withdraw_exact w u l now hI).mpr ⟨h0, hl, hcd, hv⟩


/-! ===========================================================================
    SECTION 9: review cross-checks (REVIEW-M4-gemini P0-2, P1-4, P1-5 applied to M2) and
    NON-VACUITY witnesses (every theorem's hypotheses are satisfiable)
    =========================================================================== -/

theorem sum_zero (ks : List Key) : (ks.map (fun _ : Key => (0 : Nat))).sum = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ih]

theorem sum_single_le (r v : Nat) (ks : List Key) (hnd : ks.Nodup) :
    (ks.map (upd (fun _ => 0) r v)).sum ≤ v := by
  have he := sum_upd (fun _ => 0) r v ks hnd
  rw [sum_zero] at he
  by_cases hr : r ∈ ks
  · simp only [hr, ↓reduceIte] at he; omega
  · simp only [hr, ↓reduceIte] at he; omega

/-- Base world: one staker (key 5, 10 tokens of 6 decimals staked), pool admin 7 (5 tokens), pool 9
bound (`pda = id`, `insAuth = 9`), operator bound, Live market with 20 tokens of trader capital, no
insurance, empty units ledger. -/
def w0 : World :=
  { core := { C := 20000000, I := 0, R := 0, S := 0, F := 0, V := 20000000, T := 20000000,
              pfl := fun _ => 0 }
    others := fun _ => 0
    live := true
    un := { U := 0, uc := 0, us := 0 }
    sp := { dep := 10000000, wd := 0, fl := 0, ret := 0, supply := 10000000, sv := 10000000,
            cooldown := 0, pool := 9, resolved := false, opBound := true, auth := ⟨0, 7, 0, 9⟩ }
    pda := id
    tok := upd (upd (fun _ => 0) 5 10000000) 7 5000000
    lp := upd (fun _ => 0) 5 10000000
    slot := fun _ => 0 }

theorem w0_inv : WInv w0 :=
  ⟨⟨rfl, Nat.le_refl _⟩, by decide, rfl, by decide, rfl,
    fun ks hnd => sum_single_le 5 10000000 ks hnd⟩

/-- Every state reachable from `w0` satisfies the invariant (SV1 trace). -/
theorem reach_inv (ops : List Op) (h : (runOps w0 ops).isSome = true) :
    WInv ((runOps w0 ops).get h) :=
  sv1_conservation_trace ops w0 _ w0_inv (Option.some_get h).symm

/-- The zero-key base world: both admins burned, `insAuth` bound to the pool PDA. -/
def wZ : World := { w0 with sp := { w0.sp with auth := ⟨0, 0, 0, 9⟩ } }
theorem wZ_inv : WInv wZ := w0_inv
theorem wZ_zero : ZeroKeyW wZ := ⟨rfl, rfl, rfl, rfl⟩

/-- **`rv_old_pool_value_brick`** (historical finding F-M2-1 at @50bf3d2, fixed by #169 in V2.2):
after flush → full recovery → a partial withdrawal, the 50bf3d2 left-to-right formula (frozen
`StakeMath.poolValue`) is `none` — every later deposit / withdraw / flush would be refused with
4 tokens still in the stake vault — while the V2.2 value is defined and equals the vault. -/
theorem rv_old_pool_value_brick :
    (runOps w0 [.flush 7 5000000, .recover 3 5000000 true, .withdraw 5 6000000 0]).map
      (fun w => (poolValue w.sp.dep w.sp.wd w.sp.fl w.sp.ret,
                 pvV22 w.sp.dep w.sp.wd w.sp.fl w.sp.ret, w.sp.sv)) =
      some (none, some 4000000, 4000000) := by decide

/-- ... and in V2.2 the remaining staker still exits in full from that state. -/
theorem rv_old_brick_v22_exit :
    (runOps w0 [.flush 7 5000000, .recover 3 5000000 true, .withdraw 5 6000000 0,
      .withdraw 5 4000000 0]).map (fun w => (w.sp.sv, w.sp.supply, w.tok 5)) =
      some (0, 0, 20000000) := by decide

/-- **`rv_w1_bypass_to_U1`** (REVIEW-M4 P1-4 applied to M2 — EXPOSED, finding F-M2-W1): after a
minimum (1-token) genesis flush, a PERMISSIONLESS `RecoverFlushedInsurance` of all but one atom
passes the R-2 burn gate and leaves the units ledger at `U = 1`. -/
theorem rv_w1_bypass_to_U1 :
    (runOps w0 [.flush 7 1000000, .recover 3 999999 true]).map
      (fun w => (w.un.U, w.un.us, w.core.I)) = some (1, 1, 1) := by decide

/-- **`rv_w1_flush_dos`**: from `U = 1`, a 15-token fee inflow makes the admin's 0.5-token flush
mint zero units, so the W-1 gate refuses it (deployment DoS), while the same flush after an
honest genesis without the bypass is admitted. RETRACTED (gfix): this is NOT "liveness only".
In this `U = 1` state any recovery burns the whole stake class (R-2 exemption) and can forfeit
almost all of the stake's value to the creator class (F-M2-R2; see `StakeVaultV5`). -/
theorem rv_w1_flush_dos :
    (runOps w0 [.flush 7 1000000, .recover 3 999999 true, .feeIn 15000000,
      .flush 7 500000]).isNone = true ∧
    (runOps w0 [.flush 7 1000000, .feeIn 15000000, .flush 7 500000]).isSome = true := by decide

/-- **`rv_gh654_witness`** (REVIEW-M4 P0-2 applied to M2 — CLOSED): 5 tokens of ununitised fee
insurance (`U = 0 < I`), then a 1-token stake flush: the creator class is credited all 5 tokens
and the stake class is worth exactly its 1 token. -/
theorem rv_gh654_witness :
    (runOps w0 [.feeIn 5000000, .flush 7 1000000]).map
      (fun w => (w.un.uc, w.un.us, w.creatorEnt, w.stakeEnt)) =
      some (5000000, 1000000, 5000000, 1000000) := by decide

/-- **`rv_zero_payout_refused`** (REVIEW-M4 P1-5.1 applied to M2 — CLOSED): a burn whose pro-rata
payout floors to zero is refused (V2.2 `ZeroAmount`), instead of burning LP for nothing. -/
theorem rv_zero_payout_refused :
    (runOps w0 [.flush 7 9999999, .withdraw 5 1 0]).isNone = true ∧
    (runOps w0 [.flush 7 9999999, .withdraw 5 10000000 0]).isSome = true := by decide

/-! ### Non-vacuity witnesses, one per theorem family -/

-- SV1 (tie, trace, value flow, pool value = vault) and SV2 (footprint, isolation trace):
-- every op kind succeeds from an invariant state.
example : WInv w0 ∧ (step w0 (.deposit 5 1000000 0)).isSome = true ∧
    (step w0 (.withdraw 5 1000000 0)).isSome = true ∧ (step w0 (.flush 7 2000000)).isSome = true ∧
    (step w0 (.returnIns 7 0)).isNone = true ∧ (step w0 (.setResolved 7)).isSome = true ∧
    (step w0 (.bindOperator 7)).isSome = true ∧ (step w0 (.rotateOperator 7)).isSome = true ∧
    (step w0 (.auth 7 (.burnPoolAdmin 7))).isSome = true ∧ (step w0 (.feeIn 1000)).isSome = true ∧
    (step w0 (.absorb 1000)).isSome = true :=
  ⟨w0_inv, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
example : (runOps w0 [.flush 7 2000000, .recover 3 1000000 true, .returnIns 7 1000000,
    .withdraw 5 1000000 0, .absorb 500000]).isSome = true := by decide
example : ∃ w w', WInv w ∧ step w (.recover 3 1000000 true) = some w' :=
  ⟨(runOps w0 [.flush 7 2000000]).get (by decide), _, reach_inv _ _, (Option.some_get (by decide)).symm⟩
example : ∃ w w', WInv w ∧ step w (.returnIns 7 1000000) = some w' :=
  ⟨(runOps w0 [.flush 7 2000000]).get (by decide), _, reach_inv _ _, (Option.some_get (by decide)).symm⟩
-- pvV22_extends
example : poolValue 100 20 30 5 = some 55 ∧ pvV22 100 20 30 5 = some 55 := by decide
-- SV3 creator_flush (with units outstanding) and GH#654 hypotheses (U = 0 < I, flush succeeds)
example : ∃ w w', WInv w ∧ 0 < w.un.U ∧ flush w 7 1000000 = some w' :=
  ⟨(runOps w0 [.flush 7 2000000]).get (by decide), _, reach_inv _ _, by decide,
    (Option.some_get (by decide)).symm⟩
example : ∃ w w', WInv w ∧ w.un.U = 0 ∧ 0 < w.core.I ∧ flush w 7 1000000 = some w' :=
  ⟨(runOps w0 [.feeIn 5000000]).get (by decide), _, reach_inv _ _, by decide, by decide,
    (Option.some_get (by decide)).symm⟩
-- SV3 recover_backed / creator_recover with a creator class present (U > us)
example : ∃ w w', WInv w ∧ 0 < w.un.uc ∧ recover w 3 1000000 true = some w' :=
  ⟨(runOps w0 [.feeIn 5000000, .flush 7 2000000]).get (by decide), _, reach_inv _ _, by decide,
    (Option.some_get (by decide)).symm⟩
-- SV3 first-loss: a loss larger than I (residual > 0) and one inside I
example : (runOps w0 [.flush 7 2000000, .absorb 3000000]).map (fun w => (w.core.I, w.core.C)) =
    some (0, 22000000) := by decide
example : (runOps w0 [.flush 7 2000000, .absorb 500000]).map (fun w => (w.core.I, w.stakeEnt)) =
    some (1500000, 1500000) := by decide
-- SV4 exact refusal set: both sides inhabited (success; refusal by cooldown)
example : WInv w0 ∧ withdraw w0 5 10000000 0 ≠ none ∧
    withdraw { w0 with sp := { w0.sp with cooldown := 10 } } 5 1 3 = none :=
  ⟨w0_inv, by decide, by decide⟩
-- SV4 full exit / guards / trader backing
example : 0 < w0.lp 5 ∧ w0.slot 5 + w0.sp.cooldown ≤ 0 ∧ 0 < w0.lp 5 * w0.pv / w0.sp.supply := by decide
-- SV5: zero-key world exists, an op succeeds in it, a staker exits in it, a bound flush exists
example : ZeroKeyW wZ ∧ WInv wZ ∧ (step wZ (.deposit 5 1000000 0)).isSome = true ∧
    (step wZ (.auth 0 (.coreTag65 9 4 true))).isNone = true ∧ withdraw wZ 5 10000000 0 ≠ none :=
  ⟨wZ_zero, wZ_inv, by decide, by decide, by decide⟩
example : ∃ w', flush w0 7 1000000 = some w' := ⟨_, (Option.some_get (by decide)).symm⟩

end Percolator.StakeVault
