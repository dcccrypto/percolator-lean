/-
  Percolator.StakeVaultV5
  **M2 satellite (gfix) — the V2.2 FIRST_LOSS stake pool (`percolator-stake` @c83fc2d, v5).**

  Supersedes `Percolator.StakeVault` (b754dcf) as the M2 V2.2 satellite. That model kept the
  pre-v5 admin `FlushToInsurance` (tag 3) and the permissionless `RecoverFlushedInsurance`
  (tag 23); both return `DeprecatedV5` in c83fc2d (processor.rs:432, :464), and c83fc2d cannot
  create a legacy mode-0 pool at all (processor.rs:546). This module models what a c83fc2d
  FIRST_LOSS pool actually does (Gemini REVIEW-M2 P0-1 … P2, claim-checked in
  `seats/m2-gfix/CLAIM-CHECK.md`):

    * pricing on `pool_value_v5 = liquid + deployed` (math.rs:795), `deployed = floor(us·I/U)`
      (math.rs:760), for BOTH deposit and withdraw (processor.rs:1174-1208, 1647-1680);
    * N7 virtual offset `+1/+1` (math.rs:39-127) and the `MINIMUM_LIQUIDITY = 1000` dead-share
      lock at genesis (state.rs:25, processor.rs:2837-2856);
    * withdraw: GH#268 EXCLUSIVE cooldown (`now > last + cooldown`, processor.rs:1559-1569) and
      `LiquidityBufferExhausted` when the payout exceeds the liquid value (processor.rs:1670-1678);
    * deployment by the PERMISSIONLESS `SyncInsuranceDeployment` (tag 31, processor.rs:5373-5558):
      `sync_plan` (math.rs:827) chooses a top-up (core tag 9, needs the pool's BurnAssetAdmin
      flag, :5474) or a recovery (core tag 57 `WithdrawInsuranceAsset`, operator-signed);
    * the wrapper unit hook (`p4_rescue_ins.rs`, `v16_program.rs:39647-39735, 39797-39830`):
      GH#654 genesis, the worthless-ledger RESET (`ins_units_reset_needed`), W-1 mint gate,
      R-2 burn gate INCLUDING its `burned == class_units` exemption (p4_rescue_ins.rs:154);
    * keys: insurance authority AND insurance operator (bound together by tag 19), the M-2
      custody guard on the stake BurnAssetAdmin (processor.rs:2565-2582), no rotation on
      FIRST_LOSS (`NotSupportedOnFirstLoss`, :2660, :2757), the direct wrapper tag-65 burn of the
      asset admin (no M-2, no pool flag), and the BPF upgrade authority's deploy-target power
      (ProposeDeployTarget, :5585-5640).

  Re-uses the frozen kernel `Percolator.StakeMath` (`Auth`, `authStep`, `authRun`, D3
  `burned_absorbing`, B6) and the units kernel of `Percolator.StakeVault` (`genesisDue`,
  `Units.pre`, `unitsForTopup`, `mintAdmissible`, `unitsToBurn`, `burnAdmissible`, `Core`).
  Neither file is changed in substance (frozen statements are untouched).

  Headline theorems (core ties):
    SV1 `sv1_conservation_tie`, `sv1_conservation_trace`, `sv1_value_flow`, `sv1_liquid_is_vault`,
        `sv1_no_orphan`, `sv1_supply_stays_positive` — Toly `C+I+R+S+F = V ∧ V ≤ T_actual`
        (bridge to the compiled core: frozen `StakeMath.bucketsOf_inv`); value moves 1:1 between
        the signer, the stake vault and `T_actual`; the C9 orphan state is unreachable (dead shares).
    SV2 `sv2_footprint`, `sv2_isolation_trace` — per-market isolation.
    SV3 `sv3_creator_sync`, `sv3_gh654_genesis_credit`, `sv3_recover_burns_stake_only`,
        `sv3_sync_no_price_rise`, `sv3_absorb` — insurance entitlement of the creator class
        (never lowered by a stake op; GH#654 credit; reset path), no recovery snipe (a sync never
        raises the pool's share price), loss absorption pro rata with an explicit residual.
    SV4 `sv4_withdraw_exact`, `sv4_withdraw_ok`, `sv4_withdraw_guards`, `sv4_payout_le_pool`,
        `sv4_roundtrip_no_profit`, `sv4_trader_backing` — the EXACT c83fc2d refusal set of a
        FIRST_LOSS withdraw (zero amount, over balance, cooldown (exclusive), zero payout,
        liquidity buffer); can_always_withdraw holds only up to the liquid value (P0-2).
    SV5 `ZeroKeyW` (D3 `ZeroKey` + operator bound + upgrade authority burned),
        `sv5_admin_ops_refused`, `sv5_zero_key_step`, `sv5_zero_key_trace`,
        `sv5_no_key_blocks_exit`, `sv5_deploy_after_burn` — no key survives, and deployment
        stays live and permissionless after the burns.
    Frozen v1 Part D items missing from StakeMath (Gemini P2-1): `ZeroKey`, `zero_key_absorbing` (D3),
        `burned_unbound_residual_key` (D2a), `not_zero_key_witness` (D2b).
    Findings: `r2_exempt_overpay_le_one_unit`, `r2_full_exit_needs_no_exemption`,
        `rv_r2_sync_forfeit`, `rv_w1_sync_small_U`, `rv_w1_topup_dos`, `rv_r2_gh654_forfeit`
        (F-M2-R2 / F-M2-W1); `direct_burn_disables_topup`, `rv_direct_burn_disables_topup`
        (F-M2-BURN).

  ## SPEC DEPARTURE
  1. **Authority-bound pool.** Toly's core is adminless; V2.2 binds the market's insurance
     authority and insurance operator to the pool's `vault_auth` PDA and keeps a pool admin
     (and the stake program's BPF upgrade authority keeps the deploy-target raise). Zero-key only
     under `ZeroKeyW` (both admin burns, both insurance keys bound, upgrade authority burned —
     the last one is a DEPLOYMENT precondition like Toly's `DeploymentFacts`).
     *Alternative:* T4 insurance receipts as the stake, no authority.
  2. **First loss = insurance before traders, pro rata inside `I`.** V2.2 deploys part of the stake
     into the market's insurance as stake-class units; a loss is borne by insurance before trader
     capital, pro rata between the classes (`sv3_absorb`). Frozen Part B's subordination
     (`firstLoss`) is true math but NOT V2.2's allocation (F-M2-B). *Alternative:* plain T4 receipts.
  3. **Units ledger with genesis rule and W-1/R-2 rounding gates** instead of dead units. The W-1
     minimum binds only at genesis, so recoveries can shrink `U` to a few units (F-M2-W1), and the
     R-2 exemption then lets one recovery burn the whole stake class (F-M2-R2: the overpay is at
     most ONE unit's value, `r2_exempt_overpay_le_one_unit`, which is large exactly when `U` is
     small). *Alternative:* a permanent dead-unit floor at genesis and no class exemption
     (`r2_full_exit_needs_no_exemption` shows a genuine full exit never needs it).
  4. **Dead shares (V2.2 fact, not a port decision).** Genesis locks `MINIMUM_LIQUIDITY = 1000` LP
     that nobody owns, priced with the N7 `+1/+1` offset. This contradicts frozen StakeMath's
     "no dead shares" note (that kernel describes @50bf3d2); the frozen kernel is not changed.
  5. **Abstract, not compiled; single reading.** The wrapper's ENTRY and EXIT readings are one
     value `I` (no G9 receivable, no reservation): c83fc2d refuses deposits (with stake units out)
     and every sync while they differ (processor.rs:1188-1196, :5455-5462), so this is the only
     state where those ops run. Out of model (each only REFUSES more or applies off the modelled
     state): deposit cap, consent bytes, account checks, sync cooldown, the wrapper per-call caps
     (`capOk`), fee accrual (`total_fees_earned`, `pre_accrue_fee_modes`), the deploy-target
     timelock (commit is modelled atomically), D8 maturity haircut (needs a terminal slot; this is
     a Live, non-terminal market), terminal recovery (stake tag 29 / wrapper tag 41, which CAN burn
     creator units), close-out, FEE_ONLY pools. HWM and tranches cannot be enabled on a FIRST_LOSS
     pool (processor.rs:3570-3572, :3649), so they are not in the refusal set. Raw SPL donations
     to the stake vault are not modelled (`sv = liquid`); Rust caps payouts by both.
  6. **Key-rotation rule.** `coreAuthOk` (frozen) lets the asset admin rotate a held insurance
     key; the wrapper after #437/#439 allows that only while the key is unset. The model allows
     MORE, so every zero-key result here also holds for the wrapper.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps.
-/
import Percolator.StakeMath
import Percolator.StakeVault

namespace Percolator.StakeVaultV5

open Percolator.StakeMath
open Percolator.StakeVault (Key upd upd_same upd_ne sum_upd sum_credit sum_debit ceilDiv
  ceilDiv_spec GEN_MIN genesisDue Units Units.pre unitsForTopup unitsForTopup_spec mintAdmissible
  unitsToBurn unitsToBurn_spec burnAdmissible Core Core.Inv Core.insIn Core.insOut core_insIn_inv
  core_insOut_inv pre_inv pre_cases value_mono burn_ratio pvV22 sum_zero sum_single_le)

/-! ===========================================================================
    SECTION 1: v5 kernel (c83fc2d `math.rs`)
    =========================================================================== -/

/-- `state::MINIMUM_LIQUIDITY` (state.rs:25): dead LP locked at genesis. -/
def MIN_LIQ : Nat := 1000

/-- `calc_lp_for_deposit` with the N7 offset (math.rs:57). -/
def calcLp (S P amt : Nat) : Option Nat :=
  if S = 0 ∧ P = 0 then some amt
  else if S = 0 then none
  else if P = 0 then none
  else some (amt * (S + 1) / (P + 1))

/-- `calc_collateral_for_withdraw` with the N7 offset (math.rs:108). -/
def calcCol (S P l : Nat) : Option Nat :=
  if S = 0 then none else some (l * (P + 1) / (S + 1))

/-- `bps_of` / `bps_of_ceil` (math.rs:812-818). -/
def bpsOf (x bps : Nat) : Nat := x * bps / 10000
def bpsOfCeil (x bps : Nat) : Nat := ceilDiv (x * bps) 10000

inductive SyncAction
  | none
  | topUp (a : Nat)
  | recover (r : Nat)
deriving DecidableEq, Repr

/-- `sync_plan` (math.rs:827). -/
def syncPlan (liquid deployed tgt buf hys : Nat) : Option SyncAction :=
  if 10000 < tgt ∨ 10000 < buf ∨ 10000 < hys then none
  else if deployed + bpsOf (liquid + deployed) hys < bpsOf (liquid + deployed) tgt then
    (if min (bpsOf (liquid + deployed) tgt - deployed)
          (liquid - bpsOfCeil (liquid + deployed) buf) = 0 then some .none
     else some (.topUp (min (bpsOf (liquid + deployed) tgt - deployed)
                            (liquid - bpsOfCeil (liquid + deployed) buf))))
  else if bpsOf (liquid + deployed) tgt + bpsOf (liquid + deployed) hys < deployed then
    some (.recover (deployed - bpsOf (liquid + deployed) tgt))
  else some .none

/-- `expected_topup_units` (math.rs:774). -/
def expTopup (a U Im : Nat) : Nat := if U = 0 ∨ Im = 0 then a else a * U / Im

/-- Wrapper `ins_units_apply_mint` reset (`ins_units_reset_needed`, p4_rescue_ins.rs:42). -/
def unitsReset (u : Units) (Im : Nat) : Units :=
  if u.U ≠ 0 ∧ Im = 0 then ⟨0, 0, 0⟩ else u

/-- The ledger the wrapper mints against: `ins_units_pre_op` genesis (Live, top-up `a`), then the
reset of a worthless ledger. -/
def mintBase (u : Units) (I a : Nat) : Units := unitsReset (u.pre I true a) I

/-! ===========================================================================
    SECTION 2: world
    =========================================================================== -/

/-- FIRST_LOSS stake pool books. `fl`/`ret` = `total_flushed`/`total_returned` (deployed /
recovered atoms), `burned` = the pool's BurnAssetAdmin flag (`_reserved[59]`), `tgt/buf/hys` =
`deploy_target_bps / liquid_buffer_bps / hysteresis_bps`, `insOp` = the market's insurance
operator key. -/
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
  burned   : Bool
  tgt      : Nat
  buf      : Nat
  hys      : Nat
  auth     : Auth
  insOp    : Key

/-- World. `adl` counts loss NOT covered by insurance (socialised / ADL, outside `C`).
`upAuth` = the stake program's BPF upgrade authority (0 = burned). -/
structure World where
  core   : Core
  adl    : Nat
  others : Nat → Nat
  live   : Bool
  un     : Units
  sp     : SP
  pda    : Nat → Nat
  upAuth : Key
  tok    : Key → Nat
  lp     : Key → Nat
  slot   : Key → Nat

/-- `total_pool_value()` (state.rs:1464, fees out of model). -/
def World.liquid (w : World) : Nat := w.sp.dep + w.sp.ret - w.sp.wd - w.sp.fl
/-- `deployed_value(units_stake, U, I)`: the stake class's insurance value. -/
def World.deployed (w : World) : Nat := if w.un.U = 0 then 0 else w.un.us * w.core.I / w.un.U
/-- The creator class's insurance value. -/
def World.creatorEnt (w : World) : Nat := if w.un.U = 0 then 0 else w.un.uc * w.core.I / w.un.U
/-- `pool_value_v5 = liquid + deployed`. -/
def World.pv5 (w : World) : Nat := w.liquid + w.deployed
/-- FIRST_LOSS withdraw payout for `l` LP (before the liquidity check). -/
def World.payout (w : World) (l : Nat) : Nat := l * (w.pv5 + 1) / (w.sp.supply + 1)

/-- Satellite invariant. -/
def WInv (w : World) : Prop :=
  w.core.Inv ∧ w.sp.wd + w.sp.fl ≤ w.sp.dep + w.sp.ret ∧ w.sp.sv = w.liquid ∧
  w.un.uc + w.un.us = w.un.U ∧
  (w.sp.supply = 0 ∨ MIN_LIQ ≤ w.sp.supply) ∧
  (w.sp.supply = 0 → w.sp.dep = 0 ∧ w.sp.wd = 0 ∧ w.sp.fl = 0 ∧ w.sp.ret = 0 ∧ w.un.us = 0) ∧
  (∀ ks : List Key, ks.Nodup → (ks.map w.lp).sum ≤ w.sp.supply - MIN_LIQ)

/-! ### Handlers -/

/-- Stake `Deposit` (FIRST_LOSS): not resolved, nonzero, funded; N7 mint at `pv5`; zero mint
refused (`ZeroSharesMinted`); genesis locks `MIN_LIQ` (refused if the mint does not exceed it). -/
def deposit (w : World) (u amt now : Nat) : Option World :=
  if w.sp.resolved = false ∧ 0 < amt ∧ amt ≤ w.tok u then
    match calcLp w.sp.supply w.pv5 amt with
    | none => none
    | some m =>
      if m = 0 ∨ (w.sp.supply = 0 ∧ m ≤ MIN_LIQ) then none else
      some { w with
        sp := { w.sp with dep := w.sp.dep + amt, supply := w.sp.supply + m, sv := w.sp.sv + amt }
        tok := upd w.tok u (w.tok u - amt)
        lp := upd w.lp u (w.lp u + (if w.sp.supply = 0 then m - MIN_LIQ else m))
        slot := upd w.slot u now }
  else none

/-- Stake `Withdraw` (FIRST_LOSS): nonzero, within the depositor's LP, cooldown elapsed
(EXCLUSIVE, GH#268); N7 payout at `pv5`; zero payout refused (`ZeroAmount`); payout above the
liquid value refused (`LiquidityBufferExhausted`); paid from the stake vault. -/
def withdraw (w : World) (u l now : Nat) : Option World :=
  if 0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown < now then
    match calcCol w.sp.supply w.pv5 l with
    | none => none
    | some c =>
      if 0 < c ∧ c ≤ w.liquid ∧ c ≤ w.sp.sv then
        some { w with
          sp := { w.sp with wd := w.sp.wd + c, supply := w.sp.supply - l, sv := w.sp.sv - c }
          tok := upd w.tok u (w.tok u + c)
          lp := upd w.lp u (w.lp u - l) }
      else none
  else none

/-- Sync `TopUp(a)`: needs the pool's BurnAssetAdmin flag; core tag 9 signed by the bound
insurance authority; the stake's expected mint must be nonzero; the wrapper runs the genesis,
the reset and the W-1 gate and mints stake-class units. -/
def topUp (w : World) (a : Nat) : Option World :=
  if w.sp.burned = true ∧ w.sp.auth.insAuth = w.pda w.sp.pool ∧ 0 < a ∧ a ≤ w.sp.sv ∧
      expTopup a w.un.U w.core.I ≠ 0 then
    match unitsForTopup a (mintBase w.un w.core.I a).U w.core.I with
    | none => none
    | some m =>
      if mintAdmissible a m (mintBase w.un w.core.I a).U w.core.I = true then
        some { w with
          core := w.core.insIn a
          un := { (mintBase w.un w.core.I a) with
                  U := (mintBase w.un w.core.I a).U + m,
                  us := (mintBase w.un w.core.I a).us + m }
          sp := { w.sp with fl := w.sp.fl + a, sv := w.sp.sv - a } }
      else none
  else none

/-- Sync `Recover(r)`: core tag 57 signed by the bound insurance operator (Live), burning
`ceil(r·U/I)` stake units (must be held), R-2 gate with the class exemption; `capOk` = the
wrapper's per-call limits. No `returned ≤ flushed` cap (processor.rs:5548). -/
def recoverIns (w : World) (r : Nat) (capOk : Bool) : Option World :=
  if w.sp.insOp = w.pda w.sp.pool ∧ capOk = true ∧ 0 < r then
    match unitsToBurn r w.un.U w.core.I with
    | none => none
    | some b =>
      if b ≤ w.un.us ∧ burnAdmissible r b w.un.U w.core.I w.un.us = true then
        some { w with
          core := w.core.insOut r
          un := { w.un with U := w.un.U - b, us := w.un.us - b }
          sp := { w.sp with ret := w.sp.ret + r, sv := w.sp.sv + r } }
      else none
  else none

/-- `SyncInsuranceDeployment` (tag 31): PERMISSIONLESS; not resolved, Live market; acts on
`sync_plan(liquid, deployed, …)`; `NothingToSync` otherwise. -/
def sync (w : World) (capOk : Bool) : Option World :=
  if w.sp.resolved = false ∧ w.live = true then
    match syncPlan w.liquid w.deployed w.sp.tgt w.sp.buf w.sp.hys with
    | some (.topUp a) => topUp w a
    | some (.recover r) => recoverIns w r capOk
    | _ => none
  else none

/-- `ReturnInsurance` (pool-admin-gated): the admin's own tokens into the stake vault, capped by
the outstanding deployed amount (processor.rs:4147). -/
def returnIns (w : World) (u amt : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ 0 < amt ∧ amt + w.sp.ret ≤ w.sp.fl ∧
      amt ≤ w.tok u then
    some { w with sp := { w.sp with ret := w.sp.ret + amt, sv := w.sp.sv + amt }
                  tok := upd w.tok u (w.tok u - amt) }
  else none

/-- `SetMarketResolved` (pool-admin-gated, once): blocks deposits and syncs. -/
def setResolved (w : World) (u : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.resolved = false then
    some { w with sp := { w.sp with resolved := true } }
  else none

/-- Operator-key authorisation for a direct wrapper tag 65 (kind 2), as frozen `coreAuthOk`. -/
def opAuthOk (w : World) (sg : Nat) : Prop :=
  sg ≠ 0 ∧ (sg = w.sp.insOp ∨ sg = w.sp.auth.assetAdmin)

instance (w : World) (sg : Nat) : Decidable (opAuthOk w sg) := by
  unfold opAuthOk; infer_instance

/-- `BindInsuranceAuthority` (tag 19, pool-admin-gated): BOTH insurance keys → `vault_auth` PDA,
atomically (two tag-65 CPIs, the admin signing as the current holder of each). -/
def bind (w : World) (u : Nat) : Option World :=
  match authStep w.pda w.sp.pool w.sp.auth (.bindViaCore u) with
  | none => none
  | some a' =>
    if opAuthOk w u then some { w with sp := { w.sp with auth := a', insOp := w.pda w.sp.pool } }
    else none

/-- Stake `BurnAssetAdmin` (tag 21): pool admin = asset admin signs; M-2 custody guard (both
insurance keys bound to the PDA); burns the wrapper asset admin and sets the pool flag once. -/
def burnAssetViaStake (w : World) (u : Nat) : Option World :=
  if w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.burned = false ∧
      w.sp.auth.insAuth = w.pda w.sp.pool ∧ w.sp.insOp = w.pda w.sp.pool then
    match authStep w.pda w.sp.pool w.sp.auth (.burnAssetAdmin u) with
    | none => none
    | some a' => some { w with sp := { w.sp with auth := a', burned := true } }
  else none

/-- `ProposeDeployTarget` + `CommitDeployTarget` (atomic): bounds (≤ 8000, target + buffer ≤
10000); the upgrade authority may set any value, the pool admin may only LOWER. -/
def setTarget (w : World) (u bps : Nat) : Option World :=
  if bps ≤ 8000 ∧ bps + w.sp.buf ≤ 10000 ∧
      ((w.upAuth ≠ 0 ∧ u = w.upAuth) ∨
        (bps < w.sp.tgt ∧ w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin)) then
    some { w with sp := { w.sp with tgt := bps } }
  else none

/-- Direct wrapper tag 65 for the insurance OPERATOR (kind 2): current holder (or the asset
admin, conservatively) signs, the new key co-signs (so never the PDA). -/
def opTag65 (w : World) (sg new : Nat) (ns : Bool) : Option World :=
  if opAuthOk w sg ∧ sg ≠ w.pda w.sp.pool ∧ ns = true ∧ new ≠ 0 ∧ new ≠ w.pda w.sp.pool then
    some { w with sp := { w.sp with insOp := new } }
  else none

/-- Every other frozen `StakeMath.AuthOp` (admin propose/accept/burn, the DIRECT wrapper burn of
the asset admin, admin-gated no-ops, direct tag 65 for the insurance authority). The stake
`bindViaCore` is the `bind` op; `rotateViaCore` is `NotSupportedOnFirstLoss`. -/
def authOp (w : World) (op : AuthOp) : Option World :=
  match op with
  | .bindViaCore _ => none
  | .rotateViaCore _ _ _ => none
  | op => match authStep w.pda w.sp.pool w.sp.auth op with
    | none => none
    | some a' => some { w with sp := { w.sp with auth := a' } }

/-- ENVIRONMENT: a budget inflow into `I` that mints no units (fees …; the GH#654 source). -/
def feeIn (w : World) (x : Nat) : Option World :=
  if x ≤ w.core.C then some { w with core := { w.core with C := w.core.C - x, I := w.core.I + x } }
  else none

/-- ENVIRONMENT: a bankruptcy shortfall `L`. Insurance covers `min I L` (paid to the
counterparties' capital); the residual `L − min I L` is socialised (ADL), counted in `adl`.
Units are unchanged (pro rata across classes). -/
def absorb (w : World) (L : Nat) : Option World :=
  some { w with core := { w.core with I := w.core.I - min w.core.I L,
                                       C := w.core.C + min w.core.I L }
                adl := w.adl + (L - min w.core.I L) }

inductive Op
  | deposit (u amt now : Nat)
  | withdraw (u l now : Nat)
  | sync (capOk : Bool)
  | returnIns (u amt : Nat)
  | setResolved (u : Nat)
  | bind (u : Nat)
  | burnAssetViaStake (u : Nat)
  | setTarget (u bps : Nat)
  | opTag65 (sg new : Nat) (ns : Bool)
  | auth (op : AuthOp)
  | feeIn (x : Nat)
  | absorb (L : Nat)

/-- The account whose token balance an op may move (`0` for ops that move none). -/
def Op.signer : Op → Key
  | .deposit u _ _ => u
  | .withdraw u _ _ => u
  | .returnIns u _ => u
  | _ => 0

def Op.isEnv : Op → Bool
  | .feeIn _ => true
  | .absorb _ => true
  | _ => false

def step (w : World) : Op → Option World
  | .deposit u amt now => deposit w u amt now
  | .withdraw u l now => withdraw w u l now
  | .sync capOk => sync w capOk
  | .returnIns u amt => returnIns w u amt
  | .setResolved u => setResolved w u
  | .bind u => bind w u
  | .burnAssetViaStake u => burnAssetViaStake w u
  | .setTarget u bps => setTarget w u bps
  | .opTag65 sg new ns => opTag65 w sg new ns
  | .auth op => authOp w op
  | .feeIn x => feeIn w x
  | .absorb L => absorb w L

def runOps : World → List Op → Option World
  | w, [] => some w
  | w, o :: os => match step w o with
    | none => none
    | some w' => runOps w' os

/-! ===========================================================================
    SECTION 3: kernel lemmas (all proved)
    =========================================================================== -/

theorem unitsReset_of {u : Units} {I : Nat} (hr : u.U ≠ 0 ∧ I = 0) : unitsReset u I = ⟨0, 0, 0⟩ := by
  unfold unitsReset; simp only [hr, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

theorem unitsReset_of_not {u : Units} {I : Nat} (hr : ¬ (u.U ≠ 0 ∧ I = 0)) : unitsReset u I = u := by
  unfold unitsReset; simp only [hr, ↓reduceIte]

/-- The wrapper's mint base: genesis credit, reset of a worthless ledger, or unchanged. -/
theorem mintBase_cases (u : Units) (I a : Nat) (h : u.uc + u.us = u.U) :
    (u.U = 0 ∧ I ≠ 0 ∧ GEN_MIN ≤ I + a ∧ (mintBase u I a).U = I ∧ (mintBase u I a).uc = I ∧
      (mintBase u I a).us = 0) ∨
    (u.U ≠ 0 ∧ I = 0 ∧ (mintBase u I a).U = 0 ∧ (mintBase u I a).uc = 0 ∧
      (mintBase u I a).us = 0) ∨
    (mintBase u I a = u ∧ ¬ (u.U ≠ 0 ∧ I = 0) ∧ (u.U = 0 → I = 0 ∨ I + a < GEN_MIN)) := by
  unfold mintBase
  rcases pre_cases u I true a h with ⟨hg, hp⟩ | ⟨hg, hU, hI, hus, hp⟩
  · rw [hp]
    by_cases hr : u.U ≠ 0 ∧ I = 0
    · right; left
      rw [unitsReset_of hr]
      exact ⟨hr.1, hr.2, rfl, rfl, rfl⟩
    · right; right
      rw [unitsReset_of_not hr]
      refine ⟨rfl, hr, fun hU0 => ?_⟩
      unfold genesisDue at hg
      by_cases hI0 : I = 0
      · exact Or.inl hI0
      · right
        have hg' : ¬ (GEN_MIN ≤ I + a) := by
          intro hle
          have : (decide (u.U = 0) && decide (I ≠ 0) && (!true || decide (GEN_MIN ≤ I + a))) = true := by
            simp [hU0, hI0, hle]
          rw [this] at hg; exact Bool.noConfusion hg
        omega
  · left
    rw [hp]
    have hc : ¬ (({ u with U := I, uc := I } : Units).U ≠ 0 ∧ I = 0) := fun h => hI h.2
    rw [unitsReset_of_not hc]
    unfold genesisDue at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_or] at hg
    exact ⟨hU, hI, hg.2, rfl, rfl, by simp only; omega⟩

theorem mintBase_inv (u : Units) (I a : Nat) (h : u.uc + u.us = u.U) :
    (mintBase u I a).uc + (mintBase u I a).us = (mintBase u I a).U := by
  rcases mintBase_cases u I a h with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, h1, h2, h3⟩ | ⟨he, _⟩
  · omega
  · omega
  · rw [he]; exact h

/-- Polynomial core of `topup_deployed_le`. -/
theorem topup_poly (us U I a m : Nat) (hus : us ≤ U) (hm : m * I ≤ a * U) :
    (us + m) * (I + a) * U ≤ (us * I + a * U) * (U + m) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hus
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hm
  have h2 : c * (a * (us + c)) = c * (m * I + e) := by rw [he]
  grind

/-- **No price rise on a top-up** (unit level): after minting `m ≤ a·U/I` units for `a` atoms,
the stake class's value grows by at most `a`. -/
theorem topup_deployed_le (us U I a m : Nat) (hus : us ≤ U) (hU : 0 < U) (hm : m * I ≤ a * U) :
    (us + m) * (I + a) / (U + m) ≤ us * I / U + a := by
  have key := topup_poly us U I a m hus hm
  have hq := Nat.div_mul_le_self ((us + m) * (I + a)) (U + m)
  have h1 : (us + m) * (I + a) / (U + m) * U ≤ us * I + a * U := by
    apply Nat.le_of_mul_le_mul_right (c := U + m) _ (by omega)
    calc (us + m) * (I + a) / (U + m) * U * (U + m)
          = (us + m) * (I + a) / (U + m) * (U + m) * U := Nat.mul_right_comm _ _ _
      _ ≤ (us + m) * (I + a) * U := Nat.mul_le_mul_right _ hq
      _ ≤ (us * I + a * U) * (U + m) := key
  have h2 := (Nat.le_div_iff_mul_le hU).mpr h1
  rwa [Nat.add_mul_div_right _ _ hU] at h2

/-- Polynomial core of `recover_deployed_le`. -/
theorem recover_poly (U b us I r : Nat) (hb : b ≤ us) (hus : us ≤ U) (hE : r * U ≤ b * I)
    (hr : r ≤ I) :
    ((us - b) * (I - r) + r * (U - b)) * U ≤ us * I * (U - b) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hus
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [Nat.add_sub_cancel_left, Nat.add_assoc] at *
  have h2 : c * (r * s + r * c) ≤ c * (b * j) := by
    apply Nat.mul_le_mul_left
    have : r * (b + (s + c)) = r * b + (r * s + r * c) := by grind
    have : b * (r + j) = r * b + b * j := by grind
    omega
  grind

/-- **No price rise on a recovery** (unit level): after burning `b` stake units worth at least
`r` (`r·U ≤ b·I`), the stake class's remaining value plus `r` is at most its value before. -/
theorem recover_deployed_le (us U I r b : Nat) (hb : b ≤ us) (hus : us ≤ U) (hr : r ≤ I)
    (hE : r * U ≤ b * I) (hU : 0 < U) :
    (if U - b = 0 then 0 else (us - b) * (I - r) / (U - b)) + r ≤ us * I / U := by
  by_cases h0 : U - b = 0
  · simp only [h0, ↓reduceIte, Nat.zero_add]
    have hus' : us = U := by omega
    rw [hus', Nat.mul_div_cancel_left _ hU]; exact hr
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < U - b := Nat.pos_of_ne_zero h0
    have key := recover_poly U b us I r hb hus hE hr
    have hq := Nat.div_mul_le_self ((us - b) * (I - r)) (U - b)
    apply (Nat.le_div_iff_mul_le hU).mpr
    apply Nat.le_of_mul_le_mul_right (c := U - b) _ hpos
    calc ((us - b) * (I - r) / (U - b) + r) * U * (U - b)
          = ((us - b) * (I - r) / (U - b) * (U - b) + r * (U - b)) * U := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm _ U (U - b),
              Nat.mul_right_comm r U (U - b)]
      _ ≤ ((us - b) * (I - r) + r * (U - b)) * U :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right hq _)
      _ ≤ us * I * (U - b) := key

/-- Floors of a two-class split lose at most one atom: `I − 1 ≤ ⌊uc·I/U⌋ + ⌊us·I/U⌋ ≤ I`. -/
theorem split_floor_bounds (uc us U I : Nat) (h : uc + us = U) (hU : 0 < U) :
    uc * I / U + us * I / U ≤ I ∧ I ≤ uc * I / U + us * I / U + 1 := by
  have hx := Nat.div_add_mod (uc * I) U
  have hy := Nat.div_add_mod (us * I) U
  have rx := Nat.mod_lt (uc * I) hU
  have ry := Nat.mod_lt (us * I) hU
  have hxy : uc * I + us * I = U * I := by rw [← Nat.add_mul, h]
  generalize uc * I / U = qx at *
  generalize us * I / U = qy at *
  generalize uc * I = x at *
  generalize us * I = y at *
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := U) _ hU
    rw [Nat.mul_add]; omega
  · have : U * I < U * (qx + qy + 2) := by rw [Nat.mul_add, Nat.mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega

/-- **F-M2-R2 size** (`p4_rescue_ins.rs:154`): whatever the R-2 gate says, the `ceil` burn for a
withdrawal of `a` is worth at most `a` plus ONE unit's value (`⌊I/U⌋`). So the class exemption
can forfeit up to one unit's value per call, which is a lot exactly when `U` is small (W-1). -/
theorem r2_exempt_overpay_le_one_unit (a U If b : Nat) (h : unitsToBurn a U If = some b) :
    b * If / U ≤ a + If / U := by
  have hs := unitsToBurn_spec a U If b h
  have hb : b = ceilDiv (a * U) If := by
    unfold unitsToBurn at h
    by_cases hc : U = 0 ∨ If = 0 ∨ If < a
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      by_cases hc2 : U < ceilDiv (a * U) If
      · simp [hc2] at h
      · simp only [hc2, ↓reduceIte, Option.some.injEq] at h; exact h.symm
  have hcs := ceilDiv_spec (a * U) If (Nat.pos_of_ne_zero hs.2.1)
  rw [← hb] at hcs
  have hUpos : 0 < U := Nat.pos_of_ne_zero hs.1
  have h1 : b * If ≤ If + a * U := by omega
  calc b * If / U ≤ (If + a * U) / U := Nat.div_le_div_right h1
    _ = If / U + a := Nat.add_mul_div_right _ _ hUpos
    _ = a + If / U := Nat.add_comm _ _

/-- The R-2 gate WITHOUT the class exemption (the proposed fix). -/
def burnAdmissibleFixed (a b U If : Nat) : Bool :=
  if a = 0 then true else if U = 0 then false else decide (b * If / U - a ≤ a / 10000 + 1)

/-- **F-M2-R2 fix is safe** (Gemini `m2_r2_fix_full_exit_no_exemption`, re-proved): a GENUINE full
exit of a class holding `cls ≤ U` units (`a = ⌊cls·I/U⌋`) burns at most `cls` units and is never
worth more than `a`, so it passes the gate without the exemption. -/
theorem r2_full_exit_needs_no_exemption (cls U If b : Nat)
    (h : unitsToBurn (cls * If / U) U If = some b) :
    b ≤ cls ∧ b * If / U ≤ cls * If / U ∧ burnAdmissibleFixed (cls * If / U) b U If = true := by
  have hs := unitsToBurn_spec _ U If b h
  have hUpos : 0 < U := Nat.pos_of_ne_zero hs.1
  have hIpos : 0 < If := Nat.pos_of_ne_zero hs.2.1
  have hb : b = ceilDiv (cls * If / U * U) If := by
    unfold unitsToBurn at h
    by_cases hc : U = 0 ∨ If = 0 ∨ If < cls * If / U
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      by_cases hc2 : U < ceilDiv (cls * If / U * U) If
      · simp [hc2] at h
      · simp only [hc2, ↓reduceIte, Option.some.injEq] at h; exact h.symm
  have hcs := ceilDiv_spec (cls * If / U * U) If hIpos
  rw [← hb] at hcs
  have hdm : cls * If / U * U ≤ cls * If := Nat.div_mul_le_self _ _
  have hlt : b * If < (cls + 1) * If := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hbc : b ≤ cls := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  have hv : b * If / U ≤ cls * If / U := Nat.div_le_div_right (Nat.mul_le_mul_right _ hbc)
  refine ⟨hbc, hv, ?_⟩
  unfold burnAdmissibleFixed
  by_cases ha : cls * If / U = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, Nat.ne_of_gt hUpos, decide_eq_true_eq]
    generalize b * If / U = v at hv ⊢
    generalize cls * If / U = q at hv ⊢
    omega

/-- N7 payout of at most the whole supply is at most the pool value. -/
theorem calcCol_le_pool (S P l : Nat) (hl : l ≤ S) : l * (P + 1) / (S + 1) ≤ P := by
  have h1 : l * (P + 1) < (P + 1) * (S + 1) := by
    calc l * (P + 1) ≤ S * (P + 1) := Nat.mul_le_mul_right _ hl
      _ < (P + 1) * (S + 1) := by rw [Nat.mul_comm (P + 1)]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < S + 1)).mpr h1
  omega

/-- N7 round trip: mint at `(S, P)`, redeem the minted LP at `(S+m, P+amt)`, never more than
`amt` (incumbent supply `S > 0`). -/
theorem calc_roundtrip_no_profit (S P amt m c : Nat) (hS : 0 < S)
    (hm : calcLp S P amt = some m) (hc : calcCol (S + m) (P + amt) m = some c) : c ≤ amt := by
  unfold calcLp at hm
  have hS0 : S ≠ 0 := Nat.ne_of_gt hS
  by_cases hP : P = 0
  · simp [hS0, hP] at hm
  · simp only [hS0, false_and, ↓reduceIte, hP, Option.some.injEq] at hm
    unfold calcCol at hc
    have hne : S + m ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    have h1 : m * (P + 1) ≤ amt * (S + 1) := by rw [← hm]; exact Nat.div_mul_le_self _ _
    apply Nat.div_le_of_le_mul
    have : m * (P + amt + 1) = m * (P + 1) + m * amt := by grind
    have : (S + m + 1) * amt = amt * (S + 1) + m * amt := by grind
    omega

/-! ### Handler specs -/

theorem deposit_spec {w w' : World} {u amt now : Nat} (h : deposit w u amt now = some w') :
    ∃ m, w.sp.resolved = false ∧ 0 < amt ∧ amt ≤ w.tok u ∧
      calcLp w.sp.supply w.pv5 amt = some m ∧ 0 < m ∧ ¬ (w.sp.supply = 0 ∧ m ≤ MIN_LIQ) ∧
      w' = { w with
        sp := { w.sp with dep := w.sp.dep + amt, supply := w.sp.supply + m, sv := w.sp.sv + amt }
        tok := upd w.tok u (w.tok u - amt)
        lp := upd w.lp u (w.lp u + (if w.sp.supply = 0 then m - MIN_LIQ else m))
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
        exact ⟨m, hc.1, hc.2.1, hc.2.2, hm, Nat.pos_of_ne_zero (fun e => hm0 (Or.inl e)),
          fun e => hm0 (Or.inr e), h.symm⟩
  · exact absurd h (by simp)

theorem withdraw_spec {w w' : World} {u l now : Nat} (h : withdraw w u l now = some w') :
    ∃ c, 0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown < now ∧
      calcCol w.sp.supply w.pv5 l = some c ∧ 0 < c ∧ c ≤ w.liquid ∧ c ≤ w.sp.sv ∧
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
        exact ⟨c, hc.1, hc.2.1, hc.2.2, hcr, hc2.1, hc2.2.1, hc2.2.2, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem topUp_spec {w w' : World} {a : Nat} (h : topUp w a = some w') :
    ∃ m, w.sp.burned = true ∧ w.sp.auth.insAuth = w.pda w.sp.pool ∧ 0 < a ∧ a ≤ w.sp.sv ∧
      expTopup a w.un.U w.core.I ≠ 0 ∧
      unitsForTopup a (mintBase w.un w.core.I a).U w.core.I = some m ∧
      mintAdmissible a m (mintBase w.un w.core.I a).U w.core.I = true ∧
      w' = { w with
          core := w.core.insIn a
          un := { (mintBase w.un w.core.I a) with
                  U := (mintBase w.un w.core.I a).U + m,
                  us := (mintBase w.un w.core.I a).us + m }
          sp := { w.sp with fl := w.sp.fl + a, sv := w.sp.sv - a } } := by
  unfold topUp at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i m hm
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h
        exact ⟨m, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hm, ha, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem recoverIns_spec {w w' : World} {r : Nat} {capOk : Bool} (h : recoverIns w r capOk = some w') :
    ∃ b, w.sp.insOp = w.pda w.sp.pool ∧ capOk = true ∧ 0 < r ∧
      unitsToBurn r w.un.U w.core.I = some b ∧ b ≤ w.un.us ∧
      burnAdmissible r b w.un.U w.core.I w.un.us = true ∧
      w' = { w with
          core := w.core.insOut r
          un := { w.un with U := w.un.U - b, us := w.un.us - b }
          sp := { w.sp with ret := w.sp.ret + r, sv := w.sp.sv + r } } := by
  unfold recoverIns at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i b hb
      split at h
      · rename_i hb2
        simp only [Option.some.injEq] at h
        exact ⟨b, hc.1, hc.2.1, hc.2.2, hb, hb2.1, hb2.2, h.symm⟩
      · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem sync_spec {w w' : World} {capOk : Bool} (h : sync w capOk = some w') :
    w.sp.resolved = false ∧ w.live = true ∧
      ((∃ a, syncPlan w.liquid w.deployed w.sp.tgt w.sp.buf w.sp.hys = some (.topUp a) ∧
          topUp w a = some w') ∨
       (∃ r, syncPlan w.liquid w.deployed w.sp.tgt w.sp.buf w.sp.hys = some (.recover r) ∧
          recoverIns w r capOk = some w')) := by
  unfold sync at h
  split at h
  · rename_i hc
    refine ⟨hc.1, hc.2, ?_⟩
    split at h
    · rename_i a hp; exact Or.inl ⟨a, hp, h⟩
    · rename_i r hp; exact Or.inr ⟨r, hp, h⟩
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
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.resolved = false ∧
      w' = { w with sp := { w.sp with resolved := true } } := by
  unfold setResolved at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc.1, hc.2.1, hc.2.2, h.symm⟩
  · exact absurd h (by simp)

theorem bind_spec {w w' : World} {u : Nat} (h : bind w u = some w') :
    ∃ a', authStep w.pda w.sp.pool w.sp.auth (.bindViaCore u) = some a' ∧ opAuthOk w u ∧
      w' = { w with sp := { w.sp with auth := a', insOp := w.pda w.sp.pool } } := by
  unfold bind at h
  split at h
  · exact absurd h (by simp)
  · rename_i a' ha
    split at h
    · rename_i ho; simp only [Option.some.injEq] at h; exact ⟨a', ha, ho, h.symm⟩
    · exact absurd h (by simp)

theorem burnAssetViaStake_spec {w w' : World} {u : Nat} (h : burnAssetViaStake w u = some w') :
    w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧ w.sp.burned = false ∧
      w.sp.auth.insAuth = w.pda w.sp.pool ∧ w.sp.insOp = w.pda w.sp.pool ∧
      ∃ a', authStep w.pda w.sp.pool w.sp.auth (.burnAssetAdmin u) = some a' ∧
        w' = { w with sp := { w.sp with auth := a', burned := true } } := by
  unfold burnAssetViaStake at h
  split at h
  · rename_i hc
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha
      simp only [Option.some.injEq] at h
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, a', ha, h.symm⟩
  · exact absurd h (by simp)

theorem setTarget_spec {w w' : World} {u bps : Nat} (h : setTarget w u bps = some w') :
    bps ≤ 8000 ∧ bps + w.sp.buf ≤ 10000 ∧
      ((w.upAuth ≠ 0 ∧ u = w.upAuth) ∨
        (bps < w.sp.tgt ∧ w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin)) ∧
      w' = { w with sp := { w.sp with tgt := bps } } := by
  unfold setTarget at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc.1, hc.2.1, hc.2.2, h.symm⟩
  · exact absurd h (by simp)

theorem opTag65_spec {w w' : World} {sg new : Nat} {ns : Bool} (h : opTag65 w sg new ns = some w') :
    opAuthOk w sg ∧ sg ≠ w.pda w.sp.pool ∧ ns = true ∧ new ≠ 0 ∧ new ≠ w.pda w.sp.pool ∧
      w' = { w with sp := { w.sp with insOp := new } } := by
  unfold opTag65 at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, h.symm⟩
  · exact absurd h (by simp)

theorem authOp_spec {w w' : World} {op : AuthOp} (h : authOp w op = some w') :
    (∀ sg, op ≠ .bindViaCore sg) ∧ (∀ sg t ts, op ≠ .rotateViaCore sg t ts) ∧
      ∃ a', authStep w.pda w.sp.pool w.sp.auth op = some a' ∧
        w' = { w with sp := { w.sp with auth := a' } } := by
  cases op with
  | bindViaCore sg => simp [authOp] at h
  | rotateViaCore sg t ts => simp [authOp] at h
  | proposeAdmin sg new =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩
  | acceptAdmin sg =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩
  | burnPoolAdmin sg =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩
  | burnAssetAdmin sg =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩
  | adminGated sg =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩
  | coreTag65 sg new ns =>
    simp only [authOp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a' ha; simp only [Option.some.injEq] at h
      exact ⟨fun _ e => AuthOp.noConfusion e, fun _ _ _ e => AuthOp.noConfusion e, a', ha, h.symm⟩

theorem feeIn_spec {w w' : World} {x : Nat} (h : feeIn w x = some w') :
    x ≤ w.core.C ∧ w' = { w with core := { w.core with C := w.core.C - x, I := w.core.I + x } } := by
  unfold feeIn at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc, h.symm⟩
  · exact absurd h (by simp)

theorem absorb_spec {w w' : World} {L : Nat} (h : absorb w L = some w') :
    w' = { w with core := { w.core with I := w.core.I - min w.core.I L,
                                        C := w.core.C + min w.core.I L }
                  adl := w.adl + (L - min w.core.I L) } := by
  unfold absorb at h; simp only [Option.some.injEq] at h; exact h.symm

/-! ===========================================================================
    SECTION 4: SV1 — conservation (Toly form), value flow, no orphan
    =========================================================================== -/

/-- A depositor's LP never exceeds the supply net of the dead shares. -/
theorem lp_le_live_supply (w : World) (hI : WInv w) (u : Key) : w.lp u ≤ w.sp.supply - MIN_LIQ := by
  have := hI.2.2.2.2.2.2 [u] (by simp)
  simpa using this

theorem deposit_inv {w w' : World} {u amt now : Nat} (hI : WInv w)
    (h : deposit w u amt now = some w') : WInv w' := by
  obtain ⟨m, _, _, _, _, hm0, hgen, rfl⟩ := deposit_spec h
  obtain ⟨hc, hb, hsv, hu, hlock, hpre, hs⟩ := hI
  unfold World.liquid at hsv
  refine ⟨hc, by simp only; omega, by simp only [World.liquid]; omega, hu, ?_, ?_, ?_⟩
  · simp only; unfold MIN_LIQ at *; omega
  · intro h0; simp only at h0; omega
  · simp only
    by_cases hS : w.sp.supply = 0
    · simp only [hS, ↓reduceIte]
      have h1 := sum_credit w.lp (w.sp.supply - MIN_LIQ) u (m - MIN_LIQ) hs
      intro ks hnd; have := h1 ks hnd; unfold MIN_LIQ at *; omega
    · simp only [hS, ↓reduceIte]
      have h1 := sum_credit w.lp (w.sp.supply - MIN_LIQ) u m hs
      intro ks hnd; have := h1 ks hnd; unfold MIN_LIQ at *; omega

theorem withdraw_inv {w w' : World} {u l now : Nat} (hI : WInv w)
    (h : withdraw w u l now = some w') : WInv w' := by
  obtain ⟨c, hl0, hl, _, _, _, hcl, _, rfl⟩ := withdraw_spec h
  have hlu := lp_le_live_supply w hI u
  obtain ⟨hc, hb, hsv, hu, hlock, hpre, hs⟩ := hI
  unfold World.liquid at hsv hcl
  refine ⟨hc, by simp only; omega, by simp only [World.liquid]; omega, hu, ?_, ?_, ?_⟩
  · simp only; unfold MIN_LIQ at *; omega
  · intro h0; simp only at h0; unfold MIN_LIQ at *; omega
  · have h1 := sum_debit w.lp (w.sp.supply - MIN_LIQ) u l hl hs
    intro ks hnd; have := h1 ks hnd; simp only; unfold MIN_LIQ at *; omega

theorem topUp_inv {w w' : World} {a : Nat} (hI : WInv w) (h : topUp w a = some w') : WInv w' := by
  obtain ⟨m, _, _, ha0, hasv, _, _, _, rfl⟩ := topUp_spec h
  obtain ⟨hc, hb, hsv, hu, hlock, hpre, hs⟩ := hI
  have hp := mintBase_inv w.un w.core.I a hu
  unfold World.liquid at hsv
  refine ⟨core_insIn_inv _ _ hc, by simp only; omega, by simp only [World.liquid]; omega,
    by simp only; omega, hlock, ?_, hs⟩
  intro h0; have := hpre h0; omega

theorem recoverIns_inv {w w' : World} {r : Nat} {capOk : Bool} (hI : WInv w)
    (h : recoverIns w r capOk = some w') : WInv w' := by
  obtain ⟨b, _, _, hr0, hb, hbus, _, rfl⟩ := recoverIns_spec h
  have hsp := unitsToBurn_spec _ _ _ _ hb
  obtain ⟨hc, hbk, hsv, hu, hlock, hpre, hs⟩ := hI
  unfold World.liquid at hsv
  refine ⟨core_insOut_inv _ _ hc hsp.2.2.1, by simp only; omega,
    by simp only [World.liquid]; omega, by simp only; omega, hlock, ?_, hs⟩
  intro h0; have := hpre h0; have := hsp.2.2.2.2.2 hr0; simp only at *; omega

theorem sync_inv {w w' : World} {capOk : Bool} (hI : WInv w) (h : sync w capOk = some w') :
    WInv w' := by
  obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
  · exact topUp_inv hI ht
  · exact recoverIns_inv hI hr

theorem returnIns_inv {w w' : World} {u amt : Nat} (hI : WInv w) (h : returnIns w u amt = some w') :
    WInv w' := by
  obtain ⟨_, _, ha0, hout, _, rfl⟩ := returnIns_spec h
  obtain ⟨hc, hb, hsv, hu, hlock, hpre, hs⟩ := hI
  unfold World.liquid at hsv
  refine ⟨hc, by simp only; omega, by simp only [World.liquid]; omega, hu, hlock, ?_, hs⟩
  intro h0; have := hpre h0; omega

/-- **SV1 `sv1_conservation_tie`**: every op (stake instruction, permissionless sync or
environment event) preserves the satellite invariant: Toly's `C + I + R + S + F = V ∧ V ≤ T_actual`
for the bound market, `stake vault = liquid value`, the unit-class partition `uc + us = U`, the
dead-share lock, and `Σ LP ≤ supply − MIN_LIQ`. -/
theorem sv1_conservation_tie (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    WInv w' := by
  cases op with
  | deposit u amt now => exact deposit_inv hI h
  | withdraw u l now => exact withdraw_inv hI h
  | sync capOk => exact sync_inv hI h
  | returnIns u amt => exact returnIns_inv hI h
  | setResolved u => obtain ⟨_, _, _, rfl⟩ := setResolved_spec h; exact hI
  | bind u => obtain ⟨_, _, _, rfl⟩ := bind_spec h; exact hI
  | burnAssetViaStake u => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := burnAssetViaStake_spec h; exact hI
  | setTarget u bps => obtain ⟨_, _, _, rfl⟩ := setTarget_spec h; exact hI
  | opTag65 sg new ns => obtain ⟨_, _, _, _, _, rfl⟩ := opTag65_spec h; exact hI
  | auth op => obtain ⟨_, _, _, _, rfl⟩ := authOp_spec h; exact hI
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

/-- **SV1 `sv1_value_flow`**: value moves only between the signer's token account, the stake
vault and the market vault `T_actual`, 1:1; every other token balance is frame. (A sync moves
value only between the stake vault and `T_actual`; its caller pays nothing.) -/
theorem sv1_value_flow (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w') :
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k) ∧
      w'.tok op.signer + w'.sp.sv + w'.core.T = w.tok op.signer + w.sp.sv + w.core.T := by
  cases op with
  | deposit u amt now =>
    obtain ⟨m, _, _, hat, _, _, _, rfl⟩ := deposit_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | withdraw u l now =>
    obtain ⟨c, _, _, _, _, _, _, hcsv, rfl⟩ := withdraw_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | sync capOk =>
    obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
    · obtain ⟨m, _, _, _, hasv, _, _, _, rfl⟩ := topUp_spec ht
      refine ⟨fun _ _ => rfl, ?_⟩
      simp only [Core.insIn]; omega
    · obtain ⟨b, _, _, _, hb, _, _, rfl⟩ := recoverIns_spec hr
      have hsp := unitsToBurn_spec _ _ _ _ hb
      have hE := hI.1
      unfold Core.Inv at hE
      refine ⟨fun _ _ => rfl, ?_⟩
      simp only [Core.insOut]; omega
  | returnIns u amt =>
    obtain ⟨_, _, _, _, hat, rfl⟩ := returnIns_spec h
    refine ⟨fun k hk => upd_ne _ _ hk, ?_⟩
    simp only [Op.signer, upd_same]; omega
  | setResolved u => obtain ⟨_, _, _, rfl⟩ := setResolved_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | bind u => obtain ⟨_, _, _, rfl⟩ := bind_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | burnAssetViaStake u =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := burnAssetViaStake_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | setTarget u bps => obtain ⟨_, _, _, rfl⟩ := setTarget_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | opTag65 sg new ns => obtain ⟨_, _, _, _, _, rfl⟩ := opTag65_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | auth op => obtain ⟨_, _, _, _, rfl⟩ := authOp_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | feeIn x => obtain ⟨_, rfl⟩ := feeIn_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | absorb L => have h' := absorb_spec h; subst h'; exact ⟨fun _ _ => rfl, rfl⟩

/-- **SV1 `sv1_liquid_is_vault`**: under the invariant the V2.2 `total_pool_value` is defined (no
brick) and equals the stake vault balance. -/
theorem sv1_liquid_is_vault (w : World) (hI : WInv w) :
    pvV22 w.sp.dep w.sp.wd w.sp.fl w.sp.ret = some w.sp.sv := by
  obtain ⟨_, hb, hsv, _⟩ := hI
  unfold World.liquid at hsv
  unfold pvV22
  simp only [hb, ↓reduceIte, Option.some.injEq]
  omega

/-- **SV1 `sv1_no_orphan`** (Gemini P0-1 orphan brick, CLOSED in V2.2): with no LP supply the pool
holds nothing (no liquid value, no deployed units, no LP), so the C9 orphan state
`supply = 0 < pool value` is unreachable; the genesis deposit prices at `(0, 0)`. -/
theorem sv1_no_orphan (w : World) (hI : WInv w) (h0 : w.sp.supply = 0) :
    w.liquid = 0 ∧ w.deployed = 0 ∧ w.pv5 = 0 ∧ ∀ k, w.lp k = 0 := by
  obtain ⟨d, wd, f, r, us⟩ := hI.2.2.2.2.2.1 h0
  have hdep : w.liquid = 0 := by unfold World.liquid; omega
  have hdpl : w.deployed = 0 := by
    unfold World.deployed; split
    · rfl
    · rw [us, Nat.zero_mul, Nat.zero_div]
  refine ⟨hdep, hdpl, by unfold World.pv5; omega, fun k => ?_⟩
  have := lp_le_live_supply w hI k
  omega

/-- The supply never falls below the dead shares once the pool has had its genesis. -/
theorem supply_step (w w' : World) (op : Op) (hI : WInv w) (hS : MIN_LIQ ≤ w.sp.supply)
    (h : step w op = some w') : MIN_LIQ ≤ w'.sp.supply := by
  cases op with
  | deposit u amt now => obtain ⟨m, _, _, _, _, _, _, rfl⟩ := deposit_spec h; simp only; omega
  | withdraw u l now =>
    obtain ⟨c, hl0, hl, _, _, _, _, _, rfl⟩ := withdraw_spec h
    have := lp_le_live_supply w hI u
    simp only; omega
  | sync capOk =>
    obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
    · obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := topUp_spec ht; exact hS
    · obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recoverIns_spec hr; exact hS
  | returnIns u amt => obtain ⟨_, _, _, _, _, rfl⟩ := returnIns_spec h; exact hS
  | setResolved u => obtain ⟨_, _, _, rfl⟩ := setResolved_spec h; exact hS
  | bind u => obtain ⟨_, _, _, rfl⟩ := bind_spec h; exact hS
  | burnAssetViaStake u => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := burnAssetViaStake_spec h; exact hS
  | setTarget u bps => obtain ⟨_, _, _, rfl⟩ := setTarget_spec h; exact hS
  | opTag65 sg new ns => obtain ⟨_, _, _, _, _, rfl⟩ := opTag65_spec h; exact hS
  | auth op => obtain ⟨_, _, _, _, rfl⟩ := authOp_spec h; exact hS
  | feeIn x => obtain ⟨_, rfl⟩ := feeIn_spec h; exact hS
  | absorb L => have h' := absorb_spec h; subst h'; exact hS

/-- **SV1 `sv1_supply_stays_positive`**: after genesis the supply never returns to 0 (the dead
shares are owned by nobody and never burned), over any trace. -/
theorem sv1_supply_stays_positive (ops : List Op) :
    ∀ w w', WInv w → MIN_LIQ ≤ w.sp.supply → runOps w ops = some w' → MIN_LIQ ≤ w'.sp.supply := by
  induction ops with
  | nil => intro w w' _ hS h; simp only [runOps, Option.some.injEq] at h; subst h; exact hS
  | cons o os ih =>
    intro w w' hI hS h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 =>
      rw [hs] at h
      exact ih w1 w' (sv1_conservation_tie w w1 o hI hs) (supply_step w w1 o hI hS hs) h

/-! ===========================================================================
    SECTION 5: SV2 — footprint / per-market isolation
    =========================================================================== -/

/-- **SV2 `sv2_footprint`**: every op leaves every OTHER market, the PDA map, `R`, `S`, `F` and all
portfolios untouched, and every non-signer's token / LP / cooldown entry untouched. Stake
instructions never touch trader capital `C`; only the sync reaches the core at all (then only
`I, V, T` of the bound market); environment events touch neither the stake books, the units
ledger nor any token account. -/
theorem sv2_footprint (w w' : World) (op : Op) (h : step w op = some w') :
    w'.others = w.others ∧ w'.pda = w.pda ∧ w'.core.R = w.core.R ∧ w'.core.S = w.core.S ∧
    w'.core.F = w.core.F ∧ w'.core.pfl = w.core.pfl ∧
    (∀ k, k ≠ op.signer → w'.tok k = w.tok k ∧ w'.lp k = w.lp k ∧ w'.slot k = w.slot k) ∧
    (op.isEnv = false → w'.core.C = w.core.C) ∧
    (op.isEnv = false → (∀ c, op ≠ .sync c) → w'.core = w.core ∧ w'.un = w.un) ∧
    (op.isEnv = true → w'.sp = w.sp ∧ w'.un = w.un ∧ w'.tok = w.tok) := by
  have nenv : ∀ (P : Prop), (false = true → P) := fun _ he => absurd he (by simp)
  cases op with
  | deposit u amt now =>
    obtain ⟨m, _, _, _, _, _, _, rfl⟩ := deposit_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk, upd_ne _ _ hk⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | withdraw u l now =>
    obtain ⟨c, _, _, _, _, _, _, _, rfl⟩ := withdraw_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      fun k hk => ⟨upd_ne _ _ hk, upd_ne _ _ hk, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | sync capOk =>
    obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
    · obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := topUp_spec ht
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ => rfl, fun _ hn => absurd rfl (hn capOk), nenv _⟩
    · obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recoverIns_spec hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ => rfl, fun _ hn => absurd rfl (hn capOk), nenv _⟩
  | returnIns u amt =>
    obtain ⟨_, _, _, _, _, rfl⟩ := returnIns_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ⟨upd_ne _ _ hk, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | setResolved u =>
    obtain ⟨_, _, _, rfl⟩ := setResolved_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | bind u =>
    obtain ⟨_, _, _, rfl⟩ := bind_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | burnAssetViaStake u =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := burnAssetViaStake_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | setTarget u bps =>
    obtain ⟨_, _, _, rfl⟩ := setTarget_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | opTag65 sg new ns =>
    obtain ⟨_, _, _, _, _, rfl⟩ := opTag65_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | auth op =>
    obtain ⟨_, _, _, _, rfl⟩ := authOp_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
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
    SECTION 6: SV3 — insurance entitlement, no recovery snipe, first loss
    =========================================================================== -/

/-- `⌊(x+y)/U⌋ ≤ ⌊x/U⌋ + ⌊y/U⌋ + 1`. -/
theorem floor_add_le (x y U : Nat) (hU : 0 < U) : (x + y) / U ≤ x / U + y / U + 1 := by
  have hx := Nat.div_add_mod x U
  have hy := Nat.div_add_mod y U
  have rx := Nat.mod_lt x hU
  have ry := Nat.mod_lt y hU
  have hq := Nat.div_mul_le_self (x + y) U
  generalize (x + y) / U = q at *
  generalize x / U = qx at *
  generalize y / U = qy at *
  have : q * U < (qx + qy + 2) * U := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm qx, Nat.mul_comm qy]; omega
  have := Nat.lt_of_mul_lt_mul_right this
  omega

/-- A minting top-up in the plain case (`U ≠ 0`, `I ≠ 0`): `m·I ≤ a·U`. -/
theorem topup_mint_le {a U I m : Nat} (hU : U ≠ 0) (h : unitsForTopup a U I = some m) :
    m = a * U / I ∧ m * I ≤ a * U := by
  rcases unitsForTopup_spec _ _ _ _ h with ⟨h0, _⟩ | ⟨_, _, hm⟩
  · exact absurd h0 hU
  · exact ⟨hm, by rw [hm]; exact Nat.div_mul_le_self _ _⟩

/-- The plain branch with `U = 0` and `I ≠ 0` (genesis not due) is always refused by W-1. -/
theorem topup_nogen_refused {a m I : Nat} (ha0 : 0 < a) (hlt : I + a < GEN_MIN)
    (hm : unitsForTopup a 0 I = some m) (hadm : mintAdmissible a m 0 I = true) : False := by
  unfold unitsForTopup at hm
  simp only [↓reduceIte, Option.some.injEq] at hm
  subst hm
  unfold mintAdmissible at hadm
  simp only [Nat.ne_of_gt ha0, ↓reduceIte, decide_eq_true_eq] at hadm
  omega

/-- **SV3 `sv3_creator_sync`**: a (permissionless) sync never lowers the creator class's
insurance value, and writes the creator units only by the GH#654 genesis credit of pre-existing
insurance or by the wrapper's RESET of a worthless ledger (Gemini P1-1: where every unit, the
creator's included, is worth 0). -/
theorem sv3_creator_sync (w w' : World) (capOk : Bool) (hI : WInv w) (h : sync w capOk = some w') :
    w.creatorEnt ≤ w'.creatorEnt ∧
      (w'.un.uc = w.un.uc ∨ (w.un.U = 0 ∧ 0 < w.core.I ∧ w'.un.uc = w.core.I) ∨
        (w.un.U ≠ 0 ∧ w.core.I = 0 ∧ w'.un.uc = 0)) := by
  have hu := hI.2.2.2.1
  obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
  · obtain ⟨m, _, _, _, _, _, hm, _, rfl⟩ := topUp_spec ht
    rcases mintBase_cases w.un w.core.I a hu with
      ⟨hU0, hI0, _, _, hc, _⟩ | ⟨hU0, hI0, _, hc, _⟩ | ⟨hb, hnr, _⟩
    · refine ⟨?_, Or.inr (Or.inl ⟨hU0, Nat.pos_of_ne_zero hI0, hc⟩)⟩
      unfold World.creatorEnt; simp [hU0]
    · refine ⟨?_, Or.inr (Or.inr ⟨hU0, hI0, hc⟩)⟩
      unfold World.creatorEnt; simp [hI0]
    · rw [hb] at hm ⊢
      refine ⟨?_, Or.inl rfl⟩
      unfold World.creatorEnt
      simp only [Core.insIn]
      by_cases hU : w.un.U = 0
      · simp [hU]
      · have hI0 : w.core.I ≠ 0 := fun e => hnr ⟨hU, e⟩
        obtain ⟨_, hmI⟩ := topup_mint_le hU hm
        have hU' : w.un.U + m ≠ 0 := by omega
        simp only [hU, hU', ↓reduceIte]
        apply value_mono _ _ _ _ _ (by omega) (by omega)
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm w.core.I m]; omega
  · obtain ⟨b, _, _, hr0, hb, hbus, _, rfl⟩ := recoverIns_spec hr
    have hsp := unitsToBurn_spec _ _ _ _ hb
    refine ⟨?_, Or.inl rfl⟩
    unfold World.creatorEnt
    simp only [Core.insOut, hsp.1, ↓reduceIte]
    by_cases h0 : w.un.U - b = 0
    · have : w.un.uc = 0 := by omega
      simp [this]
    · simp only [h0, ↓reduceIte]
      exact value_mono _ _ _ _ _ (Nat.pos_of_ne_zero hsp.1) (Nat.pos_of_ne_zero h0)
        (burn_ratio r b w.core.I w.un.U hsp.2.2.2.1 hsp.2.2.2.2.1)

/-- **SV3 `sv3_gh654_genesis_credit`** (REVIEW-M4 P0-2 on the v5 path, CLOSED): when insurance
exists with no unit outstanding (`U = 0 < I`), any successful top-up first credits ALL of it to
the creator class 1:1, and the stake class ends with exactly its own top-up. -/
theorem sv3_gh654_genesis_credit (w w' : World) (a : Nat) (hI : WInv w)
    (hU : w.un.U = 0) (hIpos : 0 < w.core.I) (h : topUp w a = some w') :
    w'.un.uc = w.core.I ∧ w'.creatorEnt = w.core.I ∧ w'.un.us = a ∧ w'.deployed = a := by
  obtain ⟨m, _, _, ha0, _, _, hm, hadm, rfl⟩ := topUp_spec h
  have hu := hI.2.2.2.1
  rcases mintBase_cases w.un w.core.I a hu with
    ⟨_, _, _, hbU, hbc, hbs⟩ | ⟨hU0, _, _⟩ | ⟨hb, _, hng⟩
  · rw [hbU] at hm
    unfold unitsForTopup at hm
    simp only [Nat.ne_of_gt hIpos, ↓reduceIte, Option.some.injEq,
      Nat.mul_div_cancel _ hIpos] at hm
    subst hm
    have hne : w.core.I + a ≠ 0 := by omega
    have hpos : 0 < w.core.I + a := by omega
    refine ⟨hbc, ?_, by simp only [hbs]; omega, ?_⟩
    · unfold World.creatorEnt
      simp only [hbU, hbc, Core.insIn, hne, ↓reduceIte]
      exact Nat.mul_div_cancel _ hpos
    · unfold World.deployed
      simp only [hbU, hbs, Core.insIn, hne, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel_left _ hpos
  · exact absurd hU hU0
  · exfalso
    rw [hb, hU] at hm hadm
    rcases hng hU with h0 | hlt
    · exact absurd h0 (Nat.ne_of_gt hIpos)
    · exact topup_nogen_refused ha0 hlt hm hadm

/-- **SV3 `sv3_recover_burns_stake_only`** (Live tag 57 only; terminal tag 41 is out of model):
a recovery never writes the creator units, burns a nonzero number of the STAKE class's own units
worth at least what it takes, and — R-2 — at most 1 bp + 1 atom more unless it burns the whole
class, in which case at most ONE unit's value more (F-M2-R2). -/
theorem sv3_recover_burns_stake_only (w w' : World) (r : Nat) (capOk : Bool)
    (h : recoverIns w r capOk = some w') :
    w'.un.uc = w.un.uc ∧ ∃ b, 0 < b ∧ b ≤ w.un.us ∧ w'.un.us = w.un.us - b ∧
      w'.un.U = w.un.U - b ∧ r * w.un.U ≤ b * w.core.I ∧
      b * w.core.I / w.un.U ≤ r + w.core.I / w.un.U ∧
      (b ≠ w.un.us → b * w.core.I / w.un.U - r ≤ r / 10000 + 1) := by
  obtain ⟨b, _, _, hr0, hb, hbus, hadm, rfl⟩ := recoverIns_spec h
  have hsp := unitsToBurn_spec _ _ _ _ hb
  refine ⟨rfl, b, hsp.2.2.2.2.2 hr0, hbus, rfl, rfl, hsp.2.2.2.2.1,
    r2_exempt_overpay_le_one_unit _ _ _ _ hb, fun hne => ?_⟩
  unfold burnAdmissible at hadm
  have hr0' : r ≠ 0 := Nat.ne_of_gt hr0
  simp only [hr0', hne, or_self, ↓reduceIte, hsp.1, decide_eq_true_eq] at hadm
  exact hadm

/-- Unit-level form of the top-up half of `sv3_sync_no_price_rise`: whichever wrapper branch
(genesis, reset, plain) mints, the stake class's value grows by at most `a`. -/
theorem topup_units_le (u : Units) (I a m : Nat) (hu : u.uc + u.us = u.U) (ha0 : 0 < a)
    (hm : unitsForTopup a (mintBase u I a).U I = some m)
    (hadm : mintAdmissible a m (mintBase u I a).U I = true) :
    (if (mintBase u I a).U + m = 0 then 0
      else ((mintBase u I a).us + m) * (I + a) / ((mintBase u I a).U + m)) ≤
      (if u.U = 0 then 0 else u.us * I / u.U) + a := by
  rcases mintBase_cases u I a hu with
    ⟨hU0, hI0, _, hbU, _, hbs⟩ | ⟨hU0, hI0, hbU, _, hbs⟩ | ⟨hb, hnr, hng⟩
  · rw [hbU] at hm
    unfold unitsForTopup at hm
    simp only [hI0, ↓reduceIte, Option.some.injEq,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hI0)] at hm
    subst hm
    have hne : I + a ≠ 0 := by omega
    rw [hbU, hbs]
    simp only [hne, ↓reduceIte, Nat.zero_add, hU0]
    rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (by omega)]; omega
  · rw [hbU] at hm
    unfold unitsForTopup at hm
    simp only [↓reduceIte, Option.some.injEq] at hm
    subst hm
    rw [hbU, hbs, hI0]
    have e : a * a / a = a := Nat.mul_div_cancel _ ha0
    simp only [Nat.zero_add, Nat.ne_of_gt ha0, ↓reduceIte, hU0, Nat.mul_zero, Nat.zero_div]
    rw [e]; omega
  · rw [hb] at hm hadm ⊢
    by_cases hU : u.U = 0
    · rcases hng hU with hI0 | hlt
      · rw [hU] at hm
        unfold unitsForTopup at hm
        simp only [↓reduceIte, Option.some.injEq] at hm
        subst hm
        have hus : u.us = 0 := by omega
        have e : a * a / a = a := Nat.mul_div_cancel _ ha0
        simp only [hU, hus, hI0, Nat.zero_add, Nat.ne_of_gt ha0, ↓reduceIte, e]
        omega
      · exfalso
        rw [hU] at hm hadm
        have hI0 : I ≠ 0 := by
          intro e; rw [e] at hlt; unfold GEN_MIN at hlt
          rw [e] at hm hadm
          unfold unitsForTopup at hm
          simp only [↓reduceIte, Option.some.injEq] at hm
          subst hm
          unfold mintAdmissible at hadm
          simp only [Nat.ne_of_gt ha0, ↓reduceIte, decide_eq_true_eq] at hadm
          unfold GEN_MIN at hadm; omega
        exact topup_nogen_refused ha0 hlt hm hadm
    · have hI0 : I ≠ 0 := fun e => hnr ⟨hU, e⟩
      obtain ⟨_, hmI⟩ := topup_mint_le hU hm
      have hU' : u.U + m ≠ 0 := by omega
      simp only [hU, hU', ↓reduceIte]
      exact topup_deployed_le _ _ _ _ _ (by omega) (Nat.pos_of_ne_zero hU) hmI

/-- **SV3 `sv3_sync_no_price_rise`** (Gemini P0-1 recovery snipe, CLOSED in V2.2 v5): no sync —
top-up or recovery, permissionless — ever RAISES the pool value `liquid + deployed` that deposits
and withdrawals are priced on. So nobody can buy LP before a sync and gain from it (the b754dcf
snipe needed recoveries to reprice the pool upward). Rounding (and F-M2-R2) can only lower it. -/
theorem sv3_sync_no_price_rise (w w' : World) (capOk : Bool) (hI : WInv w)
    (h : sync w capOk = some w') : w'.pv5 ≤ w.pv5 := by
  obtain ⟨hc, hbk, hsv, hu, _⟩ := hI
  obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
  · obtain ⟨m, _, _, ha0, hasv, _, hm, hadm, rfl⟩ := topUp_spec ht
    have hal : a ≤ w.liquid := hsv ▸ hasv
    have key := topup_units_le w.un w.core.I a m hu ha0 hm hadm
    unfold World.liquid at hal
    unfold World.pv5 World.liquid World.deployed
    simp only [Core.insIn]
    omega
  · obtain ⟨b, _, _, hr0, hb, hbus, _, rfl⟩ := recoverIns_spec hr
    have hsp := unitsToBurn_spec _ _ _ _ hb
    unfold World.pv5 World.liquid World.deployed
    simp only [Core.insOut, hsp.1, ↓reduceIte]
    have key := recover_deployed_le w.un.us w.un.U w.core.I r b hbus (by omega) hsp.2.2.1
      hsp.2.2.2.2.1 (Nat.pos_of_ne_zero hsp.1)
    revert key
    split <;> intro key <;> omega

/-- **SV3 `sv3_sync_recover_cost_le_one_unit`** (F-M2-R2 at pool level): a sync RECOVERY lowers
the pool value by at most one unit's value `⌊I/U⌋` plus one atom. Large exactly when `U` is small
(W-1 regime). -/
theorem sv3_sync_recover_cost_le_one_unit (w w' : World) (r : Nat) (capOk : Bool) (hI : WInv w)
    (h : recoverIns w r capOk = some w') : w.pv5 ≤ w'.pv5 + w.core.I / w.un.U + 1 := by
  obtain ⟨hc, hbk, hsv, hu, _⟩ := hI
  obtain ⟨b, _, _, hr0, hb, hbus, _, rfl⟩ := recoverIns_spec h
  have hsp := unitsToBurn_spec _ _ _ _ hb
  have hR2 := r2_exempt_overpay_le_one_unit _ _ _ _ hb
  have hUpos := Nat.pos_of_ne_zero hsp.1
  have hsplit : w.un.us * w.core.I = (w.un.us - b) * w.core.I + b * w.core.I := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hbus]
  have hfl := floor_add_le ((w.un.us - b) * w.core.I) (b * w.core.I) w.un.U hUpos
  rw [← hsplit] at hfl
  have hmono : (w.un.us - b) * w.core.I / w.un.U ≤
      (if w.un.U - b = 0 then 0 else (w.un.us - b) * (w.core.I - r) / (w.un.U - b)) := by
    split
    · have : w.un.us - b = 0 := by omega
      simp [this]
    · rename_i h0
      exact value_mono _ _ _ _ _ hUpos (Nat.pos_of_ne_zero h0)
        (burn_ratio r b w.core.I w.un.U hsp.2.2.2.1 hsp.2.2.2.2.1)
  unfold World.pv5 World.liquid World.deployed
  simp only [Core.insOut, hsp.1, ↓reduceIte]
  revert hmono
  split <;> intro hmono <;> omega

/-- **SV3 `sv3_absorb`** (Gemini P1-3: the residual is explicit, the sharing is pro rata): a loss
`L` is covered by insurance up to `I` (paid into trader capital, so `C + I` is conserved), the
residual goes to ADL; nothing is uncovered iff `L ≤ I` (frozen B6 shape); units are unchanged,
both classes' values fall, and together they still account for `I'` up to one atom of rounding. -/
theorem sv3_absorb (w w' : World) (L : Nat) (hI : WInv w) (h : absorb w L = some w') :
    w'.core.C = w.core.C + min w.core.I L ∧ w'.core.I = w.core.I - min w.core.I L ∧
    w'.adl = w.adl + (L - min w.core.I L) ∧ min w.core.I L + (L - min w.core.I L) = L ∧
    (L - min w.core.I L = 0 ↔ L ≤ w.core.I) ∧ w'.un = w.un ∧
    w'.creatorEnt ≤ w.creatorEnt ∧ w'.deployed ≤ w.deployed ∧
    (0 < w.un.U → w'.creatorEnt + w'.deployed ≤ w'.core.I ∧
      w'.core.I ≤ w'.creatorEnt + w'.deployed + 1) := by
  have h' := absorb_spec h; subst h'
  refine ⟨rfl, rfl, rfl, by omega, by omega, rfl, ?_, ?_, fun hU => ?_⟩
  · unfold World.creatorEnt; simp only
    split
    · exact Nat.le_refl _
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · unfold World.deployed; simp only
    split
    · exact Nat.le_refl _
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · unfold World.creatorEnt World.deployed; simp only [Nat.ne_of_gt hU, ↓reduceIte]
    exact split_floor_bounds _ _ _ _ hI.2.2.2.1 hU

end Percolator.StakeVaultV5
