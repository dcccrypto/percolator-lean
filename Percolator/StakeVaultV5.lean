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
      asset admin (no M-2, no pool flag), and the deploy target's two-step change:
      ProposeDeployTarget (tag 32, :5585-5640; upgrade authority raises, pool admin lowers) and the
      PERMISSIONLESS CommitDeployTarget (tag 33, :5644-5673) after the 216 000-slot timelock.

  Re-uses the frozen kernel `Percolator.StakeMath` (`Auth`, `authStep`, `authRun`, D3
  `burned_absorbing`, B6) and the units kernel of `Percolator.StakeVault` (`genesisDue`,
  `Units.pre`, `unitsForTopup`, `mintAdmissible`, `unitsToBurn`, `burnAdmissible`, `Core`).
  Neither file is changed in substance (frozen statements are untouched).

  Headline theorems (core ties):
    SV1 `sv1_conservation_tie`, `sv1_conservation_trace`, `sv1_value_flow`, `sv1_liquid_is_vault`,
        `sv1_no_orphan`, `sv1_supply_stays_positive` — Toly `C+I+R+S+F = V ∧ V ≤ T_actual`
        (bridge to the compiled core: `StakeMath.bucketsOf_inv`, over `Chain` /
        `ChainDexConserved` since 9a1eedf4); value moves 1:1 between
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
    SV5 `ZeroKeyW` (D3 `ZeroKey` + operator bound + upgrade authority burned + no pending
        deploy-target proposal), `sv5_admin_ops_refused`, `sv5_zero_key_step`,
        `sv5_zero_key_trace`, `sv5_commit_drains_pending`, `sv5_no_key_blocks_exit`,
        `sv5_deploy_after_burn` — no key and no armed proposal survives, and deployment stays
        live and permissionless after the burns (`rv_pending_target_commits_after_burn` shows the
        no-pending clause is needed).
    Frozen v1 Part D items missing from StakeMath (Gemini P2-1): `ZeroKey`, `zero_key_absorbing` (D3),
        `burned_unbound_residual_key` (D2a), `not_zero_key_witness` (D2b).
    Findings: `r2_exempt_overpay_le_one_unit`, `r2_full_exit_needs_no_exemption`,
        `rv_r2_sync_forfeit`, `rv_w1_sync_small_U`, `rv_w1_topup_dos`, `rv_r2_gh654_forfeit`
        (F-M2-R2 / F-M2-W1); `direct_burn_disables_topup`, `rv_direct_burn_disables_topup`
        (F-M2-BURN); `rv_deposit_needs_live` (terminal-market deposit refusal).

  ## SPEC DEPARTURE
  1. **Authority-bound pool.** Toly's core is adminless; V2.2 binds the market's insurance
     authority and insurance operator to the pool's `vault_auth` PDA and keeps a pool admin
     (and the stake program's BPF upgrade authority keeps the deploy-target raise). Zero-key only
     under `ZeroKeyW` (both admin burns, both insurance keys bound, upgrade authority burned —
     the last one is a DEPLOYMENT precondition like Toly's `DeploymentFacts` — and no deploy-target
     proposal pending). **Port-added op:** the pool-admin burn (frozen `AuthOp.burnPoolAdmin`) has
     NO counterpart in shipped c83fc2d: `pool.admin` is only ever set to the creator
     (processor.rs:800) or to an accepted `pending_admin` that signed (:2115), never to `[0; 32]`.
     So `ZeroKeyW` is not reachable on c83fc2d as shipped; it is the target state for a V2.2 pool
     once an admin-burn instruction exists (or the admin hands over to an unusable key).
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
  4. **Dead shares — DECIDED (Khubair, 4 Dec 2026 06:24 GMT): match shipped V2.2 stake, as M1 gfloor = 1000.** Genesis locks `MINIMUM_LIQUIDITY = 1000` LP
     that nobody owns, priced with the N7 `+1/+1` offset. This contradicts frozen StakeMath's
     "no dead shares" note (that kernel describes @50bf3d2); the frozen kernel is not changed.
  5. **Abstract, not compiled; single reading.** The wrapper's ENTRY and EXIT readings are one
     value `I` (no G9 receivable, no reservation): c83fc2d refuses deposits (with stake units out)
     and every sync while they differ (processor.rs:1188-1196, :5455-5462), so this is the only
     state where those ops run. The wrapper's `InsuranceUnitsV20` ledger is ASSUMED ALREADY CREATED:
     on an existing ledger the deposit/withdraw tag-116 refresh only updates snapshots
     (v16_program.rs:40105-40117), so `deposit`/`withdraw` leave `un` unchanged; the
     first-creation genesis and its `< GEN_MIN` refusal (:40118-40180) are not modelled on those
     ops. The deploy target's propose/commit timelock IS modelled (re-review P1-1: the commit is
     permissionless, so an atomic model would have hidden a post-burn target change). Out of
     model (each only REFUSES more or applies off the modelled state): deposit cap, consent bytes
     (incl. S-5 `consent_target_bps` of a pending raise), account checks, sync cooldown, the
     wrapper per-call caps (`capOk`), fee accrual (`total_fees_earned`, `pre_accrue_fee_modes`),
     D8 maturity haircut (needs a terminal slot; this is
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
  /-- `pending_target_bps` / `pending_target_slot` (0 = no proposal) /
  `_v5_reserved[V5_RESERVED_IDX_PENDING_BY_PROTOCOL]` (processor.rs:5628-5630). -/
  pTgt     : Nat
  pSlot    : Nat
  pProto   : Bool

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

/-- Stake `Deposit` (FIRST_LOSS): not resolved, Live market (`reject_deposit_into_terminal_market`,
processor.rs:967 — re-review P2-1), nonzero, funded; N7 mint at `pv5`; zero mint
refused (`ZeroSharesMinted`); genesis locks `MIN_LIQ` (refused if the mint does not exceed it). -/
def deposit (w : World) (u amt now : Nat) : Option World :=
  if w.sp.resolved = false ∧ w.live = true ∧ 0 < amt ∧ amt ≤ w.tok u then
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

/-- `ProposeDeployTarget` (tag 32, processor.rs:5585-5640): bounds (≤ `DEPLOY_TARGET_MAX_BPS` =
8000, target + buffer ≤ 10000); the BPF upgrade authority ("protocol") may propose any value, the
pool admin only a LOWER one, and (S-6) an admin proposal may not overwrite a pending PROTOCOL
proposal. Records the proposal, its slot (`max now 1`, so never 0) and who made it. -/
def proposeTarget (w : World) (u bps now : Nat) : Option World :=
  if bps ≤ 8000 ∧ bps + w.sp.buf ≤ 10000 ∧
      ((w.upAuth ≠ 0 ∧ u = w.upAuth) ∨
        (bps < w.sp.tgt ∧ w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
          (w.sp.pSlot = 0 ∨ w.sp.pProto = false))) then
    some { w with sp := { w.sp with pTgt := bps, pSlot := max now 1,
                                    pProto := decide (w.upAuth ≠ 0 ∧ u = w.upAuth) } }
  else none

/-- `deploy_target_timelock_slots` (processor.rs:5581, S-6): at least
`DEPLOY_TARGET_TIMELOCK_MIN_SLOTS = 216_000`. -/
def lockSlots (w : World) : Nat := max w.sp.cooldown 216000

/-- `CommitDeployTarget` (tag 33, processor.rs:5644-5673): PERMISSIONLESS — no signer check
beyond "some signer"; needs a pending proposal whose timelock has elapsed (`now ≥ slot + lock`;
Rust saturates the sum at `u64::MAX`, unreachable for slots) and a `u16`-sized target; installs
it and clears the proposal. No resolved / Live check. -/
def commitTarget (w : World) (now : Nat) : Option World :=
  if w.sp.pSlot ≠ 0 ∧ w.sp.pSlot + lockSlots w ≤ now ∧ w.sp.pTgt < 65536 then
    some { w with sp := { w.sp with tgt := w.sp.pTgt, pTgt := 0, pSlot := 0, pProto := false } }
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
  | proposeTarget (u bps now : Nat)
  | commitTarget (now : Nat)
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
  | .proposeTarget u bps now => proposeTarget w u bps now
  | .commitTarget now => commitTarget w now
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
    ∃ m, w.sp.resolved = false ∧ w.live = true ∧ 0 < amt ∧ amt ≤ w.tok u ∧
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
        exact ⟨m, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hm, Nat.pos_of_ne_zero (fun e => hm0 (Or.inl e)),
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

theorem proposeTarget_spec {w w' : World} {u bps now : Nat}
    (h : proposeTarget w u bps now = some w') :
    (bps ≤ 8000 ∧ bps + w.sp.buf ≤ 10000 ∧
      ((w.upAuth ≠ 0 ∧ u = w.upAuth) ∨
        (bps < w.sp.tgt ∧ w.sp.auth.poolAdmin ≠ 0 ∧ u = w.sp.auth.poolAdmin ∧
          (w.sp.pSlot = 0 ∨ w.sp.pProto = false)))) ∧
      w' = { w with sp := { w.sp with pTgt := bps, pSlot := max now 1,
                                      pProto := decide (w.upAuth ≠ 0 ∧ u = w.upAuth) } } := by
  unfold proposeTarget at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc, h.symm⟩
  · exact absurd h (by simp)

theorem commitTarget_spec {w w' : World} {now : Nat} (h : commitTarget w now = some w') :
    (w.sp.pSlot ≠ 0 ∧ w.sp.pSlot + lockSlots w ≤ now ∧ w.sp.pTgt < 65536) ∧
      w' = { w with sp := { w.sp with tgt := w.sp.pTgt, pTgt := 0, pSlot := 0,
                                      pProto := false } } := by
  unfold commitTarget at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; exact ⟨hc, h.symm⟩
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
  obtain ⟨m, _, _, _, _, _, hm0, hgen, rfl⟩ := deposit_spec h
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
  | proposeTarget u bps now => obtain ⟨_, rfl⟩ := proposeTarget_spec h; exact hI
  | commitTarget now => obtain ⟨_, rfl⟩ := commitTarget_spec h; exact hI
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
    obtain ⟨m, _, _, _, hat, _, _, _, rfl⟩ := deposit_spec h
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
  | proposeTarget u bps now => obtain ⟨_, rfl⟩ := proposeTarget_spec h; exact ⟨fun _ _ => rfl, rfl⟩
  | commitTarget now => obtain ⟨_, rfl⟩ := commitTarget_spec h; exact ⟨fun _ _ => rfl, rfl⟩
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
  | deposit u amt now => obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := deposit_spec h; simp only; omega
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
  | proposeTarget u bps now => obtain ⟨_, rfl⟩ := proposeTarget_spec h; exact hS
  | commitTarget now => obtain ⟨_, rfl⟩ := commitTarget_spec h; exact hS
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
    obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := deposit_spec h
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
  | proposeTarget u bps now =>
    obtain ⟨_, rfl⟩ := proposeTarget_spec h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nenv _⟩
  | commitTarget now =>
    obtain ⟨_, rfl⟩ := commitTarget_spec h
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

/-! ===========================================================================
    SECTION 7: SV4 — staker withdrawal: exact c83fc2d refusal set
    =========================================================================== -/

theorem calcCol_eq_payout (w : World) (l : Nat) (hS : w.sp.supply ≠ 0) :
    calcCol w.sp.supply w.pv5 l = some (w.payout l) := by
  unfold calcCol World.payout; simp only [hS, ↓reduceIte]

/-- **SV4 `sv4_withdraw_ok`**: every withdrawal outside the refusal set succeeds and pays exactly
the N7 payout from the stake vault. -/
theorem sv4_withdraw_ok (w : World) (u l now : Nat) (hI : WInv w) (hl0 : 0 < l) (hl : l ≤ w.lp u)
    (hcd : w.slot u + w.sp.cooldown < now) (hp0 : 0 < w.payout l) (hpl : w.payout l ≤ w.liquid) :
    withdraw w u l now = some { w with
        sp := { w.sp with wd := w.sp.wd + w.payout l, supply := w.sp.supply - l,
                          sv := w.sp.sv - w.payout l }
        tok := upd w.tok u (w.tok u + w.payout l)
        lp := upd w.lp u (w.lp u - l) } := by
  have hlu := lp_le_live_supply w hI u
  have hS : w.sp.supply ≠ 0 := by omega
  have hsv := hI.2.2.1
  unfold withdraw
  simp only [show (0 < l ∧ l ≤ w.lp u ∧ w.slot u + w.sp.cooldown < now) from ⟨hl0, hl, hcd⟩,
    and_self, ↓reduceIte, calcCol_eq_payout w l hS]
  simp only [show (0 < w.payout l ∧ w.payout l ≤ w.liquid ∧ w.payout l ≤ w.sp.sv) from
    ⟨hp0, hpl, hsv ▸ hpl⟩, and_self, ↓reduceIte]

/-- **SV4 `sv4_withdraw_exact`** (Gemini P0-2): under the invariant a FIRST_LOSS withdrawal is
refused EXACTLY when the amount is zero, exceeds the depositor's LP, the cooldown has not
elapsed — EXCLUSIVE, `now ≤ last + cooldown` refuses (GH#268) — the N7 payout floors to zero
(`ZeroAmount`), or the payout exceeds the LIQUID value (`LiquidityBufferExhausted`). No key,
no burn and no resolution appears: nobody can block an exit; but the deployed part is NOT
withdrawable until a sync recovers it (can_always_withdraw holds up to the liquid value). -/
theorem sv4_withdraw_exact (w : World) (u l now : Nat) (hI : WInv w) :
    withdraw w u l now = none ↔
      (l = 0 ∨ w.lp u < l ∨ now ≤ w.slot u + w.sp.cooldown ∨ w.payout l = 0 ∨
        w.liquid < w.payout l) := by
  constructor
  · intro hn
    by_cases hd : l = 0 ∨ w.lp u < l ∨ now ≤ w.slot u + w.sp.cooldown ∨ w.payout l = 0 ∨
        w.liquid < w.payout l
    · exact hd
    · exfalso
      simp only [not_or, Nat.not_lt, Nat.not_le] at hd
      rw [sv4_withdraw_ok w u l now hI (by omega) hd.2.1 hd.2.2.1 (by omega) hd.2.2.2.2] at hn
      exact absurd hn (by simp)
  · intro hd
    cases hw : withdraw w u l now with
    | none => rfl
    | some w' =>
      exfalso
      obtain ⟨c, hl0, hl, hcd, hcr, hc0, hcl, _, _⟩ := withdraw_spec hw
      have hlu := lp_le_live_supply w hI u
      have hS : w.sp.supply ≠ 0 := by omega
      rw [calcCol_eq_payout w l hS, Option.some.injEq] at hcr
      subst hcr
      omega

/-- **SV4 `sv4_withdraw_guards`**: a successful withdrawal pays exactly the N7 payout, which is
nonzero (no zero-payout burn), within the liquid value (no `Nat` truncation of the books), and
the supply stays at or above the dead shares. -/
theorem sv4_withdraw_guards (w w' : World) (u l now : Nat) (hI : WInv w)
    (h : withdraw w u l now = some w') :
    w'.tok u = w.tok u + w.payout l ∧ 0 < w.payout l ∧ w.payout l ≤ w.liquid ∧
      MIN_LIQ ≤ w'.sp.supply ∧ w'.sp.supply = w.sp.supply - l := by
  obtain ⟨c, hl0, hl, _, hcr, hc0, hcl, _, rfl⟩ := withdraw_spec h
  have hlu := lp_le_live_supply w hI u
  have hS : w.sp.supply ≠ 0 := by omega
  rw [calcCol_eq_payout w l hS, Option.some.injEq] at hcr
  subst hcr
  refine ⟨by simp [upd_same], hc0, hcl, by simp only; unfold MIN_LIQ at *; omega, rfl⟩

/-- **SV4 `sv4_payout_le_pool`**: an exit of at most one's own LP is paid at most the pool value
`liquid + deployed` (the virtual share keeps a sliver: the dead shares are never redeemed). -/
theorem sv4_payout_le_pool (w : World) (u l : Nat) (hI : WInv w) (hl : l ≤ w.lp u) :
    w.payout l ≤ w.pv5 := by
  have hlu := lp_le_live_supply w hI u
  exact calcCol_le_pool _ _ _ (by omega)

/-- **SV4 `sv4_roundtrip_no_profit`** (N7 math; PURE KERNEL form — an alias of
`calc_roundtrip_no_profit` over `S P amt m c : Nat`, not a world statement): a deposit followed by redeeming the
minted LP at the post-deposit state never returns more than was deposited. -/
theorem sv4_roundtrip_no_profit (S P amt m c : Nat) (hS : 0 < S)
    (hm : calcLp S P amt = some m) (hc : calcCol (S + m) (P + amt) m = some c) : c ≤ amt :=
  calc_roundtrip_no_profit S P amt m c hS hm hc

/-- **SV4 `sv4_trader_backing`** (Thm 4a/4b tie): no stake instruction or sync touches trader
capital, and `C ≤ V ≤ T_actual` holds after every op, so every withdrawal that Thm 4a/4b allows
before a stake op is still fully backed after it. -/
theorem sv4_trader_backing (w w' : World) (op : Op) (hI : WInv w) (h : step w op = some w')
    (he : op.isEnv = false) :
    w'.core.C = w.core.C ∧ w'.core.C ≤ w'.core.V ∧ w'.core.V ≤ w'.core.T := by
  have hI' := sv1_conservation_tie w w' op hI h
  have hC := (sv2_footprint w w' op h).2.2.2.2.2.2.2.1 he
  obtain ⟨hE, hT⟩ := hI'.1
  exact ⟨hC, by omega, hT⟩

/-! ===========================================================================
    SECTION 8: SV5 — zero key (frozen D3 + operator + upgrade authority); Part D items
    =========================================================================== -/

/-- Frozen v1 `ZeroKey` (STATEMENTS-M2 FROZEN v1, D2; absent from StakeMath — Gemini P2-1). -/
def ZeroKey (pda : Nat → Nat) (pool : Nat) (a : Auth) : Prop :=
  a.assetAdmin = 0 ∧ a.poolAdmin = 0 ∧ a.pending = 0 ∧ a.insAuth = pda pool

/-- **D3 `zero_key_absorbing`** (frozen v1 statement, via the frozen `burned_absorbing`). -/
theorem zero_key_absorbing {pda : Nat → Nat} {pool : Nat} {a : Auth} (hz : ZeroKey pda pool a) :
    ∀ ops, authRun pda pool a ops = a :=
  burned_absorbing hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

/-- **D2a `burned_unbound_residual_key`** (frozen v1 statement): with both admins burned but
`insAuth` NOT bound to the pool PDA, the only remaining power is the current holder rotating
itself via core tag 65 — a residual key; such a pool is not zero-key. -/
theorem burned_unbound_residual_key {pda : Nat → Nat} {pool : Nat} {a a' : Auth} {op : AuthOp}
    (hA : a.assetAdmin = 0) (hP : a.poolAdmin = 0) (hPe : a.pending = 0)
    (_hU : a.insAuth ≠ pda pool) (h : authStep pda pool a op = some a') :
    a' = a ∨ ∃ new, op = .coreTag65 a.insAuth new true ∧ a.insAuth ≠ 0 ∧
      a' = { a with insAuth := new } := by
  cases op with
  | proposeAdmin sg new => simp [authStep, hP] at h
  | acceptAdmin sg => simp [authStep, hPe] at h
  | burnPoolAdmin sg => simp [authStep, hP] at h
  | burnAssetAdmin sg => simp [authStep, hA] at h
  | adminGated sg => simp [authStep, hP] at h
  | bindViaCore sg => simp [authStep, hP] at h
  | rotateViaCore sg tgt ts => simp [authStep, hP] at h
  | coreTag65 sg new ns =>
    simp only [authStep] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      obtain ⟨⟨hsg0, hsg⟩, _, hns, _, _⟩ := hc
      have hsgI : sg = a.insAuth := by
        rcases hsg with e | e
        · exact e
        · exact absurd (e.trans hA) hsg0
      subst hsgI hns
      exact Or.inr ⟨new, rfl, hsg0, h.symm⟩
    · exact absurd h (by simp)

/-- **D2b `not_zero_key_witness`** (frozen v1 statement). -/
theorem not_zero_key_witness :
    ∃ (pda : Nat → Nat) (pool : Nat) (a : Auth) (op : AuthOp) (a' : Auth),
      a.assetAdmin = 0 ∧ a.poolAdmin = 0 ∧ a.pending = 0 ∧ a.insAuth ≠ pda pool ∧
      authStep pda pool a op = some a' ∧ a'.insAuth ≠ a.insAuth :=
  ⟨fun _ => 9, 0, ⟨0, 0, 0, 5⟩, .coreTag65 5 6 true, ⟨0, 0, 0, 6⟩, rfl, rfl, rfl, by decide,
    by decide, by decide⟩

/-- **`ZeroKeyW`** (Gemini P0-4; strengthens the b754dcf form; re-review P1-1): frozen D3 `ZeroKey`
of the pool's authority record AND the insurance OPERATOR bound to the pool PDA (M-2) AND the
stake program's BPF upgrade authority burned (a deployment precondition, as Toly's
`DeploymentFacts`) AND NO PENDING deploy-target proposal (`pending_target_slot = 0`).
The last clause is the analogue of `Auth.pending = 0` for `AcceptAdmin`: `CommitDeployTarget` is
PERMISSIONLESS (processor.rs:5644-5673) and there is no cancel instruction, so a proposal armed
before the burns would otherwise still change the target afterwards
(`rv_pending_target_commits_after_burn`). -/
def ZeroKeyW (w : World) : Prop :=
  ZeroKey w.pda w.sp.pool w.sp.auth ∧ w.sp.insOp = w.pda w.sp.pool ∧ w.upAuth = 0 ∧
    w.sp.pSlot = 0

/-- The authority machine under D3 refuses every op. -/
theorem zero_key_authStep_none {pda : Nat → Nat} {pool : Nat} {a : Auth}
    (hz : ZeroKey pda pool a) (op : AuthOp) : authStep pda pool a op = none := by
  obtain ⟨hA, hP, hPe, hB⟩ := hz
  cases op with
  | proposeAdmin sg new => simp [authStep, hP]
  | acceptAdmin sg => simp [authStep, hPe]
  | burnPoolAdmin sg => simp [authStep, hP]
  | burnAssetAdmin sg => simp [authStep, hA]
  | adminGated sg => simp [authStep, hP]
  | bindViaCore sg => simp [authStep, hP]
  | rotateViaCore sg tgt ts => simp [authStep, hP]
  | coreTag65 sg new ns =>
    simp only [authStep]
    split
    · rename_i hc
      obtain ⟨⟨hsg0, hsg⟩, hpda, _⟩ := hc
      rcases hsg with e | e
      · exact absurd (e.trans hB) hpda
      · exact absurd (e.trans hA) hsg0
    · rfl

/-- **SV5 `sv5_admin_ops_refused`**: with zero key, every keyed op is refused: ReturnInsurance,
SetMarketResolved, bind, the stake BurnAssetAdmin, deploy-target PROPOSALS (admin AND upgrade
authority), the permissionless deploy-target COMMIT (nothing pending), direct operator rotation,
and every authority-machine op. -/
theorem sv5_admin_ops_refused (w : World) (hz : ZeroKeyW w) (u amt bps now sg new : Nat)
    (ns : Bool) (op : AuthOp) :
    returnIns w u amt = none ∧ setResolved w u = none ∧ bind w u = none ∧
      burnAssetViaStake w u = none ∧ proposeTarget w u bps now = none ∧
      commitTarget w now = none ∧ opTag65 w sg new ns = none ∧ authOp w op = none := by
  obtain ⟨⟨hA, hP, hPe, hB⟩, hO, hUp, hPs⟩ := hz
  have hzk : ZeroKey w.pda w.sp.pool w.sp.auth := ⟨hA, hP, hPe, hB⟩
  refine ⟨by simp [returnIns, hP], by simp [setResolved, hP], ?_, by simp [burnAssetViaStake, hP],
    by simp [proposeTarget, hUp, hP], by simp [commitTarget, hPs], ?_, ?_⟩
  · unfold bind; rw [zero_key_authStep_none hzk]
  · unfold opTag65
    split
    · rename_i hc
      obtain ⟨⟨hsg0, hsg⟩, hpda, _⟩ := hc
      rcases hsg with e | e
      · exact absurd (e.trans hO) hpda
      · exact absurd (e.trans hA) hsg0
    · rfl
  · cases op with
    | bindViaCore sg => rfl
    | rotateViaCore sg t ts => rfl
    | proposeAdmin sg new => simp only [authOp, zero_key_authStep_none hzk]
    | acceptAdmin sg => simp only [authOp, zero_key_authStep_none hzk]
    | burnPoolAdmin sg => simp only [authOp, zero_key_authStep_none hzk]
    | burnAssetAdmin sg => simp only [authOp, zero_key_authStep_none hzk]
    | adminGated sg => simp only [authOp, zero_key_authStep_none hzk]
    | coreTag65 sg new ns => simp only [authOp, zero_key_authStep_none hzk]

/-- **SV5 `sv5_zero_key_step`**: with zero key, no op (stake, sync or environment) changes any
key, the operator binding, the upgrade authority, the resolved flag, the deploy configuration,
the pending deploy-target proposal or the burn flag; zero key is preserved. -/
theorem sv5_zero_key_step (w w' : World) (op : Op) (hz : ZeroKeyW w) (h : step w op = some w') :
    ZeroKeyW w' ∧ w'.sp.auth = w.sp.auth ∧ w'.sp.insOp = w.sp.insOp ∧ w'.upAuth = w.upAuth ∧
      w'.sp.resolved = w.sp.resolved ∧ w'.sp.tgt = w.sp.tgt ∧ w'.sp.buf = w.sp.buf ∧
      w'.sp.hys = w.sp.hys ∧ w'.sp.burned = w.sp.burned ∧ w'.pda = w.pda ∧
      w'.sp.pool = w.sp.pool := by
  have hr := sv5_admin_ops_refused w hz
  have same : ∀ w1 : World, w1.sp.auth = w.sp.auth → w1.sp.insOp = w.sp.insOp →
      w1.upAuth = w.upAuth → w1.pda = w.pda → w1.sp.pool = w.sp.pool →
      w1.sp.pSlot = w.sp.pSlot → ZeroKeyW w1 := by
    intro w1 e1 e2 e3 e4 e5 e6
    obtain ⟨⟨hA, hP, hPe, hB⟩, hO, hUp, hPs⟩ := hz
    exact ⟨⟨e1 ▸ hA, e1 ▸ hP, e1 ▸ hPe, by rw [e1, e4, e5]; exact hB⟩,
      by rw [e2, e4, e5]; exact hO, e3 ▸ hUp, e6 ▸ hPs⟩
  cases op with
  | deposit u amt now =>
    obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := deposit_spec h
    exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | withdraw u l now =>
    obtain ⟨c, _, _, _, _, _, _, _, rfl⟩ := withdraw_spec h
    exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sync capOk =>
    obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr'⟩⟩ := sync_spec h
    · obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := topUp_spec ht
      exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recoverIns_spec hr'
      exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | returnIns u amt =>
    rw [step, (hr u amt 0 0 0 0 false (.adminGated 0)).1] at h; exact absurd h (by simp)
  | setResolved u =>
    rw [step, (hr u 0 0 0 0 0 false (.adminGated 0)).2.1] at h; exact absurd h (by simp)
  | bind u =>
    rw [step, (hr u 0 0 0 0 0 false (.adminGated 0)).2.2.1] at h; exact absurd h (by simp)
  | burnAssetViaStake u =>
    rw [step, (hr u 0 0 0 0 0 false (.adminGated 0)).2.2.2.1] at h; exact absurd h (by simp)
  | proposeTarget u bps now =>
    rw [step, (hr u 0 bps now 0 0 false (.adminGated 0)).2.2.2.2.1] at h; exact absurd h (by simp)
  | commitTarget now =>
    rw [step, (hr 0 0 0 now 0 0 false (.adminGated 0)).2.2.2.2.2.1] at h; exact absurd h (by simp)
  | opTag65 sg new ns =>
    rw [step, (hr 0 0 0 0 sg new ns (.adminGated 0)).2.2.2.2.2.2.1] at h; exact absurd h (by simp)
  | auth op =>
    rw [step, (hr 0 0 0 0 0 0 false op).2.2.2.2.2.2.2] at h; exact absurd h (by simp)
  | feeIn x =>
    obtain ⟨_, rfl⟩ := feeIn_spec h
    exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | absorb L =>
    have h' := absorb_spec h; subst h'
    exact ⟨same _ rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **SV5 `sv5_zero_key_trace`**: trace form — once zero-key, always zero-key, and the keys, the
operator binding, the upgrade authority, the deploy configuration and the flags are frozen. -/
theorem sv5_zero_key_trace (ops : List Op) :
    ∀ w w', ZeroKeyW w → runOps w ops = some w' →
      ZeroKeyW w' ∧ w'.sp.auth = w.sp.auth ∧ w'.sp.insOp = w.sp.insOp ∧ w'.upAuth = w.upAuth ∧
      w'.sp.resolved = w.sp.resolved ∧ w'.sp.tgt = w.sp.tgt ∧ w'.sp.burned = w.sp.burned := by
  induction ops with
  | nil => intro w w' hz h; simp only [runOps, Option.some.injEq] at h; subst h; simp [hz]
  | cons o os ih =>
    intro w w' hz h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 =>
      rw [hs] at h
      obtain ⟨hz1, e1, e2, e3, e4, e5, _, _, e8, _⟩ := sv5_zero_key_step w w1 o hz hs
      obtain ⟨hz', f1, f2, f3, f4, f5, f6⟩ := ih w1 w' hz1 h
      exact ⟨hz', f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e8⟩

/-- **SV5 `sv5_no_key_blocks_exit`**: whether a staker can withdraw does not depend on any key —
changing the authority record, the operator or the upgrade authority never turns a withdrawal
from allowed to refused or back. -/
theorem sv5_no_key_blocks_exit (w : World) (u l now : Nat) (hI : WInv w) (a : Auth) (o k : Key) :
    withdraw w u l now = none ↔
      withdraw { w with sp := { w.sp with auth := a, insOp := o }, upAuth := k } u l now = none := by
  have hI' : WInv { w with sp := { w.sp with auth := a, insOp := o }, upAuth := k } := hI
  rw [sv4_withdraw_exact w u l now hI, sv4_withdraw_exact _ u l now hI']
  rfl

/-! ### F-M2-BURN: the direct wrapper burn of the asset admin -/

/-- The authority machine never sets the asset admin to a NEW nonzero key. -/
theorem authStep_assetAdmin {pda : Nat → Nat} {pool : Nat} {a a' : Auth} {op : AuthOp}
    (h : authStep pda pool a op = some a') : a'.assetAdmin = a.assetAdmin ∨ a'.assetAdmin = 0 := by
  cases op with
  | proposeAdmin sg new =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | acceptAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | burnPoolAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | burnAssetAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inr rfl
    · exact absurd h (by simp)
  | adminGated sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | bindViaCore sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | rotateViaCore sg tgt ts =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)
  | coreTag65 sg new ns =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inl rfl
    · exact absurd h (by simp)

theorem burn_step (w w' : World) (op : Op) (hA : w.sp.auth.assetAdmin = 0)
    (hB : w.sp.burned = false) (h : step w op = some w') :
    w'.sp.auth.assetAdmin = 0 ∧ w'.sp.burned = false := by
  cases op with
  | deposit u amt now => obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := deposit_spec h; exact ⟨hA, hB⟩
  | withdraw u l now => obtain ⟨c, _, _, _, _, _, _, _, rfl⟩ := withdraw_spec h; exact ⟨hA, hB⟩
  | sync capOk =>
    obtain ⟨_, _, ⟨a, _, ht⟩ | ⟨r, _, hr⟩⟩ := sync_spec h
    · obtain ⟨m, _, _, _, _, _, _, _, rfl⟩ := topUp_spec ht; exact ⟨hA, hB⟩
    · obtain ⟨b, _, _, _, _, _, _, rfl⟩ := recoverIns_spec hr; exact ⟨hA, hB⟩
  | returnIns u amt => obtain ⟨_, _, _, _, _, rfl⟩ := returnIns_spec h; exact ⟨hA, hB⟩
  | setResolved u => obtain ⟨_, _, _, rfl⟩ := setResolved_spec h; exact ⟨hA, hB⟩
  | bind u =>
    obtain ⟨a', ha, _, rfl⟩ := bind_spec h
    rcases authStep_assetAdmin ha with e | e <;> exact ⟨by simp only; omega, hB⟩
  | burnAssetViaStake u =>
    obtain ⟨_, _, _, _, _, a', ha, _⟩ := burnAssetViaStake_spec h
    simp [authStep, hA] at ha
  | proposeTarget u bps now => obtain ⟨_, rfl⟩ := proposeTarget_spec h; exact ⟨hA, hB⟩
  | commitTarget now => obtain ⟨_, rfl⟩ := commitTarget_spec h; exact ⟨hA, hB⟩
  | opTag65 sg new ns => obtain ⟨_, _, _, _, _, rfl⟩ := opTag65_spec h; exact ⟨hA, hB⟩
  | auth op =>
    obtain ⟨_, _, a', ha, rfl⟩ := authOp_spec h
    rcases authStep_assetAdmin ha with e | e <;> exact ⟨by simp only; omega, hB⟩
  | feeIn x => obtain ⟨_, rfl⟩ := feeIn_spec h; exact ⟨hA, hB⟩
  | absorb L => have h' := absorb_spec h; subst h'; exact ⟨hA, hB⟩

/-- **F-M2-BURN `direct_burn_disables_topup`** (V2.2, new): once the wrapper asset admin is 0
while the pool's BurnAssetAdmin flag is still clear — which a DIRECT wrapper tag-65 burn produces,
skipping the stake's M-2 custody check — the flag can never be set (the stake BurnAssetAdmin
needs a live asset admin), so EVERY later top-up is refused: deployment is disabled for good. -/
theorem direct_burn_disables_topup (ops : List Op) :
    ∀ w w', w.sp.auth.assetAdmin = 0 → w.sp.burned = false → runOps w ops = some w' →
      w'.sp.burned = false ∧ ∀ a, topUp w' a = none := by
  induction ops with
  | nil =>
    intro w w' _ hB h
    simp only [runOps, Option.some.injEq] at h; subst h
    exact ⟨hB, fun a => by simp [topUp, hB]⟩
  | cons o os ih =>
    intro w w' hA hB h
    simp only [runOps] at h
    cases hs : step w o with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some w1 =>
      rw [hs] at h
      obtain ⟨hA1, hB1⟩ := burn_step w w1 o hA hB hs
      exact ih w1 w' hA1 hB1 h

/-! ===========================================================================
    SECTION 9: findings (machine-checked) and NON-VACUITY witnesses
    =========================================================================== -/

/-- A FIRST_LOSS pool just after its genesis deposit: staker 5 owns `1e9` LP, `MIN_LIQ` dead LP,
`1_000_001_000` atoms liquid, nothing deployed, Live market with 20 tokens of trader capital and
no insurance. `pa` = pool admin, `ua` = upgrade authority; the asset admin is burned through the
stake (flag set), both insurance keys bound to the pool PDA (`pda = id`, pool 9). -/
def wb (tgt hys pa ua : Nat) : World :=
  { core := { C := 20000000, I := 0, R := 0, S := 0, F := 0, V := 20000000, T := 20000000,
              pfl := fun _ => 0 }
    adl := 0
    others := fun _ => 0
    live := true
    un := { U := 0, uc := 0, us := 0 }
    sp := { dep := 1000001000, wd := 0, fl := 0, ret := 0, supply := 1000001000, sv := 1000001000,
            cooldown := 0, pool := 9, resolved := false, burned := true, tgt := tgt, buf := 3000,
            hys := hys, auth := ⟨0, pa, 0, 9⟩, insOp := 9, pTgt := 0, pSlot := 0, pProto := false }
    pda := id
    upAuth := ua
    tok := upd (fun _ => 0) 7 5000000
    lp := upd (fun _ => 0) 5 1000000000
    slot := fun _ => 0 }

theorem wb_inv (tgt hys pa ua : Nat) : WInv (wb tgt hys pa ua) :=
  ⟨⟨rfl, Nat.le_refl _⟩, (by decide : 0 + 0 ≤ 1000001000 + 0), rfl, rfl,
    Or.inr (by decide : MIN_LIQ ≤ 1000001000),
    fun h => absurd h (by decide : ¬ (1000001000 = 0)),
    fun ks hnd => Nat.le_trans (sum_single_le 5 1000000000 ks hnd)
      (by decide : 1000000000 ≤ 1000001000 - MIN_LIQ)⟩

/-- The default-configured pool (target 5000 bps, hysteresis 500 bps), admin 7, upgrade auth 1. -/
def wG : World := wb 5000 500 7 1
theorem wG_inv : WInv wG := wb_inv _ _ _ _

/-- The same pool with ZERO KEY: both admins burned, both insurance keys bound, upgrade authority
burned. -/
def wZ : World := wb 5000 500 0 0
theorem wZ_zero : ZeroKeyW wZ := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- A pre-genesis pool (no supply, nothing booked). -/
def w00 : World :=
  { wG with sp := { wG.sp with dep := 0, supply := 0, sv := 0 }, lp := fun _ => 0 }
theorem w00_inv : WInv w00 :=
  ⟨⟨rfl, Nat.le_refl _⟩, Nat.le_refl _, rfl, rfl, Or.inl rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun ks _ => by
      show (ks.map (fun _ => 0)).sum ≤ 0 - MIN_LIQ
      rw [sum_zero]; exact Nat.zero_le _⟩

theorem reach_inv (w : World) (hw : WInv w) (ops : List Op) (h : (runOps w ops).isSome = true) :
    WInv ((runOps w ops).get h) :=
  sv1_conservation_trace ops w _ hw (Option.some_get h).symm

/-- **`sv5_deploy_after_burn`** (Gemini P0-1 / SV5 reversal): with ZERO KEY, deployment is still
live and permissionless — a sync tops up the market's insurance (the b754dcf claim that
deployment dies with the admin is false for c83fc2d). -/
theorem sv5_deploy_after_burn :
    WInv wZ ∧ ZeroKeyW wZ ∧
      (runOps wZ [.sync true]).map (fun w => (w.sp.fl, w.deployed, w.un.us)) =
        some (500000500, 500000500, 500000500) :=
  ⟨wb_inv _ _ _ _, wZ_zero, by decide⟩

/-- **`sv4_liquidity_can_block_exit`** (Gemini P0-2): after the (permissionless) default deployment,
the sole staker's FULL exit is refused only by the liquidity buffer (`LiquidityBufferExhausted`):
nonzero LP, cooldown elapsed, payout nonzero but above the liquid value; half the position exits. -/
theorem sv4_liquidity_can_block_exit :
    (runOps wG [.sync true]).map (fun w =>
      ((withdraw w 5 1000000000 1).isNone, w.payout 1000000000, w.liquid,
        (withdraw w 5 500000000 1).isSome)) =
      some (true, 1000000000, 500000500, true) := by decide

/-- **`rv_cooldown_exclusive`** (GH#268): at the boundary slot `now = last + cooldown` the
withdrawal is refused; one slot later it succeeds. -/
theorem rv_cooldown_exclusive :
    withdraw wG 5 1000 0 = none ∧ (withdraw wG 5 1000 1).isSome = true := by decide

/-- **`rv_dead_shares`** (V2.2 N7 + `MINIMUM_LIQUIDITY`): the genesis deposit of `1_000_001_000`
mints `1_000_001_000` LP of which `1000` are dead; the depositor holds `1e9`, and a genesis deposit
of at most `MIN_LIQ` is refused. -/
theorem rv_dead_shares :
    (runOps w00 [.deposit 7 1000000 0]).map (fun w => (w.sp.supply, w.lp 7)) =
      some (1000000, 999000) ∧ deposit w00 7 1000 0 = none := by decide

/-- The W-1 trace: target lowered to 10 bps by the protocol authority's configuration, hysteresis 0;
three permissionless syncs and two partial exits. -/
def opsW1 : List Op :=
  [.sync true, .withdraw 5 999000000 1, .sync true, .withdraw 5 999500 2, .sync true]

/-- **`rv_w1_sync_small_U`** (F-M2-W1, Gemini P1-4, on the c83fc2d path): from a valid genesis pool,
permissionless syncs and ordinary exits shrink the units ledger to `U = 1` (the W-1 minimum binds
only at genesis). -/
theorem rv_w1_sync_small_U :
    (runOps (wb 10 0 7 1) opsW1).map (fun w => (w.un.U, w.un.us, w.core.I)) = some (1, 1, 1) := by
  decide

/-- **`rv_w1_topup_dos`** (F-M2-W1): at `U = 1`, a 15-token fee inflow makes every top-up below
15 tokens mint zero units, so the stake refuses it (`InsuranceUnitsMismatch`): deployment DoS. -/
theorem rv_w1_topup_dos :
    (runOps (wb 10 0 7 1) (opsW1 ++ [.feeIn 15000000])).map (fun w =>
      ((topUp w 1000000).isNone, expTopup 1000000 w.un.U w.core.I)) = some (true, 0) := by decide

/-- **`rv_r2_gh654_forfeit`** (F-M2-R2 with GH#654, Gemini P0-3, on the c83fc2d path): from the
`U = 1` state after a 15-token fee inflow, the protocol authority's target change (proposed at
slot 3, committed permissionlessly once the 216 000-slot timelock elapsed) and ONE
permissionless sync recover only half of the stake's deployed value: the R-2 class exemption
burns the stake's single unit, the pool value halves (`15_001_500 → 7_500_750`) and `7_500_750`
atoms stay in `I` with no unit; the NEXT permissionless sync runs the GH#654 genesis and credits
all of it to the CREATOR class. -/
theorem rv_r2_gh654_forfeit :
    (runOps (wb 10 0 7 1) (opsW1 ++ [.feeIn 15000000])).map (fun w => w.pv5) = some 15001500 ∧
    (runOps (wb 10 0 7 1) (opsW1 ++ [.feeIn 15000000, .proposeTarget 1 5000 3, .commitTarget 216003, .sync true])).map
      (fun w => (w.pv5, w.un.U, w.un.us, w.core.I)) = some (7500750, 0, 0, 7500750) ∧
    (runOps (wb 10 0 7 1) (opsW1 ++ [.feeIn 15000000, .proposeTarget 1 5000 3, .commitTarget 216003, .sync true,
      .sync true])).map (fun w => (w.un.uc, w.creatorEnt)) = some (7500750, 7500750) := by
  decide

/-- A pool whose ledger has two units, one per class, after fee growth (`I = 30` tokens). -/
def wR : World :=
  { wG with
    core := { wG.core with I := 30000000, V := 50000000, T := 50000000 }
    un := { U := 2, uc := 1, us := 1 }
    sp := { wG.sp with dep := 11001000, fl := 1001000, supply := 11001000, sv := 10000000 }
    lp := upd (fun _ => 0) 5 11000000 }

theorem wR_inv : WInv wR :=
  ⟨⟨rfl, Nat.le_refl _⟩, (by decide : 0 + 1001000 ≤ 11001000 + 0), rfl, rfl,
    Or.inr (by decide : MIN_LIQ ≤ 11001000),
    fun h => absurd h (by decide : ¬ (11001000 = 0)),
    fun ks hnd => Nat.le_trans (sum_single_le 5 11000000 ks hnd)
      (by decide : 11000000 ≤ 11001000 - MIN_LIQ)⟩

/-- **`rv_r2_sync_forfeit`** (F-M2-R2, direct): one permissionless sync recovers `2.5M` by burning
the stake's single unit (exempt as `burned == class_units`; WITHOUT the exemption the 1-bp test
refuses it), and the creator class's value jumps `15M → 27.5M`: `12.5M` of stakers' deployed
insurance moves to the creator. The pool value falls `25M → 12.5M`. -/
theorem rv_r2_sync_forfeit :
    (runOps wR [.sync true]).map (fun w => (w.creatorEnt, w.pv5, w.un.us, w.sp.ret)) =
      some (27500000, 12500000, 0, 2500000) ∧
    wR.creatorEnt = 15000000 ∧ wR.pv5 = 25000000 ∧
    burnAdmissible 2500000 1 2 30000000 1 = true ∧
    burnAdmissibleFixed 2500000 1 2 30000000 = false := by decide

/-- A pool whose admin is about to burn the asset admin DIRECTLY in the wrapper. -/
def wD : World := { wG with sp := { wG.sp with burned := false, auth := ⟨7, 7, 0, 9⟩ } }
theorem wD_inv : WInv wD := wG_inv

/-- **`rv_direct_burn_disables_topup`** (F-M2-BURN): a direct wrapper burn of the asset admin
(frozen `AuthOp.burnAssetAdmin`, no M-2 check, no pool flag) makes the stake BurnAssetAdmin fail
and every sync top-up fail forever (`direct_burn_disables_topup`), while the stake route works. -/
theorem rv_direct_burn_disables_topup :
    (runOps wD [.auth (.burnAssetAdmin 7), .burnAssetViaStake 7]).isNone = true ∧
    (runOps wD [.auth (.burnAssetAdmin 7), .sync true]).isNone = true ∧
    (runOps wD [.burnAssetViaStake 7, .sync true]).isSome = true ∧
    (∀ ops w', runOps ((runOps wD [.auth (.burnAssetAdmin 7)]).get (by decide)) ops = some w' →
      ∀ a, topUp w' a = none) :=
  ⟨by decide, by decide, by decide, fun ops w' h =>
    (direct_burn_disables_topup ops _ w' (by decide) (by decide) h).2⟩

/-- **`rv_reset_not_bricked`** (Gemini P1-1, CLOSED): after a loss wipes `I` with units
outstanding, the next sync RESETS the ledger and mints 1:1 (b754dcf refused here forever). -/
theorem rv_reset_not_bricked :
    (runOps wG [.sync true, .absorb 500000500, .sync true]).map
      (fun w => (w.un.U, w.un.uc, w.un.us, w.core.I)) =
      some (250000250, 0, 250000250, 250000250) := by decide

/-- **`rv_recover_needs_live`** (Gemini P1-2): no sync on a non-Live market or a resolved pool. -/
theorem rv_recover_needs_live :
    (runOps wR [.sync true]).isSome = true ∧
    sync { wR with live := false } true = none ∧
    sync { wR with sp := { wR.sp with resolved := true } } true = none := by decide

/-- The default pool after the upgrade authority PROPOSED a raise to 7000 bps at slot 10, the
pool admin was burned, and (off-model deployment step) the upgrade authority was burned. -/
def wArmed : World :=
  { (runOps wG [.proposeTarget 1 7000 10, .auth (.burnPoolAdmin 7)]).get (by decide) with
    upAuth := 0 }

/-- **`rv_pending_target_commits_after_burn`** (Gemini re-review P1-1; why `ZeroKeyW` needs
`pSlot = 0`): in a valid pool where every key is burned — frozen D3 `ZeroKey`, operator bound,
upgrade authority burned — but a deploy-target proposal is still pending, ANYONE can commit it
once the timelock elapses (CommitDeployTarget is permissionless, processor.rs:5644-5673), moving
the target `5000 → 7000`. Before the timelock it is refused. Such a world is NOT `ZeroKeyW`. -/
theorem rv_pending_target_commits_after_burn :
    WInv wArmed ∧ ZeroKey wArmed.pda wArmed.sp.pool wArmed.sp.auth ∧
      wArmed.sp.insOp = wArmed.pda wArmed.sp.pool ∧ wArmed.upAuth = 0 ∧ ¬ ZeroKeyW wArmed ∧
      wArmed.sp.tgt = 5000 ∧ commitTarget wArmed 216009 = none ∧
      (step wArmed (.commitTarget 216010)).map (fun w => (w.sp.tgt, w.sp.pSlot)) = some (7000, 0) :=
  ⟨reach_inv _ wG_inv _ _, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
    fun hz => absurd hz.2.2.2 (by decide), rfl, by decide, by decide⟩

/-- **`sv5_commit_drains_pending`**: a commit always clears the proposal, so once the pending
proposal has been committed (and the keys are burned) the world IS `ZeroKeyW` — the armed state
of `rv_pending_target_commits_after_burn` is transient: after its one commit, no key and no
proposal can ever move the target again (`sv5_zero_key_trace`). -/
theorem sv5_commit_drains_pending (w w' : World) (now : Nat)
    (hk : ZeroKey w.pda w.sp.pool w.sp.auth) (hO : w.sp.insOp = w.pda w.sp.pool)
    (hU : w.upAuth = 0) (h : commitTarget w now = some w') :
    ZeroKeyW w' ∧ w'.sp.tgt = w.sp.pTgt := by
  obtain ⟨_, rfl⟩ := commitTarget_spec h
  exact ⟨⟨hk, hO, hU, rfl⟩, rfl⟩

/-- **`rv_deposit_needs_live`** (Gemini re-review P2-1, `reject_deposit_into_terminal_market`,
processor.rs:967): a deposit into a non-Live (terminal) market is refused even while the pool's
own resolved flag is still clear; the same deposit into the Live market succeeds. -/
theorem rv_deposit_needs_live :
    wG.sp.resolved = false ∧ deposit { wG with live := false } 7 1000000 1 = none ∧
      (deposit wG 7 1000000 1).isSome = true := by decide

/-- A pool with BOTH unit classes and no hysteresis, after a genesis fee inflow, a first sync and
a further deposit: the next sync is a TOP-UP. -/
def wT : World :=
  (runOps (wb 5000 0 7 1) [.feeIn 5000000, .sync true, .deposit 7 5000000 1]).get (by decide)

/-! ### Non-vacuity witnesses, one per theorem family -/

-- mintBase_cases: all three branches are inhabited.
example : (mintBase ⟨0, 0, 0⟩ 5000000 1000000).uc = 5000000 ∧
    (mintBase ⟨4, 1, 3⟩ 0 7).U = 0 ∧ (mintBase ⟨4, 1, 3⟩ 8 7).U = 4 ∧
    (mintBase ⟨4, 1, 3⟩ 8 7).uc = 1 ∧ (mintBase ⟨4, 1, 3⟩ 8 7).us = 3 := by decide
-- topup_poly / topup_deployed_le, recover_poly / recover_deployed_le, split_floor_bounds,
-- floor_add_le
example : ∃ us U I a m : Nat, us ≤ U ∧ 0 < U ∧ m * I ≤ a * U ∧ 0 < m ∧ us < U :=
  ⟨1, 2, 4, 4, 2, by decide⟩
example : ∃ us U I r b : Nat, b ≤ us ∧ us ≤ U ∧ r ≤ I ∧ r * U ≤ b * I ∧ 0 < U ∧ 0 < r ∧ us < U :=
  ⟨1, 2, 30, 2, 1, by decide⟩
example : ∃ uc us U I : Nat, uc + us = U ∧ 0 < U ∧ 0 < uc ∧ 0 < us ∧
    uc * I / U + us * I / U + 1 = I := ⟨1, 1, 2, 3, by decide⟩
example : (5 + 5) / 3 = 5 / 3 + 5 / 3 + 1 := by decide
-- topup_mint_le, topup_nogen_refused (its hypotheses are jointly unsatisfiable by design: the
-- lemma IS the refusal; each hypothesis alone is satisfiable)
example : unitsForTopup 3 2 4 = some 1 ∧ unitsForTopup 5 0 7 = some 5 ∧ 7 + 5 < GEN_MIN ∧
    mintAdmissible 5 5 0 7 = false := by decide
-- topup_units_le: a plain-branch top-up
example : ∃ u : Units, ∃ I a m : Nat, u.uc + u.us = u.U ∧ 0 < a ∧ 0 < u.uc ∧
    unitsForTopup a (mintBase u I a).U I = some m ∧ mintAdmissible a m (mintBase u I a).U I = true :=
  ⟨⟨2000000, 1000000, 1000000⟩, 2000000, 1000000, 1000000, by decide⟩
-- r2_exempt_overpay_le_one_unit: tight (1 atom asked, a whole 15M unit burned)
example : unitsToBurn 1 1 15000001 = some 1 ∧ 1 * 15000001 / 1 - 1 = 15000000 ∧
    1 * 15000001 / 1 ≤ 1 + 15000001 / 1 := by decide
-- r2_full_exit_needs_no_exemption: a genuine full exit of a class smaller than U
example : ∃ cls U If b, cls < U ∧ unitsToBurn (cls * If / U) U If = some b ∧ 0 < b :=
  ⟨1, 3, 10, 1, by decide⟩
-- calcCol_le_pool, calc_roundtrip_no_profit / sv4_roundtrip_no_profit
example : calcCol 10 7 10 = some 7 ∧ calcLp 10 7 5 = some 6 ∧ calcCol 16 12 6 = some 4 := by
  decide
-- handler specs / SV1 tie, trace, value flow / SV2 footprint, isolation / SV4 trader backing:
-- every op kind succeeds from an invariant state.
example : WInv wG ∧ (step wG (.deposit 7 1000000 0)).isSome = true ∧
    (step wG (.withdraw 5 1000 1)).isSome = true ∧ (step wG (.sync true)).isSome = true ∧
    (step wG (.setResolved 7)).isSome = true ∧
    (step wG (.proposeTarget 7 4000 1)).isSome = true ∧
    (step wG (.proposeTarget 1 6000 1)).isSome = true ∧
    (step wG (.auth (.burnPoolAdmin 7))).isSome = true ∧ (step wG (.feeIn 1000)).isSome = true ∧
    (step wG (.absorb 1000)).isSome = true :=
  ⟨wG_inv, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
example : (runOps wG [.sync true, .withdraw 5 1000 1, .returnIns 7 1000]).isSome = true ∧
    (runOps wD [.bind 7, .burnAssetViaStake 7]).isSome = true ∧
    (step { wD with sp := { wD.sp with insOp := 7 } } (.opTag65 7 8 true)).isSome = true := by
  decide
-- sv1_no_orphan: the pre-genesis state satisfies the invariant and accepts the genesis deposit.
example : WInv w00 ∧ w00.sp.supply = 0 ∧ (step w00 (.deposit 7 1000000 0)).isSome = true :=
  ⟨w00_inv, rfl, by decide⟩
-- supply_step / sv1_supply_stays_positive
example : WInv wG ∧ MIN_LIQ ≤ wG.sp.supply := ⟨wG_inv, by decide⟩
-- sv3_creator_sync (creator class present, both branches: Recover from `wR`, TopUp from `wT`)
-- and the reset branch
example : ∃ w w', WInv w ∧ 0 < w.creatorEnt ∧ sync w true = some w' :=
  ⟨wR, _, wR_inv, by decide, (Option.some_get (by decide)).symm⟩
example : ∃ w w' a, WInv w ∧ 0 < w.creatorEnt ∧ 0 < w.un.us ∧
    syncPlan w.liquid w.deployed w.sp.tgt w.sp.buf w.sp.hys = some (.topUp a) ∧
    sync w true = some w' :=
  ⟨wT, _, _, reach_inv _ (wb_inv _ _ _ _) _ _, by decide, by decide, rfl,
    (Option.some_get (by decide)).symm⟩
-- proposeTarget / commitTarget specs: propose then permissionless commit after the timelock
example : (runOps wG [.proposeTarget 1 6000 1, .commitTarget 216001]).map (fun w => w.sp.tgt) =
    some 6000 ∧ (runOps wG [.proposeTarget 1 6000 1, .commitTarget 216000]).isNone = true ∧
    (runOps wG [.proposeTarget 1 6000 1, .proposeTarget 7 4000 2]).isNone = true := by decide
-- sv5_commit_drains_pending: hypotheses jointly satisfiable (the armed world commits)
example : ∃ w w', ZeroKey w.pda w.sp.pool w.sp.auth ∧ w.sp.insOp = w.pda w.sp.pool ∧
    w.upAuth = 0 ∧ commitTarget w 216010 = some w' :=
  ⟨wArmed, _, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, (Option.some_get (by decide)).symm⟩
example : ∃ w w', WInv w ∧ w.un.U ≠ 0 ∧ w.core.I = 0 ∧ sync w true = some w' :=
  ⟨(runOps wG [.sync true, .absorb 500000500]).get (by decide), _, reach_inv _ wG_inv _ _,
    by decide, by decide, (Option.some_get (by decide)).symm⟩
-- sv3_gh654_genesis_credit (U = 0 < I, a top-up succeeds)
example : ∃ w w', WInv w ∧ w.un.U = 0 ∧ 0 < w.core.I ∧ topUp w 1000000 = some w' :=
  ⟨(runOps wG [.feeIn 5000000]).get (by decide), _, reach_inv _ wG_inv _ _, by decide, by decide,
    (Option.some_get (by decide)).symm⟩
-- sv3_recover_burns_stake_only, sv3_sync_recover_cost_le_one_unit: exempt and non-exempt burns
example : ∃ w w', WInv w ∧ recoverIns w 2500000 true = some w' :=
  ⟨wR, _, wR_inv, (Option.some_get (by decide)).symm⟩
example : ∃ w w', WInv w ∧ 1 < w.un.us ∧ recoverIns w 1000000 true = some w' :=
  ⟨(runOps wG [.sync true]).get (by decide), _, reach_inv _ wG_inv _ _, by decide,
    (Option.some_get (by decide)).symm⟩
-- sv3_sync_no_price_rise: both sync branches from invariant states
example : (sync wG true).isSome = true ∧ (sync wR true).isSome = true := by decide
-- sv3_absorb: a loss beyond I (residual > 0) with units outstanding
example : ∃ w w', WInv w ∧ 0 < w.un.U ∧ w.core.I < 600000000 ∧ absorb w 600000000 = some w' :=
  ⟨(runOps wG [.sync true]).get (by decide), _, reach_inv _ wG_inv _ _, by decide, by decide, rfl⟩
-- sv4_withdraw_ok / sv4_withdraw_guards / sv4_payout_le_pool
example : WInv wG ∧ 0 < 1000 ∧ 1000 ≤ wG.lp 5 ∧ wG.slot 5 + wG.sp.cooldown < 1 ∧
    0 < wG.payout 1000 ∧ wG.payout 1000 ≤ wG.liquid := ⟨wG_inv, by decide⟩
-- sv4_withdraw_exact: every refusal branch is inhabited, and so is success
example : withdraw wG 5 0 1 = none ∧ withdraw wG 5 1000000001 1 = none ∧
    withdraw wG 5 1000 0 = none ∧ (withdraw wG 5 1000 1).isSome = true := by decide
example : (runOps wG [.sync true, .absorb 500000500]).map
    (fun w => (w.payout 1, (withdraw w 5 1 1).isNone)) = some (0, true) := by decide
-- ZeroKeyW / sv5_admin_ops_refused / sv5_zero_key_step / sv5_zero_key_trace /
-- sv5_no_key_blocks_exit: a zero-key invariant world in which ops still succeed
example : ZeroKeyW wZ ∧ WInv wZ ∧ (step wZ (.deposit 7 1000000 0)).isSome = true ∧
    (step wZ (.withdraw 5 1000 1)).isSome = true ∧ (step wZ (.sync true)).isSome = true :=
  ⟨wZ_zero, wb_inv _ _ _ _, by decide, by decide, by decide⟩
-- zero_key_absorbing (ZeroKey satisfiable); burned_unbound_residual_key (via D2b's witness)
example : ZeroKey id 9 ⟨0, 0, 0, 9⟩ := ⟨rfl, rfl, rfl, rfl⟩
-- authStep_assetAdmin / burn_step / direct_burn_disables_topup: see rv_direct_burn_disables_topup.

end Percolator.StakeVaultV5
