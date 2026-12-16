/- CI (FeedRelay fix rounds 4 and 5): the relay root and launcher v9 `FeedRegistry` apply ONE source-identity rule.
   Three kinds of check, none of them a search of the source text (council lean-feedrelay-r5 #5: a commented-out guard, a guard behind
   `if false` and a removed call all passed the old text check):
   1. KERNEL: the 176 B entry layout, the Chainlink / Switchboard controller offsets, the drift check `ctlState` (definitionally equal) and
      the relay's accepted source types (Pyth push feeds only), as theorems.
   2. ELABORATED TERMS (`liveConsts`): every guard the rule needs is a LIVE call in the compiled definition of the function that must make it
      (`SolanaM.require` guard + its error constant, `checkSourceIdentity` in Push / Crank / InitRelay, `legState` in the launcher's three
      call sites, ...). A comment, a deleted line, a guard behind a branch whose condition evaluates to a constant (`if false`, `cond false`,
      `if 1 == 2`) or a call whose result is dropped leaves the constant out of the live set, and the check fails.
   3. EXECUTION (`ci/check-identity-native.lean`, same directory): the relay's four handlers run natively on crafted inputs and refuse
      a Chainlink / Switchboard source with `notPinnable` at every site.
   The Pyth registration code and the push-PDA derivation are still compared as text by `check-identity-rule.sh` after normalising error
   codes (the launcher and the relay copy the same code on purpose); that part is only as strong as a text diff.
   Fix round 6 (council lean-feedrelay-r6 LOW, #5): the relay's accepted-type predicate is EVALUATED on all 256 type bytes (a `FEED_CUSTOM`
   mutant passed the old check), and the consumer LongTailVault v4 `checkRelayOracle` must make the version and accepted-type checks live.
   Run: `lake env lean ci/check-identity-rule.lean` (any failure exits 1). `IDENTITY_NS` / `IDENTITY_LNS` / `IDENTITY_TNS` select the relay /
   launcher / LTV namespaces (default `Companions.FeedRelay` / `Companions.Launcher`); `ci/check-identity-mutants.sh` runs it on mutants of both. -/
import Lean
import Companions.FeedRelay
import Companions.Launcher
import Companions.LongTailVault
namespace Companions.IdentityRuleSync
open Companions Percolator

theorem entry_layout_eq :
    FeedRelay.EntOff.size = Launcher.EntOff.size ∧ FeedRelay.EntOff.feedAccount = Launcher.EntOff.feedAccount ∧
    FeedRelay.EntOff.feedOwner = Launcher.EntOff.feedOwner ∧ FeedRelay.EntOff.feedId = Launcher.EntOff.feedId ∧
    FeedRelay.EntOff.ctl1 = Launcher.EntOff.ctl1 ∧ FeedRelay.EntOff.ctl2 = Launcher.EntOff.ctl2 ∧
    FeedRelay.EntOff.feedType = Launcher.EntOff.feedType ∧ FeedRelay.EntOff.status = Launcher.EntOff.status ∧
    FeedRelay.EntOff.shard = Launcher.EntOff.shard ∧ FeedRelay.EntOff.regSlot = Launcher.EntOff.regSlot := by
  decide
theorem controller_offsets_eq :
    FeedRelay.CL_OWNER = Launcher.CL_OWNER ∧ FeedRelay.CL_WRITER = Launcher.CL_WRITER ∧
    FeedRelay.SB_AUTHORITY = Launcher.SB_AUTHORITY ∧ FeedRelay.SB_FEEDHASH = Launcher.SB_FEEDHASH := by
  decide
theorem ctlState_eq : FeedRelay.ctlState = Launcher.ctlState := rfl
/-- The relay registers and serves exactly the type launcher v9 accepts (`RegisterFeed`, `checkOracleLeg`, `checkRelayOracle` require
    `FEED_PYTH_V2`; the live guards are checked below). -/
theorem accepted_types_eq_pyth (t : UInt8) : FeedRelay.relayAcceptsType t = true ↔ t = OracleAdapter.FEED_PYTH_V2 :=
  FeedRelay.relayAcceptsType_iff t
end Companions.IdentityRuleSync
#print axioms Companions.IdentityRuleSync.entry_layout_eq
#print axioms Companions.IdentityRuleSync.controller_offsets_eq
#print axioms Companions.IdentityRuleSync.ctlState_eq
#print axioms Companions.IdentityRuleSync.accepted_types_eq_pyth

open Lean Meta Elab

/-- Is the closed condition `c` (with instance `inst`) a constant? `some b` when it evaluates to `b`. -/
def evalCond (c inst : Expr) : MetaM (Option Bool) := do
  if c.hasLooseBVars || c.hasFVar || c.hasMVar then return none
  try
    let r ← whnfD (mkApp2 (mkConst ``Decidable.decide) c inst)
    if r.isConstOf ``Bool.true then return some true
    else if r.isConstOf ``Bool.false then return some false
    else return none
  catch _ => return none

/-- Constants that occur in LIVE positions of `e`: the dead branch of an `ite` / `dite` / `cond` whose closed condition evaluates to a
    constant is skipped. -/
partial def liveConsts (e : Expr) (acc : NameSet := {}) : MetaM NameSet := do
  match e with
  | .const n _ => return acc.insert n
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isConstOf ``ite && args.size ≥ 5 then
      match ← evalCond args[1]! args[2]! with
      | some true  => liveConsts args[3]! acc
      | some false => liveConsts args[4]! acc
      | none => args.foldlM (fun a x => liveConsts x a) acc
    else if f.isConstOf ``dite && args.size ≥ 5 then
      match ← evalCond args[1]! args[2]! with
      | some true  => liveConsts args[3]! acc
      | some false => liveConsts args[4]! acc
      | none => args.foldlM (fun a x => liveConsts x a) acc
    else if f.isConstOf ``cond && args.size ≥ 4 then
      let b := args[1]!
      if b.isConstOf ``Bool.true then liveConsts args[2]! acc
      else if b.isConstOf ``Bool.false then liveConsts args[3]! acc
      else args.foldlM (fun a x => liveConsts x a) acc
    else
      args.foldlM (fun a x => liveConsts x a) (← liveConsts f acc)
  | .lam _ _ b _ => liveConsts b acc
  | .forallE _ _ b _ => liveConsts b acc
  | .letE _ _ v b _ => do liveConsts b (← liveConsts v acc)
  | .mdata _ b => liveConsts b acc
  | .proj _ _ b => liveConsts b acc
  | _ => return acc

def liveOf (decl : Name) : MetaM NameSet := do
  let info ← getConstInfo decl
  match info.value? with
  | some v => liveConsts v
  | none => throwError "{decl} has no value"

/-- Every `need` constant is live in `decl`. -/
def requireLive (decl : Name) (need : List Name) : MetaM (List String) := do
  let live ← liveOf decl
  return need.filterMap fun n => if live.contains n then none else some s!"{decl}: `{n}` is not a live call (commented out, removed, dead branch or dropped)"

/-- No `forbid` constant is live in `decl` (the accepted-type predicate must not mention the other feed types). -/
def requireAbsent (decl : Name) (forbid : List Name) : MetaM (List String) := do
  let live ← liveOf decl
  return forbid.filterMap fun n => if live.contains n then some s!"{decl}: `{n}` is a live constant here (the accepted set must be Pyth push feeds only)" else none

/-- Fix round 6 (council lean-feedrelay-r6 LOW: a `FEED_CUSTOM` (type 0) mutant passed): EVALUATE the accepted-type predicate of `decl`
    on all 256 type bytes; it must be true exactly on `FEED_PYTH_V2` (1). Independent of how the predicate is written. -/
def requirePythOnly (decl : Name) : MetaM (List String) := do
  let mut bad : List String := []
  for t in List.range 256 do
    let e := mkApp (mkConst decl) (toExpr (UInt8.ofNat t))
    let accepts ← unsafe evalExpr Bool (mkConst ``Bool) e
    if accepts != (t == 1) then bad := bad ++ [s!"{decl}: accepts type {t} = {accepts} (want {t == 1}: Pyth push feeds only)"]
  return bad

def checkAll (rns lns tns : Name) : MetaM (List String) := do
  let r := fun (s : String) => rns ++ s.toName
  let tv := fun (s : String) => tns ++ s.toName
  let l := fun (s : String) => lns ++ s.toName
  let pyth := ``Percolator.OracleAdapter.FEED_PYTH_V2
  let mut bad : List String := []
  -- relay: the accepted-type guard at every site that creates, registers, reads or serves a source
  bad := bad ++ (← requireLive (r "handleRegisterSource") [r "relayAcceptsType", r "RErr.notPinnable", r "verifyPushPda", r "checkRoot"])
  bad := bad ++ (← requireLive (r "handleInitRelay") [r "relayAcceptsType", r "RErr.notPinnable", r "checkSourceIdentity", r "readSource", r "minFundDtOk"])
  bad := bad ++ (← requireLive (r "readSource") [r "relayAcceptsType", r "RErr.notPinnable"])
  bad := bad ++ (← requireLive (r "checkSourceIdentity") [r "relayAcceptsType", r "RErr.notPinnable", r "ctlState", r "checkRoot", r "RErr.sourceRetired", r "RErr.sourceDrift"])
  bad := bad ++ (← requireLive (r "handlePush") [r "checkCfg", r "readSource", r "checkSourceIdentity", r "relayAcceptsType", r "RErr.notPinnable"])
  bad := bad ++ (← requireLive (r "handleCrank") [r "checkCfg", r "readSource", r "checkSourceIdentity", r "relayAcceptsType", r "RErr.notPinnable",
    r "crankHoldsU", r "fundSplitU", r "pricePlanU", r "EVT_HOLD", r "smoothSource"])   -- fix round 7: a refusal is a HOLD (EVT_HOLD), not tooSoon
  -- fix round 9 (council r9 #1, #6): the hold-distance input `nearU` and the hold horizon `holdHznOf` are live in the crank
  bad := bad ++ (← requireLive (r "handleCrank") [r "nearU", r "holdHznOf", r "farTrackU"])
  -- fix round 8 (council r8 #1, #2): the hold decision is `crankHoldsU` (dt = 0 or the gate) and the price side is `pricePlanU` (reserve + target)
  bad := bad ++ (← requireLive (r "crankHoldsU") [r "gateRefusesU"])
  bad := bad ++ (← requireLive (r "pricePlanU") [r "reserveOfU", r "reserveTargetU"])
  -- relay: the accepted type set itself is the launcher's
  bad := bad ++ (← requireLive (r "relayAcceptsType") [pyth])
  bad := bad ++ (← requireAbsent (r "relayAcceptsType") [``Percolator.OracleAdapter.FEED_CHAINLINK, ``Percolator.OracleAdapter.FEED_SWITCHBOARD,
    ``Percolator.OracleAdapter.FEED_CUSTOM])
  bad := bad ++ (← requirePythOnly (r "relayAcceptsType"))
  -- consumer: LongTailVault v4 (council lean-feedrelay-r6 #5 / G3) requires the relay's current cfg version and its accepted type set
  bad := bad ++ (← requireLive (tv "checkRelayOracle") [r "relayAcceptsType", r "RELAY_VERSION", tv "LErr.badRelayVer", tv "LErr.badSource"])
  bad := bad ++ (← requireAbsent (tv "checkRelayOracle") [``Percolator.OracleAdapter.FEED_SWITCHBOARD,
    ``Percolator.OracleAdapter.FEED_CHAINLINK, ``Percolator.OracleAdapter.FEED_CUSTOM])
  -- launcher: Pyth-only at registration and at both activation checks; the live-entry check on every leg and on the relay source
  bad := bad ++ (← requireLive (l "handleRegisterFeed") [pyth, l "LErr.notPinnable", l "verifyPushPda"])
  bad := bad ++ (← requireLive (l "checkOracleLeg") [pyth, l "LErr.notPinnable", l "legState", l "LErr.feedNotRegistered"])
  bad := bad ++ (← requireLive (l "checkRelayOracle") [pyth, l "LErr.notPinnable", l "legState", l "LErr.feedNotRegistered", r "RELAY_VERSION"])   -- launcher r10: Activate checks the relay cfg version
  bad := bad ++ (← requireLive (l "handleUnverify") [l "legState"])
  bad := bad ++ (← requireLive (l "legState") [l "ctlState"])
  return bad

run_cmd Lean.Elab.Command.liftTermElabM do
  let rns := (← IO.getEnv "IDENTITY_NS").getD "Companions.FeedRelay" |>.toName
  let lns := (← IO.getEnv "IDENTITY_LNS").getD "Companions.Launcher" |>.toName
  let tns := (← IO.getEnv "IDENTITY_TNS").getD "Companions.LongTailVault" |>.toName
  let bad ← checkAll rns lns tns
  if bad.isEmpty then
    logInfo m!"identity rule term checks OK: every guard is a live call in {rns}, {lns} and {tns}"
  else
    for b in bad do logError b
