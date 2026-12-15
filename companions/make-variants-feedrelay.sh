#!/bin/bash
# Test-only mutants of Companions/FeedRelay.lean for fail-first (RED) evidence; never deployed outside a local simnet:
#   stub      = before mode 1 existed (op 3 -> invalidInstruction): every FR-* row must go RED
#   nohaltpush= Push ignores the halt bit (R1 broken): H3 must go RED
#   nohaltcrank = Crank ignores the halt bit: FR-H1 must go RED
#   flipsign  = relayRateU64 pays the wrong side (F2 broken): FR-S1/S2/B1 sign rows must go RED
#   nocap     = fundE6 := raw (no min with Core's fundCap, F1 broken): FR-C2 must go RED (Core 104)
#   emptyfund = sends fundE6 = 1 on an empty market (F3 broken): every Z1 row must go RED (Core 104)
# fix rounds for councils lean-feedrelay-r1 / r2 (each must go RED on the e2e rows named):
#   nocarry   = no carry at all (the reviewed 2ecefa40 behaviour): FR-K1.*, FR-CAD*, FR-K3, K0-carry-exact, FR-C2.*
#   nocapgate = the cap hold removed (a crank Core's cap cannot pay always lands): FR-CAD*, FR-K3
#   holdatmin = the cap hold ends at minFundDt (the reviewed 8eb83fd0 gate): FR-CAD1 (RISK-A, minFundDt 10), FR-CAD2/FR-K3 (minFundDt 1)
#   nofullcarry = whole units Core's cap cut are dropped (r2 kept < 1 unit): FR-C2.excess-carried / repaid
#   nonet     = an opposite-direction carry is dropped, not netted (the r2 behaviour): FR-K2.carry-direction
#   nonetdir  = the carry is added whatever its direction (wrong side pays): FR-K2.carry-direction
#   noinitbound = InitRelay does not bound minFundDt by maxStaleness/2: FR-I2.*
#   noinitmin = minFundDtOk accepts minFundDt 0: FR-I0
#   nomingate = the whole crank gate removed: FR-U1.too-soon, FR-F1.early-heartbeat-refused, FR-CAD*, FR-K3
#   nodeadband = deadband ignored in the rate: FR-D1, every M1-size-exact row with a deadband
#   nodecay   = premium charged undecayed: FR-L1.M1-size-exact
# fix round 3 (councils lean-feedrelay-r3 + lean-ltv-r3 veto #2), each must go RED on the rows named:
#   noidinit  = InitRelay does not check the source against the root: ID2.pyth-keypair-relay-refused, ID3.sb-unregistered-refused
#   noiduse   = Push / Crank do not re-check the root entry: ID3.sb-*-drift, ID4.chainlink-*-drift, ID5.push-after-retire, ID6, ID7.*
#   noctl     = controller drift ignored: ID3.sb-authority-drift / feedhash-drift, ID4.chainlink-writer-drift / owner-drift
#   noretire  = retired entries still accepted: ID5.push-after-retire, ID7.mode1-crank-after-retire / core-untouched
#   nopushpda = RegisterSource accepts a Pyth account that is not the push-oracle PDA: ID2.pyth-keypair-not-registrable
#   noupgauth = InitRoot by anyone: ID0.init-root-not-upgrade-authority (and the real InitRoot then fails: ID0.init-root, every ID row)
#   noregistrar = RegisterSource by anyone: ID1.register-not-registrar
#   noownertype = the per-type owner pin removed: ID3.sb-wrong-owner-type
#   nodup     = a source can be registered twice (a retired one revived): ID5.re-register-refused
#   norootmagic = any program-owned account of root size is THE root: ID6.fake-root-refused (976, want 975)
#   holdhalf  = hold window back to maxStaleness/2 (the reviewed e7b17f4c): FR-B0.*
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
s=open('Companions/FeedRelay.lean').read()
def mk(name, subs):
    t=s.replace('namespace Companions.FeedRelay','namespace Companions.Variants.FR'+name).replace('end Companions.FeedRelay','end Companions.Variants.FR'+name)
    for old,new,count in subs:
        assert t.count(old)>=1, (name, old)
        t=t.replace(old,new,count)
    open('Companions/Variants/FR%s.lean'%name,'w').write(t)
mk('Stub',[("  else if op == 3 then handleCrank input\n","  -- (stub: Crank not implemented)\n",1)])
mk('NoHaltPush',[("  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted\n  requireKeyEq (AccountView.keyPtr feed)","  requireKeyEq (AccountView.keyPtr feed)",1)])
mk('NoHaltCrank',[("  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted   -- R1 for the oracleAuth class\n","",1)])
mk('FlipSign',[("    return (0, if r < cap then r else cap)\n  else if base >= mag then\n    let r := base - mag\n    return (0, if r < cap then r else cap)\n  else\n    let r := mag - base\n    return (1, if r < cap then r else cap)","    return (1, if r < cap then r else cap)\n  else if base >= mag then\n    let r := base - mag\n    return (1, if r < cap then r else cap)\n  else\n    let r := mag - base\n    return (0, if r < cap then r else cap)",1)])
mk('NoCap',[("  let fundE6 := if oW < fundCap then oW else fundCap\n","  let fundE6 := oW\n",1)])
mk('EmptyFund',[("  let fundE6 := if oW < fundCap then oW else fundCap\n","  let fundE6 := if isEmpty then 1 else (if oW < fundCap then oW else fundCap)\n",1)])
mk('NoCarry',[("  let carryIn := if active then carryRaw else 0\n","  let carryIn : UInt64 := 0\n",1),
              ("  let carryOut := if active then keepW * FUND_DEN + oF else 0\n","  let carryOut : UInt64 := 0\n",1)])
mk('NoCapGate',[("  let capHeld := dt < holdDt && remBudget > 0 && pCap <= remBudget && pCap < need && capHold > 0\n","  let capHeld := false\n",1)])
mk('HoldAtMin',[("  let capHeld := dt < holdDt && remBudget > 0","  let capHeld := dt < minDt && remBudget > 0",1)])
mk('NoFullCarry',[("  let keepW := if restW < carryMaxW then restW else carryMaxW\n","  let keepW : UInt64 := 0\n",1)])
mk('NoNet',[("  let carryIn := if active then carryRaw else 0\n","  let cDirM ← loadU8 cData CfgOff.carrySign\n  let carryIn := if active && cDirM == rSign then carryRaw else 0\n",1)])
mk('NoNetDir',[("  if cDir == aDir then\n    let tot := cF + aF","  if true then\n    let tot := cF + aF",1)])
mk('NoInitBound',[("    SolanaM.require (minFundDtOk minFundDt (← loadU64 mData MktOff.maxStaleness)) RErr.badParams\n","",1)])
mk('NoInitMin',[("minFundDt >= 1 && minFundDt <= (maxStal >>> 1)","minFundDt <= (maxStal >>> 1)",1)])
mk('NoMinGate',[("  SolanaM.require (!((dt < minDt && np == oldP) || capHeld)) RErr.tooSoon\n","",1)])
mk('NoDeadband',[("  let dead    := (fundingCfg >>> 16) &&& 0xFFFF\n","  let dead : UInt64 := 0\n",1)])
mk('NoDecay',[("  let premAvg ← avgPremU64 premAbs dt ((fundingCfg >>> 48) &&& 0xFFFF)\n","  let premAvg := premAbs\n",1)])
mk('NoIdInit',[("  checkSourceIdentity cData source root progId\n  storeU8  cData CfgOff.version RELAY_VERSION","  storeU8  cData CfgOff.version RELAY_VERSION",1)])
mk('NoIdUse',[("  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry\n","",2)])
mk('NoCtl',[("  SolanaM.require ((← ctlState source st e) == 0) RErr.sourceDrift\n","",1)])
mk('NoRetire',[("  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.sourceRetired\n","",1)])
mk('NoPushPda',[("    verifyPushPda shard fid (← loadU8 ix.ptr 4) (g + RootOff.pythPushProg) (AccountView.keyPtr feed)\n","",1)])
mk('NoUpgAuth',[("  requireUpgradeAuthority progAcc pdata auth progId\n","",1)])
mk('NoRegistrar',[("  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar\n  let count","  let count",1)])
mk('NoOwnerType',[("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) (g + ownerOff)) RErr.badRoot\n","",1)])
mk('NoDup',[("  rootDupLoop g (AccountView.keyPtr feed) count 0\n","",1)])
mk('NoRootMagic',[("  SolanaM.require ((← loadU32 g RootOff.magic) == MAGIC_FRRT) RErr.badRoot\n  return g","  return g",1)])
mk('HoldHalf',[("  let holdDt := holdDtOf (← loadU64 mData MktOff.maxStaleness)\n","  let holdDt := (← loadU64 mData MktOff.maxStaleness) >>> 1\n",1)])
PY
for v in ${@:-Stub NoHaltPush NoHaltCrank FlipSign NoCap EmptyFund NoCarry NoCapGate HoldAtMin NoFullCarry NoNet NoNetDir NoInitBound NoInitMin NoMinGate NoDeadband NoDecay NoIdInit NoIdUse NoCtl NoRetire NoPushPda NoUpgAuth NoRegistrar NoOwnerType NoDup NoRootMagic HoldHalf}; do
  lake build Companions.Variants.FR$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.FR$v Companions.Variants.FR$v.entrypoint -o build/feedrelay_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/feedrelay_*.so
