#!/bin/bash
# Test-only mutants of Companions/FeedRelay.lean for fail-first (RED) evidence; never deployed outside a local simnet:
#   stub      = before mode 1 existed (op 3 -> invalidInstruction): every FR-* row must go RED
#   nohaltpush= Push ignores the halt bit (R1 broken): H3 must go RED
#   nohaltcrank = Crank ignores the halt bit: FR-H1 must go RED
#   flipsign  = relayRateU64 pays the wrong side (F2 broken): FR-S1/S2/B1 sign rows must go RED
#   nocap     = fundE6 := raw (no min with Core's fundCap, F1 broken): FR-C2 must go RED (Core 104)
#   nowhole   = no cut to whole K units per raw unit: a side reduced by a bankruptcy pays more than its cap (scenario harness limit_9_a_reduced_side_on_a_relay_market)
#   emptyfund = sends fundK = 1 on an empty market (F3 broken): every Z1 row must go RED (Core 104)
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
# Every mutant source (fix round 10, council r10 #3, stated): besides its one named change, `mk` renames the namespace to
#   Companions.Variants.FR<Name> and replaces the proofs of the 7 runtime-equals-model link lemmas with `sorry`: L1 gateRefusesU_eq,
#   L2 fundSplitU_eq, L5 pricePlanU_eq, L6 crankHoldsU_eq, L8 nearU_eq, L9 holdHznOf_eq, L10 farTrackU_eq (they are about the REAL
#   gate / split / plan / hold / horizon, which a mutant changes on purpose). acceptall / acceptcustom also replace the proof of
#   relayAcceptsType_iff. No other line differs from Companions/FeedRelay.lean; the sorry is in theorems only, so the ELF is not affected.
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
s=open('Companions/FeedRelay.lean').read()
def mk(name, subs):
    t=s.replace('namespace Companions.FeedRelay','namespace Companions.Variants.FR'+name).replace('end Companions.FeedRelay','end Companions.Variants.FR'+name)
    for old,new,count in subs:
        assert t.count(old)>=1, (name, old)
        t=t.replace(old,new,count)
    # the link theorems L1 / L2 (gateRefusesU_eq, fundSplitU_eq) are about the real gate / split; a mutant changes them on purpose
    for a_,b_ in ((":= by\n  unfold gateRefusesU gateRefuses","\n\n/-- The funding split of one crank"),(":= by\n  have hD : FUND_DEN.toNat = 7200000","\n\n/-- The price target of one crank with the funding reserve")):
        i_=t.find(a_); j_=t.find(b_,i_)
        assert i_>0 and j_>i_,(name,a_)
        t=t[:i_]+":= sorry"+t[j_:]
    # fix round 8: the link lemmas L5 / L6 (pricePlanU_eq, crankHoldsU_eq) are about the real plan / hold decision too (each proof ends at a blank line)
    for a_ in (":= by\n  unfold pricePlanU pricePlan\n",":= by\n  unfold crankHoldsU crankHolds\n",":= by\n  unfold nearU distNat\n"):
        i_=t.find(a_); j_=t.find("\n\n",i_)
        assert i_>0 and j_>i_,(name,a_)
        t=t[:i_]+":= sorry"+t[j_:]
    # fix round 9b: L10 farTrackU_eq is about the real far tracking hold
    i_=t.find("theorem farTrackU_eq"); i_=t.find(":= by\n",i_); j_=t.find("\n\n",i_)
    assert i_>0 and j_>i_,(name,"farTrackU_eq")
    t=t[:i_]+":= sorry"+t[j_:]
    # fix round 9: L9 holdHznOf_eq is about the real horizon (its proof ends before the "THE relay root" docstring)
    i_=t.find("theorem holdHznOf_eq"); i_=t.find(":= by\n",i_); j_=t.find("\n\n",i_)
    assert i_>0 and j_>i_,(name,"holdHznOf_eq")
    t=t[:i_]+":= sorry"+t[j_:]
    open('Companions/Variants/FR%s.lean'%name,'w').write(t)
mk('Stub',[("  else if op == 3 then handleCrank input\n","  -- (stub: Crank not implemented)\n",1)])
mk('NoHaltPush',[("  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted\n  requireKeyEq (AccountView.keyPtr feed)","  requireKeyEq (AccountView.keyPtr feed)",1)])
mk('NoHaltCrank',[("  SolanaM.require ((← loadU8 cData CfgOff.halt) == 0) RErr.halted   -- PH1 for the oracleAuth class\n","",1)])
mk('FlipSign',[("    return (0, if r < cap then r else cap)\n  else if base >= mag then\n    let r := base - mag\n    return (0, if r < cap then r else cap)\n  else\n    let r := mag - base\n    return (1, if r < cap then r else cap)","    return (1, if r < cap then r else cap)\n  else if base >= mag then\n    let r := base - mag\n    return (1, if r < cap then r else cap)\n  else\n    let r := mag - base\n    return (0, if r < cap then r else cap)",1)])
mk('NoCap',[("  let fundE6 := if oW < fundCap then oW else fundCap\n  let restW","  let fundE6 := oW\n  let restW",1)])
mk('EmptyFund',[("let (fundK, _, carryStore) := fundSplitU nW nF whole carryMaxW\n","let (fundKa, _, carryStore) := fundSplitU nW nF whole carryMaxW\n  let fundK := if isEmpty then 1 else fundKa\n",1)])
mk('NoWhole',[("  let whole ← OracleAdapter.wholeFunding oDir (if oW < fundCap then oW else fundCap) oiL oiS rL rS; let","  let whole := (if oW < fundCap then oW else fundCap); let",1)])
mk('NoCarry',[("  let carryIn := if active then carryRaw else 0\n","  let carryIn : UInt64 := 0\n",1),
              ("  let carryOut := if active then carryStore else 0\n","  let carryOut : UInt64 := 0\n",1)])
mk('NoCapGate',[("  (dt < holdDt && !trackLim && fits && pCap < HOLD_UNITS && capHold > 0 &&\n    ((remBudget > 0 && pCap <= remBudget && pCap < need) || (fundE6 == 0 && owesW))) ||\n","  false ||\n",1)])
mk('HoldAtMin',[("  (dt < holdDt && !trackLim && fits","  (dt < minFundDt && !trackLim && fits",1)])
mk('NoFullCarry',[("  let keepW := if restW < carryMaxW then restW else carryMaxW\n  (fundE6","  let keepW : UInt64 := 0\n  (fundE6",1)])
mk('NoNet',[("  let carryIn := if active then carryRaw else 0\n","  let cDirM ← loadU8 cData CfgOff.carrySign\n  let carryIn := if active && cDirM == rSign then carryRaw else 0\n",1)])
mk('NoNetDir',[("  if cDir == aDir then\n    let tot := cF + aF","  if true then\n    let tot := cF + aF",1)])
mk('NoInitBound',[("    SolanaM.require (minFundDtOk minFundDt (← loadU64 mData MktOff.maxStaleness)) RErr.badParams\n","",1)])
mk('NoInitMin',[("minFundDt >= 1 && minFundDt <= (maxStal >>> 1)","minFundDt <= (maxStal >>> 1)",1)])
mk('NoMinGate',[("  if crankHoldsU dt minDt holdDt near (np == oldP) (halved && !isEmpty)","  if false && crankHoldsU dt minDt holdDt near (np == oldP) (halved && !isEmpty)",1)])
mk('NoDeadband',[("  let dead    := (fundingCfg >>> 16) &&& 0xFFFF\n","  let dead : UInt64 := 0\n",1)])
mk('NoDecay',[("  let premAvg ← avgPremU64 premAbs dt ((fundingCfg >>> 48) &&& 0xFFFF)\n","  let premAvg := premAbs\n",1)])
mk('NoIdInit',[("  checkSourceIdentity cData source root progId\n  storeU8  cData CfgOff.version RELAY_VERSION","  storeU8  cData CfgOff.version RELAY_VERSION",1)])
mk('NoIdUse',[("  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry\n","",2)])
# (noctl, round 3: removed in round 4. With Pyth the only registrable type, the parser's own owner / key / feed-id pins in readSource refuse a re-owned
#  or re-formatted source before ctlState runs, so the mutant is behaviourally equivalent; ctlState stays as defence in depth and equal to the launcher's.)
mk('NoRetire',[("  SolanaM.require ((← loadU8 e EntOff.status) == 1) RErr.sourceRetired\n","",1)])
mk('NoPushPda',[("    verifyPushPda shard fid (← loadU8 ix.ptr 4) (g + RootOff.pythPushProg) (AccountView.keyPtr feed)\n","",1)])
mk('NoUpgAuth',[("  requireUpgradeAuthority progAcc pdata auth progId\n","",1)])
mk('NoRegistrar',[("  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar\n  let count","  let count",1)])
mk('NoOwnerType',[("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) (g + ownerOff)) RErr.badRoot\n","",1)])
mk('NoDup',[("  rootDupLoop g (AccountView.keyPtr feed) count 0\n","",1)])
mk('NoRootMagic',[("  SolanaM.require ((← loadU32 g RootOff.magic) == MAGIC_FRRT) RErr.badRoot\n  return g","  return g",1)])
mk('HoldHalf',[("  let holdDt := holdHznOf (← loadU64 mData MktOff.maxStaleness)\n","  let holdDt := (← loadU64 mData MktOff.maxStaleness) >>> 1\n",1)])   # fix round 9: the site is holdHznOf
# fix round 4 (council lean-feedrelay-r4), each must go RED on the rows named:
#   nohalfhold  = the halved dt = 1 term removed from the gate (the reviewed 567306a9 behaviour): FR-HC1.*, FR-HC2.*
#   halfzeroonly = only the council's literal case (halved, remBudget = 0) is refused, not remBudget < pCap: FR-HC2.* (sibling)
#   nopythonlyreg = RegisterSource accepts Chainlink / Switchboard again: ID3.sb-not-registrable, ID4.chainlink-not-registrable
#   nopythonlyinit = InitRelay does not refuse Chainlink / Switchboard (stopped later by the root entry, 976 not 981): ID3.sb-relay-refused, ID4.chainlink-relay-refused
#     (since fix round 5 behaviourally EQUIVALENT in e2e: `readSource`, called right after, carries the same guard, so InitRelay still refuses with 981; killed by
#      ci/check-identity-mutants.sh (term check: `relayAcceptsType` is no longer a live call in handleInitRelay; native check))
#   acceptall   = relayAcceptsType true for every type (both sites): all ID3 / ID4 refusal rows
mk('NoHalfHold',[("  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need || trackLim))\n","  (halved && dt < holdDt && trackLim)\n",1)])
mk('HalfZeroOnly',[("  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need || trackLim))\n","  (halved && dt < holdDt && ((remBudget == 0 && need > 0) || trackLim))\n",1)])
mk('NoPythOnlyReg',[("  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n","",1)])
mk('NoPythOnlyInit',[("  SolanaM.require (relayAcceptsType sourceType) RErr.notPinnable\n","",1)])
mk('AcceptAll',[("def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2\n","def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2 || t == OracleAdapter.FEED_CHAINLINK || t == OracleAdapter.FEED_SWITCHBOARD\n",1),
                ("  simp [relayAcceptsType]\n","  sorry\n",1)])
# fix round 5 (council lean-feedrelay-r5), each must go RED on the rows named:
#   noreserve   = no funding reserve in the price step (the reviewed 847c3a8d behaviour): FR-RSV*, FR-LONG*
#   reserveowed = reserve = owed whole units, not min(pCap, owed, maxAllowed/2): FR-RB3 (fix8: carried units > Core's cap, reserve must be the cap)
#   nohalfcap   = reserve not capped at maxAllowed/2 (a funding cap above the move budget freezes the mark): RSV3.mark-keeps-moving (fix8: source ½ clamp + 1 atom, inside clamp + lc)
#   reservenothalved = no reserve at dt = 1 (the half clamp): FR-RSV2. RETIRED in fix round 7 (EQUIVALENT): the halved-tracking hold (G10) lands a
#                 dt = 1 crank only with the source inside the reserved half-clamp room, where the reserve's pull-back of the target is a no-op
#   noversion3  = RELAY_VERSION stays 2 (an r3-era cfg is accepted): VER1
#   nomaxmove   = InitRelay accepts maxMoveBps < 2: MM1
#   notypeguards = Push / Crank / readSource / checkSourceIdentity accept any cfg type (only creation was Pyth-only): PY1, PY2
# identity-rule mutants (ci/check-identity-mutants.sh: the term check and the native check must FAIL on each):
#   idcommentreg (guard commented out), iddeadreg (guard behind `if false`), idnoguards (RegisterSource and InitRelay guards both removed),
#   idnocrankid (Crank without checkSourceIdentity), idnopushid (Push without it), idnodrift (checkSourceIdentity without ctlState)
mk('NoReserve',[("  let r0 := reserveOfU pCap oW maxAllowed\n","  let r0 : UInt64 := 0\n",1)])        # fix round 8: the site is pricePlanU
mk('ReserveOwed',[("  let r0 := reserveOfU pCap oW maxAllowed\n","  let r0 : UInt64 := oW\n",1)])
mk('NoHalfCap',[("  if r < h then r else h\n","  let _ := h\n  r\n",1),("  rw [h2, hs, h1]\n","  sorry\n",1)])
mk('ReserveNotHalved',[("  let target' := if isEmpty || reserve == 0 then target else","  let target' := if isEmpty || reserve == 0 || halved then target else",1)])
mk('NoVersion3',[("def RELAY_VERSION : UInt8 := 3 ","def RELAY_VERSION : UInt8 := 2 ",1)])
mk('NoMaxMove',[("    SolanaM.require ((← loadU64 mData MktOff.maxMoveBps) >= 2) RErr.badParams\n","",1)])
mk('NoTypeGuards',[("  SolanaM.require (relayAcceptsType (← loadU8 cData CfgOff.sourceType)) RErr.notPinnable\n","",2),
                   ("  SolanaM.require (relayAcceptsType st) RErr.notPinnable\n  let pin","  let pin",1),
                   ("  SolanaM.require (relayAcceptsType st) RErr.notPinnable\n  SolanaM.require ((← loadU8 e EntOff.feedType) == st)","  SolanaM.require ((← loadU8 e EntOff.feedType) == st)",1)])
# fix round 6 (council lean-feedrelay-r6), each must go RED on the long-run rows named (TEST=feedrelay-longrun-e2e.ts):
#   notracklim  = the hold ignores the source's distance (the r6 freeze): T1 / T2 / L1 / L3-L5 .tracking-bound, .no-hold-outside-band
#   nofits      = the hold ignores whether the next slot fits (r6 #2): FT1 .loss-per-landing / .no-hold-outside-band
#   nok         = no 256-unit threshold (HOLD_UNITS = 2^64-1): K1 .no-hold-outside-band
#   nonoop      = a crank that moves nothing and pays nothing lands (r6 #4): L6 / L7 / L8 .no-noop-landing
mk('NoTrackLim',[("  (reserve, target', dist >= thr)","  (reserve, target', dist >= thr && false)",1)])   # fix round 8: the site is pricePlanU
mk('NoFits',[("  let fits := unitsCeil pNext <= (maxFull >>> 1)\n","  let fits := unitsCeil pNext <= (maxFull >>> 1) || true\n",1)])
mk('NoK',[("def HOLD_UNITS : UInt64 := 256","def HOLD_UNITS : UInt64 := 0xFFFFFFFFFFFFFFFF",1)])
mk('NoNoop',[("  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||\n","  false ||\n",1)])
#   acceptcustom = relayAcceptsType also accepts FEED_CUSTOM (type 0) (council r6 LOW: the old identity check missed it): identity term
#                  check (evaluated on all 256 types) and native Push / Crank type-0 cases
mk('AcceptCustom',[("def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2\n","def relayAcceptsType (t : UInt8) : Bool := t == OracleAdapter.FEED_PYTH_V2 || t == 0\n",1),
                ("  simp [relayAcceptsType]\n","  sorry\n",1)])
# fix round 7 (council lean-feedrelay-r7), each must go RED on the rows named (main = feedrelay-e2e.ts, long = feedrelay-longrun-e2e.ts):
#   refusefails = a hold FAILS the transaction again (tooSoon 971), so the EWMA it stored is reverted (the r7 veto): main FR-U1 / FR-F1 / FR-HOLD1 held rows,
#                 long E* .ewma-advances (the EWMA advances only on landings)
#   nohalvedtrk = the round-7 halved-tracking hold removed (G10): main FR-HT1 / FR-EW1 .halved-tracking-held
#   noslottag   = the EWMA blends on every crank, not once per slot: main FR-EW2.once-per-slot
#   halvedempty = an empty market's dt = 1 crank is treated as halved: main FR-HT0.empty-snaps-at-dt1
#   noopnocap   = the no-op hold without capHold > 0 (the r7 gate): main FR-B2.cap0-noop-lands
#   noopnoowes  = the no-op hold without `owes`: main FR-F1.flat-source-kept-alive (nothing owed, flat heartbeat held until holdSlots)
#   noopnofe0   = the no-op hold without `fundE6 == 0` (a paying flat crank held): main FR-CAD2 / FR-K1
#   noopnopu    = the no-op hold without `priceUnchanged` (a price-moving crank paying 0 held): main FR-NO3.moving-zero-pay-crank-lands (fix9: the
#                 r9 near rule keeps its extra holds inside H, so the long-run bound rows no longer see it)
#   noh2        = the zero-pay hold H2 removed: long R1 .zero-pay-landings
#   noroom      = trackLim measured against maxAllowed instead of the reserved room: long .tracking-bound / .no-hold-outside-band
#   dtnext0     = `fits` checked at dt instead of dt + 1: long FT2 .loss-per-landing
mk('RefuseFails',[("    log64 EVT_HOLD target dt need fundK\n    return\n","    SolanaM.require false RErr.tooSoon\n",1)])
mk('NoHalvedTrk',[("  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need || trackLim))\n","  (halved && dt < holdDt && ((if pCap < remBudget then pCap else remBudget) < need))\n",1)])
mk('NoSlotTag',[("  if prevEwma > 0 && (← loadU32 cData CfgOff.ewmaTag) == tag then return prevEwma\n","",1)])
mk('HalvedEmpty',[("(np == oldP) (halved && !isEmpty) trackLim","(np == oldP) halved trackLim",1)])
mk('NoopNoCap',[("  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||\n","  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes) ||\n",1)])
mk('NoopNoOwes',[("  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||\n","  (dt < holdDt && priceUnchanged && fundE6 == 0 && capHold > 0) ||\n",1)])
mk('NoopNoFe0',[("  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||\n","  (dt < holdDt && priceUnchanged && owes && capHold > 0) ||\n",1)])
mk('NoopNoPu',[("  (dt < holdDt && priceUnchanged && fundE6 == 0 && owes && capHold > 0) ||\n","  (dt < holdDt && fundE6 == 0 && owes && capHold > 0) ||\n",1)])
mk('NoH2',[("    ((remBudget > 0 && pCap <= remBudget && pCap < need) || (fundE6 == 0 && owesW))) ||\n","    ((remBudget > 0 && pCap <= remBudget && pCap < need))) ||\n",1)])
mk('NoRoom',[("  let thr := if halved then room else (if holdCap < room then holdCap else room)\n","  let thr := if halved then maxAllowed else (if holdCap < maxAllowed then holdCap else maxAllowed)\n",1)])   # fix round 8: the site is pricePlanU
mk('DtNext0',[("  let dtNext := if dtCap < SLOTS_PER_8H * 10 then dtCap + 1 else dtCap\n","  let dtNext := dtCap\n",1)])
mk('IdCommentReg',[("  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n","  -- SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n",1)])
mk('IdDeadReg',[("  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n","  if false then SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n",1)])
mk('IdNoGuards',[("  SolanaM.require (relayAcceptsType ftype) RErr.notPinnable\n","",1),("  SolanaM.require (relayAcceptsType sourceType) RErr.notPinnable\n","",1)])
mk('IdNoCrankId',[("  let (rawP, c) ← readSource cData source false curSlot curTs\n  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry\n  SolanaM.require (rawP > 0) RErr.badSource\n  SolanaM.require (c <= (← mulDiv64 rawP","  let (rawP, c) ← readSource cData source false curSlot curTs\n  SolanaM.require (rawP > 0) RErr.badSource\n  SolanaM.require (c <= (← mulDiv64 rawP",1)])
mk('IdNoPushId',[("  let (p, c) ← readSource cData source false curSlot curTs\n  checkSourceIdentity cData source root progId   -- v2: still a live, unchanged root entry\n","  let (p, c) ← readSource cData source false curSlot curTs\n",1)])
# fix round 8 (council lean-feedrelay-r8), each must go RED on the rows named (main = feedrelay-e2e.ts, long = feedrelay-longrun-e2e.ts):
#   dt0       = no hold at dt = 0 (the r8 a46d0c9f behaviour: a same-slot crank calls Core, 126 fails a bundled tx): main FR-SS1 / FR-SS2, atk ATK-SS1 / ATK-SS2
#   rsvbeyond = the reserve min(pCap, owed, clamp/2) on every landing (no lag budget, the r8 behaviour): main FR-RB1 / FR-RB2, long G4L .tracking-bound
#   nocut     = no reserve beyond clamp + lc, but uncut inside it: main FR-RB2.reserve-cut-to-lag-budget
#   nodistcap = the full-clamp hold threshold without the 5 bp cap (thr = room). EQUIVALENT since fix round 9 (fix10 theorem
#               FeedRelayVerify.nodistcap_equiv: a hold needs `near`, and off a halved slot near is dist < holdCap, where min(holdCap, room)
#               <= dist iff room <= dist); its fix9 / fix10 RED rows came from missed slots (timing), so it is kept as a control, not a kill
#   nolagcap  = the lag budget without the 5 bp cap (lc = clamp/2): FR-RB4 (maxMove 20: reserve cut to 3 at clamp + 5 bp - 3; the long run never nears the cut at maxMove > 10)
#   (notracklim / noroom / noreserve / reserveowed / nomingate are repointed to pricePlanU / crankHoldsU; nofits / nok / dtnext0 / noop* sites unchanged, rebuilt on the r8 code)
mk('Dt0',[("  dt == 0 || (near && gateRefusesU dt minFundDt","  (near && gateRefusesU dt minFundDt",1)])
mk('RsvBeyond',[("  let reserve := if dist > maxAllowed + lagCap then 0 else (let b := maxAllowed + lagCap - dist; if r0 < b then r0 else b)\n","  let reserve := r0\n",1)])
mk('NoCut',[("  let reserve := if dist > maxAllowed + lagCap then 0 else (let b := maxAllowed + lagCap - dist; if r0 < b then r0 else b)\n","  let reserve := if dist > maxAllowed + lagCap then 0 else r0\n",1)])
mk('NoDistCap',[("  let thr := if halved then room else (if holdCap < room then holdCap else room)\n","  let thr := room\n",1)])
mk('NoLagCap',[("  let lagCap := if holdCap < half then holdCap else half\n","  let lagCap := half\n",1)])
mk('IdNoDrift',[("  SolanaM.require ((← ctlState source st e) == 0) RErr.sourceDrift\n","",1)])
# fix round 9 (council r9), each must go RED on the rows named:
#   nonear       = the hold-distance rule removed (near := true: the r9 gate): main FR-HD1.halved-far-source-lands; long-run FT10 / FT20 / FT45 /
#                  FR10 / FR45 no-far-hold + hold-dist-bound
#   nearle       = near is dist <= H (a hold at exactly H): main FR-HD2.halved-far-source-lands (the source exactly H away at dt = 1)
#   nofar        = the bounded far tracking hold removed (fix round 9b): main FR-HD3.halved-far-tracking-held; long-run V1F far-regime-bound
#   farnogain    = the far hold without its gain term (2 maxAllowed < maxFull): main FR-HD4 (maxMove 4)
#   farnocost    = the far hold without its cost term (maxAllowed < holdCap): main FR-HD5 (maxMove 13)
#   hznold       = the hold horizon back to holdDtOf = ms - max(1, ms/8) (the r9 hold): long-run HZ1.within-horizon; main FR-B0 / FR-B2 (holdSlots)
#   notactivefail = a crank on a non-ACTIVE market fails notActive 972 (the r9 ELF): main FR-NA1.winddown-crank-holds-bundle-closes
#   (nohalfhold / halfzeroonly: main FR-HH2.halved-landing-adds-no-whole-unit, a literal row at $2000 where only the halved term holds; stub / emptyfund: the named row
#   FR-NO1.Z1-empty-crank-lands (the first empty-market crank of the funding section); nocap: FR-RB1.crank-within-core-cap; nopythonlyinit: ID3.sb-relay-refused-before-params)
mk('NoNear',[("  let near := nearU oldP target holdCapP ||","  let near := true ||",1)])
mk('NoFar',[("  let near := nearU oldP target holdCapP || farTrackU (halved && !isEmpty) trackLim oldP target maxAllowed maxFull holdCapP\n","  let near := nearU oldP target holdCapP\n",1)])
mk('FarNoGain',[("  halved && trackLim && maxAllowed <= maxFull && maxAllowed < maxFull - maxAllowed && maxAllowed < holdCap &&","  halved && trackLim && maxAllowed <= maxFull && maxAllowed < holdCap &&",1)])
mk('FarNoCost',[("  halved && trackLim && maxAllowed <= maxFull && maxAllowed < maxFull - maxAllowed && maxAllowed < holdCap &&","  halved && trackLim && maxAllowed <= maxFull && maxAllowed < maxFull - maxAllowed &&",1)])
mk('NearLe',[("  (if target >= oldP then target - oldP else oldP - target) < holdCap\n","  (if target >= oldP then target - oldP else oldP - target) <= holdCap\n",1)])
mk('HznOld',[("  let holdDt := holdHznOf (← loadU64 mData MktOff.maxStaleness)\n","  let holdDt := holdDtOf (← loadU64 mData MktOff.maxStaleness)\n",1)])
mk('NotActiveFail',[("  if status != STATUS_ACTIVE then\n    log64 EVT_HOLD 0 0 0 status.toUInt64\n    return\n","  SolanaM.require (status == STATUS_ACTIVE) RErr.notActive\n",1)])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0   # GEN_ONLY=1: write Companions/Variants/FR*.lean only (no ELF builds)
[ $# -gt 0 ] || : > build/feedrelay-variant-hashes.txt   # a full build restarts the per-ELF hash list (GEN_ONLY keeps it)
for v in ${@:-Stub NoHaltPush NoHaltCrank FlipSign NoCap EmptyFund NoCarry NoCapGate HoldAtMin NoFullCarry NoNet NoNetDir NoInitBound NoInitMin NoMinGate NoDeadband NoDecay NoIdInit NoIdUse NoRetire NoPushPda NoUpgAuth NoRegistrar NoOwnerType NoDup NoRootMagic HoldHalf NoHalfHold HalfZeroOnly NoPythOnlyReg NoPythOnlyInit AcceptAll NoReserve ReserveOwed NoHalfCap NoVersion3 NoMaxMove NoTypeGuards NoTrackLim NoFits NoK NoNoop RefuseFails NoHalvedTrk NoSlotTag HalvedEmpty NoopNoCap NoopNoOwes NoopNoFe0 NoopNoPu NoH2 NoRoom DtNext0 Dt0 RsvBeyond NoCut NoDistCap NoLagCap NoNear NearLe HznOld NotActiveFail NoFar FarNoGain FarNoCost}; do   # the Id* identity mutants are Lean-only (ci/check-identity-mutants.sh): no ELF
  lake build Companions.Variants.FR$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.FR$v Companions.Variants.FR$v.entrypoint -o build/feedrelay_$(echo $v | tr A-Z a-z).so --certify
  # fix round 9 (council r9 #3): each mutant ELF next to the hash of the exact Lean source it was built from
  echo "$(echo $v | tr A-Z a-z) src $(shasum -a 256 Companions/Variants/FR$v.lean | cut -c1-64) elf $(shasum -a 256 build/feedrelay_$(echo $v | tr A-Z a-z).so | cut -c1-64)" >> build/feedrelay-variant-hashes.txt
done
shasum -a 256 build/feedrelay_*.so
