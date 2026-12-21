#!/bin/bash
# Test-only mutants of Companions/RiskController.lean v8 (lane lean-risk-v8) for fail-first (RED) evidence (local simnet only, never
# deployed elsewhere). Each removes or weakens ONE v8 check; the rows of e2e/v8/risk-v8-e2e.ts it must turn RED:
#  Rc8NoRxGate     = post-fill gate without the receivers' gate (1037)                          -> BASE3
#  Rc8NoLpLock     = post-fill gate without the LP lock (1035)                                  -> LOCK1
#  Rc8NoLpwLock    = LpWithdraw (LP) without the LP lock (only W <= N)                          -> LOCK3
#  Rc8NoRxWdGate   = LpWithdraw (receiver) without the receiver gate                            -> LPW3
#  v8b: Rc8NoStress  = LP lock back to the v8 pad formula (bookReq + pad at the live mark)      -> LOCK2c
#       Rc8NoStressLoss = stress lock without the loss term ⌈W·up/1e6⌉                         -> LOCK2c
#       Rc8LossW     = loss term on W instead of L* (self-attack r3 OSC)                     -> OSC8.7
#       Rc8NoHeld    = receiver withdraw ignores rxHeld (holder top-ups withdrawable, r10c #4)  -> TOPD5
#       Rc8NoTopUp   = Split never deposits the receiver top-up                                -> TOPD3
#       Rc8NoDebt    = top-up without the receiver's settle debt (r10c #3)                     -> TOPD3
#       Rc8PadMin    = PAD_MIN 100 (proof-killed: padOk_bounds)
#  Rc8SplitAnyCase = Split without `exitCase = 5`                                               -> SPLIT3
#  Rc8SplitUnc     = Split without the record coverage check                                    -> SPLITUNC1
#  Rc8DrainCase5   = Drain also sends in case 5 (|q − c| = 1)                                   -> DRAIN1
#  Rc8NoRxSWdGate  = LpWithdraw (RX_S) without the receiver gate                              -> LPW5
#  Rc8DrainNoLock  = Drain hand-off without the LP-lock post-check (1035)                       -> DRLOCK5
#  Rc8SplitNoRxGate = Split without the post-Split receiver check (self-attack A6, 1037)          -> RXG2
#  Rc8Flags4       = Trade flags bit 2 admitted again (also proof-killed: ExitV7.flags_admitted)      -> BASE2 (ELF needs the theorem dropped)
#  proof-killed (Companions/RiskControllerV8Link.lean re-checked against the variant fails; ci/check-risk-mutants.sh):
#  Rc8CaseNo5      = exitCase without case 5 (|q − c| = 1 sent as mode 1)                       -> exitCase_toNat / route_of_case
#  Rc8SplitJ       = splitJ = q − c + 1                                                         -> splitJ_toNat
#  v8f (council r13 #1, SetDials σ):
#       Rc8DialsNoLock = a σ raise lands with no lock check (9caf1d01 behaviour)               -> SD.5 / SD.6 / SD.6b / SD.8 / SDC.5 / SDC.6
#       Rc8DialsOldPad = the raise's lock check runs at the OLD σ (store after the check)     -> SD.5
#       Rc8DialsLe     = `oldPad <= pad`: the same σ also needs the accounts                   -> SD.4
#  v8d (LOW-1, closed bound market; rows of e2e/v8/ltv-rcv8-close-e2e.ts, docs/risk-spec-2.11.md "Closed market (v8d)"):
#       Rc8dNoClosed   = no closed branch (v8c behaviour)                                      -> RX5b / RC2 / RC4 / RC5 / RS1 / RS2 / RR2 / RF.*
#       Rc8dKeyOnly    = closed whenever the key matches (no identity facts)                   -> RLC2
#       Rc8dNoKey      = closed rule without the cfg-key check                                 -> RSUB1 / RSUB2 / RC1
#       Rc8dNoOwner / Rc8dNoSize / Rc8dNoMagic / Rc8dNoDex = one identity fact dropped         -> RF.owner / RF.size / RF.magic / RF.dex
#       Rc8dNoMid      = marketId not compared                                                  -> RR2 / RF.marketid
#       Rc8dBindNoDex  = checkBoundMkt without the dex binding                                  -> RF.dex-crank-refused
#       Rc8dNoHeld     = closed branch ignores rxHeld                                           -> RC3
#  v8h (option B, PROD-044; rows of e2e/v8/rc-optb-e2e.ts, docs/risk-spec-2.11.md "The LP lock while records are open"):
#       Rc8hNoLock     = LpWithdraw src 0 without the records-open guard (v8c behaviour)       -> OBA1 / OBE1 / OBR1 / OBL1 / OBY1 / OBV1
#       Rc8hAnyStatus  = guard ignores the market status (WINDDOWN / RESOLVED stay locked)     -> OBW1 / OBV2
#       Rc8hLongOnly   = guard reads rcLong only (a short-only record leaves the LP free)      -> OBY1
#       Rc8hShortOnly  = guard reads rcShort only (a long-only record leaves the LP free)      -> OBE1
#       Rc8hAnd        = flat test with `||` (either side zero releases the lock)             -> OBE1 / OBY1
#       Rc8hNoSigma    = SetDials σ lowering without the guard                                 -> OBD1
#       Rc8hRxLocked   = the guard also on receiver withdrawals (src 1 / 2)                    -> OBS1
#       Rc8hNoFeeSpread = dialsOk without `2 * fee <= spread` (pre-review F1)                  -> KERNEL (theorem dialsOk_spread_fee fails)
#       Rc8hInitNoFee  = InitRisk checks dialsOk with fee 0 (the spread/fee rule is skipped)    -> OBF1
# Usage: ./make-variants-risk-v8.sh [names...]   GEN_ONLY=1: write the .lean variants only. ELFs: build/risk_<v>.so (direct lean-svm build,
# no --certify: test-only), log logs/elf-risk-v8-variants.log
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)>=1, (name, old[:70]); s=s.replace(old,new,1)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Rc8NoRxGate', [("  SolanaM.require (← rxCovers mData rxLData mid true) RErr.rxIm\n  SolanaM.require (← rxCovers mData rxSData mid false) RErr.rxIm\n","  -- (mutant: no receivers' gate)\n")])
variant('Rc8NoLpLock', [("  SolanaM.require (← lpCovers cData mData lpData mid laL laM rcL' rcS' rxLe rxSe) RErr.lpLock\n","  -- (mutant: no LP lock on fills)\n")])
variant('Rc8NoLpwLock', [("    SolanaM.require (← lpCovers cData mData lpData mid lL lM rcLraw rcSraw rxLe rxSe) RErr.oiLock\n","    -- (mutant: no LP lock on LpWithdraw)\n")])
variant('Rc8NoRxWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxL) mid (← loadU64 cData CfgOff.rxHeldL) true) RErr.rxIm\n","    -- (mutant: no RX_L gate on withdraw)\n")])
variant('Rc8SplitAnyCase', [("  SolanaM.require (exitCase lpOpp q c == 5) RErr.splitFirst\n","  -- (mutant: Split in any case)\n")])
variant('Rc8SplitUnc', [("  SolanaM.require (burn != 0 && rM != 0 && rL == hL && burn <= rM) RErr.recMismatch","  SolanaM.require (burn != 0) RErr.recMismatch -- (mutant: uncovered Split)")])
variant('Rc8DrainCase5', [("  let qty ← if ec == 0 || ec == 3 then pure q","  let qty ← if ec == 0 || ec == 3 || ec == 5 then pure q -- (mutant)")])
variant('Rc8SplitNoRxGate', [("  SolanaM.require (← rxCovers mData (AccountView.dataPtr rxP) mid hL) RErr.rxIm\n","  -- (mutant: no post-Split receiver check)\n")])
variant('Rc8NoRxSWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxS) mid (← loadU64 cData CfgOff.rxHeldS) false) RErr.rxIm\n","    -- (mutant: no RX_S gate on withdraw)\n")])
# v8b (lane lean-risk-v8b)
variant('Rc8NoStress', [("  let req ← stressReq mData (if wL < wS then wS else wL) (if lL < lS then lS else lL) pad\n  return lpLockOk req req (← freshEquity mData lpData mid)",
  "  return lpLockOk (← bookReq mData true wL pad) (← bookReq mData false wS pad) (← freshEquity mData lpData mid) -- (mutant: v8 pad lock)")])
variant('Rc8NoStressLoss', [("  return (if w == 0 then 0 else satAdd imf loss)","  return (if w == 0 then 0 else imf + 0 * loss) -- (mutant: no loss term)")])
variant('Rc8LossW', [("(if lL < lS then lS else lL) pad","(if wL < wS then wS else wL) pad -- (mutant: v8b-1 loss on W)")])
variant('Rc8NoHeld', [("  return satAdd req held <= (← freshEquity mData rxData mid)","  return req + 0 * held <= (← freshEquity mData rxData mid) -- (mutant: top-ups withdrawable)")])
variant('Rc8NoTopUp', [("    if topUp > 0 then\n      cpiDeposit","    if topUp > 0 && false then -- (mutant: no RC top-up)\n      cpiDeposit")])
variant('Rc8NoDebt', [("  let tot := satAdd need (← settleNet mData pflData mid)","  let tot := satAdd need (0 * (← settleNet mData pflData mid)) -- (mutant: settle debt dropped)")])
variant('Rc8PadMin', [("def PAD_MIN    : UInt64 := 2000","def PAD_MIN    : UInt64 := 100 -- (mutant: v8 pad floor)")])
variant('Rc8DrainNoLock', [("    SolanaM.require (← lpCovers cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)\n      rxLe rxSe) RErr.lpLock\n","    -- (mutant: no LP lock on Drain hand-offs)\n")])
variant('Rc8Flags4', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)")])
# the ELF of the same mutant (ExitV7.flags_admitted no longer holds: dropped so the module compiles)
variant('Rc8Flags4E', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)"),
  ("/-- v8 flags: only reduce-only (bit 0) is admitted. -/\ntheorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 2 = false ∧ flagsOk 4 = false ∧\n    flagsOk 5 = false := by decide","-- (mutant: flags_admitted dropped)")])
# v8f (council r13 #1): the SetDials σ-raise lock check; rows of e2e/v8/risk-fund-e2e.ts section SD / SDC
variant('Rc8DialsNoLock', [("    if oldPad < pad then\n      SolanaM.require (n >= 6) RErr.lpLock\n","    if false then -- (mutant: no lock check on a σ raise)\n      SolanaM.require (n >= 6) RErr.lpLock\n")])
variant('Rc8DialsOldPad', [("      RErr.recordsOpen\n    storeU64 cData CfgOff.padBps pad\n","      RErr.recordsOpen\n"),
  ("        rxLe rxSe) RErr.lpLock\n  log64 EVT_DIALS","        rxLe rxSe) RErr.lpLock\n    storeU64 cData CfgOff.padBps pad -- (mutant: the raise is checked at the OLD σ)\n  log64 EVT_DIALS")])
variant('Rc8DialsLe', [("    if oldPad < pad then\n","    if oldPad <= pad then -- (mutant: the same σ also needs the accounts)\n")])
# v8d (LOW-1): the closed-market branch of LpWithdraw and the dex binding of checkBoundMkt; rows of e2e/v8/ltv-rcv8-close-e2e.ts
variant('Rc8dNoClosed', [("  let closed ← boundMktClosed mkt cData\n","  let closed := false -- (mutant: no closed branch)\n")])
variant('Rc8dKeyOnly', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true\n  if (← AccountView.dataLen mkt) != Market.size then return true\n  let mData := AccountView.dataPtr mkt\n  if (← loadU32 mData 0) != MAGIC_MARKET then return true\n  if !(← pubkeyEq (mData + Market.dexOff) (cData + CfgOff.dex)) then return true\n  return (← Market.get_marketId mData) != (← loadU64 cData CfgOff.marketId)\n","  return true -- (mutant: closed whenever the key matches)\n")])
variant('Rc8dNoKey', [("  if !(← pubkeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market)) then return false\n","  -- (mutant: closed rule at any key)\n")])
variant('Rc8dNoOwner', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return true\n","  -- (mutant: owner not checked)\n")])
variant('Rc8dNoSize', [("  if (← AccountView.dataLen mkt) != Market.size then return true\n","  -- (mutant: size not checked)\n")])
variant('Rc8dNoMagic', [("  if (← loadU32 mData 0) != MAGIC_MARKET then return true\n","  -- (mutant: magic not checked)\n")])
variant('Rc8dNoDex', [("  if !(← pubkeyEq (mData + Market.dexOff) (cData + CfgOff.dex)) then return true\n","  -- (mutant: dex not checked)\n")])
variant('Rc8dNoMid', [("  return (← Market.get_marketId mData) != (← loadU64 cData CfgOff.marketId)\n","  return false -- (mutant: marketId not compared)\n")])
variant('Rc8dBindNoDex', [("  requireKeyEq (AccountView.dataPtr mkt + Market.dexOff) (cData + CfgOff.dex) RErr.bindMismatch\n","  -- (mutant: checkBoundMkt without dex)\n")])
variant('Rc8dNoHeld', [("  SolanaM.require (held <= (← lpEquity (AccountView.dataPtr pfl))) RErr.rxIm\n","  let _ := held -- (mutant: closed branch ignores rxHeld)\n")])
variant('Rc8CaseNo5', [("  else if c + 2 <= q then 4\n  else 5","  else if c + 2 <= q then 4\n  else 3 -- (mutant: no case 5)")])
variant('Rc8SplitJ', [("def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 2 - c else q","def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 1 - c else q -- (mutant)")])
# v8h (option B): the LP lock while records are open; rows of e2e/v8/rc-optb-e2e.ts
G_WD = "    SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← Market.get_status mData))\n      RErr.recordsOpen\n    cpiWithdraw percProg dex lp rcPda"
variant('Rc8hNoLock', [(G_WD,"    -- (mutant: no records-open guard)\n    cpiWithdraw percProg dex lp rcPda")])
variant('Rc8hAnyStatus', [("def lpWdUnlocked (rcLong rcShort : UInt64) (status : UInt8) : Bool :=\n  (rcLong == 0 && rcShort == 0) || status != STATUS_ACTIVE","def lpWdUnlocked (rcLong rcShort : UInt64) (status : UInt8) : Bool :=\n  (rcLong == 0 && rcShort == 0) || (status != status) -- (mutant: status ignored)")])
variant('Rc8hLongOnly', [("(rcLong == 0 && rcShort == 0) || status != STATUS_ACTIVE","(rcLong == 0) || status != STATUS_ACTIVE -- (mutant: rcLong only)")])
variant('Rc8hShortOnly', [("(rcLong == 0 && rcShort == 0) || status != STATUS_ACTIVE","(rcShort == 0) || status != STATUS_ACTIVE -- (mutant: rcShort only)")])
variant('Rc8hAnd', [("(rcLong == 0 && rcShort == 0) || status != STATUS_ACTIVE","(rcLong == 0 || rcShort == 0) || status != STATUS_ACTIVE -- (mutant: either side zero releases)")])
variant('Rc8hNoSigma', [("    if pad < oldPad then\n      SolanaM.require (lpWdUnlocked","    if pad < oldPad && false then -- (mutant: no σ-lowering guard)\n      SolanaM.require (lpWdUnlocked")])
variant('Rc8hRxLocked', [("  else if src == 1 then\n    cpiWithdraw percProg dex rxL","  else if src == 1 then\n    SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← Market.get_status mData)) RErr.recordsOpen -- (mutant: guard on receivers)\n    cpiWithdraw percProg dex rxL")])
variant('Rc8hNoFeeSpread', [(" && 2 * fee <= spread &&"," && -- (mutant: no 2*fee <= spread)\n  ")])
variant('Rc8hInitNoFee', [("SolanaM.require (dialsOk lam kink util spread im mm (← Market.get_tradeFeeBps mData) launch","SolanaM.require (dialsOk lam kink util spread im mm 0 launch")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0
: > logs/elf-risk-v8-variants.log
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
for v in ${@:-Rc8NoRxGate Rc8NoLpLock Rc8NoLpwLock Rc8NoRxWdGate Rc8SplitAnyCase Rc8SplitUnc Rc8DrainCase5 Rc8Flags4E Rc8NoRxSWdGate Rc8DrainNoLock Rc8SplitNoRxGate Rc8NoStress Rc8NoStressLoss Rc8LossW Rc8NoHeld Rc8NoTopUp Rc8NoDebt Rc8dNoClosed Rc8dKeyOnly Rc8dNoKey Rc8dNoOwner Rc8dNoSize Rc8dNoMagic Rc8dNoDex Rc8dNoMid Rc8dBindNoDex Rc8dNoHeld}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  { lake build Companions.Variants.$v 2>&1 | grep -E "error" || true; \
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/$n.so 2>&1 | tail -2; } >> logs/elf-risk-v8-variants.log
done
grep -E "error" logs/elf-risk-v8-variants.log || true
shasum -a 256 build/risk_8*.so
