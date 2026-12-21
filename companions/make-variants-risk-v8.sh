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
#  v8e (the LpWithdraw anchor mark p0; rows of e2e/v8/rc-ratchet-e2e.ts, docs/risk-spec-2.11.md "The anchor"; killers measured with the
#  SCEN subset in brackets, ci/ltv-evidence.txt v8e block):
#       Rc8eNoP0Wd      = LpWithdraw without the lock at p0 (v8c behaviour + p0 stored)           -> [PRW,PWT,PDO,PMF] PRW2.*, PRW2t, PRW3, PWT1, PDO2, PMF2
#       Rc8eReqLive     = the requirement of the p0 lock taken at the live mark                   -> [PRW,PWT] PRW2.*, PRW2t, PRW3, PWT1
#       Rc8eRemarkNoLoss = the re-mark to p0 ignores a loss of the leg                             -> [PRKM,PMF] PMF2
#       Rc8eRemarkNoGain = the re-mark to p0 ignores a gain of the leg                             -> [PUL] PUL1
#       Rc8eNoFinal     = the anchor rule also applies on a RESOLVED / TOMBSTONED market          -> [PRV] PRV1
#       Rc8eNoWritable  = no writable check (a read-only cfg with p0 stored is never written)     -> [PRO] PRO1
#       Rc8eDialsNoP0   = a σ raise does not check the lock at p0                                 -> [PSD] PSD2
#       Rc8dRPadNoMask  = σ read with the p0 bits                                                 -> [PRW] PRW1, PRW2.*, PRW3
#  proof-killed (ci/check-risk-mutants.sh): Rc8eMask32 (40-bit p0 cut to 32: anchorP0_pack), Rc8ePackPad (packP0 drops σ: packP0_toNat),
#       Rc8eKeep (a fill overwrites a stored p0: anchorNext_keeps), Rc8eFlatKeep (records at zero keep p0 in anchorNext: anchorNext_flat)
#  v8f range (BRIEF-v8f; rows of e2e/v8/rc-ratchet-e2e.ts, docs/risk-spec-2.11.md "The anchor"; SCEN subset in brackets, ci/ltv-evidence.txt v8f block):
#       Rc8fNoFillRange  = gated fills skip the range lock                                       -> [MIR,LATE,HTD] MIR4
#       Rc8fNoCharge     = the range lock without the exit charge                                -> [HTD,MIR] HTD4
#       Rc8fLoOnly       = hi never checked                                                      -> [LATE,PMF] LATE4, PMF2
#       Rc8fHiOnly       = lo never checked                                                      -> [SYN] SYN1
#       Rc8fNoSpreadMask = the quote reads the spread with the hi bits                           -> [RHI] RHI1
#       Rc8fFillNoExtend = fills never extend the range                                          -> [RHI,PMF] RHI1, PMF1, PMF2
#       Rc8fHiUntag      = hi stored only above the old hi (the v8f-b ELF b68089a7; also proof-killed: range_extends) -> [PMF] PMF1, PMF2
#  A (cohort ranges, BRIEF rc-cohort-a): Rc8eNoP0Wd / Rc8eDialsNoP0 / Rc8fNoFillRange now drop `coOk` (LpWithdraw / σ raise / fills);
#       Rc8fNoCharge drops `coCharge`; Rc8fLoOnly / Rc8fHiOnly check one end of each cohort; Rc8fFillNoExtend: a cohort's hi never rises.
#       Removed with the single range (no code left to mutate): Rc8eFillMoves, Rc8eNoClear, Rc8eUpgFree, Rc8eUpgRefuse (v8c/v8e cfgs now
#       upgrade through GrowCfg, op 15). New (rows of e2e/v8/rc-cohort-e2e.ts):
#       RcANoCoRec    = fills never update the cohort table                                     -> DR3/PINF/COH*
#       RcANoFee      = the charge without the exit fee (PREREVIEW-v8f MED-1)                   -> unit CO1/CO2 (client), FEE rows
#       RcASigLower   = σ lowering lands under open records (PREREVIEW-v8f HIGH-2)              -> SIG2
#       RcAJoinAny    = a fresh open always joins the newest cohort (one cohort forever)         -> COH2, PINH6
#       RcAOneCohort  = only slot 0's ends are checked                                          -> COH3/COH4
#       RcANoMerge    = overflow reuses a slot without merging its sums                         -> COH5/COH6
#       RcAOwnBand    = each cohort charged on its own band only (PREREVIEW-A MED-1 reverted)   -> XCO1/XCO2
#       RcAMergeFirst = overflow merges the first adjacent pair in slot order (HIGH-1 reverted)  -> DRM1/DRM5, COH5
#       RcAJoinNewest = a fresh open may join only the newest cohort                            -> COH5b
#       RcAEpochKeep  = a v3 record keeps its old epoch after a new-cohort open                 -> COH2/COH7
#       RcAGrowNoSlot = GrowCfg leaves open records with no cohort                              -> GROW2
#  proof-killed v8f: Rc8fNoLower (range_extends), Rc8fHiPadDrop (hiNext_pad), Rc8fUntagZero (rangeHi_untagged); CapitalV8.Range model
#       mutants are in ci/check-risk-mutants.sh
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
variant('Rc8NoLpLock', [("  SolanaM.require (hc != 0) RErr.lpLock\n  -- A: the cohort lock","  -- (mutant: no LP lock on fills)\n  -- A: the cohort lock")])
variant('Rc8NoLpwLock', [("    SolanaM.require (hc != 0) RErr.oiLock\n","    -- (mutant: no LP lock on LpWithdraw)\n")])
variant('Rc8NoRxWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxL) mid (← loadU64 cData CfgOff.rxHeldL) true) RErr.rxIm\n","    -- (mutant: no RX_L gate on withdraw)\n")])
variant('Rc8SplitAnyCase', [("  SolanaM.require (exitCase lpOpp q c == 5) RErr.splitFirst\n","  -- (mutant: Split in any case)\n")])
variant('Rc8SplitUnc', [("  SolanaM.require (burn != 0 && rM != 0 && rL == hL && burn <= rM) RErr.recMismatch","  SolanaM.require (burn != 0) RErr.recMismatch -- (mutant: uncovered Split)")])
variant('Rc8DrainCase5', [("  let qty ← if ec == 0 || ec == 3 then pure q","  let qty ← if ec == 0 || ec == 3 || ec == 5 then pure q -- (mutant)")])
variant('Rc8SplitNoRxGate', [("  SolanaM.require (← rxCovers mData (AccountView.dataPtr rxP) mid hL) RErr.rxIm\n","  -- (mutant: no post-Split receiver check)\n")])
variant('Rc8NoRxSWdGate', [("    SolanaM.require (← rxWdOk mData (AccountView.dataPtr rxS) mid (← loadU64 cData CfgOff.rxHeldS) false) RErr.rxIm\n","    -- (mutant: no RX_S gate on withdraw)\n")])
# v8b (lane lean-risk-v8b)
variant('Rc8NoStress', [("  let req0 ← stressReqAt mData px (if wL < wS then wS else wL) (if lL < lS then lS else lL) pad\n",
  "  let reqL ← bookReq mData true wL pad\n  let reqS ← bookReq mData false wS pad\n  let req0 := if reqL < reqS then reqS else reqL -- (mutant: v8 pad lock)\n")])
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
variant('Rc8DialsOldPad', [("    storeU64 cData CfgOff.padBps (setPad oldW pad)\n",""),
  ("        RErr.lpLock\n  log64 EVT_DIALS","        RErr.lpLock\n    storeU64 cData CfgOff.padBps (setPad (← loadU64 cData CfgOff.padBps) pad) -- (mutant: the raise is checked at the OLD σ)\n  log64 EVT_DIALS")])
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
# v8e: the LpWithdraw anchor mark p0; rows of e2e/v8/rc-ratchet-e2e.ts (docs/risk-spec-2.11.md "The anchor")
variant('Rc8eNoP0Wd', [("      SolanaM.require (← coOk cData mData lpData mid lL lM rcLraw rcSraw rxLe rxSe) RErr.oiLock\n","      pure () -- (mutant: no cohort lock on LpWithdraw)\n")])
variant('Rc8eReqLive', [("  let req0 ← stressReqAt mData px (if wL < wS","  let req0 ← stressReqAt mData pm (if wL < wS")])
variant('Rc8eRemarkNoLoss', [("    let l ← mulDiv64Ceil m d POS_SCALE\n","    let l ← mulDiv64Ceil 0 d POS_SCALE -- (mutant: a loss of the leg is not re-marked)\n")])
variant('Rc8eRemarkNoGain', [("    let g ← mulDiv64 (m - 1) d POS_SCALE\n","    let g ← mulDiv64 0 d POS_SCALE -- (mutant: a gain of the leg is not credited)\n")])
variant('Rc8eNoFinal', [("    if (rcLraw ||| rcSraw) != 0 && st != STATUS_RESOLVED && st != STATUS_TOMBSTONED then\n","    if (rcLraw ||| rcSraw) != 0 && st == st then -- (mutant: no final-status exception)\n")])
variant('Rc8eNoWritable', [("      SolanaM.require (← AccountView.isWritable rcfg) RErr.oiLock\n","      -- (mutant: no writable check)\n")])
variant('Rc8eDialsNoP0', [("      SolanaM.require (← coOk cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) rxLe rxSe)\n        RErr.lpLock\n","      pure () -- (mutant: a σ raise does not check the cohort lock)\n")])
variant('Rc8dRPadNoMask', [("  let pad := (← loadU64 cData CfgOff.padBps) &&& PAD_MASK\n","  let pad ← loadU64 cData CfgOff.padBps -- (mutant: σ read with the p0 bits)\n")])
# v8f: the anchor RANGE [lo, hi] (rows of e2e/v8/rc-ratchet-e2e.ts LATE / EXIT / MIR / HTD / SYN / RHI / PIN; docs/risk-spec-2.11.md "The anchor")
variant('Rc8fNoFillRange', [("  SolanaM.require (← coOk cData mData lpData mid laL laM rcL' rcS' rxLe rxSe) RErr.lpLock\n","  -- (mutant: gated fills skip the cohort lock)\n")])
variant('Rc8fNoCharge', [("  return (if h - 1 >= ch then 1 else 0)\n","  return (if h - 1 >= 0 * ch then 1 else 0) -- (mutant: no exit charge)\n")])
variant('Rc8fLoOnly', [("  if hi == lo then return 1\n  coEndOk cData mData lpData a hi lo hi","  if hi == lo then return 1\n  coEndOk cData mData lpData a lo lo hi -- (mutant: a cohort's hi never checked)")])
variant('Rc8fHiOnly', [("  if (← coEndOk cData mData lpData a lo lo hi) == 0 then return 0\n","  if (← coEndOk cData mData lpData a hi lo hi) == 0 then return 0 -- (mutant: a cohort's lo never checked)\n")])
variant('Rc8fNoSpreadMask', [("  let feeBps := ((← loadU64 cData CfgOff.spreadBps) &&& PAD_MASK) + ufFill\n","  let feeBps := (← loadU64 cData CfgOff.spreadBps) + ufFill -- (mutant: spread read with the hi bits)\n")])
variant('Rc8fFillNoExtend', [("  storeU64 (← coSlot cData i) CoOff.hi (if mark > hi then mark else hi)\n","  storeU64 (← coSlot cData i) CoOff.hi (if mark > hi && hi == 0 then mark else hi) -- (mutant: a cohort's hi never rises)\n")])
# A (cohort ranges; rows of e2e/v8/rc-cohort-e2e.ts)
variant('RcANoCoRec', [("  -- A: the record leaves its cohort and enters one (every fill)\n  coRec cData mData sim\n","  -- (mutant: cohorts never updated on fills)\n  storeU64 sim 392 (← loadU64 sim 384)\n")])
variant('RcANoFee', [("  return satAdd (satAdd chL chS) (satAdd fL fS)\n","  return satAdd (satAdd chL chS) (0 * satAdd fL fS) -- (mutant: no exit fee in the charge)\n")])
variant('RcASigLower', [("    SolanaM.require (pad >= oldPad || ((← loadU64 cData CfgOff.rcLong) ||| (← loadU64 cData CfgOff.rcShort)) == 0) RErr.lpLock\n","    -- (mutant: σ lowering under open records)\n")])
variant('RcAJoinAny', [("def coWide (lo hi pad : UInt64) : Bool := hi * 10000 > lo * (10000 + pad)","def coWide (lo hi pad : UInt64) : Bool := hi * 10000 > lo * (10000 + pad) && false -- (mutant: one cohort forever)")])
variant('RcAOneCohort', [("  let k1 ← coOkStep cData mData lpData a 1\n  let k2 ← coOkStep cData mData lpData a 2\n  let k3 ← coOkStep cData mData lpData a 3\n","  let k1 : UInt64 := 1 -- (mutant: only slot 0 checked)\n  let k2 : UInt64 := 1\n  let k3 : UInt64 := 1\n")])
variant('RcANoMerge', [("      coMerge cData a b\n      pure b\n","      let _ := a -- (mutant: overflow overwrites a slot, no merge)\n      pure b\n")])
variant('RcAOwnBand', [("  let t ← coChargeOne (if kLo < lo then kLo else lo) (if kHi > hi then kHi else hi) x aL aS pad (← Market.get_tradeFeeBps mData)\n",
  "  let t ← coChargeOne (if kLo < lo then lo else lo) (if kHi > hi then hi else hi) x aL aS pad (← Market.get_tradeFeeBps mData) -- (mutant: own band only)\n")])
variant('RcAMergeFirst', [("  if (← loadU64 s 0) == CO_K || w < (← loadU64 s 16) then\n","  if (← loadU64 s 0) == CO_K then -- (mutant: the first adjacent pair (slot order) merges, not the narrowest)\n")])
variant('RcAJoinNewest', [("  let n0 ← coFitStep cData CO_K 0 mark pad\n  let n1 ← coFitStep cData n0 1 mark pad\n  let n2 ← coFitStep cData n1 2 mark pad\n  let n ← coFitStep cData n2 3 mark pad\n",
  "  let nn ← coFind cData 0xFFFFFFFFFFFFFFFF -- (mutant: only the newest cohort may be joined)\n  let n ← if nn == CO_K then pure CO_K else coFitStep cData CO_K nn mark pad\n")])
variant('RcAEpochKeep', [("  if newBump != 256 || recV3 then\n    storeU64 rData RecOff.epoch eNew\n","  if newBump != 256 || recV3 then\n    storeU64 rData RecOff.epoch eOld -- (mutant: the record keeps its old epoch)\n")])
variant('RcAGrowNoSlot', [("    storeU64 (← coSlot cData 0) CoOff.aL rcL\n    storeU64 (← coSlot cData 0) CoOff.aS rcS\n","    -- (mutant: GrowCfg leaves the open records with no cohort)\n")])
variant('Rc8fHiUntag', [("  else packP0 (if mark > rangeHi wlo whi then mark else rangeHi wlo whi) whi\n","  else if mark > rangeHi wlo whi then packP0 mark whi else whi -- (mutant: the v8f-b ELF b68089a7)\n")])
variant('Rc8fNoLower', [("  else if mark < anchorP0 wlo then packP0 mark wlo else wlo\n","  else wlo -- (mutant: lo never lowered)\n")])
variant('Rc8fHiPadDrop', [("  if opn == 0 then whi &&& PAD_MASK\n  else if ext == 0 then whi\n","  if opn == 0 then 0 -- (mutant: the spread is lost at flat)\n  else if ext == 0 then whi\n")])
variant('Rc8fUntagZero', [("  if anchorP0 wlo == 0 then 0 else if anchorP0 whi == 0 then anchorP0 wlo else anchorP0 whi\n","  if anchorP0 wlo == 0 then 0 else anchorP0 whi -- (mutant: an untagged hi reads 0)\n")])
# proof-killed (ci/check-risk-mutants.sh)
variant('Rc8eMask32', [("def P0_MASK : UInt64 := 0xFFFFFFFFFF","def P0_MASK : UInt64 := 0xFFFFFFFF -- (mutant: 32-bit p0)")])
variant('Rc8ePackPad', [("+ (p0 % 0x10000000000) * 0x10000 + (w &&& PAD_MASK)","+ (p0 % 0x10000000000) * 0x10000 + 0 * (w &&& PAD_MASK) -- (mutant: σ dropped)")])
variant('Rc8eKeep', [("  if opn == 0 then w &&& PAD_MASK else if anchorP0 w != 0 then w else packP0 mark w","  if opn == 0 then w &&& PAD_MASK else packP0 mark w -- (mutant: a fill overwrites p0)")])
variant('Rc8eFlatKeep', [("  if opn == 0 then w &&& PAD_MASK else if anchorP0 w != 0 then w else packP0 mark w","  if opn == 0 then w else if anchorP0 w != 0 then w else packP0 mark w -- (mutant: records at zero keep p0)")])
variant('Rc8CaseNo5', [("  else if c + 2 <= q then 4\n  else 5","  else if c + 2 <= q then 4\n  else 3 -- (mutant: no case 5)")])
variant('Rc8SplitJ', [("def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 2 - c else q","def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 1 - c else q -- (mutant)")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0
: > logs/elf-risk-v8-variants.log
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
for v in ${@:-Rc8NoRxGate Rc8NoLpLock Rc8NoLpwLock Rc8NoRxWdGate Rc8SplitAnyCase Rc8SplitUnc Rc8DrainCase5 Rc8Flags4E Rc8NoRxSWdGate Rc8DrainNoLock Rc8SplitNoRxGate Rc8NoStress Rc8NoStressLoss Rc8LossW Rc8NoHeld Rc8NoTopUp Rc8NoDebt Rc8dNoClosed Rc8dKeyOnly Rc8dNoKey Rc8dNoOwner Rc8dNoSize Rc8dNoMagic Rc8dNoDex Rc8dNoMid Rc8dBindNoDex Rc8dNoHeld Rc8eNoP0Wd Rc8eReqLive Rc8eRemarkNoLoss Rc8eRemarkNoGain Rc8eNoFinal Rc8eNoWritable Rc8eDialsNoP0 Rc8dRPadNoMask Rc8fNoFillRange Rc8fNoCharge Rc8fLoOnly Rc8fHiOnly Rc8fNoSpreadMask Rc8fFillNoExtend RcANoCoRec RcANoFee RcASigLower RcAJoinAny RcAOneCohort RcANoMerge RcAEpochKeep RcAGrowNoSlot RcAOwnBand RcAMergeFirst RcAJoinNewest}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  { lake build Companions.Variants.$v 2>&1 | grep -E "error" || true; \
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/$n.so 2>&1 | tail -2; } >> logs/elf-risk-v8-variants.log
done
grep -E "error" logs/elf-risk-v8-variants.log || true
shasum -a 256 build/risk_8*.so build/risk_a*.so
