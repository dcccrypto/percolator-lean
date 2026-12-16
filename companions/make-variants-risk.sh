#!/bin/bash
# Test-only mutants of Companions/RiskController.lean (v7, decision PROD-010) for fail-first (RED) evidence (local simnet only,
# never deployed elsewhere). Each removes ONE check; the rows it must turn RED (lane lean-risk-v7 RESULT has the run logs):
#  kept from v2-v5 (sites unchanged in v7):
#  RcNoGate      = the taker gate on the opening part is skipped (no capacity / dynamic IMR / age check)  -> main A2, B1, B3, N0, L1, L2, Y1
#  RcRatchetJump = the ratchet moves the stored ceiling straight to the target (no +1x per epoch)     -> main K0/K1
#  RcNoWGate     = the LP-side W gate is skipped                                                       -> exits K3, WD2, UC2; main X4, X4b, X6c, X9, Z2b
#  RcEffRec      = records measured in EFFECTIVE units again (r3 #1 bug: legPos instead of legRaw)      -> exits AD3b, AD4
#  RcSpreadExit  = covered exits quoted at mark ± spread again (r3 #3)                                 -> exits AP4
#  RcNoLamTie    = dialsOk without the λ·(im+fee) ≤ 1e8 tie (r3 #2)                                     -> exits TL1, TL2, TL3
#  RcUncTol      = the r2 "full close may exceed the record by 1" tolerance restored (r3 #4)            -> exits UC2
#  RcMixedAny    = a mixed leg's exit quoted at mark even past its record (r4 #5, Clerk C15)           -> exits MX2 (v7: the uncovered part is handed into the own-side book, still at mark - spread)
#  v7 sites (lane lean-risk-v7; exits rows RT/OO/LG/BI/PD/PR/IB/OS, main W1):
#  Rc7NoLegMin   = no post-fill min-leg check (1034)                                                   -> exits LG1, LG2, LG2b, UC3
#  Rc7NoBookIm   = no per-book rule on opens / uncovered fills (1035)                                  -> exits BI1, BI3
#  Rc7NoBookLock = LpWithdraw without the per-book rule (only W <= N)                                  -> exits PD3, PR3; main W1
#  Rc7NoPad      = the stress pad is ignored (padBps read as 0)                                        -> exits PD4
#  Rc7GateExits  = covered exits gated like opens (W gate + book rule)                                 -> exits PD4
#  Rc7OppAlways  = every reducing order goes to the opposite book (no cap / simulation condition)      -> exits RT7, OO? (sided), VC5
#  Rc7OppNoSim   = the opposite book is used whenever both caps fit (no exact mode-1 simulation)      -> exits OS3
#  Rc7NoOwnOnly  = flags bit 2 ignored (the opposite book may still be used)                          -> exits OO1
#  Rc7Flags2     = flags bit 1 (the removed LIFT) admitted                                             -> exits OO4
#  Rc7BookTwice  = InitBook does not require an unset LP_S                                             -> exits IB1
#  Rc7BookSame   = InitBook does not refuse LP_S = LP_L                                                -> exits IB5
#  Rc7NetNoSim   = Net sends the largest size without the mode-1 simulation                           -> exits OS4
#  v7b sites (lane lean-risk-v7b, council lean-risk-r8 narrow round; exits rows ATK/SE/RB/T2/BB/PF/LW/IB/OS/PD):
#  Rc7bNetNoPost   = Net without its post-check (both books keep their rule)                       -> exits ATK5
#  Rc7bFreshStale  = the per-book rule reads stored equity again (lpEquity, no settle)              -> exits SE4, SE5, ATK5
#  Rc7bNoDebt      = the destination's bad debt is ignored by Rebalance                              -> exits BB4, BB4b
#  Rc7bRebalNoCap  = a stranger's Rebalance is not capped at the destination's deficit + debt        -> exits RB1, RB7
#  Rc7bRebalNoSig  = the LP key counts as the LP authority without its signature                     -> exits RB2b
#  Rc7bRebalNoSrc  = Rebalance does not keep the source at its rule                                  -> exits RB3
#  Rc7bNoTier2     = no tier-2 cure (source kept at its padded rule only)                            -> exits T24
#  Rc7bNoEscAuth   = the escrow's authority is not checked against rcPda (Core/SPL still refuse)     -> exits RB4 (error code)
#  Rc7bBookSwap    = bookIsLong swapped (hand-offs into the other book)                              -> exits PD4
#  Rc7bNetLoop1    = Net tries only the largest size (no q0-1 .. q0-12 candidates)                   -> exits OS4
#  Rc7bPadNoMin    = no padBps floor (pad < 100 admitted)                                            -> exits PF1, PF2, PF4
#  Rc7bPadNoMax    = no padBps ceiling                                                               -> exits PF5
#  Rc7bLpwOther    = LpWithdraw does not bind the other book to the cfg                              -> exits LW1
#  Rc7bBookNoBirth = InitBook without its post-CPI magic / owner check (expected EQUIVALENT: Core Op 5 sets both)
# Usage: ./make-variants-risk.sh [names...]   (builds build/risk_<variant>.so, log logs/elf-risk-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs, drop_from=None):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new,1)
    if drop_from:  # the mutant breaks a theorem about the mutated function: drop that theorem block (up to its `end`)
        i=s.index(drop_from); j=s.index('end '+drop_from.split()[1], i); s=s[:i]+'-- (mutant: '+drop_from+' dropped)\n'+s[j+len('end '+drop_from.split()[1]):]
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('RcNoGate', [("  if opening > 0 then\n    -- LevGuard D-j","  if false then -- (mutant: taker gate removed)\n    -- LevGuard D-j")])
variant('RcNoWGate', [("  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity","  -- (mutant: LP-side W gate removed)")])
variant('RcRatchetJump', [("  else if prevSlot + ep <= now then\n    storeU64 cData CfgOff.ceilX100 (if prev + 100 < target then prev + 100 else target)",
                            "  else if true then -- (mutant: no epoch wait, no +1x step)\n    storeU64 cData CfgOff.ceilX100 target")])
variant('RcEffRec', [("  let (taL, taR) ← legRaw takerData mid","  let (taL, taR) ← legPos takerData mData mid -- (mutant: effective records)"),
                     ("  let (tbL, tbR) ← legRaw tData mid","  let (tbL, tbR) ← legPos tData mData mid -- (mutant: effective records)"),
                     ("        legRaw (AccountView.dataPtr takerPfl) (← loadU64 cData CfgOff.marketId)","        legPos (AccountView.dataPtr takerPfl) (AccountView.dataPtr mkt) (← loadU64 cData CfgOff.marketId)")])
variant('RcSpreadExit', [("  let px := if exitQuote then mark","  let px := if false then mark -- (mutant: spread on covered exits)")])
_t0=src.index("/-- `dialsOk` admits only λ"); _t1=src.index("/-! ### Handlers -/")
variant('RcNoLamTie', [("  tieOk lam im fee &&\n","  (lam <= 100000) && -- (mutant: no λ·(im+fee) tie)\n"),
                       (src[_t0:_t1], "-- (mutant: theorem dialsOk_tie no longer holds; dropped)\n\n")])
variant('RcUncTol', [("  if !(gated opening unc) then\n    log64 EVT_FILL 0 cov rcL' rcS'","  if !(gated opening unc) || (taR == 0 && cov > 0 && unc <= 1) then -- (mutant: r2 tolerance)\n    log64 EVT_FILL 0 cov rcL' rcS'")])
variant('RcMixedAny', [("  let exitQuote := rValid && (rM >= tbR || burn <= rM)","  let exitQuote := rValid -- (mutant: mixed leg quoted at mark past its record)")])
# v7 (decision PROD-010, lane lean-risk-v7)
variant('Rc7NoLegMin',   [("  SolanaM.require (legMinOk taR) RErr.legMin","  -- (mutant: no min-leg check)")])
variant('Rc7NoBookIm',   [("  SolanaM.require (← booksCover cData mData lData sData mid effL effS rcL' rcS') RErr.bookIm","  -- (mutant: no per-book rule)")])
variant('Rc7NoBookLock', [("  SolanaM.require (← booksCover cData mData lData sData mid effL effS rcLraw rcSraw) RErr.oiLock","  -- (mutant: no per-book lock on LP withdrawal)")])
variant('Rc7NoPad',      [("  let pad ← loadU64 cData CfgOff.padBps\n","  let pad : UInt64 := 0 -- (mutant: pad ignored)\n")])
variant('Rc7GateExits',  [("def gated (opening unc : UInt64) : Bool := opening != 0 || unc != 0","def gated (_opening _unc : UInt64) : Bool := true -- (mutant: covered exits gated)")], drop_from="namespace ExitV7")
variant('Rc7OppAlways',  [("  let opp := useOpp oppOk simOk qty capT capOpp","  let opp := oppOk -- (mutant: always the opposite book)")])
variant('Rc7OppNoSim',   [("  let opp := useOpp oppOk simOk qty capT capOpp","  let opp := useOpp oppOk true qty capT capOpp -- (mutant: no simulation)")])
variant('Rc7NoOwnOnly',  [("  let oppOk := reducing && !ownOnly","  let oppOk := reducing -- (mutant: own-side flag ignored)")])
variant('Rc7Flags2',     [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xF8) == 0 -- (mutant: LIFT bit admitted)")], drop_from="namespace ExitV7")
variant('Rc7BookTwice',  [("  SolanaM.require (← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpShort)) RErr.bookMismatch","  -- (mutant: LP_S may be replaced)")])
variant('Rc7BookSame',   [("  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr lpS) (cData + CfgOff.lpPfl))) RErr.bookMismatch","  -- (mutant: LP_S may be LP_L)")])
variant('Rc7NetNoSim',   [("  let q ← if q0 == 0 then pure 0 else netLoop sim q0 0","  let q := q0 -- (mutant: Net without simulation)")])
# v7b (council lean-risk-r8 narrow round, lane lean-risk-v7b)
variant('Rc7bNetNoPost',  [("def netPostOk (booksOk : Bool) : Bool := booksOk","def netPostOk (_booksOk : Bool) : Bool := true -- (mutant: no Net post-check)")], drop_from="namespace ExitV7b")
variant('Rc7bFreshStale', [("def freshEquity (mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do\n  return (← freshState mData lpData mid).1",
                            "def freshEquity (_mData lpData : Ptr) (_mid : UInt64) : SolanaM UInt64 := lpEquity lpData -- (mutant: stored equity)")])
variant('Rc7bNoDebt',     [("  return (settledEq eq loss pp, settledDebt eq loss pp)","  return (settledEq eq loss pp, 0) -- (mutant: debt ignored)")])
variant('Rc7bRebalNoCap', [("  let a1 := if isLp then amount else (if amount < defi then amount else defi)","  let a1 := if isLp then amount else (if defi == defi then amount else amount) -- (mutant: stranger uncapped)")], drop_from="namespace ExitV7b")
variant('Rc7bRebalNoSig', [("(cData + CfgOff.lpAuth)) && (← AccountView.isSigner caller)","(cData + CfgOff.lpAuth)) -- (mutant: no signature)")])
variant('Rc7bRebalNoSrc', [("  a != 0 && a <= eqSrc && (eqSrc - a >= reqSrc || (eqDst < reqDst0 && eqSrc - a >= reqSrc0))","  a != 0 && a <= eqSrc && (reqSrc == reqSrc || reqSrc0 == reqSrc0 || eqDst == reqDst0) -- (mutant: source unchecked)")], drop_from="namespace ExitV7b")
variant('Rc7bNoTier2',    [("  a != 0 && a <= eqSrc && (eqSrc - a >= reqSrc || (eqDst < reqDst0 && eqSrc - a >= reqSrc0))","  a != 0 && a <= eqSrc && (eqSrc - a >= reqSrc || (eqDst < reqDst0 && eqSrc - a >= reqSrc && reqSrc0 == reqSrc0)) -- (mutant: no tier 2)")], drop_from="namespace ExitV7b")
variant('Rc7bNoEscAuth',  [("  requireKeyEq (AccountView.dataPtr escrow + 32) (AccountView.keyPtr rcPda) RErr.badPda","  -- (mutant: escrow authority unchecked)")])
variant('Rc7bBookSwap',   [("def bookIsLong (takerBuys opp : Bool) : Bool := if opp then takerBuys else !takerBuys","def bookIsLong (takerBuys opp : Bool) : Bool := if opp then !takerBuys else takerBuys -- (mutant: books swapped)")], drop_from="namespace ExitV7")
variant('Rc7bNetLoop1',   [("  let q ← if q0 == 0 then pure 0 else netLoop sim q0 0","  let q ← if q0 == 0 then pure 0 else (if (← simM1 sim 0 1 q0) then pure q0 else pure 0) -- (mutant: largest size only)")])
variant('Rc7bPadNoMin',   [("def padOk (pad : UInt64) : Bool := PAD_MIN <= pad && pad <= PAD_MAX","def padOk (pad : UInt64) : Bool := pad <= PAD_MAX -- (mutant: no floor)")], drop_from="namespace ExitV7b")
variant('Rc7bPadNoMax',   [("def padOk (pad : UInt64) : Bool := PAD_MIN <= pad && pad <= PAD_MAX","def padOk (pad : UInt64) : Bool := PAD_MIN <= pad -- (mutant: no ceiling)")], drop_from="namespace ExitV7b")
variant('Rc7bLpwOther',   [("  if isL then checkBooks book other cData else checkBooks other book cData\n  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized",
                            "  SolanaM.require (isL || (← pubkeyEq (AccountView.keyPtr book) (cData + CfgOff.lpShort))) RErr.bindMismatch -- (mutant: other book unbound)\n  SolanaM.require (!(← Core.Kernels.pubkeyIsZero (cData + CfgOff.lpAuth))) RErr.unauthorized")])
variant('Rc7bBookNoBirth',[("  SolanaM.require ((← loadU32 fData 0) == MAGIC_PORTFOLIO) RErr.birthMismatch\n  requireKeyEq (fData + PflOff.owner) (AccountView.keyPtr rcPda) RErr.birthMismatch\n",
                            "  let _ := fData -- (mutant: no birth check)\n")])
PY
: > logs/elf-risk-variants.log  # (one log per invocation)
for v in ${@:-RcNoGate RcRatchetJump RcNoWGate RcEffRec RcSpreadExit RcNoLamTie RcUncTol RcMixedAny Rc7NoLegMin Rc7NoBookIm Rc7NoBookLock Rc7NoPad Rc7GateExits Rc7OppAlways Rc7OppNoSim Rc7NoOwnOnly Rc7Flags2 Rc7BookTwice Rc7BookSame Rc7NetNoSim Rc7bNetNoPost Rc7bFreshStale Rc7bNoDebt Rc7bRebalNoCap Rc7bRebalNoSig Rc7bRebalNoSrc Rc7bNoTier2 Rc7bNoEscAuth Rc7bBookSwap Rc7bNetLoop1 Rc7bPadNoMin Rc7bPadNoMax Rc7bLpwOther Rc7bBookNoBirth}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  ./build-risk.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace\|deprecated\|Hint\|i̵\|^Note" >> logs/elf-risk-variants.log
done
grep -E "error|refinement" logs/elf-risk-variants.log
shasum -a 256 build/risk_*.so
