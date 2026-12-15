#!/bin/bash
# Test-only mutants of Companions/RiskController.lean (v6) for fail-first (RED) evidence (local simnet only, never deployed elsewhere).
# Each removes ONE check; the rows it must turn RED (lane lean-risk-fix3 RESULT has the run logs):
#  RcNoGate      = the taker gate on the opening part is skipped (no capacity / dynamic IMR / age check)  -> main A2, B1, B3, N0, L1, L2, Y1
#  RcRatchetJump = the ratchet moves the stored ceiling straight to the target (no +1x per epoch)     -> main K0/K1
#  RcNoWGate     = the LP-side W gate is skipped                                                       -> exits K3, WD2, UC2; main X4, X4b, X6c, X9, Z2b
#  RcEffRec      = records measured in EFFECTIVE units again (r3 #1 bug: legPos instead of legRaw)      -> exits AD3b, AD4
#  RcSpreadExit  = covered exits quoted at mark ± spread again (r3 #3)                                 -> exits AP4
#  RcNoLamTie    = dialsOk without the λ·(im+fee) ≤ 1e8 tie (r3 #2)                                     -> exits TL1, TL2, TL3
#  RcUncTol      = the r2 "full close may exceed the record by 1" tolerance restored (r3 #4)            -> exits UC2
#  RcNoSplit     = reduce-only close-all does not send a split's first order (r4 #1)                  -> exits LDR7, LDR8
#  RcMixedAny    = a mixed leg's exit quoted at mark even past its record (r4 #5, Clerk C15)           -> exits MX2
#  RcNoRedQty    = the single order is not capped at the LP-absorb split (reduceQty, r4 #5)           -> exits SP2b, SP2c
#  RcNoImGate    = no lpImCovers (W growth and LP withdrawal, r4 #3)                                    -> exits TLB1, TLB3
#  v6 reserves (council lean-risk-r6, lane lean-risk-fix6; exits rows VX/R*/RB/RF/RU/RM/RW/RG/LFN):
#  RcFlags2      = Trade flags 2 admitted again (the removed LIFT; here: an ordinary fill)               -> LFN1
#  RcCureNoDust  = CURE without the LP-dust condition                                                   -> RB1, RG2
#  RcCureNoMin   = CURE without reserve cap >= RES_MIN                                                  -> RM1
#  RcCureAnyRes  = CURE from a reserve on either side: no same-side check, the reserve's cap read on its own side (Core's
#                  legCloseCap is 0 on the other side, K:1132, so the LP-side cap alone refuses it) and no OI-unchanged check
#                  (the three mask each other) -> RG3 (runs before RG1)
#  RcCureActive  = CURE off ACTIVE                                                                      -> RW1
#  RcSinkMax     = SINK without q <= SINK_MAX                                                           -> RB2
#  RcSinkAnyRes  = SINK into any reserve: no side check, no OI-unchanged, no post side check           -> RB3
#  RcSinkRec     = SINK does not lower the record by the covered burn                                  -> R1032.4, R1032.5
#  RcGiveNoDust  = GIVE without the own-dust condition                                                  -> RB4
#  RcGiveFloor   = GIVE without reserve cap > RES_FLOOR                                                 -> RF1
#  RcGiveNoCov   = GIVE into a dust leg the record does not cover                                       -> RU1
#  RcGiveActive  = GIVE off ACTIVE                                                                      -> RW2
#  RcResOwner    = a reserve need not be owned by rcPda                                                 -> RB6, RB8
#  RcResNotLp    = the LP may be named as a reserve                                                     -> RB5
#  RcSeedQty     = Seed without the per-call qty <= RES_SEED_MAX bound (else implied by the post-cap check) -> RB7c
#  RcSeedCap     = Seed without the post-fill reserve cap <= RES_SEED_MAX bound                         -> RB7b
# Usage: ./make-variants-risk.sh [names...]   (builds build/risk_<variant>.so, log logs/elf-risk-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new,1)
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
variant('RcUncTol', [("  if opening == 0 && unc == 0 then\n    log64 EVT_FILL 0 cov rcL' rcS'","  if opening == 0 && (unc == 0 || (taR == 0 && cov > 0 && unc <= 1)) then -- (mutant: r2 tolerance)\n    log64 EVT_FILL 0 cov rcL' rcS'")])
variant('RcNoSplit', [("            else if flags == 1 && kind == 1 then pure q1","            else if false then pure q1 -- (mutant: no split first order)")])
variant('RcMixedAny', [("  let exitQuote := rValid && (rM >= tbR || burn <= rM)","  let exitQuote := rValid -- (mutant: mixed leg quoted at mark past its record)")])
variant('RcNoRedQty', [("  if qty > capT then return qty\n  let cLP ← simCap","  if true then return qty -- (mutant: no reduceQty sizing)\n  let cLP ← simCap")])
variant('RcNoImGate', [("  if wa > wb then\n    SolanaM.require (← lpImCovers mData wa c) RErr.lpCapacity","  pure () -- (mutant: no lpImCovers gate on W growth)"),
                       ("  SolanaM.require (← lpImCovers mData w c) RErr.oiLock","  -- (mutant: no lpImCovers lock on LP withdrawal)")])
# v6 (council lean-risk-r6, lane lean-risk-fix6): reserve sites (ops 8-11) and the removed LIFT
variant('RcFlags2',     [("  SolanaM.require (flags <= 1) RErr.badParams","  SolanaM.require (flags <= 2) RErr.badParams -- (mutant: flags 2 admitted)")])
variant('RcCureNoDust', [('  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams','  SolanaM.require (cureOk active lR 0 (rR != 0 && rL == lL) rCap) RErr.badParams -- (mutant)')])
variant('RcCureNoMin',  [('  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams','  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) RES_MIN) RErr.badParams -- (mutant)')])
variant('RcCureAnyRes', [('  let rCap ← if rR == 0 then pure 0 else capOn mData rData mid lL','  let rCap ← if rR == 0 then pure 0 else capOn mData rData mid rL -- (mutant: reserve cap on its own side)'), ('  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams','  SolanaM.require (cureOk active lR lCap true rCap) RErr.badParams -- (mutant)'), ('  else cpiTrade percProg dex mkt res rcPda lpPfl rcPda 1 mark 0 0 (AccountView.keyPtr rcfg) bump\n  SolanaM.require ((← Market.get_oiLong mData) == oiL0 && (← Market.get_oiShort mData) == oiS0) RErr.badParams','  else cpiTrade percProg dex mkt res rcPda lpPfl rcPda 1 mark 0 0 (AccountView.keyPtr rcfg) bump\n  -- (mutant: no OI-unchanged check)')])
variant('RcCureActive', [('  SolanaM.require (cureOk active lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams','  SolanaM.require (cureOk true lR lCap (rR != 0 && rL == lL) rCap) RErr.badParams -- (mutant)')])
variant('RcSinkMax',    [('    SolanaM.require (sinkOk q tCap (rR == 0 || resSame)) RErr.badParams','    SolanaM.require (sinkOk (if q > SINK_MAX then 1 else q) tCap (rR == 0 || resSame)) RErr.badParams -- (mutant)')])
variant('RcSinkAnyRes', [('    SolanaM.require (sinkOk q tCap (rR == 0 || resSame)) RErr.badParams','    SolanaM.require (sinkOk q tCap true) RErr.badParams -- (mutant)'), ('  else cpiTrade percProg dex mkt takerPfl takerOwner res rcPda q mark trailStart (n - 9) key bump\n  SolanaM.require ((← Market.get_oiLong mData) == oiL0 && (← Market.get_oiShort mData) == oiS0) RErr.badParams','  else cpiTrade percProg dex mkt takerPfl takerOwner res rcPda q mark trailStart (n - 9) key bump\n  -- (mutant: no OI-unchanged check)'),
                         ("  SolanaM.require ((tR2 == 0 || tL2 == tL) && rR2 != 0 && rL2 == tL) RErr.badParams","  -- (mutant: no post side check)")])
variant('RcSinkRec',    [("    let cov := if rValid then (if burn < recM then burn else recM) else 0","    let cov : UInt64 := 0 -- (mutant: record not lowered)")])
variant('RcGiveNoDust', [('    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams','    SolanaM.require (giveOk active tR 0 (recM != 0 && recL == tL) resSame rCap) RErr.badParams -- (mutant)')])
variant('RcGiveFloor',  [('    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams','    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame (if rCap > 0 then RES_FLOOR + 1 else rCap)) RErr.badParams -- (mutant)')])
variant('RcGiveNoCov',  [('    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams','    SolanaM.require (giveOk active tR tCap true resSame rCap) RErr.badParams -- (mutant)')])
variant('RcGiveActive', [('    SolanaM.require (giveOk active tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams','    SolanaM.require (giveOk true tR tCap (recM != 0 && recL == tL) resSame rCap) RErr.badParams -- (mutant)')])
variant('RcResOwner',   [("  PortfolioHeader.require_owner d rcPdaKey RErr.resMismatch\n","  -- (mutant: reserve owner not checked)\n")])
variant('RcResNotLp',   [("  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr res) (cData + CfgOff.lpPfl))) RErr.resMismatch","  -- (mutant: the LP may be a reserve)")])
variant('RcSeedQty',    [("  SolanaM.require (qty > 0 && qty <= RES_SEED_MAX) RErr.badParams","  SolanaM.require (qty > 0) RErr.badParams -- (mutant)")])
variant('RcSeedCap',    [("  SolanaM.require (cB > 0 && cS > 0 && cB <= RES_SEED_MAX && cS <= RES_SEED_MAX) RErr.badParams","  SolanaM.require (cB > 0 && cS > 0) RErr.badParams -- (mutant)")])
PY
: > logs/elf-risk-variants.log  # (one log per invocation)
for v in ${@:-RcNoGate RcRatchetJump RcNoWGate RcEffRec RcSpreadExit RcNoLamTie RcUncTol RcNoSplit RcMixedAny RcNoRedQty RcNoImGate RcFlags2 RcCureNoDust RcCureNoMin RcCureAnyRes RcCureActive RcSinkMax RcSinkAnyRes RcSinkRec RcGiveNoDust RcGiveFloor RcGiveNoCov RcGiveActive RcResOwner RcResNotLp RcSeedQty RcSeedCap}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  ./build-risk.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace\|deprecated\|Hint\|i̵\|^Note" >> logs/elf-risk-variants.log
done
grep -E "error|refinement" logs/elf-risk-variants.log
shasum -a 256 build/risk_*.so
