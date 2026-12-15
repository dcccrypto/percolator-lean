#!/bin/bash
# Test-only mutants of Companions/RiskController.lean (v4) for fail-first (RED) evidence (local simnet only, never deployed elsewhere).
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
variant('RcNoImGate', [("  if wa > wb then\n    SolanaM.require (← lpImCovers mData wa c) RErr.lpCapacity","  -- (mutant: no lpImCovers gate on W growth)"),
                       ("  SolanaM.require (← lpImCovers mData w c) RErr.oiLock","  -- (mutant: no lpImCovers lock on LP withdrawal)")])
PY
: > logs/elf-risk-variants.log  # (one log per invocation)
for v in ${@:-RcNoGate RcRatchetJump RcNoWGate RcEffRec RcSpreadExit RcNoLamTie RcUncTol RcNoSplit RcMixedAny RcNoRedQty RcNoImGate}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  ./build-risk.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace\|deprecated\|Hint\|i̵\|^Note" >> logs/elf-risk-variants.log
done
grep -E "error|refinement" logs/elf-risk-variants.log
shasum -a 256 build/risk_*.so
