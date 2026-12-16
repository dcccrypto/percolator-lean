#!/bin/bash
# TEST-ONLY fixture (lane lean-ltv-fix3, council lean-ltv-r3 veto 1): RiskController v3 (git 8de02f03, ELF 8feb7658) + the RC-LTV-1
# EXIT LANE (spec risk-v22.md §5.2.1): LpWithdraw data[2] == 1 skips the RC's records lock (W <= N(C_after)); Core Op 7's own withdraw
# rule still applies. Everything else is RC v3 byte for byte. It exists to show the LTV v5 side of the interface end to end; the
# shipping RC (lane lean-risk-v8 or later) must implement the same gate before any root may set exitLane = 1. Never deployed outside
# the local simnet. Also rebuilds stock RC v3 from the same source (must reproduce 8feb7658).
# Usage: ./make-rc-exitlane-fixture.sh  -> build/rc_v3_stock.so, build/rc_v3_exitlane.so, logs/build-rc-fixture.log
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
git show 8de02f03:Companions/RiskController.lean > /tmp/rcv3-src.lean
python3 - <<'PY'
src=open('/tmp/rcv3-src.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:70]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('RcV3Stock', [])
variant('RcV3ExitLane', [(
"""  let amount ← loadU64 ix.ptr 8
  cpiWithdraw percProg dex lpPfl rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
  -- OI lock on the post-withdraw state
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lpPfl
  let (lL, lM) ← legPos lpData mData (← loadU64 cData CfgOff.marketId)
  let w ← wLive mData lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
  let c ← lpEquity lpData
  let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
  SolanaM.require (w <= nc) RErr.oiLock
  log64 EVT_LPWD amount c nc w
""",
"""  let amount ← loadU64 ix.ptr 8
  let gate ← loadU8 ix.ptr 2
  cpiWithdraw percProg dex lpPfl rcPda destTok mint vaultPda tokProg mkt amount (AccountView.keyPtr rcfg) bump
  if gate == 1 then
    -- RC-LTV-1 EXIT LANE (test fixture): no records / W gate for the lpAuth; Core Op 7's own withdraw rule held above
    log64 EVT_LPWD amount 1 n 0 -- (fixture) 1 = exit lane, n = accounts the RC received (the LTV's forwarded extras are observable)
  else
    log64 EVT_LPWD amount 0 n 0 -- (fixture) 0 = records gate, n = accounts the RC received
    -- OI lock on the post-withdraw state
    let mData := AccountView.dataPtr mkt
    let lpData := AccountView.dataPtr lpPfl
    let (lL, lM) ← legPos lpData mData (← loadU64 cData CfgOff.marketId)
    let w ← wLive mData lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)
    let c ← lpEquity lpData
    let nc ← nCap c (← loadU64 cData CfgOff.lambdaBps) (← Market.get_markPrice mData)
    SolanaM.require (w <= nc) RErr.oiLock
    log64 EVT_LPWD amount c nc w
""")])
PY
for v in RcV3Stock:rc_v3_stock RcV3ExitLane:rc_v3_exitlane; do ./build-risk.sh Companions.Variants.${v%%:*} ${v##*:}; done
