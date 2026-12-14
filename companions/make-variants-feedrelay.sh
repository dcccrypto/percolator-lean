#!/bin/bash
# Test-only mutants of Companions/FeedRelay.lean for fail-first (RED) evidence; never deployed outside a local simnet:
#   stub      = before mode 1 existed (op 3 -> invalidInstruction): every FR-* row must go RED
#   nohaltpush= Push ignores the halt bit (R1 broken): H3 must go RED
#   nohaltcrank = Crank ignores the halt bit: FR-H1 must go RED
#   flipsign  = relayRateU64 pays the wrong side (F2 broken): FR-S1/S2/B1 sign rows must go RED
#   nocap     = fundE6 := raw (no min with Core's fundCap, F1 broken): FR-C2 must go RED (Core 104)
#   emptyfund = sends fundE6 = 1 on an empty market (F3 broken): every Z1 row must go RED (Core 104)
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
mk('NoCap',[("  let fundE6 := if raw < fundCap then raw else fundCap\n","  let fundE6 := raw\n",1)])
mk('EmptyFund',[("    if isEmpty || fundingCfg == 0 || rate == 0 || dtCap == 0 then pure 0","    if isEmpty then pure 1 else if fundingCfg == 0 || rate == 0 || dtCap == 0 then pure 0",1)])
PY
for v in ${@:-Stub NoHaltPush NoHaltCrank FlipSign NoCap EmptyFund}; do
  lake build Companions.Variants.FR$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.FR$v Companions.Variants.FR$v.entrypoint -o build/feedrelay_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/feedrelay_*.so
