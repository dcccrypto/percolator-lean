#!/bin/bash
# Test-only mutants of the v2 checks (council lean-buffertranche-r1 fixes) in Companions/BufferTranche.lean: each removes ONE new check, so
# the matching btranche-e2e.ts row must go RED (never deployed outside the local simnet).
#  BtNoExpiry      = a matured ticket never expires                                  -> X4.held-ticket-expired, K8.held-junior-ticket-expired
#  BtNoCap         = a senior exit pays the live value, not min(live, value at request) -> X6.alice-exit-capped
#  BtNoDeficit     = senior deposits accepted while the senior class has a deficit    -> L5.deposit-refused-while-deficit
#  BtNoPins        = InitTranche does not check the program-id pins                   -> B0.unpinned-im, B0.unpinned-launcher
#  BtNoFloors      = InitTranche does not enforce the v2 param floors                  -> B0.floor-*
#  BtNoPendCushion = the DepositSenior cushion counts junior capital queued to leave   -> K3b.cushion-excludes-pending-junior
#  BtDeadGain      = gains still accrue to the dead shares once every staker left      -> X11b.dead-shares-take-no-gain
# Usage: ./make-variants-btranche-v2.sh   (build/btranche_<variant>.so, logs/elf-btranche-variants-v2.log); RED: e2e/run-btranche-red.sh <variants>
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('BtNoExpiry', [("  SolanaM.require (now <= (← checkedAdd64 unlock (← loadU64 cData CfgOff.exitWindow))) BErr.ticketExpired\n","  -- (mutant: no expiry)\n")])
variant('BtNoCap', [("  let outVal := if live <= cap then live else cap\n","  let outVal := if live <= cap + live then live else cap\n")])
variant('BtNoDeficit', [("      SolanaM.require (claim <= sv) BErr.deficitOpen\n","      -- (mutant: deficit not checked)\n")])
variant('BtNoPins', [("  checkPins pins percProg imProg lProg progId\n","  -- (mutant: pins not checked)\n")])
variant('BtNoFloors', [("""  SolanaM.require (minBps >= MIN_JUNIOR_BPS && exitDly >= MIN_EXIT_DELAY && jDly >= exitDly && window >= 1 &&
    window <= (exitDly >>> 2)) BErr.badParams
""","  -- (mutant: no v2 floors)\n")])
variant('BtNoPendCushion', [("  requireRatio (jv - (if jp <= jv then jp else jv)) sv' (← loadU64 cData CfgOff.juniorMinBps)","  requireRatio (jv + 0 * jp) sv' (← loadU64 cData CfgOff.juniorMinBps)")])
variant('BtDeadGain', [("    if (← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES then\n      let r2 := if gain <= jdef then gain else jdef","    if (← loadU64 cData CfgOff.seniorShares) == 0 then\n      let r2 := if gain <= jdef then gain else jdef")])
PY
: > logs/elf-btranche-variants-v2.log
for v in BtNoExpiry BtNoCap BtNoDeficit BtNoPins BtNoFloors BtNoPendCushion BtDeadGain; do
  n=btranche_$(echo ${v#Bt} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace\|^⚠\|warning\|Hint\|Note\|linter\|^  [^a-z]" >> logs/elf-btranche-variants-v2.log
done
grep -c "refinement   : CERTIFIED" logs/elf-btranche-variants-v2.log
shasum -a 256 build/btranche_noexpiry.so build/btranche_nocap.so build/btranche_nodeficit.so build/btranche_nopins.so build/btranche_nofloors.so build/btranche_nopendcushion.so build/btranche_deadgain.so build/percolator_buffer_tranche.so
