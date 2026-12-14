#!/bin/bash
# Test-only mutants of Companions/BufferTranche.lean for fail-first (RED) evidence (never deployed outside the local simnet):
#  BtNoJuniorFirst  = a loss hits SENIOR first, junior last (waterfall inverted)       -> L1.junior-first, L2.* rows go RED
#  BtNoRatio        = the cushion rule is not enforced (deposit or junior exit)        -> S4.cushion-breached, K4.cushion-keeps-junior-in go RED
#  BtNoDelay        = exit tickets complete immediately (timer not checked)            -> X4.complete-before-delay, K3.junior-early go RED
#  BtNoCreator      = juniorOwner need not be the launcher record's creator            -> B0.junior-is-not-the-creator goes RED
#  BtNoPoolPin      = the IM pool is not bound to the cfg pin (Sync / every IM op)     -> S8.foreign-pool, S9.stranger-sync-foreign-pool go RED
#  BtNominalCredit  = the ledger credits the nominal amount, not the measured NAV gain -> J1.junior-deposited (IM's dead shares) goes RED
#  BtStub           = every instruction is a no-op that returns success                -> everything after B1 goes RED
# Usage: ./make-variants-btranche.sh   (builds build/btranche_<variant>.so, logs/elf-btranche-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:80]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('BtNoJuniorFirst', [("""    let dj := if jv <= loss then jv else loss
    storeU64 cData CfgOff.jv (jv - dj)
    storeU64 cData CfgOff.sv (← checkedSub64 sv (loss - dj))""","""    let ds := if sv <= loss then sv else loss
    storeU64 cData CfgOff.sv (sv - ds)
    storeU64 cData CfgOff.jv (← checkedSub64 jv (loss - ds))""")])
variant('BtNoRatio', [("""  if minBps > 0 then
    SolanaM.require (svAfter <= (← mulDiv64 jv 10_000 minBps)) BErr.ratioBreached""","""  if minBps > 0 then
    pure ()""")])
variant('BtNoDelay', [("  SolanaM.require ((← getSlot) >= (← loadU64 rData RecOff.unlock)) BErr.timerActive\n","  -- (mutant: timer not checked)\n"),
                      ("  SolanaM.require ((← getSlot) >= (← loadU64 cData CfgOff.jUnlock)) BErr.timerActive\n","  -- (mutant: timer not checked)\n")])
variant('BtNoCreator', [("  requireKeyEq (lData + LrecOff.creator) (AccountView.keyPtr jOwner) BErr.notJuniorOwner\n","  -- (mutant: creator not checked)\n")])
variant('BtNoPoolPin', [("  pin pool cData CfgOff.pool BErr.pinMismatch\n  pin mkt cData CfgOff.mkt BErr.pinMismatch\n  let v ← syncNow","  pin mkt cData CfgOff.mkt BErr.pinMismatch\n  let v ← syncNow"),
                        ("  pin pool cData CfgOff.pool BErr.pinMismatch\n  pin mkt cData CfgOff.mkt BErr.pinMismatch\n  pin dex","  pin mkt cData CfgOff.mkt BErr.pinMismatch\n  pin dex")])
variant('BtNominalCredit', [("  let credit ← checkedSub64 v1 v0 BErr.birthMismatch\n","  let credit := amount\n  let _ ← checkedSub64 v1 v0 BErr.birthMismatch\n")])
variant('BtStub', [("  if op == 0 then handleInit input","  if op == 99 then handleInit input"),("  else SolanaM.fail PErr.invalidInstruction\n\ndef entrypoint","  else pure ()\n\ndef entrypoint")])
PY
: > logs/elf-btranche-variants.log
for v in BtNoJuniorFirst BtNoRatio BtNoDelay BtNoCreator BtNoPoolPin BtNominalCredit BtStub; do
  n=btranche_$(echo ${v#Bt} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-btranche-variants.log
done
shasum -a 256 build/btranche_*.so build/percolator_buffer_tranche.so
