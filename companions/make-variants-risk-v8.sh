#!/bin/bash
# Test-only mutants of Companions/RiskController.lean v8 (lane lean-risk-v8) for fail-first (RED) evidence (local simnet only, never
# deployed elsewhere). Each removes or weakens ONE v8 check; the rows of e2e/v8/risk-v8-e2e.ts it must turn RED:
#  Rc8NoRxGate     = post-fill gate without the receivers' gate (1037)                          -> BASE3
#  Rc8NoLpLock     = post-fill gate without the LP lock (1035)                                  -> LOCK1
#  Rc8NoLpwLock    = LpWithdraw (LP) without the LP lock (only W <= N)                          -> LOCK3
#  Rc8NoRxWdGate   = LpWithdraw (receiver) without the receiver gate                            -> LPW3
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
variant('Rc8NoRxWdGate', [("    SolanaM.require (← rxCovers mData (AccountView.dataPtr rxL) mid true) RErr.rxIm\n","    -- (mutant: no RX_L gate on withdraw)\n")])
variant('Rc8SplitAnyCase', [("  SolanaM.require (exitCase lpOpp q c == 5) RErr.splitFirst\n","  -- (mutant: Split in any case)\n")])
variant('Rc8SplitUnc', [("  SolanaM.require (burn != 0 && rM != 0 && rL == hL && burn <= rM) RErr.recMismatch","  SolanaM.require (burn != 0) RErr.recMismatch -- (mutant: uncovered Split)")])
variant('Rc8DrainCase5', [("  let qty ← if ec == 0 || ec == 3 then pure q","  let qty ← if ec == 0 || ec == 3 || ec == 5 then pure q -- (mutant)")])
variant('Rc8SplitNoRxGate', [("  SolanaM.require (← rxCovers mData (AccountView.dataPtr rxP) mid hL) RErr.rxIm\n","  -- (mutant: no post-Split receiver check)\n")])
variant('Rc8NoRxSWdGate', [("    SolanaM.require (← rxCovers mData (AccountView.dataPtr rxS) mid false) RErr.rxIm\n","    -- (mutant: no RX_S gate on withdraw)\n")])
variant('Rc8DrainNoLock', [("    SolanaM.require (← lpCovers cData mData lpData mid lL lM (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort)\n      rxLe rxSe) RErr.lpLock\n","    -- (mutant: no LP lock on Drain hand-offs)\n")])
variant('Rc8Flags4', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)")])
# the ELF of the same mutant (ExitV7.flags_admitted no longer holds: dropped so the module compiles)
variant('Rc8Flags4E', [("def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFE) == 0","def flagsOk (flags : UInt8) : Bool := (flags &&& 0xFA) == 0 -- (mutant: bit 2 admitted)"),
  ("/-- v8 flags: only reduce-only (bit 0) is admitted. -/\ntheorem flags_admitted : flagsOk 0 = true ∧ flagsOk 1 = true ∧ flagsOk 2 = false ∧ flagsOk 4 = false ∧\n    flagsOk 5 = false := by decide","-- (mutant: flags_admitted dropped)")])
variant('Rc8CaseNo5', [("  else if c + 2 <= q then 4\n  else 5","  else if c + 2 <= q then 4\n  else 3 -- (mutant: no case 5)")])
variant('Rc8SplitJ', [("def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 2 - c else q","def splitJ (q c : UInt64) : UInt64 := if c >= 4 then q + 1 - c else q -- (mutant)")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0
: > logs/elf-risk-v8-variants.log
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
for v in ${@:-Rc8NoRxGate Rc8NoLpLock Rc8NoLpwLock Rc8NoRxWdGate Rc8SplitAnyCase Rc8SplitUnc Rc8DrainCase5 Rc8Flags4E Rc8NoRxSWdGate Rc8DrainNoLock Rc8SplitNoRxGate}; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  { lake build Companions.Variants.$v 2>&1 | grep -E "error" || true; \
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/$n.so 2>&1 | tail -2; } >> logs/elf-risk-v8-variants.log
done
grep -E "error" logs/elf-risk-v8-variants.log || true
shasum -a 256 build/risk_8*.so
