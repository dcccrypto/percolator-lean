#!/bin/bash
# Test-only mutants of the BufferTranche v7 deposit price guard (lane beta/bt-text r13, council lean-buffertranche-r12 veto A5, decision PROD-028). Local simnet only.
#  Bt13NoGuard   `requirePriceGuard` is not called                   -> btranche-findings9 D1.inflation-refused, D1.boundary-over-refused (the victim's deposit lands)
#  Bt13Tol10     the tolerance is 10 bp (r * 1000 <= credit * ss)    -> D1.boundary-over-refused (a loss of about 1.05 bp lands)
#  Bt13Tol0      zero tolerance (the residue must be 0)              -> D1.boundary-under-lands (a loss under 1 bp is refused)
#  Bt13NoStage2  the second `require` (t <= credit - qa * 10000) removed -> D1.boundary-stage2-refused (a deposit that only the second require refuses lands; r14, pre-review v7 MED-2)
#  Bt13NoStage1  the first `require` (qa <= credit / 10000) removed     -> D1.inflation-refused, D1.boundary-over-refused (r16, council r13 stated limit: with it gone,
#                `credit - qa * 10000` wraps in UInt64 when qa > credit / 10000, so the second require passes and the deposit lands)
#                NoStage1 vs Tol10 (both fail D1.boundary-over-refused): NoStage1 also fails D1.inflation-refused / victim-funds-intact and keeps D1.boundary-stage2-refused green
# Usage: ./make-variants-btranche-r13.sh   (build/btranche13_<name>.so); GEN_ONLY=1 writes the Companions/Variants/Bt13*.lean sources only.
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
CALL="      requirePriceGuard credit ss sv m\n"
variant('Bt13NoGuard', [(CALL, "      -- (mutant: no price guard)\n")])
variant('Bt13Tol10', [("  SolanaM.require (qa <= credit / 10000) BErr.priceGuard\n  let t ← mulDiv64Ceil (r % ss) 10000 ss\n  SolanaM.require (t <= credit - qa * 10000) BErr.priceGuard\n",
                       "  SolanaM.require (qa <= credit / 1000) BErr.priceGuard\n  let t ← mulDiv64Ceil (r % ss) 1000 ss\n  SolanaM.require (t <= credit - qa * 1000) BErr.priceGuard\n")])
variant('Bt13NoStage2', [("  let t ← mulDiv64Ceil (r % ss) 10000 ss\n  SolanaM.require (t <= credit - qa * 10000) BErr.priceGuard\n", "  -- (mutant: no second stage)\n")])
variant('Bt13NoStage1', [("  SolanaM.require (qa <= credit / 10000) BErr.priceGuard\n  let t ←", "  -- (mutant: no first stage)\n  let t ←")])
variant('Bt13Tol0', [("  SolanaM.require (qa <= credit / 10000) BErr.priceGuard\n", "  SolanaM.require (r == 0) BErr.priceGuard\n  SolanaM.require (qa <= credit / 10000) BErr.priceGuard\n")])
PY
[ -n "${GEN_ONLY:-}" ] && exit 0
for v in ${BT13V:-Bt13NoGuard Bt13Tol10 Bt13Tol0 Bt13NoStage2 Bt13NoStage1}; do
  n=btranche13_$(echo ${v#Bt13} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
