#!/bin/bash
# Run a companion e2e harness beside another certified build of Toly's six Lean ELFs (default: the a653dcf pin, the set devnet ran until 22 Dec 21:18Z; devnet runs 19499573 since then; release.json carries bad1b7b1: pass CORE_SRC).
# Usage: [CORE_SRC=<percolator-lean git checkout with build/>] ./e2e-on-core.sh <harness.sh> [label]   (harness env as usual)
# The Core set is named by CORE_SRC's commit (git rev-parse --short=7 HEAD), written into the `since` field of the six lines; the harness
# prints that name at step [1] (e2e/core-label.sh) and make-pins.mjs writes it as the pins file's rev. The run stops if CORE_SRC is not a
# git checkout, if Percolator/Verify differs from that commit, or if the caller's CORE_LABEL names another commit.
# The expected sha256 and size of each ELF are read from CORE_SRC/Percolator/Verify/TypedCertified<Program>.lean (expectedSha256Hex,
# expectedElfSize) into e2e/out/abi-core-<label>.ts (a copy of the CLI abi.ts with the six LEAN_CODE lines replaced); the harness hash-gates
# CORE_SRC/build against that file (step [1], make-pins.mjs) and the suites' C0 rows compare the deployed Core with the pins file it writes.
set -euo pipefail
H=$1; LABEL=${2:-final}; C=${C:-$(cd "$(dirname "$0")/.." && pwd)}
CORE_SRC=${CORE_SRC:-$HOME/leanmig/src/percolator-lean-a653dcf}
REV=$(git -C "$CORE_SRC" rev-parse --short=7 HEAD 2>/dev/null) || { echo "CORE_SRC $CORE_SRC is not a git checkout: no commit to name the Core set"; exit 1; }
[ -z "$(git -C "$CORE_SRC" status --porcelain -- Percolator/Verify)" ] || { echo "CORE_SRC Percolator/Verify differs from commit $REV"; exit 1; }
[ -z "${CORE_LABEL:-}" ] || [ "$CORE_LABEL" = "$REV" ] || { echo "CORE_LABEL=$CORE_LABEL but CORE_SRC is at $REV"; exit 1; }
ABI=$C/e2e/out/abi-core-$LABEL.ts; mkdir -p $C/e2e/out; cp $HOME/leanmig/src/percolator-cli/src/lean/abi.ts $ABI
for pf in percolator:Core oracle_adapter:OracleAdapter reward_module:RewardModule insurance_module:InsuranceModule oracle_amm_matcher:OracleAmmMatcher percolator_vault:PercolatorVault; do
  p=${pf%%:*}; T=$CORE_SRC/Percolator/Verify/TypedCertified${pf#*:}.lean
  n=$(sed -nE 's/.*def expectedElfSize : Nat := ([0-9]+).*/\1/p' $T | head -1)
  s=$(tr '\n' ' ' < $T | sed -nE 's/.*def expectedSha256Hex : String := *"([0-9a-f]{64})".*/\1/p' | head -1)
  [ -n "$n" ] && [ -n "$s" ] || { echo "cannot read the certified size / sha256 of $p from $T"; exit 1; }
  sed -i '' -E "s/^(  $p: \{ len: )[0-9_]+(, sha256: \")[0-9a-f]+(\", since: \")[0-9a-z]+\"/\1$n\2$s\3$REV\"/" $ABI
  grep -q "  $p: { len: $n, sha256: \"$s\"" $ABI || { echo "abi copy: $p line not replaced"; exit 1; }
done
export BUILD_DIR=$CORE_SRC/build PINS_ABI=$ABI
exec bash "$(dirname "$0")/$H" "$LABEL"
