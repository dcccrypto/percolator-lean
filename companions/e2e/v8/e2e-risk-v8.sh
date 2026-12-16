#!/bin/bash
# v8 e2e runner (lane lean-risk-v8): Toly's Core at a653dcf (percolator.so rebuilt and verified: sha256 a79323f1…, 113,664 B, the
# same bytes as percolator-cli 6f3bbe1 LEAN_CODE.percolator) + Toly's other five d8dee78 ELFs (unchanged programs; the Core ABI did
# not change between d8dee78 and a653dcf, only Kernels.closeSingleLegSide), deployed with HIS runbook, then OUR RiskController.
# Wraps ../e2e-risk.sh: a mixed BUILD_DIR (rebuildable, under e2e/out) and a pins file from a lane copy of abi.ts with only the
# percolator line replaced (the shared CLI worktree and ~/leanmig/src/percolator-cli are never edited).
# Usage: RISK_SO=<path> EXPECT_RISK_SHA=<sha> TEST=v8/risk-v8-e2e.ts ./e2e-risk-v8.sh [label]
set -uo pipefail
R=$HOME; C=${C:-$R/leanmig/companions-v8}; LABEL=${1:-v8}
CORE_DIR=${CORE_DIR:-$R/leanmig/src/percolator-lean-a653dcf/build}; OLD_DIR=$R/leanmig/src/percolator-lean-d8dee78/build
export CORE_SHA=${CORE_SHA:-a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26} CORE_LEN=${CORE_LEN:-113664} CORE_LABEL=${CORE_LABEL:-a653dcf}
MIX=$C/e2e/out/build-$CORE_LABEL${MIX_TAG:-}; rm -rf $MIX; mkdir -p $MIX   # MIX_TAG: a private copy for runs in parallel
for p in percolator oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do cp $OLD_DIR/$p.so $MIX/; done
cp $CORE_DIR/percolator.so $MIX/percolator.so
[ "$(shasum -a 256 $MIX/percolator.so | cut -c1-64)" = "$CORE_SHA" ] || { echo "Core ELF $CORE_DIR/percolator.so != $CORE_SHA"; exit 1; }
ABI=$C/e2e/out/abi-$CORE_LABEL${MIX_TAG:-}.ts
sed -E "s/^(  percolator: \{ len: )[0-9_]+(, sha256: \")[0-9a-f]+(\", since: \")[0-9a-z]+\"/\1$CORE_LEN\2$CORE_SHA\3$CORE_LABEL\"/" $R/leanmig/src/percolator-cli/src/lean/abi.ts > $ABI
grep -q "sha256: \"$CORE_SHA\"" $ABI || { echo "abi copy: percolator line not replaced"; exit 1; }
export BUILD_DIR=$MIX PINS_ABI=$ABI C
exec $C/e2e/e2e-risk.sh "$LABEL"
