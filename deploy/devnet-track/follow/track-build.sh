#!/bin/bash
# track-build.sh TREE elfs|proofs [THREADS] : certified ELFs (checked against the tree's own pins) or the whole proof library
export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=${3:-4}; set -o pipefail
D=$(cd "$(dirname "$0")/.." && pwd); T=$1; N=$(basename $T); cd $T || exit 2
if [ $2 = elfs ]; then
  lake build Percolator.Core.Dispatch Percolator.Matcher Percolator.OracleAdapter Percolator.RewardModule Percolator.InsuranceModule Percolator.PercolatorVault Percolator.EvilMatcher Percolator.LimitMatcher Percolator.OracleAmmMatcher Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule lean-svm:lean-svm > $D/logs/$N-elfs-lake.log 2>&1 || { grep -E '^✖|^error' $D/logs/$N-elfs-lake.log | head; echo "ELFS build FAILED"; exit 1; }
  mkdir -p build; S=.lake/packages/lean-svm/.lake/build; export LEAN_PATH=$S/lib/lean:.lake/build/lib/lean S D N
  sed -n '/^build Percolator/p' scripts/build-and-test.sh | xargs -P 2 -L 1 bash -c 'o=$(basename $5 .so); "$S/bin/lean-svm" "$@" > $D/logs/$N-cert-$o.log 2>&1; echo "certify $o exit=$?"' _
  python3 -B scripts/check_certified_artifacts.py --check-build-dir build; echo "ELFS check exit=$?"
else
  lake build Percolator Percolator.Core.Check Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck > $D/logs/$N-proofs.log 2>&1; r=$?
  grep -E '^✖|^error|sorryAx|declaration uses' $D/logs/$N-proofs.log | sort -u | head -40; tail -1 $D/logs/$N-proofs.log | cut -c1-200; echo "PROOFS lake exit=$r"
  [ $r = 0 ] && { lake env lean -DwarningAsError=true Percolator/Core/Check.lean > $D/logs/$N-check.log 2>&1; echo "Core/Check exit=$?"; lake env lean -DwarningAsError=true scripts/DispatchStatements.lean > $D/logs/$N-dispatch.log 2>&1; echo "DispatchStatements exit=$?"; }
fi
