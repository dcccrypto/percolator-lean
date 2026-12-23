set -euo pipefail
mkdir -p build; cp ci-so/*.so build/
LSV=.lake/packages/lean-svm
lake build Percolator.Core.Dispatch Percolator.OracleAdapter Percolator.EwmaOracle lean-svm:lean-svm 2>&1 | tail -5
for x in Core.Dispatch:Core:percolator OracleAdapter:OracleAdapter:oracle_adapter EwmaOracle:EwmaOracle:ewma_oracle; do
  IFS=: read m e o <<<"$x"; rm -f build/$o.so
  LEAN_PATH="$LSV/.lake/build/lib/lean:.lake/build/lib/lean" $LSV/.lake/build/bin/lean-svm build Percolator.$m Percolator.$e.entrypoint -o build/$o.so >/tmp/$o.log 2>&1 || { tail -20 /tmp/$o.log; exit 1; }
done
sha256sum build/*.so; stat -c '%s %n' build/*.so
( cd svm-runner && cargo test --release -- --test-threads 4 ) 2>&1 | tee /tmp/suite.log | grep -E "^test result|FAILED|panicked|^---- |PASS|FAIL" | head -150
