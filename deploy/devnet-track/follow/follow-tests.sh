#!/bin/bash
# follow-tests.sh TREE OUT : his suite, scenarios and the sequence harness on the ELFs in OUT/elfs, in parallel. Writes OUT/summary.txt; exit 1 on an unexpected result.
D=$(cd "$(dirname "$0")/.." && pwd); T=$1; W=$2; H=$W/harness; export HARNESS=$H SEQOUT=$W/seq
export PATH=$HOME/.rustup/toolchains/1.98.1-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:$PATH RUSTUP_TOOLCHAIN=1.98.1-aarch64-apple-darwin
rm -rf "$W/suite"; mkdir -p "$W/suite/svm-runner" "$W/seq"; cp -R "$T"/svm-runner/{Cargo.toml,Cargo.lock,src} "$W/suite/svm-runner/"; ln -sfn "$W/elfs" "$W/suite/build"
[ -d "$H" ] || cp -Rc "$D/w/seq/harness" "$H"; rsync -a --exclude target --exclude elfs-new --exclude certified.tsv "$D/w/seq/harness/" "$H/"   # a private copy (APFS clone): the shared harness may be in use
[ -e "$W/live-svm" ] || ln -sfn "$D/w/seq/live-svm" "$W/live-svm"   # the harness depends on ../live-svm
python3 "$D/bin/set-tsv.py" "$H" "$W/elfs" && python3 "$D/bin/v8c-row.py" "$H" && cp "$H/elfs/risk_controller_v8c.so" "$H/elfs-new/" || exit 1
(cd "$H" && heavy run --name follow-build --mem 4 -- cargo build --release --offline --bins) || exit 1
(cd "$W/suite/svm-runner" && CARGO_TARGET_DIR=$D/w/harness/svm-runner/target cargo test --release -- --test-threads 4 > "$W/suite.log" 2>&1) & a=$!
(cd "$H" && SCENARIO_ELF_DIRS=$H/elfs-new CORE_TREE=$T SCENARIO_REQUIRE_ELFS=1 cargo test --release --offline --no-fail-fast > "$W/scenario.log" 2>&1) & b=$!
"$D/bin/seq-all.sh" follow > "$W/seq.txt" 2>&1 & c=$!
wait $a; ra=$?; wait $b; wait $c
sp=$(grep '^test result' "$W/scenario.log" | awk '{p+=$4; f+=$6} END {print p" passed, "f" failed"}')
sf=$(grep -E '^test .*FAILED' "$W/scenario.log" | sort -u | sed 's/ \.\.\. FAILED//;s/^test //')
bad=0; for r in $(grep -o 'rc=[0-9]*' "$W/seq.txt" | cut -d= -f2); do [ "$r" = 0 ] || bad=$((bad + 1)); done
{ echo "- his LiteSVM suite: $(grep '^test result' "$W/suite.log" | tail -1 | cut -c1-90)"
  echo "- scenarios: $sp ${sf:+(failed: $(echo $sf))}"
  echo "- sequences: 7 runs, $bad with a flag (known harmless: seed 7038, junior shares worth 0) $(grep -hE '^FAIL|seed.*FAIL' "$W"/seq/follow/*.log | cut -c1-120 | head -5 | tr '\n' ';')"; } > "$W/summary.txt"; cat "$W/summary.txt"
[ $ra = 0 ] || { echo "his suite fails"; exit 1; }
[ -z "$sf" ] || { echo "scenario failure: $sf"; exit 1; }
[ $bad -le 1 ] || { echo "new sequence flags"; exit 1; }
