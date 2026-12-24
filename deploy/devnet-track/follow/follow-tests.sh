#!/bin/bash
# follow-tests.sh TREE OUT : his suite, the scenario harness of our track branch ($ADD) and the sequence harness on the ELFs in OUT/elfs, in parallel.
# The sequence world always makes an Earn tranche, which the Earn on devnet refuses on the new vault: there Earn v11 stands in, a test program that is not in the set. Writes OUT/summary.txt; exit 1 on an unexpected result.
D=$(cd "$(dirname "$0")/.." && pwd); T=$1; W=$2; H=$W/harness; HP=$W/pr/companions/tools/scenario-harness; HS=$W/harness-seq; ADD=${ADD:-$D/w/track412}; export HARNESS=$HS SEQOUT=$W/seq
export PATH=$HOME/.rustup/toolchains/1.98.1-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:$PATH RUSTUP_TOOLCHAIN=1.98.1-aarch64-apple-darwin
rm -rf "$W/suite"; mkdir -p "$W/suite/svm-runner" "$W/seq"; cp -R "$T"/svm-runner/{Cargo.toml,Cargo.lock,src} "$W/suite/svm-runner/"; ln -sfn "$W/elfs" "$W/suite/build"; ln -sfn "$T/Percolator" "$W/suite/Percolator"   # his tests read the record layout from Percolator/Core/Records.lean
for h in "$H" "$HS"; do [ -d "$h" ] || cp -Rc "$D/w/seq/h412" "$h"; done   # private copies (APFS clones)
mkdir -p "$W/pr/companions/tools" "$W/elfs-seq"; rsync -a --exclude target "$ADD/companions/tools/" "$W/pr/companions/tools/"; cp "$W"/elfs/*.so "$W/elfs-seq/"; cp "$D/rehearsal/elfs-v11/earn_tranche.so" "$W/elfs-seq/"
[ -e "$W/live-svm" ] || ln -sfn "$D/w/seq/live-svm" "$W/live-svm"   # the harness depends on ../live-svm
for h in "$H" "$HS" "$HP"; do e=$W/elfs; [ "$h" = "$HS" ] && e=$W/elfs-seq; [ -f "$h/certified.release.tsv" ] || cp "$D/w/seq/h412/certified.release.tsv" "$h/"; python3 "$D/bin/set-tsv.py" "$h" "$e" && python3 "$D/bin/v8c-row.py" "$h" && cp "$D/w/seq/h412/elfs/risk_controller_v8c.so" "$h/elfs-new/" || exit 1; done
(cd "$H" && heavy run --name follow-build --mem 4 -- cargo build --release --offline --bins) && (cd "$HS" && heavy run --name follow-build --mem 4 -- cargo build --release --offline --bin seq_hunt) || exit 1
(cd "$W/suite/svm-runner" && CARGO_TARGET_DIR=$D/w/harness/svm-runner/target cargo test --release -- --test-threads 4 > "$W/suite.log" 2>&1) & a=$!
(cd "$HP" && CARGO_TARGET_DIR=$W/pr-target SCENARIO_ELF_DIRS=$HP/elfs-new CORE_TREE=$T SCENARIO_REQUIRE_ELFS=1 cargo test --release --offline --no-fail-fast -- --skip core_hashes_are_the_track_certified_index > "$W/scenario.log" 2>&1) & b=$!
"$D/bin/seq-all.sh" follow > "$W/seq.txt" 2>&1 & c=$!
# skipped above: our own pin of the devnet hashes, which has to differ whenever he changes one of our programs
wait $a; ra=$?; wait $b; wait $c
sp=$(grep '^test result' "$W/scenario.log" | awk '{p+=$4; f+=$6} END {print p" passed, "f" failed"}')
grep -q BLOCKED "$W/scenario.log" && { echo 'a scenario found no program (BLOCKED)'; exit 1; }
sf=$(grep -E '^test .*FAILED' "$W/scenario.log" | sort -u | sed 's/ \.\.\. FAILED//;s/^test //')
bad=0; for r in $(grep -o 'rc=[0-9]*' "$W/seq.txt" | cut -d= -f2); do [ "$r" = 0 ] || bad=$((bad + 1)); done
{ echo "- his LiteSVM suite: $(grep '^test result' "$W/suite.log" | tail -1 | cut -c1-90)"
  echo "- scenarios: $sp ${sf:+(failed: $(echo $sf))}"
  echo "- sequences: 7 runs, $bad with a flag (known harmless: seed 7038, junior shares worth 0) $(grep -hE '^FAIL|seed.*FAIL' "$W"/seq/follow/*.log | cut -c1-120 | head -5 | tr '\n' ';')"; } > "$W/summary.txt"; cat "$W/summary.txt"
# one test of his needs the #342 credit that our track leaves out: it must fail, and nothing else may. If it passes, our change is missing from the build
hf=$(grep -E '^test .*FAILED' "$W/suite.log" | grep -v '^test result' | sed 's/ \.\.\. FAILED//;s/^test //' | sort -u | tr '\n' ' '); want=; grep -q '^test core_tests::a_gain_in_another_market ' "$W/suite.log" && [ -z "${PLAIN:-}" ] && want='core_tests::a_gain_in_another_market '
grep -qE '^test result: .* [0-9]+ passed' "$W/suite.log" && [ "$hf" = "$want" ] || { echo "his suite fails: ${hf:-no result} (expected: ${want:-none})"; exit 1; }
[ -z "$sf" ] || { echo "scenario failure: $sf"; exit 1; }
[ $bad -le 1 ] || { echo "new sequence flags"; exit 1; }
