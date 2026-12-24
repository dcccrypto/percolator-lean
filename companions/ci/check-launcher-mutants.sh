#!/bin/bash
# CI (PROD-052 checklist item 4): the automatic mutant set of Companions/Launcher.lean is complete and every mutant is killed.
#  1. ci/gen_launcher_mutants.py lists the mutation sites of the head file; the list must equal the first five columns of ci/launcher-mutants.tsv
#     (a guard or branch added or moved without a row fails here) and the table is bound to the sha256 of Launcher.lean.
#  2. every row has a kill class: KILLED-SUITE (an e2e suite failed a named row on the mutant ELF), KILLED-PROOF (Lean refused the module: a theorem of
#     the file fails), KILLED-COMPILER (the program code itself is refused: Lean fails to elaborate a program def, or the certifying compiler refuses the ELF), EQUIVALENT-ELF (the mutant ELF is byte-identical to the head ELF) or
#     EQUIVALENT-ARG (a written reason in ci/launcher-mutants-equivalent.tsv). SURVIVED, or a missing class, fails.
#  3. MUT_SAMPLE rows (default 24, spread over the table; MUT_ALL=1 for all) are rebuilt here and must give the table's ELF sha256 / outcome.
# The e2e kills (KILLED-SUITE) are produced by e2e/run-launcher-mutants-e2e.py on the mutant ELFs (needs surfpool: not run in CI); the table keeps
# the suite and one row that fails on the mutant and is green on the head ELF before and after it on the same simnet; every run line with all its
# failing rows is in e2e/out/launcher-mutants-quiet-r4.tsv, the counts per suite in e2e/out/launcher-mutants-summary.txt.
# Usage: ./ci/check-launcher-mutants.sh   (TABLE=<tsv> EQUIV=<tsv> for the negative tests; NOBUILD=1 skips step 3)
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
TABLE=${TABLE:-ci/launcher-mutants.tsv}; EQUIV=${EQUIV:-ci/launcher-mutants-equivalent.tsv}; fail=0
bad() { echo "FAIL: $*"; fail=1; }
LSHA=$(shasum -a 256 Companions/Launcher.lean | cut -d' ' -f1); ESHA=$(awk '{print $1}' ci/elf-hashes.txt | head -1)
[ "$(awk -F'\t' '$1=="#launcher_lean_sha256"{print $2}' $TABLE)" = "$LSHA" ] || bad "$TABLE is not bound to this Companions/Launcher.lean (sha256 $LSHA)"
[ "$(awk -F'\t' '$1=="#head_elf_sha256"{print $2}' $TABLE)" = "$ESHA" ] || bad "$TABLE is not bound to the head ELF $ESHA (ci/elf-hashes.txt)"
python3 ci/gen_launcher_mutants.py Companions/Launcher.lean /dev/null --list > /tmp/lm-sites.tsv || { echo "FAIL: generator"; exit 1; }
grep -v '^#' $TABLE | cut -f1-5 > /tmp/lm-table-sites.tsv
diff /tmp/lm-sites.tsv /tmp/lm-table-sites.tsv > /tmp/lm-diff.txt || { bad "mutation sites differ from the table ($(wc -l < /tmp/lm-diff.txt) diff lines; first: $(head -3 /tmp/lm-diff.txt | tr '\n' '|' | cut -c1-200))"; }
n=0; k=0
while IFS=$'\t' read -r id op fn line text cls sha ev; do
  n=$((n+1))
  case "$cls" in
    KILLED-SUITE) k=$((k+1)); case "$ev" in L:*|A:*|G[A-F]:*|G[A-F][0-9]:*|F[0-9]*:*|R:*|G:*|RI:*|FL:*) ;; *) bad "$id KILLED-SUITE without a suite:row evidence ($ev)";; esac; [ ${#sha} = 64 ] || bad "$id KILLED-SUITE without the mutant ELF sha256";;
    KILLED-PROOF|KILLED-COMPILER) k=$((k+1)); [ -n "$ev" ] || bad "$id $cls without the Lean/compiler message";;
    EQUIVALENT-ELF) [ "$sha" = "$ESHA" ] || bad "$id EQUIVALENT-ELF but sha256 != head ELF";;
    EQUIVALENT-ARG) r=$(awk -F'\t' -v i="$id" '$1==i{print $2}' $EQUIV); [ $(echo "$r" | wc -w) -ge 12 ] || bad "$id EQUIVALENT-ARG without a written reason (>= 12 words) in $EQUIV";;
    *) bad "$id has class '$cls' (SURVIVED or missing)";;
  esac
done < <(grep -v '^#' $TABLE)
# r1 finding 4: 007IF (dripPay num == 0 forced not taken) makes the statement of THEOREM 16a false, not only its proof (defs copied from the mutant)
lake env lean ci/launcher-mutant-007IF-stmt.lean > /tmp/lm-007if.txt 2>&1 || bad "007IF statement counterexample does not check: $(head -2 /tmp/lm-007if.txt)"
echo "launcher mutants: $n sites, $k killed, $((n-k)) equivalent; table bound to Launcher.lean ${LSHA:0:12} and head ELF ${ESHA:0:8}"
if [ -z "${NOBUILD:-}" ] && [ $fail = 0 ]; then
  S=${MUT_SAMPLE:-24}; step=$(( n / S )); [ $step -ge 1 ] || step=1; [ -n "${MUT_ALL:-}" ] && step=1
  ids=$(grep -v '^#' $TABLE | awk -F'\t' -v s=$step '(NR-1)%s==0{print $1}' | tr '\n' ' ')
  rm -f /tmp/lm-rebuilt.tsv; ./make-launcher-mutants.sh /tmp/lm-rebuilt.tsv $ids > /tmp/lm-build.log 2>&1
  m=0; while IFS=$'\t' read -r id st sha z note; do
    m=$((m+1)); want=$(awk -F'\t' -v i="$id" '$1==i{print $6 "\t" $7}' <(grep -v '^#' $TABLE)); wc=${want%%$'\t'*}; ws=${want##*$'\t'}
    case "$st" in DIFF) { [ "$wc" = KILLED-SUITE ] || [ "$wc" = EQUIVALENT-ARG ]; } && [ "$ws" = "$sha" ] || bad "$id rebuilt: DIFF $sha, table $wc $ws";;
      IDENTICAL) [ "$wc" = EQUIVALENT-ELF ] || [ "$wc" = EQUIVALENT-ARG ] || bad "$id rebuilt: ELF identical to head, table says $wc";;
      BUILD-FAIL) [ "$wc" = KILLED-PROOF ] || [ "$wc" = KILLED-COMPILER ] || bad "$id rebuilt: Lean refuses it, table says $wc";;
      ELF-FAIL) [ "$wc" = KILLED-COMPILER ] || bad "$id rebuilt: compiler refuses it, table says $wc";; esac
  done < /tmp/lm-rebuilt.tsv
  echo "rebuilt $m sampled mutants: outcome and ELF sha256 equal the table"
  [ "$m" -ge 1 ] || bad "the sample rebuilt nothing"
fi
[ $fail = 0 ] && echo "launcher mutants OK" || exit 1
