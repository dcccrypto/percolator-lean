#!/bin/bash
# make-launcher-mutants.sh (PROD-052 checklist item 4): build the automatic mutant set of Companions/Launcher.lean.
# ci/gen_launcher_mutants.py lists every mutation site (guard deleted / branch forced) and writes one variant module per site into
# Companions/Variants/Gm/ (git-ignored). This script builds the ELF of each (lake build + lean-svm --certify, the recipe of build.sh) and writes
# one TSV row per mutant:  id  status  sha256  size  note
#   IDENTICAL   the mutant ELF is byte-identical to the head ELF (ci/elf-hashes.txt): the site does not change the program
#   DIFF        a different, certified ELF (the e2e suites must kill it: e2e/run-launcher-mutants-e2e.py)
#   BUILD-FAIL  Lean refuses the module (note: first error; the proofs in the file are part of the build, so a broken plan* rule fails its theorem)
#   ELF-FAIL    the certifying compiler refuses the program (note: its message, e.g. TraceSpillSafe)
# Usage: ./make-launcher-mutants.sh OUT.tsv [ID...]      (default: every site; rows already in OUT.tsv are skipped; ELFs in build/gm/)
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")"
OUT=$1; shift
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
BASE=$(awk '{print $1}' ci/elf-hashes.txt | head -1)
mkdir -p Companions/Variants/Gm build/gm; rm -f Companions/Variants/Gm/*.lean
python3 ci/gen_launcher_mutants.py Companions/Launcher.lean Companions/Variants/Gm > build/gm/sites.tsv
IDS=${*:-$(cut -f1 build/gm/sites.tsv)}
touch $OUT
for id in $IDS; do
  grep -q "^$id	" $OUT && continue
  n=Gm$id
  if ! lake build Companions.Variants.Gm.$n > build/gm/$n.log 2>&1; then
    e=$(grep -m1 -E "error" build/gm/$n.log | cut -c1-200); printf '%s\tBUILD-FAIL\t-\t-\t%s\n' $id "$e" >> $OUT
  else
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
      "$LSB" build Companions.Variants.Gm.$n Companions.Variants.$n.entrypoint -o build/gm/$n.so --certify > build/gm/$n.cert 2>&1
    if [ -s build/gm/$n.so ]; then s=$(shasum -a 256 build/gm/$n.so | cut -d' ' -f1); z=$(wc -c < build/gm/$n.so | tr -d ' ')
      st=DIFF; [ "$s" = "$BASE" ] && st=IDENTICAL; printf '%s\t%s\t%s\t%s\t-\n' $id $st $s $z >> $OUT
      [ $st = IDENTICAL ] && rm -f build/gm/$n.so
    else e=$(grep -m1 -iE "error|fail" build/gm/$n.cert | cut -c1-200); printf '%s\tELF-FAIL\t-\t-\t%s\n' $id "$e" >> $OUT; fi
  fi
  rm -f build/gm/$n.log build/gm/$n.cert Companions/Variants/Gm/$n.lean .lake/build/lib/lean/Companions/Variants/Gm/$n.* .lake/build/ir/Companions/Variants/Gm/$n.* 2>/dev/null
done
