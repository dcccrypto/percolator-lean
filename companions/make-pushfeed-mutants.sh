#!/bin/bash
# make-pushfeed-mutants.sh (add-on checklist item 4): build the automatic mutant set of Companions/PushFeed.lean.
# ci/gen_pushfeed_mutants.py lists every mutation site (guard deleted / branch forced / comparison boundary swapped) and writes one
# variant module per site into Companions/Variants/Pf/ (git-ignored). This script builds the ELF of each (lake build + lean-svm
# --certify, the recipe of build-pushfeed.sh) and writes one TSV row per mutant:  id  status  sha256  size  note
#   IDENTICAL   the mutant ELF is byte-identical to the head ELF (ci/pushfeed-elf-hashes.txt): the site does not change the program
#   DIFF        a different, certified ELF (the LiteSVM suite must kill it: ci/run-pushfeed-mutants.py)
#   BUILD-FAIL  Lean refuses the module (note: first error)
#   ELF-FAIL    the certifying compiler refuses the program (note: its message)
# Every lake build / lean-svm call runs through ~/orch-lab/bin/heavy (prio 5, 6 GB).
# Usage: ./make-pushfeed-mutants.sh OUT.tsv [ID...]      (default: every site; rows already in OUT.tsv are skipped; ELFs in build/pf-mut/)
set -uo pipefail; export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")"
OUT=$1; shift
HEAVY=${HEAVY:-$HOME/orch-lab/bin/heavy}
if [ -z "${PIN_DIR:-}" ] && [ -d ../src/percolator-lean-a653dcf ]; then PIN_DIR=$(cd ../src/percolator-lean-a653dcf && pwd); fi
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
BASE=$(awk '{print $1}' ci/pushfeed-elf-hashes.txt | grep -E '^[0-9a-f]{64}$' | head -1)
[ -n "$BASE" ] || { echo "ci/pushfeed-elf-hashes.txt has no sha256 row (format: sha256  size  path)" >&2; exit 2; }
mkdir -p Companions/Variants/Pf build/pf-mut; rm -f Companions/Variants/Pf/*.lean
python3 ci/gen_pushfeed_mutants.py Companions/PushFeed.lean Companions/Variants/Pf > build/pf-mut/sites.tsv
IDS=${*:-$(cut -f1 build/pf-mut/sites.tsv)}
touch $OUT
for id in $IDS; do
  grep -q "^$id	" $OUT && continue
  n=Gm$id; mod=Companions.Variants.Pf.$n
  if [ ! -f Companions/Variants/Pf/$n.lean ]; then echo "unknown mutant id $id" >&2; continue; fi
  if ! "$HEAVY" run --prio 5 --name pf-mut-$id --mem 6 -- lake build $mod > build/pf-mut/$n.log 2>&1; then
    e=$(grep -m1 -E "error" build/pf-mut/$n.log | cut -c1-200); printf '%s\tBUILD-FAIL\t-\t-\t%s\n' $id "$e" >> $OUT
  else
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
      "$HEAVY" run --prio 5 --name pf-mut-$id --mem 6 -- "$LSB" build $mod Companions.Variants.Pf$id.entrypoint -o build/pf-mut/$n.so --certify > build/pf-mut/$n.cert 2>&1
    if [ -s build/pf-mut/$n.so ]; then s=$(shasum -a 256 build/pf-mut/$n.so | cut -d' ' -f1); z=$(wc -c < build/pf-mut/$n.so | tr -d ' ')
      st=DIFF; [ "$s" = "$BASE" ] && st=IDENTICAL; printf '%s\t%s\t%s\t%s\t-\n' $id $st $s $z >> $OUT
      [ $st = IDENTICAL ] && rm -f build/pf-mut/$n.so
    else e=$(grep -m1 -iE "error|fail" build/pf-mut/$n.cert | cut -c1-200); printf '%s\tELF-FAIL\t-\t-\t%s\n' $id "$e" >> $OUT; fi
  fi
  rm -f build/pf-mut/$n.log build/pf-mut/$n.cert Companions/Variants/Pf/$n.lean .lake/build/lib/lean/Companions/Variants/Pf/$n.* .lake/build/ir/Companions/Variants/Pf/$n.* 2>/dev/null
done
