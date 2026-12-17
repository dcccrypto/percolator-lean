#!/bin/bash
# lane lean-earn-fix7: second certify loop (reverse order) for the v6f variants. Atomic writes (tmp + mv). At the meet
# point it stops the forward loop (make-variants.sh) and rebuilds the variant the forward loop was on, atomically.
cd ~/leanmig/companions/earn-tranche; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
cert() { local v=$1 so=build/t6_$(echo $1 | tr A-Z a-z).so
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o $so.rev.tmp --certify 2>&1 | grep -E "refinement|error|violation" | sed "s/^/$v: /"
  [ -s $so.rev.tmp ] && mv $so.rev.tmp $so; }
for v in $(ls Companions/Variants/*.lean | xargs -n1 basename | sed 's/\.lean$//' | sort -r); do
  so=build/t6_$(echo $v | tr A-Z a-z).so
  [ $so -nt /tmp/et7/v6f-start ] && { echo "meet at $v"; break; }
  cert $v
done
cur=$(ps -axo args | grep "lean-svm build Companions.Variants" | grep -v "rev.tmp\|grep" | head -1 | awk '{print $3}' | sed 's/Companions.Variants.//')
pkill -f "make-variants.sh" ; sleep 1; pkill -f "lean-svm build Companions.Variants.$cur " ; echo "stopped forward on $cur"
[ -n "$cur" ] && cert $cur
shasum -a 256 build/t6_*.so | wc -l
