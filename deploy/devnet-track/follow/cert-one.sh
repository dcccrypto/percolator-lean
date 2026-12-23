#!/bin/bash
# cert-one.sh NAME : certify one add-on (env C, PIN, L, D from build-comp.sh)
m=$1; W=$C; [ $m = EarnTranche ] && W=$C/earn-tranche; cd $W
[ -f .lake/build/lib/lean/Companions/$m.olean ] || { echo "SKIP $m (did not compile)"; exit 0; }
mkdir -p build; o=$(echo $m | sed -E "s/([a-z])([A-Z])/\1_\2/g" | tr A-Z a-z)
LEAN_PATH="$L/lib/lean:$PIN/.lake/build/lib/lean:.lake/build/lib/lean" "$L/bin/lean-svm" build Companions.$m Companions.$m.entrypoint -o build/$o.so --certify > ${CLOG:-$D/logs}/cert-$m.log 2>&1
echo "CERTIFY $m exit=$? $(shasum -a 256 build/$o.so 2>/dev/null | cut -c1-64) $(wc -c < build/$o.so 2>/dev/null) B"
