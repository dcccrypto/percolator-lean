#!/bin/bash
# certify-addon.sh PROGRAM (CI, from companions/): builds one add-on, certifies it with lean-svm and puts the program, the certificate
# log and the program's hash into certified/. Env: PIN_DIR = the Core tree. The CI cache of certified/ is keyed on the hash of this file.
set -euo pipefail
M=$1; E=$M; [ "$M" != RiskController ] || E=PoolOrders   # the entry point of risk_controller.so is in PoolOrders.lean, which imports RiskController.lean
so=$(echo "$M" | sed -E 's/([a-z])([A-Z])/\1_\2/g' | tr A-Z a-z).so
lake build "Companions.$E" | tail -20
S=$PIN_DIR/.lake/packages/lean-svm/.lake/build; mkdir -p certified
LEAN_PATH=$S/lib/lean:$PIN_DIR/.lake/build/lib/lean:.lake/build/lib/lean "$S/bin/lean-svm" build "Companions.$E" "Companions.$E.entrypoint" -o "certified/$so" --certify | tee certified/certify.log
(cd certified && sha256sum "$so" > "$so.sha256")
