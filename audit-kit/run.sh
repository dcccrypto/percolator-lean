#!/bin/bash
# audit-kit/run.sh SUITE [SECTION]: runs a suite of companions/e2e/rw on the program files in audit-kit/elfs (LiteSVM, local, no network)
K=$(cd "$(dirname "$0")" && pwd); export CORE_DIR=$K/elfs CORE_SO=$K/elfs/percolator.so OURS_DIR=$K/elfs RISK_SO=$K/elfs/risk_controller.so LTV_SO=$K/elfs/long_tail_vault.so
S=$K/../src/percolator-lean-a653dcf # the Core's source: some suites read its record layout
[ -f "$S/Percolator/Records.lean" ] || { rm -f "$S"; mkdir -p "$K/../src"; git clone -q --depth 1 -b rw/closed-dex https://github.com/dcccrypto/percolator-lean "$S" || exit 2; }
cd "$K/../companions" || exit 2; [ -d node_modules ] || npm ci || exit 2
ONLY=$2 e2e/rw/run.sh "$1"
