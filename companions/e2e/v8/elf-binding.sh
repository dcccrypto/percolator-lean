#!/bin/bash
# Evidence binding (pre-council gate G3): print the full sha256 + size of every ELF a v8 RC e2e run loads (Core, its 5 deps, the RC)
# and of the test file and the RC client files it imports. Usage: elf-binding.sh TAG [RISK_SO] [TEST (relative to e2e/)] [ELF_DIR]
# ELF_DIR (default: Core = the bp1223 pin build (4458ccbe) via CORE_DIR; the 5 deps = Toly's d8dee78 build. The default dir is the one e2e-risk-v8.sh copies from; it must be built, else the core line prints MISSING. Pass ELF_DIR or CORE_DIR to bind an exact set).
C=$(cd "$(dirname "$0")/../.." && pwd); TAG=${1:-bind}; RSO=${2:-$C/build/risk_controller.so}; T=${3:-v8/risk-v8-e2e.ts}; DIR=${4:-}
CORE_DIR=${CORE_DIR:-$HOME/leanmig/src/percolator-lean-bp1223/build}; OLD_DIR=$HOME/leanmig/src/percolator-lean-d8dee78/build
line() { [ -f "$2" ] && printf '%s %-6s %s %8s B %s\n' "$TAG" "$1" "$(shasum -a 256 "$2" | cut -c1-64)" "$(wc -c < "$2" | tr -d ' ')" "$2" || printf '%s %-6s MISSING %s\n' "$TAG" "$1" "$2"; }
if [ -n "$DIR" ]; then line core $DIR/percolator.so; for p in oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do line dep $DIR/$p.so; done
else line core $CORE_DIR/percolator.so; for p in oracle_adapter reward_module insurance_module oracle_amm_matcher percolator_vault; do line dep $OLD_DIR/$p.so; done; fi
line rc "$RSO"
line test $C/e2e/$T
for f in risk.ts risk-exit.ts risk-plan.ts risk-keeper.ts; do line client $C/client/$f; done
