#!/bin/bash
# Print the surfpool flags that make a local simnet run the pinned live feature set of <net> (mainnet | devnet; default mainnet):
# `-f` for every live gate, `--disable-feature` for every gate surfpool 1.10.0 turns on by default that is not live on <net>.
# surfpool 1.10.0 already has SIMD-0460 and direct mapping by default; without these flags it lacks SIMD-0449
# (direct_account_pointers_in_program_input), rent 2575 lamports/byte, sha512 and disable_sbpf_v0_v1_v2_deployment.
# Use unquoted in bash: `$SURF start ... $(path/to/surfpool-flags.sh mainnet)`. Parity check: check-surfpool.sh.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); NET=${1:-mainnet}
[ -f "$D/$NET.txt" ] || { echo "surfpool-flags.sh: no pinned list $D/$NET.txt" >&2; exit 2; }
live() { grep -v '^#' "$D/$NET.txt" | awk 'NF{print $1}' | sort; }
dflt() { grep -v '^#' "$D/surfpool-1.10.0-default.txt" | awk 'NF{print $1}' | sort; }
live | sed 's/^/-f /' | tr '\n' ' '
comm -13 <(live) <(dflt) | sed 's/^/--disable-feature /' | tr '\n' ' '
echo
