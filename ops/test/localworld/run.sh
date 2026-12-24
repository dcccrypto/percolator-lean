#!/bin/bash
# The monitor against a private local chain with the real programs: trades, a takeover, a bad debt, and every check shown red once.
#   L=<lane folder> [CORE=$L/rewrite/elfs-core] [ADDONS=$L/rewrite/elfs] [PORT=27500] [WORK=dir] ./run.sh
# Uses $L/rewrite/deploy (read only, copied into WORK), surfpool 1.10.0 on PORT/PORT+1/PORT+3. Stops its validator by PID. About 7 minutes. Never touches devnet.
set -euo pipefail
: "${L:?set L to the lane folder that holds rewrite/ and w/}"
HERE=$(cd "$(dirname "$0")" && pwd); OPS=$(cd "$HERE/../.." && pwd)
CORE=${CORE:-$L/rewrite/elfs-core}; ADDONS=${ADDONS:-$L/rewrite/elfs}; PORT=${PORT:-27500}; WORK=${WORK:-$(mktemp -d /private/tmp/monitor-world.XXXXXX)}
TSX=${TSX:-$HOME/leanmig/e2e/stack/node_modules/.bin/tsx}; SURF=${SURF:-$HOME/leanmig/tools/surfpool-1.10.0/surfpool}; FEATURES=${FEATURES:-$HOME/leanmig/e2e/live-features/surfpool-flags.sh}
URL=http://127.0.0.1:$PORT
mkdir -p "$WORK/deploy" "$WORK/keys" "$WORK/out" "$WORK/run"; chmod 700 "$WORK/keys"
rpc() { curl -s -m 3 -X POST -H 'content-type: application/json' "$URL" -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\"}"; }
rpc getHealth | grep -q ok && { echo "something already answers on $URL: choose another PORT"; exit 1; }
cp -R "$L/rewrite/deploy/src" "$L/rewrite/deploy/vendor" "$L/rewrite/deploy/package.json" "$WORK/deploy/"; ln -s "$L/w/rwsdk/lean/node_modules" "$WORK/deploy/node_modules"
cp "$HERE/scenario.ts" "$WORK/deploy/src/scenario.ts"
# a faster ETH market for the scenario (50 bps per price update instead of 6): the test moves its price by 13%
sed -i '' 's|{ symbol: "ETH", feed: "ETH", ...base },|{ symbol: "ETH", feed: "ETH", ...base, maxMoveBps: 50n },|' "$WORK/deploy/src/lib/params.ts"
grep -q 'maxMoveBps: 50n' "$WORK/deploy/src/lib/params.ts" || { echo "params.ts changed: set ETH's maxMoveBps by hand"; exit 1; }
(cd "$WORK/run" && exec "$SURF" start --no-tui --no-deploy --offline --no-studio -s $((PORT + 3)) --tpu-quic-port 0 -p "$PORT" -w $((PORT + 1)) -k /dev/null --log-level warn $("$FEATURES" devnet) > "$WORK/run/surfpool.log" 2>&1) &
SURF_PID=$!; trap 'kill $SURF_PID 2>/dev/null || true' EXIT
for _ in $(seq 1 60); do rpc getHealth | grep -q ok && break; sleep 0.5; done
export RPC_PORT=$PORT STACK_KEYS=$WORK/keys STACK_OUT=$WORK/out
(cd "$WORK/deploy" && "$TSX" src/stack2.ts local --core="$CORE" --addons="$ADDONS" --budget=10 > "$WORK/out/stack2.log" 2>&1)
MANIFEST=$WORK/out/stack-manifest.public.json
scn() { local out; out=$(cd "$WORK" && "$TSX" "$WORK/deploy/src/scenario.ts" local "$@" --core="$CORE" --addons="$ADDONS") || { echo "$out" | tail -20; echo "scenario $* failed"; exit 1; }; echo "$out" | grep -v ' price:' || true; }
slot() { rpc getSlot | sed -E 's/.*"result":([0-9]+).*/\1/'; }
wait_slot() { while [ "$(slot)" -lt "$1" ]; do sleep 3; done; }
health() { node -e 'const fs=require("fs"),n=Date.now()-1000*Number(process.argv[2]);fs.writeFileSync(process.argv[1],JSON.stringify({writtenAt:new Date(n).toISOString(),source:"lean-keeper",health:{code:0,reasons:[],rules:"rewrite-v1",mode:"live",uptimeSec:100}}))' "$WORK/run/health.json" "${1:-2}"; }
# expect <exit code> <pattern> <checks> [state file]: one pass of the real CLI; fails the run if the result is not the expected one
expect() {
  local want=$1 pattern=$2 checks=$3 state=${4:-$WORK/run/state.json} rc=0 out
  out=$(cd "$WORK/run" && node "$OPS/monitor/check.mjs" --manifest "$MANIFEST" --rpc "$URL" --cluster localnet --once --show-ok --checks "$checks" --state-file "$state" --keeper-health-file "$WORK/run/health.json") || rc=$?
  echo "$out" | grep -E "worst=|^(CRIT|WARN)|^OK +(CONS|INTEG|KEEPER_POS|PRICE_OK)" | cut -c1-330
  [ "$rc" = "$want" ] && echo "$out" | grep -q "$pattern" || { echo "FAILED: wanted exit $want and $pattern, got exit $rc"; exit 1; }
}
ALL=conservation,freshness,state,integrity,keeper
echo "== core $(shasum -a 256 "$CORE/percolator.so" | cut -c1-16) work $WORK"
echo "== trades"; scn trade | tail -3; health; expect 0 CONS_OK $ALL
echo "== price down 7%: two positions below maintenance"; scn move 700; health; expect 0 KEEPER_POSITIONS_OK conservation,keeper
FIRST=$(slot)
echo "== takeover of one"; scn takeover | grep -E "takeover|t1:"; health; expect 0 CONS_OK conservation,keeper
echo "== nobody takes the other over"; wait_slot $((FIRST + 450)); scn keep > /dev/null; wait_slot $((FIRST + 800)); health; expect 2 "CRIT KEEPER_TAKEOVER_OPEN" keeper,conservation
echo "== price down 13%, bad debt, liquidation"; scn move 1300 | grep -E "ETH|t2:"; scn liquidate | grep -E "bad debt|vault"; health; expect '0' CONS_OK conservation
echo "== RED: one unit missing from the vault"; scn vault -1; expect 2 "CRIT CONS_VAULT_SHORT" conservation; scn vault 1; expect 0 CONS_OK conservation
echo "== RED: one wrong program byte"; scn elfbyte percolator; expect 2 "CRIT INTEG_HASH_MISMATCH" integrity "$WORK/run/state-integrity-1.json"; scn elfbyte percolator; expect 0 "10/10" integrity "$WORK/run/state-integrity-2.json"
echo "== RED: paused relay"; scn halt ETH 1; expect 2 "CRIT RELAY_HALTED" state; scn halt ETH 0; expect 0 STATE_SUMMARY state
echo "== RED: dead keeper (health file 10 minutes old)"; health 600; expect 2 "CRIT KEEPER_FILE_STALE" keeper; health
echo "== RED: old price (no crank for more than maxStaleness)"; scn keep > /dev/null; LAST=$(slot); wait_slot $((LAST + 660)); health; expect 2 "CRIT PRICE_STALE_PAST_MAX" freshness
echo "== ALL AS EXPECTED"
