#!/bin/bash
# run.sh DIR PORT TICKS_PER_SLOT LABEL [N] : local chain (64 ticks = 400 ms, 38 = 240 ms), feed, three price servers, N orders. TICK: ms between two prices.
# NET, PEER, RPCD: one-way delays in ms (trader-server, server-server, server-chain). DOWN: this server is not there. VAL: solana-test-validator. ELFS: our programs, CORE_DIR: Core.
C=$(cd "$(dirname "$0")/../.." && pwd); D=$1; P=$2; K=$3; L=$4; N=${5:-100}; VAL=${VAL:-solana-test-validator}; export DIR=$D LABEL=$L N; mkdir -p $D; cd $C
b() { node_modules/.bin/esbuild $1 --bundle --platform=node --format=esm --packages=external --log-level=warning --outfile=e2e/rw/.$2.$P.mjs; }
b e2e/speed/dump.ts dump; b e2e/speed/feed.ts feed; b e2e/speed/measure.ts measure; b orders-server/server.ts server
rm -rf $D/snap $D/ledger; node e2e/rw/.dump.$P.mjs || exit 2
$VAL --reset --ledger $D/ledger --rpc-port $P --faucet-port $((P+2)) --gossip-port $((P+3)) --dynamic-port-range $((P+10))-$((P+45)) --bind-address 127.0.0.1 --quiet --ticks-per-slot $K --warp-slot $(node -p "JSON.parse(fs.readFileSync('$D/world.json')).slot+40") --account-dir $D/snap > $D/chain.log 2>&1 & pids=$!
trap "kill \$pids 2>/dev/null; wait 2>/dev/null; rm -rf $D/ledger $C/e2e/rw/.*.$P.mjs" EXIT
export RPC=http://127.0.0.1:$P WSS=ws://127.0.0.1:$((P+1))
for i in $(seq 100); do curl -s $RPC -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' | grep -q '"ok"' && break; sleep 0.3; done
PORT=$((P+4)) node e2e/rw/.feed.$P.mjs > $D/feed.log 2>&1 & pids="$pids $!"; sleep 1
S=""; for i in 0 1 2; do S="$S,ws://127.0.0.1:$((P+5+i))"; done; S=${S#,}; export SERVERS=$S
node -e '
const fs=require("fs"),e=process.env,w=JSON.parse(fs.readFileSync(e.DIR+"/world.json")),P=+process.argv[1];fs.writeFileSync(e.DIR+"/markets.json",JSON.stringify(w.markets));
for(const i of [0,1,2]){fs.writeFileSync(`${e.DIR}/key${i}.json`,JSON.stringify(w.pushers[i]),{mode:0o600});fs.writeFileSync(`${e.DIR}/s${i}.json`,JSON.stringify({idx:i,port:P+5+i,peers:e.SERVERS.split(","),rpc:e.RPC,wss:e.WSS,feed:`ws://127.0.0.1:${P+4}`,burst:1000,markets:`${e.DIR}/markets.json`,keys:w.keys,keyFile:`${e.DIR}/key${i}.json`,delay:{peer:+(e.PEER||0),rpc:+(e.RPCD||0)}}))}' $P
for i in 0 1 2; do [ "$i" = "$DOWN" ] && continue; CFG=$D/s$i.json node e2e/rw/.server.$P.mjs > $D/server$i.log 2>&1 & pids="$pids $!"; done
for t in $(seq 60); do [ $(cat $D/server*.log | grep -c " slot ") -ge ${UP:-3} ] && break; sleep 0.3; done
node e2e/rw/.measure.$P.mjs; r=$?; tail -n 3 $D/server*.log $D/feed.log | cut -c1-200; exit $r
