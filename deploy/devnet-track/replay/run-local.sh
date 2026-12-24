#!/bin/bash
# run-local.sh : full rehearsal on a local validator holding the devnet snapshot: check, prepare, cutover, verify, rollback, cutover again, and the refusals
D=$(cd "$(dirname "$0")/.." && pwd); B=/Users/khubair/leanmig/tools/agave-4.4.2-dl/solana-release/bin; R=${R_DIR:-$D/rehearsal/local}; PORT=${PORT:-18899}   # a second run at the same time needs its own R_DIR and PORT (and PORT+51, +102..+142, +1001)
export PATH=~/.local/share/solana/install/active_release/bin:~/.cargo/bin:$PATH
rm -rf "$R/ledger" "$R/work" "$R/accounts"; mkdir -p "$R/accounts" "$R/mig"; [ -f $R/auth.json ] || $B/solana-keygen new --no-bip39-passphrase --silent -o $R/auth.json > /dev/null
A=$($B/solana --config /dev/null address -k $R/auth.json)
# the shipped migrator only obeys the devnet authority; the rehearsal copy differs in that one constant
cp -R $D/migrate/vault-grow/{Cargo.toml,Cargo.lock,src} $R/mig/
python3 - "$A" "$R/mig/src/lib.rs" "$D" "$R" <<'P'
import sys,re,json
a,f,D,R=sys.argv[1:]; AL='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'; i=0
for c in a: i=i*58+AL.index(c)
s=open(f).read(); s,n=re.subn(r'AUTHORITY: Pubkey = \[[^\]]*\]','AUTHORITY: Pubkey = '+str(list(i.to_bytes(32,'big'))),s); assert n==1; open(f,'w').write(s)
import os; import base64; S=json.load(open(os.environ.get('SNAP') or D+'/rehearsal/devnet-snap.json'))['accounts']
for k,x in S.items(): json.dump({'pubkey':k,'account':{'lamports':x['lamports'],'data':[x['data'],'base64'],'owner':x['owner'],'executable':False,'rentEpoch':18446744073709551615}},open(f'{R}/accounts/{k}.json','w'))
P
$D/migrate/vault-grow/build.sh $R/mig > $R/mig/build.log 2>&1 || { tail $R/mig/build.log; exit 1; }
OLD_ELFS=$(cd "$D" && cd "${OLD_ELFS:-w/seq/harness/elfs}" && pwd); rm -rf "$R/new"; mkdir -p "$R/new"; cp "${NEW_ELFS:-$D/rehearsal/elfs-final}"/*.so "$R/new/"   # a private copy: the set may be rebuilt meanwhile
export PLAN=$R/plan.tsv; python3 $D/upgrade/make-plan.py ~/leanmig/svc/lean-devnet/stack-manifest.public.json $OLD_ELFS $R/new $([ "${NOMIG:-0}" = 0 ] && echo $R/mig/out/vault_grow.so || echo none) $PLAN > /dev/null || exit 1
P=(); while IFS=$'\t' read -r n id os oz ns nz f; do case $n in \#*) continue;; esac; case " ${P[*]:-} " in *" $id "*) continue;; esac; w=$os; so=$OLD_ELFS; for o in $so/*.so; do [ "$(shasum -a 256 $o | cut -c1-64)" = $w ] && { P+=(--upgradeable-program $id $o $A); break; }; done; done < $PLAN
$B/solana-test-validator --ledger $R/ledger --rpc-port $PORT --faucet-port $((PORT + 1001)) --gossip-port $((PORT + 101)) --dynamic-port-range $((PORT + 102))-$((PORT + 142)) --mint $A --account-dir $R/accounts "${P[@]}" --quiet > $R/validator.log 2>&1 & V=$!
trap 'kill $(jobs -p) ${CH:-} $V 2>/dev/null; wait 2>/dev/null' EXIT; trap 'exit 143' TERM INT
export RPC_URL=http://127.0.0.1:$PORT KEY=$R/auth.json WORK=$R/work CLUSTER=local
for i in $(seq 60); do curl -s --max-time 1 $RPC_URL -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getSlot"}' | grep -q '"result":[1-9]' && break; kill -0 $V 2>/dev/null || { tail -5 $R/validator.log; exit 1; }; sleep 0.5; done
# GATEWAY=1: everything but the bulk buffer writes goes through the devnet gateway's own code, with its request limits and without a websocket
if [ "${GATEWAY:-0}" = 1 ]; then node $D/rehearsal/gateway-local.mjs $((PORT + 51)) $RPC_URL > $R/gateway.log 2>&1 & export W_URL=$RPC_URL RPC_URL=http://127.0.0.1:$((PORT + 51))/pusher PAR=4; for i in $(seq 40); do curl -s --max-time 2 http://127.0.0.1:$((PORT + 51))/health | grep -q ok && break; sleep 0.5; done; fi
U=${UPGRADE_SH:-$D/upgrade/upgrade.sh}; st() { local want=$1; shift; local t=$(date +%s); "$@" > $R/step.log 2>&1 & CH=$!; wait $CH; local r=$?; CH=; [ $r = $want ] && x=PASS || { x=FAIL; F=1; }; echo "$x [$(($(date +%s)-t))s] rc=$r ${SERVICES_STOPPED:+(services stopped) }${@: -1}: $(tail -1 $R/step.log | cut -c1-170)"; [ $x = PASS ] || tail -12 $R/step.log; }
F=0
st 0 $U check; st 0 $U verify-old; st 2 $U verify; st 2 $U cutover; st 0 $U prepare; st 0 $U prepare; export SERVICES_STOPPED=yes; st 0 $U cutover; grep -E "cutover done|vaults|tx " $R/work/run.log | tail -4 | cut -c1-120; st 0 $U verify; st 2 $U verify-old; st 0 $U cutover
st 0 $U rollback-prepare; st 0 $U rollback; st 0 $U verify-old; st 2 $U verify; st 0 $U check; st 0 $U prepare; st 0 $U cutover; st 0 $U verify
echo "failures: $F"; exit $F
