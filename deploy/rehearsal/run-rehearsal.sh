#!/bin/bash
# Local-validator rehearsal of the deploy procedure: BetaGate (burn), Launcher (Squads stand-in = throwaway key), oracle_adapter (Core, maxLen 1.25x).
# Runs the EXACT commands printed by plan.mjs (via exec-plan.mjs), then verify-onchain (PASS), then tamper + negatives (FAIL expected).
# Never touches a public cluster; refuses unless the RPC is 127.0.0.1. Keypairs live in a mktemp dir that is deleted at the end.
# Usage: deploy/rehearsal/run-rehearsal.sh [LOG_DIR]      (needs ~/leanmig/tools/agave-4.4.2-dl, node >= 20, certified ELFs findable via release.json localHints)
set -uo pipefail
REPO=$(cd "$(dirname "$0")/../.." && pwd); cd "$REPO"
LOGDIR=${1:-$REPO/deploy/rehearsal}; mkdir -p "$LOGDIR"
AGAVE=${AGAVE:-$HOME/leanmig/tools/agave-4.4.2-dl/solana-release/bin}
RPC_PORT=${RPC_PORT:-18899}; U=http://127.0.0.1:$RPC_PORT
W=$(mktemp -d /tmp/rehearsal-XXXXXX); VPID=""
cleanup() { [ -n "$VPID" ] && kill "$VPID" 2>/dev/null; sleep 1; rm -rf "$W"; echo "cleanup: validator pid $VPID stopped, $W removed"; }
trap cleanup EXIT
export PATH=$AGAVE:$PATH
SOL=$AGAVE/solana
# wait until the FINALIZED slot is newer than the confirmed slot seen now (so a just-landed upgrade is in the finalized view that verify reads).
# A fixed sleep is not enough on a loaded machine: the finalized view lagged more than 20 s in the 21 Dec re-run. verify treats a bytes difference as final.
WAIT_FINAL() { local s f i; s=$($SOL slot -u $U --commitment confirmed); echo "(waiting for the finalized slot to pass confirmed slot $s: verify reads finalized state, which lags a just-landed change by about 13 s)"; for i in $(seq 1 120); do f=$($SOL slot -u $U --commitment finalized); [ "$f" -gt "$s" ] && { echo "(finalized slot $f)"; return 0; }; sleep 1; done; echo "WARNING: finalized slot did not pass $s in 120 s"; return 1; }
RUN() { echo; echo "\$ $*"; "$@"; local c=$?; echo "[exit $c]"; return $c; }
exec > >(sed -E -e 's/^([a-z]+( [a-z]+){11})$/[seed phrase line scrubbed]/' -e "s|$HOME|~|g" | tee "$LOGDIR/rehearsal-localnet.log") 2>&1
{
echo "# rehearsal $(date -u +%FT%TZ)  cli: $($SOL --version)  node: $(node --version)"
echo "# repo head: $(git rev-parse --short HEAD 2>/dev/null)"
mkdir -p "$W/ledger" "$W/elfs"; : > "$LOGDIR/rehearsal-plan-exec.log"
solana-keygen new --no-bip39-passphrase --silent --outfile "$W/deployer.json"
solana-keygen new --no-bip39-passphrase --silent --outfile "$W/vault.json"
VAULT=$(solana-keygen pubkey "$W/vault.json"); DEPLOYER=$(solana-keygen pubkey "$W/deployer.json")
nice -n 10 solana-test-validator --ledger "$W/ledger" --reset --bind-address 127.0.0.1 --rpc-port "$RPC_PORT" --faucet-port $((RPC_PORT+2)) --gossip-port $((RPC_PORT+3)) --dynamic-port-range $((RPC_PORT+11))-$((RPC_PORT+41)) --mint "$DEPLOYER" > "$W/validator.log" 2>&1 &
VPID=$!; echo "validator pid $VPID rpc $U"
for i in $(seq 1 60); do $SOL genesis-hash -u $U >/dev/null 2>&1 && break; sleep 1; done
echo "genesis $($SOL genesis-hash -u $U)  balance $($SOL balance "$DEPLOYER" -u $U)"
echo; echo "== 0. stage certified ELFs (hash-compared) and derive the rehearsal release"
for n in betagate launcher oracle_adapter; do node deploy/compare-built.mjs --dir "$W/elfs" --stage-hints --only $n | tail -1; done
node deploy/rehearsal/make-rehearsal-release.mjs deploy/release.json "$VAULT" "$W/release.json"
RUN node deploy/check-release.mjs --release "$W/release.json" --allow-wallet-squads-target   # the local stand-in "vault" is a wallet; real releases must name a Squads vault PDA
RUN deploy/build-certified.sh --use-built "$W/elfs" --stage-hints
RUN node deploy/check-cluster.mjs --rpc $U --cluster localnet --elf-dir "$W/elfs" --release "$W/release.json"
echo; echo "== 1. plan (FINAL, priority fee 1,000,000 micro-lamports/CU so that fee lamports == CU limit)"
RUN node deploy/plan.mjs --cluster localnet --release "$W/release.json" --final-plan --priority-fee-microlamports 1000000 --rent-source rpc --rpc $U --out "$W/plan"
cp "$W/plan/PLAN.md" "$LOGDIR/PLAN-localnet-rehearsal.md"
echo; echo "== 1b. the same plan refuses to run against a non-local RPC (guard test)"
RUN node deploy/exec-plan.mjs --plan "$W/plan/plan.json" --work "$W" --rpc https://api.devnet.solana.com --elf-dir "$W/elfs" --release "$W/release.json"
echo; echo "== 1c. CLI 3.1.15 (client-side SBPFv3 check) rejects the certified ELF; agave 4.4.2 CLI accepts it"
RUN /opt/homebrew/bin/solana program write-buffer "$W/elfs/percolator_betagate.so" -u $U --keypair "$W/deployer.json"
echo; echo "== 2. run every step of plan.json (keygen, write-buffer, dump-hash, deploy, verify, authority, verify) + post-flight"
RUN node deploy/exec-plan.mjs --plan "$W/plan/plan.json" --work "$W" --rpc $U --elf-dir "$W/elfs" --release "$W/release.json" --init-keys --post --log "$LOGDIR/rehearsal-plan-exec.log"
echo; echo "== 3. fresh verify, strict (expects oracle_adapter to fail: maxLen 1.25x leaves a zero tail) then with --allow-zero-tail (expects PASS)"
RUN node deploy/verify-onchain.mjs --rpc $U --rpc2 $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority-from "$W/plan/plan.json"
RUN node deploy/verify-onchain.mjs --rpc $U --rpc2 $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority-from "$W/plan/plan.json" --allow-zero-tail
echo; echo "== 4. plan vs actual (tx counts, fees, CU)"
node -e 'const fs=require("fs"),cp=require("child_process");const w=process.argv[1];const b={};const ids=JSON.parse(fs.readFileSync(w+"/ids.json"));for(const n of Object.keys(ids))b[n]=cp.execFileSync("solana-keygen",["pubkey",w+"/buffer-"+n+".json"],{encoding:"utf8"}).trim();fs.writeFileSync(w+"/buffers.json",JSON.stringify(b))' "$W"
RUN node deploy/rehearsal/measure.mjs --rpc $U --plan "$W/plan/plan.json" --ids "$W/ids.json" --buffers "$W/buffers.json"
echo; echo "== 5. TAMPER: upgrade the Launcher (authority = the throwaway vault key) with a 1-byte-different binary, then verify must FAIL"
node -e '
const fs=require("fs");const b=Buffer.from(fs.readFileSync(process.argv[1]));
// flip one letter inside a long ASCII run in the second half of the file (a string constant; keeps the ELF loadable)
let at=-1,run=0;for(let i=Math.floor(b.length/2);i<b.length&&at<0;i++){if(b[i]>=0x61&&b[i]<=0x7a){run++;if(run>=8)at=i}else run=0}
if(at<0)throw new Error("no ASCII run found");console.log("string around offset",at,JSON.stringify(b.subarray(at-7,at+1).toString()));
b[at]=b[at]===0x61?0x62:0x61;fs.writeFileSync(process.argv[2],b);console.log("flipped one byte at offset",at,"of",b.length)' "$W/elfs/percolator_launcher.so" "$W/launcher-tampered.so"
LID=$(node -e 'console.log(JSON.parse(require("fs").readFileSync(process.argv[1])).launcher)' "$W/ids.json")
solana-keygen new --no-bip39-passphrase --silent --outfile "$W/tb1.json"; solana-keygen new --no-bip39-passphrase --silent --outfile "$W/tb2.json"; solana-keygen new --no-bip39-passphrase --silent --outfile "$W/tb3.json"; solana-keygen new --no-bip39-passphrase --silent --outfile "$W/tb4.json"
RUN $SOL program deploy "$W/launcher-tampered.so" --buffer "$W/tb1.json" --program-id "$LID" --upgrade-authority "$W/vault.json" --keypair "$W/deployer.json" -u $U
WAIT_FINAL
RUN node deploy/verify-onchain.mjs --rpc $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority-from "$W/plan/plan.json" --allow-zero-tail --retry-secs 60 --only launcher
echo; echo "== 5b. TAMPER 2: replace the Launcher with a different certified program (oracle_adapter ELF), verify must FAIL"
RUN $SOL program deploy "$W/elfs/oracle_adapter.so" --buffer "$W/tb2.json" --program-id "$LID" --upgrade-authority "$W/vault.json" --keypair "$W/deployer.json" -u $U
WAIT_FINAL
RUN node deploy/verify-onchain.mjs --rpc $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority-from "$W/plan/plan.json" --allow-zero-tail --retry-secs 60 --only launcher
echo; echo "== 5c. burned BetaGate cannot be upgraded by anyone (even with a funded key)"
BID=$(node -e 'console.log(JSON.parse(require("fs").readFileSync(process.argv[1])).betagate)' "$W/ids.json")
RUN $SOL program deploy "$W/launcher-tampered.so" --buffer "$W/tb3.json" --program-id "$BID" --upgrade-authority "$W/deployer.json" --keypair "$W/deployer.json" -u $U
echo; echo "== 5d. verify with the wrong expected authority must FAIL (BetaGate expected under the deployer, is burned)"
RUN node deploy/verify-onchain.mjs --rpc $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority "$DEPLOYER" --only betagate
echo; echo "== 6. recovery: re-upgrade the Launcher from the certified ELF (vault key), verify PASS again"
RUN $SOL program deploy "$W/elfs/percolator_launcher.so" --buffer "$W/tb4.json" --program-id "$LID" --upgrade-authority "$W/vault.json" --keypair "$W/deployer.json" -u $U
WAIT_FINAL
RUN node deploy/verify-onchain.mjs --rpc $U --rpc2 $U --release "$W/release.json" --program-id-map "$W/ids.json" --expect-authority-from "$W/plan/plan.json" --allow-zero-tail --retry-secs 60
echo; echo "== 7. ABORT DRILL (no priority fee): write the BetaGate buffer again from a no-priority plan, check chunk size / tx count, then roll it back with the plan's own rollback command"
RUN node deploy/plan.mjs --cluster localnet --release "$W/release.json" --final-plan --priority-fee-microlamports 0 --out "$W/plan0"
solana-keygen new --no-bip39-passphrase --silent --force --outfile "$W/buffer-betagate.json"
BAL0=$($SOL balance "$DEPLOYER" -u $U --lamports | awk '{print $1}')
RUN node deploy/exec-plan.mjs --plan "$W/plan0/plan.json" --work "$W" --rpc $U --elf-dir "$W/elfs" --release "$W/release.json" --only betagate --phases write-buffer
echo "{\"betagate\":\"$(solana-keygen pubkey "$W/buffer-betagate.json")\"}" > "$W/buffers0.json"
node -e 'const fs=require("fs");const p=JSON.parse(fs.readFileSync(process.argv[1]));p.programs=p.programs.filter(q=>q.name==="betagate");fs.writeFileSync(process.argv[2],JSON.stringify(p))' "$W/plan0/plan.json" "$W/plan0/plan-bg.json"
RUN node deploy/rehearsal/measure.mjs --rpc $U --plan "$W/plan0/plan-bg.json" --ids "$W/ids.json" --buffers "$W/buffers0.json" --only-buffer
echo "buffer account exists: $($SOL account "$(solana-keygen pubkey "$W/buffer-betagate.json")" -u $U 2>&1 | head -3 | tr '\n' ' ')"
RUN node deploy/exec-plan.mjs --plan "$W/plan0/plan.json" --work "$W" --rpc $U --elf-dir "$W/elfs" --release "$W/release.json" --only betagate --phases write-buffer --rollback
echo "buffer after rollback: $($SOL account "$(solana-keygen pubkey "$W/buffer-betagate.json")" -u $U 2>&1 | head -2 | tr '\n' ' ')"
echo "deployer balance change over the drill (lamports; negative = fees only, the buffer rent came back): $(( $($SOL balance "$DEPLOYER" -u $U --lamports | awk '{print $1}') - $BAL0 ))"
echo; echo "== done"
}
if grep -qE "^([a-z]+ ){11}[a-z]+$|seed phrase:" "$LOGDIR"/rehearsal-*.log 2>/dev/null; then echo "WARNING: a seed-phrase-like line is in the logs: delete them"; fi
sleep 1
