#!/usr/bin/env bash
# put.sh : puts the program OpeningStake on the public devnet, for the first time. Never mainnet (asked in every call).
#   look   what the chain has: program, buffer, SOL. Reads only, needs no key
#   dry    all that can be known before: the file, the lists, the cost, the loader's answer. Sends nothing, needs no upgrade key
#   put    says the cost, writes the buffer, reads it back, puts it in, reads the program back. Can be repeated: it goes on from what the chain has
#   tidy   closes a buffer that is left; its SOL comes back. It never touches the program
# put and tidy want WORD=yes and KEY=<file of the upgrade key>. It stops at anything it does not expect and says what is true then.
# env: WORK (own folder, keep it between the calls), RPC_URL, AUTH (upgrade key's address), PKEY (the new program's own key), SOLANA (CLI 4.4.2), WEB3
set -uo pipefail
NAME=opening_stake NS=e0e3b826ca7d9dfbcf8b0e8454d79362bc88192a68146cb3f0dfbf3f9c09f0b6 NZ=28672
H=$(cd "$(dirname "$0")" && pwd); CMD=${1:-look}; CLUSTER=${CLUSTER:-devnet}; FILE=$H/$NAME.so
case $CMD in look|dry|put|tidy) ;; *) sed -n 2,8p "$0"; exit 2;; esac
[ "$CLUSTER" = devnet ] && { [ -f "$H/here.sh" ] || { echo "STOP: $H/here.sh is missing"; exit 2; }; . "$H/here.sh"; }
for v in RPC_URL AUTH PKEY WORK WEB3; do [ -n "${!v:-}" ] || { echo "STOP: $v is not set"; exit 2; }; done; S=${SOLANA:-solana}
mkdir -p "$WORK/tmp" "$WORK/keys" && chmod 700 "$WORK" "$WORK/keys"; CFG=$WORK/solana.yml; [ -f "$CFG" ] || : > "$CFG"
log() { echo "$(date -u +%T) $*" | tee -a "$WORK/run.log"; }; NOW="Nothing was changed by this call."; die() { log "STOP: $* ${NOW}"; exit 2; }
# one call at a time; chain.mjs looks at the mark before every send, so what a killed call left running sends nothing more
LOCK=$WORK/lock; if ! mkdir "$LOCK" 2>/dev/null; then p=$(cut -d' ' -f1 "$LOCK/pid" 2>/dev/null); [ -n "$p" ] && ps -o stat= -o command= -p "$p" 2>/dev/null | grep -v '^Z' | grep -q 'put\.sh' && { echo "STOP: another call is running (pid $p)"; exit 2; }; fi
mkdir -p "$LOCK"; RUN="$$ $RANDOM$RANDOM$RANDOM"; echo "$RUN" > "$LOCK/pid" || { echo "STOP: cannot write $LOCK/pid"; exit 2; }
mine() { [ "$(cat "$LOCK/pid" 2>/dev/null)" = "$RUN" ]; }; CHILD=; trap '[ -n "$CHILD" ] && kill "$CHILD" 2>/dev/null; mine && rm -rf "$LOCK"' EXIT; trap 'exit 130' INT TERM HUP
export WORK RPC_URL AUTH WEB3 PKEY RUN
sol() { "$S" --config "$CFG" -u "$RPC_URL" "$@"; }; chain() { node "$H/chain.mjs" "$@"; }; sha() { shasum -a 256 "$1" 2>/dev/null | cut -c1-64; }
lim() { local s=$1 c n=0; shift; "$@" & c=$!; CHILD=$c; while kill -0 $c 2>/dev/null; do [ $n -ge "$s" ] && { kill $c 2>/dev/null; sleep 2; kill -9 $c 2>/dev/null; break; }; sleep 1; n=$((n + 1)); done; wait $c; n=$?; CHILD=; return $n; }
q() { curl -s --max-time 30 "$RPC_URL" -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}"; }
num() { local v t; for t in 1 2 3 4 5 6; do v=$(q "$1" "$2" | sed -n "s/.*\"$3\": *\([0-9][0-9]*\).*/\1/p"); [ -n "$v" ] && { echo "$v"; return; }; sleep 2; done; return 1; }
inSol() { awk -v l="${1:-0}" 'BEGIN{printf "%.5f", l/1e9}'; }
# is FILE = our program, followed by zeros only?
is() { [ "$(head -c $NZ "$1" | shasum -a 256 | cut -c1-64)" = $NS ] && [ "$(tail -c +$((NZ + 1)) "$1" | LC_ALL=C tr -d '\0' | wc -c | tr -d ' ')" = 0 ]; }
# bytes of a program or buffer -> file; 0 there, 8 none, else no answer
dump() { local r; rm -f "$2" "$2.meta"; chain elf "$1" "$2" > "$2.meta" 2> "$2.err"; r=$?; [ $r = 0 ] || rm -f "$2"; return $r; }
meta() { cut -d' ' -f"$2" "$1.meta"; }

for t in 1 2 3 4 5; do G=$(q getGenesisHash '[]' | sed -n 's/.*"result": *"\([^"]*\)".*/\1/p'); [ -n "$G" ] && break; sleep 2; done; [ -n "$G" ] || die "the node does not answer."
if [ "$CLUSTER" = devnet ]; then [ "$G" = EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG ] || die "this node is not devnet ($G)."
else [ "$CLUSTER" = local ] && [[ "$RPC_URL" == http://127.0.0.1:* ]] && case $G in EtWTRABZaYq6*|5eykt4UsFv8P*|4uhcVJyU9pJk*) false;; esac || die "CLUSTER=local wants a validator of this machine."; fi
PROGRAM=$("$S"-keygen pubkey "$PKEY" 2>/dev/null) && [ -n "$PROGRAM" ] || die "the new program's key is not there ($PKEY)."; export PROGRAM
case $(ls -l "$PKEY" | cut -c1-10) in -rw-------|-r--------) ;; *) die "$PKEY can be read by others: chmod 600 first.";; esac
P=$WORK/tmp/program.so; BK=$WORK/keys/buffer.json; B=$WORK/tmp/buffer.so

# STATE: none | ours | stop. "ours" means bytes AND upgrade key are right
program() { local r; dump "$PROGRAM" "$P"; r=$?; case $r in 8) STATE=none; r=$(num getBalance "[\"$PROGRAM\",{\"commitment\":\"confirmed\"}]" value) || die "the node does not answer."; [ "$r" -gt 0 ] && log "somebody sent $(inSol "$r") SOL to $PROGRAM already; that does no harm"; true;; 0) if ! is "$P"; then die "UNKNOWN BYTES at $PROGRAM: sha256 $(sha "$P"), $(meta "$P" 2) bytes. Do not go on, do not point the site at it."; fi
    [ "$(meta "$P" 3)" = "$AUTH" ] || die "$PROGRAM has our bytes, but its upgrade key is $(meta "$P" 3), not $AUTH. Do not point the site at it."; STATE=ours;; *) die "program $PROGRAM was not read ($(head -1 "$P.meta" | cut -c1-120)). Call it again.";; esac; }
# BUF: none | part | whole
buffer() { local r; BUF=none; BA=; [ -f "$BK" ] || return 0; BA=$("$S"-keygen pubkey "$BK") || die "the buffer's key is not readable ($BK)."; dump "$BA" "$B"; r=$?; case $r in 8) return 0;; 0) ;; *) die "the buffer was not read. Call it again.";; esac
  [ "$(meta "$B" 3)" = "$AUTH" ] && [ "$(meta "$B" 2)" = $NZ ] || die "buffer $BA has another key or length ($(cat "$B.meta")). Call 'tidy', then again."; if is "$B"; then BUF=whole; else BUF=part; fi; }
file() { [ "$(sha "$FILE")" = $NS ] && [ "$(wc -c < "$FILE" | tr -d ' ')" = $NZ ] || die "$FILE is not the certified file. Take it from CI run 52946778358 (elf-OpeningStake) again."
  [ "$(awk '$2=="opening_stake.so"{print $1}' "$H/rw-elfs.sha256")" = $NS ] || die "the list of the repo names another hash."; [ "$(od -An -tu4 -j48 -N4 "$FILE" | tr -d ' ')" = 3 ] || die "not sBPF v3, the loader would refuse it."; }
cost() { local a b; HAVE=$(num getBalance "[\"$AUTH\",{\"commitment\":\"confirmed\"}]" value) && a=$(num getMinimumBalanceForRentExemption "[$((NZ + 45))]" result) && b=$(num getMinimumBalanceForRentExemption '[36]' result) || die "the chain did not say what an account costs. Call it again."
  LASTS=$((a + b)); FEES=2000000; NEED=$((LASTS + FEES)); [ "$BUF" != none ] && NEED=$((b + FEES)); [ $STATE = ours ] && NEED=0
  if [ $STATE = ours ]; then log "cost: nothing more, the program is there. SOL of $AUTH: $(inSol "$HAVE")"; else log "cost: $(inSol $LASTS) SOL stay in the program's two accounts, fees under $(inSol $FEES). Needed now: $(inSol $NEED), there: $(inSol "$HAVE") ($AUTH)"; [ "$HAVE" -gt $((NEED + 10000000)) ] || die "not enough SOL."; fi; }
key() { [ "${WORD:-}" = yes ] || die "this call writes: it wants WORD=yes."; [ -f "${KEY:-/nonexistent}" ] || die "KEY names no file: the upgrade key's file."; export KEY; [ "$("$S"-keygen pubkey "$KEY" 2>/dev/null)" = "$AUTH" ] || die "KEY is not the upgrade key $AUTH."; chain settle > "$WORK/tmp/settle" 2>&1 || die "a transaction of the last call is still open. Call it again."; }
runs() { local o t; for t in 1 2 3 4 5; do o=$(chain asks "$PROGRAM" 2>&1) && { log "$o"; return 0; }; sleep 3; done; log "$o"; return 1; }

case $CMD in
look) program; buffer; case $STATE in none) log "program $PROGRAM: not there yet";; ours) log "program $PROGRAM: there, sha256 $(sha <(head -c $NZ "$P")), upgrade key $AUTH, deployed in slot $(meta "$P" 1)"; runs || true;; esac; log "buffer: $BUF ${BA:-}"; cost;;
dry) program; buffer; file; log "file: $NS, $NZ bytes: the certified one, the repo's list says the same"; cost
  if [ $STATE = ours ]; then runs || die "the program is there but does not answer."; elif [ $BUF = whole ]; then o=$(chain simdeploy "$BA" $NZ) || die "the loader would not take it: $o"; log "asked the loader: $o"; else log "the loader is asked when the buffer is there (put does it before it puts it in)"; fi; log "All of it is well. Nothing was sent.";;
put) key; program; file; buffer; cost; T=$(date +%s); if [ $STATE = ours ]; then log "the program is there already: nothing is written"; else
    [ -f "$BK" ] || (umask 077; "$S"-keygen new --no-bip39-passphrase --silent -o "$BK" > /dev/null) || die "no key could be made for the buffer."; NOW="There is no program yet; what is written of the buffer stays. Call it again to go on, or 'tidy' to take the SOL back."
    for t in 1 2 3 4 5 6 7 8 9 10 11 12; do buffer; [ $BUF = whole ] && break; mine || exit 2; lim "${WRITE_MAX:-300}" "$S" --config "$CFG" -u "$RPC_URL" program write-buffer "$FILE" --buffer "$BK" --buffer-authority "$KEY" --keypair "$KEY" --use-rpc --with-compute-unit-price 1000 > "$WORK/tmp/write" 2>&1; cat "$WORK/tmp/write" >> "$WORK/write.log"; sleep 2; done
    [ $BUF = whole ] || die "the buffer is not complete (see $WORK/write.log)."; log "before: buffer $BA read back, sha256 $(sha <(head -c $NZ "$B"))"
    o=$(chain simdeploy "$BA" $NZ) || die "the loader would not take it: $o"; log "asked the loader: $o"; mine || exit 2
    o=$(chain deploy "$BA" $NZ 2>&1); echo "$o" >> "$WORK/deploy.log"; NOW="Call 'look' to see what the chain has."; program; [ $STATE = ours ] || die "the program is not there: $(tail -1 <<< "$o" | cut -c1-200)"; fi
  log "after: program $PROGRAM read back, sha256 $(sha <(head -c $NZ "$P")), $(meta "$P" 2) bytes, upgrade key $AUTH, slot $(meta "$P" 1)"; NOW="The program is there and its bytes are right."; runs || die "but it does not answer yet. Call 'look' in a minute."
  log "put is done in $(($(date +%s) - T)) s. PROGRAM=$PROGRAM. $(inSol "$(num getBalance "[\"$AUTH\",{\"commitment\":\"confirmed\"}]" value)") SOL left";;
tidy) key; [ -f "$BK" ] || { log "no buffer of ours"; exit 0; }; BA=$("$S"-keygen pubkey "$BK"); dump "$BA" "$B"; r=$?; case $r in 8) rm -f "$BK"; log "the buffer is gone already, its SOL went into the program"; exit 0;; 0) ;; *) die "the buffer was not read. Call it again.";; esac
  lim 120 "$S" --config "$CFG" -u "$RPC_URL" program close "$BA" --keypair "$KEY" --authority "$KEY" --recipient "$AUTH" > "$WORK/tmp/close" 2>&1; dump "$BA" "$B"; [ $? = 8 ] || { NOW=; die "buffer $BA is still there or was not read ($(tail -1 "$WORK/tmp/close" | cut -c1-120)). Call it again."; }; rm -f "$BK"; log "buffer closed, $(inSol "$(num getBalance "[\"$AUTH\",{\"commitment\":\"confirmed\"}]" value)") SOL there";;
esac
