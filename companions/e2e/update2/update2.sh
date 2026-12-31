#!/usr/bin/env bash
# update2.sh : the second program update of the public devnet: one program, the RiskController. Made from update1.sh (rehearsed and run on 31 Dec); never mainnet (asked in every call).
#   look    where we are: the program, buffers, SOL, how many pools are locked. Reads only, needs no key
#   dry     everything that can be known before: files, room, SOL, the upgrade and one small transaction asked of the chain. Sends nothing, needs no key
#   ready   writes the two buffers (the new file, and the old one for the way back). Nobody notices. Go on where it stopped by calling it again
#   go      the change, then one small transaction through the new program, then the hash lists of the monitors
#   back    the program of before again. It keeps every lock; only the rule of the day after the end is gone then
#   tidy    closes buffers that are left; their SOL comes back. After it there is no quick way back
# Whatever writes wants WORD=yes and KEY=<file of the upgrade key>. Every call can be repeated: what is done already is seen on the chain and not done again.
# It stops by itself at anything it does not expect, and says what then.
# env: WORK (own folder, keep it between the calls), RPC_URL, W_URL (bulk writes), MAN (address list), LISTS (hash lists of the monitors, by ':'), PL (companions folder of a clone with this update merged), SOLANA (CLI 4.4.2)
set -uo pipefail
H=$(cd "$(dirname "$0")" && pwd); CMD=${1:-look}; N=1; CLUSTER=${CLUSTER:-devnet}
# here.sh: the addresses and folders of the machine that does it (not in the repo); a rehearsal gives them by the environment
[ "$CLUSTER" = devnet ] && { [ -f "$H/here.sh" ] || { echo "STOP: $H/here.sh is missing"; exit 2; }; . "$H/here.sh"; }
for v in RPC_URL AUTH MAN PL WORK CI_FILES; do [ -n "${!v:-}" ] || { echo "STOP: $v is not set"; exit 2; }; done; W_URL=${W_URL:-$RPC_URL}; RPC=$RPC_URL; CI=$CI_FILES; LISTS=${LISTS:-}; S=${SOLANA:-solana}
export CLUSTER WORK RPC_URL RPC AUTH MAN PL WEB3=${WEB3:-$PL/node_modules/@solana/web3.js}; TSX=${TSX:-$PL/node_modules/.bin/tsx}; PLAN=${PLAN:-$H/plan.tsv}
mkdir -p "$WORK/keys" "$WORK/tmp" "$WORK/done"; chmod 700 "$WORK" "$WORK/keys"; CFG=$WORK/solana.yml; [ -f "$CFG" ] || : > "$CFG"
log() { echo "$(date -u +%T) $*" | tee -a "$WORK/run.log"; }; NOW="Nothing was changed by this call."; die() { log "STOP: $* ${NOW}"; exit 2; }
# a call that was killed leaves its mark; its number may belong to another program by now, so its name is looked at too
LOCK=$WORK/lock; if ! mkdir "$LOCK" 2>/dev/null; then p=$(cut -d' ' -f1 "$LOCK/pid" 2>/dev/null); [ -n "$p" ] && ps -o stat= -o command= -p "$p" 2>/dev/null | grep -v '^Z' | grep -q 'update2\.sh' && { echo "STOP: another call is running (pid $p)"; exit 2; }; fi
# the mark of this run. chain.mjs looks at it before every send, so what a stopped call left running sends nothing once its mark is gone
mkdir -p "$LOCK"; export SNAP= RUN="$$ $RANDOM$RANDOM$RANDOM"; echo "$RUN" > "$LOCK/pid" || { echo "STOP: cannot write $LOCK/pid"; exit 2; }
mine() { [ "$(cat "$LOCK/pid" 2>/dev/null)" = "$RUN" ] && kill -0 $$ 2>/dev/null; }; CHILD=; trap '[ -n "$CHILD" ] && kill "$CHILD" 2>/dev/null; [ "$(cat "$LOCK/pid" 2>/dev/null)" = "$RUN" ] && rm -rf "$LOCK"' EXIT; trap 'exit 130' INT TERM HUP
sha() { shasum -a 256 "$1" 2>/dev/null | cut -c1-64; }
sol() { "$S" --config "$CFG" -u "$RPC_URL" "$@"; }
# the CLI has no time limit of its own: lim SECONDS COMMAND... stops it; a buffer keeps what is written
lim() { local s=$1 c n=0; shift; "$@" & c=$!; CHILD=$c; while kill -0 $c 2>/dev/null; do [ $n -ge "$s" ] && { echo "no end after $s s, stopped" >&2; kill $c 2>/dev/null; sleep 2; kill -9 $c 2>/dev/null; break; }; sleep 1; n=$((n + 1)); done; wait $c; n=$?; CHILD=; return $n; }
q() { curl -s --max-time 30 "$1" -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$2\",\"params\":$3}"; }
gen() { local g t; for t in 1 2 3 4 5 6 7 8 9 10; do g=$(q "$1" getGenesisHash '[]' | sed -n 's/.*"result": *"\([^"]*\)".*/\1/p'); [ -n "$g" ] && { echo "$g"; return; }; sleep 2; done; }
chain() { node "$H/chain.mjs" "$@"; }
rows() { grep -v '^#' "$PLAN"; }
row() { IFS=$'\t' read -r _ NAME ID OS OZ NS NZ < <(rows | awk -F'\t' -v n="$1" '$1==n'); [ -n "${NAME:-}" ] || die "no step $1 in the plan."; }
# is FILE = the program with hash $2 and size $3, followed by zeros only?
is() { [ "$(head -c "$3" "$1" | shasum -a 256 | cut -c1-64)" = "$2" ] && [ "$(tail -c +$(($3 + 1)) "$1" | LC_ALL=C tr -d '\0' | wc -c | tr -d ' ')" = 0 ]; }
dump() { local r; chain elf "$1" "$2" > "$2.meta" 2> "$2.err"; r=$?; [ $r = 0 ] || rm -f "$2"; return $r; }
# what the chain has for the program of `row`: old | new | other. No answer stops the script; it never counts as "other"
state() { local f=$WORK/tmp/$ID.so; dump "$ID" "$f" || die "program $NAME was not read ($(head -1 "$f.meta" | cut -c1-120)). Call it again."; if is "$f" "$NS" "$NZ"; then echo new; elif is "$f" "$OS" "$OZ"; then echo old; else echo other; fi; }
cap() { cut -d' ' -f2 "$WORK/tmp/$ID.so.meta"; }; owner() { cut -d' ' -f3 "$WORK/tmp/$ID.so.meta"; }
lamports() { q "$RPC_URL" getBalance "[\"$1\",{\"commitment\":\"confirmed\"}]" | sed -n 's/.*"value": *\([0-9]*\).*/\1/p'; }
inSol() { awk -v l="${1:-0}" 'BEGIN{printf "%.3f", l/1e9}'; }
# files: the plan, the file, the list in the repo and what CI built have to say the same hash
files() { local f=$PL/ci; for x in new:$NS:$NZ old:$OS:$OZ; do IFS=: read -r a b c <<< "$x"; [ "$(sha "$H/$a/$NAME.so")" = "$b" ] && [ "$(wc -c < "$H/$a/$NAME.so" | tr -d ' ')" = "$c" ] || die "$NAME: the $a file is not the planned one ($H/$a/$NAME.so). Take it from the CI run again, do not go on with it."; done
  [ "$(cat "$f/rw-core-elfs.sha256" "$f/rw-elfs.sha256" | awk -v n="$NAME.so" '{sub(/^.*\//,"",$2); if ($2==n) print $1}' | sort -u)" = "$NS" ] || die "$NAME: the list in the repo ($f) names another hash."
  [ "$(sha "$CI/$NAME.so")" = "$NS" ] || die "$NAME: the file that CI built ($CI) is another one."; [ "$(od -An -tu4 -j48 -N4 "$H/new/$NAME.so" | tr -d ' ')" = 3 ] || die "$NAME: not sBPF v3, the loader would refuse it."; }
bkey() { echo "$WORK/keys/$1.json"; }; baddr() { "$S"-keygen pubkey "$(bkey "$1")" 2>/dev/null; }
have() { local b; b=$(baddr "$1") && [ -n "$b" ] || return 1; dump "$b" "$WORK/tmp/$b.so" || { [ $? = 6 ] && die "no answer for a buffer. Call it again."; return 1; }; [ "$(cut -d' ' -f3 "$WORK/tmp/$b.so.meta")" = "$AUTH" ] && is "$WORK/tmp/$b.so" "$2" "$3"; }
key() { [ "${WORD:-}" = yes ] || die "this call writes: it wants WORD=yes."; [ -f "${KEY:-/nonexistent}" ] || die "KEY names no file: the upgrade key's file."; export KEY; [ "$(sol address -k "$KEY" 2>/dev/null)" = "$AUTH" ] || die "KEY is not the upgrade key $AUTH."; chain settle > "$WORK/tmp/settle" 2>&1 || die "a transaction of the last call is still open. Call it again."; }
buffer() { # NAME FILE SHA SIZE : writes a buffer, or the rest of one, and checks it
  local k b t=0 o=$WORK/tmp/write-$1.log end=$((SECONDS + ${BUF_MAX:-3600})) quiet=0 r; k=$(bkey "$1"); [ -f "$k" ] || "$S"-keygen new --no-bip39-passphrase --silent -o "$k" > /dev/null || die "no key could be made for the buffer."; b=$(baddr "$1"); while :; do
    have "$1" "$3" "$4" && { log "buffer $1 is there ($b, ${3:0:8})"; return 0; }; { [ $t -lt 12 ] && [ $SECONDS -lt $end ]; } || break; mine || exit 2
    # a buffer is as long as the file it was begun for, and stays so: one of another length can not become ours
    if [ -f "$WORK/tmp/$b.so.meta" ] && [ -f "$WORK/tmp/$b.so" ] && [ "$(cut -d' ' -f2 "$WORK/tmp/$b.so.meta")" != "$4" ]; then die "buffer $b ($1) has another length. Take it away with 'tidy', then 'ready' again."; fi
    lim "${WRITE_MAX:-300}" "$S" --config "$CFG" -u "$W_URL" program write-buffer "$2" --buffer "$k" --buffer-authority "$KEY" --keypair "$KEY" --use-rpc --with-compute-unit-price 1000 > "$o" 2>&1; r=$?; cat "$o" >> "$WORK/write.log"; [ $r = 0 ] && continue
    grep -q "insufficient funds" "$o" && die "$1: the SOL of $AUTH does not reach for this buffer ($(inSol "$(lamports "$AUTH")") SOL there). What is written stays; add SOL and call 'ready' again."
    if grep -qE "HTTP status|reqwest|error sending request" "$o"; then quiet=$((quiet + 1)); [ $((quiet % 50)) = 0 ] && log "$1: the node failed $quiet writes so far, still trying"; sleep 2; else t=$((t + 1)); sleep 3; fi; done
  die "$1: the buffer is not complete (see $WORK/write.log). What is written stays; call 'ready' again."; }
# the loader keeps a program account exactly as long as its file, so a longer file needs room first; the loader adds 10,240 bytes at least and takes the rest away with the upgrade
room() { local c a; c=$(cap); [ "$c" -ge "$1" ] && return 0; a=$(($1 - c)); [ $a -lt 10240 ] && a=10240; chain extend "$ID" $a >> "$WORK/upgrade.log" 2>&1; dump "$ID" "$WORK/tmp/$ID.so" || die "program $NAME was not read. Call it again."
  [ "$(cap)" -ge "$1" ] || die "$NAME: no room for $1 bytes ($(tail -1 "$WORK/upgrade.log" | cut -c1-140)). The old program runs as before; call it again."; log "$NAME: room $c, now $(cap)"; }
# the picture of all markets, made now, and what it means
picture() { local o=$WORK/tmp/pic; rm -f "$o.json"; python3 -I "$H/snap.py" "$o" > "$o.txt" 2>&1 || die "the markets were not read ($(tail -1 "$o.txt" | cut -c1-140)). Call it again."; JSON_OUT=$o.json "$TSX" "$H/read.mts" "$o.gz" > "$o.read.txt" 2> "$o.err" && [ -s "$o.json" ] || die "the picture of the markets could not be read ($(tail -1 "$o.err" | cut -c1-140))."; export SNAP=$o.gz; cp "$o.read.txt" "$WORK/markets-$(date -u +%H%M%S).txt"; }
n() { python3 -I -c 'import json,sys; print(len(json.load(open(sys.argv[1]))[sys.argv[2]]))' "$WORK/tmp/pic.json" "$1"; }; names() { python3 -I -c 'import json,sys; v=json.load(open(sys.argv[1]))[sys.argv[2]]; print(" ".join(x if isinstance(x,str) else x["market"] for x in v))' "$WORK/tmp/pic.json" "$1"; }
proof() { local o; o=$("$TSX" "$H/u1.mts" proof 5 2> "$WORK/tmp/proof.err"); case $? in 0) log "shown on the chain: $o"; echo "$o" > "$WORK/done/$1";; 5) NOW=; die "The program is live and its bytes are right; there is only nothing to show it with: $o. No reason to go back.";; *) log "$o"; tail -3 "$WORK/tmp/proof.err" >> "$WORK/run.log"; NOW=; die "$2";; esac; }
lists() { local f no=0; IFS=: read -r -a F <<< "$LISTS"; for f in ${F[@]+"${F[@]}"}; do [ -f "$f" ] || { log "hash list $f is not there"; no=1; continue; }; python3 -I - "$f" "$NAME" "$1" "$2" <<'PY' || { log "hash list $f was not changed: the monitor will ring for $NAME until it is"; no=1; continue; }
import json, os, sys
f, n, h, z = sys.argv[1:]; f = os.path.realpath(f); s = open(f).read(); m = json.loads(s); p = m["programs"][n]
if (p["sha256"], p["len"]) != (h, int(z)):
    if not os.path.exists(f + ".before-update2"): open(f + ".before-update2", "w").write(s)
    p["sha256"], p["len"] = h, int(z); t = f + ".t"; open(t, "w").write(json.dumps(m, indent=len(s.split("\n")[1]) - len(s.split("\n")[1].lstrip()) if "\n" in s.strip() else None, ensure_ascii=False) + ("\n" if s.endswith("\n") else "")); os.chmod(t, os.stat(f).st_mode); os.replace(t, f)
PY
  done; [ $no = 0 ] && log "hash lists of the monitors say ${1:0:8} for $NAME"; true; }
swap() { # BUFFERNAME SHA SIZE FROM : the program of `row` becomes the buffer's file. FROM: what has to be there now
  local b; b=$(baddr "$1"); rm -f "$WORK/done/go"; NOW="The program that was there runs on."; room "$3"; NOW="If the program did not change, the one of before runs on."; chain upgrade "$ID" "$b" >> "$WORK/upgrade.log" 2>&1; dump "$ID" "$WORK/tmp/$ID.so" || die "$NAME was not read after the upgrade. Call it again: it goes on from what the chain has."
  is "$WORK/tmp/$ID.so" "$2" "$3" || { is "$WORK/tmp/$ID.so" $4 && die "$NAME: the upgrade did not land ($(tail -1 "$WORK/upgrade.log" | cut -c1-140)). Call it again."; NOW=; die "$NAME: UNKNOWN BYTES on the chain. Go back at once: WORD=yes KEY=... $0 back"; }; log "$NAME: ${2:0:8} is live, $3 bytes checked, zeros after them: $(($(cap) - $3))"; }

[ "$CLUSTER" = devnet ] && WANT=EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG; for u in "$RPC_URL" "$W_URL"; do g=$(gen "$u"); [ -n "$g" ] || die "the node does not answer."
  if [ "$CLUSTER" = devnet ]; then [ "$g" = "$WANT" ] || die "this node is not devnet ($g)."; else [ "$CLUSTER" = local ] && [[ "$u" == http://127.0.0.1:* ]] && case $g in EtWTRABZaYq6*|5eykt4UsFv8P*|4uhcVJyU9pJk*) false;; esac || die "CLUSTER=local wants a validator of this machine."; fi; done
case $CMD in look|dry|ready|go|back|tidy) ;; *) sed -n 2,10p "$0"; exit 2;; esac

where() { row 1; ST=$(state) || { echo "$ST"; exit 2; }; [ "$(owner)" = "$AUTH" ] || die "$NAME: its upgrade key is $(owner), not $AUTH."; [ -n "${1:-}" ] && log "$NAME: $ST, room $(cap)"; true; }
known() { [ "$ST" != other ] || die "$NAME: the program on the chain is neither the old nor the new one."; }
# SOL: both buffers and the room of a file that grows, at the chain's own rate, with what is there already taken off; it all comes back at the upgrade or with 'tidy'
begun() { local b; b=$(baddr "$1") && [ -n "$b" ] && [ "$(cut -d' ' -f2 "$WORK/tmp/$b.so.meta" 2>/dev/null)" = "$2" ]; }
needs() { local s=0 r; have "new-$NAME" "$NS" "$NZ" || [ "$ST" = new ] || begun "new-$NAME" "$NZ" || s=$((s + NZ + 165)); have "old-$NAME" "$OS" "$OZ" || begun "old-$NAME" "$OZ" || s=$((s + OZ + 165)); [ "$NZ" -gt "$OZ" ] && [ "$ST" = old ] && s=$((s + 10240)); r=$(q "$RPC_URL" getMinimumBalanceForRentExemption '[0]' | sed -n 's/.*"result": *\([0-9][0-9]*\).*/\1/p'); [ -n "$r" ] || die "the chain did not say what an account costs. Call it again."; echo $((s * r / 128)); }
buffers() { local x a b c; for x in new:$NS:$NZ old:$OS:$OZ; do IFS=: read -r a b c <<< "$x"; have "$a-$NAME" "$b" "$c" && log "  buffer $a-$NAME is there" || log "  buffer $a-$NAME: none"; done; }
pools() { log "markets: $(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["markets"])' "$WORK/tmp/pic.json"), not readable: $(n unread); locked pools: $(n locked); with a notice: $(n notice) $(names notice)"; }
case $CMD in
look) where say; buffers; log "SOL of $AUTH: $(inSol "$(lamports "$AUTH")")"; picture; pools;;
dry) where say; known; files; log "$NAME: new file $NS and old file $OS: same as plan, repo and CI"; B=$(lamports "$AUTH"); W=$(needs) || { echo "$W"; exit 2; }; log "SOL: there $(inSol "$B"), still needed for buffers and room $(inSol "$W") (it comes back)"; [ "$B" -gt $((W + 100000000)) ] || die "not enough SOL."
  if [ "$ST" = old ] && have "new-$NAME" "$NS" "$NZ"; then [ "$(cap)" -ge "$NZ" ] && log "upgrade: $(chain sim "$ID" "$(baddr "new-$NAME")")" || log "upgrade: asked only after its room is made"; else log "upgrade: no buffer yet or done already"; fi
  picture; pools; o=$("$TSX" "$H/u1.mts" proof 5 only 2> "$WORK/tmp/proof.err"); c=$?; log "small transaction on the program of now: ${o:-no answer}"; case $c in 0|5) ;; *) die "the small transaction was not shown ($WORK/tmp/proof.err).";; esac; [ "$(n unread)" = 0 ] || die "markets are not readable: $(names unread)."; log "All of it is well. Nothing was sent.";;
ready) key; where; known; files; B=$(lamports "$AUTH"); W=$(needs) || { echo "$W"; exit 2; }; [ "$B" -gt $((W + 100000000)) ] || die "not enough SOL: $(inSol "$B") there, $(inSol "$W") needed and 0.1 to spare."
  NOW="The program is untouched."; [ "$ST" = new ] || buffer "new-$NAME" "$H/new/$NAME.so" "$NS" "$NZ"; buffer "old-$NAME" "$H/old/$NAME.so" "$OS" "$OZ"; log "ready: both buffers are there. $(inSol "$(lamports "$AUTH")") SOL left";;
go) key; where; known; files; if [ "$ST" = new ]; then log "$NAME is new already"; else
    have "new-$NAME" "$NS" "$NZ" || die "buffer new-$NAME is missing or not complete: call 'ready' first."; have "old-$NAME" "$OS" "$OZ" || die "buffer old-$NAME (the way back) is missing: call 'ready' first."
    [ "$(state)" = old ] || die "$NAME changed while we looked."; B=$(lamports "$AUTH"); [ "${B:-0}" -gt 60000000 ] || die "$(inSol "$B") SOL are not enough for room and fees: 0.06 at least."; T=$(date +%s); swap "new-$NAME" "$NS" "$NZ" "$OS $OZ"; log "$NAME: changed in $(($(date +%s) - T)) s"; fi
  lists "$NS" "$NZ"; if [ -s "$WORK/done/go" ]; then log "shown before: $(cat "$WORK/done/go")"; else picture; proof go "The new $NAME is live and its bytes are right, but no small transaction went through. Call 'go' again; if it stays so: WORD=yes KEY=... $0 back"; pools; fi; log "done. The way back: WORD=yes KEY=... $0 back";;
back) key; where; known; files; if [ "$ST" = old ]; then log "$NAME is the old one already"; else have "old-$NAME" "$OS" "$OZ" || die "buffer old-$NAME is missing: call 'ready' first (it writes the missing one only)."; T=$(date +%s); swap "old-$NAME" "$OS" "$OZ" "$NS $NZ"; log "$NAME: changed back in $(($(date +%s) - T)) s"; fi
  lists "$OS" "$OZ"; picture; proof "back-$(date +%s)" "The old $NAME is live and its bytes are right, but no small transaction went through: tell the orchestrator."; rm -f "$WORK/done/go"; pools; log "back is done, every lock stands. To go forward again: 'ready' (the used buffer is gone), then 'go'";;
tidy) key; for k in "$WORK"/keys/new-*.json "$WORK"/keys/old-*.json; do [ -f "$k" ] || continue; b=$("$S"-keygen pubkey "$k"); dump "$b" "$WORK/tmp/$b.so"; r=$?; [ $r = 6 ] && die "no answer. Call it again."; [ $r = 8 ] && { rm -f "$k"; continue; }; [ $r = 0 ] || die "buffer $b was not read. Call it again."; lim 120 "$S" --config "$CFG" -u "$RPC_URL" program close "$b" --keypair "$KEY" --authority "$KEY" --recipient "$AUTH" > "$WORK/tmp/close" 2>&1; dump "$b" "$WORK/tmp/$b.so"; [ $? = 8 ] || { NOW=; die "buffer $b is still there ($(tail -1 "$WORK/tmp/close" | cut -c1-120)). Call it again."; }; log "buffer $(basename "$k" .json) closed"; rm -f "$k"; done; log "$(inSol "$(lamports "$AUTH")") SOL";;
esac
