#!/usr/bin/env bash
# upgrade.sh STEP  : devnet track upgrade, all programs in place. Never runs on mainnet (genesis check in every step).
# STEP: check | prepare | cutover | verify | rollback-prepare | rollback | verify-old
#   check             read-only: cluster, authority, on-chain hashes, balance
#   prepare           saves the live ELFs, extends programs, writes and checks all buffers. Live programs keep running.
#   cutover           upgrades every program in plan order, migrates the vaults between the two vault rows. Services must be stopped.
#   verify            read-only: every program has its new hash, every vault is 320 B
#   rollback-prepare  writes buffers from the ELFs saved by `prepare`
#   rollback          puts the old programs back in reverse order (vaults shrink first; refuses if the new vault fields are in use)
#   verify-old        read-only: every program has its old hash, every vault is 304 B
# Every step can be run again after a stop.
# Reads and program upgrades go through chain.mjs: plain HTTP, and never an answer from before our own last transaction.
# env: KEY (authority keypair file), RPC_URL, WORK (state dir), CLUSTER=devnet|local, SOLANA (CLI 4.4.2), WEB3
set -uo pipefail
H=$(cd "$(dirname "$0")" && pwd); STEP=${1:?step}; : "${KEY:?}" "${WORK:?}"; CLUSTER=${CLUSTER:-devnet}
RPC_URL=${RPC_URL:-http://127.0.0.1:8821/pusher}; export RPC_URL KEY WORK
# bulk buffer writes: on devnet at the gateway's lowest priority and one program at a time, so the running keeper keeps its RPC budget
if [ "$CLUSTER" = devnet ]; then W_URL=${W_URL:-http://127.0.0.1:8821/monitor}; PAR=${PAR:-1}; TRIES=12; else W_URL=${W_URL:-$RPC_URL}; PAR=${PAR:-3}; TRIES=6; fi
S=${SOLANA:-/Users/khubair/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana}
export WEB3=${WEB3:-/Users/khubair/leanmig/lanes/repin-latest-1223/w/comp/companions/node_modules/@solana/web3.js}
PLAN=${PLAN:-$H/plan.tsv}; mkdir -p "$WORK/keys" "$WORK/old" "$WORK/tmp"; chmod 700 "$WORK/keys"; CFG=$WORK/solana.yml; [ -f "$CFG" ] || : > "$CFG"
LOCK=$WORK/lock; if ! mkdir "$LOCK" 2>/dev/null; then p=$(cut -d' ' -f1 "$LOCK/pid" 2>/dev/null); [ -n "$p" ] && kill -0 "$p" 2>/dev/null && { echo "STOP: another step is running (pid $p)"; exit 2; }; fi
# the mark of this run. chain.mjs looks at it before every send, so what a stopped step left running sends nothing once its mark is gone
mkdir -p "$LOCK"; export RUN="$$ $RANDOM$RANDOM$RANDOM"; echo "$RUN" > "$LOCK/pid" || { echo "STOP: cannot write $LOCK/pid"; exit 2; }
mine() { [ "$(cat "$LOCK/pid" 2>/dev/null)" = "$RUN" ] && kill -0 $$ 2>/dev/null; }; trap '[ "$(cat "$LOCK/pid" 2>/dev/null)" = "$RUN" ] && rm -rf "$LOCK"' EXIT
log() { echo "$(date -u +%T) $*" | tee -a "$WORK/run.log"; }; die() { log "STOP: $*"; exit 2; }
sol() { "$S" --config "$CFG" -u "$RPC_URL" "$@"; }
# the CLI has no time limit of its own: after a lost answer it can wait for ever. lim SECONDS COMMAND... stops it; a buffer keeps what is written and the next try goes on from there
lim() { local s=$1 c n=0; shift; "$@" & c=$!; while kill -0 $c 2>/dev/null; do [ $n -ge "$s" ] && { echo "no end after $s s, stopped: $2 $3 $4 $5 $6 $7" >&2; kill $c 2>/dev/null; sleep 2; kill -9 $c 2>/dev/null; break; }; sleep 1; n=$((n + 1)); done; wait $c; }
keeper_ok() { [ "$CLUSTER" = devnet ] || return 0; python3 - <<'PY'
import json, sys, glob
for f in glob.glob('/Users/khubair/leanmig/svc/lean-devnet/run/health-*.json'):
    if 'inflight' in f: continue
    try: d = json.load(open(f))
    except Exception: continue
    if (d.get('health') or {}).get('code', 0) >= 2: sys.exit(1)
PY
}
sha() { shasum -a 256 "$1" | cut -c1-64; }
gen() { local g t; for t in $(seq 1 20); do g=$(curl -s --max-time 20 "$1" -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | sed -n 's/.*"result": *"\([^"]*\)".*/\1/p'); [ -n "$g" ] && { echo "$g"; return; }; sleep 2; done; }
genesis=$(gen "$RPC_URL"); [ -n "$genesis" ] || die "RPC_URL does not answer"
DEV=EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG; MAIN=5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d
[ "$genesis" = $MAIN ] && die "this is mainnet"
if [ "$CLUSTER" = devnet ]; then [ "$genesis" = $DEV ] || die "genesis '$genesis' is not devnet"; else [[ "$RPC_URL" == http://127.0.0.1:* && -n "$genesis" && "$genesis" != $DEV ]] || die "local needs a local validator"; fi
wgen=$(gen "$W_URL"); [ -n "$wgen" ] || die "W_URL does not answer"; [ "$wgen" = "$genesis" ] || die "W_URL is on another cluster than RPC_URL"
AUTH=$(sol address -k "$KEY") || die "cannot read KEY"
rows() { grep -v '^#' "$PLAN"; }
chain() { node "$H/chain.mjs" "$@"; }
# ELF of a program or buffer -> file, "deploySlot capacity authority" -> file.meta. 8 = no such account
dump() { local r; chain elf "$1" "$2" > "$2.meta" 2>"$2.err"; r=$?; [ $r = 0 ] || rm -f "$2"; return $r; }
# is FILE = the ELF with hash $2 and size $3 followed by zeros only?
is() { [ "$(head -c "$3" "$1" | shasum -a 256 | cut -c1-64)" = "$2" ] && [ "$(tail -c +$(($3 + 1)) "$1" | tr -d '\0' | wc -c | tr -d ' ')" = 0 ]; }
# for decisions: a failed read stops the script, it never counts as "another program"
must_live() { dump "$1" "$WORK/tmp/$1.so" || die "cannot read program $1 ($(head -1 "$WORK/tmp/$1.so.meta")); nothing was decided on it, run this step again"; is "$WORK/tmp/$1.so" "$2" "$3"; }
cap() { cut -d' ' -f2 "$WORK/tmp/$1.so.meta"; }
ours() { [ "$(cut -d' ' -f3 "$WORK/tmp/$1.so.meta")" = "$AUTH" ]; }   # the authority of a buffer just dumped is KEY
buffer() { # NAME FILE SHA SIZE : write (resumable) and check a buffer
  local k=$WORK/keys/$1.json b n=0; [ -f "$k" ] || "$S"-keygen new --no-bip39-passphrase --silent -o "$k" > /dev/null || die keygen; b=$(sol address -k "$k")
  [ "$(sha "$2")" = "$3" ] || die "$1: file hash is not the planned one"
  # one HTTP error ends the CLI at once. That says nothing about the buffer, so only other endings use up a try; BUF_MAX seconds end it in any case
  local t=0 q=0 r o=$WORK/tmp/write-$1.log end=$((SECONDS + ${BUF_MAX:-3600})); while :; do
    dump "$b" "$WORK/tmp/$b.so"; r=$?
    # a used buffer is gone, and anybody can send SOL to its address: then the CLI refuses it for ever. The same for a buffer that is not ours: take a new address
    if [ $r = 9 ] || { [ $r = 0 ] && ! ours "$b"; }; then mine || exit 2; [ "$(sol address -k "$k")" = "$b" ] || { b=$(sol address -k "$k"); continue; }   # a late answer about an older address decides nothing
      n=$((n + 1)); [ $n -le 3 ] || die "$1: no usable buffer address"; mv "$k" "$k.unusable-$(date +%s)-$n" && "$S"-keygen new --no-bip39-passphrase --silent -o "$k" > /dev/null || die keygen
      log "$1: $b is not a buffer of ours, taking a new address"; b=$(sol address -k "$k"); continue; fi
    [ $r = 0 ] && is "$WORK/tmp/$b.so" "$3" "$4" && { log "$1: buffer $b ok (${3:0:8})"; return 0; }
    [ $r = 6 ] && die "$1: no answer from the RPC, run this step again"
    [ $t -lt "$TRIES" ] && [ $SECONDS -lt $end ] || break
    local h=0; while ! keeper_ok && [ $h -lt 40 ]; do [ $h = 0 ] && log "keeper health is bad: waiting before the next write"; h=$((h + 1)); sleep 15; done
    mine || exit 2   # a stopped step writes no more
    lim "${WRITE_MAX:-300}" "$S" --config "$CFG" -u "$W_URL" program write-buffer "$2" --buffer "$k" --buffer-authority "$KEY" --keypair "$KEY" --use-rpc --with-compute-unit-price 1000 > "$o" 2>&1; r=$?; cat "$o" >> "$WORK/write.log"; [ $r = 0 ] && { t=$((t + 1)); continue; }
    if grep -qE "HTTP status|reqwest|error sending request" "$o"; then q=$((q + 1)); [ $((q % 50)) = 0 ] && log "$1: the RPC failed $q writes so far, still trying"; sleep 2; else t=$((t + 1)); sleep 5; fi
  done; die "$1: buffer not complete after $t tries and $q RPC errors (see write.log), run this step again"; }
buffers() { # LIST STEP : write all buffers in LIST (name|file|sha|size), PAR at a time
  local g r=0 p=(); for g in $(seq 0 $((PAR - 1))); do ( n=0; while IFS='|' read -r a b c d; do [ $((n++ % PAR)) = $g ] && buffer "$a" "$b" "$c" "$d"; done < "$1"; true ) & p[$g]=$!; done
  for g in $(seq 0 $((PAR - 1))); do wait ${p[$g]} || r=1; done; [ $r = 0 ] || die "a buffer failed; run $2 again"; }
# make room: the loader shrinks a program to the ELF it gets, so after the small migrator the vault program is too short for the next ELF
room() { # NAME PROGRAM SIZE
  local c a; dump "$2" "$WORK/tmp/$2.so" || die "cannot read program $2; run this step again"; c=$(cap "$2"); [ "$c" -ge "$3" ] && return 0
  a=$(($3 - c)); [ $a -lt 10240 ] && a=10240; chain extend "$2" $a >> "$WORK/upgrade.log" 2>&1   # what counts is what the chain shows afterwards
  dump "$2" "$WORK/tmp/$2.so" || die "cannot read program $2; run this step again"; [ "$(cap "$2")" -ge "$3" ] || die "$1: cannot extend the program to $3 bytes ($(tail -1 "$WORK/upgrade.log" | cut -c1-120)); run this step again"; log "$1: extended $c by $a"; }
swap() { # NAME PROGRAM SHA SIZE BUFKEYNAME FROMSHA FROMSIZE : replaces only the program that the plan expects there
  local b; if must_live "$2" "$3" "$4"; then log "$1: already ${3:0:8}"; return 0; fi
  is "$WORK/tmp/$2.so" "$6" "$7" || die "$1: the live program is neither ${6:0:8} nor ${3:0:8}; not touched"
  have "$5" "$3" "$4"; b=$(sol address -k "$WORK/keys/$5.json"); room "$1" "$2" "$4"
  chain upgrade "$2" "$b" >> "$WORK/upgrade.log" 2>&1   # what counts is what the chain shows afterwards
  must_live "$2" "$3" "$4" || die "$1: upgrade did not land ($(tail -1 "$WORK/upgrade.log" | cut -c1-120)); run this step again"; log "$1: now ${3:0:8}"; }
# every vault has the right size for the program that goes in next; anything else, or no answer, stops the script
all_vaults() { local o; o=$(chain expect "$1" 2>&1) || die "vault sizes are not confirmed ($1 B): $(echo "$o" | tail -1). Run this step again; if a buffer is then missing, its prepare step first"; }
vaults() { chain "$@" 2>&1 | tee -a "$WORK/run.log"; return "${PIPESTATUS[0]}"; }
# the vault program before the upgrade is the old program of the migrator row, if there is one
was() { local m; [ "$1" = percolator_vault ] && m=$(rows | awk -F'\t' '$1=="vault_migrator"{print $3" "$4}') && [ -n "$m" ] && { echo "$m"; return; }; echo "$2 $3"; }
checks() { local bad=0 name id os oz ns nz f p
  while IFS=$'\t' read -r name id os oz ns nz f; do [ "$name" = vault_migrator ] && continue; rm -f "$WORK/tmp/$id.so"; dump "$id" "$WORK/tmp/$id.so" & p="${p:-} $!"; [ $(echo $p | wc -w) -ge 4 ] && { wait $p; p=; }; done < <(rows); wait ${p:-}
  while IFS=$'\t' read -r name id os oz ns nz f; do
    [ "$(sha "$f")" = "$ns" ] || { log "$name: file hash wrong"; bad=1; }
    [ "$(od -An -tu4 -j48 -N4 "$f" | tr -d ' ')" = 3 ] || { log "$name: not sBPF v3, the loader would refuse it"; bad=1; }
    [ "$(cut -d' ' -f3 "$WORK/tmp/$id.so.meta")" = "$AUTH" ] || { log "$name: KEY is not the upgrade authority"; bad=1; }
    if [ "$name" != vault_migrator ]; then [ -s "$WORK/tmp/$id.so" ] || { log "$name: dump failed"; bad=1; continue; }
      if is "$WORK/tmp/$id.so" "$ns" "$nz"; then log "$name: new (${ns:0:8})"; [ "$1" = old ] && [ "$ns" != "$os" ] && bad=1; elif { [ "$name" = percolator_vault ] && [ "$1" != old ] && is "$WORK/tmp/$id.so" "$os" "$oz"; } || is "$WORK/tmp/$id.so" $(was "$name" "$os" "$oz"); then log "$name: not upgraded yet"; [ "$1" = new ] && bad=1; else log "$name: unknown program on chain"; bad=1; fi; fi
  done < <(rows); return $bad; }
AMM=$(rows | awk -F'\t' '$1=="oracle_amm_matcher"{print $2}')
have() { local b; b=$(sol address -k "$WORK/keys/$1.json" 2>/dev/null) && dump "$b" "$WORK/tmp/$b.so" && is "$WORK/tmp/$b.so" "$2" "$3" && ours "$b" || die "$1: buffer is missing, wrong or not ours; run the prepare step"; }
# nothing is replaced before all that the step needs is there: a missing buffer must not stop it half way, with old and new programs live together
need() { local r=0 n=0 p= name id os oz ns nz f a s z t u   # new: buffers NAME for programs that are not new yet | old: rb-NAME for programs that are not old yet
  while IFS=$'\t' read -r name id os oz ns nz f; do case $name in vault_migrator|percolator_vault) [ -n "$MIG" ] && continue;; esac
    if [ "$1" = new ]; then a=$name s=$ns z=$nz t=$os u=$oz; else a=rb-$name s=$os z=$oz t=$ns u=$nz; fi
    ( must_live "$id" "$s" "$z" && exit 0; is "$WORK/tmp/$id.so" "$t" "$u" || die "$name: the live program is neither ${t:0:8} nor ${s:0:8}; not touched"; have "$a" "$s" "$z" ) & p="$p $!"; n=$((n + 1)); [ $((n % 4)) = 0 ] && { for a in $p; do wait $a || r=1; done; p=; }
  done < <(rows); for a in $p; do wait $a || r=1; done
  [ -z "$MIG" ] || must_live "$VID" $(new_vault) || is "$WORK/tmp/$VID.so" $(mig) || is "$WORK/tmp/$VID.so" $(old_vault) || { log "percolator_vault: the live program is none of the three this plan knows"; r=1; }
  [ $r = 0 ] || die "not everything this step needs is there. Nothing was changed"; }
# an exit started on the new vault program is kept by the way forward; one started on the old program would be forgotten
no_old_exit() { [ -n "$AMM" ] || die "the plan has no oracle_amm_matcher row, running AMM exits cannot be found"; vaults armed "$AMM"; case $? in 0) ;; 3) log "the AMM exits running on our vaults were started on the new program";; 5) return 5;; *) die "could not check for running AMM exits; run this step again";; esac; }
BACK="Go back: rollback-prepare, rollback. Then finish or cancel that exit and start again with prepare"
EXIT_RUNS="one of our vaults has an AMM exit running on the old program, and the upgrade would forget it. Finish or cancel it first"
export VID; VID=$(rows | awk -F'\t' '$1=="percolator_vault"{print $2}'); MIG=$(rows | awk -F'\t' '$1=="vault_migrator"{print $2}')
mig() { rows | awk -F'\t' '$1=="vault_migrator"{print $5" "$6}'; }; old_vault() { rows | awk -F'\t' '$1=="vault_migrator"{print $3" "$4}'; }
new_vault() { rows | awk -F'\t' '$1=="percolator_vault"{print $5" "$6}'; }
chain settle || die "a transaction of the last run is still open; run this step again"
case $STEP in
check) checks any || die "check failed"; log "authority $AUTH balance $(lim 60 "$S" --config "$CFG" -u "$RPC_URL" balance "$AUTH")"; [ -z "$VID" ] || vaults status; [ -z "$MIG" ] || must_live "$VID" $(new_vault) || no_old_exit || die "$EXIT_RUNS"; need=$(rows | awk -F'\t' '{s+=$6+45; if ($6>$4) s+=$6-$4+10240; if ($1=="vault_migrator") s+=$4+$6+90} END {printf "%.2f", s*2575/1e9}'); log "SOL held by buffers and extensions while running: about $need (buffers come back at cutover)";;
prepare) checks any || die "check failed"
  while IFS=$'\t' read -r name id os oz ns nz f; do
    if { [ "$name" != percolator_vault ] || [ -z "$MIG" ]; } && { [ ! -f "$WORK/old/$name.so" ] || [ "$(sha "$WORK/old/$name.so")" != "$os" ]; }; then   # the way back: a file cut short is saved again
      must_live "$id" "$os" "$oz" || die "$name: the old program is not saved (or the file is damaged) and the live one is not the planned old one"
      head -c "$oz" "$WORK/tmp/$id.so" > "$WORK/old/$name.tmp" && [ "$(sha "$WORK/old/$name.tmp")" = "$os" ] && mv "$WORK/old/$name.tmp" "$WORK/old/$name.so" || die "$name: the old program could not be saved"; fi
    room "$name" "$id" "$nz"
  done < <(rows)
  while IFS=$'\t' read -r name id os oz ns nz f; do echo "$name|$f|$ns|$nz"; done < <(rows) > "$WORK/tmp/bufs"
  buffers "$WORK/tmp/bufs" prepare
  # the way back for the vault program is ready before vault calls stop working
  if [ -n "$MIG" ] && ! must_live "$VID" $(new_vault); then
    rows | awk -F'\t' -v w="$WORK" '$1=="vault_migrator"{print "rb-migrator|"$7"|"$5"|"$6; print "rb-vault_migrator|"w"/old/vault_migrator.so|"$3"|"$4}' > "$WORK/tmp/bufs"; buffers "$WORK/tmp/bufs" prepare; fi
  log "prepared";;
cutover) [ "${SERVICES_STOPPED:-}" = yes ] || die "stop the keeper, pushers and bots first, then set SERVICES_STOPPED=yes"
  T0=$(date +%s); mv_=$(rows | awk -F'\t' '$1=="vault_migrator"{print $3" "$4}')
  # before anything is replaced: no exit running on the old vault program, and everything the vault step needs is there
  if [ -n "$MIG" ]; then if must_live "$VID" $mv_; then no_old_exit || die "$EXIT_RUNS. Nothing was changed"; have vault_migrator $(mig); have percolator_vault $(new_vault); have rb-vault_migrator $mv_
    elif is "$WORK/tmp/$VID.so" $(mig); then have percolator_vault $(new_vault); have rb-vault_migrator $mv_; fi; fi
  need new
  while IFS=$'\t' read -r -u 9 name id os oz ns nz f; do
    if [ "$name" = vault_migrator ]; then if must_live "$id" $(new_vault); then log "vault already new"; continue; fi
      if must_live "$id" "$os" "$oz"; then have percolator_vault $(new_vault); have rb-vault_migrator "$os" "$oz"   # never put the migrator in without the ways forward and back
        no_old_exit || die "an AMM exit was started on one of our vaults just now. The old vault program is live, the programs before it in the plan are new. $BACK"; fi; fi
    if [ "$name" = percolator_vault ] && [ -n "$MIG" ] && ! must_live "$id" "$ns" "$nz"; then
      # the migrator is live, so no exit can start any more: this look is final
      # strangers' vaults that already use the new fields stay as they are: the old program did not take them before either
      no_old_exit || { log "an AMM exit started just before the vault calls stopped: putting the old vault program back"; export LEAVE_USED=yes; vaults shrink; r=$?; [ $r = 3 ] && die "one of our vaults already uses the new fields and another has an exit from the old program: neither way is open. Do not run it again, tell the lead"; [ $r = 0 ] || die "the vaults are not all at 304 B; run cutover again"; all_vaults 304
        swap "percolator_vault (old)" "$id" $mv_ rb-vault_migrator "$os" "$oz"; die "the old vault program is live again, the programs before it in the plan are new. $BACK"; }
      vaults grow || die "the vaults are not all at 320 B yet; run cutover again"; all_vaults 320; fi
    swap "$name" "$id" "$ns" "$nz" "$name" "$os" "$oz"
  done 9< <(rows); [ -z "$MIG" ] || all_vaults 320; log "cutover done in $(($(date +%s) - T0)) s; now set coreRules=portfolio-v1 and start the services";;
verify) checks new || die "verify failed"; [ -z "$VID" ] || all_vaults 320; [ -z "$MIG" ] || no_old_exit || die "one of our vaults has an AMM exit that the new vault program does not know. Do not start the services, tell the lead"; log "verify ok";;
rollback-prepare) while IFS=$'\t' read -r name id os oz ns nz f; do [ "$name" = percolator_vault ] && [ -n "$MIG" ] && continue; [ -f "$WORK/old/$name.so" ] || die "$name: no saved ELF"; echo "rb-$name|$WORK/old/$name.so|$os|$oz"; done < <(rows) > "$WORK/tmp/rb"
  mf=$(rows | awk -F'\t' '$1=="vault_migrator"{print "rb-migrator|"$7"|"$5"|"$6}'); [ -n "$mf" ] && { echo "$mf"; rows | awk -F'\t' '$1=="percolator_vault"{print "fw-percolator_vault|"$7"|"$5"|"$6}'; } >> "$WORK/tmp/rb"
  buffers "$WORK/tmp/rb" rollback-prepare; log "rollback buffers ready";;
rollback) [ "${SERVICES_STOPPED:-}" = yes ] || die "stop the services first, then set SERVICES_STOPPED=yes"
  IN_USE="a vault uses the new fields (an AMM exit was armed on the new program), the old program cannot hold them"
  need old; mv_=$(rows | awk -F'\t' '$1=="vault_migrator"{print $3" "$4}'); mg=$(rows | awk -F'\t' '$1=="vault_migrator"{print $5" "$6}'); stuck=
  if [ -n "$MIG" ]; then
    if must_live "$VID" $mv_; then chain expect 304 > /dev/null 2>&1; case $? in 0) ;; 1) vaults can-shrink; case $? in 0) ;; 3) die "$IN_USE. If you went back with LEAVE_USED=yes, every later step needs it too. Nothing was changed";; *) die "cannot check the vaults; run rollback again";; esac
        stuck=1; have rb-migrator $mg; have rb-vault_migrator $mv_; have fw-percolator_vault $(new_vault);; *) die "vault sizes are not confirmed (304 B); run rollback again";; esac
    elif is "$WORK/tmp/$VID.so" $mg; then have rb-vault_migrator $mv_   # no new exit can start any more: this look is final
      vaults can-shrink; case $? in 0) ;; 3) no_old_exit || die "$IN_USE, and another vault has an exit from the old program: neither way is open. Nothing was changed. Do not run it again, tell the lead"; die "$IN_USE. Nothing was changed. Go forward: prepare, then cutover";; *) die "cannot check the vaults; run rollback again";; esac
    else have rb-migrator $mg; have rb-vault_migrator $mv_; have fw-percolator_vault $(new_vault)
      vaults can-shrink; case $? in 0) ;; 3) die "$IN_USE. Nothing was changed. Go forward: prepare, then cutover";; *) die "cannot check the vaults; run rollback again";; esac; fi; fi
  while IFS=$'\t' read -r -u 9 name id os oz ns nz f; do
    # the old vault program over longer vaults (its calls fail there): the migrator goes in once more and shortens them
    [ "$name" = vault_migrator ] && [ -n "$stuck" ] && { log "the old vault program is live over 320 B vaults: putting the migrator back to shorten them"; swap "vault_migrator (repair)" "$id" "$ns" "$nz" rb-migrator "$os" "$oz"; }
    if [ "$name" = percolator_vault ] && [ -n "$MIG" ]; then
      if must_live "$id" "$ns" "$nz"; then vaults can-shrink; case $? in 0) ;; 3) die "$IN_USE. The vault program was not touched. Go forward: prepare, then cutover";; *) die "cannot check the vaults; run rollback again";; esac
        have fw-percolator_vault "$ns" "$nz"; have rb-vault_migrator $(rows | awk -F'\t' '$1=="vault_migrator"{print $3" "$4}'); swap "vault_migrator (shrink)" "$id" "$os" "$oz" rb-migrator "$ns" "$nz"; fi; continue; fi
    if [ "$name" = vault_migrator ] && ! must_live "$id" "$os" "$oz"; then is "$WORK/tmp/$id.so" "$ns" "$nz" || die "$name: the live program is neither ${ns:0:8} nor ${os:0:8}; not touched"
      vaults shrink; case $? in 0) ;;
        3) log "$IN_USE: putting the new vault program back"; vaults grow || die "the vaults are not all at 320 B yet; run rollback again"; all_vaults 320; swap "percolator_vault (new)" "$id" $(new_vault) fw-percolator_vault "$ns" "$nz"
           die "$IN_USE. The new vault program is live again. Go forward: prepare, then cutover";;
        *) die "the vaults are not all at 304 B yet; the migrator stays live; run rollback again";; esac; fi
    [ "$name" = vault_migrator ] && all_vaults 304
    swap "$name" "$id" "$os" "$oz" "rb-$name" "$ns" "$nz"
    [ "$name" = vault_migrator ] && all_vaults 304
  done 9< <(rows | tail -r); checks old > "$WORK/tmp/old.log" 2>&1 || { cat "$WORK/tmp/old.log"; die "a program is not the old one; run rollback again"; }
  log "rollback done; set coreRules=leg-v1 and start the services";;
verify-old) checks old || die "verify-old failed"; [ -z "$MIG" ] || all_vaults 304; log "verify-old ok";;
*) die "unknown step $STEP";;
esac
