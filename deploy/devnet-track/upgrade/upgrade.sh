#!/usr/bin/env bash
# upgrade.sh STEP  : devnet track upgrade, all programs in place. Never runs on mainnet (genesis check in every step).
# STEP: check | prepare | cutover | verify | rollback-prepare | rollback
#   check             read-only: cluster, authority, on-chain hashes, balance
#   prepare           saves the live ELFs, extends programs, writes and checks all buffers. Live programs keep running.
#   cutover           upgrades every program in plan order, migrates the vaults between the two vault rows. Services must be stopped.
#   verify            read-only: every program has its new hash, every vault is 320 B
#   rollback-prepare  writes buffers from the ELFs saved by `prepare`
#   rollback          puts the old programs back in reverse order (vaults shrink first; refuses if the new vault fields are in use)
# Every step can be run again after a stop.
# env: KEY (authority keypair file), RPC_URL, WORK (state dir), CLUSTER=devnet|local, SOLANA (CLI 4.4.2), WEB3
set -uo pipefail
H=$(cd "$(dirname "$0")" && pwd); STEP=${1:?step}; : "${KEY:?}" "${WORK:?}"; CLUSTER=${CLUSTER:-devnet}
RPC_URL=${RPC_URL:-http://127.0.0.1:8821/pusher}; export RPC_URL KEY
# bulk buffer writes: on devnet at the gateway's lowest priority and one program at a time, so the running keeper keeps its RPC budget
if [ "$CLUSTER" = devnet ]; then W_URL=${W_URL:-http://127.0.0.1:8821/monitor}; PAR=${PAR:-1}; TRIES=12; else W_URL=${W_URL:-$RPC_URL}; PAR=${PAR:-3}; TRIES=6; fi
S=${SOLANA:-/Users/khubair/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana}
export WEB3=${WEB3:-/Users/khubair/leanmig/lanes/repin-latest-1223/w/comp/companions/node_modules/@solana/web3.js}
PLAN=${PLAN:-$H/plan.tsv}; mkdir -p "$WORK/keys" "$WORK/old" "$WORK/tmp"; chmod 700 "$WORK/keys"; CFG=$WORK/solana.yml; [ -f "$CFG" ] || : > "$CFG"
log() { echo "$(date -u +%T) $*" | tee -a "$WORK/run.log"; }; die() { log "STOP: $*"; exit 2; }
sol() { "$S" --config "$CFG" -u "$RPC_URL" "$@"; }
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
genesis=$(curl -s --max-time 20 "$RPC_URL" -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | sed 's/.*"result":"\([^"]*\)".*/\1/')
DEV=EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG; MAIN=5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d
[ "$genesis" = $MAIN ] && die "this is mainnet"
if [ "$CLUSTER" = devnet ]; then [ "$genesis" = $DEV ] || die "genesis '$genesis' is not devnet"; else [[ "$RPC_URL" == http://127.0.0.1:* && -n "$genesis" && "$genesis" != $DEV ]] || die "local needs a local validator"; fi
AUTH=$(sol address -k "$KEY") || die "cannot read KEY"
rows() { grep -v '^#' "$PLAN"; }
# live ELF of a program or buffer -> file; prints nothing
dump() { local n; for n in 1 2 3 4; do sol program dump "$1" "$2" > /dev/null 2>&1 && return 0; sleep 2; done; return 1; }
# is FILE = the ELF with hash $2 and size $3 followed by zeros only?
is() { [ "$(head -c "$3" "$1" | shasum -a 256 | cut -c1-64)" = "$2" ] && [ "$(tail -c +$(($3 + 1)) "$1" | tr -d '\0' | wc -c | tr -d ' ')" = 0 ]; }
live_is() { dump "$1" "$WORK/tmp/$1.so" && is "$WORK/tmp/$1.so" "$2" "$3"; }
buffer() { # NAME FILE SHA SIZE : write (resumable) and check a buffer
  local k=$WORK/keys/$1.json b; [ -f "$k" ] || "$S"-keygen new --no-bip39-passphrase --silent -o "$k" > /dev/null || die keygen; b=$(sol address -k "$k")
  [ "$(sha "$2")" = "$3" ] || die "$1: file hash is not the planned one"
  local t; for t in $(seq $TRIES); do
    if dump "$b" "$WORK/tmp/$b.so" && is "$WORK/tmp/$b.so" "$3" "$4"; then log "$1: buffer $b ok (${3:0:8})"; return 0; fi
    local h=0; while ! keeper_ok && [ $h -lt 40 ]; do [ $h = 0 ] && log "keeper health is bad: waiting before the next write"; h=$((h + 1)); sleep 15; done
    "$S" --config "$CFG" -u "$W_URL" program write-buffer "$2" --buffer "$k" --buffer-authority "$KEY" --keypair "$KEY" --use-rpc --with-compute-unit-price 1000 >> "$WORK/write.log" 2>&1 || sleep 5
  done; die "$1: buffer not complete after $TRIES tries (see write.log)"; }
buffers() { # LIST STEP : write all buffers in LIST (name|file|sha|size), PAR at a time
  local g r=0 p=(); for g in $(seq 0 $((PAR - 1))); do ( n=0; while IFS='|' read -r a b c d; do [ $((n++ % PAR)) = $g ] && buffer "$a" "$b" "$c" "$d"; done < "$1"; true ) & p[$g]=$!; done
  for g in $(seq 0 $((PAR - 1))); do wait ${p[$g]} || r=1; done; [ $r = 0 ] || die "a buffer failed; run $2 again"; }
# make room: the loader shrinks a program to the ELF it gets, so after the small migrator the vault program is too short for the next ELF
room() { # NAME PROGRAM SIZE
  local cap a t; for t in 1 2 3 4 5; do cap=$(sol program show "$2" 2>/dev/null | sed -n 's/.*Data Length: \([0-9]*\).*/\1/p'); [ -n "$cap" ] && { [ "$cap" -ge "$3" ] && return 0
      a=$(($3 - cap)); [ $a -lt 10240 ] && a=10240; sol program extend "$2" $a --keypair "$KEY" >> "$WORK/upgrade.log" 2>&1 && log "$1: extended $cap by $a"; }; sleep 1; done; die "$1: cannot extend the program to $3 bytes (see upgrade.log)"; }
swap() { # NAME PROGRAM SHA SIZE BUFKEYNAME
  local b t r; if live_is "$2" "$3" "$4"; then log "$1: already ${3:0:8}"; return 0; fi
  b=$(sol address -k "$WORK/keys/$5.json"); dump "$b" "$WORK/tmp/$b.so" && is "$WORK/tmp/$b.so" "$3" "$4" || die "$1: buffer is missing or wrong; run the prepare step"
  room "$1" "$2" "$4"
  for t in 1 2 3 4 5 6; do
    if sol program upgrade "$b" "$2" --upgrade-authority "$KEY" --keypair "$KEY" >> "$WORK/upgrade.log" 2>&1; then
      # confirmed. A lagging RPC node can still serve the old program for a while (2 minutes on 22 Dec): keep reading, do not resend
      for r in $(seq 60); do live_is "$2" "$3" "$4" && { log "$1: now ${3:0:8}"; return 0; }; sleep 3; done; die "$1: upgrade confirmed, but the RPC still serves another program; run this step again"
    fi
    live_is "$2" "$3" "$4" && { log "$1: now ${3:0:8}"; return 0; }; sleep 2; done
  die "$1: upgrade did not land"; }
vaults() { node "$H/vault-migrate.mjs" "$1" "$2" 2>&1 | tee -a "$WORK/run.log"; return "${PIPESTATUS[0]}"; }
checks() { local bad=0 name id os oz ns nz f p; rm -f "$WORK"/tmp/*.show
  while IFS=$'\t' read -r name id os oz ns nz f; do [ "$name" = vault_migrator ] && continue; rm -f "$WORK/tmp/$id.so"; ( dump "$id" "$WORK/tmp/$id.so"; sol program show "$id" > "$WORK/tmp/$id.show" 2>&1 ) & p="${p:-} $!"; [ $(echo $p | wc -w) -ge 4 ] && { wait $p; p=; }; done < <(rows); wait ${p:-}
  while IFS=$'\t' read -r name id os oz ns nz f; do
    [ "$(sha "$f")" = "$ns" ] || { log "$name: file hash wrong"; bad=1; }
    [ "$(od -An -tu4 -j48 -N4 "$f" | tr -d ' ')" = 3 ] || { log "$name: not sBPF v3, the loader would refuse it"; bad=1; }
    grep -q "Authority: $AUTH" "$WORK/tmp/$id.show" || { log "$name: KEY is not the upgrade authority"; bad=1; }
    if [ "$name" != vault_migrator ]; then [ -s "$WORK/tmp/$id.so" ] || { log "$name: dump failed"; bad=1; continue; }
      if is "$WORK/tmp/$id.so" "$ns" "$nz"; then log "$name: new (${ns:0:8})"; elif is "$WORK/tmp/$id.so" "$os" "$oz" || [ "$name" = percolator_vault ]; then log "$name: not upgraded yet"; [ "$1" = new ] && bad=1; else log "$name: unknown program on chain"; bad=1; fi; fi
  done < <(rows); return $bad; }
VID=$(rows | awk -F'\t' '$1=="percolator_vault"{print $2}')
case $STEP in
check) checks any || die "check failed"; log "authority $AUTH balance $(sol balance "$AUTH")"; [ -z "$VID" ] || vaults status "$VID"; need=$(rows | awk -F'\t' '{s+=$6+45; if ($6>$4) s+=$6-$4+10240} END {printf "%.2f", s*2575/1e9}'); log "SOL held by buffers and extensions while running: about $need (buffers come back at cutover)";;
prepare) checks any || die "check failed"
  while IFS=$'\t' read -r name id os oz ns nz f; do
    if [ "$name" != percolator_vault ] && [ ! -f "$WORK/old/$name.so" ]; then live_is "$id" "$os" "$oz" || die "$name: live program is not the planned old one"; head -c "$oz" "$WORK/tmp/$id.so" > "$WORK/old/$name.so"; fi
    room "$name" "$id" "$nz"
  done < <(rows)
  while IFS=$'\t' read -r name id os oz ns nz f; do echo "$name|$f|$ns|$nz"; done < <(rows) > "$WORK/tmp/bufs"
  buffers "$WORK/tmp/bufs" prepare
  log "prepared";;
cutover) [ "${SERVICES_STOPPED:-}" = yes ] || die "stop the keeper, pushers and bots first, then set SERVICES_STOPPED=yes"
  T0=$(date +%s); while IFS=$'\t' read -r -u 9 name id os oz ns nz f; do
    if [ "$name" = vault_migrator ]; then nv=$(rows | awk -F'\t' '$1=="percolator_vault"{print $5" "$6}'); if live_is "$id" $nv; then log "vault already new"; continue; fi; fi
    if [ "$name" = percolator_vault ] && ! live_is "$id" "$ns" "$nz"; then vaults grow "$id" || die "vault migration failed; run cutover again"; fi
    swap "$name" "$id" "$ns" "$nz" "$name"
  done 9< <(rows); log "cutover done in $(($(date +%s) - T0)) s; now set coreRules=portfolio-v1 and start the services";;
verify) checks new || die "verify failed"; [ -z "$VID" ] || vaults status "$VID" | grep -q '(0 at 304 B' || die "a vault is not migrated"; log "verify ok";;
rollback-prepare) while IFS=$'\t' read -r name id os oz ns nz f; do [ "$name" = percolator_vault ] && continue; [ -f "$WORK/old/$name.so" ] || die "$name: no saved ELF"; echo "rb-$name|$WORK/old/$name.so|$os|$oz"; done < <(rows) > "$WORK/tmp/rb"
  mf=$(rows | awk -F'\t' '$1=="vault_migrator"{print "rb-migrator|"$7"|"$5"|"$6}'); [ -n "$mf" ] && echo "$mf" >> "$WORK/tmp/rb"
  buffers "$WORK/tmp/rb" rollback-prepare; log "rollback buffers ready";;
rollback) [ "${SERVICES_STOPPED:-}" = yes ] || die "stop the services first, then set SERVICES_STOPPED=yes"
  [ -z "$VID" ] || vaults can-shrink "$VID" || die "vault fields are in use (an AMM exit was armed): nothing was changed; fix forward"
  while IFS=$'\t' read -r -u 9 name id os oz ns nz f; do
    if [ "$name" = percolator_vault ]; then live_is "$id" "$ns" "$nz" && swap "vault_migrator (shrink)" "$id" "$os" "$oz" rb-migrator; continue; fi
    if [ "$name" = vault_migrator ]; then if live_is "$id" "$ns" "$nz"; then vaults shrink "$id" || die "vaults not shrunk; fix forward"; fi; fi
    swap "$name" "$id" "$os" "$oz" "rb-$name"
  done 9< <(rows | tail -r); log "rollback done; set coreRules=leg-v1 and start the services";;
*) die "unknown step $STEP";;
esac
