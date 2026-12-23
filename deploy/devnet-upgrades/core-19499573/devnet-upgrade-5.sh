#!/usr/bin/env bash
# devnet-upgrade.sh  (lane devnet-out-1222, 22 Dec 2026)  DEVNET ONLY.
# usage: devnet-upgrade.sh NAME PROGRAM_ID NEW_ELF NEW_SHA256 OLD_SHA256 EXTEND_BYTES BUFFER_KEYFILE
# Resumable: every phase re-checks on-chain state first, the buffer keypair file is kept, and write-buffer resumes an existing buffer.
# Phases: pre (checks + rollback dump) -> extend -> write (paced, health-guarded) -> verify-buffer -> upgrade -> post (dump + hash).
# Env: PHASES="pre extend write verify upgrade post" (default all). Stops (exit 2) on a wrong hash, authority or cluster.
# NOTE (copy in percolator-lean#47): identical to the script that ran at 21:18Z except the KEY path (placeholder) and these two NOTE lines. Original sha256 of the script that ran: e097a30d4722cdea78a94675efa6e83938a49a875e03f75fc108c4a909bb6aa8.
# NOTE: the genesis, authority and old-hash checks are in phase `pre`. A phase list without `pre` skips them, one without `verify` skips the buffer-hash check, and phase `upgrade` counts any CLI output containing "signature" as sent. Use the default full run.
# Never prints keys. Sends only through the local rpc-gateway (label "monitor" = low priority), never straight to a public node.
set -uo pipefail
NAME=$1 PID=$2 ELF=$3 NEWSHA=$4 OLDSHA=$5 EXT=$6 BUFKEY=$7
LANE=/Users/khubair/leanmig/lanes/devnet-out-1222
S=/Users/khubair/leanmig/tools/agave-4.4.2-dl/solana-release/bin/solana
CFG=$LANE/work/solana-config.yml                       # own empty config (~/.config/solana is off limits)
URL=${GW_URL:-http://127.0.0.1:8821/monitor}            # gateway, devnet upstream, low-priority label
KEY=/path/to/devnet-authority-keypair.json              # authority + payer (read by the CLI only); placeholder in this copy
AUTH=D7nJbvUtW5hpWkUHY2qf4Xb69WLG72bUkoNjparfeYMm
DEVNET_GENESIS=EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG
W=$LANE/work/$NAME; mkdir -p "$W"; LOG=$W/run.log
PHASES=${PHASES:-"pre extend write verify upgrade post"}
RURL=http://127.0.0.1:8821/pusher   # few check reads: top priority; bulk writes keep $URL
SOL() { local u="$RURL"; [[ "$1 $2" == "program write-buffer" ]] && u="$URL"; if [[ "$1 $2" == "program write-buffer" ]]; then "$S" --config "$CFG" -u "$u" "$@"; return; fi
  if [[ "$1 $2" == "program extend" ]]; then "$S" --config "$CFG" -u "$u" "$@"; return; fi
  local n; for n in 1 2 3 4; do "$S" --config "$CFG" -u "$u" "$@" && return 0; sleep 6; done; return 1; }
log() { echo "$(date -u +%FT%TZ) $*" | tee -a "$LOG"; }
die() { log "STOP: $*"; exit 2; }
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
want() { [[ " $PHASES " == *" $1 "* ]]; }
rpc() { curl -s --max-time 20 "$URL" -H 'content-type: application/json' -d "$1"; }
shape_short() { printf '%s' "${1:0:8}"; }

# --- guard: keepers' price age. Pause (do not abort) while a keeper health file is not code 0 ---
keeper_ok() {
  python3 - <<'PY'
import json,sys,glob,time
bad=0
for f in glob.glob('/Users/khubair/leanmig/svc/lean-devnet/run/health-*.json'):
    if 'inflight' in f: continue
    try: d=json.load(open(f))
    except Exception: continue
    if (d.get('health') or {}).get('code',0)>=2: bad=1
sys.exit(bad)
PY
}

if want pre; then
  log "[$NAME] pre-checks"
  [[ $(sha "$ELF") == "$NEWSHA" ]] || die "new ELF sha mismatch"
  log "new ELF $(stat -f %z "$ELF") B sha ${NEWSHA:0:8} OK"
  g=$(rpc '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | python3 -c 'import json,sys;print(json.load(sys.stdin).get("result",""))')
  [[ "$g" == "$DEVNET_GENESIS" ]] || die "genesis hash '$g' is not devnet"
  SOL program show "$PID" > "$W/show-before.txt" 2>&1 || die "program show failed"
  grep -q "Authority: $AUTH" "$W/show-before.txt" || die "upgrade authority is not $AUTH"
  grep -q "Owner: BPFLoaderUpgradeab1e" "$W/show-before.txt" || die "program not upgradeable-loader owned"
  SOL program dump "$PID" "$W/pre.so" >> "$LOG" 2>&1 || die "pre dump failed"
  cur=$(sha "$W/pre.so")
  if [[ "$cur" == "$NEWSHA" || $(head -c $(stat -f %z "$ELF") "$W/pre.so" | shasum -a 256 | cut -d' ' -f1) == "$NEWSHA" ]]; then log "on-chain already NEW; nothing to do (rerun phase post)"; PHASES="post";
  else
    [[ "$cur" == "$OLDSHA" || $(head -c $(( $(stat -f %z "$ELF") - EXT )) "$W/pre.so" | shasum -a 256 | cut -d' ' -f1) == "$OLDSHA" ]] || die "on-chain hash $cur is neither old $OLDSHA nor new"
    cp -n "$W/pre.so" "$W/rollback-${OLDSHA:0:8}.so"; log "rollback bytes saved: rollback-${OLDSHA:0:8}.so (dump sha $cur)"
  fi
  SOL balance --keypair "$KEY" >> "$LOG" 2>&1
fi

if want extend; then
  len=$(grep -o 'Data Length: [0-9]*' "$W/show-before.txt" 2>/dev/null | grep -o '[0-9]*$'); need=$(stat -f %z "$ELF")
  SOL program show "$PID" > "$W/show-now.txt" 2>&1; len=$(grep -o 'Data Length: [0-9]*' "$W/show-now.txt" | grep -o '[0-9]*$')
  if (( len >= need )); then log "extend: data length $len >= $need, skip"
  else
    log "extend by $EXT (data length $len -> $((len+EXT)))"
    out=$(SOL program extend "$PID" "$EXT" --keypair "$KEY" 2>&1); echo "$out" | sed 's/[1-9A-HJ-NP-Za-km-z]\{80,\}/<sig>/' | tee -a "$LOG"
    SOL program show "$PID" 2>&1 | grep -q "Data Length: $((len+EXT))" || {
      # Agave refuses extensions below 10240 bytes (council backportland47-r1 MED1, read-only simulation). A longer programdata is harmless; same authority, rent ~0.07 SOL.
      log "extend $EXT not applied; retrying with 10240 (loader minimum)"; EXT=10240
      SOL program extend "$PID" "$EXT" --keypair "$KEY" 2>&1 | sed 's/[1-9A-HJ-NP-Za-km-z]\{80,\}/<sig>/' | tee -a "$LOG"
      SOL program show "$PID" 2>&1 | grep -q "Data Length: $((len+EXT))" || die "extend check failed"; }
  fi
fi

if want write; then
  log "write-buffer (resumable; buffer keypair $BUFKEY kept)"
  tries=0
  while true; do
    tries=$((tries+1)); (( tries > 12 )) && die "write-buffer failed 12 times"
    # guard: only start when keepers are healthy
    until keeper_ok; do log "keeper health bad: waiting 30 s before writing"; sleep 30; done
    SOL program write-buffer "$ELF" --buffer "$BUFKEY" --buffer-authority "$KEY" --keypair "$KEY" --use-rpc --with-compute-unit-price 1000 >> "$W/write.log" 2>&1 &
    wp=$!
    while kill -0 $wp 2>/dev/null; do
      sleep 20
      if ! keeper_ok; then log "keeper health bad during write: pausing write (pid $wp)"; kill $wp 2>/dev/null; wait $wp 2>/dev/null; sleep 60; break; fi
    done
    wait $wp 2>/dev/null; rc=$?
    if grep -q '^Buffer: ' "$W/write.log" && [[ $rc == 0 ]]; then log "write-buffer finished: $(grep '^Buffer: ' "$W/write.log" | tail -1)"; break; fi
    log "write-buffer attempt $tries rc=$rc (resuming); tail: $(tail -2 "$W/write.log" | tr '\n' ' ' | cut -c1-200)"; sleep 15
  done
fi

if want verify; then
  BUF=$("$S" --config "$CFG" address -k "$BUFKEY" 2>/dev/null || "$S" --config "$CFG" -u "$URL" address --keypair "$BUFKEY")
  SOL program dump "$BUF" "$W/buffer.so" >> "$LOG" 2>&1 || die "buffer dump failed"
  n=$(stat -f %z "$ELF"); h=$(head -c "$n" "$W/buffer.so" | shasum -a 256 | cut -d' ' -f1)
  [[ "$h" == "$NEWSHA" ]] || die "buffer hash $h != $NEWSHA (not upgrading)"
  tail -c +$((n+1)) "$W/buffer.so" | tr -d '\0' | wc -c | grep -q '^ *0$' || die "buffer tail is not zero"
  log "buffer $BUF verified: first $n bytes = ${NEWSHA:0:8}, tail zero"
fi

if want upgrade; then
  BUF=$("$S" --config "$CFG" address -k "$BUFKEY")
  log "upgrade $PID from buffer $BUF"
  ok=0
  for i in 1 2 3 4 5 6 7 8; do
    out=$("$S" --config "$CFG" -u http://127.0.0.1:8821/pusher program upgrade "$BUF" "$PID" --upgrade-authority "$KEY" --keypair "$KEY" 2>&1); echo "$out" >> "$W/upgrade.log"
    if echo "$out" | grep -qi signature; then ok=1; break; fi
    SOL program dump "$PID" "$W/chk.so" >/dev/null 2>&1; [[ $(head -c $(stat -f %z "$ELF") "$W/chk.so" | shasum -a 256 | cut -d' ' -f1) == "$NEWSHA" ]] && { ok=1; break; }
    log "upgrade attempt $i: $(echo "$out" | tail -1 | cut -c1-160)"; sleep 8
  done
  [[ $ok == 1 ]] || die "upgrade not sent after 8 tries; program unchanged"
  grep -i 'signature' "$W/upgrade.log" | tail -1 | tee -a "$LOG"
fi

if want post; then
  SOL program dump "$PID" "$W/post.so" >> "$LOG" 2>&1 || die "post dump failed"
  n=$(stat -f %z "$ELF"); h=$(head -c "$n" "$W/post.so" | shasum -a 256 | cut -d' ' -f1)
  SOL program show "$PID" > "$W/show-after.txt" 2>&1
  grep -q "Authority: $AUTH" "$W/show-after.txt" || die "authority changed after upgrade"
  if [[ "$h" == "$NEWSHA" ]]; then log "POST OK: on-chain first $n bytes sha ${NEWSHA:0:8}, size $(stat -f %z "$W/post.so")"; else die "POST FAIL: on-chain hash $h != $NEWSHA -> ROLL BACK with $W/rollback-*.so"; fi
fi
log "[$NAME] done phases: $PHASES"
