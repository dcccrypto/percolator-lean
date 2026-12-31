#!/bin/bash
# servers-slim.sh look | WORD=yes again | WORD=yes next | WORD=yes back : the three order servers, orders-server-35.mjs e4ade5a7 <-> orders-server-slim.mjs (one line for a whole program, done means confirmed; percolator-lean, the PR on top of #135). Devnet.
# One server after the other, two trade on: old and new sign together (same names, same messages). One that is well is touched only while both others are well; those that are not come first; the first one that does not come back ends the step. A server that is not well within 120 s gets its old file back by itself and the step ends there. Whoever has the page open greets again by himself.
# next needs WORD=yes, no lanes/QUIET, and a plain PASS of a council that names the file. back needs WORD=yes only. Both can be run again.
# again = the button for full servers: each starts again with the file that it runs, so it forgets the seats of people who have left. No council, no new file; also while lanes/QUIET stands.
# READY.py afterwards: C["order_path"]["servers"]["files"] = {"orders-server-slim.mjs": <the hash below>}
set -euo pipefail
export PATH=/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:/usr/sbin
HERE=$(cd "$(dirname "$0")" && pwd); L=${LT:-$HOME/leanmig/lanes/live-test-1225}; O=$L/frozen/orders; D=$L/svc/run; U=gui/$(id -u); J=${JOB:-com.percolator.livetest-orders}; PORT0=${PORT0:-24851}; WAIT=${WAIT:-120}; REST=${REST:-12}
OLD=orders-server-35.mjs OLDSUM=e4ade5a702e20de291f7bb9e198f124a3bafeaadd48e93460c50a051f00b5160 NEW=orders-server-slim.mjs NEWSUM=${NEWSUM:-b9dc11067662614bb34069ac9056ab71aff29d1f27a0aad3f5103220538dd472} F=${NEWFILE:-$HERE/orders-server-slim.mjs} COUNCIL=${COUNCIL:-$HOME/audit2/council}
say() { echo "$(date -u +%H:%M:%SZ) $*"; }; die() { say "STOP: $*"; exit 1; }; sha() { shasum -a 256 "$1" | cut -c1-64; }
pid() { { launchctl print "$U/$J$1" 2>/dev/null || true; } | awk '$1=="pid"{print $3; exit}'; }; runs() { local p; p=$(pid $1); [ -z "$p" ] || ps -o command= -p "$p" | grep -o 'orders-server[^ ]*\.mjs' || true; }
# well I LEAST [SEES]: does server I+1 serve at least LEAST markets, see SEES others (both), hear slots and prices? says what it has
well() { python3 -I - "$PORT0" "$1" "$2" "${3:-2}" <<'P'
import json, sys, time, urllib.request
at, least, sees = f"http://127.0.0.1:{int(sys.argv[1]) + int(sys.argv[2])}/", int(sys.argv[3]), int(sys.argv[4]); get = lambda: json.load(urllib.request.urlopen(at, timeout=5))
try: a = get(); time.sleep(1.5); x = get()
except Exception as e: print("no answer:", type(e).__name__); sys.exit(1)
fresh = sum(1 for m in x["markets"] if m["priceAgeMs"] is not None and m["priceAgeMs"] < 20000)
bad = [w for w, ok in ((f"{len(x['markets'])} markets of {least}", len(x["markets"]) >= least), (f"sees {x['peers']} of 2 servers", x["peers"] >= sees), ("line down", x["ws"] != "down"), ("its slot stands still", int(x["slot"]) > int(a["slot"])), ("no fresh price", fresh > 0)) if not ok]
print("; ".join(bad) or f"well: {len(x['markets'])} markets, {fresh} with a fresh price, line {x['ws']}, subscriptions {x.get('subs', {}).get('lines', 'not said')}"); sys.exit(1 if bad else 0)
P
}
count() { curl -s -m 5 "http://127.0.0.1:$((PORT0 + $1))/" | python3 -I -c 'import json,sys; print(len(json.load(sys.stdin)["markets"]))' 2>/dev/null || echo 0; }
# trades I: it can sign with another one. (When one server is down, the two others see only each other: they are what still trades, and must not be taken for sick)
trades() { well $1 1 1; }
# one I FILE LEAST [SEES]: server I+1 starts again with FILE
one() { local i=$1 was r="" t; was=$(pid $i); touch "$D/servers.planned"; echo "$2" > "$D/orders-bundle.$i.new"; mv "$D/orders-bundle.$i.new" "$D/orders-bundle.$i"; t=$(date +%s); launchctl kickstart -k "$U/$J$i" >/dev/null || true
  while [ $(($(date +%s) - t)) -lt "$WAIT" ]; do sleep 1; if [ "$(pid $i)" != "$was" ] && [ "$(runs $i)" = "$2" ] && r=$(well $i "$3" "${4:-2}"); then say "server $((i+1)) runs $2, $r ($(($(date +%s) - t)) s)"; return 0; fi; done; say "server $((i+1)) with $2 after $WAIT s: ${r:-no answer}"; return 1; }
# others I: the two others have to trade first, for they do it alone
others() { local k r; for k in 0 1 2; do [ $k = "$1" ] || r=$(trades $k) || die "server $((k+1)) does not trade ($r), so server $(($1+1)) is left alone: nothing more was changed. The same step once more begins with the one that does not"; done; }
# sick_first: the servers in their turn, those that do not trade first
sick_first() { local i a="" b=""; for i in 0 1 2; do if trades $i >/dev/null; then b="$b $i"; else a="$a $i"; fi; done; echo "$a$b"; }
# turn I FILE LEAST: server I+1 starts again with FILE. One that trades only while both others do; it is good when it sees all others that trade
turn() { local k n=0; if trades $1 >/dev/null; then others $1; fi; for k in 0 1 2; do [ $k = "$1" ] || ! trades $k >/dev/null || n=$((n+1)); done
  one $1 "$2" "$3" $n || die "server $(($1+1)) IS NOT WELL. Nothing more was changed: $(for k in 0 1 2; do [ $k = "$1" ] || echo "server $((k+1)) $(trades $k || true);"; done) look at $L/svc/logs/orders$1.log, then the same step once more, it begins with this one"; sleep "$REST"; }
# named I FILE: the file that server I+1 takes at its next start, whatever it runs now (a step that was broken off may have left another name)
named() { [ "$(cat "$D/orders-bundle.$1" 2>/dev/null)" = "$2" ] || { say "server $(($1+1)): its next start said $(cat "$D/orders-bundle.$1" 2>/dev/null || echo nothing), now $2"; echo "$2" > "$D/orders-bundle.$1.new"; mv "$D/orders-bundle.$1.new" "$D/orders-bundle.$1"; }; }
passed() { python3 -I - "$COUNCIL" "$NEWSUM" <<'P'
import glob, re, sys
for f in glob.glob(sys.argv[1] + "/*-r[0-9]*/RESULT.md"):
    t = open(f, errors="replace").read()
    if re.match(r"LABEL: PASS SCORE: [\d.]+ VETOES: 0\s*\n", t) and re.search(r"^FILE \S+ sha256 " + sys.argv[2] + r"\s*$", t, re.M): print(f); sys.exit(0)
sys.exit(1)
P
}
case "${1:-look}" in
look) for i in 0 1 2; do n=$(cat "$D/orders-bundle.$i" 2>/dev/null || echo nothing); say "server $((i+1)): $(runs $i), $(well $i 1 || true)$([ "$n" = "$(runs $i)" ] || echo "; ITS NEXT START TAKES $n")"; done; r=$(passed) && say "council: $r" || say "council: no plain PASS on ${NEWSUM:0:8} yet" ;;
again) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; f=(); for i in 0 1 2; do x=$(runs $i); f[$i]=${x:-$(cat "$D/orders-bundle.$i")}; case "${f[$i]}" in "$OLD"|"$NEW") ;; *) die "server $((i+1)) runs neither of the two files: nothing changed" ;; esac; done; n=$(for i in 0 1 2; do count $i; done | sort -n | tail -1)
  for i in $(sick_first); do turn $i "${f[$i]}" "$n"; done; say "all three have started again" ;;
next) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; [ ! -e "$(dirname "$L")/QUIET" ] || die "lanes/QUIET exists: not now"; r=$(passed) || die "no plain PASS names sha256 $NEWSUM: nothing changed"
  [ "$(sha "$O/$OLD")" = "$OLDSUM" ] || die "$O/$OLD is not ${OLDSUM:0:8}: nothing changed"; [ "$(sha "$F")" = "$NEWSUM" ] || die "$F is not ${NEWSUM:0:8}: nothing changed"
  for i in 0 1 2; do case "$(runs $i)" in "$OLD"|"$NEW") ;; *) die "server $((i+1)) runs neither of the two files: nothing changed" ;; esac; r=$(well $i 1) || die "server $((i+1)) is not well now ($r): nothing changed"; done
  cp "$F" "$O/$NEW.new"; mv "$O/$NEW.new" "$O/$NEW"; n=$(count 0)
  for i in 0 1 2; do [ "$(runs $i)" = "$NEW" ] && { named $i "$NEW"; say "server $((i+1)) runs $NEW already"; continue; }; others $i; one $i "$NEW" "$n" || { say "NOT GOOD: server $((i+1)) gets its old file back"; one $i "$OLD" 1 || die "SERVER $((i+1)) IS NOT WELL WITH THE OLD FILE EITHER: look at $L/svc/logs/orders$i.log"; die "server $((i+1)) is back on $OLD; servers before it run $NEW and sign with it. Way back for all: WORD=yes $0 back"; }; sleep "$REST"; done # (a server that has just started takes no order for 14 slots)
  say "all three run $NEW. Way back: WORD=yes $0 back" ;;
back) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; [ "$(sha "$O/$OLD")" = "$OLDSUM" ] || die "$O/$OLD is not ${OLDSUM:0:8}: nothing changed"
  for i in 0 1 2; do named $i "$OLD"; done # first of all: whoever falls over now comes back with the old file
  for i in $(sick_first); do if [ "$(runs $i)" = "$OLD" ] && well $i 1 >/dev/null; then say "server $((i+1)) runs $OLD already"; else turn $i "$OLD" 1; fi; done; say "all three run $OLD" ;;
*) die "usage: servers-slim.sh look | again | next | back" ;;
esac
