#!/bin/bash
# relay-slim.sh look | dry | WORD=yes next | WORD=yes back : the relay of the three order servers (127.0.0.1:24870), shim.mjs 0e3c4e65 <-> shim-slim.mjs (each fill posted once, one question for all signatures; percolator-lean#135). Devnet. Made from order-path-review-1230/switch/relay.sh.
# next: puts the file beside the old one, writes its name into svc/run/shim-file and starts the relay again. If it is not well within 20 s, the old one comes back by itself (launchd waits up to 10 s before it starts a job again that it started less than 10 s ago). back: the same way round.
# The servers stay up; an order that comes in the second of the restart is sent again by them. READY.py afterwards: C["order_path"]["relay"]["files"] = {"shim-slim.mjs": <the hash below>}
set -euo pipefail
export PATH=/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:/usr/sbin
HERE=$(cd "$(dirname "$0")" && pwd); L=${LT:-$HOME/leanmig/lanes/live-test-1225}; O=$L/frozen/orders; D=$L/svc/run; U=gui/$(id -u); J=${JOB:-com.percolator.livetest-shim}; PORT=${RELAY_PORT:-24870}; F=${NEWFILE:-$HERE/shim-slim.mjs}
OLD=shim.mjs OLDSUM=0e3c4e65a80b82cc701dadad86f1bdf59e6161c41b5e6dd0d89f9e74b89e7af9 NEW=shim-slim.mjs NEWSUM=${NEWSUM:-97dc53e3e6dba4c200ebc94b63f82229405606f365308a36a0676f7c49b9d1aa} COUNCIL=${COUNCIL:-$HOME/audit2/council} FAST=${FAST:-$HOME/leanmig/lanes/fastread-orders-1231/RESULT.md}
say() { echo "$(date -u +%H:%M:%SZ) $*"; }; die() { say "STOP: $*"; exit 1; }; sha() { shasum -a 256 "$1" | cut -c1-64; }
pid() { { launchctl print "$U/$J" 2>/dev/null || true; } | awk '$1=="pid"{print $3; exit}'; }; runs() { local p; p=$(pid); [ -z "$p" ] || ps -o command= -p "$p" | grep -oE '[^ /]+\.mjs' | tail -1; }
well() { python3 -I - "$PORT" "$1" <<'P'
import json, sys, time, urllib.request
at, least = f"http://127.0.0.1:{sys.argv[1]}/", int(sys.argv[2])
get = lambda d=None: json.load(urllib.request.urlopen(urllib.request.Request(at, json.dumps(d).encode() if d else None, {"content-type": "application/json"}), timeout=8))
clock = lambda o: get({"jsonrpc": "2.0", "id": 1, "method": "getMultipleAccounts", "params": [["SysvarC1ock11111111111111111111111111111111"], {"encoding": "base64", "commitment": "processed", **o}]})
a = get(); time.sleep(1.2); h = get(); fresh, whole = clock({"dataSlice": {"offset": 0, "length": 8}}), clock({})
bad = [w for w, ok in (("health", h["ok"]), ("no new block hashes", h["hashSlot"] > a["hashSlot"]), (f"keeps {h['kept']} accounts, had {least}", h["kept"] >= least * 0.95), ("a fresh read fails", "result" in fresh), ("a whole read fails", "result" in whole), ("the new relay has no line for what is confirmed", "posts" not in h or h.get("line") is True)) if not ok]
print("; ".join(bad) or f"well: line {h['ws']}, slot {h['hashSlot']}, {h['kept']} accounts kept, both reads answered"); sys.exit(1 if bad else 0)
P
}
kept() { curl -s -m 5 "http://127.0.0.1:$PORT/" | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["kept"])' 2>/dev/null || echo 0; }
swap() { local was had r="" t w=$3; was=$(pid); had=$2; echo "$1" > "$D/shim-file.new"; mv "$D/shim-file.new" "$D/shim-file"; t=$(date +%s); launchctl kickstart -k "$U/$J" >/dev/null || true
  while [ $(($(date +%s) - t)) -lt "$w" ]; do sleep 0.5; if [ "$(pid)" != "$was" ] && [ "$(runs)" = "$1" ] && r=$(well "$had" 2>/dev/null); then say "$1 runs, $r ($(($(date +%s) - t)) s)"; return 0; fi; done; say "$1 after $w s: ${r:-no answer}"; return 1; }
passed() { python3 -I - "$COUNCIL" "$NEWSUM" "$FAST" <<'P'
import glob, os, re, sys
for f in glob.glob(sys.argv[1] + "/*-r[0-9]*/RESULT.md"):
    t = open(f, errors="replace").read()
    if re.match(r"LABEL: PASS SCORE: [\d.]+ VETOES: 0\s*\n", t) and re.search(r"^FILE \S+ sha256 " + sys.argv[2] + r"\s*$", t, re.M): print(f); sys.exit(0)
# or the fast read (INFRA-014): this one file, no serious fault, and exactly these two files
want = [("orders-server-slim.mjs", "b9dc11067662614bb34069ac9056ab71aff29d1f27a0aad3f5103220538dd472"), ("shim-slim.mjs", "97dc53e3e6dba4c200ebc94b63f82229405606f365308a36a0676f7c49b9d1aa")]
try: t = open(sys.argv[3]).read()
except OSError: sys.exit(1)
if t.startswith("STATUS: DONE\nSERIOUS: none\n") and sorted(re.findall(r"^FILE (\S+) sha256 (\S+)[ \t]*$", t, re.M)) == want and sys.argv[2] in [h for _, h in want]: print(sys.argv[3]); sys.exit(0)
sys.exit(1)
P
}
case "${1:-look}" in
look) say "runs $(runs), shim-file says $(cat "$D/shim-file" 2>/dev/null || echo "nothing (= $OLD)"); $(well 0 2>&1 | tail -1)"; r=$(passed) && say "passed: $r" || say "neither a council nor the fast read passes ${NEWSUM:0:8}"; exit 0 ;;
# dry: every check of next, and nothing else
next|dry) [ "$1" = dry ] || [ "${WORD:-}" = yes ] || die "only with WORD=yes"; [ ! -e "$(dirname "$L")/QUIET" ] || die "lanes/QUIET exists: not now"; r=$(passed) || die "neither a plain PASS nor the fast read names sha256 $NEWSUM: nothing changed"
  [ "$(runs)" = "$OLD" ] && [ "$(sha "$O/$OLD")" = "$OLDSUM" ] || die "it is not $OLD ${OLDSUM:0:8} that runs: nothing changed"; [ "$(sha "$F")" = "$NEWSUM" ] || die "$F is not ${NEWSUM:0:8}: nothing changed"; w=$(well 0) || die "the relay is not well now ($w): nothing changed"
  if [ "$1" = dry ]; then say "dry: all good, next would put $NEW ${NEWSUM:0:8} in and start the relay again ($r)"; exit 0; fi
  cp "$F" "$O/$NEW.new"; mv "$O/$NEW.new" "$O/$NEW"; k=$(kept); swap "$NEW" "$k" 20 || { say "NOT GOOD: the old relay comes back"; swap "$OLD" "$k" 45 || die "THE OLD RELAY IS NOT WELL EITHER: look at $L/svc/logs/shim.log"; exit 1; }
  say "way back: WORD=yes $0 back" ;;
back) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; [ "$(sha "$O/$OLD")" = "$OLDSUM" ] || die "$O/$OLD is not ${OLDSUM:0:8}: nothing changed"; swap "$OLD" 0 45 || die "THE OLD RELAY IS NOT WELL: look at $L/svc/logs/shim.log" ;;
*) die "usage: relay-slim.sh look | dry | next | back" ;;
esac
