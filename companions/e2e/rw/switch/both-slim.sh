#!/bin/bash
# both-slim.sh look | dry | WORD=yes next | WORD=yes back : relay and servers of this Mac in one step, with relay-slim.sh and servers-slim.sh beside it (their checks and their own ways back hold as they are).
# next: all checks of both first; the relay; as soon as the servers are well behind it, the servers one after the other. When the servers do not all come over, everything goes back. back: servers, then relay. The price feed is not touched: do not start it or the gateway in the same minutes.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); say() { echo "$(date -u +%H:%M:%SZ) $*"; }; die() { say "STOP: $*"; exit 1; }
relay() { JOB=${RJOB:-} NEWFILE=${RFILE:-} NEWSUM=${RSUM:-} "$HERE/relay-slim.sh" "$1"; }; servers() { JOB=${SJOB:-} NEWFILE=${SFILE:-} NEWSUM=${SSUM:-} "$HERE/servers-slim.sh" "$1"; }
moved() { relay look | grep -q ' runs shim-slim\.mjs,'; }
ready() { if moved; then say "the relay is the new one already"; else relay dry || return 1; fi; servers dry; }
goback() { servers back || die "the servers are not all back: the relay is left as it is (both relays go with both servers). Look, then the same once more"; if moved; then relay back || die "the relay is not back"; else say "the relay is today's"; fi; }
case "${1:-look}" in
look) relay look; servers look ;;
dry) ready || die "next would not start" ;;
next) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; ready || die "nothing changed"
  moved || relay next || die "the servers were not touched"
  ok=; for _ in 1 2 3 4 5 6 7 8 9 10 11 12; do servers dry >/dev/null 2>&1 && { ok=1; break; }; sleep "${PAUSE:-5}"; done
  if [ -n "$ok" ] && servers next; then say "relay and servers are the new ones. Way back: WORD=yes $0 back"; exit 0; fi
  say "NOT GOOD: everything goes back"; goback; say "all is as before"; exit 1 ;;
back) [ "${WORD:-}" = yes ] || die "only with WORD=yes"; goback ;;
*) die "usage: both-slim.sh look | dry | next | back" ;;
esac
