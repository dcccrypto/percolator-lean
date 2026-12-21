#!/bin/sh
# One monitor pass from environment variables (see monitor.env.example). Used by cron, launchd, systemd and Docker.
# Exit code: 0 OK, 1 WARN, 2 CRIT (a scheduler may treat non-zero as "job failed": that is fine, the alert router has already sent).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
: "${MONITOR_MANIFEST:?set MONITOR_MANIFEST}"
set -- --manifest "$MONITOR_MANIFEST" --once --format "${MONITOR_FORMAT:-text}" --alerts
[ -n "${MONITOR_INDEXER_URL:-}" ] && set -- "$@" --indexer "$MONITOR_INDEXER_URL"
[ -n "${MONITOR_STATE_FILE:-}" ] && set -- "$@" --state-file "$MONITOR_STATE_FILE"
[ -n "${MONITOR_HEARTBEAT_FILE:-}" ] && set -- "$@" --heartbeat-file "$MONITOR_HEARTBEAT_FILE"
[ -n "${MONITOR_DEEP_EVERY:-}" ] && set -- "$@" --deep-every "$MONITOR_DEEP_EVERY"
if [ -n "${MONITOR_KEEPER_HEALTH_FILES:-}" ]; then
  OLDIFS=$IFS; IFS=,; for f in $MONITOR_KEEPER_HEALTH_FILES; do set -- "$@" --keeper-health-file "$f"; done; IFS=$OLDIFS
fi
exec node "$HERE/monitor/check.mjs" "$@"
