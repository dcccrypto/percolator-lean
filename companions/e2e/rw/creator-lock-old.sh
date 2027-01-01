#!/bin/bash
# creator-lock-old.sh: creator-lock-old.ts on worlds that begin with the launch's five files; NEW_CORE and NEW_OURS are the directories of the files that replace them. CORE_SO as for run.sh.
D=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$D/launch-files.sh" "$T" || exit 1
export NEW_CORE=${NEW_CORE:-$(cd "$(dirname "$CORE_SO")" && pwd)} NEW_OURS=${NEW_OURS:-${OURS_DIR:-$(cd "$D/../../build" && pwd)}}
OURS_DIR=$T CORE_DIR=$T CORE_SO=$T/percolator.so RISK_SO=$T/risk_controller.so "$D/run.sh" creator-lock-old
