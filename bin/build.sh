#!/usr/bin/env bash
# build.sh NAME FOLDER...: modules of the folders, then pack what this stage added
set -uo pipefail
N=$1; shift; cd /w/src; touch /tmp/stamp; sleep 1
M=$(for d in "$@"; do find $d -name '*.lean'; done | sort -u | sed 's/\.lean$//; s#/#.#g')
S=$(date +%s); rc=0
lake build $M > /tmp/build.log 2>&1 || { rc=$?; echo "first pass rc=$rc"; grep -E '^(error|✖)' /tmp/build.log | head -20; LEAN_NUM_THREADS=2 lake build $M > /tmp/build2.log 2>&1; rc=$?; tail -5 /tmp/build2.log; }
echo "$N rc=$rc modules=$(echo "$M" | wc -l) seconds=$(( $(date +%s) - S ))"; tail -3 /tmp/build.log
grep -oE '(Built|Replayed) .*\([0-9.]+m?s\)' /tmp/build.log > /tmp/times-$N.txt || true
find .lake -type f -newer /tmp/stamp \( -path '*/build/*' -o -path '*/config/*' \) > /tmp/list
if [ "$N" = base ]; then tar -C /w/src -I 'zstd -T0 -3' -cf /tmp/$N.tar.zst .lake; else tar -C /w/src -I 'zstd -T0 -3' -cf /tmp/$N.tar.zst -T /tmp/list; fi
ls -la /tmp/$N.tar.zst; exit $rc
