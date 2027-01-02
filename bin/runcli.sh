#!/usr/bin/env bash
# runcli.sh CHANGE: the command as he would use it, then his own build with warnings as errors
set -uo pipefail
mkdir -p /tmp/out; cd /w/src; export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0; O=/tmp/out/$1
case $1 in ten10|ten33|ten35) D=BufferPools;; ten11|ten25|ten27) D=Reward;; ten7|ten20|ten31|ten29) D=Incentives;; ten5) D=Governance;; *) D=Oracles;; esac
F=$(jq -r --arg c "$1" '.[$c][]?' "$GITHUB_WORKSPACE/bin/timed.json")
clock(){ for f in $F; do for k in 1 2 3; do a=$(date +%s%N); lake env lean "$f" > /dev/null 2>&1; r=$?; echo "$1 $f exit $r $(( ($(date +%s%N) - a) / 1000000 )) ms"; done; done >> "$O.times"; }
case $1 in ten*) ;; *) git checkout -q "$1^"; lake build $(for f in $F; do echo "$f"; done | sed 's/\.lean$//; s#/#.#g') > /dev/null 2>&1;; esac
clock before
python3 "$GITHUB_WORKSPACE/bin/apply.py" "$1" || exit 1
python3 "$GITHUB_WORKSPACE/bin/merge.py" scripts/mend.py && cp "$GITHUB_WORKSPACE/bed/Mend.lean" scripts/
M=$(for d in $D; do find Percolator/$d/Proofs -name '*.lean'; done | sort -u | sed 's/\.lean$//; s#/#.#g')
S=$(date +%s); python3 -B scripts/mend.py $M > "$O.txt" 2> "$O.err"; echo "exit $?, $(( $(date +%s) - S )) s" >> "$O.txt"
git diff -- 'Percolator/**/Proofs/**' > "$O.diff"; git status --short > "$O.status"
S=$(date +%s); lake build --wfail $M > /tmp/b.log 2>&1; echo "lake build --wfail: exit $?, $(( $(date +%s) - S )) s" >> "$O.txt"
clock after; cat "$O.times"
grep -E '^(✖|warning|error)' /tmp/b.log | head -40 >> "$O.txt"; cat "$O.txt"; tail -5 "$O.err"
