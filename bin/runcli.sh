#!/usr/bin/env bash
# runcli.sh CHANGE FOLDERS: the command as he would use it, then his own build with warnings as errors
set -uo pipefail
mkdir -p /tmp/out; cd /w/src; export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0; O=/tmp/out/$1
case $1 in ten*) ;; *) git checkout -q "$1";; esac
python3 "$GITHUB_WORKSPACE/bin/apply.py" "$1" || exit 1
python3 "$GITHUB_WORKSPACE/bin/merge.py" scripts/mend.py && cp "$GITHUB_WORKSPACE/bed/Mend.lean" scripts/
M=$(for d in $2; do find Percolator/$d/Proofs -name '*.lean'; done | sort -u | sed 's/\.lean$//; s#/#.#g')
S=$(date +%s); python3 -B scripts/mend.py $M > "$O.txt" 2> "$O.err"; echo "exit $?, $(( $(date +%s) - S )) s" >> "$O.txt"
git diff -- Percolator > "$O.diff"; git status --short > "$O.status"
S=$(date +%s); lake build --wfail $M > /tmp/b.log 2>&1; echo "lake build --wfail: exit $?, $(( $(date +%s) - S )) s" >> "$O.txt"
grep -E '^(✖|warning|error)' /tmp/b.log | head -40 >> "$O.txt"; cat "$O.txt"; tail -5 "$O.err"
