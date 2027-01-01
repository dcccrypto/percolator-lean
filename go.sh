#!/bin/bash
# go.sh FILE JOBS OUT SECONDS: one light local run
T=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin; B=$(cd "$(dirname "$0")/bed" && pwd)
export LEAN_NUM_THREADS=2 PATH=$T:$PATH LEAN_PATH=$B${LP:+:$LP}
exec nice -n 15 lean --run "$B/Replay.lean" "$@"
