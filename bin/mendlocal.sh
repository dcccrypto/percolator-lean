#!/bin/bash
# one file, here, lightly
W=/Volumes/Work2TB/lanes/toly-prover-0101; D=$HOME/leanmig/lanes/toly-desk-form-0101/repo/.lake
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH BED=$W/runner/bed LEAN_NUM_THREADS=2
export LEAN_PATH=$BED:$D/build/lib/lean:$D/packages/lean-svm/.lake/build/lib/lean BED_IMPORTS=BedStub
b=$(basename $1 .jobs); cd $W/up/percolator-lean; exec nice -n 15 python3 $W/runner/bin/mend.py ${b//+//} $1 $2
