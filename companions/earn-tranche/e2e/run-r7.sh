#!/bin/bash
# lane lean-earn-fix7: one suite on one ELF via the heavy queue. Usage: e2e/run-r7.sh <label> <port> <elf.so> [test.ts]
cd "$(dirname "$0")/.."
exec ~/orch-lab/bin/heavy run --mem 8 --name earn7-$1 -- env RPC_PORT=$2 TRANCHE_SO=$3 TEST=${4:-tranche-r7-e2e.ts} ELF_V=6 ./e2e/e2e-tranche.sh $1
