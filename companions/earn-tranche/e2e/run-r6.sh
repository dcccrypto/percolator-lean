#!/bin/bash
# r6 rows (tranche-r6-e2e.ts) on one ELF. Usage: e2e/run-r6.sh <label> <port> <elf.so>   (heavy queue, 8 GB)
cd "$(dirname "$0")/.."
exec ~/orch-lab/bin/heavy run --mem 8 --name earn6-$1 -- env RPC_PORT=$2 TRANCHE_SO=$3 TEST=${TEST:-tranche-r6-e2e.ts} ELF_V=6 ./e2e/e2e-tranche.sh $1
