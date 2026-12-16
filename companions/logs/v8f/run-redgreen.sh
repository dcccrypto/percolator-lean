#!/bin/bash
# v8f RED/GREEN for the SetDials σ guard: SD + SDC sections of e2e/v8/risk-fund-e2e.ts on ELF 9caf1d01 (RED) and the v8f ELF (GREEN).
# Usage: run-redgreen.sh LABEL:SO:PORT ...   (default: red 9caf1d01 + green v8f)
cd ~/leanmig/companions-v8; L=~/leanmig/lanes/lean-risk-v8f/logs
set -- ${@:-red:build/risk_controller_9caf1d01.so:19961 green:build/risk_controller_v8f.so:19963}
for spec in "$@"; do IFS=: read -r lab so port <<< "$spec"; so=$PWD/$so; sha=$(shasum -a 256 $so | cut -c1-64)
  ( export RISK_SO=$so EXPECT_RISK_SHA=$sha RC_SECTIONS=${RC_SECTIONS:-SD,SDC}
    e2e/v8/elf-binding.sh "V8F-$lab" "$so" v8/risk-fund-e2e.ts > $L/v8f-sd-$lab.log 2>&1
    MIX_TAG=-v8f-$lab RPC_PORT=$port TEST=v8/risk-fund-e2e.ts e2e/v8/e2e-risk-v8.sh v8f-sd-$lab >> $L/v8f-sd-$lab.log 2>&1; echo EXIT $? >> $L/v8f-sd-$lab.log
    e2e/v8/elf-binding.sh "V8F-$lab-END" "$so" v8/risk-fund-e2e.ts >> $L/v8f-sd-$lab.log 2>&1 ) &
done
wait; echo REDGREEN-DONE
