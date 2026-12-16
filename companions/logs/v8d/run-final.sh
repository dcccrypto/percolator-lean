#!/bin/bash
# v8d final-tree evidence on ELF 9caf1d01: FUND (20-23), exits, main, ADL, sa2; each log is hash-bound at start and end.
cd ~/leanmig/companions-v8; L=~/leanmig/lanes/lean-risk-v8d/logs
export RISK_SO=$PWD/build/risk_controller.so EXPECT_RISK_SHA=$(cut -c1-64 e2e/risk-elf.sha256)
i=0; for t in risk-fund-e2e:fund risk-v8-e2e:exits risk-main-v8:main risk-adl-e2e:adl sa2-attack-e2e:sa2; do f=${t%%:*}; k=${t##*:}; port=$((19981 + 2*i)); i=$((i+1))
  ( e2e/v8/elf-binding.sh "V8D2-$k" "$RISK_SO" v8/$f.ts > $L/v8d2-$k-9caf1d01.log 2>&1
    MIX_TAG=-v8d2-$k RPC_PORT=$port TEST=v8/$f.ts e2e/v8/e2e-risk-v8.sh v8d2-$k-9caf1d01 >> $L/v8d2-$k-9caf1d01.log 2>&1; echo EXIT $? >> $L/v8d2-$k-9caf1d01.log
    e2e/v8/elf-binding.sh "V8D2-$k-END" "$RISK_SO" v8/$f.ts >> $L/v8d2-$k-9caf1d01.log 2>&1 ) &
done
wait; echo FINAL-DONE
