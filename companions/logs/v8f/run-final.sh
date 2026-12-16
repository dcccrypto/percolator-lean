#!/bin/bash
# v8f final-tree evidence on the v8f ELF (dddc00ba): FUND (all sections incl. SD / SDC), exits, main, ADL, sa2; each log hash-bound at start and end.
cd ~/leanmig/companions-v8; L=~/leanmig/lanes/lean-risk-v8f/logs
export RISK_SO=$PWD/build/risk_controller.so EXPECT_RISK_SHA=$(cut -c1-64 e2e/risk-elf.sha256)
i=0; for t in risk-fund-e2e:fund risk-v8-e2e:exits risk-main-v8:main risk-adl-e2e:adl sa2-attack-e2e:sa2; do f=${t%%:*}; k=${t##*:}; port=$((19941 + 2*i)); i=$((i+1))
  ( e2e/v8/elf-binding.sh "V8F-$k" "$RISK_SO" v8/$f.ts > $L/v8f-$k-dddc00ba.log 2>&1
    MIX_TAG=-v8f-$k RPC_PORT=$port TEST=v8/$f.ts e2e/v8/e2e-risk-v8.sh v8f-$k-dddc00ba >> $L/v8f-$k-dddc00ba.log 2>&1; echo EXIT $? >> $L/v8f-$k-dddc00ba.log
    e2e/v8/elf-binding.sh "V8F-$k-END" "$RISK_SO" v8/$f.ts >> $L/v8f-$k-dddc00ba.log 2>&1 ) &
done
wait; echo FINAL-DONE
