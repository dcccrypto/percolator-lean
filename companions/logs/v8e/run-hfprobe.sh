#!/bin/bash
# v8e probe: HF1/HFC only (risk-fund-e2e.ts sections), ELF 9caf1d01. Validation run; the final pass reruns all suites on frozen text.
cd ~/leanmig/companions-v8; L=~/leanmig/lanes/lean-risk-v8e/logs
export RISK_SO=$PWD/build/risk_controller.so EXPECT_RISK_SHA=$(cut -c1-64 e2e/risk-elf.sha256) RC_SECTIONS=HF1,HFC
MIX_TAG=-v8e-hfp RPC_PORT=19961 TEST=v8/risk-fund-e2e.ts e2e/v8/e2e-risk-v8.sh v8e-hfprobe > $L/hfprobe.log 2>&1; echo EXIT $? >> $L/hfprobe.log
