#!/bin/bash
# v8e: ELF rebuild (must stay 9caf1d01, 4 stages CERTIFIED), axioms, CapitalV8 build. Docstring-only edits.
export PATH=$HOME/.elan/bin:$PATH
cd ~/leanmig/companions-v8; L=~/leanmig/lanes/lean-risk-v8e/logs
./build-risk.sh Companions.RiskController risk_controller_v8e > $L/elf-v8e.log 2>&1; echo EXIT $? >> $L/elf-v8e.log
ci/axioms-risk.sh > $L/axioms-v8e.log 2>&1; echo EXIT $? >> $L/axioms-v8e.log
lake build Companions.RiskControllerCapitalV8 Companions.RiskControllerCapitalV8Refine > $L/build-capv8.log 2>&1; echo EXIT $? >> $L/build-capv8.log
