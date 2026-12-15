#!/bin/bash
# devnet-f4.sh <commit-dir> [label] : deploy the launcher ELF of <commit-dir> (git archive of a companions commit, build/percolator_launcher.so
# copied in and hash-checked) as a NEW devnet program id next to Toly's devnet stack, verify ProgramData == ELF, then run the r4 findings
# e2e with FEED_SRC=live (the real Pyth sponsored push feeds as Pyth pushed them; no cheatcodes). Reuses the lean-devnet-companions harness
# (env.sh, verify-prog.mjs, fetch-retry.mjs, the percolator-cli-devnet worktree). Devnet only (genesis checked).
set -uo pipefail
DL=$HOME/leanmig/lanes/lean-devnet-companions; source $DL/devnet/env.sh
D=$1; LABEL=${2:-run1}; LANE4=${REAL_HOME:-$HOME}/leanmig/lanes/lean-launcher-fix4
SO=$D/build/percolator_launcher.so; sha=$(shasum -a 256 $SO | cut -c1-64)
RUNOUT=$LANE4/devnet/f4-${sha:0:8}-$LABEL; mkdir -p $RUNOUT; chmod 700 $RUNOUT
exec > >(sed -u -E 's#api-key=[A-Za-z0-9_-]+#api-key=REDACTED#g' | tee $RUNOUT/run.log) 2>&1
say() { echo "[$(date -u +%T)] $*"; }
G=$(curl -s -m 20 -X POST -H 'content-type: application/json' $SOLANA_RPC_URL -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | sed -E 's/.*"result":"([^"]+)".*/\1/')
[ "$G" = EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG ] || { say "NOT DEVNET (genesis $G); abort"; exit 3; }
kp=$CKEYS/launcher8-${sha:0:8}-program.json
[ -f $kp ] || { $AGAVE/solana-keygen new --no-bip39-passphrase -s -o $kp >/dev/null 2>&1; chmod 600 $kp; }
id=$($AGAVE/solana-keygen pubkey $kp)
if ! node $DL/devnet/verify-prog.mjs $id $SO > $RUNOUT/verify-pre.json 2>/dev/null; then
  say "DEPLOY launcher v8 ${sha:0:8} ($(wc -c < $SO | tr -d ' ') B) -> $id"
  cp $SO $CKEYS/launcher8-${sha:0:8}.so
  V2_KEY_DIR=$CKEYS $SOLANA_CLI program deploy $CKEYS/launcher8-${sha:0:8}.so --program-id $kp -u $SOLANA_RPC_URL -k $HOME/.config/solana/id.json > $RUNOUT/deploy.txt 2>&1
  say "deploy rc=$?"; sed -i '' -E 's#api-key=[A-Za-z0-9_-]+#api-key=REDACTED#g' $RUNOUT/deploy.txt
fi
node $DL/devnet/verify-prog.mjs $id $SO > $RUNOUT/verify.json; vrc=$?; say "verify rc=$vrc $(cat $RUNOUT/verify.json)"; [ $vrc = 0 ] || exit 4
# test copy: percolator-cli-local -> percolator-cli-devnet (same rewrite as lean-devnet-companions/devnet/run-e2e.sh)
ED=$D/e2e-devnet-f4-$LABEL; mkdir -p $ED
for f in $D/e2e/*.ts; do sed -e 's#percolator-cli-local#percolator-cli-devnet#g' $f > $ED/$(basename $f); done
mkdir -p $ED/legacy; for f in $D/e2e/legacy/*.ts; do sed -e 's#percolator-cli-local#percolator-cli-devnet#g' $f > $ED/legacy/$(basename $f); done
export NODE_OPTIONS="--import file://$DL/devnet/fetch-retry.mjs" LAUNCHER_ID=$id LAUNCHER_V=8 FEED_SRC=live DEVNET_RPC=$SOLANA_RPC_URL OUT_JSON=$RUNOUT/launcher-findings4-e2e.json
BAL0=$($AGAVE/solana -u $SOLANA_RPC_URL balance $HOME/.config/solana/id.json | awk '{print $1}')
cd $ED; T0=$(date +%s); $TSX launcher-findings4-e2e.ts; rc=$?
BAL1=$($AGAVE/solana -u $SOLANA_RPC_URL balance $HOME/.config/solana/id.json | awk '{print $1}')
say "DEVNET F4 launcher v8 ${sha:0:8} @ $id: $([ $rc = 0 ] && echo GREEN || echo RED) rc=$rc in $(( $(date +%s)-T0 ))s; devnet SOL $BAL0 -> $BAL1; evidence $RUNOUT"
exit $rc
