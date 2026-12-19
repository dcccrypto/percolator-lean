#!/bin/bash
# Fail-first evidence for the M4b InitRisk authority mutants (make-variants-rc-initauth.sh; test-only, local simnet only). Each mutant
# ELF runs e2e/v8/risk-init-auth-e2e.ts; it is KILLED only if its target row fails (the same row passes on the pinned ELF in the GREEN
# run). Usage: bash e2e/v8/run-mutants-initauth.sh [port] [names...]   Summary: e2e/out/m4b/mutants-initauth.txt
set -uo pipefail
C=$(cd "$(dirname "$0")/../.." && pwd); PORT=${1:-19961}; shift || true
ROWS="RcAuthNoAuth|rcauth_noauth|W1.stranger-refused
RcAuthNoMarketBind|rcauth_nomarketbind|M13.record-of-twin-market
RcAuthNoCreator|rcauth_nocreator|M1.stranger-with-creators-record
RcAuthNoPdaBind|rcauth_nopdabind|M5.forged-record-wrong-pda
RcAuthModeBSwapped|rcauth_modebswapped|W4.recipient-lands
RcAuthNoPayerSigner|rcauth_nopayersigner|W7.recipient-key-unsigned-refused"
SUM=$C/e2e/out/m4b/mutants-initauth.txt; mkdir -p $C/e2e/out/m4b; : > $SUM; fails=0
while IFS='|' read -r name elf row; do
  [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name" && continue
  so=$C/build/$elf.so; [ -f "$so" ] || { echo "MISSING  $name ($so)" | tee -a $SUM; fails=$((fails+1)); continue; }
  lab=mut-$(echo ${name#RcAuth} | tr A-Z a-z)
  ~/orch-lab/bin/heavy run --name m4b --mem 6 -- env C=$C MIX_TAG=-m4bmut RISK_SO=$so EXPECT_RISK_SHA=$(shasum -a 256 $so | cut -c1-64) RPC_PORT=$PORT TEST=v8/risk-init-auth-e2e.ts \
    bash $C/e2e/v8/e2e-risk-v8.sh m4b-$lab > $C/e2e/out/m4b/$lab.log 2>&1
  j=$C/e2e/out/risk-m4b-$lab/risk-init-auth-e2e.json
  v=$(python3 -c "import json;d=json.load(open('$j'));r=[x for x in d['rows'] if x['id']=='$row'];print('absent' if not r else ('pass' if r[0]['ok'] else 'fail')+' | '+r[0]['detail'][:150])" 2>/dev/null || echo "no-json")
  nf=$(python3 -c "import json;d=json.load(open('$j'));print(sum(1 for x in d['rows'] if x['ok'] is False))" 2>/dev/null || echo "?")
  case "$v" in fail*) echo "KILLED   $name  $row: $v  [elf $(shasum -a 256 $so | cut -c1-16), $nf failing rows]" | tee -a $SUM;; *) echo "SURVIVED $name  $row: $v" | tee -a $SUM; fails=$((fails+1));; esac
done <<< "$ROWS"
[ $fails = 0 ] && echo "OK all InitRisk-authority ELF mutants killed" | tee -a $SUM || { echo "FAIL: $fails mutants not killed" | tee -a $SUM; exit 1; }
