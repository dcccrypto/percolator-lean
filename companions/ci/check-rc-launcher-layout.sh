#!/bin/bash
# CI (M4b, RiskController InitRisk authority): the RC reads the Launcher's MarketRecord (size, magic, market, creator, splitBump) and its
# split-PDA seed without importing the Launcher. This text check keeps the RC constants (Companions/RiskController.lean MREC_* / TAG_SPLIT),
# the RC client (client/risk.ts MREC) and the Launcher's own definitions (Companions/Launcher.lean RecOff / MAGIC_LREC / TAG_SPLIT,
# client/launcher.ts MARKET_RECORD_SIZE) equal. Fails (exit 1) if any differs, e.g. if a Launcher change moves a record offset.
# Usage: ci/check-rc-launcher-layout.sh [LAUNCHER_LEAN] [RC_LEAN]   (defaults: the files of this tree)
set -euo pipefail
cd "$(dirname "$0")/.."
LAU=${1:-Companions/Launcher.lean}; RCL=${2:-Companions/RiskController.lean}
num() { sed -E 's/.*:=[[:space:]]*(0x[0-9A-Fa-f_]+|[0-9_]+).*/\1/' | tr -d '_' | head -1; }
dec() { printf '%d' "$(echo "$1" | tr 'A-F' 'a-f')"; }
# Launcher: `def NAME : UInt64 := N` inside `namespace RecOff`
rec() { awk '/^namespace RecOff/{f=1;next} /^end RecOff/{f=0} f' "$LAU" | grep -E "^[[:space:]]*def $1[[:space:]]" | num; }
top() { grep -E "^def $2[[:space:]]" "$1" | num; }
fail=0; chk() { if [ "$(dec "$2")" != "$(dec "$3")" ]; then echo "FAIL $1: Launcher $2 != RC $3"; fail=1; else echo "ok   $1 = $(dec "$2")"; fi; }
chk size      "$(rec size)"      "$(top "$RCL" MREC_SIZE)"
chk market    "$(rec market)"    "$(top "$RCL" MREC_MARKET)"
chk creator   "$(rec creator)"   "$(top "$RCL" MREC_CREATOR)"
chk splitBump "$(rec splitBump)" "$(top "$RCL" MREC_BUMP)"
chk magic     "$(top "$LAU" MAGIC_LREC)" "$(top "$RCL" MREC_MAGIC)"
chk splitTag  "$(top "$LAU" TAG_SPLIT)"  "$(top "$RCL" TAG_SPLIT)"
# the record's magic offset is 0 in both (RC reads loadU32 rData 0)
[ "$(rec magic)" = "0" ] && echo "ok   magic offset = 0" || { echo "FAIL magic offset: Launcher RecOff.magic = $(rec magic), RC reads @0"; fail=1; }
# client mirrors
mrec=$(grep -E "export const MREC" client/risk.ts)
for pair in "size:272:$(dec "$(rec size)")" "magic:0x524d4c50:$(dec "$(top "$LAU" MAGIC_LREC)")" "splitBump:4:$(dec "$(rec splitBump)")" "market:40:$(dec "$(rec market)")" "creator:72:$(dec "$(rec creator)")"; do
  k=${pair%%:*}; rest=${pair#*:}; v=${rest%%:*}; want=${rest##*:}
  got=$(echo "$mrec" | sed -E "s/.*[ {,]$k: *(0x[0-9a-fA-F]+|[0-9]+).*/\1/"); [ "$(dec "$got")" = "$want" ] && echo "ok   client MREC.$k = $want" || { echo "FAIL client MREC.$k = $got, Launcher $want"; fail=1; }
done
cs=$(grep -E "export const MARKET_RECORD_SIZE =" client/launcher.ts | sed -E 's/.*= *([0-9]+).*/\1/')
[ "$cs" = "$(dec "$(rec size)")" ] && echo "ok   client/launcher.ts MARKET_RECORD_SIZE = $cs" || { echo "FAIL client/launcher.ts MARKET_RECORD_SIZE = $cs"; fail=1; }
exit $fail
