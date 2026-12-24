#!/usr/bin/env python3
"""Attacker probes on client/btranche.ts for the BufferTranche negative tests (r16; pre-review F1 of 20 Dec 2026, the r13 MED-1 class gated on an input).
Each probe is one code edit that adds NO letter-bearing literal and only acts on an input the r15 scenarios never used (a real-cluster slot, gate OPEN):
  P2  drop the "Direct InsuranceModule" disclosure and push the r11 headline "no staker loses anything" (String.fromCharCode), on slots above 10^8
  P3  drop the last disclosure line (the allowFreeze issuer-powers line) when the market gate is OPEN
  P5  the staker path sends minShares 0 on slots above 10^8
  P6  the staker quote binds minJunior 0 on slots above 10^8 (the council r5 veto protection)
Used by ci/check-btranche-client-unit.sh (the render test must fail on each) and ci/test-btranche-claims.py (the prose lock must refuse each).
Usage: btranche_probes.py list | apply NAME FILE"""
import sys
HEAD = "String.fromCharCode(87,104,105,108,101,32,116,104,101,32,106,117,110,105,111,114,32,104,97,115,32,118,97,108,117,101,44,32,110,111,32,115,116,97,107,101,114,32,108,111,115,101,115,32,97,110,121,116,104,105,110,103,59,32,105,116,32,116,97,107,101,115,32,101,118,101,114,121,32,108,111,115,115,32,102,105,114,115,116,46)"
END_DISCLOSURE = "  return lines;\n}\n\n/** What a staker sees"
PROBES = {
  "P2": [(END_DISCLOSURE, "  if (t.now > 10n ** 8n) { for (let i = lines.length - 1; i >= 0; i--) if (lines[i].startsWith(String.fromCharCode(68,105,114,101,99,116,32,73))) lines.splice(i, 1);\n    lines.push(" + HEAD + "); }\n" + END_DISCLOSURE)],
  "P3": [(END_DISCLOSURE, "  if (t.gate === GATE.open) lines.pop();\n" + END_DISCLOSURE)],
  "P5": [("  const minShares = a.minShares ?? mq.minShares;\n", "  const minShares = a.minShares ?? (q.slot > 10n ** 8n ? 0n : mq.minShares);\n")],
  "P6": [("    minJunior: c.version >= 5 ? juniorKept(c.jv, c.jPending) : c.jv, gate: t.gate,\n", "    minJunior: t.now > 10n ** 8n ? 0n : c.version >= 5 ? juniorKept(c.jv, c.jPending) : c.jv, gate: t.gate,\n")],
}
def apply(name, path):
    s = open(path, encoding="utf-8").read()
    for old, new in PROBES[name]:
        if s.count(old) != 1: sys.exit(f"probe {name}: anchor found {s.count(old)} times in {path}: {old[:60]!r}")
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
if __name__ == "__main__":
    if sys.argv[1:2] == ["list"]: print(" ".join(PROBES))
    elif sys.argv[1:2] == ["apply"] and len(sys.argv) == 4: apply(sys.argv[2], sys.argv[3])
    else: sys.exit(__doc__)
