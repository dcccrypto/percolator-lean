#!/usr/bin/env python3
"""mutate.py ID: apply one mutant of the #236/#237 kernel change to Percolator/Core/Kernels.lean (exactly one occurrence)."""
import sys
F = "Percolator/Core/Kernels.lean"
M = {
 "K01": ("rLegL >= redL && rLegS >= redS && rMktL >= rLegL && rMktS >= rLegS", "rLegL >= redL && rLegS >= redS", "market raw covers each leg's raw (new guard)"),
 "K02": ("SolanaM.require (oiL' <= rMktL0 && oiS' <= rMktS0) PErr.invalidParams", "SolanaM.require true PErr.invalidParams", "oi <= raw before the auto-clear"),
 "K03": ("      if rLegS' > 0 then\n        SolanaM.require (capL > 0) PErr.invalidParams", "      if rLegS' > 0 then\n        SolanaM.require true PErr.invalidParams", "both remainders positive: a 0-cap remainder still refused (103)"),
 "K04": ("      else if capL == 0 then\n        pure rLegL", "      else if capL == 0 then\n        pure redL", "auto-clear of a 0-cap long remainder"),
 "K05": ("      else if capS == 0 then\n        pure rLegS", "      else if capS == 0 then\n        pure redS", "auto-clear of a 0-cap short remainder"),
 "K06": ("  let rMktS' := rMktS - redS'\n  SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams", "  let rMktS' := rMktS - redS'\n  SolanaM.require true PErr.invalidParams", "oi <= raw after the auto-clear"),
 "K07": ("  debitLegRaw mData fLData slotL redL' curSlot", "  debitLegRaw mData fLData slotL redL curSlot", "long leg debited by redL' (incl. the cleared remainder)"),
 "K08": ("  let rMktL' := rMktL - redL'", "  let rMktL' := rMktL - redL", "market long raw debited by redL'"),
 "K09": ("    if requirePosRemEff && rLegL' > 0 then", "    if rLegL' > 0 then", "remainder rules only when requirePosRemEff"),
 "K10": ("  debitLegRaw mData fSData slotS redS' curSlot", "  debitLegRaw mData fSData slotS redS curSlot", "short leg debited by redS'"),
 "K11": ("  let rMktS' := rMktS - redS'\n", "  let rMktS' := rMktS - redS\n", "market short raw debited by redS'"),
}
mid = sys.argv[1]
if mid == "K00": print("K00 control: no mutation"); sys.exit(0)
a, b, what = M[mid]
s = open(F).read()
assert s.count(a) == 1, (mid, s.count(a))
open(F, "w").write(s.replace(a, b))
print(f"{mid} applied: {what}")
