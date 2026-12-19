#!/usr/bin/env python3
"""TESTED, not PROVEN (r14, pre-review v7 MED-2): the UInt64 steps of `requirePriceGuard` (Companions/BufferTranche.lean) against the exact model `mintGuardOk`.
No Lean theorem relates the UInt64 code to the model (`mint_guard_split_iff` is a Nat equivalence). This script re-implements the program's steps with the
UInt64 semantics of lean-svm (wrapping `*` and `-`, `mulDiv64` = floor of the 128-bit product, `mulDiv64Ceil` = its ceiling; both exact, the slow path
`mulDiv128Slow` included) and compares the accept / refuse decision with `credit * ss * 9999 <= m * sv * 10000` on 1e5 seeded random cases plus the boundary
neighbourhood of each. A mismatch, or no case in a class that matters (ss above 2^32, r % ss above 2^32 - 1, each require refusing alone), fails."""
import random, sys
M = 1 << 64
def program(credit, ss, sv):
    """handleDepositSenior's path to requirePriceGuard: None when mulDiv64 overflows (the program errors), else (m, accepted, which require refused)."""
    m = credit * ss // sv
    if m >= M or m == 0: return None
    r = ((credit * ss) % M - (m * sv) % M) % M                # r := credit * ss - m * sv, wrapping
    qa = r // ss
    if not qa <= credit // 10000: return m, False, 1
    t = -(-((r % ss) * 10000) // ss)                           # mulDiv64Ceil (r % ss) 10000 ss
    if not t <= (credit - (qa * 10000) % M) % M: return m, False, 2
    return m, True, 0
rnd = random.Random(14); n = 0; cls = {"ss>2^32": 0, "ra>2^32-1": 0, "stage1 alone": 0, "stage2 alone": 0, "refused": 0, "accepted": 0}
def case(credit, ss, sv):
    global n
    if not (0 < credit < M and 0 < ss < M and 0 < sv < M): return
    got = program(credit, ss, sv)
    if got is None: return
    m, ok, which = got; exact = credit * ss * 9999 <= m * sv * 10000; n += 1
    if ok != exact: print(f"MISMATCH credit {credit} ss {ss} sv {sv} m {m}: program {ok} (require {which}), model {exact}"); sys.exit(1)
    r = credit * ss - m * sv
    cls["ss>2^32"] += ss > 2**32 - 1; cls["ra>2^32-1"] += (r % ss) > 2**32 - 1
    cls["accepted" if ok else "refused"] += 1; cls["stage1 alone"] += which == 1; cls["stage2 alone"] += which == 2
for _ in range(100_000):
    ss = rnd.randrange(1, 1 << rnd.randrange(2, 48)); sv = rnd.randrange(1, 1 << rnd.randrange(2, 52)); credit = rnd.randrange(1, 1 << rnd.randrange(2, 52))
    case(credit, ss, sv)
    price = max(1, sv // ss)                                   # the neighbourhood of the thresholds: 10000 times the price, and the 1 bp line
    for c in (10000 * price, 10000 * price + 1, 10000 * price - 1, credit // 10000 * 10000, credit // 10000 * 10000 + 1): case(c, ss, sv)
for _ in range(20_000):                                        # prices near 1: where only the second require can refuse
    ss = rnd.randrange(10**3, 10**9); sv = ss + rnd.randrange(1, ss // 5 + 2); case(rnd.randrange(1, 20_000), ss, sv)
for k, v in cls.items():
    if v == 0: print(f"FAIL: no case in class {k!r}"); sys.exit(1)
print(f"OK: requirePriceGuard UInt64 model == mintGuardOk on {n} cases ({', '.join(f'{k} {v}' for k, v in cls.items())}) [TESTED, not a theorem]")
