#!/usr/bin/env python3
"""Can anybody still choose, after the price is out, whether an order fills? All orders of events in a small world, for two roots.

LOOK: a state in which the price of order X is public and from which the trader (and a hacked server, if there is one) can still bring about two different ends. Ends: X filled at its price, X filled at another
price, Y filled, nothing filled. What a price itself decides is no choice: the price is fixed before the state is looked at. The honest servers and the chain do what they must within G slots (G < the life of a taken order: whoever keeps the accounts busy
for longer than that is NOT in here); inside that everything may happen in any order. The doors are flags: that the program really has these rules is shown by e2e/rw/look-doors.ts, not here.
DEAD: an honest order (nobody hacked, nobody acts against it, at most one server down) that does not fill.

Root A "take first" (Companions/PoolTaken.lean): X or Y lands on the chain (take), then a price of a slot after it is signed by two and lands.
Root C "receipt": two servers sign that they have the order before a price exists; the fill lands in one transaction with receipt and price; money leaves a seat only after a notice longer than an order lives.
"""
import sys
from functools import lru_cache
sys.setrecursionlimit(1_000_000)
UP, DOWN, HACKED = "up", "down", "hacked"

# ---------------------------------------------------------------- root A
def rootA(servers, rules, hostile=True, late=2, LIFE=4):
    """state: t slots since X could first be taken (0: not yet taken; the order of X and Y takes is the chain's); tk: which order the chain has taken, and when; lock: does money stay in; seen[i]: the slot whose price server i has given
    its one signature for; doors: what the trader has done"""
    G = late                                       # slots after which an honest whole fill has landed, whatever is in front of it
    acts = ["money", "mark", "room", "fee", "wish", "key"] if hostile else []
    @lru_cache(None)
    def ends(t, tk, at, seen, done, over):
        """the set of ends that can be brought about from here"""
        if over is not None: return frozenset([over])
        out = set(); go = lambda *a: out.update(ends(*a))
        if tk is None:
            # nothing is public that belongs to this order: any wish may land first, or none
            for o in "XY" if hostile else "X":
                go(t, o, t, seen, done, None)
            if hostile: out.add("none")
            return frozenset(out)
        # --- a price of a slot after the take is there from slot at+1 on
        pub = t > at
        # a fill lands: two servers that have signed for the SAME slot's price (range rule: each its own first one)
        def refused():
            if "money" in done and not rules["lock"]: return True
            if ("mark" in done) and rules["livemark"]: return True
            if ("room" in done) and not rules["keeproom"]: return True
            if ("fee" in done) and rules["livefee"]: return True
            if ("wish" in done) and rules["wishstops"]: return True
            if ("key" in done) and rules["keystops"]: return True
            return False
        sig = [i for i in range(3) if servers[i] != DOWN]
        if pub and t <= at + LIFE and not refused():
            for i in sig:
                for j in sig:
                    if i >= j: continue
                    a = seen[i] if servers[i] != HACKED else None; b = seen[j] if servers[j] != HACKED else None
                    s = {x for x in (a, b) if x is not None}
                    if (servers[i] != HACKED and a is None) or (servers[j] != HACKED and b is None) or len(s) != 1: continue
                    go(t, tk, at, seen, done, f"{tk} at the price of slot +{s.pop() - at}")
                    # the hacked one names another price within the 1 % that the chain lets pass, and an honest one that does not compare signs beside it: the order fills at that one, or ends for its worst price
                    if None in (a, b) and not rules["equal"]: go(t, tk, at, seen, done, f"{tk} at a price that the hacked server named")
        # an honest server signs its first price: of the slot after the take (exact) or of the first slot that its feed has (range)
        for i in range(3):
            if servers[i] == UP and pub and seen[i] is None:
                for s in ([at + 1] if rules["exact"] else range(at + 1, min(t, at + 2) + 1)):
                    go(t, tk, at, seen[:i] + (s,) + seen[i + 1:], done, None)
        if pub and rules["forgets"]:                 # a server that starts again signs for a take that it has not seen itself
            for i in range(3):
                if servers[i] == UP and seen[i] is not None and "restart" not in done: go(t, tk, at, seen[:i] + (None,) + seen[i + 1:], done | {"restart"}, None)
        for a in acts:
            if a not in done: go(t, tk, at, seen, done | {a}, None)
        # time: the honest pair's fill can be held up for G slots and no longer
        honest = [i for i in range(3) if servers[i] == UP]
        stuck = refused() or len(honest) < 2 or (pub and not rules["exact"] and all(seen[i] is not None for i in honest) and len({seen[i] for i in honest}) == len(honest))
        if t < at + LIFE + 1 and (stuck or t < at + G): go(t + 1, tk, at, seen, done, None)
        if t > at + LIFE: out.add("none")
        return frozenset(out)
    start = ends(0, None, None, (None,) * 3, frozenset(), None)
    # LOOK: walk all states after the take whose price is public; two ends from one of them
    looks = set(); todo = [(0, None, None, (None,) * 3, frozenset(), None)]; known = set(todo); n = 0
    # the states are those of the cache: ask each one that was visited
    return start, ends, n

def looksA(servers, rules, hostile=True):
    """All reachable states after the price is public: which sets of ends can be chosen from?"""
    LIFE = 4; start, ends, _ = rootA(servers, rules, hostile, LIFE=LIFE); bad = {}
    # from the moment of the take in slot 0: the first public moment is t = 1 with nothing signed and nothing done, or with things done before
    from itertools import combinations
    acts = ["money", "mark", "room", "fee", "wish", "key"] if hostile else []
    states = 0
    for r in range(len(acts) + 1):
        for d in combinations(acts, r):
            for o in "XY" if hostile else "X":
                e = ends(1, o, 0, (None,) * 3, frozenset(d), None); states += 1
                if len(e) > 1: bad.setdefault(tuple(sorted(e)), (o, d))
    return bad, ends.cache_info().currsize

GOOD = dict(lock=True, livemark=False, keeproom=True, livefee=False, wishstops=False, keystops=False, exact=True, forgets=False, equal=True)

# ---------------------------------------------------------------- root C
def rootC(n, quorum, hacked, hostile=True, down=0, notice=True):
    """n servers, a receipt needs `quorum` of them, `hacked` of them sign everything. An honest server gives ONE receipt for a number. Then the price is out. Ends that can be chosen after that; STUCK: honest servers' words are split."""
    honest = n - hacked - down
    @lru_cache(None)
    def ends(px, x, y, left, money):
        """x, y: honest receipts given for X and Y; left: honest servers that have given none; px: the price is out; money: it has left the seat"""
        out = set(); full = lambda k: k + hacked >= quorum
        fills = [o for o, k in (("X", x), ("Y", y)) if full(k)]
        if px and not (money and not notice):
            for o in fills: out.add(o + " filled")
        if left:
            out |= ends(px, x + 1, y, left - 1, money)
            if hostile: out |= ends(px, x, y + 1, left - 1, money)
        if not px and fills: out |= ends(True, x, y, left, money)
        if hostile and px and not money: out |= ends(px, x, y, left, True)
        # who has the only whole receipt can keep it: only when honest servers alone do not have one
        if px and (not any(k >= quorum for k in (x, y)) or (money and not notice)): out.add("none")
        if not px and not left and not fills: out.add("split: nobody fills")
        return frozenset(out)
    bad = {}; states = 0
    for x in range(honest + 1):
        for y in range(honest + 1 - x if hostile else 1):
            if x + hacked >= quorum or y + hacked >= quorum:
                e = ends(True, x, y, honest - x - y, False); states += 1
                if len(e) > 1: bad.setdefault(tuple(sorted(e)), f"{x} honest receipts for X, {y} for Y")
    return bad, ends(False, 0, 0, honest, False), ends.cache_info().currsize

if __name__ == "__main__":
    print("ROOT A, the chain takes the order first"); fail = 0
    W = [("three honest", (UP, UP, UP)), ("one down", (UP, UP, DOWN)), ("one hacked", (UP, UP, HACKED))]
    def row(name, sv, rules, want):
        global fail
        bad, n = looksA(sv, rules); got = bool(bad); fail += got != want
        print(f"  {'ok  ' if got == want else 'FAIL'} {name}: {n} states, " + ("nobody can choose" if not bad else "CHOICE " + "; ".join(f"{' | '.join(k)}  (order {o}, done before: {', '.join(d) or 'nothing'})" for k, (o, d) in list(bad.items())[:1])))
    for w, sv in W: row(f"as built, price of the exact slot, {w}", sv, GOOD, False)
    for w, sv in W: row(f"weaker: each server's own first price, {w}", sv, {**GOOD, "exact": False}, True)
    for k, v, name in (("lock", False, "money may leave"), ("livemark", True, "the mark of now counts"), ("keeproom", False, "no room is kept"), ("livefee", True, "the crowd fee of now counts"), ("wishstops", True, "a wish to close stops the fill"), ("keystops", True, "a new key stops the fill")):
        row(f"weaker: {name}, three honest", (UP, UP, UP), {**GOOD, k: v}, True)
    row("weaker: a server that started again signs for an older take, each its first price, one hacked", (UP, UP, HACKED), {**GOOD, "exact": False, "forgets": True}, True)
    row("weaker: an honest server signs beside another price than its own, one hacked", (UP, UP, HACKED), {**GOOD, "equal": False}, True)
    for w, sv in W + [("two down", (UP, DOWN, DOWN))]:
        e = looksA(sv, GOOD, False)[0]; ends = rootA(sv, GOOD, False)[0]
        print(f"  an honest order, {w}: {' | '.join(sorted(ends))}")
    print("ROOT C, a receipt before the price")
    for n, q, h in ((3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (4, 3, 0), (4, 3, 1)):
        bad, all_, k = rootC(n, q, h)
        print(f"  {n} servers, {q} must sign, {h} hacked: {k} states, " + ("nobody can choose" if not bad else "CHOICE " + "; ".join(f"{' | '.join(e)} ({w})" for e, w in list(bad.items())[:2])) + ("; two orders can end as: split, nobody fills" if any("split" in x for x in all_) else ""))
    bad, _, k = rootC(4, 3, 1, notice=False); print(f"  4 servers, 3 must sign, 1 hacked, money may leave at once: " + ("CHOICE " + " | ".join(list(bad)[0]) if bad else "nobody can choose"))
    for n, q, h, d in ((3, 2, 0, 1), (3, 3, 0, 1), (4, 3, 0, 1), (4, 3, 1, 1)):
        _, e, _ = rootC(n, q, h, hostile=False, down=d); print(f"  an honest order, {n} servers, {q} must sign, {h} hacked and silent or not, {d} down: {' | '.join(sorted(e)) or 'nothing fills'}")
    print("unexpected rows:", fail); sys.exit(bool(fail))
