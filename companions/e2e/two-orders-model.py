#!/usr/bin/env python3
"""Two honest order servers and a hacked third one, all orderings of a small world. python3 e2e/two-orders-model.py [quick] (quick: 5 minutes on ten processors)

The hacked server signs whatever it is asked to, keeps every signature, and brings any order to anybody at any time. The trader is its friend: he signs three orders X, Y, Z with ONE number for any slots he likes.
An honest server i (orders-server/rules.ts, `Answers`): its node's slot `at` (0..LAG behind the chain), the order that is open there, whether it is refused, whether it has signed it and up to which slot that can land,
the order before that one if it was signed (`before`), all that it has refused (`buried`), and the first slot from which it takes orders after a restart (`since`).
  take     the order's first slot has come (made <= at + AHEAD); nothing is in its way (`blocks`)
  pass     what is taken goes to the other honest server at once; that one answers "yours has a rival here" (`rival`, `passed`), and then this one is never signed; or, when the hacked one says that it has the new one too, the one over there ends and this one goes on (the answers on their way: two-orders-late.cpp). Messages arrive, and each answer is heeded: a server that puts a limit on them loses the rule ("only so many answers"), so orders-server/server.ts has none (`passed`)
  sign     together with the hacked server: a whole fill, which can land in slots made..min(last, seen + FRESH) as PoolOrders.lean:645-648 has it
  restart  one server, once: it forgets all but the newest `made` that it has taken; its node may be one slot further behind than before. PAIR is not claimed then: the server that is asked has forgotten, as if it were down,
           and the hacked one stands beside a single honest one. No rule of the servers mends that (one that "does not know" could stop them all). It is written on the page; ONE and LOOK must hold
Faults that are looked for:
  ONE      one honest server has signed two orders that can both land in one slot from now on: the hacked one may choose after it has seen the price
  PAIR     the two honest servers have each signed another order, the same
  LOOK     an order that was taken and not refused is put aside while it could still have landed: the trader takes it back for nothing
Then the way of an honest close against a hacked server that brings back older orders (`replay`): in how many slots does it get its signature?
"""
import sys, time
from itertools import combinations_with_replacement as cwr
from multiprocessing import Pool
T, FRESH, SEEN, LAG = 5, 2, 1, 1
# strict: two orders share no slot; ahead: slots before `made` in which an order is taken; keep: the signed order that was put aside is still in the way / is still told to others; heed: an answer about an order that was heard of before counts; floor: slots after a restart
NEW = dict(strict=True, ahead=1, keep=True, tells=True, heed=True, floor=FRESH + SEEN + 1)
# "new" is what the servers do. Its PAIR is known (docs/pool-orders.md, "Outside of the second"): behind the open order there is a signed one that can still land in its last slot, and the open one gives way for a third that shares slots with both. Looking at the signed one first (`blocks` in rules.ts) ends that
RULES = {"new": (NEW, {"PAIR"}), "new, and the signed one is looked at first": ({**NEW, "first": True}, set()), "new, with a restart": ({**NEW, "restart": 1}, {"PAIR"}), "a shared slot (a9c8fe96c)": ({**NEW, "strict": False, "ahead": 2}, {"ONE", "LOOK"}), "a shared slot, taken in time": ({**NEW, "strict": False}, {"ONE"}), "early (taken two slots ahead)": ({**NEW, "ahead": 2}, {"LOOK"}),
         "the one put aside is forgotten": ({**NEW, "keep": False, "tells": False}, {"ONE", "PAIR"}), "the one put aside is not told to others": ({**NEW, "tells": False}, {"PAIR"}), "an answer about an old order is dropped": ({**NEW, "heed": False}, {"PAIR"}), "an answer about an order that was refused here is dropped": ({**NEW, "own": True}, {"PAIR"}), "only so many answers are heard (a877a118f: 12)": ({**NEW, "most": 1}, {"PAIR"}), "a restart waits too short": ({**NEW, "floor": FRESH, "restart": 1}, {"ONE", "PAIR"})}
AT, OP, DE, SG, BE, BG, BU, SI, AN, RE, HE = range(11)        # node, open order, refused, signed up to slot, the one before, up to slot, refused ones, since, newest made, restarts left, answers heard (only where they are counted)

def world(job):
    name, W = job; c = RULES[name][0]; found = {}
    share = lambda x, y: (W[x][0] <= W[y][1] and W[y][0] <= W[x][1]) if c["strict"] else (W[x][0] < W[y][1] and W[y][0] < W[x][1])
    live = lambda o, g, at: g >= 0 and min(W[o][1], g + FRESH) >= at
    s0 = (0, (0, -1, 0, -1, -1, -1, 0, -1, -1, c.get("restart", 0), 0), (0, -1, 0, -1, -1, -1, 0, -1, -1, 0, 0), ())
    way, todo = {s0: None}, [s0]
    def note(k, s, a):
        if k in found: return
        out = [a]
        while way[s]: s, b = way[s]; out.append(b)
        found[k] = out[::-1]
    def blocks(v, o, before):                                 # what is in the way of `o` at a server
        old = before and v[BE] >= 0 and v[BE] != o and live(v[BE], v[BG], v[AT]) and share(v[BE], o)
        if old and c.get("first"): return v[BE]
        if v[OP] >= 0 and v[OP] != o and (not v[DE] or live(v[OP], v[SG], v[AT])) and share(v[OP], o): return v[OP]
        return v[BE] if old else -1
    def kill(v, o):                                           # only what is open and not signed
        return v[:DE] + (1,) + v[SG:BU] + (v[BU] | 1 << o,) + v[SI:] if v[OP] == o and v[SG] < 0 else v
    for s in todo:
        t, fills = s[0], s[3]; nxt = []
        if t < T: nxt.append((f"slot {t+1}", (t + 1,) + tuple((max(v[AT], t + 1 - LAG),) + v[1:] for v in s[1:3]) + (fills,)))
        for i in (1, 2):
            v, w, me = s[i], s[3 - i], f"server {i}"; at = v[AT]
            pair = lambda a, b, f=fills: (t, a, b, f) if i == 1 else (t, b, a, f)
            if at < t: nxt.append((f"{me} hears slot {at+1}", pair((at + 1,) + v[1:], w)))
            for o in range(3):
                m, l = W[o]
                r = blocks(v, o, c["tells"])                  # the hacked server says that it has `o`
                if r >= 0: nxt.append((f"the hacked one brings {'XYZ'[o]} to {me}: {'XYZ'[r]} is in its way", pair(kill(v, r), w)))
                if v[OP] == o or v[BU] >> o & 1 or l < at or m > at + c["ahead"] or m <= v[SI]: continue
                if blocks(v, o, c["keep"]) >= 0: continue
                a = f"{me} (slot {at}) takes {'XYZ'[o]}"; be, bg, bu = v[BE], v[BG], v[BU]
                if v[OP] >= 0:
                    p = v[OP]; alive = not v[DE] or live(p, v[SG], at)
                    if alive and not (W[o][0] > W[p][1] if c["strict"] else W[o][0] >= W[p][1]): continue  # an older one comes late
                    if not v[DE] and v[SG] < 0 and at + 1 <= W[p][1]: note("LOOK", s, a + f" in the place of {'XYZ'[p]}")
                    if live(p, v[SG], at): be, bg = p, v[SG]
                    bu |= 1 << p
                x = (at, o, 0, -1, be, bg, bu, v[SI], max(v[AN], m), v[RE], v[HE]); q = blocks(w, o, c["tells"])
                if q >= 0:
                    a += f", the other one has {'XYZ'[q]}"
                    if kill(w, q) != w: nxt.append((a + " and gives way: the hacked one has the new one too", pair(x, kill(w, q))))
                    if "most" in c:
                        if v[HE] >= c["most"]: a += ", its answer falls under a limit"
                        else: x = kill(x, o)[:HE] + (v[HE] + 1,)
                    elif c["heed"] and not (c.get("own") and v[BU] >> q & 1): x = kill(x, o)
                nxt.append((a, pair(x, w)))
            o = v[OP]
            if o >= 0 and not v[DE]:
                if v[SG] < 0: nxt.append((f"{me} refuses {'XYZ'[o]}", pair(kill(v, o), w)))
                if W[o][0] <= at + 1 and at <= W[o][1] and v[SG] < at + SEEN:
                    g = at + SEEN; a = f"{me} (slot {at}) signs {'XYZ'[o]}"
                    for (p, k, h) in fills:
                        if p != o and max(t, W[o][0], W[p][0]) <= min(W[o][1], W[p][1], g + FRESH, h + FRESH): note("ONE" if k == i else "PAIR", s, a)
                    nxt.append((a, pair(v[:SG] + (g,) + v[BE:], w, tuple(sorted({f for f in fills if (f[0], f[1]) != (o, i)} | {(o, i, g)})))))
            if v[RE]:
                for back in (0, 1): nxt.append((f"{me} starts again, its node {back} back", pair((max(at - back, 0), -1, 0, -1, -1, -1, 0, max(v[AN], at - back + c["floor"]), v[AN], 0, v[HE]), w)))
        for a, y in nxt:
            if y not in way: way[y] = (s, a); todo.append(y)
    return name, W, len(way), found

def replay(quiet, life=6, end=40):
    """The honest trader's first close O1 was refused unsigned by all. He signs the next one at once if all three say "never", else for last + 1 when the last slot has passed. The hacked server says "never" to everything and brings any
    older order to the honest ones whenever it likes; `quiet`: an honest server never says "never" of an order that died of a second one with its number. The longest time until a close is signed by the two honest servers (they need one slot)."""
    worst, todo, seen = 0, [(1, ((0, life),), (1, 1 + life), 0)], set()
    while todo:
        s = todo.pop()
        if s in seen: continue
        seen.add(s); t, old, cur, age = s
        if t >= end: return None
        can = any(o[0] <= cur[1] and cur[0] <= o[1] for o in old)        # an older order that shares a slot with it can kill it
        if age >= 1: worst = max(worst, t)
        else: todo.append((t + 1, old, cur, age + 1))                    # nothing is brought: it is signed in the next slot
        if can and age < 1:
            new = (t + 1, t + 1 + life) if not quiet else (cur[1] + 1, cur[1] + 1 + life)
            todo.append((new[0], tuple(sorted(set(old + (cur,)))), new, 0))
    return worst

if __name__ == "__main__":
    hi = 3 if "quick" in sys.argv else 4; RULES = {k: v for k, v in RULES.items() if "new" not in sys.argv or k.startswith("new")}; win = [(m, l) for m in range(1, hi + 1) for l in range(m, hi + 1)]; jobs = [(n, W) for n in RULES for W in cwr(win, 3)]; t0, res = time.time(), {n: [0, {}] for n in RULES}; bad = []
    with Pool(10) as p:
        for n, W, k, f in p.imap_unordered(world, jobs, 1):
            res[n][0] += k
            for x, w in f.items():
                if x not in res[n][1] or len(w) < len(res[n][1][x][1]): res[n][1][x] = (W, w)
    for n, (k, f) in res.items():
        want = RULES[n][1]; right = set(f) == want if n.startswith("new") else want <= set(f); print(f"\n{n}: {k:,} states, {'no fault' if not f else 'faults ' + ', '.join(sorted(f))}{'' if right else '   NOT AS CLAIMED'}"); bad += [] if right else [n]
        for x, (W, w) in sorted(f.items()): print(f"   {x}, X Y Z for slots {' '.join(f'{a}-{b}' for a, b in W)}\n      " + " > ".join(w))
    a, b = replay(False), replay(True); print(f"\na close against replays, orders of 6 slots: 'never' said of an order that died of a second one: {'no end' if a is None else f'slot {a}'}; not said: signed by slot {b} at the latest")
    if a is not None or b is None or b > 12: bad.append("replay")
    print(f"\n{'NOT AS CLAIMED: ' + '; '.join(bad) if bad else 'as claimed'}, {time.time()-t0:.0f} s"); sys.exit(len(bad) > 0)
