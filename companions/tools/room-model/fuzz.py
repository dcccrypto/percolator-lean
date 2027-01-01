"""A random attacker with all the money and up to six seats against every variant; the keeper is on time, or misses looks. Keeps the best runs and changes them (hill climbing). What he won, % of the pool."""
import os, random, sys, time
from push import *
def play(r, g):
    v = start(r); S = rich(v, 0, 6); put = won(v, 0); late = g["late"]; k = 0
    for a in g["acts"]:
        if a[0] == "o": v.open(S[a[1]], a[2], a[3] * v.E)
        elif a[0] == "x" and r.direct is not None and S[a[1]].q >= 0 and S[a[2]].q <= 0 and a[1] != a[2]: v.cross(S[a[1]], S[a[2]], a[3] * v.E)
        elif a[0] == "c": v.close(S[a[1]], abs(S[a[1]].q) * a[2])
        elif a[0] == "m":
            to = v.P * a[1]
            for _ in range(a[2]):
                k += 1; v.move(to, keeper=k % (late + 1) == 0)
                if abs(v.P / to - 1) < 1e-9: break
    for x in S: v.close(x)
    return won(v, put) / v.E0 * 100 - v.buffer_paid / v.E0 * 100 * 0, v
def act(R):
    t = R.random()
    if t < .34: return ("o", R.randrange(6), R.choice((1, -1)), R.choice((.05, .1, .2, .3, .45, 9)))
    if t < .42: return ("x", R.randrange(6), R.randrange(6), R.choice((.1, .2, .4, .48, 1)))
    if t < .68: return ("c", R.randrange(6), R.choice((1, 1, .5, .2)))
    return ("m", R.choice((.3, .7, .9, .97, 1.03, 1.1, 1.3, 1.6, 2.5, 6)), R.choice((3, 15, 60, 200)))
def search(name, r, late, secs, seed, moves):
    """moves: the price may go at most so far in all (the sum of its ways), because a push costs money"""
    R = random.Random(seed); way = lambda g: sum(abs(a[1] - 1) for a in g["acts"] if a[0] == "m"); pool = []; end = time.time() + secs; n = 0
    while time.time() < end:
        n += 1
        if len(pool) < 30 or R.random() < .2: g = dict(late=late, acts=[act(R) for _ in range(R.randrange(4, 24))])
        else:
            g = dict(late=late, acts=list(R.choice(pool)[1]["acts"])); 
            for _ in range(R.randrange(1, 4)):
                i = R.randrange(len(g["acts"]) + 1); z = R.random()
                if z < .4: g["acts"].insert(i, act(R))
                elif len(g["acts"]) > 3: g["acts"].pop(min(i, len(g["acts"]) - 1)) if z < .6 else g["acts"].__setitem__(min(i, len(g["acts"]) - 1), act(R))
        if way(g) > moves or len(g["acts"]) > 40: continue
        w, v = play(r, g); pool.append((w, g, (1 - v.E / v.E0) * 100, v.buffer_paid)); pool.sort(key=lambda t: -t[0]); del pool[30:]
    return pool[0], n
if __name__ == "__main__":
    import multiprocessing as mp
    secs = float(sys.argv[1]); late = [int(x) for x in sys.argv[2].split(",")]; way = [float(x) for x in sys.argv[3].split(",")]
    jobs = [(name, r, l, secs, 7, w) for name, r in V for l in late for w in way]
    with mp.Pool(int(os.environ.get("PROCS", 2))) as p: out = p.starmap(search, jobs)
    print(f"{'':62s}" + "".join(f"  late {l}, moves {w:g}" for l in late for w in way))
    for i, (name, r) in enumerate(V):
        o = out[i * len(late) * len(way):(i + 1) * len(late) * len(way)]; print(f"{name:62s}" + "".join(f"{a[0][0]:10.1f} ({a[0][2]:4.1f})" for a in o) + "   won (the pool lost)", sum(a[1] for a in o), "tries")
