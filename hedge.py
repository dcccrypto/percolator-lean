"""hedge.py JOURNAL DEPTH_USD : what it would do if whoever backs the pool bought (or sold) in the DEX, before each fill, the tokens that the pool then owes. Constant product, one side = DEPTH/2, no rounds
of arbitrage; fee 0.25 % and 1 %. Without rebalancing between fills. Dollars."""
import json, sys, math, gzip
def run(p, depth):
    R = depth / 2; net = 0.0; cash = [0.0, 0.0]; fee = [.0025, .01]; turn = 0.0; big = 0.0; short = 0.0; n = 0; px = 0; diff = 0.0; imp = 0.0
    for l in (gzip.open(p, 'rt') if p.endswith('.gz') else open(p)):
        if '"k":"fill"' not in l and '"k":"bal"' not in l and '"k":"broke"' not in l and '"k":"two"' not in l: continue
        e = json.loads(l)
        if e['k'] == 'bal': diff = max(diff, abs(net + int(e['a'][0][2]) / 1e6) * (px or 1)); continue
        if e['k'] == 'fill' and e['who']: d = (1 if e['buys'] else -1) * int(e['qty']) / 1e6; px = int(e['raw']) / 1e6
        elif e['k'] == 'broke': d = -int(e['raw']) / 1e6
        else: continue
        usd = abs(d) * px; i = usd / R; imp += usd * i; n += 1; turn += usd; net += d; big = max(big, abs(net) * px); short = max(short, -net * px)
        for k in (0, 1): cash[k] -= d * px + usd * (fee[k] + i)
    last = [c + net * px for c in cash]
    return dict(hedge25=round(last[0], 2), hedge100=round(last[1], 2), turn=round(turn, 2), impact=round(imp, 2), big=round(big, 2), short=round(short, 2), n=n, off=round(diff, 2))
if __name__ == '__main__': print(json.dumps(run(sys.argv[1], float(sys.argv[2]))))
