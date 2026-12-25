#!/usr/bin/env python3
"""table.py PREFIX NAME.. : one row per run, in dollars, worked out by the second model (model2.py) from journals j/PREFIXNAME.jsonl. PREFIX - for none. Exit 1 if a run does not add up.
price = what the pool won or lost by the price itself = its whole result less spread, funding and the trading fees it paid."""
import json, sys, model2
import os; J = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'j')
from concurrent.futures import ProcessPoolExecutor
H = ['market', 'check', 'days', 'openings', 'volume', 'pool put in', 'price', 'spread', 'funding', 'fees it paid', '= pool', 'creator fees', 'creator all', 'per week', 'lowest pool', 'traders', 'won/lost', 'protocol', 'buffer', 'bad debt', 'forced', 'under line', 'leverage']
def row(a):
    n, p = a; s, bad = model2.run(p); g = s.stat; M = 1e6; put = got = 0; inn = {}
    for l in open(p):
        if '"dep"' in l or '"wd"' in l:
            e = json.loads(l); v = int(e['amt']) * (1 if e['k'] == 'wd' else -1)
            if e['who'] == 0: got += v; put += -v if e['k'] == 'dep' else 0
            else: inn[e['who']] = inn.get(e['who'], 0) + v
    f = g.get('fundPool', 0) / (model2.U * model2.B); sp = g.get('spread', 0); fee = -g.get('feePool', 0); cre = s.money['cre']; d = max(s.days, .01)
    buf = sum(b - a for a, b in s.st.values()); tr = sum(inn.values())
    return dict(name=n, bad=len(bad), first=bad[:1], seen=s.seen, days=d, openings=g.get('openings', 0), volume=g.get('volume', 0) / M, put=put / M, price=(got - sp - f - fee) / M, spread=sp / M, funding=f / M, feePool=fee / M, pool=got / M, cre=cre / M, all=(got + cre) / M, week=(got + cre) / M / d * 7, low=s.low / M, traders=tr / M, won=sum(v > 0 for v in inn.values()), lost=sum(v < 0 for v in inn.values()), prot=s.money['prot'] / M, buf=buf / M, debt=g.get('badDebt', 0) / M, forced=g.get('forced', 0), under=g.get('under', 0) + g.get('broke', 0), lev=sorted({c // 100 for _, _, c, _, _ in s.path}), left=s.vault, big=s.big / M, zero=(got + tr + cre + s.money['prot'] + buf + s.vault) if s.vault else 0)
def rows(names, P=''):
    with ProcessPoolExecutor(5) as ex: yield from ex.map(row, [(n, f'{J}/{P}{n}.jsonl') for n in names])
if __name__ == '__main__':
    P = '' if sys.argv[1] == '-' else sys.argv[1]; fail = 0; print('| ' + ' | '.join(H) + ' |\n' + '|---' * len(H) + '|')
    for r in rows(sys.argv[2:], P):
        fail |= r['bad'] > 0; x = '{:+,.2f}'.format
        print('| ' + ' | '.join([r['name'], 'OK' if not r['bad'] else f"RED {r['bad']}", f"{r['days']:.1f}", str(r['openings']), f"{r['volume']:,.0f}", f"{r['put']:,.0f}", x(r['price']), x(r['spread']), x(r['funding']), x(r['feePool']), x(r['pool']), x(r['cre']), x(r['all']), (f"{r['week']:+,.0f}" if r['days'] > 6 else '-'), f"{r['low']:,.0f}", x(r['traders']), f"{r['won']}/{r['lost']}", f"{r['prot']:.2f}", x(r['buf']), f"{r['debt']:.2f}", str(r['forced']), str(r['under']), '/'.join(f'{c}x' for c in r['lev'])]) + ' |', flush=True)
    sys.exit(fail)
