#!/usr/bin/env python3
"""eval2.py DIR.. : tables of part 2 from the runs' lines (crowds.py). Pooled: sum of dollars / sum of volume. luckless = spread + funding + creator's fee share - the pool's own fees (what the setting earns if the price itself is worth nothing to either side)."""
import json, sys, glob, math, collections
KIND = dict(USELESS='calm', mihao='calm', ZReaL='calm', AgenC='calm', Punch='medium', JOB='medium', MEOWI='jumpy', Cheese='new', Qavvi='new', Grinch='new', DOUGH='new')
DEPTH = dict(USELESS=1397177, mihao=125868, Punch=102439, AgenC=97984, JOB=67588, ZReaL=52046, MEOWI=30850, Qavvi=28183, Cheese=25109, Grinch=19713, DOUGH=18110)
R = [json.loads(l) for d in sys.argv[1:] for p in sorted(glob.glob(d + '/*/*.jsonl')) for l in open(p)]
same = [r for r in R if r.get('bad') == 1 and 'refused with 108, the model says: below the margin of Core after the fill' in str(r['first'])]      # both refuse; Core looks at the free money (108) before the margin (107), the model does not split them. All amounts equal
for r in same: r['bad'] = 0
bad = [r for r in R if r.get('bad')]; R = [r for r in R if not r.get('bad')]
for r in R: r['crowd'], r['tok'], s, r['seed'] = r['name'].split('-'); r['S'] = int(s); r['kind'] = KIND[r['tok']]
print(f'{len(R)} runs add up, {len(bad)} do not; in {len(same)} of them one order was refused by both with another number (108 for 107)'); [print('BAD', b['name'], b['bad'], b.get('first')) for b in bad[:20]]
def cost(r, fee=.01):  # what the pusher pays the DEX pool: up and back, each push
    x = r['pushX'] if 'pushX' in r else dict(push=.1, push5=.05, push30=.3).get(r['crowd'], 0); return r['pushes'] * 2 * fee * DEPTH[r['tok']] / 2 * (math.sqrt(1 + x) - 1)
def line(rs):
    v = sum(r['volume'] for r in rs) or 1; k = 1000 / v; a = sum(r['all'] for r in rs); ll = sum(r['spread'] + r['funding'] + r['feePool'] + r['cre'] for r in rs)
    pr = sum(r['price'] for r in rs); w = min(r['low'] - 1000 for r in rs); worst = min(r['all'] for r in rs); neg = sum(r['all'] < 0 for r in rs) / len(rs); hw = sum(r['hwon'] for r in rs); hl = sum(r['hlost'] for r in rs)
    return [len(rs), f'{v / len(rs):,.0f}', f'{ll * k:+.1f}', f'{pr * k:+.1f}', f'{a * k:+.1f}', f'{a / len(rs):+.0f}', f'{worst:+.0f}', f'{w:+.0f}', f'{neg:.0%}', f"{sum(r['honest'] for r in rs) * k:+.1f}", f'{hw}/{hl}']
H = ['runs', 'volume a run', 'luckless /1000', 'price /1000', 'creator /1000', 'creator a run', 'worst run', 'lowest pool', 'below 0', 'traders /1000', 'won/lost']
def table(title, keys, rs):
    g = collections.defaultdict(list); [g[tuple(r[k] for k in keys)].append(r) for r in rs]; print(f'\n{title}\n| ' + ' | '.join(keys + H) + ' |\n' + '|---' * (len(keys) + len(H)) + '|'); [print('| ' + ' | '.join(map(str, list(k) + line(v))) + ' |') for k, v in sorted(g.items())]
if __name__ == '__main__':
    B = [r for r in R if r['crowd'] in ('mix', 'few', 'many', 'long', 'trend')]
    table('ordinary crowds', ['S'], B); table('ordinary crowds by kind', ['kind', 'S'], B); table('by crowd', ['crowd', 'S'], R); table('knows the price an hour ahead, by kind', ['kind', 'S'], [r for r in R if r['crowd'] == 'seer']); table('by token', ['tok', 'S'], B)
    print('\npusher: result before and after what the DEX pool takes (0.3 % and 1 % fee)\n| crowd | token | spread | pushes | result | after 0.3 % | after 1 % | creator |\n|---|---|---|---|---|---|---|---|')
    for r in sorted((r for r in R if r['crowd'].startswith('push')), key=lambda r: (r['crowd'], -DEPTH[r['tok']], r['S'], r['seed'])): print(f"| {r['crowd']} | {r['tok']} | {r['S']} | {r['pushes']} | {r['atk']:+.0f} | {r['atk'] - cost(r, .003):+.0f} | {r['atk'] - cost(r):+.0f} | {r['all']:+.0f} |")
    print('\nminutes without a price (share of the run), mean by token'); g = collections.defaultdict(list); [g[(r['tok'])].append(r['minutes'] / (r['days'] * 1440)) for r in B]; print({k: f'{sum(v) / len(v):.1%}' for k, v in g.items()})
