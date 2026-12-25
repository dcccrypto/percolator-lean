"""mkruns16.py : the partners of wave B: o = v without the servers away; p = s, the attacker leaves in one go."""
R = []
for l in open('runs15.txt'):
    n, *a = l.split()
    if n[:4] == 'v31_': R.append(' '.join(['o' + n[1:]] + [x for x in a if not x.startswith('AWAY=')]))
    if n[:4] == 's31_' and '_5_5_40-' in n.replace('s31_', '_') or n[:9] == 's31_2_20_': R.append(' '.join(['p' + n[1:]] + [x for x in a if not x.startswith('BOTHCUT=')]))
assert len({r.split()[0] for r in R}) == len(R); open('runs16.txt', 'w').write('\n'.join(R) + '\n'); print(len(R))
