"""mkruns9.py : wave 9, writes runs.txt. c26: nobody in the market but the both-sides holder (one day, every lift and size), and some runs of wave 8 again with their journals kept, to test the second model on them."""
b = 'PX=px/USELESS.json P0=1 CAP=100000 RULE=1 SPREAD=100 SEED=1 NT=0 RATE=0 HEAD=c26 KEEP=1'; out = []
for x in (1.5, 2, 3, 5, 10, 20, 50, 100, 300): out += [f'pure_{str(x).replace(".", "_")}_{k}-USELESS-100-1 DAYS=1 BOTH={x}:{x} BOTHPART={k} POOL=1000 ' + b for k in (95, 50, 20)]
want = ('both5_5_p5-Punch', 'both20_20_p5-Punch', 'both20_20_p1-JOB', 'plan_c_p5-JOB', 'both5_5_p5-mihao', 'both5_5_p1-MEOWI', 'both10_0_p5-MEOWI', 'mix-Grinch', 'both3_0_p5-Qavvi')
out += ['keep_' + l.strip() + ' KEEP=1' for l in open('runs8.txt') if l.split('-100-1')[0] in want]
open('runs.txt', 'w').write('\n'.join(out) + '\n'); print(len(out))
