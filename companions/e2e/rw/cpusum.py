# what each process used while the orders ran: python3 cpusum.py OUT.cpu
import sys
v = {}
for l in open(sys.argv[1]):
    t, phase, name, pid, cpu, rss = l.split()
    if phase == "evening": v.setdefault((name, pid), []).append((int(t) / 1000, float(cpu), int(rss)))
seat = {}
for (name, _), x in sorted(v.items()):
    if len(x) < 3: continue
    used = (x[-1][1] - x[0][1]) / (x[-1][0] - x[0][0]); k = name[-1] if name[-1].isdigit() else "0"
    a = seat.setdefault(k, [0, 0]); a[0] += used; a[1] += x[-1][2]
    print(f"{name:9} {used:.4f} cores {x[-1][2]} MB")
for k, (c, m) in sorted(seat.items()): print(f"SEAT {k} {c:.4f} cores {m} MB")
