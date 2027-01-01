"""The random attacker of fuzz.py against big.py's ways. Args: seconds, lates, moves, procs"""
import os, sys, multiprocessing as mp
import fuzz, big
if __name__ == "__main__":
    secs = float(sys.argv[1]); L = [int(x) for x in sys.argv[2].split(",")]; M = [float(x) for x in sys.argv[3].split(",")]; J = [(n, r, l, secs, int(os.environ.get("SEED", 11)), m) for n, r in big.R for l in L for m in M]
    with mp.Pool(int(sys.argv[4])) as p: o = p.starmap(fuzz.search, J, 1)
    k = len(L) * len(M); print(" " * 38 + "".join(f"  late {l}, moved {m:g}  " for l in L for m in M) + "won (the pool lost) [buffer]")
    for i, (n, _) in enumerate(big.R): print(f"{n:38s}" + "".join(f"{a[0][0]:7.1f} ({a[0][2]:4.1f}) [{a[0][3]:.0f}]" for a in o[i * k:(i + 1) * k]), sum(a[1] for a in o[i * k:(i + 1) * k]), "tries")
