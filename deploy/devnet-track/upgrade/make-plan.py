#!/usr/bin/env python3
"""make-plan.py MANIFEST.json OLD_ELF_DIR NEW_ELF_DIR MIGRATOR.so|none OUT.tsv   (none: vault accounts keep their size)
Cutover order is the row order. Old hashes come from the manifest and must match a file in OLD_ELF_DIR."""
import sys, json, glob, hashlib, os
man, old, new, mig, out = sys.argv[1:]
P = json.load(open(man))['programs']
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
olds = {sha(f): os.path.getsize(f) for f in glob.glob(old + '/*.so')}
# Core, oracle adapter and FeedRelay in a row: funding has another unit from now on, and a funded crank is refused (104) while only Core is new.
# BufferTranche first: the new one works with the old insurance module, the old one does not work with the new insurance module.
ORDER = [('buffer_tranche',) * 2, ('percolator', 'core_percolator'), ('oracle_adapter', 'core_oracle_adapter'), ('feed_relay',) * 2, ('oracle_amm_matcher', 'core_oracle_amm_matcher'),
         ('insurance_module', 'core_insurance_module'), ('reward_module', 'core_reward_module'), ('percolator_vault', 'core_percolator_vault'),
         ('earn_tranche',) * 2, ('launcher',) * 2, ('risk_controller', 'risk_controller_optb'), ('position_custody',) * 2]
rows = []
for name, f in ORDER:
    p = P[name]; os_ = p.get('sha256') or p.get('elfSha256'); nf = os.path.abspath(f'{new}/{f}.so')
    if os_ not in olds: raise SystemExit(f'{name}: no local copy of the deployed ELF {os_[:8]}')
    if sha(nf) == os_: print(f'{name}: unchanged, skipped'); continue
    if name == 'percolator_vault' and mig != 'none':
        rows.append(('vault_migrator', p['id'], os_, olds[os_], sha(mig), os.path.getsize(mig), os.path.abspath(mig)))
        os_, osz = sha(mig), os.path.getsize(mig)
    else: osz = olds[os_]
    rows.append((name, p['id'], os_, osz, sha(nf), os.path.getsize(nf), nf))
with open(out, 'w') as o:
    o.write('#name\tprogram\told_sha\told_size\tnew_sha\tnew_size\tfile\n')
    for r in rows: o.write('\t'.join(map(str, r)) + '\n')
for r in rows: print(f'{r[0]:20} {r[1][:8]} {r[2][:8]} -> {r[4][:8]} {r[3]} -> {r[5]}')
