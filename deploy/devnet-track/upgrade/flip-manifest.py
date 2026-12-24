#!/usr/bin/env python3
"""flip-manifest.py MANIFEST.json PLAN.tsv CORE_REV LEAN_SVM_REV RULES OUT.json [RELAY_SLOT] : the stack manifest after (or, with a rollback plan, before) the upgrade.
RELAY_SLOT is the slot in which the new FeedRelay was deployed: from there on it counts funding in Core's unit, and the indexer cannot see that by itself.
Writes OUT only; never edits MANIFEST. Refuses if a program in the plan has another id or another old hash than the manifest."""
import json, sys
man, plan, core, svm, rules, out = sys.argv[1:7]; slot = sys.argv[7:]
if rules not in ('leg-v1', 'portfolio-v1'): sys.exit('RULES must be leg-v1 or portfolio-v1')
m = json.load(open(man)); n = 0
rows = [l.rstrip('\n').split('\t') for l in open(plan) if not l.startswith('#')]
mig = {r[4] for r in rows if r[0] == 'vault_migrator'}; first = {r[0]: r[2] for r in rows}
for name, pid, old, osz, new, nsz, f in rows:
    if name == 'vault_migrator': continue
    p = m['programs'][name]; want = first['vault_migrator'] if old in mig else old
    if p['id'] != pid or p['sha256'] != want: sys.exit(f'{name}: manifest has {p["id"]} {p["sha256"][:8]}, plan expects {pid} {want[:8]}')
    p['sha256'] = new; n += 1
    for k in ('len', 'bytes', 'size'):
        if k in p: p[k] = int(nsz)
if rules == 'portfolio-v1' and any(r[0] == 'feed_relay' for r in rows) and not (len(slot) == 1 and slot[0].isdigit() and int(slot[0]) > 0): sys.exit('RELAY_SLOT is missing: the slot in which the new FeedRelay was deployed')
m.pop('relayKUnitsFromSlot', None)
if rules == 'portfolio-v1' and slot: m['relayKUnitsFromSlot'] = int(slot[0])
m['coreRev'], m['leanSvmRev'], m['coreRules'] = core, svm, rules
m.setdefault('release', {})['name'] = f'devnet-track-{core}'
json.dump(m, open(out, 'w'), indent=2); open(out, 'a').write('\n'); print(f'{n} programs, coreRules {rules} -> {out}')
