#!/bin/bash
# Test-only CLIENT mutants of client/launcher.ts `marketIdentity` / `isOurMarket` (council lean-launcher-r13 G3: "the client marketIdentity has
# no mutant"; lane lean-launcher-fix13). Each weakens ONE identity input (a removed conjunct, a wrong
# bump, one class tag for both classes, or missing inputs read as intact) and must turn its NAMED rows RED. Never shipped.
# Writes client/launcher_mut_<name>.ts and the suite importing it: e2e/launcher-client12-cm-<name>-unit.ts (no cluster) or, for cl_noident,
# e2e/launcher-findings12-cm-<name>-e2e.ts (isOurMarket on a live cluster). Run: ./make-client-mutants-launcher.sh [run]
#  cl_noowner    owner == cfg.percolator not checked             -> U1.0.owner U1.1.owner
#  cl_nosize     size == 464 not checked                         -> U1.0.size U1.1.size
#  cl_nomagic    magic "MKTP" not checked                        -> U1.0.magic U1.1.magic
#  cl_nodex      dex == cfg.dex not checked                      -> U1.0.dex U1.1.dex
#  cl_nomarketid marketId == record.marketId not checked         -> U1.0.marketId U1.1.marketId
#  cl_noauth     oracleAuth == the recorded PDA not checked      -> U1.0.oracleAuth U1.1.oracleAuth
#  cl_nobump     the canonical bump instead of record.oracleBump -> U1.0.bump U1.1.bump
#  cl_noclass    the adapter tag / program for both classes      -> U0.1.intact
#  cl_noinputs   missing owner / cfg treated as intact           -> U1.0.no-owner U1.0.no-cfg U1.1.no-owner U1.1.no-cfg
#  cl_noident    isOurMarket does not call marketIdentity        -> findings12 I2 I3 I4 I5 X1 X5 (ours must be false on each)
set -euo pipefail; cd "$(dirname "$0")"
python3 - <<'PY'
src=open('client/launcher.ts').read()
def mut(name, pairs, suite='unit'):
    s=src
    for old,new in pairs:
        assert s.count(old)==1,(name,old[:60],s.count(old)); s=s.replace(old,new)
    open(f'client/launcher_mut_{name}.ts','w').write(s)
    if suite=='unit':
        t=open('e2e/launcher-client12-unit.ts').read(); imp='from "../client/launcher.js"'; assert t.count(imp)==1
        open(f'e2e/launcher-client12-cm-{name}-unit.ts','w').write(t.replace(imp,f'from "../client/launcher_mut_{name}.js"'))
    else:
        t=open('e2e/launcher-findings12-e2e.ts').read(); imp='from "../client/launcher.js"'; assert t.count(imp)>=1, name
        open(f'e2e/launcher-findings12-cm-{name}-e2e.ts','w').write(t.replace(imp,f'from "../client/launcher_mut_{name}.js"'))
mut('noowner',[('  if (!marketOwner.equals(cfg.percolator)) return','  if (false as boolean && !marketOwner.equals(cfg.percolator)) return')])
mut('nosize',[('  if (m.length !== MKT_SIZE || m.readUInt32LE(0) !== MKT_MAGIC) return "identity mismatch: the market account size or magic differs from a Core market";','  if (m.length < 168 || m.readUInt32LE(0) !== MKT_MAGIC) return "identity mismatch: the market account size or magic differs from a Core market";')])
mut('nomagic',[('  if (m.length !== MKT_SIZE || m.readUInt32LE(0) !== MKT_MAGIC) return "identity mismatch: the market account size or magic differs from a Core market";','  if (m.length !== MKT_SIZE) return "identity mismatch: the market account size or magic differs from a Core market";')])
mut('nodex',[('  if (!pk(m, 16).equals(cfg.dex)) return','  if (false as boolean && !pk(m, 16).equals(cfg.dex)) return')])
mut('nomarketid',[('  if (u64(m, 8) !== rec.marketId) return','  if (false as boolean && u64(m, 8) !== rec.marketId) return')])
mut('noauth',[('  if (!want || !pk(m, 48).equals(want)) return','  if (false as boolean && (!want || !pk(m, 48).equals(want))) return')])
mut('nobump',[('  try { want = PublicKey.createProgramAddressSync([Buffer.from(relay ? "frly" : "orac"), rec.adapterCfg.toBuffer(), Buffer.from([rec.oracleBump])], prog); } catch { want = null; }',
               '  try { want = PublicKey.findProgramAddressSync([Buffer.from(relay ? "frly" : "orac"), rec.adapterCfg.toBuffer()], prog)[0]; } catch { want = null; }')])
mut('noclass',[('  const relay = rec.oracleClass === 1;\n  const prog = relay ? cfg.feedRelay : cfg.oracleAdapter;','  const relay = false as boolean;\n  const prog = relay ? cfg.feedRelay : cfg.oracleAdapter;')])
mut('noinputs',[('  if (!marketOwner || !cfgData) return "identity not checked: market owner or launcher cfg not supplied";','  if (!marketOwner || !cfgData) return null;')])
mut('noident',[('  const idWhy = marketIdentity(rec, m, a.marketOwner, a.cfgData);','  const idWhy = null as string | null;')], suite='e2e')
PY
[ "${1:-}" = run ] || exit 0
TSX=${TSX:-$HOME/leanmig/companions/node_modules/.bin/tsx}; [ -x "$TSX" ] || TSX="npx tsx"
want() { case $1 in noowner) echo "U1.0.owner U1.1.owner";; nosize) echo "U1.0.size U1.1.size";; nomagic) echo "U1.0.magic U1.1.magic";;
  nodex) echo "U1.0.dex U1.1.dex";; nomarketid) echo "U1.0.marketId U1.1.marketId";; noauth) echo "U1.0.oracleAuth U1.1.oracleAuth";;
  nobump) echo "U1.0.bump U1.1.bump";; noclass) echo "U0.1.intact";; noinputs) echo "U1.0.no-owner U1.0.no-cfg U1.1.no-owner U1.1.no-cfg";; esac; }   # bash 3 (macOS): no assoc arrays
bad=0
sha() { shasum -a 256 "$1" | cut -c1-16; }
echo "files: client/launcher.ts $(sha client/launcher.ts) | e2e/launcher-client12-unit.ts $(sha e2e/launcher-client12-unit.ts)"
rc=0; out=$($TSX e2e/launcher-client12-unit.ts 2>&1) || rc=$?; echo "head: exit $rc | $(echo "$out" | tail -1)"; [ $rc = 0 ] || bad=1
rc=0; out=$($TSX e2e/launcher-client16-unit.ts 2>&1) || rc=$?; echo "head16: exit $rc | $(echo "$out" | tail -1) | e2e/launcher-client16-unit.ts $(sha e2e/launcher-client16-unit.ts)"; [ $rc = 0 ] || bad=1
for n in noowner nosize nomagic nodex nomarketid noauth nobump noclass noinputs; do
  rc=0; out=$($TSX e2e/launcher-client12-cm-$n-unit.ts 2>&1) || rc=$?
  failed=$(echo "$out" | grep -E '^FAIL' | sed -E 's/^FAIL ([^:]*):.*/\1/' | tr '\n' ' ')
  miss=""; for w in $(want $n); do echo " $failed " | grep -q " $w " || miss="$miss $w"; done
  h="client/launcher_mut_$n.ts $(sha client/launcher_mut_$n.ts), e2e/launcher-client12-cm-$n-unit.ts $(sha e2e/launcher-client12-cm-$n-unit.ts)"
  if [ $rc != 0 ] && [ -z "$miss" ]; then echo "killed      cl_$n by its named rows [$(want $n)] (failed: $failed) [$h]"; else echo "NOT KILLED  cl_$n (exit $rc; named rows not failing:$miss)"; bad=1; fi
done
echo "client mutants (unit): $([ $bad = 0 ] && echo 'all killed by their named rows' || echo FAILURES)"; exit $bad
