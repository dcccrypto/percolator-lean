#!/bin/bash
# Test-only CLIENT mutants of client/custody.ts (council lean-custody-r5, lane lean-custody-fix5): each removes ONE new buyer-side rule and
# must turn its named findings5 rows RED against the v6 ELF. Writes client/custody_mut_<name>.ts and
# e2e/custody-findings5-cm-<name>-e2e.ts (the findings5 suite importing that client). Never shipped.
#  cm_nofeecap    fee payer = buyer: no base+priority fee cap                       -> F1a, F1d, F1g RED
#  cm_nopayerdecl a Transaction without fee payer / blockhash is judged anyway       -> F1e RED
#  cm_cbany       any ComputeBudget instruction accepted (no whitelist)             -> F1f RED
#  cm_anyata      any ATA instruction accepted (the r5 R4-7 hole)                   -> F2a, F2c RED
#  cm_nodelegate  only the buyer key counts as "buyer account" (no payment source / destTok) -> F3a RED
#  cm_nomark      committed mark / maxMarkMove not compared                          -> K1c RED
#  cm_nobacking   verifyPosition does not flag insurance / buffer authorities        -> B1 RED
set -euo pipefail; cd "$(dirname "$0")"
python3 - <<'PY'
import re
src=open('client/custody.ts').read()
def mut(name, pairs):
    s=src
    for old,new in pairs:
        assert s.count(old)==1,(name,old[:60],s.count(old)); s=s.replace(old,new)
    open(f'client/custody_mut_{name}.ts','w').write(s)
    t=open('e2e/custody-findings5-e2e.ts').read().replace('"../client/custody.js"',f'"../client/custody_mut_{name}.js"')
    open(f'e2e/custody-findings5-cm-{name}-e2e.ts','w').write(t)
mut('nofeecap',[("    if (fee > cap) bad.push(","    if (false as boolean && fee > cap) bad.push(")])
mut('nopayerdecl',[("  if (tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return","  if (false as boolean && tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return"),
  ("  if (tx instanceof Transaction) return tx.compileMessage();","  if (tx instanceof Transaction) { const c = new Transaction({ feePayer: tx.feePayer ?? Keypair.generate().publicKey, recentBlockhash: tx.recentBlockhash ?? PublicKey.default.toBase58() }); c.add(...tx.instructions); return c.compileMessage(); }")])
mut('cbany',[("    if (p.equals(ComputeBudgetProgram.programId)) {\n      const d = ix.data, disc = d[0];","    if (p.equals(ComputeBudgetProgram.programId)) {\n      if (ix.data[0] !== 2 && ix.data[0] !== 3) return;\n      const d = ix.data, disc = d[0];")])
mut('anyata',[("      if (ownAta) { if (++ataCreates > 1)","      if (true as boolean) return;\n      if (ownAta) { if (++ataCreates > 1)")])
mut('nodelegate',[("const buyerAccts = [expect.buyer, expect.destTok, ...(expect.payment?.kind === \"spl\" ? [expect.payment.source] : [])];","const buyerAccts = [expect.buyer];")])
mut('nomark',[("      if (l.mark !== w0.mark) bad.push(","      if (false as boolean && l.mark !== w0.mark) bad.push("),("    if (c.maxMarkMove > want.maxMarkMove) bad.push(","    if (false as boolean && c.maxMarkMove > want.maxMarkMove) bad.push(")])
mut('nobacking',[("      for (const [nm, off] of [[\"insurance\", 368], [\"buffer\", 408]] as const) {","      for (const [nm, off] of [] as unknown as readonly [string, number][]) {")])
PY
ls client/custody_mut_*.ts e2e/custody-findings5-cm-*.ts | wc -l
for f in client/custody_mut_*.ts; do node_modules/.bin/tsc --noEmit --target es2022 --module nodenext --moduleResolution nodenext --strict --skipLibCheck $f 2>&1 | head -3; done
