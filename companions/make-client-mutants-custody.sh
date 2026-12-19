#!/bin/bash
# Test-only CLIENT mutants of client/custody.ts (council lean-custody-r5, lane lean-custody-fix5): each removes ONE new buyer-side rule and
# must turn its named findings5 rows RED against the v6 ELF. Writes client/custody_mut_<name>.ts and
# e2e/custody-findings5-cm-<name>-e2e.ts (the findings5 suite importing that client). Test-only; not committed or deployed.
#  cm_nofeecap    fee payer = buyer: no base+priority fee cap                       -> F1a, F1d, F1g RED
#  cm_nopayerdecl a Transaction without fee payer / blockhash is judged anyway       -> F1e RED
#  cm_cbany       any ComputeBudget instruction accepted (no whitelist)             -> F1f RED
#  cm_anyata      any ATA instruction accepted (the r5 R4-7 hole)                   -> F2a, F2c RED
#  cm_nodelegate  only the buyer key counts as "buyer account" (no payment source / destTok) -> F3a RED
#  cm_nomark      committed mark / maxMarkMove not compared                          -> K1c RED
#  cm_nobacking   verifyPosition does not flag insurance / buffer authorities        -> B1 RED
#  r17 (lane beta-accept custody-text): mP2 U G10 | mP5 U G17 G17b | kK1 U G11 | kLD U G13-G16 | kPSAT U G18 | nobufauth U T1e T1g | noprecflag U G19
#  r6 (lane lean-custody-fix6; rows in e2e/custody-client6-unit.ts = U, findings6 = E):
#  cm_cbaccts U W1 | cm_cbtwice U W2a W2b | cm_ata2 U W3 | cm_nodesttok U W4 | cm_nobackflag U C10 | cm_nounbacked U C9 | cm_noclamp U W7
#  cm_nosignerflag U S1 S2 | cm_nsigcap U S1 | cm_noavailcap U C1 C3 C5 C9 C10 (+E P1) | cm_nogift E G1 G1b
#  self-attack: cm_nogiftpay U N2 N3 (+E G9) | cm_nolazyclaim U C12 C14 (+E P2) | cm_nogiftother U N3 | cm_noracyflag U C11 (+E R1)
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
mut('nofeecap',[("    else if (af.fee > cap) bad.push(","    else if (false as boolean && af.fee > cap) bad.push(")])   # anchor updated r17 (agaveFee refactor, r14/r15)
mut('nopayerdecl',[("  if (tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return","  if (false as boolean && tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return"),
  ("  if (tx instanceof Transaction) return tx.compileMessage();","  if (tx instanceof Transaction) { const c = new Transaction({ feePayer: tx.feePayer ?? tx.instructions[tx.instructions.length - 1]?.keys[1]?.pubkey ?? Keypair.generate().publicKey, recentBlockhash: tx.recentBlockhash ?? PublicKey.default.toBase58() }); c.add(...tx.instructions); return c.compileMessage(); }")])
mut('cbany',[("    if (p.equals(ComputeBudgetProgram.programId)) {\n      const d = ix.data, disc = d[0];","    if (p.equals(ComputeBudgetProgram.programId)) {\n      if (ix.data[0] !== 2 && ix.data[0] !== 3) return;\n      const d = ix.data, disc = d[0];")])
mut('anyata',[("      if (ownAtaIx(ix)) { if (++ataCreates > 1)","      if (true as boolean) return;\n      if (ownAtaIx(ix)) { if (++ataCreates > 1)")])
mut('nodelegate',[("const buyerAccts = [expect.buyer, expect.destTok, ...(expect.payment?.kind === \"spl\" ? [expect.payment.source] : [])];","const buyerAccts = [expect.buyer];")])
mut('nomark',[("      if (l.mark !== w0.mark) bad.push(","      if (false as boolean && l.mark !== w0.mark) bad.push("),("    if (c.maxMarkMove > want.maxMarkMove) bad.push(","    if (false as boolean && c.maxMarkMove > want.maxMarkMove) bad.push(")])
# r6 (council lean-custody-r6 #1-#4, lane lean-custody-fix6): killed by NAMED rows of e2e/custody-client6-unit.ts (U) or findings6 (E)
mut('cbaccts',[("      if (a.length !== 0) { bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`); return; }\n","")])          # U W1
mut('cbtwice',[("if (cbLimit !== null) bad.push(","if (false as boolean) bad.push("),("if (cbPrice !== null) bad.push(","if (false as boolean) bad.push(")])  # U W2a W2b
mut('ata2',[("if (++ataCreates > 1)","if (++ataCreates > 99)")])                                                                          # U W3
mut('nodesttok',[("const buyerAccts = [expect.buyer, expect.destTok, ","const buyerAccts = [expect.buyer, ")])                            # U W4
mut('nobackflag',[("      if (!lo.paidNow && !bk.deferred) bad.push(","      if (false as boolean) bad.push(")])                                   # U C10 W5
mut('nounbacked',[("  return legs.reduce((a, l) => (l.backing.covered ? a : a + l.backing.claimAfterRefresh), 0n);","  return 0n;")])          # U C9 W6
mut('noclamp',[("  if (limit > 1_400_000n) limit = 1_400_000n;\n","")])   # anchor updated r17 (agaveFee refactor, r14/r15)  # U W7
mut('nosignerflag',[("    else bad.push(`signer ${keys[i].toBase58()} is not the holder","    else if (false as boolean) bad.push(`signer ${keys[i].toBase58()} is not the holder")])  # U S1 S2
mut('nsigcap',[("expect.maxFeeLamports ?? LAMPORTS_PER_SIGNATURE * BigInt(nExpected)","expect.maxFeeLamports ?? LAMPORTS_PER_SIGNATURE * BigInt(nSig)")])  # U S1
mut('noavailcap',[("  if (bk.maxFrontBps > 0n && P > 0n) { const tot = bk.realizedPool + bk.availIns; return tot <= U64_MAX && tot >= P && posPnl <= P; }","  return bk.realizedPool + bk.insurance >= P;")])  # U C1 C3 C5 C9 C10; E P1
mut('nogiftpay',[("    if (expect.payment || others.length) bad.push(","    if (false as boolean) bad.push(")])  # U N2 N3; E G9   (self-attack run 1 #2)
mut('nogiftother',[("    if (expect.payment || others.length) bad.push(","    if (expect.payment) bad.push(")])  # U N3   (self-attack run 2 BROKE-B)
mut('noracyflag',[("      else if (lo.paidNow && lo.claim > 0n && !bk.deferred) bad.push(","      else if (false as boolean) bad.push(")])  # U C11; E R1   (self-attack run 2 BROKE-A)
mut('nolazyclaim',[("  if (side !== 0 && rawBasis > 0n) {\n    if (k > entryK) { let raw","  if (false as boolean) {\n    if (k > entryK) { let raw")])  # U C12 C14; E P2   (self-attack r6 #1)
mut('nogift',[("  return transfer(program, h, { ...a, commit: giftCommit(slot + (a.window ?? SALE_WINDOW_SLOTS)), markets: [] });","  return transferPinnedNow(conn, program, h, a);")])  # E G1 G1b
# r17 (council lean-custody-r16 #1, #3, #5; lane beta-accept custody-text): killed by NAMED rows of e2e/custody-client6-unit.ts. Names are the council's.
R1L = '"KeccakSecp256k11111111111111111111111111111", "Ed25519SigVerify111111111111111111111111111"].map((x) => new PublicKey(x));\n/** the Vote'
mut('mP2',[(R1L,R1L.replace('"Ed25519SigVerify111111111111111111111111111"]','"Ed25519SigVerify111111111111111111111111111", "Secp256r1SigVerify1111111111111111111111111"]'))])   # U G10
mut('mP5',[("pre += BigInt(datas[i].length > 0 ? datas[i][0] : 0);","pre += BigInt(datas[i].length > 0 ? datas[i][0] + 256 * (datas[i][1] ?? 0) : 0);")])   # U G17 G17b
mut('kK1',[('"KeccakSecp256k11111111111111111111111111111", "Ed25519SigVerify111111111111111111111111111"].map((x) => new PublicKey(x));\n/** the Vote','"Ed25519SigVerify111111111111111111111111111"].map((x) => new PublicKey(x));\n/** the Vote')])   # U G11
mut('kLD',[('"BPFLoaderUpgradeab1e11111111111111111111111",\n  "BPFLoader1111111111111111111111111111111111", "BPFLoader2111111111111111111111111111111111", "LoaderV411111111111111111111111111111111111",','\n')])   # U G13-G16
mut('kPSAT',[("  if (prio > U64_MAX) prio = U64_MAX;\n","")])   # U G18
mut('nobufauth',[('for (const [nm, off] of [["insurance", 368], ["buffer", 408]] as const) {','for (const [nm, off] of [["insurance", 368]] as const) {')])   # U T1e T1f? T1e T1g
mut('noprecflag',[("(${nSig} transaction signatures + ${af.preSigs} precompile signatures + priority","(${nSig} signatures + priority")])   # U G19
mut('nobacking',[("      for (const [nm, off] of [[\"insurance\", 368], [\"buffer\", 408]] as const) {","      for (const [nm, off] of [] as unknown as readonly [string, number][]) {")])
PY
ls client/custody_mut_*.ts e2e/custody-findings5-cm-*.ts | wc -l
for f in client/custody_mut_*.ts; do node_modules/.bin/tsc --noEmit --target es2022 --module nodenext --moduleResolution nodenext --strict --skipLibCheck $f 2>&1 | head -3; done
