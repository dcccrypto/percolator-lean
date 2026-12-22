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
#  r18 council + cause fix: aDISC6 aLOADMAX aTRAIL2REJ aHEAP0 rMOD512 rMOD2048 and the generated operator family cbop00.. (ComputeBudget code): offline gate
#  r19 council: aLONGIGN aLONGVAL0 aLONG32 aDISCLONG aDISCLONGIGN aDUP* aACCDUP aHEAPIFLIM aLOAD0IFPRICE aCB* aPRICE3CB aLIMAFTERLOAD aNUMPRICE zacc zform: offline gate
set -euo pipefail; cd "$(dirname "$0")"
python3 - <<'PY'
import re
src=open('client/custody.ts').read()
def mut(name, pairs, suite=True):
    s=src
    for old,new in pairs:
        assert s.count(old)==1,(name,old[:60],s.count(old)); s=s.replace(old,new)
    open(f'client/custody_mut_{name}.ts','w').write(s)
    if not suite: return   # r18 mutants: killed offline by unit5 + unit6 + custody-fee-fuzz.ts (ci/check-custody-mutants.sh); no findings5 copy
    t=open('e2e/custody-findings5-e2e.ts').read().replace('"../client/custody.js"',f'"../client/custody_mut_{name}.js"')
    open(f'e2e/custody-findings5-cm-{name}-e2e.ts','w').write(t)
mut('nofeecap',[("    else if (af.fee > cap) bad.push(","    else if (false as boolean && af.fee > cap) bad.push(")])   # anchor updated r17 (agaveFee refactor, r14/r15)
mut('nopayerdecl',[("  if (tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return","  if (false as boolean && tx instanceof Transaction && (!tx.feePayer || !(tx.recentBlockhash || tx.nonceInfo)))\n    return"),
  ("  if (tx instanceof Transaction) return tx.compileMessage();","  if (tx instanceof Transaction) { const c = new Transaction({ feePayer: tx.feePayer ?? tx.instructions[tx.instructions.length - 1]?.keys[1]?.pubkey ?? Keypair.generate().publicKey, recentBlockhash: tx.recentBlockhash ?? PublicKey.default.toBase58() }); c.add(...tx.instructions); return c.compileMessage(); }")])
mut('cbany',[("      const d = ix.data, disc = d[0], need = disc === 3 ? 9 : 5;\n","      if (ix.data[0] !== 2 && ix.data[0] !== 3) return;\n      const d = ix.data, disc = d[0], need = disc === 3 ? 9 : 5;\n")])   # anchor updated (addon-custody-pass: Agave-exact ComputeBudget parse)
mut('anyata',[("      if (ownAtaIx(ix)) { if (++ataCreates > 1)","      if (true as boolean) return;\n      if (ownAtaIx(ix)) { if (++ataCreates > 1)")])
mut('nodelegate',[("const buyerAccts = [expect.buyer, expect.destTok, ...(expect.payment?.kind === \"spl\" ? [expect.payment.source] : [])];","const buyerAccts = [expect.buyer];")])
mut('nomark',[("      if (l.mark !== w0.mark) bad.push(","      if (false as boolean && l.mark !== w0.mark) bad.push("),("    if (c.maxMarkMove > want.maxMarkMove) bad.push(","    if (false as boolean && c.maxMarkMove > want.maxMarkMove) bad.push(")])
# r6 (council lean-custody-r6 #1-#4, lane lean-custody-fix6): killed by NAMED rows of e2e/custody-client6-unit.ts (U) or findings6 (E)
mut('cbaccts',[("      if (a.length !== 0) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);\n","")])          # U W1
mut('cbtwice',[("      if (seen !== null) { cbRej.push(","      if (false as boolean) { cbRej.push(")])  # U W2a W2b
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
mut('noprecflag',[("x (${nSig} transaction signatures + ${af.preSigs} precompile signatures) + priority","x (${nSig} signatures) + priority")])   # anchor updated (addon-custody-pass: fee flag arithmetic)   # U G19
mut('nobacking',[("      for (const [nm, off] of [[\"insurance\", 368], [\"buffer\", 408]] as const) {","      for (const [nm, off] of [] as unknown as readonly [string, number][]) {")])

# r18 (council lean-custody-r17 #1, O13, O19; lane beta-accept custody-text): every mutant below and above must be KILLED by unit5 + unit6 + custody-fee-fuzz.ts
# (ci/check-custody-mutants.sh, CI job lint). Names: the council's (mR*, mP*, kK1, kLD, kPSAT, M12r, x*) and the lane's (c*).
PRE3 = '"Ed25519SigVerify111111111111111111111111111", "KeccakSecp256k11111111111111111111111111111", "Secp256r1SigVerify1111111111111111111111111"].map'
CNT = "pre += BigInt(datas[i].length > 0 ? datas[i][0] : 0);"
PRIO = "let prio = cbPrice === null ? 0n : (cbPrice * limit + 999_999n) / 1_000_000n;"
mut('mR1b',[(R1L,R1L.replace('"Ed25519SigVerify111111111111111111111111111"]','"Ed25519SigVerify111111111111111111111111111", "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"]'))],False)   # U H1
mut('mR1',[(R1L,R1L.replace('"Ed25519SigVerify111111111111111111111111111"]','"Ed25519SigVerify111111111111111111111111111", "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"]'))],False)
mut('mR2',[(PRIO,"let prio = cbPrice === null ? 0n : (cbPrice * (limit > 1_400_000n ? 1_400_000n : limit) + 999_999n) / 1_000_000n; if (cbLimit !== null) prio = (cbPrice ?? 0n) * cbLimit / 1_000_000n;")],False)
mut('mR3',[(PRIO,"let prio = cbPrice === null ? 0n : (cbPrice * limit + (cbLimit !== null ? 0n : 999_999n)) / 1_000_000n;")],False)   # U J1
mut('mP1',[(', "Secp256r1SigVerify1111111111111111111111111"].map','].map')],False)
mut('mP3',[("if (!datas || datas.length !== progs.length) return null;","if (!datas || datas.length !== progs.length) continue;")],False)
mut('mP4',[(CNT,"pre += 1n;")],False)
mut('mP6',[("  if (fee > U64_MAX) fee = U64_MAX;\n","")],False)   # U G9
mut('mP7',[("let fee = LAMPORTS_PER_SIGNATURE * (BigInt(nSig) + pre) + prio;","let fee = LAMPORTS_PER_SIGNATURE * (BigInt(nSig) + (cbPrice === null ? 0n : pre)) + prio;")],False)
mut('mP8',[("datas[i].length > 0 ? datas[i][0] : 0","datas[i].length > 0 ? datas[i][0] : 1")],False)
mut('mP9',[("agaveFee(ixs.map((x) => x.prog), cbLimit, cbPrice, nSig, ixs.map((x) => x.data))","agaveFee(ixs.map((x) => x.prog), cbLimit, cbPrice, nSig)")],False)
mut('mP10',[(CNT,"pre += BigInt(datas[i].length > 0 ? Math.min(datas[i][0], 8) : 0);")],False)
mut('M12r',[("let fee = LAMPORTS_PER_SIGNATURE * (BigInt(nSig) + pre) + prio;","let fee = LAMPORTS_PER_SIGNATURE * (pre) + prio;")],False)   # nSig dropped from the fee
mut('xSIGNLIM',[("BigInt(d.readUInt32LE(1));","BigInt(d.readInt32LE(1));")],False)   # U K1
mut('xSIGNPRICE',[("disc === 3 ? d.readBigUInt64LE(1) :","disc === 3 ? d.readBigInt64LE(1) :")],False)   # U K2
mut('xCAPSLACK',[("LAMPORTS_PER_SIGNATURE * BigInt(nExpected);","LAMPORTS_PER_SIGNATURE * BigInt(nExpected + 1);")],False)   # U K3
mut('xFIRSTBYTE',[("AGAVE_BUILTINS.some((b) => b.equals(p)) ? 3_000","AGAVE_BUILTINS.some((b) => b.toBuffer()[0] === p.toBuffer()[0]) ? 3_000")],False)   # U K4
mut('xLIM0',[("  if (cbLimit !== null) limit = cbLimit;","  if (cbLimit) limit = cbLimit;")],False)   # U K5
mut('xPRE7BIT',[(CNT,"pre += BigInt(datas[i].length > 0 ? datas[i][0] & 0x7f : 0);")],False)   # U G1 K6
# risk seat r17 set (risk17-mutants.py)
mut('xR1',[(PRE3,'"Ed25519SigVerify111111111111111111111111111", "KeccakSecp256k11111111111111111111111111111"].map')],False)
mut('xK1',[(PRE3,'"Ed25519SigVerify111111111111111111111111111", "Secp256r1SigVerify1111111111111111111111111"].map')],False)
mut('xED',[(PRE3,'"KeccakSecp256k11111111111111111111111111111", "Secp256r1SigVerify1111111111111111111111111"].map')],False)
mut('x1B',[(CNT,"pre += BigInt(datas[i].length > 1 ? datas[i][0] : 0);")],False)
mut('xPC',[(CNT,"pre += BigInt(datas[i].length > 0 ? Math.min(1, datas[i][0]) : 0);")],False)
mut('xFLR',[("(cbPrice * limit + 999_999n) / 1_000_000n","(cbPrice * limit) / 1_000_000n")],False)
mut('xCAP',[("  if (limit > 1_400_000n) limit = 1_400_000n;\n","  if (limit > 1_400_001n) limit = 1_400_001n;\n")],False)
mut('xPAY',[("if (payer.equals(expect.buyer) && !cbRej.length) {","if (!payer.equals(expect.buyer) && !cbRej.length) {")],False)
mut('xGT',[("else if (af.fee > cap)","else if (af.fee > cap + LAMPORTS_PER_SIGNATURE)")],False)
mut('xGE',[("else if (af.fee > cap)","else if (af.fee >= cap)")],False)
mut('xLPS',[("export const LAMPORTS_PER_SIGNATURE = 5000n;","export const LAMPORTS_PER_SIGNATURE = 4999n;")],False)
mut('xBUILTIN3',[("AGAVE_BUILTINS.some((b) => b.equals(p)) ? 3_000 : 200_000","AGAVE_BUILTINS.some((b) => b.equals(p)) ? 3_000 : 150_000")],False)   # r15 M9
mut('xBUILTIN0',[("AGAVE_BUILTINS.some((b) => b.equals(p)) ? 3_000 : 200_000","AGAVE_BUILTINS.some((b) => b.equals(p)) ? 0 : 200_000")],False)   # r15 M10
mut('xNOCB',[('"ComputeBudget111111111111111111111111111111", "BPFLoaderUpgradeab1e','"BPFLoaderUpgradeab1e')],False)   # r15 M2
mut('xNOSYS',[('["11111111111111111111111111111111", "ComputeBudget','["ComputeBudget')],False)   # r15 M3
mut('xLIMIGN',[("  if (cbLimit !== null) limit = cbLimit;\n  else {","  if (false) limit = cbLimit!;\n  else {")],False)   # r15 M6
mut('xVOTE',[("    if (progs.some((p) => p.equals(AGAVE_VOTE))) return null;\n","")],False)   # r15 M7
# lane addon-custody-pass (council r17 notes 4 and 5): ComputeBudget values read as Agave reads them; data Agave rejects is flagged. Rows U Q1-Q4.
mut('qTRAIL',[("      if (d.length > need) bad.push(","      if (d.length > need) return void bad.push(")],False)   # U Q1 Q1d: a flagged long form is not counted (the r17 behaviour)
mut('qACCSKIP',[("      if (a.length !== 0) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);","      if (a.length !== 0) return void bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);")],False)   # U Q1c
mut('qSHORTOK',[("      if (d.length < need) { cbRej.push(","      if (d.length < need) { return; cbRej.push(")],False)   # U Q3h
mut('qUNKNOWNOK',[("      if (d.length === 0 || disc === 0 || disc > 4) { cbRej.push(","      if (d.length === 0 || disc === 0 || disc > 4) { if (d.length) return; cbRej.push(")],False)   # U Q3i Q3j
mut('qEMPTYOK',[("      if (d.length === 0 || disc === 0 || disc > 4) { cbRej.push(","      if (d.length === 0 || disc === 0 || disc > 4) { if (!d.length) return; cbRej.push(")],False)   # U Q3k
mut('qDUPLP',[("      if (seen !== null) { cbRej.push(","      if (seen !== null && (disc === 2 || disc === 3)) { cbRej.push(")],False)   # U Q3e Q3f (the r17 duplicate rule)
mut('qHEAPLO',[("cbHeap >= 32_768n && cbHeap <= 262_144n","cbHeap > 32_768n && cbHeap <= 262_144n")],False)   # U Q4
mut('qHEAPHI',[("cbHeap >= 32_768n && cbHeap <= 262_144n","cbHeap >= 32_768n && cbHeap < 262_144n")],False)   # U Q4b
mut('qHEAPMAX',[("cbHeap >= 32_768n && cbHeap <= 262_144n","cbHeap >= 32_768n && cbHeap <= 300_000n")],False)   # U Q3b
mut('qHEAPMOD',[(" && cbHeap % 1024n === 0n)"," && cbHeap % 8n === 0n)")],False)   # U Q3c
mut('qLOADED0',[('  if (cbLoaded === 0n) cbRej.push("SetLoadedAccountsDataSizeLimit 0");\n',"")],False)   # U Q3d
mut('qREJNOFLAG',[("  if (cbRej.length) bad.push(`Agave rejects","  if (false as boolean) bad.push(`Agave rejects")],False)   # U Q3*
mut('qFEEONREJ',[("if (payer.equals(expect.buyer) && !cbRej.length) {","if (payer.equals(expect.buyer)) {")],False)   # fuzz B.fee-figure-for-rejected-tx
mut('qSLOTMIX',[("if (disc === 1) cbHeap = v; else if (disc === 2) cbLimit = v;","if (disc === 1) cbLimit = cbLimit ?? v; else if (disc === 2) cbLimit = v;")],False)   # U Q4 (heap read as a limit)
mut('qOVFTEXT',[("${bk.realizedPool + bk.availIns > U64_MAX ? `R_m","${false as boolean ? `R_m")],False)   # U C16 (the overflowing front sum named as such)
# council lean-custody-r18 #1 (aDISC6 aLOADMAX aTRAIL2REJ aHEAP0: attacker; rMOD512: risk): killed by fuzz level C (enumerated sweep)
mut('aDISC6',[("if (d.length === 0 || disc === 0 || disc > 4) { cbRej.push(","if (d.length === 0 || disc === 0 || disc === 5) { cbRej.push(")],False)
mut('aLOADMAX',[('  if (cbLoaded === 0n) cbRej.push("SetLoadedAccountsDataSizeLimit 0");','  if (cbLoaded === 0n || (cbLoaded !== null && cbLoaded > 67_108_864n)) cbRej.push(`SetLoadedAccountsDataSizeLimit ${cbLoaded}`);')],False)
mut('aTRAIL2REJ',[("      if (d.length > need) bad.push(","      if (d.length > need + 1) { cbRej.push(`instruction ${i}: ComputeBudget instruction ${disc} has ${d.length} B`); return; }\n      if (d.length > need) bad.push(")],False)
mut('aHEAP0',[("if (cbHeap !== null && !(cbHeap >= 32_768n","if (cbHeap && !(cbHeap >= 32_768n")],False)
mut('rMOD512',[("cbHeap % 1024n === 0n","cbHeap % 512n === 0n")],False)
mut('rMOD2048',[("cbHeap % 1024n === 0n","cbHeap % 2048n === 0n")],False)
# council lean-custody-r19 (#1 attacker atk19-mutants.py; #2 clerk-skeptic zacc/zform): killed by fuzz level C (lengths to the transaction limit,
# exact flag set also on rejected inputs). eqHEAPAND / eqNOEMPTY (the attacker's equivalent controls) are not mutants and are left out.
_SEEN = "      const seen = disc === 1 ? cbHeap : disc === 2 ? cbLimit : disc === 3 ? cbPrice : cbLoaded;"
_SET = "      if (disc === 1) cbHeap = v; else if (disc === 2) cbLimit = v; else if (disc === 3) cbPrice = v; else cbLoaded = v;"
_CBSTART = "      const d = ix.data, disc = d[0], need = disc === 3 ? 9 : 5;\n"
_UNK = "if (d.length === 0 || disc === 0 || disc > 4) { cbRej.push("
_LONG = "      if (d.length > need) bad.push("
mut('aLONGIGN',[(_LONG,"      if (d.length >= 32) return;\n"+_LONG)],False)
mut('aLONGVAL0',[("      const v = disc === 3 ? d.readBigUInt64LE(1) : BigInt(d.readUInt32LE(1));","      const v = d.length >= 32 ? 0n : disc === 3 ? d.readBigUInt64LE(1) : BigInt(d.readUInt32LE(1));")],False)
mut('aLONG32',[(_LONG,"      if (d.length > need && d.length < 32) bad.push(")],False)
mut('aDISCLONG',[(_UNK,"if (d.length === 0 || disc === 0 || (disc > 4 && d.length <= 12)) { cbRej.push(")],False)
mut('aDISCLONGIGN',[(_UNK,"if (d.length === 0 || disc === 0 || disc > 4) { if (d.length > 12) return; cbRej.push(")],False)
mut('aDUPZERO',[("      if (seen !== null) { cbRej.push(","      if (seen) { cbRej.push(")],False)
mut('aDUPSAME',[("      if (seen !== null) { cbRej.push(","      if (seen !== null && seen === v) { cbRej.push(")],False)
mut('aDUPADJ',[(_SEEN,"      const seen = i > 0 && ixs[i - 1].prog.equals(ComputeBudgetProgram.programId) && ixs[i - 1].data[0] === disc ? 0n : null;")],False)
mut('aACCDUP',[("      if (seen !== null) { cbRej.push(","      if (seen !== null && a.length === 0) { cbRej.push(")],False)
mut('aHEAPIFLIM',[("if (cbHeap !== null && !(cbHeap >= 32_768n","if (cbHeap !== null && cbLimit === null && !(cbHeap >= 32_768n")],False)
mut('aLOAD0IFPRICE',[("  if (cbLoaded === 0n) cbRej.push(","  if (cbLoaded === 0n && cbPrice === null) cbRej.push(")],False)
mut('aCB2ONLY',[("  let paid = false, ataCreates = 0,","  let paid = false, nCb = 0, ataCreates = 0,"),(_CBSTART,"      if (++nCb > 2) return;\n"+_CBSTART)],False)
mut('aCBPOS4',[(_CBSTART,"      if (i >= 4) return;\n"+_CBSTART)],False)
mut('aCBAFTERPAY',[(_CBSTART,"      if (paid) return;\n"+_CBSTART)],False)
mut('aPRICE3CB',[(_SET,_SET.replace("cbPrice = v;","cbPrice = cbHeap !== null && cbLimit !== null ? 0n : v;"))],False)
mut('aLIMAFTERLOAD',[(_SET,_SET.replace("else if (disc === 2) cbLimit = v;","else if (disc === 2) cbLimit = cbLoaded !== null && cbHeap !== null ? 0n : v;"))],False)
mut('aNUMPRICE',[("disc === 3 ? d.readBigUInt64LE(1) :","disc === 3 ? BigInt(Number(d.readBigUInt64LE(1))) :")],False)
mut('zacc',[("      if (a.length !== 0) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);","      if (a.length !== 0 && cbRej.length === 0) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);")],False)
mut('zform',[(_LONG,"      if (d.length > need && cbRej.length === 0) bad.push(")],False)
# council lean-custody-checklist-r1 #3: the r19-recheck mutants (rLMAXIGN, rLIMPRICED, rDISCIGN497, FACCAFTERREJ, FACCONCE, FFORMONCE) are part of the named set.
# The ONCE mutants change only how many flags a transaction gets, so level C compares flag COUNTS (one per offending instruction), not only presence.
_ACC = "      if (a.length !== 0) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);"
_NEEDL = "      if (d.length < need) { cbRej.push(`instruction ${i}: ComputeBudget instruction ${disc} has ${d.length} B, it needs ${need}`); return; }\n"
mut('rLMAXIGN',[(_NEEDL,_NEEDL+"      if (d.length > 496) return;\n")],False)
mut('rLIMPRICED',[(_NEEDL,_NEEDL+"      if (disc === 2 && d.length > 480) { bad.push(`instruction ${i}: ComputeBudget instruction ${disc} (${d.length} B) is not in its ${need}-byte form`); return; }\n")],False)
mut('rDISCIGN497',[(_UNK,"if (d.length === 0 || disc === 0 || disc > 4) { if (d.length > 496) return; cbRej.push(")],False)
mut('FACCAFTERREJ',[(_ACC,_ACC.replace("if (a.length !== 0)","if (a.length !== 0 && d.length > 0 && d[0] >= 1 && d[0] <= 4)"))],False)
mut('FACCONCE',[(_ACC,"      if (a.length !== 0 && !bad.some((x) => x.includes(\"with accounts\"))) bad.push(`instruction ${i}: a ComputeBudget instruction with accounts`);")],False)
mut('FFORMONCE',[(_LONG,"      if (d.length > need && !bad.some((x) => x.includes(\"-byte form\"))) bad.push(")],False)
# r18 cause fix: OPERATOR mutants of the whole ComputeBudget code of checkSaleTransaction (generated, not chosen): each relational, logical,
# numeric-constant (+-1; 1024 also /2 and x2) and `return;`-deletion edit of the code (string literals and comments masked) is one mutant cbopNN.
# Excluded as EQUIVALENT (same lands/rejected, figure and flags on every input; the reason is checked by fuzz level C passing on them):
#   `return;` after "a second <name>": the duplicate is rejected either way;  32_768n -> 32767n and 262_144n -> 262145n: the 1 KiB modulus rejects
#   the added value either way.
def _cbops():
    def region(a, b):
        assert src.count(a) == 1, a; i = src.index(a); return i, src.index(b, i) + len(b)
    R = [region("    if (p.equals(ComputeBudgetProgram.programId)) {", "      return;\n    }\n"),
         region("  // heap size and loaded-accounts limit Agave rejects", "  if (cbRej.length) bad.push(")]
    out = []
    for (i, j) in R:
        code = [False] * (j - i); mode = ["code"]; depth = [0]; k = i
        while k < j:
            c = src[k]
            if mode[-1] == "code":
                if c in "\"'`": mode.append(c); depth.append(0)
                elif c == "/" and src[k + 1] == "/":
                    while src[k] != "\n": k += 1
                    continue
                elif c == "}" and len(mode) > 1 and depth[-1] == 0: mode.pop(); depth.pop()
                else:
                    if c == "{": depth[-1] += 1
                    elif c == "}": depth[-1] -= 1
                    code[k - i] = True
            else:
                if c == "\\": k += 2; continue
                if c == mode[-1]: mode.pop(); depth.pop()
                elif mode[-1] == "`" and c == "$" and src[k + 1] == "{": mode.append("code"); depth.append(0); k += 2; continue
            k += 1
        for mt in re.finditer(r">=|<=|===|!==|\|\||&&|(?<![=!<>])>(?!=)|(?<![=<])<(?!=)|\b\d[\d_]*n?\b|\breturn;", src[i:j]):
            a, b = i + mt.start(), i + mt.end()
            if not all(code[a - i:b - i]): continue
            t = mt.group(); line = src[src.rfind("\n", 0, a) + 1:src.find("\n", a)]
            rep = {">=": [">"], "<=": ["<"], ">": [">="], "<": ["<="], "===": ["!=="], "!==": ["==="], "||": ["&&"], "&&": ["||"], "return;": [";"]}.get(t)
            if rep is None:
                big = t.endswith("n"); v = int(t.rstrip("n").replace("_", "")); x = "n" if big else ""
                rep = [f"{v+1}{x}"] + ([f"{v-1}{x}"] if v > 0 else []) + ([f"{v//2}{x}", f"{v*2}{x}"] if v == 1024 else [])
            for r in rep:
                if (t == "return;" and "a second ${name}" in line) or (t, r) in (("32_768n", "32767n"), ("262_144n", "262145n")): continue
                out.append((a, b, r))
    return out
for n, (a, b, r) in enumerate(_cbops()):
    open(f'client/custody_mut_cbop{n:02d}.ts', 'w').write(src[:a] + r + src[b:])
PY
# checklist item 4 (21 Dec): the generated op* family, every money-path branch of the client (ci/gen-custody-opmutants.mjs); manifest in $OPMUT_MANIFEST
node ci/gen-custody-opmutants.mjs client "${OPMUT_MANIFEST:-/tmp/custody-opmutants.tsv}"
ls client/custody_mut_*.ts e2e/custody-findings5-cm-*.ts | wc -l
# the generated cbop mutants are not type-checked: an operator flip can make TypeScript narrowing complain (cbop13: disc !== 0) while the JS
# runs; the gate (FATAL = the fuzz could not load or run the client) catches a mutant that does not run
for f in client/custody_mut_*.ts; do case $f in *_cbop*|*_op[0-9]*) continue;; esac; node_modules/.bin/tsc --noEmit --target es2022 --module nodenext --moduleResolution nodenext --strict --skipLibCheck $f 2>&1 | head -3; done
