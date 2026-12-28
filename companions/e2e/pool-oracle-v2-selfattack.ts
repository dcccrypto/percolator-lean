/**
 * Self-Attack Suite Against PoolOracle v2 (14 NEW Adversarial Vectors + 90% LP Economics Proof + v2 #114 Replay).
 *
 * Runs directly against the compiled & certified v2 ELF (build/percolator_pool_oracle.so) in LiteSVM.
 */
import * as fs from "node:fs";
import * as path from "node:path";
import { gunzipSync, inflateSync } from "node:zlib";
import {
  Keypair,
  PublicKey,
  Transaction,
  TransactionInstruction,
  ComputeBudgetProgram,
} from "@solana/web3.js";
import { LiteSVM, FailedTransactionMetadata, TransactionMetadata, Clock, FeatureSet } from "litesvm";

const HERE = typeof __dirname !== "undefined" ? __dirname : path.resolve(process.cwd(), "e2e");
const ELF_PATH = path.resolve(HERE, "../build/percolator_pool_oracle.so");
const CORPUS_PATH = path.resolve(HERE, "fixtures/mainnet-637-pools.json.gz");
const DEPTH_PATH = path.resolve(HERE, "fixtures/pools-depth.json");

const PROG_ID = Keypair.generate().publicKey;
const SYSVAR_IX = new PublicKey("Sysvar1nstructions1111111111111111111111111");
const SYSTEM_PROG = new PublicKey("11111111111111111111111111111111");
const SPL_TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");

const DEX_CODE: Record<string, number> = {
  "raydium-amm-v4": 0,
  "raydium-cpmm": 1,
  "raydium-clmm": 2,
  "orca-whirlpool": 3,
  pumpswap: 4,
  "meteora-damm-v2": 5,
};

function errCode(res: FailedTransactionMetadata): number | null {
  const e: any = (res as any).err?.();
  const x: any = typeof e?.err === "function" ? e.err() : e;
  if (typeof x?.code === "number") return x.code;
  const s = String(res.toString());
  const m = s.match(/Custom\((\d+)\)/) || s.match(/custom program error: 0x([0-9a-f]+)/i);
  if (!m) return null;
  return m[0].includes("0x") ? parseInt(m[1]!, 16) : Number(m[1]);
}

function sendIx(svm: LiteSVM, payer: Keypair, ixs: TransactionInstruction[]): TransactionMetadata | FailedTransactionMetadata {
  svm.expireBlockhash();
  const tx = new Transaction({ feePayer: payer.publicKey, recentBlockhash: svm.latestBlockhash() as string });
  for (const ix of ixs) tx.add(ix);
  tx.sign(payer);
  const messageBytes = new Uint8Array(tx.serializeMessage());
  const signatures: Record<string, Uint8Array> = {};
  for (const s of tx.signatures) signatures[s.publicKey.toBase58()] = new Uint8Array(s.signature ?? Buffer.alloc(64));
  return svm.sendTransaction({ messageBytes, signatures } as any);
}

function setAcc(svm: LiteSVM, addr: string | PublicKey, owner: string | PublicKey, data: Buffer, lamports = 10_000_000n) {
  const pk = typeof addr === "string" ? new PublicKey(addr) : addr;
  const ow = typeof owner === "string" ? new PublicKey(owner) : owner;
  svm.setAccount({
    address: pk.toBase58(),
    data: new Uint8Array(data),
    executable: false,
    lamports,
    programAddress: ow.toBase58(),
    space: BigInt(data.length),
  } as any);
}

function setClock(svm: LiteSVM, slot: bigint, ts: bigint) {
  const c = svm.getClock();
  svm.setClock(new Clock(slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, ts));
}

function makeMint(decimals: number, exts?: { ty: number; payload: Buffer }[], rawTail?: Buffer): Buffer {
  if (!exts && !rawTail) {
    const b = Buffer.alloc(82);
    b[44] = decimals;
    b[45] = 1;
    return b;
  }
  const parts: Buffer[] = [];
  if (exts) {
    for (const e of exts) {
      const h = Buffer.alloc(4);
      h.writeUInt16LE(e.ty, 0);
      h.writeUInt16LE(e.payload.length, 2);
      parts.push(h, e.payload);
    }
  }
  if (rawTail) parts.push(rawTail);
  const tail = Buffer.concat(parts);
  const b = Buffer.alloc(166 + tail.length);
  b[44] = decimals;
  b[45] = 1;
  b[165] = 1;
  tail.copy(b, 166);
  return b;
}

function makeVault(mint: PublicKey, amt: bigint, frozen = false, ext?: { ty: number; payload: Buffer }): Buffer {
  if (!ext) {
    const b = Buffer.alloc(165);
    mint.toBuffer().copy(b, 0);
    b.writeBigUInt64LE(amt, 64);
    b[108] = frozen ? 2 : 1;
    return b;
  }
  const b = Buffer.alloc(166 + 4 + ext.payload.length);
  mint.toBuffer().copy(b, 0);
  b.writeBigUInt64LE(amt, 64);
  b[108] = frozen ? 2 : 1;
  b[165] = 2;
  b.writeUInt16LE(ext.ty, 166);
  b.writeUInt16LE(ext.payload.length, 168);
  ext.payload.copy(b, 170);
  return b;
}

function readFeed(svm: LiteSVM, pk: PublicKey) {
  const d = Buffer.from((svm.getAccount(pk.toBase58() as any) as any).data);
  return {
    rawPrice: d.readBigUInt64LE(8),
    conf: d.readBigUInt64LE(16),
    publishSlot: d.readBigUInt64LE(24),
    liveMask: d[47]!,
    limPrice: d.readBigUInt64LE(512),
    capUsd: d.readBigUInt64LE(528),
    countedDepth: d.readBigUInt64LE(544),
    minHourDepth: d.readBigUInt64LE(552),
    depthRampTs: d.readBigUInt64LE(808),
    lastPoolDepth: [d.readBigUInt64LE(856), d.readBigUInt64LE(864), d.readBigUInt64LE(872)],
    poolFeeBp: [d.readBigUInt64LE(880), d.readBigUInt64LE(888), d.readBigUInt64LE(896)],
    walkedDepth: [d.readBigUInt64LE(904), d.readBigUInt64LE(912), d.readBigUInt64LE(920)],
    walkedSlot: [d.readBigUInt64LE(928), d.readBigUInt64LE(936), d.readBigUInt64LE(944)],
    reviveHits: [d.readBigUInt64LE(952), d.readBigUInt64LE(960), d.readBigUInt64LE(968)],
  };
}

function buildInitData(opts: {
  numPools: number; unitExpNeg: number; usesSolQuote: boolean; maxSpreadBps: number;
  minSampleGap: number; minSpanSlots: number; maxWindowSlots: number; minSamples: number;
  solPool: { pool: PublicKey; va: PublicKey; vb: PublicKey; dex: number; first: boolean };
  pools: { pool: PublicKey; baseMint: PublicKey; quoteMint: PublicKey; dex: number; baseDec: number; quoteDec: number; quoteIsSol: boolean }[];
}): Buffer {
  const buf = Buffer.alloc(120 + opts.pools.length * 112);
  buf[0] = 0; buf[1] = opts.numPools; buf[2] = opts.unitExpNeg; buf[3] = opts.usesSolQuote ? 1 : 0;
  buf.writeUInt16LE(opts.maxSpreadBps, 4); buf.writeUInt16LE(opts.minSampleGap, 6);
  buf.writeUInt16LE(opts.minSpanSlots, 8); buf.writeUInt16LE(opts.maxWindowSlots, 10); buf[12] = opts.minSamples;
  opts.solPool.pool.toBuffer().copy(buf, 16); opts.solPool.va.toBuffer().copy(buf, 48); opts.solPool.vb.toBuffer().copy(buf, 80);
  buf[112] = opts.solPool.dex; buf[113] = opts.solPool.first ? 1 : 0; buf[114] = 9; buf[115] = 6;
  opts.pools.forEach((p, idx) => {
    const o = 120 + idx * 112;
    p.pool.toBuffer().copy(buf, o); p.baseMint.toBuffer().copy(buf, o + 32); p.quoteMint.toBuffer().copy(buf, o + 64);
    buf[o + 96] = p.dex; buf[o + 97] = p.baseDec; buf[o + 98] = p.quoteDec; buf[o + 99] = p.quoteIsSol ? 1 : 0;
  });
  return buf;
}

function main() {
  const corpus = JSON.parse(gunzipSync(fs.readFileSync(CORPUS_PATH)).toString());
  const DEEP = JSON.parse(fs.readFileSync(DEPTH_PATH, "utf8"));
  const elf = fs.readFileSync(ELF_PATH);
  const usdcM = new PublicKey("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");

  const svm = LiteSVM.default()
    .withFeatureSet(FeatureSet.allEnabled())
    .withBuiltins()
    .withPrecompiles()
    .withLamports(1_000_000_000_000_000n)
    .withSysvars()
    .withDefaultPrograms()
    .withSigverify(true)
    .withBlockhashCheck(true);
  svm.addProgram(PROG_ID.toBase58() as any, new Uint8Array(elf));
  const payer = Keypair.generate();
  setAcc(svm, payer.publicKey, SYSTEM_PROG, Buffer.alloc(0), 100_000_000_000n);
  const dummyPk = Keypair.generate().publicKey;
  setAcc(svm, dummyPk, SYSTEM_PROG, Buffer.alloc(0));
  setAcc(svm, usdcM, SPL_TOKEN, makeMint(6));

  const loadKey = (k: string) => {
    const a = corpus.accounts[k];
    if (!a) return false;
    setAcc(svm, k, a.owner, Buffer.from(a.data, "base64"));
    return true;
  };
  loadKey(corpus.solUsdPool);
  loadKey(corpus.pumpswapGlobal);
  const solPoolBuf = Buffer.from(corpus.accounts[corpus.solUsdPool].data, "base64");
  const solVaPk = new PublicKey(solPoolBuf.subarray(133, 165));
  const solVbPk = new PublicKey(solPoolBuf.subarray(213, 245));
  const solMintA = new PublicKey(solPoolBuf.subarray(101, 133));
  const solMintB = new PublicKey(solPoolBuf.subarray(181, 213));
  setAcc(svm, solVaPk, SPL_TOKEN, makeVault(solMintA, 1_000_000_000_000n));
  setAcc(svm, solVbPk, SPL_TOKEN, makeVault(solMintB, 100_000_000_000n));
  setAcc(svm, solMintA, SPL_TOKEN, makeMint(9));
  const solCfg = { pool: new PublicKey(corpus.solUsdPool), va: solVaPk, vb: solVbPk, dex: 3, first: true };

  const mkAmm = (bm: PublicKey, qm: PublicKey, px: number, depth: number, feeBp = 25) => {
    const pPk = Keypair.generate().publicKey, va = Keypair.generate().publicKey, vb = Keypair.generate().publicKey;
    const d = Buffer.alloc(752);
    d.writeBigUInt64LE(6n, 0); d.writeBigUInt64LE(6n, 32); d.writeBigUInt64LE(6n, 40);
    d.writeBigUInt64LE(BigInt(feeBp), 176); d.writeBigUInt64LE(10_000n, 184);
    va.toBuffer().copy(d, 336); vb.toBuffer().copy(d, 368); bm.toBuffer().copy(d, 400); qm.toBuffer().copy(d, 432);
    setAcc(svm, pPk, "675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8", d);
    setAcc(svm, va, SPL_TOKEN, makeVault(bm, BigInt(Math.round((depth / 2 / px) * 1e6))));
    setAcc(svm, vb, SPL_TOKEN, makeVault(qm, BigInt(Math.round((depth / 2) * 1e6))));
    return { dex: 0, pPk, va, vb, bm, qm, aux: dummyPk, d };
  };

  const mkWhirl = (bm: PublicKey, qm: PublicKey, px: number, depth: number, feeBp = 25) => {
    const prog = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
    const pPk = Keypair.generate().publicKey, va = Keypair.generate().publicKey, vb = Keypair.generate().publicKey, ta = Keypair.generate().publicKey;
    const d = Buffer.alloc(653);
    d.writeBigUInt64LE(0x096380e10cd1953fn, 0); d.writeUInt16LE(64, 41); d.writeUInt16LE(feeBp * 100, 45);
    const sqrt = BigInt(Math.round(Math.sqrt(px) * 2 ** 64));
    const liq = BigInt(Math.round(((depth / 2) * 1e6) / Math.sqrt(px)));
    d.writeBigUInt64LE(liq & ((1n << 64n) - 1n), 49); d.writeBigUInt64LE(liq >> 64n, 57);
    d.writeBigUInt64LE(sqrt & ((1n << 64n) - 1n), 65); d.writeBigUInt64LE(sqrt >> 64n, 73);
    d.writeInt32LE(2816, 81); // inside single valid array [0, 5632)
    bm.toBuffer().copy(d, 101); va.toBuffer().copy(d, 133); qm.toBuffer().copy(d, 181); vb.toBuffer().copy(d, 213);
    setAcc(svm, pPk, prog, d);
    setAcc(svm, va, SPL_TOKEN, makeVault(bm, BigInt(Math.round((depth / 2 / px) * 1e6))));
    setAcc(svm, vb, SPL_TOKEN, makeVault(qm, BigInt(Math.round((depth / 2) * 1e6))));
    const tb = Buffer.alloc(9_988);
    tb.writeBigUInt64LE(0xbb42076ebebd6145n, 0); tb.writeInt32LE(0, 8); pPk.toBuffer().copy(tb, 9956);
    setAcc(svm, ta, prog, tb);
    return { dex: 3, pPk, va, vb, bm, qm, aux: dummyPk, d, ta, tb };
  };

  const initFeed = (pools: any[], mints: PublicKey[], opts: { minSamp?: number; minSpan?: number; minGap?: number; usesSol?: boolean } = {}) => {
    const feedPk = Keypair.generate().publicKey;
    setAcc(svm, feedPk, PROG_ID, Buffer.alloc(1024));
    const data = buildInitData({
      numPools: pools.length, unitExpNeg: 6, usesSolQuote: opts.usesSol ?? false, maxSpreadBps: 200,
      minSampleGap: opts.minGap ?? 10, minSpanSlots: opts.minSpan ?? 20, maxWindowSlots: 150, minSamples: opts.minSamp ?? 3,
      solPool: solCfg,
      pools: pools.map((p) => ({ pool: p.pPk, baseMint: p.bm, quoteMint: p.qm, dex: p.dex, baseDec: p.bDec ?? 6, quoteDec: p.qDec ?? 6, quoteIsSol: p.qSol ?? false })),
    });
    const keys = [{ pubkey: feedPk, isSigner: false, isWritable: true }, ...mints.map((m) => ({ pubkey: m, isSigner: false, isWritable: false }))];
    const res = sendIx(svm, payer, [new TransactionInstruction({ programId: PROG_ID, keys, data })]);
    return { feedPk, res };
  };

  const crank = (feedPk: PublicKey, pools: any[], slot: bigint, ts: bigint) => {
    setClock(svm, slot, ts);
    const keys = [
      { pubkey: feedPk, isSigner: false, isWritable: true },
      { pubkey: SYSVAR_IX, isSigner: false, isWritable: false },
      { pubkey: solCfg.pool, isSigner: false, isWritable: false },
      { pubkey: solCfg.va, isSigner: false, isWritable: false },
      { pubkey: solCfg.vb, isSigner: false, isWritable: false },
    ];
    for (const p of pools) {
      keys.push(
        { pubkey: p.pPk, isSigner: false, isWritable: false },
        { pubkey: p.va, isSigner: false, isWritable: false },
        { pubkey: p.vb, isSigner: false, isWritable: false },
        { pubkey: p.aux, isSigner: false, isWritable: false }
      );
    }
    return sendIx(svm, payer, [new TransactionInstruction({ programId: PROG_ID, keys, data: Buffer.from([1]) })]);
  };

  const walk = (feedPk: PublicKey, idx: number, p: any, tas: PublicKey[], slot: bigint, ts: bigint) => {
    setClock(svm, slot, ts);
    const keys = [
      { pubkey: feedPk, isSigner: false, isWritable: true },
      { pubkey: SYSVAR_IX, isSigner: false, isWritable: false },
      { pubkey: p.pPk, isSigner: false, isWritable: false },
      { pubkey: p.va, isSigner: false, isWritable: false },
      { pubkey: p.vb, isSigner: false, isWritable: false },
      { pubkey: p.aux, isSigner: false, isWritable: false },
      { pubkey: solCfg.pool, isSigner: false, isWritable: false },
      { pubkey: solCfg.va, isSigner: false, isWritable: false },
      { pubkey: solCfg.vb, isSigner: false, isWritable: false },
      ...tas.map((t) => ({ pubkey: t, isSigner: false, isWritable: false })),
    ];
    return sendIx(svm, payer, [
      ComputeBudgetProgram.setComputeUnitLimit({ units: 400_000 }),
      new TransactionInstruction({ programId: PROG_ID, keys, data: Buffer.from([3, idx, tas.length]) }),
    ]);
  };

  let blocked = 0, findings = 0;
  const record = (id: string, isBlocked: boolean, detail: string) => {
    if (isBlocked) { blocked++; console.log(`  [BLOCKED] ${id}: ${detail}`); }
    else { findings++; console.log(`  [FINDING] ${id}: ${detail}`); }
  };

  console.log("=== 14 NEW ADVERSARIAL ATTACK VECTORS AGAINST PoolOracle v2 ===\n");

  // NEW-01: Token-2022 exotic mint extensions (ScaledUiAmount=25, Pausable=26, PermanentDelegate=12, Unknown=29, truncated TLV, non-zero 1B tail)
  {
    const exts: [string, Buffer][] = [
      ["ScaledUiAmount(25)", makeMint(6, [{ ty: 25, payload: Buffer.alloc(16) }])],
      ["Pausable(26)", makeMint(6, [{ ty: 26, payload: Buffer.alloc(33) }])],
      ["PermanentDelegate(12)", makeMint(6, [{ ty: 12, payload: Buffer.alloc(32) }])],
      ["UnknownExt(29)", makeMint(6, [{ ty: 29, payload: Buffer.alloc(8) }])],
      ["TruncatedTLV", makeMint(6, undefined, Buffer.from([18, 0, 100, 0, 1, 2]))],
      ["NonZero1BTail", makeMint(6, [{ ty: 18, payload: Buffer.alloc(0) }], Buffer.from([0xFF]))],
    ];
    let allRej = true;
    const errs: string[] = [];
    for (const [label, buf] of exts) {
      const m = Keypair.generate().publicKey;
      setAcc(svm, m, TOKEN_2022, buf);
      const p = mkAmm(m, usdcM, 1.0, 100_000);
      const { res } = initFeed([p], [m, usdcM]);
      const ok = res instanceof FailedTransactionMetadata && errCode(res) === 1406;
      if (!ok) allRej = false;
      errs.push(`${label}=${res instanceof FailedTransactionMetadata ? errCode(res) : "OK"}`);
    }
    record("NEW-01 (Token-2022 exotic mint extensions & malformed TLV)", allRej, errs.join(", "));
  }

  // NEW-02: InitFeed wrong-decimals lie (6-dec mint configured as 9-dec -> 1000x price inflation) & duplicate mint ABI
  {
    const m = Keypair.generate().publicKey;
    setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p = { ...mkAmm(m, usdcM, 1.0, 100_000), bDec: 9 }; // lie: 9 instead of 6!
    const rLie = initFeed([p], [m, usdcM]).res;
    const pSame = { ...mkAmm(m, m, 1.0, 100_000), bDec: 6 };
    const rSame = initFeed([pSame], [m, usdcM]).res;
    const rDupMint = initFeed([mkAmm(m, usdcM, 1.0, 100_000)], [m, m]).res;
    record(
      "NEW-02 (InitFeed decimals lie, base==quote, dup mint account)",
      rLie instanceof FailedTransactionMetadata && errCode(rLie) === 1406 &&
      rSame instanceof FailedTransactionMetadata && errCode(rSame) === 1402 &&
      rDupMint instanceof FailedTransactionMetadata,
      `decLie=${rLie instanceof FailedTransactionMetadata ? errCode(rLie) : "OK"}, sameMint=${rSame instanceof FailedTransactionMetadata ? errCode(rSame) : "OK"}, dupMint=${rDupMint instanceof FailedTransactionMetadata ? "ERR" : "OK"}`
    );
  }

  // NEW-03: Malicious caller fake-kill griefing on 3-pool Crank (passing fake aux / fake vault / fake pool MUST hard-revert, NOT mark dead!)
  {
    const m = Keypair.generate().publicKey;
    setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p0 = mkAmm(m, usdcM, 1.0, 200_000);
    const p1 = mkAmm(m, usdcM, 1.0, 200_000);
    // Pool 2 = Raydium CLMM with real amm_config
    const clPk = Keypair.generate().publicKey, clVa = Keypair.generate().publicKey, clVb = Keypair.generate().publicKey, clCfg = Keypair.generate().publicKey;
    const clBuf = Buffer.alloc(1544);
    clBuf.writeBigUInt64LE(0x46dec3d7f5e3edf7n, 0); clCfg.toBuffer().copy(clBuf, 9);
    m.toBuffer().copy(clBuf, 73); usdcM.toBuffer().copy(clBuf, 105); clVa.toBuffer().copy(clBuf, 137); clVb.toBuffer().copy(clBuf, 169);
    clBuf[233] = 6; clBuf[234] = 6; clBuf.writeBigUInt64LE(100_000_000_000n, 237);
    const s1 = 1n << 64n; clBuf.writeBigUInt64LE(s1 & ((1n << 64n) - 1n), 253); clBuf.writeBigUInt64LE(s1 >> 64n, 261);
    setAcc(svm, clPk, "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK", clBuf);
    setAcc(svm, clVa, SPL_TOKEN, makeVault(m, 100_000_000_000n));
    setAcc(svm, clVb, SPL_TOKEN, makeVault(usdcM, 100_000_000_000n));
    const cfgBuf = Buffer.alloc(117); cfgBuf.writeUInt32LE(2500, 47);
    setAcc(svm, clCfg, "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK", cfgBuf);
    const p2 = { dex: 2, pPk: clPk, va: clVa, vb: clVb, bm: m, qm: usdcM, aux: clCfg };
    const { feedPk } = initFeed([p0, p1, p2], [m, usdcM]);
    const rFakeAux = crank(feedPk, [p0, p1, { ...p2, aux: dummyPk }], 1000n, 1_700_000_000n);
    const rFakeVault = crank(feedPk, [p0, { ...p1, va: dummyPk }, p2], 1010n, 1_700_000_004n);
    const rFakePool = crank(feedPk, [{ ...p0, pPk: dummyPk }, p1, p2], 1020n, 1_700_000_008n);
    record(
      "NEW-03 (caller forgery fake-kill griefing on 3-pool Crank)",
      rFakeAux instanceof FailedTransactionMetadata && errCode(rFakeAux) === 1412 &&
      rFakeVault instanceof FailedTransactionMetadata && errCode(rFakeVault) === 1407 &&
      rFakePool instanceof FailedTransactionMetadata && errCode(rFakePool) === 1405,
      `fakeAux=${rFakeAux instanceof FailedTransactionMetadata ? errCode(rFakeAux) : "OK"}, fakeVault=${rFakeVault instanceof FailedTransactionMetadata ? errCode(rFakeVault) : "OK"}, fakePool=${rFakePool instanceof FailedTransactionMetadata ? errCode(rFakePool) : "OK"}`
    );
  }

  // NEW-04: Raydium CLMM bitmap spoof (passing empty account for initialized tick array on real pyth) & empty account on Orca
  {
    const rPyth = DEEP.pyth;
    const prog = "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK";
    const pd = inflateSync(Buffer.from(rPyth.account, "base64"));
    const aPk = new PublicKey(pd.subarray(73, 105)), bPk = new PublicKey(pd.subarray(105, 137));
    const vaPk = new PublicKey(pd.subarray(137, 169)), vbPk = new PublicKey(pd.subarray(169, 201));
    const cfgPk = new PublicKey(pd.subarray(9, 41));
    setAcc(svm, rPyth.pool, prog, pd);
    setAcc(svm, vaPk, SPL_TOKEN, makeVault(aPk, BigInt(rPyth.vaults[0])));
    setAcc(svm, vbPk, SPL_TOKEN, makeVault(bPk, BigInt(rPyth.vaults[1])));
    const cfgBuf = Buffer.alloc(117); cfgBuf.writeUInt32LE(2500, 47);
    setAcc(svm, cfgPk, prog, cfgBuf);
    setAcc(svm, bPk, SPL_TOKEN, makeMint(pd[234]!));
    const tas: { pk: PublicKey; st: number }[] = [];
    for (const [k, v] of Object.entries(rPyth.ticks) as [string, string | null][]) {
      if (!v) continue;
      const tb = inflateSync(Buffer.from(v, "base64"));
      setAcc(svm, k, prog, tb);
      tas.push({ pk: new PublicKey(k), st: tb.readInt32LE(40) });
    }
    tas.sort((x, y) => x.st - y.st);
    const pObj = { dex: 2, pPk: new PublicKey(rPyth.pool), va: vaPk, vb: vbPk, bm: bPk, qm: aPk, bDec: pd[234]!, qDec: pd[233]!, qSol: true, aux: cfgPk };
    const { feedPk } = initFeed([pObj], [bPk, aPk], { usesSol: true });
    // Try replacing initialized array 1 (bitmap bit == 1!) with empty SystemProgram account
    const rSpoof = walk(feedPk, 0, pObj, [tas[0]!.pk, dummyPk], 2000n, 1_700_000_000n);
    // Also test Orca Whirlpool rejects empty account unconditionally
    const m2 = Keypair.generate().publicKey; setAcc(svm, m2, SPL_TOKEN, makeMint(6));
    const w = mkWhirl(m2, usdcM, 1.0, 100_000);
    const { feedPk: fW } = initFeed([w], [m2, usdcM]);
    const rOrcaEmpty = walk(fW, 0, w, [dummyPk], 2001n, 1_700_000_001n);
    record(
      "NEW-04 (Raydium CLMM bitmap spoof on pyth + Orca empty TA rejection)",
      rSpoof instanceof FailedTransactionMetadata && errCode(rSpoof) === 1410 &&
      rOrcaEmpty instanceof FailedTransactionMetadata && errCode(rOrcaEmpty) === 1410,
      `pythBitmapSpoof=${rSpoof instanceof FailedTransactionMetadata ? errCode(rSpoof) : "OK"}, orcaEmpty=${rOrcaEmpty instanceof FailedTransactionMetadata ? errCode(rOrcaEmpty) : "OK"}`
    );
  }

  // NEW-05: Corrupted Raydium tick slot index inside valid tick array (out-of-order tick injection)
  {
    const rCash = DEEP.cashcat;
    const prog = "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK";
    const pd = inflateSync(Buffer.from(rCash.account, "base64"));
    const aPk = new PublicKey(pd.subarray(73, 105)), bPk = new PublicKey(pd.subarray(105, 137));
    const vaPk = new PublicKey(pd.subarray(137, 169)), vbPk = new PublicKey(pd.subarray(169, 201));
    const cfgPk = new PublicKey(pd.subarray(9, 41));
    setAcc(svm, rCash.pool, prog, pd);
    setAcc(svm, vaPk, SPL_TOKEN, makeVault(aPk, BigInt(rCash.vaults[0])));
    setAcc(svm, vbPk, SPL_TOKEN, makeVault(bPk, BigInt(rCash.vaults[1])));
    const cfgBuf = Buffer.alloc(117); cfgBuf.writeUInt32LE(2500, 47); setAcc(svm, cfgPk, prog, cfgBuf);
    setAcc(svm, aPk, SPL_TOKEN, makeMint(pd[233]!));
    const [taKey, taVal] = Object.entries(rCash.ticks)[0] as [string, string];
    const tb = inflateSync(Buffer.from(taVal, "base64"));
    // Corrupt slot 0's tick index (offset 44) to a fake tick while gross != 0
    tb.writeInt32LE(-76000, 44); tb.writeBigUInt64LE(1000n, 44 + 20);
    setAcc(svm, taKey, prog, tb);
    const pObj = { dex: 2, pPk: new PublicKey(rCash.pool), va: vaPk, vb: vbPk, bm: aPk, qm: bPk, bDec: pd[233]!, qDec: pd[234]!, qSol: bPk.equals(solMintA), aux: cfgPk };
    const { feedPk } = initFeed([pObj], [aPk, bPk], { usesSol: bPk.equals(solMintA) });
    const rCorr = walk(feedPk, 0, pObj, [new PublicKey(taKey)], 2100n, 1_700_000_000n);
    record(
      "NEW-05 (corrupted Raydium tick index inside valid tick array)",
      rCorr instanceof FailedTransactionMetadata && errCode(rCorr) === 1410,
      `corruptedTick=${rCorr instanceof FailedTransactionMetadata ? errCode(rCorr) : "OK"}`
    );
  }

  // NEW-06: Stale walkedDepth TTL expiry (>9000 slots) & instant spot drain clamping
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const w = mkWhirl(m, usdcM, 1.0, 200_000);
    const { feedPk } = initFeed([w], [m, usdcM]);
    walk(feedPk, 0, w, [w.ta], 3000n, 1_700_000_000n);
    crank(feedPk, [w], 3010n, 1_700_000_004n);
    const stFresh = readFeed(svm, feedPk);
    // Drain vault while walkedSlot is STILL fresh -> must drop IMMEDIATELY to min(spot, walked) = $20!
    setAcc(svm, w.va, SPL_TOKEN, makeVault(m, 10_000_000n));
    crank(feedPk, [w], 3020n, 1_700_000_008n);
    const stDrained = readFeed(svm, feedPk);
    // Restore vault, jump > 9000 slots without calling UpdateDepth -> walkedDepth MUST expire to $0!
    setAcc(svm, w.va, SPL_TOKEN, makeVault(m, 100_000_000_000n));
    crank(feedPk, [w], 12_050n, 1_700_003_620n);
    const stExpired = readFeed(svm, feedPk);
    record(
      "NEW-06 (instant spot-drain clamp + 9000-slot walkedDepth TTL expiry)",
      stFresh.countedDepth === 200_000n && stDrained.countedDepth === 20n && stExpired.countedDepth === 0n,
      `fresh=$${stFresh.countedDepth}, spotDrained=$${stDrained.countedDepth}, expiredTTL=$${stExpired.countedDepth}`
    );
  }

  // NEW-07: Dead/reviving pool depth smuggling via UpdateDepth on 3-pool feed
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p0 = mkAmm(m, usdcM, 1.0, 100_000);
    const p1 = mkWhirl(m, usdcM, 1.0, 10_000_000);
    const p2 = mkAmm(m, usdcM, 1.0, 100_000);
    const { feedPk } = initFeed([p0, p1, p2], [m, usdcM]);
    // Kill p1 (0 liq), crank so liveMask = 5 (p0 & p2 alive -> countedDepth = $100k + $100k + $0 - $100k = $100k)
    const d1Dead = Buffer.from(p1.d); d1Dead.fill(0, 49, 65);
    setAcc(svm, p1.pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", d1Dead);
    crank(feedPk, [p0, p1, p2], 4000n, 1_700_000_000n);
    const stBefore = readFeed(svm, feedPk);
    // Restore p1 ($10M) and call UpdateDepth on p1 BEFORE p1 finishes 300-slot revival!
    setAcc(svm, p1.pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", p1.d);
    walk(feedPk, 1, p1, [p1.ta], 4005n, 1_700_000_002n);
    const stAfter = readFeed(svm, feedPk);
    record(
      "NEW-07 (dead/reviving pool depth smuggling via UpdateDepth)",
      stBefore.countedDepth === 100_000n && stAfter.countedDepth === 100_000n && stAfter.walkedDepth[1] === 10_000_000n,
      `countedBefore=$${stBefore.countedDepth}, countedAfterWalkOfDeadPool=$${stAfter.countedDepth} (walkedDepth[1]=$${stAfter.walkedDepth[1]} saved without inflating live countedDepth)`
    );
  }

  // NEW-08: Relative depth revival floor (minHourDepth/4 = $500k on $2M feed) + probation dip reset on hit 9
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p0 = mkAmm(m, usdcM, 1.0, 2_000_000);
    const p1 = mkAmm(m, usdcM, 1.0, 2_000_000);
    const p2 = mkAmm(m, usdcM, 1.0, 2_000_000);
    const { feedPk } = initFeed([p0, p1, p2], [m, usdcM]);
    crank(feedPk, [p0, p1, p2], 5000n, 1_700_000_000n); // minHourDepth = $4M -> relFloor = $1M
    // Kill p1
    setAcc(svm, p1.va, SPL_TOKEN, makeVault(m, 0n));
    crank(feedPk, [p0, p1, p2], 5010n, 1_700_000_004n); // now minHourDepth = $2M -> relFloor = $500k
    // Try reviving p1 with $200k (> $10k absolute floor, < $500k relative floor!) for 12 cranks over 360 slots
    setAcc(svm, p1.va, SPL_TOKEN, makeVault(m, 100_000_000_000n));
    setAcc(svm, p1.vb, SPL_TOKEN, makeVault(usdcM, 100_000_000_000n));
    for (let k = 0; k < 12; k++) {
      crank(feedPk, [p0, p1, p2], 5020n + BigInt(k * 35), 1_700_000_008n + BigInt(k * 14));
    }
    const stSubRel = readFeed(svm, feedPk);
    // Now give $600k (>= $500k), run 9 cranks over 315 slots, then DIP to $1k on crank 10, then $600k on crank 11 -> must RESET hits to 1!
    setAcc(svm, p1.va, SPL_TOKEN, makeVault(m, 300_000_000_000n));
    setAcc(svm, p1.vb, SPL_TOKEN, makeVault(usdcM, 300_000_000_000n));
    for (let k = 0; k < 9; k++) {
      crank(feedPk, [p0, p1, p2], 5500n + BigInt(k * 35), 1_700_000_200n + BigInt(k * 14));
    }
    setAcc(svm, p1.va, SPL_TOKEN, makeVault(m, 500_000_000n)); // dip BOTH sides to $1k total depth!
    setAcc(svm, p1.vb, SPL_TOKEN, makeVault(usdcM, 500_000_000n));
    crank(feedPk, [p0, p1, p2], 5850n, 1_700_000_340n);
    setAcc(svm, p1.va, SPL_TOKEN, makeVault(m, 300_000_000_000n)); // restore $600k
    setAcc(svm, p1.vb, SPL_TOKEN, makeVault(usdcM, 300_000_000_000n));
    crank(feedPk, [p0, p1, p2], 5860n, 1_700_000_344n);
    const stDipReset = readFeed(svm, feedPk);
    record(
      "NEW-08 (relative revival depth floor + hit-9 dip resets probation)",
      stSubRel.liveMask === 5 && stDipReset.liveMask === 5 && stDipReset.reviveHits[1] === 1n,
      `subRel($200k<$500k)Mask=${stSubRel.liveMask}, postDipMask=${stDipReset.liveMask}, postDipHits=${stDipReset.reviveHits[1]}`
    );
  }

  // NEW-09: Dual-tail outliers (+500% AND -90% in same 7-sample window -> 0 bp!) vs 2 same-side outliers (exact boundary!)
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p0 = mkAmm(m, usdcM, 1.0, 200_000);
    const { feedPk } = initFeed([p0], [m, usdcM], { minSamp: 7, minSpan: 40 });
    for (let i = 0; i < 7; i++) crank(feedPk, [p0], 6000n + BigInt(i * 10), 1_700_000_000n + BigInt(i * 4));
    // Inject +500% spike at 6070 AND -90% crash at 6080 -> both trimmed -> conf STILL 0!
    setAcc(svm, p0.vb, SPL_TOKEN, makeVault(usdcM, 600_000_000_000n)); // $6.00
    crank(feedPk, [p0], 6070n, 1_700_000_028n);
    setAcc(svm, p0.vb, SPL_TOKEN, makeVault(usdcM, 10_000_000_000n)); // $0.10
    crank(feedPk, [p0], 6080n, 1_700_000_032n);
    const stDual = readFeed(svm, feedPk);
    // Now inject a SECOND +5% spike (same side as $6.00) -> trimmed hi becomes $1.05 -> conf = 250 bp (exact 2-outlier boundary!)
    setAcc(svm, p0.vb, SPL_TOKEN, makeVault(usdcM, 105_000_000_000n)); // $1.05
    crank(feedPk, [p0], 6090n, 1_700_000_036n);
    const stTwoSame = readFeed(svm, feedPk);
    const twoBps = Number((stTwoSame.conf * 10_000n) / stTwoSame.rawPrice);
    record(
      "NEW-09 (dual-tail +500%/-90% trimmed to 0 bp; exact 2-same-side-outlier boundary measured)",
      stDual.conf === 0n && twoBps === 250,
      `dualTailConf=${stDual.conf} (0 bp!), 2-same-side-outliers conf=${twoBps} bp (doubles attacker DoS cost vs v1; residual bound documented)`
    );
  }

  // NEW-10: Same-second double-ramp & clock rollback (nowTs < rampTs) on UpdateDepth
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const w = mkWhirl(m, usdcM, 1.0, 1_000_000);
    const { feedPk } = initFeed([w], [m, usdcM]);
    setAcc(svm, w.va, SPL_TOKEN, makeVault(m, 1n));
    walk(feedPk, 0, w, [w.ta], 7000n, 1_700_000_000n);
    setAcc(svm, w.va, SPL_TOKEN, makeVault(m, 500_000_000_000n));
    walk(feedPk, 0, w, [w.ta], 16_000n, 1_700_003_600n); // jumps 1h -> ramps to $100,000
    const s1 = readFeed(svm, feedPk);
    // Call again at SAME timestamp AND earlier timestamp (rollback) -> must NOT double-ramp or underflow!
    walk(feedPk, 0, w, [w.ta], 16_001n, 1_700_003_600n);
    const s2 = readFeed(svm, feedPk);
    walk(feedPk, 0, w, [w.ta], 16_002n, 1_700_003_500n);
    const s3 = readFeed(svm, feedPk);
    record(
      "NEW-10 (same-second double-ramp & clock rollback safety)",
      s1.minHourDepth === 100_000n && s2.minHourDepth === 100_000n && s3.minHourDepth === 100_000n,
      `after1h=$${s1.minHourDepth}, sameSec=$${s2.minHourDepth}, rollback=$${s3.minHourDepth}`
    );
  }

  // NEW-11: Dead 0-bp pool MUST NOT poison minFee of remaining 2 healthy 25-bp pools
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p0 = mkAmm(m, usdcM, 1.0, 500_000, 25);
    const p1 = mkAmm(m, usdcM, 1.0, 500_000, 25);
    const p2 = mkAmm(m, usdcM, 1.0, 500_000, 0); // 0 bp live pool!
    const { feedPk } = initFeed([p0, p1, p2], [m, usdcM], { minSamp: 7 });
    crank(feedPk, [p0, p1, p2], 8000n, 1_700_000_000n);
    const stAll = readFeed(svm, feedPk); // live 0bp pool -> cap = $0!
    // Now p2 dies (closed) -> only p0 & p1 (25bp each) live -> cap recovers cleanly based on 25bp!
    setAcc(svm, p2.pPk, SYSTEM_PROG, Buffer.alloc(0), 0n);
    crank(feedPk, [p0, p1, p2], 8010n, 1_700_000_004n);
    const stDead0 = readFeed(svm, feedPk);
    record(
      "NEW-11 (live 0bp pool zeroes cap, dead 0bp pool does not poison healthy 25bp pools)",
      stAll.capUsd === 0n && stDead0.capUsd === 200_000_000n,
      `live0bpCap=$${Number(stAll.capUsd) / 1e6}, dead0bpCap=$${Number(stDead0.capUsd) / 1e6} (want $0 / $200)`
    );
  }

  // NEW-12: Compiled v2 capUsd vs BOTH 90% LP Strategies (Strategy 1: keep LP + double-swing; Strategy 2: withdraw 90% LP + push 10% + close + 0.1x short) across minSamples={3,5,7}
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    let allSafe = true;
    const summary: string[] = [];
    for (const ms of [3, 5, 7]) {
      const kNeed = (ms + 1) / 2;
      const p = mkAmm(m, usdcM, 1.0, 2_000_000, 25);
      const { feedPk } = initFeed([p], [m, usdcM], { minSamp: ms, minSpan: 20 });
      crank(feedPk, [p], 9000n, 1_700_000_000n);
      const cap = Number(readFeed(svm, feedPk).capUsd) / 1e6;
      const D = 2_000_000, delta = 0.10, fGross = 0.0025;
      // Strategy 1 (worst-case Raydium AMM v4 p=12%, 0% perp fee, $0 Jito tips)
      const cost1 = kNeed * (0.208 * fGross) * (D / 2) * (delta / Math.sqrt(1 + delta));
      const gain1 = cap * (delta + delta / (1 + delta));
      // Strategy 2 (withdraw 90% LP, push remaining 10% at full gross fee, close 1x + open 0.1x short, 0% perp fee, $0 tips)
      const cost2 = kNeed * fGross * (0.10 * D / 2) * (delta / Math.sqrt(1 + delta));
      const gain2 = cap * (delta + 0.10 * delta / (1 + delta));
      if (!(cost1 > gain1 && cost2 > gain2)) allSafe = false;
      summary.push(`ms=${ms}(K=${kNeed},cap=$${cap}): S1=${cost1.toFixed(1)}>${gain1.toFixed(1)}, S2=${cost2.toFixed(1)}>${gain2.toFixed(1)}`);
    }
    record("NEW-12 (compiled v2 cap beats BOTH 90%-LP strategies at 0% perp fee & $0 tips)", allSafe, summary.join(" | "));
  }

  // NEW-13: Corrupted / frozen / Token-2022-fee SolPool fails closed (POErr 1409)
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const p = { ...mkAmm(m, solMintA, 1.0, 100_000), qDec: 9, qSol: true };
    const { feedPk } = initFeed([p], [m, solMintA], { usesSol: true });
    // Freeze solVa -> must revert POErr 1409
    setAcc(svm, solVaPk, SPL_TOKEN, makeVault(solMintA, 1_000_000_000_000n, true));
    const rFrz = crank(feedPk, [p], 10_000n, 1_700_000_000n);
    // Token-2022 TransferFeeAmount on solVa -> must revert POErr 1409
    setAcc(svm, solVaPk, TOKEN_2022, makeVault(solMintA, 1_000_000_000_000n, false, { ty: 2, payload: Buffer.alloc(8) }));
    const rT22 = crank(feedPk, [p], 10_010n, 1_700_000_004n);
    // Restore solVa
    setAcc(svm, solVaPk, SPL_TOKEN, makeVault(solMintA, 1_000_000_000_000n));
    record(
      "NEW-13 (frozen / Token-2022-fee SolPool fails closed)",
      rFrz instanceof FailedTransactionMetadata && errCode(rFrz) === 1409 &&
      rT22 instanceof FailedTransactionMetadata && errCode(rT22) === 1409,
      `frozenSol=${rFrz instanceof FailedTransactionMetadata ? errCode(rFrz) : "OK"}, t22Sol=${rT22 instanceof FailedTransactionMetadata ? errCode(rT22) : "OK"}`
    );
  }

  // NEW-14: Zero-crossing curTick=0 with multi-LP signed i128 prefix dipping negative (-200B) then positive (+300B)
  {
    const m = Keypair.generate().publicKey; setAcc(svm, m, SPL_TOKEN, makeMint(6));
    const w = mkWhirl(m, usdcM, 1.0, 200_000); // curL = 100B, curTick = 0
    // Place 4 ticks in [-2232, 0]:
    //   tick -1920 (idx 10): net = -200B (pref = -200B, minPref = -200B)
    //   tick -1280 (idx 20): net = +500B (pref = +300B)
    //   tick  -640 (idx 30): net = -280B (pref = +20B)
    //   tick     0 (idx 40): net =   +0B
    // True descending walk from curTick=0 (L=100B):
    //   (-640, 0]:     100B
    //   (-1280, -640]: 100B - (-280B) = 380B
    //   (-1920,-1280]: 380B - (+500B) = -120B (impossible in real pool, clamped to 0!)
    // Let's use a REAL valid LP configuration where L >= 0 everywhere:
    //   Active LP1 [-2560, +2560] L=40B; Active LP2 [-1280, +1280] L=60B (curL=100B)
    //   Out-of-range LP3 [-1920, -640] L=150B
    //   Ticks in [-2232, 0]:
    //     -1920 (idx 10): +150B
    //     -1280 (idx 20): +60B
    //      -640 (idx 30): -150B
    //   True descending L:
    //     [-640, 0]: 100B; [-1280,-640]: 250B; [-1920,-1280]: 190B; [-2232,-1920]: 40B!
    //   True minL = 40B -> depth = $80,000!
    //   Check prefix math: P0=0, P1=+150, P2=+210, P3=+60 -> minPref=0, drop=60-0=60 -> dnMin = 100-60 = 40B ($80k)!!
    //   Also add LP4 [-1600, -1408] with negative net first? No, every real LP has +L at lower, -L at upper,
    //   EXCEPT an LP whose lower tick is BELOW -2232 (outside band) and upper tick is at -1920!
    //   Add LP4 [-3200, -1920] with L=200B -> tick -1920 gets -200B (so net(-1920) = +150 - 200 = -50B!):
    //     P0=0, P1=-50B (NEGATIVE!), P2=+10B, P3=-140B -> minPref=-140B, pref=-140B, drop=0 -> dnMin=100B!
    //     Check true descending L with LP4 [-3200,-1920] L=200B:
    //       [-640,0]: 100B; [-1280,-640]: 250B; [-1920,-1280]: 190B; [-2232,-1920]: 190 - (-50) = 240B -> true min = 100B ($200k)!
    //   Now make LP2 upper at +1280, lower at -1280 (L=60B) and LP4 [-3200,-1920] L=30B (so net(-1920) = +150-30 = +120, wait: make LP4 L=180B so net(-1920) = -30B):
    //     Ticks: -1920: -30B, -1280: +60B, -640: -150B? Wait: LP3=[-1920,-640] L=150B, LP4=[-3200,-1920] L=180B, LP2=[-1280,+1280] L=60B, LP1=[-2560,+2560] L=40B:
    //     True L: [-640,0]=100, [-1280,-640]=250, [-1920,-1280]=190, [-2232,-1920]=220 -> min=100B!
    //   Better: LP1=[-2560,+2560] L=40B, LP2=[-640,+1280] L=60B (curL=100B), LP3=[-1920,-1280] L=200B, LP4=[-3200,-1920] L=150B:
    //     Ticks in [-2232,0]:
    //       -1920 (idx 10): +200 - 150 = +50B
    //       -1280 (idx 20): -200B (pref = -150B! NEGATIVE!)
    //        -640 (idx 30): +60B  (pref = -90B!)
    //     True descending L:
    //       [-640, 0]: 100B
    //       [-1280, -640]: 100 - 60 = 40B  <-- TRUE MIN = 40B ($80,000)!
    //       [-1920, -1280]: 40 - (-200) = 240B
    //       [-2232, -1920]: 240 - 50 = 190B
    //     Check our formula: P0=0, P1=+50, P2=-150 (minPref=-150!), P3=-90 -> drop = -90 - (-150) = +60 -> dnMin = 100 - 60 = 40B ($80,000)!!
    // True crossing-zero test: set curTick = 0 across TWO contiguous valid Whirlpool arrays [-5632, 0) and [0, +5632)!
    const progW = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
    const dZero = Buffer.from(w.d); dZero.writeInt32LE(0, 81);
    setAcc(svm, w.pPk, progW, dZero);
    const setTick = (tb: Buffer, idx: number, net: bigint) => {
      const o = 12 + idx * 113; tb[o] = 1;
      const u128 = net < 0n ? (1n << 128n) + net : net;
      tb.writeBigUInt64LE(u128 & ((1n << 64n) - 1n), o + 1); tb.writeBigUInt64LE(u128 >> 64n, o + 9);
    };
    const taNeg = Keypair.generate().publicKey;
    const tbNeg = Buffer.alloc(9_988);
    tbNeg.writeBigUInt64LE(0xbb42076ebebd6145n, 0); tbNeg.writeInt32LE(-5632, 8); w.pPk.toBuffer().copy(tbNeg, 9956);
    setTick(tbNeg, 58, 50_000_000_000n);   // -5632 + 58*64 = -1920: +50B
    setTick(tbNeg, 68, -200_000_000_000n); // -5632 + 68*64 = -1280: -200B (pref dips NEGATIVE -150B!)
    setTick(tbNeg, 78, 60_000_000_000n);   // -5632 + 78*64 =  -640: +60B  (pref = -90B)
    setAcc(svm, taNeg, progW, tbNeg);
    const { feedPk } = initFeed([w], [m, usdcM]);
    const rWalk = walk(feedPk, 0, w, [taNeg, w.ta], 11_000n, 1_700_000_000n);
    if (rWalk instanceof FailedTransactionMetadata) throw new Error("NEW-14 walk failed: " + rWalk.toString());
    const st = readFeed(svm, feedPk);
    record(
      "NEW-14 (signed i128 negative-prefix downward walk across curTick=0)",
      st.walkedDepth[0] === 80_000n,
      `walkedDepth=$${st.walkedDepth[0]} (exact reference=$80,000 with pref dipping to -150B!)`
    );
  }

  console.log(`\nSelf-Attack Summary: ${blocked}/14 BLOCKED/EXACT, ${findings} unexpected findings.`);
  if (findings > 0) process.exit(1);

  // Bonus: Measure v2 trimmed conf impact on #114 Monte Carlo (Wild volatility wideConf rate!)
  console.log("\n=== v2 TRIMMED CONF VS v1 UNTRIMMED CONF ON #114 MONTE CARLO (18,000 SLOTS) ===");
  function mulberry32(seed: number) {
    let a = seed >>> 0;
    return () => { a |= 0; a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  }
  const rng = mulberry32(1228);
  const randn = () => Math.sqrt(-2 * Math.log(Math.max(1e-12, rng()))) * Math.cos(2 * Math.PI * rng());
  for (const sc of [
    { name: "Calm (0.5%/min)", sig: 0.005, jp: 0, js: 0 },
    { name: "Active (2%/min)", sig: 0.02, jp: 0, js: 0 },
    { name: "Wild (5%/min + 8% jumps)", sig: 0.05, jp: 0.5, js: 0.08 },
  ]) {
    const px = new Float64Array(18_000); px[0] = 1.0;
    for (let s = 1; s < 18_000; s++) {
      let r = (sc.sig / Math.sqrt(150)) * randn();
      if (rng() < sc.jp / 150) r += sc.js * (rng() < 0.5 ? 1 : -1);
      px[s] = Math.max(0.01, px[s - 1]! * Math.exp(r));
    }
    const ring: number[] = [];
    let tot = 0, v1Wide = 0, v2Wide = 0, v2Wide350 = 0;
    for (let s = 0; s < 17_998; s++) {
      if (s % 10 === 0) { ring.push(px[s]!); if (ring.length > 7) ring.shift(); }
      if (s >= 100 && ring.length === 7) {
        tot++;
        const sorted = [...ring].sort((a, b) => a - b);
        const raw = sorted[3]!;
        const c1 = ((sorted[6]! - sorted[0]!) / 2 / raw) * 10_000;
        const c2 = ((sorted[5]! - sorted[1]!) / 2 / raw) * 10_000;
        if (c1 > 200) v1Wide++;
        if (c2 > 200) v2Wide++;
        if (c2 > 350) v2Wide350++;
      }
    }
    console.log(`  ${sc.name.padEnd(26)} | v1 wideConf(>200bp)=${((v1Wide / tot) * 100).toFixed(1)}% | v2 trimmed(>200bp)=${((v2Wide / tot) * 100).toFixed(1)}% | v2 trimmed(>350bp)=${((v2Wide350 / tot) * 100).toFixed(1)}%`);
  }
}

main();
