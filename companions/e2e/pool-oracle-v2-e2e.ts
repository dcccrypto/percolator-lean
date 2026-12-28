/**
 * PoolOracle v2 Red-Before / Green-After Verification Suite + 637-Pool Mainnet Parity & CU Benchmarks.
 *
 * Usage:
 *   tsx e2e/pool-oracle-v2-e2e.ts            # runs against v2 ELF (build/percolator_pool_oracle.so) -> ALL GREEN
 *   tsx e2e/pool-oracle-v2-e2e.ts --v1       # runs repair checks against v1 ELF (build/percolator_pool_oracle_v1.so) -> ALL RED
 */
import * as fs from "node:fs";
import * as path from "node:path";
import { gunzipSync, inflateSync } from "node:zlib";
import {
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
  ComputeBudgetProgram,
} from "@solana/web3.js";
import { LiteSVM, FailedTransactionMetadata, TransactionMetadata, Clock, FeatureSet } from "litesvm";

const IS_V1 = process.argv.includes("--v1");
const HERE = typeof __dirname !== "undefined" ? __dirname : path.resolve(process.cwd(), "e2e");
const ELF_PATH = path.resolve(HERE, IS_V1 ? "../build/percolator_pool_oracle_v1.so" : "../build/percolator_pool_oracle.so");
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

function parseLog64(logs: string[]) {
  const out: { evt: bigint; a: bigint; b: bigint; c: bigint; d: bigint }[] = [];
  for (const l of logs) {
    const m = l.match(/Program log: (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)/i);
    if (m) out.push({ evt: BigInt(m[1]!), a: BigInt(m[2]!), b: BigInt(m[3]!), c: BigInt(m[4]!), d: BigInt(m[5]!) });
  }
  return out;
}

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

function makeMint(decimals: number, ext?: { ty: number; payload: Buffer }): Buffer {
  if (!ext) {
    const b = Buffer.alloc(82);
    b[44] = decimals;
    b[45] = 1; // is_initialized
    return b;
  }
  const b = Buffer.alloc(166 + 4 + ext.payload.length);
  b[44] = decimals;
  b[45] = 1;
  b[165] = 1; // AccountType::Mint
  b.writeUInt16LE(ext.ty, 166);
  b.writeUInt16LE(ext.payload.length, 168);
  ext.payload.copy(b, 170);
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
  b[165] = 2; // AccountType::Account
  b.writeUInt16LE(ext.ty, 166);
  b.writeUInt16LE(ext.payload.length, 168);
  ext.payload.copy(b, 170);
  return b;
}

function hasDisallowedVaultTlv(owner: string, buf: Buffer): boolean {
  if (owner !== TOKEN_2022.toBase58() || buf.length <= 165) return false;
  if (buf.length < 166 || buf[165] !== 2) return true;
  let o = 166;
  while (o + 4 <= buf.length) {
    const t = buf.readUInt16LE(o);
    const l = buf.readUInt16LE(o + 2);
    if (t === 0) break;
    if ([2, 5, 13, 15, 17, 27].includes(t) || t >= 29) return true;
    if (o + 4 + l > buf.length) return true;
    o += 4 + l;
  }
  return false;
}

function buildInitFeedData(opts: {
  numPools: number;
  unitExpNeg: number;
  usesSolQuote: boolean;
  maxSpreadBps: number;
  minSampleGap: number;
  minSpanSlots: number;
  maxWindowSlots: number;
  minSamples: number;
  solPool?: { pool: PublicKey; va: PublicKey; vb: PublicKey; dex: number; first: boolean };
  pools: { pool: PublicKey; baseMint: PublicKey; quoteMint: PublicKey; dex: number; baseDec: number; quoteDec: number; quoteIsSol: boolean; feeBp?: number }[];
}): Buffer {
  const buf = Buffer.alloc(120 + opts.pools.length * 112);
  buf[0] = 0;
  buf[1] = opts.numPools;
  buf[2] = opts.unitExpNeg;
  buf[3] = opts.usesSolQuote ? 1 : 0;
  buf.writeUInt16LE(opts.maxSpreadBps, 4);
  buf.writeUInt16LE(opts.minSampleGap, 6);
  buf.writeUInt16LE(opts.minSpanSlots, 8);
  buf.writeUInt16LE(opts.maxWindowSlots, 10);
  buf[12] = opts.minSamples;
  if (opts.solPool) {
    opts.solPool.pool.toBuffer().copy(buf, 16);
    opts.solPool.va.toBuffer().copy(buf, 48);
    opts.solPool.vb.toBuffer().copy(buf, 80);
    buf[112] = opts.solPool.dex;
    buf[113] = opts.solPool.first ? 1 : 0;
    buf[114] = 9;
    buf[115] = 6;
  }
  opts.pools.forEach((p, idx) => {
    const o = 120 + idx * 112;
    p.pool.toBuffer().copy(buf, o + 0);
    p.baseMint.toBuffer().copy(buf, o + 32);
    p.quoteMint.toBuffer().copy(buf, o + 64);
    buf[o + 96] = p.dex;
    buf[o + 97] = p.baseDec;
    buf[o + 98] = p.quoteDec;
    buf[o + 99] = p.quoteIsSol ? 1 : 0;
    buf.writeUInt16LE(p.feeBp ?? 25, o + 100);
  });
  return buf;
}

function readFeed(svm: LiteSVM, pk: PublicKey) {
  const a: any = svm.getAccount(pk.toBase58() as any)!;
  const d = Buffer.from(a.data);
  return {
    version: d[4]!,
    rawPrice: d.readBigUInt64LE(8),
    conf: d.readBigUInt64LE(16),
    publishSlot: d.readBigUInt64LE(24),
    liveMask: d[47]!,
    lastSampleSlot: d.readBigUInt64LE(48),
    limPrice: d.readBigUInt64LE(512),
    limSlot: d.readBigUInt64LE(520),
    capUsd: d.readBigUInt64LE(528),
    aggTime: d.readBigUInt64LE(536),
    countedDepth: d.readBigUInt64LE(544),
    minHourDepth: d.readBigUInt64LE(552),
    depthRampTs: d.readBigUInt64LE(808),
    sampleCount: d.readBigUInt64LE(816),
    lastPoolPx: [d.readBigUInt64LE(824), d.readBigUInt64LE(832), d.readBigUInt64LE(840)],
    lastPoolDepth: [d.readBigUInt64LE(856), d.readBigUInt64LE(864), d.readBigUInt64LE(872)],
    poolFeeBp: [d.readBigUInt64LE(880), d.readBigUInt64LE(888), d.readBigUInt64LE(896)],
    walkedDepth: [d.readBigUInt64LE(904), d.readBigUInt64LE(912), d.readBigUInt64LE(920)],
    walkedSlot: [d.readBigUInt64LE(928), d.readBigUInt64LE(936), d.readBigUInt64LE(944)],
    reviveHits: [d.readBigUInt64LE(952), d.readBigUInt64LE(960), d.readBigUInt64LE(968)],
  };
}

function makeSyntheticPools(
  svm: LiteSVM,
  baseMint: PublicKey,
  quoteMint: PublicKey,
  prices: [number, number, number],
  depths: [number, number, number]
) {
  const p0Pk = Keypair.generate().publicKey, va0 = Keypair.generate().publicKey, vb0 = Keypair.generate().publicKey;
  const d0 = Buffer.alloc(752);
  d0.writeBigUInt64LE(6n, 0); d0.writeBigUInt64LE(6n, 32); d0.writeBigUInt64LE(6n, 40);
  d0.writeBigUInt64LE(25n, 176); d0.writeBigUInt64LE(10_000n, 184);
  va0.toBuffer().copy(d0, 336); vb0.toBuffer().copy(d0, 368);
  baseMint.toBuffer().copy(d0, 400); quoteMint.toBuffer().copy(d0, 432);
  setAcc(svm, p0Pk, "675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8", d0);
  setAcc(svm, va0, SPL_TOKEN, makeVault(baseMint, BigInt(Math.round((depths[0] / 2 / prices[0]) * 1e6))));
  setAcc(svm, vb0, SPL_TOKEN, makeVault(quoteMint, BigInt(Math.round((depths[0] / 2) * 1e6))));

  const p1Pk = Keypair.generate().publicKey, va1 = Keypair.generate().publicKey, vb1 = Keypair.generate().publicKey;
  const d1 = Buffer.alloc(653);
  d1.writeBigUInt64LE(0x096380e10cd1953fn, 0);
  d1.writeUInt16LE(64, 41); d1.writeUInt16LE(2500, 45);
  const sqrt1 = BigInt(Math.round(Math.sqrt(prices[1]) * 2 ** 64));
  const liq1 = BigInt(Math.round(((depths[1] / 2) * 1e6) / Math.sqrt(prices[1])));
  d1.writeBigUInt64LE(liq1 & ((1n << 64n) - 1n), 49); d1.writeBigUInt64LE(liq1 >> 64n, 57);
  d1.writeBigUInt64LE(sqrt1 & ((1n << 64n) - 1n), 65); d1.writeBigUInt64LE(sqrt1 >> 64n, 73);
  d1.writeInt32LE(2816, 81); // inside single valid array [0, 5632) with +-2232 = [584, 5048]
  baseMint.toBuffer().copy(d1, 101); va1.toBuffer().copy(d1, 133);
  quoteMint.toBuffer().copy(d1, 181); vb1.toBuffer().copy(d1, 213);
  setAcc(svm, p1Pk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", d1);
  setAcc(svm, va1, SPL_TOKEN, makeVault(baseMint, BigInt(Math.round((depths[1] / 2 / prices[1]) * 1e6))));
  setAcc(svm, vb1, SPL_TOKEN, makeVault(quoteMint, BigInt(Math.round((depths[1] / 2) * 1e6))));
  // Matching valid Whirlpool tick array covering [0, +5632) (startTick = 0, multiple of 64*88=5632)
  const ta1Pk = Keypair.generate().publicKey;
  const ta1Buf = Buffer.alloc(9_988);
  ta1Buf.writeBigUInt64LE(0xbb42076ebebd6145n, 0);
  ta1Buf.writeInt32LE(0, 8);
  p1Pk.toBuffer().copy(ta1Buf, 9956);
  setAcc(svm, ta1Pk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", ta1Buf);

  const p2Pk = Keypair.generate().publicKey, va2 = Keypair.generate().publicKey, vb2 = Keypair.generate().publicKey;
  const d2 = Buffer.alloc(1112);
  d2.writeBigUInt64LE(0xbc6db111046d9af1n, 0);
  d2.writeBigUInt64LE(2_500_000n, 8);
  baseMint.toBuffer().copy(d2, 168); quoteMint.toBuffer().copy(d2, 200);
  va2.toBuffer().copy(d2, 232); vb2.toBuffer().copy(d2, 264);
  const sqrt2 = BigInt(Math.round(Math.sqrt(prices[2]) * 2 ** 64));
  const liq2 = BigInt(Math.round(((depths[2] / 2) * 1e6) / Math.sqrt(prices[2])));
  d2.writeBigUInt64LE(liq2, 368);
  d2.writeBigUInt64LE(1n, 424); d2.writeBigUInt64LE(0n, 440);
  d2.writeBigUInt64LE(sqrt2 & ((1n << 64n) - 1n), 456); d2.writeBigUInt64LE(sqrt2 >> 64n, 464);
  d2[481] = 0; d2[484] = 0;
  setAcc(svm, p2Pk, "cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG", d2);
  setAcc(svm, va2, SPL_TOKEN, makeVault(baseMint, BigInt(Math.round((depths[2] / 2 / prices[2]) * 1e6))));
  setAcc(svm, vb2, SPL_TOKEN, makeVault(quoteMint, BigInt(Math.round((depths[2] / 2) * 1e6))));

  return [
    { dex: "raydium-amm-v4", pool: p0Pk.toBase58(), vaultA: va0.toBase58(), vaultB: vb0.toBase58(), baseMint: baseMint.toBase58(), quoteMint: quoteMint.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6, buf: d0, vaPk: va0, vbPk: vb0, pPk: p0Pk },
    { dex: "orca-whirlpool", pool: p1Pk.toBase58(), vaultA: va1.toBase58(), vaultB: vb1.toBase58(), baseMint: baseMint.toBase58(), quoteMint: quoteMint.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6, buf: d1, vaPk: va1, vbPk: vb1, pPk: p1Pk, taPk: ta1Pk },
    { dex: "meteora-damm-v2", pool: p2Pk.toBase58(), vaultA: va2.toBase58(), vaultB: vb2.toBase58(), baseMint: baseMint.toBase58(), quoteMint: quoteMint.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6, buf: d2, vaPk: va2, vbPk: vb2, pPk: p2Pk },
  ];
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
  if (!loadKey(solVaPk.toBase58())) setAcc(svm, solVaPk, SPL_TOKEN, makeVault(solMintA, 1_000_000_000_000n));
  if (!loadKey(solVbPk.toBase58())) setAcc(svm, solVbPk, SPL_TOKEN, makeVault(solMintB, 100_000_000_000n));
  setAcc(svm, solMintA, SPL_TOKEN, makeMint(9));

  const ensureMint = (pk: PublicKey, dec: number) => {
    const existing: any = svm.getAccount(pk.toBase58() as any);
    if (!existing || !existing.exists) setAcc(svm, pk, SPL_TOKEN, makeMint(dec));
  };

  function createFeed(
    pools: any[],
    usesSol = false,
    opts: { maxSpread?: number; minGap?: number; minSpan?: number; maxWin?: number; minSamp?: number } = {},
    customMints?: PublicKey[]
  ) {
    const feedPk = Keypair.generate().publicKey;
    setAcc(svm, feedPk, PROG_ID, Buffer.alloc(1024));
    const initData = buildInitFeedData({
      numPools: pools.length,
      unitExpNeg: -pools[0].unitExp,
      usesSolQuote: usesSol,
      maxSpreadBps: opts.maxSpread ?? 200,
      minSampleGap: opts.minGap ?? 10,
      minSpanSlots: opts.minSpan ?? 40,
      maxWindowSlots: opts.maxWin ?? 150,
      minSamples: opts.minSamp ?? 7,
      solPool: { pool: new PublicKey(corpus.solUsdPool), va: solVaPk, vb: solVbPk, dex: 3, first: true },
      pools: pools.map((p) => ({
        pool: new PublicKey(p.pool),
        baseMint: new PublicKey(p.baseMint),
        quoteMint: new PublicKey(p.quoteMint),
        dex: DEX_CODE[p.dex]!,
        baseDec: p.baseDecimals,
        quoteDec: p.quoteDecimals,
        quoteIsSol: p.usesSolQuote,
      })),
    });
    const uniqueMints: PublicKey[] = [];
    if (customMints) {
      uniqueMints.push(...customMints);
    } else {
      const seen = new Set<string>();
      for (const p of pools) {
        for (const [m, dec] of [[p.baseMint, p.baseDecimals], [p.quoteMint, p.quoteDecimals]] as [string, number][]) {
          if (!seen.has(m)) {
            seen.add(m);
            const pk = new PublicKey(m);
            ensureMint(pk, dec);
            uniqueMints.push(pk);
          }
        }
      }
    }
    const keys = [{ pubkey: feedPk, isSigner: false, isWritable: true }];
    if (!IS_V1) {
      for (const mk of uniqueMints) keys.push({ pubkey: mk, isSigner: false, isWritable: false });
    }
    const r = sendIx(svm, payer, [new TransactionInstruction({ programId: PROG_ID, keys, data: initData })]);
    return { feedPk, res: r };
  }

  function crankFeed(feedPk: PublicKey, pools: any[], auxPks: PublicKey[], slot: bigint, ts: bigint) {
    setClock(svm, slot, ts);
    const keys = IS_V1
      ? [
          { pubkey: feedPk, isSigner: false, isWritable: true },
          { pubkey: SYSVAR_IX, isSigner: false, isWritable: false },
          { pubkey: auxPks[0]!, isSigner: false, isWritable: false },
          { pubkey: new PublicKey(corpus.solUsdPool), isSigner: false, isWritable: false },
          { pubkey: solVaPk, isSigner: false, isWritable: false },
          { pubkey: solVbPk, isSigner: false, isWritable: false },
        ]
      : [
          { pubkey: feedPk, isSigner: false, isWritable: true },
          { pubkey: SYSVAR_IX, isSigner: false, isWritable: false },
          { pubkey: new PublicKey(corpus.solUsdPool), isSigner: false, isWritable: false },
          { pubkey: solVaPk, isSigner: false, isWritable: false },
          { pubkey: solVbPk, isSigner: false, isWritable: false },
        ];
    pools.forEach((p, idx) => {
      keys.push(
        { pubkey: new PublicKey(p.pool), isSigner: false, isWritable: false },
        { pubkey: new PublicKey(p.vaultA), isSigner: false, isWritable: false },
        { pubkey: new PublicKey(p.vaultB), isSigner: false, isWritable: false }
      );
      if (!IS_V1) keys.push({ pubkey: auxPks[idx] ?? dummyPk, isSigner: false, isWritable: false });
    });
    return sendIx(svm, payer, [new TransactionInstruction({ programId: PROG_ID, keys, data: Buffer.from([1]) })]);
  }

  function updateDepth(
    feedPk: PublicKey,
    poolIdx: number,
    poolPk: PublicKey,
    vaPk: PublicKey,
    vbPk: PublicKey,
    auxPk: PublicKey,
    tas: PublicKey[],
    slot: bigint,
    ts: bigint,
    extraIx?: TransactionInstruction[]
  ) {
    setClock(svm, slot, ts);
    const keys = IS_V1
      ? [
          { pubkey: feedPk, isSigner: false, isWritable: true },
          { pubkey: poolPk, isSigner: false, isWritable: false },
          { pubkey: vaPk, isSigner: false, isWritable: false },
          { pubkey: vbPk, isSigner: false, isWritable: false },
          { pubkey: auxPk, isSigner: false, isWritable: false },
          { pubkey: new PublicKey(corpus.solUsdPool), isSigner: false, isWritable: false },
          { pubkey: solVaPk, isSigner: false, isWritable: false },
          { pubkey: solVbPk, isSigner: false, isWritable: false },
          ...tas.map((pk) => ({ pubkey: pk, isSigner: false, isWritable: false })),
        ]
      : [
          { pubkey: feedPk, isSigner: false, isWritable: true },
          { pubkey: SYSVAR_IX, isSigner: false, isWritable: false },
          { pubkey: poolPk, isSigner: false, isWritable: false },
          { pubkey: vaPk, isSigner: false, isWritable: false },
          { pubkey: vbPk, isSigner: false, isWritable: false },
          { pubkey: auxPk, isSigner: false, isWritable: false },
          { pubkey: new PublicKey(corpus.solUsdPool), isSigner: false, isWritable: false },
          { pubkey: solVaPk, isSigner: false, isWritable: false },
          { pubkey: solVbPk, isSigner: false, isWritable: false },
          ...tas.map((pk) => ({ pubkey: pk, isSigner: false, isWritable: false })),
        ];
    const ixs = [
      ComputeBudgetProgram.setComputeUnitLimit({ units: 400_000 }),
      ...(extraIx ?? []),
      new TransactionInstruction({ programId: PROG_ID, keys, data: Buffer.from([3, poolIdx, tas.length]) }),
    ];
    return sendIx(svm, payer, ixs);
  }

  let passed = 0, failed = 0;
  const check = (id: string, ok: boolean, detail: string) => {
    if (ok) {
      passed++;
      console.log(`  [GREEN] ${id}: ${detail}`);
    } else {
      failed++;
      console.log(`  [RED]   ${id}: ${detail}`);
    }
  };

  console.log(`=== PoolOracle ${IS_V1 ? "v1 (3d40f044 — EXPECT RED)" : "v2 (EXPECT ALL GREEN)"} REPAIR SUITE (${elf.length} B) ===\n`);

  // FIX-01a: Mandatory per-pool fee config (Raydium CLMM dummy aux MUST be rejected with POErr 1412)
  {
    const clmm1bp = corpus.pools.find((p: any) => {
      if (p.dex !== "raydium-clmm" || !p.feeCfg || !corpus.accounts[p.feeCfg]) return false;
      const va = corpus.accounts[p.vaultA], vb = corpus.accounts[p.vaultB];
      if (hasDisallowedVaultTlv(va.owner, Buffer.from(va.data, "base64")) || hasDisallowedVaultTlv(vb.owner, Buffer.from(vb.data, "base64"))) return false;
      return Math.floor(Buffer.from(corpus.accounts[p.feeCfg].data, "base64").readUInt32LE(47) / 100) === 1;
    })!;
    loadKey(clmm1bp.pool); loadKey(clmm1bp.vaultA); loadKey(clmm1bp.vaultB); loadKey(clmm1bp.feeCfg);
    const { feedPk, res } = createFeed([clmm1bp], clmm1bp.usesSolQuote, { minSamp: 3, minSpan: 20 });
    if (res instanceof FailedTransactionMetadata) throw new Error("FIX-01a init failed: " + res.toString());
    const rBad = crankFeed(feedPk, [clmm1bp], [dummyPk], 1000n, 1_700_000_000n);
    const rGood = crankFeed(feedPk, [clmm1bp], [new PublicKey(clmm1bp.feeCfg)], 1010n, 1_700_000_004n);
    const stGood = readFeed(svm, feedPk);
    check(
      "FIX-01a (mandatory Raydium CLMM amm_config; no 25bp default)",
      rBad instanceof FailedTransactionMetadata && errCode(rBad) === 1412 && !(rGood instanceof FailedTransactionMetadata) && stGood.poolFeeBp[0] === 1n,
      `dummyAux=${rBad instanceof FailedTransactionMetadata ? "ERR " + errCode(rBad) : "ACCEPTED(fee=" + readFeed(svm, feedPk).poolFeeBp[0] + "bp)"} | realCfg=${rGood instanceof FailedTransactionMetadata ? "ERR " + errCode(rGood) : "OK(fee=" + stGood.poolFeeBp[0] + "bp)"}`
    );
  }

  // FIX-01b: Multi-pool PumpSwap + 1bp Raydium CLMM per-pool aux (both read their own config!)
  {
    const bm = Keypair.generate().publicKey;
    const psPk = Keypair.generate().publicKey, psVa = Keypair.generate().publicKey, psVb = Keypair.generate().publicKey;
    const psBuf = Buffer.alloc(211);
    psBuf.writeBigUInt64LE(0xbc6db111046d9af1n, 0);
    bm.toBuffer().copy(psBuf, 43); usdcM.toBuffer().copy(psBuf, 75);
    psVa.toBuffer().copy(psBuf, 139); psVb.toBuffer().copy(psBuf, 171);
    setAcc(svm, psPk, "pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA", psBuf);
    setAcc(svm, psVa, SPL_TOKEN, makeVault(bm, 100_000_000_000n));
    setAcc(svm, psVb, SPL_TOKEN, makeVault(usdcM, 100_000_000_000n));

    const clPk = Keypair.generate().publicKey, clVa = Keypair.generate().publicKey, clVb = Keypair.generate().publicKey, clCfg = Keypair.generate().publicKey;
    const clBuf = Buffer.alloc(1544);
    clBuf.writeBigUInt64LE(0x46dec3d7f5e3edf7n, 0);
    clCfg.toBuffer().copy(clBuf, 9);
    bm.toBuffer().copy(clBuf, 73); usdcM.toBuffer().copy(clBuf, 105);
    clVa.toBuffer().copy(clBuf, 137); clVb.toBuffer().copy(clBuf, 169);
    clBuf[233] = 6; clBuf[234] = 6;
    clBuf.writeBigUInt64LE(100_000_000_000n, 237);
    const sqrtOne = 1n << 64n;
    clBuf.writeBigUInt64LE(sqrtOne & ((1n << 64n) - 1n), 253); clBuf.writeBigUInt64LE(sqrtOne >> 64n, 261);
    setAcc(svm, clPk, "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK", clBuf);
    setAcc(svm, clVa, SPL_TOKEN, makeVault(bm, 100_000_000_000n));
    setAcc(svm, clVb, SPL_TOKEN, makeVault(usdcM, 100_000_000_000n));
    const cfgBuf = Buffer.alloc(64);
    cfgBuf.writeUInt32LE(100, 47); // 1 bp
    setAcc(svm, clCfg, "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK", cfgBuf);

    const pools = [
      { dex: "pumpswap", pool: psPk.toBase58(), vaultA: psVa.toBase58(), vaultB: psVb.toBase58(), baseMint: bm.toBase58(), quoteMint: usdcM.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6 },
      { dex: "raydium-clmm", pool: clPk.toBase58(), vaultA: clVa.toBase58(), vaultB: clVb.toBase58(), baseMint: bm.toBase58(), quoteMint: usdcM.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6 },
    ];
    const { feedPk, res } = createFeed(pools, false, { minSamp: 3, minSpan: 20 });
    if (res instanceof FailedTransactionMetadata) throw new Error("FIX-01b init failed: " + res.toString());
    const r = crankFeed(feedPk, pools, [new PublicKey(corpus.pumpswapGlobal), clCfg], 1100n, 1_700_000_000n);
    const st = readFeed(svm, feedPk);
    check(
      "FIX-01b (multi-pool PumpSwap + 1bp CLMM per-pool aux)",
      !(r instanceof FailedTransactionMetadata) && st.poolFeeBp[0] === 25n && st.poolFeeBp[1] === 1n,
      `f0=${st.poolFeeBp[0]}bp, f1=${st.poolFeeBp[1]}bp`
    );
  }

  // FIX-02: 2-pool asymmetric depth counts 2 * min(d0, d1), NOT d0 + d1
  {
    const m = Keypair.generate().publicKey;
    const ps = makeSyntheticPools(svm, m, usdcM, [1.0, 1.0, 1.0], [10_000, 10_000_000, 10_000_000]);
    // Use Pool 0 (AMM v4, $10k) and Pool 2 (Meteora DAMM v2, $10M) so both have immediate depth in Crank
    const { feedPk, res } = createFeed([ps[0], ps[2]], false, { maxSpread: 200, minGap: 10, minSpan: 40, minSamp: 7 });
    if (res instanceof FailedTransactionMetadata) throw new Error("FIX-02 init failed: " + res.toString());
    crankFeed(feedPk, [ps[0], ps[2]], [dummyPk, dummyPk], 2000n, 1_700_000_000n);
    const st = readFeed(svm, feedPk);
    check(
      "FIX-02 (2-pool asymmetric $10k + $10M counts 2*min = $20k, cap = $8)",
      st.countedDepth === 20_000n && st.capUsd === 8_000_000n,
      `countedDepth=$${st.countedDepth}, capUsd=$${Number(st.capUsd) / 1e6} (want $20,000 / $8)`
    );
  }

  // FIX-03a & FIX-03b: Whole contiguous +-25% walk (real mainnet JLP 14 arrays) + standalone UpdateDepth
  {
    const rJlp = DEEP.jlp;
    const pdJ = inflateSync(Buffer.from(rJlp.account, "base64"));
    const aJ = new PublicKey(pdJ.subarray(101, 133)), bJ = new PublicKey(pdJ.subarray(181, 213));
    const vaJ = new PublicKey(pdJ.subarray(133, 165)), vbJ = new PublicKey(pdJ.subarray(213, 245));
    const prog = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
    setAcc(svm, rJlp.pool, prog, pdJ);
    setAcc(svm, vaJ, SPL_TOKEN, makeVault(aJ, BigInt(rJlp.vaults[0])));
    setAcc(svm, vbJ, SPL_TOKEN, makeVault(bJ, BigInt(rJlp.vaults[1])));
    const jlpTas: { pk: PublicKey; startTick: number }[] = [];
    for (const [k, v] of Object.entries(rJlp.ticks) as [string, string | null][]) {
      if (!v) continue;
      const tb = inflateSync(Buffer.from(v, "base64"));
      setAcc(svm, k, prog, tb);
      jlpTas.push({ pk: new PublicKey(k), startTick: tb.readInt32LE(8) });
    }
    jlpTas.sort((x, y) => x.startTick - y.startTick);
    // Real mainnet JLP/WSOL Whirlpool: mintA = WSOL (9 dec, quote), mintB = JLP (6 dec, base)
    const pObj = { dex: "orca-whirlpool", pool: rJlp.pool, vaultA: vaJ.toBase58(), vaultB: vbJ.toBase58(), baseMint: bJ.toBase58(), quoteMint: aJ.toBase58(), baseDecimals: 6, quoteDecimals: 9, usesSolQuote: true, unitExp: -6 };
    const { feedPk, res } = createFeed([pObj], true, { minSamp: 3, minSpan: 20 });
    if (res instanceof FailedTransactionMetadata) throw new Error("FIX-03a init failed: " + res.toString());

    const rSub = updateDepth(feedPk, 0, new PublicKey(rJlp.pool), vaJ, vbJ, dummyPk, [jlpTas[0]!.pk], 3000n, 1_700_000_000n);
    const rRev = updateDepth(feedPk, 0, new PublicKey(rJlp.pool), vaJ, vbJ, dummyPk, [...jlpTas].reverse().map((x) => x.pk), 3001n, 1_700_000_001n);
    const rBundled = updateDepth(feedPk, 0, new PublicKey(rJlp.pool), vaJ, vbJ, dummyPk, jlpTas.map((x) => x.pk), 3002n, 1_700_000_002n, [
      SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: payer.publicKey, lamports: 1 }),
    ]);
    const rWhole = updateDepth(feedPk, 0, new PublicKey(rJlp.pool), vaJ, vbJ, dummyPk, jlpTas.map((x) => x.pk), 3003n, 1_700_000_003n);
    const stWhole = readFeed(svm, feedPk);
    check(
      "FIX-03a (UpdateDepth requires whole contiguous ascending +-25% walk on JLP)",
      rSub instanceof FailedTransactionMetadata && errCode(rSub) === 1410 &&
      rRev instanceof FailedTransactionMetadata && errCode(rRev) === 1410 &&
      !(rWhole instanceof FailedTransactionMetadata) && stWhole.countedDepth === 4954n,
      `subset=${rSub instanceof FailedTransactionMetadata ? "ERR " + errCode(rSub) : "OK"} | reversed=${rRev instanceof FailedTransactionMetadata ? "ERR " + errCode(rRev) : "OK"} | whole14=${rWhole instanceof FailedTransactionMetadata ? "ERR " + errCode(rWhole) : "$" + stWhole.countedDepth}`
    );
    check(
      "FIX-03b (UpdateDepth rejects bundled tx via requireStandaloneTx)",
      rBundled instanceof FailedTransactionMetadata && errCode(rBundled) === 1403,
      `bundled=${rBundled instanceof FailedTransactionMetadata ? "ERR " + errCode(rBundled) : "ACCEPTED"}`
    );
  }

  // FIX-03c: Exact descending lower-tick scan on Whirlpool with 1 out-of-range LP below curTick
  {
    const prog = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
    const bm = Keypair.generate().publicKey;
    const pPk = Keypair.generate().publicKey, vA = Keypair.generate().publicKey, vB = Keypair.generate().publicKey, taPk = Keypair.generate().publicKey;
    const wd = Buffer.alloc(653);
    wd.writeBigUInt64LE(0x096380e10cd1953fn, 0);
    wd.writeUInt16LE(64, 41); wd.writeUInt16LE(2500, 45);
    const Lcur = 100_000_000_000n;
    wd.writeBigUInt64LE(Lcur, 49); wd.writeBigUInt64LE(0n, 57);
    const sqrtOne = 1n << 64n;
    wd.writeBigUInt64LE(sqrtOne & ((1n << 64n) - 1n), 65); wd.writeBigUInt64LE(sqrtOne >> 64n, 73);
    wd.writeInt32LE(2816, 81); // inside single valid array [0, 5632), band [584, 5048]
    bm.toBuffer().copy(wd, 101); vA.toBuffer().copy(wd, 133); usdcM.toBuffer().copy(wd, 181); vB.toBuffer().copy(wd, 213);
    setAcc(svm, pPk, prog, wd);
    setAcc(svm, vA, SPL_TOKEN, makeVault(bm, 100_000_000_000n));
    setAcc(svm, vB, SPL_TOKEN, makeVault(usdcM, 100_000_000_000n));
    const taBuf = Buffer.alloc(9_988);
    taBuf.writeBigUInt64LE(0xbb42076ebebd6145n, 0); taBuf.writeInt32LE(0, 8);
    const setTick = (idx: number, net: bigint) => {
      const o = 12 + idx * 113; taBuf[o] = 1;
      const u128 = net < 0n ? (1n << 128n) + net : net;
      taBuf.writeBigUInt64LE(u128 & ((1n << 64n) - 1n), o + 1); taBuf.writeBigUInt64LE(u128 >> 64n, o + 9);
    };
    setTick(24, 150_000_000_000n); // tick 1536 (below 2816): +150B
    setTick(34, -150_000_000_000n); // tick 2176 (below 2816): -150B
    pPk.toBuffer().copy(taBuf, 9956);
    setAcc(svm, taPk, prog, taBuf);
    const { feedPk } = createFeed([{ dex: "orca-whirlpool", pool: pPk.toBase58(), baseMint: bm.toBase58(), quoteMint: usdcM.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6 }], false, { minSamp: 3, minSpan: 20 });
    const r3c = updateDepth(feedPk, 0, pPk, vA, vB, dummyPk, [taPk], 3100n, 1_700_000_000n);
    if (!IS_V1 && r3c instanceof FailedTransactionMetadata) throw new Error("FIX-03c failed: " + r3c.toString());
    const st = readFeed(svm, feedPk);
    check(
      "FIX-03c (descending lower-tick scan preserves true $200k depth)",
      st.countedDepth === 200_000n && st.capUsd > 0n,
      `countedDepth=$${st.countedDepth}, capUsd=$${Number(st.capUsd) / 1e6}`
    );
  }

  // FIX-03d: Crank NEVER overwrites UpdateDepth with unwalked 1-tick spot L
  {
    const prog = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
    const bm = Keypair.generate().publicKey;
    const pPk = Keypair.generate().publicKey, vA = Keypair.generate().publicKey, vB = Keypair.generate().publicKey, taAct = Keypair.generate().publicKey;
    const wd = Buffer.alloc(653);
    wd.writeBigUInt64LE(0x096380e10cd1953fn, 0); wd.writeUInt16LE(64, 41); wd.writeUInt16LE(2500, 45);
    const L1 = 10_000_000_000_000n;
    wd.writeBigUInt64LE(L1, 49); wd.writeBigUInt64LE(0n, 57);
    const sqrtOne = 1n << 64n;
    wd.writeBigUInt64LE(sqrtOne & ((1n << 64n) - 1n), 65); wd.writeBigUInt64LE(sqrtOne >> 64n, 73);
    wd.writeInt32LE(2816, 81);
    bm.toBuffer().copy(wd, 101); vA.toBuffer().copy(wd, 133); usdcM.toBuffer().copy(wd, 181); vB.toBuffer().copy(wd, 213);
    setAcc(svm, pPk, prog, wd);
    setAcc(svm, vA, SPL_TOKEN, makeVault(bm, 1_000_000_000_000n));
    setAcc(svm, vB, SPL_TOKEN, makeVault(usdcM, 1_000_000_000_000n));
    const taBuf = Buffer.alloc(9_988);
    taBuf.writeBigUInt64LE(0xbb42076ebebd6145n, 0); taBuf.writeInt32LE(0, 8);
    const o45 = 12 + 45 * 113; taBuf[o45] = 1; // tick 2880 (just above 2816) drops L to 0
    const negL = (1n << 128n) - L1;
    taBuf.writeBigUInt64LE(negL & ((1n << 64n) - 1n), o45 + 1); taBuf.writeBigUInt64LE(negL >> 64n, o45 + 9);
    pPk.toBuffer().copy(taBuf, 9956);
    setAcc(svm, taAct, prog, taBuf);
    const pObj = { dex: "orca-whirlpool", pool: pPk.toBase58(), vaultA: vA.toBase58(), vaultB: vB.toBase58(), baseMint: bm.toBase58(), quoteMint: usdcM.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6 };
    const { feedPk } = createFeed([pObj], false, { minSamp: 3, minSpan: 20 });
    crankFeed(feedPk, [pObj], [dummyPk], 3200n, 1_700_000_000n);
    const st1 = readFeed(svm, feedPk);
    updateDepth(feedPk, 0, pPk, vA, vB, dummyPk, [taAct], 3205n, 1_700_000_002n);
    for (let b = 1; b <= 13; b++) {
      crankFeed(feedPk, [pObj], [dummyPk], 3200n + BigInt(b * 750), 1_700_000_000n + BigInt(b * 305));
    }
    const st3 = readFeed(svm, feedPk);
    check(
      "FIX-03d (unwalked CLMM = $0 and Crank never overwrites UpdateDepth)",
      st1.countedDepth === 0n && st3.countedDepth === 0n && st3.capUsd === 0n,
      `initialCrank=$${st1.countedDepth}, after13Cranks=$${st3.countedDepth} (cap=$${Number(st3.capUsd) / 1e6})`
    );
  }

  // FIX-03e: Zeno ramp freeze fixed when low1h < $36k
  {
    const bm = Keypair.generate().publicKey;
    const ps = makeSyntheticPools(svm, bm, usdcM, [1.0, 1.0, 1.0], [30_000, 30_000, 30_000]);
    const { feedPk } = createFeed([ps[1]], false, { minSamp: 3, minSpan: 20 });
    // Walk at $0 first, then restore to $30k and walk, advance 1h so low1h=$30k, prevMin=$3000, then spam 1s calls 120 times
    setAcc(svm, ps[1].vaPk, SPL_TOKEN, makeVault(bm, 1n));
    updateDepth(feedPk, 0, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 4000n, 1_700_000_000n);
    setAcc(svm, ps[1].vaPk, SPL_TOKEN, makeVault(bm, 15_000_000_000n));
    updateDepth(feedPk, 0, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 13_000n, 1_700_003_600n);
    const zStart = readFeed(svm, feedPk);
    for (let sec = 1; sec <= 120; sec++) {
      updateDepth(feedPk, 0, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 13_000n + BigInt(sec * 2), 1_700_003_600n + BigInt(sec));
    }
    const zEnd = readFeed(svm, feedPk);
    check(
      "FIX-03e (Zeno ramp freeze eliminated: 1s spam at low1h=$30k still ramps)",
      zStart.minHourDepth === 3000n && zEnd.minHourDepth >= 3050n,
      `minHourDepth: $${zStart.minHourDepth} -> $${zEnd.minHourDepth} over 120s of 1s spam`
    );
  }

  // FIX-04: Trimmed confidence immune to 1-slot +5% (and even +500%) spike
  {
    const m = Keypair.generate().publicKey;
    const ps = makeSyntheticPools(svm, m, usdcM, [1.0, 1.0, 1.0], [100_000, 100_000, 100_000]);
    const { feedPk } = createFeed(ps, false, { minGap: 10, minSpan: 40, maxWin: 150, minSamp: 7 });
    for (let i = 0; i < 7; i++) {
      crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 5000n + BigInt(i * 10), 1_700_000_000n + BigInt(i * 4));
    }
    const setPx = (px: number) => {
      setAcc(svm, ps[0].vbPk, SPL_TOKEN, makeVault(usdcM, BigInt(Math.round(50_000 * px * 1e6))));
      const s = BigInt(Math.round(Math.sqrt(px) * 2 ** 64));
      const d1 = Buffer.from(ps[1].buf); d1.writeBigUInt64LE(s & ((1n << 64n) - 1n), 65); d1.writeBigUInt64LE(s >> 64n, 73);
      setAcc(svm, ps[1].pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", d1);
      const d2 = Buffer.from(ps[2].buf); d2.writeBigUInt64LE(s & ((1n << 64n) - 1n), 456); d2.writeBigUInt64LE(s >> 64n, 464);
      setAcc(svm, ps[2].pPk, "cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG", d2);
    };
    setPx(1.05);
    crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 5070n, 1_700_000_028n);
    setPx(1.0);
    let maxConfBps = 0;
    for (let k = 0; k < 7; k++) {
      if (k > 0) crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 5070n + BigInt(k * 10), 1_700_000_028n + BigInt(k * 4));
      const st = readFeed(svm, feedPk);
      const bps = Number((st.conf * 10_000n) / st.rawPrice);
      if (bps > maxConfBps) maxConfBps = bps;
    }
    check(
      "FIX-04 (trimmed conf: 1-slot +5% spike gives 0 bp conf across 70 slots)",
      maxConfBps === 0,
      `maxConfBps across 70 slots = ${maxConfBps} bp (v1 was 250 bp > 200 bp)`
    );
  }

  // FIX-05a & FIX-05b: 1 absurd (>MAX_PRICE) or closed/reclaimed pool MUST NOT stop 3-pool Crank
  {
    const m = Keypair.generate().publicKey;
    const ps = makeSyntheticPools(svm, m, usdcM, [1.0, 1.0, 1.0], [5_000_000, 5_000_000, 10_000]);
    const { feedPk } = createFeed(ps, false, { minGap: 10, minSpan: 30, minSamp: 3 });
    for (let i = 0; i < 4; i++) {
      crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 6000n + BigInt(i * 10), 1_700_000_000n + BigInt(i * 4));
    }
    const d2High = Buffer.from(ps[2].buf);
    const sHuge = BigInt(Math.round(Math.sqrt(2_000_000) * 2 ** 64));
    d2High.writeBigUInt64LE(sHuge & ((1n << 64n) - 1n), 456); d2High.writeBigUInt64LE(sHuge >> 64n, 464);
    setAcc(svm, ps[2].pPk, "cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG", d2High);
    const rOv = crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 6050n, 1_700_000_020n);
    const stOv = readFeed(svm, feedPk);
    check(
      "FIX-05a (1 pool > MAX_PRICE maps to Dead.badPrice; 3-pool feed stays live)",
      !(rOv instanceof FailedTransactionMetadata) && stOv.liveMask === 3 && stOv.rawPrice === 1_000_000n,
      `res=${rOv instanceof FailedTransactionMetadata ? "REVERT " + errCode(rOv) : "OK"}, liveMask=${stOv.liveMask}, raw=$${Number(stOv.rawPrice) / 1e6}`
    );

    setAcc(svm, ps[2].pPk, SYSTEM_PROG, Buffer.alloc(0), 0n);
    const rCl = crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 6060n, 1_700_000_024n);
    const stCl = readFeed(svm, feedPk);
    check(
      "FIX-05b (1 closed/reclaimed pool maps to Dead.closed; 3-pool feed stays live)",
      !(rCl instanceof FailedTransactionMetadata) && stCl.liveMask === 3 && stCl.rawPrice === 1_000_000n,
      `res=${rCl instanceof FailedTransactionMetadata ? "REVERT " + errCode(rCl) : "OK"}, liveMask=${stCl.liveMask}, raw=$${Number(stCl.rawPrice) / 1e6}`
    );
  }

  // FIX-06: Dead-pool revival requires >=300 slots, >=10 consecutive spaced cranks, AND real depth >= max($10k, minHourDepth/4)
  {
    const m = Keypair.generate().publicKey;
    const ps = makeSyntheticPools(svm, m, usdcM, [1.0, 1.0, 1.0], [2_000_000, 100_000, 50_000]);
    const { feedPk } = createFeed(ps, false, { minGap: 10, minSpan: 20, minSamp: 3 });
    updateDepth(feedPk, 1, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 6999n, 1_699_999_996n);
    for (let i = 0; i < 4; i++) {
      crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7000n + BigInt(i * 10), 1_700_000_000n + BigInt(i * 4));
    }
    // Kill Pool 1 (0 liquidity)
    const d1Dead = Buffer.from(ps[1].buf); d1Dead.fill(0, 49, 65);
    setAcc(svm, ps[1].pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", d1Dead);
    crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7040n, 1_700_000_016n);
    // Attempt N1 $5 revival at $3 across 300+ slots and 12 cranks
    const d1Rev5 = Buffer.from(ps[1].buf);
    const s3 = BigInt(Math.round(Math.sqrt(3.0) * 2 ** 64));
    d1Rev5.writeBigUInt64LE(1_000_000n, 49); d1Rev5.writeBigUInt64LE(0n, 57);
    d1Rev5.writeBigUInt64LE(s3 & ((1n << 64n) - 1n), 65); d1Rev5.writeBigUInt64LE(s3 >> 64n, 73);
    setAcc(svm, ps[1].pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", d1Rev5);
    setAcc(svm, ps[1].vaPk, SPL_TOKEN, makeVault(m, 1_000_000n));
    setAcc(svm, ps[1].vbPk, SPL_TOKEN, makeVault(usdcM, 3_000_000n));
    updateDepth(feedPk, 1, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 7045n, 1_700_000_018n);
    for (let k = 0; k < 12; k++) {
      crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7050n + BigInt(k * 30), 1_700_000_020n + BigInt(k * 12));
    }
    const stDust = readFeed(svm, feedPk);
    // Now restore REAL $100k depth + fresh UpdateDepth, test that 2 cranks 300 slots apart is STILL not enough, while 10 spaced cranks over >=300 slots DOES revive!
    setAcc(svm, ps[1].pPk, "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", ps[1].buf);
    setAcc(svm, ps[1].vaPk, SPL_TOKEN, makeVault(m, 50_000_000_000n));
    setAcc(svm, ps[1].vbPk, SPL_TOKEN, makeVault(usdcM, 50_000_000_000n));
    updateDepth(feedPk, 1, ps[1].pPk, ps[1].vaPk, ps[1].vbPk, dummyPk, [ps[1].taPk!], 7450n, 1_700_000_180n);
    crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7460n, 1_700_000_184n); // hit 1
    crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7760n, 1_700_000_304n); // hit 2 after 300 slots -> must NOT revive yet!
    const st2Hits = readFeed(svm, feedPk);
    for (let h = 3; h <= 10; h++) {
      crankFeed(feedPk, ps, [dummyPk, dummyPk, dummyPk], 7760n + BigInt((h - 2) * 10), 1_700_000_304n + BigInt((h - 2) * 4));
    }
    const st10Hits = readFeed(svm, feedPk);
    check(
      "FIX-06 (N1 revival blocks $5 and 2-hit flash; allows 10-hit >=300sl real-depth revival)",
      stDust.liveMask === 5 && st2Hits.liveMask === 5 && st10Hits.liveMask === 7,
      `dustMask=${stDust.liveMask} (want 5) | 2hitMask=${st2Hits.liveMask} (want 5) | 10hitRealMask=${st10Hits.liveMask} (want 7)`
    );
  }

  // FIX-07: Token-2022 mints with TransferFeeConfig / TransferHook / Pausable refused at InitFeed; vaults with TransferFeeAmount / TransferHookAccount / PausableAccount refused at runtime
  {
    const badFeeMint = Keypair.generate().publicKey;
    const badHookMint = Keypair.generate().publicKey;
    const cleanT22Mint = Keypair.generate().publicKey;
    setAcc(svm, badFeeMint, TOKEN_2022, makeMint(6, { ty: 1, payload: Buffer.alloc(108) })); // TransferFeeConfig
    setAcc(svm, badHookMint, TOKEN_2022, makeMint(6, { ty: 14, payload: Buffer.alloc(64) })); // TransferHook
    setAcc(svm, cleanT22Mint, TOKEN_2022, makeMint(6, { ty: 18, payload: Buffer.alloc(64) })); // MetadataPointer (allowed!)

    const mkDummyPool = (bm: PublicKey) => ({ dex: "raydium-amm-v4", pool: Keypair.generate().publicKey.toBase58(), vaultA: Keypair.generate().publicKey.toBase58(), vaultB: Keypair.generate().publicKey.toBase58(), baseMint: bm.toBase58(), quoteMint: usdcM.toBase58(), baseDecimals: 6, quoteDecimals: 6, usesSolQuote: false, unitExp: -6 });
    const rFeeMint = createFeed([mkDummyPool(badFeeMint)], false, { minSamp: 3, minSpan: 20 }, [badFeeMint, usdcM]).res;
    const rHookMint = createFeed([mkDummyPool(badHookMint)], false, { minSamp: 3, minSpan: 20 }, [badHookMint, usdcM]).res;
    const rCleanMint = createFeed([mkDummyPool(cleanT22Mint)], false, { minSamp: 3, minSpan: 20 }, [cleanT22Mint, usdcM]).res;

    // Vault runtime check via ReadOne on a synthetic Token-2022 vault with TransferFeeAmount (ty=2) and TransferHookAccount (ty=15) and ImmutableOwner (ty=7)
    const ps = makeSyntheticPools(svm, cleanT22Mint, usdcM, [1.0, 1.0, 1.0], [100_000, 100_000, 100_000]);
    const runReadOne = (vaBuf: Buffer, owner: PublicKey) => {
      setAcc(svm, ps[0].vaPk, owner, vaBuf);
      const data = Buffer.alloc(72);
      data[0] = 2; data[1] = 0; data[2] = 6; data[3] = 6; data[4] = 0; data[5] = 6;
      cleanT22Mint.toBuffer().copy(data, 8); usdcM.toBuffer().copy(data, 40);
      const res = sendIx(svm, payer, [new TransactionInstruction({
        programId: PROG_ID,
        keys: [
          { pubkey: ps[0].pPk, isSigner: false, isWritable: false },
          { pubkey: ps[0].vaPk, isSigner: false, isWritable: false },
          { pubkey: ps[0].vbPk, isSigner: false, isWritable: false },
          { pubkey: dummyPk, isSigner: false, isWritable: false },
        ],
        data,
      })]);
      if (res instanceof FailedTransactionMetadata) return -1n;
      return parseLog64(res.logs()).find((e) => e.evt === 213n)?.d ?? -1n;
    };
    const dFeeV = runReadOne(makeVault(cleanT22Mint, 50_000_000_000n, false, { ty: 2, payload: Buffer.alloc(8) }), TOKEN_2022);
    const dHookV = runReadOne(makeVault(cleanT22Mint, 50_000_000_000n, false, { ty: 15, payload: Buffer.alloc(1) }), TOKEN_2022);
    const dImmV = runReadOne(makeVault(cleanT22Mint, 50_000_000_000n, false, { ty: 7, payload: Buffer.alloc(0) }), TOKEN_2022);

    check(
      "FIX-07 (Token-2022 TransferFee/Hook rejected at InitFeed & ReadVault; ImmutableOwner/Metadata allowed)",
      rFeeMint instanceof FailedTransactionMetadata && errCode(rFeeMint) === 1406 &&
      rHookMint instanceof FailedTransactionMetadata && errCode(rHookMint) === 1406 &&
      !(rCleanMint instanceof FailedTransactionMetadata) &&
      dFeeV === 6n && dHookV === 6n && dImmV === 0n,
      `initFee=${rFeeMint instanceof FailedTransactionMetadata ? "ERR " + errCode(rFeeMint) : "OK"} | initHook=${rHookMint instanceof FailedTransactionMetadata ? "ERR " + errCode(rHookMint) : "OK"} | initMeta=${rCleanMint instanceof FailedTransactionMetadata ? "ERR" : "OK"} | vaultDead(fee=${dFeeV}, hook=${dHookV}, immOwner=${dImmV})`
    );
  }

  console.log(`\nRepair summary (${IS_V1 ? "v1" : "v2"}): ${passed} GREEN, ${failed} RED`);
  if (!IS_V1 && failed > 0) process.exit(1);

  if (!IS_V1) {
    // 637-Pool Mainnet Corpus Parity + Token-2022 Filter Verification
    console.log("\n=== 637 REAL MAINNET POOLS PARITY + TOKEN-2022 FILTER CHECK (v2) ===");
    let cleanPass = 0, badT22Caught = 0, unexpectedFail = 0;
    const cuByDex: Record<string, number[]> = {};
    for (const p of corpus.pools) {
      loadKey(p.pool); loadKey(p.vaultA); loadKey(p.vaultB);
      if (p.feeCfg) loadKey(p.feeCfg);
      const vaA = corpus.accounts[p.vaultA], vbA = corpus.accounts[p.vaultB];
      const expectBadT22 =
        hasDisallowedVaultTlv(vaA.owner, Buffer.from(vaA.data, "base64")) ||
        hasDisallowedVaultTlv(vbA.owner, Buffer.from(vbA.data, "base64"));

      const data = Buffer.alloc(72);
      data[0] = 2; data[1] = DEX_CODE[p.dex]!; data[2] = p.baseDecimals; data[3] = p.quoteDecimals;
      data[4] = p.usesSolQuote ? 1 : 0; data[5] = -p.unitExp; data[6] = 1;
      new PublicKey(p.baseMint).toBuffer().copy(data, 8);
      new PublicKey(p.quoteMint).toBuffer().copy(data, 40);
      const auxPk = p.dex === "pumpswap" ? new PublicKey(corpus.pumpswapGlobal) : p.feeCfg ? new PublicKey(p.feeCfg) : dummyPk;
      const keys = [
        { pubkey: new PublicKey(p.pool), isSigner: false, isWritable: false },
        { pubkey: new PublicKey(p.vaultA), isSigner: false, isWritable: false },
        { pubkey: new PublicKey(p.vaultB), isSigner: false, isWritable: false },
        { pubkey: auxPk, isSigner: false, isWritable: false },
      ];
      if (p.usesSolQuote) {
        keys.push(
          { pubkey: new PublicKey(corpus.solUsdPool), isSigner: false, isWritable: false },
          { pubkey: solVaPk, isSigner: false, isWritable: false },
          { pubkey: solVbPk, isSigner: false, isWritable: false }
        );
      }
      const res = sendIx(svm, payer, [new TransactionInstruction({ programId: PROG_ID, keys, data })]);
      if (res instanceof FailedTransactionMetadata) {
        unexpectedFail++;
        console.log(`  FAIL ${p.dex} ${p.pool}: ERR ${errCode(res)}`);
        continue;
      }
      const ev = parseLog64(res.logs()).find((e) => e.evt === 213n);
      if (expectBadT22) {
        if (ev && ev.d === 6n) badT22Caught++;
        else { unexpectedFail++; console.log(`  MISS T22 ${p.dex} ${p.pool}: dead=${ev?.d}`); }
      } else {
        if (ev && ev.d === 0n && ev.a.toString() === p.refUnits) {
          cleanPass++;
          (cuByDex[p.dex] ??= []).push(Number(res.computeUnitsConsumed()));
        } else {
          unexpectedFail++;
          console.log(`  DIFF ${p.dex} ${p.pool}: got=${ev?.a} dead=${ev?.d} want=${p.refUnits}`);
        }
      }
    }
    console.log(`637 Mainnet Corpus Result: ${cleanPass} clean pools EXACT LAST-DIGIT MATCH + ${badT22Caught} Token-2022 fee/hook/pausable pools REFUSED (Dead.badToken=6), ${unexpectedFail} unexpected failures (total=${cleanPass + badT22Caught}/${corpus.pools.length})`);
    if (unexpectedFail > 0 || cleanPass + badT22Caught !== corpus.pools.length) process.exit(1);
    const cuRows: Record<string, any> = {};
    for (const [dex, arr] of Object.entries(cuByDex)) {
      arr.sort((a, b) => a - b);
      cuRows[dex] = { n: arr.length, min: arr[0], med: arr[Math.floor(arr.length / 2)], p95: arr[Math.floor(arr.length * 0.95)], max: arr[arr.length - 1] };
    }
    console.table(cuRows);

    // Real mainnet UpdateDepth on all 4 recorded tick-array pools
    console.log("=== REAL MAINNET UpdateDepth (v2) ===");
    for (const name of ["cashcat", "jto_thin", "pyth", "jlp"]) {
      const r = DEEP[name];
      const isRay = r.dex === "raydium-clmm";
      const prog = isRay ? "CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK" : "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
      const pd = inflateSync(Buffer.from(r.account, "base64"));
      const aPk = new PublicKey(pd.subarray(isRay ? 73 : 101, isRay ? 105 : 133));
      const bPk = new PublicKey(pd.subarray(isRay ? 105 : 181, isRay ? 137 : 213));
      const vaPk = new PublicKey(pd.subarray(isRay ? 137 : 133, isRay ? 169 : 165));
      const vbPk = new PublicKey(pd.subarray(isRay ? 169 : 213, isRay ? 201 : 245));
      const decA = isRay ? pd[233]! : (name === "jto_thin" ? 9 : 6);
      const decB = isRay ? pd[234]! : 6;
      setAcc(svm, r.pool, prog, pd);
      setAcc(svm, vaPk, SPL_TOKEN, makeVault(aPk, BigInt(r.vaults[0])));
      setAcc(svm, vbPk, SPL_TOKEN, makeVault(bPk, BigInt(r.vaults[1])));
      let auxPk = dummyPk;
      if (isRay) {
        auxPk = new PublicKey(pd.subarray(9, 41));
        if (!loadKey(auxPk.toBase58())) {
          const cfgBuf = Buffer.alloc(117);
          cfgBuf.writeUInt32LE(2500, 47);
          setAcc(svm, auxPk, prog, cfgBuf);
        }
      }
      const tas: { pk: PublicKey; startTick: number }[] = [];
      for (const [k, v] of Object.entries(r.ticks) as [string, string | null][]) {
        if (!v) continue;
        const tb = inflateSync(Buffer.from(v, "base64"));
        setAcc(svm, k, prog, tb);
        tas.push({ pk: new PublicKey(k), startTick: tb.readInt32LE(isRay ? 40 : 8) });
      }
      tas.sort((x, y) => x.startTick - y.startTick);
      const aIsSol = aPk.equals(solMintA);
      const bIsSol = bPk.equals(solMintA);
      const usesSol = aIsSol || bIsSol;
      const basePk = aIsSol ? bPk : aPk;
      const quotePk = aIsSol ? aPk : bPk;
      const baseDec = aIsSol ? (isRay ? pd[234]! : 6) : (isRay ? pd[233]! : (name === "jto_thin" ? 9 : 6));
      const quoteDec = aIsSol ? 9 : (isRay ? pd[234]! : 6);
      const { feedPk, res: rI } = createFeed(
        [{ dex: r.dex, pool: r.pool, baseMint: basePk.toBase58(), quoteMint: quotePk.toBase58(), baseDecimals: baseDec, quoteDecimals: quoteDec, usesSolQuote: usesSol, unitExp: -6 }],
        usesSol,
        { minSamp: 3, minSpan: 20 }
      );
      if (rI instanceof FailedTransactionMetadata) throw new Error(`${name} init failed: ` + rI.toString());
      const rU = updateDepth(feedPk, 0, new PublicKey(r.pool), vaPk, vbPk, auxPk, tas.map((x) => x.pk), 9000n, 1_700_000_000n);
      if (rU instanceof FailedTransactionMetadata) throw new Error(`${name} UpdateDepth failed: ` + rU.toString());
      const st = readFeed(svm, feedPk);
      console.log(`  ${name.padEnd(10)} (${r.dex.padEnd(14)}): arrays=${String(tas.length).padStart(2)}, CU=${String(rU.computeUnitsConsumed()).padStart(6)}, walkedDepth=$${st.walkedDepth[0]}, cap=$${Number(st.capUsd) / 1e6}`);
    }
  }
}

main();
