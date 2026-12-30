/** Differential fuzz of the custody client's fee code against the independent Agave v4.4.2 reference (custody-agave-ref.ts; adapted from the
 *  council r17 attacker and risk fuzzers). Three levels: A and B with N mixes each, C a fixed enumeration (see level C below):
 *   A  `agaveFee(progs, limit, price, nSig, datas)` against the reference (limit, priority, fee, precompile signatures, null for an unreadable fee)
 *   B  `checkSaleTransaction` on seller-built sales where the BUYER pays the fee: the guard decision (fee flag / "fee not known" / nothing at the
 *      cap) and the flagged number against the reference, over legacy and v0 messages (Transaction, VersionedTransaction, serialized bytes),
 *      also when a ComputeBudget form is flagged (its value still counts); a mix Agave rejects before charging a fee must be flagged as such,
 *      with no fee figure (lane addon-custody-pass).
 *  Any mismatch exits 1. With N >= 20000, coverage counters must all be non-zero (a generator that stops producing a class fails the run).
 *  Usage: CUSTODY_CLIENT=../client/custody.js tsx custody-fee-fuzz.ts [N=100000] [seed|random=17]   (the seed is printed; same seed = same mixes) */
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { createTransferInstruction, createAssociatedTokenAccountIdempotentInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import { randomInt } from "node:crypto";
import { agaveRef, refGuard, REF_IDS, U32, U64, type RefIx } from "./custody-agave-ref.js";

const CLIENT = process.env.CUSTODY_CLIENT || "../client/custody.js";
const N = Number(process.argv[2] ?? 100000);
const seedArg = process.argv[3] ?? "17";
if (seedArg === "random") { console.log("EX PLANTED.random-seed: fault in p2"); process.exit(1); }
let seed = (seedArg === "random" ? randomInt(1, 2 ** 31) : Number(seedArg)) >>> 0; if (seed === 0) seed = 1;
const SEED = seed;
const rnd = () => { seed ^= seed << 13; seed >>>= 0; seed ^= seed >>> 17; seed ^= seed << 5; seed >>>= 0; return seed / 4294967296; };   // xorshift32
const ri = (n: number) => Math.floor(rnd() * n); const pick = <T,>(a: T[]) => a[ri(a.length)];
const P = (s: string) => new PublicKey(s);
const rk = () => new PublicKey(Uint8Array.from({ length: 32 }, () => ri(256)));          // seeded random key (not necessarily on the curve)
const kp = () => Keypair.fromSeed(Uint8Array.from({ length: 32 }, () => ri(256)));
const { SYS, CB, LUP, LD1, LD2, LV4, K1, ED, R1, VOTE } = REF_IDS;
const TOK = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", T22 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL",
  STAKE = "Stake11111111111111111111111111111111111111", ALT = "AddressLookupTab1e1111111111111111111111111", ZK = "ZkE1Gama1Proof11111111111111111111111111111",
  CFG = "Config1111111111111111111111111111111111111";
const PRE_IDS = [K1, ED, R1], BUILTIN_IDS = [SYS, CB, LUP, LD1, LD2, LV4, K1, ED];
const look = (s: string) => { const b = P(s).toBuffer(); b[31] ^= 1 + ri(254); return new PublicKey(b); };   // same leading bytes, not the program
const progPool = () => { const r = ri(22); return r < 1 ? P(SYS) : r < 2 ? P(CB) : r < 3 ? P(LUP) : r < 4 ? P(LD1) : r < 5 ? P(LD2) : r < 6 ? P(LV4) : r < 7 ? P(K1) : r < 8 ? P(ED) : r < 9 ? P(R1)
  : r < 10 ? P(VOTE) : r < 11 ? P(TOK) : r < 12 ? P(T22) : r < 13 ? P(ATA) : r < 14 ? P(STAKE) : r < 15 ? P(ALT) : r < 16 ? P(ZK) : r < 17 ? P(CFG)
  : r < 20 ? look(pick([SYS, CB, LUP, LD1, LD2, LV4, K1, ED, R1, VOTE])) : rk(); };
const dataPool = (): Uint8Array => { const r = ri(8); const fb = pick([0, 1, 2, 3, 12, 127, 128, 254, 255, ri(256)]);
  return r === 0 ? new Uint8Array(0) : r === 1 ? Uint8Array.from([fb]) : r === 2 ? Uint8Array.from([fb, ri(256)]) : Uint8Array.from([fb, ri(256), ri(256), ri(256), ...Array.from({ length: ri(12) }, () => ri(256))]); };
const limPool = () => pick<bigint | null>([null, null, 0n, 1n, 999_999n, 1_000_000n, 1_000_001n, 1_399_999n, 1_400_000n, 1_400_001n, 2_147_483_647n, 2_147_483_648n, 4_294_967_295n, U32, BigInt(ri(2_000_000))]);
const pricePool = () => pick<bigint | null>([null, 0n, 1n, 3n, 999_999n, 1_000_000n, 1_000_001n, U64, U64 - 1n, 1n << 63n, 1n << 62n, U64 / 1_400_000n, U64 / 1_400_000n + 1n, BigInt(ri(1e9)), (BigInt(ri(1 << 30)) << 34n)]);
const le = (x: bigint, n: number) => Array.from({ length: n }, (_, i) => Number((x >> BigInt(8 * i)) & 255n));

const stats: Record<string, number> = {}; const inc = (k: string, n = 1) => (stats[k] = (stats[k] ?? 0) + n);
const ex: string[] = []; const fail = (k: string, s: string) => { inc("MISMATCH." + k); if (ex.length < 12) ex.push(`${k}: ${s}`); };
const cov = (id: string, ok: boolean) => { if (ok) inc("cov." + id); };

async function main() {
  const C: any = await import(CLIENT);
  console.log(`custody-fee-fuzz: client ${CLIENT} N ${N} seed ${SEED}`);
  // ---- level A: agaveFee against the reference, on its own inputs
  for (let t = 0; t < N; t++) {
    const n = 1 + ri(ri(4) === 0 ? 40 : 8); const progs = Array.from({ length: n }, progPool), datas = progs.map(dataPool);
    const lim = limPool(), price = pricePool(), nSig = 1 + ri(ri(5) === 0 ? 127 : 4);
    const giveData = ri(10) !== 0;
    const got = C.agaveFee(progs, lim, price, nSig, giveData ? datas : undefined);
    const ref = agaveRef(nSig, progs.map((p, i) => ({ prog: p.toBase58(), data: datas[i] })), { lim: lim === null ? null : (lim > U32 ? U32 : lim), price });
    inc("A.mixes");
    const ids = progs.map((p) => p.toBase58());
    cov("A.builtin", ids.some((i) => BUILTIN_IDS.includes(i))); cov("A.precompile", ids.some((i) => PRE_IDS.includes(i))); cov("A.secp256r1", ids.includes(R1));
    cov("A.token2022", ids.includes(T22)); cov("A.loader", ids.some((i) => [LUP, LD1, LD2, LV4].includes(i))); cov("A.vote", ids.includes(VOTE));
    cov("A.explicit-limit", lim !== null); cov("A.price", price !== null);
    if ("rej" in ref) { inc("A.ref-rejected"); continue; }
    cov("A.prio-saturated", ref.prio === U64); cov("A.total-saturated", ref.fee === U64);
    const hasPre = ids.some((i) => PRE_IDS.includes(i));
    if (got === null) {
      if (ref.amb) inc("A.null-vote-ambiguous"); else if (!giveData && hasPre) inc("A.null-no-data"); else fail("A.null", `progs ${ids.map((p) => p.slice(0, 6))} lim ${lim} price ${price}`);
      continue;
    }
    if (ref.amb) { fail("A.vote-not-null", `lim ${lim}`); continue; }
    if (!giveData && hasPre) { fail("A.precompile-without-data-not-null", ""); continue; }
    if (got.limit !== ref.limit || got.prio !== ref.prio || got.fee !== ref.fee || got.preSigs !== ref.pre)
      fail("A.value", `n ${n} lim ${lim} price ${price} nSig ${nSig}: got ${got.limit}/${got.prio}/${got.fee}/${got.preSigs} ref ${ref.limit}/${ref.prio}/${ref.fee}/${ref.pre}`);
    else inc("A.equal");
  }
  // ---- level B: checkSaleTransaction, buyer is the fee payer, vs the reference fee
  const seller = kp(), buyer = kp(), relayer = kp(), rec = rk(), pfl = rk(), nft = rk(), CP = rk(), Pc = rk();
  const PDA = C.deriveCustodyPda(CP, rec)[0]; const bobUsdc = rk(), aliceUsdc = rk(), destTok = getAssociatedTokenAddressSync(nft, buyer.publicKey);
  const commit = { snapshot: Buffer.alloc(32, 7), deadlineSlot: 1000n, maxValueDrop: 0n, maxMarkMove: 0n, legs: [] };
  const h = { rec, holder: seller.publicKey, holderTok: rk(), percolator: Pc, custodyPda: PDA };
  const op7 = () => C.transfer(CP, h, { portfolio: pfl, nftMint: nft, destTok, destOwner: buyer.publicKey, commit });
  const pay = () => createTransferInstruction(bobUsdc, aliceUsdc, buyer.publicKey, 10n);
  const payment = { kind: "spl" as const, source: bobUsdc, dest: aliceUsdc, amount: 10n };
  const cbIx = (d: number[], keys: any[] = []) => new TransactionInstruction({ programId: P(CB), keys, data: Buffer.from(d) });
  const CBFLAG = /ComputeBudget instruction with accounts|-byte form/, REJ = "Agave rejects this transaction before it charges a fee";
  for (let t = 0; t < N; t++) {
    const ixs: TransactionInstruction[] = []; const nPre = ri(7); const clean = ri(2) === 0;
    const usedCb = new Set<number>();
    for (let j = 0; j < nPre; j++) {
      const r = clean ? pick([0, 1, 2, 3, 6, 8, 10, 11, 12]) : ri(20);
      if (r < 6) {
        const v = pick([2, 3, 1, 4, 2, 3]); if (usedCb.has(v) && ri(8) !== 0) continue; usedCb.add(v);
        const lim = limPool() ?? 200_000n, pr = pricePool() ?? 1n;
        const heap = clean ? pick([32768n, 65536n, 262144n]) : pick([32768n, 65536n, 262144n, 1000n, 300000n, 0n, 263168n, 31744n, 33792n, 33000n]);
        const ld = clean ? pick([1n, 65536n, 1n << 26n]) : pick([0n, 1n, 65536n, 1n << 26n]);
        const d = v === 2 ? [2, ...le(lim > U32 ? U32 : lim, 4)] : v === 3 ? [3, ...le(pr, 8)] : v === 1 ? [1, ...le(heap, 4)] : [4, ...le(ld, 4)];
        const m = clean ? 99 : ri(25);
        ixs.push(cbIx(m === 0 ? [...d, 0] : m === 1 ? d.slice(0, d.length - 1) : m === 2 ? [0, 0, 0, 0, 0] : m === 3 ? [5, 0, 0, 0, 0] : m === 4 ? [] : d,
          m === 5 ? [{ pubkey: seller.publicKey, isSigner: false, isWritable: false }] : []));
      }
      else if (r < 8) ixs.push(pay());
      else if (r < 10) ixs.push(SystemProgram.transfer({ fromPubkey: seller.publicKey, toPubkey: rk(), lamports: ri(3) }));
      else if (r < 11) ixs.push((() => { const o = kp().publicKey; return createAssociatedTokenAccountIdempotentInstruction(seller.publicKey, getAssociatedTokenAddressSync(nft, o), o, nft); })());
      else if (r < 12) ixs.push(createAssociatedTokenAccountIdempotentInstruction(buyer.publicKey, destTok, buyer.publicKey, nft));
      else if (r < 13) ixs.push(new TransactionInstruction({ programId: pick([P(TOK), P(T22)]), keys: [{ pubkey: rk(), isSigner: false, isWritable: true }], data: Buffer.from([ri(30)]) }));
      else if (r < 16) { const pid = pick([P(ED), P(K1), P(R1), look(pick([ED, K1, R1]))]); const cnt = ri(4) ? 1 + ri(4) : pick([0, 255]);
        ixs.push(new TransactionInstruction({ programId: pid, keys: [], data: Buffer.from(ri(3) === 0 ? [cnt] : ri(4) === 0 ? [] : [cnt, ri(256), 0, 0]) })); }
      else if (r < 17) ixs.push(new TransactionInstruction({ programId: P(VOTE), keys: [], data: Buffer.alloc(4) }));
      else if (r < 18) ixs.push(new TransactionInstruction({ programId: pick([look(CB), look(SYS), P(LUP), P(LV4), P(LD1), P(LD2)]), keys: [], data: Buffer.from([2, 0, 0, 0, 0]) }));
      else if (r < 19) ixs.push(SystemProgram.transfer({ fromPubkey: relayer.publicKey, toPubkey: rk(), lamports: 0 }));
      else ixs.push(cbIx([2, ...le(0n, 4)]));
    }
    for (let j = ixs.length - 1; j > 0; j--) { const q = ri(j + 1); [ixs[j], ixs[q]] = [ixs[q], ixs[j]]; }
    if (ri(30) === 0 && ixs.length) ixs.splice(ri(ixs.length), 0, op7()); else ixs.push(op7());
    const extras = ri(4) === 0 ? [relayer.publicKey] : undefined;
    const tx = new Transaction().add(...ixs); tx.feePayer = buyer.publicKey; tx.recentBlockhash = PublicKey.default.toBase58();
    let msg: any; try { msg = tx.compileMessage(); } catch { inc("B.compile-fail"); continue; }
    const keys: PublicKey[] = msg.accountKeys, nSig = msg.header.numRequiredSignatures;
    const rixs: RefIx[] = msg.compiledInstructions.map((c: any) => ({ prog: keys[c.programIdIndex].toBase58(), data: Uint8Array.from(c.data) }));
    const ref = agaveRef(nSig, rixs);
    const expected = [buyer.publicKey, seller.publicKey, ...(extras ?? [])]; let nExp = 0; for (let i = 0; i < nSig; i++) if (expected.some((e) => e.equals(keys[i]))) nExp++;
    const capMode = ri(5);
    const refFee = "rej" in ref ? null : ref.feeMax;
    const cap: bigint | undefined = capMode === 0 || refFee === null ? undefined : capMode === 1 ? refFee : capMode === 2 ? (refFee > 0n ? refFee - 1n : 0n) : capMode === 3 ? refFee + 1n : BigInt(ri(3_000_000));
    const effCap = cap ?? 5000n * BigInt(nExp);
    const form = ri(4); let input: any = tx; let formName = "legacy-tx";
    const v0 = () => new TransactionMessage({ payerKey: buyer.publicKey, recentBlockhash: PublicKey.default.toBase58(), instructions: ixs }).compileToV0Message();
    if (form === 1) { try { input = Buffer.from(msg.serialize()); formName = "legacy-bytes"; } catch { input = tx; } }
    if (form === 2) { try { input = new VersionedTransaction(v0()); formName = "v0-tx"; } catch { input = tx; } }
    if (form === 3) { try { input = Buffer.from(v0().serialize()); formName = "v0-bytes"; } catch { input = tx; } }
    let r: string[]; try { r = C.checkSaleTransaction(input, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment: ri(3) ? payment : undefined, maxFeeLamports: cap, extraSigners: extras }); }
    catch (e: any) { fail("B.threw", String(e?.message ?? e).slice(0, 120)); continue; }
    inc("B.mixes"); inc("B.form." + formName);
    const ids = rixs.map((x: RefIx) => x.prog);
    cov("B.builtin", ids.some((i) => BUILTIN_IDS.includes(i))); cov("B.precompile", ids.some((i) => PRE_IDS.includes(i))); cov("B.secp256r1", ids.includes(R1));
    cov("B.token2022", ids.includes(T22)); cov("B.loader", ids.some((i) => [LUP, LD1, LD2, LV4].includes(i))); cov("B.vote", ids.includes(VOTE));
    cov("B.cb-limit", rixs.some((x) => x.prog === CB && x.data[0] === 2)); cov("B.cb-price", rixs.some((x) => x.prog === CB && x.data[0] === 3));
    cov("B.cb-heap", rixs.some((x) => x.prog === CB && x.data[0] === 1)); cov("B.cb-loaded", rixs.some((x) => x.prog === CB && x.data[0] === 4));
    if (r.length === 0) inc("B.empty-result");
    const feeFlag = r.find((x) => x.includes("the fee can reach")), unk = r.some((x) => x.includes("fee is not known"));
    const cbFlagged = r.some((x) => x !== feeFlag && CBFLAG.test(x)), rejFlag = r.some((x) => x.includes(REJ));
    if ("rej" in ref) {
      // Agave rejects the transaction before it charges a fee: the client must say so (the sale cannot land) and give no fee figure
      inc("B.ref-rejected"); inc("B.ref-rejected." + ref.rej);
      if (!rejFlag) fail("B.agave-rejects-not-flagged", `${ref.rej} :: ${r.join(" | ").slice(0, 160)}`);
      else if (feeFlag || unk) fail("B.fee-figure-for-rejected-tx", `${ref.rej} :: ${(feeFlag ?? "fee not known").slice(0, 160)}`);
      else inc("B.rejected-flagged");
      continue;
    }
    if (rejFlag) { fail("B.REJ-flag-but-agave-accepts", r.join(" | ").slice(0, 160)); continue; }
    cov("B.prio-saturated", ref.prio === U64); cov("B.total-saturated", ref.fee === U64);
    const g = refGuard(ref, effCap);
    if (cbFlagged) inc("B.cb-flagged");   // a ComputeBudget form the client flags (accounts, extra bytes): its value still counts, so the checks below apply
    // the guard decision and the flagged number are Agave's, exactly, whatever else is flagged
    if (g === "unknown") { if (!unk) fail("B.vote-not-flagged-unknown", r.join(" | ").slice(0, 160)); else inc("B.unknown-flagged"); continue; }
    if (unk) { fail("B.unknown-but-ref-fixed", r.join(" | ").slice(0, 160)); continue; }
    if (g === "flag") {
      if (!feeFlag) fail("B.UNDERFLAG-empty-or-no-fee-flag", `ref ${ref.fee} cap ${effCap} :: ${r.join(" | ").slice(0, 160)}`);
      else if (!feeFlag.includes(`reach ${ref.fee} lamports`)) fail("B.flag-number", `ref ${ref.fee} :: ${feeFlag.slice(0, 160)}`);
      else inc("B.over-cap-flagged");
    } else {
      if (feeFlag) fail("B.OVERFLAG", `ref ${ref.fee} cap ${effCap} :: ${feeFlag.slice(0, 160)}`);
      else { inc("B.within-cap"); if (ref.fee === effCap) inc("B.exactly-at-cap"); }
    }
    if (r.length === 0 && ref.fee > effCap) fail("B.BROKE-empty-and-buyer-overpays", `ref ${ref.fee} cap ${effCap}`);
  }
  // ---- level C (councils lean-custody-r18 #1, r19 #1-#2): a fixed sweep, the same at any N and seed, of the ComputeBudget part of
  //  checkSaleTransaction against the reference. Levels A and B draw values from pools, so a mutant whose boundary falls between pool values
  //  survived them (r15-r18); r19 showed the same for a length bound picked by hand. Here every dimension is enumerated up to the bound the
  //  protocol sets, not one we chose:
  //   lengths   every data length 1..LMAX of each known instruction, with LMAX = 1232 = the packet limit, a constant of the protocol and not
  //             a number derived from any sale shape (r19 recheck: 496 B derived from one shape left 497-639 B open for the shapes that fit more).
  //             No instruction's data can be longer than the transaction that carries it, and neither the client nor the reference looks at
  //             the packet size, so the swept domain is every length a transaction can hold; the limit is also under a price so that its
  //             value moves the fee; every length 0..LMAX of the unknown discriminants 0, 5 and 255; every discriminant 0-255 at lengths
  //             0-12 and at 13, 32, 128, 129, 255, 256, 257, LMAX
  //   values    every heap value within 1100 B of 32 KiB and of 256 KiB, every multiple of 256 to 512 KiB, u32 edges; loaded limits 0-3 and
  //             each power of two +-1 to 2^32-1; limit and price edges (with 1.4M CU, so the priority saturates)
  //   sets      each ordered pair of known instructions (duplicates), the first with an accepted value or 0; each rejected form (unknown,
  //             empty, short, duplicate, bad heap, loaded 0) before and after a long form and an instruction with an account
  //  Per input, whether Agave rejects it or not: Agave rejects <=> the "Agave rejects" flag; if it lands, the fee flag carries the reference
  //  figure (cap 0, so it is always shown) and if not there is no fee figure; "-byte form" <=> a known instruction longer than its size;
  //  the accounts flag <=> an instruction with accounts; and no other flag (the rest of the sale is honest).
  //  Limit (stated in the spec): level C covers the ComputeBudget rule only; the signer, payment and ATA rules rest on unit rows and levels A/B.
  {
    const NEED = [0, 5, 5, 9, 5];
    const ok32 = [32768n, 200_000n, 0n, 65536n];   // a value Agave accepts, per instruction 1-4 (price below)
    const dataOf = (disc: number, v: bigint, len: number) => {
      const full = disc >= 1 && disc <= 4 ? [disc, ...le(v, NEED[disc] - 1)] : [disc, ...le(v, 8)];
      return Array.from({ length: len }, (_, i) => (i < full.length ? full[i] : (i * 37) & 255));
    };
    const val = (disc: number) => (disc === 3 ? 7n : ok32[disc - 1]);
    // Message bytes are built from one compiled template: [header, keys, blockhash] + ComputeBudget instructions + [payment, Op 7]. The
    // ComputeBudget program and the seller (the account used below) are keys of the template, so the key list does not change. Every 50th
    // input is checked byte for byte against web3.js compileMessage.
    const cu16 = (n: number) => (n < 128 ? [n] : n < 16384 ? [(n & 127) | 128, n >> 7] : [(n & 127) | 128, ((n >> 7) & 127) | 128, n >> 14]);
    const tplTx = new Transaction().add(cbIx([1], [{ pubkey: seller.publicKey, isSigner: false, isWritable: false }]), pay(), op7());
    tplTx.feePayer = buyer.publicKey; tplTx.recentBlockhash = PublicKey.default.toBase58();
    const tpl: any = tplTx.compileMessage(), tKeys: PublicKey[] = tpl.accountKeys, NSIG = tpl.header.numRequiredSignatures;
    const cbI = tKeys.findIndex((k) => k.equals(P(CB))), selI = tKeys.findIndex((k) => k.equals(seller.publicKey));
    const tBytes = Buffer.from(tpl.serialize());
    const head = tBytes.subarray(0, 3 + cu16(tKeys.length).length + 32 * tKeys.length + 32);
    const tail = (() => { const out: number[] = []; for (const c of tpl.compiledInstructions.slice(1))
      out.push(c.programIdIndex, ...cu16(c.accountKeyIndexes.length), ...c.accountKeyIndexes, ...cu16(c.data.length), ...c.data); return out; })();
    const bytesOf = (cbs: { d: number[]; acc?: boolean }[]) => Buffer.concat([head, Buffer.from([...cu16(cbs.length + 2),
      ...cbs.flatMap((c) => [cbI, ...(c.acc ? [1, selI] : [0]), ...cu16(c.d.length), ...c.d]), ...tail])]);
    const txSize = (b: Buffer) => cu16(NSIG).length + 64 * NSIG + b.length;
    const LMAX = 1232;   // the packet limit (PACKET_DATA_SIZE), absolute: not derived from a sale shape
    let nIn = 0;
    const sweep = (cls: string, cbs: { d: number[]; acc?: boolean }[]) => {
      const bytes = bytesOf(cbs);
      // web3.js refuses to serialize a message over the packet limit; the byte-for-byte builder check runs on the inputs that fit (the sweep itself does not need them to)
      if (nIn++ % 50 === 0 && txSize(bytes) <= 1232) {
        const tx = new Transaction().add(...cbs.map((c) => cbIx(c.d, c.acc ? [{ pubkey: seller.publicKey, isSigner: false, isWritable: false }] : [])), pay(), op7());
        tx.feePayer = buyer.publicKey; tx.recentBlockhash = PublicKey.default.toBase58();
        if (!Buffer.from(tx.compileMessage().serialize()).equals(bytes)) { fail("C.bytes-builder", cls); return; }
        inc("C.bytes-checked");
      }
      const ref = agaveRef(NSIG, [...cbs.map((c) => ({ prog: CB, data: Uint8Array.from(c.d) })),
        ...tpl.compiledInstructions.slice(1).map((c: any) => ({ prog: tKeys[c.programIdIndex].toBase58(), data: Uint8Array.from(c.data) }))]);
      let r: string[]; try { r = C.checkSaleTransaction(bytes, { program: CP, rec, buyer: buyer.publicKey, destTok, commit, payment, maxFeeLamports: 0n }); }
      catch (e: any) { fail("C.threw", `${cls}: ${String(e?.message ?? e).slice(0, 100)}`); return; }
      inc("C.inputs"); inc("C.inputs." + cls);
      const what = `${cls} ${JSON.stringify(cbs.map((c) => (c.acc ? "acc:" : "") + (c.d.length > 24 ? `${c.d[0]}x${c.d.length}B` : Buffer.from(c.d).toString("hex"))))}`.slice(0, 140);
      const rejFlag = r.some((x) => x.includes(REJ)), feeFlag = r.find((x) => x.includes("the fee can reach")), unk = r.some((x) => x.includes("fee is not known"));
      const isForm = (x: string) => /-byte form/.test(x), isAcc = (x: string) => x.includes("ComputeBudget instruction with accounts");
      // one flag per offending instruction (not one per transaction): the counts are compared, not only whether a flag is present
      const nLong = cbs.filter((c) => c.d.length > 0 && c.d[0] >= 1 && c.d[0] <= 4 && c.d.length > NEED[c.d[0]]).length, nAcc = cbs.filter((c) => c.acc).length;
      const long = nLong > 0, withAcc = nAcc > 0;
      const show = r.join(" | ").slice(0, 100);
      if (long !== r.some(isForm) || nLong !== r.filter(isForm).length) fail("C.form-flag", `${what} :: ${show}`);
      if (withAcc !== r.some(isAcc) || nAcc !== r.filter(isAcc).length) fail("C.accounts-flag", `${what} :: ${show}`);
      if ("rej" in ref) {
        inc("C.ref-rejected"); if (long) inc("C.ref-rejected-with-form"); if (withAcc) inc("C.ref-rejected-with-accounts");
        if (!rejFlag) fail("C.agave-rejects-not-flagged", `${ref.rej} ${what} :: ${show}`);
        else if (feeFlag || unk) fail("C.fee-figure-for-rejected-tx", what);
        if (r.some((x) => !x.includes(REJ) && !isForm(x) && !isAcc(x))) fail("C.other-flag", `${what} :: ${show}`);
        return;
      }
      inc("C.ref-lands"); if (ref.prio === U64) inc("C.prio-saturated");
      if (rejFlag) { fail("C.REJ-flag-but-agave-accepts", `${what} :: ${show}`); return; }
      if (!feeFlag || !feeFlag.includes(`reach ${ref.fee} lamports`)) fail("C.fee-figure", `ref ${ref.fee} ${what} :: ${(feeFlag ?? "no fee flag").slice(0, 100)}`);
      if (r.some((x) => x !== feeFlag && !isForm(x) && !isAcc(x))) fail("C.other-flag", `${what} :: ${show}`);
    };
    const price = { d: dataOf(3, 1_000_000n, 9) };
    // lengths: every length of each known instruction up to the transaction limit (the limit also under a price)
    for (let disc = 1; disc <= 4; disc++) for (let len = 1; len <= LMAX; len++) sweep("length", [{ d: dataOf(disc, val(disc), len) }]);
    for (let len = 1; len <= LMAX; len++) sweep("length-priced", [{ d: dataOf(2, 300_000n, len) }, price]);
    // discriminants: 0-255 at short and long lengths (value 65536: a client that read it as a known instruction would let it land; and 0)
    for (let disc = 0; disc < 256; disc++) {
      if (disc >= 1 && disc <= 4) { sweep("disc", [{ d: [] }]); continue; }
      for (const len of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 32, 128, 129, 255, 256, 257, LMAX]) sweep("disc", [{ d: dataOf(disc, 65536n, len) }]);
      for (const len of [5, 9]) sweep("disc", [{ d: dataOf(disc, 0n, len) }]);
    }
    for (const disc of [0, 5, 255]) for (let len = 14; len <= LMAX; len++) if (![32, 128, 129, 255, 256, 257, LMAX].includes(len)) sweep("disc-length", [{ d: dataOf(disc, 65536n, len) }]);
    const heaps = new Set<bigint>();
    for (let x = 32768 - 1100; x <= 32768 + 1100; x++) heaps.add(BigInt(x));
    for (let x = 262144 - 1100; x <= 262144 + 1100; x++) heaps.add(BigInt(x));
    for (let x = 0; x <= 1 << 19; x += 256) heaps.add(BigInt(x));
    for (const x of [U32, U32 - 1n, U32 - 1023n, 1n << 31n, (1n << 31n) + 1024n, 1n]) heaps.add(x);
    for (const h of heaps) sweep("heap", [{ d: dataOf(1, h, 5) }]);
    const loads = new Set<bigint>([0n, 1n, 2n, 3n, U32]);
    for (let k = 1; k < 32; k++) for (const x of [(1n << BigInt(k)) - 1n, 1n << BigInt(k), (1n << BigInt(k)) + 1n]) loads.add(x);
    for (const l of loads) sweep("loaded", [{ d: dataOf(4, l, 5) }]);
    for (const l of [0n, 1n, 1_399_999n, 1_400_000n, 1_400_001n, 2n ** 31n, U32]) sweep("limit", [{ d: dataOf(2, l, 5) }, price]);
    for (const p of [0n, 1n, 999_999n, 1_000_000n, U64 / 1_400_000n, U64 / 1_400_000n + 1n, 1n << 63n, U64])
      for (const lim of [null, 1_400_000n]) sweep("price", [{ d: dataOf(3, p, 9) }, ...(lim === null ? [] : [{ d: dataOf(2, lim, 5) }])]);
    // sets: duplicates (the first with an accepted value or 0), and each rejected form next to a long form and an account
    for (let a = 1; a <= 4; a++) for (let b = 1; b <= 4; b++) for (const v0 of [val(a), 0n])
      sweep("pair", [{ d: dataOf(a, v0, NEED[a]) }, { d: dataOf(b, val(b) + 1n, NEED[b]) }]);
    for (let a = 1; a <= 4; a++) sweep("accounts", [{ d: dataOf(a, val(a), NEED[a]), acc: true }]);
    const rejForms: { d: number[]; acc?: boolean }[][] = [[{ d: dataOf(9, 65536n, 5) }], [{ d: [] }], [{ d: dataOf(3, 7n, 5) }], [{ d: dataOf(1, 1000n, 5) }],
      [{ d: dataOf(4, 0n, 5) }], [{ d: dataOf(2, 1n, 5) }, { d: dataOf(2, 2n, 5) }],
      // the rejected instruction itself carries an account (r19 recheck note FACCAFTERREJ / FACCONCE / FFORMONCE)
      [{ d: dataOf(9, 65536n, 5), acc: true }], [{ d: [], acc: true }], [{ d: dataOf(1, 1000n, 5), acc: true }], [{ d: dataOf(3, 7n, 40), acc: true }]];
    const others: { d: number[]; acc?: boolean }[][] = [[{ d: dataOf(3, 7n, 40) }], [{ d: dataOf(2, 300_000n, 5), acc: true }], [{ d: dataOf(4, 65536n, 300), acc: true }]];
    for (const rj of rejForms) for (const o of others) { sweep("mixed", [...rj, ...o]); sweep("mixed", [...o, ...rj]); }
    console.log(`custody-fee-fuzz level C: LMAX ${LMAX} B (the 1232-byte packet limit, absolute; every ComputeBudget data length 1..${LMAX} swept)`);
    for (const k of ["C.ref-rejected", "C.ref-lands", "C.ref-rejected-with-form", "C.ref-rejected-with-accounts", "C.prio-saturated", "C.bytes-checked"])
      if (!stats[k]) fail("coverage", `level C produced no ${k}`);
  }
  for (const id of ["A.builtin", "A.precompile", "A.secp256r1", "A.token2022", "A.loader", "A.vote", "A.explicit-limit", "A.price", "A.prio-saturated", "A.total-saturated",
    "B.builtin", "B.precompile", "B.secp256r1", "B.token2022", "B.loader", "B.vote", "B.cb-limit", "B.cb-price", "B.cb-heap", "B.cb-loaded", "B.prio-saturated", "B.total-saturated",
    "B.over-cap-flagged", "B.within-cap", "B.exactly-at-cap", "B.unknown-flagged", "B.cb-flagged", "B.rejected-flagged", "B.form.legacy-tx", "B.form.legacy-bytes", "B.form.v0-tx", "B.form.v0-bytes"]) {
    const k = id.startsWith("B.form") || id.startsWith("B.over") || id.startsWith("B.within") || id.startsWith("B.exactly") || id.startsWith("B.unknown") || id === "B.cb-flagged" || id === "B.rejected-flagged" ? id : "cov." + id;
    if (N >= 20000 && !stats[k]) fail("coverage", `class '${id}' never produced`);
  }
  console.log(JSON.stringify({ client: CLIENT, N, seed: SEED, stats: Object.fromEntries(Object.entries(stats).sort()) }, null, 1));
  for (const e of ex) console.log("EX " + e);
  const nBad = Object.keys(stats).filter((s) => s.startsWith("MISMATCH.")).reduce((a, s) => a + stats[s], 0);
  console.log(`CUSTODY FEE FUZZ: ${nBad ? nBad + " MISMATCHES" : "0 mismatches"} (A ${stats["A.mixes"] ?? 0} mixes, B ${stats["B.mixes"] ?? 0} mixes, seed ${SEED}; C ${stats["C.inputs"] ?? 0} enumerated inputs)`);
  process.exit(nBad ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.stack ?? e); console.log("CUSTODY FEE FUZZ: FATAL"); process.exit(1); });
