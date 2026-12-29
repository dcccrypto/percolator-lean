/**
 * The closed dex: op 26 makes it, only pools and seats get a portfolio in it, and a pool of a user's market needs it.
 * Every refusal has its control beside it.
 */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
// @ts-ignore
import { OrderWorld } from "@litesvm/orderworld.js";
// @ts-ignore
import { DEX_SIZE, PORTFOLIO_SIZE, TOKEN, U } from "@litesvm/world.js";
import * as rc from "../../client/risk.js";
import * as core from "../../core2/index.js";

let good = 0, bad = 0;
const ok = (name: string, yes: boolean, why: unknown = "") => { if ((process.env.PLANT ?? "").split(",").includes(name)) yes = !yes; /* PLANTED FAULT */ if (yes) { good++; if (process.env.VERBOSE) console.log(`ok   ${name}`); } else { bad++; console.log(`FAIL ${name}: ${why}`); } };
const no = (name: string, s: { ok: boolean; code: unknown }, code: number | string) => ok(name, !s.ok && String(s.code) === String(code), s.ok ? "LANDED" : `refused with ${s.code}, want ${code}`);
const D = 100n * U, w = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: true }), r = (pubkey: PublicKey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });

const W: any = new OrderWorld(), OPEN_DEX = 1021, BAD_PDA = 1022, rent = Number(W.svm.minimumBalanceForRentExemption(BigInt(DEX_SIZE)));
const newMint = (freeze = false) => { const k = Keypair.generate().publicKey, b = Buffer.from(W.data(W.mint)); if (freeze) { b.writeUInt32LE(1, 46); W.admin.publicKey.toBuffer().copy(b, 50); } W.set(k, b, TOKEN); return k; };
const make = (mint: PublicKey, payer = W.payer.publicKey) => rc.makeDexIxs(W.rc, { percolator: W.core, mint, payer, tokenProgram: TOKEN, lamports: rent });
const vaultOf = (dex: PublicKey) => PublicKey.findProgramAddressSync([Buffer.from("dvlt"), dex.toBuffer()], W.core)[0];
const change = (i: TransactionInstruction, at: number, k: any) => { const keys = [...i.keys]; keys[at] = { ...keys[at], ...k }; return new TransactionInstruction({ programId: i.programId, data: i.data, keys }); };

{ // op 26
  const b = W.data(W.dex); ok("MAKE.closed-and-freeze", b[7] === 1 && b[6] === 1 && b[5] === 6, [...b.subarray(4, 8)]);
  ok("MAKE.address", W.dex.equals(rc.deriveClosedDex(W.rc, W.core, W.mint)) && rc.dexIsClosed(b) && !rc.dexIsClosed(W.data(W.openDex.dex)));
  no("MAKE.second-time", W.send(make(W.mint).slice(1, 2)), "AccountAlreadyInitialized");
  const m = newMint(true), [pay, one, two, three] = make(m), dex = one.keys[0].pubkey;
  W.must(SystemProgram.transfer({ fromPubkey: W.payer.publicKey, toPubkey: dex, lamports: 1_000_000 }));
  const stranger = Keypair.generate(); W.lamports(stranger.publicKey, 1_000_000_000);
  ok("MAKE.a-stranger-steps-first", W.send(change(one, 1, { pubkey: stranger.publicKey }), [stranger]).ok);
  ok("MAKE.then-we-go-on", W.send([pay, two, three]).ok && rc.dexIsClosed(W.data(dex)) && W.get(dex).owner.equals(W.core));
  ok("MAKE.vault", W.get(vaultOf(dex)) !== null);
  for (const paid of [1_000_000, 3_000_000, 900_000_000]) { // somebody pays the vault's address before there is a dex
    const v = newMint(), ixs = make(v), at = vaultOf(ixs[1].keys[0].pubkey); W.must(SystemProgram.transfer({ fromPubkey: W.payer.publicKey, toPubkey: at, lamports: paid }));
    const s = W.send(ixs); ok(`MAKE.vault-address-paid-before-${paid}`, s.ok && W.get(at)!.owner.equals(TOKEN) && rc.dexIsClosed(W.data(ixs[1].keys[0].pubkey)), `refused with ${s.code}`); }
  const n = newMint(), k = make(n);
  no("MAKE.other-address", W.send([k[0], change(k[1], 0, { pubkey: rc.deriveClosedDex(W.rc, W.core, m) })]), BAD_PDA);
  no("MAKE.address-of-another-mint", W.send([k[0], change(k[1], 3, { pubkey: m })]), BAD_PDA);
  no("MAKE.another-core", W.send([k[0], change(k[1], 2, { pubkey: W.relay })]), BAD_PDA);
  { const d = PublicKey.findProgramAddressSync([Buffer.from("pldx"), W.rc.toBuffer(), n.toBuffer()], W.rc)[0]; no("MAKE.core-is-this-program", W.send([k[0], change(change(k[1], 2, { pubkey: W.rc }), 0, { pubkey: d })]), 1020); }
  no("MAKE.core-no-program", W.send([k[0], change(k[1], 2, { pubkey: W.mint })]), 1020);
  no("MAKE.not-writable", W.send(change(k[1], 0, { isWritable: false })), "InvalidAccountData");
  no("MAKE.false-system-program", W.send([k[0], change(k[1], 6, { pubkey: W.relay })]), "IncorrectProgramId");
  ok("MAKE.control", W.send(k).ok);
}

const blank = () => W.fresh(W.core, PORTFOLIO_SIZE) as Keypair, wallet = () => { const k = Keypair.generate(); W.lamports(k.publicKey, 1_000_000_000); return k; };
const open5 = (dex: PublicKey, p: Keypair, o: Keypair, dexSigns = false) => new TransactionInstruction({ programId: W.core, data: Buffer.from([5]), keys: [r(dex, dexSigns), w(p.publicKey, true), r(o.publicKey, true)] });
const dexWith = (flags: number, mint = W.mint) => { const d = W.fresh(W.core, DEX_SIZE) as Keypair, s = W.send(new TransactionInstruction({ programId: W.core, data: Buffer.from([0, flags]), keys: [w(d.publicKey, true), w(W.payer.publicKey, true), r(mint), w(vaultOf(d.publicKey)), r(TOKEN), r(SystemProgram.programId)] }), [d]); return { d, s }; };

{ // Core: ops 0 and 5
  for (const [flags, freeze, closed] of [[0, 0, 0], [1, 1, 0], [2, 0, 1], [3, 1, 1]]) { const { d, s } = dexWith(flags), b = W.data(d.publicKey); ok(`CORE.flags-${flags}`, s.ok && b[6] === freeze && b[7] === closed, `${s.code} ${b[6]} ${b[7]}`); }
  const fm = newMint(true); for (const flags of [0, 2]) no(`CORE.flags-${flags}-mint-that-can-freeze`, dexWith(flags, fm).s, "InvalidAccountData"); for (const flags of [1, 3]) ok(`CORE.flags-${flags}-mint-that-can-freeze`, dexWith(flags, fm).s.ok);
  no("CORE.flags-4", dexWith(4).s, "InvalidInstructionData"); no("CORE.flags-255", dexWith(255).s, "InvalidInstructionData");
  const p = blank(), o = wallet(); no("CORE.wallet-in-the-closed-dex", W.send(open5(W.dex, p, o), [p, o]), "MissingRequiredSignature");
  ok("CORE.wallet-in-an-open-dex", W.send(open5(W.openDex.dex, p, o), [p, o]).ok);
  const own = dexWith(2).d, q = blank(); no("CORE.own-closed-dex-without-its-key", W.send(open5(own.publicKey, q, o), [q, o]), "MissingRequiredSignature");
  ok("CORE.own-closed-dex-with-its-key", W.send(open5(own.publicKey, q, o, true), [q, o, own]).ok);
}

{ // pools and seats
  const p = W.user(10_000n * U), s = W.sit(p, 500n * U); ok("POOL.user-market-in-the-closed-dex", core.parsePortfolio(W.data(p.lp)).dex.equals(W.dex));
  ok("SEAT.opens-and-trades", W.fast(s, { buys: true, qty: U }, { px: D }).ok && core.parsePortfolio(W.data(s.pfl)).dex.equals(W.dex));
  ok("SEAT.leaves", W.exit(s, D).ok && (W.wait(2), W.takeOut(s, W.money(s.pfl)).ok) && W.leave(s).ok);
  const x = W.pyth(); ok("POOL.public-feed-in-the-closed-dex", W.sit(x, 100n * U) !== null);
}

{ // the same controller with an open dex, and with a closed dex that is not its own
  const pool = (dex: PublicKey, vault: PublicKey, maxMove: bigint) => {
    const was = [W.dex, W.vault, W.markets, W.portfolios]; W.dex = dex; W.vault = vault; W.markets = []; W.portfolios = [];
    try {
      const C = wallet(), mk = W.market(W.admin.publicKey, { im: 2000n, mm: 1000n, maxMove, reward: C.publicKey, tradeFee: 5n }) as PublicKey, cfg = rc.deriveRiskCfg(W.rc, mk, C.publicKey)[0], [pda, bump] = rc.deriveRcPda(W.rc, cfg), lp = blank();
      return W.send([...rc.prepareCfgIxs(W.rc, { market: mk, creator: C.publicKey, payer: C.publicKey, lamports: W.rent(rc.RC_CFG_SIZE) }),
        rc.initRisk(W.rc, { cfg, payer: C.publicKey, percolator: W.core, dex, market: mk, lpPortfolio: lp.publicKey, rcPda: pda, bump, dials: W.dials(C.publicKey) })], [C, lp]);
    } finally { [W.dex, W.vault, W.markets, W.portfolios] = was; }
  };
  no("POOL.user-market-in-an-open-dex", pool(W.openDex.dex, W.openDex.vault, 90n), OPEN_DEX);
  ok("POOL.other-market-in-an-open-dex", pool(W.openDex.dex, W.openDex.vault, 50n).ok);
  ok("POOL.user-market-in-the-closed-dex-2", pool(W.dex, W.vault, 90n).ok);
  const own = dexWith(3).d; no("POOL.closed-dex-of-another-key", pool(own.publicKey, vaultOf(own.publicKey), 90n), BAD_PDA);
}

console.log(`closed-dex: ${good} ok / ${bad} failed`); process.exit(bad ? 1 : 0);
