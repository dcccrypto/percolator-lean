/**
 * RiskController on the rewritten Core: attacks. Ported: identity substitution (e2e/v8/sa-attack-e2e.ts MAXOI, sa3 TSUB), the LP lock
 * while records are open (e2e/v8/rc-optb-e2e.ts OBA OBE OBR OBX OBD OBW OBV OBY OBF), the closed market (v8d). New: the taker's other
 * markets, `pos`, both signatures, a second Dex.
 */
import fs from "node:fs";
import path from "node:path";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from "@solana/web3.js";
import { World, U, check, equal, lands, refused, report, type Mkt, type Pool, type Sent, type User } from "./world.js";
import { E, fx, go, order, closeAll, sync, crank, lpWithdraw, state, sumsMatch, books, section, core, rc } from "./risk-kit.js";

const D: Partial<rc.Dials> = { utilMaxBps: 100n, lLaunch: 1000n, epochSlots: 12n };
const w = new World(), user = (m: bigint, x = 0n) => w.user(m, x);
const anyNo = (id: string, r: Sent) => check(id, !r.ok, r.ok ? "LANDED" : `refused ${r.code ?? r.err.slice(0, 90)}`);

await section("SUB", () => { // every account of every instruction replaced by a wrong one
  const m = w.market(), m2 = w.market(), p = w.pool(m, 50_000n * U, D), p2 = w.pool(m2, 50_000n * U, D), a = user(5000n * U), b = user(5000n * U);
  lands("SUB0.open", go(w, p, m, a, true, 5n * U)); lands("SUB0b.open", go(w, p2, m2, b, true, 5n * U));
  const twin = (k: PublicKey, owner?: PublicKey) => { const n = Keypair.generate().publicKey, d = w.data(k); w.put(n, owner ?? w.core, d); return n; };
  const names = ["cfg", "core", "dex", "market", "lp", "rcPda", "takerPfl", "takerOwner", "takerRec", "system"];
  const other = [p2.cfg, w.rc, m2.key, m2.key, p2.lpPortfolio, p2.rcPda, b.pfl, b.key, w.recKey(p, b), w.core], copy = [twin(p.cfg, w.rc), null, twin(w.dex), twin(m.key), twin(p.lpPortfolio), null, twin(a.pfl), null, twin(w.recKey(p, a), w.rc), null];
  for (let i = 0; i < 10; i++) {
    anyNo(`SUB1.trade-${names[i]}-other`, go(w, p, m, a, true, U, { edit: (ix) => { ix.keys[i].pubkey = other[i]; }, signers: [a.kp, b.kp] }));
    // a record is known by its content (rcfg, portfolio), and only this program can own one; it writes them at their address alone (RC2, ON), so a second one cannot exist
    if (i !== 6 && i !== 8 && copy[i]) anyNo(`SUB1.trade-${names[i]}-copy`, go(w, p, m, a, true, U, { edit: (ix) => { ix.keys[i].pubkey = copy[i]!; } }));
    for (const j of [3, 4, 6]) if (i !== j) anyNo(`SUB1.trade-${names[i]}-is-${names[j]}`, go(w, p, m, a, true, U, { edit: (ix) => { ix.keys[i].pubkey = ix.keys[j].pubkey; }, signers: [a.kp] }));
  }
  refused("SUB2.owner-does-not-sign", w.send(order(w, p, m, a, true, U), [], b.kp), "MissingRequiredSignature");
  { const ix = order(w, p, m, a, false, 5n * U); ix.at(-1)!.keys[7].isSigner = false; anyNo("SUB2b.stranger-sends-the-close", w.send(ix, [], b.kp)); }
  { const ix = order(w, p, m, a, true, U); ix.at(-1)!.keys[7].pubkey = b.key; anyNo("SUB2c.stranger-as-owner", w.send(ix, [b.kp], b.kp)); }
  { w.must([rc.feedCheck(w.rc, { ...p, ...m.proof! })]); const t = order(w, p, m, a, true, U).at(-1)!; t.keys[0].isWritable = false; refused("SUB3.read-only-cfg", w.send([t], [a.kp], a.kp), "InvalidAccountData"); } // alone: next to the check, which writes it, the network makes it writable
  for (const [n, i] of [["market", 3], ["lp", 4], ["takerPfl", 6], ["takerRec", 8]] as [string, number][]) anyNo(`SUB3.read-only-${n}`, go(w, p, m, a, true, U, { edit: (ix) => { ix.keys[i].isWritable = false; } }));
  for (const [n, f] of [["short-data", (ix) => { ix.data = ix.data.subarray(0, 23); }], ["buys-2", (ix) => { ix.data[1] = 2; }], ["qty-0", (ix) => { ix.data.writeBigUInt64LE(0n, 8); }], ["pos-1", (ix) => { ix.data[2] = 1; }], ["pos-255", (ix) => { ix.data[2] = 255; }], ["nine-accounts", (ix) => { ix.keys.pop(); }],
    ["needless-not-a-market", (ix) => { ix.keys.push({ pubkey: b.pfl, isSigner: false, isWritable: true }); }], ["market-twice", (ix) => { ix.keys.push({ pubkey: m.key, isSigner: false, isWritable: true }); }]] as [string, (ix: TransactionInstruction) => void][]) anyNo(`SUB4.${n}`, go(w, p, m, a, true, U, { edit: f }));
  { const d = w.data(m2.key); lands("SUB4.needless-real-market-is-allowed", go(w, p, m, a, true, U, { edit: (ix) => { ix.keys.push({ pubkey: m2.key, isSigner: false, isWritable: true }); } })); check("SUB4b.the-needless-market-is-unchanged", w.data(m2.key).equals(d)); lands("SUB4c.back", go(w, p, m, a, false, U)); }
  anyNo("SUB4.qty-max-open", go(w, p, m, a, true, rc.U64_MAX)); anyNo("SUB4.qty-huge", go(w, p, m, a, true, 1n << 63n));
  for (const op of [24, 25, 99, 255]) refused(`SUB5.op-${op}`, w.send([new TransactionInstruction({ programId: w.rc, data: Buffer.from([op, 1, 0, 0, 0, 0, 0, 0]), keys: order(w, p, m, a, true, U).at(-1)!.keys })], [a.kp]), op === 24 ? "MissingRequiredSignature" : 123); // 24 is Notice (docs/creator-lock.md): account 1 of an order, the Core program, did not sign
  for (let op = 10; op < 24; op++) anyNo(`SUB5.order-op-${op}-on-an-older-pool`, w.send([new TransactionInstruction({ programId: w.rc, data: Buffer.from([op, 1, 0, 0, 0, 0, 0, 0]), keys: order(w, p, m, a, true, U).at(-1)!.keys })], [a.kp]));
  // SyncRec cannot move a record to another portfolio, nor read another market
  const s = (o: Partial<{ cfg: PublicKey; pfl: PublicKey; rec: PublicKey; market: PublicKey }>) => w.send([rc.syncRec(w.rc, { cfg: o.cfg ?? p.cfg, takerPortfolio: o.pfl ?? a.pfl, market: o.market ?? m.key, takerRec: o.rec ?? w.recKey(p, a) })]);
  refused("SUB6.sync-other-portfolio", s({ pfl: b.pfl }), E.recMismatch); refused("SUB6.sync-other-market", s({ market: m2.key }), E.bindMismatch); refused("SUB6.sync-other-cfg", s({ cfg: p2.cfg, market: m2.key }), E.recMismatch); lands("SUB6.sync-right", s({})); equal("SUB6.record-stays", w.rec(p, a)!.mag, 5n * U);
  for (const [n, i, k] of [["cfg", 0, p2.cfg], ["core", 1, w.rc], ["dex", 2, m2.key], ["lp", 3, p2.lpPortfolio], ["user-as-lp", 3, a.pfl], ["rcPda", 4, p2.rcPda], ["vault", 8, p.lpTok], ["mint", 7, m2.key], ["market", 10, m2.key]] as [string, number, PublicKey][]) anyNo(`SUB7.lpwd-${n}`, lpWithdraw(w, p, U, { edit: (ix) => { ix.keys[i].pubkey = k; } }));
  { // a program of the trader's choice in Core's place would get the pool's signature; noop.so takes any call
    const fake = Keypair.generate().publicKey; w.svm.addProgram(fake.toBase58() as any, fs.readFileSync(path.join(path.dirname(process.env.CORE_SO!), "noop.so")));
    const c = user(1000n * U); refused("SUB1.fake-core-never-gets-the-pool-signature", go(w, p, m, c, true, U, { edit: (ix) => { ix.keys[1].pubkey = fake; } }), E.progMismatch); }
  lands("SUB8.close", closeAll(w, p, m, a)); lands("SUB8b.close", closeAll(w, p2, m2, b)); lands("SUB9.lpwd-right", lpWithdraw(w, p, U));
  anyNo("SUB9.lpwd-unsigned", lpWithdraw(w, p, U, { edit: (ix) => { ix.keys[5].isSigner = false; } })); refused("SUB9.lpwd-src-byte", lpWithdraw(w, p, U, { edit: (ix) => { ix.data[1] = 1; } }), E.badParams); anyNo("SUB9.lpwd-zero", lpWithdraw(w, p, 0n)); anyNo("SUB9.lpwd-more-than-all", lpWithdraw(w, p, 60_000n * U));
  books("SUB", w);
});

await section("OTHERS", () => { // the taker holds positions elsewhere
  const ms = [0, 1, 2].map(() => w.market()), ps = ms.map((m) => w.pool(m, 50_000n * U, D)), a = user(20_000n * U), [m0, m1, m2] = ms;
  lands("OT0", go(w, ps[0], m0, a, true, 3n * U)); lands("OT0b", go(w, ps[2], m2, a, false, 3n * U)); const good = () => order(w, ps[1], m1, a, true, 2n * U);
  const bad = (id: string, f: (ix: TransactionInstruction[]) => void) => { const x = good(); f(x); anyNo(id, w.send(x, [a.kp], a.kp)); };
  bad("OT1.missing-other", (x) => { x.at(-1)!.keys.pop(); }); bad("OT1.missing-both", (x) => { x.at(-1)!.keys.splice(10); x.at(-1)!.data[2] = 0; }); bad("OT2.wrong-order", (x) => { x.at(-1)!.keys.push(x.at(-1)!.keys.splice(10, 1)[0]); }); bad("OT3.pos-0", (x) => { x.at(-1)!.data[2] = 0; }); bad("OT3.pos-2", (x) => { x.at(-1)!.data[2] = 2; });
  bad("OT4.other-read-only", (x) => { x.at(-1)!.keys[10].isWritable = false; x[0].keys[2].isWritable = false; }); bad("OT5.other-replaced-by-a-pool", (x) => { x.at(-1)!.keys[10].pubkey = ps[0].lpPortfolio; }); bad("OT6.other-is-the-traded-one", (x) => { x.at(-1)!.keys[10].pubkey = m1.key; });
  w.price(m0, 101n * U); { const x = good(); refused("OT7.no-refresh-after-a-move", w.send(x.slice(1), [a.kp], a.kp), "InvalidAccountData"); } lands("OT8.right", w.send(good(), [a.kp], a.kp)); lands("OT9.close-with-others", closeAll(w, ps[1], m1, a));
  // a loss elsewhere counts in the opening check of this pool
  const b = user(1000n * U); lands("OT10", go(w, ps[0], m0, b, true, 90n * U)); w.price(m0, 95n * U); w.refresh(b.pfl); const r = go(w, ps[1], m1, b, true, 60n * U); check("OT11.margin-counts-all-markets", !r.ok && (r.code === 107 || r.code === E.leverage), `${r.code}`);
  books("OTHERS", w);
});

await section("LOCK", () => { // the LP's money while records are open
  const m = w.market({ maxStaleness: 60n }), p = w.pool(m, 20_000n * U, D), a = user(5000n * U), b = user(5000n * U), sd = (pad: bigint, lp: boolean, from = p) => w.send([rc.setDials(w.rc, { cfg: from.cfg, riskAuth: from.riskAuth.publicKey, market: m.key, lambdaBps: 10_000n, kinkBps: 5000n, utilMaxBps: 100n, thr: [5000n * U, 20_000n * U, 100_000n * U], lev: [1000n, 1500n, 2000n], padBps: pad, lpPortfolio: lp ? from.lpPortfolio : undefined })], [from.riskAuth]);
  lands("OBD0.raise-while-flat", sd(3000n, true)); lands("OBA0.alice", go(w, p, m, a, true, 20n * U)); lands("OBA0.bob", go(w, p, m, b, false, 20n * U)); for (const q of [1n, U, 1000n * U]) refused(`OBA1.locked-${q}`, lpWithdraw(w, p, q), E.recordsOpen);
  refused("OBD1.lowering-refused", sd(2000n, false), E.recordsOpen); lands("OBD2.same-lands", sd(3000n, false)); w.price(m, 80n * U); refused("OBR.locked-at-80", lpWithdraw(w, p, U), E.recordsOpen); w.price(m, 100n * U);
  lands("OBA2.alice-out", closeAll(w, p, m, a)); lands("OBA2.bob-out", closeAll(w, p, m, b)); lands("OBD3.lowering-lands", sd(2000n, false)); lands("OBA3.unlocked", lpWithdraw(w, p, 1000n * U));
  const e = user(100n * U); lands("OBE0.one-unit", go(w, p, m, e, true, 1n)); refused("OBE1.one-unit-locks", lpWithdraw(w, p, 1n), E.recordsOpen); lands("OBE2.close", closeAll(w, p, m, e)); lands("OBE3.unlocked", lpWithdraw(w, p, 1n));
  // a record forged straight into the cfg: ACTIVE refuses, wind-down and resolved release
  const force = (v: bigint) => { const d = w.data(p.cfg); d.writeBigUInt64LE(v, 440); w.put(p.cfg, w.rc, d); }; force(1n); refused("OBV1.active-refuses", lpWithdraw(w, p, 1n), E.recordsOpen); w.wait(100n);
  w.must([core.startWindDown(w.core, { market: m.key })]); lands("OBW1.winddown-releases", lpWithdraw(w, p, 1n)); w.must([core.resolveMarket(w.core, { market: m.key })]); lands("OBV2.resolved-releases", lpWithdraw(w, p, 1n)); force(0n);
  // the market is closed: the LP still gets everything
  const x = w.M(m); if (x.rewardAccrued) w.must([core.claimReward(w.core, { ...w.V(), market: m.key, auth: w.admin.publicKey, destToken: w.tokenAccount(w.admin.publicKey) })], [w.admin]);
  const cl = w.send([core.closeMarket(w.core, { market: m.key, rentTo: w.admin.publicKey })]); lands("CM0.market-closed", cl); const all = w.eq(p.lpPortfolio), t0 = w.tokens(p.lpTok); refused("CM1.needs-the-authority", lpWithdraw(w, p, U, { auth: Keypair.generate() }), E.unauthorized);
  lands("CM2.lp-takes-everything", lpWithdraw(w, p, all)); equal("CM2b", w.tokens(p.lpTok) - t0, all); equal("CM2c", w.eq(p.lpPortfolio), 0n); books("LOCK", w);
});

await section("EXQ", () => { // only the units the record covers leave at the mark
  const m = w.market(), p = w.pool(m, 100_000n * U, D), h = user(5000n * U), a = user(5000n * U), b = user(5000n * U);
  lands("EXQ0.holder", go(w, p, m, h, true, 20n * U)); lands("EXQ1.one-unit-through-the-pool", go(w, p, m, a, true, U)); lands("EXQ2.ten-more-from-a-user", w.p2p(m, a, b, 10n * U));
  const before = w.eq(a.pfl); lands("EXQ3.close-all", closeAll(w, p, m, a)); check("EXQ4.uncovered-units-pay-the-spread", w.eq(a.pfl) < before, `${w.eq(a.pfl) - before}`); books("EXQ", w);
});

await section("LPW", () => { // the LP's own open position keeps its margin at the stressed price, not only the size limit
  const m = w.market(), p = w.pool(m, 1000n * U, { ...D, lambdaBps: 100_000n }), a = user(5000n * U), b = user(5000n * U);
  lands("LPW0.open", go(w, p, m, a, true, 20n * U)); lands("LPW1.moved-to-another-user", w.p2p(m, b, a, 20n * U)); lands("LPW2.sync", sync(w, p, a));
  refused("LPW3.withdraw-inside-the-size-limit-below-the-stressed-margin", lpWithdraw(w, p, 700n * U), E.oiLock); lands("LPW4.a-smaller-withdrawal", lpWithdraw(w, p, 100n * U)); books("LPW", w);
});

await section("LOOP", () => { // open and close in circles takes nothing from the LP; nobody gets paid by the pool for nothing
  const m = w.market({ tradeFeeBps: 10n }), p = w.pool(m, 50_000n * U, { ...D, spreadBps: 20n, utilMaxBps: 0n }), a = user(5000n * U), c0 = w.eq(p.lpPortfolio), a0 = w.eq(a.pfl);
  for (let i = 0; i < 6; i++) { lands(`LOOP.open-${i}`, go(w, p, m, a, i % 2 === 0, 13n * U + BigInt(i))); lands(`LOOP.close-${i}`, closeAll(w, p, m, a)); } w.refresh(p.lpPortfolio);
  check("OBF2.loops-take-nothing-from-the-lp", w.eq(p.lpPortfolio) >= c0, `LP ${w.eq(p.lpPortfolio) - c0}`); check("LOOP.taker-pays", w.eq(a.pfl) < a0, `${w.eq(a.pfl) - a0}`); books("LOOP", w);
});

await section("MAXOI", () => { // closes at the market's limit
  const m = w.market({ maxOi: 100n * U }), p = w.pool(m, 100_000n * U, D), a = user(20_000n * U), b = user(20_000n * U); lands("MX1.full", go(w, p, m, a, true, 100n * U)); anyNo("MX2.over", go(w, p, m, b, true, U)); lands("MX3.close", closeAll(w, p, m, a)); lands("MX4.room-again", go(w, p, m, b, false, 100n * U)); lands("MX5.close", closeAll(w, p, m, b)); books("MAXOI", w);
});

await section("DEX2", () => { // a portfolio of another Dex cannot trade here
  const m = w.market(), p = w.pool(m, 50_000n * U, D), first = { dex: w.dex, vault: w.vault }, d = Keypair.generate(); w.dex = d.publicKey; w.vault = core.deriveDexVault(w.core, w.dex)[0];
  w.must(core.createDexIxs(w.core, { dex: w.dex, payer: w.payer.publicKey, mint: w.mint, lamports: w.rent(core.DEX_SIZE) }), [d]); const n = w.portfolios.length, o = user(1000n * U); const pfl = w.portfolios.splice(n);
  w.dex = first.dex; w.vault = first.vault; anyNo("DX1.foreign-portfolio", go(w, p, m, o, true, U)); check("DX2.nothing-moved", pfl.length === 1 && w.eq(o.pfl) === 1000n * U); books("DEX2", w);
});
void SystemProgram; void crank; void sync; void sumsMatch; void state; void fx; type _ = Mkt | Pool | User;
report();
