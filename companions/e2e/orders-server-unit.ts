/** The rules of a price server (orders-server/rules.ts), no chain and no network. */
import { Keypair, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import * as ord from "../client/orders.js";
import { Answers, check, coSign, fillTx, idOf, jobId, No, Spoilt, type Fill, type Market, type Signed } from "../orders-server/rules.js";

let good = 0, bad = 0; const ok = (n: string, x: boolean) => { x ? good++ : (bad++, console.log(`FAIL ${n}`)); };
const code = (f: () => unknown) => { try { f(); return "none"; } catch (e: any) { return e.code ?? e.message; } }, codeOf = (p: Promise<unknown>) => p.then(() => "none", (e) => e.code);
const k = () => Keypair.generate(), pub = () => k().publicKey, who = k(), seat = pub(), pfl = pub(), U = 1_000_000n;
const sign = (o: Partial<ord.Order> = {}, key = who): Signed => { const x: ord.Order = { seat, seq: 7n, qty: U, worst: 101n * U, buys: true, madeSlot: 1000n, lastSlot: 1025n, ...o }; return { key: key.publicKey, sig: ed25519.sign(ord.orderMessage(x), key.secretKey.slice(0, 32)), o: x, portfolio: pfl }; };
const main = async () => {
  // one price, the first made after the order arrived; ticks of the same moment or before do not count
  { const a = new Answers(900n), s = sign(), id = idOf(s.o), p = a.take(s, 100, 1001n); a.tick({ at: 99, px: 1n }); a.tick({ at: 100, px: 2n }); ok("not-an-old-price", a.get(id)?.px === undefined); a.tick({ at: 101, px: 3n }); a.tick({ at: 102, px: 4n }); ok("first-after", (await p) === 3n); ok("never-a-second", (await a.take(s, 200, 1002n)) === 3n && a.get(id)?.px === 3n); }
  // what is refused at the door
  { const a = new Answers(900n), r = (s: Signed, slot = 1001n) => code(() => a.take(s, 1, slot)); ok("signed-before-the-start", r(sign({ madeSlot: 900n, lastSlot: 930n })) === "old"); ok("resting-not-yet", r(sign({ resting: true, seq: ord.REST_BIT + 7n })) === "form" && r(sign({ trigger: U })) === "form"); ok("over", r(sign(), 1026n) === "over"); ok("too-long", r(sign({ madeSlot: 1010n, lastSlot: 1052n })) === "long"); const s = sign(); ok("forged", r({ ...s, key: pub() }) === "form"); ok("changed", r({ ...s, o: { ...s.o, qty: 2n * U } }) === "form"); }
  // the number: another order with it only if this server refused the first one and did not sign it, or the chain refused what it signed
  { const a = new Answers(900n), s = sign(), t = sign({ qty: 2n * U }), id = idOf(s.o), p = a.take(s, 1, 1001n); p.catch(() => {}); ok("number-taken", code(() => a.take(t, 1, 1001n)) === "number"); a.refuse(s, check(s.o, 100n * U, [102n * U], 0n)!); ok("told", (await codeOf(p)) === "far"); ok("same-one-stays-dead", code(() => a.take(s, 1, 1001n)) === "far"); const q = a.take(t, 1, 1001n); a.tick({ at: 2, px: 5n }); ok("free-after-a-refusal", (await q) === 5n);
    a.sign(id); a.refuse(t, check(t.o, 100n * U, [102n * U], 0n)!); ok("signed-stays-taken", code(() => a.take(s, 3, 1001n)) === "number"); a.failed(id); ok("one-number-two-orders-two-jobs", idOf(s.o) === idOf(t.o) && jobId(s) !== jobId(t) && jobId(s).startsWith(idOf(s.o) + "/")); const z = a.take(s, 3, 1001n); a.tick({ at: 4, px: 6n }); ok("free-after-the-chain-refused", (await z) === 6n); }
  // "never" is said only of an order that is refused and of which no signature has left this server, also when the chain has refused one of its transactions: there may be a second one
  { const a = new Answers(900n), s = sign(), t = sign({ qty: 2n * U }), id = idOf(s.o), far = new No("far", ""), p = a.take(s, 1, 1001n); p.catch(() => {}); ok("open-is-not-never", !a.never(s)); a.refuse(s, far); ok("refused-unsigned-is-never", a.never(s) && !a.never(t));
    const b = new Answers(900n), q = b.take(s, 1, 1001n); q.catch(() => {}); b.sign(id); b.refuse(s, far); ok("signed-then-refused-is-not-never", !b.never(s)); b.failed(id); ok("nor-after-the-chain-refused-one", !b.never(s)); }
  { const a = new Answers(900n), s = sign(), p = a.take(s, 1, 1001n); p.catch(() => {}); a.clean(1025n); ok("last-slot-still-lives", !!a.get(idOf(s.o))); a.clean(1026n); ok("over-is-told", (await codeOf(p)) === "over" && !a.get(idOf(s.o))); a.clean(1034n); const t = sign({ qty: 2n * U, madeSlot: 1034n, lastSlot: 1050n }); a.take(t, 5, 1034n).catch(() => {}); ok("number-free-again", !!a.get(idOf(t.o))); }
  // what the chain would refuse
  { const o = sign().o, c = (x: Partial<ord.Order>, mark: bigint, p: bigint[], pos = 0n) => check({ ...o, ...x }, mark, p, pos)?.code ?? "";
    ok("gap-edge", c({ worst: 102n * U }, 100n * U, [101n * U, 99n * U]) === "" && c({ worst: 102n * U }, 100n * U, [101n * U + 1n]) === "far" && c({}, 100n * U, [100n * U, 99n * U - 1n]) === "far"); ok("closing-has-no-gap", c({ buys: false, worst: 1n }, 100n * U, [90n * U], 5n) === "" && c({ reduceOnly: true, buys: false, worst: 1n }, 100n * U, [90n * U]) === "" && c({ buys: false, worst: 1n }, 100n * U, [90n * U], -5n) === "far");
    ok("worst", c({ worst: 100n * U }, 100n * U, [100n * U + 1n]) === "worst" && c({ worst: 100n * U }, 100n * U + 1n, [99n * U + 5n]) === "worst" && c({ worst: 100n * U }, 100n * U, [99n * U]) === "" && c({ buys: false, worst: 100n * U }, 100n * U, [100n * U - 1n]) === "worst"); }
  // the second signature: only for the very transaction that this server would build
  { const key = k(), keys = [pub(), key.publicKey, pub()], pool = { program: pub(), cfg: pub(), percolator: pub(), dex: pub(), market: pub(), lpPortfolio: pub(), rcPda: pub() }, m: Market = { pool, relayCfg: pub(), relayRoot: pub(), pusherSet: pub(), source: pub() }, a = new Answers(900n), s = sign(), id = idOf(s.o); a.take(s, 1, 1001n); a.tick({ at: 2, px: 100n * U });
    const f: Fill = { a: 0, b: 1, pa: 99n * U, pb: 100n * U, cap: 5n * U, seen: 1001n, blockhash: pub().toBase58(), refreshTrader: true, refreshPool: true }, me = { idx: 1, key, keys, m, cap: 5n * U, slot: 1001n }, no = (n: string, g: Partial<Fill>, w: Partial<typeof me> = {}, i = id) => ok(n, code(() => coSign({ ...me, ...w }, a, i, { ...f, ...g })).startsWith("sign:"));
    no("not-my-price", { pb: 101n * U }); no("not-for-me", { b: 2 }); no("both-me", { a: 1 }); no("no-such-server", { a: 5 }); no("over-my-limit", { cap: 5n * U + 1n }); no("slot-of-the-future", { seen: 1004n }); no("slot-too-old", { seen: 995n }); no("unknown-order", {}, {}, "x/1");
    const tx: VersionedTransaction = fillTx(m, keys, s, f), sig = coSign(me, a, id, f), of = (t: VersionedTransaction) => ed25519.verify(sig, t.message.serialize(), key.publicKey.toBytes()); ok("signs-this", of(tx)); ok("and-nothing-else", !of(fillTx(m, keys, s, { ...f, pa: 100n * U })) && !of(fillTx(m, keys, sign({ qty: 2n * U }), f))); ok("size", tx.serialize().length <= 1232);
    a.refuse(s, check(s.o, 100n * U, [102n * U], 0n)!); no("not-after-a-refusal", {}); }
  { const s = new Spoilt(3, 1000); s.note("a", 0); s.note("a", 1); ok("two-are-fine", s.mayOpen("a", 2)); s.note("a", 2); ok("three-are-not", !s.mayOpen("a", 3) && s.mayOpen("b", 3)); ok("a-day-later", s.mayOpen("a", 1000)); }
  console.log(`orders-server: ${good} ok / ${bad} failed`); process.exit(bad ? 1 : 0);
};
main();
