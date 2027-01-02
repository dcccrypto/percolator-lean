/** The shares of the loss buffer against a second model in whole numbers: random orders of deposits, gifts, fees, requests, part withdrawals, cancels, forfeits and the end; the lines 508 and 2,000 at their
 *  exact values; and what it costs to keep the fees from those who stay (docs/buffer-exits.md). The script of the council's Risk seat of 30 Dec (seat-buf.ts), with MANY added. PARTS, FROM, TO. */
import { PublicKey } from "@solana/web3.js";
import { OrderWorld } from "./orderworld.js";
import { TOKEN, U, check, finish } from "./world.js";
import * as C from "../../core2/index.js";
void TOKEN;
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(6)}`, min = (a: bigint, b: bigint) => (a < b ? a : b), MAXU = (1n << 64n) - 1n;
const rng = (s: number) => () => { s = (s + 0x6d2b79f5) | 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const world = () => { const W: any = new OrderWorld(); W.fourParts(W.rc); const p = W.user(1_000n * U, { tradeFeeBps: 50n }), l = p.l, M: PublicKey = l.market.publicKey; return { W, p, l, M }; };
/** puts `f` fees or a buffer of `b` into the market with the money behind it */
const fees = (W: any, M: PublicKey, f: bigint) => { const was = W.of(M, "rewardAccrued"); W.patch(W.vault, (x: Buffer) => x.writeBigUInt64LE(x.readBigUInt64LE(64) + f, 64)); W.setMarket(M, { rewardAccrued: was + f }); };
const lose = (W: any, M: PublicKey, b: bigint) => { const was = W.of(M, "buffer"); W.patch(W.vault, (x: Buffer) => x.writeBigUInt64LE(x.readBigUInt64LE(64) - was + b, 64)); W.setMarket(M, { buffer: b }); };
const total = (W: any, l: any) => C.parseInsPool(W.data(l.pool)).totalShares as bigint;
const forfeit = (W: any, l: any, s: any) => W.send(C.insForfeit(W.insurance, { pool: l.pool, receipt: s.receipt.publicKey, owner: s.k.publicKey, market: l.market.publicKey }), [s.k]);
const cancel = (W: any, s: any) => W.send(C.insCancelWithdraw(W.insurance, { receipt: s.receipt.publicKey, owner: s.k.publicKey }), [s.k]);
const usdPct = (a: bigint, b: bigint) => `${(Number((a * 1000n) / b) / 10).toFixed(1)} %`;
const ONLY = process.env.PARTS?.split(","), part = (n: string, f: () => void) => { if (ONLY && !ONLY.includes(n)) return; try { f(); } catch (e: any) { check(`${n}.runs`, false, String(e?.stack ?? e).slice(0, 400)); } };

part("MODEL", () => {
  const FROM = Number(process.env.FROM ?? 1), TO = Number(process.env.TO ?? 30); let bad = 0, steps = 0, resolved = 0, stay = 0n; const kinds = new Map<string, number>();
  for (let seed = FROM; seed <= TO; seed++) {
    const r = rng(seed * 104729), { W, l, M } = world(), t = W.payees(l); type S = { s: any; shares: bigint; req: bigint; lim: bigint; unlock: bigint; dep: bigint; in_: bigint; out: bigint }; const S: S[] = [];
    let nav = 0n, tot = 0n, f = 0n, status = 0, fail = "", inflow = 0n, outflow = 0n, lost = 0n;
    const say = (k: string, ok: boolean, want: boolean, code?: any) => { steps++; kinds.set(`${k}:${want ? "ok" : "no"}`, (kinds.get(`${k}:${want ? "ok" : "no"}`) ?? 0) + 1); if (ok !== want && !fail) fail = `${k}: program ${ok ? "ok" : code}, model ${want}`; };
    const cap = (a: bigint) => min(a, MAXU);
    for (let i = 0; i < 70 && !fail; i++) {
      const x = r(), amt = BigInt(Math.floor(10 ** (r() * 9))) + 1n; W.wait(1 + Math.floor(r() * 900));
      if (x < 0.2 && S.length < 5) { const s = W.staker(l, amt), z = W.send([s.new_, s.put()], [s.receipt, s.k]); let want = status === 0, m = 0n; if (tot === 0n) { want &&= amt > 1000n; m = amt - 1000n; } else { want &&= nav > 0n && (tot - 1n) / 1000n < nav; if (want) { m = (amt * tot) / nav; want = m > 0n && tot + m <= MAXU; } } say("deposit", z.ok, want, z.code); if (want) { tot = tot === 0n ? nav + amt : tot + m; nav += amt; inflow += amt; S.push({ s, shares: m, req: 0n, lim: 0n, unlock: 0n, dep: W.slot, in_: amt, out: 0n }); } }
      else if (x < 0.28) { fees(W, M, amt); f += amt; }
      else if (x < 0.33) { W.donate(24, M, amt); nav += amt; inflow += amt; }
      else if (x < 0.38 && status === 0) { const b = r() < 0.4 ? 0n : (nav * BigInt(Math.floor(r() * 1000))) / 1000n; lost += nav - b; lose(W, M, b); nav = b; }
      else if (x < 0.5) { const z = W.send(W.distributeIx(l, t)), b = tot >= 2000n && !(process.env.KEEP === "1" && status === 2) ? (f * 1600n) / 10_000n : 0n; say("distribute", z.ok, f > 0n, z.code); if (f > 0n) { nav += b; inflow += b; f = 0n; } }
      else if (x < 0.64 && S.length) { const a = S[Math.floor(r() * S.length)], n = r() < 0.5 ? a.shares : a.shares / 2n + 1n, z = W.send(a.s.ask(n), [a.s.k]), lim = tot ? (n * cap(nav + f)) / tot : 0n, want = a.req === 0n && n > 0n && n <= a.shares && lim > 0n; say("ask", z.ok, want, z.code); if (want) { a.req = n; a.lim = lim; a.unlock = W.slot + 1500n; } }
      else if (x < 0.68 && S.length) { const a = S[Math.floor(r() * S.length)], z = cancel(W, a.s); say("cancel", z.ok, a.req > 0n, z.code); if (z.ok) { a.req = a.lim = 0n; } }
      else if (x < 0.73 && S.length) { const a = S[Math.floor(r() * S.length)], z = forfeit(W, l, a.s), want = a.shares > 0n && (a.shares * cap(nav + f)) / tot === 0n; say("forfeit", z.ok, want, z.code); if (want) { tot -= a.shares; a.shares = a.req = a.lim = 0n; } }
      else if (x < 0.92 && S.length) { const a = S[Math.floor(r() * S.length)], n = r() < 0.6 ? a.req : a.req / 3n + 1n; if (n === 0n) continue; const b0 = W.balance(a.s.tok), z = W.send(a.s.take(n), [a.s.k]); let want = n <= a.shares && n <= a.req && a.unlock <= W.slot && a.dep + 150n <= W.slot, pay = 0n, mo = 0n; if (want) { const p = (n * nav) / tot; mo = (n * a.lim) / a.req; pay = status === 2 ? p : min(p, mo); want = pay >= 1n; } say(status === 2 ? "take-resolved" : "take", z.ok, want, z.code);
        if (want && z.ok) { const got = W.balance(a.s.tok) - b0; if (got !== pay) fail ||= `take pays ${got}, model ${pay}`; a.out += got; outflow += got; nav -= got; tot -= n; a.shares -= n; a.req -= n; a.lim = a.req === 0n ? 0n : a.lim - mo; } }
      else if (x >= 0.96 && status === 0 && i > 15) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); status = 1; }
      else if (x >= 0.94 && status === 1) { W.must(W.resolveIx(M)); status = 2; }
      if (!fail && (W.of(M, "buffer") !== nav || (tot !== 0n && total(W, l) !== tot) || W.of(M, "rewardAccrued") !== f || !W.conserved())) fail = `state: buffer ${W.of(M, "buffer")} model ${nav}, shares ${total(W, l)} model ${tot}, fees ${W.of(M, "rewardAccrued")} model ${f}, conserved ${W.conserved()}`;
    }
    // the end: resolved, paid out, everybody leaves; nothing but the locked shares' part stays
    if (!fail) { if (status === 0) { W.wait(Number(W.of(M, "maxStaleness")) + 1); W.must(W.windDownIx(M)); status = 1; } if (status === 1) { W.must(W.resolveIx(M)); status = 2; } resolved++; if (f > 0n) { const b = tot >= 2000n && !(process.env.KEEP === "1" && status === 2) ? (f * 1600n) / 10_000n : 0n; W.must(W.distributeIx(l, t)); nav += b; f = 0n; } W.wait(151);
      const dead = tot - S.reduce((a, s) => a + s.shares, 0n), nav0 = nav, tot0 = tot; const order = [...S].sort(() => r() - 0.5);
      for (const a of order) { if (a.shares === 0n) continue; const fair = (a.shares * nav0) / tot0; if (a.req !== a.shares) { if (a.req > 0n) W.must(C.insCancelWithdraw(W.insurance, { receipt: a.s.receipt.publicKey, owner: a.s.k.publicKey }), [a.s.k]); const z = W.send(a.s.ask(a.shares), [a.s.k]); if (!z.ok) { const y = forfeit(W, l, a.s); if (!y.ok) fail ||= `neither asks (${z.code}) nor gives up (${y.code})`; else { tot -= a.shares; a.shares = 0n; } continue; } }
        W.wait(1500); const b0 = W.balance(a.s.tok), z = W.send(a.s.take(a.shares), [a.s.k]); if (!z.ok) { const y = forfeit(W, l, a.s); if (!y.ok) fail ||= `stuck: take ${z.code}, forfeit ${y.code}`; else { tot -= a.shares; a.shares = 0n; } continue; } const got = W.balance(a.s.tok) - b0; nav -= got; tot -= a.shares; a.shares = 0n; if (got < fair || got > fair + BigInt(S.length)) fail ||= `leaves with ${got}, fair ${fair}`; }
      const left = W.of(M, "buffer"), deadPart = tot0 ? (dead * nav0) / tot0 : nav0; if (left < deadPart || left > deadPart + BigInt(S.length) + 1n) fail ||= `left ${left}, the locked shares' part ${deadPart}`; stay += left; }
    if (fail) { bad++; console.log(`seed ${seed}: ${fail}`); } void lost; void inflow; void outflow;
  }
  check("MODEL.every-step-as-the-model-to-the-unit", bad === 0 && steps > 0, `markets ${FROM} to ${TO}, ${steps} calls, ${resolved} to the end, ${bad} differ; ${[...kinds].map(([a, b]) => `${a} ${b}`).join(", ")}`);
});

part("LINES", () => {
  { // 508 at its exact value: total = 1000 * cash is taken, one share more is not; and the pool stays open for the next one
    for (const [over, want] of [[0n, true], [1n, false]] as [bigint, boolean][]) { const { W, l, M } = world(); W.stake(l, 50_000n + over); lose(W, M, 50n); const s = W.staker(l, 777n), z = W.send([s.new_, s.put()], [s.receipt, s.k]); check(`LINES.508-at-${total(W, l) - (z.ok ? s.shares() : 0n)}-shares-for-50`, z.ok === want && (want || z.code === 508), `${z.code}; ${total(W, l)} shares`); if (z.ok) check("LINES.still-open-behind-it", total(W, l) <= 1000n * W.of(M, "buffer")); }
  }
  { // 2,000 at its exact value
    for (const n of [1_999n, 2_000n]) { const { W, l, M } = world(); W.stake(l, n); fees(W, M, 100n * U); W.must(W.distributeIx(l, W.payees(l))); check(`LINES.2000-at-${n}`, W.of(M, "buffer") === n + (n >= 2_000n ? 16n * U : 0n), `${usd(W.of(M, "buffer"))}`); }
  }
  { // up to about 2^51 shares (row BIG goes near 2^64): many shares, a request, the end, an uncapped payout
    const { W, l, M } = world(), a = W.stake(l, 10n ** 13n), b = W.stake(l, 3n * 10n ** 12n); W.wait(151); let n = 0; for (; n < 3; n++) { lose(W, M, (total(W, l) + 999n) / 1000n); const s = W.staker(l, 10n ** 12n), z = W.send([s.new_, s.put()], [s.receipt, s.k]); if (!z.ok) { console.log(`  deposit ${n}: ${z.code}`); break; } }
    const T = total(W, l); W.must(a.ask(a.shares()), [a.k]); fees(W, M, 10n ** 12n); W.wait(Number(W.of(M, "maxStaleness")) + 1501); W.must(W.windDownIx(M)); W.must(W.resolveIx(M)); W.must(W.distributeIx(l, W.payees(l)));
    const nav = W.of(M, "buffer"), fair = (a.shares() * nav) / T, b0 = W.balance(a.tok), z = W.send(a.take(a.shares()), [a.k]); check("LINES.near-the-end-of-the-count", z.ok ? W.balance(a.tok) - b0 === fair : fair === 0n, `${T} shares (2^${T.toString(2).length - 1}), ${n} deposits after losses; ${usd(W.balance(a.tok) - b0)} of ${usd(fair)}`); void b;
  }
});

part("SPLIT", () => { // leaving in many small parts, or by several receipts, pays no more than in one go
  const run = (pieces: number) => { const { W, l, M } = world(), a = W.stake(l, 100_003n), b = W.stake(l, 77_777n); W.donate(24, M, 33_331n); W.wait(151); W.must(a.ask(a.shares()), [a.k]); W.wait(Number(W.of(M, "maxStaleness")) + 1501); W.must(W.windDownIx(M)); W.must(W.resolveIx(M)); const n = a.shares() as bigint, b0 = W.balance(a.tok); for (let i = 0; i < pieces; i++) W.must(a.take(i === pieces - 1 ? a.shares() : n / BigInt(pieces)), [a.k]); void b; return W.balance(a.tok) - b0; };
  const one = run(1), many = run(40); check("SPLIT.no-gain", many <= one && many >= one - 40n, `${one} in one go, ${many} in 40`);
});

part("P5", () => { // what it costs whoever is first in to bring the pool under the line, against what those who stay have
  let bad = 0, worst = 10n ** 9n; for (const first of [1_001n, 1_500n, 2_000n, 3_000n, 20_000n, 1_000_000n]) for (const gift of [1n * U, 1_000n * U]) for (const frac of [30n, 90n, 99n]) {
    const { W, l, M } = world(), e = W.stake(l, first); W.donate(24, M, gift); const nav = W.of(M, "buffer"), price = (nav * 1_000_000n) / total(W, l), x = (999n * price * frac) / 100n / 1_000_000n; if (x < 2n) continue; const v = W.staker(l, x), z = W.send([v.new_, v.put()], [v.receipt, v.k]); if (!z.ok) continue; W.wait(151);
    W.must(e.ask(e.shares()), [e.k]); W.wait(1501); const b0 = W.balance(e.tok); W.must(e.take(e.shares()), [e.k]); const cost = first + gift - (W.balance(e.tok) - b0), shut = total(W, l) < 2_000n; if (shut) { const ratio = (cost * 1000n) / x; if (ratio < worst) worst = ratio; if (cost < x) { bad++; console.log(`  first ${first}, gift ${usd(gift)}: costs ${usd(cost)}, shuts out ${usd(x)}, ${total(W, l)} shares`); } }
  }
  check("P5.costs-at-least-what-it-shuts-out", bad === 0 && worst < 10n ** 9n, `the least cost per stake ${Number(worst) / 1000}`);
});

part("MANY", () => { // the limit of that line (F5 of the council): many stakes that each round down to one share. What the rounding costs them goes to whoever is in: so the larger his own first stake, the less it costs him (council of 31 Dec, N3)
  for (const [first, most] of [[11_000n, 9n], [101_000n, 2n]] as [bigint, bigint][]) { const { W, l, M } = world(), e = W.stake(l, first), gift = first * 99_999n; W.donate(24, M, gift); let put = 0n; for (let i = 0; i < 999; i++) { const x = (2n * W.of(M, "buffer") - 1n) / total(W, l), v = W.staker(l, x); W.must([v.new_, v.put()], [v.receipt, v.k]); if (v.shares() !== 1n) throw new Error(`stake ${i} has ${v.shares()} shares`); put += x; }
    W.wait(151); W.must(e.ask(e.shares()), [e.k]); W.wait(1501); const b0 = W.balance(e.tok); W.must(e.take(e.shares()), [e.k]); const cost = first + gift - (W.balance(e.tok) - b0), had = W.of(M, "buffer"), worth = (999n * had) / total(W, l); fees(W, M, 100n * U); W.must(W.distributeIx(l, W.payees(l))); const shut = W.of(M, "buffer") === had;
    console.log(`NUM MANY, a first stake of ${usd(first)} and a gift of ${usd(gift)}: costs ${usd(cost)}; 999 stakes of one share put in ${usd(put)} and are worth ${usd(worth)}: ${usdPct(cost, worth)} of their worth`); check(`MANY.with-a-first-stake-of-${first}-it-costs-under-${most}-percent`, shut && total(W, l) === 1_999n && cost > 0n && cost * 100n < worth * most, usdPct(cost, worth)); }
  const { W, l, M } = world(), e = W.stake(l, 1_001n); W.donate(24, M, 100n * U); W.wait(151); W.must(e.ask(e.shares()), [e.k]); W.wait(1501); const b0 = W.balance(e.tok); W.must(e.take(e.shares()), [e.k]); const cost = 1_001n + 100n * U - (W.balance(e.tok) - b0);
  let put = 0n; for (let i = 0; i < 999; i++) { const x = (2n * W.of(M, "buffer") - 1n) / total(W, l), v = W.staker(l, x); W.must([v.new_, v.put()], [v.receipt, v.k]); if (v.shares() !== 1n) throw new Error(`stake ${i} has ${v.shares()} shares`); put += x; } const T = total(W, l), worth = (999n * W.of(M, "buffer")) / T;
  const had = W.of(M, "buffer"); fees(W, M, 100n * U); W.must(W.distributeIx(l, W.payees(l))); const shut = W.of(M, "buffer") === had; console.log(`NUM MANY: a gift that costs ${usd(cost)} keeps the fees from 999 stakes of one share each, which put in ${usd(put)} and are worth ${usd(worth)}: the cost is ${usdPct(cost, worth)} of their worth, ${usdPct(cost, put)} of what they put in`);
  check("MANY.999-stakes-of-one-share-are-under-the-line", shut && T === 1_999n, `${T} shares`); check("MANY.with-the-smallest-first-stake-it-costs-half-of-their-worth", cost * 100n >= worth * 49n, usdPct(cost, worth));
  const v = W.staker(l, (W.of(M, "buffer") * 11n) / (T * 10n)); W.must([v.new_, v.put()], [v.receipt, v.k]); fees(W, M, 100n * U); const h2 = W.of(M, "buffer"); W.must(W.distributeIx(l, W.payees(l))); check("MANY.one-more-share-ends-it", total(W, l) === 2_000n && W.of(M, "buffer") - h2 === 16n * U, usd(W.of(M, "buffer") - h2));
});

part("BIG", () => { // the count of shares near 2^64, written by hand: nothing wraps, everybody still leaves with their part
  const { W, l, M } = world(), a = W.stake(l, 10n ** 9n), b = W.stake(l, 10n ** 9n); W.wait(151); const T = (1n << 64n) - 5n, cash = 9n * 10n ** 18n, sa = T / 2n, sb = T - sa - 1000n;
  const at = (k: PublicKey, v: bigint) => { const d = W.data(k) as Buffer; for (let i = 0; i + 8 <= d.length; i += 8) if (d.readBigUInt64LE(i) === v) return i; throw new Error("not found"); };
  const pT = at(l.pool, total(W, l)), ra = at(a.receipt.publicKey, a.shares()), rb = at(b.receipt.publicKey, b.shares());
  W.patch(l.pool, (x: Buffer) => x.writeBigUInt64LE(T, pT)); W.patch(a.receipt.publicKey, (x: Buffer) => x.writeBigUInt64LE(sa, ra)); W.patch(b.receipt.publicKey, (x: Buffer) => x.writeBigUInt64LE(sb, rb)); lose(W, M, cash); fees(W, M, 9n * 10n ** 18n);
  const c = W.staker(l, 10n ** 12n), z = W.send([c.new_, c.put()], [c.receipt, c.k]); check("BIG.a-deposit-that-does-not-fit-is-refused", !z.ok && total(W, l) === T && W.of(M, "buffer") === cash, `${z.code}`);
  const q = W.send(a.ask(sa), [a.k]); check("BIG.asks", q.ok, `${q.code}`); W.wait(Number(W.of(M, "maxStaleness")) + 1501); W.must(W.windDownIx(M)); W.must(W.resolveIx(M)); W.must(W.distributeIx(l, W.payees(l))); W.must(b.ask(sb), [b.k]); W.wait(1501);
  const nav = W.of(M, "buffer") as bigint, x0 = W.balance(a.tok), y0 = W.balance(b.tok); W.must(a.take(sa), [a.k]); W.must(b.take(sb), [b.k]); const ga = W.balance(a.tok) - x0, gb = W.balance(b.tok) - y0; check("BIG.both-leave-with-their-part", ga === (sa * nav) / T && gb >= (sb * nav) / T && gb <= (sb * nav) / T + 1n && total(W, l) === 1000n, `${ga} and ${gb} of ${nav}; ${W.of(M, "buffer")} stays with 1,000 locked shares`);
});
finish("buffer-model");
