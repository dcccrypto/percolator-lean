// zz-lockfuzz.ts (from zz-lock33.ts): random strangers. SEEDS=from-to; each seed: a recipe of 1 to 6 moves that is repeated every step, now and then another one. RULE: at least 9 of the 18 are closed.
// can a stranger keep in an owner whose seat is bigger than the pool can carry? (council N1, aw-stuck-03, on the partial fills of c33)
// In every step the attacker goes first, then the owner acts: asks for all if the program lets them, then sends op 16 themselves. For each strategy of the attacker, price moves and worst prices.
import { OrderWorld, MAX, type GPool, type Seat } from "@litesvm/orderworld.js";
import { U } from "@litesvm/world.js";
import * as ord from "../../client/orders.js";
const f = (x: bigint) => (Number(x) / 1e6).toFixed(6);
const MOVES = ["fill", "part", "sfill", "sask", "sask-big", "mark", "sdrop", "smark"];
export function run(seed: number, fall: bigint, worstBps: bigint, steps = 60) {
  let x = seed * 2654435761 % 4294967296; const rnd = () => { x = (x * 1664525 + 1013904223) % 4294967296; return x / 4294967296; }, ri = (n: number) => Math.floor(rnd() * n);
  // mostly the four moves of a lock in any order (each may be missing), then something else in between
  const shuffle = (l: string[]) => { for (let i = l.length - 1; i > 0; i--) { const j = ri(i + 1); [l[i], l[j]] = [l[j], l[i]]; } return l; };
  const recipe = () => { const l = shuffle([rnd() < 0.7 ? "part" : "fill", "sfill", rnd() < 0.8 ? "sask" : "sask-big", "mark"].filter(() => rnd() < 0.93)); for (let k = ri(3); k > 0 && rnd() < 0.5; k--) l.splice(ri(l.length + 1), 0, MOVES[ri(MOVES.length)]); return l; }, rs = [recipe(), recipe()], apart = rnd() < 0.75, twice = rnd() < 0.3, change = rnd() < 0.4 ? 0.3 : 0, every = 1 + ri(3), start = rnd() < 0.8;
  const W: any = new OrderWorld(), p: GPool = W.user(10_000n * U, {}, {}, 100n * U, 10_000_000n * U);
  W.donate(24, p.l.market.publicKey, 5_000n * U);
  const mark = () => W.markOf(p) as bigint, size = (s: any) => W.size(p, s) as bigint;
  let turn = 0;
  const life = (px: bigint) => { W.wait(9); W.posts(p.src.key, [0, 1, 2].map((k) => (k === turn % 3 ? px : null))); turn++; W.must(W.priceIxs(p.l)); };
  const V: Seat = W.sit(p, 50_000n * U), S: Seat = W.sit(p, 500_000n * U), Lg: Seat = W.sit(p, 50_000n * U);
  for (const [s, b, q] of [[V, true, 18n], [Lg, true, 2n], [S, false, 20n]] as const) if (!W.fast(s, { buys: b, qty: q * U }, { px: 100n * U }).ok) throw new Error("open");
  while (mark() < 3_000n * U) W.step(p, 3_100n * U, 10);
  if (!W.fast(S, { buys: true, qty: 2n * U, ro: true }, { px: mark() }).ok) throw new Error("S leave");
  while (W.book(p).loss * 5n <= W.money(p.lp)) W.step(p, (mark() * 108n) / 100n, 10);
  if (!W.fast(Lg, { buys: false, qty: 2n * U - 1n, ro: true }, { px: mark() }).ok) throw new Error("L close");
  W.settle();
  const a = W.at(p), src = p.src.key, m0 = mark(), slot0 = W.slot;
  const fill = (s: Seat, part = false) => { const ix = ord.settleClose(a, { seat: s.seat, portfolio: s.pfl, relayCfg: p.l.oracleCfg.publicKey, price: src }); if (part) ix.data = Buffer.from([16, 1]); return ix; };
  const askIx = (s: Seat, q: bigint) => ord.askClose(a, { seat: s.seat, signer: s.key.publicKey, qty: q });
  const mark21 = (s: Seat) => ord.closeWinner(a, { seat: s.seat, portfolio: s.pfl });
  const fresh = (...s: Seat[]) => [...s.map((x) => W.refreshOf(x.pfl)), W.refreshOf(p.lp)];
  const codes: Record<string, number> = {}, note = (k: string, r: any) => { const x = `${k}:${r.ok ? "ok" : r.code}`; codes[x] = (codes[x] ?? 0) + 1; return r; };
  if (start) { if (!W.closeWinner(V).ok) throw new Error("CW0"); if (!W.send(askIx(S, 1n), [S.key]).ok) throw new Error("S ask0"); }
  const has0 = W.money(V.pfl) as bigint;
  let first = -1, step = 0;
  for (; step < steps && size(V) !== 0n; step++) {
    if (fall === 0n) life(m0); else W.step(p, (m0 * (10000n - fall * BigInt(step))) / 10000n, 9);
    const one: Record<string, () => any> = { fill: () => fill(V), part: () => fill(V, true), sfill: () => fill(S), sask: () => askIx(S, 1n), "sask-big": () => askIx(S, BigInt(1 + ri(3)) * U / 2n), mark: () => mark21(V), smark: () => mark21(S), sdrop: () => ord.dropClose(a, { seat: S.seat, signer: S.key.publicKey }) };
    const attack = () => { if (step % every) return; const r = rs[rnd() < change ? 1 : 0]; if (!apart) { note("att", W.send([...fresh(V, S), ...r.map((m) => one[m]())], [S.key])); return; } for (const m of r) note(m, W.send([...fresh(...(m[0] === "s" ? [S] : [V])), one[m]()], m[0] === "s" && m !== "sfill" && m !== "smark" ? [S.key] : [])); };
    attack();
    // the owner, after them: all, at any price, or with a worst price first and then at any price
    const worst = worstBps ? (mark() * (10000n - worstBps)) / 10000n : undefined, s = W.seatOf(V);
    if (s.askQty !== MAX) {
      let r = note("ask", W.ask(V, { qty: MAX, worst }));
      if (!r.ok && worst) r = note("ask-any", W.ask(V, { qty: MAX }));
      if (!r.ok) note("ask-2", W.ask(V, { qty: 2n * U }));
    } else if (worstBps && step % 4 === 3) note("widen", W.ask(V, { qty: MAX }));
    const b = size(V), r = note("own", W.settleAsk(V)); if (twice) attack();
    if (r.ok && size(V) < b && first < 0) first = W.slot - slot0;
  }
  const closed = 18n * U - size(V), pool = size({ pfl: p.lp } as any); if (!W.conserved()) { bad++; console.log("NOT CONSERVED", seed); }
  sum.push(Number(closed) / 1e6); if (closed < 9n * U) { bad++; console.log(`seed ${seed} LOCKED fall ${fall} worst ${worstBps}: closed ${f(closed)} of 18, pool ${f(pool)}; ${rs.map((r) => r.join("+")).join(" / ")}${change ? " mixed" : ""}${apart ? " one by one" : ""}${twice ? " before and after" : ""} every ${every}${start ? " started" : ""}; ${JSON.stringify(codes)}`); }
}
let bad = 0; const sum: number[] = [], [from, to] = (process.env.SEEDS ?? "1-20").split("-").map(Number);
for (let seed = from; seed <= to; seed++) { const [fall, worst] = ([[0n, 0n], [0n, 500n], [60n, 0n], [-60n, 500n]] as const)[seed % 4]; try { run(seed, fall, worst); } catch (e: any) { if (!/refused with 107/.test(e.message)) { console.log(seed, "threw", String(e.message).slice(0, 160)); } else sum.push(-1); } }
sum.sort((a, b) => a - b); console.log(`lockfuzz ${from}-${to}: ${bad} bad of ${sum.length}; closed least ${sum.filter((z) => z >= 0)[0]}, middle ${sum[sum.length >> 1]}, broke ${sum.filter((z) => z < 0).length}`); process.exit(bad ? 1 : 0);
