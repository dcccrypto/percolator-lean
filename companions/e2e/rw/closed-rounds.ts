/**
 * As closed-looks.ts, but the three pushers GO ON POSTING at their own rhythm (key i at slots i*TICK/3 + n*TICK), as real ones do; there they fall silent after an agreement. Found by the review of 26 Dec: ops 16, 22 and 23 wanted a post that still
 * stood from the last agreement, the relay did not, and with looks every 50 slots the pool lost 60 to 80 %.
 * One person chooses the values. MODE=round: right after a look the newest post says the same as the oldest one that still stands (made 2/3 TICK before), all others lie 1.2 % and more apart. MODE=silent: nobody posts in the TICK slots after an agreement.
 * MODE=agree: they always agree. The keeper looks every EVERY slots (LEAST: random from LEAST): Crank, ops 21, 16, 22. Anybody cranks in every slot. The pool may not lose more than MOST percent (18.5): its stop, and one step of the mark.
 */
// @ts-ignore
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const N = (k: string, d: number) => Number(process.env[k] ?? d), list = (k: string, d: string) => (process.env[k] ?? d).split(",").filter(Boolean), f = (x: any) => (Number(x) / 1e6).toFixed(2), E0 = 50_000n * U, SLOTS = N("SLOTS", 1500), LEAST = N("LEAST", 0), TICK = N("TICK", 42), GAP = TICK / 3;
let bad = 0, runs = 0; const MOST = N("MOST", 18.5);
for (const every of list("EVERY", "5,25,50,75,150,300").map(Number)) for (const mode of list("MODES", "round,silent,agree")) for (const seed of list("SEEDS", "1").map(Number)) {
  const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, 100n * U, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, E0 / 10n);
  const A: Seat = W.sit(p, E0 * 2n), size = (): bigint => W.size(p, A), lim = (): bigint => W.feedOf(feed).limPrice, now = () => Number(W.slot);
  W.all(feed, 100n * U); W.must(W.priceIxs(p.l)); const pool0 = W.money(p.lp);
  { let q = (W.book(p).room * 98n) / 100n / 100n, r: any; for (let i = 0; i < 30; i++) { r = W.fast(A, { buys: true, qty: q }, { px: 100n * U }); if (r.ok) break; q = (q * 97n) / 100n; } if (!r.ok) throw new Error(`open ${r.code}`); }
  const crank = () => { if (W.markOf(p) !== lim()) W.send(W.priceIxs(p.l)); }, lost = () => (1 - Number(W.money(p.lp)) / Number(pool0)) * 100;
  const vals: bigint[] = [0n, 0n, 0n], post = (i: number, v: bigint) => { vals[i] = v; W.posts(feed, [0, 1, 2].map((k) => (k === i ? v : null))); };
  { let k = 0; for (let t = 0; t < 400 && !W.book(p).closeWinners; t++) { W.wait(GAP); post(k++ % 3, (lim() * 112n) / 100n); crank(); } }
  let z = seed; const rnd = () => { z = (Math.imul(z, 1664525) + 1013904223) >>> 0; return z / 4294967296; };
  const s0 = now(), m0 = Number(W.markOf(p)), l0 = lost(), first = s0 + N("START", 160), looks: number[] = [first]; while (looks[looks.length - 1] < s0 + SLOTS + 400) looks.push(looks[looks.length - 1] + (LEAST ? LEAST + Math.floor(rnd() * (every - LEAST + 1)) : every));
  let turn = 0, n16 = 0, n21 = 0, agreed = 0, lastAgg = -1000, quiet = 0; const no: Record<string, number> = {}, did = (k: string, r: any) => { if (!r.ok) no[`${k}:${r.code}`] = (no[`${k}:${r.code}`] ?? 0) + 1; return r.ok; };
  const far = (v: bigint, o: bigint[]) => o.every((x) => x === 0n || Math.abs(Number(v) / Number(x) - 1) > 0.009);
  while (now() < s0 + SLOTS && size() !== 0n && lost() < 80) {
    const t = now();
    if (looks.includes(t)) { crank(); if (did("21", W.closeWinner(A))) n21++; const k = W.seatOf(A); if (k.asked && did("16", W.settleAsk(A))) n16++; if (size() !== 0n) W.under(p, [A]); }
    if (size() === 0n) break;
    if ((t - s0) % GAP === 0 && t > s0) {
      const i = turn++ % 3, oldest = vals[(i + 1) % 3], others = [vals[(i + 1) % 3], vals[(i + 2) % 3]], next = looks.find((l) => l > t) ?? t + every, since = t - (looks.filter((l) => l <= t).pop() ?? s0), top = (lim() * 112n) / 100n;
      if (mode === "agree") { post(i, top); }
      else if (t >= first && t - lastAgg >= N("PAUSE", 130) && next - t > TICK && far(oldest, [others[1]])) { post(i, oldest); agreed++; lastAgg = t; }
      else if (mode === "silent" && t - lastAgg < 150 - TICK) { /* nothing */ }
      else { let v = top; for (const c of [1000n, 1012n, 988n, 1024n, 976n, 1036n]) { v = (top * c) / 1000n; if (far(v, others)) break; } post(i, v); }
    }
    W.wait(1); crank();
  }
  const left = size() !== 0n, end = lost(); runs++; if (process.env.VERBOSE) console.log(`ran  ROUNDS.${mode}.${every}`); if (end > MOST || !W.conserved()) { bad++; console.log(`FAIL ROUNDS.${mode}.${every}: the pool lost ${end.toFixed(1)} %`); }
  console.log(`ROUND ${mode} tick ${TICK} look every ${LEAST ? `${LEAST} to ` : ""}${every}${LEAST ? ` seed ${seed}` : ""}: stop at ${l0.toFixed(1)} %, mark ${f(m0)} -> ${f(W.markOf(p))}, ${left ? "STILL OPEN" : "closed"} after ${now() - s0} slots; pool lost ${end.toFixed(1)} %; op 21 ${n21} op 16 ${n16}; chosen agreements ${agreed}; conserved ${W.conserved()}; ${JSON.stringify(no)}`);
}
console.log(`closed-rounds: ${runs - bad} ok / ${bad} failed`); if (bad) process.exit(1);
