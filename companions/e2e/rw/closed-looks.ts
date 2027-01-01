/**
 * How often must the keeper look at a pool that is past its stop? One seat holds as much as a side may, the price runs until the pool's stop with pushers that agree. After it the keeper looks at the slots of a
 * schedule only and does all that is due: Crank, ops 21, 16, 22. The first look comes START slots (160) after the stop, when its price is too old to close at. One person chooses every post, owns the seat and knows the whole schedule. Two pushers agree on a price 12 % further on:
 *  old    right after a look, on a post that is 75 slots old already (the oldest that the feed counts), so it is as old as it can be at the next look;
 *  drop   in the first slots after a close by the pool began; the person ends that close as soon as they may (op 17), begins the next one themselves (op 21), and sends op 21 again just before a look, so that the keeper's is refused;
 *  mix    as `old`, and they end the pool's close whenever they may.
 * Env: EVERY (slots between two looks, a list), LEAST (then each gap is random from LEAST to EVERY), DEAD (one gap of so many slots, after the third look), MODES, SEEDS, SLOTS, AT (a look comes with ops 16, 21 in this order: "16,21,16" or "21,16").
 */
// @ts-ignore a directory chosen by run.sh
import { OrderWorld, type GPool, type Seat } from "@litesvm/orderworld.js";
// @ts-ignore
import { U } from "@litesvm/world.js";
const N = (k: string, d: number) => Number(process.env[k] ?? d), list = (k: string, d: string) => (process.env[k] ?? d).split(",").filter(Boolean), f = (x: any) => (Number(x) / 1e6).toFixed(2), E0 = 50_000n * U, SLOTS = N("SLOTS", 1500), LEAST = N("LEAST", 0), DEAD = N("DEAD", 0), AT = list("AT", "21,16");
let worst = 0, open_ = 0, runs = 0;
for (const every of list("EVERY", "25").map(Number)) for (const mode of list("MODES", "old,drop,mix")) for (const seed of list("SEEDS", "1").map(Number)) {
  const W: any = new OrderWorld(), p: GPool = W.user(E0, {}, {}, 100n * U, 100_000_000n * U), feed = p.src.key; W.donate(24, p.l.market.publicKey, E0 / 10n);
  const A: Seat = W.sit(p, E0 * 2n), size = (): bigint => W.size(p, A), lim = (): bigint => W.feedOf(feed).limPrice, now = () => Number(W.slot);
  W.all(feed, 100n * U); W.must(W.priceIxs(p.l)); const pool0 = W.money(p.lp);
  { let q = (W.book(p).room * 98n) / 100n / 100n, r: any; for (let i = 0; i < 30; i++) { r = W.fast(A, { buys: true, qty: q }, { px: 100n * U }); if (r.ok) break; q = (q * 97n) / 100n; } if (!r.ok) throw new Error(`open ${r.code}`); }
  const crank = () => { if (W.markOf(p) !== lim()) W.send(W.priceIxs(p.l)); }, lost = () => (1 - Number(W.money(p.lp)) / Number(pool0)) * 100; let turn = 0; const post = (v: bigint) => { const i = turn++ % 3; W.posts(feed, [0, 1, 2].map((k) => (k === i ? v : null))); };
  for (let t = 0; t < 400 && !W.book(p).closeWinners; t++) { W.wait(9); post((lim() * 112n) / 100n); crank(); }
  let z = seed; const rnd = () => { z = (Math.imul(z, 1664525) + 1013904223) >>> 0; return z / 4294967296; }, looks: number[] = [now() + N("START", 160)]; while (looks[looks.length - 1] < now() + SLOTS + 400) looks.push(looks[looks.length - 1] + (DEAD && looks.length === 3 ? DEAD : LEAST ? LEAST + Math.floor(rnd() * (every - LEAST + 1)) : every));
  // `old`: the looks right after which they agree, the ones with the longest gaps first, 150 slots apart (the limiter lets 10 % through in that time)
  const plan: number[] = []; for (const i of looks.map((_, i) => i).slice(0, -1).sort((a, b) => looks[b + 1] - looks[b] - (looks[a + 1] - looks[a]) || a - b)) if (plan.every((t) => Math.abs(t - looks[i]) >= 150)) plan.push(looks[i]);
  const s0 = now(), m0 = Number(W.markOf(p)), l0 = lost(); let v = 0n, n16 = 0, n21 = 0, drops = 0, agreed = 0, began = -1, step = 0; const no: Record<string, number> = {}, did = (k: string, r: any) => { if (!r.ok) no[`${k}:${r.code}`] = (no[`${k}:${r.code}`] ?? 0) + 1; return r.ok; };
  while (now() < s0 + SLOTS && size() !== 0n && lost() < 75) {
    const t = now(), x = W.seatOf(A);
    if (looks.includes(t)) { crank(); for (const op of AT) { if (size() === 0n) break; const k = W.seatOf(A); if (op === "16" && k.asked && did("16", W.settleAsk(A))) n16++; if (op === "21" && did("21", W.closeWinner(A))) { n21++; if (!k.forced) { began = t; step = 0; } } } if (size() !== 0n) W.under(p, [A]); }
    if (size() === 0n) break; const next = looks.find((l) => l > t)! - t;
    if (mode !== "old" && x.forced && t > Number(x.askSlot) + 150 && W.drop(A).ok) { drops++; if (mode === "drop" && W.closeWinner(A).ok) { began = t; step = 0; } }
    else if (mode === "drop" && x.forced && t > Number(x.askSlot) + 115 && next <= 10) W.closeWinner(A);
    if (mode === "drop") { if (step === 0 && began >= 0 && t === began + 10) { v = (lim() * 112n) / 100n; post(v); step = 1; } else if (step === 1 && t === began + 24) { post(v); crank(); agreed++; step = 2; } }
    else if (plan.includes(t + 75)) { v = (lim() * 112n) / 100n; post(v); } else if (plan.includes(t) && v !== 0n) { post(v); crank(); agreed++; v = 0n; }
    W.wait(1); crank(); // anybody may crank
  }
  const left = size() !== 0n, end = lost(); runs++; worst = Math.max(worst, end); if (left) open_++;
  console.log(`LOOKS ${mode} every ${LEAST ? `${LEAST} to ` : ""}${every}${DEAD ? `, once dead for ${DEAD}` : ""}${LEAST ? ` seed ${seed}` : ""}: stop at ${l0.toFixed(1)} %, mark ${f(m0)} -> ${f(W.markOf(p))}, ${left ? "STILL OPEN" : "closed"} after ${now() - s0} slots; pool lost ${end.toFixed(1)} %; keeper op 21 ${n21} op 16 ${n16}; op 17 ${drops}; agreed ${agreed}; conserved ${W.conserved()}; ${JSON.stringify(no)}`);
}
console.log(`ALL LOOKS ${process.env.EVERY} least ${LEAST} dead ${DEAD}: ${runs} runs, the pool lost at most ${worst.toFixed(1)} %, still open ${open_}`);
