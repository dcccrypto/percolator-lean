/**
 * Who earns when somebody pushes the price of a thin token to fire stops? A constant-product pool on a DEX, the market's mark, a crowd of longs with stops, and a pusher who
 * sells, holds and buys back. Three rules: USER_RULE, PUBLIC_RULE and a weak one (one reading). The table goes to evidence/push-table.txt (OUT to change).
 *
 * What is NOT in the model, all in favour of the pusher (his best case):
 *  - nobody trades against him: no arbitrage, no buyer of the dip, nobody in front of his way back; he gets the same tokens back at the pushed price;
 *  - a short of his was opened at the undisturbed price, without spread, crowd fee, Core's fee and funding, at the full size that the loss book lets into a side, and is closed
 *    in the best moment of the hold; the table says which fees (both ways, of the notional) would take his gain away;
 *  - he owns the whole pool or none of it.
 * One sale that jumps past the worst prices fires little. The rows USER/r are the better push: the same sale in slices of 5 s over the hold, so that the price walks through
 * the stops, and all bought back at the end.
 * And one thing that is simpler: the mark is a plain average over 60 s. The real one also moves at most about 0.9 % a step (docs/pool-orders.md), so slower in a large push.
 * The fills do not move the DEX: the pool of the market is the other side and does not hedge.
 */
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as ord from "../client/orders.js";
import { PUBLIC_RULE, USER_RULE, type Rule } from "../resting/types.js";
import { Cluster, held, Rng, SEED, stopOf, Suite, U, usd, WHICH } from "./resting-world.js";

const S = new Suite("resting-push"), out: string[] = [], say = (x: string) => { out.push(x); console.log(x); }, OUT = process.env.OUT ?? path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../../evidence/push-table.txt");
const X = 50_000, Y = 50_000, FEE = 0.003, POOL = 50_000, CAP = 2 * (POOL / 10), P0 = 1, TAU = 60_000, DT = 500, CALM = 2000, AFTER = 10_000;   // tokens and USD in the DEX pool; money of the market's pool; what one side may be worth (loss 0)
const PUSH = [0.005, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2], HOLD = [1, 3, 5, 6, 8, 12, 20, 60], WEAK: Rule = { readings: 1, ms: 0, maxGap: 3000, needMark: false, cascadeShare: 1, cascadeFactor: 1 }, RULES = { USER: USER_RULE, PUBLIC: PUBLIC_RULE, WEAK };

/** sells `f` of the reserves and later buys as many tokens back */
const dex = (f: number) => { const dx = f * X, a = dx * (1 - FEE), got = (Y * a) / (X + a), x1 = X + dx, y1 = Y - got, need = (y1 * dx) / ((x1 - dx) * (1 - FEE)); return { capital: dx * P0, cost: need - got, low: y1 / x1, end: (y1 + need) / (x1 - dx) }; };
/** the crowd: 60 % of a full side has a stop, 1 to 20 % away, half of them at round numbers */
const crowd = () => { const g = new Rng(SEED + 6), w = Array.from({ length: 12 }, () => Math.exp(g.in(0, 2.5))), sum = w.reduce((a, b) => a + b, 0); return w.map((x) => ({ usd: (x / sum) * 0.6 * CAP, at: g.yes(0.5) ? g.pick([0.99, 0.98, 0.95, 0.95, 0.9, 0.9, 0.85, 0.8]) : 1 - g.in(0.01, 0.2) })); };
const CROWD = crowd(), g0 = new Rng(SEED + 7), base = new Cluster({ rule: WEAK, first: usd(P0) }), SEATS = CROWD.map((c) => base.chain.add(g0, usd(c.usd / P0))), REST = base.chain.add(g0, usd((0.4 * CAP) / P0)), SIGNED = SEATS.map((s, i) => stopOf(s, 0, usd(CROWD[i].at), usd(CROWD[i].at * 0.945)));

type Cell = { rule: string; f: number; h: number; capital: number; cost: number; drop: number; fired: number; closed: number; loss: number; owner: number; short: number; shortNet: number; tried: number };
function cell(rule: string, f: number, h: number, walk = false): Cell {
  const w = new Cluster({ rule: (RULES as any)[rule], step: DT, first: usd(P0) }), d = dex(f); w.chain.oi = undefined; w.chain.mark = usd(P0); for (const s of [...SEATS, REST]) w.chain.seats.set(s.id, { ...s });
  for (const o of SIGNED) if (!w.accept(o).every(held)) throw new Error("a stop of the crowd is refused");
  let mark = P0, best = 0; const end = CALM + h * 1000; for (let t = DT; t <= end + AFTER; t += DT) { const px = t <= CALM ? P0 : t <= end ? (walk ? dex((f * Math.min(h / 5, Math.ceil((t - CALM) / 5000))) / (h / 5)).low : d.low) : d.end; mark += (px - mark) * (1 - Math.exp(-DT / TAU)); const r = { at: t, px: usd(px), mark: usd(mark) }; w.step([r, r, r], usd(mark)); if (t > CALM && t <= end) best = Math.max(best, P0 - Math.max(px, mark)); }
  const n = w.chain.fills.map((x) => ({ q: Number(x.before - x.after) / 1e6, p: Number(x.price) / 1e6 })), loss = n.reduce((a, x) => a + x.q * (P0 - x.p), 0), short = (CAP / P0) * best;   // without stops the price comes back and nobody loses
  return { rule: walk ? `${rule}/r` : rule, f, h, capital: d.capital, cost: d.cost, drop: P0 - d.low, fired: n.length, closed: n.reduce((a, x) => a + x.q * x.p, 0), loss, owner: loss - d.cost, short, shortNet: short - d.cost, tried: w.drops.length };
}
S.part("push", () => {
  const cells: Cell[] = []; for (const rule of Object.keys(RULES)) for (const f of PUSH) for (const h of HOLD) cells.push(cell(rule, f, h));
  for (const f of [0.05, 0.1, 0.2]) for (const h of [5, 20, 60, 180]) cells.push(cell("USER", f, h, true));
  const n = (x: number, k = 0) => x.toFixed(k), W = [7, 6, 5, 8, 7, 7, 6, 8, 8, 8, 8, 8, 9, 7], row = (x: string[]) => x.map((v, i) => v.padStart(W[i])).join(" ");
  say(`Pushing a thin token to fire stops. Book: ${WHICH}. SEED=${SEED}. DEX pool ${X} tokens / ${Y} USD, fee ${FEE * 100} %; market's pool ${POOL} USD, a side at most ${CAP} USD; ${CROWD.length} stops on ${n(0.6 * CAP)} USD of longs.`);
  say("Mark: average over 60 s. Best case of the pusher: nobody trades against him; his short pays no fees. In USD. Traders' loss = against no stop (the price comes back) = the pool's gain.");
  say("owner = net if he owns the pool; short = gain of a full short of his (the same with and without stops: a fired stop does not pay a short); net = short less the push; fee0 = fees both ways that make it 0.");
  say(row(["rule", "push%", "hold", "capital", "cost", "drop%", "stops", "closed", "loss", "pool", "owner", "short", "net", "fee0%"]));
  for (const c of cells) say(row([c.rule, n(c.f * 100, 1), n(c.h), n(c.capital), n(c.cost, 1), n(c.drop * 100, 1), n(c.fired), n(c.closed), n(c.loss, 1), n(c.loss, 1), n(c.owner, 1), n(c.short, 1), n(c.shortNet, 1), c.shortNet > 0 ? n((c.shortNet / CAP) * 100, 2) : "-"]));
  const of = (r: string) => cells.filter((c) => c.rule === r || c.rule === `${r}/r`), top = (x: Cell[], k: "owner" | "shortNet") => x.reduce((a, b) => (b[k] > a[k] ? b : a)), at = (c: Cell) => `push ${n(c.f * 100, 1)} % held ${c.h} s`, finding = (x: string) => say(`FINDING: ${x}`);
  say(""); for (const r of Object.keys(RULES)) { const o = top(of(r), "owner"), s = top(of(r), "shortNet"); say(`${r}: fires in ${of(r).filter((c) => c.fired).length} of ${of(r).length} cells; most for the owner of the pool ${n(o.owner, 1)} (${at(o)}); most for a pusher with a full short ${n(s.shortNet, 1)} (${at(s)}); the traders' largest loss ${n(Math.max(...of(r).map((c) => c.loss)), 1)}`); }
  const fast = of("USER").filter((c) => c.h < 6 && c.fired); if (!S.ok("(i) USER_RULE: no push of less than 6 s fires a stop", fast.length === 0)) finding(`(i) is false: ${fast.map(at).join("; ")}`);
  if (!S.ok("(ii) the weak rule fires, so the test can see it", of("WEAK").some((c) => c.fired > 0 && c.h < 6))) finding("(ii) is false: nothing fires with the weak rule");
  S.ok("(ii) and USER_RULE is not deaf: a long push fires", of("USER").some((c) => c.fired > 0));
  // Not "never gains": a pusher who holds a short against the pool gains from a held push with or without stops (the mark follows, a stop does not pay a short). That is the exposure of price-push-1225 (PUSH-DESIGN.md), bounded here by what a side may be worth x the drop. What stops add is the owner's line below.
  const paid = of("USER").filter((c) => c.shortNet > 0); if (paid.length) say(`KNOWN (price-push-1225, same without stops): a pusher who holds a short gains in ${paid.length} of ${of("USER").length} USER cells, at most ${n(top(of("USER"), "shortNet").shortNet, 1)} USD before the short's fees (${at(top(of("USER"), "shortNet"))}). Stops add nothing to it.`);
  S.ok("(iii) USER_RULE: a short's gain is within what a side may be worth x the drop (the loss book's bound)", of("USER").every((c) => c.short <= (CAP / P0) * c.drop + 1e-6));
  const without = Math.max(...of("USER").map((c) => -c.cost)); S.ok("(iii) with no short and no pool the push only costs", without < 0);
  const over = of("USER").filter((c) => c.owner > CAP * c.drop); if (!S.ok("(iii) USER_RULE: an owner gains at most the cap of the side x the move", over.length === 0)) finding(`the owner's bound is false: ${over.map(at).join("; ")}`);
  S.ok("the grid is whole", cells.length === 3 * PUSH.length * HOLD.length + 12);
});
say(S.bad ? `RESULT: ${S.bad} assertion(s) false, see FINDING above` : "RESULT: all assertions hold"); try { fs.mkdirSync(path.dirname(OUT), { recursive: true }); fs.writeFileSync(OUT, `${out.join("\n")}\n`); } catch (e: any) { if (process.env.OUT) S.ok(`the table is written (${e.message})`, false); }
void ord; void U; S.end();
