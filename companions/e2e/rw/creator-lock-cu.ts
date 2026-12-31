/** Compute units of the transactions that the creator's lock touches; run it once with the old risk_controller.so and once with the new one (RISK_SO). The addresses are random and the search for one costs
 *  1,500 units a try, so the smallest of N pools counts. NUM lines: name, units of the whole transaction. */
import { Case, U, rc } from "./empty-kit.js";
import { World } from "../litesvm/world.js";
const N = Number(process.env.N ?? 12), min = new Map<string, number>(), put = (k: string, r: any) => { if (r?.ok) min.set(k, Math.min(min.get(k) ?? Infinity, Number(r.cu))); else min.set(`${k} (refused ${r?.code})`, Number(r?.cu ?? 0)); };
const send = World.prototype.send;
World.prototype.send = function (ixs, signers) { const r = send.call(this, ixs, signers), one = [ixs].flat(); if (one.some((x) => x.data.length === 232 && x.data[0] === 0)) put("op 0", r); return r; };
for (let i = 0; i < N; i++) {
  const c = new Case({ pool: 50_000n * U, stakes: [500n * U] }), W = c.W, px = () => W.markOf(c.p) as bigint, lock = rc.lockOf?.(W.data(c.p.rcfg)) ?? null;
  const s = Array.from({ length: 7 }, (_, k) => c.sit(`s${k}`, 2_000n * U));
  put("fill, opens", W.fast(s[0], { buys: true, qty: U }, { px: px() })); put("fill, larger", W.fast(s[0], { buys: true, qty: U }, { px: px() })); put("fill, closes", W.fast(s[0], { buys: false, qty: 2n * U, ro: true }, { px: px() }));
  for (const x of s) W.fast(x, { buys: true, qty: U }, { px: px() });
  put("op 22, 1 healthy seat", W.under(c.p, s.slice(0, 1))); put("op 22, 7 healthy seats", W.under(c.p, s));
  if (lock) { put("op 5, before the end (refused)", c.lpOut(1n)); put("op 24", W.send(rc.notice(W.rc, { cfg: c.p.rcfg, creator: c.C.publicKey }), [c.C])); W.days(7); W.step(c.p, px(), 2); put("op 22 after the end, 1 seat", W.under(c.p, s.slice(0, 1))); put("op 22 after the end, 6 seats", W.under(c.p, s.slice(1))); }
  else for (const x of s) W.fast(x, { buys: false, qty: U, ro: true }, { px: px() });
  put("op 5", c.lpOut(1_000n * U));
}
for (const [k, v] of min) console.log(`NUM ${k}: ${v}`);
