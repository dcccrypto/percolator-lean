// The watch of clock.mjs on made clocks: no process, no waiting for a real second. `node --test clock.test.mjs`
import { test } from "node:test"; import assert from "node:assert/strict"; import { running, watch } from "./clock.mjs";
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
/** a watch that looks each 5 ms at two clocks that a row moves by hand */
function made({ held = 0 } = {}) {
  const c = { day: 1_800_000_000_000, run: 5_000, said: [], held }; c.seen = watch((s) => c.said.push(s), { day: () => c.day, run: () => { const t = c.run; c.run += c.held; return t; }, every: 5 });
  /** both go on, and the time of day `jump` ms beside that */ c.pass = async (jump = 0) => { c.day += 1_000 + jump; c.run += 1_000; await sleep(30); }; return c;
}
test("a move of the time of day is said once, with its size, in both directions", async () => {
  const c = made(); await c.pass(); await c.pass(); assert.deepEqual(c.said, []); assert.deepEqual(c.seen, { count: 0, lastMs: 0, lastAt: null });
  await c.pass(-300); await c.pass(); await c.pass(); assert.equal(c.said.length, 1, `${c.said}`); assert.match(c.said[0], /time of day moved by -300 ms/); assert.deepEqual(c.seen, { count: 1, lastMs: -300, lastAt: new Date(1_800_000_000_000 + 3 * 1_000 - 300).toISOString() });
  await c.pass(60_000); await c.pass(); assert.equal(c.said.length, 2); assert.match(c.said[1], /by 60000 ms/); assert.equal(c.seen.count, 2); assert.equal(c.seen.lastMs, 60_000);
});
test("50 ms or less is not said, and many small moves do not add up to one", async () => {
  const c = made(); for (let i = 0; i < 6; i++) await c.pass(50); for (let i = 0; i < 6; i++) await c.pass(-50); assert.deepEqual(c.said, []); await c.pass(51); assert.equal(c.said.length, 1);
});
test("two readings with a hold-up between them are left out, and the next good one is compared with the last good one", async () => {
  const c = made(); await c.pass(); c.held = 400; c.day += 1_000; await sleep(30); assert.deepEqual(c.said, [], "a held-up reading was taken for a move"); c.held = 0; c.day = 1_800_000_000_000 + c.run - 5_000; await c.pass(); assert.deepEqual(c.said, []); c.held = 400; await c.pass(-300); c.held = 0; c.day = 1_800_000_000_000 + c.run - 5_000 - 300; await sleep(30); assert.equal(c.said.length, 1, `${c.said}`);
});
test("a look that begins held up takes the first good reading as its start", async () => {
  const c = made({ held: 400 }); await sleep(30); c.held = 0; await sleep(30); assert.deepEqual(c.said, []); await c.pass(-300); assert.equal(c.said.length, 1);
});
test("the running clock goes on with the machine's, never shows 0, and the time of day is no part of it", async () => {
  const day = Date.now, a = running(); Date.now = () => 0; try { await sleep(60); const d = running() - a; assert.ok(d >= 59 && d < 2_000, `${d}`); assert.ok(a >= 1_000_000_000, `${a}`); assert.ok(Number.isInteger(a)); } finally { Date.now = day; }
});
