/** The book at the size the limits allow (council round 1, finding 7): 20,000 live orders of 2,000 seats. What a server does twice a second (the chain's news of every seat, due orders,
 *  expiry, the lists for peers) must not stop it: the old book read every order for every seat (4e7 reads a sweep) and took seconds. Orders are put in through the journal, which needs no signature check. */
import { Keypair } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import { Book } from "../resting/book.js";
import { MemJournal } from "../resting/journal.js";
import { LIMITS, USER_RULE, type Rec, type SeatView } from "../resting/types.js";
import { orderMessage } from "../client/orders.js";
import { Suite } from "./resting-world.js";

const S = new Suite("resting-load"), U = 1_000_000n, SEATS = 2000, PER = 10;
const j = new MemJournal(), seats = Array.from({ length: SEATS }, () => Keypair.generate().publicKey), key = Keypair.generate().publicKey, pf = Keypair.generate().publicKey;
for (const seat of seats) for (let n = 0; n < PER; n++) {
  const o: ord.Order = { seat, seq: ord.REST_BIT + BigInt(n), qty: ord.ALL, worst: 10n * U, buys: false, reduceOnly: true, madeSlot: 100n, lastSlot: 1_000_000n, resting: true, trigger: BigInt(20 + n) * U, above: false };
  j.recs.push({ k: "O", pool: "pool", order: Buffer.from(orderMessage(o)).toString("base64"), sig: Buffer.alloc(64, 1).toString("base64"), key: key.toBase58(), portfolio: pf.toBase58(), at: 1 } as Rec);
}
const view = (): SeatView => ({ exists: true, slot: 1000n, keys: [{ key, end: 1n << 60n }], wallet: key, restBase: ord.REST_BIT, restUsed: 0n, asked: false, position: 5n * U, sideOi: 1_000_000n * U });
let t = 0; const b = new Book({ me: 0, servers: 3, pool: "pool", rule: USER_RULE, limits: { ...LIMITS, perPool: 20_000 }, journal: j, now: () => t });
let t0 = Date.now(); b.replay(); const load = Date.now() - t0;
S.ok("20,000 orders are held", b.size() === SEATS * PER && b.seats().length === SEATS, `${b.size()}`);
t0 = Date.now(); for (const s of b.seats()) b.chain(s, view()); const chain = Date.now() - t0;
t0 = Date.now(); for (let r = 0; r < 8; r++) { t = 1000 * (r + 1); b.reading({ at: t, px: 15n * U, mark: 15n * U }); } const readings = Date.now() - t0;
t0 = Date.now(); for (let i = 0; i < 6; i++) { b.due(() => view()); b.expire(); b.held(); b.armed(); b.seats(); } const sweep = Date.now() - t0;
console.log(`replay ${load} ms; the news of ${SEATS} seats ${chain} ms; 8 readings ${readings} ms; 6 sweeps ${sweep} ms`);
S.ok("the news of every seat: under 200 ms (the old book: about 550)", chain < 200, `${chain} ms`); S.ok("eight readings: under 1.5 s", readings < 1500, `${readings} ms`); S.ok("six sweeps of due, expiry and lists: under 1.5 s", sweep < 1500, `${sweep} ms`);
t0 = Date.now(); for (const s of b.seats()) for (let n = 0; n < PER; n++) b.peerArmed(`${s}/${ord.REST_BIT + BigInt(n)}`, 1); const due = b.due(() => view()); const fire = Date.now() - t0;
S.ok("all 20,000 armed on two servers: they are all due, and it took under 1.5 s (the old book read every seat for every order: minutes)", due.length === SEATS * PER && fire < 1500, `${due.length} due in ${fire} ms`);
S.ok("the live count is right after all that", b.size() === SEATS * PER);
S.end();
