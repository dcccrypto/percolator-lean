/**
 * Which call goes to the node next. The relay has CAP calls a second for everything, and this is the one place that gives them out.
 * Order: a fill's first post (closes before openings, and within each the seat that has had the fewest in the last ten seconds, so that nobody fills the line for the others), then reads and questions (one in four at least, while any wait), then a fill that the node has lost, then repeats, and those only while RESERVE calls are left for first posts.
 * A fill is repeated from AGAIN ms after its post, each EVERY ms, until it is known as confirmed or the servers have stopped handing it over. No word of it counts as "not confirmed".
 * No clock and no socket in here: `now` comes from outside, and `next()` says what to send.
 */
import bs58 from "bs58";
export const AGAIN = 1200, EVERY = 400, /** a first post that has waited so long comes too late to land */ STALE = 1200, /** the servers hand a fill over each 150 ms, and each 900 ms after its news */ WANTED = 1000, /** slots that a fill can land in, less the one it needs */ LIFE = 9, RESERVE = 20, /** calls without an answer */ OWED = 20, /** the gateway ends a call by then */ GONE = 12_000, PROBE = 500, ASK = 400, /** without a word for so long, a fill is worth a question. On devnet nine of ten are confirmed by then */ OVERDUE = 1000, /** what the node has lost goes this often while there is room */ SOON = 200, KEEP = 10_000, MOST = 5_000;
const TAG = Buffer.from("PLORDER1");
/** a transaction's name, and the seat and number of the order in it; undefined: not a transaction */
export function nameOf(raw) {
  let b; try { b = Buffer.from(String(raw), "base64"); } catch { return; } if (b.length < 66 || b[0] < 1 || b[0] > 8 || b.length < 1 + 64 * b[0]) return;
  const i = b.indexOf(TAG); if (i < 0 || b.length < i + 72) return { sig: bs58.encode(b.subarray(1, 65)), order: "", seat: "", close: false };
  return { sig: bs58.encode(b.subarray(1, 65)), order: b.subarray(i + 8, i + 48).toString("hex"), seat: b.subarray(i + 8, i + 40).toString("hex"), close: (b[i + 64] & 2) === 2 };
}
export class Posts {
  constructor({ cap = 30, burst = 60, now }) {
    Object.assign(this, { cap, burst, now, room: burst, at: now(), fills: new Map(), orders: new Map(), /** first posts of a seat that went out, by time */ seats: new Map(), reads: [], owed: new Set(), turn: 0, probed: 0, asked: 0, slot: 0, n: { first: 0, again: 0, lost: 0, stale: 0, confirmed: 0, refused: 0, late: 0 } });
  }
  /** a server hands a fill over. Returns its name at once; false: there is no room to keep it */
  hand(raw, body) {
    const id = nameOf(raw); if (!id) return; const t = this.now(), x = this.fills.get(id.sig); if (x) { x.wanted = t; return id.sig; } if (this.fills.size >= MOST) return false;
    const before = id.order && this.orders.get(id.order); if (id.order && !before) this.orders.set(id.order, { born: t, at: t }); if (before) before.at = t;
    this.fills.set(id.sig, { sig: id.sig, body, order: id.order, seat: id.seat, close: id.close, /** another fill of this order is here: it goes after every order's first */ second: !!before, born: before ? before.born : t, came: t, slot: this.slot, wanted: t, sent: 0, last: 0, over: false, lost: false, known: false }); return id.sig;
  }
  /** a read or a question; resolves when it may go, and throws after `most` ms */
  read(most = 5000) { return new Promise((ok, no) => this.reads.push({ at: this.now(), most, ok, no })); }
  /** what the chain says of a fill: confirmed, or refused in a confirmed block */
  confirmed(sig, err) { const x = this.fills.get(sig); if (!x || x.over) return; x.over = true; this.n[err ? "refused" : "confirmed"]++; }
  /** the node was asked: it knows the fill, or it does not (then it has lost it, or never had it) */
  status(sig, s) { const x = this.fills.get(sig); if (!x || !x.sent) return; if (s && (s.confirmationStatus === "confirmed" || s.confirmationStatus === "finalized")) return this.confirmed(sig, s.err); x.known = !!s; if (s) x.lost = x.missing = false; else if (this.now() - x.last > 800) x.lost = x.missing = true; /* stays so over the next posts, until the node knows it: they may fall into the same dropped blocks, and at 0.24 s a slot there is no time to ask first */ }
  /** the post did not reach the node: it goes again soon */
  failed(sig) { const x = this.fills.get(sig); if (!x || x.over) return; x.fails = (x.fails ?? 0) + 1; if (x.fails <= 3) { x.lost = true; x.failed = this.now(); } }
  alive(x, t) { return !x.over && t - x.wanted < WANTED && !(this.slot && x.slot && this.slot > x.slot + LIFE); }
  /** fills that are overdue: one question for all of them, at most each ASK ms. What the node does not know stood in a dropped block, and has about a second left to land */
  question() {
    const t = this.now(); if (t - this.asked < ASK) return []; const v = [...this.fills.values()].filter((x) => x.sent && this.alive(x, t)); if (!v.some((x) => t - x.last >= OVERDUE || t - x.sentAt >= AGAIN)) return [];
    this.asked = t; return v.sort((a, b) => a.sentAt - b.sentAt).slice(0, 250).map((x) => x.sig);
  }
  /** a call has gone out; the function that it returns says that its answer is here */
  out() { const c = { at: this.now() }; this.owed.add(c); return () => { this.owed.delete(c); /* the node answers: what was asked long before is lost, it holds no place */ for (const y of this.owed) if (c.at - y.at > 2000) this.owed.delete(y); }; }
  /** the next thing to send: { fill, why } or { read }; undefined: nothing now */
  next() {
    const t = this.now(); this.room = Math.min(this.burst, this.room + ((t - this.at) / 1000) * this.cap); this.at = t;
    while (this.reads.length && t - this.reads[0].at > this.reads[0].most) { this.n.late++; this.reads.shift().no(new Error("over the cap")); }
    if (this.room < 1) return; for (const y of this.owed) if (t - y.at > GONE) this.owed.delete(y);
    if (this.owed.size >= OWED) { if (t - this.probed < PROBE) return; } // the node, or the gateway before it, does not answer: now and then one call finds out
    const got = this.pick(t); if (!got) return; if (this.owed.size >= OWED) this.probed = t; this.room -= 1; return got;
  }
  had(seat, t) { const v = this.seats.get(seat); if (!v) return 0; while (v.length && t - v[0] > 10_000) v.shift(); return v.length; }
  /** does x go before y? */
  before(x, y, t) { if (x.close !== y.close) return x.close; const a = this.had(x.seat, t), b = this.had(y.seat, t); return a !== b ? a < b : x.born < y.born; }
  pick(t) {
    let first, lost, again; for (const x of this.fills.values()) {
      if (!this.alive(x, t)) continue;
      if (!x.sent) { if (t - x.born > STALE && !x.second) { x.over = true; this.n.stale++; continue; } if (!x.second) { if (!first || this.before(x, first, t)) first = x; } else if (!lost || (x.close && !lost.close) || (x.close === lost.close && x.came < lost.at)) { lost = x; lost.at = x.came; } continue; }
      if (x.lost && t - x.last >= (x.failed === undefined && this.room <= RESERVE ? EVERY : SOON)) { if (!lost || (x.close && !lost.close) || (x.close === lost.close && x.last < lost.at)) { lost = x; lost.at = x.last; } continue; }
      if (t - (x.sent === 1 ? x.sentAt : x.last) >= (x.sent === 1 ? AGAIN : EVERY) && (!again || x.sent < again.sent || (x.sent === again.sent && x.last < again.last))) again = x;
    }
    if (this.reads.length && (!first || this.turn % 4 === 3)) { this.turn++; const r = this.reads.shift(); r.ok(); return { read: true }; }
    const go = (x, why) => { this.turn++; x.sent++; x.last = t; x.sentAt ??= t; x.lost = !!x.missing; x.failed = undefined; this.n[why]++; return { fill: x, why }; };
    if (first) { if (first.seat) this.seats.set(first.seat, [...(this.seats.get(first.seat) ?? []), t]); return go(first, "first"); } if (lost) return go(lost, "lost"); if (again && this.room > RESERVE) return go(again, "again");
  }
  clean() { const t = this.now(); for (const [k, x] of this.fills) if (t - x.wanted > KEEP) this.fills.delete(k); for (const [k, x] of this.orders) if (t - x.at > KEEP) this.orders.delete(k); for (const k of this.seats.keys()) if (!this.had(k, t)) this.seats.delete(k); }
}
