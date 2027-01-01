/**
 * Whole lists of a program's accounts of one size, at `confirmed`: read from the node, then kept as the node's own line tells each write in a confirmed block that leaves an account in the list. The orders feed asks for two of them each three seconds.
 *
 * A list is given from here only while nothing speaks against it (`why`); else the node is asked, as without this file, and what it says is where the next one begins:
 *   line    the node has not taken our subscription, or one of the two that watch it (`lines`), on the connection that is open now, or no slot was told since
 *   silent  no confirmed slot was told for SILENT ms
 *   behind  the newest slot of the line, or the slot of a list of the node, is more than BEHIND slots after what the line calls confirmed
 *   new     fewer than READS lists of different slots have been read since the line tells every write, or since a transaction called the System program: the paid node leaves accounts out of some lists, without an error
 *   old     the last one was read more than OLD slots, or OLD_MS, ago (a slow line makes few slots): the node is asked again for what no line told
 *   made    a successful transaction on the line of the transactions called the System program, as every one does that makes an account, more than GRACE slots ago, and no list of its slot or a later one was read
 *   overdue another line (`others`: every write as `processed`, and what the app publishes) knows an account, or a write of it, that is not here more than GRACE slots after it, however many writes came after that one
 * An account that is known and that a list of the node leaves out is asked for by its address before that list counts, unless the line has told it since.
 * No clock and no socket in here.
 */
export const SILENT = 3000, BEHIND = 16, READS = 3, OLD = 250, OLD_MS = 60_000, GRACE = 12, /** lists kept at once, and accounts asked for by address: the node takes no more in one question */ MOST = 8, MISSING = 100, /** slots after our subscription that a list has to be from */ AFTER = 4;
/** slots that wait for their news, the oldest first; of very many the first ones and the last */ const wait = (v, slot) => { if (v.length < 64) v.push(slot); else v[63] = slot; return v; };
const slotOk = (n) => Number.isSafeInteger(n) && n > 0;
/** does a transaction with these logs call the System program? Every one that makes an account does; a transfer does too */
export const makes = (logs) => Array.isArray(logs) && logs.some((x) => String(x).startsWith("Program 11111111111111111111111111111111 invoke"));
export class List {
  constructor(program, size) { Object.assign(this, { program, size, rows: new Map(), /** not in the list, and the slot of which that is known */ gone: new Map(), slot: 0, at: 0, late: false, line: 0, /** slots after the last list in which a transaction called the System program: it may have made an account */ made: [], /** by account: the slots of its writes that another line told and this one did not yet */ owed: new Map() }); this.down(); }
  /** is this account one of the list? */
  fits(a) { return a?.owner === this.program && a.lamports > 0 && Array.isArray(a.data) && typeof a.data[0] === "string" && Buffer.byteLength(a.data[0], "base64") === this.size; }
  /** the line is gone: nothing that was kept is given out before it has been read again */
  down() { this.sub = undefined; this.from = undefined; this.reads = 0; this.line++; }
  /** the node has taken the subscription; the first slot told after that says from when on it tells every write */
  up(sub) { this.sub = sub; this.from = undefined; }
  told(slot) { if (this.sub !== undefined) this.from ??= slot + AFTER; }
  /** No block has reached a slot more than BEHIND after the confirmed one (`most`): what is kept under one is not believed, and the node is asked again as for a new list */
  doubt(most) {
    let n = 0; for (const x of this.rows.values()) if (x.slot > most) { x.slot = 0; n++; }
    for (const [k, s] of this.gone) if (s > most) { this.gone.delete(k); n++; }
    for (const [k, v] of this.owed) { const w = v.filter((s) => s <= most); if (w.length === v.length) continue; n++; if (w.length) this.owed.set(k, w); else this.owed.delete(k); }
    const made = this.made.filter((s) => s <= most); if (made.length < this.made.length) { this.made = made; n++; } if (n) this.reads = 0;
  }
  /** another line tells a write of an account that is, or was, one of the list */
  heard(key, slot) { if (slotOk(slot) && slot > this.known(key)) this.owed.set(key, wait(this.owed.get(key) ?? [], slot)); }
  /** a successful transaction called the System program */
  makes(slot) { if (slotOk(slot) && slot > this.slot) wait(this.made, slot); }
  /** what became of this account is known until this slot */
  paid(key, slot) { const v = this.owed.get(key)?.filter((s) => s > slot); if (v?.length) this.owed.set(key, v); else this.owed.delete(key); }
  /** a write in a confirmed block */
  write(key, account, slot) { if (typeof key !== "string" || !slotOk(slot)) return; const has = Math.max(this.rows.get(key)?.slot ?? 0, this.gone.get(key) ?? 0); if (slot < has) return; this.paid(key, slot); if (this.fits(account)) { this.rows.set(key, { account, slot }); this.gone.delete(key); } else { this.rows.delete(key); this.gone.set(key, slot); } }
  /** until which slot is it known here what became of this account? */
  known(key) { const at = this.rows.get(key)?.slot ?? this.gone.get(key); return at === undefined ? -1 : Math.max(at, this.slot); }
  /** what speaks against giving the list from here; undefined: nothing. `others`: [key, slot] of each account of this program and size that another line knows, and of each account here as that line has it */
  why({ sure, sureAge, newest, now, lines }, others) {
    if (sure && sureAge < SILENT) this.doubt(sure + BEHIND);
    if (!lines || this.from === undefined) return "line"; if (!(sureAge < SILENT) || !sure) return "silent"; if (this.late || newest - sure > BEHIND) return "behind"; if (this.reads < READS) return "new"; if (sure - this.slot > OLD || !(now - this.at < OLD_MS)) return "old"; if (sure > this.made[0] + GRACE) return "made";
    for (const v of this.owed.values()) if (sure > v[0] + GRACE) return "overdue";
    for (const [k, s] of others) if (s > this.known(k) && sure > s + GRACE) return "overdue";
  }
  /** Is this an answer that can be kept from? (Its rows, or undefined) */
  static read(r) { const v = r?.value; return slotOk(r?.context?.slot) && Array.isArray(v) && v.every((x) => typeof x?.pubkey === "string" && Array.isArray(x.account?.data)) ? { slot: r.context.slot, value: v } : undefined; }
  /** the accounts that are known, and that a list of the node read at `slot` leaves out, unless the line has told them since */
  missing(slot, value, others) { const here = new Set(value.map((x) => x.pubkey)), out = new Set(); for (const [k, s] of [...others, ...[...this.rows].map(([k]) => [k, 0])]) if (!here.has(k) && !((this.rows.get(k)?.slot ?? 0) > slot) && !((this.gone.get(k) ?? -1) >= s)) out.add(k); return [...out]; }
  /** A list of the node and what became of those that it leaves out (`looked`: { slot, keys, value }). True: the list here is now at least as new as this one. `sure`: the slot that our line calls confirmed; `now`: the clock when the list was asked for */
  took({ slot, value }, looked, sure, now) {
    if (this.from === undefined || slot < this.from) return false; this.late = Math.max(slot, looked?.slot ?? 0) - sure > BEHIND; if (this.late) return false; if (sure) this.doubt(sure + BEHIND); /* (our line is late, or that slot is none: what is told from now on would look older than this list) */
    for (const x of value) this.write(x.pubkey, x.account, slot); looked?.keys.forEach((k, i) => this.write(k, looked.value[i], looked.slot));
    if (slot > this.slot) { this.slot = slot; this.at = now; this.reads = this.made.some((s) => s <= slot) ? 1 : this.reads + 1; this.made = this.made.filter((s) => s > slot); for (const k of [...this.owed.keys()]) this.paid(k, slot); } return slot === this.slot;
  }
  value() { return [...this.rows].map(([pubkey, x]) => ({ pubkey, account: x.account })); }
}
