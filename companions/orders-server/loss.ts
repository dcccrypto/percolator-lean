/**
 * When a pool has lost too much, the price servers take no new positions until its owner says go on (docs/pool-stop.md). No network here.
 * The program's own book forgets a tenth of the pool a day, so somebody who pushes a thin token can take a tenth a day. This one forgets nothing for seven days.
 *
 * What is measured: a pool like a fund. `idx` is what one dollar that was in the pool at the start is worth now. Only trading moves it:
 *   - the pool's contracts x the move of Core's counters (mark and funding), whoever holds the other side;
 *   - what a fill paid the pool: what its money rose by beside that, at most `BAND` of the contracts that changed hands (Core fills nothing further from the mark).
 * More money than that came from somebody who paid it in: it changes what the next loss is measured against, never `idx`. So a deposit or a gift can not hide a loss.
 * Less money is a loss, unless nobody holds a position: only then does the program let the owner take money out (1036).
 * All of it is read from the accounts. Nothing is taken from logs: anybody can write a line into a transaction that names the pool.
 * `best`: the highest `idx` of the last seven days, but a gain counts only once the position is closed. Else a push and back would leave a high that never was
 * money, and an honest market would stop for nothing. A loss counts at once, at the mark.
 */
import { PublicKey } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";

const HOUR = 3_600_000, /** one contract x Core's scale of its counters */ UNIT = 1e10, /** Core's band round the mark */ BAND = 0.1, /** nothing was heard for this long: whatever is missing then is a loss, also if it was the owner */ DEAF_MS = 90_000;
export type Rule = { /** stop at this share under the best */ line: number; /** open again by itself when the pool has won back to this share under it */ back: number; /** hours that the best is remembered */ hours: number; /** a side may be worth this many times what is left to the line; 0: no such limit */ room: number };
export const RULE: Rule = { line: 0.1, back: 0.08, hours: 168, room: 2 };
/** What the chain says about the pool now. `money`: capital, locked margin and gains, booked or not, in atoms. `raw`: contracts of its leg, long > 0; `entry`: Core's counter at its last settlement; `open`: contracts that anybody holds, both sides */
export type Look = { money: bigint; raw: bigint; entry: bigint; kLong: bigint; kShort: bigint; mark: bigint; open: bigint; slot: bigint; /** this machine's clock, ms */ at: number };
export type Stop = { /** when, ms */ at: number; /** the slot in which it stopped */ slot: number; /** the best that counts until it opens again */ best: number };
export type Saved = { v: 1; idx: number; gain: number; last: Look | null; tops: [number, number][]; stop: Stop | null; said: string };

export class Loss {
  /** what a dollar of the start is worth */ private idx = 1; /** what the open position has won so far, atoms */ private gain = 0;
  private last: Look | null = null; private tops: [number, number][] = []; private stop: Stop | null = null; /** slot of the last go-on */ private said = 0n;
  constructor(readonly rule: Rule = RULE) {}

  /** `lost`: what the program's own book still remembers when nothing is known here (a new server, a lost file): the pool begins that much under its best */
  begin(x: Look, lost = 0n) { if (this.last) return; this.last = x; const m = Number(x.money), l = Number(lost); this.tops = [[Math.floor(x.at / HOUR), m > 0 ? 1 + l / m : 1]]; this.judge(x); }
  /** a new state of the pool or its market */
  see(x: Look) {
    const o = this.last; if (!o) return this.begin(x); if (x.at < o.at) x = { ...x, at: o.at }; // the clock was set back
    const k = (l: Look, long: boolean) => Number(long ? l.kLong : l.kShort), long = o.raw > 0n, a = Number(o.raw < 0n ? -o.raw : o.raw), b = Number(x.raw < 0n ? -x.raw : x.raw); let won = 0;
    if (o.raw !== 0n) {
      const same = x.raw !== 0n && x.raw > 0n === long, from = k(o, long), to = k(x, long);
      if (x.raw === o.raw) this.gain += won = (a * (to - from)) / UNIT;
      else { // settled in between, at `entry`: the old size until there, the new one from there on. A state of a block that was dropped can name an older counter: not further than the two that we know
        const mid = same ? Math.min(Math.max(Number(x.entry), Math.min(from, to)), Math.max(from, to)) : to, one = (a * (mid - from)) / UNIT, two = same ? (b * (to - mid)) / UNIT : 0;
        this.gain += one; if (!same) this.gain = 0; else if (b < a) this.gain *= b / a; this.gain += two; won = one + two;
      }
    } else this.gain = 0;
    const moved = (Math.abs(Number(x.raw - o.raw)) * Number(x.mark)) / 1e6, rest = Number(x.money - o.money) - won, out = x.open === 0n && x.at - o.at <= DEAF_MS;
    won += rest >= 0 ? Math.min(rest, moved * BAND) : out && -rest > moved * BAND ? 0 : rest;
    const before = Math.max(Number(x.money) - won, 1); if (won !== 0) this.idx *= Math.max(1e-9, 1 + Math.max(-1, won / before));
    this.last = x; this.judge(x);
  }
  /** without the gains of a position that is still open */
  private get sure() { const m = Number(this.last?.money ?? 0n); return m > 0 ? this.idx * (1 - Math.min(1, Math.max(0, this.gain) / m)) : this.idx; }
  private judge(x: Look) {
    const h = Math.floor(x.at / HOUR), t = this.tops[this.tops.length - 1], s = this.sure; if (t && t[0] >= h) t[1] = Math.max(t[1], s); else this.tops.push([h, s]);
    while (this.tops.length > 1 && this.tops[0]![0] <= h - this.rule.hours) this.tops.shift();
    if (this.stop) { if (this.idx >= this.stop.best * (1 - this.rule.back)) this.stop = null; } else if (this.idx < this.best * (1 - this.rule.line)) this.stop = { at: x.at, slot: Number(x.slot), best: this.best };
  }
  get best() { return this.stop?.best ?? this.tops.reduce((a, [, v]) => Math.max(a, v), 0); }
  /** the pool is this far under its best, 0 to 1 */
  get down() { const b = this.best; return b > 0 ? Math.max(0, 1 - this.idx / b) : 0; }
  get stopped(): Stop | null { return this.stop; }
  /** the most that a side of the market may be worth after an opening, atoms; undefined: no limit from here */
  get room(): bigint | undefined { if (this.stop) return 0n; if (!(this.rule.room > 0) || !this.last) return undefined; const b = this.best, left = b > 0 ? (this.idx - b * (1 - this.rule.line)) / this.idx : 0; return BigInt(Math.floor(Math.max(0, left) * Math.max(0, Number(this.last.money)) * this.rule.room)); }
  /** The owner says go on. From here the loss is counted anew. */
  goOn(slot: bigint, at: number) { this.said = slot; this.stop = null; this.tops = [[Math.floor(at / HOUR), this.sure]]; }
  get lastSaid() { return this.said; }

  save(): string { return JSON.stringify({ v: 1, idx: this.idx, gain: this.gain, last: this.last, tops: this.tops, stop: this.stop, said: `${this.said}` }, (_, v) => (typeof v === "bigint" ? `${v}` : v)); }
  /** false: not a state of ours, nothing changed */
  load(text: string): boolean {
    try {
      const s = JSON.parse(text), n = (v: unknown) => typeof v === "number" && Number.isFinite(v), l = s.last, last: Look | null = l && { money: BigInt(l.money), raw: BigInt(l.raw), entry: BigInt(l.entry), kLong: BigInt(l.kLong), kShort: BigInt(l.kShort), mark: BigInt(l.mark), open: BigInt(l.open), slot: BigInt(l.slot), at: l.at };
      if (s.v !== 1 || !n(s.idx) || s.idx <= 0 || !n(s.gain) || !last || !n(last.at) || !Array.isArray(s.tops) || !s.tops.length || !s.tops.every((t: unknown) => Array.isArray(t) && n(t[0]) && n(t[1])) || (s.stop !== null && !(n(s.stop.at) && n(s.stop.slot) && n(s.stop.best)))) return false;
      this.idx = s.idx; this.gain = s.gain; this.last = last; this.tops = s.tops; this.stop = s.stop; this.said = BigInt(s.said); return true;
    } catch { return false; }
  }
}

// ---- the owner's word ----
/** a go-on for a market that is open here is good for this many slots; one for a stop is good for the stops that had begun when it was signed */
export const SAY_SLOTS = 150n;
export type GoOn = { pool: PublicKey; /** the loss that the owner was shown, in tenths of a percent */ shown: number; slot: bigint };
/** What the owner's wallet shows and signs. Text, so that it can be read; no transaction and no order begins like this. */
export const goOnText = (g: GoOn) => Buffer.from(`Percolator: take new positions in my market again.\n\nPool: ${g.pool.toBase58()}\nIt has lost ${(g.shown / 10).toFixed(1)} % of its best value of the last 7 days.\nFrom now on the loss is counted anew. This moves no money.\nSlot: ${g.slot}`);
/** undefined: taken, also if it was taken before. Else why not */
export function hearGoOn(l: Loss, g: GoOn, sig: Uint8Array, owner: PublicKey, slot: bigint, at: number): string | undefined {
  if (!Number.isInteger(g.shown) || g.shown < 0 || g.shown > 1000 || g.slot < 0n) return "not a go-on";
  if (sig.length !== 64 || !ed25519.verify(sig, goOnText(g), owner.toBytes())) return "only the wallet that owns the pool can say this";
  if (g.slot === l.lastSaid && !l.stopped) return undefined;
  if (g.slot <= l.lastSaid || (l.stopped ? g.slot < BigInt(l.stopped.slot) : g.slot + SAY_SLOTS < slot)) return "signed before this stop: sign again";
  if (g.slot > slot + 50n) return "signed for a slot that has not come here yet";
  if (l.down * 1000 > g.shown + 10) return "the loss has grown since: look again";
  l.goOn(g.slot, at); return undefined;
}
