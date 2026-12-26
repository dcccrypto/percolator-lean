/** Reads for `silent.ts` what this server's node says about the pools that it serves: all of them in one round, every few seconds, never out of what other servers or the keeper say. */
import { SYSVAR_CLOCK_PUBKEY, type Connection, type PublicKey, type TransactionInstruction } from "@solana/web3.js";
import * as ord from "../client/orders.js";
import * as core from "../core2/index.js";
import { deriveTakerRec, parseTakerRec, syncRec } from "../client/risk.js";
import { crank, deriveRelayPda, deriveRelayRoot, parseRelayCfg } from "../client/feedrelay.js";
import { parseFeed } from "../client/pushfeed.js";
import { brief, due, ruled, sideOver, Silent, stopped, type Sight, type Sitting } from "./silent.js";

type Acc = { owner: PublicKey; data: Buffer };
export type Look = { id: string; pool: ord.Pool; relayCfg: PublicKey; relayRoot: PublicKey; /** the account that the relay reads */ source: PublicKey };
/** who holds something, by the last round; `pos`: contracts, long > 0; `wish`: the slot of a close that was asked for, 0: none; `forced`: by the pool */ type Held = { id: string; seat: PublicKey; portfolio: PublicKey; pos: bigint; wish: bigint; forced: boolean; /** what a refresh takes from it for the winners */ owes: bigint };
type One = {
  silent: Silent; seats: Map<string, { key: PublicKey; /** looked at until then, also while it holds nothing: its order may be on the way */ till: number; /** the last answer left it out */ gone?: boolean }>; /** the last round forgave that */ spared?: boolean; held: Held[]; /** the seats for which op 21 has been given out here, and in which slot */ begun: Map<string, bigint>; /** seats that hold nothing, while a record says more than there is */ flat: PublicKey[]; /** what the records of those say, once read */ recs: Map<string, boolean>;
  /** the last round that saw everything: its slot, its number and when it was */ read: bigint; round: number; at: number; /** the seats known here hold all that is open */ whole: boolean; /** when they last did */ wholeAt: number; /** all seats are asked for then again if they do not, and how long after that; when they last were */ scan: number; gap: number; asked: number; /** the seats known here held all that was open, by the last round */ all: boolean; /** contracts that op 23 has to close */ over: bigint; /** what the market lacks to pay its winners */ lacks: bigint; /** the pool holds something */ holds: boolean; /** the price is too old for all but the pool's closes (`brief`) */ brief?: boolean; /** nobody can do this now (`stopped`) */ no: (what: string) => boolean; /** the relay's program: who owns its account */ relay?: PublicKey;
};
/** `key`: the same for the same op on the same thing, so `Turns` knows what it has tried */ export type Work = { what: string; key: string; ixs: TransactionInstruction[]; /** for a price: the program would refuse it now */ waits?: boolean; /** the same one by one: if the program refuses one of them, the others go without it */ parts?: Work[] };
/** a server that has not seen a pool, or not all who hold something there, for so long does not know whether anybody works there, and says so */ export const BLIND_MS = 60_000;
/** pairs for op 23 in one round; losers whose refresh goes with a winner's close, and in one transaction of their own; op 22 waits for op 23 for so long at most */ const PAIRS = 3, WITH = 4, PAY = 8, FIRST_MS = 20_000, /** winners whose ops 21 and 16 all go in one transaction; ops 21 in one, when there are more */ ALL = 5, ASKS = 5, /** winners and losers together that fit in one, 1,232 bytes */ FIT = 8;
/** accounts in one question, questions at once, how long one may take, and how long the pools are gone through before others get their turn */ const MANY = 100, AT_ONCE = 4, ASK_MS = 8_000, BREATH_MS = 8;
/** a node */ export type Node = Pick<Connection, "getMultipleAccountsInfoAndContext" | "getProgramAccounts">;
export class Undone {
  private at = new Map<string, One>(); private going = false; private rounds = 0; private now = 0;
  /** what the node says that the slot is, when that was, and what it said since that does not fit */ private slot = 0n; private slotAt = 0; private odd = { slot: 0n, at: 0, n: 0 };
  /** which of `nodes` is asked now */ node = 0;
  private nodes: Node[];
  /** `most`: slots that work may wait. `scanMs`: how soon all seats of a pool are asked for again when some are missing; twice as long each time that it does not help. `askMs`: how long a node may take for one answer */
  constructor(nodes: Node | Node[], private most: bigint, private log: (...x: any[]) => void, private scanMs = 15_000, private askMs = ASK_MS) { this.nodes = Array.isArray(nodes) ? nodes : [nodes]; }
  /** Every wait ends: a node that takes a question and does not answer costs this round, and the next one asks the next node (web3.js alone waits for five minutes) */
  private async ask<T>(f: (n: Node) => Promise<T>): Promise<T> {
    const at = this.node; let t: ReturnType<typeof setTimeout> | undefined; try { return await Promise.race([f(this.nodes[at]), new Promise<never>((_, no) => { t = setTimeout(() => no(new Error(`no answer in ${this.askMs} ms`)), this.askMs); })]); }
    catch (e) { if (this.node === at) this.node = (at + 1) % this.nodes.length; throw e; } finally { clearTimeout(t); }
  }
  private one(id: string) { let x = this.at.get(id); if (!x) this.at.set(id, (x = { silent: new Silent(), seats: new Map(), read: 0n, round: -1, at: -Infinity, whole: false, wholeAt: -Infinity, scan: -Infinity, gap: 0, asked: -Infinity, all: false, over: 0n, lacks: 0n, holds: false, held: [], begun: new Map(), flat: [], recs: new Map(), no: () => false })); return x; }
  /** an order of this seat came: from now on it is looked at while it holds something */
  saw(id: string, seat: PublicKey, now: number) { const x = this.one(id); for (const [k, says] of x.recs) if (!says) x.recs.delete(k); /* (it may have traded since) */ x.seats.set(seat.toBase58(), { key: seat, till: now + 60_000 }); }
  /** What has waited longest in this pool, by the last round that could be read */
  oldest(id: string) { const x = this.at.get(id); return x?.silent.oldest(x.read); }
  /** Not seen yet, or not for a minute; or somebody holds something there whom this server does not know. One answer that does not come is no sign of a silent keeper, but nobody can say that all is well where he has not looked */
  blind(id: string) { const x = this.at.get(id); return !x || this.now - x.at > BLIND_MS || this.now - x.wholeAt > BLIND_MS; }
  /** openings wait here */
  paused(id: string) { const x = this.at.get(id); return this.blind(id) || x!.silent.stops(x!.read, this.most); }
  /** the last round has seen this pool */
  seen(id: string) { return this.at.get(id)?.round === this.rounds; }
  /** `code`: 0 all is well, 1 this server can not see it, 2 work waits for too long */
  state(id: string) { const x = this.at.get(id), o = this.oldest(id), blind = this.blind(id), work = x?.silent.all(x.read) ?? []; return { undone: { code: blind ? 1 : this.paused(id) ? 2 : 0, slots: o ? Number(o.slots) : 0, count: work.length, work: work.slice(0, 20) }, paused: this.paused(id), blind, ageMs: x && x.at > 0 ? this.now - x.at : null, seats: x?.seats.size ?? 0, whole: x?.whole ?? false }; }
  /**
   * The ops for what has waited for more than `after` slots here, each as a transaction of its own: anybody may send them, and the program refuses what is not due. For a server that does the work itself when
   * the keeper is late. What several servers send lands once. Op 23 stands before op 22: it cuts both sides against each other, and whoever is closed first goes to the pool (`Turns` waits for it).
   * A winner is paid by the losers: as long as they owe the market his gain, Core refuses his close (108). So the largest of them are refreshed with it, and the pool; and as many as it takes in transactions of their own.
   * A winner's close is ops 21 and 16. As soon as one has waited too long, op 21 goes for every winner and only then op 16: after a part of them the pool is calm, op 21 is refused for the rest (1055), and those go on winning. The pool's close waits for nothing, so up to `ALL` winners go in one transaction while there is a price for it; if that is refused, or there are more, ops 21 go now and ops 16 in the next round. For a close that somebody else began op 16 waits half the time. Nothing waits when the price is one that only the pool's closes take (`brief`), or when a close of the pool ran out.
   * What waits for a price says so (`waits`) and is not sent before there is one: each refusal makes `Turns` wait longer, up to 40 s, and then nobody would be there when it comes. It stays in the list: `Turns` knows what the program refused before.
   */
  work(p: Look, after: bigint): Work[] {
    const x = this.at.get(p.id); if (!x || !this.seen(p.id)) return []; const late = new Set(x.silent.late(x.read, after)), again = new Set(x.silent.late(x.read, after / 2n)), out: Work[] = [], size = (h: Held) => (h.pos < 0n ? -h.pos : h.pos), large = (a: Held, b: Held) => (size(a) < size(b) ? 1 : -1), at = { relayCfg: p.relayCfg, source: p.source }, fresh = (k: PublicKey) => ord.fresh(p.pool, k), under = x.held.filter((h) => late.has(`under/${h.id}`)).sort(large);
    if (x.relay && [...late].some((k) => k.startsWith("mark/"))) out.push({ what: "mark", key: "mark", ixs: [crank(x.relay, { cfg: p.relayCfg, market: p.pool.market, source: p.source, relayPda: deriveRelayPda(x.relay, p.relayCfg)[0], percolator: p.pool.percolator, root: p.relayRoot })] });
    if (late.has(`two/${p.pool.market.toBase58()}`) || (under.length && x.silent.has(`two/${p.pool.market.toBase58()}`))) { const [longs, shorts] = [true, false].map((l) => x.held.filter((h) => h.pos !== 0n && h.pos > 0n === l).sort(large)); const pair = (long: Held, short: Held): Work => ({ what: "two", key: `two/${long.id}/${short.id}`, ixs: [ord.closeTwo(p.pool, { ...at, long, short })] });
      for (let i = 0, over = x.over; i < Math.min(PAIRS, longs.length, shorts.length) && (!i || over > 0n); i++) { over -= size(longs[i]) < size(shorts[i]) ? size(longs[i]) : size(shorts[i]); out.push({ ...pair(longs[i], shorts[i]), /* a pair that is refused, as somebody in it can not be closed like this: the next ones of both sides */ ...(!i && { parts: [0, 1].flatMap((a) => [0, 1].flatMap((b) => (longs[a] && shorts[b] ? [pair(longs[a], shorts[b])] : []))) }) }); } }
    for (let i = 0; i < under.length; i += 5) { const of = (seats: Held[]): Work => ({ what: "under", key: `under/${seats.map((h) => h.id).join()}`, ixs: [ord.closeUnder(p.pool, { ...at, seats })] }), all = under.slice(i, i + 5); out.push({ ...of(all), ...(all.length > 1 && { parts: all.map((h) => of([h])) }) }); }
    // op 21 again when the pool's close ran out: nobody waits a second time
    const priced = !x.no("forced/"), due = [...x.held].sort(large).filter((h) => x.silent.has(`winner/${h.id}${h.forced ? `#${h.wish}` : ""}`)); for (const [k, at] of x.begun) if (x.read > at + ord.PUSH_LIFE || !x.held.some((h) => h.id === k)) x.begun.delete(k);
    const paid = x.held.filter((h) => again.has(`forced/${h.id}`) || ((x.brief || x.begun.has(h.id)) && x.silent.has(`forced/${h.id}`))), gone = paid.length || due.some((h) => h.forced || late.has(`winner/${h.id}`)) ? due : [], first = gone.some((h) => !x.begun.has(h.id)); for (const h of gone) if (!x.begun.has(h.id)) x.begun.set(h.id, x.read);
    const payers: Held[] = []; if (paid.length || (priced && gone.length)) { let lacks = x.lacks; for (const h of x.held.filter((y) => y.owes > 0n).sort((a, b) => (a.owes < b.owes ? 1 : -1))) { if (lacks <= 0n) break; payers.push(h); lacks -= h.owes; } }
    for (let i = 0; i < payers.length; i += PAY) { const of = (l: Held[]): Work => ({ what: "pay", key: `pay/${l.map((h) => h.id).join()}`, ixs: l.map((h) => fresh(h.portfolio)) }), all = payers.slice(i, i + PAY); out.push({ ...of(all), ...(all.length > 1 && { parts: all.map((h) => of([h])) }) }); }
    const close = (h: Held) => ord.settleClose(p.pool, { ...h, relayCfg: p.relayCfg, price: p.source }), settle = (hs: Held[], l: Held[], ask: TransactionInstruction[] = []) => [...l.map((y) => fresh(y.portfolio)), ...(x.holds ? [fresh(p.pool.lpPortfolio)] : []), ...hs.map((h) => fresh(h.portfolio)), ...ask, ...hs.map(close)];
    const name = (h: Held) => `${h.id}${h.forced ? `/${h.wish}` : ""}`, ask = (h: Held) => ord.closeWinner(p.pool, h), alone = (h: Held) => ({ what: "winner", key: `winner/${name(h)}/alone`, ixs: [fresh(h.portfolio), ask(h)] }), asks = (l: Held[]) => (l.length > 1 ? { what: "winner", key: `winner/${l.map(name).join()}/asks`, ixs: l.flatMap((h) => alone(h).ixs), parts: l.map(alone) } : alone(l[0]));
    if (priced && gone.length && gone.length <= ALL && (first || (gone.length === 1 && !paid.length))) out.push({ what: "winner", key: `winner/${gone.map(name).join()}`, ixs: settle(gone, payers.slice(0, Math.min(WITH, FIT - gone.length)), gone.map(ask)), parts: gone.map(alone) }); else for (let i = 0; i < gone.length; i += ASKS) out.push(asks(gone.slice(i, i + ASKS)));
    // all winners are asked before the first one is closed: the pool is calm after a part of them, and op 21 is refused for the rest (1055), who go on winning. One round for that, and nobody holds the others up for longer
    for (const h of paid) { const of = (key: string, l: Held[]): Work => ({ what: "settle", key, ixs: settle([h], l), ...(first && { waits: true }) }), key = `settle/${h.id}/${h.wish}`; out.push(payers.length ? { ...of(key, payers.slice(0, WITH)), parts: [of(`${key}/alone`, [])] } : of(key, [])); }
    const market = p.pool.market, sync = (portfolio: PublicKey) => syncRec(p.pool.program, { cfg: p.pool.cfg, takerPortfolio: portfolio, market }), clear = (portfolio: PublicKey) => [fresh(portfolio), core.clearDeadLeg(p.pool.percolator, { market, portfolio })];
    if (late.has(`dead/${market.toBase58()}`)) { out.push({ what: "dead", key: "dead", ixs: clear(p.pool.lpPortfolio) }); for (const h of x.held) if (h.pos === 0n) out.push({ what: "dead", key: `dead/${h.id}`, ixs: [...clear(h.portfolio), sync(h.portfolio)] }); }
    if (late.has(`rec/${market.toBase58()}`)) { const said = x.flat.filter((f) => x.recs.get(f.toBase58())); for (let i = 0; i < said.length; i += 5) out.push({ what: "rec", key: `rec/${said[i].toBase58()}`, ixs: said.slice(i, i + 5).map(sync) }); }
    return out.map((w) => (x.no(`${w.what === "settle" || w.what === "pay" ? "forced" : w.what}/`) ? { ...w, waits: true } : w));
  }
  /** `groups`: what stands in one of them comes in one answer, so from one slot, if it is no more than `MANY` */
  private async read(groups: PublicKey[][]): Promise<{ slot: bigint; all: (Acc | null)[] }> {
    const asks: PublicKey[][] = []; let l: PublicKey[] = []; for (const g of groups) { if (l.length && l.length + g.length > MANY) { asks.push(l); l = []; } l.push(...g); while (l.length > MANY) asks.push(l.splice(0, MANY)); } if (l.length) asks.push(l);
    const parts: { context: { slot: number }; value: any[] }[] = []; let next = 0; // no cache answers a dataSlice
    await Promise.all(Array.from({ length: Math.min(AT_ONCE, asks.length) }, async () => { while (next < asks.length) { const i = next++; const get = () => this.ask((n) => n.getMultipleAccountsInfoAndContext(asks[i], { commitment: "processed", dataSlice: { offset: 0, length: 1_000_000 } })); parts[i] = await get(); if (BigInt(parts[i].context.slot) < this.slot) parts[i] = await get(); /* one machine of several behind an address may lag: the whole round would be lost for it */ } }));
    return { slot: parts.reduce((s, x) => (BigInt(x.context.slot) < s ? BigInt(x.context.slot) : s), 1n << 63n), all: parts.flatMap((x) => x.value as (Acc | null)[]) };
  }
  /**
   * Is this the slot? Forward only, and no faster than any chain of ours (0.1 s a slot, and 50 to spare). One wrong answer changes nothing; when three in a row say the same against what is known here, that was
   * wrong, and what waits has waited as long as before.
   */
  private hear(slot: bigint, now: number): boolean {
    const after = (s: bigint, at: number) => slot >= s && slot - s <= 50n + BigInt(Math.floor(Math.max(0, now - at) / 100)), take = () => { this.slot = slot; this.slotAt = now; this.odd.n = 0; return true; };
    if (!this.slot || after(this.slot, this.slotAt)) return take();
    this.odd = { slot, at: now, n: this.odd.n && after(this.odd.slot, this.odd.at) ? this.odd.n + 1 : 1 }; if (this.odd.n < 3) return false;
    this.log(`the slot is ${slot}, not ${this.slot}`); for (const x of this.at.values()) if (x.read) { x.silent.shift(slot - x.read); x.read = slot; } return take();
  }
  /** One round; a second one does not begin before it is over. False: nothing new is known, so there is nothing to do either */
  async look(pools: Look[], now: number): Promise<boolean> {
    this.now = now; if (this.going || !pools.length) return false; this.going = true; const turn = () => new Promise<void>((r) => setImmediate(r)); let t = performance.now(); const breathe = async () => { if (performance.now() - t > BREATH_MS) { await turn(); t = performance.now(); } };
    try {
      const rc = pools[0].pool.program, some = pools.filter((p) => { const x = this.one(p.id); return !x.whole && now >= x.scan; }); if (some.length) await this.scan(rc, some.map((p) => ({ id: p.id, cfg: p.pool.cfg })), now);
      const seats = pools.map((p) => [...this.one(p.id).seats].map(([id, x]) => ({ id, key: x.key }))), a = await this.read([...pools.map((p) => [p.pool.cfg, p.pool.market, p.pool.lpPortfolio, p.source, p.relayCfg]), ...seats.flat().map((x) => [x.key]), [SYSVAR_CLOCK_PUBKEY]]), clock = a.all[a.all.length - 1], unix = clock && clock.data.length >= 40 ? Buffer.from(clock.data).readBigInt64LE(32) : undefined; let k = 5 * pools.length; t = performance.now();
      const sat: { id: string; seat: PublicKey; s: ReturnType<typeof ord.seatFields> }[][] = [], lost = pools.map(() => false); for (const [i, v] of seats.entries()) { const l: (typeof sat)[number] = [], one = this.one(pools[i].id); for (const { id, key } of v) { const x = a.all[k++]; try { const s = ord.seatFields(rc, x!); if (s.rcfg.equals(pools[i].pool.cfg)) { l.push({ id, seat: key, s }); continue; } } catch {} lost[i] = this.miss(one, id, x) || lost[i]; } sat.push(l); await breathe(); }
      // the pool's rules, the market and the pool once more, in one answer with all who hold something there: a trade between two answers looks like somebody whom nobody knows
      const groups = pools.map((p, i) => (sat[i].length ? [p.pool.cfg, p.pool.market, p.pool.lpPortfolio, ...sat[i].map((x) => x.s.portfolio), ...this.one(p.id).flat.map((f) => deriveTakerRec(rc, p.pool.cfg, f)[0])] : [])), b = groups.some((g) => g.length) ? await this.read(groups) : { slot: a.slot, all: [] }, slot = b.slot < a.slot ? b.slot : a.slot; if (!this.hear(slot, now)) return false; this.rounds++; t = performance.now(); k = 0;
      for (const [i, p] of pools.entries()) { const all = b.all.slice(k, (k += groups[i].length)), n = sat[i].length, one = this.one(p.id), [cfg, mk, lp, source, relay] = a.all.slice(5 * i, 5 * i + 5); if (n) one.flat.forEach((f, j) => { let mag = 0n; try { mag = parseTakerRec(Buffer.from(all[3 + n + j]!.data)).mag; } catch {} one.recs.set(f.toBase58(), mag > 0n); });
        try { this.judge(p, n ? [all[0], all[1], all[2], source, relay] : [cfg, mk, lp, source, relay], sat[i].map((x, j) => ({ ...x, acc: all[3 + j] })), slot, now, unix, lost[i]); } catch (e: any) { this.log("undone:", p.id, e.message); } await breathe(); }
      return true;
    } catch (e: any) { this.log("undone:", e.message); return false; } finally { this.going = false; }
  }
  /** An answer without this seat, or without its portfolio: closed, or left out once. It is forgotten the second time. True: it held something, so what waits must not begin again for one bad answer */
  private miss(one: One, id: string, x: Acc | null): boolean { const seat = one.seats.get(id); if (!seat) return false; if (x || seat.gone) { one.seats.delete(id); return false; } seat.gone = true; return one.held.some((h) => h.seat.equals(seat.key)); }
  /** one pool of a round. `lost`: somebody who held something is missing in the answer */
  private judge(p: Look, [cfg, mk, lp, source, relay]: (Acc | null)[], sat: { id: string; seat: PublicKey; s: ReturnType<typeof ord.seatFields>; acc: Acc | null }[], slot: bigint, now: number, unix: bigint | undefined, lost: boolean) {
    if (!cfg || !mk || !lp) return; const one = this.one(p.id), m = core.parseMarket(mk.data), pool = core.parsePortfolio(lp.data), mine: Sitting[] = [], held: Held[] = [], flat: { id: string; portfolio: PublicKey }[] = []; let long = 0n, short = 0n;
    const add = (q: core.Portfolio) => { let n = 0n; for (const l of q.legs) if (l.side !== 0 && l.market.equals(p.pool.market)) { n += l.rawBasis; if (l.side === 1) long += l.rawBasis; else short += l.rawBasis; } return n; }; add(pool);
    for (const { id, seat, s, acc } of sat) {
      let q: core.Portfolio; try { q = core.parsePortfolio(acc!.data); } catch { lost = this.miss(one, id, acc) || lost; continue; } one.seats.get(id)!.gone = false; if (add(q) === 0n) { flat.push({ id, portfolio: s.portfolio }); continue; } // a wish of an empty seat is nobody's work
      const name = s.portfolio.toBase58(), l = q.legs.find((y) => y.side !== 0 && y.market.equals(p.pool.market)), n = l ? core.legEffQty(m, l) : 0n; mine.push({ id: name, asked: s.asked, forced: s.forced, askSlot: s.askSlot, portfolio: q }); held.push({ id: name, seat, portfolio: s.portfolio, pos: l?.side === 1 ? n : -n, wish: s.asked ? s.askSlot : 0n, forced: s.asked && s.forced, owes: 0n });
    }
    const gain = (q: core.Portfolio) => q.legs.reduce((n, l) => (l.side !== 0 && l.market.equals(p.pool.market) ? n + core.unsettledPnl(m, l) : n), 0n), owes = (q: core.Portfolio) => { const n = -gain(q); return n > 0n && n <= q.capital + q.totalLockedMm ? n : 0n; }; // (who owes more than he has is not refreshed, but liquidated: Core's op 12)
    const wins = [pool, ...mine.map((y) => y.portfolio)].reduce((n, q) => { const g = gain(q); return g > 0n ? n + g : n; }, 0n), lacks = m.totalPosPnl + wins - owes(pool) - core.math.poolFunds({ lendBps: m.maxFrontBps }, { cash: m.realizedPool, insurance: m.insurance, owed: m.totalPosPnl, lent: m.insFronted });
    const x: Sight = { cfg: cfg.data, id: p.pool.market.toBase58(), m, lp: pool, seats: mine, slot, unix }; try { x.feed = parseFeed(source!.data); } catch {} try { x.relay = parseRelayCfg(relay!.data); } catch {}
    const names = due(x), rec = names.some((n) => n.startsWith("rec/")), was = one.round >= 0 && this.paused(p.id), maybe = rec ? flat.map((f) => f.portfolio).filter((f) => one.recs.get(f.toBase58()) !== false) : []; for (const f of flat) if ((!rec || one.recs.get(f.portfolio.toBase58()) === false) && now > (one.seats.get(f.id)?.till ?? 0)) one.seats.delete(f.id); // (a record can outlive its seat: then nobody can put it right, and no other seat is asked again and again)
    const no = stopped(x); lost &&= !one.spared; /* not twice in a row: closing seats keeps nothing alive */ one.spared = lost; one.silent.note(names, slot, lost ? () => true : no); mine.forEach((y, i) => (held[i].owes = owes(y.portfolio))); const all = !ruled(cfg.data, m) || (long === m.rawBasisLong && short === m.rawBasisShort), whole = all && !(rec && !maybe.length); if (all) one.wholeAt = now; else if (one.all) { one.gap = 0; one.scan = Math.min(one.scan, one.asked + this.scanMs); } /* somebody new: what was asked in vain before, for a record without a seat, says nothing about them */ one.all = all; if (all && (!rec || maybe.some((f) => one.recs.get(f.toBase58())))) one.gap = 0; if (!rec) one.recs.clear();
    Object.assign(one, { no, brief: brief(x), over: sideOver(x), lacks, holds: pool.legs.some((l) => l.side !== 0 && l.market.equals(p.pool.market)), read: slot, round: this.rounds, at: now, held, flat: maybe, relay: relay?.owner, whole });
    if (was !== this.paused(p.id)) this.log(was ? "openings go on:" : "nobody does the keeper's work, openings wait:", p.id, JSON.stringify(this.state(p.id)));
  }
  /** All seats of these pools: at the start, and when one has more open than its seats here hold. A pool that joins later, or a seat that only the others heard of, waits for no other pool's turn. No answer: the round goes on with those that are known */
  private async scan(rc: PublicKey, pools: { id: string; cfg: PublicKey }[], now: number) {
    const ids = new Set(pools.map((p) => p.id)); for (const id of ids) { const x = this.one(id); x.gap = x.gap ? Math.min(2 * x.gap, 16 * this.scanMs) : this.scanMs; x.scan = now + x.gap; x.asked = now; }
    let all: Awaited<ReturnType<Connection["getProgramAccounts"]>>; try { all = await this.ask((n) => n.getProgramAccounts(rc, { commitment: "processed", filters: [{ dataSize: ord.SEAT_SIZE }, ...(pools.length === 1 ? [{ memcmp: { offset: 48, bytes: pools[0].cfg.toBase58() } }] : [])] }) as any); } catch (e: any) { this.log("undone, seats:", e.message); return; }
    for (const { pubkey, account } of all) { try { const id = ord.seatFields(rc, account as any).rcfg.toBase58(); if (ids.has(id)) this.saw(id, pubkey, now); } catch {} }
  }
}
/**
 * Whose work goes first when there is more than one round can send: one of each pool, then the next one of each, and it goes on where the last round stopped. What was tried and still waits stands behind all that
 * was not, and is tried again later each time. So no pool and no seat can keep the others waiting, whatever the program says to its ops.
 */
export class Turns {
  private tried = new Map<string, { n: number; next: number }>(); private from = 0; /** since when op 22 waits for op 23 in a pool, and when it last did */ private first = new Map<string, { from: number; at: number }>();
  constructor(private most: number, private againMs = 5_000, private longest = 40_000) {}
  /** `pools`: only those that this round has seen: what a pool does not ask for any more is forgotten */
  pick(pools: { id: string; work: Work[] }[], now: number): (Work & { id: string })[] {
    const out: (Work & { id: string })[] = [], name = (id: string, w: Work) => `${id} ${w.key}`; if (!pools.length) return out;
    for (const p of pools) { const keys = new Set(p.work.flatMap((w) => [w, ...(w.parts ?? [])]).map((w) => name(p.id, w))); for (const k of this.tried.keys()) if (k.startsWith(`${p.id} `) && !keys.has(k)) this.tried.delete(k); }
    const start = this.from % pools.length, ring = [...pools.slice(start), ...pools.slice(0, start)], n = (id: string, w: Work) => this.tried.get(name(id, w))?.n ?? 0;
    // both sides are cut against each other first; whoever is under waits for that, but not for a pair that was tried, and in all no longer than FIRST_MS, however many pairs there are or come again
    const waits = (id: string) => { const x = this.first.get(id), y = x && now - x.at < 60_000 ? x : { from: now, at: now }; y.at = now; this.first.set(id, y); return now - y.from < FIRST_MS; };
    const lists = ring.map((p) => { const all = p.work.filter((w) => !w.waits).flatMap((w) => (w.parts && n(p.id, w) ? w.parts : [w])), two = all.some((w) => w.what === "under") && all.some((w) => w.what === "two" && !n(p.id, w)) && waits(p.id), work = all.filter((w) => !(two && w.what === "under") && now >= (this.tried.get(name(p.id, w))?.next ?? 0)); return { id: p.id, fresh: work.filter((w) => !n(p.id, w)), old: work.filter((w) => n(p.id, w)).sort((a, b) => n(p.id, a) - n(p.id, b)) }; });
    let last = -1; for (const which of ["fresh", "old"] as const) for (let lap = 0, some = true; some && out.length < this.most; lap++) { some = false; for (const [i, l] of lists.entries()) { const w = l[which][lap]; if (!w) continue; some = true; if (out.length >= this.most) break; out.push({ ...w, id: l.id }); last = i; } }
    if (last >= 0) this.from = (start + last + 1) % pools.length;
    for (const w of out) { const k = name(w.id, w), c = (this.tried.get(k)?.n ?? 0) + 1; this.tried.set(k, { n: c, next: c === 1 ? now : now + Math.min(this.longest, this.againMs * 2 ** (c - 1)) }); } return out;
  }
}
