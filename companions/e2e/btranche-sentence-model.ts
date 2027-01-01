/**
 * Integer model of the BufferTranche arithmetic, and the properties that the user sentences of client/btranche.ts (`trancheDisclosure`) and
 * docs/btranche-known-limits.md state (council lean-checklist-buffertranche-r2: sentences written from one state were false in another one).
 * Used by rows u31-u41 of e2e/btranche-client-unit.ts; ci/btranche-sentences.tsv maps each sentence to the property ids below.
 *
 * The model is written from Companions/BufferTranche.lean (applySettle, exitIm, handleCompleteExit, handleRequestExit, handleDepositSenior,
 * handleJuniorWithdraw) and the InsuranceModule kind-1 deposit / withdraw, checks in program order. It does not import the client. It is a hand
 * transliteration: TESTED against the numbers of on-chain rows (`pins`), not proven equal to the program. It leaves out account and signer
 * checks, Core and the token program.
 * The enumeration uses small numbers and DEAD = 1 dead share in both pools (the program has 1000; the code compares and subtracts the constant
 * and does nothing else with it). Books are every (sv <= claim, jv <= jclaim) in the box, a superset of the reachable ones.
 * r16f (council lean-checklist-buffertranche-r3 finding 1): a box of books has no past, so it cannot refute a sentence that explains a field by its past
 * ("the claim is the senior value plus the unrestored loss"). `histories` therefore runs SEQUENCES of operations (deposits, requests, CompleteExit, the last
 * exit, deposits with just the dead shares left, charges, gains, syncs, direct InsuranceModule deposits and withdrawals, the final market) and checks the money
 * sentences on each state it reaches. It keeps the reader's own account of past losses and gains (`U`) beside the ledger, and never derives one from the other.
 */
export interface Books { sv: bigint; claim: bigint; jv: bigint; jclaim: bigint; ss: bigint }
export interface Pool { r: bigint; T: bigint; B: bigint; live: boolean; active: boolean }   // r: the tranche's InsuranceModule shares, T: all of them, B: Market.buffer
export interface Env { g: bigint; dead: bigint; max: bigint }
const min = (a: bigint, b: bigint) => (a < b ? a : b), max = (a: bigint, b: bigint) => (a > b ? a : b);
export const U64 = 2n ** 64n - 1n;
export const REAL: Env = { g: 8000n, dead: 1000n, max: U64 };

export const nav = (p: Pool) => (!p.live || p.r === 0n || p.T === 0n ? 0n : (p.r * p.B) / p.T);
/** applySettle: null = refused (a restore target would pass `max`) */
export function settleTo(b: Books, V: bigint, e: Env): Books | null {
  const tot = b.sv + b.jv;
  if (V < tot) { const loss = tot - V, dj = min(b.jv, loss); return { ...b, sv: b.sv - (loss - dj), jv: b.jv - dj }; }
  const gain = V - tot, sdef = max(b.claim - b.sv, 0n), jdef = max(b.jclaim - b.jv, 0n);
  let n: Books;
  if (b.ss > e.dead) {
    const r1 = min(gain, sdef), r2 = min(gain - r1, jdef), rem = gain - r1 - r2, sg = (rem * e.g) / 10_000n;
    n = { ...b, sv: b.sv + r1 + sg, claim: b.claim + sg, jv: b.jv + r2 + (rem - sg), jclaim: b.jclaim + (rem - sg) };
  } else { const r2 = min(gain, jdef); n = { ...b, jv: b.jv + gain, jclaim: b.jclaim + (gain - r2) }; }
  return n.claim > e.max || n.jclaim > e.max ? null : n;
}
/** exitIm: the ledger debit `out` against the pool; code = the refusal */
export function exitIm(p: Pool, out: bigint): { code: number } | { paid: bigint; p: Pool; ims: bigint } {
  if (out === 0n) return { paid: 0n, p, ims: 0n };
  const ims = (out * p.T) / p.B;
  if (ims === 0n) return { code: 1077 };
  const paid = (ims * p.B) / p.T;
  if (paid === 0n) return { code: 1077 };   // the module would burn the shares for nothing: refused, the ticket stays
  if (ims > p.r) return { code: 1076 };
  return { paid, ims, p: { ...p, r: p.r - ims, T: p.T - ims, B: p.B - paid } };
}
export interface Ticket { shares: bigint; x: bigint; unlock: bigint; cap: bigint }
export type Exit = { lands: false; code: number } | { lands: true; out: bigint; ims: bigint; paid: bigint; settled: Books; after: Books; p: Pool; shares: bigint };
/** handleCompleteExit; code 6 stands for arithmeticOverflow in a settle */
export function completeExit(b: Books, p: Pool, t: Ticket, now: bigint, W: bigint, e: Env): Exit {
  const no = (code: number): Exit => ({ lands: false, code });
  if (t.x === 0n) return no(1073);
  if (now < t.unlock) return no(1071);
  if (now > t.unlock + W) return no(1080);
  if (t.x > t.shares) return no(1076);
  const s = settleTo(b, nav(p), e); if (!s) return no(6);
  if (t.x > s.ss) return no(1078);
  const live = (t.x * s.sv) / s.ss, out = live <= t.cap ? live : t.cap, cOut = (t.x * s.claim) / s.ss, sv = s.sv - out;
  const mid: Books = { ...s, ss: s.ss - t.x, sv, claim: max(s.claim - cOut, sv) };
  const im = exitIm(p, out); if ("code" in im) return no(im.code);
  const after = settleTo(mid, nav(im.p), e); if (!after) return no(6);
  return { lands: true, out, ims: im.ims, paid: im.paid, settled: s, after, p: im.p, shares: t.shares - t.x };
}
export type Request = { lands: false; code: number } | { lands: true; t: Ticket };
export function requestExit(b: Books, p: Pool, old: Ticket, x: bigint, now: bigint, D: bigint, W: bigint, e: Env): Request {
  if (x === 0n) return { lands: false, code: 1068 };
  if (x > old.shares) return { lands: false, code: 1076 };
  if (old.x !== 0n && now <= old.unlock + W) return { lands: false, code: 1072 };
  const s = settleTo(b, nav(p), e); if (!s) return { lands: false, code: 6 };
  if (x > s.ss) return { lands: false, code: 1078 };
  return { lands: true, t: { shares: old.shares, x, unlock: now + D, cap: (x * s.claim) / s.ss } };
}
export interface Dep { amount: bigint; minShares: bigint; minJunior: bigint; jPending: bigint; usable: boolean; minBps: bigint }
export type Deposit = { lands: false; code: number; settled: Books | null } | { lands: true; credit: bigint; minted: bigint; reseed: boolean; settled: Books; after: Books; p: Pool };
/** depositIm then handleDepositSenior */
export function depositSenior(b: Books, p: Pool, d: Dep, e: Env): Deposit {
  const V0 = nav(p), s = settleTo(b, V0, e);
  const no = (code: number): Deposit => ({ lands: false, code, settled: s });
  if (!s) return no(6);
  if (!p.active) return no(101);
  let m: bigint, T: bigint;
  if (p.T === 0n) { if (d.amount <= e.dead) return no(103); m = d.amount - e.dead; T = p.B + d.amount; }
  else { if (p.B === 0n) return no(508); m = (d.amount * p.T) / p.B; if (m === 0n) return no(103); T = p.T + m; }
  const q: Pool = { ...p, r: p.r + m, T, B: p.B + d.amount }, credit = nav(q) - V0;
  if (credit <= 0n) return no(1074);
  const reseed = s.ss <= e.dead && s.sv === 0n, claim = reseed ? 0n : s.ss <= e.dead && s.claim > s.sv ? s.sv : s.claim;
  let minted: bigint, ss: bigint;
  if (reseed) { if (credit <= e.dead) return no(1074); minted = credit - e.dead; ss = credit; }
  else {
    if (s.sv === 0n) return no(1075);
    if (claim > s.sv) return no(1081);
    minted = (credit * s.ss) / s.sv; if (minted === 0n) return no(1074);
    if ((credit * s.ss - minted * s.sv) * 10_000n > credit * s.ss) return no(1090);
    ss = s.ss + minted;
  }
  if (minted < d.minShares) return no(1079);
  const sv = s.sv + credit, kept = max(s.jv - d.jPending, 0n);
  if (sv > (kept * 10_000n) / d.minBps) return no(1069);
  if (kept < d.minJunior) return no(1085);
  if (d.jPending > 0n && d.usable) return no(1086);
  return { lands: true, credit, minted, reseed, settled: s, after: { ...s, sv, claim: claim + credit, ss }, p: q };
}
export type Gate = "open" | "flat" | "final";
/** handleJuniorWithdraw up to the payout: the refusal, or the junior after it */
export function juniorWithdraw(b: Books, gate: Gate, amount: bigint, n: { jPending: bigint; usable: boolean }, minBps: bigint, e: Env): { code: number } | { books: Books } {
  const real = b.ss > e.dead;
  if (gate === "open" && real) return { code: 1088 };
  if (gate !== "final" && !(amount <= n.jPending && n.usable)) return { code: 1084 };
  if (amount === 0n) return { code: 1068 };
  const s = gate === "final" && !real ? { ...b, jv: b.jv + b.sv, jclaim: b.jclaim + b.sv, sv: 0n, claim: 0n } : b;
  if (amount > s.jv) return { code: 1076 };
  if (gate === "flat" && real && s.sv > ((s.jv - amount) * 10_000n) / minBps) return { code: 1069 };
  return { books: { ...s, jv: s.jv - amount } };
}

// ------------------------------------------------------------------ the properties
/** n: states in which the sentence says something; bad: states that contradict it */
export interface Tally { n: number; bad: number; first: string }
const show = (o: unknown) => JSON.stringify(o, (_, v) => (typeof v === "bigint" ? Number(v) : v));
const range = (a: number, b: number) => Array.from({ length: b - a + 1 }, (_, i) => BigInt(a + i));

/** what each property id of ci/btranche-sentences.tsv says; `run` fills one tally per id */
export const PROPS: Record<string, string> = {
  "exit-amount": "the ledger debit of a landed exit is the smaller of floor(x * settled senior value / senior shares) and the cap; the rest of the value stays in the senior value",
  "exit-cap": "the cap of a request is floor(x * recorded senior claim / senior shares), both read after the settle of the request; it is stored in the ticket and a later completion uses the stored one",
  "exit-rounding": "debit - paid is at least 0 and strictly below buffer / pool shares + 1; the buffer falls by the paid amount",
  "exit-refusals": "inside the window a completion refuses for its amount (1077) exactly when the debit is at least 1 atom and is below one pool share's value or pays 0 after the payout rounding",
  "exit-zero-lands": "a debit of 0 lands inside the window, burns the ticket's shares, pays 0 and leaves the pool as it was; NAV 0 gives a debit of 0",
  "exit-one-atom": "a debit above 0 that would pay 0 after the payout rounding is refused (1077) and a landed one pays at least 1 atom; a debit of 1 atom worth at least one pool share can be such a case",
  "exit-window": "a completion lands from unlock to unlock + W (1071 before, 1080 after); after a miss a new request lands, sets a new cap, and matures D slots later; the shares are kept",
  "burned-shares-out": "after a landed exit the receipt holds the ticket's shares no more, and a later gain is split over the shares that are left",
  "charge-residual": "leaving before a charge escapes (in the ledger debit) 0 when c <= junior and at most x * (c - junior) / shares + 1 atom otherwise, c = the part of the charge the tranche bears if the leaver stays",
  "charge-example": "stakers 50 + 50, junior 20, loss 60: an exit of the first before the charge pays 50 and leaves 10 to the second; a charge first leaves 30 to each",
  "loss-junior-first": "a loss comes out of the junior first; a loss that reaches the senior value leaves the junior at 0",
  "gain-split": "with real stakers a gain goes to the senior value up to the recorded senior claim, then to the junior up to its recorded claim, then floor(rest * g / 10000) to the senior shares and what is left to the junior; with none it goes to the junior",
  "gain-price": "a gain leaves the senior value per share as it was or raises it, and both happen",
  "settle-overflow": "a completion is refused by the settle when, and just when, a gain would take the senior or the junior claim past the largest value of the field",
  "nav-zero": "the receipt's live value is 0 exactly while receipt shares * buffer < pool shares; so for a buffer of 0 and of 1 atom",
  "settle-ops": "the handlers that settle the books are DepositSenior, DepositJunior, Sync, RequestExit, CompleteExit and JuniorWithdraw (read from the Lean source)",
  "dep-price": "a landed deposit that is not a re-seed passes the 1 bp rule and mints at least 1 share; one that fails it is refused; its value is within 1 bp and 1 atom",
  "dep-threshold": "a credit of at least 10000 times the share price is not refused by the 1 bp rule; below that some deposits pass and some are refused",
  "dep-reseed": "a re-seed is a deposit at senior value 0 with no real staker; it mints credit - dead shares",
  "dep-deficit": "with real stakers and the recorded claim above the senior value after the settle a deposit is refused, 1075 at senior value 0 and else 1081; 1081 comes in no other state",
  "dep-wiped": "with real stakers and senior value 0 a deposit is refused, and 1075 comes in no other state",
  "dep-cushion": "a deposit that would leave the junior that stays below juniorMinBps of the senior value after it is refused",
  "dep-minjunior": "a deposit is refused when the settled junior that stays is below its minJunior",
  "dep-release": "a staker deposit is refused while an announced release is usable",
  "dep-inactive": "a deposit on a market that is not ACTIVE is refused",
  "dep-first-code": "the code of a refused deposit is one of the rules that apply to it",
  "dep-credit": "the credit is at most the amount and short of it by less than buffer / pool shares + 1",
  "last-exit": "with just the dead shares left a deposit is a re-seed at senior value 0 and else is priced at the dead shares' value, not refused 1081 or 1075",
  "client-guard": "the app client's builders (completeExit, juniorWithdraw) return an instruction for a ticket or an amount whose payout in this model is above 0, and throw for one whose payout is 0 or that the program refuses with 1077 (filled by row u41, which runs the client on the states of the histories)",
  "junior-locked": "with real stakers and the gate OPEN a junior withdrawal is refused",
  "junior-final": "on a final market the junior leaves with no notice; with no real staker left the dead shares' value goes with it",
  "junior-notice": "on a market that is not final a junior withdrawal needs a usable notice that covers it",
};
/** wrong sentences (the texts the councils refuted, or a deliberately wrong one): the enumeration must contradict each of them */
export const WRONG: Record<string, { text: string; old: string | string[] }> = {
  "w-claim": { text: "the recorded senior claim is the senior value plus the part of past senior losses that gains have not restored", old: "the senior value plus the part of a senior loss that gains have not restored" },
  "w-1081-loss": { text: "while real stakers hold shares and part of a past senior loss is not restored, a deposit is refused", old: "part of a senior loss is not restored" },
  "w-1081-ends": { text: "a 1081 refusal lasts until a gain brings the senior value back to the claim", old: "the 1081 refusal ends once the senior value is back at the claim" },
  "w-stayers": { text: "what a leaver escapes falls on the shares that stay", old: "falls on the stayers" },
  "w-escape-part": { text: "a leaver escapes at most their pro-rata share of the excess, plus 1 atom, with the excess as it is after they left", old: ["the leaver escapes at most their pro-rata share of the excess plus 1 atom", "escapes up to their pro-rata share of that part plus 1 atom,"] },
  "w-price": { text: "a donation raises the senior value per share", old: "raises the share price" },
  "w-gain": { text: "a gain that lands after the request does not raise the payout", old: "a gain that lands after your request does not raise the payout" },
  "w-loss": { text: "a loss charged before the exit lands lowers the payout", old: "a loss charged before it lands lowers it" },
  "w-dust": { text: "an amount below one pool share is refused and the shares stay", old: "the payout is worth less than one InsuranceModule pool share" },
  "w-dust-doc": { text: "an exit that pays 0 is refused", old: "the payout is below one pool share (1077" },
  "w-1081": { text: "while part of a senior loss is not restored a deposit is refused (1081)", old: "While part of a senior loss is not restored, a deposit is refused (1081)" },
  "w-few-atoms": { text: "the live value is 0 for a buffer of 3 atoms", old: "a buffer of a few atoms" },
  "w-few-atoms-doc": { text: "with no direct depositor the live value is 0 at a buffer of 1 atom and at no larger one", old: "of a few atoms, so the market can stay ACTIVE" },
  "w-settle-ops": { text: "only deposits, exit requests and syncs settle the books", old: "the next deposit, exit request or sync settles" },
  "w-escape": { text: "a staker who exits before a charge escapes part of it", old: "escapes part of it, and that part falls on the stayers" },
  "w-rounding": { text: "the payout shortfall is at most one pool share's value", old: "by up to one InsuranceModule share's value" },
  "w-exit-value": { text: "an exit pays the value of the shares when it lands (no cap)", old: "" },
};

/** The sentences of a text: whitespace collapsed, markdown bold dropped, split after a full stop (or a closing bracket after it) that a capital, a digit or a quote follows. */
export const sentencesOf = (text: string) => text.replace(/\*\*/g, "").replace(/\s+/g, " ").trim().split(/(?<=[.:]\)?) (?=[A-Z0-9"`(])/).map((x) => x.trim()).filter(Boolean);
/** limits 1 to 11 and 16 of docs/btranche-known-limits.md, one text per limit */
export function limitsOf(md: string): Map<number, string> {
  const out = new Map<number, string>(), body = md.slice(md.indexOf("## Your money"), md.indexOf("## What the evidence covers"));
  for (const m of body.replace(/^## .*$/gm, "").matchAll(/^(\d+)\. ([\s\S]*?)(?=^\d+\. |$(?![\s\S]))/gm)) out.set(Number(m[1]), m[2]);
  return out;
}

/** the ops whose handler settles the books, read from the Lean source: its body calls `syncNow` or `depositIm` (which calls `syncNow` first) */
export function settlingOps(lean: string): { settles: string[]; not: string[] } {
  const code = lean.split("\n").filter((l) => !/^\s*--/.test(l)).join("\n"), out = { settles: [] as string[], not: [] as string[] };
  for (const m of code.matchAll(/^@\[noinline\] def handle(\w+) \(input : Ptr\)[^\n]*\n((?:[ \t]+[^\n]*\n|\n)*)/gm))
    (/\b(syncNow|depositIm) (cfg|accs)\b/.test(m[2]) ? out.settles : out.not).push(m[1]);
  return { settles: out.settles.sort(), not: out.not.sort() };
}

/** `visit` sees each state of the histories (row u41 runs the client on them; this file does not import the client) */
export type Visit = (h: Hist, e: Env) => void;
export function run(lean: string, visit: Visit = () => {}): Record<string, Tally> {
  const t: Record<string, Tally> = {}; for (const k of [...Object.keys(PROPS), ...Object.keys(WRONG), "reader"]) t[k] = { n: 0, bad: 0, first: "" };
  const say = (id: string, holds: boolean, ctx: () => unknown) => { const x = t[id]; x.n++; if (!holds && x.bad++ === 0) x.first = show(ctx()); };
  const dead = 1n, W = 2n, books: Omit<Books, "ss">[] = [];
  for (const sv of range(0, 3)) for (const d of range(0, 2)) for (const jv of range(0, 2)) for (const jd of range(0, 1)) books.push({ sv, claim: sv + d, jv, jclaim: jv + jd });
  const pools: Pool[] = [];
  for (const T of range(2, 5)) for (let r = 1n; r < T; r++) pools.push({ r, T, B: 0n, live: true, active: true });

  // ---- exits: every book, ticket, cap and pool of the box, completed inside the window. The spec side is computed from the sentence's own words.
  for (const g of [5_000n, 10_000n]) for (const L of books) for (const real of range(1, 3)) {
    const e: Env = { g, dead, max: U64 }, b: Books = { ...L, ss: dead + real };
    for (const p0 of pools) for (const B of range(0, 6)) {
      const p = { ...p0, B }, V = (p.r * B) / p.T, s = settleTo(b, V, e)!;
      const seniorValue = V < b.sv + b.jv ? min(b.sv, V) : s.sv;   // loss: junior first, so the senior value is what fits in V
      for (let x = 1n; x <= real; x++) for (const cap of range(0, 3)) {
        const c = completeExit(b, p, { shares: real, x, unlock: 5n, cap }, 6n, W, e), ctx = () => ({ b, p, x, cap, g, c });
        const value = (x * seniorValue) / b.ss, amount = min(value, cap), noPay = ((amount * p.T / (B || 1n)) * B) / p.T === 0n;   // below one pool share, or 0 after the rounding
        say("exit-refusals", c.lands ? !(amount > 0n && noPay) : c.code === 1077 && amount > 0n && noPay, ctx);
        if (amount === 0n) { say("exit-zero-lands", c.lands && c.paid === 0n && c.shares === real - x && c.after.ss === b.ss - x && c.p.B === B && c.p.T === p.T, ctx); say("w-dust", !(amount * p.T < B) || !c.lands, ctx); }
        if (V === 0n) say("exit-zero-lands", amount === 0n, ctx);
        if (!c.lands) continue;
        say("exit-amount", c.out === amount && c.settled.sv - c.out === seniorValue - amount && c.after.sv >= seniorValue - amount, ctx);
        say("w-exit-value", c.out === value, ctx);
        say("exit-rounding", c.paid <= amount && (amount - c.paid) * p.T < B + p.T && c.p.B === B - c.paid, ctx);
        if (c.paid === 0n) say("w-dust-doc", false, ctx);
        if (amount > 0n) say("exit-one-atom", c.paid > 0n, ctx);
        const later = settleTo(c.after, nav(c.p) + 3n, e)!;
        say("burned-shares-out", c.shares === real - x && c.after.ss === b.ss - x && later.sv + later.jv === nav(c.p) + 3n && later.sv >= c.after.sv && later.jv >= c.after.jv, ctx);
      }
    }
  }
  // the case is reached: 1 atom, 2 pool shares by the pool's own price, and the payout rounds to 0
  say("exit-one-atom", (() => { const r = exitIm({ r: 4n, T: 5n, B: 2n, live: true, active: true }, 1n); return (1n * 5n) / 2n === 2n && "code" in r && r.code === 1077; })(), () => "a 1-atom debit that pays 0 is not refused");
  // the wider rounding box: every debit up to the buffer
  for (const T of range(1, 24)) for (const B of range(1, 24)) for (let out = 1n; out <= B; out++) { const r = exitIm({ r: T, T, B, live: true, active: true }, out);
    if ("code" in r) { say("exit-refusals", r.code === 1077 && (((out * T) / B) * B) / T === 0n, () => ({ T, B, out, r })); continue; }
    say("exit-rounding", r.paid <= out && (out - r.paid) * T < B + T, () => ({ T, B, out, r })); say("w-rounding", (out - r.paid) * T <= B, () => ({ T, B, out, r })); }

  // ---- request, then the buffer moves from B0 to B1, then the exit lands (books synced at the request, cap from the request)
  for (const L of books) for (const real of range(1, 3)) { const e: Env = { g: 5_000n, dead, max: U64 }, b: Books = { ...L, ss: dead + real };
    for (const p0 of pools) for (const B0 of range(0, 6)) { const p = { ...p0, B: B0 }, r0 = requestExit(b, p, { shares: real, x: 0n, unlock: 0n, cap: 0n }, real, 0n, 5n, W, e);
      const s = settleTo(b, nav(p), e)!; say("exit-cap", r0.lands && r0.t.cap === (real * s.claim) / s.ss, () => ({ b, p, r0 })); if (!r0.lands) continue;
      const at = (B: bigint) => completeExit(s, { ...p, B }, r0.t, 5n, W, e), base = at(B0); if (!base.lands) continue;
      for (const B1 of range(0, 6)) { const c = at(B1); if (!c.lands) continue; const ctx = () => ({ s, p, cap: r0.t.cap, B1, before: base.paid, after: c.paid });
        if (B1 > B0) say("w-gain", c.paid <= base.paid, ctx); if (B1 < B0) say("w-loss", c.paid < base.paid, ctx); } } }

  // ---- windows: request at 0, act at every slot
  { const e: Env = { g: 5_000n, dead, max: U64 }, b: Books = { sv: 3n, claim: 4n, jv: 1n, jclaim: 1n, ss: 3n }, p: Pool = { r: 4n, T: 5n, B: 5n, live: true, active: true };
    for (const D of range(1, 5)) for (const w of range(1, 3)) { const r = requestExit(b, p, { shares: 2n, x: 0n, unlock: 0n, cap: 0n }, 2n, 0n, D, w, e); if (!r.lands) { say("exit-window", false, () => r); continue; }
      for (let now = 0n; now <= D + w + 4n; now++) { const c = completeExit(b, p, r.t, now, w, e), missed = now > D + w, ctx = () => ({ D, w, now, c });
        say("exit-window", now < D ? !c.lands && c.code === 1071 : missed ? !c.lands && c.code === 1080 : c.lands, ctx);
        const again = requestExit({ ...b, claim: 5n }, p, r.t, 2n, now, D, w, e);
        say("exit-window", missed ? again.lands && again.t.shares === 2n && again.t.unlock === now + D && again.t.cap === (2n * 5n) / 3n && again.t.cap !== r.t.cap && !completeExit(b, p, again.t, now + D - 1n, w, e).lands && completeExit(b, p, again.t, now + D, w, e).lands : !again.lands && again.code === 1072, () => ({ ...ctx(), again })); } } }

  // ---- a charge c (in tranche value) that lands after the exit against one that lands before it
  for (const sv of range(0, 6)) for (const jv of range(0, 3)) for (const real of range(1, 4)) for (let x = 1n; x <= real; x++) for (const cap of [1n, 3n, 9n]) for (let c = 0n; c <= sv + jv; c++) {
    const e: Env = { g: 5_000n, dead, max: U64 }, ss = dead + real, b: Books = { sv, claim: sv, jv, jclaim: jv, ss }, a = settleTo(b, sv + jv - c, e)!;
    const before = min((x * sv) / ss, cap), after = min((x * a.sv) / ss, cap), esc = before - after, ctx = () => ({ b, x, cap, c, before, after });
    say("charge-residual", c <= jv ? esc === 0n : esc >= 0n && esc <= (x * (c - jv)) / ss + 1n, ctx);
    if (c > 0n) say("w-escape", esc > 0n, ctx);
    say("loss-junior-first", c <= jv ? a.sv === sv && a.jv === jv - c : a.jv === 0n && a.sv === sv - (c - jv), ctx);
  }
  { const e: Env = { g: 5_000n, dead: 0n, max: U64 }, b: Books = { sv: 100n, claim: 100n, jv: 20n, jclaim: 20n, ss: 100n }, p: Pool = { r: 120n, T: 120n, B: 120n, live: true, active: true }, a = { shares: 50n, x: 50n, unlock: 0n, cap: 50n };
    const first = completeExit(b, p, a, 0n, W, e), later = completeExit(b, { ...p, B: 60n }, a, 0n, W, e), left = first.lands ? settleTo(first.after, nav({ ...first.p, B: first.p.B - 60n }), e)! : null;
    say("charge-example", first.lands && first.paid === 50n && left!.sv === 10n && left!.ss === 50n && later.lands && later.paid === 30n && later.after.sv === 30n, () => ({ first, later, left })); }
  // ---- gains
  for (const g of [0n, 3_333n, 10_000n]) for (const L of books) for (const real of range(0, 2)) for (const gain of range(0, 7)) {
    const b: Books = { ...L, ss: dead + real }, a = settleTo(b, b.sv + b.jv + gain, { g, dead, max: U64 })!, sd = b.claim - b.sv, jd = b.jclaim - b.jv, rest = max(gain - sd - jd, 0n), sg = (rest * g) / 10_000n;
    say("gain-split", real === 0n ? a.sv === b.sv && a.jv === b.jv + gain : a.sv === b.sv + min(gain, sd) + sg && a.jv === b.jv + min(max(gain - sd, 0n), jd) + (rest - sg), () => ({ b, g, gain, a }));
  }
  // ---- a settle gain past the largest value (3 or 4 here): the ticket is due, its shares are held and cap 0 keeps the InsuranceModule leg out of it
  for (const top of [3n, 4n]) for (const L of books) if (L.claim <= top && L.jclaim <= top) for (const real of range(0, 2)) for (const B of range(0, 12)) {
    const b: Books = { ...L, ss: dead + real }, V = (4n * B) / 5n, gain = V - b.sv - b.jv, rest = max(gain - (b.claim - b.sv) - (b.jclaim - b.jv), 0n), sg = rest / 2n;
    const past = real > 0n ? b.claim + sg > top || b.jclaim + (rest - sg) > top : b.jclaim + max(gain - (b.jclaim - b.jv), 0n) > top;
    const c = completeExit(b, { r: 4n, T: 5n, B, live: true, active: true }, { shares: 1n, x: 1n, unlock: 0n, cap: 0n }, 0n, W, { g: 5_000n, dead, max: top }), ctx = () => ({ b, B, top, c });
    if (real > 0n) say("settle-overflow", past ? !c.lands && c.code === 6 : c.lands || c.code === 6, ctx);
    say("settle-overflow", (settleTo(b, V, { g: 5_000n, dead, max: top }) === null) === past, ctx);
  }
  // ---- the live value of the receipt; DEAD here is the pool's real 1000 for the last lines
  for (const T of range(2, 30)) for (let r = 1n; r < T; r++) for (const B of range(0, 30)) { const v = nav({ r, T, B, live: true, active: true }), ctx = () => ({ r, T, B, v });
    say("nav-zero", (v === 0n) === (r * B < T) && (B > 1n || v === 0n), ctx); if (B === 3n) say("w-few-atoms", v === 0n, ctx); }
  for (const r of [1n, 10n, 500n, 999n, 1_000n, 5_000n, 1_000_000n]) for (const B of [0n, 1n, 2n, 3n, 100n, 1_000n, 1_001n]) { const T = r + 1_000n, v = nav({ r, T, B, live: true, active: true }), ctx = () => ({ r, T, B, v });
    say("nav-zero", (v === 0n) === (r * B < T) && (B > 1n || v === 0n), ctx); if (B > 1n) say("w-few-atoms-doc", v > 0n, ctx); }

  // ---- deposits
  for (const L of books) for (const real of range(0, 2)) for (const p0 of pools) for (const B of [1n, 2n, 5n]) for (const amount of [1n, 2n, 4n]) for (const jPending of [0n, 1n]) for (const minJunior of [0n, 1n]) for (const usable of [false, true]) for (const active of [true, false]) {
    if (!active && (usable || minJunior > 0n || jPending > 0n)) continue;
    const e: Env = { g: 5_000n, dead, max: U64 }, b: Books = { ...L, ss: dead + real }, p = { ...p0, B, active }, d: Dep = { amount, minShares: 0n, minJunior, jPending, usable, minBps: 2_000n };
    const r = depositSenior(b, p, d, e), s = r.settled!, kept = max(s.jv - jPending, 0n), hasReal = real > 0n, code = r.lands ? 0 : r.code, ctx = () => ({ b, p, d, r });
    const im = (amount * p.T) / B, credit = im === 0n ? 0n : ((p.r + im) * (B + amount)) / (p.T + im) - nav(p), reachesRules = active && credit > 0n;
    if (hasReal && s.claim > s.sv) { say("dep-deficit", !r.lands && (!reachesRules || code === (s.sv === 0n ? 1075 : 1081)), ctx); }
    if (code === 1081) say("dep-deficit", hasReal && s.claim > s.sv && s.sv > 0n, ctx);
    if (s.claim > s.sv && reachesRules) say("w-1081", code === 1081, ctx);
    if (hasReal && s.sv === 0n) say("dep-wiped", !r.lands && (!reachesRules || code === 1075), ctx);
    if (code === 1075) say("dep-wiped", hasReal && s.sv === 0n, ctx);
    if (credit > 0n && kept * 10_000n < 2_000n * (s.sv + credit)) say("dep-cushion", !r.lands, ctx);
    if (code === 1069) say("dep-cushion", kept * 10_000n < 2_000n * (s.sv + credit), ctx);
    if (kept < minJunior) say("dep-minjunior", !r.lands, ctx);
    if (jPending > 0n && usable) say("dep-release", !r.lands, ctx);
    if (!active) say("dep-inactive", !r.lands && code === 101, ctx);
    if (!hasReal && reachesRules) { say("last-exit", code !== 1081 && code !== 1075 && (!r.lands || r.reseed === (s.sv === 0n)) && (!r.lands || r.reseed || r.minted === (credit * s.ss) / s.sv), ctx); }
    if (r.lands) { say("dep-reseed", r.reseed === (!hasReal && s.sv === 0n) && (!r.reseed || (r.minted === r.credit - dead && r.after.ss === r.credit)), ctx);
      if (!r.reseed) say("dep-price", r.minted > 0n && r.minted * s.sv * 10_000n >= r.credit * s.ss * 9_999n, ctx); }
    const applies: Record<number, boolean> = { 101: !active, 103: im === 0n, 1074: im > 0n && (credit === 0n || (!hasReal && s.sv === 0n ? credit <= dead : s.sv > 0n && credit * s.ss < s.sv)), 1075: hasReal && s.sv === 0n, 1081: hasReal && s.claim > s.sv,
      1090: s.sv > 0n && ((credit * s.ss) % s.sv) * 10_000n > credit * s.ss, 1069: kept * 10_000n < 2_000n * (s.sv + credit), 1085: kept < minJunior, 1086: jPending > 0n && usable };
    say("dep-first-code", r.lands ? !Object.values(applies).some(Boolean) : applies[code] === true, ctx);
  }
  // the 1 bp rule at prices where 1 bp is not 0 atoms, and the credit of the InsuranceModule leg
  const below = [0, 0];
  for (const [ss, sv] of [[1_001n, 1_000_000n], [100_000n, 1_000_009n], [3n, 100_007n]] as [bigint, bigint][]) for (const a of [...Array.from({ length: 412 }, (_, i) => 1n + 97n * BigInt(i)), ...range(-6, 60).map((i) => (10_000n * sv) / ss + (i * sv) / (7n * ss) + i)]) {
    const r = depositSenior({ sv, claim: sv, jv: 100_000n * sv, jclaim: 100_000n * sv, ss }, { r: 100_001n * sv, T: 100_001n * sv + 1_000n, B: 100_001n * sv + 1_000n, live: true, active: true }, { amount: a, minShares: 0n, minJunior: 0n, jPending: 0n, usable: false, minBps: 1_000n }, { g: 8_000n, dead: 2n, max: U64 }), ctx = () => ({ ss, sv, a, r });
    const m = (a * ss) / sv, worthLess = m * sv * 10_000n < a * ss * 9_999n;   // price 1 in the pool, so credit = a
    say("dep-price", r.lands ? r.credit === a && !worthLess && m > 0n && a - (r.minted * sv) / ss <= (a + 9_999n) / 10_000n : m === 0n ? r.code === 1074 : r.code === 1090 && worthLess, ctx);
    if (a * ss >= 10_000n * sv) say("dep-threshold", r.lands, ctx); else if (m > 0n) below[r.lands ? 0 : 1]++; }
  say("dep-threshold", below[0] > 0 && below[1] > 0, () => below);
  histories(say, visit); say("gain-price", t["w-price"].bad > 0 && t["w-price"].bad < t["w-price"].n, () => "a gain always or never raises the price");
  for (const T of range(2, 14)) for (let r = 1n; r < T; r++) for (const B of range(1, 14)) for (const a of range(1, 14)) { const m = (a * T) / B; if (m === 0n) continue;
    const credit = nav({ r: r + m, T: T + m, B: B + a, live: true, active: true }) - nav({ r, T, B, live: true, active: true }); say("dep-credit", credit <= a && (a - credit) * T < B + T, () => ({ r, T, B, a, credit })); }

  // ---- junior release
  for (const L of books) for (const real of range(0, 1)) for (const gate of ["open", "flat", "final"] as Gate[]) for (const amount of range(1, 4)) for (const jPending of range(0, 2)) for (const usable of [false, true]) {
    const b: Books = { ...L, ss: dead + real }, r = juniorWithdraw(b, gate, amount, { jPending, usable }, 2_000n, { g: 5_000n, dead, max: U64 }), ctx = () => ({ b, gate, amount, jPending, usable, r });
    if (gate === "open" && real > 0n) say("junior-locked", "code" in r && r.code === 1088, ctx);
    if (gate !== "final" && !(usable && amount <= jPending)) say("junior-notice", "code" in r, ctx);
    if (gate === "final") say("junior-final", "code" in r ? amount > b.jv + (real ? 0n : b.sv) : r.books.jv === b.jv + (real ? 0n : b.sv) - amount && (real > 0n || r.books.sv === 0n), ctx);
  }
  // ---- which handlers settle
  { const o = settlingOps(lean);
    say("settle-ops", o.settles.join() === "CompleteExit,DepositJunior,DepositSenior,JuniorWithdraw,RequestExit,Sync" && o.not.join() === "CancelExit,CloseReceipt,Init,InitPins,JuniorNotice", () => o);
    for (const h of o.settles) say("w-settle-ops", ["DepositSenior", "DepositJunior", "RequestExit", "Sync"].includes(h), () => h); }
  return t;
}

// ------------------------------------------------------------------ histories: sequences of operations from the first deposit on (r16f)
/** cap[i]: the cap by the sentence's formula, worked out at the request of staker i and kept here, not read back from the ticket.
 *  F: the direct InsuranceModule shares. U: past senior losses less what gains restored, as a reader of the event history would count it (from the settles, not from `claim`). */
export interface Hist { b: Books; p: Pool; t: Ticket[]; cap: bigint[]; F: bigint; U: bigint; final: boolean; exits: number; alone: boolean; path: string }
export type Op = [kind: "chg" | "gain" | "sync" | "dep" | "jun" | "req" | "comp" | "in" | "out" | "final" | "jw", n?: bigint, who?: number];
const NONE: Ticket = { shares: 0n, x: 0n, unlock: 0n, cap: 0n };
export const birth = (): Hist => ({ b: { sv: 0n, claim: 0n, jv: 0n, jclaim: 0n, ss: 0n }, p: { r: 0n, T: 0n, B: 0n, live: true, active: true }, t: [NONE, NONE, NONE], cap: [0n, 0n, 0n], F: 0n, U: 0n, final: false, exits: 0, alone: false, path: "" });
/** the reader's account over one settle to V: a loss adds the part the junior did not cover, a gain with real stakers takes off what it restores */
const reader = (U: bigint, b: Books, V: bigint, e: Env) => { const tot = b.sv + b.jv; return V < tot ? U + max(tot - V - b.jv, 0n) : b.ss > e.dead ? max(U - (V - tot), 0n) : U; };
/** a deposit into the InsuranceModule pool: the shares minted, or null when it is refused */
const imIn = (p: Pool, a: bigint, e: Env): { m: bigint; p: Pool } | null => { if (!p.active) return null; if (p.T === 0n) return a <= e.dead ? null : { m: a - e.dead, p: { ...p, T: p.B + a, B: p.B + a } };
  const m = p.B === 0n ? 0n : (a * p.T) / p.B; return m === 0n ? null : { m, p: { ...p, T: p.T + m, B: p.B + a } }; };
const MIN_BPS = 1_000n, HW = 2n;
/** one operation; null when the program (or Core, or the InsuranceModule) refuses it. Slots are left out: a ticket is completed inside its window (exit-window covers the slots). */
export function step(h: Hist, [kind, n = 0n, who = 0]: Op, e: Env): Hist | null {
  const { b, p } = h, V = nav(p), path = `${h.path} ${kind}${kind === "dep" || kind === "req" || kind === "comp" ? "ABC"[who] : ""}${n ? ":" + n : ""}`.trim(), set = <T>(a: T[], v: T) => a.map((x, i) => (i === who ? v : x));
  if (kind === "chg") return h.final || n > p.B || p.B === 0n ? null : { ...h, p: { ...p, B: p.B - n, active: p.active && p.B > n }, path };
  if (kind === "gain") return h.final || p.T === 0n ? null : { ...h, p: { ...p, B: p.B + n }, path };
  if (kind === "final") return h.final ? null : { ...h, p: { ...p, active: false }, final: true, path };
  if (kind === "in") { const d = imIn(p, n, e); return d && { ...h, p: d.p, F: h.F + d.m, path }; }
  if (kind === "out") { const m = min(n, h.F), paid = p.T === 0n ? 0n : (m * p.B) / p.T; return m === 0n ? null : { ...h, p: { ...p, T: p.T - m, B: p.B - paid }, F: h.F - m, path }; }
  const s = settleTo(b, V, e); if (!s) return null; const U = reader(h.U, b, V, e), at = { ...h, b: s, U, path };
  if (kind === "sync") return at;
  if (kind === "jun") { const d = imIn(p, n, e); if (!d) return null; const q = { ...d.p, r: p.r + d.m }, credit = nav(q) - V; return credit <= 0n ? null : { ...at, p: q, b: { ...s, jv: s.jv + credit, jclaim: max(s.jclaim, s.jv + credit) } }; }
  if (kind === "dep") { const d = depositSenior(b, p, { amount: n, minShares: 0n, minJunior: 0n, jPending: 0n, usable: false, minBps: MIN_BPS }, e); return !d.lands ? null : { ...at, b: d.after, p: d.p, t: set(h.t, { ...h.t[who], shares: h.t[who].shares + d.minted }), alone: h.alone }; }
  if (kind === "req") { const o = h.t[who], x = n ? min(n, o.shares) : o.shares; if (x === 0n || o.x > 0n) return null; const r = requestExit(b, p, o, x, 0n, 0n, HW, e); return !r.lands ? null : { ...at, t: set(h.t, r.t), cap: set(h.cap, (x * s.claim) / s.ss) }; }
  if (kind === "comp") { const c = completeExit(b, p, h.t[who], 0n, HW, e); if (!c.lands) return null;
    return { ...at, b: c.after, p: c.p, t: set(h.t, { ...NONE, shares: c.shares }), cap: set(h.cap, 0n), U: c.after.ss > e.dead ? max(U - (c.after.sv + c.after.jv - (s.sv - c.out + s.jv)), 0n) : U, exits: h.exits + 1, alone: h.alone || c.after.ss <= e.dead }; }
  const j = juniorWithdraw(s, "final", n || s.jv + (s.ss > e.dead ? 0n : s.sv), { jPending: 0n, usable: false }, MIN_BPS, e); if (!h.final || "code" in j) return null;   // jw: the creator on a final market
  const im = exitIm(p, n || s.jv + (s.ss > e.dead ? 0n : s.sv)); if ("code" in im) return null; const a = settleTo(j.books, nav(im.p), e); return a && { ...at, b: a, p: im.p, U: reader(U, j.books, nav(im.p), e) };
}
type Say = (id: string, holds: boolean, ctx: () => unknown) => void;
/** the money sentences on one reached state. The spec side uses the recorded fields the sentences name, and `cap`, `U` and `F` of the history. */
function sentencesHold(h: Hist, e: Env, probe: bigint[], say: Say) {
  const { b, p } = h, V = nav(p), s = settleTo(b, V, e); if (!s) return; const real = s.ss > e.dead, U = reader(h.U, b, V, e), ctx = (x: object = {}) => () => ({ history: h.path, settled: s, U, ...x });
  if (s.ss > 0n) say("w-claim", s.claim === s.sv + U, ctx({ byTheSentence: s.sv + U }));
  if (h.exits === 0 && !h.alone) say("reader", s.claim === s.sv + U, ctx());   // the reader's account itself is right: with no exit in the past the two agree
  // deposits, in the sentence's order: 1075 / 1081 on the recorded fields, a re-seed or the dead shares' price with no real staker
  if (p.active && s.ss > 0n) for (const a of probe) { const d = depositSenior(b, p, { amount: a, minShares: 0n, minJunior: 0n, jPending: 0n, usable: false, minBps: MIN_BPS }, e), code = d.lands ? 0 : d.code, c = ctx({ deposit: a, d });
    const im = imIn(p, a, e), credit = im ? nav({ ...im.p, r: p.r + im.m }) - V : 0n; if (credit <= 0n) continue;
    say("dep-deficit", (code === 1081) === (real && s.sv > 0n && s.sv < s.claim), c); say("dep-wiped", (code === 1075) === (real && s.sv === 0n), c);
    if (real && U > 0n) say("w-1081-loss", !d.lands, c);
    if (!real) say("last-exit", code !== 1075 && code !== 1081 && (!d.lands || (d.reseed === (s.sv === 0n) && d.minted === (d.reseed ? credit - e.dead : (credit * s.ss) / s.sv))), c); }
  // gains
  for (const g of probe) { const a = settleTo(s, V + g, e); if (!a) continue; const c = ctx({ gain: g, a }), toS = real ? min(g, max(s.claim - s.sv, 0n)) : 0n, toJ = real ? min(g - toS, max(s.jclaim - s.jv, 0n)) : 0n, rest = real ? g - toS - toJ : 0n, sg = (rest * e.g) / 10_000n;
    say("gain-split", a.sv === s.sv + toS + sg && a.jv === s.jv + g - toS - sg, c); if (s.ss > 0n) { say("gain-price", a.sv >= s.sv, c); say("w-price", a.sv > s.sv, c); } }
  // exits: a new request, the ticket a staker holds, and the residual of a charge
  h.t.forEach((t, i) => {
    if (t.shares > 0n && t.x === 0n) { const r = requestExit(b, p, t, t.shares, 0n, 0n, HW, e); say("exit-cap", r.lands && r.t.cap * s.ss <= t.shares * s.claim && (r.t.cap + 1n) * s.ss > t.shares * s.claim, ctx({ r })); }
    if (t.x === 0n) return;
    const c = completeExit(b, p, t, 0n, HW, e), value = (t.x * s.sv) / s.ss, amount = min(value, h.cap[i]), k = ctx({ staker: "ABC"[i], x: t.x, cap: h.cap[i], value, c });
    say("exit-cap", t.cap === h.cap[i], k); say("exit-refusals", c.lands ? amount === 0n || c.paid > 0n : c.code === 1077 && amount > 0n && (((amount * p.T) / p.B) * p.B) / p.T === 0n, k);
    if (!c.lands) return;
    say("exit-amount", c.out === amount && c.after.sv >= s.sv - amount, k); say("exit-rounding", c.paid <= amount && (amount === 0n || (amount - c.paid) * p.T < p.B + p.T), k);
    if (amount === 0n) say("exit-zero-lands", c.paid === 0n && c.shares === t.shares - t.x, k);
    if (real && s.sv > 0n && s.sv < s.claim && c.p.active && c.after.sv > 0n) say("w-1081-ends", c.after.ss > e.dead && c.after.sv < c.after.claim, k);
    for (const q of probe) { if (q > p.B || h.final) continue; const V2 = nav({ ...p, B: p.B - q }), part = s.sv + s.jv - V2, a = settleTo(s, V2, e)!, esc = amount - min((t.x * a.sv) / s.ss, h.cap[i]);
      if (part < 0n) continue; const kk = ctx({ staker: "ABC"[i], x: t.x, charge: q, part, esc });
      say("charge-residual", part <= s.jv ? esc === 0n : esc >= 0n && esc <= (t.x * (part - s.jv)) / s.ss + 1n, kk);
      if (q > c.p.B || part <= s.jv) continue; const left = settleTo(c.after, nav({ ...c.p, B: c.p.B - q }), e)!, rest = max(c.after.sv - left.sv, 0n);
      say("w-escape-part", esc <= (t.x * rest) / s.ss + 1n, kk); if (c.after.ss > e.dead) say("w-stayers", ((s.ss - t.x) * a.sv) / s.ss - left.sv >= esc - 2n, kk); }
  });
}
/** Every history up to `depth` operations after three openings, small numbers and 1 dead share; then seeded random ones with the program's constants. Returns the counts row u40 prints. */
export const HIST = { small: 0, real: 0, exits: 0, alone: 0 };
export function histories(say: Say, visit: Visit, depth = 5) {
  Object.assign(HIST, { small: 0, real: 0, exits: 0, alone: 0 }); const count = (h: Hist) => { if (h.exits) HIST.exits++; if (h.alone) HIST.alone++; };
  const e: Env = { g: 5_000n, dead: 1n, max: U64 }, go = (ops: Op[], env: Env) => ops.reduce<Hist>((h, o) => { const n = step(h, o, env); if (!n) throw new Error(`opening refused: ${h.path} ${o}`); return n; }, birth());
  const OPS: Op[] = [["chg", 4n], ["chg", 9n], ["gain", 3n], ["gain", 9n], ["sync"], ["req", 0n, 0], ["req", 2n, 1], ["comp", 0n, 0], ["comp", 0n, 1], ["dep", 3n, 2], ["jun", 4n], ["in", 5n], ["out", 5n], ["final"], ["jw"]];
  const seen = new Set<string>(), key = (h: Hist) => [h.b.sv, h.b.claim, h.b.jv, h.b.jclaim, h.b.ss, h.p.r, h.p.T, h.p.B, h.p.active, h.F, h.U, h.final, h.exits > 0, h.alone, ...h.t.flatMap((t) => [t.shares, t.x, t.cap])].join();
  let level: Hist[] = [go([["jun", 5n], ["dep", 5n, 0], ["dep", 4n, 1]], e), go([["in", 7n], ["jun", 4n], ["dep", 5n, 0], ["dep", 4n, 1]], e), go([["jun", 3n], ["dep", 5n, 0]], e)];
  for (let d = 0; d <= depth; d++) { const next: Hist[] = [];
    for (const h of level) { HIST.small++; count(h); visit(h, e); sentencesHold(h, e, [1n, 4n, 9n], say); if (d < depth) for (const o of OPS) { const n = step(h, o, e); if (!n) continue; const k = key(n); if (!seen.has(k)) { seen.add(k); next.push(n); } } }
    level = next; }
  // the program's constants: 1000 dead shares, 6 decimals, 14 operations each; a fixed seed, so a run repeats
  let seed = 20261223n; const rnd = (n: number) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) & U64; return Number((seed >> 33n) % BigInt(n)); }, M = 1_000_000n, amt = () => BigInt(1 + rnd(60)) * M + BigInt(rnd(1000));
  for (let i = 0; i < 700; i++) { const env: Env = { ...REAL, g: [0n, 2_000n, 8_000n, 10_000n][rnd(4)] };
    let h = go([...(rnd(2) ? [["in", amt()] as Op] : []), ["jun", 40n * M + amt()], ["dep", 10n * M + amt(), 0], ["dep", 10n * M + amt(), 1]], env);
    for (let j = 0; j < 14; j++) { const w = rnd(3), o: Op = ([["chg", amt()], ["chg", amt() * 2n], ["gain", amt()], ["sync"], ["req", 0n, w], ["req", amt(), w], ["comp", 0n, w], ["comp", 0n, rnd(3)], ["dep", amt(), w], ["jun", amt()], ["in", amt()], ["out", amt()], ["comp", 0n, w], [rnd(8) ? "sync" : "final"], ["jw"]] as Op[])[rnd(15)];
      const n = step(h, o, env); if (!n) continue; h = n; HIST.real++; count(h); visit(h, env); sentencesHold(h, env, [1n, 1_234_567n, 45n * M], say); } }
}
/** the council's case (r3 finding 1): stakers 50 + 50, junior 20, a charge of 60, A exits, B requests, a gain of 70, B completes. By the old sentence B's cap would be `bySentence`. */
export function finding1() {
  const M = 1_000_000n, play = (h: Hist, ...ops: Op[]) => ops.reduce((x, o) => step(x, o, REAL)!, h);
  const a = play(birth(), ["jun", 20n * M + 1_000n], ["dep", 50n * M + 1_000n, 0], ["dep", 50n * M, 1], ["chg", 60n * M], ["req", 0n, 0], ["comp", 0n, 0]), r = play(a, ["req", 0n, 1]), g = play(r, ["gain", 70n * M]), c = completeExit(g.b, g.p, g.t[1], 0n, HW, REAL);
  return { history: r.path, sv: a.b.sv, claim: a.b.claim, U: a.U, cap: r.t[1].cap, bySentence: (r.t[1].x * (r.b.sv + r.U)) / r.b.ss, paid: c.lands ? c.paid : -1n };
}

// ------------------------------------------------------------------ pins: numbers printed by on-chain rows (atoms, 6 decimals)
const at1 = (V: bigint): Pool => ({ r: V, T: V + 1_000n, B: V + 1_000n, live: true, active: true });   // a pool at share price 1 with NAV V
export function pins(): { row: string; ok: boolean; got: string }[] {
  const out: { row: string; ok: boolean; got: string }[] = [], pin = (row: string, ok: boolean, got: unknown) => out.push({ row, ok, got: show(got) });
  const S = (sv: bigint, claim: bigint, jv: bigint, jclaim: bigint, ss = 100_000_000n): Books => ({ sv, claim, jv, jclaim, ss });
  { const a = settleTo(S(175_999_920n, 175_999_920n, 43_998_980n, 43_998_980n), 210_998_945n, REAL)!, b = settleTo(a, 131_999_340n, REAL)!;
    pin("btranche-e2e L1.junior-first, L2.junior-wiped-then-senior", a.sv === 175_999_920n && a.jv === 34_999_025n && b.sv === 131_999_340n && b.jv === 0n && b.claim === 175_999_920n, { a, b }); }
  // the row prints the ledger amounts; its log does not print the pool numbers used here (r, T, B)
  { const b = S(60_999_564n, 100_000_000n, 100_000_000n, 100_000_000n), p: Pool = { r: 369_507_196n, T: 369_508_196n, B: 161_000_000n, live: true, active: true }, x = 99_999_000n;
    const r = requestExit(b, p, { shares: x, x: 0n, unlock: 0n, cap: 0n }, x, 0n, 40n, 10n, REAL), c = r.lands ? completeExit(b, { ...p, B: p.B + 40_000_436n }, r.t, 40n, 10n, REAL) : null;
    pin("btranche-findings3 r1-3.restoration-while-pending-reaches-leaver", (x * b.sv) / b.ss === 60_998_954n && c !== null && c.lands && c.paid === 99_998_999n, { r, c }); }
  { const c = completeExit(S(150_000_000n, 150_000_000n, 39_999_000n, 39_999_000n, 150_000_000n), { r: 189_999_000n, T: 190_000_000n, B: 380_000_000n, live: true, active: true }, { shares: 99_999_000n, x: 20_000_000n, unlock: 298n, cap: 20_000_000n }, 300n, 10n, REAL);
    pin("btranche-findings12 Z1.live-above-cap, Z1.paid-cap, Z1.ledger-after", c.lands && c.settled.sv === 301_999_200n && c.settled.jv === 77_998_800n && c.paid === 20_000_000n && c.after.sv === 281_999_200n && c.after.claim === 281_999_200n && c.after.ss === 130_000_000n && c.shares === 79_999_000n, c); }
  { const c = completeExit(S(112_999_437n, 160_000_000n, 44_998_999n, 44_998_999n, 160_000_000n), { r: 280_354_357n, T: 280_355_357n, B: 157_999_000n, live: true, active: true }, { shares: 60_000_000n, x: 2n, unlock: 490n, cap: 2n }, 496n, 10n, REAL);
    pin("btranche-findings13 W9 numbers (paid 0 on the old program), refused as in btranche-rw-e2e L10d.dust-below-par", !c.lands && c.code === 1077, c); }
  { const c = completeExit(S(100n, 100n, 40n, 40n, 1_100n), { r: 500n, T: 500n, B: 140n, live: false, active: false }, { shares: 100n, x: 100n, unlock: 0n, cap: 100n }, 0n, 100n, REAL);
    pin("btranche_reaped.rs closed_market_complete_exit_then_close_receipt", c.lands && c.paid === 0n && c.shares === 0n && c.after.ss === 1_000n && c.after.sv === 0n, c); }
  { const r = exitIm({ r: 1_000_000n, T: 1_001_000n, B: 2_002_000n, live: true, active: true }, 1n); pin("btranche-findings11 Y4.dust-exit", "code" in r && r.code === 1077, r); }
  { const d = { amount: 10_000_000n, minShares: 0n, minJunior: 0n, jPending: 0n, usable: false, minBps: 2_000n };
    const f = (b: Books, x: Partial<Pool> = {}) => { const r = depositSenior(b, { ...at1(b.sv + b.jv), ...x }, d, REAL); return r.lands ? r.minted : -BigInt(r.code); };
    const got = [f(S(60_999_564n, 100_000_000n, 0n, 39_999_000n)), f(S(100_000_000n, 100_000_000n, 0n, 39_999_000n)), f(S(100_000_000n, 100_000_000n, 23_000_001n, 39_999_000n)), f(S(49_999_642n, 100_000_000n, 0n, 40_000_000n), { active: false })];
    pin("btranche-findings3 r16r.deficit-open-1081, r16r.claim-restored-cushion-1069, r16r.junior-restored-lands, r16w.deposit-refused-by-im", got.join() === "-1081,-1069,10000000,-101", got);
    const w = [depositSenior(S(707n, 1_000n, 44_999_000n, 44_999_000n, 1_000n), at1(44_999_707n), { ...d, amount: 2_000_000n }, REAL), depositSenior(S(0n, 0n, 44_999_000n, 44_999_000n, 1_000n), at1(44_999_000n), { ...d, amount: 2_000_000n }, REAL), depositSenior(S(0n, 1_000_000n, 44_999_000n, 44_999_000n, 2_000n), at1(44_999_000n), { ...d, amount: 1_000_000n }, REAL)];
    pin("btranche-findings13 W10.newcomer-after-deficit-exits, W7.reseed-dead-shares-at-0", w[0].lands && !w[0].reseed && w[1].lands && w[1].reseed && w[1].minted === 1_999_000n, w); }
  { const a = settleTo(S(0n, 100_000_000n, 0n, 40_000_000n), 49_999_642n, REAL)!; pin("btranche-findings3 r16w.donation-does-not-reopen", a.sv === 49_999_642n && a.jv === 0n, a); }
  { const f = finding1();   // numbers of the council's Risk seat, a separate Python model (council lean-checklist-buffertranche-r3, seats/risk-evidence/t1.log, case C1)
    pin("Risk seat model, C1 (off chain)", f.sv === 30_001_051n && f.claim === 50_001_000n && f.U === 39_999_500n && f.cap === 50_000_000n && f.bySentence === 69_999_151n && f.paid === 49_999_999n, f); }
  for (const [row, c, fair, esc] of [["r2-1A", 79_000_000n, 45_374_625n, 14_625_375n], ["r3-1", 129_999_350n, 26_249_868n, 33_750_132n]] as [string, bigint, bigint, bigint][]) {
    const jv = 39_999_000n, ss = 160_000_000n, x = 60_000_000n, a = settleTo({ sv: ss, claim: ss, jv, jclaim: jv, ss }, ss + jv - c, REAL)!, f = (x * a.sv) / ss;
    pin(`btranche-findings3 ${row}.v5-staker-residual-within-bound`, f === fair && x - f === esc && esc <= (x * (c - jv)) / ss + 1n, { f, esc: x - f }); }
  { const b = S(1n, 1n, 0n, 0n), p = at1(1n), t: Ticket = { shares: 9n, x: 1n, unlock: 451n, cap: 1n }, cs = [450n, 463n].map((now) => completeExit(b, p, t, now, 10n, REAL)), r = requestExit(b, p, t, 1n, 464n, 40n, 10n, REAL);
    pin("btranche-e2e X4.complete-before-delay, X4.held-ticket-expired, X4.expired-ticket-replaced", !cs[0].lands && cs[0].code === 1071 && !cs[1].lands && cs[1].code === 1080 && r.lands && r.t.unlock === 504n, { cs, r }); }
  return out;
}
