// Money conservation on the rewritten Core.
//
// WHAT MUST HOLD (Percolator/Core/Audit/Accounts.lean, `owedBy` and `VaultCovers`; `MoneyBooked` for each instruction; Headline.lean `StaysSane`):
//   the tokens in a Dex's vault are at least the sum of the money its accounts record: every portfolio's capital + totalLockedMm, plus every market's
//   realizedPool + insurance + rewardAccrued (fees) + buffer.
// Unpaid gains (posPnl, totalPosPnl) are NOT money and are not in the sum ("Unpaid gains are not money yet, so they do not count"); insFronted is a record of what
// was lent, not money. Every instruction moves the sum by exactly the tokens that enter or leave the vault (MoneyBooked), so
//   surplus = vault - owed   is 0 on a new Dex, never negative, and changes only when somebody sends tokens to the vault by hand.
// Compared to the atom, with no tolerance: surplus < 0 = CRIT, surplus falls = CRIT (latched), surplus grows = WARN.
//
// The Dex holds no totals, so every term is read from accounts. They come from ONE getProgramAccounts answer (one node, one slot); the vault is read before it. When
// the two slots differ and the figures do not agree, the vault is read once more behind the scan: an unchanged balance makes the pair good, a changed one means money
// moved in between, and the pass reads again.
import { parseDex } from "./vendor/accounts.mjs";
import { STATUS, MAX_OI, MAX_RAW, SIDE, PORTFOLIO_HEADER_SIZE, LEG_SIZE, MAX_LEGS, LegOff } from "./vendor/constants.mjs";
import { core, readCore, marketsOfDex, portfoliosOfDex, scanComplete } from "./chain.mjs";
import { parseTokenAccount, TOKEN_PROGRAM } from "../../lib/layout.mjs";
import { ok, crit, warn } from "../result.mjs";

const C = "conservation";
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const sum = (xs, f) => xs.reduce((a, x) => a + f(x), 0n);

export function owedBy(markets, portfolios) {
  const r = {
    capital: sum(portfolios, (p) => p.capital), locked: sum(portfolios, (p) => p.totalLockedMm), pool: sum(markets, (m) => m.realizedPool),
    insurance: sum(markets, (m) => m.insurance), buffer: sum(markets, (m) => m.buffer), fees: sum(markets, (m) => m.rewardAccrued),
  };
  return { ...r, total: r.capital + r.locked + r.pool + r.insurance + r.buffer + r.fees, unpaid: sum(markets, (m) => m.totalPosPnl), lent: sum(markets, (m) => m.insFronted) };
}

/** problems of the Dex and vault accounts alone -> { problems, d, amount } (amount null = the balance proves nothing) */
function pairProblems(ctx, dex, pair) {
  const p = [], d = parseDex(pair.account.data);
  if (!pair.vault) return { problems: [{ code: "CONS_VAULT_MISSING", reason: `the vault token account ${pair.vaultKey} (PDA ["dvlt", dex]) does not exist` }], d, amount: null };
  const t = parseTokenAccount(pair.vault.data), idp = [], manifest = ctx.cfg.dexVaults?.get(dex);
  if (pair.vault.owner !== TOKEN_PROGRAM) idp.push(`is owned by ${pair.vault.owner}, not the SPL Token program`);
  if (d.vault.toBase58() !== pair.vaultKey) idp.push(`is not what the Dex names (${d.vault.toBase58()}), PDA(["dvlt", dex], Core) is ${pair.vaultKey}`);
  if (manifest && manifest !== pair.vaultKey) idp.push(`is not the manifest's dexVault ${manifest}`);
  if (t.owner !== pair.vaultKey) idp.push(`is a token account owned by ${t.owner}, not by itself`);
  if (idp.length) p.push({ code: "CONS_VAULT_IDENTITY", reason: `the vault ${pair.vaultKey} ${idp.join("; ")}: its balance proves nothing about custody` });
  if (t.mint !== d.quoteMint.toBase58()) p.push({ code: "CONS_VAULT_MINT", reason: `vault mint ${t.mint} != Dex.quoteMint ${d.quoteMint.toBase58()}` });
  if (t.state !== 1) p.push({ code: "CONS_VAULT_STATE", reason: `vault token account state ${t.state} (1 = initialized; 2 = FROZEN: withdrawals impossible)` });
  return { problems: p, d, amount: t.amount };
}

/** the sums over positions and the limits that are true of everything Core made (Audit/Positions.lean `Sane`, `Limits`, `SumsExact`) */
export function saneProblems(markets, portfolios) {
  const p = [], byKey = new Map(markets.map((m) => [m.pubkey, m]));
  const held = new Map(markets.map((m) => [m.pubkey, { long: 0n, short: 0n, unpaid: 0n, sided: 0n }]));
  for (const x of portfolios) {
    let mm = 0n, im = 0n, lock = 0n;
    for (const l of x.legs) {
      mm += l.cachedMm; im += l.cachedIm; lock += l.lockedMm;
      const key = l.market.toBase58(), m = byKey.get(key), h = held.get(key);
      if (!m) { p.push({ code: "CONS_LEG_MARKET", portfolio: x.pubkey, reason: `portfolio ${x.pubkey} holds a position in ${key}, which is no market of this Dex` }); continue; }
      if (m.marketId !== l.marketId) p.push({ code: "CONS_LEG_MARKET", portfolio: x.pubkey, reason: `portfolio ${x.pubkey}: position says market number ${l.marketId}, market ${key} is number ${m.marketId}` });
      if (l.side === SIDE.LONG) h.long += l.rawBasis;
      if (l.side === SIDE.SHORT) h.short += l.rawBasis;
      if (l.side !== SIDE.FLAT) h.sided += 1n;
      h.unpaid += l.posPnl;
    }
    if (new Set(x.legs.map((l) => l.marketId)).size !== x.legs.length) p.push({ code: "CONS_PORTFOLIO_LEGS", portfolio: x.pubkey, reason: `portfolio ${x.pubkey} holds one market twice` });
    if (mm !== x.totalMm || im !== x.totalIm || lock !== x.totalLockedMm) p.push({ code: "CONS_PORTFOLIO_LEGS", portfolio: x.pubkey, reason: `portfolio ${x.pubkey}: its positions hold mm/im/locked ${mm}/${im}/${lock}, its header says ${x.totalMm}/${x.totalIm}/${x.totalLockedMm}` });
    for (let j = 0; j < MAX_LEGS; j++) { // a free place is all zeros: money left in one would be counted nowhere
      const at = PORTFOLIO_HEADER_SIZE + j * LEG_SIZE;
      if (x.raw[at + LegOff.active] === 0 && x.raw.subarray(at, at + LEG_SIZE).some((b) => b !== 0)) p.push({ code: "CONS_PORTFOLIO_LEGS", portfolio: x.pubkey, reason: `portfolio ${x.pubkey}: free place ${j} is not zero` });
    }
  }
  for (const m of markets) {
    const h = held.get(m.pubkey), id = `market ${m.marketId}`;
    if (m.status === STATUS.ACTIVE && m.oiLong !== m.oiShort) p.push({ code: "CONS_OI_IMBALANCE", marketId: m.marketId, reason: `${id}: oiLong ${m.oiLong} != oiShort ${m.oiShort} in an active market` });
    if (m.oiLong > m.rawBasisLong || m.oiShort > m.rawBasisShort) p.push({ code: "CONS_OI_OVER_BASIS", marketId: m.marketId, reason: `${id}: oi ${m.oiLong}/${m.oiShort} > rawBasis ${m.rawBasisLong}/${m.rawBasisShort}` });
    if (m.oiLong > MAX_OI || m.oiShort > MAX_OI || m.rawBasisLong > MAX_RAW || m.rawBasisShort > MAX_RAW || (m.status === STATUS.RESOLVED && m.insFronted !== 0n)) p.push({ code: "CONS_MARKET_LIMITS", marketId: m.marketId, reason: `${id}: outside the limits Core keeps (oi ${m.oiLong}/${m.oiShort}, rawBasis ${m.rawBasisLong}/${m.rawBasisShort}, lent ${m.insFronted}, status ${m.statusName})` });
    const over = [[h.long, m.rawBasisLong, "long units"], [h.short, m.rawBasisShort, "short units"], [h.unpaid, m.totalPosPnl, "unpaid gains"], [h.sided, m.activeLegs, "open positions"]].filter(([part, whole]) => part > whole);
    if (over.length) p.push({ code: "CONS_MARKET_PARTS", marketId: m.marketId, reason: `${id}: the portfolios hold more than the market counts: ${over.map(([part, whole, w]) => `${w} ${part} > ${whole}`).join(", ")}` });
  }
  return p;
}

export async function checkConservation(ctx) {
  const out = [];
  const st = (ctx.state.conservation ??= {});
  for (const { label, dex } of ctx.cfg.dexes) {
    const subject = `${label}:${dex.slice(0, 8)}`;
    try { out.push(...(await oneDex(ctx, subject, dex))); }
    catch (e) { out.push(crit(C, "CONS_READ_ERROR", subject, `could not complete the conservation check: ${e.message}`, { dex, incomplete: true })); }
    // only a pass that compared the sum confirms it: say how long ago the last one was
    const now = ctx.opts?.now ?? Date.now(), seen = (st.firstSeenAt ??= {}), good = (st.deepOkAt ??= {}), th = ctx.cfg.thresholds;
    seen[subject] ??= now;
    if (out.some((r) => r.code === "CONS_OK" && r.subject === subject)) good[subject] = now;
    const since = (now - (good[subject] ?? seen[subject])) / 1000;
    if (since > th.consConfirmWarnSec) out.push((since > th.consConfirmCritSec ? crit : warn)(C, "CONS_NOT_CONFIRMED", subject, `the vault has not been confirmed to cover what is owed for ${Math.round(since / 60)} min`, { dex, sinceSec: Math.round(since) }));
  }
  return out;
}

async function oneDex(ctx, subject, dex) {
  let s = await core(ctx);
  const first = s.pairs.get(dex);
  if (!first.account) return [crit(C, "CONS_DEX_MISSING", subject, `Dex account ${dex} does not exist`, { dex, incomplete: true })];
  if (first.account.owner !== ctx.cfg.corePid) return [crit(C, "CONS_DEX_OWNER", subject, `Dex ${dex} is owned by ${first.account.owner}, not the Core program ${ctx.cfg.corePid}`, { dex, incomplete: true })];
  try { parseDex(first.account.data); } catch (e) { return [crit(C, "CONS_DEX_PARSE", subject, e.message, { dex, incomplete: true })]; }

  const st = ((ctx.state.conservation ??= {})[dex] ??= {});
  const base = st.surplus === undefined ? 0n : BigInt(st.surplus); // a new Dex has no surplus
  const clock = await ctx.clock(), limit = BigInt(ctx.th.snapshotLagSlots), sleepMs = ctx.opts.retrySleepMs ?? 1500;
  const alarm = (p, slot) => { const { code, reason, ...rest } = p; return crit(C, code, p.marketId !== undefined ? `${subject}/market-${p.marketId}` : subject, `${reason} [slot ${slot}]`, { dex, slot, ...rest }); };

  const tries = [];
  let judged = null;
  for (let attempt = 0; attempt < 3 && !judged; attempt++) {
    if (attempt) { await sleep(sleepMs); s = await readCore(ctx); }
    const pair = s.pairs.get(dex);
    if (!pair.account) return [crit(C, "CONS_DEX_MISSING", subject, `Dex account ${dex} does not exist`, { dex, incomplete: true })];
    const pp = pairProblems(ctx, dex, pair);
    if (pp.amount === null) return [...pp.problems.map((p) => alarm(p, s.vaultSlot)), warn(C, "CONS_NOT_COMPARED", subject, "without a vault account there is nothing to compare", { dex, incomplete: true })];
    // a node behind the one that answered before (or far behind the Clock) shows the books from before a loss: never a verdict, never a clear
    const oldest = s.slot === null || s.vaultSlot === null ? null : (s.slot < s.vaultSlot ? s.slot : s.vaultSlot);
    const lastSlot = st.lastSlot === undefined ? null : BigInt(st.lastSlot);
    if (oldest === null || !scanComplete(s, dex) || (lastSlot !== null && oldest < lastSlot) || clock.slot - oldest > limit) {
      const why = !scanComplete(s, dex) ? "the getProgramAccounts answer does not hold the Dex itself: it is incomplete" : oldest === null ? "an answer carries no slot" : `read at slot ${oldest}, ${lastSlot !== null && oldest < lastSlot ? `older than slot ${lastSlot} already seen` : `${clock.slot - oldest} slots behind the Clock`}`;
      return [...pp.problems.map((p) => alarm(p, s.vaultSlot)), warn(C, "CONS_STALE_SNAPSHOT", subject, `${why}: the sum was NOT compared and clears nothing (RB-6)`, { dex, slot: oldest, lastSlot, clockSlot: clock.slot, incomplete: true })];
    }
    const markets = marketsOfDex(s, dex), portfolios = portfoliosOfDex(s, dex), owed = owedBy(markets, portfolios);
    const done = (vaultSlotHigh) => ({ s, pp, markets, portfolios, owed, vault: pp.amount, top: vaultSlotHigh });
    if (s.slot === s.vaultSlot || pp.amount - owed.total === base) { judged = done(s.slot); break; }
    const after = await ctx.rpc.getMultiple([pair.vaultKey], { minContextSlot: s.slot, supersede: true });
    const later = after.accounts[0] ? parseTokenAccount(after.accounts[0].data).amount : null;
    if (after.slot !== null && after.slot >= s.slot && later === pp.amount) { judged = done(after.slot); break; }
    tries.push({ owed: owed.total, before: pp.amount, after: later, slot: s.slot });
  }
  if (!judged) {
    // money kept moving. A shortfall that EVERY reading shows, even against the larger of its two balances, is not movement.
    const short = tries.map((t) => t.owed - (t.after !== null && t.after > t.before ? t.after : t.before));
    if (short.every((d) => d > 0n)) {
      const least = short.reduce((a, b) => (b < a ? b : a));
      return [alarm({ code: "CONS_VAULT_SHORT", delta: -least, reason: `in ${tries.length} readings the vault held less than the accounts record (at least ${least} short)` }, tries.at(-1).slot), warn(C, "CONS_NOT_COMPARED", subject, "the vault balance moved during every reading", { dex, incomplete: true })];
    }
    return [warn(C, "CONS_VAULT_MOVING", subject, `the vault balance changed during each of ${tries.length} readings: the sum was not compared this pass`, { dex, tries: tries.length, incomplete: true })];
  }

  const { s: snap, pp, markets, portfolios, owed, vault } = judged, slot = snap.slot, out = [];
  if (!ctx.unreliable && (st.lastSlot === undefined || judged.top > BigInt(st.lastSlot))) st.lastSlot = judged.top.toString();
  for (const p of pp.problems) out.push(alarm(p, slot));
  const surplus = vault - owed.total;
  const books = `capital ${owed.capital} + locked ${owed.locked} + pool ${owed.pool} + insurance ${owed.insurance} + buffer ${owed.buffer} + fees ${owed.fees} = ${owed.total}`;
  const sane = saneProblems(markets, portfolios);
  for (const p of sane) out.push(alarm(p, slot));

  // The surplus only grows, and only by a hand-made transfer. A fall is latched (the baseline stays) until it is back or acknowledged; a growth becomes the new
  // baseline when a second pass sees it too, so that one bad answer (a cut list of accounts) cannot raise the baseline and then look like a loss for ever.
  const acked = (ctx.opts.ackSurplus ?? []).includes(`${dex}:${surplus}`);
  if (surplus < 0n) out.push(alarm({ code: "CONS_VAULT_SHORT", delta: surplus, reason: `the vault holds ${vault} but the accounts record ${owed.total} (${books}): SHORT by ${-surplus}` }, slot));
  if (surplus < base) {
    if (acked && surplus >= 0n) { st.surplus = surplus.toString(); delete st.pending; out.push(warn(C, "CONS_SURPLUS_ACKED", subject, `an operator acknowledged the fall of the vault surplus from ${base} to ${surplus} [slot ${slot}]`, { dex, slot, prev: base, surplus })); }
    else if (surplus >= 0n || base > 0n) out.push(crit(C, "CONS_SURPLUS_DECREASED", subject, `vault surplus (vault - owed) fell from ${base} to ${surplus} [slot ${slot}]: tokens left the vault outside the books, or a book gained money out of nothing. Stays CRIT until it is back or acknowledged (--ack-surplus ${dex}:${surplus < 0n ? 0n : surplus})`, { dex, slot, prev: base, surplus }));
  } else if (surplus > base) {
    out.push(warn(C, "CONS_SURPLUS_GREW", subject, `the vault holds ${surplus} more than the accounts record (was ${base}): somebody sent tokens to the vault by hand, or a book lost money [slot ${slot}]`, { dex, slot, prev: base, surplus }));
    if (st.pending !== undefined && surplus >= BigInt(st.pending)) { st.surplus = st.pending; delete st.pending; } else st.pending = surplus.toString();
  } else { st.surplus = surplus.toString(); delete st.pending; }

  if (surplus >= 0n && !pp.problems.length && !sane.length) {
    out.push(ok(C, "CONS_OK", subject, `vault ${vault} = owed ${owed.total} + surplus ${surplus} (${books}); not owed: unpaid gains ${owed.unpaid}, lent insurance ${owed.lent}; ${markets.length} markets, ${portfolios.length} portfolios [slot ${slot}]`,
      { dex, slot, vault, owed: owed.total, surplus, ...owed, markets: markets.length, portfolios: portfolios.length, deep: true }));
  }
  return out;
}
