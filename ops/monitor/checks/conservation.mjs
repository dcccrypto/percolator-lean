// Check (a): money conservation per Dex.
//
// The invariant (INVARIANTS.md row 1 at the PINNED Core rev, percolator-lean a653dcf: the "5-bucket custody" theorem; the INVARIANTS.md on
// the int/lean-1217 base is the older 4-bucket text; Percolator/Layout.lean Dex doc):
//     C + I + R + F + B == V   and   V <= SPL vault balance      ("V <= T, not =: unsolicited transfers only add")
// with C = Dex.totalCapital, I = totalInsurance, R = totalResidual, F = totalRewards, B = totalBuffer, V = Dex.vaultBalance.
// ALL markets of a Dex share ONE vault, so the invariant is per Dex; "per market" results carry that market's share of the
// bucket sums (Σ over markets of insurance / realizedPool / rewardAccrued / buffer must equal I / R / F / B).
//
// NOTE (differs from the brief's "V == SPL vault"): the Lean theorem is V <= SPL. SPL < V is insolvency (CRIT). SPL > V is a
// donation (someone sent tokens to the vault) and is not a violation; we only WARN when the surplus GROWS between passes
// (unexplained inflow) and CRIT if it ever SHRINKS (theorem: surplus never decreases).
//
// RPC cost per Dex per pass: cheap tier = 1 getAccountInfo(dex) + 1 getMultipleAccounts([dex, vault]) + 1 getProgramAccounts(markets,
// 464 B each). Deep tier adds 1 getProgramAccounts(portfolios, 976 B each: O(users) bytes, the expensive call; run it every
// `deepEvery` passes). A cross-account sum mismatch is re-read up to 2 more times before it is reported (accounts are read at
// different slots; the Dex-internal checks come from ONE account pair read atomically and are never retried).
import { parseDex, parseTokenAccount, wrapAdd64, STATUS, ADL_ONE, TOKEN_PROGRAM, SEED_DEX_VAULT } from "../../lib/layout.mjs";
import { findProgramAddress } from "../../lib/pda.mjs";
import { b58decode } from "../../lib/base58.mjs";
import { ok, crit, warn } from "../result.mjs";

const C = "conservation";
/** codes that depend on the Dex/vault pair only (not on markets or portfolios) */
const PAIR_CODES = new Set(["CONS_SUM", "CONS_VAULT_SHORT", "CONS_VAULT_IDENTITY", "CONS_VAULT_MINT", "CONS_VAULT_STATE"]);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

export async function checkConservation(ctx) {
  const out = [];
  // `out.notEvaluated`: results this pass could NOT evaluate even though the check ran (the portfolio-derived codes on a --deep-every skip pass).
  // The alert router must neither clear nor count a clean pass for those: "not looked at" is not "fine".
  out.notEvaluated = [];
  state(ctx).passes = (state(ctx).passes ?? 0) + 1;
  for (const { label, dex } of ctx.cfg.dexes) {
    try { const r = await oneDex(ctx, label, dex); out.push(...r); out.notEvaluated.push(...(r.notEvaluated ?? [])); }
    catch (e) { out.push(crit(C, "CONS_READ_ERROR", `${label}:${dex.slice(0, 8)}`, `could not complete the conservation check: ${e.message}`, { dex, incomplete: true })); }
    // a COMPLETE pass (portfolio sum included) is what confirms conservation: say how long ago the last one was, by its own code (22 Dec: passes reported ok while it had not completed for hours)
    const subj = `${label}:${dex.slice(0, 8)}`, now = ctx.opts?.now ?? Date.now(), st = state(ctx), seen = ((st.deepOkAt ??= {}), (st.firstSeenAt ??= {}));
    st.firstSeenAt[subj] ??= now;
    if (out.some((r) => r.code === "CONS_OK" && r.subject === subj && r.data?.deep)) st.deepOkAt[subj] = now;
    void seen;
    const since = (now - (st.deepOkAt[subj] ?? st.firstSeenAt[subj])) / 1000, th = ctx.cfg.thresholds;
    if (since > th.consConfirmCritSec) out.push(crit(C, "CONS_NOT_CONFIRMED", subj, `no complete conservation pass (portfolio sum) for ${Math.round(since / 60)} min (limit ${th.consConfirmCritSec / 60} min): the vault/portfolio sum is unconfirmed`, { dex, sinceSec: Math.round(since) }));
    else if (since > th.consConfirmWarnSec) out.push(warn(C, "CONS_NOT_CONFIRMED", subj, `no complete conservation pass (portfolio sum) for ${Math.round(since / 60)} min (limit ${th.consConfirmWarnSec / 60} min)`, { dex, sinceSec: Math.round(since) }));
  }
  if (!ctx.cfg.dexes.length) out.push(warn(C, "CONS_NO_DEX", "manifest", "manifest names no Dex: conservation was not checked"));
  return out;
}

const state = (ctx) => (ctx.state.conservation ??= {});

const vaultCache = new Map();
/** PDA(["dvlt", dex], Core): where Core's vault token account must live (vendored constants.ts DEX_VAULT). null when the Core id is unknown. */
function expectedVault(ctx, dex) {
  if (!ctx.cfg.corePid) return null;
  const k = `${dex}|${ctx.cfg.corePid}`;
  if (!vaultCache.has(k)) vaultCache.set(k, findProgramAddress([Buffer.from(SEED_DEX_VAULT), b58decode(dex)], ctx.cfg.corePid)[0]);
  return vaultCache.get(k);
}

async function snapshot(ctx, dex, vaultKey, withPortfolios, fresh) {
  const { rpc } = ctx;
  const pair = await rpc.getMultiple([dex, vaultKey], fresh ? { supersede: true } : undefined); // (the confirming re-read replaces the first one: conservation judges the pair it uses, and keeps its own highest-slot mark)
  const [dexAcc, vaultAcc] = pair.accounts;
  if (!dexAcc) throw new Error("Dex account vanished");
  if (!vaultAcc) return { missingVault: true, slot: pair.slot };
  const d = parseDex(dexAcc.data), t = parseTokenAccount(vaultAcc.data);
  const mk = await ctx.markets(dex, fresh);
  const pf = withPortfolios ? await ctx.portfolios(dex, fresh) : null;
  return { slot: pair.slot, vaultKey, expectedVault: expectedVault(ctx, dex), manifestVault: ctx.cfg.dexVaults?.get(dex) ?? null, d, t, markets: mk.markets, marketsSlot: mk.slot, portfolios: pf?.portfolios ?? null, portfoliosSlot: pf?.slot ?? null, dexOwner: dexAcc.owner, vaultOwner: vaultAcc.owner };
}

function crossProblems(s) {
  const { d, markets, portfolios } = s, p = [];
  const sum = (f) => markets.reduce((a, m) => a + m[f], 0n);
  const rows = [["buffer", "B", d.totalBuffer, "totalBuffer"], ["rewardAccrued", "F", d.totalRewards, "totalRewards"], ["insurance", "I", d.totalInsurance, "totalInsurance"], ["realizedPool", "R", d.totalResidual, "totalResidual"]];
  for (const [f, name, want, dexField] of rows) {
    const got = sum(f);
    if (got !== want) p.push({ code: "CONS_MARKET_SUM", bucket: name, field: f, got, want, delta: got - want, reason: `sum over ${markets.length} markets of ${f} = ${got} but Dex.${dexField} (${name}) = ${want} (delta ${got - want})`, markets: markets.map((m) => ({ marketId: m.marketId, value: m[f] })) });
  }
  if (portfolios) {
    const cap = portfolios.reduce((a, x) => a + x.capital + x.totalLockedMm, 0n);
    if (cap !== d.totalCapital) p.push({ code: "CONS_CAPITAL_SUM", bucket: "C", got: cap, want: d.totalCapital, delta: cap - d.totalCapital, reason: `sum over ${portfolios.length} portfolios of capital + lockedMm = ${cap} but Dex.totalCapital (C) = ${d.totalCapital} (delta ${cap - d.totalCapital})` });
  }
  return p;
}

function localProblems(s) {
  const { d, t, markets, portfolios } = s, p = [];
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  if (sum !== d.vaultBalance) p.push({ code: "CONS_SUM", delta: sum - d.vaultBalance, reason: `C + I + R + F + B = ${sum} but V = ${d.vaultBalance} (delta ${sum - d.vaultBalance}): C ${d.totalCapital} I ${d.totalInsurance} R ${d.totalResidual} F ${d.totalRewards} B ${d.totalBuffer}` });
  if (t.amount < d.vaultBalance) p.push({ code: "CONS_VAULT_SHORT", delta: t.amount - d.vaultBalance, reason: `SPL vault holds ${t.amount} but V = ${d.vaultBalance}: the vault is SHORT by ${d.vaultBalance - t.amount}` });
  // the vault account must BE the Core vault: owned by the SPL Token program, at PDA(["dvlt", dex], Core), and the one the manifest names
  const idp = [];
  if (s.vaultOwner !== TOKEN_PROGRAM) idp.push(`is owned by ${s.vaultOwner}, not the SPL Token program ${TOKEN_PROGRAM}`);
  if (s.expectedVault && s.expectedVault !== s.vaultKey) idp.push(`is ${s.vaultKey} but PDA(["dvlt", dex], Core) is ${s.expectedVault}`);
  if (s.manifestVault && s.manifestVault !== s.vaultKey) idp.push(`is ${s.vaultKey} but the manifest's dexVault is ${s.manifestVault}`);
  if (idp.length) p.push({ code: "CONS_VAULT_IDENTITY", reason: `the account the Dex names as its vault ${idp.join("; ")}: the balance read from it proves nothing about custody` });
  if (t.mint !== d.quoteMint) p.push({ code: "CONS_VAULT_MINT", reason: `vault token account mint ${t.mint} != Dex.quoteMint ${d.quoteMint}` });
  if (t.state !== 1) p.push({ code: "CONS_VAULT_STATE", reason: `vault token account state ${t.state} (1 = initialized; 2 = FROZEN: withdrawals impossible)` });
  for (const m of markets) {
    const id = `market ${m.marketId}`, wind = m.status === STATUS.WINDDOWN;
    if (m.status <= STATUS.WINDDOWN && wrapAdd64(m.insFronted, m.cumRepaid) !== m.cumFronted) p.push({ code: "CONS_FRONT_COUNTER", marketId: m.marketId, reason: `${id}: insFronted ${m.insFronted} + cumRepaid ${m.cumRepaid} != cumFronted ${m.cumFronted} (mod 2^64)` });
    if (!wind && m.oiLong !== m.oiShort) p.push({ code: "CONS_OI_IMBALANCE", marketId: m.marketId, delta: m.oiLong - m.oiShort, reason: `${id}: oiLong ${m.oiLong} != oiShort ${m.oiShort}` });
    if (m.oiLong > m.maxOi || m.oiShort > m.maxOi) p.push({ code: "CONS_OI_OVER_MAX", marketId: m.marketId, reason: `${id}: oi ${m.oiLong}/${m.oiShort} > maxOi ${m.maxOi}` });
    if (m.oiLong > m.rawBasisLong || m.oiShort > m.rawBasisShort) p.push({ code: "CONS_OI_OVER_BASIS", marketId: m.marketId, reason: `${id}: oi ${m.oiLong}/${m.oiShort} > rawBasis ${m.rawBasisLong}/${m.rawBasisShort}` });
    if (m.adlLong > ADL_ONE || m.adlShort > ADL_ONE) p.push({ code: "CONS_ADL_RANGE", marketId: m.marketId, reason: `${id}: adl ${m.adlLong}/${m.adlShort} > ADL_ONE` });
  }
  for (const x of portfolios ?? []) {
    if (x.legSumMm !== x.totalMm || x.legSumIm !== x.totalIm || x.legSumLockedMm !== x.totalLockedMm) p.push({ code: "CONS_PORTFOLIO_LEGS", portfolio: x.pubkey, reason: `portfolio ${x.pubkey}: leg sums mm/im/locked ${x.legSumMm}/${x.legSumIm}/${x.legSumLockedMm} != totals ${x.totalMm}/${x.totalIm}/${x.totalLockedMm}` });
  }
  return p;
}

async function oneDex(ctx, label, dex) {
  const subject = `${label}:${dex.slice(0, 8)}`, out = [];
  const { account: da } = await ctx.account(dex);
  if (!da) return [crit(C, "CONS_DEX_MISSING", subject, `Dex account ${dex} does not exist`, { dex, incomplete: true })];
  if (da.owner !== ctx.cfg.corePid) return [crit(C, "CONS_DEX_OWNER", subject, `Dex ${dex} is owned by ${da.owner}, not the Core program ${ctx.cfg.corePid}`, { dex, incomplete: true })];
  let d0;
  try { d0 = parseDex(da.data); } catch (e) { return [crit(C, "CONS_DEX_PARSE", subject, e.message, { dex, incomplete: true })]; }
  const st = (state(ctx)[dex] ??= {});
  const deep = ctx.opts.deepEvery ? (state(ctx).passes - 1) % ctx.opts.deepEvery === 0 : true;
  const sleepMs = ctx.opts.retrySleepMs ?? 1500;
  let s = await snapshot(ctx, dex, d0.vault, deep, false);
  if (s.missingVault) return [crit(C, "CONS_VAULT_MISSING", subject, `vault token account ${d0.vault} does not exist`, { dex, vault: d0.vault, incomplete: true })];
  let cross = crossProblems(s);
  for (let attempt = 0; cross.length && attempt < 2; attempt++) {
    await sleep(sleepMs);
    const firstSlot = s.slot, first = s; // a confirming re-read can only move forward
    s = await snapshot(ctx, dex, d0.vault, deep, true);
    if (s.slot < firstSlot) {
      // the lagging retry is never evaluated and clears nothing, but the pair-only checks of the fresh FIRST read still fire (a drained vault must not hide behind a retry that is always behind)
      const pairOnly = localProblems(first).filter((p) => PAIR_CODES.has(p.code)).map(({ reason, code, ...rest }) => crit(C, code, subject, `${reason} [slot ${firstSlot}]`, { dex, slot: firstSlot, ...rest }));
      return [...pairOnly, warn(C, "CONS_STALE_SNAPSHOT", subject, `the confirming re-read of the Dex and vault came back at slot ${s.slot}, older than the first read of this pass (slot ${firstSlot}): a lagging node answered the retry (load-balanced url, or a failover in the middle of the pass). Only the Dex/vault pair checks of the first read were evaluated; nothing clears (RB-6)`, { dex, slot: s.slot, firstSlot, incomplete: true })];
    }
    if (s.missingVault) return [crit(C, "CONS_VAULT_MISSING", subject, `vault token account ${d0.vault} does not exist`, { dex, vault: d0.vault, incomplete: true })];
    cross = crossProblems(s);
  }
  // Data never goes back in time. A snapshot at a slot older than the highest slot already seen for this Dex, or more than snapshotLagSlots behind the
  // Clock slot, came from a lagging node (a load-balanced url, a failover in the middle of the pass): it shows the state from BEFORE any loss and would
  // clear a CONS_VAULT_SHORT. It is not evaluated (incomplete: nothing clears), and the highest slot is NOT lowered.
  const clock = await ctx.clock(), lastSlot = st.lastSlot === undefined ? null : BigInt(st.lastSlot), limit = BigInt(ctx.th.snapshotLagSlots);
  const behindSeen = lastSlot !== null && s.slot < lastSlot, behindClock = clock.slot - s.slot > limit;
  if (behindSeen || behindClock) {
    return [warn(C, "CONS_STALE_SNAPSHOT", subject, `the Dex and vault were read at slot ${s.slot}, ${behindSeen ? `older than slot ${lastSlot} already seen for this Dex` : `${clock.slot - s.slot} slots behind the Clock slot ${clock.slot} (limit ${limit})`}: a lagging node answered (load-balanced url, or a failover in the middle of the pass). Conservation was NOT evaluated and clears nothing (RB-6)`, { dex, slot: s.slot, lastSlot, clockSlot: clock.slot, incomplete: true })];
  }
  // The same rule for the getProgramAccounts reads (markets, portfolios): they are often served by other backends than getMultipleAccounts, and a node that lags
  // there shows the markets and portfolios from BEFORE the loss next to a current Dex (CONS_CAPITAL_SUM, CONS_MARKET_SUM, CONS_OI_* would resolve from it).
  // A read with no context slot cannot be shown to be fresh and counts as stale. Only the checks of the Dex/vault pair (read atomically, fresh) still fire.
  const gpaStale = (sl) => sl === null || sl === undefined || (lastSlot !== null && sl < lastSlot) || clock.slot - sl > limit;
  const gpaBad = [["markets", s.marketsSlot], ...(s.portfolios ? [["portfolios", s.portfoliosSlot]] : [])].filter(([, sl]) => gpaStale(sl));
  if (gpaBad.length) {
    if (!ctx.unreliable && (lastSlot === null || s.slot > lastSlot)) st.lastSlot = s.slot.toString(); // the fresh pair is the newest data seen for this Dex even though the markets were stale: record it, so a later pre-incident read cannot pass for current (recheck 4 LOW-A)
    const pairOnly = localProblems(s).filter((p) => PAIR_CODES.has(p.code)).map(({ reason, code, ...rest }) => crit(C, code, subject, `${reason} [slot ${s.slot}]`, { dex, slot: s.slot, ...rest }));
    return [...pairOnly, warn(C, "CONS_STALE_SNAPSHOT", subject, `${gpaBad.map(([w, sl]) => `${w} were read at ${sl === null || sl === undefined ? "no known slot (the answer has no context)" : `slot ${sl}, ${lastSlot !== null && sl < lastSlot ? `older than slot ${lastSlot} already seen for this Dex` : `${clock.slot - sl} slots behind the Clock slot ${clock.slot} (limit ${limit})`}`}`).join("; ")}: a lagging node answered getProgramAccounts (load-balanced url, or a failover in the middle of the pass). The market and portfolio sums were NOT evaluated and clear nothing (RB-6)`, { dex, slot: s.slot, lastSlot, clockSlot: clock.slot, marketsSlot: s.marketsSlot, portfoliosSlot: s.portfoliosSlot, incomplete: true })];
  }
  // the highest data slot seen for this Dex: the max of the three reads (a later read of the same pass is newer data)
  const top = [s.slot, s.marketsSlot, s.portfoliosSlot].filter((x) => x !== null && x !== undefined).reduce((m, x) => (x > m ? x : m));
  if (!ctx.unreliable && (lastSlot === null || top > lastSlot)) st.lastSlot = top.toString(); // (an untrustworthy node's slot must not become the "highest seen")
  const probs = [...localProblems(s), ...cross];
  // (CONS_READ_ERROR too: on a deep pass the portfolio read is what failed; a skip pass does not read portfolios, so it has not shown the read to work again)
  const notEvaluated = s.portfolios ? [] : ["CONS_CAPITAL_SUM", "CONS_PORTFOLIO_LEGS", "CONS_READ_ERROR"].map((code) => ({ code, subject }));
  // No highest slot is recorded for this Dex but alerts of it are open (a state file from before the highest slot was kept, or edited by hand): this pass
  // cannot be told from a lagging node, so it clears nothing; it only records the slot, and the NEXT pass is judged against it.
  if (lastSlot === null) for (const k of Object.keys(ctx.state.alerts ?? {})) { const [kc, kcode, ksub] = k.split("|"); if (kc === C && ctx.state.alerts[k].active && (ksub === subject || ksub?.startsWith(`${subject}/`))) notEvaluated.push({ code: kcode, subject: ksub }); }
  const slot = s.slot, { d, t } = s;
  for (const p of probs) {
    const { reason, code, ...rest } = p;
    out.push(crit(C, code, p.marketId !== undefined ? `${subject}/market-${p.marketId}` : subject, `${reason} [slot ${slot}]`, { dex, slot, ...rest }));
  }
  // surplus tracking: V <= SPL; surplus = SPL - V must never shrink; growth is an unsolicited inflow worth one look
  // (a vault that is SHORT counts as surplus 0: the decrease stays latched while CONS_VAULT_SHORT fires, so the surplus alert is never RESOLVED
  // while the shortfall that replaced it is still open)
  const surplus = t.amount >= d.vaultBalance ? t.amount - d.vaultBalance : 0n;
  // A decrease is LATCHED: the baseline is not lowered, so the alert fires on every pass until the surplus is back at the old baseline (the cause is
  // gone, seen by a re-check) or an operator acknowledges the loss. The acknowledgement names the Dex AND the surplus it accepts as the new baseline
  // (`--ack-surplus DEX:SURPLUS`, one-shot, needs the state file): it covers exactly that value, never a later decrease, never another Dex.
  const acked = (ctx.opts.ackSurplus ?? []).some((x) => x === `${dex}:${surplus}`);
  let decreased = false;
  if (st.surplus !== undefined) {
    const prev = BigInt(st.surplus);
    if (surplus < prev) {
      if (acked && t.amount >= d.vaultBalance) { st.surplus = surplus.toString(); out.push(warn(C, "CONS_SURPLUS_ACKED", subject, `an operator acknowledged the vault surplus decrease: baseline lowered from ${prev} to ${surplus} [slot ${slot}]`, { dex, slot, prev, surplus })); }
      else { decreased = true; out.push(crit(C, "CONS_SURPLUS_DECREASED", subject, `vault surplus (SPL - V) fell from ${prev} to ${surplus} [slot ${slot}]: the surplus can only grow (INVARIANTS.md row 1). Latched: this stays CRIT until the surplus is back at ${prev} or an operator acknowledges it (--ack-surplus ${dex}:${surplus}, one-shot, with the state file)`, { dex, slot, prev, surplus })); }
    }
    else if (surplus > prev) out.push(warn(C, "CONS_SURPLUS_GREW", subject, `vault surplus (SPL - V) grew from ${prev} to ${surplus}: tokens were sent to the vault outside the program (harmless donation, confirm the source)`, { dex, slot, prev, surplus }));
  }
  if (!decreased) { if (!probs.length) st.surplus = surplus.toString(); else if (st.surplus === undefined) st.surplus = surplus.toString(); }
  if (!probs.length) {
    out.push(ok(C, "CONS_OK", subject, `C+I+R+F+B = V = ${d.vaultBalance} <= SPL ${t.amount} (surplus ${surplus}); ${s.markets.length} markets${s.portfolios ? `, ${s.portfolios.length} portfolios` : ", portfolio sum skipped this pass"} [slot ${slot}]`,
      { dex, slot, V: d.vaultBalance, SPL: t.amount, C: d.totalCapital, I: d.totalInsurance, R: d.totalResidual, F: d.totalRewards, B: d.totalBuffer, surplus, markets: s.markets.length, portfolios: s.portfolios?.length ?? null, deep: !!s.portfolios }));
  }
  out.notEvaluated = notEvaluated;
  return out;
}
