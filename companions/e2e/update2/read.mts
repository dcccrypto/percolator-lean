/** read.ts SNAP.json.gz [OUT.tsv] : what the first update means for every market and pool of a picture made by snap.py. Reads one file, nothing else.
 *  Uses the functions of the merged client (percolator-lean 1522532d), no rules of its own but the two lines of docs/update-1.md: 20,000 and 2,000 shares. */
import fs from "node:fs"; import zlib from "node:zlib";
import { createRequire } from "node:module";
const PL = process.env.PL ?? new URL("../w/pl/companions", import.meta.url).pathname /** the companions folder of a clone at rw/launch */, { PublicKey } = createRequire(`${PL}/package.json`)("@solana/web3.js");
const core = await import(`${PL}/core2/index.ts`), rc = await import(`${PL}/client/risk.ts`), la = await import(`${PL}/client/launcher.ts`), fr = await import(`${PL}/client/feedrelay.ts`);
const S = JSON.parse(zlib.gunzipSync(fs.readFileSync(process.argv[2])).toString()), P = S.programs;
const acc = (k: string) => { const a = S.accounts[k]; return a ? { data: Buffer.from(a.data[0], "base64"), owner: new PublicKey(a.owner), lamports: a.lamports } : null; };
const list = (n: string) => S.lists[n].keys.map((k: string) => ({ k, d: acc(k)!.data }));
const usd = (x: bigint) => `$${(Number(x) / 1e6).toFixed(2)}`, OLD_LINE = 20_000n, NEW_LINE = la.MIN_POOL_SHARES as bigint;
const clock = acc("SysvarC1ock11111111111111111111111111111111")!.data, now = clock.readBigInt64LE(32), slot = clock.readBigUInt64LE(0);
const cfgs = new Map(list("launcher.544").map((x: any) => [x.k, la.parseLauncherCfg(x.d)])), IM = new PublicKey(P.insurance_module.id), RC = new PublicKey(P.risk_controller.id), LA = new PublicKey(P.launcher.id);
const recs = new Map<string, any>(); for (const x of list("launcher.272")) { const r = la.parseMarketRecord(x.d); recs.set(r.market.toBase58(), { ...r, key: new PublicKey(x.k) }); }
const pools = new Map<string, any[]>(); const unread: string[] = []; for (const x of list("risk_controller.472")) { let c: any; try { c = rc.parseRiskCfg(x.d); } catch { c = null; } if (!c) { unread.push(x.k); continue; } const m = c.market.toBase58(); pools.set(m, [...(pools.get(m) ?? []), { ...c, key: x.k, d: x.d }]); }
const insPools = new Map(list("insurance_module.168").map((x: any) => [x.k, core.parseInsPool(x.d)])), receipts = list("insurance_module.128").map((x: any) => ({ k: x.k, ...core.parseModuleInsReceipt(x.d) }));
const rows: any[] = [];
for (const x of list("percolator.424")) {
  let m: any; try { m = core.parseMarket(x.d); } catch (e: any) { rows.push({ market: x.k, act: "NOT READABLE", why: String(e.message) }); continue; }
  const key = new PublicKey(x.k), r = recs.get(x.k), c = r && cfgs.get(r.cfg.toBase58()), bp = m.bufferAuth?.toBase58(), ip: any = bp && insPools.get(bp), raw = bp && acc(bp);
  const ours = !!(c && raw && la.isOurBufferPool(c, { key, data: x.d }, raw)), shares: bigint = ours ? ip.totalShares : 0n, ps = pools.get(x.k) ?? [], fees: bigint = m.rewardAccrued, ends = m.status >= 2;
  const asks = receipts.filter((q: any) => q.pool.toBase58() === bp && q.pendingWithdrawShares > 0n);
  // step 0 pays now; after step 3 the held ones; a pool under the new line has nothing to lose by either
  let act = "", why = ""; if (fees === 0n) act = "-"; else if (!r) { act = "none: no record of our Launcher"; } else if (!ours) { act = "either"; why = "buffer pool is not this market's"; } else if (shares < NEW_LINE) { act = "either"; why = "nobody's buffer: under 2,000 shares before and after"; }
  else if (ends) { act = "HOLD"; why = "resolved"; } else if (shares < OLD_LINE) { act = "HOLD"; why = "2,000 to 19,999 shares"; } else act = "STEP 0";
  rows.push({ market: x.k, status: m.statusName, st: m.status, user: m.maxMoveBps === 90n, dex: m.dex.toBase58().slice(0, 6), cfg: r ? r.cfg.toBase58().slice(0, 6) : "none", fees, shares, buffer: m.buffer, act, why, drains: fr.termsDrain(m), termsOk: m.maxMoveBps === 90n ? fr.userTermsOk(m) : null, oi: m.oiLong + m.oiShort,
    thin: ip ? ip.totalShares > 1000n * m.buffer : false, near: ip ? ip.totalShares > (1n << 63n) : false, poolShares: ip?.totalShares ?? 0n, asks: asks.length, askShares: asks.reduce((a: bigint, q: any) => a + q.pendingWithdrawShares, 0n),
    pools: ps.length, locks: ps.filter((p: any) => rc.lockOf(p.d)).length, notice: ps.filter((p: any) => rc.lockOf(p.d)?.end != null).length, planted: ps.filter((p: any) => !rc.lockOf(p.d) && p.d.readBigUInt64LE(216) === rc.LOCK_MARK[0]).length, byte6: ps.map((p: any) => p.d[6]).join("/"),
    onePool: r && m.rewardRecipient ? rc.onePool(LA, r.key, m) : false, relay: r ? !!acc(r.adapterCfg.toBase58()) : false });
}
const say = (t: string, f: (r: any) => boolean, l: (r: any) => string = () => "") => { const h = rows.filter(f); console.log(`\n${t}: ${h.length}`); for (const r of h) console.log(`  ${r.market} ${l(r)}`.trimEnd()); };
const count = (f: (r: any) => any) => { const m = new Map<string, number>(); for (const r of rows) m.set(String(f(r)), (m.get(String(f(r))) ?? 0) + 1); return [...m].sort((a, b) => b[1] - a[1]).map(([k, n]) => `${n} ${k}`).join(", "); };
console.log(`picture of ${S.at}, slots ${S.slot0} to ${S.slot1}, chain clock ${new Date(Number(now) * 1000).toISOString()}`);
console.log(`${rows.length} markets: ${count((r) => r.status)}; ${rows.filter((r) => r.user).length} of users; dex ${count((r) => r.dex)}; launcher config ${count((r) => r.cfg)}; ${[...pools.values()].flat().length} pools, ${unread.length} pool accounts not readable ${unread.join(" ")}`);
const info = (r: any) => `${r.status} fees ${usd(r.fees)}, stakers' 16 % ${usd((r.fees * 1600n) / 10000n)}, ${r.shares} shares, buffer ${usd(r.buffer)}, dex ${r.dex} ${r.why}`;
say("STEP 0: pay out now (runs or winds down, 20,000 shares or more, fees wait)", (r) => r.act === "STEP 0", info);
say("HOLD until step 3 is checked", (r) => r.act === "HOLD", info);
say("fees wait, nobody's money changes hands by the update (either time)", (r) => r.act === "either", info);
say("fees wait, not a market of our Launcher", (r) => r.act?.startsWith("none"), info);
say("could become HOLD: resolved or 2,000 to 19,999 shares, no fees now", (r) => r.act === "-" && r.shares >= NEW_LINE && (r.st === 2 || r.shares < OLD_LINE), info);
say("termsDrain: leave out of site and order servers, tell holders to close", (r) => r.drains, (r) => `${r.status} open ${r.oi}`);
say("more than 1,000 shares for a unit of cash (takes no deposit after step 2)", (r) => r.thin, (r) => `${r.poolShares} shares, buffer ${usd(r.buffer)}`);
say("share count near its end (over 2^63)", (r) => r.near); say("a lock or a notice already", (r) => r.locks > 0 || r.notice > 0); say("lock bytes planted without the bit", (r) => r.planted > 0); say("byte 6 over 3 in a pool", (r) => String(r.byte6 ?? "").split("/").some((b) => Number(b) > 3));
say("more than one pool", (r) => r.pools > 1); say("market of a user without a pool (would get a locked one after step 5)", (r) => r.user && r.pools === 0, (r) => `${r.status} dex ${r.dex} relay ${r.relay ? "there" : "none"} terms ${r.termsOk ? "accepted after step 4" : "REFUSED after step 4 (982)"}`);
say("buffer requests open", (r) => r.asks > 0, (r) => `${r.status} ${r.asks} request(s), ${r.askShares} shares, fees ${usd(r.fees)}`);
if (process.argv[3]) { const ks = Object.keys(rows[0]); fs.writeFileSync(process.argv[3], [ks.join("\t"), ...rows.map((r) => ks.map((k) => String(r[k] ?? "")).join("\t"))].join("\n") + "\n"); console.log(`\nall rows: ${process.argv[3]}`); }

/** what update1.sh goes by */
if (process.env.JSON_OUT) { const k = (f: (r: any) => any) => rows.filter(f).map((r) => r.market), of = (f: (p: any, r: any) => any) => rows.flatMap((r) => (pools.get(r.market) ?? []).filter((p: any) => f(p, r)).map((p: any) => ({ cfg: p.key, market: r.market })));
  fs.writeFileSync(process.env.JSON_OUT, JSON.stringify({ at: S.at, slot: Number(slot), markets: rows.length, unread: rows.filter((r) => r.act === "NOT READABLE").map((r) => r.market), step0: k((r) => r.act === "STEP 0"), hold: k((r) => r.act === "HOLD"), either: k((r) => r.act === "either"),
    could: k((r) => r.act === "-" && r.shares >= NEW_LINE && (r.st === 2 || r.shares < OLD_LINE)), drains: k((r) => r.drains), thin: k((r) => r.thin), resolvedFees: k((r) => r.st === 2 && r.fees > 0n), resolvedAsks: k((r) => r.st === 2 && r.asks > 0),
    poolless: k((r) => r.user && r.pools === 0 && r.st === 0), locked: of((p) => rc.lockOf(p.d)), notice: of((p) => rc.lockOf(p.d)?.end != null), unlocked: of((p, r) => r.user && !rc.lockOf(p.d)).map((x) => x.cfg) }, null, 1)); }
