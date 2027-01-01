// @vitest-environment node
/** A market with a closing date, from its launch to after the date: the site's own screens and reads on the REAL programs. Every step writes down what the screens show; the rows are printed at the end. */
import { afterAll, expect, it, vi } from "vitest";
const h = vi.hoisted(() => ({ who: null as any, balance: null as bigint | null, send: null as any, feeds: null as any, lane: null as any, keys: new Map<string, any>(), sent: 0 }));
vi.mock("@/lib/tx", async (o) => ({ ...(await o<object>()), sendTx: async (a: any) => { const r = h.send(a.instructions, a.signers ?? []); if (!r.ok) throw new Error(`Transaction failed: {"InstructionError":[0,{"Custom":${r.code}}]}`); return `sig${++h.sent}`; } }));
vi.mock("@/lib/feeds/client", async (o) => ({ ...(await o<object>()), feedsFor: async () => h.feeds }));
vi.mock("@/hooks/useWalletCompat", () => ({ useWalletCompat: () => h.who ?? { publicKey: null } }));
vi.mock("@/hooks/useWalletNetworkGuard", () => ({ useWalletNetworkGuard: () => ({ networkWarning: null, reportTxError: () => {}, clearNetworkWarning: () => {} }) }));
vi.mock("@/components/lean/app/LeanAppProvider", () => ({ useLeanAccount: () => ({ wallet: h.who?.publicKey ?? null, tokenBalance: h.balance, actions: { busy: null }, refresh: async () => {} }), useLeanAppFaucet: () => ({ enabled: false, busy: false, msg: null, claim: async () => {} }) }));
vi.mock("@/lib/engine/addons/seat/keys", async (o) => ({ ...(await o<object>()), browserKeys: () => ({ get: async () => h.keys.get(h.who?.publicKey.toBase58()) ?? null, put: async () => {}, make: async () => h.keys.get(h.who.publicKey.toBase58()), drop: async () => {} }) }));
vi.mock("@/lib/engine/addons/seat/servers", async (o) => ({ ...(await o<object>()), laneFor: () => h.lane }));
import { useState } from "react";
import { act, cleanup, fireEvent, render } from "@testing-library/react";
import { SWRConfig, mutate } from "swr";
import { Keypair, PublicKey, Transaction, type VersionedTransaction } from "@solana/web3.js";
import { createAssociatedTokenAccountIdempotentInstruction, createTransferInstruction, getAssociatedTokenAddressSync } from "@solana/spl-token";
import { getTransactionDecoder } from "@solana/kit";
import { companions } from "@percolator/lean";
import nacl from "tweetnacl";
import { appendFileSync, readFileSync, writeFileSync } from "node:fs";
import { DEFAULT_BUFFER, U as TU, launchTokenFlow } from "@/lib/engine/addons/token-launch";
import { memoryLaunchStore } from "@/lib/engine/addons/launcher/store";
import { PROGRAM_LOADER, programDataOf } from "@/lib/engine/addons/views/programs-now";
import { readMarketItems } from "@/lib/engine/addons/views/read";
import * as lockViews from "@/lib/engine/addons/views/lock";
import { openBlockLine } from "@/lib/engine/addons/views/user-price";
import { marketGroup } from "@/lib/engine/addons/views/market-order";
import { stageLine } from "@/lib/engine/addons/views/enable";
import { planEnter } from "@/lib/engine/addons/seat/plans";
import { readPool, readSeatView } from "@/lib/engine/addons/seat/read";
import { Lane } from "@/lib/engine/addons/seat/servers";
import { useSeat } from "@/hooks/lean/addons/useSeat";
import { useMarketLimits } from "@/hooks/lean/addons/useMarketLimits";
import { LiquidityWithdrawPanel } from "@/components/lean/addons/LiquidityWithdrawPanel";
import { BufferBlock } from "@/components/lean/addons/BufferPanel";
import { EnableTradingBox } from "@/components/lean/addons/MarketLimitsPanel";
import { SeatMoney, SeatTicket } from "@/components/lean/addons/SeatTicket";
import { statusOf } from "@/components/lean/app/shared";
import { __forgetTypedForTest } from "@/hooks/lean/useTypedAmount";
import { invalidateReads } from "@/lib/engine/poll";
import { SDK, U, deliver, realWorld } from "../engine/addons/real-world";
/* eslint-disable */
type Any = any;
const closing = Object.values(import.meta.glob("../../components/lean/addons/ClosingParts.tsx", { eager: true }))[0] as Any;
const po = companions.poolOrders, RC = companions.riskController, F = companions.feedRelay;
const ELF = process.env.LEAN_LOCK_ELF, OUT = process.env.WALK_OUT!, ON = !!SDK && !!ELF && !!OUT;
const LOCKER = Keypair.generate().publicKey, PRICE = 100n * U + 37n, HAS = 5_000n * U, LP = 1_000n * TU;
const sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
const threw: string[] = [];
const show_ = (v: unknown) => JSON.stringify(v, (_k, x) => (typeof x === "bigint" ? `${x}` : x));
const say = (s: string) => { appendFileSync(OUT, s + "\n"); process.stderr.write(s + "\n"); };
const step = async (name: string, f: () => Promise<void>) => { say(`\n## ${name}`); try { await f(); } catch (e) { threw.push(name); say(`STEP DID NOT FINISH: ${(e as Error).stack?.split("\n").slice(0, 6).join(" | ")}`); } };
const one = (s: string | null | undefined) => (s ?? "").replace(/\s+/g, " ").trim();

/** what is on the screen: its words and every button */
const shows = (label: string) => {
  say(`${label} TEXT: ${one(document.body.textContent)}`);
  say(`${label} BUTTONS: ${[...document.querySelectorAll("button")].map((b) => `[${b.getAttribute("data-testid") ?? ""} "${one(b.textContent)}"${(b as HTMLButtonElement).disabled ? " OFF" : ""}]`).join(" ")}`);
};
const settle = async (min = 12) => { let last = "", same = 0; for (let i = 0; i < 240; i++) { await act(async () => { await sleep(25); }); const t = document.body.textContent ?? ""; if (t === last) { if (++same >= min && !/Reading/.test(t)) break; } else same = 0; last = t; } };
const show = async (node: Any) => { cleanup(); __forgetTypedForTest(); invalidateReads(); await mutate(() => true, undefined, { revalidate: false }); render(<SWRConfig value={{ dedupingInterval: 0 }}>{node}</SWRConfig>); await settle(20); };
const btn = (prefix: string) => document.querySelector(`button[data-testid^="${prefix}"]`) as HTMLButtonElement | null;
const press = async (prefix: string) => { const b = btn(prefix); if (!b) { say(`press ${prefix}: there is no such button`); return false; } if (b.disabled) { say(`press ${prefix}: the button is off`); return false; } say(`press ${prefix} ("${one(b.textContent)}")`); await act(async () => { fireEvent.click(b); }); await settle(40); return true; };
const type = async (testid: string, value: string) => { const el = document.querySelector(`input[data-testid^="${testid}"], [data-testid^="${testid}"] input`) as HTMLInputElement | null; if (!el) { say(`type ${testid}: there is no such box`); return false; } if (el.disabled || el.readOnly) { say(`type ${testid}: the box is off`); return false; } await act(async () => { fireEvent.input(el, { target: { value } }); }); await settle(); say(`typed ${value} into ${el.getAttribute("data-testid")}: the box now reads "${(document.querySelector(`[data-testid="${el.getAttribute("data-testid")}"]`) as HTMLInputElement | null)?.value}"`); return true; };

it.skipIf(!ON)("a market with a closing date, from its launch to after the date", async () => {
  writeFileSync(OUT, "");
  const s = await realWorld("user", PRICE), { w, x: x0, ctx } = s;
  // devnet's rent is lower than the simulator's own; the site prices new accounts between devnet's figure and 5,080 a byte
  const Rent = (w.svm as Any).getRent().constructor; (w.svm as Any).setRent(new Rent(2_540n, 2.0, 50));
  const started = performance.now();
  vi.spyOn(Date, "now").mockImplementation(() => Number(w.time) * 1000 + Math.floor(performance.now() - started));
  const who = (k: Keypair) => ({ publicKey: k.publicKey, signTransaction: async (t: Any) => t });
  const [creator, alice, bob, carol] = [0, 1, 2, 3].map(() => Keypair.generate()) as [Keypair, Keypair, Keypair, Keypair], people = [creator, alice, bob, carol];
  const mint = ctx.lean.deployment.quoteMint, ata = (k: Keypair) => getAssociatedTokenAddressSync(mint, k.publicKey), usdc = (k: Keypair) => w.tokens(ata(k)) as bigint;
  for (const k of people) { w.fund(k.publicKey); w.send([createAssociatedTokenAccountIdempotentInstruction(k.publicKey, ata(k), k.publicKey, mint), createTransferInstruction(w.tokenAccount(k.publicKey, HAS), ata(k), k.publicKey, HAS)], [k]).must(); }
  w.svm.addProgramFromFile(LOCKER.toBase58(), ELF);
  h.send = deliver(w, people);
  // every wallet's browser has its own trading key
  const newKey = () => { const key = Keypair.generate(); return { publicKey: key.publicKey, sign: async (m: Uint8Array) => nacl.sign.detached(m, key.secretKey), secretKey: key.secretKey }; };
  for (const k of people) h.keys.set(k.publicKey.toBase58(), newKey());
  const elf = readFileSync(ELF!), rc = readFileSync(`${process.env.LEAN_ADDON_ELF_DIR}/risk_controller.so`);
  const programData = (b: Buffer, space = 45 + b.length) => { const d = Buffer.alloc(space); d.writeUInt32LE(3, 0); d.writeBigUInt64LE(1n, 4); b.copy(d, 45); return d; };
  const nodeData: Record<string, Buffer> = { [programDataOf(LOCKER).toBase58()]: programData(elf), [programDataOf(ctx.dep.risk!.program).toBase58()]: programData(rc, Math.max(193_461, 45 + rc.length)) };
  /** a node: the wallet that asks signs its own simulation (a node checks no signature there) */
  const simulate = async (tx: VersionedTransaction, o?: { accounts?: { addresses: string[] } }) => {
    const me = people.find((k) => h.who && k.publicKey.equals(h.who.publicKey)) ?? creator;
    const t = new Transaction({ feePayer: me.publicKey, recentBlockhash: w.svm.latestBlockhash() }).add(...Transaction.populate(tx.message as never, []).instructions);
    (w.svm as Any).withSigverify(false);
    const r = w.svm.simulateTransaction(getTransactionDecoder().decode(t.serialize({ requireAllSignatures: false, verifySignatures: false })) as never) as Any, ok = typeof r.postAccounts === "function";
    (w.svm as Any).withSigverify(true);
    if (!ok) { const text = String(r.toString?.() ?? r), m = /InstructionError\((\d+), Custom\((\d+)\)\)/.exec(text) ?? /index: (\d+), err: Custom\((\d+)\)/.exec(text); return { value: { err: m ? { InstructionError: [Number(m[1]), { Custom: Number(m[2]) }] } : text.slice(0, 200), logs: [] } }; }
    const after = r.postAccounts() as { address: string; data: Uint8Array }[];
    return { value: { err: null, logs: [], accounts: o?.accounts?.addresses.map((k) => { const a = after.find((y) => y.address === k); return a ? { data: [Buffer.from(a.data).toString("base64"), "base64"] } : null; }) } };
  };
  const conn: Any = Object.assign(Object.create(s.conn as object), { simulateTransaction: simulate, getBalance: async (k: PublicKey) => Number(w.lamportsOf(k)), getTokenAccountBalance: async (k: PublicKey) => ({ value: { amount: `${w.tokens(k)}` } }), getBlockHeight: async () => Number(w.slot),
    getLatestBlockhash: async () => ({ blockhash: w.svm.latestBlockhash(), lastValidBlockHeight: Number(w.slot) + 150 }), getRecentPrioritizationFees: async () => [{ prioritizationFee: 1000 }],
    _rpcRequest: async (_m: string, [key, o]: [string, { dataSlice?: { offset: number; length: number } }]) => { const b = nodeData[key] ?? null, { offset: at, length: n } = o.dataSlice ?? { offset: 0, length: b?.length ?? 0 }; return { result: { value: b && { owner: PROGRAM_LOADER.toBase58(), space: b.length, data: [b.subarray(at, at + n).toString("base64"), "base64"] } } }; } });
  h.feeds = { program: w.addons.pushFeed.toBase58(), set: w.set.publicKey.toBase58(), feeds: [{ feed: x0.source.toBase58(), mint: Keypair.generate().publicKey.toBase58(), symbol: "TOK", displaySymbol: "TOK", unitExp: 0, tier: "new", flags: [] }] };
  const c: Any = { ...ctx, conn, dep: { ...ctx.dep, pushFeed: { program: w.addons.pushFeed, set: w.set.publicKey, registrar: w.registrar.publicKey }, openingStake: { program: LOCKER } } };

  /** the recorded history, as the indexer answers it; `up` false: it does not answer */
  const history = { up: true, rows: [] as Any[] };
  vi.stubGlobal("fetch", async (u: Any) => { const url = new URL(String(u), "http://localhost"); if (!history.up || !url.pathname.endsWith("/lean/events")) return new Response("no", { status: 503 });
    const q = url.searchParams, rows = history.rows.filter((r) => r.kind === q.get("kind") && (!q.get("actor") || r.actor === q.get("actor") || r.subject === q.get("actor")) && (!q.get("market") || r.slab_address === q.get("market")));
    return new Response(JSON.stringify({ events: rows }), { status: 200 }); });

  let market!: PublicKey, cfg!: PublicKey, x: Any, desk: Any, pool: Any, END = 0n, lmRef: Any = null, deskRef: Any = null;
  const item = async (k: Keypair | null) => { invalidateReads(); return (await readMarketItems(c, k?.publicKey ?? null)).find((m) => m.address.equals(market)) as Any; };
  const post = () => { w.post(x, desk.price); const r = w.crank(x), q = w.send([RC.crank(w.addons.riskController, { cfg: x.keys.cfg, market, lpPortfolio: x.keys.lpPortfolio })]); return [r.ok ? "" : `relay ${r.code}`, q.ok ? "" : `pool ${q.code}`].filter(Boolean).join(" "); };
  /** time passes, the price keeps being posted and the market cranked, as our servers do */
  const until = async (secs: bigint) => { const bad = new Map<string, number>(); while (w.time < secs) { const left = ((secs - w.time) * 5n) / 2n + 1n; w.warp(left > 4_000n ? 4_000n : left); const b = post(); if (b) bad.set(b, (bad.get(b) ?? 0) + 1); } invalidateReads(); say(`time now ${w.time} (date ${END}, ${w.time - END} s past it); price posts refused: ${show_([...bad])}; market status ${w.market(market).status}`); };

  const Creator = ({ m }: { m: Any }) => {
    const lm = useMarketLimits(c, creator.publicKey) as Any; lmRef = lm;
    const ended = m.status !== undefined && m.status !== 0, needsEnable = !!m.trading && m.trading.stage !== "ready" && !ended;
    return <>
      {m.trading && m.trading.stage !== "ready" ? <div data-testid="creator-stage">{needsEnable ? <EnableTradingBox ctx={c} item={m} id={m.address.toBase58().slice(0, 6)} busy={lm.busy !== null} connected wallet={creator.publicKey} onEnable={(...a: Any[]) => void lm.enableTrading(...a)} walletBalance={usdc(creator)} status={lm.status} /> : <p>{stageLine(m.trading)}</p>}</div> : null}
      <LiquidityWithdrawPanel {...({ ctx: c, cfgAddress: cfg, wallet: creator.publicKey, busy: lm.busy !== null, status: lm.status, onWithdraw: lm.lpWithdraw, onEnd: lm.endMarket, onSettle: lm.settleOthers, onNotice: lm.giveNotice, onCloseLeft: lm.closeLeft, pressCount: lm.pressCount, results: lm.lpResults, onDismiss: lm.dismissLpResult } as Any)} />
      <BufferBlock ctx={c} wallet={creator.publicKey} market={market} balance={usdc(creator)} open />
    </>;
  };
  const creatorPage = async (label: string) => { h.who = who(creator); h.balance = usdc(creator); const m = await item(creator); say(`${label} LIST: group=${marketGroup(m)} badge="${badge(m)}" trading=${show_(m.trading)}`); await show(<Creator m={m} />); shows(label); };
  const Trade = ({ it: m, me }: { it: Any; me: Keypair }) => {
    const d = useSeat(c, m, async () => {}) as Any, [buys, setBuys] = useState(true), lm = useMarketLimits(c, me.publicKey) as Any; deskRef = d; lmRef = lm;
    return <>{closing ? <closing.ClosingNotice it={m} wallet busy={lm.busy !== null} onClose={lm.closeLeft} /> : null}<SeatTicket it={m} d={d} buys={buys} setBuys={setBuys} money={<SeatMoney d={d} it={m} />} /></>;
  };
  const tradePage = async (label: string, me: Keypair, seen?: Any) => {
    h.who = who(me); h.balance = usdc(me); const m = seen ?? (await item(me));
    const lv = lockViews as Any, lock = lv.closingOf?.(m); say(`${label} LIST: group=${marketGroup(m)} badge="${badge(m)}" blocked="${openBlockLine(m) ?? ""}" closing="${lock ? lv.closingLine(lock) : lv.closingOf ? "" : "(this build has no closing line)"}"`);
    await show(<Trade it={{ ...m, bySeat: true }} me={me} />); shows(label); return m;
  };
  const badge = (m: Any) => { const b = statusOf(m); return `${b.text}${m.trading && m.trading.stage !== "ready" ? ` (${stageLine(m.trading)})` : ""}`; };
  const errors = () => say(`page error: "${lmRef?.actionError ?? ""}" page status: "${lmRef?.status ?? ""}" ticket status: ${show_(deskRef?.status ?? null)}`);
  const seat = async (me: Keypair) => { invalidateReads(); const v = await readSeatView(c, pool, me.publicKey); return v ? { equity: v.account.equity, positions: v.account.positions.map((p: Any) => `${p.side} ${p.size}`) } : null; };
  const books = async (label: string) => say(`${label} CHAIN: alice=${show_(await seat(alice))} bob=${show_(await seat(bob))} wallets creator=${usdc(creator)} alice=${usdc(alice)} bob=${usdc(bob)} carol=${usdc(carol)} vault=${w.portfolio(x.keys.lpPortfolio).capital} market status=${w.market(market).status}`);

  await step("1 the creator launches, with the opening stake in its lock", async () => {
    h.who = who(creator); const sent: string[] = [], seenKeys = new Set<string>();
    const sender = async ({ plan }: Any) => { for (const ix of plan.instructions) for (const k of ix.keys) seenKeys.add(k.pubkey.toBase58()); w.svm.expireBlockhash?.(); const t = new Transaction({ feePayer: creator.publicKey, recentBlockhash: w.svm.latestBlockhash() }).add(...plan.instructions); t.sign(creator, ...plan.signers); const r = w.sendSigned(t); invalidateReads(); if (!r.ok) throw new Error(`Transaction failed: {"InstructionError":[0,{"Custom":${r.code}}]}`); sent.push(plan.label); return `l${sent.length}`; };
    const feed = { status: "ready" as const, feed: x0.source.toBase58(), lamports: 0, oiCapUsd: 1000, spreadBps: 150, priceUsd: null, flags: [] };
    const r = await launchTokenFlow({ ctx: c, wallet: who(creator), store: memoryLaunchStore(), feed: async () => feed, sender, sleep: async () => {} } as Any, { mint: Keypair.generate().publicKey.toBase58(), symbol: "TOK", stakeLocked: true, choices: { spreadBps: 150n, lpAmount: LP, bufAmount: DEFAULT_BUFFER } });
    market = new PublicKey(r.market); say(`launch: ${r.state.stage}, plain stake: ${!!r.plainStake}, sent: ${sent.join(" / ")}`);
    const m = await item(creator); cfg = m.riskCfg; pool = (await readPool(c, cfg)).pool;
    let relayCfg: PublicKey | undefined; for (const k of seenKeys) { const i = await conn.getAccountInfo(new PublicKey(k)); if (i && i.owner.equals(w.addons.feedRelay) && i.data.length === F.RELAY_CFG_SIZE) relayCfg = new PublicKey(k); }
    x = { kind: "user", market, source: x0.source, feedId: x0.feedId, relayCfg, relayPda: F.deriveRelayPda(w.addons.feedRelay, relayCfg!)[0], keys: { program: pool.program, cfg: pool.cfg, percolator: pool.percolator, dex: pool.dex, market: pool.market, lpPortfolio: pool.lpPortfolio, rcPda: pool.rcPda, feedProof: { relayCfg, feed: x0.source } } };
    const { OrderDesk } = (await import(/* @vite-ignore */ `${SDK}/test/e2e/order-desk.ts`)) as Any;
    desk = new OrderDesk(w, x); desk.price = PRICE; desk.node(s.conn);
    h.lane = new Lane(desk.urls, desk.make); c.dep.orderServers = desk.urls;
    history.rows.push({ kind: "collateral_deposit", actor: creator.publicKey.toBase58(), subject: pool.lpPortfolio.toBase58(), amount: `${LP}`, slot: Number(w.slot), ix_index: 0 }, { kind: "buffer_deposit", actor: creator.publicKey.toBase58(), slab_address: market.toBase58(), amount: `${DEFAULT_BUFFER}`, slot: Number(w.slot), ix_index: 0 });
    for (let i = 0; i < 6; i++) { w.warp(120n); post(); }
    say(`lock as the list reads it: ${show_(m.lock)}; max staleness ${w.market(market).maxStaleness}`);
  });

  /** a trader's money and position: the page's own plan for the deposit, the order through the servers */
  const enters = async (me: Keypair, money: bigint, qty: bigint, buys: boolean) => {
    const key = h.keys.get(me.publicKey.toBase58());
    h.who = who(me);
    const plan = await planEnter({ ctx: c, pool, wallet: me.publicKey, key: key.publicKey, amount: money } as Any), d = h.send(plan.instructions, plan.signers); if (!d.ok) throw new Error(`deposit refused ${d.code} :: ${String(d.logs).replace(/\s+/g, " ").slice(-900)}`); invalidateReads(); post();
    const v = (await po.readSeat(conn, pool, me.publicKey))!, o = { seat: v.address, seq: v.seq, qty, worst: buys ? desk.price * 2n : desk.price / 2n, buys, reduceOnly: false, madeSlot: w.slot as bigint, lastSlot: (w.slot as bigint) + 40n }, bytes = po.orderMessage(o);
    const r = desk.fill({ order: bytes.toString("base64"), sig: Buffer.from(nacl.sign.detached(bytes, key.secretKey)).toString("base64"), key: key.publicKey.toBase58(), portfolio: v.portfolio.toBase58() }); invalidateReads(); say(`order: ${r.ok ? "filled" : `refused ${r.code}`}`);
  };
  await step("2 before the notice: two traders are in, the creator's page", async () => {
    await enters(alice, 200n * U, (3n * U) / 2n, true); await enters(bob, 100n * U, U / 2n, false); await books("2");
    // the price then moves in the first trader's favour, so that a close pays a gain out of the vault
    desk.price = (PRICE * 108n) / 100n; for (let i = 0; i < 200 && w.market(market).markPrice !== desk.price; i++) { w.warp(60n); post(); } say(`price is now ${desk.price}, mark ${w.market(market).markPrice}`); await books("2 after the move");
    await creatorPage("2 creator");
    await tradePage("2b alice, a close before any notice (the control for the close after the date)", alice);
    say("2b alice closes a quarter by their own Close"); await act(async () => { await deskRef.close(w.market(market).markPrice, 25); }); await settle(40); errors(); post(); await books("2b after");
  });
  await step("3 the creator gives notice on their page", async () => {
    await creatorPage("3 creator"); await press("lpw-give-notice-"); shows("3 asked"); await press("lpw-notice-yes-"); errors();
    const m = await item(creator); END = m.lock.end; say(`date: ${END} (now ${w.time}, ${END - w.time} s ahead)`);
    await creatorPage("3 creator after");
    await tradePage("3 alice", alice);
  });
  let oldPage: Any;
  await step("4 an hour before the date", async () => {
    await until(END - 3_600n); await books("4"); await creatorPage("4 creator");
    oldPage = await tradePage("4 carol, new to the market", carol);
  });
  await step("5 a minute after the date, both traders still in", async () => {
    await until(END + 60n); await books("5");
    await creatorPage("5 creator");
    say("5 the creator tries what the page offers while traders are in");
    if (await press("buffer-ask")) { errors(); shows("5 after the stake press"); }
    await creatorPage("5 creator again");
    if (btn("lpw-full-")) { await press("lpw-full-"); await press("lpw-submit-"); errors(); shows("5 after the vault press"); }
    await books("5 after");
    await tradePage("5 alice (still in)", alice);
    await tradePage("5 bob (still in)", bob);
  });
  const ticketPress = async (label: string, seen?: Any) => {
    const before = usdc(carol); await tradePage(label, carol, seen);
    await type("seat-money", "50"); shows(`${label}, 50 typed`); await press("seat-submit"); errors(); say(`${label}: carol's wallet ${before} -> ${usdc(carol)}; seat: ${(await seat(carol)) ? "one is there" : "none"}`);
    return before;
  };
  await step("6 'Deposit and buy' on the ended market: a fresh page", async () => { await ticketPress("6 carol"); });
  await step("7 'Deposit and buy' on a page that was read before the date", async () => {
    const before = await ticketPress("7 carol, old page", oldPage);
    await act(async () => { await deskRef.trade({ buys: true, qty: U / 2n, worst: PRICE * 2n, reduceOnly: false }, { amount: 50n * U }); }); await settle(); errors(); say(`7 the press itself, with no button in the way: carol's wallet ${before} -> ${usdc(carol)}; seat: ${(await seat(carol)) ? "one is there" : "none"}`);
  });
  /** the page's own Close, pressed by the one whose position it is */
  const closesOwn = async (label: string, me: Keypair) => { await tradePage(label, me); say(`${label}: presses their own Close`); await act(async () => { await deskRef.close(w.market(market).markPrice, 100); }); await settle(40); errors(); post(); await books(`${label}, after`); };
  await step("8 a day after the date: the last closes", async () => {
    await until(END + 90_000n); await books("8");
    await creatorPage("8 creator");
    await closesOwn("8 bob", bob);
    await tradePage("8 carol, with alice still in", carol);
    if (btn("lean-close-left")) { say("8 carol presses the close-what-is-left button"); await press("lean-close-left"); errors(); }
    else { await creatorPage("8 creator, looking for a close button"); if (btn("lpw-close-left-")) { await press("lpw-close-left-"); errors(); } else say("8 NO BUTTON on this build closes another's position"); }
    post(); await books("8 after the button");
    if ((await seat(alice))?.positions.length) await closesOwn("8 alice", alice);
  });
  await step("9 the stake is taken back", async () => {
    await creatorPage("9 creator"); const before = usdc(creator);
    await press("buffer-ask"); errors(); shows("9 asked");
    for (let i = 0; i < 5_500; i += 500) { w.warp(500n); post(); }
    await creatorPage("9 creator, after the wait"); await press("buffer-take"); errors(); shows("9 taken"); say(`stake: the creator's wallet ${before} -> ${usdc(creator)}`);
  });
  await step("10 the vault is taken out", async () => {
    history.up = false; await creatorPage("10 creator, the history does not answer"); history.up = true;
    await creatorPage("10 creator"); const before = usdc(creator);
    await press("lpw-full-"); await press("lpw-submit-"); errors(); shows("10 after"); say(`vault: the creator's wallet ${before} -> ${usdc(creator)}`); await books("10");
  });
  await step("11 after everything: the empty, ended market", async () => {
    await creatorPage("11 creator");
    await tradePage("11 carol", carol);
    await ticketPress("11 carol on the empty market");
    await creatorPage("11 creator again"); const before = usdc(creator);
    if (await type("enable-lp-", "100")) { await press("enable-submit-"); errors(); shows("11 after the press on the box"); say(`11 the creator's wallet ${before} -> ${usdc(creator)}`); await books("11"); await creatorPage("11 creator with money back in"); await tradePage("11 carol, money back in the vault", carol); await ticketPress("11 carol orders there"); }
  });
  await step("12 the traders, closed, take their money", async () => {
    for (const [name, k] of [["alice", alice], ["bob", bob]] as const) {
      const before = usdc(k); await tradePage(`12 ${name}`, k);
      if (btn("seat-money-open")) await press("seat-money-open");
      await press("seat-withdraw"); await settle(40); errors(); shows(`12 ${name} after`); say(`12 ${name}: wallet ${before} -> ${usdc(k)}; seat ${show_(await seat(k))}`);
    }
  });
  await step("13 money into the insurance fund of the ended market, by a newcomer, and back", async () => {
    const page = async (label: string) => { h.who = who(carol); h.balance = usdc(carol); await show(<BufferBlock ctx={c} wallet={carol.publicKey} market={market} balance={usdc(carol)} open explain />); shows(label); };
    const before = usdc(carol); await page("13 carol");
    await type("buffer-amount", "50"); shows("13 carol, 50 typed"); await press("buffer-add-submit"); await settle(40); shows("13 after the press"); say(`13 stake: carol's wallet ${before} -> ${usdc(carol)}`);
    await page("13 carol again"); if (await press("buffer-ask")) { await type("buffer-out-amount", "50"); await press("buffer-out-submit"); await settle(40); shows("13 asked"); }
    for (let i = 0; i < 5_500; i += 500) { w.warp(500n); post(); }
    await page("13 carol, after the wait"); await press("buffer-take"); await settle(40); shows("13 taken"); say(`13 stake taken back: carol's wallet ${before} -> ${usdc(carol)}`);
  });
  say(`\nsteps that did not finish: ${threw.length ? threw.join("; ") : "none"}`);
  expect(threw).toEqual([]);
}, 900_000);
afterAll(() => { cleanup(); vi.unstubAllGlobals(); });
