/**
 * FeedRelay `cm` suite (checklist item 4): the crank math of Companions/FeedRelay.lean (smoothSource, avgPremU64, relayRateU64, netCarry,
 * handleCrank 2530-2605) pinned to exact values. One world (root, one Pyth push source, one mode-1 relay on one Core market), then each row
 * of feedrelay-crankmath-rows.ts writes an exact relay cfg + Core market state and a fresh source print at a FROZEN cluster clock
 * (surfnet_pauseClock), simulates one Crank (nothing committed) and compares what the relay did with the BigInt mirror
 * (feedrelay-crankmath-mirror.ts, head formula): hold vs Core call, the EVT_HOLD (target, dt, need, fundE6) or EVT_CRANK (np, fundSign,
 * fundE6, count) log, the cfg words the crank writes (ewmaPrice, ewmaTag, crankCount, fundCarry, carrySign, cumFundE6) and Core's new
 * markPrice / lastOracleSlot. Rows marked `travel` run last, after a forward surfnet_timeTravel.
 * Env: SOLANA_RPC_URL, V2_MANIFEST, FEED_RELAY_ID, FEED_RELAY_SO (optional: ELF hash row), HOME (funder = upgrade authority), OUT_JSON.
 * Prints `ok   <row>: ...` / `FAIL <row>: ...` and ends with `FEEDRELAY E2E: N ok / M failed` (` (fatal)` when the world could not be built).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction,
  sendAndConfirmTransaction, SYSVAR_CLOCK_PUBKEY,
} from "@solana/web3.js";
import { createMarket } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import {
  RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as crankIx, deriveRelayPda, parseRelayCfg, initRoot, registerSource, parseRelayRoot,
  deriveRelayRoot, derivePushFeed, programDataOf,
} from "../client/feedrelay.js";
import { crank as mirror, show, Outcome, packFunding } from "./feedrelay-crankmath-mirror.js";
import { ROWS, Row, rowState } from "./feedrelay-crankmath-rows.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.FEED_RELAY_ID!);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const [ROOT] = deriveRelayRoot(RP);

type Rec = { id: string; ok: boolean; detail: string };
const rows: Rec[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); return ok; };
const acct = async (k: PublicKey, c: "confirmed" | "processed" = "confirmed") => (await conn.getAccountInfo(k, c))!;
const send = (ixs: TransactionInstruction[], signers: Keypair[] = []) =>
  sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
const setAcct = (k: PublicKey, data: Buffer, owner: PublicKey, lamports: number) =>
  rpc("surfnet_setAccount", [k.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
async function clockNow() { const c = (await acct(SYSVAR_CLOCK_PUBKEY, "processed")).data as Buffer; return { slot: c.readBigUInt64LE(0), ts: c.readBigInt64LE(32) }; }
function norm(err: any): string {
  if (err == null) return "ok";
  if (typeof err === "object" && "InstructionError" in err) { const [i, e] = err.InstructionError; return `${i}:${typeof e === "string" ? e : "Custom" in e ? `Custom(${e.Custom})` : JSON.stringify(e)}`; }
  return JSON.stringify(err);
}
async function sim(ixs: TransactionInstruction[], addresses: PublicKey[]) {
  const { blockhash } = await conn.getLatestBlockhash("processed");
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: funder.publicKey, recentBlockhash: blockhash, instructions: ixs }).compileToLegacyMessage());
  const r = await conn.simulateTransaction(tx, { sigVerify: false, replaceRecentBlockhash: true, commitment: "processed", accounts: { encoding: "base64", addresses: addresses.map((a) => a.toBase58()) } });
  return { err: norm(r.value.err), logs: r.value.logs ?? [], post: (r.value.accounts ?? []).map((a: any) => (a ? Buffer.from(a.data[0], "base64") : null)) };
}

// ------------------------------------------------------------------ layouts (relay CfgOff, Core a653dcf Market)
const CF = { alpha: 280, maxDev: 288, ewma: 296, mult: 304, minFundDt: 312, crankCount: 320, cumFund: 328, carry: 336, carrySign: 344, tag: 348 };
const MK = { markPrice: 80, lastSlot: 88, maxStal: 112, maxMove: 160, oiL: 208, oiS: 216, rL: 224, rS: 232, fundingCfg: 344, prem: 352 };
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const MOCK_PUSH = Keypair.generate().publicKey, registrar = Keypair.generate(), guardian = Keypair.generate();
const SHARD = 1, [SRC, SRC_BUMP] = derivePushFeed(MOCK_PUSH, SHARD, FEED_ID);
const writeSrc = (priceE6: bigint, slot: bigint, ts: bigint) =>
  setAcct(SRC, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: ts, postedSlot: slot > 0n ? slot - 1n : 0n }), MOCK_PYTH, 50_000_000);
/** `0x7b, ...` / `0x7f, ...` log64 lines of the relay (EVT_CRANK 123 / EVT_HOLD 127) */
const events = (logs: string[]) => logs.filter((l) => /^Program log: 0x(7b|7f)(, 0x[0-9a-f]+){4}$/.test(l)).map((l) => l.slice(13).split(", ").map((h) => BigInt(h)));

async function main() {
  console.log(`feedrelay crank-math e2e: RPC ${RPC} core ${P.toBase58()} relay ${RP.toBase58()}`);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: registrar.publicKey, lamports: 50_000_000 }),
    SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: guardian.publicKey, lamports: 50_000_000 })]);
  if (process.env.FEED_RELAY_SO) {
    const file = fs.readFileSync(process.env.FEED_RELAY_SO), want = crypto.createHash("sha256").update(file).digest("hex");
    const got = crypto.createHash("sha256").update((await acct(programDataOf(RP))).data.subarray(45, 45 + file.length)).digest("hex");
    check("CM.relay-elf-hash", got === want, `relay ELF under test sha256 ${want.slice(0, 16)}… (${file.length} B); on-chain programdata ${got === want ? "==" : "!= " + got.slice(0, 16)}`);
  }
  // =============================== world: root, one registered Pyth push source, one mode-1 relay on one Core market
  await send([initRoot(RP, { authority: funder.publicKey, registrar: registrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })]);
  const c0 = await clockNow(); await writeSrc(100_000_000n, c0.slot, c0.ts);
  await send([registerSource(RP, { registrar: registrar.publicKey, source: SRC, sourceType: SOURCE_PYTH_V2, shard: SHARD, bump: SRC_BUMP })], [registrar]);
  const rt = parseRelayRoot((await acct(ROOT)).data as Buffer);
  if (!check("CM.world-source", rt.count === 1 && rt.entries[0].feedAccount.equals(SRC), `root holds the push source at entry 0 (count ${rt.count})`)) throw new Error("world: source");
  const C = Keypair.generate(), [PDA, BUMP] = deriveRelayPda(RP, C.publicKey), M = Keypair.generate();
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: M.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
    createMarket(P, { dex: DEX, market: M.publicKey, mint: MINT, oracleAuth: PDA, params: { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 0n,
      maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 600n, minMm: 1000n, fundingCfg: packFunding({ maxFundBps: 1000n }) } as any })], [M]);
  const c1 = await clockNow(); await writeSrc(100_000_000n, c1.slot, c1.ts);
  await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: C.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(RELAY_CFG_SIZE), space: RELAY_CFG_SIZE, programId: RP }),
    initRelay(RP, { cfg: C.publicKey, percolator: P, source: SRC, guardian: guardian.publicKey, feedOrMarket: M.publicKey,
      params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: BUMP, multBps: 10_000n, minFundDt: 1n, rootIdx: 0 } })], [C]);
  const cfg0 = parseRelayCfg((await acct(C.publicKey)).data as Buffer);
  if (!check("CM.world-relay", cfg0.mode === 1 && cfg0.market.equals(M.publicKey) && cfg0.ewmaPrice === 0n && cfg0.ewmaTag === 0 && cfg0.crankCount === 0n,
    `InitRelay mode 1 on a fresh Core market (funding on, maxMoveBps 50): market pinned, EWMA 0 / tag 0, crankCount 0`)) throw new Error("world: relay");
  const mA = await acct(M.publicKey), cA = await acct(C.publicKey);
  const mTpl = Buffer.from(mA.data), cTpl = Buffer.from(cA.data);
  const ix = crankIx(RP, { cfg: C.publicKey, market: M.publicKey, source: SRC, relayPda: PDA, percolator: P });

  /** one row at a frozen clock: write the state, simulate the Crank, compare with the mirror */
  async function runRow(r: Row) {
    await rpc("surfnet_pauseClock", []);
    let res: Awaited<ReturnType<typeof sim>> | null = null, slot = 0n, st: ReturnType<typeof rowState> | null = null, thrown = "";
    try {
      if (r.travel) {
        const cur = (await clockNow()).slot; let to = cur;
        if (r.travel === "past-720k") to = cur < 1_000_000n ? 1_000_000n : cur;
        if (r.travel === "tag-wrap") { to = (cur / (1n << 32n) + 1n) * (1n << 32n) - 1n; if (to <= cur + 1n) to += 1n << 32n; }
        if (r.travel === "plus-2^41") to = cur + (1n << 41n) + 1_000n;
        if (to !== cur) await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(to) }]);
      }
      const ck = await clockNow(); slot = ck.slot; st = rowState(r, slot);
      if (r.travel === "tag-wrap" && ((slot + 1n) & 0xFFFFFFFFn) !== 0n) throw new Error(`time travel landed on slot ${slot}, not a tag-wrap slot`);
      await writeSrc(st.rawP, ck.slot, ck.ts);
      const m = Buffer.from(mTpl), k = st.mk;
      for (const f of ["markPrice", "lastSlot", "maxStal", "maxMove", "oiL", "oiS", "rL", "rS", "fundingCfg", "prem"] as const) m.writeBigUInt64LE(k[f], MK[f]);
      const c = Buffer.from(cTpl), s = st.c;
      for (const f of ["alpha", "maxDev", "ewma", "mult", "minFundDt", "crankCount", "cumFund", "carry"] as const) c.writeBigUInt64LE(s[f], CF[f]);
      c[CF.carrySign] = s.carrySign; c.writeUInt32LE(Number(s.tag), CF.tag);
      await setAcct(M.publicKey, m, P, mA.lamports); await setAcct(C.publicKey, c, RP, cA.lamports);
      res = await sim([ix], [C.publicKey, M.publicKey]);
    } catch (e: any) { thrown = String(e?.message ?? e).slice(0, 200); }
    finally { await rpc("surfnet_resumeClock", []); }
    if (!res || !st) return check(r.id, false, `${r.why}: ${thrown || "no simulation"}`);
    const h: Outcome = mirror(st.c, st.mk, st.rawP, slot);
    const cpi = res.logs.some((l) => l.startsWith(`Program ${P.toBase58()} invoke [2]`)), ev = events(res.logs);
    const cp = res.post[0] ? parseRelayCfg(res.post[0]) : null, mp = res.post[1];
    const got = res.err !== "ok" ? `error ${res.err}` : !cp || !mp ? "no post-state"
      : `${ev.length === 1 ? (ev[0][0] === 123n ? "crank" : "hold") : `${ev.length} events`} [${ev[0]?.slice(1).join(",")}] cpi ${cpi} cfg ewma ${cp.ewmaPrice} tag ${cp.ewmaTag} cnt ${cp.crankCount} carry ${cp.fundCarry} sign ${cp.carrySign} cum ${cp.cumFundE6} | mark ${mp.readBigUInt64LE(MK.markPrice)} last ${mp.readBigUInt64LE(MK.lastSlot)}`;
    let ok = false;
    if (res.err === "ok" && cp && mp && ev.length === 1) {
      const e = ev[0];
      if (h.kind === "hold") ok = e[0] === 127n && !cpi && e[1] === h.target && e[2] === h.dt && e[3] === h.need && e[4] === h.fundE6 && cp.ewmaPrice === h.ewma && BigInt(cp.ewmaTag) === h.tag
        && cp.crankCount === st.c.crankCount && cp.fundCarry === st.c.carry && cp.carrySign === st.c.carrySign && cp.cumFundE6 === st.c.cumFund
        && mp.readBigUInt64LE(MK.markPrice) === st.mk.markPrice && mp.readBigUInt64LE(MK.lastSlot) === st.mk.lastSlot;
      if (h.kind === "crank") ok = e[0] === 123n && cpi && e[1] === h.np && e[2] === BigInt(h.fundSign) && e[3] === h.fundE6 && e[4] === h.cnt && cp.ewmaPrice === h.ewma && BigInt(cp.ewmaTag) === h.tag
        && cp.crankCount === h.cnt && cp.fundCarry === h.carry && cp.carrySign === h.carrySign && cp.cumFundE6 === h.cumFund
        && mp.readBigUInt64LE(MK.markPrice) === h.np && mp.readBigUInt64LE(MK.lastSlot) === slot;
    }
    const design = h.kind === r.want;
    return check(r.id, ok && design, `${r.why} @slot ${slot}: want ${show(h)}${design ? "" : ` (ROW DESIGN: mirror says ${h.kind}, row wants ${r.want})`}; got ${got}${ok ? "" : " | " + res.logs.filter((l) => /failed|error|0x7b|0x7f/i.test(l)).slice(-3).join(" | ")}`);
  }
  for (const r of ROWS.filter((x) => !x.travel)) await runRow(r);
  for (const t of ["past-720k", "tag-wrap", "plus-2^41"] as const) for (const r of ROWS.filter((x) => x.travel === t)) await runRow(r);
  await fakeCoreRows();
}

/**
 * CM.fake-core-huge-mark-*: a relay bound to a FAKE Core (targets L2576CMP1, L2576IFT1). InitRelay copies any percProg (FeedRelay.lean 2310)
 * and Crank checks only market owner == cfg.percProg, so an attacker's program (here Toly's d8dee78 noop.so, which accepts any instruction)
 * can own a market whose markPrice is above Core's MAX_PRICE. setAccount stands in for that program writing its own market account.
 * State: empty market, maxFund8hBps 65535 (maxFundE6 6553500), markPrice 281478880800599000, dt >= 720000 (dtCap 720000). The head's
 * pNext (dtNext 720000) fits u64; the mutants' dtNext 720001 makes mulDiv64 overflow (ArithmeticOverflow, no CPI, nothing written).
 * Runs last (after the travel rows, clock >= 720005). Source of the state: review-fr2 REVIEW.md / sim/l2576.ts.
 */
async function fakeCoreRows() {
  const FUND = 65_535n << 32n;
  const fakeMarket = (pda: PublicKey, mark: bigint, last: bigint) => {
    const m = Buffer.alloc(MARKET_SIZE);
    m.writeUInt32LE(0x50544B4D, 0); m[4] = 0; m.writeBigUInt64LE(7n, 8); pda.toBuffer().copy(m, 48);
    m.writeBigUInt64LE(mark, MK.markPrice); m.writeBigUInt64LE(last, MK.lastSlot); m.writeBigUInt64LE(600n, MK.maxStal); m.writeBigUInt64LE(50n, MK.maxMove);
    m.writeBigUInt64LE(FUND, MK.fundingCfg); m.writeBigUInt64LE(0n, MK.prem);
    return m;
  };
  // deploy the fake Core (noop.so) under a fresh program id
  const noopSo = `${process.env.BUILD_DIR ?? `${process.env.HOME}/leanmig/src/percolator-lean-d8dee78/build`}/noop.so`;
  const cli = process.env.SOLANA_CLI ?? `${process.env.HOME}/leanmig/e2e/solana-cli.sh`;
  const fk = Keypair.generate(), FAKE = fk.publicKey, dir = fs.mkdtempSync(path.join(os.tmpdir(), "cm-fake-core-")), kp = path.join(dir, "fake-core.json");
  let deployed = "";
  try {
    fs.writeFileSync(kp, JSON.stringify(Array.from(fk.secretKey)), { mode: 0o600 });
    execFileSync(cli, ["program", "deploy", noopSo, "--program-id", kp, "-u", RPC, "-k", `${process.env.HOME}/.config/solana/id.json`], { stdio: "pipe", timeout: 180_000 });
  } catch (e: any) { deployed = String(e?.stderr ?? e?.message ?? e).slice(-200); }
  finally { fs.rmSync(dir, { recursive: true, force: true }); }
  const C2 = Keypair.generate(), [PDA2, BUMP2] = deriveRelayPda(RP, C2.publicKey), M2 = Keypair.generate().publicKey;
  let init = "";
  if (!deployed) try {
    const ck = await clockNow();
    await setAcct(M2, fakeMarket(PDA2, 100_000_000n, ck.slot), FAKE, 10_000_000);
    await writeSrc(100_000_000n, ck.slot, ck.ts);
    await send([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: C2.publicKey, lamports: await conn.getMinimumBalanceForRentExemption(RELAY_CFG_SIZE), space: RELAY_CFG_SIZE, programId: RP }),
      initRelay(RP, { cfg: C2.publicKey, percolator: FAKE, source: SRC, guardian: guardian.publicKey, feedOrMarket: M2,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: BUMP2, multBps: 10_000n, minFundDt: 1n, rootIdx: 0 } })], [C2]);
  } catch (e: any) { init = String(e?.message ?? e).slice(0, 200); }
  const cfgF = !deployed && !init ? parseRelayCfg((await acct(C2.publicKey)).data as Buffer) : null;
  const worldOk = !!cfgF && cfgF.mode === 1 && cfgF.market.equals(M2) && cfgF.crankCount === 0n && cfgF.ewmaPrice === 0n;
  if (!check("CM.fake-core-huge-mark-world", worldOk, `noop.so deployed as fake Core ${FAKE.toBase58()}, InitRelay mode 1 with percProg = fake Core on a market it owns: ${
    deployed ? `deploy failed: ${deployed}` : init ? `InitRelay failed: ${init}` : worldOk ? "accepted, market pinned, crankCount 0" : "cfg not as expected"}`)) return;
  const cTplF = Buffer.from((await acct(C2.publicKey)).data);
  const ixF = crankIx(RP, { cfg: C2.publicKey, market: M2, source: SRC, relayPda: PDA2, percolator: FAKE });
  const HUGE = 281_478_880_800_599_000n;
  const fRows: { id: string; mark: bigint; dt: bigint; why: string; mutFail: boolean }[] = [
    { id: "CM.fake-core-huge-mark-control", mark: 100_000_000n, dt: 720_005n, mutFail: false, why: "control: fake Core, markPrice 1e8, dt 720005 (all ELFs crank)" },
    { id: "CM.fake-core-huge-mark-dt-720005", mark: HUGE, dt: 720_005n, mutFail: true, why: "fake Core, markPrice 281478880800599000, maxFund8hBps 65535, dt 720005 (dtCap 720000): head pNext fits, dtNext 720001 overflows" },
    { id: "CM.fake-core-huge-mark-dt-720000", mark: HUGE, dt: 720_000n, mutFail: true, why: "same at dt exactly 720000" },
  ];
  const cfgBase = { ...BASE_CFG_F };
  for (const r of fRows) {
    await rpc("surfnet_pauseClock", []);
    let res: Awaited<ReturnType<typeof sim>> | null = null, slot = 0n, mk: any = null, thrown = "";
    try {
      let ck = await clockNow();
      if (ck.slot < 1_000_000n) { await rpc("surfnet_timeTravel", [{ absoluteSlot: 1_000_000 }]); ck = await clockNow(); }
      slot = ck.slot;
      await writeSrc(100_000_000n, ck.slot, ck.ts);
      await setAcct(M2, fakeMarket(PDA2, r.mark, slot - r.dt), FAKE, 10_000_000);
      await setAcct(C2.publicKey, cTplF, RP, (await acct(C2.publicKey)).lamports);
      mk = { markPrice: r.mark, lastSlot: slot - r.dt, oiL: 0n, oiS: 0n, rL: 0n, rS: 0n, maxMove: 50n, fundingCfg: FUND, prem: 0n, maxStal: 600n };
      res = await sim([ixF], [C2.publicKey, M2]);
    } catch (e: any) { thrown = String(e?.message ?? e).slice(0, 200); }
    finally { await rpc("surfnet_resumeClock", []); }
    if (!res || !mk) { check(r.id, false, `${r.why}: ${thrown || "no simulation"}`); continue; }
    const h = mirror(cfgBase, mk, 100_000_000n, slot);
    const mc = mirror(cfgBase, mk, 100_000_000n, slot, "L2576CMP1"), mi = mirror(cfgBase, mk, 100_000_000n, slot, "L2576IFT1");
    const design = h.kind === "crank" && (r.mutFail ? mc.kind === "fail" && mi.kind === "fail" : mc.kind === "crank" && mi.kind === "crank");
    const cpi = res.logs.some((l) => l.startsWith(`Program ${FAKE.toBase58()} invoke [2]`)), ev = events(res.logs);
    const cp = res.post[0] ? parseRelayCfg(res.post[0]) : null, mp = res.post[1];
    // head's exact result: success, one CPI into the fake Core, EVT_CRANK (np 1e8 = empty-market snap to the source, sign 0, fundE6 0, count 1),
    // cfg words written (crankCount 1, fundCarry 0, carrySign 0, cumFundE6 0; EWMA off), market untouched (noop writes nothing)
    const ok = res.err === "ok" && cpi && ev.length === 1 && !!cp && !!mp && h.kind === "crank"
      && ev[0][0] === 123n && ev[0][1] === 100_000_000n && ev[0][2] === 0n && ev[0][3] === 0n && ev[0][4] === 1n
      && ev[0][1] === h.np && ev[0][2] === BigInt(h.fundSign) && ev[0][3] === h.fundE6 && ev[0][4] === h.cnt
      && cp.crankCount === 1n && cp.fundCarry === h.carry && cp.carrySign === h.carrySign && cp.cumFundE6 === h.cumFund
      && cp.ewmaPrice === 0n && cp.ewmaTag === 0
      && mp.readBigUInt64LE(MK.markPrice) === r.mark && mp.readBigUInt64LE(MK.lastSlot) === slot - r.dt;
    const got = res.err !== "ok" ? `error ${res.err}` : !cp || !mp ? "no post-state"
      : `${ev.length} events [${ev[0]?.join(",")}] cpi ${cpi} cnt ${cp.crankCount} carry ${cp.fundCarry} sign ${cp.carrySign} cum ${cp.cumFundE6} ewma ${cp.ewmaPrice} tag ${cp.ewmaTag} | mark ${mp.readBigUInt64LE(MK.markPrice)}`;
    check(r.id, ok && design, `${r.why} @slot ${slot}: want ${show(h)}${design ? "" : ` (ROW DESIGN: mirror L2576CMP1 ${mc.kind}, L2576IFT1 ${mi.kind})`}; got ${got}${ok ? "" : " | " + res.logs.filter((l) => /failed|error|overflow/i.test(l)).slice(-2).join(" | ")}`);
  }
}
const BASE_CFG_F = { alpha: 0n, maxDev: 0n, ewma: 0n, tag: 0n, mult: 10_000n, minFundDt: 1n, crankCount: 0n, cumFund: 0n, carry: 0n, carrySign: 0 };

main().then(() => {
  const bad = rows.filter((r) => !r.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad} failed`);
  process.exit(bad ? 1 : 0);
}).catch(async (e) => {
  try { await rpc("surfnet_resumeClock", []); } catch { /* best effort */ }
  const bad = rows.filter((r) => !r.ok).length;
  console.log(`fatal: ${String(e?.stack ?? e).slice(0, 600)}`);
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(rows, null, 1));
  console.log(`\nFEEDRELAY E2E: ${rows.length - bad} ok / ${bad + 1} failed (fatal)`);
  process.exit(1);
});
