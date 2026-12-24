// orders-server/server.ts
import fs from "node:fs";
import { WebSocketServer, WebSocket } from "ws";
import { Connection, Keypair as Keypair3, PublicKey as PublicKey9 } from "@solana/web3.js";

// client/orders.ts
import { Ed25519Program, PublicKey as PublicKey2, SYSVAR_INSTRUCTIONS_PUBKEY, SystemProgram as SystemProgram2, TransactionInstruction as TransactionInstruction2 } from "@solana/web3.js";

// client/risk.ts
import { PublicKey, TransactionInstruction, SystemProgram } from "@solana/web3.js";
var RC_SEED = Buffer.from("plrc");
var REC_SEED = Buffer.from("plrt");
var CFG_SEED = Buffer.from("plrk");
var U64_MAX = (1n << 64n) - 1n;
var MREC = { size: 272, magic: 1380797520, splitBump: 4, market: 40, creator: 72, splitSeed: Buffer.from("lspl") };
function deriveTakerRec(program, cfg2, takerPortfolio) {
  return PublicKey.findProgramAddressSync([REC_SEED, cfg2.toBuffer(), takerPortfolio.toBuffer()], program);
}

// client/orders.ts
var w = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
var r = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });
var words = (...x) => {
  const b = Buffer.alloc(8 * x.length);
  x.forEach((v, i) => b.writeBigUInt64LE(v, 8 * i));
  return b;
};
var SEAT_SIZE = 200;
var SEAT_SEED = Buffer.from("seat");
var ORDER_SIZE = 88;
var ORDER_TAG = Buffer.from("PLORDER1");
function orderMessage(o) {
  if (o.worst <= 0n) throw new RangeError("order: say the worst price");
  return Buffer.concat([ORDER_TAG, o.seat.toBuffer(), words(o.seq, o.qty, o.worst, (o.buys ? 1n : 0n) | (o.reduceOnly ? 2n : 0n), o.madeSlot, o.lastSlot)]);
}
function parseOrder(b) {
  if (b.length !== ORDER_SIZE || !b.subarray(0, 8).equals(ORDER_TAG)) throw new Error("order: not one of ours");
  const u = (i) => b.readBigUInt64LE(i), f = u(64);
  if (f > 3n) throw new Error("order: flags");
  return { seat: new PublicKey2(b.subarray(8, 40)), seq: u(40), qty: u(48), worst: u(56), buys: (f & 1n) === 1n, reduceOnly: (f & 2n) === 2n, madeSlot: u(72), lastSlot: u(80) };
}
var orderIx = (key2, signature, o) => Ed25519Program.createInstructionWithPublicKey({ publicKey: key2.toBytes(), message: orderMessage(o), signature });
var fillKeys = (p, seat, portfolio) => [w(p.rcfg), r(p.percolator), r(p.dex), w(p.market), w(p.lpPortfolio), r(p.rcPda), w(portfolio), w(seat), w(deriveTakerRec(p.program, p.rcfg, portfolio)[0])];
function fastFill(p, a) {
  const d = Buffer.alloc(48);
  d[0] = 14;
  a.quotes.slice(0, 3).forEach((q, i) => {
    d[1 + i] = q.keyIdx;
    d.writeBigUInt64LE(q.price, 8 + 8 * i);
  });
  d.writeBigUInt64LE(a.capUsd, 32);
  d.writeBigUInt64LE(a.seenSlot, 40);
  return new TransactionInstruction2({ programId: p.program, data: d, keys: [...fillKeys(p, a.seat, a.portfolio), r(a.relayCfg), r(a.relayRoot), r(a.pusherSet), r(SYSVAR_INSTRUCTIONS_PUBKEY), ...a.quotes.map((q) => r(q.key, true))] });
}
function parseSeat(b) {
  if (b.length !== SEAT_SIZE || b.readUInt32LE(0) !== 1414745168 || b[5] !== 1) throw new Error("not a seat");
  const k = (i) => new PublicKey2(b.subarray(i, i + 32)), u = (i) => b.readBigUInt64LE(i);
  return { bump: b[4], asked: b[6] === 1, seq: u(8), wallet: k(16), rcfg: k(48), portfolio: k(80), key: k(112), keyEnd: u(144), askQty: u(152), askWorst: u(160), askSlot: u(168), askTime: u(176) };
}

// core2/constants.ts
var POS_SCALE = 1000000n;
var K_SCALE = 10000n;
var K_ZERO = 1n << 62n;
var PREM_ZERO = 1n << 62n;
var MAX_LEGS = 8;
var MAX_PASSED_MARKETS = 2 * MAX_LEGS;
var U64_MAX2 = (1n << 64n) - 1n;
var SIDE_NAMES = ["flat", "long", "short"];
var MAGIC = {
  DEX: 1480934480,
  MARKET: 1347701581,
  PORTFOLIO: 1330398800,
  CLOSED: 1145389380,
  MRET: 1413829197,
  ADAPTER: 1346650447,
  FEED: 1145390406,
  INS_POOL: 1347636809,
  INS_RECEIPT: 1381191241,
  REWARD: 1297565010,
  EPOCH: 1212371013,
  BID: 1380206914
};
var IX = {
  InitDex: 0,
  CreateMarket: 2,
  UpdateOracle: 4,
  InitPortfolio: 5,
  DepositCollateral: 6,
  WithdrawCollateral: 7,
  DepositInsurance: 8,
  WithdrawInsurance: 9,
  RefreshPortfolio: 10,
  Trade: 11,
  Liquidate: 12,
  ClearDeadLeg: 13,
  StartWindDown: 14,
  Takeover: 15,
  ResolveMarket: 16,
  ClaimResolved: 17,
  CloseAccount: 19,
  ClaimReward: 21,
  SetPortfolioMatcher: 22,
  TradeWithMatcher: 23,
  DepositBuffer: 24,
  WithdrawBuffer: 25,
  CloseMarket: 26
};
var PORTFOLIO_HEADER_SIZE = 136;
var LEG_SIZE = 96;
var PORTFOLIO_SIZE = PORTFOLIO_HEADER_SIZE + MAX_LEGS * LEG_SIZE;
var PflOff = {
  magic: 0,
  dex: 8,
  owner: 40,
  matcherCtx: 72,
  capital: 104,
  totalLockedMm: 112,
  totalMm: 120,
  totalIm: 128,
  headerSize: PORTFOLIO_HEADER_SIZE,
  legStride: LEG_SIZE
};
var LegOff = {
  active: 0,
  side: 1,
  marketId: 8,
  market: 16,
  rawBasis: 48,
  entryK: 56,
  posPnl: 64,
  cachedMm: 72,
  cachedIm: 80,
  lockedMm: 88
};

// core2/errors.ts
var LEAN_ERRORS = {
  100: "invalidMagic",
  101: "invalidStatus",
  102: "unauthorized",
  103: "invalidParams",
  104: "oracleClamp",
  105: "oracleNotStale",
  106: "oracleStale",
  107: "insufficientMargin",
  108: "insufficientFunds",
  109: "aliasedAccounts",
  110: "marketMismatch",
  111: "ownerMismatch",
  112: "mintMismatch",
  113: "vaultMismatch",
  114: "oiLimitExceeded",
  116: "positionHealthy",
  118: "nonzeroOi",
  119: "nonzeroState",
  120: "invalidTokenProg",
  121: "invalidSide",
  122: "stalePortfolioLeg",
  123: "invalidInstruction",
  125: "legNotFound",
  126: "oracleSameSlot",
  127: "dexMismatch",
  130: "execPriceClamp",
  200: "propAmmPaused",
  201: "propAmmMarketNotAllowed"
};
var INS_MODULE_ERRORS = {
  500: "progMismatch",
  501: "dexMismatch",
  502: "mktMismatch",
  503: "mintMismatch",
  504: "poolMismatch",
  505: "cooldownActive",
  506: "authMismatch",
  507: "pdaMismatch",
  508: "poolWipedOut",
  509: "sharesNonzero",
  510: "minSharesNotMet",
  511: "withdrawNotRequested",
  512: "withdrawExceedsRequest",
  513: "withdrawTimerActive",
  514: "withdrawAlreadyPending",
  515: "minPayoutNotMet",
  516: "sharesWorthSomething"
};
var REWARD_ERRORS = {
  400: "progMismatch",
  401: "dexMismatch",
  402: "mktMismatch",
  403: "mintMismatch",
  404: "sinkMismatch",
  405: "epochActive",
  407: "recipientBad",
  408: "belowMinBatch",
  409: "epochClosed",
  410: "epochNotEnded",
  411: "epochMismatch",
  413: "vaultMismatch"
};
var ADAPTER_ERRORS = {
  300: "feedStale",
  301: "feedWideConf",
  302: "feedMismatch",
  303: "progMismatch",
  304: "badFeedFormat",
  305: "badFeedId"
};
var ALL = { ...LEAN_ERRORS, ...ADAPTER_ERRORS, ...REWARD_ERRORS, ...INS_MODULE_ERRORS };

// core2/bytes.ts
import { PublicKey as PublicKey3 } from "@solana/web3.js";
var view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
var u8 = (b, o) => view(b).getUint8(o);
var u32 = (b, o) => view(b).getUint32(o, true);
var u64 = (b, o) => view(b).getBigUint64(o, true);
var pk = (b, o) => new PublicKey3(b.slice(o, o + 32));
function expectAccount(b, magic, size, what) {
  if (b.length !== size) throw new Error(`${what}: account has ${b.length} bytes, expected ${size}`);
  if (u32(b, 0) !== magic) throw new Error(`${what}: wrong account marker 0x${u32(b, 0).toString(16)}`);
}
function pack(...fields) {
  const parts = fields.map((f) => {
    if ("u8" in f) {
      if (!Number.isInteger(f.u8) || f.u8 < 0 || f.u8 > 255) throw new RangeError(`not a byte: ${f.u8}`);
      return Uint8Array.of(f.u8);
    }
    if ("u16" in f) {
      const a = new Uint8Array(2);
      view(a).setUint16(0, f.u16, true);
      return a;
    }
    if ("u64" in f) {
      if (typeof f.u64 !== "bigint" || f.u64 < 0n || f.u64 >= 1n << 64n) throw new RangeError(`not a u64: ${String(f.u64)}`);
      const a = new Uint8Array(8);
      view(a).setBigUint64(0, f.u64, true);
      return a;
    }
    if ("key" in f) return f.key ? f.key.toBytes() : new Uint8Array(32);
    if ("bytes" in f) return f.bytes;
    return new Uint8Array(f.zero);
  });
  const out = Buffer.alloc(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

// core2/accounts.ts
function parseLeg(b, index) {
  const at = PORTFOLIO_HEADER_SIZE + index * LEG_SIZE, side = u8(b, at + LegOff.side);
  return {
    index,
    side,
    sideName: SIDE_NAMES[side] ?? "flat",
    marketId: u64(b, at + LegOff.marketId),
    market: pk(b, at + LegOff.market),
    rawBasis: u64(b, at + LegOff.rawBasis),
    entryK: u64(b, at + LegOff.entryK),
    posPnl: u64(b, at + LegOff.posPnl),
    cachedMm: u64(b, at + LegOff.cachedMm),
    cachedIm: u64(b, at + LegOff.cachedIm),
    lockedMm: u64(b, at + LegOff.lockedMm)
  };
}
function parsePortfolio(b) {
  expectAccount(b, MAGIC.PORTFOLIO, PORTFOLIO_SIZE, "Portfolio");
  const legs = [];
  for (let i = 0; i < MAX_LEGS; i++) if (u8(b, PORTFOLIO_HEADER_SIZE + i * LEG_SIZE + LegOff.active) !== 0) legs.push(parseLeg(b, i));
  return {
    dex: pk(b, PflOff.dex),
    owner: pk(b, PflOff.owner),
    matcherCtx: pk(b, PflOff.matcherCtx),
    capital: u64(b, PflOff.capital),
    totalLockedMm: u64(b, PflOff.totalLockedMm),
    totalMm: u64(b, PflOff.totalMm),
    totalIm: u64(b, PflOff.totalIm),
    legs
  };
}

// core2/pda.ts
import { PublicKey as PublicKey4 } from "@solana/web3.js";

// core2/markets.ts
var marketsOf = (p) => sortMarkets(p.legs);
function sortMarkets(list) {
  const seen = /* @__PURE__ */ new Map();
  for (const x of list) {
    const k = x.market.toBase58(), had = seen.get(k);
    if (had && had.marketId !== x.marketId) throw new Error(`market ${k}: two different market numbers (${had.marketId}, ${x.marketId}); read the accounts again`);
    seen.set(k, { market: x.market, marketId: x.marketId });
  }
  const out = [...seen.values()].sort((a, b) => a.marketId < b.marketId ? -1 : a.marketId > b.marketId ? 1 : 0);
  for (let i = 1; i < out.length; i++) if (out[i].marketId === out[i - 1].marketId) throw new Error(`two markets with number ${out[i].marketId}: they are not of one Dex`);
  return out;
}

// core2/ix.ts
import { SystemProgram as SystemProgram3, TransactionInstruction as TransactionInstruction3, SYSVAR_INSTRUCTIONS_PUBKEY as SYSVAR_INSTRUCTIONS_PUBKEY2 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
var r2 = (pubkey) => ({ pubkey, isSigner: false, isWritable: false });
var w2 = (pubkey) => ({ pubkey, isSigner: false, isWritable: true });
var s = (pubkey) => ({ pubkey, isSigner: true, isWritable: false });
var make = (programId, keys2, ...data) => new TransactionInstruction3({ programId, keys: keys2, data: pack(...data) });
var potOut = (op) => (core, a) => make(core, [r2(a.dex), w2(a.market), s(a.auth), w2(a.destToken), r2(a.mint), w2(a.vault), r2(TOKEN_PROGRAM_ID)], { u8: op }, { u64: a.amount });
var withdrawInsurance = potOut(IX.WithdrawInsurance);
var withdrawBuffer = potOut(IX.WithdrawBuffer);
var whole = (op) => (core, a) => make(core, [r2(a.dex), w2(a.portfolio), ...a.markets.map(w2)], { u8: op });
var refreshPortfolio = whole(IX.RefreshPortfolio);
var liquidatePortfolio = whole(IX.Liquidate);

// core2/programs.ts
import { SystemProgram as SystemProgram4, TransactionInstruction as TransactionInstruction4 } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID as TOKEN_PROGRAM_ID2 } from "@solana/spl-token";

// core2/create.ts
import { SystemProgram as SystemProgram5 } from "@solana/web3.js";

// core2/math.ts
var PNL_DEN = POS_SCALE * K_SCALE;
var PREM_ZERO2 = 1n << 62n;

// core2/health.ts
var PNL_DEN2 = POS_SCALE * K_SCALE;

// orders-server/rules.ts
import { ComputeBudgetProgram, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
var idOf = (o) => `${o.seat.toBase58()}/${o.seq}`;
var same = (x, y) => orderMessage(x.o).equals(orderMessage(y.o)) && x.key.equals(y.key) && x.portfolio.equals(y.portfolio);
var Answers = class {
  /** `startSlot`: orders that were signed before this server started may have been answered already, so it refuses them. */
  constructor(startSlot) {
    this.startSlot = startSlot;
  }
  startSlot;
  open = /* @__PURE__ */ new Map();
  take(s2, arrived, slot2) {
    if (s2.o.madeSlot <= this.startSlot) throw new Error("order: older than this server");
    if (s2.o.lastSlot < slot2) throw new Error("order: over");
    if (s2.o.lastSlot > slot2 + 50n) throw new Error("order: lives too long");
    if (!ed25519.verify(s2.sig, orderMessage(s2.o), s2.key.toBytes())) throw new Error("order: signature");
    const id = idOf(s2.o);
    let e = this.open.get(id);
    if (e && !same(e.s, s2)) throw new Error("order: another order has this number");
    if (!e) this.open.set(id, e = { s: s2, arrived, told: [] });
    return e.px !== void 0 ? Promise.resolve(e.px) : new Promise((r3) => e.told.push(r3));
  }
  /** a new price of the market; every order that arrived before it was made and has none yet gets it */
  tick(t) {
    for (const e of this.open.values()) if (e.px === void 0 && t.at > e.arrived) {
      e.px = t.px;
      e.told.forEach((f) => f(t.px));
      e.told = [];
    }
  }
  get(id) {
    const e = this.open.get(id);
    return e && { s: e.s, px: e.px };
  }
  /** what is over can never land, so its number is free again */
  clean(slot2) {
    for (const [id, e] of this.open) if (e.s.o.lastSlot + 32n < slot2) this.open.delete(id);
  }
};
function fillTx(m2, keys2, s2, f) {
  const qs = [{ keyIdx: f.a, key: keys2[f.a], price: f.pa }, { keyIdx: f.b, key: keys2[f.b], price: f.pb }].sort((x, y) => x.keyIdx - y.keyIdx), p = m2.pool;
  const fresh = (portfolio) => refreshPortfolio(p.percolator, { dex: p.dex, portfolio, markets: [p.market] });
  const ixs = [
    orderIx(s2.key, s2.sig, s2.o),
    ComputeBudgetProgram.setComputeUnitLimit({ units: 6e4 }),
    ...f.refreshTrader ? [fresh(s2.portfolio)] : [],
    ...f.refreshPool ? [fresh(p.lpPortfolio)] : [],
    fastFill(p, { seat: s2.o.seat, portfolio: s2.portfolio, relayCfg: m2.relayCfg, relayRoot: m2.relayRoot, pusherSet: m2.pusherSet, quotes: qs, capUsd: f.cap, seenSlot: f.seen })
  ];
  return new VersionedTransaction(new TransactionMessage({ payerKey: keys2[f.a], recentBlockhash: f.blockhash, instructions: ixs }).compileToLegacyMessage());
}
function coSign(me2, a, id, f) {
  const e = a.get(id);
  if (!e || e.px === void 0) throw new Error("sign: no price for this order here");
  if (f.b !== me2.idx || f.a === f.b || !me2.keys[f.a]) throw new Error("sign: not for this server");
  if (f.pb !== e.px) throw new Error("sign: not the price given here");
  if (f.cap > me2.cap) throw new Error("sign: over the limit seen here");
  if (f.seen > me2.slot + 2n || f.seen + 5n < me2.slot) throw new Error("sign: slot");
  const tx = fillTx(me2.m, me2.keys, e.s, f);
  tx.sign([me2.key]);
  return tx.signatures[tx.message.staticAccountKeys.findIndex((k) => k.equals(me2.key.publicKey))];
}

// orders-server/server.ts
import bs58 from "bs58";
var cfg = JSON.parse(fs.readFileSync(process.env.CFG, "utf8"));
var pk2 = (s2) => new PublicKey9(s2);
var me = cfg.idx;
var key = Keypair3.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(cfg.keyFile, "utf8"))));
var keys = cfg.keys.map(pk2);
var cap = BigInt(cfg.cap);
var m = { pool: Object.fromEntries(Object.entries(cfg.market.pool).map(([k, v]) => [k, pk2(v)])), relayCfg: pk2(cfg.market.relayCfg), relayRoot: pk2(cfg.market.relayRoot), pusherSet: pk2(cfg.market.pusherSet) };
var LEAD_MS = 150;
var SIGN_MS = 120;
var now = () => performance.timeOrigin + performance.now();
var log = (...a) => console.log((/* @__PURE__ */ new Date()).toISOString(), ...a);
var D = { peer: cfg.delay?.peer ?? 0, rpc: cfg.delay?.rpc ?? 0 };
var later = (ms, f) => ms ? setTimeout(f, ms) : f();
var conn = new Connection(cfg.rpc, { wsEndpoint: cfg.wss, commitment: "processed" });
var slot = 0n;
var blockhash = "";
var acc = /* @__PURE__ */ new Map();
var wake = /* @__PURE__ */ new Map();
async function watch(k) {
  const id = k.toBase58();
  if (acc.has(id)) return;
  conn.onAccountChange(k, (a2) => {
    acc.set(id, a2.data);
    wake.get(id)?.forEach((f) => f());
  }, "processed");
  const a = await conn.getAccountInfo(k, "processed");
  if (!a) throw new Error(`no account ${id}`);
  if (!acc.has(id)) acc.set(id, a.data);
}
var holds = (k) => marketsOf(parsePortfolio(acc.get(k.toBase58()))).length > 0;
async function seatReady(s2) {
  await Promise.all([watch(s2.o.seat), watch(s2.portfolio)]);
  const id = s2.o.seat.toBase58(), end = Date.now() + 1500;
  for (; ; ) {
    const x = parseSeat(acc.get(id));
    if (!x.portfolio.equals(s2.portfolio) || !x.rcfg.equals(m.pool.rcfg)) throw new Error("order: seat");
    if (!(x.wallet.equals(s2.key) || x.key.equals(s2.key) && slot <= x.keyEnd)) throw new Error("order: may not trade for this seat");
    if (x.asked) throw new Error("order: the seat waits for a close");
    if (x.seq === s2.o.seq) return x;
    if (x.seq > s2.o.seq || Date.now() > end) throw new Error("order: number");
    await new Promise((r3) => {
      const w3 = wake.get(id) ?? /* @__PURE__ */ new Set();
      wake.set(id, w3);
      const f = () => {
        w3.delete(f);
        r3();
      };
      w3.add(f);
      setTimeout(f, 100);
    });
  }
}
var answers;
function feed() {
  const w3 = new WebSocket(cfg.feed);
  w3.on("message", (d) => {
    const t = JSON.parse(String(d));
    answers?.tick({ at: t.at, px: BigInt(t.px) });
  });
  w3.on("close", () => setTimeout(feed, 200));
  w3.on("error", () => {
  });
}
var jobs = /* @__PURE__ */ new Map();
var jobOf = (id) => {
  let j = jobs.get(id);
  if (!j) {
    jobs.set(id, j = { prices: /* @__PURE__ */ new Map(), sent: false, steps: {}, tell: [] });
    setTimeout(() => jobs.delete(id), 3e4);
  }
  return j;
};
var peers = [];
var asks = /* @__PURE__ */ new Map();
function dial(i) {
  const w3 = new WebSocket(cfg.peers[i]);
  w3.on("open", () => {
    peers[i] = w3;
  });
  w3.on("message", (d) => hear(JSON.parse(String(d))));
  w3.on("close", () => {
    peers[i] = void 0;
    setTimeout(() => dial(i), 200);
  });
  w3.on("error", () => {
  });
}
var tell = (i, x) => later(D.peer, () => {
  const w3 = peers[i];
  if (w3?.readyState === WebSocket.OPEN) w3.send(JSON.stringify(x));
});
var tellAll = (x) => keys.forEach((_, i) => i !== me && tell(i, x));
var wire = (f) => ({ ...f, pa: `${f.pa}`, pb: `${f.pb}`, cap: `${f.cap}`, seen: `${f.seen}` });
var unwire = (f) => ({ ...f, pa: BigInt(f.pa), pb: BigInt(f.pb), cap: BigInt(f.cap), seen: BigInt(f.seen) });
function hear(x) {
  if (x.t === "price") {
    const j = jobOf(x.id);
    if (!j.prices.has(x.from)) j.prices.set(x.from, BigInt(x.px));
    j.go?.();
  } else if (x.t === "sent") jobOf(x.id).sent = true;
  else if (x.t === "sig") asks.get(x.ask)?.(x.sig ? Buffer.from(x.sig, "base64") : null);
  else if (x.t === "sign") {
    const f = unwire(x.f);
    let sig = null;
    try {
      sig = Buffer.from(coSign({ idx: me, key, keys, m, cap, slot }, answers, x.id, f)).toString("base64");
    } catch (e) {
      log("no signature:", e.message);
    }
    tell(f.a, { t: "sig", ask: x.ask, sig });
  }
}
async function lead(id, s2, j) {
  for (const [b, pb] of j.prices) {
    if (b === me || j.sent) continue;
    const pa = j.prices.get(me);
    const f = { a: me, b, pa, pb, cap, seen: slot, blockhash, refreshTrader: holds(s2.portfolio), refreshPool: holds(m.pool.lpPortfolio) }, ask = `${id}/${me}/${b}`;
    const tx = fillTx(m, keys, s2, f);
    tx.sign([key]);
    const sig = await new Promise((r3) => {
      asks.set(ask, r3);
      setTimeout(() => r3(null), SIGN_MS);
      tell(b, { t: "sign", ask, id, f: wire(f) });
    });
    asks.delete(ask);
    if (!sig) continue;
    tx.addSignature(keys[b], sig);
    j.steps.signed = now();
    j.sent = true;
    const raw = Buffer.from(tx.serialize()).toString("base64"), name = core58(tx.signatures[0]);
    const send = () => later(D.rpc, () => {
      fetch(cfg.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "sendTransaction", params: [raw, { encoding: "base64", skipPreflight: true, maxRetries: 0, preflightCommitment: "processed" }] }) }).then(async (r3) => {
        const x = await r3.json();
        if (x.error) log("send:", x.error.message);
      }).catch((e) => log("send:", e.message));
    });
    send();
    j.steps.sent = now();
    tellAll({ t: "sent", id });
    const t = setInterval(() => {
      if (slot > s2.o.lastSlot || parseSeat(acc.get(s2.o.seat.toBase58())).seq > s2.o.seq) clearInterval(t);
      else send();
    }, 150);
    j.tell.forEach((r3) => r3({ t: "sent", id, sig: name, by: me, steps: j.steps, px: [`${pa}`, `${pb}`] }));
    return;
  }
}
var core58 = (b) => bs58.encode(b);
async function order(x, tellTrader) {
  const at = now(), s2 = { key: pk2(x.key), sig: Buffer.from(x.sig, "base64"), o: parseOrder(Buffer.from(x.order, "base64")), portfolio: pk2(x.portfolio) }, id = idOf(s2.o), j = jobOf(id);
  j.tell.push(tellTrader);
  j.steps.arrived = at;
  const got = answers.take(s2, at, slot);
  await seatReady(s2);
  j.steps.checked = now();
  const px = await got;
  j.steps.priced = now();
  j.prices.set(me, px);
  tellAll({ t: "price", id, from: me, px: `${px}` });
  let on = false;
  const start = () => {
    if (on || j.prices.size < 2) return;
    on = true;
    setTimeout(() => {
      if (!j.sent) lead(id, s2, j).catch((e) => log("lead:", e.message));
    }, me * LEAD_MS);
  };
  j.go = start;
  start();
}
var wss = new WebSocketServer({ port: cfg.port, host: "127.0.0.1" });
wss.on("connection", (w3) => w3.on("message", (d) => {
  const x = JSON.parse(String(d)), say = (y) => w3.readyState === WebSocket.OPEN && w3.send(JSON.stringify(y));
  if (x.t === "order") order(x, say).catch((e) => say({ t: "no", why: e.message, by: me }));
  else if (x.t === "hello") Promise.all([watch(pk2(x.seat)), watch(pk2(x.portfolio))]).then(() => say({ t: "ready", slot: `${slot}` })).catch((e) => say({ t: "no", why: e.message }));
  else hear(x);
}));
conn.onSlotChange((s2) => {
  slot = BigInt(s2.slot);
  answers?.clean(slot);
});
var hash = async () => {
  try {
    blockhash = (await conn.getLatestBlockhash("processed")).blockhash;
  } catch {
  }
  setTimeout(hash, 400);
};
await Promise.all([hash(), watch(m.pool.lpPortfolio)]);
while (!slot) await new Promise((r3) => setTimeout(r3, 20));
answers = new Answers(slot);
feed();
keys.forEach((_, i) => i !== me && dial(i));
log(`server ${me} on ${cfg.port}, slot ${slot}`);
