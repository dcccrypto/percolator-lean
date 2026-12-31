/**
 * BetaGate beside the real Core and Launcher: a creator has ONE permit, and a revoked one lets him launch nothing while the gate is closed.
 * With the rows of the old local-validator suite (../betagate-e2e.ts) on the markets of the rewritten Core, without its check of
 * Core's hash (C0: CI has its own), its count of the gate's accounts (G4: LiteSVM lists none) and its sums over the dex (C1, L2.conservation,
 * Z.core-money: the gate makes no Core CPI).
 */
import { Keypair, PublicKey } from "@solana/web3.js";
import { LauncherWorld } from "./launcherworld.js";
import { MARKET_SIZE, MKT, OURS_DIR, check, finish, key } from "./world.js";
import * as LC from "../../client/launcher.js";
import * as G from "../../client/betagate.js";

const E = G.GERR, P = 100_000_000n, GATE = Keypair.generate().publicKey, gcfg = Keypair.generate(), auth = Keypair.generate();
const W = new LauncherWorld({ gateCfg: gcfg.publicKey }), S = W.stranger; W.program(GATE, OURS_DIR, "beta_gate.so");
for (const k of [auth, S]) W.lamports(k.publicKey, 10_000_000_000);
const CAPS: G.Caps = { maxOiCap: 10_000_000_000n, minImBps: 1000n, maxMoveBpsCap: 100n, maxStalenessCap: 1500n, maxMarketsPerCreator: 2n, maxTradeFeeBps: 100n };
const initIx = (o: Partial<{ cfg: PublicKey; caps: G.Caps; authority: PublicKey; open: boolean }> = {}) => G.initGate(GATE, { cfg: gcfg.publicKey, authority: auth.publicKey, launcher: W.launcher, percolator: W.core, caps: CAPS, open: false, ...o });
const cfg = () => G.parseGateCfg(W.data(gcfg.publicKey)), admin = { cfg: gcfg.publicKey, authority: auth.publicKey };
const canon = (c: Keypair) => G.derivePermit(GATE, gcfg.publicKey, c.publicKey), permit = (c: Keypair) => G.parsePermit(W.data(canon(c)[0]));
/** every other bump of a creator's permit seeds that gives an address, the highest first */
const others = (c: Keypair): [PublicKey, number][] => { const out: [PublicKey, number][] = [];
  for (let b = canon(c)[1] - 1; b >= 0; b--) try { out.push([PublicKey.createProgramAddressSync([G.PERMIT_SEED, gcfg.publicKey.toBuffer(), c.publicKey.toBuffer(), Buffer.from([b])], GATE), b]); } catch { /* on the curve */ }
  return out; };
const grantIx = (c: Keypair, [permit, bump]: [PublicKey, number] = canon(c), o: Partial<{ authority: PublicKey; payer: PublicKey; rentLamports: bigint }> = {}) => G.grantPermit(GATE, { ...admin, permit, creator: c.publicKey, payer: W.payer.publicKey, bump, ...o });
const revokeIx = (at: PublicKey, authority = auth.publicKey) => G.revokePermit(GATE, { ...admin, authority, permit: at });
const who = () => { const k = Keypair.generate(); W.lamports(k.publicKey, 10_000_000_000); return k; };

// ================================================================ InitGate
W.set(gcfg.publicKey, Buffer.alloc(G.GATE_CFG_SIZE), GATE);
W.refused("G0.min-im-zero", initIx({ caps: { ...CAPS, minImBps: 0n } }), [gcfg], E.badParams);
W.refused("G0.zero-authority", initIx({ authority: PublicKey.default }), [gcfg], E.badParams);
W.refused("G0.fee-cap-over-core-max", initIx({ caps: { ...CAPS, maxTradeFeeBps: 1001n } }), [gcfg], E.badParams);
W.must(initIx(), [gcfg]);
{ const g = cfg(); check("G1.init", g.open === 0 && g.authority.equals(auth.publicKey) && g.launcher.equals(W.launcher) && g.percolator.equals(W.core) && Object.entries(CAPS).every(([k, v]) => (g.caps as any)[k] === v) && g.permitsGranted === 0n); }
W.refused("G1.reinit", initIx({ authority: S.publicKey }), [gcfg], null);
check("L0.launcher-pins-gate", W.data(W.lcfg.publicKey).subarray(344, 376).equals(gcfg.publicKey.toBuffer()));

// ================================================================ launches through the gate
const A = W.feed(0xb7);
type Go = { terms?: Partial<LC.LaunchParams>; permit?: PublicKey; gateCfg?: PublicKey; gateProg?: PublicKey; noGate?: boolean };
const plan = (c: Keypair, o: Go = {}) => { const l = W.prepare(W.plan(A, 1, o.terms, undefined, c));
  return { l, ix: W.launchIx(l, o.noGate ? {} : { gate: { gateProg: o.gateProg ?? GATE, gateCfg: o.gateCfg ?? gcfg.publicKey, permit: o.permit ?? canon(c)[0] } }), s: W.signers(l) }; };
const launch = (c: Keypair, o: Go = {}) => { const p = plan(c, o); const sent = W.must(p.ix, p.s); return { ...p, sent }; };
const no = (id: string, c: Keypair, code: number | null, o: Go = {}) => { const p = plan(c, o); return W.refused(id, p.ix, p.s, code); };
const count = () => LC.parseLauncherCfg(W.data(W.lcfg.publicKey)).marketCount;

// ================================================================ GrantPermit
const c1 = who(), c2 = who();
no("R1.no-permit", c1, E.permitMissing);
W.refused("G2.grant-by-stranger", grantIx(c1, canon(c1), { authority: S.publicKey }), [S], E.notAuthority);
W.refused("G2.rent-too-low", grantIx(c1, canon(c1), { rentLamports: 1000n }), [auth], E.badRent);
W.refused("G2.address-of-nobody", grantIx(c1, [Keypair.generate().publicKey, canon(c1)[1]]), [auth], null);
W.refused("G2.address-of-another-creator", grantIx(c1, canon(c2)), [auth], null);
W.refused("G2.payer-is-the-creator", grantIx(c1, canon(c1), { payer: c1.publicKey }), [auth, c1], 109);
W.must(grantIx(c1), [auth]);
{ const p = permit(c1); check("G2.grant", p.bump === canon(c1)[1] && p.revoked === 0 && p.cfg.equals(gcfg.publicKey) && p.creator.equals(c1.publicKey) && p.marketsLaunched === 0n && cfg().permitsGranted === 1n && W.get(canon(c1)[0])!.lamports === G.PERMIT_RENT); }
W.refused("G2.grant-twice", grantIx(c1), [auth], null);
{ const c = who(), was = W.get(auth.publicKey)!.lamports; W.must(grantIx(c, canon(c), { payer: auth.publicKey }), [auth]); check("G2.authority-pays", permit(c).creator.equals(c.publicKey) && was - W.get(auth.publicKey)!.lamports === G.PERMIT_RENT); }
{ const c = who(); W.lamports(canon(c)[0], 5_000_000); W.must(grantIx(c), [auth]); check("G2.more-than-the-rent-sent-there-first", permit(c).creator.equals(c.publicKey) && W.get(canon(c)[0])!.lamports === 5_000_000n); }
{ const c = who(); W.lamports(canon(c)[0], 900_000); W.must(grantIx(c), [auth]); check("G2.money-sent-there-first", permit(c).creator.equals(c.publicKey) && W.get(canon(c)[0])!.lamports === G.PERMIT_RENT); }
{ // the one address is not always the one of bump 255: five creators whose bump is 251 or less
  let n = 0, low = 255, cu = 0n; while (n < 5) { const c = Keypair.generate(), at = canon(c); if (at[1] > 251) continue; const s = W.must(grantIx(c), [auth]); n++; low = Math.min(low, at[1]); if (s.cu > cu) cu = s.cu; if (permit(c).bump !== at[1]) break; }
  check("G2.lower-bumps-are-granted", n === 5, `${n} of 5`); console.log(`GrantPermit for these five creators: up to ${cu} CU, lowest bump ${low}`); }

// ================================================================ one permit for a creator
{ // Bob has a permit and gets a second one at another address. The first is revoked: is Bob out?
  const bob = who(), first = canon(bob), second = others(bob)[0], granted = cfg().permitsGranted; W.must(grantIx(bob), [auth]);
  W.refused("ONE.second-permit", grantIx(bob, second), [auth], E.badPermitAcct, `bump ${second[1]} beside ${first[1]}`);
  W.must(revokeIx(first[0]), [auth]); no("ONE.revoked-by-the-first", bob, E.permitRevoked);
  no("ONE.revoked-by-the-second", bob, E.permitMissing, { permit: second[0] });
  check("ONE.grants-counted", cfg().permitsGranted === granted + 1n, `${cfg().permitsGranted - granted} permits for one creator`);
  W.refused("ONE.not-granted-again", grantIx(bob), [auth], null);
}
{ // a revoked creator is not let in again by a new grant at another address
  const bob = who(), second = others(bob)[0]; W.must(grantIx(bob), [auth]); W.must(revokeIx(canon(bob)[0]), [auth]);
  W.refused("ONE.after-revoke", grantIx(bob, second), [auth], E.badPermitAcct); no("ONE.after-revoke-launch", bob, E.permitMissing, { permit: second[0] });
}
{ // the limit of markets holds for the creator, not for each permit
  const c = who(), second = others(c)[0]; W.must(grantIx(c), [auth]); launch(c); launch(c); no("ONE.limit", c, E.limitReached);
  W.refused("ONE.second-permit-at-limit", grantIx(c, second), [auth], E.badPermitAcct); no("ONE.limit-by-the-second", c, E.permitMissing, { permit: second[0] });
}
{ // no other bump at all, before and after the grant at the one address; and the one address with another bump byte
  const c = who(), all = others(c), tryAll = (id: string) => { let landed = 0; for (const at of all) if (W.send(grantIx(c, at), [auth]).ok) landed++; check(id, landed === 0 && all.length > 60, `${landed} of ${all.length} landed`); };
  tryAll("ONE.every-other-bump");
  W.refused("ONE.other-bump-byte", grantIx(c, [canon(c)[0], all[0][1]]), [auth], E.badPermitAcct); W.must(grantIx(c), [auth]); tryAll("ONE.every-other-bump-beside-his-permit"); launch(c); check("ONE.still-his-own", permit(c).marketsLaunched === 1n);
}

// ================================================================ a launch, the caps, the limit
{ const n = count(), before = W.data(gcfg.publicKey), a = launch(c1), m = W.data(a.l.market.publicKey), p = permit(c1), rec = W.rec(a.l);
  check("L2.market-of-today-is-taken", m.length === MARKET_SIZE && m.length !== 464 && W.get(a.l.market.publicKey)!.owner.equals(W.core), `${m.length} bytes`);
  check("L2.permitted-launch", p.marketsLaunched === 1n && p.lastLaunchSlot === W.slot && rec.creator.equals(c1.publicKey) && key(m, MKT.rewardRecipient).equals(a.l.split) && count() === n + 1n && W.data(gcfg.publicKey).equals(before));
  console.log(`gated LaunchMarket: ${a.sent.cu} CU, market of ${m.length} bytes`);
  no("R1.permit-of-another", c2, E.permitMissing);
  const f = (sig: PublicKey, sigIsSigner: boolean, record = a.l.record.publicKey) => G.recordLaunch(GATE, { cfg: gcfg.publicKey, permit: canon(c1)[0], launcherSig: sig, sigIsSigner, record, market: a.l.market.publicKey });
  W.refused("F1.wallet-signs-for-the-launcher", f(S.publicKey, true), [S], E.badLauncher); W.refused("F2.split-pda-did-not-sign", f(a.l.split, false), [], E.badLauncher); W.refused("F3.not-a-record", f(S.publicKey, true, W.lcfg.publicKey), [S], E.badLauncher);
}
{ const p = plan(c2, { permit: canon(c1)[0] }); W.refused("R1.presents-the-permit-of-another", p.ix, p.s, E.permitMissing); }
no("L3.cap-oi", c1, E.capOi, { terms: { maxOi: 10_000_000_001n } });
no("L3.cap-im", c1, E.capIm, { terms: { imBps: 999n } });
no("L3.cap-move", c1, E.capMove, { terms: { maxMoveBps: 101n, mmBps: 700n } });
no("L3.cap-staleness", c1, E.capStaleness, { terms: { maxStaleness: 1501n } });
no("L3.cap-fee", c1, E.capTradeFee, { terms: { tradeFeeBps: 101n } });
check("L3.not-counted", permit(c1).marketsLaunched === 1n);
launch(c1, { terms: { maxOi: 10_000_000_000n, imBps: 1000n, maxMoveBps: 100n, mmBps: 700n, maxStaleness: 1500n, tradeFeeBps: 100n } }); check("L3.at-the-caps", permit(c1).marketsLaunched === 2n);
no("L4.limit", c1, E.limitReached);
{ // the same terms through a launcher config without a gate: the same market but for its number and its own keys, and what the gate costs
  const c = who(); W.must(grantIx(c), [auth]); const a = launch(c), gated = [W.lcfg, W.registry] as const; W.lcfg = Keypair.generate(); W.registry = Keypair.generate();
  W.set(W.lcfg.publicKey, Buffer.alloc(LC.LAUNCHER_CFG_SIZE), W.launcher); W.set(W.registry.publicKey, Buffer.alloc(LC.FEED_REGISTRY_SIZE), W.launcher); W.must(W.initIx(), [W.lcfg, W.registry, W.admin]);
  const b = launch(c, { noGate: true }); [W.lcfg, W.registry] = gated; const own = ["marketId", "oracleAuth", "rewardRecipient", "bufferAuth"], [x, y] = [a, b].map((q) => W.data(q.l.market.publicKey));
  const differ = Object.keys(MKT).filter((f) => !own.includes(f) && !x.subarray(MKT[f].at, MKT[f].at + MKT[f].size).equals(y.subarray(MKT[f].at, MKT[f].at + MKT[f].size)));
  check("H5.same-market-as-without-a-gate", differ.length === 0 && permit(c).marketsLaunched === 1n, differ.join(" ")); check("H6.cost", a.sent.cu < 200_000n && a.sent.cu - b.sent.cu < 60_000n, `${a.sent.cu} against ${b.sent.cu} CU`);
}

// ================================================================ revoke, the launcher's pin, open, renounce
W.must(grantIx(c2), [auth]); W.refused("R2.revoke-by-stranger", revokeIx(canon(c2)[0], S.publicKey), [S], E.notAuthority);
W.must(revokeIx(canon(c2)[0]), [auth]); no("R2.revoked", c2, E.permitRevoked); W.refused("R2.no-new-grant", grantIx(c2), [auth], null);
{ const evil = W.fresh(GATE, G.GATE_CFG_SIZE); W.must(initIx({ cfg: evil.publicKey, open: true, authority: S.publicKey }), [evil]); no("H1.gate-of-a-stranger", S, LC.LERR.gateMismatch ?? 918, { gateCfg: evil.publicKey }); }
no("H2.other-gate-program", c1, 918, { gateProg: W.adapter }); no("H3.gate-left-out", c1, null, { noGate: true });
const c3 = who(); W.refused("O1.open-by-stranger", G.setOpen(GATE, { ...admin, authority: S.publicKey, open: true }), [S], E.notAuthority);
W.must(G.setOpen(GATE, { ...admin, open: true }), [auth]); launch(c3); check("O2.open-needs-no-permit", W.get(canon(c3)[0]) === null); no("O3.caps-hold-when-open", c3, E.capOi, { terms: { maxOi: 10_000_000_001n } }); no("O3b.fee-cap-when-open", c3, E.capTradeFee, { terms: { tradeFeeBps: 101n } });
launch(c2); check("O3c.open-asks-no-revoke", permit(c2).revoked === 1 && permit(c2).marketsLaunched === 1n); W.refused("O3d.open-is-0-or-1", G.setOpen(GATE, { ...admin, open: 2 }), [auth], E.badParams);
W.must(G.setOpen(GATE, { ...admin, open: false }), [auth]); no("O4.closed-again", c3, E.permitMissing); no("O4.closed-again-revoked", c2, E.permitRevoked);
W.refused("C1.caps-by-stranger", G.setCaps(GATE, { ...admin, authority: S.publicKey, caps: CAPS }), [S], E.notAuthority);
W.refused("C1.caps-invalid", G.setCaps(GATE, { ...admin, caps: { ...CAPS, minImBps: 0n } }), [auth], E.badParams);
W.must(G.setCaps(GATE, { ...admin, caps: { ...CAPS, maxOiCap: 5_000_000_000n, maxMarketsPerCreator: 3n } }), [auth]); no("C2.lower-cap", c1, E.capOi);
W.must(G.setCaps(GATE, { ...admin, caps: { ...CAPS, maxMarketsPerCreator: 3n } }), [auth]); launch(c1); check("C2.new-limit", permit(c1).marketsLaunched === 3n);
W.must(grantIx(c3), [auth]); W.refused("Z0.renounce-by-stranger", G.renounce(GATE, { ...admin, authority: S.publicKey }), [S], E.notAuthority);
W.must(G.renounce(GATE, admin), [auth]); const frozen = W.data(gcfg.publicKey);
W.refused("Z1.grant-after-renounce", grantIx(who()), [auth], E.notAuthority); W.refused("Z2.revoke-after-renounce", revokeIx(canon(c3)[0]), [auth], E.notAuthority); W.refused("Z3.open-after-renounce", G.setOpen(GATE, { ...admin, open: true }), [auth], E.notAuthority);
W.refused("Z5.caps-after-renounce", G.setCaps(GATE, { ...admin, caps: { ...CAPS, maxOiCap: 1n } }), [auth], E.notAuthority); W.refused("Z6.renounce-twice", G.renounce(GATE, admin), [auth], E.notAuthority);
{ const z = G.renounce(GATE, { ...admin, authority: PublicKey.default }); z.keys[1].isSigner = false; W.refused("Z8.zero-key-as-authority", z, [], null); }
launch(c3); check("Z4.permit-lasts", permit(c3).marketsLaunched === 1n); check("Z7.config-as-it-was", W.data(gcfg.publicKey).equals(frozen));
check("CIPLANT.programs", false);
finish("betagate");
