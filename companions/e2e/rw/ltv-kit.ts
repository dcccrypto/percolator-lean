/**
 * What the LongTailVault suites share: a root made by the real op 7, a market, its RC and its vault, and the vault's numbers. The market is
 * priced by the test's own key. Only while InitVault runs does its record name the relay's address as oracle authority, and the relay's cfg is
 * written straight into the machine; what the vault checks of both is what `relayCfg` can change.
 */
import { Keypair, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID } from "@solana/spl-token";
import * as ltv from "../../client/ltv.js";
import { World, U, type Mkt, type Pool, type Sent } from "./world.js";
import { core, rc } from "./risk-kit.js";

export const LE = ltv.LERR;
export { ltv };
export interface Vault { m: Mkt; p: Pool; cfg: PublicKey; pda: PublicKey; bump: number; creator: Keypair; tok: PublicKey; relayCfg: PublicKey; holder: Keypair }
export type RelayOpt = Partial<{ version: number; type: number; mode: number; market: PublicKey; marketId: bigint; core: PublicKey; alpha: bigint; owner: PublicKey; guardian: PublicKey; age: bigint; conf: bigint; prog: PublicKey; size: number; magic: number; lamports: number }>;
export type VaultOpt = { terms?: Partial<core.MarketTerms>; dials?: Partial<rc.Dials>; relay?: RelayOpt; cooldown?: bigint; floorBps?: bigint; minJunior?: bigint; allowOutside?: boolean; lpAuth?: PublicKey };

export class Ltv {
  ltv = Keypair.generate().publicKey; relay = Keypair.generate().publicKey; dial = Keypair.generate(); guardian = Keypair.generate().publicKey; pyth = Keypair.generate().publicKey; root!: PublicKey;
  constructor(public w: World) {
    w.addProgram(this.ltv, "LTV_SO"); w.addProgram(this.relay, "RISK_SO"); // the relay's code never runs here; it must only be a program
    w.setUpgradeAuthority(this.ltv, w.admin.publicKey); const t = this.rootIxs(); w.must(t.ixs, [t.root, w.admin]); this.root = t.root.publicKey;
  }
  rootIxs(o: { lane?: number; authority?: PublicKey } = {}) {
    const root = Keypair.generate(), w = this.w;
    return { root, ixs: [core.createProgramAccount({ payer: w.payer.publicKey, account: root.publicKey, programId: this.ltv, space: ltv.ROOT_SIZE, lamports: w.rent(ltv.ROOT_SIZE) }),
      ltv.initRoot(this.ltv, { root: root.publicKey, authority: o.authority ?? w.admin.publicKey, programData: ltv.programDataOf(this.ltv), percolator: w.core, riskProgram: w.rc, feedRelay: this.relay, oracleGuardian: this.guardian, dialAuth: this.dial.publicKey, feedOwners: [this.pyth], exitLaneByte: o.lane })] };
  }
  relayCfg(m: Mkt, o: RelayOpt = {}) {
    const k = Keypair.generate().publicKey, d = Buffer.alloc(o.size ?? 352), [pda, bump] = PublicKey.findProgramAddressSync([Buffer.from("frly"), k.toBuffer()], this.relay);
    d.writeUInt32LE(o.magic ?? 0x594c5246, 0); d[4] = o.version ?? 3; d[5] = o.type ?? 1; d[6] = o.mode ?? 1; (o.core ?? this.w.core).toBuffer().copy(d, 8); (o.owner ?? this.pyth).toBuffer().copy(d, 104); (o.guardian ?? this.guardian).toBuffer().copy(d, 168);
    d.writeBigUInt64LE(o.age ?? 60n, 200); d.writeBigUInt64LE(o.conf ?? 200n, 208); (o.market ?? m.key).toBuffer().copy(d, 232); d.writeBigUInt64LE(o.marketId ?? m.id, 264); d[272] = bump; d.writeBigUInt64LE(o.alpha ?? 5000n, 280);
    this.w.put(k, o.prog ?? this.relay, d, o.lamports); return { k, pda };
  }
  /** the market's record names `auth` as its price source while `f` runs */
  as<T>(m: Mkt, auth: PublicKey, f: () => T): T { const w = this.w, put = (k: PublicKey) => { const d = w.data(m.key); k.toBuffer().copy(d, 48); w.put(m.key, w.core, d); }, was = w.M(m).oracleAuth; put(auth); try { return f(); } finally { put(was); } }
  /** everything up to InitVault, which is not sent */
  prepare(o: VaultOpt = {}) {
    const w = this.w, creator = Keypair.generate(); w.sol(creator.publicKey);
    const m = w.market({ rewardRecipient: creator.publicKey, ...o.terms }), rcfg = rc.deriveRiskCfg(w.rc, m.key, creator.publicKey)[0], cfg = ltv.deriveLtvCfg(this.ltv, rcfg, creator.publicKey)[0], [pda, bump] = ltv.deriveLtvPda(this.ltv, cfg);
    const t = w.initPool(m, { riskAuth: this.dial.publicKey, ...o.dials }, { payer: creator, lpAuth: o.lpAuth ?? pda }); w.must(t.ixs, t.signers); w.portfolios.push(t.pool.lpPortfolio);
    const { k: relayCfg, pda: auth } = this.relayCfg(m, o.relay);
    const v: Vault = { m, p: { ...t.pool, riskAuth: this.dial }, cfg, pda, bump, creator, tok: w.tokenAccount(creator.publicKey, 1_000_000n * U), relayCfg, holder: Keypair.generate() };
    return { v, auth, ixs: this.initIxs(v, o) };
  }
  initIxs(v: Vault, o: VaultOpt = {}): TransactionInstruction[] {
    const w = this.w;
    return [...ltv.prepareCfgIxs(this.ltv, { riskCfg: v.p.cfg, juniorOwner: v.creator.publicKey, payer: v.creator.publicKey, lamports: w.rent(ltv.LTV_CFG_SIZE) }),
      ltv.initVault(this.ltv, { cfg: v.cfg, percolator: w.core, dex: w.dex, market: v.m.key, lpPortfolio: v.p.lpPortfolio, riskProgram: w.rc, riskCfg: v.p.cfg, ltvPda: v.pda, bump: v.bump, allowOutside: o.allowOutside ?? false,
        cooldown: o.cooldown ?? 150n, floorBps: o.floorBps ?? 2000n, minJunior: o.minJunior ?? 500n * U, juniorOwner: v.creator.publicKey, root: this.root, relayCfg: v.relayCfg })];
  }
  init(t: { v: Vault; auth: PublicKey; ixs: TransactionInstruction[] }, signers = [t.v.creator]) { return this.as(t.v.m, t.auth, () => this.w.send(t.ixs, signers, signers[0])); }
  vault(o: VaultOpt = {}, junior = 0n): Vault { const t = this.prepare(o), r = this.init(t); if (!r.ok) throw new Error(`vault: ${r.code} ${r.err}\n${r.logs.slice(-8).join("\n")}`); if (junior) { const j = this.junior(t.v, junior); if (!j.ok) throw new Error(`junior: ${j.code} ${j.err}`); } return t.v; }

  // ---- the ops; an open LP is refreshed in the same transaction unless `raw` ----
  acc(v: Vault) { return { percolator: this.w.core, dex: this.w.dex, lpPortfolio: v.p.lpPortfolio, mint: this.w.mint, vault: this.w.vault, tokenProgram: TOKEN_PROGRAM_ID }; }
  out(v: Vault) { return { ...this.acc(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: this.w.rc, riskCfg: v.p.cfg, rcPda: v.p.rcPda, market: v.m.key, destTok: v.tok }; }
  go(v: Vault, ix: TransactionInstruction, signers: Keypair[], raw = false): Sent { const open = this.w.has(v.m.key) && this.w.P(v.p.lpPortfolio).legs.length > 0; return this.w.send([...(open && !raw ? [this.w.refreshIx(v.p.lpPortfolio)] : []), ix], signers, signers[0]); }
  junior(v: Vault, amount: bigint, who = v.creator, tok = v.tok) { return this.go(v, ltv.depositJunior(this.ltv, { ...this.acc(v), cfg: v.cfg, juniorOwner: who.publicKey, tok, amount }), [who]); }
  seniorIxs(v: Vault, amount: bigint, who = v.creator, tok = v.tok, holder = v.holder) {
    const fresh = !this.w.has(holder.publicKey), w = this.w;
    return { ixs: [...(fresh ? [core.createProgramAccount({ payer: who.publicKey, account: holder.publicKey, programId: this.ltv, space: ltv.SHARE_SIZE, lamports: w.rent(ltv.SHARE_SIZE) })] : []),
      ltv.depositSenior(this.ltv, { ...this.acc(v), cfg: v.cfg, holder: holder.publicKey, holderSigns: fresh, depositor: who.publicKey, depositorTok: tok, amount, market: v.m.key })], signers: fresh ? [who, holder] : [who] };
  }
  senior(v: Vault, amount: bigint, who = v.creator, tok = v.tok, holder = v.holder, raw = false) { const t = this.seniorIxs(v, amount, who, tok, holder), open = this.w.P(v.p.lpPortfolio).legs.length > 0; return this.w.send([...(open && !raw ? [this.w.refreshIx(v.p.lpPortfolio)] : []), ...t.ixs], t.signers, who); }
  request(v: Vault, shares: bigint, who = v.creator, holder = v.holder) { return this.w.send([ltv.requestRedeem(this.ltv, { cfg: v.cfg, holder: holder.publicKey, owner: who.publicKey, lpPortfolio: v.p.lpPortfolio, shares })], [who], who); }
  cancel(v: Vault, who = v.creator) { return this.w.send([ltv.cancelRedeem(this.ltv, { cfg: v.cfg, holder: v.holder.publicKey, owner: who.publicKey })], [who], who); }
  execIx(v: Vault) { return ltv.execRedeem(this.ltv, { ...this.out(v), holder: v.holder.publicKey, owner: v.creator.publicKey }); }
  exec(v: Vault, raw = false) { return this.go(v, this.execIx(v), [v.creator], raw); }
  outIx(v: Vault, amount: bigint) { return ltv.withdrawJunior(this.ltv, { ...this.out(v), juniorOwner: v.creator.publicKey, amount }); }
  take(v: Vault, amount: bigint, raw = false) { return this.go(v, this.outIx(v, amount), [v.creator], raw); }

  // ---- numbers ----
  C(v: Vault) { return ltv.parseLtvCfg(this.w.data(v.cfg)); }
  H(v: Vault) { return ltv.parseShare(this.w.data(v.holder.publicKey)); }
  V(v: Vault) { return this.w.eq(v.p.lpPortfolio); }
  /** the largest junior withdrawal by the model that is not "everything": the floor, the LP's margin and the smallest junior stay */
  free(v: Vault) { const c = this.C(v), V = this.V(v), need = ltv.juniorNeed(c.seniorClaim, c.shares, c.floorBps, this.w.P(v.p.lpPortfolio).totalIm), j = ltv.juniorVal(V, c.seniorClaim), keep = need > c.minJunior ? need : c.minJunior; return j > keep ? j - keep : 0n; }
}
