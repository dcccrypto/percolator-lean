//! Launcher (certified ELF `launcher`, Companions.Launcher v10) driver: wire builders, parsers, and [`LauncherStack`], which
//! deploys Launcher + the Core companions it pins (InsuranceModule, OracleAdapter, PercolatorVault) on a [`World`], launches
//! Core markets through it, and drives Distribute / Activate / BindVault.
//!
//! Source of truth: `client/launcher.ts` (builders, parsers, `LERR`), `e2e/launcher-e2e.ts` (the known-good flow) and
//! `Companions/Launcher.lean` (CfgOff, RecOff, LaunchIx, handlers). The buffer pool PDA seeds are Toly's
//! `deriveInsPool` (`percolator-cli/src/lean/insurance-module.ts`), the oracle PDA is `["orac", adapterCfg]`.
//! Nothing here is trusted: a wrong byte makes the program refuse the instruction.
//!
//! Markets created through the Launcher are not in `World::markets` (their oracle authority is the adapter PDA and `World::trade`
//! needs a keypair market); they are registered in `World::extra_markets`, so the conservation checks cover them, and the
//! helpers here ([`trade`], [`refresh`]) drive Core ops on a raw market address.
use crate::addons::feedrelay::{program_data_of, set_upgrade_authority, write_pyth_feed};
use crate::core::*;
use crate::world::{Fail, Sent, UserId, World};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const CFG_SIZE: usize = 544;
pub const REGISTRY_SIZE: usize = 11_328;
pub const RECORD_SIZE: usize = 272;
pub const LAUNCHER_VERSION: u8 = 10;
pub const SPLIT_SEED: &[u8] = b"lspl";
pub const ORAC_SEED: &[u8] = b"orac";
pub const BUF_POOL_SEED: &[u8] = b"buf_pool";
pub const INS_POOL_MIN_RENT: u64 = 2_060_160;
pub const MKT_BUFFER_AUTH: usize = 408;
pub const MKT_INSURANCE_AUTH: usize = 368;
pub const MKT_REWARD_RECIPIENT: usize = 312;
pub const MKT_ORACLE_AUTH: usize = 48;
pub const MKT_MAX_FRONT_BPS: usize = 6;
pub const MKT_DEX: usize = 16;
pub const MKT_LIQ_FEE_BPS: usize = 144;
pub const MKT_TRADE_FEE_BPS: usize = 152;
pub const MKT_MIN_MM: usize = 296;
pub const MKT_FUNDING_CFG: usize = 344;
pub const PYTH_PUSH_PROGRAM_PLACEHOLDER: u8 = 0x70;

/// Launcher error codes (`LErr`, mirrors TS `LERR`).
pub mod lerr {
    pub const PROG_MISMATCH: u32 = 900;
    pub const DEX_MISMATCH: u32 = 901;
    pub const MINT_MISMATCH: u32 = 902;
    pub const MKT_MISMATCH: u32 = 903;
    pub const CFG_MISMATCH: u32 = 904;
    pub const BAD_SPLIT_PDA: u32 = 905;
    pub const FEE_TOO_LOW: u32 = 906;
    pub const BAD_PARAMS: u32 = 907;
    pub const BAD_DESTINATION: u32 = 908;
    pub const NOTHING_ACCRUED: u32 = 909;
    pub const BIRTH_MISMATCH: u32 = 910;
    pub const BAD_BUFFER_AUTH: u32 = 911;
    pub const BAD_INSURANCE_AUTH: u32 = 912;
    pub const BAD_ADAPTER: u32 = 913;
    pub const FEED_NOT_ALLOWED: u32 = 914;
    pub const ALREADY_ACTIVE: u32 = 915;
    pub const VAULT_ALREADY_BOUND: u32 = 916;
    pub const BAD_VAULT: u32 = 917;
    pub const GATE_MISMATCH: u32 = 918;
    pub const NOT_AUTHORIZED: u32 = 919;
    pub const ORACLE_TERMS: u32 = 1090;
    pub const FEED_NOT_PINNED: u32 = 1091;
    pub const BAD_VERSION: u32 = 1092;
    pub const VAULT_EMPTY: u32 = 1093;
    pub const FEED_NOT_REGISTERED: u32 = 1094;
    pub const MARK_TERMS: u32 = 1095;
    pub const BAD_REGISTRY: u32 = 1096;
    pub const STILL_VALID: u32 = 1097;
    pub const DEAD_SHARES: u32 = 1098;
    pub const NOT_PUSH_FEED: u32 = 1099;
    pub const MARK_OFF_FEED: u32 = 1130;
    pub const NOT_PINNABLE: u32 = 1131;
    pub const MARK_RESOLUTION: u32 = 1132;
    pub const MKT_NOT_ACTIVE: u32 = 1133;
    pub const MARK_HEADROOM: u32 = 1134;
    pub const MARK_STALE: u32 = 1135;
}

fn wr(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new(k, signer)
}
fn ro(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new_readonly(k, signer)
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
fn pk_at(b: &[u8], o: usize) -> Address {
    Address::new_from_array(b[o..o + 32].try_into().unwrap())
}
pub fn pk(k: &Keypair) -> Address {
    k.pubkey()
}

// ---- PDAs --------------------------------------------------------------------------------------------------------------
/// `["lspl", record]` of the launcher: the market's reward recipient.
pub fn derive_split_pda(lp: &Address, record: &Address) -> (Address, u8) {
    Address::find_program_address(&[SPLIT_SEED, record.as_ref()], lp)
}
/// Toly `deriveInsPool(.., poolKind 1)`: `["buf_pool", market, cooldown u64 LE, (delay u64 LE when delay > 0)]` of the InsuranceModule.
pub fn derive_buf_pool(im: &Address, market: &Address, cooldown: u64, delay: u64) -> (Address, u8) {
    let (c, d) = (cooldown.to_le_bytes(), delay.to_le_bytes());
    if delay > 0 {
        Address::find_program_address(&[BUF_POOL_SEED, market.as_ref(), &c, &d], im)
    } else {
        Address::find_program_address(&[BUF_POOL_SEED, market.as_ref(), &c], im)
    }
}
/// Toly `deriveOracleAuth`: `["orac", adapterCfg]` of the OracleAdapter.
pub fn derive_oracle_auth(oa: &Address, adapter_cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[ORAC_SEED, adapter_cfg.as_ref()], oa)
}

// ---- builders ----------------------------------------------------------------------------------------------------------
#[derive(Clone, Debug)]
pub struct InitParams {
    pub protocol_bps: u64,
    pub buffer_bps: u64,
    pub lp_bps: u64,
    pub min_trade_fee_bps: u64,
    pub buf_cooldown: u64,
    pub buf_delay: u64,
    pub min_lp_lockup: u64,
    pub lp_drip_slots: u64,
}
impl Default for InitParams {
    /// The e2e's cfg: protocol 20%, buffer 12%, LP 32% (creator keeps the remaining 36%), min trade fee 5 bps, buffer pool
    /// cooldown 0 / delay 300, LP lockup 150 slots, drip window 1200 slots (8 x lockup, the shortest allowed).
    fn default() -> Self {
        Self { protocol_bps: 2000, buffer_bps: 1200, lp_bps: 3200, min_trade_fee_bps: 5, buf_cooldown: 0, buf_delay: 300, min_lp_lockup: 150, lp_drip_slots: 1200 }
    }
}

/// Mirrors TS `initLauncher` (v7 form, with the registry).
#[allow(clippy::too_many_arguments)]
pub fn ix_init_launcher(
    lp: Address, cfg: Address, registry: Address, percolator: Address, dex: Address, protocol_owner: Address, im: Address, oa: Address, pv: Address,
    authority: Address, push_prog: Address, feed_owners: &[Address], p: &InitParams,
) -> Instruction {
    let mut d = vec![0u8; 264];
    d[232..264].copy_from_slice(push_prog.as_ref());
    d[216..224].copy_from_slice(&p.min_lp_lockup.to_le_bytes());
    d[224..232].copy_from_slice(&p.lp_drip_slots.to_le_bytes());
    d[176..184].copy_from_slice(&p.lp_bps.to_le_bytes());
    d[0] = 0;
    for (i, v) in [p.protocol_bps, p.buffer_bps, p.min_trade_fee_bps, p.buf_cooldown, p.buf_delay].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    assert!(feed_owners.len() <= 3);
    for (i, k) in feed_owners.iter().enumerate() {
        d[48 + 32 * i..80 + 32 * i].copy_from_slice(k.as_ref());
    }
    Instruction {
        program_id: lp,
        accounts: vec![
            wr(cfg, true),
            ro(percolator, false),
            ro(dex, false),
            ro(protocol_owner, false),
            ro(im, false),
            ro(oa, false),
            ro(pv, false),
            ro(lp, false),
            ro(program_data_of(&lp), false),
            ro(authority, true),
            wr(registry, true),
        ],
        data: d,
    }
}

/// Core mark terms of a launched market (TS `LaunchParams`).
#[derive(Clone, Debug)]
pub struct LaunchParams {
    pub init_price: u64,
    pub im_bps: u64,
    pub mm_bps: u64,
    pub liq_fee_bps: u64,
    pub trade_fee_bps: u64,
    pub max_move_bps: u64,
    pub max_oi: u64,
    pub max_staleness: u64,
    pub min_mm: u64,
    pub funding_cfg: u64,
}
impl Default for LaunchParams {
    /// The e2e's `params`: $100, IM 10% / MM 5%, liq fee 50 bps, trade fee 10 bps, clamp 50 bps, maxOi 10_000 units, staleness 1500, minMm 1000.
    fn default() -> Self {
        Self {
            init_price: 100 * POS_SCALE,
            im_bps: 1000,
            mm_bps: 500,
            liq_fee_bps: 50,
            trade_fee_bps: 10,
            max_move_bps: 50,
            max_oi: 10_000 * POS_SCALE,
            max_staleness: 1500,
            min_mm: 1000,
            funding_cfg: 0,
        }
    }
}

/// Mirrors TS `launchMarket` (op 1). Accounts: cfg(w), record(w, signer), creator(signer), percolator, dex(w), market(w), mint, oracleAuth, splitPda.
#[allow(clippy::too_many_arguments)]
pub fn ix_launch_market(
    lp: Address, cfg: Address, record: Address, creator: Address, percolator: Address, dex: Address, market: Address, mint: Address, oracle_auth: Address,
    split_pda: Address, split_bump: u8, buf_bump: u8, p: &LaunchParams, insurance_auth: Address, buffer_auth: Address, oracle_cfg: Address, oracle_bump: u8,
    oracle_class: u8,
) -> Instruction {
    let mut d = vec![0u8; 184];
    d[0] = 1;
    d[1] = split_bump;
    d[2] = buf_bump;
    d[3] = oracle_class;
    d[4] = oracle_bump;
    d[152..184].copy_from_slice(oracle_cfg.as_ref());
    for (i, v) in [p.init_price, p.im_bps, p.mm_bps, p.liq_fee_bps, p.trade_fee_bps, p.max_move_bps, p.max_oi, p.max_staleness, p.min_mm, p.funding_cfg].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    d[88..120].copy_from_slice(insurance_auth.as_ref());
    d[120..152].copy_from_slice(buffer_auth.as_ref());
    Instruction {
        program_id: lp,
        accounts: vec![wr(cfg, false), wr(record, true), ro(creator, true), ro(percolator, false), wr(dex, false), wr(market, false), ro(mint, false), ro(oracle_auth, false), ro(split_pda, false)],
        data: d,
    }
}

/// Mirrors TS `distribute` (op 2, permissionless).
#[allow(clippy::too_many_arguments)]
pub fn ix_distribute(
    lp: Address, cfg: Address, record: Address, percolator: Address, dex: Address, market: Address, split_pda: Address, mint: Address, dex_vault: Address,
    protocol_tok: Address, creator_tok: Address, buf_tok: Address, lp_portfolio: Address, lp_vault: Address,
) -> Instruction {
    Instruction {
        program_id: lp,
        accounts: vec![
            ro(cfg, false),
            wr(record, false),
            ro(percolator, false),
            wr(dex, false),
            wr(market, false),
            ro(split_pda, false),
            ro(mint, false),
            wr(dex_vault, false),
            wr(protocol_tok, false),
            wr(creator_tok, false),
            ro(TOKEN_PROGRAM_ID, false),
            wr(buf_tok, false),
            wr(lp_portfolio, false),
            ro(lp_vault, false),
        ],
        data: vec![2],
    }
}

/// Mirrors TS `activate` (op 3, v7 form with registry + legs `(feed, registry index)`).
pub fn ix_activate(lp: Address, cfg: Address, record: Address, market: Address, adapter_cfg: Address, buf_pool: Address, registry: Address, legs: &[(Address, u8)]) -> Instruction {
    assert!(!legs.is_empty() && legs.len() <= 2);
    let mut accounts = vec![ro(cfg, false), wr(record, false), ro(market, false), ro(adapter_cfg, false), ro(buf_pool, false), ro(registry, false)];
    for l in legs {
        accounts.push(ro(l.0, false));
    }
    Instruction { program_id: lp, accounts, data: vec![3, legs[0].1, legs.get(1).map(|l| l.1).unwrap_or(0)] }
}

/// Mirrors TS `bindVault` (op 4, signer protocolOwner, v7 form with the seed receipt).
pub fn ix_bind_vault(lp: Address, cfg: Address, record: Address, market: Address, vault: Address, vault_portfolio: Address, protocol_owner: Address, seed_receipt: Address) -> Instruction {
    Instruction {
        program_id: lp,
        accounts: vec![ro(cfg, false), wr(record, false), ro(market, false), ro(vault, false), ro(vault_portfolio, false), ro(protocol_owner, true), ro(seed_receipt, false)],
        data: vec![4],
    }
}

/// Mirrors TS `registerFeed` (op 5, protocolOwner).
pub fn ix_register_feed(lp: Address, cfg: Address, registry: Address, protocol_owner: Address, feed: Address, feed_type: u8, shard: u16, bump: u8) -> Instruction {
    let mut d = vec![0u8; 5];
    d[0] = 5;
    d[1] = feed_type;
    d[2..4].copy_from_slice(&shard.to_le_bytes());
    d[4] = bump;
    Instruction { program_id: lp, accounts: vec![ro(cfg, false), wr(registry, false), ro(protocol_owner, true), ro(feed, false)], data: d }
}

/// Toly InsuranceModule op 0 `InitPool`, buffer kind (kind 1). Data `[0, bump, cooldown, rent, delay, 1]` = 27 B.
pub fn ix_ins_init_pool(im: Address, payer: Address, market: Address, dex: Address, mint: Address, percolator: Address, cooldown: u64, delay: u64) -> Instruction {
    let (pool, bump) = derive_buf_pool(&im, &market, cooldown, delay);
    let mut d = vec![0u8; 27];
    d[0] = 0;
    d[1] = bump;
    d[2..10].copy_from_slice(&cooldown.to_le_bytes());
    d[10..18].copy_from_slice(&INS_POOL_MIN_RENT.to_le_bytes());
    d[18..26].copy_from_slice(&delay.to_le_bytes());
    d[26] = 1;
    Instruction {
        program_id: im,
        accounts: vec![wr(pool, false), wr(payer, true), ro(market, false), ro(dex, false), ro(mint, false), ro(percolator, false), ro(SYSTEM_PROGRAM_ID, false)],
        data: d,
    }
}

// ---- parsers -----------------------------------------------------------------------------------------------------------
#[derive(Clone, Debug)]
pub struct LauncherCfg {
    pub version: u8,
    pub percolator: Address,
    pub dex: Address,
    pub quote_mint: Address,
    pub protocol_owner: Address,
    pub insurance_module: Address,
    pub oracle_adapter: Address,
    pub protocol_bps: u64,
    pub buffer_bps: u64,
    pub min_trade_fee_bps: u64,
    pub buf_cooldown: u64,
    pub buf_delay: u64,
    pub market_count: u64,
    pub feed_owner0: Address,
    pub beta_gate: Address,
    pub fee_relay: Address,
    pub percolator_vault: Address,
    pub lp_bps: u64,
    pub min_lp_lockup: u64,
    pub lp_drip_slots: u64,
    pub feed_registry: Address,
    pub pyth_push_prog: Address,
}
pub fn parse_cfg(b: &[u8]) -> Result<LauncherCfg, String> {
    if b.len() != CFG_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x4643_4c50 {
        return Err("not a LauncherCfg".into());
    }
    Ok(LauncherCfg {
        version: b[4],
        percolator: pk_at(b, 8),
        dex: pk_at(b, 40),
        quote_mint: pk_at(b, 72),
        protocol_owner: pk_at(b, 104),
        insurance_module: pk_at(b, 136),
        oracle_adapter: pk_at(b, 168),
        protocol_bps: u64_at(b, 200),
        buffer_bps: u64_at(b, 208),
        min_trade_fee_bps: u64_at(b, 216),
        buf_cooldown: u64_at(b, 224),
        buf_delay: u64_at(b, 232),
        market_count: u64_at(b, 240),
        feed_owner0: pk_at(b, 248),
        beta_gate: pk_at(b, 344),
        fee_relay: pk_at(b, 376),
        percolator_vault: pk_at(b, 416),
        lp_bps: u64_at(b, 448),
        min_lp_lockup: u64_at(b, 456),
        lp_drip_slots: u64_at(b, 464),
        feed_registry: pk_at(b, 472),
        pyth_push_prog: pk_at(b, 504),
    })
}

#[derive(Clone, Debug)]
pub struct MarketRecord {
    pub split_bump: u8,
    pub verified: u8,
    pub oracle_class: u8,
    pub oracle_bump: u8,
    pub cfg: Address,
    pub market: Address,
    pub creator: Address,
    pub market_id: u64,
    pub protocol_bps: u64,
    pub cum_protocol: u64,
    pub cum_creator: u64,
    pub distributions: u64,
    pub launch_slot: u64,
    pub trade_fee_bps: u64,
    pub buffer_bps: u64,
    pub cum_buffer: u64,
    pub adapter_cfg: Address,
    pub lp_portfolio: Address,
    pub lp_bps: u64,
    pub cum_lp: u64,
    pub held_lp: u64,
    pub last_lp_slot: u64,
}
pub fn parse_record(b: &[u8]) -> Result<MarketRecord, String> {
    if b.len() != RECORD_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x524d_4c50 {
        return Err("not a MarketRecord".into());
    }
    Ok(MarketRecord {
        split_bump: b[4],
        verified: b[5],
        oracle_class: b[6],
        oracle_bump: b[7],
        cfg: pk_at(b, 8),
        market: pk_at(b, 40),
        creator: pk_at(b, 72),
        market_id: u64_at(b, 104),
        protocol_bps: u64_at(b, 112),
        cum_protocol: u64_at(b, 120),
        cum_creator: u64_at(b, 128),
        distributions: u64_at(b, 136),
        launch_slot: u64_at(b, 144),
        trade_fee_bps: u64_at(b, 152),
        buffer_bps: u64_at(b, 160),
        cum_buffer: u64_at(b, 168),
        adapter_cfg: pk_at(b, 176),
        lp_portfolio: pk_at(b, 208),
        lp_bps: u64_at(b, 240),
        cum_lp: u64_at(b, 248),
        held_lp: u64_at(b, 256),
        last_lp_slot: u64_at(b, 264),
    })
}

/// `ceil(ceil(qty * mark / 1e6) * bps / 1e4)`: the per-side Core trade fee (e2e `fee`).
pub fn trade_fee(qty: u64, mark: u64, bps: u64) -> u64 {
    let n = (qty as u128 * mark as u128 + 999_999) / 1_000_000;
    ((n * bps as u128 + 9_999) / 10_000) as u64
}

// ---- the stack ---------------------------------------------------------------------------------------------------------
/// Launcher + the companions it pins, deployed on a [`World`].
pub struct LauncherStack {
    pub lp: Address,
    pub im: Address,
    pub oa: Address,
    pub pv: Address,
    pub cfg: Address,
    pub registry: Address,
    pub protocol_owner: Keypair,
    /// The cfg / registry keypairs (they only sign InitLauncher).
    pub cfg_kp: Keypair,
    pub reg_kp: Keypair,
    pub push_prog: Address,
    /// The stand-in Pyth receiver (owner of the mock price accounts).
    pub pyth_owner: Address,
    pub init: InitParams,
}

/// One launched (or attempted) market: the accounts and the instruction, ready to send.
pub struct Launch {
    pub record: Keypair,
    pub market: Address,
    pub split: Address,
    pub split_bump: u8,
    pub buf_pool: Address,
    pub buf_bump: u8,
    pub oracle_cfg: Keypair,
    pub oracle_auth: Address,
    pub oracle_bump: u8,
    pub creator: Keypair,
    pub ix: Instruction,
}
impl Launch {
    pub fn rec(&self) -> Address {
        self.record.pubkey()
    }
}

/// Overrides for a negative LaunchMarket (every field defaults to the honest value).
#[derive(Clone, Default)]
pub struct LaunchOpts {
    pub split_for: Option<Address>,
    pub buffer_auth: Option<Address>,
    pub insurance_auth: Option<Address>,
    pub oracle_auth: Option<Address>,
    pub oracle_cfg: Option<Address>,
    pub oracle_class: u8,
    pub cfg: Option<Address>,
}

impl LauncherStack {
    /// Steps (the e2e's L0): load `launcher`, `core_insurance_module`, `core_oracle_adapter`, `core_percolator_vault`; make the
    /// admin the launcher's upgrade authority; allocate cfg + FeedRegistry (launcher-owned, both sign); InitLauncher.
    pub fn deploy(w: &mut World, init: InitParams) -> Self {
        let lp = w.load("launcher");
        let im = w.load("core_insurance_module");
        let oa = w.load("core_oracle_adapter");
        let pv = w.load("core_percolator_vault");
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &lp, &admin.pubkey());
        let protocol_owner = Keypair::new();
        w.fund_sol(&protocol_owner.pubkey(), 1_000_000_000);
        let push_prog = Keypair::new().pubkey();
        let pyth_owner = Keypair::new().pubkey();
        let (cfg_kp, reg_kp) = (Keypair::new(), Keypair::new());
        w.alloc_at(cfg_kp.pubkey(), &lp, CFG_SIZE);
        w.alloc_at(reg_kp.pubkey(), &lp, REGISTRY_SIZE);
        let ix = ix_init_launcher(lp, cfg_kp.pubkey(), reg_kp.pubkey(), w.core, w.dex, protocol_owner.pubkey(), im, oa, pv, admin.pubkey(), push_prog, &[pyth_owner], &init);
        w.send_as(&[ix], &[&cfg_kp, &reg_kp, &admin]).unwrap_or_else(|e| panic!("InitLauncher: {e} {:?}", e.logs));
        w.note(format!("launcher {lp} cfg {} registry {} im {im} oa {oa} pv {pv}", cfg_kp.pubkey(), reg_kp.pubkey()));
        LauncherStack { lp, im, oa, pv, cfg: cfg_kp.pubkey(), registry: reg_kp.pubkey(), protocol_owner, cfg_kp, reg_kp, push_prog, pyth_owner, init }
    }

    /// An InitLauncher attempt on fresh accounts, `signer` as upgrade authority (for the negative rows).
    pub fn try_init(&self, w: &mut World, signer: &Keypair, p: &InitParams) -> Result<Sent, Fail> {
        let (cfg_kp, reg_kp) = (Keypair::new(), Keypair::new());
        w.alloc_at(cfg_kp.pubkey(), &self.lp, CFG_SIZE);
        w.alloc_at(reg_kp.pubkey(), &self.lp, REGISTRY_SIZE);
        let ix = ix_init_launcher(self.lp, cfg_kp.pubkey(), reg_kp.pubkey(), w.core, w.dex, self.protocol_owner.pubkey(), self.im, self.oa, self.pv, signer.pubkey(), self.push_prog, &[self.pyth_owner], p);
        w.send_as(&[ix], &[&cfg_kp, &reg_kp, signer])
    }

    /// Build a LaunchMarket (not sent): fresh record + Core market accounts, honest PDAs unless `o` overrides them.
    pub fn prepare(&self, w: &mut World, creator: &Keypair, p: &LaunchParams, o: &LaunchOpts) -> Launch {
        let record = Keypair::new();
        w.alloc_at(record.pubkey(), &self.lp, RECORD_SIZE);
        let market = w.alloc(&w.core.clone(), MKT_SIZE);
        let oracle_cfg = Keypair::new();
        let (split, sbump) = derive_split_pda(&self.lp, &o.split_for.unwrap_or(record.pubkey()));
        let (buf_pool, bbump) = derive_buf_pool(&self.im, &market, self.init.buf_cooldown, self.init.buf_delay);
        let (oauth, obump) = derive_oracle_auth(&self.oa, &oracle_cfg.pubkey());
        let ix = ix_launch_market(
            self.lp,
            o.cfg.unwrap_or(self.cfg),
            record.pubkey(),
            creator.pubkey(),
            w.core,
            w.dex,
            market,
            w.mint,
            o.oracle_auth.unwrap_or(oauth),
            split,
            sbump,
            bbump,
            p,
            o.insurance_auth.unwrap_or_default(),
            o.buffer_auth.unwrap_or(buf_pool),
            o.oracle_cfg.unwrap_or(oracle_cfg.pubkey()),
            obump,
            o.oracle_class,
        );
        Launch { record, market, split, split_bump: sbump, buf_pool, buf_bump: bbump, oracle_cfg, oracle_auth: oauth, oracle_bump: obump, creator: creator.insecure_clone(), ix }
    }

    /// Send a prepared LaunchMarket. On success the Core market is registered in `World::extra_markets` (conservation covers it).
    pub fn send_launch(&self, w: &mut World, l: &Launch) -> Result<Sent, Fail> {
        let r = w.send_as(&[l.ix.clone()], &[&l.record, &l.creator]);
        if r.is_ok() {
            w.extra_markets.push(l.market);
            w.note(format!("launched market {} record {} split {}", l.market, l.rec(), l.split));
        }
        r
    }

    /// Honest launch with default creator wallet + params.
    pub fn launch(&self, w: &mut World, creator: &Keypair, p: &LaunchParams) -> Launch {
        let l = self.prepare(w, creator, p, &LaunchOpts::default());
        self.send_launch(w, &l).unwrap_or_else(|e| panic!("LaunchMarket: {e} {:?}", e.logs));
        l
    }

    pub fn cfg_state(&self, w: &World) -> LauncherCfg {
        parse_cfg(&w.svm.get_account(&self.cfg).expect("cfg").data).expect("cfg")
    }
    pub fn record_of(&self, w: &World, l: &Launch) -> MarketRecord {
        parse_record(&w.svm.get_account(&l.rec()).expect("record").data).expect("record")
    }

    /// Token accounts for a Distribute: (protocol, creator, buffer transit owned by the split PDA). All empty.
    pub fn dist_tokens(&self, w: &mut World, l: &Launch) -> (Address, Address, Address) {
        let p = w.token_account(&self.protocol_owner.pubkey(), 0);
        let c = w.token_account(&l.creator.pubkey(), 0);
        let b = w.token_account(&l.split, 0);
        (p, c, b)
    }

    /// Distribute with no vault bound (placeholders for the LP slots). Permissionless: the world payer signs only the fee.
    pub fn distribute(&self, w: &mut World, l: &Launch, toks: (Address, Address, Address)) -> Result<Sent, Fail> {
        let ix = self.distribute_ix(w, l, toks, Keypair::new().pubkey(), Keypair::new().pubkey());
        w.send_as(&[ix], &[])
    }
    pub fn distribute_ix(&self, w: &World, l: &Launch, toks: (Address, Address, Address), lp_pfl: Address, lp_vault: Address) -> Instruction {
        ix_distribute(self.lp, self.cfg, l.rec(), w.core, w.dex, l.market, l.split, w.mint, w.vault, toks.0, toks.1, toks.2, lp_pfl, lp_vault)
    }
}

// ---- Core ops on a raw market address ----------------------------------------------------------------------------------
/// Op 11 on a launched market. `buyer` goes long / `seller` short (TRADE_OPEN).
pub fn trade(w: &mut World, market: &Address, buyer: UserId, seller: UserId, mode: u8, qty: u64) -> Result<Sent, Fail> {
    let (b, s) = (&w.users[buyer.0], &w.users[seller.0]);
    let ix = ix_trade(w.core, w.dex, *market, b.pfl, b.kp.pubkey(), s.pfl, s.kp.pubkey(), mode, qty, 0);
    let ixs = w.with_fresh_legs(ix, &[b.pfl, s.pfl], market);
    w.send_users(&ixs, &[buyer, seller])
}

/// Market status / mark helpers on a raw address.
pub fn mkt_u64(w: &World, market: &Address, off: usize) -> u64 {
    w.read_u64(market, off)
}
pub fn mkt_key(w: &World, market: &Address, off: usize) -> Address {
    pk_at(&w.svm.get_account(market).expect("market").data, off)
}

// ---- OracleAdapter (Toly) for Activate ---------------------------------------------------------------------------------
pub const FEED_PYTH_V2: u8 = 1;
/// Toly `adapterInit` (op 0): cfg(signer), payer, percolator, market, feed. Data 60 B with the base feed-id pin.
#[allow(clippy::too_many_arguments)]
pub fn ix_adapter_init(oa: Address, cfg: Address, payer: Address, percolator: Address, market: Address, feed: Address, feed_type: u8, max_feed_age: u64, max_conf_bps: u64, feed_id: &[u8; 32]) -> Instruction {
    let (_, bump) = derive_oracle_auth(&oa, &cfg);
    let mut d = vec![0u8; 60];
    d[0] = 0;
    d[1] = bump;
    d[2] = feed_type;
    d[3] = 0;
    d[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    d[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    d[20..28].copy_from_slice(&0u64.to_le_bytes());
    d[28..60].copy_from_slice(feed_id);
    Instruction { program_id: oa, accounts: vec![wr(cfg, true), ro(payer, false), ro(percolator, false), ro(market, false), ro(feed, false)], data: d }
}
/// Toly `adapterCrank` (op 1, permissionless).
pub fn ix_adapter_crank(oa: Address, cfg: Address, market: Address, feed: Address, percolator: Address) -> Instruction {
    let (auth, _) = derive_oracle_auth(&oa, &cfg);
    Instruction { program_id: oa, accounts: vec![wr(cfg, false), wr(market, false), ro(feed, false), ro(auth, false), ro(percolator, false)], data: vec![1] }
}

/// Re-post the mock Pyth push feed at `price_e6` (fresh publish time).
pub fn post_feed(w: &mut World, owner: &Address, feed: &Address, feed_id: &[u8; 32], price_e6: u64) {
    write_pyth_feed(w, feed, owner, feed_id, price_e6, price_e6 * 4 / 10_000);
}
