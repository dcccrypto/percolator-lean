//! BufferTranche v7 (certified ELF `buffer_tranche` 20d943cb) driver: wire builders mirroring `client/btranche.ts`, state
//! parsers, a Rust mirror of the proven ledger model (`settle`, `seniorMint`, `seniorExit`), and [`BtStack`], which deploys
//! the whole stack the tranche needs on a [`World`]: Launcher (real ELF) -> launched Core market whose bufferAuth is
//! the InsuranceModule kind-1 pool (real ELF), priced by the OracleAdapter (real ELF) from a mock Pyth push feed, then the
//! tranche (InitPins, InitTranche).
//!
//! Source of truth: `client/btranche.ts`, `client/launcher.ts`, `e2e/btranche-e2e.ts`, `e2e/btranche-world.ts`,
//! `Companions/BufferTranche.lean`. Nothing here is trusted: a wrong byte makes a program refuse the instruction.
use crate::addons::feedrelay::{derive_push_feed, program_data_of, set_upgrade_authority, write_pyth_feed, BPF_UPGRADEABLE};
use crate::core::*;
use crate::world::{Fail, MarketId, Oracle, Sent, UserId, World};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const BT_CFG_SIZE: usize = 480;
pub const BT_REC_SIZE: usize = 104;
pub const BT_VERSION: u8 = 7;
pub const BT_DEAD_SHARES: u64 = 1_000;
pub const IM_DEAD_SHARES: u64 = 1_000;
pub const BT_TAG: &[u8] = b"btrn";
pub const BT_PINS_TAG: &[u8] = b"btpn";
pub const IM_RECEIPT_SIZE: usize = 136;
pub const IM_POOL_SIZE: usize = 168;
pub const LAUNCHER_CFG_SIZE_V7: usize = 544;
pub const FEED_REGISTRY_SIZE: usize = 11_328;
pub const MARKET_RECORD_SIZE: usize = 272;
pub const ADAPTER_CFG_SIZE: usize = 312;

/// BufferTranche error codes (TS `BERR`).
pub mod berr {
    pub const PROG_MISMATCH: u32 = 1060;
    pub const PIN_MISMATCH: u32 = 1061;
    pub const BAD_PDA: u32 = 1062;
    pub const BAD_STAGING: u32 = 1063;
    pub const BAD_IM_RECEIPT: u32 = 1064;
    pub const BAD_POOL: u32 = 1065;
    pub const BAD_RECORD: u32 = 1066;
    pub const NOT_JUNIOR_OWNER: u32 = 1067;
    pub const BAD_PARAMS: u32 = 1068;
    pub const RATIO_BREACHED: u32 = 1069;
    pub const NOT_OWNER: u32 = 1070;
    pub const TIMER_ACTIVE: u32 = 1071;
    pub const EXIT_PENDING: u32 = 1072;
    pub const NOTHING_PENDING: u32 = 1073;
    pub const BELOW_MIN: u32 = 1074;
    pub const WIPED_OUT: u32 = 1075;
    pub const INSUFFICIENT: u32 = 1076;
    pub const DUST_EXIT: u32 = 1077;
    pub const BIRTH_MISMATCH: u32 = 1078;
    pub const MIN_SHARES_NOT_MET: u32 = 1079;
    pub const TICKET_EXPIRED: u32 = 1080;
    pub const DEFICIT_OPEN: u32 = 1081;
    pub const NOT_UPGRADE_AUTH: u32 = 1082;
    pub const BAD_PINS: u32 = 1083;
    pub const NOTICE_REQUIRED: u32 = 1084;
    pub const JUNIOR_BELOW_MIN: u32 = 1085;
    pub const RELEASE_WINDOW: u32 = 1086;
    pub const JUNIOR_LOCKED: u32 = 1088;
    pub const PRICE_GUARD: u32 = 1090;
}

const BIX_INIT: u8 = 0;
const BIX_DEPOSIT_SENIOR: u8 = 1;
const BIX_DEPOSIT_JUNIOR: u8 = 2;
const BIX_SYNC: u8 = 3;
const BIX_REQUEST_EXIT: u8 = 4;
const BIX_COMPLETE_EXIT: u8 = 5;
const BIX_CANCEL_EXIT: u8 = 6;
const BIX_JUNIOR_WITHDRAW: u8 = 7;
const BIX_JUNIOR_NOTICE: u8 = 8;
const BIX_CLOSE_RECEIPT: u8 = 10;
const BIX_INIT_PINS: u8 = 11;

fn w(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new(k, signer)
}
fn r(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new_readonly(k, signer)
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
fn pk_at(b: &[u8], o: usize) -> Address {
    Address::new_from_array(b[o..o + 32].try_into().unwrap())
}

pub fn derive_tranche_pda(prog: &Address, cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[BT_TAG, cfg.as_ref()], prog)
}
pub fn derive_pins_pda(prog: &Address) -> (Address, u8) {
    Address::find_program_address(&[BT_PINS_TAG], prog)
}
/// IM pool PDA ["buf_pool" | "ins_pool", market, cooldown u64 (, delay u64 when > 0)].
pub fn derive_ins_pool(im: &Address, market: &Address, cooldown: u64, delay: u64, kind: u8) -> (Address, u8) {
    let cd = cooldown.to_le_bytes();
    let dl = delay.to_le_bytes();
    let tag: &[u8] = if kind == 1 { b"buf_pool" } else { b"ins_pool" };
    if delay > 0 {
        Address::find_program_address(&[tag, market.as_ref(), &cd, &dl], im)
    } else {
        Address::find_program_address(&[tag, market.as_ref(), &cd], im)
    }
}
pub fn derive_oracle_auth(oa: &Address, adapter_cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"orac", adapter_cfg.as_ref()], oa)
}
pub fn derive_split_pda(lp: &Address, record: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"lspl", record.as_ref()], lp)
}

// ------------------------------------------------------------------------------------------------ tranche builders
#[derive(Clone, Copy, Debug)]
pub struct TrParams {
    pub senior_gain_bps: u64,
    pub junior_min_bps: u64,
    pub exit_delay: u64,
    pub exit_mode: u64,
    pub min_deposit: u64,
    pub exit_window: u64,
}
impl Default for TrParams {
    /// The e2e's PARAMS: gain 80%, cushion 20%, delay 40, window 10, min deposit 1 token.
    fn default() -> Self {
        Self { senior_gain_bps: 8000, junior_min_bps: 2000, exit_delay: 40, exit_mode: 0, min_deposit: 1_000_000, exit_window: 10 }
    }
}

/// The accounts every IM-touching op shares (TS `TrEnv`).
#[derive(Clone, Debug)]
pub struct TrEnv {
    pub prog: Address,
    pub cfg: Address,
    pub staging: Address,
    pub im_receipt: Address,
    pub pool: Address,
    pub dex: Address,
    pub market: Address,
    pub mint: Address,
    pub dex_vault: Address,
    pub im_prog: Address,
    pub perc_prog: Address,
}
fn trailer(e: &TrEnv, pda: Address, im_rec_signer: bool) -> Vec<AccountMeta> {
    vec![
        w(e.staging, false),
        r(pda, false),
        w(e.im_receipt, im_rec_signer),
        w(e.pool, false),
        w(e.dex, false),
        w(e.market, false),
        r(e.mint, false),
        w(e.dex_vault, false),
        r(TOKEN_PROGRAM_ID, false),
        r(e.im_prog, false),
        r(e.perc_prog, false),
    ]
}

pub fn ix_init_pins(prog: Address, authority: Address, perc: Address, im: Address, launcher: Address) -> Instruction {
    let (pda, bump) = derive_pins_pda(&prog);
    Instruction {
        program_id: prog,
        data: vec![BIX_INIT_PINS, bump],
        accounts: vec![w(pda, false), w(authority, true), r(prog, false), r(program_data_of(&prog), false), r(perc, false), r(im, false), r(launcher, false), r(SYSTEM_PROGRAM_ID, false)],
    }
}

pub struct InitTrancheArgs {
    pub prog: Address,
    pub cfg: Address,
    pub perc: Address,
    pub im: Address,
    pub pool: Address,
    pub market: Address,
    pub dex: Address,
    pub mint: Address,
    pub launcher: Address,
    pub record: Address,
    pub junior_owner: Address,
    pub staging: Address,
    pub im_receipt: Address,
    pub params: TrParams,
    /// (launcher cfg, oracle cfg, leg accounts)
    pub verify: (Address, Address, Vec<Address>),
}
pub fn ix_init_tranche(a: &InitTrancheArgs) -> Instruction {
    let (pda, bump) = derive_tranche_pda(&a.prog, &a.cfg);
    let mut d = vec![0u8; 56];
    d[0] = BIX_INIT;
    d[1] = bump;
    for (i, v) in [a.params.senior_gain_bps, a.params.junior_min_bps, a.params.exit_delay, a.params.exit_mode, a.params.min_deposit, a.params.exit_window].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    let mut keys = vec![
        w(a.cfg, true),
        r(a.perc, false),
        r(a.im, false),
        r(a.pool, false),
        r(a.market, false),
        r(a.dex, false),
        r(a.mint, false),
        r(a.launcher, false),
        r(a.record, false),
        r(a.junior_owner, true),
        w(a.staging, false),
        w(a.im_receipt, true),
        r(pda, false),
        r(TOKEN_PROGRAM_ID, false),
        r(derive_pins_pda(&a.prog).0, false),
        r(a.verify.0, false),
        r(a.verify.1, false),
    ];
    keys.extend(a.verify.2.iter().map(|l| r(*l, false)));
    Instruction { program_id: a.prog, data: d, accounts: keys }
}

pub fn ix_deposit_senior(e: &TrEnv, receipt: Address, fresh: bool, owner: Address, source_tok: Address, amount: u64, min_shares: u64, min_junior: u64, im_receipt_signer: bool) -> Instruction {
    let (pda, _) = derive_tranche_pda(&e.prog, &e.cfg);
    let mut d = vec![0u8; 25];
    d[0] = BIX_DEPOSIT_SENIOR;
    d[1..9].copy_from_slice(&amount.to_le_bytes());
    d[9..17].copy_from_slice(&min_shares.to_le_bytes());
    d[17..25].copy_from_slice(&min_junior.to_le_bytes());
    let mut keys = vec![w(e.cfg, false), w(receipt, fresh), r(owner, true), w(source_tok, false)];
    keys.extend(trailer(e, pda, im_receipt_signer));
    Instruction { program_id: e.prog, data: d, accounts: keys }
}
pub fn ix_deposit_junior(e: &TrEnv, owner: Address, source_tok: Address, amount: u64, im_receipt_signer: bool) -> Instruction {
    let (pda, _) = derive_tranche_pda(&e.prog, &e.cfg);
    let mut d = vec![0u8; 9];
    d[0] = BIX_DEPOSIT_JUNIOR;
    d[1..9].copy_from_slice(&amount.to_le_bytes());
    let mut keys = vec![w(e.cfg, false), r(owner, true), w(source_tok, false)];
    keys.extend(trailer(e, pda, im_receipt_signer));
    Instruction { program_id: e.prog, data: d, accounts: keys }
}
pub fn ix_sync(e: &TrEnv) -> Instruction {
    Instruction { program_id: e.prog, data: vec![BIX_SYNC], accounts: vec![w(e.cfg, false), r(e.im_receipt, false), r(e.pool, false), r(e.market, false)] }
}
pub fn ix_request_exit(e: &TrEnv, receipt: Address, owner: Address, shares: u64) -> Instruction {
    let mut d = vec![BIX_REQUEST_EXIT];
    d.extend_from_slice(&shares.to_le_bytes());
    Instruction {
        program_id: e.prog,
        data: d,
        accounts: vec![w(e.cfg, false), w(receipt, false), r(owner, true), r(e.im_receipt, false), r(e.pool, false), r(e.market, false)],
    }
}
pub fn ix_cancel_exit(prog: Address, cfg: Address, receipt: Address, owner: Address) -> Instruction {
    Instruction { program_id: prog, data: vec![BIX_CANCEL_EXIT], accounts: vec![r(cfg, false), w(receipt, false), r(owner, true)] }
}
pub fn ix_complete_exit(e: &TrEnv, receipt: Address, owner: Address, dest_tok: Address) -> Instruction {
    let (pda, _) = derive_tranche_pda(&e.prog, &e.cfg);
    let mut keys = vec![w(e.cfg, false), w(receipt, false), r(owner, true), w(dest_tok, false)];
    keys.extend(trailer(e, pda, false));
    Instruction { program_id: e.prog, data: vec![BIX_COMPLETE_EXIT], accounts: keys }
}
pub fn ix_junior_withdraw(e: &TrEnv, owner: Address, dest_tok: Address, amount: u64) -> Instruction {
    let (pda, _) = derive_tranche_pda(&e.prog, &e.cfg);
    let mut d = vec![BIX_JUNIOR_WITHDRAW];
    d.extend_from_slice(&amount.to_le_bytes());
    let mut keys = vec![w(e.cfg, false), r(owner, true), w(dest_tok, false)];
    keys.extend(trailer(e, pda, false));
    Instruction { program_id: e.prog, data: d, accounts: keys }
}
pub fn ix_junior_notice(prog: Address, cfg: Address, owner: Address, amount: u64) -> Instruction {
    let mut d = vec![BIX_JUNIOR_NOTICE];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: prog, data: d, accounts: vec![w(cfg, false), r(owner, true)] }
}
pub fn ix_close_receipt(prog: Address, receipt: Address, owner: Address) -> Instruction {
    Instruction { program_id: prog, data: vec![BIX_CLOSE_RECEIPT], accounts: vec![w(receipt, false), w(owner, true)] }
}

// ------------------------------------------------------------------------------------------------ parsers
#[derive(Clone, Debug)]
pub struct TrCfg {
    pub version: u8,
    pub juniors: Address,
    pub market: Address,
    pub pool: Address,
    pub staging: Address,
    pub im_receipt: Address,
    pub record: Address,
    pub senior_gain_bps: u64,
    pub junior_min_bps: u64,
    pub exit_delay: u64,
    pub exit_mode: u64,
    pub min_deposit: u64,
    pub sv: u64,
    pub claim: u64,
    pub jv: u64,
    pub senior_shares: u64,
    pub j_pending: u64,
    pub j_unlock: u64,
    pub last_sync: u64,
    pub exit_window: u64,
    pub jclaim: u64,
    pub j_req_slot: u64,
}
impl TrCfg {
    pub fn led(&self) -> Led {
        Led { sv: self.sv, claim: self.claim, jv: self.jv, jclaim: self.jclaim }
    }
}
pub fn parse_tr_cfg(b: &[u8]) -> Result<TrCfg, String> {
    if b.len() != BT_CFG_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x4643_5442 {
        return Err("not a TrancheCfg".into());
    }
    Ok(TrCfg {
        version: b[5],
        market: pk_at(b, 104),
        pool: pk_at(b, 72),
        juniors: pk_at(b, 200),
        record: pk_at(b, 264),
        staging: pk_at(b, 296),
        im_receipt: pk_at(b, 328),
        senior_gain_bps: u64_at(b, 360),
        junior_min_bps: u64_at(b, 368),
        exit_delay: u64_at(b, 376),
        exit_mode: u64_at(b, 384),
        min_deposit: u64_at(b, 392),
        sv: u64_at(b, 400),
        claim: u64_at(b, 408),
        jv: u64_at(b, 416),
        senior_shares: u64_at(b, 424),
        j_pending: u64_at(b, 432),
        j_unlock: u64_at(b, 440),
        last_sync: u64_at(b, 448),
        exit_window: u64_at(b, 456),
        jclaim: u64_at(b, 464),
        j_req_slot: u64_at(b, 472),
    })
}
#[derive(Clone, Debug)]
pub struct TrReceipt {
    pub cfg: Address,
    pub owner: Address,
    pub shares: u64,
    pub pending: u64,
    pub unlock: u64,
    pub cap_val: u64,
}
pub fn parse_tr_receipt(b: &[u8]) -> Result<TrReceipt, String> {
    if b.len() != BT_REC_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x5252_5442 {
        return Err("not a TrancheReceipt".into());
    }
    Ok(TrReceipt { cfg: pk_at(b, 8), owner: pk_at(b, 40), shares: u64_at(b, 72), pending: u64_at(b, 80), unlock: u64_at(b, 88), cap_val: u64_at(b, 96) })
}
/// IM pool: totalShares @16, marketId @160.
pub fn im_pool_total_shares(b: &[u8]) -> u64 {
    u64_at(b, 16)
}
/// IM receipt: magic "INSR" (0x52534e49), shares @8, owner @48.
pub fn im_receipt_shares(b: &[u8]) -> u64 {
    if u32::from_le_bytes(b[0..4].try_into().unwrap()) != 0x5253_4e49 {
        return 0;
    }
    u64_at(b, 8)
}

// ------------------------------------------------------------------------------------------------ the proven model
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Led {
    pub sv: u64,
    pub claim: u64,
    pub jv: u64,
    pub jclaim: u64,
}
fn sub0(a: u64, b: u64) -> u64 {
    a.saturating_sub(b)
}
pub fn has_real_senior(ss: u64) -> bool {
    ss > BT_DEAD_SHARES
}
/// `settle` v2 (BufferTranche.lean; TS `settle`).
pub fn settle(has_senior: bool, g_bps: u64, l: Led, v: u64) -> Led {
    if v < l.sv + l.jv {
        let loss = l.sv + l.jv - v;
        let dj = l.jv.min(loss);
        return Led { sv: l.sv - (loss - dj), claim: l.claim, jv: l.jv - dj, jclaim: l.jclaim };
    }
    let gain = v - (l.sv + l.jv);
    if !has_senior {
        let r2 = gain.min(sub0(l.jclaim, l.jv));
        return Led { sv: l.sv, claim: l.claim, jv: l.jv + gain, jclaim: l.jclaim + (gain - r2) };
    }
    let r1 = gain.min(sub0(l.claim, l.sv));
    let r2 = (gain - r1).min(sub0(l.jclaim, l.jv));
    let rem = gain - r1 - r2;
    let sg = ((rem as u128 * g_bps as u128) / 10_000) as u64;
    Led { sv: l.sv + r1 + sg, claim: l.claim + sg, jv: l.jv + r2 + (rem - sg), jclaim: l.jclaim + (rem - sg) }
}
pub fn senior_mint(ss: u64, sv: u64, credit: u64) -> u64 {
    ((credit as u128 * ss as u128) / sv as u128) as u64
}
pub fn senior_redeem(x: u64, ss: u64, sv: u64) -> u64 {
    ((x as u128 * sv as u128) / ss as u128) as u64
}
pub fn claim_out(x: u64, ss: u64, claim: u64) -> u64 {
    ((x as u128 * claim as u128) / ss as u128) as u64
}
/// v7 deposit price guard (mintGuardOk): shares minted are worth at most 1 bp less than the credit.
pub fn mint_guard_ok(credit: u64, ss: u64, sv: u64, m: u64) -> bool {
    credit as u128 * ss as u128 * 9999 <= m as u128 * sv as u128 * 10_000
}
/// `seniorExit` (senior_exit_capped): (out, sv', claim')
pub fn senior_exit(x: u64, ss: u64, sv: u64, claim: u64, cap: u64) -> (u64, u64, u64) {
    let out = senior_redeem(x, ss, sv).min(cap);
    let sv2 = sv - out;
    (out, sv2, sub0(claim, claim_out(x, ss, claim)).max(sv2))
}
/// Live NAV the program reads: floor(recShares * Market.buffer / pool.totalShares).
pub fn live_nav_of(rec_shares: u64, buffer: u64, tot_sh: u64) -> u64 {
    if tot_sh == 0 || rec_shares == 0 {
        0
    } else {
        ((rec_shares as u128 * buffer as u128) / tot_sh as u128) as u64
    }
}

// ------------------------------------------------------------------------------------------------ launcher / IM / adapter builders
pub const LAUNCHER_LP_LOCKUP_FLOOR: u64 = 150;
pub const LAUNCHER_LP_DRIP_DEFAULT: u64 = 9000;

#[allow(clippy::too_many_arguments)]
pub fn ix_init_launcher(lp: Address, cfg: Address, registry: Address, push_prog: Address, perc: Address, dex: Address, protocol_owner: Address, im: Address, oa: Address, pvp: Address, authority: Address, feed_owner: Address, protocol_bps: u64, buffer_bps: u64, lp_bps: u64, min_trade_fee_bps: u64, buf_cooldown: u64, buf_delay: u64) -> Instruction {
    let mut d = vec![0u8; 264];
    d[232..264].copy_from_slice(push_prog.as_ref());
    d[216..224].copy_from_slice(&LAUNCHER_LP_LOCKUP_FLOOR.to_le_bytes());
    d[224..232].copy_from_slice(&LAUNCHER_LP_DRIP_DEFAULT.to_le_bytes());
    d[176..184].copy_from_slice(&lp_bps.to_le_bytes());
    d[0] = 0;
    for (i, v) in [protocol_bps, buffer_bps, min_trade_fee_bps, buf_cooldown, buf_delay].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    d[48..80].copy_from_slice(feed_owner.as_ref());
    Instruction {
        program_id: lp,
        data: d,
        accounts: vec![w(cfg, true), r(perc, false), r(dex, false), r(protocol_owner, false), r(im, false), r(oa, false), r(pvp, false), r(lp, false), r(program_data_of(&lp), false), r(authority, true), w(registry, true)],
    }
}
pub fn ix_register_feed(lp: Address, cfg: Address, registry: Address, protocol_owner: Address, feed: Address, feed_type: u8, shard: u16, bump: u8) -> Instruction {
    let mut d = vec![0u8; 5];
    d[0] = 5;
    d[1] = feed_type;
    d[2..4].copy_from_slice(&shard.to_le_bytes());
    d[4] = bump;
    Instruction { program_id: lp, data: d, accounts: vec![r(cfg, false), w(registry, false), r(protocol_owner, true), r(feed, false)] }
}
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
}
#[allow(clippy::too_many_arguments)]
pub fn ix_launch_market(lp: Address, cfg: Address, record: Address, creator: Address, perc: Address, dex: Address, market: Address, mint: Address, oracle_auth: Address, split_pda: Address, bump: u8, buf_bump: u8, p: &LaunchParams, buffer_auth: Address, oracle_cfg: Address, oracle_bump: u8) -> Instruction {
    let mut d = vec![0u8; 184];
    d[0] = 1;
    d[1] = bump;
    d[2] = buf_bump;
    d[3] = 0; // oracle class 0 = OracleAdapter
    d[4] = oracle_bump;
    d[152..184].copy_from_slice(oracle_cfg.as_ref());
    for (i, v) in [p.init_price, p.im_bps, p.mm_bps, p.liq_fee_bps, p.trade_fee_bps, p.max_move_bps, p.max_oi, p.max_staleness, p.min_mm, 0u64].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    d[120..152].copy_from_slice(buffer_auth.as_ref());
    Instruction {
        program_id: lp,
        data: d,
        accounts: vec![w(cfg, false), w(record, true), r(creator, true), r(perc, false), w(dex, false), w(market, false), r(mint, false), r(oracle_auth, false), r(split_pda, false)],
    }
}
pub fn ix_activate(lp: Address, cfg: Address, record: Address, market: Address, adapter_cfg: Address, buf_pool: Address, registry: Address, feed: Address, idx: u8) -> Instruction {
    Instruction {
        program_id: lp,
        data: vec![3, idx, 0],
        accounts: vec![r(cfg, false), w(record, false), r(market, false), r(adapter_cfg, false), r(buf_pool, false), r(registry, false), r(feed, false)],
    }
}
/// IM op 0 InitPool, buffer pool (kind 1), cooldown 0, delay 0 (27 B).
pub fn ix_ins_init_pool(im: Address, payer: Address, market: Address, dex: Address, mint: Address, perc: Address, cooldown: u64, delay: u64) -> Instruction {
    let (pool, bump) = derive_ins_pool(&im, &market, cooldown, delay, 1);
    let mut d = vec![0u8; 27];
    d[0] = 0;
    d[1] = bump;
    d[2..10].copy_from_slice(&cooldown.to_le_bytes());
    d[10..18].copy_from_slice(&2_060_160u64.to_le_bytes());
    d[18..26].copy_from_slice(&delay.to_le_bytes());
    d[26] = 1;
    Instruction {
        program_id: im,
        data: d,
        accounts: vec![w(pool, false), w(payer, true), r(market, false), r(dex, false), r(mint, false), r(perc, false), r(SYSTEM_PROGRAM_ID, false)],
    }
}
/// IM op 1 Deposit into a buffer pool (a plain third-party depositor: used for the donation-inflation scenario).
#[allow(clippy::too_many_arguments)]
pub fn ix_ins_deposit(im: Address, pool: Address, receipt: Address, fresh: bool, owner: Address, dex: Address, market: Address, source_tok: Address, mint: Address, vault: Address, perc: Address, amount: u64) -> Instruction {
    let mut d = vec![1u8];
    d.extend_from_slice(&amount.to_le_bytes());
    d.extend_from_slice(&0u64.to_le_bytes()); // minShares
    Instruction {
        program_id: im,
        data: d,
        accounts: vec![w(pool, false), w(receipt, fresh), r(owner, true), w(dex, false), w(market, false), w(source_tok, false), r(mint, false), w(vault, false), r(TOKEN_PROGRAM_ID, false), r(perc, false)],
    }
}
#[allow(clippy::too_many_arguments)]
pub fn ix_adapter_init(oa: Address, cfg: Address, payer: Address, perc: Address, market: Address, feed: Address, feed_type: u8, max_feed_age: u64, max_conf_bps: u64, funding_bps: u64, feed_id: &[u8; 32]) -> Instruction {
    let (_, bump) = derive_oracle_auth(&oa, &cfg);
    let mut d = vec![0u8; 60];
    d[0] = 0;
    d[1] = bump;
    d[2] = feed_type;
    d[3] = 0;
    d[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    d[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    d[20..28].copy_from_slice(&funding_bps.to_le_bytes());
    d[28..60].copy_from_slice(feed_id);
    Instruction { program_id: oa, data: d, accounts: vec![w(cfg, true), r(payer, false), r(perc, false), r(market, false), r(feed, false)] }
}
pub fn ix_adapter_crank(oa: Address, cfg: Address, market: Address, feed: Address, perc: Address) -> Instruction {
    let (auth, _) = derive_oracle_auth(&oa, &cfg);
    Instruction { program_id: oa, data: vec![1], accounts: vec![w(cfg, false), w(market, false), r(feed, false), r(auth, false), r(perc, false)] }
}

// ------------------------------------------------------------------------------------------------ the stack
pub struct BtStack {
    pub lp: Address,
    pub im: Address,
    pub oa: Address,
    pub pvp: Address,
    pub bt: Address,
    pub lcfg: Address,
    pub protocol_owner: Address,
    pub registry: Address,
    pub record: Address,
    pub adapter_cfg: Address,
    pub push_prog: Address,
    pub pyth_owner: Address,
    pub feed: Address,
    pub feed_id: [u8; 32],
    pub oracle_auth: Address,
    pub split: Address,
    pub pool: Address,
    pub market: MarketId,
    pub creator: UserId,
    pub price_e6: u64,
    pub tr_cfg: Address,
    pub tr_pda: Address,
    pub staging: Address,
    pub im_receipt: Address,
    pub params: TrParams,
    tr_cfg_kp: Keypair,
    im_rec_kp: Keypair,
}

/// A Core market launched by the Launcher (bufferAuth = IM kind-1 pool) plus the tranche programs. `deploy` leaves the
/// tranche UNINITIALISED (InitPins done); call [`BtStack::init_tranche`].
impl BtStack {
    pub fn deploy(w_: &mut World) -> Self {
        Self::deploy_with(w_, true)
    }
    /// `pin` false leaves InitPins undone (for the upgrade-authority negative case; call [`BtStack::init_pins`] later).
    pub fn deploy_with(w_: &mut World, pin: bool) -> Self {
        let lp = w_.load("launcher");
        let im = w_.load("core_insurance_module");
        let oa = w_.load("core_oracle_adapter");
        let pvp = w_.load("core_percolator_vault");
        let bt = w_.load("buffer_tranche");
        let admin = w_.admin.insecure_clone();
        set_upgrade_authority(w_, &lp, &admin.pubkey());
        set_upgrade_authority(w_, &bt, &admin.pubkey());
        let creator = w_.user("creator", 10_000);
        let creator_kp = w_.users[creator.0].kp.insecure_clone();
        let (core, dex, mint) = (w_.core, w_.dex, w_.mint);

        // mock Pyth push feed (push-oracle PDA [shard 0, feed id], owned by a Pyth stand-in)
        let push_prog = Keypair::new().pubkey();
        let pyth_owner = Keypair::new().pubkey();
        let feed_id = [0x42u8; 32];
        let (feed, fbump) = derive_push_feed(&push_prog, 0, &feed_id);
        let price0 = 100 * POS_SCALE;
        write_pyth_feed(w_, &feed, &pyth_owner, &feed_id, price0, price0 * 4 / 10_000);

        // launcher
        let protocol_owner = Keypair::new();
        let lcfg_kp = Keypair::new();
        let reg_kp = Keypair::new();
        w_.alloc_at(lcfg_kp.pubkey(), &lp, LAUNCHER_CFG_SIZE_V7);
        w_.alloc_at(reg_kp.pubkey(), &lp, FEED_REGISTRY_SIZE);
        let ix = ix_init_launcher(lp, lcfg_kp.pubkey(), reg_kp.pubkey(), push_prog, core, dex, protocol_owner.pubkey(), im, oa, pvp, admin.pubkey(), pyth_owner, 2000, 1200, 0, 5, 0, 0);
        w_.send_as(&[ix], &[&lcfg_kp, &reg_kp, &admin]).unwrap_or_else(|e| panic!("InitLauncher: {e} {:?}", e.logs));
        let ix = ix_register_feed(lp, lcfg_kp.pubkey(), reg_kp.pubkey(), protocol_owner.pubkey(), feed, 1, 0, fbump);
        w_.send_as(&[ix], &[&protocol_owner]).unwrap_or_else(|e| panic!("RegisterFeed: {e} {:?}", e.logs));

        // launch
        let rec_kp = Keypair::new();
        let mkt = Keypair::new().pubkey();
        let adp_kp = Keypair::new();
        w_.alloc_at(rec_kp.pubkey(), &lp, MARKET_RECORD_SIZE);
        w_.alloc_at(mkt, &core, MKT_SIZE);
        w_.alloc_at(adp_kp.pubkey(), &oa, ADAPTER_CFG_SIZE);
        let (split, sbump) = derive_split_pda(&lp, &rec_kp.pubkey());
        let (pool, buf_bump) = derive_ins_pool(&im, &mkt, 0, 0, 1);
        let (oracle_auth, obump) = derive_oracle_auth(&oa, &adp_kp.pubkey());
        let lparams = LaunchParams { init_price: price0, im_bps: 1000, mm_bps: 500, liq_fee_bps: 50, trade_fee_bps: 10, max_move_bps: 50, max_oi: 10_000_000_000, max_staleness: 1500, min_mm: 1000 };
        let ix = ix_launch_market(lp, lcfg_kp.pubkey(), rec_kp.pubkey(), creator_kp.pubkey(), core, dex, mkt, mint, oracle_auth, split, sbump, buf_bump, &lparams, pool, adp_kp.pubkey(), obump);
        w_.send_as(&[ix], &[&rec_kp, &creator_kp]).unwrap_or_else(|e| panic!("LaunchMarket: {e} {:?}", e.logs));
        let payer = w_.payer.insecure_clone();
        let ix = ix_ins_init_pool(im, payer.pubkey(), mkt, dex, mint, core, 0, 0);
        w_.send_as(&[ix], &[]).unwrap_or_else(|e| panic!("IM InitPool: {e} {:?}", e.logs));
        let ix = ix_adapter_init(oa, adp_kp.pubkey(), payer.pubkey(), core, mkt, feed, 1, 60, 50, 0, &feed_id);
        w_.send_as(&[ix], &[&adp_kp]).unwrap_or_else(|e| panic!("adapter Init: {e} {:?}", e.logs));
        let ix = ix_activate(lp, lcfg_kp.pubkey(), rec_kp.pubkey(), mkt, adp_kp.pubkey(), pool, reg_kp.pubkey(), feed, 0);
        w_.send_as(&[ix], &[]).unwrap_or_else(|e| panic!("Activate: {e} {:?}", e.logs));

        // register the market with the World (oracle = the adapter PDA: prices move through `crank_to`)
        let mp = MarketParams {
            init_price: price0,
            im_bps: 1000,
            mm_bps: 500,
            liq_fee_bps: 50,
            trade_fee_bps: 10,
            max_move_bps: 50,
            max_oi: 10_000_000_000,
            max_staleness: 1500,
            min_mm: 1000,
            buffer_auth: Some(pool),
            ..MarketParams::default()
        };
        let id = w_.read_u64(&mkt, MKT_MARKET_ID);
        let market = MarketId(w_.markets.len());
        w_.markets.push(crate::world::Market { addr: mkt, id, oracle: Oracle::External(oracle_auth), params: mp });
        w_.note(format!("btranche stack: launcher {lp} IM {im} adapter {oa} tranche {bt} market {} id {id} pool {pool}", mkt));

        // pins (once per cluster, by the tranche program's upgrade authority)
        if pin {
            let ix = ix_init_pins(bt, admin.pubkey(), core, im, lp);
            w_.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitPins: {e} {:?}", e.logs));
        }

        // tranche accounts (cfg keypair signs InitTranche; staging = a token account owned by the tranche PDA)
        let tr_cfg_kp = Keypair::new();
        w_.alloc_at(tr_cfg_kp.pubkey(), &bt, BT_CFG_SIZE);
        let (tr_pda, _) = derive_tranche_pda(&bt, &tr_cfg_kp.pubkey());
        let staging = w_.token_account(&tr_pda, 0);
        let im_rec_kp = Keypair::new();
        w_.alloc_at(im_rec_kp.pubkey(), &im, IM_RECEIPT_SIZE);
        BtStack {
            lp,
            im,
            oa,
            pvp,
            bt,
            lcfg: lcfg_kp.pubkey(),
            protocol_owner: protocol_owner.pubkey(),
            registry: reg_kp.pubkey(),
            record: rec_kp.pubkey(),
            adapter_cfg: adp_kp.pubkey(),
            push_prog,
            pyth_owner,
            feed,
            feed_id,
            oracle_auth,
            split,
            pool,
            market,
            creator,
            price_e6: price0,
            tr_cfg: tr_cfg_kp.pubkey(),
            tr_pda,
            staging,
            im_receipt: im_rec_kp.pubkey(),
            params: TrParams::default(),
            tr_cfg_kp,
            im_rec_kp,
        }
    }

    /// InitPins signed by `signer` (the admin is the upgrade authority).
    pub fn init_pins(&self, w_: &mut World, signer: &Keypair) -> Result<Sent, Fail> {
        let ix = ix_init_pins(self.bt, signer.pubkey(), w_.core, self.im, self.lp);
        w_.send_as(&[ix], &[signer])
    }

    pub fn env(&self, w_: &World) -> TrEnv {
        TrEnv { prog: self.bt, cfg: self.tr_cfg, staging: self.staging, im_receipt: self.im_receipt, pool: self.pool, dex: w_.dex, market: w_.mkt(self.market), mint: w_.mint, dex_vault: w_.vault, im_prog: self.im, perc_prog: w_.core }
    }

    /// The Init instruction for this stack's cfg (override fields on the returned struct for negative cases).
    pub fn init_args(&self, w_: &World, params: TrParams) -> InitTrancheArgs {
        InitTrancheArgs {
            prog: self.bt,
            cfg: self.tr_cfg,
            perc: w_.core,
            im: self.im,
            pool: self.pool,
            market: w_.mkt(self.market),
            dex: w_.dex,
            mint: w_.mint,
            launcher: self.lp,
            record: self.record,
            junior_owner: w_.key(self.creator),
            staging: self.staging,
            im_receipt: self.im_receipt,
            params,
            verify: (self.lcfg, self.adapter_cfg, vec![self.feed]),
        }
    }

    pub fn init_tranche(&mut self, w_: &mut World, params: TrParams) -> Result<Sent, Fail> {
        self.params = params;
        let ix = ix_init_tranche(&self.init_args(w_, params));
        let creator = w_.users[self.creator.0].kp.insecure_clone();
        let (cfg_kp, rec_kp) = (self.tr_cfg_kp.insecure_clone(), self.im_rec_kp.insecure_clone());
        w_.send_as(&[ix], &[&cfg_kp, &rec_kp, &creator])
    }

    /// Send an arbitrary Init (negative cases): the cfg and IM-receipt keypairs of this stack sign, plus `junior_signer`.
    pub fn send_init(&self, w_: &mut World, args: &InitTrancheArgs, junior_signer: &Keypair) -> Result<Sent, Fail> {
        let ix = ix_init_tranche(args);
        let (cfg_kp, rec_kp) = (self.tr_cfg_kp.insecure_clone(), self.im_rec_kp.insecure_clone());
        w_.send_as(&[ix], &[&cfg_kp, &rec_kp, junior_signer])
    }

    /// Write the mock feed at `price_e6` (fresh publish time) and crank the adapter once, in a new slot. One clamp step.
    pub fn crank_once(&mut self, w_: &mut World, price_e6: u64) -> Result<Sent, Fail> {
        let s = w_.slot() + 1;
        w_.set_slot(s);
        self.price_e6 = price_e6;
        write_pyth_feed(w_, &self.feed, &self.pyth_owner, &self.feed_id, price_e6, price_e6 * 4 / 10_000);
        let ix = ix_adapter_crank(self.oa, self.adapter_cfg, w_.mkt(self.market), self.feed, w_.core);
        w_.send_as(&[ix], &[])
    }
    /// Crank until Core's mark equals `target` (clamp steps, one slot each). Panics when it does not converge.
    pub fn price_to(&mut self, w_: &mut World, target: u64) {
        let m = w_.mkt(self.market);
        for _ in 0..3000 {
            if w_.read_u64(&m, MKT_MARK_PRICE) == target {
                return;
            }
            self.crank_once(w_, target).unwrap_or_else(|e| panic!("adapter crank -> {target}: {e} {:?}", e.logs));
        }
        panic!("price_to {target}: mark stuck at {}", w_.read_u64(&m, MKT_MARK_PRICE));
    }

    pub fn cfg(&self, w_: &World) -> TrCfg {
        parse_tr_cfg(&w_.svm.get_account(&self.tr_cfg).expect("tranche cfg").data).expect("TrancheCfg")
    }
    pub fn receipt(&self, w_: &World, rec: &Address) -> TrReceipt {
        parse_tr_receipt(&w_.svm.get_account(rec).expect("tranche receipt").data).expect("TrancheReceipt")
    }
    pub fn pool_shares(&self, w_: &World) -> u64 {
        im_pool_total_shares(&w_.svm.get_account(&self.pool).expect("pool").data)
    }
    pub fn im_shares(&self, w_: &World) -> u64 {
        im_receipt_shares(&w_.svm.get_account(&self.im_receipt).expect("im receipt").data)
    }
    pub fn buffer(&self, w_: &World) -> u64 {
        w_.mkt_u64(self.market, MKT_BUFFER)
    }
    /// The live NAV the program reads (tranche IM shares x Market.buffer / pool shares).
    pub fn live_nav(&self, w_: &World) -> u64 {
        live_nav_of(self.im_shares(w_), self.buffer(w_), self.pool_shares(w_))
    }
    pub fn staging_balance(&self, w_: &World) -> u64 {
        w_.tok_balance(&self.staging)
    }

    /// Fresh program-owned 104 B tranche receipt (the keypair signs its first deposit).
    pub fn new_receipt(&self, w_: &mut World) -> Keypair {
        let kp = Keypair::new();
        w_.alloc_at(kp.pubkey(), &self.bt, BT_REC_SIZE);
        kp
    }

    // ---- ops (all signed by the named user) ----
    /// Creator junior deposit; the first one must carry the IM receipt as signer.
    pub fn deposit_junior(&self, w_: &mut World, who: UserId, amount: u64, first: bool) -> Result<Sent, Fail> {
        let e = self.env(w_);
        let u = &w_.users[who.0];
        let (owner, tok) = (u.kp.pubkey(), u.tok);
        let ix = ix_deposit_junior(&e, owner, tok, amount, first);
        let imk = self.im_rec_kp.insecure_clone();
        let kp = u.kp.insecure_clone();
        if first {
            w_.send_as(&[ix], &[&kp, &imk])
        } else {
            w_.send_as(&[ix], &[&kp])
        }
    }
    /// Senior deposit into `receipt` (fresh = it signs). `min_junior` 0 sets no minimum.
    pub fn deposit_senior(&self, w_: &mut World, who: UserId, receipt: &Keypair, fresh: bool, amount: u64, min_shares: u64, min_junior: u64) -> Result<Sent, Fail> {
        let e = self.env(w_);
        let u = &w_.users[who.0];
        let ix = ix_deposit_senior(&e, receipt.pubkey(), fresh, u.kp.pubkey(), u.tok, amount, min_shares, min_junior, false);
        let kp = u.kp.insecure_clone();
        if fresh {
            let rk = receipt.insecure_clone();
            w_.send_as(&[ix], &[&kp, &rk])
        } else {
            w_.send_as(&[ix], &[&kp])
        }
    }
    pub fn sync(&self, w_: &mut World) -> Result<Sent, Fail> {
        let ix = ix_sync(&self.env(w_));
        w_.send_as(&[ix], &[])
    }
    pub fn request_exit(&self, w_: &mut World, who: UserId, receipt: &Address, shares: u64) -> Result<Sent, Fail> {
        let e = self.env(w_);
        let ix = ix_request_exit(&e, *receipt, w_.key(who), shares);
        w_.send_users(&[ix], &[who])
    }
    pub fn complete_exit(&self, w_: &mut World, who: UserId, receipt: &Address) -> Result<Sent, Fail> {
        let e = self.env(w_);
        let ix = ix_complete_exit(&e, *receipt, w_.key(who), w_.users[who.0].tok);
        w_.send_users(&[ix], &[who])
    }
    pub fn cancel_exit(&self, w_: &mut World, who: UserId, receipt: &Address) -> Result<Sent, Fail> {
        let ix = ix_cancel_exit(self.bt, self.tr_cfg, *receipt, w_.key(who));
        w_.send_users(&[ix], &[who])
    }
    pub fn junior_withdraw(&self, w_: &mut World, who: UserId, amount: u64) -> Result<Sent, Fail> {
        let e = self.env(w_);
        let ix = ix_junior_withdraw(&e, w_.key(who), w_.users[who.0].tok, amount);
        w_.send_users(&[ix], &[who])
    }
    pub fn junior_notice(&self, w_: &mut World, who: UserId, amount: u64) -> Result<Sent, Fail> {
        let ix = ix_junior_notice(self.bt, self.tr_cfg, w_.key(who), amount);
        w_.send_users(&[ix], &[who])
    }
    /// A donation to the market buffer straight through Core op 24 (no IM shares are minted: the pool price rises).
    pub fn donate(&self, w_: &mut World, from: UserId, base_units: u64) -> Result<Sent, Fail> {
        let u = &w_.users[from.0];
        let ix = ix_pool(w_.core, 24, w_.dex, w_.mkt(self.market), u.kp.pubkey(), u.tok, w_.mint, w_.vault, base_units);
        w_.send_users(&[ix], &[from])
    }
}

/// What CompleteExit must do for `receipt` right now (BufferTranche `settle` to the live NAV, then `seniorExit` capped by the
/// ticket's value snapshot; IM pays whole pool shares: floor(floor(out*T/B)*B/T)). Mirrors the e2e's X6/X7 rows.
#[derive(Clone, Copy, Debug)]
pub struct ExitModel {
    /// the ledger after the program's own settle to the live NAV, before the exit
    pub settled: Led,
    /// value redeemed from the tranche books
    pub out: u64,
    /// atoms IM pays to the exiter
    pub im_pay: u64,
    /// ledger after `seniorExit` (before the final settle to the post-exit NAV)
    pub after: Led,
}
impl BtStack {
    pub fn exit_model(&self, w_: &World, receipt: &Address) -> ExitModel {
        let c = self.cfg(w_);
        let rc = self.receipt(w_, receipt);
        let v = self.live_nav(w_);
        let settled = settle(has_real_senior(c.senior_shares), c.senior_gain_bps, c.led(), v);
        let (out, sv2, cl2) = senior_exit(rc.pending, c.senior_shares, settled.sv, settled.claim, rc.cap_val);
        let (t, b) = (self.pool_shares(w_), self.buffer(w_));
        let ims = ((out as u128 * t as u128) / b as u128) as u64;
        let im_pay = ((ims as u128 * b as u128) / t as u128) as u64;
        ExitModel { settled, out, im_pay, after: Led { sv: sv2, claim: cl2, jv: settled.jv, jclaim: settled.jclaim } }
    }
    /// The credit the program measures for a senior/junior deposit of `amount` into the IM pool: the NAV delta of the tranche's
    /// IM receipt (IM mints floor(amount*T/B) shares; the tranche's value is floor(shares*B/T)).
    pub fn credit_model(&self, w_: &World, amount: u64) -> u64 {
        let (t, b, s) = (self.pool_shares(w_) as u128, self.buffer(w_) as u128, self.im_shares(w_) as u128);
        let ims = amount as u128 * t / b;
        let (t2, b2) = (t + ims, b + amount as u128);
        ((s + ims) * b2 / t2 - s * b / t) as u64
    }
}

#[allow(dead_code)]
const _UNUSED: Address = BPF_UPGRADEABLE;
