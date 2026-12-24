//! RiskController (RC) driver: v8c (`risk_controller_v8c`, 54f02ed6) and option B (`risk_controller_optb`, 8fdb0a23, PR #31).
//!
//! Wire format follows `companions/client/risk.ts` (v8c) and the option-B copy of it in `lanes/rc-option-b`
//! (adds error 1036 `recordsOpen` and `lp_withdraw_locked`; the cfg layout, 552 B version 6, and every instruction are the
//! same). Init order follows `e2e/v8/rc-optb-e2e.ts` `mkRelayMarket` / `mkRc` / `mkBook`:
//! cfg + LP portfolio, `InitRisk`, two receiver portfolios, `InitReceiver` x2, 5 USDC into each receiver, LP deposit.
//! Nothing here is trusted: the program decides, a wrong byte makes a transaction revert.
//!
//! Difference to the brief: the TS e2e creates the Core market with `rewardRecipient` = the InitRisk payer (RErr.notAuthority
//! 1039 otherwise) and NO insurance / buffer authority, so `RiskStack::deploy` does the same (`MarketParams.insurance_auth`
//! and `buffer_auth` are left as the caller sets them in `RiskParams.market`).
use crate::core::*;
use crate::world::*;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

// ---- layout -------------------------------------------------------------------------------------------------------
pub const RC_CFG_SIZE: usize = 552;
pub const RC_CFG_VERSION: u8 = 6;
pub const RC_CFG_MAGIC: u32 = 0x4352_4c50;
pub const REC_SIZE: usize = 80;
pub const REC_MAGIC: u32 = 0x5452_4c50;
/// Rent of an 80 B record account (`REC_RENT` in risk.ts); no instruction reclaims it.
pub const REC_RENT: u64 = 1_447_680;
pub const PAD_MIN: u64 = 2000;
pub const PAD_MAX: u64 = 5000;
pub const PAD_DEFAULT: u64 = 2000;
pub const RX_ATOMS: u64 = 4;
/// `u64::MAX`: the qty of a reduce-only close-all (`MAXQ` in risk-exit.ts).
pub const MAXQ: u64 = u64::MAX;

/// Offsets inside the 552 B RiskCfg (`parseRiskCfg`).
pub mod cfg {
    pub const BUMP: usize = 4;
    pub const VENUE_MODE: usize = 5;
    pub const ATT_MAX_TIER: usize = 6;
    pub const VERSION: usize = 7;
    pub const PERCOLATOR: usize = 8;
    pub const DEX: usize = 40;
    pub const MARKET: usize = 72;
    pub const LP_PORTFOLIO: usize = 104;
    pub const RISK_AUTH: usize = 136;
    pub const LP_AUTH: usize = 168;
    pub const RISK_KEY: usize = 200;
    pub const MARKET_ID: usize = 232;
    pub const SPREAD_BPS: usize = 264;
    pub const RC_LONG: usize = 440;
    pub const RC_SHORT: usize = 448;
    pub const RX_LONG: usize = 464;
    pub const PAD_BPS: usize = 496;
    pub const RX_SHORT: usize = 504;
    pub const RX_HELD_L: usize = 536;
    pub const RX_HELD_S: usize = 544;
}

/// RC error codes (`RERR` in risk.ts). `RECORDS_OPEN` exists on option B only.
pub mod rerr {
    pub const PROG_MISMATCH: u32 = 1020;
    pub const BIND_MISMATCH: u32 = 1021;
    pub const BAD_PDA: u32 = 1022;
    pub const BAD_PARAMS: u32 = 1023;
    pub const CAPACITY_FULL: u32 = 1024;
    pub const LEVERAGE: u32 = 1025;
    pub const TOO_YOUNG: u32 = 1026;
    pub const LIMIT_PRICE: u32 = 1027;
    pub const UNAUTHORIZED: u32 = 1028;
    pub const OI_LOCK: u32 = 1029;
    pub const BIRTH_MISMATCH: u32 = 1030;
    pub const LP_CAPACITY: u32 = 1031;
    pub const REC_MISMATCH: u32 = 1032;
    pub const RX_MISMATCH: u32 = 1033;
    pub const LP_LOCK: u32 = 1035;
    /// option B (v8h): LpWithdraw src 0 / SetDials sigma lowering while holder records are open on an ACTIVE market
    pub const RECORDS_OPEN: u32 = 1036;
    pub const RX_IM: u32 = 1037;
    pub const SPLIT_FIRST: u32 = 1038;
    pub const NOT_AUTHORITY: u32 = 1039;
}

/// Which RC build a stack runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    V8c,
    OptB,
}
impl Variant {
    pub fn from_elf(elf: &str) -> Variant {
        match elf {
            "risk_controller_v8c" => Variant::V8c,
            "risk_controller_optb" => Variant::OptB,
            other => panic!("unknown RC ELF name {other} (want risk_controller_v8c or risk_controller_optb)"),
        }
    }
}

pub const COMPUTE_BUDGET_ID: Address = Address::from_str_const("ComputeBudget111111111111111111111111111111");
/// `ComputeBudgetProgram.setComputeUnitLimit` (the e2e sends every RC transaction with 1,400,000).
pub fn cu_limit(units: u32) -> Instruction {
    let mut d = vec![2u8];
    d.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET_ID, accounts: vec![], data: d }
}

fn wr(a: Address, signer: bool) -> AccountMeta {
    AccountMeta::new(a, signer)
}
fn ro(a: Address, signer: bool) -> AccountMeta {
    if signer {
        AccountMeta::new_readonly(a, true)
    } else {
        AccountMeta::new_readonly(a, false)
    }
}
fn put_u64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}
fn get_u64(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
fn get_addr(b: &[u8], o: usize) -> Address {
    let a: [u8; 32] = b[o..o + 32].try_into().unwrap();
    Address::new_from_array(a)
}

/// `deriveRcPda`: ["plrc", cfg] under the RC program.
pub fn derive_rc_pda(prog: &Address, cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"plrc", cfg.as_ref()], prog)
}
/// `deriveTakerRec`: ["plrt", cfg, takerPortfolio] under the RC program.
pub fn derive_taker_rec(prog: &Address, cfg: &Address, taker_pfl: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"plrt", cfg.as_ref(), taker_pfl.as_ref()], prog)
}

// ---- dials --------------------------------------------------------------------------------------------------------
/// Numeric part of `Dials` (risk.ts). The three keys (riskAuth, lpAuth, riskKey) belong to the stack.
#[derive(Clone, Debug)]
pub struct Dials {
    pub lambda_bps: u64,
    pub kink_bps: u64,
    pub util_max_bps: u64,
    pub spread_bps: u64,
    pub l_launch: u64,
    pub thr: [u64; 3],
    pub lev: [u64; 3],
    pub epoch_slots: u64,
    pub min_age_slots: u64,
    pub report_ttl: u64,
    pub n_floor_atoms: u64,
    pub venue_mode: u8,
    pub att_max_tier: u8,
    /// sigma of the LP lock (bps, PAD_MIN..=PAD_MAX); 0 = PAD_DEFAULT
    pub pad_bps: u64,
}

impl Default for Dials {
    /// The `S` ("standard") variant of rc-optb-e2e.ts: lambda 30000, lLaunch 300, lev 300/320/333, spread 20, kink 5000,
    /// util max 200, thresholds 1e9/1e10/1e11, epoch 9000, nFloor 200,000,000.
    fn default() -> Self {
        Dials {
            lambda_bps: 30_000,
            kink_bps: 5_000,
            util_max_bps: 200,
            spread_bps: 20,
            l_launch: 300,
            thr: [1_000_000_000, 10_000_000_000, 100_000_000_000],
            lev: [300, 320, 333],
            epoch_slots: 9_000,
            min_age_slots: 0,
            report_ttl: 216_000,
            n_floor_atoms: 200_000_000,
            venue_mode: 0,
            att_max_tier: 1,
            pad_bps: 0,
        }
    }
}

/// Everything `RiskStack::deploy` needs besides the ELF name.
#[derive(Clone, Debug)]
pub struct RiskParams {
    /// Core market parameters; `reward_recipient` is forced to the world payer (the InitRisk authority).
    pub market: MarketParams,
    pub dials: Dials,
    /// LP principal deposited at deploy (whole USDC; 0 = deposit later with `lp_deposit`)
    pub lp_usdc: u64,
    /// each receiver's seed (whole USDC; the e2e uses 5; an unfunded receiver refuses opens with 1037)
    pub rx_usdc: u64,
}
impl Default for RiskParams {
    /// Market `S` of rc-optb-e2e.ts: im 3000 / mm 1500, liq fee 50, trade fee 10, maxMove 150, maxOi 10,000 units,
    /// maxStaleness 9000, minMm 1 USDC, initial price $100; LP 20,000 USDC, receivers 5 USDC.
    fn default() -> Self {
        let market = MarketParams {
            init_price: 100 * POS_SCALE,
            im_bps: 3000,
            mm_bps: 1500,
            liq_fee_bps: 50,
            trade_fee_bps: 10,
            max_move_bps: 150,
            max_oi: 10_000 * POS_SCALE,
            exit_window: 100,
            max_staleness: 9_000,
            min_mm: 1_000_000,
            ..MarketParams::default()
        };
        RiskParams { market, dials: Dials::default(), lp_usdc: 20_000, rx_usdc: 5 }
    }
}

// ---- instruction builders ------------------------------------------------------------------------------------------
/// Accounts every RC instruction on a book shares.
#[derive(Clone, Copy, Debug)]
pub struct Book {
    pub prog: Address,
    pub cfg: Address,
    pub core: Address,
    pub dex: Address,
    pub market: Address,
    pub lp: Address,
    pub rx_long: Address,
    pub rx_short: Address,
    pub pda: Address,
}

/// Mirrors `initRisk` (risk.ts): op 0, data 232 B. Accounts `[cfg(W,S), payer(S), percolator, dex(W), market, lpPortfolio(W), rcPda]`.
#[allow(clippy::too_many_arguments)]
pub fn ix_init_risk(prog: Address, cfg: Address, payer: Address, core: Address, dex: Address, market: Address, lp: Address, pda: Address, bump: u8, d: &Dials, risk_auth: Address, lp_auth: Address, risk_key: Address) -> Instruction {
    let mut x = vec![0u8; 232];
    x[0] = 0;
    x[1] = bump;
    x[2] = d.venue_mode;
    x[3] = d.att_max_tier;
    put_u64(&mut x, 8, d.lambda_bps);
    put_u64(&mut x, 16, d.kink_bps);
    put_u64(&mut x, 24, d.util_max_bps);
    put_u64(&mut x, 32, d.spread_bps);
    put_u64(&mut x, 40, d.l_launch);
    for i in 0..3 {
        put_u64(&mut x, 48 + 8 * i, d.thr[i]);
        put_u64(&mut x, 72 + 8 * i, d.lev[i]);
    }
    put_u64(&mut x, 96, d.epoch_slots);
    put_u64(&mut x, 104, d.min_age_slots);
    put_u64(&mut x, 112, d.report_ttl);
    put_u64(&mut x, 120, d.n_floor_atoms);
    x[128..160].copy_from_slice(risk_auth.as_ref());
    x[160..192].copy_from_slice(lp_auth.as_ref());
    x[192..224].copy_from_slice(risk_key.as_ref());
    put_u64(&mut x, 224, d.pad_bps);
    Instruction {
        program_id: prog,
        accounts: vec![wr(cfg, true), ro(payer, true), ro(core, false), wr(dex, false), ro(market, false), wr(lp, false), ro(pda, false)],
        data: x,
    }
}

/// Mirrors `initRx` (risk.ts): op 12, data `[12, side]` (1 RX_L / 2 RX_S). Accounts `[cfg(W), percolator, dex(W), rx(W), rcPda]`.
pub fn ix_init_rx(b: &Book, rx: Address, long: bool) -> Instruction {
    Instruction {
        program_id: b.prog,
        accounts: vec![wr(b.cfg, false), ro(b.core, false), wr(b.dex, false), wr(rx, false), ro(b.pda, false)],
        data: vec![12, if long { 1 } else { 2 }],
    }
}

/// Mirrors `trade` (risk.ts): op 1, data 24 B `[1, takerBuys, 0, flags, pad4, qty @8, limitPx @16]`; flags bit 0 = reduce-only.
/// Accounts `[cfg(W), percolator, dex(W), market(W), lp(W), rxL(W), rxS(W), rcPda, takerPfl(W), takerOwner(S,W), takerRec(W), system, +markets(W)]`.
#[allow(clippy::too_many_arguments)]
pub fn ix_trade_rc(b: &Book, taker_pfl: Address, taker_owner: Address, taker_buys: bool, qty: u64, limit_px: u64, reduce_only: bool, other_markets: &[Address]) -> Instruction {
    let mut d = vec![0u8; 24];
    d[0] = 1;
    d[1] = taker_buys as u8;
    d[3] = reduce_only as u8;
    put_u64(&mut d, 8, qty);
    put_u64(&mut d, 16, limit_px);
    let rec = derive_taker_rec(&b.prog, &b.cfg, &taker_pfl).0;
    let mut a = vec![
        wr(b.cfg, false),
        ro(b.core, false),
        wr(b.dex, false),
        wr(b.market, false),
        wr(b.lp, false),
        wr(b.rx_long, false),
        wr(b.rx_short, false),
        ro(b.pda, false),
        wr(taker_pfl, false),
        wr(taker_owner, true),
        wr(rec, false),
        ro(SYSTEM_PROGRAM_ID, false),
    ];
    a.extend(other_markets.iter().map(|m| wr(*m, false)));
    Instruction { program_id: b.prog, accounts: a, data: d }
}

/// Mirrors `split` (risk.ts): op 13, data `[13]`. Accounts `[cfg(W), percolator, dex(W), market(W), lp, rxL(W), rxS(W), rcPda,
/// holderPfl(W), holderOwner(S), holderRec(W), (holderTok(W), mint, vault(W), tokenProgram)?]`; the 4 token accounts let the RC
/// deposit the receiver's top-up from the holder's tokens (`top_up = Some((holder_tok, mint, vault))`).
pub fn ix_split(b: &Book, holder_pfl: Address, holder_owner: Address, top_up: Option<(Address, Address, Address)>) -> Instruction {
    let rec = derive_taker_rec(&b.prog, &b.cfg, &holder_pfl).0;
    let mut a = vec![
        wr(b.cfg, false),
        ro(b.core, false),
        wr(b.dex, false),
        wr(b.market, false),
        wr(b.lp, false),
        wr(b.rx_long, false),
        wr(b.rx_short, false),
        ro(b.pda, false),
        wr(holder_pfl, false),
        ro(holder_owner, true),
        wr(rec, false),
    ];
    if let Some((tok, mint, vault)) = top_up {
        a.push(wr(tok, false));
        a.push(ro(mint, false));
        a.push(wr(vault, false));
        a.push(ro(TOKEN_PROGRAM_ID, false));
    }
    Instruction { program_id: b.prog, accounts: a, data: vec![13] }
}

/// Mirrors `drain` (risk.ts): op 14, data `[14, side]`, permissionless. Accounts `[cfg, percolator, dex(W), market(W), lp(W), rxL(W), rxS(W), rcPda]`.
pub fn ix_drain(b: &Book, long: bool) -> Instruction {
    Instruction {
        program_id: b.prog,
        accounts: vec![ro(b.cfg, false), ro(b.core, false), wr(b.dex, false), wr(b.market, false), wr(b.lp, false), wr(b.rx_long, false), wr(b.rx_short, false), ro(b.pda, false)],
        data: vec![14, if long { 1 } else { 2 }],
    }
}

/// Mirrors `syncRec` (risk.ts): op 6, permissionless: clamp the record of `taker_pfl` to its live position.
/// Accounts `[cfg(W), rec(W), takerPfl, market]`.
pub fn ix_sync_rec(b: &Book, taker_pfl: Address) -> Instruction {
    let rec = derive_taker_rec(&b.prog, &b.cfg, &taker_pfl).0;
    Instruction { program_id: b.prog, accounts: vec![wr(b.cfg, false), wr(rec, false), ro(taker_pfl, false), ro(b.market, false)], data: vec![6] }
}

/// Mirrors `initRec` (risk.ts): op 7, creates the record of `taker_pfl` ahead of the first fill. Accounts `[cfg, payer(S,W), takerPfl, rec(W), system]`.
pub fn ix_init_rec(b: &Book, payer: Address, taker_pfl: Address) -> Instruction {
    let rec = derive_taker_rec(&b.prog, &b.cfg, &taker_pfl).0;
    Instruction { program_id: b.prog, accounts: vec![ro(b.cfg, false), wr(payer, true), ro(taker_pfl, false), wr(rec, false), ro(SYSTEM_PROGRAM_ID, false)], data: vec![7] }
}

/// Mirrors `crank` (risk.ts): op 2. Accounts `[cfg(W), market, lp]`.
pub fn ix_crank(b: &Book) -> Instruction {
    Instruction { program_id: b.prog, accounts: vec![wr(b.cfg, false), ro(b.market, false), ro(b.lp, false)], data: vec![2] }
}

/// Mirrors `report` (risk.ts): op 3, riskKey signs. Accounts `[cfg(W), riskKey(S)]`.
pub fn ix_report(b: &Book, risk_key: Address, l_cap_x100: u64, n_mult_bps: u64, attested_depth: u64) -> Instruction {
    let mut d = vec![0u8; 32];
    d[0] = 3;
    put_u64(&mut d, 8, l_cap_x100);
    put_u64(&mut d, 16, n_mult_bps);
    put_u64(&mut d, 24, attested_depth);
    Instruction { program_id: b.prog, accounts: vec![wr(b.cfg, false), ro(risk_key, true)], data: d }
}

/// Mirrors `setDials` (risk.ts): op 4, riskAuth signs. Data 80 B (88 B with `pad_bps`); a sigma raise passes `lock = true` to add
/// `[lp, rxL, rxS]` read-only. Accounts `[cfg(W), riskAuth(S), market, (lp, rxL, rxS)?]`.
pub fn ix_set_dials(b: &Book, risk_auth: Address, d: &Dials, pad_bps: Option<u64>, lock: bool) -> Instruction {
    let mut x = vec![0u8; if pad_bps.is_some() { 88 } else { 80 }];
    x[0] = 4;
    if let Some(p) = pad_bps {
        put_u64(&mut x, 80, p);
    }
    put_u64(&mut x, 8, d.lambda_bps);
    put_u64(&mut x, 16, d.kink_bps);
    put_u64(&mut x, 24, d.util_max_bps);
    for i in 0..3 {
        put_u64(&mut x, 32 + 8 * i, d.thr[i]);
        put_u64(&mut x, 56 + 8 * i, d.lev[i]);
    }
    let mut a = vec![wr(b.cfg, false), ro(risk_auth, true), ro(b.market, false)];
    if lock {
        a.extend([ro(b.lp, false), ro(b.rx_long, false), ro(b.rx_short, false)]);
    }
    Instruction { program_id: b.prog, accounts: a, data: x }
}

/// Mirrors `lpWithdraw` (risk.ts): op 5, data `[5, src, pad, amount @8]` (src 0 LP / 1 RX_L / 2 RX_S), the lpAuth signs.
/// Accounts `[cfg, percolator, dex(W), lp(W), rcPda, lpAuth(S), destTok(W), mint, vault(W), tokenProgram, market, rxL(W), rxS(W)]`.
/// This is the bare instruction; the client (and `RiskStack::lp_withdraw`) puts Core RefreshLeg of every held leg before it.
#[allow(clippy::too_many_arguments)]
pub fn ix_lp_withdraw(b: &Book, lp_auth: Address, dest_tok: Address, mint: Address, vault: Address, amount: u64, src: u8) -> Instruction {
    let mut d = vec![0u8; 16];
    d[0] = 5;
    d[1] = src;
    put_u64(&mut d, 8, amount);
    Instruction {
        program_id: b.prog,
        accounts: vec![
            ro(b.cfg, false),
            ro(b.core, false),
            wr(b.dex, false),
            wr(b.lp, false),
            ro(b.pda, false),
            ro(lp_auth, true),
            wr(dest_tok, false),
            ro(mint, false),
            wr(vault, false),
            ro(TOKEN_PROGRAM_ID, false),
            ro(b.market, false),
            wr(b.rx_long, false),
            wr(b.rx_short, false),
        ],
        data: d,
    }
}

// ---- parsers ------------------------------------------------------------------------------------------------------
/// `parseRiskCfg` (risk.ts), 552 B version 6 only.
#[derive(Clone, Debug)]
pub struct RiskCfg {
    pub bump: u8,
    pub venue_mode: u8,
    pub att_max_tier: u8,
    pub version: u8,
    pub percolator: Address,
    pub dex: Address,
    pub market: Address,
    pub lp_portfolio: Address,
    pub risk_auth: Address,
    pub lp_auth: Address,
    pub risk_key: Address,
    pub market_id: u64,
    pub lambda_bps: u64,
    pub kink_bps: u64,
    pub util_max_bps: u64,
    pub spread_bps: u64,
    pub l_launch: u64,
    pub epoch_slots: u64,
    pub min_age_slots: u64,
    pub n_floor_atoms: u64,
    pub rc_long: u64,
    pub rc_short: u64,
    pub rx_long: Address,
    pub rx_short: Address,
    pub pad_bps: u64,
    pub rx_held_l: u64,
    pub rx_held_s: u64,
}
pub fn parse_risk_cfg(b: &[u8]) -> Result<RiskCfg, String> {
    if b.len() != RC_CFG_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != RC_CFG_MAGIC {
        return Err(format!("not a RiskCfg ({} B)", b.len()));
    }
    Ok(RiskCfg {
        bump: b[cfg::BUMP],
        venue_mode: b[cfg::VENUE_MODE],
        att_max_tier: b[cfg::ATT_MAX_TIER],
        version: b[cfg::VERSION],
        percolator: get_addr(b, cfg::PERCOLATOR),
        dex: get_addr(b, cfg::DEX),
        market: get_addr(b, cfg::MARKET),
        lp_portfolio: get_addr(b, cfg::LP_PORTFOLIO),
        risk_auth: get_addr(b, cfg::RISK_AUTH),
        lp_auth: get_addr(b, cfg::LP_AUTH),
        risk_key: get_addr(b, cfg::RISK_KEY),
        market_id: get_u64(b, cfg::MARKET_ID),
        lambda_bps: get_u64(b, 240),
        kink_bps: get_u64(b, 248),
        util_max_bps: get_u64(b, 256),
        spread_bps: get_u64(b, cfg::SPREAD_BPS),
        l_launch: get_u64(b, 272),
        epoch_slots: get_u64(b, 336),
        min_age_slots: get_u64(b, 344),
        n_floor_atoms: get_u64(b, 432),
        rc_long: get_u64(b, cfg::RC_LONG),
        rc_short: get_u64(b, cfg::RC_SHORT),
        rx_long: get_addr(b, cfg::RX_LONG),
        rx_short: get_addr(b, cfg::RX_SHORT),
        pad_bps: get_u64(b, cfg::PAD_BPS),
        rx_held_l: get_u64(b, cfg::RX_HELD_L),
        rx_held_s: get_u64(b, cfg::RX_HELD_S),
    })
}

/// `parseTakerRec` (risk.ts). `mag` is in Core raw-basis units on version 2 records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TakerRec {
    pub bump: u8,
    pub is_long: bool,
    pub version: u8,
    pub mag: u64,
    pub cfg: Address,
    pub portfolio: Address,
}
pub fn parse_taker_rec(b: &[u8]) -> Result<TakerRec, String> {
    if b.len() != REC_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != REC_MAGIC {
        return Err(format!("not a TakerRec ({} B)", b.len()));
    }
    Ok(TakerRec { bump: b[4], is_long: b[5] == 1, version: b[6], mag: get_u64(b, 8), cfg: get_addr(b, 16), portfolio: get_addr(b, 48) })
}

/// `lpWithdrawLocked` of the option-B risk.ts: LpWithdraw src 0 and a sigma lowering are refused (1036) while the cfg has an open
/// record (rcLong + rcShort > 0) and the Core market status is ACTIVE (0).
pub fn lp_withdraw_locked(cfg_data: &[u8], mkt_status: u8) -> bool {
    (get_u64(cfg_data, cfg::RC_LONG) != 0 || get_u64(cfg_data, cfg::RC_SHORT) != 0) && mkt_status == STATUS_ACTIVE
}

// ---- Core leg reads and the exit-case model ------------------------------------------------------------------------
/// (side, raw basis) of the active leg of `pfl` on market id `mid`, None when flat / no such leg (`legIn` in risk-exit.ts).
pub fn leg_in(w: &World, pfl: &Address, mid: u64) -> Option<(u8, u64)> {
    for i in 0..MAX_LEGS {
        let base = LEG_HEADER + i * LEG_STRIDE;
        if w.read_u8(pfl, base + LEG_ACTIVE) != 0 && w.read_u64(pfl, base + LEG_MARKET_ID) == mid {
            let raw = w.read_u64(pfl, base + LEG_RAW_BASIS);
            let side = w.read_u8(pfl, base + LEG_SIDE);
            if raw > 0 && side != 0 {
                return Some((side, raw));
            }
        }
    }
    None
}

/// Core `legCloseCapU64` (`simCap` in risk-plan.ts).
pub fn close_cap(raw_b: u64, oi: u64, raw: u64) -> u64 {
    if raw == 0 || oi == 0 || raw_b == 0 {
        return 0;
    }
    if oi == raw {
        return raw_b.min(oi);
    }
    (((raw_b as u128 * oi as u128) / raw as u128) as u64).min(oi)
}
/// Lean `exitCase` (`exitCase` in risk-plan.ts): 0 hand-off into a flat / same-side LP, 1 LP opposite leg is Core dust, 3 mode 1 of q,
/// 4 mode 4 of c + q2, 5 |q - c| = 1 (Split first).
pub fn exit_case(lp_opposite: bool, q: u64, c: u64) -> u8 {
    if !lp_opposite {
        0
    } else if c == 0 {
        1
    } else if c == q || c >= q + 2 {
        3
    } else if c + 2 <= q {
        4
    } else {
        5
    }
}
/// Lean `splitJ`: q - c + 2 when c >= 4, else q.
pub fn split_j(q: u64, c: u64) -> u64 {
    if c >= 4 {
        q + 2 - c
    } else {
        q
    }
}

/// What `closeAllPlan` computes of the sizes (without the mode-1 simulation that only decides the sent qty): exit case 9 = no
/// leg or Core dust, else `exit_case`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitPlan {
    pub ec: u8,
    pub q: u64,
    pub c: u64,
    pub j: u64,
    pub holder_long: bool,
}

/// Steps of one exit transaction (the instructions `buildExit` in risk-exit.ts returns, minus the simulation of mode 1).
#[derive(Clone, Debug)]
pub struct ExitSteps {
    pub ixs: Vec<Instruction>,
    pub desc: Vec<String>,
    pub plan: Option<ExitPlan>,
}

// ---- the stack ----------------------------------------------------------------------------------------------------
/// One Core market with a RiskController attached: RC program, cfg, LP portfolio, the two receivers and the LP's authority.
pub struct RiskStack {
    pub variant: Variant,
    pub elf: String,
    pub prog: Address,
    pub cfg: Address,
    pub pda: Address,
    pub bump: u8,
    pub lp: Address,
    pub rx_long: Address,
    pub rx_short: Address,
    pub market: MarketId,
    /// signs LpWithdraw
    pub lp_auth: Keypair,
    /// signs SetDials
    pub risk_auth: Keypair,
    /// signs Report
    pub risk_key: Keypair,
    /// the wallet that funds the LP and the receivers
    pub lp_funder: UserId,
    /// token account (owner = lp_auth) that receives LP withdrawals
    pub lp_dest: Address,
    pub params: RiskParams,
}

impl RiskStack {
    /// Load `elf` ("risk_controller_v8c" | "risk_controller_optb"), create the Core market (keypair oracle, `reward_recipient` = world
    /// payer), run InitRisk, InitReceiver x2 (mirrors `mkRelayMarket` + `mkRc` of rc-optb-e2e.ts), seed both receivers with
    /// `rx_usdc` and the LP with `lp_usdc`, register the LP and receivers in the world's conservation sums.
    pub fn deploy(w: &mut World, elf: &str, params: RiskParams) -> RiskStack {
        Self::deploy_on(w, elf, params, None)
    }

    /// Like [`deploy`] on a market that already exists (`Some(market)`), for composition with another add-on that owns the
    /// market's oracle authority (FeedRelay). The market must have been created with `reward_recipient` = the world payer (InitRisk's
    /// authority gate, error 1039) and its `MarketParams` are taken from `params.market` only for reference.
    pub fn deploy_on(w: &mut World, elf: &str, params: RiskParams, existing: Option<MarketId>) -> RiskStack {
        let variant = Variant::from_elf(elf);
        let prog = w.load(elf);
        let mut mp = params.market.clone();
        mp.reward_recipient = Some(w.payer.pubkey());
        let market = match existing {
            Some(m) => m,
            None => w.market(mp),
        };
        let mkt = w.mkt(market);
        let core = w.core;
        let dex = w.dex;

        let cfg_kp = Keypair::new();
        let cfg = cfg_kp.pubkey();
        w.set_data(&cfg, &prog, vec![0u8; RC_CFG_SIZE]);
        let lp = w.alloc(&core, PFL_SIZE);
        let rx_long = w.alloc(&core, PFL_SIZE);
        let rx_short = w.alloc(&core, PFL_SIZE);
        let (pda, bump) = derive_rc_pda(&prog, &cfg);
        let lp_auth = Keypair::new();
        let risk_auth = Keypair::new();
        let risk_key = Keypair::new();
        for k in [&lp_auth, &risk_auth, &risk_key] {
            w.fund_sol(&k.pubkey(), 1_000_000_000);
        }
        let lp_funder = w.user("rc-lp-funder", params.lp_usdc + 2 * params.rx_usdc + 100_000);
        let lp_dest = w.token_account(&lp_auth.pubkey(), 0);

        let ix = ix_init_risk(prog, cfg, w.payer.pubkey(), core, dex, mkt, lp, pda, bump, &params.dials, risk_auth.pubkey(), lp_auth.pubkey(), risk_key.pubkey());
        w.send_as(&[cu_limit(1_400_000), ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitRisk: {e} {:?}", e.logs.last()));
        let book = Book { prog, cfg, core, dex, market: mkt, lp, rx_long, rx_short, pda };
        let ixs = [cu_limit(1_400_000), ix_init_rx(&book, rx_long, true), ix_init_rx(&book, rx_short, false)];
        w.send_as(&ixs, &[]).unwrap_or_else(|e| panic!("InitReceiver: {e} {:?}", e.logs.last()));
        w.extra_portfolios.extend([lp, rx_long, rx_short]);
        w.note(format!("RC {elf} prog {prog} cfg {cfg} lp {lp} rxL {rx_long} rxS {rx_short} pda {pda}"));

        let s = RiskStack { variant, elf: elf.to_string(), prog, cfg, pda, bump, lp, rx_long, rx_short, market, lp_auth, risk_auth, risk_key, lp_funder, lp_dest, params: params.clone() };
        if params.rx_usdc > 0 {
            for rx in [rx_long, rx_short] {
                s.deposit_into(w, rx, params.rx_usdc * 1_000_000).unwrap_or_else(|e| panic!("receiver seed: {e}"));
            }
        }
        if params.lp_usdc > 0 {
            s.lp_deposit(w, params.lp_usdc * 1_000_000).unwrap_or_else(|e| panic!("LP deposit: {e}"));
        }
        s
    }

    pub fn lp_auth_addr(&self) -> Address {
        self.lp_auth.pubkey()
    }
    pub fn risk_auth_addr(&self) -> Address {
        self.risk_auth.pubkey()
    }

    pub fn book(&self, w: &World) -> Book {
        Book { prog: self.prog, cfg: self.cfg, core: w.core, dex: w.dex, market: w.mkt(self.market), lp: self.lp, rx_long: self.rx_long, rx_short: self.rx_short, pda: self.pda }
    }

    /// Core DepositCollateral (op 6) of `atoms` from the LP funder's wallet into the portfolio `pfl` (the e2e's `depositCollateral`).
    fn deposit_into(&self, w: &mut World, pfl: Address, atoms: u64) -> Result<Sent, Fail> {
        let u = &w.users[self.lp_funder.0];
        let ix = ix_collateral(w.core, w.dex, pfl, u.kp.pubkey(), u.tok, w.mint, w.vault, atoms, false);
        w.send_users(&[ix], &[self.lp_funder])
    }

    /// LP principal in (base units, e.g. `20_000 * 1_000_000`): Core DepositCollateral into the LP portfolio (any depositor).
    pub fn lp_deposit(&self, w: &mut World, atoms: u64) -> Result<Sent, Fail> {
        self.deposit_into(w, self.lp, atoms)
    }

    /// The `wdIxs` of rc-optb-e2e.ts: Core RefreshLeg of every held leg (LP, RX_L, RX_S) on this market, then `lpWithdraw`.
    pub fn lp_withdraw_ixs(&self, w: &World, atoms: u64, src: u8) -> Vec<Instruction> {
        let b = self.book(w);
        let mid = w.markets[self.market.0].id;
        let mut v = vec![cu_limit(1_400_000)];
        for k in [self.lp, self.rx_long, self.rx_short] {
            if leg_in(w, &k, mid).is_some() {
                v.push(ix_refresh_leg(w.core, w.dex, b.market, k, false));
            }
        }
        v.push(ix_lp_withdraw(&b, self.lp_auth.pubkey(), self.lp_dest, w.mint, w.vault, atoms, src));
        v
    }

    /// LpWithdraw `atoms` from the LP (`src` 0) or a receiver (1 RX_L / 2 RX_S) to `lp_dest`, signed by the lpAuth. Lands as one step
    /// (invariants run) or returns the program's error (e.g. `rerr::RECORDS_OPEN` on option B while records are open).
    pub fn lp_withdraw(&self, w: &mut World, atoms: u64, src: u8) -> Result<Sent, Fail> {
        let ixs = self.lp_withdraw_ixs(w, atoms, src);
        w.send_as(&ixs, &[&self.lp_auth])
    }

    /// Tokens that reached `lp_dest` so far (base units).
    pub fn lp_dest_balance(&self, w: &World) -> u64 {
        w.tok_balance(&self.lp_dest)
    }

    /// `V` of the LP: Core free capital + locked margin of the LP portfolio.
    pub fn lp_value(&self, w: &World) -> u64 {
        w.read_u64(&self.lp, PFL_CAPITAL) + w.read_u64(&self.lp, PFL_TOTAL_LOCKED_MM)
    }

    /// The LP's own leg on the market: (side, raw basis), None when flat.
    pub fn lp_leg(&self, w: &World) -> Option<(u8, u64)> {
        leg_in(w, &self.lp, w.markets[self.market.0].id)
    }

    pub fn cfg(&self, w: &World) -> RiskCfg {
        let a = w.svm.get_account(&self.cfg).expect("cfg account");
        parse_risk_cfg(&a.data).expect("RiskCfg")
    }

    /// The record of user `u`, None when it does not exist yet.
    pub fn rec(&self, w: &World, u: UserId) -> Option<TakerRec> {
        let k = derive_taker_rec(&self.prog, &self.cfg, &w.users[u.0].pfl).0;
        let a = w.svm.get_account(&k)?;
        if a.data.len() != REC_SIZE {
            return None;
        }
        parse_taker_rec(&a.data).ok()
    }

    /// Option B guard state as the client computes it (`lpWithdrawLocked`): true while a src 0 withdrawal / sigma lowering is refused 1036.
    pub fn lp_withdraw_locked(&self, w: &World) -> bool {
        let a = w.svm.get_account(&self.cfg).expect("cfg account");
        lp_withdraw_locked(&a.data, w.read_u8(&w.mkt(self.market), MKT_STATUS))
    }

    /// An RC `Trade` (op 1) of user `u` against the LP: `buys` true = the taker buys. Sent as one step, the user signs.
    pub fn trade(&self, w: &mut World, u: UserId, buys: bool, qty: u64) -> Result<Sent, Fail> {
        let b = self.book(w);
        let us = &w.users[u.0];
        let ix = ix_trade_rc(&b, us.pfl, us.kp.pubkey(), buys, qty, 0, false, &[]);
        w.send_users(&[cu_limit(1_400_000), ix], &[u])
    }

    /// The exit plan of user `u` on this market (`closeAllPlan` sizes) or None when she has no leg.
    pub fn exit_plan(&self, w: &World, u: UserId) -> Option<ExitPlan> {
        let m = self.market;
        let mid = w.markets[m.0].id;
        let (side, raw) = leg_in(w, &w.users[u.0].pfl, mid)?;
        let long = side == SIDE_LONG;
        let (oi_own, rb_own) = if long { (w.mkt_u64(m, MKT_OI_LONG), w.mkt_u64(m, MKT_RAW_BASIS_LONG)) } else { (w.mkt_u64(m, MKT_OI_SHORT), w.mkt_u64(m, MKT_RAW_BASIS_SHORT)) };
        let q = close_cap(raw, oi_own, rb_own);
        let (lp_opp, c) = match self.lp_leg(w) {
            Some((ls, lraw)) if ls != side => {
                let (oi, rb) = if ls == SIDE_LONG { (w.mkt_u64(m, MKT_OI_LONG), w.mkt_u64(m, MKT_RAW_BASIS_LONG)) } else { (w.mkt_u64(m, MKT_OI_SHORT), w.mkt_u64(m, MKT_RAW_BASIS_SHORT)) };
                (true, close_cap(lraw, oi, rb))
            }
            _ => (false, 0),
        };
        let ec = if q == 0 { 9 } else { exit_case(lp_opp, q, c) };
        Some(ExitPlan { ec, q, c, j: if ec == 5 { split_j(q, c) } else { 0 }, holder_long: long })
    }

    /// Mirrors `buildExit` (risk-exit.ts) for a close-all, single-market holder: the instructions of ONE transaction.
    ///  * ACTIVE, fresh oracle, own side oi > 0: RC Trade reduce-only close-all (cases 0, 3, 4); case 1 first Core ClearDeadLeg of the
    ///    LP; case 5 the RC Split (with the holder's token top-up accounts) and then, if `j < q`, the Trade. Case 5 differs from the TS in
    ///    one point: the TS sends only the Trade when its mode-1 simulation says Core nets the leg; this does not simulate.
    ///  * q = 0 (Core dust), WINDDOWN or own oi 0: Core ClearDeadLeg of the holder's leg (+ RC SyncRec when the record exists);
    ///    ACTIVE with the oracle older than maxStaleness: Core StartWindDown first.
    /// Returns empty steps when the holder has no leg. Only the Trade path is covered by addon_risk_smoke.
    pub fn exit_steps(&self, w: &World, u: UserId) -> ExitSteps {
        let b = self.book(w);
        let m = self.market;
        let mid = w.markets[m.0].id;
        let us = &w.users[u.0];
        let mut out = ExitSteps { ixs: vec![cu_limit(1_400_000)], desc: vec![], plan: None };
        let Some((side, _)) = leg_in(w, &us.pfl, mid) else {
            out.ixs.clear();
            return out;
        };
        let status = w.read_u8(&b.market, MKT_STATUS);
        let own_oi = if side == SIDE_LONG { w.mkt_u64(m, MKT_OI_LONG) } else { w.mkt_u64(m, MKT_OI_SHORT) };
        let last = w.mkt_u64(m, MKT_LAST_ORACLE_SLOT);
        let stale = status == STATUS_ACTIVE && w.slot() > last && w.slot() - last > w.mkt_u64(m, MKT_MAX_STALENESS);
        let plan = self.exit_plan(w, u);
        out.plan = plan;
        let rec_exists = self.rec(w, u).is_some();
        let clear_own = |o: &mut ExitSteps| {
            o.ixs.push(ix_dex_mkt_pfl(w.core, 13, w.dex, b.market, us.pfl));
            o.desc.push("Core ClearDeadLeg (own leg)".into());
            if rec_exists {
                o.ixs.push(ix_sync_rec(&b, us.pfl));
                o.desc.push("RC SyncRec".into());
            }
        };
        if status == STATUS_ACTIVE && !stale && own_oi > 0 {
            let p = plan.expect("leg without plan");
            let buys = side != SIDE_LONG;
            let trade = |o: &mut ExitSteps| {
                o.ixs.push(ix_trade_rc(&b, us.pfl, us.kp.pubkey(), buys, MAXQ, 0, true, &[]));
                o.desc.push(format!("RC Trade reduce-only close-all (exit case {})", p.ec));
            };
            if p.q == 0 {
                clear_own(&mut out);
            } else if p.ec == 1 {
                out.ixs.push(ix_dex_mkt_pfl(w.core, 13, w.dex, b.market, self.lp));
                out.desc.push("Core ClearDeadLeg (the LP's Core-dust leg)".into());
                trade(&mut out);
            } else if p.ec == 5 {
                out.ixs.push(ix_split(&b, us.pfl, us.kp.pubkey(), Some((us.tok, w.mint, w.vault))));
                out.desc.push(format!("RC Split {}", p.j));
                if p.j < p.q {
                    trade(&mut out);
                }
            } else {
                trade(&mut out);
            }
        } else {
            if stale {
                out.ixs.push(ix_start_wind_down(w.core, b.market, w.payer.pubkey()));
                out.desc.push("Core StartWindDown".into());
            }
            clear_own(&mut out);
        }
        out
    }

    /// Send `exit_steps` of user `u` as one transaction signed by her (landed = one step; Err = the program's refusal). Err with
    /// `code == None` and text "no leg" when she has nothing to exit.
    pub fn exit(&self, w: &mut World, u: UserId) -> Result<Sent, Fail> {
        let s = self.exit_steps(w, u);
        if s.ixs.is_empty() {
            return Err(Fail { code: None, ix_index: None, text: "no leg".into(), logs: vec![] });
        }
        // the wind-down route (ClearDeadLeg + SyncRec) has no signer of hers; a key that signs nothing cannot be passed
        let key = w.users[u.0].kp.pubkey();
        let signs = s.ixs.iter().any(|i| i.accounts.iter().any(|a| a.is_signer && a.pubkey == key));
        if signs {
            w.send_users(&s.ixs, &[u])
        } else {
            w.send_as(&s.ixs, &[])
        }
    }

    /// Permissionless `SyncRec` of user `u`'s record (clamps it to her live position; lifts a stale-record lock).
    pub fn sync_rec(&self, w: &mut World, u: UserId) -> Result<Sent, Fail> {
        let ix = ix_sync_rec(&self.book(w), w.users[u.0].pfl);
        w.send_as(&[cu_limit(1_400_000), ix], &[])
    }

    /// Core StartWindDown (op 14) of the market, signed by the world payer (permissionless; the oracle must be stale).
    pub fn start_wind_down(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = ix_start_wind_down(w.core, w.mkt(self.market), w.payer.pubkey());
        w.send_as(&[ix], &[])
    }

    /// SetDials with the stack's numeric dials, `pad_bps` as given; `lock` adds `[lp, rxL, rxS]` for a sigma raise. riskAuth signs.
    pub fn set_pad(&self, w: &mut World, pad_bps: u64, lock: bool) -> Result<Sent, Fail> {
        let ix = ix_set_dials(&self.book(w), self.risk_auth.pubkey(), &self.params.dials, Some(pad_bps), lock);
        w.send_as(&[ix], &[&self.risk_auth])
    }

    /// Permissionless Crank (op 2).
    pub fn crank(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = ix_crank(&self.book(w));
        w.send_as(&[ix], &[])
    }

    /// Permissionless Drain (op 14) of the receiver on side `long`.
    pub fn drain(&self, w: &mut World, long: bool) -> Result<Sent, Fail> {
        let ix = ix_drain(&self.book(w), long);
        w.send_as(&[cu_limit(1_400_000), ix], &[])
    }
}
