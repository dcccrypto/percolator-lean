//! Core (Percolator, a653dcf) account layouts and instruction builders.
//!
//! Offsets are `Percolator/Layout.lean` at a653dcf (Dex 136 B, Market 464 B, Portfolio 976 B = 144 B header + 8 legs x 104 B).
//! Instruction encodings follow `svm-runner/src/main.rs` at a653dcf, the Rust LiteSVM suite that ships with the Core ELFs.
//! Nothing here is trusted: a wrong offset makes a conservation check fail or a tx revert, it cannot make a scenario pass.
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

pub const TOKEN_PROGRAM_ID: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const SYSTEM_PROGRAM_ID: Address = Address::from_str_const("11111111111111111111111111111111");
pub const SPL_TOKEN_RENT_MIN: u64 = 2_039_280;

pub const DEX_SIZE: usize = 136;
pub const DEX_VAULT_BALANCE: usize = 88;
pub const DEX_TOTAL_CAPITAL: usize = 96;
pub const DEX_TOTAL_INSURANCE: usize = 104;
pub const DEX_TOTAL_RESIDUAL: usize = 112;
pub const DEX_TOTAL_REWARDS: usize = 120;
pub const DEX_TOTAL_BUFFER: usize = 128;

pub const MKT_SIZE: usize = 464;
pub const MKT_STATUS: usize = 4;
pub const MKT_MARKET_ID: usize = 8;
pub const MKT_MARK_PRICE: usize = 80;
pub const MKT_LAST_ORACLE_SLOT: usize = 88;
pub const MKT_WIND_DOWN_SLOT: usize = 96;
pub const MKT_EXIT_WINDOW: usize = 104;
pub const MKT_MAX_STALENESS: usize = 112;
pub const MKT_IM_BPS: usize = 128;
pub const MKT_MM_BPS: usize = 136;
pub const MKT_MAX_MOVE_BPS: usize = 160;
pub const MKT_MAX_OI: usize = 168;
pub const MKT_REALIZED_POOL: usize = 176;
pub const MKT_INSURANCE: usize = 184;
pub const MKT_TOTAL_POS_PNL: usize = 192;
pub const MKT_OI_LONG: usize = 208;
pub const MKT_OI_SHORT: usize = 216;
pub const MKT_RAW_BASIS_LONG: usize = 224;
pub const MKT_RAW_BASIS_SHORT: usize = 232;
pub const MKT_ADL_LONG: usize = 240;
pub const MKT_ADL_SHORT: usize = 248;
pub const MKT_K_LONG: usize = 256;
pub const MKT_K_SHORT: usize = 264;
pub const MKT_ACTIVE_LEGS: usize = 288;
pub const MKT_REWARD_ACCRUED: usize = 304;
pub const MKT_BUFFER: usize = 400;

pub const PFL_SIZE: usize = 976;
pub const PFL_LEG_COUNT: usize = 4;
pub const PFL_TOTAL_LOCKED_MM: usize = 16;
pub const PFL_CAPITAL: usize = 88;
pub const PFL_TOTAL_MM: usize = 96;
pub const PFL_TOTAL_IM: usize = 104;
pub const MAX_LEGS: usize = 8;
pub const LEG_HEADER: usize = 144;
pub const LEG_STRIDE: usize = 104;
pub const LEG_ACTIVE: usize = 0;
pub const LEG_SIDE: usize = 1;
pub const LEG_MARKET_ID: usize = 8;
pub const LEG_RAW_BASIS: usize = 48;
pub const LEG_ENTRY_K: usize = 56;
pub const LEG_POS_PNL: usize = 64;
pub const LEG_CACHED_MM: usize = 72;
pub const LEG_CACHED_IM: usize = 80;
pub const LEG_LOCKED_MM: usize = 96;

pub const POS_SCALE: u64 = 1_000_000;
pub const ADL_ONE: u64 = 1_000_000_000;

pub const SIDE_LONG: u8 = 1;
pub const SIDE_SHORT: u8 = 2;
pub const STATUS_ACTIVE: u8 = 0;
pub const STATUS_WINDDOWN: u8 = 1;
pub const STATUS_RESOLVED: u8 = 2;

/// `Trade` modes (Op 11). 0 open, 1 close, 2/3 hand-off, 4 auto-netted (what the SDK sends).
pub const TRADE_OPEN: u8 = 0;
pub const TRADE_CLOSE: u8 = 1;
pub const TRADE_NETTED: u8 = 4;

/// Core error codes (`PErr`, Layout.lean).
pub mod perr {
    pub const INVALID_STATUS: u32 = 101;
    pub const UNAUTHORIZED: u32 = 102;
    pub const INVALID_PARAMS: u32 = 103;
    pub const ORACLE_CLAMP: u32 = 104;
    pub const ORACLE_NOT_STALE: u32 = 105;
    pub const ORACLE_STALE: u32 = 106;
    pub const INSUFFICIENT_MARGIN: u32 = 107;
    pub const INSUFFICIENT_FUNDS: u32 = 108;
    pub const OI_LIMIT_EXCEEDED: u32 = 114;
    pub const ADL_HAIRCUT_ACTIVE: u32 = 115;
    pub const POSITION_HEALTHY: u32 = 116;
    pub const EXIT_WINDOW_ACTIVE: u32 = 117;
    pub const NONZERO_OI: u32 = 118;
    pub const INVALID_TOKEN_PROG: u32 = 120;
    pub const STALE_PORTFOLIO_LEG: u32 = 122;
    pub const INVALID_INSTRUCTION: u32 = 123;
    pub const LEG_NOT_FOUND: u32 = 125;
    pub const ORACLE_SAME_SLOT: u32 = 126;
}

pub fn derive_dex_vault(prog: &Address, dex: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"dvlt", dex.as_ref()], prog)
}

/// Parameters of `CreateMarket` (Op 2). Defaults are a $100 BTC-like market with IM 5% / MM 2.5% and a 5 bps/slot clamp.
#[derive(Clone, Debug)]
pub struct MarketParams {
    pub init_price: u64,
    pub im_bps: u64,
    pub mm_bps: u64,
    pub liq_fee_bps: u64,
    pub trade_fee_bps: u64,
    pub max_move_bps: u64,
    pub max_oi: u64,
    pub exit_window: u64,
    pub max_staleness: u64,
    pub min_mm: u64,
    pub reward_recipient: Option<Address>,
    pub funding_cfg: u64,
    pub max_front_bps: Option<u16>,
    pub insurance_auth: Option<Address>,
    pub buffer_auth: Option<Address>,
}

impl Default for MarketParams {
    fn default() -> Self {
        Self {
            init_price: 100 * POS_SCALE,
            im_bps: 500,
            mm_bps: 250,
            liq_fee_bps: 50,
            trade_fee_bps: 0,
            max_move_bps: 5,
            max_oi: 1_000_000 * POS_SCALE,
            exit_window: 100,
            max_staleness: 2_000,
            min_mm: 1,
            reward_recipient: None,
            funding_cfg: 0,
            max_front_bps: None,
            insurance_auth: None,
            buffer_auth: None,
        }
    }
}

pub fn ix_init_dex(prog: Address, dex: Address, admin: Address, mint: Address, vault: Address, bump: u8, decimals: u8) -> Instruction {
    let mut data = vec![0u8; 12];
    data[1] = bump;
    data[2] = decimals;
    data[3] = 0;
    data[4..12].copy_from_slice(&SPL_TOKEN_RENT_MIN.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(admin, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data,
    }
}

pub fn ix_create_market(prog: Address, dex: Address, mkt: Address, mint: Address, oracle_auth: Address, creator: Address, p: &MarketParams) -> Instruction {
    let len = if p.buffer_auth.is_some() {
        187
    } else if p.insurance_auth.is_some() {
        155
    } else if p.max_front_bps.is_some() {
        123
    } else if p.funding_cfg != 0 {
        121
    } else if p.reward_recipient.is_some() {
        113
    } else {
        81
    };
    let mut d = vec![0u8; len];
    d[0] = 2;
    d[1..9].copy_from_slice(&p.init_price.to_le_bytes());
    d[9..17].copy_from_slice(&p.im_bps.to_le_bytes());
    d[17..25].copy_from_slice(&p.mm_bps.to_le_bytes());
    d[25..33].copy_from_slice(&p.liq_fee_bps.to_le_bytes());
    d[33..41].copy_from_slice(&p.trade_fee_bps.to_le_bytes());
    d[41..49].copy_from_slice(&p.max_move_bps.to_le_bytes());
    d[49..57].copy_from_slice(&p.max_oi.to_le_bytes());
    d[57..65].copy_from_slice(&p.exit_window.to_le_bytes());
    d[65..73].copy_from_slice(&p.max_staleness.to_le_bytes());
    d[73..81].copy_from_slice(&p.min_mm.to_le_bytes());
    if let Some(r) = p.reward_recipient {
        d[81..113].copy_from_slice(r.as_ref());
    }
    if p.funding_cfg != 0 {
        d[113..121].copy_from_slice(&p.funding_cfg.to_le_bytes());
    }
    if let Some(f) = p.max_front_bps {
        d[121..123].copy_from_slice(&f.to_le_bytes());
    }
    if let Some(a) = p.insurance_auth {
        d[123..155].copy_from_slice(a.as_ref());
    }
    if let Some(a) = p.buffer_auth {
        d[155..187].copy_from_slice(a.as_ref());
    }
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(oracle_auth, false),
            AccountMeta::new_readonly(creator, true),
        ],
        data: d,
    }
}

pub fn ix_update_oracle(prog: Address, mkt: Address, oracle_auth: Address, price: u64, fund_sign: u8, fund_e6: u64) -> Instruction {
    let mut d = vec![0u8; 18];
    d[0] = 4;
    d[1..9].copy_from_slice(&price.to_le_bytes());
    d[9] = fund_sign;
    d[10..18].copy_from_slice(&fund_e6.to_le_bytes());
    Instruction { program_id: prog, accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(oracle_auth, true)], data: d }
}

pub fn ix_init_portfolio(prog: Address, dex: Address, pfl: Address, owner: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(owner, true)],
        data: vec![5],
    }
}

fn amount_ix(prog: Address, op: u8, accts: Vec<AccountMeta>, amount: u64) -> Instruction {
    let mut d = vec![0u8; 9];
    d[0] = op;
    d[1..9].copy_from_slice(&amount.to_le_bytes());
    Instruction { program_id: prog, accounts: accts, data: d }
}

/// Op 6 / 7: deposit (`withdraw == false`) or withdraw collateral.
pub fn ix_collateral(prog: Address, dex: Address, pfl: Address, owner: Address, tok: Address, mint: Address, vault: Address, amount: u64, withdraw: bool) -> Instruction {
    amount_ix(
        prog,
        if withdraw { 7 } else { 6 },
        vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(pfl, false),
            AccountMeta::new_readonly(owner, true),
            AccountMeta::new(tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        amount,
    )
}

/// Op 8 deposit insurance, 9 withdraw insurance, 24 deposit buffer, 25 withdraw buffer (same account list).
pub fn ix_pool(prog: Address, op: u8, dex: Address, mkt: Address, signer: Address, tok: Address, mint: Address, vault: Address, amount: u64) -> Instruction {
    amount_ix(
        prog,
        op,
        vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(signer, true),
            AccountMeta::new(tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        amount,
    )
}

/// Op 11. `long` is the buyer, `short` the seller; both sign.
pub fn ix_trade(prog: Address, dex: Address, mkt: Address, pfl_l: Address, owner_l: Address, pfl_s: Address, owner_s: Address, mode: u8, qty: u64, exec_price: u64) -> Instruction {
    let mut d = vec![0u8; 18];
    d[0] = 11;
    d[1] = mode;
    d[2..10].copy_from_slice(&qty.to_le_bytes());
    d[10..18].copy_from_slice(&exec_price.to_le_bytes());
    Instruction {
        program_id: prog,
        accounts: vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new(pfl_l, false),
            AccountMeta::new_readonly(owner_l, true),
            AccountMeta::new(pfl_s, false),
            AccountMeta::new_readonly(owner_s, true),
        ],
        data: d,
    }
}

/// Op 12. `mode` 0 = permissionless pure liquidation, 1 = takeover (needs `takeover = (liquidator portfolio, liquidator owner)`).
pub fn ix_liquidate(prog: Address, dex: Address, mkt: Address, pfl: Address, liq_tok: Address, mint: Address, vault: Address, mode: u8, req_qty: u64, takeover: Option<(Address, Address)>) -> Instruction {
    let mut d = vec![0u8; 10];
    d[0] = 12;
    d[1] = mode;
    d[2..10].copy_from_slice(&req_qty.to_le_bytes());
    let mut a = vec![
        AccountMeta::new(dex, false),
        AccountMeta::new(mkt, false),
        AccountMeta::new(pfl, false),
        AccountMeta::new(liq_tok, false),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new(vault, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ];
    if let Some((lp, lo)) = takeover {
        a.push(AccountMeta::new(lp, false));
        a.push(AccountMeta::new_readonly(lo, true));
    }
    Instruction { program_id: prog, accounts: a, data: d }
}

/// Op 10 RefreshLeg (permissionless, no signer).
pub fn ix_refresh_leg(prog: Address, dex: Address, mkt: Address, pfl: Address, force_haircut: bool) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(mkt, false), AccountMeta::new(pfl, false)],
        data: vec![10, force_haircut as u8],
    }
}

/// Op 10 RefreshLeg with the portfolio owner signing (needed for some force-haircut paths).
pub fn ix_refresh_leg_signed(prog: Address, dex: Address, mkt: Address, pfl: Address, owner: Address, force_haircut: bool) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(mkt, false), AccountMeta::new(pfl, false), AccountMeta::new_readonly(owner, true)],
        data: vec![10, force_haircut as u8],
    }
}

/// Ops 13 (ClearDeadLeg), 17 (ClaimResolved): `dex, mkt, pfl`.
pub fn ix_dex_mkt_pfl(prog: Address, op: u8, dex: Address, mkt: Address, pfl: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(mkt, false), AccountMeta::new(pfl, false)],
        data: vec![op],
    }
}

pub fn ix_start_wind_down(prog: Address, mkt: Address, caller: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![AccountMeta::new(mkt, false), AccountMeta::new_readonly(caller, true)], data: vec![14] }
}

pub fn ix_resolve_market(prog: Address, dex: Address, mkt: Address) -> Instruction {
    Instruction { program_id: prog, accounts: vec![AccountMeta::new(dex, false), AccountMeta::new(mkt, false)], data: vec![16] }
}

pub fn ix_close_account(prog: Address, acc: Address, authority: Address, dest: Address) -> Instruction {
    Instruction {
        program_id: prog,
        accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(authority, true), AccountMeta::new(dest, false)],
        data: vec![19],
    }
}

/// Op 21 ClaimReward: only the market's `rewardRecipient` signs; `amount == 0` claims everything.
pub fn ix_claim_reward(prog: Address, dex: Address, mkt: Address, recipient: Address, dest_tok: Address, mint: Address, vault: Address, amount: u64) -> Instruction {
    amount_ix(
        prog,
        21,
        vec![
            AccountMeta::new(dex, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(recipient, true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new(dest_tok, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ],
        amount,
    )
}
