//! EarnTranche (certified ELF `earn_tranche`, 73bb884e, v10) driver: wire builders mirroring `client/tranche.ts`, the PercolatorVault
//! (certified `core_percolator_vault`, Core a653dcf) builders the tranche forwards (Toly's `pvInitVault` / `pvDeposit` /
//! `pvRequestWithdraw` / `pvWithdraw`, `percolator-cli/src/lean/percolator-vault.ts`), state parsers, the pure model of
//! `Companions/EarnTranche.lean`, and [`EarnStack`], which deploys a flat PV vault + a senior/junior tranche on a [`World`].
//!
//! Sources: `companions/earn-tranche/Companions/EarnTranche.lean` (CfgOff, TktOff, PinsOff, handler docs, TErr),
//! `client/tranche.ts`, `e2e/ops.ts` + `e2e/flat.ts` (the flat-vault bed: a PV vault with no legs, lockup 0, a PV withdraw delay).
//! Nothing here is trusted: a wrong byte makes the program refuse the instruction.
//!
//! What is registered with the World: the PV vault's Core portfolio (`extra_portfolios`), so the conservation checks stay
//! exact (Σ portfolio free+locked == C). Share mints, the cash account, share token accounts and tickets hold no Dex value.
//!
//! GAIN / LOSS: the vault's portfolio is owned by a PDA of the PV program and only a matcher can open positions for it, so a
//! gain or loss is a FIXTURE exactly like the e2e's `moveCap`: [`EarnStack::move_value`] moves `d` atoms of free capital between
//! two registered Core portfolios (a counterparty and the vault). It is zero-sum, so C, V and the SPL vault do not move and
//! the harness invariants stay exact; what is fixtured is only WHO owns the value inside Core.
use crate::core::*;
use crate::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

// ---- tranche layout ------------------------------------------------------------------------------------------------
pub const TRANCHE_CFG_SIZE: usize = 768;
pub const TICKET_SIZE: usize = 128;
pub const PINS_SIZE: usize = 72;
pub const TRANCHE_SEED: &[u8] = b"etrn";
pub const PINS_SEED: &[u8] = b"etpn";
pub const DEAD: u64 = 1_000;
pub const MAGIC_ETRN: u32 = 0x4e52_5445;
pub const MAGIC_ETKT: u32 = 0x544b_5445;
pub const MAGIC_ETPN: u32 = 0x4e50_5445;
pub const CLASS_SENIOR: u8 = 0;
pub const CLASS_JUNIOR: u8 = 1;
pub const BPF_UPGRADEABLE: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");

/// Tranche error codes (`TErr` in EarnTranche.lean, `TERR` in client/tranche.ts).
pub mod terr {
    pub const PROG_MISMATCH: u32 = 1000;
    pub const DEX_MISMATCH: u32 = 1001;
    pub const MINT_MISMATCH: u32 = 1002;
    pub const PV_MISMATCH: u32 = 1003;
    pub const BAD_PDA: u32 = 1004;
    pub const BAD_PARAMS: u32 = 1005;
    pub const IMPAIRED: u32 = 1006;
    pub const COVER_VIOLATED: u32 = 1007;
    pub const SHARES_ZERO: u32 = 1008;
    pub const SLIPPAGE: u32 = 1009;
    pub const BATCH_BUSY: u32 = 1010;
    pub const TICKET_MISMATCH: u32 = 1011;
    pub const BAD_DESTINATION: u32 = 1013;
    pub const SUPPLY_MISMATCH: u32 = 1014;
    pub const NAV_MISMATCH: u32 = 1015;
    pub const EXIT_TOO_SMALL: u32 = 1016;
    pub const LAST_PV_SHARE: u32 = 1017;
    pub const BAD_TAIL: u32 = 1018;
    pub const NOT_PENDING: u32 = 1019;
    pub const DEPOSIT_WINDOW: u32 = 1100;
    pub const NOT_ELIGIBLE: u32 = 1101;
    pub const NOT_UPGRADE_AUTH: u32 = 1102;
    pub const BAD_PINS: u32 = 1103;
    pub const BATCH_OPEN: u32 = 1104;
    pub const NO_TICKETS: u32 = 1105;
    pub const QUEUE_SHORT: u32 = 1106;
    pub const LAUNCH_WINDOW: u32 = 1107;
    pub const NOT_CANCELABLE: u32 = 1108;
    pub const PV_STATE_MISMATCH: u32 = 1109;
    pub const EXT_SETTLED: u32 = 1110;
    pub const GROUP_OPEN: u32 = 1111;
    pub const NOT_ALIGNED: u32 = 1114;
    pub const FORFEIT_OPEN: u32 = 1115;
    pub const NO_BATCH: u32 = 1117;
}
/// Tranche delay not elapsed (`delayActive`, TErr 1012; the Lean doc and TS call it `delayActive`).
pub const DELAY_ACTIVE: u32 = 1012;

pub fn derive_tranche_pda(tp: &Address, cfg: &Address) -> (Address, u8) {
    Address::find_program_address(&[TRANCHE_SEED, cfg.as_ref()], tp)
}
pub fn derive_pins(tp: &Address) -> (Address, u8) {
    Address::find_program_address(&[PINS_SEED], tp)
}
pub fn program_data_of(prog: &Address) -> Address {
    Address::find_program_address(&[prog.as_ref()], &BPF_UPGRADEABLE).0
}
/// Make `authority` the upgrade authority of `prog` in the LiteSVM programdata account (`add_program` leaves it None).
pub fn set_upgrade_authority(w: &mut World, prog: &Address, authority: &Address) {
    let pd = program_data_of(prog);
    let mut acc: Account = w.svm.get_account(&pd).expect("programdata account").into();
    acc.data[12] = 1;
    acc.data[13..45].copy_from_slice(authority.as_ref());
    w.svm.set_account(pd, acc).unwrap();
}

// ---- PercolatorVault (PV) ------------------------------------------------------------------------------------------
pub const PV_VAULT_SIZE: usize = 320;
pub const PV_RECEIPT_SIZE: usize = 152;
pub const PV_AUTH_SEED: &[u8] = b"pvlt";
pub const PV_TOTAL_SHARES: usize = 152;
pub const PV_WITHDRAW_DELAY: usize = 264;
pub const PV_TOTAL_PENDING: usize = 296;
pub const PVREC_SHARES: usize = 72;
pub const PVREC_LAST_DEPOSIT: usize = 80;
pub const PVREC_PENDING: usize = 88;
pub const PVREC_UNLOCK: usize = 96;
pub const PVREC_EXIT_CAP: usize = 120;
/// PV error codes the tranche surfaces through its CPIs.
pub mod verr {
    pub const IM_CAP_EXCEEDED: u32 = 510;
}

pub fn derive_vault_authority(pv: &Address, vault: &Address) -> (Address, u8) {
    Address::find_program_address(&[PV_AUTH_SEED, vault.as_ref()], pv)
}

fn w_(a: Address, s: bool) -> AccountMeta {
    AccountMeta { pubkey: a, is_signer: s, is_writable: true }
}
fn r_(a: Address, s: bool) -> AccountMeta {
    AccountMeta { pubkey: a, is_signer: s, is_writable: false }
}

/// PV op 0 InitVault (`pvInitVault`): data `[0, bump, n, pad, lockup, cap, minDeposit, n x marketId, withdrawDelay]`.
#[allow(clippy::too_many_arguments)]
pub fn ix_pv_init_vault(pv: Address, vault: Address, payer: Address, dex: Address, vault_pfl: Address, fee_tok: Address, core: Address, matcher: Address, lockup: u64, cap: u64, min_deposit: u64, market_ids: &[u64], delay: u64) -> Instruction {
    let (authority, bump) = derive_vault_authority(&pv, &vault);
    let n = market_ids.len();
    let mut d = vec![0u8; 36 + 8 * n];
    d[0] = 0;
    d[1] = bump;
    d[2] = n as u8;
    d[4..12].copy_from_slice(&lockup.to_le_bytes());
    d[12..20].copy_from_slice(&cap.to_le_bytes());
    d[20..28].copy_from_slice(&min_deposit.to_le_bytes());
    for (i, m) in market_ids.iter().enumerate() {
        d[28 + 8 * i..36 + 8 * i].copy_from_slice(&m.to_le_bytes());
    }
    d[28 + 8 * n..36 + 8 * n].copy_from_slice(&delay.to_le_bytes());
    Instruction {
        program_id: pv,
        accounts: vec![w_(vault, true), r_(payer, false), w_(dex, false), w_(vault_pfl, false), r_(authority, false), r_(fee_tok, false), r_(core, false), r_(matcher, false)],
        data: d,
    }
}

// ---- tranche instructions ------------------------------------------------------------------------------------------
/// op 8 InitPins (upgrade authority signs): pins Core's and PV's program ids.
pub fn ix_init_pins(tp: Address, authority: Address, core: Address, pv: Address) -> Instruction {
    let (pins, bump) = derive_pins(&tp);
    Instruction {
        program_id: tp,
        accounts: vec![w_(pins, false), w_(authority, true), r_(tp, false), r_(program_data_of(&tp), false), r_(core, false), r_(pv, false), r_(SYSTEM_PROGRAM_ID, false)],
        data: vec![8, bump],
    }
}

#[derive(Clone, Debug)]
pub struct InitParams {
    pub senior_target_bps: u64,
    pub junior_min_bps: u64,
    pub withdraw_delay: u64,
    pub exit_window: u64,
    pub launch_every: u64,
    pub launch_window: u64,
}
impl Default for InitParams {
    /// The flat-bed values of `e2e/flat.ts`: target 30%, junior cover 10%, WD 6, exit window 6, launch every 16 slots, window 8.
    fn default() -> Self {
        Self { senior_target_bps: 3000, junior_min_bps: 1000, withdraw_delay: 6, exit_window: 6, launch_every: 16, launch_window: 8 }
    }
}

/// op 0 InitTranche.
#[allow(clippy::too_many_arguments)]
pub fn ix_init_tranche(tp: Address, cfg: Address, core: Address, dex: Address, quote: Address, pv: Address, vault: Address, receipt: Address, s_mint: Address, j_mint: Address, pda: Address, bump: u8, vault_pfl: Address, pins: Address, cash_tok: Address, p: &InitParams) -> Instruction {
    let mut d = vec![0u8; 56];
    d[0] = 0;
    d[1] = bump;
    d[8..16].copy_from_slice(&p.senior_target_bps.to_le_bytes());
    d[16..24].copy_from_slice(&p.junior_min_bps.to_le_bytes());
    d[24..32].copy_from_slice(&p.withdraw_delay.to_le_bytes());
    d[32..40].copy_from_slice(&p.exit_window.to_le_bytes());
    d[40..48].copy_from_slice(&p.launch_every.to_le_bytes());
    d[48..56].copy_from_slice(&p.launch_window.to_le_bytes());
    Instruction {
        program_id: tp,
        accounts: vec![w_(cfg, true), r_(core, false), r_(dex, false), r_(quote, false), r_(pv, false), r_(vault, false), r_(receipt, false), r_(s_mint, false), r_(j_mint, false), r_(pda, false), r_(vault_pfl, false), r_(pins, false), r_(cash_tok, false)],
        data: d,
    }
}

/// op 2 Sync. `spot`: data `[2, 1]` (records `spotSlot`, which LaunchBatch needs). `extra` = open legs' markets (+ ammCtx + feeds).
#[allow(clippy::too_many_arguments)]
pub fn ix_sync(tp: Address, cfg: Address, s_mint: Address, j_mint: Address, vault: Address, receipt: Address, vault_pfl: Address, core: Address, spot: bool, extra: &[Address]) -> Instruction {
    let mut a = vec![w_(cfg, false), r_(s_mint, false), r_(j_mint, false), r_(vault, false), r_(receipt, false), r_(vault_pfl, false), r_(core, false)];
    a.extend(extra.iter().map(|k| r_(*k, false)));
    Instruction { program_id: tp, accounts: a, data: if spot { vec![2, 1] } else { vec![2] } }
}

/// SPL Token `Approve` (opcode 4): delegate `amount` of `src` to `delegate`; `owner` signs.
pub fn ix_spl_approve(src: Address, delegate: Address, owner: Address, amount: u64) -> Instruction {
    let mut d = vec![4u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![w_(src, false), r_(delegate, false), r_(owner, true)], data: d }
}

/// The PV `DepositVault` account list with the tranche PDA as depositor (non-signer: the program signs it by seeds).
#[allow(clippy::too_many_arguments)]
pub fn pv_deposit_tail(vault: Address, receipt: Address, receipt_signer: bool, pda: Address, source_tok: Address, dex: Address, vault_pfl: Address, mint: Address, dex_vault: Address, core: Address) -> Vec<AccountMeta> {
    vec![w_(vault, false), w_(receipt, receipt_signer), r_(pda, false), w_(source_tok, false), w_(dex, false), w_(vault_pfl, false), r_(mint, false), w_(dex_vault, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)]
}
/// The PV `RequestWithdrawVault` list (`pvRequestWithdraw`).
pub fn pv_request_tail(vault: Address, receipt: Address, pda: Address, vault_pfl: Address, core: Address) -> Vec<AccountMeta> {
    vec![w_(vault, false), w_(receipt, false), r_(pda, false), r_(vault_pfl, false), r_(core, false)]
}
/// The PV `WithdrawVault` list (`pvWithdraw`; the owner is the tranche PDA, writable, not a signer here).
#[allow(clippy::too_many_arguments)]
pub fn pv_withdraw_tail(vault: Address, receipt: Address, pda: Address, dest_tok: Address, dex: Address, vault_pfl: Address, authority: Address, mint: Address, dex_vault: Address, core: Address) -> Vec<AccountMeta> {
    vec![w_(vault, false), w_(receipt, false), w_(pda, false), w_(dest_tok, false), w_(dex, false), w_(vault_pfl, false), r_(authority, false), r_(mint, false), w_(dex_vault, false), r_(TOKEN_PROGRAM_ID, false), r_(core, false)]
}

/// op 1 Deposit (the `Approve` of the user's token account to the PDA goes in front: returns `[approve, deposit]`).
#[allow(clippy::too_many_arguments)]
pub fn ix_deposit(tp: Address, cfg: Address, user: Address, user_tok: Address, share_mint: Address, user_share_tok: Address, pv: Address, pda: Address, tail: Vec<AccountMeta>, cls: u8, amount: u64, min_out: u64) -> Vec<Instruction> {
    let mut d = vec![0u8; 24];
    d[0] = 1;
    d[1] = cls;
    d[8..16].copy_from_slice(&amount.to_le_bytes());
    d[16..24].copy_from_slice(&min_out.to_le_bytes());
    let mut a = vec![w_(cfg, false), r_(user, true), w_(share_mint, false), w_(user_share_tok, false), r_(pv, false)];
    a.extend(tail);
    vec![ix_spl_approve(user_tok, pda, user, amount), Instruction { program_id: tp, accounts: a, data: d }]
}

/// op 3 RequestExit (escrow). A junior request also passes `[vault, receipt, vaultPfl, core, markets...]`.
#[allow(clippy::too_many_arguments)]
pub fn ix_request_exit(tp: Address, cfg: Address, ticket: Address, user: Address, user_share_tok: Address, share_mint: Address, cls: u8, shares: u64, junior_pv: Option<(Address, Address, Address, Address)>) -> Instruction {
    let mut d = vec![0u8; 16];
    d[0] = 3;
    d[1] = cls;
    d[8..16].copy_from_slice(&shares.to_le_bytes());
    let mut a = vec![w_(cfg, false), w_(ticket, true), r_(user, true), w_(user_share_tok, false), w_(share_mint, false), r_(TOKEN_PROGRAM_ID, false)];
    if let Some((vault, receipt, pfl, core)) = junior_pv {
        a.extend([r_(vault, false), r_(receipt, false), r_(pfl, false), r_(core, false)]);
    }
    Instruction { program_id: tp, accounts: a, data: d }
}

/// op 5 CancelExit.
pub fn ix_cancel_exit(tp: Address, cfg: Address, ticket: Address, user: Address, share_mint: Address, user_share_tok: Address, pda: Address) -> Instruction {
    Instruction {
        program_id: tp,
        accounts: vec![w_(cfg, false), w_(ticket, false), w_(user, true), w_(share_mint, false), w_(user_share_tok, false), r_(TOKEN_PROGRAM_ID, false), r_(pda, false)],
        data: vec![5],
    }
}

/// op 6 LaunchBatch (needs a spot Sync of the same slot in front).
pub fn ix_launch_batch(tp: Address, cfg: Address, s_mint: Address, j_mint: Address, pv: Address, tail: Vec<AccountMeta>) -> Instruction {
    let mut a = vec![w_(cfg, false), r_(s_mint, false), r_(j_mint, false), r_(pv, false)];
    a.extend(tail);
    Instruction { program_id: tp, accounts: a, data: vec![6] }
}

/// op 7 CloseBatch.
pub fn ix_close_batch(tp: Address, cfg: Address, pv: Address, vault: Address, receipt: Address, pda: Address, vault_pfl: Address) -> Instruction {
    Instruction { program_id: tp, accounts: vec![w_(cfg, false), r_(pv, false), w_(vault, false), w_(receipt, false), r_(pda, false), r_(vault_pfl, false)], data: vec![7] }
}

/// op 4 CompleteExit. `max_shares` > 0: an owner partial (the owner signs: `owner_signs`).
#[allow(clippy::too_many_arguments)]
pub fn ix_complete_exit(tp: Address, cfg: Address, ticket: Address, owner_wallet: Address, owner_signs: bool, share_mint: Address, pv: Address, tail: Vec<AccountMeta>, max_shares: Option<u64>) -> Instruction {
    let data = match max_shares {
        Some(m) => {
            let mut d = vec![4u8];
            d.extend_from_slice(&m.to_le_bytes());
            d
        }
        None => vec![4u8],
    };
    let mut a = vec![w_(cfg, false), w_(ticket, false), w_(owner_wallet, owner_signs), r_(share_mint, false), r_(pv, false)];
    a.extend(tail);
    Instruction { program_id: tp, accounts: a, data }
}

/// op 11 Materialize (permissionless). `back` = (juniorMint, ownerJuniorTok, pda) for a partially launched junior group.
pub fn ix_materialize(tp: Address, cfg: Address, ticket: Address, owner_wallet: Address, back: Option<(Address, Address, Address)>) -> Instruction {
    let mut a = vec![w_(cfg, false), w_(ticket, false), w_(owner_wallet, false)];
    if let Some((jm, tok, pda)) = back {
        a.extend([w_(jm, false), w_(tok, false), r_(TOKEN_PROGRAM_ID, false), r_(pda, false)]);
    }
    Instruction { program_id: tp, accounts: a, data: vec![11] }
}

// ---- state parsers -------------------------------------------------------------------------------------------------
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}
fn pk_at(b: &[u8], o: usize) -> Address {
    Address::new_from_array(b[o..o + 32].try_into().unwrap())
}

/// `TrancheCfg` v6 (768 B), the fields the scenarios read (`parseCfg` in client/tranche.ts).
#[derive(Clone, Debug, Default)]
pub struct TrancheCfg {
    pub version: u8,
    pub pda_bump: u8,
    pub senior_target_bps: u64,
    pub junior_min_bps: u64,
    pub withdraw_delay: u64,
    pub senior_shares: u64,
    pub junior_shares: u64,
    pub senior_dead: u64,
    pub junior_dead: u64,
    pub senior_claim: u64,
    pub hw_nav: u64,
    pub nav_last: u64,
    pub last_sync_slot: u64,
    pub batch_active: u64,
    pub batch_launch_seq: u64,
    pub batch_unlock: u64,
    pub batch_eligible: u64,
    pub exit_window: u64,
    pub ticket_seq: u64,
    pub tkt_pv: u64,
    pub batch_pv: u64,
    pub open_tickets: u64,
    pub batch_launch_slot: u64,
    pub batch_count: u64,
    pub open_value: u64,
    pub launch_every: u64,
    pub launch_window: u64,
    pub pend_s: u64,
    pub pend_j: u64,
    pub pend_cnt_s: u64,
    pub pend_cnt_j: u64,
    pub grp_seq_s: u64,
    pub grp_seq_j: u64,
    pub grp_s_sh: u64,
    pub grp_s_pv: u64,
    pub grp_s_val: u64,
    pub grp_j_sh: u64,
    pub grp_j_pv: u64,
    pub grp_j_val: u64,
    pub launched_open: u64,
    pub rec_exp: u64,
    pub pv_queued: u64,
    pub exit_cap_exp: u64,
    pub ext_active: u64,
    pub j_skip_seq: u64,
    pub cash_tok: Address,
    pub spot_slot: u64,
    pub grp_j_fill: u64,
    pub j_back: u64,
    pub percolator: Address,
    pub dex: Address,
    pub quote_mint: Address,
    pub pv_program: Address,
    pub pv_vault: Address,
    pub pv_receipt: Address,
    pub pv_portfolio: Address,
    pub senior_mint: Address,
    pub junior_mint: Address,
}
pub fn parse_cfg(b: &[u8]) -> Result<TrancheCfg, String> {
    if b.len() != TRANCHE_CFG_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != MAGIC_ETRN {
        return Err("not a TrancheCfg".into());
    }
    let u = |o| u64_at(b, o);
    Ok(TrancheCfg {
        version: b[4],
        pda_bump: b[5],
        percolator: pk_at(b, 8),
        dex: pk_at(b, 40),
        quote_mint: pk_at(b, 72),
        pv_program: pk_at(b, 104),
        pv_vault: pk_at(b, 136),
        pv_receipt: pk_at(b, 168),
        pv_portfolio: pk_at(b, 200),
        senior_mint: pk_at(b, 232),
        junior_mint: pk_at(b, 264),
        senior_target_bps: u(296),
        junior_min_bps: u(304),
        withdraw_delay: u(312),
        senior_shares: u(320),
        junior_shares: u(328),
        senior_dead: u(336),
        junior_dead: u(344),
        senior_claim: u(352),
        hw_nav: u(360),
        nav_last: u(368),
        last_sync_slot: u(376),
        batch_active: u(384),
        batch_launch_seq: u(392),
        batch_unlock: u(400),
        batch_eligible: u(408),
        exit_window: u(416),
        ticket_seq: u(424),
        tkt_pv: u(432),
        batch_pv: u(440),
        open_tickets: u(448),
        batch_launch_slot: u(456),
        batch_count: u(464),
        open_value: u(472),
        launch_every: u(480),
        launch_window: u(488),
        pend_s: u(496),
        pend_j: u(504),
        pend_cnt_s: u(512),
        pend_cnt_j: u(520),
        grp_seq_s: u(528),
        grp_seq_j: u(536),
        grp_s_sh: u(544),
        grp_s_pv: u(552),
        grp_s_val: u(560),
        grp_j_sh: u(568),
        grp_j_pv: u(576),
        grp_j_val: u(584),
        launched_open: u(592),
        rec_exp: u(600),
        pv_queued: u(608),
        exit_cap_exp: u(616),
        ext_active: u(624),
        j_skip_seq: u(680),
        cash_tok: pk_at(b, 688),
        spot_slot: u(720),
        grp_j_fill: u(728),
        j_back: u(736),
    })
}

#[derive(Clone, Debug)]
pub struct Ticket {
    pub cls: u8,
    pub state: u8,
    pub cfg: Address,
    pub owner: Address,
    pub shares: u64,
    pub claim: u64,
    pub paid: u64,
    pub request_slot: u64,
    pub pv_shares: u64,
    pub ticket_no: u64,
    pub back: u64,
}
pub fn parse_ticket(b: &[u8]) -> Option<Ticket> {
    if b.len() != TICKET_SIZE || u32::from_le_bytes(b[0..4].try_into().unwrap()) != MAGIC_ETKT {
        return None;
    }
    Some(Ticket { cls: b[4], state: b[5], cfg: pk_at(b, 8), owner: pk_at(b, 40), shares: u64_at(b, 72), claim: u64_at(b, 80), paid: u64_at(b, 88), request_slot: u64_at(b, 96), pv_shares: u64_at(b, 104), ticket_no: u64_at(b, 112), back: u64_at(b, 120) })
}

// ---- pure model (Companions/EarnTranche.lean) -----------------------------------------------------------------------
/// The pure model of the tranche. Every function mirrors a `def` of EarnTranche.lean on `u128` (no overflow for u64 inputs).
pub mod model {
    pub fn senior_val(nav: u128, claim: u128) -> u128 {
        nav.min(claim)
    }
    pub fn junior_val(nav: u128, claim: u128) -> u128 {
        nav - nav.min(claim)
    }
    /// `bump6Nat`: `floor(floor(gain * C / hw) * bps / 1e4)`, 0 with only dead senior shares or `nav <= hw`.
    pub fn bump6(nav: u128, hw: u128, claim: u128, bps: u128, ss: u128, sd: u128) -> u128 {
        if ss <= sd || hw == 0 || nav <= hw {
            0
        } else {
            (nav - hw) * claim / hw * bps / 10_000
        }
    }
    /// `ceilBps`
    pub fn ceil_bps(x: u128, bps: u128) -> u128 {
        (x * bps + 9_999) / 10_000
    }
    /// `navNat`: the tranche NAV with no PV queue open.
    pub fn nav(recv_shares: u128, tkt_pv: u128, cap: u128, total: u128) -> u128 {
        if total == 0 {
            0
        } else {
            (recv_shares - tkt_pv) * cap / total
        }
    }
    /// `payNowNat`
    pub fn pay_now(snap: bool, pend: u128, cap: u128, t: u128, e: u128) -> u128 {
        let l = if t == 0 { 0 } else { pend * cap / t };
        if snap {
            l.min(e)
        } else {
            l
        }
    }
    /// `ancNavNat` (D3): the class NAV with the open PV queue settled at what PV pays for it.
    pub fn anc_nav(snap: bool, r: u128, b: u128, cap: u128, t: u128, pend: u128, e: u128) -> u128 {
        if t == 0 {
            return 0;
        }
        let p = pay_now(snap, pend, cap, t, e);
        (r - b) * (cap - p) / (t - pend)
    }
    /// `pvPayNat`: PV's payout for burning `x` queued shares.
    pub fn pv_pay(snap: bool, x: u128, t: u128, cap: u128, p: u128, e: u128) -> u128 {
        let live = x * cap / t;
        if !snap {
            return live;
        }
        live.min(x * e / p)
    }
    /// `matNat`: a ticket's part of its group (the last ticket takes the rest).
    pub fn mat(s: u128, rem_sh: u128, rem: u128) -> u128 {
        if s == rem_sh {
            rem
        } else if rem_sh == 0 {
            0
        } else {
            s * rem / rem_sh
        }
    }
}

// ---- holders, snapshot --------------------------------------------------------------------------------------------
/// A depositor: a World user plus its two share token accounts.
#[derive(Clone, Copy, Debug)]
pub struct Holder {
    pub u: UserId,
    pub s_tok: Address,
    pub j_tok: Address,
}
impl Holder {
    pub fn tok_of(&self, cls: u8) -> Address {
        if cls == CLASS_SENIOR {
            self.s_tok
        } else {
            self.j_tok
        }
    }
}

/// An open exit ticket (its keypair signed its own init).
pub struct TicketH {
    pub kp: Keypair,
    pub cls: u8,
    pub holder: Holder,
}
impl TicketH {
    pub fn addr(&self) -> Address {
        self.kp.pubkey()
    }
}

/// Everything the scenarios read from chain in one go.
#[derive(Clone, Debug)]
pub struct Snap {
    pub cfg: TrancheCfg,
    /// PV vault `totalShares`, `withdrawDelaySlots`
    pub pv_total: u64,
    pub pv_delay: u64,
    /// PV receipt (the tranche PDA's): shares, queued shares, snapshot cap
    pub rec_shares: u64,
    pub rec_pending: u64,
    pub rec_exit_cap: u64,
    /// the vault portfolio's capital + locked margin (what PV prices shares at)
    pub cap: u64,
    pub s_supply: u64,
    pub j_supply: u64,
    /// the tranche NAV (`ancNavNat`: with an open PV queue settled at what PV pays for it)
    pub nav: u64,
}
impl Snap {
    /// class share counts the program prices with: supply + dead + escrowed (junior also `jBack`)
    pub fn s_total(&self) -> u64 {
        self.s_supply + self.cfg.senior_dead + self.cfg.pend_s
    }
    pub fn j_total(&self) -> u64 {
        self.j_supply + self.cfg.junior_dead + self.cfg.pend_j + self.cfg.j_back
    }
    pub fn senior_value(&self) -> u64 {
        model::senior_val(self.nav as u128, self.cfg.senior_claim as u128) as u64
    }
    pub fn junior_value(&self) -> u64 {
        model::junior_val(self.nav as u128, self.cfg.senior_claim as u128) as u64
    }
}

/// Create a flat PV vault (no matcher bound, no legs) on the PV program `pv`: the vault keypair account, its Core portfolio
/// (registered with the World), the fee token account owned by the vault PDA, `InitVault`. Returns (vault, portfolio, authority, fee token).
pub fn make_pv_vault(w: &mut World, pv: &Address, matcher: &Address, market_id: u64, lockup: u64, delay: u64) -> (Address, Address, Address, Address) {
    let core = w.core;
    let vault_kp = Keypair::new();
    let vault = vault_kp.pubkey();
    w.alloc_at(vault, pv, PV_VAULT_SIZE);
    let vault_pfl = w.alloc(&core, PFL_SIZE);
    let (vault_auth, _) = derive_vault_authority(pv, &vault);
    let fee_tok = Keypair::new().pubkey();
    let mint = w.mint;
    w.svm.set_account(fee_tok, Account { lamports: 10_000_000, data: spl_token_data(&mint, &vault_auth, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let payer = w.payer.pubkey();
    let ix = ix_pv_init_vault(*pv, vault, payer, w.dex, vault_pfl, fee_tok, core, *matcher, lockup, 0, 1_000_000, &[market_id], delay);
    w.send_as(&[ix], &[&vault_kp]).unwrap_or_else(|e| panic!("PV InitVault: {e} {:?}", e.logs));
    w.extra_portfolios.push(vault_pfl);
    (vault, vault_pfl, vault_auth, fee_tok)
}

// ---- the stack ----------------------------------------------------------------
pub struct EarnStack {
    pub tp: Address,
    pub pv: Address,
    pub matcher: Address,
    pub pins: Address,
    pub pda: Address,
    pub pda_bump: u8,
    pub cfg: Address,
    pub vault: Address,
    pub vault_pfl: Address,
    pub vault_auth: Address,
    pub receipt: Address,
    pub s_mint: Address,
    pub j_mint: Address,
    pub cash_tok: Address,
    pub fee_tok: Address,
    pub market: MarketId,
    pub params: InitParams,
    pub pv_delay: u64,
    first: bool,
    receipt_kp: Keypair,
    cfg_kp: Keypair,
}

pub fn spl_mint_data(decimals: u8, authority: &Address) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..36].copy_from_slice(authority.as_ref());
    d[44] = decimals;
    d[45] = 1;
    d
}
pub fn spl_token_data(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}
fn spl_supply(w: &World, mint: &Address) -> u64 {
    u64_at(&w.svm.get_account(mint).expect("mint").data, 36)
}

impl EarnStack {
    /// Steps (e2e/flat.ts `makeBed` + `ensurePins`): load `core_percolator_vault`, `core_oracle_amm_matcher` (PV's frozen
    /// matcher program id, executable) and `earn_tranche`; make the admin the tranche's upgrade authority; `InitPins`;
    /// a Core market (its id is the vault's allowed market); the PV vault + its Core portfolio + fee token account
    /// (`InitVault`, no matcher bound: a flat vault); register the vault portfolio with the World; the two share mints
    /// (authority = the tranche PDA), the cash token account, the PV receipt; `InitTranche`.
    pub fn deploy(w: &mut World, params: InitParams, pv_delay: u64, mp: MarketParams) -> Self {
        let market = w.market(mp);
        Self::deploy_on(w, params, pv_delay, market)
    }

    /// Like [`deploy`] on a market that already exists (composition with another add-on that created / owns it, e.g. a
    /// Launcher-launched market with a BufferTranche): the vault's allowed market is that market's id.
    pub fn deploy_on(w: &mut World, params: InitParams, pv_delay: u64, market: MarketId) -> Self {
        let tp = w.load("earn_tranche");
        let pv = w.load("core_percolator_vault");
        let matcher = w.load("core_oracle_amm_matcher");
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &tp, &admin.pubkey());
        let core = w.core;
        let ix = ix_init_pins(tp, admin.pubkey(), core, pv);
        w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitPins: {e} {:?}", e.logs));
        let pins = derive_pins(&tp).0;
        let market_id = w.markets[market.0].id;
        let (vault, vault_pfl, vault_auth, fee_tok) = make_pv_vault(w, &pv, &matcher, market_id, 0, pv_delay);
        // tranche
        let mint = w.mint;
        let cfg_kp = Keypair::new();
        let cfg = cfg_kp.pubkey();
        w.alloc_at(cfg, &tp, TRANCHE_CFG_SIZE);
        let (pda, bump) = derive_tranche_pda(&tp, &cfg);
        let mk = |w: &mut World| {
            let m = Keypair::new().pubkey();
            w.svm.set_account(m, Account { lamports: 10_000_000, data: spl_mint_data(6, &pda), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            m
        };
        let s_mint = mk(w);
        let j_mint = mk(w);
        let cash_tok = Keypair::new().pubkey();
        w.svm.set_account(cash_tok, Account { lamports: 10_000_000, data: spl_token_data(&mint, &pda, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let receipt_kp = Keypair::new();
        let receipt = receipt_kp.pubkey();
        w.alloc_at(receipt, &pv, PV_RECEIPT_SIZE);
        let ix = ix_init_tranche(tp, cfg, core, w.dex, mint, pv, vault, receipt, s_mint, j_mint, pda, bump, vault_pfl, pins, cash_tok, &params);
        w.send_as(&[ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitTranche: {e} {:?}", e.logs));
        w.note(format!("earn tranche {tp} cfg {cfg} pda {pda} pv {pv} vault {vault} vaultPfl {vault_pfl} receipt {receipt} sMint {s_mint} jMint {j_mint}"));
        EarnStack { tp, pv, matcher, pins, pda, pda_bump: bump, cfg, vault, vault_pfl, vault_auth, receipt, s_mint, j_mint, cash_tok, fee_tok, market, params, pv_delay, first: true, receipt_kp, cfg_kp }
    }

    /// Like [`deploy_on`] using already-loaded program ids and a custom `pv_lockup` (e.g. 150 for Launcher::BindVault).
    pub fn deploy_with_progs(w: &mut World, tp: Address, pv: Address, matcher: Address, params: InitParams, pv_lockup: u64, pv_delay: u64, market: MarketId) -> Self {
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &tp, &admin.pubkey());
        let core = w.core;
        let ix = ix_init_pins(tp, admin.pubkey(), core, pv);
        w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitPins: {e} {:?}", e.logs));
        let pins = derive_pins(&tp).0;
        let market_id = w.markets[market.0].id;
        let (vault, vault_pfl, vault_auth, fee_tok) = make_pv_vault(w, &pv, &matcher, market_id, pv_lockup, pv_delay);
        let mint = w.mint;
        let cfg_kp = Keypair::new();
        let cfg = cfg_kp.pubkey();
        w.alloc_at(cfg, &tp, TRANCHE_CFG_SIZE);
        let (pda, bump) = derive_tranche_pda(&tp, &cfg);
        let mk = |w: &mut World| {
            let m = Keypair::new().pubkey();
            w.svm.set_account(m, Account { lamports: 10_000_000, data: spl_mint_data(6, &pda), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            m
        };
        let s_mint = mk(w);
        let j_mint = mk(w);
        let cash_tok = Keypair::new().pubkey();
        w.svm.set_account(cash_tok, Account { lamports: 10_000_000, data: spl_token_data(&mint, &pda, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let receipt_kp = Keypair::new();
        let receipt = receipt_kp.pubkey();
        w.alloc_at(receipt, &pv, PV_RECEIPT_SIZE);
        let ix = ix_init_tranche(tp, cfg, core, w.dex, mint, pv, vault, receipt, s_mint, j_mint, pda, bump, vault_pfl, pins, cash_tok, &params);
        w.send_as(&[ix], &[&cfg_kp]).unwrap_or_else(|e| panic!("InitTranche: {e} {:?}", e.logs));
        EarnStack { tp, pv, matcher, pins, pda, pda_bump: bump, cfg, vault, vault_pfl, vault_auth, receipt, s_mint, j_mint, cash_tok, fee_tok, market, params, pv_delay, first: true, receipt_kp, cfg_kp }
    }

    pub fn holder_for(&self, w: &mut World, u: UserId) -> Holder {
        let owner = w.key(u);
        let mk = |w: &mut World, mint: Address| {
            let t = Keypair::new().pubkey();
            w.svm.set_account(t, Account { lamports: 10_000_000, data: spl_token_data(&mint, &owner, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            t
        };
        Holder { u, s_tok: mk(w, self.s_mint), j_tok: mk(w, self.j_mint) }
    }

    pub fn cfg_keypair(&self) -> &Keypair {
        &self.cfg_kp
    }

    /// A funded wallet with a Core portfolio plus a senior and a junior share token account.
    pub fn holder(&self, w: &mut World, name: &str, usdc: u64) -> Holder {
        let u = w.user(name, usdc);
        let owner = w.key(u);
        let mk = |w: &mut World, mint: Address| {
            let t = Keypair::new().pubkey();
            w.svm.set_account(t, Account { lamports: 10_000_000, data: spl_token_data(&mint, &owner, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            t
        };
        let s_tok = mk(w, self.s_mint);
        let j_tok = mk(w, self.j_mint);
        Holder { u, s_tok, j_tok }
    }

    pub fn mint_of(&self, cls: u8) -> Address {
        if cls == CLASS_SENIOR {
            self.s_mint
        } else {
            self.j_mint
        }
    }

    // ---- reads -------------------------------------------------------------------------------------------------
    pub fn cfg_state(&self, w: &World) -> TrancheCfg {
        parse_cfg(&w.svm.get_account(&self.cfg).expect("cfg").data).expect("tranche cfg")
    }
    pub fn ticket_state(&self, w: &World, t: &Address) -> Option<Ticket> {
        w.svm.get_account(t).and_then(|a| parse_ticket(&a.data))
    }
    pub fn share_balance(&self, w: &World, tok: &Address) -> u64 {
        w.tok_balance(tok)
    }
    /// The vault portfolio's capital + locked margin (what PV prices shares at).
    pub fn vault_cap(&self, w: &World) -> u64 {
        w.read_u64(&self.vault_pfl, PFL_CAPITAL) + w.read_u64(&self.vault_pfl, PFL_TOTAL_LOCKED_MM)
    }
    pub fn snap(&self, w: &World) -> Snap {
        let cfg = self.cfg_state(w);
        let v = w.svm.get_account(&self.vault).expect("pv vault").data;
        let (pv_total, pv_delay) = (u64_at(&v, PV_TOTAL_SHARES), u64_at(&v, PV_WITHDRAW_DELAY));
        let (rs, rp, rc) = match w.svm.get_account(&self.receipt) {
            Some(a) if a.data.len() == PV_RECEIPT_SIZE && a.data[0..4] == 0x524c_5650u32.to_le_bytes() => (u64_at(&a.data, PVREC_SHARES), u64_at(&a.data, PVREC_PENDING), u64_at(&a.data, PVREC_EXIT_CAP)),
            _ => (0, 0, 0),
        };
        let cap = self.vault_cap(w);
        let nav = if rs == 0 && pv_total == 0 {
            0
        } else {
            model::anc_nav(pv_delay > 0, rs as u128, cfg.tkt_pv as u128, cap as u128, pv_total as u128, rp as u128, rc as u128) as u64
        };
        Snap { cfg, pv_total, pv_delay, rec_shares: rs, rec_pending: rp, rec_exit_cap: rc, cap, s_supply: spl_supply(w, &self.s_mint), j_supply: spl_supply(w, &self.j_mint), nav }
    }

    // ---- fixture -----------------------------------------------------------------------------------------------
    /// GAIN (`d` > 0 from `cp`'s portfolio into the vault's) or LOSS: moves `d` atoms of FREE capital between two registered
    /// Core portfolios. Zero-sum: C / V / the SPL vault do not move. Panics if the source is short.
    pub fn move_value(&self, w: &mut World, from: &Address, to: &Address, d: u64) {
        for (a, delta, add) in [(*from, d, false), (*to, d, true)] {
            let mut acc: Account = w.svm.get_account(&a).expect("portfolio").into();
            let cur = u64_at(&acc.data, PFL_CAPITAL);
            let nv = if add { cur.checked_add(delta).unwrap() } else { cur.checked_sub(delta).expect("fixture source short") };
            acc.data[PFL_CAPITAL..PFL_CAPITAL + 8].copy_from_slice(&nv.to_le_bytes());
            w.svm.set_account(a, acc).unwrap();
        }
        w.note(format!("fixture: {d} atoms of capital {from} -> {to}"));
        w.check_labelled("after value fixture");
    }
    /// Gain: the counterparty `cp` (a World user with Core capital) loses `d` atoms to the vault.
    pub fn gain(&self, w: &mut World, cp: UserId, d: u64) {
        let from = w.users[cp.0].pfl;
        self.move_value(w, &from, &self.vault_pfl, d)
    }
    /// Loss: the vault loses `d` atoms to the counterparty `cp`.
    pub fn loss(&self, w: &mut World, cp: UserId, d: u64) {
        let to = w.users[cp.0].pfl;
        self.move_value(w, &self.vault_pfl, &to, d)
    }

    // ---- instructions ------------------------------------------------------------------------------------------
    fn tail_deposit(&self, w: &World, src_tok: Address, first: bool) -> Vec<AccountMeta> {
        pv_deposit_tail(self.vault, self.receipt, first, self.pda, src_tok, w.dex, self.vault_pfl, w.mint, w.vault, w.core)
    }
    pub fn deposit_ixs(&self, w: &World, h: &Holder, cls: u8, amount: u64, min_out: u64) -> Vec<Instruction> {
        let us = &w.users[h.u.0];
        let tail = self.tail_deposit(w, us.tok, self.first);
        ix_deposit(self.tp, self.cfg, us.kp.pubkey(), us.tok, self.mint_of(cls), h.tok_of(cls), self.pv, self.pda, tail, cls, amount, min_out)
    }
    /// Deposit `amount` atoms into class `cls` (Approve + Deposit in one tx). The first deposit also signs for the PV receipt.
    /// v10 takes deposits only in the first `launchWindow` slots of a cycle: the clock moves there first.
    pub fn deposit(&mut self, w: &mut World, h: &Holder, cls: u8, amount: u64, min_out: u64) -> Result<Sent, Fail> {
        self.to_launch_window(w, 1);
        self.deposit_here(w, h, cls, amount, min_out)
    }
    /// The same in the current slot, whichever it is.
    pub fn deposit_here(&mut self, w: &mut World, h: &Holder, cls: u8, amount: u64, min_out: u64) -> Result<Sent, Fail> {
        let ixs = self.deposit_ixs(w, h, cls, amount, min_out);
        let user = w.users[h.u.0].kp.insecure_clone();
        let rk = self.receipt_kp.insecure_clone();
        let r = if self.first { w.send_as(&ixs, &[&user, &rk]) } else { w.send_as(&ixs, &[&user]) };
        if r.is_ok() {
            self.first = false;
        }
        r
    }
    pub fn sync_ix(&self, w: &World, spot: bool) -> Instruction {
        ix_sync(self.tp, self.cfg, self.s_mint, self.j_mint, self.vault, self.receipt, self.vault_pfl, w.core, spot, &[])
    }
    pub fn sync(&self, w: &mut World, spot: bool) -> Result<Sent, Fail> {
        let ix = self.sync_ix(w, spot);
        w.send_as(&[ix], &[])
    }
    /// RequestExit of `shares` of class `cls`. Returns the ticket handle.
    pub fn request_exit(&self, w: &mut World, h: &Holder, cls: u8, shares: u64) -> Result<TicketH, Fail> {
        let t = TicketH { kp: Keypair::new(), cls, holder: *h };
        w.alloc_at(t.addr(), &self.tp, TICKET_SIZE);
        let us = &w.users[h.u.0];
        let jpv = if cls == CLASS_JUNIOR { Some((self.vault, self.receipt, self.vault_pfl, w.core)) } else { None };
        let ix = ix_request_exit(self.tp, self.cfg, t.addr(), us.kp.pubkey(), h.tok_of(cls), self.mint_of(cls), cls, shares, jpv);
        let user = us.kp.insecure_clone();
        let tk = t.kp.insecure_clone();
        w.send_as(&[ix], &[&user, &tk])?;
        Ok(t)
    }
    pub fn cancel_exit(&self, w: &mut World, t: &TicketH) -> Result<Sent, Fail> {
        let us = &w.users[t.holder.u.0];
        let ix = ix_cancel_exit(self.tp, self.cfg, t.addr(), us.kp.pubkey(), self.mint_of(t.cls), t.holder.tok_of(t.cls), self.pda);
        let user = us.kp.insecure_clone();
        w.send_as(&[ix], &[&user])
    }
    /// `[Sync(spot), LaunchBatch]` in one transaction (LaunchBatch needs the spot Sync of its own slot).
    pub fn launch_ixs(&self, w: &World, spot_sync: bool) -> Vec<Instruction> {
        let sy = self.sync_ix(w, spot_sync);
        let tail = pv_request_tail(self.vault, self.receipt, self.pda, self.vault_pfl, w.core);
        vec![sy, ix_launch_batch(self.tp, self.cfg, self.s_mint, self.j_mint, self.pv, tail)]
    }
    pub fn launch(&self, w: &mut World) -> Result<Sent, Fail> {
        let ixs = self.launch_ixs(w, true);
        w.send_as(&ixs, &[])
    }
    pub fn close_batch_ix(&self) -> Instruction {
        ix_close_batch(self.tp, self.cfg, self.pv, self.vault, self.receipt, self.pda, self.vault_pfl)
    }
    pub fn close_batch(&self, w: &mut World) -> Result<Sent, Fail> {
        let ix = self.close_batch_ix();
        w.send_as(&[ix], &[])
    }
    /// CompleteExit. `owner_signs`: the ticket owner signs (needed below PV's snapshot cap and for partials).
    pub fn complete_ix(&self, w: &World, t: &TicketH, owner_signs: bool, max_shares: Option<u64>) -> Instruction {
        let owner = w.key(t.holder.u);
        let dest = w.users[t.holder.u.0].tok;
        let tail = pv_withdraw_tail(self.vault, self.receipt, self.pda, dest, w.dex, self.vault_pfl, self.vault_auth, w.mint, w.vault, w.core);
        ix_complete_exit(self.tp, self.cfg, t.addr(), owner, owner_signs, self.mint_of(t.cls), self.pv, tail, max_shares)
    }
    pub fn complete(&self, w: &mut World, t: &TicketH, owner_signs: bool, max_shares: Option<u64>) -> Result<Sent, Fail> {
        let ix = self.complete_ix(w, t, owner_signs, max_shares);
        if owner_signs {
            let user = w.users[t.holder.u.0].kp.insecure_clone();
            w.send_as(&[ix], &[&user])
        } else {
            w.send_as(&[ix], &[])
        }
    }
    pub fn materialize(&self, w: &mut World, t: &TicketH) -> Result<Sent, Fail> {
        let owner = w.key(t.holder.u);
        let back = if t.cls == CLASS_JUNIOR { Some((self.j_mint, t.holder.j_tok, self.pda)) } else { None };
        let ix = ix_materialize(self.tp, self.cfg, t.addr(), owner, back);
        w.send_as(&[ix], &[])
    }

    /// A deposit into a legacy bed: v7 refuses it (1116), so the delay is lifted for this one transaction.
    pub fn deposit_legacy(&mut self, w: &mut World, h: &Holder, cls: u8, amount: u64, min_out: u64) -> Result<Sent, Fail> {
        let d = self.snap(w).pv_delay;
        self.set_delay(w, 0);
        let r = self.deposit(w, h, cls, amount, min_out);
        self.set_delay(w, d);
        r
    }
    /// Write the vault's withdraw delay (no program can change it after InitVault).
    pub fn set_delay(&self, w: &mut World, d: u64) {
        let mut a: Account = w.svm.get_account(&self.vault).unwrap().into();
        a.data[PV_WITHDRAW_DELAY..PV_WITHDRAW_DELAY + 8].copy_from_slice(&d.to_le_bytes());
        w.svm.set_account(self.vault, a).unwrap();
    }

    // ---- time ---------------------------------------------------------------------------------------------------
    /// Move the clock to the first slot of the next launch window that has at least `room` slots left (stays when the
    /// current slot already qualifies). Returns the slot.
    pub fn to_launch_window(&self, w: &mut World, room: u64) -> u64 {
        let (e, win) = (self.params.launch_every, self.params.launch_window);
        let mut s = w.slot();
        while !(s % e + room <= win) {
            s += 1;
        }
        if s != w.slot() {
            w.set_slot(s);
        }
        s
    }
    /// Move the clock to a slot outside the launch window.
    pub fn to_outside_window(&self, w: &mut World) -> u64 {
        let (e, win) = (self.params.launch_every, self.params.launch_window);
        let mut s = w.slot();
        while s % e < win {
            s += 1;
        }
        w.set_slot(s);
        s
    }
    /// Move the clock to `batchUnlock` of the open batch.
    pub fn to_unlock(&self, w: &mut World) -> u64 {
        let u = self.cfg_state(w).batch_unlock;
        if w.slot() < u {
            w.set_slot(u);
        }
        u
    }

    /// v10: is the vault without a withdraw delay (every ticket is paid by itself)?
    pub fn is_direct(&self, w: &World) -> bool {
        w.read_u64(&self.vault, PV_WITHDRAW_DELAY) == 0
    }
    /// Move the clock to the first slot in which the ticket can be paid (its request + `withdrawDelay`).
    pub fn to_ripe(&self, w: &mut World, t: &TicketH) -> u64 {
        let u = self.ticket_state(w, &t.addr()).map_or(0, |k| k.request_slot + self.params.withdraw_delay);
        if w.slot() < u {
            w.set_slot(u);
        }
        u
    }

    // ---- conveniences --------------------------------------------------------------------------------------------
    /// Sum of every quote token the scenario can see: all World wallets, the Dex vault, the tranche's cash account and the PV fee account.
    pub fn total_tokens(&self, w: &World) -> u64 {
        let wallets: u64 = w.users.iter().map(|u| w.tok_balance(&u.tok)).sum();
        wallets + w.tok_balance(&w.vault) + w.tok_balance(&self.cash_tok) + w.tok_balance(&self.fee_tok)
    }
    /// Escrow-to-cash exit of ONE ticket. On a vault without a delay: wait, CompleteExit signed by the owner. With one: wait a slot, wait for the launch window, `[Sync(spot), LaunchBatch]`, wait for the
    /// unlock, CompleteExit (a stranger first when PV pays the ticket's cap, else the owner signs), CloseBatch. Returns the
    /// atoms the owner's wallet gained.
    pub fn exit_cycle(&self, w: &mut World, t: &TicketH) -> Result<u64, Fail> {
        let before = w.wallet_usdc(t.holder.u);
        if self.is_direct(w) {
            self.to_ripe(w, t);
            self.complete(w, t, true, None)?;
            return Ok(w.wallet_usdc(t.holder.u) - before);
        }
        w.warp(1);
        self.to_launch_window(w, 1);
        self.launch(w)?;
        self.to_unlock(w);
        if self.complete(w, t, false, None).is_err() {
            self.complete(w, t, true, None)?;
        }
        self.close_batch(w)?;
        Ok(w.wallet_usdc(t.holder.u) - before)
    }
}

/// The bed the waterfall / exit scenarios share: jane holds 200 USDC of junior, sam 100 USDC of senior (junior first: a
/// senior deposit needs cover), `cp` is a Core user with 400 USDC in Core capital that the value fixture draws on / pays into.
pub struct Bed {
    pub e: EarnStack,
    pub jane: Holder,
    pub sam: Holder,
    pub cp: UserId,
}
/// A tranche from before v7: its vault has a withdraw delay, so its batches wait in the vault's queue (v7 refuses to make one).
pub fn legacy_bed(w: &mut World) -> Bed {
    let b = standard_bed(w);
    b.e.set_delay(w, 6);
    b
}
pub fn standard_bed(w: &mut World) -> Bed {
    let mut e = EarnStack::deploy(w, InitParams::default(), 0, MarketParams::default());
    let jane = e.holder(w, "jane", 1_000);
    let sam = e.holder(w, "sam", 1_000);
    let cp = w.user("cp", 1_000);
    w.deposit(cp, 400).unwrap_or_else(|f| panic!("cp deposit: {f}"));
    e.deposit(w, &jane, CLASS_JUNIOR, 200_000_000, 0).unwrap_or_else(|f| panic!("jane deposit: {f} {:?}", f.logs));
    e.deposit(w, &sam, CLASS_SENIOR, 100_000_000, 0).unwrap_or_else(|f| panic!("sam deposit: {f} {:?}", f.logs));
    Bed { e, jane, sam, cp }
}
