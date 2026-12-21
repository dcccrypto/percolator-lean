//! Composition helpers: several add-ons on ONE Core market.
//!
//! `attach_rc_to_launched`: a RiskController (v8c or option B) on a Launcher-launched market (a [`BtStack`]). The market's
//! `rewardRecipient` is the Launcher's split PDA, so `InitRisk` is only accepted from the record's creator with the market's
//! Launcher record as the optional 8th account (RiskController.lean `recAuthority`, e2e `launcher-rc-init-e2e.ts`).
//! Nothing here is trusted: the programs decide, a wrong byte reverts.
use crate::addons::buffertranche::BtStack;
use crate::addons::risk::*;
use crate::core::*;
use crate::world::*;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

/// `InitRisk` with the optional 8th account (the market's Launcher record) appended.
pub fn with_record(mut ix: Instruction, record: Address) -> Instruction {
    ix.accounts.push(AccountMeta::new_readonly(record, false));
    ix
}

/// Raw keys the RC needs; kept by the caller so a refusal can be tried before the real attach.
pub struct RcKeys {
    pub cfg: Keypair,
    pub lp: Address,
    pub rx_long: Address,
    pub rx_short: Address,
    pub pda: Address,
    pub bump: u8,
    pub lp_auth: Keypair,
    pub risk_auth: Keypair,
    pub risk_key: Keypair,
}

pub fn rc_keys(w: &mut World, prog: &Address) -> RcKeys {
    let cfg = Keypair::new();
    w.set_data(&cfg.pubkey(), prog, vec![0u8; RC_CFG_SIZE]);
    let (pda, bump) = derive_rc_pda(prog, &cfg.pubkey());
    let core = w.core;
    let lp = w.alloc(&core, PFL_SIZE);
    let rx_long = w.alloc(&core, PFL_SIZE);
    let rx_short = w.alloc(&core, PFL_SIZE);
    let (lp_auth, risk_auth, risk_key) = (Keypair::new(), Keypair::new(), Keypair::new());
    for k in [&lp_auth, &risk_auth, &risk_key] {
        w.fund_sol(&k.pubkey(), 1_000_000_000);
    }
    RcKeys { cfg, lp, rx_long, rx_short, pda, bump, lp_auth, risk_auth, risk_key }
}

/// The InitRisk instruction of `keys` on the launched market, `payer` = the signer that claims authority, `record` = the 8th account (if any).
pub fn init_risk_ix(w: &World, prog: Address, keys: &RcKeys, market: MarketId, payer: Address, d: &Dials, record: Option<Address>) -> Instruction {
    let ix = ix_init_risk(prog, keys.cfg.pubkey(), payer, w.core, w.dex, w.mkt(market), keys.lp, keys.pda, keys.bump, d, keys.risk_auth.pubkey(), keys.lp_auth.pubkey(), keys.risk_key.pubkey());
    match record {
        Some(r) => with_record(ix, r),
        None => ix,
    }
}

/// Attach RC `elf` to the Launcher-launched market of `bt`, InitRisk signed by the market's creator with the launcher record, then InitReceiver x2, receivers
/// seeded with `params.rx_usdc` and the LP with `params.lp_usdc` (whole USDC) from a funder wallet. LP / receivers are registered with the World.
pub fn attach_rc_to_launched(w: &mut World, elf: &str, bt: &BtStack, params: &RiskParams) -> RiskStack {
    let variant = Variant::from_elf(elf);
    let prog = w.load(elf);
    let keys = rc_keys(w, &prog);
    let creator_kp = w.users[bt.creator.0].kp.insecure_clone();
    let lp_funder = w.user("rc-lp-funder", params.lp_usdc + 2 * params.rx_usdc + 100_000);
    let lp_dest = w.token_account(&keys.lp_auth.pubkey(), 0);
    let ix = init_risk_ix(w, prog, &keys, bt.market, creator_kp.pubkey(), &params.dials, Some(bt.record));
    w.send_as(&[cu_limit(1_400_000), ix], &[&keys.cfg, &creator_kp]).unwrap_or_else(|e| panic!("InitRisk (creator + record): {e} {:?}", e.logs.last()));
    let RcKeys { cfg, lp, rx_long, rx_short, pda, bump, lp_auth, risk_auth, risk_key } = keys;
    let mkt = w.mkt(bt.market);
    let book = Book { prog, cfg: cfg.pubkey(), core: w.core, dex: w.dex, market: mkt, lp, rx_long, rx_short, pda };
    let ixs = [cu_limit(1_400_000), ix_init_rx(&book, rx_long, true), ix_init_rx(&book, rx_short, false)];
    w.send_as(&ixs, &[]).unwrap_or_else(|e| panic!("InitReceiver: {e} {:?}", e.logs.last()));
    w.extra_portfolios.extend([lp, rx_long, rx_short]);
    let s = RiskStack { variant, elf: elf.to_string(), prog, cfg: cfg.pubkey(), pda, bump, lp, rx_long, rx_short, market: bt.market, lp_auth, risk_auth, risk_key, lp_funder, lp_dest, params: params.clone() };
    for rx in [rx_long, rx_short] {
        if params.rx_usdc > 0 {
            let u = &w.users[lp_funder.0];
            let ix = ix_collateral(w.core, w.dex, rx, u.kp.pubkey(), u.tok, w.mint, w.vault, params.rx_usdc * 1_000_000, false);
            w.send_users(&[ix], &[lp_funder]).unwrap_or_else(|e| panic!("receiver seed: {e}"));
        }
    }
    if params.lp_usdc > 0 {
        s.lp_deposit(w, params.lp_usdc * 1_000_000).unwrap_or_else(|e| panic!("LP deposit: {e}"));
    }
    s
}
