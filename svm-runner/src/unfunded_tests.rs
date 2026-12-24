//! #392: a record or a bound account must hold lamports, or the runtime deletes it when the transaction ends.
//! Ported from upstream a7d72f2b (`unfunded_companion_tests.rs`) for the programs of the release, plus the insurance
//! receipt and what a vanished portfolio does to an honest trader.
use super::*;

const AMOUNT: u64 = 5 * POS_SCALE;

fn load_elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

/// System `Allocate` and `Assign`: a blank account of `program` at `key`, without lamports.
fn blank_unfunded(key: Address, program: Address, size: usize) -> [Instruction; 2] {
    let mut allocate = 8u32.to_le_bytes().to_vec();
    allocate.extend_from_slice(&(size as u64).to_le_bytes());
    let mut assign = 1u32.to_le_bytes().to_vec();
    assign.extend_from_slice(program.as_ref());
    [allocate, assign].map(|data| {
        Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &data, vec![AccountMeta::new(key, true)])
    })
}

/// Allocate `key` for `program` without lamports and send `ix` in the same transaction: refused, no change.
/// Then the same instruction on a funded blank account succeeds.
fn needs_lamports(
    e: &mut BoringEnv, key: &Keypair, program: Address, size: usize, ix: Instruction, signers: &[&Keypair],
) {
    let [allocate, assign] = blank_unfunded(key.pubkey(), program, size);
    let keys: Vec<Address> = ix.accounts.iter().map(|a| a.pubkey).filter(|k| *k != e.payer.pubkey()).collect();
    let before: Vec<_> = keys.iter().map(|k| e.svm.get_account(k)).collect();
    let mut with_key = vec![&e.payer, key];
    with_key.extend_from_slice(signers);
    let err = send_all(&mut e.svm, &[allocate, assign, ix.clone()], &e.payer, &with_key)
        .expect_err("an account without lamports was accepted");
    assert_eq!(err, "InstructionError(2, AccountNotRentExempt)");
    let after: Vec<_> = keys.iter().map(|k| e.svm.get_account(k)).collect();
    assert_eq!(after, before, "a refused transaction changed an account");

    create_prog_acc_at(&mut e.svm, key.pubkey(), &program, size);
    let mut all = vec![&e.payer];
    if ix.accounts.iter().any(|a| a.pubkey == key.pubkey() && a.is_signer) {
        all.push(key);
    }
    all.extend_from_slice(signers);
    send_all(&mut e.svm, &[ix], &e.payer, &all).unwrap();
}

fn send_all(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<(), String> {
    svm.expire_blockhash();
    let tx = Transaction::new(signers, Message::new(ixs, Some(&payer.pubkey())), svm.latest_blockhash());
    svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

fn env() -> BoringEnv {
    BoringEnv::new(&load_elf("percolator.so"))
}

fn add(e: &mut BoringEnv, elf: &str) -> Address {
    let program = Keypair::new().pubkey();
    e.svm.add_program(program, &load_elf(elf)).unwrap();
    program
}

#[test]
fn core_records_need_lamports() {
    let mut e = env();
    let (core, mint, dex) = (e.prog_id, e.mint, e.dex);
    let (admin, oracle) = (e.admin.insecure_clone(), e.oracle.pubkey());

    let new_dex = Keypair::new();
    let (vault, bump) = derive_dex_vault(&core, &new_dex.pubkey());
    let init = ix_init_dex(core, new_dex.pubkey(), admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
        bump, 6, 0, SPL_TOKEN_RENT_MIN);
    needs_lamports(&mut e, &new_dex, core, DEX_SIZE, init, &[&admin]);

    let market = Keypair::new();
    let create = ix_create_market(core, dex, market.pubkey(), mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 50, 1_000, 500, 100, 0, 50, 1_000 * POS_SCALE);
    needs_lamports(&mut e, &market, core, MKT_SIZE, create, &[&admin]);

    let portfolio = Keypair::new();
    let init = ix_init_portfolio(core, dex, portfolio.pubkey(), admin.pubkey());
    needs_lamports(&mut e, &portfolio, core, PFL_SIZE, init, &[&admin]);
}

#[test]
fn vault_records_need_lamports() {
    let mut e = env();
    let vault_program = add(&mut e, "percolator_vault.so");
    let amm = add(&mut e, "oracle_amm_matcher.so");
    let (core, dex, mint, dex_vault, payer) = (e.prog_id, e.dex, e.mint, e.dex_vault, e.payer.pubkey());
    let market = e.create_market(100 * POS_SCALE, 10, 1_000, 500, 100, 0, 400);
    let market_id = read_u64(&e.svm, &market, MKT_MARKET_ID);
    let init = |e: &mut BoringEnv, vault: Address, portfolio: Address| {
        let (authority, bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &vault_program);
        let fee = create_tok_acc(&mut e.svm, &mint, &authority, 0);
        ix_init_pv_vault(vault_program, vault, payer, dex, portfolio, authority, fee, core, amm, bump, 0, 0,
            POS_SCALE, &[market_id])
    };

    // The vault's own record
    let vault = Keypair::new();
    let portfolio = create_prog_acc(&mut e.svm, &core, PFL_SIZE);
    let ix = init(&mut e, vault.pubkey(), portfolio);
    needs_lamports(&mut e, &vault, vault_program, PV_SIZE, ix, &[]);

    // The vault's portfolio, refused by Core's InitPortfolio inside InitVault
    let second = create_prog_acc_kp(&mut e.svm, &vault_program, PV_SIZE);
    let second_portfolio = Keypair::new();
    let ix = init(&mut e, second.pubkey(), second_portfolio.pubkey());
    needs_lamports(&mut e, &second_portfolio, core, PFL_SIZE, ix, &[&second]);

    // The depositor's receipt
    let depositor = e.create_trader(20 * POS_SCALE, 0);
    let receipt = Keypair::new();
    let deposit = with_fresh_pv_receipt(ix_deposit_pv(vault_program, vault.pubkey(), receipt.pubkey(),
        depositor.kp.pubkey(), depositor.tok, dex, portfolio, mint, dex_vault, TOKEN_PROGRAM_ID, core, AMOUNT));
    needs_lamports(&mut e, &receipt, vault_program, PV_REC_SIZE, deposit, &[&depositor.kp]);
    assert_eq!(token_amount(&e.svm, &depositor.tok), 20 * POS_SCALE - AMOUNT);
}


#[test]
fn reward_records_need_lamports() {
    let mut e = env();
    let reward = add(&mut e, "reward_module.so");
    let (core, dex, mint, dex_vault) = (e.prog_id, e.dex, e.mint, e.dex_vault);
    let (admin, oracle) = (e.admin.insecure_clone(), e.oracle.pubkey());
    let cfg = Keypair::new();
    let (authority, bump) = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &reward);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market_with_reward(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 100, 0, 1000, 500, 50, 20, 80, 10_000 * POS_SCALE, 1, authority);
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    e.markets.push(market);
    let quote = create_tok_acc(&mut e.svm, &mint, &authority, 0);
    let target = Keypair::new().pubkey();
    let mut data = make_spl_mint(6, 100 * POS_SCALE, &admin.pubkey());
    data[0..36].fill(0);
    e.svm.set_account(target, Account {
        lamports: SPL_TOKEN_RENT_MIN, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
    }).unwrap();
    let escrow = create_tok_acc(&mut e.svm, &target, &authority, 0);
    let init = ix_init_reward(reward, cfg.pubkey(), admin.pubkey(), core, dex, market, authority, mint, quote,
        TOKEN_PROGRAM_ID, target, escrow, TOKEN_PROGRAM_ID, None, bump, 0, 32, 1_000, POS_SCALE);
    needs_lamports(&mut e, &cfg, reward, REW_SIZE, init, &[]);

    // One trade pays a fee, so an epoch can start.
    let long = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    let short = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    e.trade_ext(market, &long, &short, 0, POS_SCALE, 100 * POS_SCALE);
    let epoch = Keypair::new();
    let start = ix_start_epoch(reward, cfg.pubkey(), epoch.pubkey(), dex, market, authority, mint, dex_vault, quote,
        TOKEN_PROGRAM_ID, core);
    needs_lamports(&mut e, &epoch, reward, EPOCH_SIZE, start, &[]);

    let bidder = Keypair::new();
    let token = create_tok_acc(&mut e.svm, &target, &bidder.pubkey(), 10 * POS_SCALE);
    let receipt = Keypair::new();
    let bid = ix_submit_bid_fresh(reward, cfg.pubkey(), epoch.pubkey(), receipt.pubkey(), bidder.pubkey(), token,
        escrow, target, TOKEN_PROGRAM_ID, POS_SCALE);
    needs_lamports(&mut e, &receipt, reward, BID_SIZE, bid, &[&bidder]);
}

const FEED_ID: [u8; 32] = [0x28; 32];

/// A Pyth price of 100 at the current slot.
fn pyth_feed(e: &mut BoringEnv) -> Address {
    let feed = Keypair::new().pubkey();
    let mut clock: Clock = e.svm.get_sysvar();
    clock.unix_timestamp = 1_760_000_000;
    e.svm.set_sysvar(&clock);
    let mut data = vec![0u8; 133];
    data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    data[40] = 1;
    data[41..73].copy_from_slice(&FEED_ID);
    data[73..81].copy_from_slice(&(100 * POS_SCALE as i64).to_le_bytes());
    data[81..89].copy_from_slice(&50_000u64.to_le_bytes());
    data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    data[93..101].copy_from_slice(&clock.unix_timestamp.to_le_bytes());
    data[125..133].copy_from_slice(&e.slot.to_le_bytes());
    e.svm.set_account(feed, Account {
        lamports: 10_000_000, data, owner: Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ"),
        executable: false, rent_epoch: 0,
    }).unwrap();
    feed
}

/// Adapter and `OracleAmmMatcher` context. The vault then accepts the funded context.
#[test]
fn oracle_adapter_and_amm_context_need_lamports() {
    let mut e = env();
    let adapter_program = add(&mut e, "oracle_adapter.so");
    let vault_program = add(&mut e, "percolator_vault.so");
    let amm = add(&mut e, "oracle_amm_matcher.so");
    let (core, dex, mint, payer) = (e.prog_id, e.dex, e.mint, e.payer.pubkey());
    let admin = e.admin.insecure_clone();
    let feed = pyth_feed(&mut e);

    let adapter = Keypair::new();
    let (oracle, bump) = Address::find_program_address(&[b"orac", adapter.pubkey().as_ref()], &adapter_program);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 500, 1000, 600, 50, 0, 100, 1_000_000 * POS_SCALE);
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    let market_id = read_u64(&e.svm, &market, MKT_MARKET_ID);
    let mut data = vec![0u8; 60];
    data[1] = bump;
    data[2] = 1;
    data[4..12].copy_from_slice(&60u64.to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    data[28..60].copy_from_slice(&FEED_ID);
    let init = Instruction::new_with_bytes(adapter_program, &data, vec![
        AccountMeta::new(adapter.pubkey(), true),
        AccountMeta::new_readonly(admin.pubkey(), false),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(market, false),
        AccountMeta::new_readonly(feed, false),
    ]);
    needs_lamports(&mut e, &adapter, adapter_program, ADP_SIZE, init, &[]);

    let vault = create_prog_acc_kp(&mut e.svm, &vault_program, PV_SIZE);
    let (authority, bump) = Address::find_program_address(&[b"pvlt", vault.pubkey().as_ref()], &vault_program);
    let portfolio = create_prog_acc(&mut e.svm, &core, PFL_SIZE);
    let fee = create_tok_acc(&mut e.svm, &mint, &authority, 0);
    let init = ix_init_pv_vault(vault_program, vault.pubkey(), payer, dex, portfolio, authority, fee, core, amm, bump,
        0, 0, POS_SCALE, &[market_id]);
    send_ok(&mut e.svm, init, &e.payer, &[&e.payer, &vault]);

    let ctx = Keypair::new();
    let init = ix_init_oracle_amm(amm, ctx.pubkey(), portfolio, core, feed, market, adapter.pubkey(), 0, 1, market_id,
        10, 5, 15, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(FEED_ID));
    needs_lamports(&mut e, &ctx, amm, ORACLE_AMM_SIZE, init, &[]);

    let bind = ix_set_pv_matcher(vault_program, vault.pubkey(), payer, portfolio, authority, core,
        Some(ctx.pubkey()), None);
    send_all(&mut e.svm, &[bind], &e.payer, &[&e.payer, &vault]).unwrap();
}


/// Price feeds: an adapter pins the owner of its feed accounts, and the AMM context checks its feed against the adapter. A feed
/// without lamports can come back at the same address with another owner.
#[test]
fn feeds_need_lamports() {
    let mut e = env();
    let adapter_program = add(&mut e, "oracle_adapter.so");
    let amm = add(&mut e, "oracle_amm_matcher.so");
    let (core, dex, mint) = (e.prog_id, e.dex, e.mint);
    let admin = e.admin.insecure_clone();
    let feed = pyth_feed(&mut e);
    let feed_owner = e.svm.get_account(&feed).unwrap().owner;
    let (adapter, ghost) = (create_prog_acc_kp(&mut e.svm, &adapter_program, ADP_SIZE), Keypair::new());
    let (oracle, bump) = Address::find_program_address(&[b"orac", adapter.pubkey().as_ref()], &adapter_program);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 500, 1000, 600, 50, 0, 100, 1_000_000 * POS_SCALE);
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    let market_id = read_u64(&e.svm, &market, MKT_MARKET_ID);
    let init = |feeds: &[Address]| {
        let mut data = vec![0u8; 60];
        (data[1], data[2], data[3]) = (bump, 1, 1);
        data[4..12].copy_from_slice(&60u64.to_le_bytes());
        data[12..20].copy_from_slice(&100u64.to_le_bytes());
        data[28..60].copy_from_slice(&FEED_ID);
        let mut accounts = vec![AccountMeta::new(adapter.pubkey(), true)];
        accounts.extend([admin.pubkey(), core, market].iter().chain(feeds).map(|k| AccountMeta::new_readonly(*k, false)));
        Instruction::new_with_bytes(adapter_program, &data, accounts)
    };
    let refused = Err("InstructionError(2, AccountNotRentExempt)".to_string());
    let [allocate, assign] = blank_unfunded(ghost.pubkey(), feed_owner, 133);
    for feeds in [vec![ghost.pubkey()], vec![feed, ghost.pubkey()]] {
        let attack = [allocate.clone(), assign.clone(), init(&feeds)];
        assert_eq!(send_all(&mut e.svm, &attack, &e.payer, &[&e.payer, &ghost, &adapter]), refused, "{} feeds", feeds.len());
    }

    // The adapter pins `ghost` while it is funded; then the account is gone and comes back without lamports.
    let funded = e.svm.get_account(&feed).unwrap();
    e.svm.set_account(ghost.pubkey(), funded).unwrap();
    send_all(&mut e.svm, &[init(&[ghost.pubkey()])], &e.payer, &[&e.payer, &adapter]).unwrap();
    let portfolio = create_prog_acc(&mut e.svm, &core, PFL_SIZE);
    let ctx = create_prog_acc_kp(&mut e.svm, &amm, ORACLE_AMM_SIZE);
    let bind = ix_init_oracle_amm(amm, ctx.pubkey(), portfolio, core, ghost.pubkey(), market, adapter.pubkey(), 0, 1, market_id,
        10, 5, 15, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(FEED_ID));
    let funded = e.svm.get_account(&ghost.pubkey()).unwrap();
    e.svm.set_account(ghost.pubkey(), Account { lamports: 0, data: vec![], owner: SYSTEM_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    assert_eq!(send_all(&mut e.svm, &[allocate, assign, bind.clone()], &e.payer, &[&e.payer, &ghost, &ctx]), refused, "AMM feed");
    e.svm.set_account(ghost.pubkey(), funded).unwrap();
    send_all(&mut e.svm, &[bind], &e.payer, &[&e.payer, &ctx]).unwrap();
}

/// W (honest, long 100) wins against L (honest, short 100) when the price rises 15%. In the same market an attacker holds R long
/// `dust` against `C`: C is a ghost portfolio (gone after the tx, `ghost=true`) or a funded trader (control). R's gain is booked as
/// owed but C's loss never reaches the pool. Returns (the attacker's transaction, W capital before and after, W's unpaid gain plus the pool shortfall, ResolveMarket).
fn run_dust(ghost: bool, dust: u64, deposit: u64) -> (Result<(), String>, u64, u64, u64, Result<(), String>) {
    let mut e = BoringEnv::new(&load_elf("percolator.so"));
    let m = e.create_market(100 * POS_SCALE, 50, 1000, 500, 0, 0, 100);
    let w = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let l = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let r = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    e.touch_oracle(m);
    e.trade(m, &w, &l, 0, 100 * POS_SCALE);
    let dust_atoms = dust;
    let mut ghost_key: Option<Address> = None;
    let mut ctl: Option<Address> = None;
    let tr = if ghost {
        let owner = Keypair::new();
        e.svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut e.svm, &e.mint, &owner.pubkey(), deposit);
        let g = Keypair::new();
        let [alloc, assign] = blank_unfunded(g.pubkey(), e.prog_id, PFL_SIZE);
        let ixs = [
            alloc,
            assign,
            ix_init_portfolio(e.prog_id, e.dex, g.pubkey(), owner.pubkey()),
            ix_deposit_collateral(e.prog_id, e.dex, g.pubkey(), owner.pubkey(), tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, deposit),
            ix_trade(e.prog_id, e.dex, m, r.pfl, r.kp.pubkey(), g.pubkey(), owner.pubkey(), 0, dust_atoms),
        ];
        ghost_key = Some(g.pubkey());
        try_send(&ixs, &[&g, &owner, &r.kp], &mut e)
    } else {
        let c = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        let ix = ix_trade(e.prog_id, e.dex, m, r.pfl, r.kp.pubkey(), c.pfl, c.kp.pubkey(), 0, dust_atoms);
        ctl = Some(c.pfl);
        try_send(&[ix], &[&r.kp, &c.kp], &mut e)
    };
    let cap0 = e.capital(&w);
    e.update_oracle(m, 115 * POS_SCALE, 0, 0);
    // losers first, then the attacker's R (books its owed gain), then W
    let _ = try_send(&[ix_refresh_leg(e.prog_id, e.dex, m, l.pfl, false)], &[], &mut e);
    if let Some(cp) = ctl {
        let _ = try_send(&[ix_refresh_leg(e.prog_id, e.dex, m, cp, false)], &[], &mut e); // control: the funded loser pays in
    }
    let _ = try_send(&[ix_refresh_leg(e.prog_id, e.dex, m, r.pfl, false)], &[], &mut e);
    let _ = try_send(&[ix_refresh_leg(e.prog_id, e.dex, m, w.pfl, false)], &[], &mut e);
    let short = read_u64(&e.svm, &m, MKT_TOTAL_POS_PNL).saturating_sub(read_u64(&e.svm, &m, MKT_REALIZED_POOL));
    let unpaid = leg_pnl(&e, w.pfl, m);
    let cap1 = e.capital(&w);
    // wind down, clear every real leg, then try to resolve
    e.advance_slot(60);
    let _ = try_send(&[ix_start_wind_down(e.prog_id, m, e.payer.pubkey())], &[], &mut e);
    for p in [w.pfl, l.pfl, r.pfl].into_iter().chain(ctl) {
        let _ = try_send(&[ix_clear_dead_leg(e.prog_id, e.dex, m, p)], &[], &mut e);
    }
    let cl = match ghost_key {
        Some(g) => try_send(&[ix_clear_dead_leg(e.prog_id, e.dex, m, g)], &[], &mut e),
        None => Ok(()),
    };
    let rs = try_send(&[ix_resolve_market(e.prog_id, e.dex, m)], &[], &mut e);
    let _ = cl;
    (tr, cap0, cap1, unpaid + short, rs)
}


/// W's $1,500 gain is paid and the market closes, whether R's counterpart is funded or the attacker tried to use a portfolio
/// without lamports. Before the check, a position of 0.0001 against such a portfolio (about 1 cent) stopped both.
#[test]
fn a_vanishing_portfolio_cannot_block_an_honest_winner() {
    for (ghost, dust, deposit) in [(false, POS_SCALE / 100, 2_000 * POS_SCALE), (true, POS_SCALE / 100, 2_000 * POS_SCALE), (true, POS_SCALE / 10_000, POS_SCALE / 100)] {
        let (attack, before, after, unpaid, resolve) = run_dust(ghost, dust, deposit);
        let want = if ghost { Err("InstructionError(2, AccountNotRentExempt)".to_string()) } else { Ok(()) };
        assert_eq!(after.saturating_sub(before), 1_500 * POS_SCALE, "ghost {ghost}, position {dust}: W must be paid; unpaid {unpaid}, attack {attack:?}, resolve {resolve:?}");
        assert_eq!((attack, unpaid, resolve), (want, 0, Ok(())));
    }
}

#[test]
fn insurance_receipt_needs_lamports() {
    let mut e = env();
    let insurance = add(&mut e, "insurance_module.so");
    let (market, pool) = e.create_market_with_ins_module(insurance, 160, 100 * POS_SCALE, 10, 1000, 500, 100, 50, 400, None);
    let depositor = e.create_trader(200 * POS_SCALE, 0);
    let receipt = Keypair::new();
    let deposit = ix_ins_deposit_signed(insurance, pool, receipt.pubkey(), depositor.kp.pubkey(), e.dex, market, depositor.tok,
        e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 100 * POS_SCALE);
    needs_lamports(&mut e, &receipt, insurance, INS_REC_SIZE, deposit, &[&depositor.kp]);
    assert_eq!(read_u64(&e.svm, &receipt.pubkey(), INS_REC_SHARES), 100 * POS_SCALE - DEAD_INS_SHARES);
}

fn try_send(ixs: &[Instruction], extra: &[&Keypair], e: &mut BoringEnv) -> Result<(), String> {
    let mut signers = vec![&e.payer];
    signers.extend_from_slice(extra);
    send_all(&mut e.svm, ixs, &e.payer, &signers)
}

fn leg_pnl(e: &BoringEnv, pfl: Address, mkt: Address) -> u64 {
    let mid = read_u64(&e.svm, &mkt, MKT_MARKET_ID);
    (0..8usize).map(|slot| 144 + slot * 104).find(|b| read_u8(&e.svm, &pfl, *b) != 0 && read_u64(&e.svm, &pfl, b + 8) == mid)
        .map_or(0, |b| read_u64(&e.svm, &pfl, b + 64))
}
