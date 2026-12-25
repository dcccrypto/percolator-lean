//! Repro: slot-only freshness & expiry survive a multi-hour Solana outage restart
//! (`slot += 1`, `unix_timestamp += 17,895 s`, measured on mainnet Feb 6, 2024:
//! slot 246464042 = 1707213181 -> slot 246464043 = 1707231076).
use super::*;
use crate::amm::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const DISC_PYTH_V2: u64 = 0xCDF47E9D6323F122;
const DISC_CHAINLINK: u64 = 0x754981804245B360;
const DISC_SWITCHBOARD: u64 = 0x28DBD70AC46C1BC4;
const ADAPTER_SIZE: usize = 464;
const EWO_SIZE: usize = 264;

const FEED_PYTH_V2: u8 = 1;
const FEED_CHAINLINK: u8 = 2;
const FEED_SWITCHBOARD: u8 = 3;

// Real mainnet Feb 6, 2024 outage (measured via getBlockTime):
const HALT_SLOT: u64 = 246_464_042;
const HALT_UNIX: i64 = 1_707_213_181; // 2024-02-06 09:53:01 UTC
const RESTART_SLOT: u64 = 246_464_043;
const RESTART_UNIX: i64 = 1_707_231_076; // 2024-02-06 14:51:16 UTC (+17,895 s)

fn set_clock(svm: &mut LiteSVM, slot: u64, unix_timestamp: i64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    clock.unix_timestamp = unix_timestamp;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

fn make_pyth(feed_id: [u8; 32], price_e6: i64, conf_e6: u64, publish_time: i64, posted_slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&DISC_PYTH_V2.to_le_bytes());
    d[40] = 1;
    d[41..73].copy_from_slice(&feed_id);
    d[73..81].copy_from_slice(&price_e6.to_le_bytes());
    d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
    d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    d[93..101].copy_from_slice(&publish_time.to_le_bytes());
    d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
    d
}

/// Chainlink OCR2 `Transmissions` (8 decimals). Offset +8 inside the 48-byte Transmission
/// holds the on-chain Unix `timestamp: u64` (verified on mainnet SOL/USD CH31Xns...),
/// which `seeChainlink` (`Feed.lean:77-99`) ignores.
fn make_chainlink(price_e6: u64, entry_slot: u64, entry_unix: u64, round: u32) -> Vec<u8> {
    let mut d = vec![0u8; 248];
    d[0..8].copy_from_slice(&DISC_CHAINLINK.to_le_bytes());
    d[8] = 2;
    d[138] = 8;
    d[143..147].copy_from_slice(&round.to_le_bytes());
    d[148..152].copy_from_slice(&1u32.to_le_bytes());
    d[152..156].copy_from_slice(&1u32.to_le_bytes());
    d[200..208].copy_from_slice(&entry_slot.to_le_bytes());
    d[208..216].copy_from_slice(&entry_unix.to_le_bytes());
    let answer_i128: i128 = (price_e6 as i128) * 100;
    d[216..232].copy_from_slice(&answer_i128.to_le_bytes());
    d
}

fn make_switchboard(price_e6: u64, res_slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 2392];
    d[0..8].copy_from_slice(&DISC_SWITCHBOARD.to_le_bytes());
    let val_i128: i128 = (price_e6 as i128) * 1_000_000_000_000i128;
    d[2264..2280].copy_from_slice(&val_i128.to_le_bytes());
    d[2280..2296].copy_from_slice(&0i128.to_le_bytes());
    d[2360] = 5;
    d[2368..2376].copy_from_slice(&res_slot.to_le_bytes());
    d
}

fn ix_init_adapter(
    adapter_prog: Address, adapter: Address, orac_auth: Address, core: Address, mkt: Address,
    feed: Address, quote_feed: Option<Address>, feed_type: u8, quote_feed_type: u8,
    max_feed_age: u64, max_conf_bps: u64, feed_id: [u8; 32], quote_feed_id: [u8; 32],
) -> Instruction {
    let has_quote = quote_feed.is_some();
    let mut data = vec![0u8; 101];
    data[0] = 0;
    data[1] = has_quote as u8;
    data[2] = feed_type;
    data[3] = if has_quote { quote_feed_type } else { 0 };
    data[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    data[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    data[20..52].copy_from_slice(&feed_id);
    data[52..84].copy_from_slice(&quote_feed_id);
    let mut accounts = vec![
        AccountMeta::new(adapter, true),
        AccountMeta::new_readonly(orac_auth, false),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(feed, false),
    ];
    if let Some(qf) = quote_feed {
        accounts.push(AccountMeta::new_readonly(qf, false));
    }
    Instruction { program_id: adapter_prog, accounts, data }
}

fn ix_adapter_record(adapter_prog: Address, adapter: Address, feed: Address, format: u8, is_quote: bool) -> Instruction {
    Instruction {
        program_id: adapter_prog,
        accounts: vec![AccountMeta::new(adapter, false), AccountMeta::new_readonly(feed, false)],
        data: vec![2, format + if is_quote { 4 } else { 0 }],
    }
}

fn ix_adapter_crank(adapter_prog: Address, adapter: Address, mkt: Address, orac_auth: Address, core: Address) -> Instruction {
    Instruction {
        program_id: adapter_prog,
        accounts: vec![
            AccountMeta::new_readonly(adapter, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(orac_auth, false),
            AccountMeta::new_readonly(core, false),
        ],
        data: vec![1],
    }
}

fn place_limit_with_expiry(
    w: &mut World, book: &Amm, place: u8, mkt: Address, buys: bool, units: u64, price: u64, expiry_slot: u64,
) {
    let mut data = vec![1, place, 0, buys as u8, 0, 0xFF];
    for word in [w.of_market(mkt, "marketId"), price, 0, units, expiry_slot, 0] {
        data.extend(word.to_le_bytes());
    }
    let owner = book.owner.kp.pubkey();
    let accounts = vec![AccountMeta::new(book.context, false), AccountMeta::new_readonly(owner, true)];
    w.send(Instruction { program_id: book.program, accounts, data }, &[&book.owner.kp]).unwrap();
}

#[test]
fn propamm_chainlink_switchboard_outage_drain_even_at_max_age_1() {
    let fid = [0x22; 32];
    let run_case = |kind: u8, max_age: u64| -> (Result<u64, String>, u64) {
        let mut w = World::new();
        let adp_prog = Address::new_unique();
        let amm_prog = Address::new_unique();
        w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
        w.svm.add_program(amm_prog, &elf("propamm.so")).unwrap();
        let feed_owner = Address::new_unique();
        set_clock(&mut w.svm, HALT_SLOT - 1, HALT_UNIX);

        let feed_size = match kind { FEED_PYTH_V2 => 133, FEED_CHAINLINK => 248, _ => 2392 };
        let feed = create_prog_acc(&mut w.svm, &feed_owner, feed_size);
        let write_feed = |w: &mut World, price: u64, slot: u64, unix: i64, round: u32| {
            let data = match kind {
                FEED_PYTH_V2 => make_pyth(fid, price as i64, 0, unix, slot),
                FEED_CHAINLINK => make_chainlink(price, slot, unix as u64, round),
                _ => make_switchboard(price, slot),
            };
            set_record(w, feed, feed_owner, data);
        };
        write_feed(&mut w, 100 * U, HALT_SLOT - 1, HALT_UNIX, 1);

        let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
        let adp = adp_kp.pubkey();
        let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let terms = Terms { max_staleness: 50, ..w.terms() };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
        w.markets.push(mkt);

        w.send(
            ix_init_adapter(adp_prog, adp, orac_auth, w.core, mkt, feed, None,
                kind, 0, 60, 100, if kind == FEED_PYTH_V2 { fid } else { [0; 32] }, [0; 32]),
            &[&adp_kp],
        ).unwrap();

        // Last pre-outage crank & note at HALT_SLOT ($100)
        set_clock(&mut w.svm, HALT_SLOT, HALT_UNIX);
        write_feed(&mut w, 100 * U, HALT_SLOT, HALT_UNIX, 2);
        w.send_all(&[
            ix_adapter_record(adp_prog, adp, feed, kind, false),
            ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
        ], &[]).unwrap();

        let alice = w.owner(5_000 * U);
        let ctx_kp = create_prog_acc_kp(&mut w.svm, &amm_prog, PROP_AMM_SIZE);
        let mid = w.of_market(mkt, "marketId");
        w.send(
            ix_init_prop_amm(amm_prog, ctx_kp.pubkey(), alice.kp.pubkey(), 0, 5, 0, 100 * U,
                &[mid], adp_prog, &[adp], max_age, 200),
            &[&alice.kp, &ctx_kp],
        ).unwrap();
        let amm = Amm { program: amm_prog, context: ctx_kp.pubkey(), owner: alice };
        w.send(ix_set_portfolio_matcher(w.core, amm.owner.pfl, amm.owner.kp.pubkey(), Some(amm.context)),
            &[&amm.owner.kp]).unwrap();
        w.send(note_ix(&amm, adp, 0), &[]).unwrap();

        let bob = w.owner(5_000 * U);

        // 4h 58m 15s Solana outage (Feb 6, 2024): spot moves $100 -> $112 (+12%).
        // Chain restarts at RESTART_SLOT = HALT_SLOT + 1, unix = HALT_UNIX + 17,895.
        // Bob does not even need AdapterRecord or Note; pre-outage noted price fills directly!
        set_clock(&mut w.svm, RESTART_SLOT, RESTART_UNIX);
        let res = w.send(fill_ix(&w, &amm, &bob, &[buy(mkt, 100 * U)]), &[&bob.kp]);
        match res {
            Ok(_) => {
                let exec_price = u64::from_le_bytes(w.data(amm.context)[16..24].try_into().unwrap());
                (Ok(exec_price), (112 * U - exec_price) * 100)
            }
            Err(e) => (Err(e), 0),
        }
    };

    let (pyth_res, pyth_loss) = run_case(FEED_PYTH_V2, 5);
    let (cl1_res, cl1_loss) = run_case(FEED_CHAINLINK, 1);
    let (sb1_res, sb1_loss) = run_case(FEED_SWITCHBOARD, 1);
    println!("[POST1-PROPAMM] Control Pyth (maxAge=5s):        res={pyth_res:?}, Alice loss=${:.2}", pyth_loss as f64 / U as f64);
    println!("[POST1-PROPAMM] Attack  Chainlink (maxAge=1):    exec=${:.4}, Alice loss=${:.2}", cl1_res.clone().unwrap() as f64 / U as f64, cl1_loss as f64 / U as f64);
    println!("[POST1-PROPAMM] Attack  Switchboard (maxAge=1):  exec=${:.4}, Alice loss=${:.2}", sb1_res.clone().unwrap() as f64 / U as f64, sb1_loss as f64 / U as f64);
    assert!(pyth_res.is_err());
    assert_eq!(cl1_res.unwrap(), 100_070_000);
    assert_eq!(sb1_res.unwrap(), 100_070_000);
    assert_eq!(cl1_loss, 1_193 * U);
}

#[test]
fn limitbook_expired_order_swept_after_outage_even_after_first_crank() {
    let run_lb = |is_outage: bool, crank_first: bool, ttl_slots: u64| -> (Result<(), String>, u64) {
        let mut w = World::new();
        let lb_prog = Address::new_unique();
        w.svm.add_program(lb_prog, &elf("limit_book.so")).unwrap();
        set_clock(&mut w.svm, HALT_SLOT - 1, HALT_UNIX);
        let terms = Terms { max_move_bps: 5, max_staleness: 50, ..w.terms() }; // live maxMoveBps = 5
        let mkt = w.market_with(&terms); // lastOracleSlot = HALT_SLOT
        let book = limit_book(&mut w, lb_prog, 5_000 * U);
        let bob = w.owner(5_000 * U);

        // Alice places a resting SELL order for 100 SOL @ $100.50 expiring in `ttl_slots`
        place_limit_with_expiry(&mut w, &book, 0, mkt, false, 100 * U, 100_500_000, HALT_SLOT + ttl_slots);

        // 4h 58m 15s passes; spot rallies +15% to $115.00
        if is_outage {
            set_clock(&mut w.svm, RESTART_SLOT, RESTART_UNIX);
            if crank_first {
                // Honest keeper cranks Core first at RESTART_SLOT (half of 5 bps = 2 bps -> $100.02)
                w.price(mkt, 100_020_000);
            }
        } else {
            // Control: normal 200ms slots elapsed over 17,895 s (~89,475 slots)
            set_clock(&mut w.svm, HALT_SLOT + 89_475, RESTART_UNIX);
        }
        let res = w.send(fill_ix(&w, &book, &bob, &[buy(mkt, 100 * U)]), &[&bob.kp]);
        match res {
            Ok(_) => (Ok(()), (115 * U - 100_500_000) * 100),
            Err(e) => (Err(e), 0),
        }
    };

    let (ctrl, ctrl_loss) = run_lb(false, false, 300);
    let (atk_no_crank, loss_no_crank) = run_lb(true, false, 300);
    let (atk_after_crank, loss_after_crank) = run_lb(true, true, 300);
    let (atk_ttl1, loss_ttl1) = run_lb(true, false, 1);
    println!("[POST1-LIMITBOOK] Control (normal slots):        ok={}, Alice loss=${:.2}", ctrl.is_ok(), ctrl_loss as f64 / U as f64);
    println!("[POST1-LIMITBOOK] Attack  (S+1, 60s TTL):        ok={}, Alice loss=${:.2}", atk_no_crank.is_ok(), loss_no_crank as f64 / U as f64);
    println!("[POST1-LIMITBOOK] Attack  (S+1, after crank):    ok={}, Alice loss=${:.2}", atk_after_crank.is_ok(), loss_after_crank as f64 / U as f64);
    println!("[POST1-LIMITBOOK] Attack  (S+1, 1-slot TTL!):    ok={}, Alice loss=${:.2}", atk_ttl1.is_ok(), loss_ttl1 as f64 / U as f64);
    assert!(ctrl.is_err());
    assert!(atk_no_crank.is_ok() && loss_no_crank == 1_450 * U);
    assert!(atk_after_crank.is_ok() && loss_after_crank == 1_450 * U);
    assert!(atk_ttl1.is_ok() && loss_ttl1 == 1_450 * U);
}

#[test]
fn mixed_ratio_and_ewma_chainlink_outage_staleness() {
    let eth_fid = [0xAA; 32];
    let sol_fid = [0xBB; 32];

    let run_ratio = |quote_is_chainlink: bool, max_move_bps: u64, cranks: usize| -> (bool, u64, u64, u64) {
        let mut w = World::new();
        let adp_prog = Address::new_unique();
        w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
        let feed_owner = Address::new_unique();
        set_clock(&mut w.svm, HALT_SLOT - 1, HALT_UNIX);

        let base_feed = create_prog_acc(&mut w.svm, &feed_owner, 133);
        let quote_feed = create_prog_acc(&mut w.svm, &feed_owner, if quote_is_chainlink { 248 } else { 133 });
        set_record(&mut w, base_feed, feed_owner, make_pyth(eth_fid, 3_000 * U as i64, 0, HALT_UNIX, HALT_SLOT - 1));
        if quote_is_chainlink {
            set_record(&mut w, quote_feed, feed_owner, make_chainlink(100 * U, HALT_SLOT - 1, HALT_UNIX as u64, 1));
        } else {
            set_record(&mut w, quote_feed, feed_owner, make_pyth(sol_fid, 100 * U as i64, 0, HALT_UNIX, HALT_SLOT - 1));
        }

        let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
        let adp = adp_kp.pubkey();
        let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let terms = Terms { im_bps: 1000, mm_bps: 600, liq_fee_bps: 50, max_move_bps, max_staleness: 200, ..w.terms() };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
        w.markets.push(mkt);

        let q_type = if quote_is_chainlink { FEED_CHAINLINK } else { FEED_PYTH_V2 };
        let q_fid = if quote_is_chainlink { [0u8; 32] } else { sol_fid };
        w.send(
            ix_init_adapter(adp_prog, adp, orac_auth, w.core, mkt, base_feed, Some(quote_feed),
                FEED_PYTH_V2, q_type, 60, 100, eth_fid, q_fid),
            &[&adp_kp],
        ).unwrap();

        set_clock(&mut w.svm, HALT_SLOT, HALT_UNIX);
        set_record(&mut w, base_feed, feed_owner, make_pyth(eth_fid, 3_000 * U as i64, 0, HALT_UNIX, HALT_SLOT));
        if quote_is_chainlink {
            set_record(&mut w, quote_feed, feed_owner, make_chainlink(100 * U, HALT_SLOT, HALT_UNIX as u64, 2));
        } else {
            set_record(&mut w, quote_feed, feed_owner, make_pyth(sol_fid, 100 * U as i64, 0, HALT_UNIX, HALT_SLOT));
        }
        w.send_all(&[
            ix_adapter_record(adp_prog, adp, base_feed, FEED_PYTH_V2, false),
            ix_adapter_record(adp_prog, adp, quote_feed, q_type, true),
            ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
        ], &[]).unwrap();

        let alice = w.owner(350 * U);
        let bob = w.owner(3_000 * U);
        w.trade(mkt, &alice, &bob, 100 * U).unwrap();

        // Outage: both ETH ($2,400) and SOL ($80) fall -20%, so true ETH/SOL ratio is still $30.00.
        let mut crank_ok = false;
        let mut slot = RESTART_SLOT;
        set_clock(&mut w.svm, slot, RESTART_UNIX);
        set_record(&mut w, base_feed, feed_owner, make_pyth(eth_fid, 2_400 * U as i64, 0, RESTART_UNIX, slot));
        for _ in 0..cranks {
            set_clock(&mut w.svm, slot, RESTART_UNIX + ((slot - RESTART_SLOT) as i64 / 5));
            if w.send_all(&[
                ix_adapter_record(adp_prog, adp, base_feed, FEED_PYTH_V2, false),
                ix_adapter_record(adp_prog, adp, quote_feed, q_type, true),
                ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
            ], &[]).is_ok() {
                crank_ok = true;
            }
            slot += 2;
        }
        let mark_after = w.of_market(mkt, "markPrice");
        let mut units = w.units(&alice, mkt);
        if crank_ok {
            w.keeper_if();
            if w.takeover(mkt, &alice, &bob).is_ok() || w.send(w.whole_portfolio_ix(vec![12], alice.pfl), &[]).is_ok() {
                units = w.units(&alice, mkt);
            }
        }
        (crank_ok, mark_after, units, w.money(&alice))
    };

    let (ctrl_ok, ctrl_mark, ctrl_units, ctrl_eq) = run_ratio(false, 100, 15);
    let (atk_ok, atk_mark, atk_units, atk_eq) = run_ratio(true, 100, 15);
    let (live5_ok, live5_mark, live5_units, _) = run_ratio(true, 5, 30);
    println!("[POST1-RATIO] Control (Pyth/Pyth):                ok={ctrl_ok}, mark=${:.2}, units={:.1}, eq=${:.2}",
        ctrl_mark as f64 / U as f64, ctrl_units as f64 / U as f64, ctrl_eq as f64 / U as f64);
    println!("[POST1-RATIO] Attack  (Pyth/CL, maxMove=100):     ok={atk_ok}, mark=${:.2}, units={:.1}, eq=${:.2}",
        atk_mark as f64 / U as f64, atk_units as f64 / U as f64, atk_eq as f64 / U as f64);
    println!("[POST1-RATIO] Attack  (Pyth/CL, maxMove=5, 60s):  ok={live5_ok}, mark=${:.2}, units={:.1}",
        live5_mark as f64 / U as f64, live5_units as f64 / U as f64);
    assert!(!ctrl_ok && ctrl_mark == 30 * U && ctrl_units == 100 * U);
    assert!(atk_ok && atk_mark < 27 * U && atk_units == 0);
    assert!(live5_ok && live5_mark < 29_600_000);

    // EwmaOracle (Chainlink) staleness reset at HALT_SLOT + 60
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    set_clock(&mut w.svm, HALT_SLOT - 1, HALT_UNIX);
    let cl = create_prog_acc(&mut w.svm, &publisher, 248);
    set_record(&mut w, cl, publisher, make_chainlink(100 * U, HALT_SLOT - 1, HALT_UNIX as u64, 1));
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1800);
    let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg, max_staleness: 50, ..w.terms() };
    let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(mkt);
    let mut init_d = vec![0, FEED_CHAINLINK];
    for n in [300u64, 60, 500, 72_000, 10_000] { init_d.extend(n.to_le_bytes()); }
    init_d.extend([0u8; 32]);
    w.send(Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, true), AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false), AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(cl, false),
        ],
        data: init_d,
    }, &[&kp]).unwrap();
    let core = w.core;
    let crank_ix = || Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false), AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(cl, false), AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(core, false),
        ],
        data: vec![1, FEED_CHAINLINK],
    };
    set_clock(&mut w.svm, HALT_SLOT, HALT_UNIX);
    set_record(&mut w, cl, publisher, make_chainlink(100 * U, HALT_SLOT, HALT_UNIX as u64, 2));
    w.send(crank_ix(), &[]).unwrap();
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(mkt, &ann, &bob, 10 * U).unwrap();
    set_clock(&mut w.svm, HALT_SLOT + 60, RESTART_UNIX + 12);
    w.send(crank_ix(), &[]).unwrap();
    assert_eq!(w.of_market(mkt, "lastOracleSlot"), HALT_SLOT + 60);
    println!("[POST1-EWMA] Chainlink EwmaOracle reset Core.lastOracleSlot={} using 5h-old price", HALT_SLOT + 60);
}
