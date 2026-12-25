//! Repro: Agave `Clock.unix_timestamp` lag > 30 s (from `MAX_ALLOWABLE_DRIFT_PERCENTAGE_SLOW_V2 = 150`
//! after an outage near epoch start or sustained > 500 ms/slot congestion) locks out live Pyth feeds
//! (`seePyth` sets `dated = false`), lets attackers replay stale Hermes VAAs at `age = 0` against
//! PropAMM LPs, enables `StartWindDown` on live Pyth markets, and forces `EwmaOracle` into drift.
use super::*;
use crate::amm::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const DISC_PYTH_V2: u64 = 0xCDF47E9D6323F122;
const ADAPTER_SIZE: usize = 464;
const EWO_SIZE: usize = 264;
const FEED_PYTH_V2: u8 = 1;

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

fn ix_init_pyth_adapter(
    adapter_prog: Address, adapter: Address, orac_auth: Address, core: Address, mkt: Address,
    feed: Address, max_feed_age: u64, max_conf_bps: u64, feed_id: [u8; 32],
) -> Instruction {
    let mut data = vec![0u8; 101];
    data[0] = 0;
    data[1] = 0;
    data[2] = FEED_PYTH_V2;
    data[4..12].copy_from_slice(&max_feed_age.to_le_bytes());
    data[12..20].copy_from_slice(&max_conf_bps.to_le_bytes());
    data[20..52].copy_from_slice(&feed_id);
    Instruction {
        program_id: adapter_prog,
        accounts: vec![
            AccountMeta::new(adapter, true),
            AccountMeta::new_readonly(orac_auth, false),
            AccountMeta::new_readonly(core, false),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(feed, false),
        ],
        data,
    }
}

fn ix_adapter_record(adapter_prog: Address, adapter: Address, feed: Address) -> Instruction {
    Instruction {
        program_id: adapter_prog,
        accounts: vec![AccountMeta::new(adapter, false), AccountMeta::new_readonly(feed, false)],
        data: vec![2, FEED_PYTH_V2],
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

#[test]
fn pyth_clock_lag_locks_out_live_keepers_and_drains_propamm() {
    let real_utc: i64 = 1_760_000_090;
    let fid = [0x44; 32];

    let run_case = |clock_lag_secs: i64| -> (bool, bool, u64) {
        let mut w = World::new();
        let adp_prog = Address::new_unique();
        let amm_prog = Address::new_unique();
        w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
        w.svm.add_program(amm_prog, &elf("propamm.so")).unwrap();
        let feed_owner = Address::new_unique();

        set_clock(&mut w.svm, 10_000, real_utc - 60);
        let feed = create_prog_acc(&mut w.svm, &feed_owner, 133);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 100 * U as i64, 0, real_utc - 60, 10_000));

        let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
        let adp = adp_kp.pubkey();
        let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let terms = Terms { im_bps: 1500, mm_bps: 500, max_staleness: 200, ..w.terms() };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
        w.markets.push(mkt);

        w.send(ix_init_pyth_adapter(adp_prog, adp, orac_auth, w.core, mkt, feed, 30, 100, fid), &[&adp_kp]).unwrap();
        set_clock(&mut w.svm, 10_001, real_utc - 60);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 100 * U as i64, 0, real_utc - 60, 10_001));
        w.send_all(&[
            ix_adapter_record(adp_prog, adp, feed),
            ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
        ], &[]).unwrap();

        // Alice (LP): maxAge = 30 s, halfSpread = 5 bps, staleCentiBps = 200 (2 bps/s)
        let alice = w.owner(5_000 * U);
        let ctx_kp = create_prog_acc_kp(&mut w.svm, &amm_prog, PROP_AMM_SIZE);
        let mid = w.of_market(mkt, "marketId");
        w.send(
            ix_init_prop_amm(amm_prog, ctx_kp.pubkey(), alice.kp.pubkey(), 0, 5, 0, 100 * U,
                &[mid], adp_prog, &[adp], 30, 200),
            &[&alice.kp, &ctx_kp],
        ).unwrap();
        let amm = Amm { program: amm_prog, context: ctx_kp.pubkey(), owner: alice };
        w.send(ix_set_portfolio_matcher(w.core, amm.owner.pfl, amm.owner.kp.pubkey(), Some(amm.context)),
            &[&amm.owner.kp]).unwrap();
        let bob = w.owner(5_000 * U);

        // 60 s later, real spot = $108; Clock.unix_timestamp = real_utc - clock_lag_secs
        let slot = 10_010;
        let chain_ts = real_utc - clock_lag_secs;
        set_clock(&mut w.svm, slot, chain_ts);

        // Honest keeper posts brand-new live Pyth VAA ($108, publish_time = real_utc)
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 108 * U as i64, 0, real_utc, slot));
        w.send(ix_adapter_record(adp_prog, adp, feed), &[]).unwrap();
        let live_note_ok = w.send(note_ix(&amm, adp, 0), &[]).is_ok();

        // Bob posts 60-second-old Hermes VAA ($100, publish_time = real_utc - 60)
        set_clock(&mut w.svm, slot + 1, chain_ts);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 100 * U as i64, 0, real_utc - 60, slot + 1));
        let trade_ok = w.send_all(&[
            ix_adapter_record(adp_prog, adp, feed),
            note_ix(&amm, adp, 0),
            fill_ix(&w, &amm, &bob, &[buy(mkt, 100 * U)]),
        ], &[&bob.kp]).is_ok();
        let exec = if trade_ok {
            u64::from_le_bytes(w.data(amm.context)[16..24].try_into().unwrap())
        } else {
            0
        };
        (live_note_ok, trade_ok, exec)
    };

    let (ctrl_live, ctrl_trade, ctrl_exec) = run_case(0);
    let (atk_live, atk_trade, atk_exec) = run_case(90);
    let ctrl_loss = (108 * U).saturating_sub(ctrl_exec) * 100;
    let atk_loss = (108 * U).saturating_sub(atk_exec) * 100;
    println!("[POST2-PROPAMM] Control (lag=0s):  live_$108_note={ctrl_live}, exec=${:.4}, Alice loss=${:.2}",
        ctrl_exec as f64 / U as f64, ctrl_loss as f64 / U as f64);
    println!("[POST2-PROPAMM] Attack  (lag=90s): live_$108_note={atk_live}, stale_60s_exec=${:.4}, Alice loss=${:.2}",
        atk_exec as f64 / U as f64, atk_loss as f64 / U as f64);
    assert!(ctrl_live && ctrl_trade && ctrl_exec == 108_050_000 && ctrl_loss == 0);
    assert!(!atk_live && atk_trade && atk_exec == 100_050_000 && atk_loss == 795 * U);
}

#[test]
fn pyth_clock_lag_bricks_live_adapter_winddown_and_forces_ewma_drift() {
    let real_utc: i64 = 1_760_000_000;
    let fid = [0x55; 32];

    // Part A: OracleAdapter + Core under lag = 35 s -> live Pyth rejected -> StartWindDown kills live market
    let run_adapter = |lag_secs: i64| -> (bool, u64) {
        let mut w = World::new();
        let adp_prog = Address::new_unique();
        w.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
        let feed_owner = Address::new_unique();
        set_clock(&mut w.svm, 10_000, real_utc);

        let feed = create_prog_acc(&mut w.svm, &feed_owner, 133);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 100 * U as i64, 0, real_utc, 10_000));
        let adp_kp = create_prog_acc_kp(&mut w.svm, &adp_prog, ADAPTER_SIZE);
        let adp = adp_kp.pubkey();
        let (orac_auth, _) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let terms = Terms { max_staleness: 50, ..w.terms() };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, orac_auth, &terms);
        w.markets.push(mkt);
        w.send(ix_init_pyth_adapter(adp_prog, adp, orac_auth, w.core, mkt, feed, 60, 100, fid), &[&adp_kp]).unwrap();

        set_clock(&mut w.svm, 10_001, real_utc);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 100 * U as i64, 0, real_utc, 10_001));
        w.send_all(&[
            ix_adapter_record(adp_prog, adp, feed),
            ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
        ], &[]).unwrap();

        // 51 slots later (~11 s at 216 ms/slot), live Pyth publishes $102 at real_utc + 11
        let t_now = real_utc + 11;
        set_clock(&mut w.svm, 10_052, t_now - lag_secs);
        set_record(&mut w, feed, feed_owner, make_pyth(fid, 102 * U as i64, 0, t_now, 10_052));
        let crank_ok = w.send_all(&[
            ix_adapter_record(adp_prog, adp, feed),
            ix_adapter_crank(adp_prog, adp, mkt, orac_auth, w.core),
        ], &[]).is_ok();
        let _ = w.send(w.market_ix(START_WIND_DOWN, mkt), &[]);
        (crank_ok, w.of_market(mkt, "status"))
    };

    let (ctrl_crank, ctrl_status) = run_adapter(0);
    let (atk_crank, atk_status) = run_adapter(35);
    println!("[POST2-ADAPTER] Control (lag=0s):  crank_ok={ctrl_crank}, status={ctrl_status} (0=ACTIVE)");
    println!("[POST2-ADAPTER] Attack  (lag=35s): crank_ok={atk_crank}, status={atk_status} (1=WINDDOWN)");
    assert!(ctrl_crank && ctrl_status == ACTIVE);
    assert!(!atk_crank && atk_status == WINDING_DOWN);

    // Part B: EwmaOracle (Pyth) under lag = 35 s -> forced into after-hours drift DOWN while live Pyth is $105 UP
    let run_ewma = |lag_secs: i64| -> u64 {
        let mut w = World::new();
        let ewo = Address::new_unique();
        w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
        let publisher = Address::new_unique();
        set_clock(&mut w.svm, 10_000, real_utc);

        let live = create_prog_acc(&mut w.svm, &publisher, 133);
        set_record(&mut w, live, publisher, make_pyth(fid, 100 * U as i64, 0, real_utc, 10_000));
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let funding_cfg = pack_funding_cfg(100, 500, 80, 1800);
        let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg, max_staleness: 200, ..w.terms() };
        let mkt = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
        w.markets.push(mkt);

        let mut init_d = vec![0, FEED_PYTH_V2];
        for n in [300u64, 60, 500, 72_000, 10_000] { init_d.extend(n.to_le_bytes()); }
        init_d.extend(fid);
        w.send(Instruction {
            program_id: ewo,
            accounts: vec![
                AccountMeta::new(cfg, true), AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(w.core, false), AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(live, false),
            ],
            data: init_d,
        }, &[&kp]).unwrap();

        let core = w.core;
        let crank_ix = || Instruction {
            program_id: ewo,
            accounts: vec![
                AccountMeta::new(cfg, false), AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(live, false), AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(core, false),
            ],
            data: vec![1, FEED_PYTH_V2],
        };
        set_clock(&mut w.svm, 10_001, real_utc);
        set_record(&mut w, live, publisher, make_pyth(fid, 100 * U as i64, 0, real_utc, 10_001));
        w.send(crank_ix(), &[]).unwrap();

        let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
        w.send(w.trade_ix(mkt, &ann, &bob, 10 * U, 96 * U), &[&ann.kp, &bob.kp]).unwrap();

        let t_now = real_utc + 10;
        set_clock(&mut w.svm, 10_100, t_now - lag_secs);
        set_record(&mut w, live, publisher, make_pyth(fid, 105 * U as i64, 0, t_now, 10_100));
        w.send(crank_ix(), &[]).unwrap();
        w.of_market(mkt, "markPrice")
    };

    let ctrl_mark = run_ewma(0);
    let lag_mark = run_ewma(35);
    println!("[POST2-EWMA] Control (lag=0s):  mark=${:.4} (UP toward live $105)", ctrl_mark as f64 / U as f64);
    println!("[POST2-EWMA] Attack  (lag=35s): mark=${:.4} (DRIFTED DOWN!)", lag_mark as f64 / U as f64);
    assert!(ctrl_mark > 100 * U);
    assert!(lag_mark < 100 * U);
}
