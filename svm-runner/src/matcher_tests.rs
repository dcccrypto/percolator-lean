//! OracleAmmMatcher quotes while a market winds down or is haircut, on the certified ELFs.
use super::*;

const PYTH: Address = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const FEED_ID: [u8; 32] = [0x5a; 32];
const USD: u64 = POS_SCALE;
const PFL_TOTAL_LOCKED_MM_AT: usize = 16;
const PFL_CAPITAL_AT: usize = 88;
const PFL_TOTAL_IM_AT: usize = 104;

fn elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

struct Spread { base: u64, reduce: u64, skew: u64, max_inv: u64 }

/// One market at $100 whose price comes through the OracleAdapter from a Pyth account.
struct World {
    e: BoringEnv,
    adp_prog: Address,
    amm_prog: Address,
    adp: Address,
    orac: Address,
    feed: Address,
    mkt: Address,
    id: u64,
}

impl World {
    fn new(max_stale: u64, fee_bps: u64) -> World {
        let mut e = BoringEnv::new(&elf("percolator.so"));
        let (adp_prog, amm_prog) = (Keypair::new().pubkey(), Keypair::new().pubkey());
        e.svm.add_program(adp_prog, &elf("oracle_adapter.so")).unwrap();
        e.svm.add_program(amm_prog, &elf("oracle_amm_matcher.so")).unwrap();
        let mut clk: Clock = e.svm.get_sysvar();
        clk.unix_timestamp = clk.unix_timestamp.max(1_760_000_000);
        e.svm.set_sysvar(&clk);
        let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
        let adp = adp_kp.pubkey();
        let (orac, bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let feed = create_prog_acc(&mut e.svm, &PYTH, 133);
        let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        let ix = ix_create_market(e.prog_id, e.dex, mkt, e.mint, orac, e.admin.pubkey(), 100 * USD, 200, max_stale, 1000,
            500, 50, fee_bps, 75, 1_000_000 * USD);
        send_ok(&mut e.svm, ix, &e.payer, &[&e.payer, &e.admin]);
        e.markets.push(mkt);
        let id = read_u64(&e.svm, &mkt, MKT_MARKET_ID);
        let mut w = World { e, adp_prog, amm_prog, adp, orac, feed, mkt, id };
        w.publish(100 * USD);
        let mut data = vec![0u8; 60];
        data[1] = bump;
        data[2] = 1;
        data[4..12].copy_from_slice(&60u64.to_le_bytes());
        data[12..20].copy_from_slice(&100u64.to_le_bytes());
        data[28..60].copy_from_slice(&FEED_ID);
        let ix = Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new(adp, true), AccountMeta::new_readonly(w.e.admin.pubkey(), false),
            AccountMeta::new_readonly(w.e.prog_id, false), AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(feed, false),
        ], data };
        send_ok(&mut w.e.svm, ix, &w.e.payer, &[&w.e.payer, &adp_kp]);
        w
    }

    /// The feed says `price` now.
    fn publish(&mut self, price: u64) {
        let clk: Clock = self.e.svm.get_sysvar();
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&FEED_ID);
        d[73..81].copy_from_slice(&(price as i64).to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&clk.unix_timestamp.to_le_bytes());
        d[125..133].copy_from_slice(&clk.slot.to_le_bytes());
        let acc = Account { lamports: 10_000_000, data: d, owner: PYTH, executable: false, rent_epoch: 0 };
        self.e.svm.set_account(self.feed, acc).unwrap();
    }

    /// `slots` later the feed says `price` and the market is cranked.
    fn crank(&mut self, slots: u64, price: u64) {
        self.e.advance_slot(slots);
        self.publish(price);
        let ix = Instruction { program_id: self.adp_prog, accounts: vec![
            AccountMeta::new_readonly(self.adp, false), AccountMeta::new(self.mkt, false),
            AccountMeta::new_readonly(self.feed, false), AccountMeta::new_readonly(self.orac, false),
            AccountMeta::new_readonly(self.e.prog_id, false),
        ], data: vec![1] };
        self.send(&[ix], &[]).unwrap();
    }

    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        let mut all = vec![&self.e.payer];
        all.extend_from_slice(signers);
        send_ixs_try(&mut self.e.svm, ixs, &self.e.payer, &all)
    }

    /// A context of the matcher for `lp`; binding it to the portfolio is the caller's step.
    fn amm(&mut self, lp: Address, s: Spread) -> Address {
        let kp = create_prog_acc_kp(&mut self.e.svm, &self.amm_prog, ORACLE_AMM_SIZE);
        let ix = ix_init_oracle_amm(self.amm_prog, kp.pubkey(), lp, self.e.prog_id, self.feed, self.mkt, self.adp, 0, 1,
            self.id, s.base, s.reduce, s.skew, 5, 10_000, s.max_inv, s.max_inv, 10_000, 60, 100, Some(FEED_ID));
        self.send(&[ix], &[&kp]).unwrap();
        kp.pubkey()
    }

    fn trade(&self, t: (Address, Address), lp: Address, ctx: Address, mode: u8, long: bool, qty: u64) -> Instruction {
        let buys = (mode != 1) == long;
        ix_trade_with_matcher(self.e.prog_id, self.e.dex, self.mkt, t.0, t.1, lp, self.amm_prog, ctx, Some(self.feed), mode,
            long, qty, if buys { 130 * USD } else { 70 * USD })
    }

    fn refresh(&self, pfl: Address) -> Instruction {
        ix_refresh_leg(self.e.prog_id, self.e.dex, self.mkt, pfl, false)
    }

    fn value(&self, pfl: Address) -> u64 {
        read_u64(&self.e.svm, &pfl, PFL_CAPITAL_AT) + read_u64(&self.e.svm, &pfl, PFL_TOTAL_LOCKED_MM_AT)
    }
}

/// An LP that is long 10 (its whole limit) against `holder`, and a flat trader.
struct Inventory { w: World, lp: Address, ctx: Address, holder: (Address, Keypair), flat: (Address, Keypair) }

fn inventory() -> Inventory {
    let mut w = World::new(100, 10);
    let lp = w.e.create_trader(20_000 * USD, 20_000 * USD);
    let ctx = w.amm(lp.pfl, Spread { base: 60, reduce: 5, skew: 65, max_inv: 10 * USD });
    let bind = ix_set_portfolio_matcher(w.e.prog_id, lp.pfl, lp.kp.pubkey(), Some(ctx));
    w.send(&[bind], &[&lp.kp]).unwrap();
    let holder = w.e.create_trader(5_000 * USD, 5_000 * USD);
    let flat = w.e.create_trader(2_000 * USD, 2_000 * USD);
    let open = w.trade((holder.pfl, holder.kp.pubkey()), lp.pfl, ctx, 0, false, 10 * USD);
    w.send(&[open], &[&holder.kp]).unwrap();
    Inventory { w, lp: lp.pfl, ctx, holder: (holder.pfl, holder.kp), flat: (flat.pfl, flat.kp) }
}

impl Inventory {
    fn wind_down(&mut self) {
        self.w.e.advance_slot(105);
        self.w.publish(100 * USD);
        let ix = ix_start_wind_down(self.w.e.prog_id, self.w.mkt, self.w.e.payer.pubkey());
        self.w.send(&[ix], &[]).unwrap();
        assert_eq!(self.w.e.svm.get_account(&self.w.mkt).unwrap().data[MKT_STATUS], 1);
    }
}

#[test]
fn mode4_follows_the_same_rule_in_a_wind_down_as_under_adl() {
    // Control: in an active market the same mode 4 trade goes through.
    let mut i = inventory();
    i.w.crank(1, 100 * USD);
    let ixs = [i.w.refresh(i.lp), i.w.trade((i.flat.0, i.flat.1.pubkey()), i.lp, i.ctx, 4, true, 10 * USD)];
    i.w.send(&ixs, &[&i.flat.1]).expect("mode 4 in an active market");

    let mut i = inventory();
    i.wind_down();
    let (lp0, flat0) = (i.w.value(i.lp), i.w.value(i.flat.0));
    let ixs = [
        i.w.refresh(i.lp),
        i.w.trade((i.flat.0, i.flat.1.pubkey()), i.lp, i.ctx, 4, true, 10 * USD),
        ix_clear_dead_leg(i.w.e.prog_id, i.w.e.dex, i.w.mkt, i.flat.0),
    ];
    let err = i.w.send(&ixs, &[&i.flat.1]).expect_err("mode 4 in a wind-down");
    assert!(err.contains("InstructionError(1, Custom(600))"), "{err}");
    assert_eq!((i.w.value(i.lp), i.w.value(i.flat.0)), (lp0, flat0));
}

#[test]
fn a_close_in_a_wind_down_goes_through_at_no_cost_to_the_lp() {
    let mut i = inventory();
    i.wind_down();
    let (lp, holder) = (i.lp, i.holder.0);
    let fresh = [i.w.refresh(lp), i.w.refresh(holder)];
    i.w.send(&fresh, &[]).unwrap();
    let before = i.w.value(lp);
    let close = i.w.trade((holder, i.holder.1.pubkey()), lp, i.ctx, 1, false, 10 * USD);
    i.w.send(&[close], &[&i.holder.1]).expect("a holder can close in a wind-down");
    assert_eq!(read_u64(&i.w.e.svm, &holder, PFL_TOTAL_LOCKED_MM_AT), 0, "the position is closed");
    assert!(i.w.value(lp) >= before, "the LP had {before} and has {}", i.w.value(lp));
}

#[test]
fn volume_counters_stand_still_while_a_market_is_haircut() {
    let volume = |w: &World, ctx: Address| (read_u64(&w.e.svm, &ctx, AMM_TOTAL_VOLUME_QTY), read_u64(&w.e.svm, &ctx, AMM_TOTAL_VOLUME_NOTIONAL));
    let spread = || Spread { base: 20, reduce: 5, skew: 25, max_inv: 10 * USD };
    let mut w = World::new(500, 10);

    // Control: without a haircut a fill of 2 is counted as 2 by the next quote.
    let lp = w.e.create_trader(50_000 * USD, 50_000 * USD);
    let ctx = w.amm(lp.pfl, spread());
    let bind = ix_set_portfolio_matcher(w.e.prog_id, lp.pfl, lp.kp.pubkey(), Some(ctx));
    w.send(&[bind], &[&lp.kp]).unwrap();
    let taker = w.e.create_trader(5_000 * USD, 5_000 * USD);
    let t = (taker.pfl, taker.kp.pubkey());
    let ix = w.trade(t, lp.pfl, ctx, 0, false, 2 * USD);
    w.send(&[ix], &[&taker.kp]).unwrap();
    let ix = w.trade(t, lp.pfl, ctx, 1, false, 2 * USD);
    w.send(&[ix], &[&taker.kp]).unwrap();
    assert_eq!(volume(&w, ctx), (2 * USD, 200 * USD));

    // A bankrupt short of 90 out of 100 is closed against the longs, and the buffer keeps the market open: 10 of 100.
    let funder = Keypair::new();
    w.e.svm.airdrop(&funder.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut w.e.svm, &w.e.mint, &funder.pubkey(), 2_000 * USD);
    let ix = ix_deposit_buffer(w.e.prog_id, w.e.dex, w.mkt, funder.pubkey(), tok, w.e.mint, w.e.dex_vault, TOKEN_PROGRAM_ID, 2_000 * USD);
    w.send(&[ix], &[&funder]).unwrap();
    let long = w.e.create_trader(50_000 * USD, 50_000 * USD);
    let thin = w.e.create_trader(1_050 * USD, 1_050 * USD);
    let wide = w.e.create_trader(50_000 * USD, 50_000 * USD);
    for (short, qty) in [(&thin, 90 * USD), (&wide, 10 * USD)] {
        let ix = ix_trade(w.e.prog_id, w.e.dex, w.mkt, long.pfl, long.kp.pubkey(), short.pfl, short.kp.pubkey(), 0, qty);
        w.send(&[ix], &[&long.kp, &short.kp]).unwrap();
    }
    while read_u64(&w.e.svm, &w.mkt, MKT_MARK_PRICE) < 120 * USD { w.crank(2, 120 * USD); }
    let keep = create_tok_acc(&mut w.e.svm, &w.e.mint, &w.e.payer.pubkey(), 0);
    let ix = ix_liquidate(w.e.prog_id, w.e.dex, w.mkt, thin.pfl, keep, w.e.mint, w.e.dex_vault, TOKEN_PROGRAM_ID);
    w.send(&[ix], &[]).unwrap();
    assert_eq!(w.e.svm.get_account(&w.mkt).unwrap().data[MKT_STATUS], 0);
    assert_eq!((read_u64(&w.e.svm, &w.mkt, MKT_OI_LONG), read_u64(&w.e.svm, &w.mkt, MKT_RAW_BASIS_LONG)), (10 * USD, 100 * USD));

    // The matcher still opens and closes; what it adds to the counters is never more than what was traded.
    let lp = w.e.create_trader(50_000 * USD, 50_000 * USD);
    let ctx = w.amm(lp.pfl, spread());
    let bind = ix_set_portfolio_matcher(w.e.prog_id, lp.pfl, lp.kp.pubkey(), Some(ctx));
    w.send(&[bind], &[&lp.kp]).unwrap();
    let taker = w.e.create_trader(5_000 * USD, 5_000 * USD);
    let t = (taker.pfl, taker.kp.pubkey());
    for (mode, qty) in [(0, 2 * USD), (1, USD), (1, USD)] {
        let ix = w.trade(t, lp.pfl, ctx, mode, false, qty);
        w.send(&[ix], &[&taker.kp]).expect("the matcher keeps quoting");
    }
    assert_eq!(volume(&w, ctx), (0, 0), "counted while haircut");
}
