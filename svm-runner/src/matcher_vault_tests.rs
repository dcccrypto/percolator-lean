//! OracleAmmMatcher quotes while a market winds down or is haircut, and PercolatorVault Op 10 (`ReleaseEarlyRequest`),
//! on the certified ELFs.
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

/// A vault with a lockup of 500 and a withdrawal delay of 1,000 slots, whose AMM is long 5 against `taker`.
struct Vault { w: World, pv: Address, vault: Address, pfl: Address, pda: Address, ctx: Address, taker: (Address, Keypair) }

struct Lp { kp: Keypair, tok: Address, rec: Address }

impl Vault {
    fn new() -> (Vault, Lp) {
        let mut w = World::new(500, 0);
        let pv = Keypair::new().pubkey();
        w.e.svm.add_program(pv, &elf("percolator_vault.so")).unwrap();
        let kp = create_prog_acc_kp(&mut w.e.svm, &pv, PV_SIZE);
        let vault = kp.pubkey();
        let (pda, bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv);
        let pfl = create_prog_acc(&mut w.e.svm, &w.e.prog_id, PFL_SIZE);
        w.e.portfolios.push(pfl);
        let fee_tok = create_tok_acc(&mut w.e.svm, &w.e.mint, &pda, 0);
        let mut init = ix_init_pv_vault(pv, vault, w.e.payer.pubkey(), w.e.dex, pfl, pda, fee_tok, w.e.prog_id, w.amm_prog, bump,
            500, 100_000 * USD, USD, &[w.id]);
        init.data.extend_from_slice(&1_000u64.to_le_bytes());
        w.send(&[init], &[&kp]).unwrap();
        let ctx = w.amm(pfl, Spread { base: 10, reduce: 5, skew: 15, max_inv: 20 * USD });
        let bind = ix_set_pv_matcher(pv, vault, w.e.payer.pubkey(), pfl, pda, w.e.prog_id, Some(ctx), None);
        w.send(&[bind], &[&kp]).unwrap();
        let taker = w.e.create_trader(2_000 * USD, 2_000 * USD);
        let mut v = Vault { w, pv, vault, pfl, pda, ctx, taker: (taker.pfl, taker.kp) };
        let alice = v.deposit(900 * USD, false);
        v.trade(0, 5 * USD).unwrap();
        (v, alice)
    }

    /// A new LP. `open`: the vault holds a position, so its market, AMM and feed come along.
    fn deposit(&mut self, amount: u64, open: bool) -> Lp {
        let w = &mut self.w;
        let kp = Keypair::new();
        w.e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut w.e.svm, &w.e.mint, &kp.pubkey(), amount);
        let rec = create_prog_acc_kp(&mut w.e.svm, &self.pv, PV_REC_SIZE);
        let (dex, core, mint, dv) = (w.e.dex, w.e.prog_id, w.e.mint, w.e.dex_vault);
        let ix = if open {
            ix_deposit_pv_open(self.pv, self.vault, rec.pubkey(), kp.pubkey(), tok, dex, self.pfl, mint, dv, TOKEN_PROGRAM_ID,
                core, amount, &[w.mkt], self.ctx, &[w.feed])
        } else {
            ix_deposit_pv_mkts(self.pv, self.vault, rec.pubkey(), kp.pubkey(), tok, dex, self.pfl, mint, dv, TOKEN_PROGRAM_ID,
                core, amount, &[])
        };
        w.send(&[with_fresh_pv_receipt(ix)], &[&kp, &rec]).unwrap();
        Lp { rec: rec.pubkey(), kp, tok }
    }

    fn trade(&mut self, mode: u8, qty: u64) -> Result<u64, String> {
        let ix = self.w.trade((self.taker.0, self.taker.1.pubkey()), self.pfl, self.ctx, mode, false, qty);
        let kp = self.taker.1.insecure_clone();
        self.w.send(&[ix], &[&kp])
    }

    fn crank(&mut self, slots: u64) {
        self.w.crank(slots, 100 * USD);
        let ixs: Vec<_> = [self.taker.0, self.pfl].into_iter().filter(|p| read_u64(&self.w.e.svm, p, PFL_TOTAL_IM_AT) > 0)
            .map(|p| self.w.refresh(p)).collect();
        if !ixs.is_empty() { self.w.send(&ixs, &[]).unwrap(); }
    }

    fn request(&mut self, lp: &Lp, shares: u64) {
        let ix = ix_request_withdraw_pv(self.pv, self.vault, lp.rec, lp.kp.pubkey(), self.pfl, self.w.e.prog_id, shares, &[self.w.mkt]);
        self.w.send(&[ix], &[&lp.kp]).unwrap();
    }

    fn stop(&mut self) -> Result<u64, String> {
        let ix = ix_request_vault_amm_exit(self.pv, self.vault, self.pfl, self.pda, self.w.amm_prog, self.ctx);
        self.w.send(&[ix], &[])
    }

    fn reopen(&mut self) -> Result<u64, String> {
        let ix = ix_cancel_vault_amm_exit(self.pv, self.vault, self.pfl, self.pda, self.w.amm_prog, self.ctx);
        self.w.send(&[ix], &[])
    }

    /// Op 9, sent by somebody else.
    fn settle(&mut self, lp: &Lp) -> Result<u64, String> {
        let mut ix = ix_withdraw_pv_mkts(self.pv, self.vault, lp.rec, lp.kp.pubkey(), lp.tok, self.w.e.dex, self.pfl, self.pda,
            self.w.e.mint, self.w.e.dex_vault, TOKEN_PROGRAM_ID, self.w.e.prog_id, 0, &[self.w.mkt]);
        if read_u64(&self.w.e.svm, &self.pfl, PFL_TOTAL_IM_AT) == 0 {
            ix.accounts.pop();
        } else {
            ix.accounts.push(AccountMeta::new_readonly(self.ctx, false));
            ix.accounts.push(AccountMeta::new_readonly(self.w.feed, false));
        }
        ix.accounts[2].is_signer = false;
        ix.data = vec![9];
        self.w.send(&[ix], &[])
    }

    /// Op 10, sent by somebody else.
    fn release(&mut self, rec: Address) -> Result<u64, String> {
        self.release_as(AccountMeta::new(self.vault, false), AccountMeta::new(rec, false))
    }

    fn release_as(&mut self, vault: AccountMeta, rec: AccountMeta) -> Result<u64, String> {
        self.w.send(&[Instruction { program_id: self.pv, accounts: vec![vault, rec], data: vec![10] }], &[])
    }

    /// Op 10 on a changed copy of one account, which is put back afterwards.
    fn release_with(&mut self, rec: Address, changed: Address, change: impl Fn(&mut Account)) -> Result<u64, String> {
        let kept = [self.vault, rec].map(|a| (a, self.w.e.svm.get_account(&a).unwrap()));
        let mut acc = self.w.e.svm.get_account(&changed).unwrap();
        change(&mut acc);
        self.w.e.svm.set_account(changed, acc).unwrap();
        let r = self.release(rec);
        for (a, acc) in kept { self.w.e.svm.set_account(a, acc).unwrap(); }
        r
    }

    /// The AMM takes as much as it may.
    fn fill(&mut self) {
        self.crank(1);
        let mut opened = 0;
        for step in [USD, USD / 10, USD / 100] {
            while self.trade(0, step).is_ok() { opened += step; self.crank(1); }
        }
        let (equity, im) = (self.w.value(self.pfl), read_u64(&self.w.e.svm, &self.pfl, PFL_TOTAL_IM_AT));
        assert!(opened > 0 && im * 100 > equity * 9, "margin in use {im} of {equity}");
    }

    fn armed(&self) -> u64 { read_u64(&self.w.e.svm, &self.vault, PV_ARMED_PENDING_SHARES) }
}

fn refused(r: Result<u64, String>, code: u32, what: &str) {
    let err = r.expect_err(what);
    assert!(err.contains(&format!("InstructionError(0, Custom({code}))")), "{what}: {err}");
}

/// Alice's request for 95 % is due, Bob's for one share is 150 slots old, and the vault stopped its AMM for both.
fn stopped() -> (Vault, Lp, u64, Lp) {
    stopped_with(USD, |_, _| 1)
}

/// The same with a deposit of Bob's own and a request made from (all shares, Alice's request).
fn stopped_with(deposit: u64, ask: impl Fn(u64, u64) -> u64) -> (Vault, Lp, u64, Lp) {
    let (mut v, alice) = Vault::new();
    let shares = read_u64(&v.w.e.svm, &alice.rec, PVR_SHARES) / 100 * 95;
    v.request(&alice, shares);
    for _ in 0..10 { v.crank(100); }
    let bob = v.deposit(deposit, true);
    let bobs = ask(read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_SHARES), shares);
    v.request(&bob, bobs);
    v.stop().unwrap();
    assert_eq!(v.armed(), shares + bobs);
    v.crank(150);
    (v, alice, shares, bob)
}

#[test]
fn a_small_early_request_does_not_hold_the_amm() {
    let (mut v, alice, _, bob) = stopped();
    v.trade(1, 5 * USD).unwrap();
    v.settle(&alice).expect("Alice is paid");
    assert_eq!(v.armed(), 1);
    refused(v.reopen(), 515, "Bob's share is still in the snapshot");
    refused(v.settle(&bob), 501, "Bob is inside his lockup");

    let rec = |v: &Vault| v.w.e.svm.get_account(&bob.rec).unwrap().data;
    let before = rec(&v);
    v.release(bob.rec).expect("Op 10");
    let after = rec(&v);
    assert_eq!(v.armed(), 0);
    assert_eq!(read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_PENDING_SHARES), 1, "the request stays queued");
    assert_eq!(before[..4], after[..4]);
    assert_eq!(before[8..], after[8..], "only the epoch of the receipt changes");
    refused(v.release(bob.rec), 512, "a second release");

    v.reopen().expect("Op 8");
    v.crank(200);
    // $46 are left in the vault, so 0.2 SOL is within the 10 % the AMM may use.
    v.trade(0, USD / 5).expect("the AMM opens again");
    v.trade(1, USD / 5).unwrap();
    refused(v.settle(&bob), 501, "the lockup still counts");
    v.crank(400);
    refused(v.settle(&bob), 514, "the delay still counts");
    v.crank(400);
    v.settle(&bob).expect("Bob is paid when it is due");
}

#[test]
fn what_op_10_refuses() {
    let (mut v, alice, _, bob) = stopped();
    refused(v.release(alice.rec), 502, "more than a quarter of what is left");
    let other = v.deposit(USD, true);
    refused(v.release(other.rec), 512, "nothing requested");
    v.request(&other, 1);
    refused(v.release(other.rec), 512, "requested after the arm");

    // A receipt of another vault.
    let (mut acc, mine) = (v.w.e.svm.get_account(&bob.rec).unwrap(), v.w.e.svm.get_account(&bob.rec).unwrap());
    acc.data[8] ^= 1;
    v.w.e.svm.set_account(bob.rec, acc).unwrap();
    refused(v.release(bob.rec), 506, "another vault's receipt");
    v.w.e.svm.set_account(bob.rec, mine).unwrap();

    // Due: Op 9 pays it, Op 10 does not touch it.
    for _ in 0..10 { v.crank(100); }
    refused(v.release(bob.rec), 515, "a request that is due");
}

#[test]
fn a_released_request_is_counted_by_the_next_stop() {
    let (mut v, alice, _, bob) = stopped();
    v.release(bob.rec).expect("Op 10");
    refused(v.reopen(), 515, "Alice is unpaid");
    v.trade(1, 5 * USD).unwrap();
    v.settle(&alice).unwrap();
    v.reopen().unwrap();

    // Carol brings money, the AMM trades, and her large exit stops it again.
    let carol = v.deposit(900 * USD, false);
    v.crank(1);
    v.trade(0, 5 * USD).unwrap();
    v.crank(1);
    let shares = read_u64(&v.w.e.svm, &carol.rec, PVR_SHARES) / 100 * 95;
    v.request(&carol, shares);
    v.stop().unwrap();
    assert_eq!(v.armed(), shares + 1, "Bob's request counts again");
    v.crank(150);
    refused(v.release(carol.rec), 502, "a large early request keeps its place");
}

#[test]
fn a_quarter_of_what_is_left_is_the_limit() {
    let quarter = |all: u64, alice: u64| (all - alice) / 4;
    let (mut v, _, _, bob) = stopped_with(200 * USD, |all, alice| quarter(all, alice) + 1);
    refused(v.release(bob.rec), 502, "one share more");

    let (mut v, alice, _, bob) = stopped_with(200 * USD, quarter);
    v.release(bob.rec).expect("exactly a quarter");
    v.trade(1, 5 * USD).unwrap();
    v.settle(&alice).unwrap();
    v.reopen().unwrap();
    // The AMM opens as much as it may; Bob's request is paid when it is due, with that position open.
    v.fill();
    for _ in 0..10 { v.crank(100); }
    v.settle(&bob).expect("paid while the position is open");
    assert_eq!(read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_PENDING_SHARES), 0);
}

#[test]
fn a_released_request_can_be_cancelled_by_its_owner() {
    let (mut v, _, shares, bob) = stopped();
    let cancel = ix_cancel_withdraw_pv(v.pv, v.vault, bob.rec, bob.kp.pubkey());
    refused(v.w.send(&[cancel.clone()], &[&bob.kp]), 515, "held while Alice's request is in the snapshot");
    v.release(bob.rec).expect("Op 10");
    v.w.e.svm.expire_blockhash();
    v.w.send(&[cancel], &[&bob.kp]).expect("Op 6");
    assert_eq!((v.armed(), read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_PENDING_SHARES)), (shares, shares), "only Alice's request is left");
}

#[test]
fn op_10_checks_both_accounts() {
    let (mut v, _, _, bob) = stopped();
    let (vault, rec, other) = (v.vault, bob.rec, v.w.amm_prog);
    let says = |r: Result<u64, String>, want: &str, what: &str| {
        let err = r.expect_err(what);
        assert!(err.contains(&format!("InstructionError(0, {want})")), "{what}: {err}");
    };
    says(v.release_as(AccountMeta::new_readonly(vault, false), AccountMeta::new(rec, false)), "InvalidAccountData", "a read-only vault");
    says(v.release_as(AccountMeta::new(vault, false), AccountMeta::new_readonly(rec, false)), "InvalidAccountData", "a read-only receipt");
    says(v.release(vault), "Custom(109)", "the vault twice");
    for (acc, name) in [(vault, "vault"), (rec, "receipt")] {
        says(v.release_with(rec, acc, |a| a.owner = other), "IllegalOwner", &format!("{name}: another program's"));
        says(v.release_with(rec, acc, |a| a.data.extend([0; 8])), "InvalidAccountData", &format!("{name}: size"));
        says(v.release_with(rec, acc, |a| a.data[0] ^= 1), "Custom(100)", &format!("{name}: magic"));
    }
    v.release(rec).expect("the same accounts unchanged");
}

#[test]
fn op_10_takes_a_request_until_the_slot_it_is_due() {
    let (mut v, _, _, bob) = stopped();
    let (now, lockup) = (v.w.e.slot, read_u64(&v.w.e.svm, &v.vault, PV_LOCKUP_SLOTS));
    // The lockup ends at `lock`, the delay at `unlock`: Op 10 works until the later of the two.
    let at = |lock: u64, unlock: u64| move |a: &mut Account| {
        a.data[PVR_LAST_DEPOSIT_SLOT..][..8].copy_from_slice(&(lock - lockup).to_le_bytes());
        a.data[PVR_WITHDRAW_UNLOCK_SLOT..][..8].copy_from_slice(&unlock.to_le_bytes());
    };
    v.release_with(bob.rec, bob.rec, at(now, now + 1)).expect("one slot of the delay is left");
    v.release_with(bob.rec, bob.rec, at(now + 1, now)).expect("one slot of the lockup is left");
    refused(v.release_with(bob.rec, bob.rec, at(now, now)), 515, "both are over");
    // And only from 150 slots after it was made.
    let made = |slot: u64| move |a: &mut Account| a.data[PVR_WITHDRAW_REQUEST_SLOT..][..8].copy_from_slice(&slot.to_le_bytes());
    refused(v.release_with(bob.rec, bob.rec, made(now - 149)), 514, "149 slots old");
    v.release_with(bob.rec, bob.rec, made(now - 150)).expect("150 slots old");
    let mut due = v.w.e.svm.get_account(&bob.rec).unwrap();
    at(now, now)(&mut due);
    v.w.e.svm.set_account(bob.rec, due).unwrap();
    v.settle(&bob).expect("Op 9 pays it in that slot");
}

#[test]
fn the_quarter_is_for_all_requests_outside_the_snapshot_together() {
    let (mut v, alice) = Vault::new();
    let lps = [499 * USD, 360 * USD, 280 * USD].map(|a| v.deposit(a, true));
    for _ in 0..6 { v.crank(100); }
    v.trade(0, 14 * USD).unwrap();
    let asked = lps.each_ref().map(|l| read_u64(&v.w.e.svm, &l.rec, PVR_SHARES));
    for (lp, n) in lps.iter().zip(asked) { v.request(lp, n); }
    v.stop().unwrap();
    v.trade(1, 19 * USD).unwrap();
    assert_eq!(v.armed(), asked.iter().sum::<u64>());
    v.crank(150);

    // 280 of the 1,180 that are left: a quarter is 295. What Alice asks for after the stop counts too.
    v.request(&alice, 20 * USD);
    refused(v.release(lps[2].rec), 502, "280 and the 20 asked for after the stop");
    let cancel = ix_cancel_withdraw_pv(v.pv, v.vault, alice.rec, alice.kp.pubkey());
    v.w.send(&[cancel], &[&alice.kp]).unwrap();
    v.release(lps[2].rec).expect("280 alone");

    // 360 is less than a quarter of 1,540, but 280 are outside already.
    refused(v.release(lps[1].rec), 502, "280 and 360");
    refused(v.reopen(), 515, "the two large requests are unpaid");
    assert!(v.trade(0, USD).is_err(), "the AMM stays closed for new positions");
    for _ in 0..10 { v.crank(100); }
    for lp in &lps { v.settle(lp).expect("paid when due"); }
    assert_eq!((v.armed(), read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_PENDING_SHARES)), (0, 0));
    v.reopen().expect("Op 8");
}

#[test]
fn a_quarter_in_two_requests_is_paid_with_the_amm_full() {
    let (mut v, alice, shares, bob) = stopped_with(200 * USD, |all, alice| (all - alice) / 8);
    let carol = v.deposit(200 * USD, true);
    let quarter = (read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_SHARES) - shares) / 4;
    let bobs = v.armed() - shares;
    v.request(&carol, quarter - bobs + 1);
    refused(v.release(bob.rec), 502, "one share more");
    let cancel = ix_cancel_withdraw_pv(v.pv, v.vault, carol.rec, carol.kp.pubkey());
    v.w.send(&[cancel], &[&carol.kp]).unwrap();
    v.request(&carol, quarter - bobs);
    v.release(bob.rec).expect("exactly a quarter together");
    v.trade(1, 5 * USD).unwrap();
    v.settle(&alice).unwrap();
    v.reopen().unwrap();
    v.fill();
    for _ in 0..10 { v.crank(100); }
    for lp in [&bob, &carol] { v.settle(lp).expect("paid while the position is open"); }
    assert_eq!(read_u64(&v.w.e.svm, &v.vault, PV_TOTAL_PENDING_SHARES), 0);
}

#[test]
fn nobody_who_asks_after_a_release_is_paid_before_it() {
    // 900 stay, Alice asks for 1,140 while the AMM is full; the vault stops it and the taker closes.
    let (mut v, _stays) = Vault::new();
    let alice = v.deposit(1_140 * USD, true);
    for _ in 0..6 { v.crank(100); }
    v.trade(0, 15 * USD).unwrap();
    let n = read_u64(&v.w.e.svm, &alice.rec, PVR_SHARES);
    v.request(&alice, n);
    let due = read_u64(&v.w.e.svm, &alice.rec, PVR_WITHDRAW_UNLOCK_SLOT);
    v.stop().unwrap();
    v.trade(1, 20 * USD).unwrap();

    // Somebody deposits so much that Alice is below a quarter, releases her and asks for his money back in the same slot.
    let large = v.deposit(2_600 * USD, false);
    let all = read_u64(&v.w.e.svm, &large.rec, PVR_SHARES);
    refused(v.release(alice.rec), 514, "Alice has just asked");
    v.crank(150);
    v.release(alice.rec).expect("Op 10");
    v.request(&large, all);
    v.reopen().unwrap();
    v.trade(0, 20 * USD).unwrap();

    // 149 slots after Alice is due he still cannot leave, and she is paid with the AMM full.
    while v.w.e.slot < due + 149 { let d = (due + 149 - v.w.e.slot).min(100); v.crank(d); }
    refused(v.settle(&large), 514, "his delay counts");
    v.settle(&alice).expect("Alice is paid");
    v.crank(1);
    refused(v.settle(&large), 510, "one slot later his delay is over, and the open position holds him");
}
