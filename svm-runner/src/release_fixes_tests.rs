//! Release fixes of 23 Dec: upstream #389/#404 (no margin-gated exit at a price older than `maxStaleness`) and #408 (reward rate floor).
use super::*;

fn elf(name: &str) -> Vec<u8> {
    std::fs::read(crate::repo_root().join("build").join(name)).unwrap_or_else(|e| panic!("build/{name}: {e}"))
}

fn send(e: &mut BoringEnv, ixs: &[Instruction], extra: &[&Keypair]) -> Result<(), String> {
    e.svm.expire_blockhash();
    let mut s: Vec<&Keypair> = vec![&e.payer];
    s.extend_from_slice(extra);
    let tx = Transaction::new_signed_with_payer(ixs, Some(&e.payer.pubkey()), &s, e.svm.latest_blockhash());
    e.svm.send_transaction(tx).map(|_| ()).map_err(|x| format!("{:?}", x.err))
}

const D: u64 = POS_SCALE;

fn stale(r: &Result<(), String>) -> bool { matches!(r, Err(x) if x.contains("Custom(106)")) }

fn second_portfolio(e: &mut BoringEnv, t: &Trader, dep: u64) -> Trader {
    let pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let p2 = Trader { kp: t.kp.insecure_clone(), tok: t.tok, pfl, init_spl: 0 };
    send_ok(&mut e.svm, ix_init_portfolio(e.prog_id, e.dex, pfl, t.kp.pubkey()), &e.payer, &[&e.payer, &t.kp]);
    e.portfolios.push(pfl);
    e.deposit(&p2, dep);
    p2
}

/// Alice ($5,000, second portfolio $20) is long 100 at $100 against Bob in market A. A's price is `age` slots old (limit 50); B's is new.
struct Old { e: BoringEnv, a: Address, b: Address, alice: Trader, p2: Trader, bob: Trader }

fn old_price(age: u64) -> Old {
    let mut e = BoringEnv::new(&elf("percolator.so"));
    let a = e.create_market(100 * D, 50, 1000, 500, 50, 0, 100);
    let b = e.create_market(100 * D, 50, 1000, 500, 50, 0, 100);
    let alice = e.create_trader(5_020 * D, 5_000 * D);
    let p2 = second_portfolio(&mut e, &alice, 20 * D);
    let bob = e.create_trader(100_000 * D, 100_000 * D);
    e.touch_oracle(a);
    e.trade(a, &alice, &bob, 0, 100 * D);
    e.advance_slot(age - 1);
    e.touch_oracle(b);
    assert_eq!(e.slot - read_u64(&e.svm, &a, MKT_LAST_ORACLE_SLOT), age);
    Old { e, a, b, alice, p2, bob }
}

impl Old {
    fn refresh_ix(&self, m: Address, p: Address) -> Instruction { ix_refresh_leg(self.e.prog_id, self.e.dex, m, p, false) }
    fn withdraw_ix(&self, amount: u64) -> Instruction {
        with_trailing_markets(ix_withdraw_collateral(self.e.prog_id, self.e.dex, self.alice.pfl, self.alice.kp.pubkey(), self.alice.tok,
            self.e.mint, self.e.dex_vault, TOKEN_PROGRAM_ID, amount), &[self.a])
    }
    fn trade_ix(&self, m: Address, long: &Trader, short: &Trader, mode: u8, qty: u64, px: u64) -> Instruction {
        let other = if m == self.a { self.b } else { self.a };
        with_trailing_markets(ix_trade_ext(self.e.prog_id, self.e.dex, m, long.pfl, long.kp.pubkey(), short.pfl, short.kp.pubkey(),
            mode, qty, px), &[other])
    }
    fn withdraw(&mut self, amount: u64) -> Result<(), String> {
        let (r, w, me) = (self.refresh_ix(self.a, self.alice.pfl), self.withdraw_ix(amount), self.alice.kp.insecure_clone());
        send(&mut self.e, &[r, w], &[&me])
    }
    /// If market A winds down, clear every position, resolve the market and pay the claims, so that Bob's money is the final amount.
    fn finish(&mut self) {
        if self.e.svm.get_account(&self.a).unwrap().data[MKT_STATUS] == 0 { return; }
        let (prog, dex) = (self.e.prog_id, self.e.dex);
        let all: Vec<Address> = self.e.portfolios.clone();
        for p in &all { let _ = send(&mut self.e, &[ix_clear_dead_leg(prog, dex, self.a, *p)], &[]); }
        send(&mut self.e, &[ix_resolve_market(prog, dex, self.a)], &[]).expect("resolve");
        for p in &all { let _ = send(&mut self.e, &[ix_claim_resolved(prog, dex, self.a, *p)], &[]); }
    }
    /// The real price ($70) arrives. Returns (what Alice holds in total, what Bob was paid of his $3,000 gain).
    fn price_arrives(mut self) -> (u64, u64) {
        self.e.withdraw_all(&self.p2);
        self.e.update_oracle(self.a, 70 * D, 0, 0);
        let r = self.refresh_ix(self.a, self.alice.pfl);
        if send(&mut self.e, &[r], &[]).is_err() {
            let liq = self.e.create_trader(1_000 * D, 0);
            let lq = ix_liquidate_ext(self.e.prog_id, self.e.dex, self.a, self.alice.pfl, liq.tok, self.e.mint, self.e.dex_vault,
                TOKEN_PROGRAM_ID, 0, 0, None);
            send(&mut self.e, &[lq], &[]).unwrap();
        }
        self.e.refresh(self.a, &self.bob);
        self.finish();
        self.e.check("old_price");
        (self.e.capital(&self.alice) + self.e.capital(&self.p2) + self.e.spl(&self.alice),
            self.e.capital(&self.bob).saturating_sub(100_000 * D))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Exit { None, Withdraw, CloseInOtherMarket, OpenInOtherMarket, PartialCloseSameMarket, HandOff }

fn exit_at_old_price(x: Exit) -> (Result<(), String>, u64, u64) {
    let mut o = old_price(51);
    let me = o.alice.kp.insecure_clone();
    let ra = o.refresh_ix(o.a, o.alice.pfl);
    let r = match x {
        Exit::None => Ok(()),
        Exit::Withdraw => o.withdraw(3_980 * D),
        // Portfolio 1 short, portfolio 2 long 1 contract in B; the close at $4,080 pays $3,980 to portfolio 2.
        Exit::CloseInOtherMarket => {
            let ixs = [ra, o.trade_ix(o.b, &o.p2, &o.alice, 0, D, 0), o.trade_ix(o.b, &o.p2, &o.alice, 1, D, 4_080 * D)];
            send(&mut o.e, &ixs, &[&me])
        }
        // Free cash becomes margin in B while A still counts at $100.
        Exit::OpenInOtherMarket => {
            let bob = o.bob.kp.insecure_clone();
            let ixs = [ra, o.refresh_ix(o.a, o.bob.pfl), o.trade_ix(o.b, &o.alice, &o.bob, 0, 30 * D, 0)];
            send(&mut o.e, &ixs, &[&me, &bob])
        }
        // Alice closes 40 of her 100 contracts at $0.50 against Bob and pays him $3,980, which he can give back later.
        Exit::PartialCloseSameMarket => {
            let bob = o.bob.kp.insecure_clone();
            let ixs = [o.trade_ix(o.a, &o.alice, &o.bob, 1, 40 * D, 5 * D / 10)];
            send(&mut o.e, &ixs, &[&me, &bob])
        }
        // Alice buys Carol's long in B: a hand-off checks the buyer's margin.
        Exit::HandOff => {
            let carol = o.e.create_trader(10_000 * D, 10_000 * D);
            o.e.trade(o.b, &carol, &o.p2, 0, D);
            let ck = carol.kp.insecure_clone();
            let ixs = [ra, o.trade_ix(o.b, &carol, &o.alice, 2, D, 0)];
            send(&mut o.e, &ixs, &[&ck, &me])
        }
    };
    println!("[{x:?}] {r:?}");
    let (alice, bob) = if x == Exit::HandOff || x == Exit::PartialCloseSameMarket || x == Exit::OpenInOtherMarket { (0, 0) } else { o.price_arrives() };
    println!("    Alice ends with ${}, Bob was paid ${} of $3,000", alice as f64 / 1e6, bob as f64 / 1e6);
    (r, alice, bob)
}

/// #389 and #404: with a price one slot too old, no margin-gated way out works, and the later loss is paid in full.
#[test]
fn rf_389_404_no_exit_at_an_old_price() {
    let none = exit_at_old_price(Exit::None);
    assert_eq!((none.1, none.2), (2_020 * D, 3_000 * D), "control: Alice pays her loss");
    let mut open = Vec::new();
    for x in [Exit::Withdraw, Exit::CloseInOtherMarket, Exit::OpenInOtherMarket, Exit::PartialCloseSameMarket, Exit::HandOff] {
        let r = exit_at_old_price(x);
        if !stale(&r.0) { open.push(format!("{x:?}: {:?}", r.0)); }
        else if r.1 > 0 { assert_eq!((r.1, r.2), (none.1, none.2), "{x:?}"); }
    }
    assert!(open.is_empty(), "exits at an old price must be refused with 106: {open:?}");
}

/// The limit itself: age 50 is young enough, 51 is not, and one price update opens the way again.
#[test]
fn rf_389_the_limit_is_max_staleness() {
    let mut o = old_price(50);
    o.withdraw(1_000 * D).expect("age 50 of 50");
    let mut o = old_price(51);
    let r = o.withdraw(1_000 * D);
    assert!(stale(&r), "age 51 of 50: {r:?}");
    let a = o.a;
    o.e.touch_oracle(a);
    o.withdraw(1_000 * D).expect("after a price update");
}

/// What stays possible while A's price is too old: closing at the mark, closing everything at any price, cash without positions, wind-down.
#[test]
fn rf_389_what_stays_open_at_an_old_price() {
    // part of the position at the market's own price
    let mut o = old_price(60);
    let (me, bob) = (o.alice.kp.insecure_clone(), o.bob.kp.insecure_clone());
    let ix = o.trade_ix(o.a, &o.alice, &o.bob, 1, 40 * D, 0);
    send(&mut o.e, &[ix], &[&me, &bob]).expect("partial close at the mark");
    let ix = o.trade_ix(o.a, &o.alice, &o.bob, 1, 10 * D, 100 * D);
    send(&mut o.e, &[ix], &[&me, &bob]).expect("partial close at exactly the mark price");
    // the rest at the real price: no position is left, so no price is needed. Alice pays $1,500.
    let before = o.e.capital(&o.alice);
    let ix = o.trade_ix(o.a, &o.alice, &o.bob, 1, 50 * D, 70 * D);
    send(&mut o.e, &[ix], &[&me, &bob]).expect("full close at another price");
    assert_eq!(before - o.e.capital(&o.alice), 1_500 * D);
    let ix = o.withdraw_ix(3_500 * D);
    send(&mut o.e, &[ix], &[&me]).expect("cash without positions");
    o.e.check("closed at an old price");

    // the side that receives the difference needs no young price, also for a part
    let mut o = old_price(60);
    let ix = o.trade_ix(o.a, &o.alice, &o.bob, 1, 100 * D, 130 * D);
    send(&mut o.e, &[ix], &[&me_of(&o.alice), &me_of(&o.bob)]).expect("Bob closes in full and pays");

    // wind-down: the price does not move any more, its age does not count
    let mut o = old_price(60);
    let ix = ix_start_wind_down(o.e.prog_id, o.a, o.e.payer.pubkey());
    send(&mut o.e, &[ix], &[]).expect("StartWindDown");
    o.withdraw(3_000 * D).expect("withdraw while A winds down");
    o.e.check("wind-down");
}

fn me_of(t: &Trader) -> Keypair { t.kp.insecure_clone() }

/// #389 for the taker of a mode 1 liquidation: his other market has an old price, so he may not take more risk.
#[test]
fn rf_389_takeover_needs_young_prices() {
    for age in [50u64, 51] {
        let mut o = old_price(age);
        // Vera is long 45 in B with $500. At $93 she has $185 left and needs $209.
        let vera = o.e.create_trader(500 * D, 500 * D);
        let (b, a) = (o.b, o.a);
        let dave = o.e.create_trader(100_000 * D, 100_000 * D);
        // B needs several slots to fall; A is touched so that its age is `age` at the liquidation.
        o.e.trade(b, &vera, &dave, 0, 45 * D);
        o.e.update_oracle(b, 93 * D, 0, 0);
        o.e.touch_oracle(a);
        o.e.advance_slot(age - 1);
        o.e.touch_oracle(b);
        let me = me_of(&o.alice);
        let lq = with_trailing_markets(ix_liquidate_ext(o.e.prog_id, o.e.dex, b, vera.pfl, o.alice.tok, o.e.mint, o.e.dex_vault, TOKEN_PROGRAM_ID,
            1, 0, Some((o.alice.pfl, me.pubkey()))), &[a]);
        let ra = o.refresh_ix(a, o.alice.pfl);
        let r = send(&mut o.e, &[ra, lq], &[&me]);
        println!("[takeover, A {age} slots old] {r:?}");
        if age == 50 { r.expect("control: takeover with a young price") } else { assert!(stale(&r), "takeover at an old price: {r:?}") }
    }
}

const RATE: usize = 344; // RewardCfg.reserveRateE6

struct Rew { e: BoringEnv, prog: Address, cfg: Address, pda: Address, m: Address, qv: Address, tm: Address, esc: Address,
    long: Trader, short: Trader, bidder: Keypair, b_quote: Address, b_target: Address }

/// A market with a 0.5% trade fee whose fees buy and burn a token with `dec` decimals. Err = InitReward refused.
fn reward_market(dec: u8, init_rate: u64) -> Result<Rew, String> {
    let mut e = BoringEnv::new(&elf("percolator.so"));
    let prog = Address::new_unique();
    e.svm.add_program(prog, &elf("reward_module.so")).unwrap();
    let kp = create_prog_acc_kp(&mut e.svm, &prog, REW_SIZE);
    let cfg = kp.pubkey();
    let (pda, bump) = Address::find_program_address(&[b"rewm", cfg.as_ref()], &prog);
    let m = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let ix = ix_create_market_with_reward(e.prog_id, e.dex, m, e.mint, e.oracle.pubkey(), e.payer.pubkey(),
        100 * D, 10, 500, 0, 1000, 500, 50, 50, 75, 1_000_000 * D, D, pda);
    send(&mut e, &[ix], &[]).unwrap();
    e.markets.push(m);
    let tm = Address::new_unique();
    let mut md = make_spl_mint(dec, u64::MAX / 4, &e.admin.pubkey());
    md[46..50].fill(0);
    e.svm.set_account(tm, Account { lamports: 10_000_000, data: md, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let qv = create_tok_acc(&mut e.svm, &e.mint, &pda, 0);
    let esc = create_tok_acc(&mut e.svm, &tm, &pda, 0);
    let ix = ix_init_reward(prog, cfg, e.payer.pubkey(), e.prog_id, e.dex, m, pda, e.mint, qv, TOKEN_PROGRAM_ID, tm, esc,
        TOKEN_PROGRAM_ID, None, bump, 0, 32, D, init_rate);
    send(&mut e, &[ix], &[&kp])?;
    let (long, short) = (e.create_trader(1_000_000 * D, 1_000_000 * D), e.create_trader(1_000_000 * D, 1_000_000 * D));
    let bidder = Keypair::new();
    e.svm.airdrop(&bidder.pubkey(), 10_000_000_000).unwrap();
    let b_quote = create_tok_acc(&mut e.svm, &e.mint, &bidder.pubkey(), 0);
    let b_target = create_tok_acc(&mut e.svm, &tm, &bidder.pubkey(), u64::MAX / 8);
    Ok(Rew { e, prog, cfg, pda, m, qv, tm, esc, long, short, bidder, b_quote, b_target })
}

/// One epoch: $1,000 of new fees; if `bidders`, honest ones bid until the pot costs the market price (`fair` = target atoms per 10^12 quote atoms).
/// Returns (paid to bidders, bid).
fn epoch(r: &mut Rew, fair: u128, bidders: bool) -> (u64, u64) {
    r.e.trade(r.m, &r.long, &r.short, 0, 1_000 * D);
    r.e.trade(r.m, &r.long, &r.short, 1, 1_000 * D);
    let ep = create_prog_acc(&mut r.e.svm, &r.prog, EPOCH_SIZE);
    let rate = read_u64(&r.e.svm, &r.cfg, RATE);
    let ix = ix_start_epoch(r.prog, r.cfg, ep, r.e.dex, r.m, r.pda, r.e.mint, r.e.dex_vault, r.qv, TOKEN_PROGRAM_ID, r.e.prog_id);
    send(&mut r.e, &[ix], &[]).unwrap();
    let pot = token_amount(&r.e.svm, &r.qv);
    let virt = (pot as u128 * rate as u128).div_ceil(1_000_000);
    let bid = if bidders { (pot as u128 * fair / 1_000_000_000_000).saturating_sub(virt) as u64 } else { 0 };
    let rec = create_prog_acc_kp(&mut r.e.svm, &r.prog, BID_SIZE);
    let b = r.bidder.insecure_clone();
    if bid > 0 {
        let ix = ix_submit_bid_fresh(r.prog, r.cfg, ep, rec.pubkey(), r.bidder.pubkey(), r.b_target, r.esc, r.tm, TOKEN_PROGRAM_ID, bid);
        send(&mut r.e, &[ix], &[&b, &rec]).unwrap();
    }
    r.e.advance_slot(33);
    let ix = ix_settle_epoch(r.prog, r.cfg, ep, r.pda, r.esc, r.tm, TOKEN_PROGRAM_ID, None);
    send(&mut r.e, &[ix], &[]).unwrap();
    let before = token_amount(&r.e.svm, &r.b_quote);
    if bid > 0 {
        let ix = ix_claim_quote(r.prog, r.cfg, ep, rec.pubkey(), r.bidder.pubkey(), r.pda, r.qv, r.b_quote, r.e.mint, TOKEN_PROGRAM_ID);
        send(&mut r.e, &[ix], &[&b]).unwrap();
    }
    r.e.touch_oracle(r.m);
    (token_amount(&r.e.svm, &r.b_quote) - before, bid)
}

fn fair(dec: u8, usd: u64) -> u128 { 10u128.pow(dec as u32) * 1_000_000_000_000 / (usd as u128 * 1_000_000) }

/// #408: 25 epochs with $1,000 of fees each. Most of the fees must reach bidders, also when the target token is expensive.
#[test]
fn rf_408_fees_for_an_expensive_token_are_spent() {
    let mut bad = Vec::new();
    for (label, dec, usd, init) in [("gold, 6 decimals, $4,400", 6u8, 4_400u64, 1_000u64), ("BTC token, 8 decimals, $120,000", 8, 120_000, 2_000),
        ("BTC token, 8 decimals, $90,000", 8, 90_000, 2_000), ("control: 9 decimals, $4,400", 9, 4_400, 1_000_000)] {
        let mut r = reward_market(dec, init).expect("InitReward");
        let paid: u64 = (0..25).map(|_| epoch(&mut r, fair(dec, usd), true).0).sum();
        let left = token_amount(&r.e.svm, &r.qv);
        println!("  [{label}] spent ${:.2}, left ${:.2}, rate {}", paid as f64 / 1e6, left as f64 / 1e6, read_u64(&r.e.svm, &r.cfg, RATE));
        if paid < 9 * left { bad.push(label); }
    }
    assert!(bad.is_empty(), "fees stay in the module: {bad:?}");
    reward_market(6, 227).map(|_| ()).expect("InitReward takes the fair rate 227");
    assert!(matches!(reward_market(6, 0), Err(x) if x.contains("Custom(103)")), "rate 0 stays refused");
}

/// The reason for the old floor (#111): a long quiet time must not give the pot away. 60 empty epochs, then bidders come back and pay the market price.
#[test]
fn rf_408_quiet_time_then_market_price() {
    let f = fair(9, 200); // wSOL-like target at $200: fair rate 5_000_000
    let mut r = reward_market(9, 5_000_000).expect("InitReward");
    for _ in 0..60 { epoch(&mut r, f, false); }
    let low = read_u64(&r.e.svm, &r.cfg, RATE);
    assert_eq!(low, 1, "never 0");
    let pot = token_amount(&r.e.svm, &r.qv);
    let (paid, bid) = epoch(&mut r, f, true);
    let worth = bid as u128 * 1_000_000_000_000 / f;
    println!("  after 60 quiet epochs: rate {low}, pot ${:.2}, bidders got ${:.2} for tokens worth ${:.2}", pot as f64 / 1e6, paid as f64 / 1e6, worth as f64 / 1e6);
    assert!(worth * 1_000 >= paid as u128 * 999, "bidders pay the market price");
    let up = read_u64(&r.e.svm, &r.cfg, RATE);
    assert_eq!(up, 2, "one good epoch at most doubles the rate");
}

/// Somebody else's old price does not protect a bankrupt position: Vera is bankrupt in B and also long in A, whose price is too old.
/// The liquidation checks that A is refreshed, but not how old A's price is.
#[test]
fn rf_389_bankrupt_position_can_go_at_an_old_price() {
    let mut o = old_price(1);
    let (a, b) = (o.a, o.b);
    let vera = o.e.create_trader(560 * D, 560 * D);
    let dave = o.e.create_trader(100_000 * D, 100_000 * D);
    o.e.trade(a, &vera, &dave, 0, D);
    o.e.touch_oracle(b);
    for (m, t) in [(a, &vera), (a, &dave)] { o.e.refresh(m, t); }
    let ix = o.trade_ix(b, &vera, &dave, 0, 45 * D, 0);
    send(&mut o.e, &[ix], &[&me_of(&vera), &me_of(&dave)]).expect("Vera opens in B");
    o.e.update_oracle(b, 85 * D, 0, 0);
    o.e.touch_oracle(a);
    o.e.advance_slot(50);
    o.e.touch_oracle(b);
    assert_eq!(o.e.slot - read_u64(&o.e.svm, &a, MKT_LAST_ORACLE_SLOT), 51);
    let lq = with_trailing_markets(ix_liquidate_ext(o.e.prog_id, o.e.dex, b, vera.pfl, o.alice.tok, o.e.mint, o.e.dex_vault, TOKEN_PROGRAM_ID,
        0, 0, None), &[a]);
    let ra = o.refresh_ix(a, vera.pfl);
    send(&mut o.e, &[ra, lq], &[]).expect("mode 0 liquidation in B while A's price is old");
}

/// The matcher route (Op 23): Alice is long 40 in B, Bob bids $0.50 for them. Her close pays him $3,980, which he can give back later.
#[test]
fn rf_404_no_matcher_exit_at_an_old_price() {
    for age in [50u64, 51] {
        let mut o = old_price(1);
        let (me, bob) = (o.alice.kp.insecure_clone(), o.bob.kp.insecure_clone());
        let ixs = [o.refresh_ix(o.a, o.alice.pfl), o.refresh_ix(o.a, o.bob.pfl), o.trade_ix(o.b, &o.alice, &o.bob, 0, 40 * D, 0)];
        send(&mut o.e, &ixs, &[&me, &bob]).expect("open 40 in B");
        let lm = Address::new_unique();
        o.e.svm.add_program(lm, &elf("limit_matcher.so")).unwrap();
        let ck = create_prog_acc_kp(&mut o.e.svm, &lm, 896);
        let ctx = ck.pubkey();
        let init = Instruction { program_id: lm, accounts: vec![AccountMeta::new(ctx, true), AccountMeta::new_readonly(bob.pubkey(), true),
            AccountMeta::new_readonly(o.e.prog_id, false), AccountMeta::new_readonly(o.e.dex, false)], data: vec![0u8] };
        let mut bid = vec![1u8, 0, 0, 1, 0, 0xFF];
        for x in [read_u64(&o.e.svm, &o.b, 8), D / 2, 0, 40 * D, 0, 0] { bid.extend_from_slice(&x.to_le_bytes()); }
        let place = Instruction { program_id: lm, accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(bob.pubkey(), true)], data: bid };
        let set = ix_set_portfolio_matcher(o.e.prog_id, o.bob.pfl, bob.pubkey(), Some(ctx));
        send(&mut o.e, &[init, set, place], &[&bob, &ck]).expect("limit order");
        let (a, b) = (o.a, o.b);
        o.e.touch_oracle(a);
        o.e.advance_slot(age - 1);
        o.e.touch_oracle(b);
        assert_eq!(o.e.slot - read_u64(&o.e.svm, &a, MKT_LAST_ORACLE_SLOT), age);
        let sysvar = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
        let fill = with_trailing_markets(ix_trade_with_matcher(o.e.prog_id, o.e.dex, b, o.alice.pfl, me.pubkey(), o.bob.pfl, lm, ctx, Some(sysvar),
            4, false, 40 * D, D / 4), &[a]);
        let before = o.e.capital(&o.alice);
        let ra = o.refresh_ix(a, o.alice.pfl);
        let r = send(&mut o.e, &[ra, fill], &[&me]);
        println!("  A's price {age} slots old, limit 50: matcher close of 40 at $0.50 -> {r:?}, Alice paid ${}", (before - o.e.capital(&o.alice)) as f64 / 1e6);
        if age == 50 { r.expect("control: works at a young price"); } else { assert!(stale(&r), "{r:?}"); }
    }
}

struct Path { qa: u64, qb: u64, a_bps: i64, b_bps: i64, steps: u64, keeper: bool }

/// #384 on a price path. Alice ($2,000) is long `qa` in A and `qb` in B; both prices go from $100 by `a_bps`, `b_bps` in equal steps. With `keeper`,
/// our keeper refreshes the falling position first after every step and tries a takeover; the stranger always acts before it. At the end the stranger
/// refreshes in the order they like and liquidates both. Returns the bad debt in A and B and whether both markets are still active.
fn path_384(p: &Path, stranger_a_first: bool) -> (u64, bool) {
    let mut e = BoringEnv::new(&elf("percolator.so"));
    let ms = [e.create_market(100 * D, 50, 1000, 500, 0, 0, 100), e.create_market(100 * D, 50, 1000, 500, 0, 0, 100)];
    let t = e.create_trader(2_000 * D, 2_000 * D);
    let lp = e.create_trader(100_000 * D, 100_000 * D);
    let liq = e.create_trader(50_000 * D, 50_000 * D);
    e.trade(ms[0], &t, &lp, 0, p.qa * D);
    e.refresh(ms[0], &t);
    e.refresh(ms[0], &lp);
    e.trade(ms[1], &t, &lp, 0, p.qb * D);
    let (prog, dex, mint, vault) = (e.prog_id, e.dex, e.mint, e.dex_vault);
    let rf = |i: usize, w: Address| ix_refresh_leg(prog, dex, ms[i], w, false);
    let take = |i: usize, mode: u8, q: u64, w: Option<(Address, Address)>| with_trailing_markets(
        ix_liquidate_ext(prog, dex, ms[i], t.pfl, liq.tok, mint, vault, TOKEN_PROGRAM_ID, mode, q, w), &[ms[1 - i]]);
    let order = if stranger_a_first { [0, 1] } else { [1, 0] };
    let loser_first = if p.a_bps < p.b_bps { [0, 1] } else { [1, 0] };
    let lk = liq.kp.insecure_clone();
    for i in 1..=p.steps as i64 {
        for (m, bps) in [(ms[0], p.a_bps), (ms[1], p.b_bps)] { e.update_oracle(m, (100 * D as i64 + 10_000 * bps * i / p.steps as i64) as u64, 0, 0); }
        e.touch_oracle(ms[0]);
        if !p.keeper { continue; }
        for m in order { let _ = send(&mut e, &[rf(m, t.pfl)], &[]); }
        for m in loser_first { let _ = send(&mut e, &[rf(m, t.pfl)], &[]); }
        for m in loser_first {
            // the takeover account is refreshed in the same transaction when it already holds positions
            for m2 in loser_first { let _ = send(&mut e, &[rf(m2, liq.pfl)], &[]); }
            let _ = send(&mut e, &[take(m, 1, [p.qa, p.qb][m] * D, Some((liq.pfl, liq.kp.pubkey())))], &[&lk]);
        }
    }
    for m in order { let _ = send(&mut e, &[rf(m, t.pfl)], &[]); }
    for m in order { let _ = send(&mut e, &[take(m, 0, 0, None)], &[]); }
    for m in order { for w in [t.pfl, liq.pfl, lp.pfl] { let _ = send(&mut e, &[rf(m, w)], &[]); } }
    let bad = ms.iter().map(|m| read_u64(&e.svm, m, MKT_TOTAL_POS_PNL).saturating_sub(read_u64(&e.svm, m, MKT_REALIZED_POOL))).sum();
    (bad, ms.iter().all(|m| read_u8(&e.svm, m, MKT_STATUS) == 0))
}

/// Known limit (#384, fixed upstream by one refresh for the whole portfolio): over a price gap in which nobody refreshes, the order decides.
/// Mitigation: a keeper that refreshes the falling position and takes over at least every 2.5% of price move (half the maintenance margin).
#[test]
fn rf_384_known_limit_and_refresh_cadence() {
    let p = |steps, keeper| Path { qa: 100, qb: 100, a_bps: 2_000, b_bps: -1_450, steps, keeper };
    let gap = [path_384(&p(1, false), true), path_384(&p(1, false), false)];
    println!("  +20% / -14.5% in one gap, no keeper: rising position first {:?}, falling position first {:?} (bad debt in millionths, both markets active)", gap[0], gap[1]);
    assert_eq!(gap, [(50 * D, false), (0, true)], "the known limit as documented");
    for steps in [2u64, 3, 4, 6, 15] {
        println!("  same path, keeper every {:.1}%: {:?} / {:?}", 14.5 / steps as f64, path_384(&p(steps, true), true), path_384(&p(steps, true), false));
    }
    // 100 portfolios, moves of up to 30% each way, both orders
    let (mut x, mut depends, mut bad_gap, mut bad) = (0x9E37_79B9_7F4A_7C15u64, 0, 0, Vec::new());
    let mut rnd = |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
    for i in 0..100 {
        let (qa, qb, a_bps, b_bps) = (20 + rnd(80), 20 + rnd(80), rnd(6_000) as i64 - 3_000, -(rnd(3_000) as i64));
        let steps = (a_bps.unsigned_abs().max(b_bps.unsigned_abs())).div_ceil(250).max(1);
        let q = |keeper| Path { qa, qb, a_bps, b_bps, steps, keeper };
        let g = [path_384(&q(false), true), path_384(&q(false), false)];
        depends += (g[0] != g[1]) as u32;
        bad_gap += (g[0].0.max(g[1].0) > 0) as u32;
        for first in [true, false] {
            let r = path_384(&q(true), first);
            if r.0 > 0 || !r.1 { bad.push((i, qa, qb, a_bps, b_bps, first, r)); }
        }
    }
    println!("  100 random portfolios: no keeper: bad debt in {bad_gap}, order decides in {depends}; keeper every 2.5%: bad debt in {}", bad.len());
    assert!(bad.is_empty(), "bad debt although the keeper acted every 2.5%: {bad:?}");
}

/// Known limit (#387): a market whose price stays away longer than `maxStaleness` can be wound down by anyone, for good.
/// Mitigation: one update from anybody who can read the feed (a second pusher) inside the window restarts the clock.
#[test]
fn rf_387_known_limit_and_second_pusher() {
    for second_pusher in [false, true] {
        let mut o = old_price(1);
        o.e.touch_oracle(o.a);
        // 4 windows of silence by the first pusher; the second one steps in when 80% of the window is gone
        for _ in 0..if second_pusher { 4 } else { 0 } {
            o.e.advance_slot(40);
            let ix = ix_start_wind_down(o.e.prog_id, o.a, o.e.payer.pubkey());
            let r = send(&mut o.e, &[ix], &[]);
            assert!(matches!(&r, Err(x) if x.contains("Custom(105)")), "{r:?}");
            o.e.touch_oracle(o.a);
        }
        o.e.advance_slot(if second_pusher { 50 } else { 51 });
        let ix = ix_start_wind_down(o.e.prog_id, o.a, o.e.payer.pubkey());
        let r = send(&mut o.e, &[ix], &[]);
        println!("  second pusher {second_pusher}: wind-down by a stranger -> {r:?}");
        assert_eq!(r.is_err(), second_pusher);
    }
}

/// Known limit (#387): the exit check starts at the age at which anyone may start the wind-down. Alice does both in one transaction and leaves at the
/// last price; the $70 price is then refused and Bob gets nothing. Bob is protected only if a price arrives before Alice acts.
#[test]
fn rf_387_known_limit_wind_down_before_the_withdrawal() {
    let mut o = old_price(51);
    let me = o.alice.kp.insecure_clone();
    let ixs = [ix_start_wind_down(o.e.prog_id, o.a, o.e.payer.pubkey()), o.refresh_ix(o.a, o.alice.pfl), o.withdraw_ix(4_000 * D)];
    send(&mut o.e, &ixs, &[&me]).expect("wind-down, refresh and withdraw in one transaction");
    let (auth, ix) = (o.e.oracle.insecure_clone(), ix_update_oracle(o.e.prog_id, o.a, o.e.oracle.pubkey(), 70 * D, 0, 0));
    let r = send(&mut o.e, &[ix], &[&auth]);
    assert!(matches!(&r, Err(x) if x.contains("Custom(101)")), "no price after the wind-down: {r:?}");
    o.e.refresh(o.a, &o.bob);
    println!("  wind-down first: Alice took $4,000 out, Bob is paid ${:.2} of $3,000", o.e.capital(&o.bob).saturating_sub(100_000 * D) as f64 / 1e6);
    assert_eq!(o.e.capital(&o.bob), 100_000 * D);
    o.e.check("wind-down before the withdrawal");
}

/// Known limit (#408): the auction needs a second bidder. After quiet epochs a single bidder in the last slot gets the pot far under the market price.
/// `rf_408_quiet_time_then_market_price` is the other half: one honest bidder and the price is fair again.
#[test]
fn rf_408_known_limit_single_bidder() {
    let f = fair(9, 4_400); // sold by the old and the new program
    let mut r = reward_market(9, 1_000_000).expect("InitReward");
    for _ in 0..20 { epoch(&mut r, f, false); }
    let (rate, pot) = (read_u64(&r.e.svm, &r.cfg, RATE), token_amount(&r.e.svm, &r.qv));
    // this bidder pays about a quarter of the market price
    let (paid, bid) = epoch(&mut r, f / 4, true);
    let worth = bid as u128 * 1_000_000_000_000 / f;
    println!("  one bidder after 20 quiet epochs: rate {rate}, pot ${:.2}, got ${:.2} for tokens worth ${:.2}", pot as f64 / 1e6, paid as f64 / 1e6, worth as f64 / 1e6);
    assert!(paid > 3 * worth as u64);
}

/// Known limit (#389): the first price after an outage is young but still near the old one, because a price moves at most `maxMoveBps` per update.
/// On an adapter market anyone can bring that price, also Alice, in the same transaction as her withdrawal. The lag lasts for all the updates that follow.
#[test]
fn rf_389_known_limit_first_price_after_an_outage() {
    let mut o = old_price(60);
    let bps = read_u64(&o.e.svm, &o.a, MKT_MAX_MOVE_BPS);
    let first = 100 * D - 100 * D * bps / 10_000;
    let free = 5_000 * D - 100 * (100 * D - first) - 10 * first; // equity at the new price minus 10% initial margin
    let (me, auth) = (o.alice.kp.insecure_clone(), o.e.oracle.insecure_clone());
    let price = ix_update_oracle(o.e.prog_id, o.a, auth.pubkey(), first, 0, 0);
    let (refresh, all, more) = (o.refresh_ix(o.a, o.alice.pfl), o.withdraw_ix(free), o.withdraw_ix(free + D));
    let r = send(&mut o.e, &[price.clone(), refresh.clone(), more], &[&auth, &me]);
    assert!(r.is_err(), "more than the free cash at the first price");
    send(&mut o.e, &[price, refresh, all], &[&auth, &me]).expect("first price, refresh and withdraw in one transaction");
    let (mut p, mut updates) = (first, 0);
    while p > 70 * D { p = (p - p * bps / 10_000).max(70 * D); updates += 1; }
    let (_, bob) = o.price_arrives();
    println!("  first price ${:.2}: Alice took ${:.2} out, {updates} more updates to $70, Bob is paid ${:.2} of $3,000", first as f64 / 1e6, free as f64 / 1e6, bob as f64 / 1e6);
    assert!(updates >= 35 && bob == 5_000 * D - free, "{updates} {bob}");
}

/// Known limit (#408): what a single bidder who looks only at his own gain pays. The lower floor makes this cheaper after a long quiet time.
#[test]
fn rf_408_known_limit_best_single_bid() {
    for (quiet, low, high) in [(10, 600, 750), (20, 30, 60)] {
        let f = fair(9, 4_400);
        let mut r = reward_market(9, 1_000_000).expect("InitReward");
        for _ in 0..quiet { epoch(&mut r, f, false); }
        let (rate, pot) = (read_u64(&r.e.svm, &r.cfg, RATE) as u128, token_amount(&r.e.svm, &r.qv) as u128 + 1_000 * D as u128);
        // payout = pot * bid / (bid + virtual); the gain is largest at bid + virtual = sqrt(pot * virtual * fair)
        let virt = (pot * rate).div_ceil(1_000_000);
        let best = ((pot * virt) as f64 * f as f64 / 1e12).sqrt() as u128;
        let (paid, bid) = epoch(&mut r, best * 1_000_000_000_000 / pot, true);
        let worth = (bid as u128 * 1_000_000_000_000 / f) as u64;
        println!("  one bidder after {quiet} quiet epochs: rate {rate}, pot ${:.2}, got ${:.2} for tokens worth ${:.2}", pot as f64 / 1e6, paid as f64 / 1e6, worth as f64 / 1e6);
        assert!((low * D..high * D).contains(&worth) && paid > 9 * (pot / 10) as u64, "worth {worth} paid {paid}");
    }
}

/// Known limit (#389): closing at the market's own price stays possible at any age. Alice opened an own pair earlier; her position moves to its short
/// side at the old price, and both rich portfolios leave. What her own pair still holds is what Bob can get.
#[test]
fn rf_389_known_limit_close_against_an_own_pair() {
    let mut e = BoringEnv::new(&elf("percolator.so"));
    let a = e.create_market(100 * D, 50, 1000, 500, 50, 0, 100);
    let b = e.create_market(100 * D, 50, 1000, 500, 50, 0, 100);
    let alice = e.create_trader(7_200 * D, 5_000 * D);
    let (p2, p3) = (second_portfolio(&mut e, &alice, 1_100 * D), second_portfolio(&mut e, &alice, 1_100 * D));
    let bob = e.create_trader(100_000 * D, 100_000 * D);
    e.touch_oracle(a);
    e.trade(a, &alice, &bob, 0, 100 * D);
    let me = alice.kp.insecure_clone();
    let pair = ix_trade_ext(e.prog_id, e.dex, a, p3.pfl, me.pubkey(), p2.pfl, me.pubkey(), 0, 100 * D, 0);
    send(&mut e, &[pair], &[&me]).expect("own pair at a young price");
    e.advance_slot(51);
    e.touch_oracle(b);
    let swap = ix_trade_ext(e.prog_id, e.dex, a, alice.pfl, me.pubkey(), p2.pfl, me.pubkey(), 1, 100 * D, 0);
    let out = |t: &Trader, n: u64| ix_withdraw_collateral(e.prog_id, e.dex, t.pfl, me.pubkey(), t.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, n);
    let ixs = [swap, out(&alice, 5_000 * D), out(&p2, 1_100 * D)];
    send(&mut e, &ixs, &[&me]).expect("close at the mark against the own pair, then withdraw without positions");
    let o = Old { e, a, b, alice: p3, p2, bob };
    let (_, paid) = o.price_arrives();
    println!("  own pair: Alice took $6,100 out at the old price, Bob is paid ${:.2} of $3,000", paid as f64 / 1e6);
    assert_eq!(paid, 1_100 * D);
}

/// Known limit (#387) on adapter markets: the age counts from the last crank, and a crank takes a publication up to `maxFeedAge` slots old.
/// A silent feed therefore counts as young for up to `maxFeedAge` + `maxStaleness` slots (here 100 + 100).
#[test]
fn rf_389_known_limit_silent_feed_on_an_adapter_market() {
    let (mut e, m, feed, crank, _) = adapter_405(&elf("percolator.so"), &elf("oracle_adapter.so"), 100 * D, 50, 100, 0);
    let (x, y) = (e.create_trader(5_000 * D, 5_000 * D), e.create_trader(5_000 * D, 5_000 * D));
    e.advance_slot(2);
    feed_405(&mut e, &feed, 100 * D);
    send(&mut e, &[crank.clone()], &[]).expect("crank");
    e.trade(m, &x, &y, 0, 10 * D);
    let kp = x.kp.insecure_clone();
    let (mut seen, mut age) = (Vec::new(), 0);
    for step in [100, 100, 1] {
        age += step;
        e.advance_slot(step);
        let c = send(&mut e, &[crank.clone()], &[]);
        let ixs = [ix_refresh_leg(e.prog_id, e.dex, m, x.pfl, false), with_trailing_markets(ix_withdraw_collateral(e.prog_id, e.dex, x.pfl, kp.pubkey(),
            x.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, D), &[m])];
        let w = send(&mut e, &ixs, &[&kp]);
        println!("  {age} slots after the last publication: crank {c:?}, withdraw {w:?}");
        seen.push((c.is_ok(), w.is_ok(), stale(&w)));
    }
    assert_eq!(seen, [(true, true, false), (false, true, false), (false, false, true)]);
}
