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
