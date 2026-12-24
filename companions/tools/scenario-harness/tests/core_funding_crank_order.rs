//! percolator-lean#412: on an oracle_adapter market nobody can change who pays funding, or how much, by choosing when to crank.
//! Same price path and same trade premium, permissionless cranks at different moments, on the release ELFs.
use scenario_harness::addons::buffertranche::{derive_oracle_auth, ix_adapter_crank, ix_adapter_init, ADAPTER_CFG_SIZE};
use scenario_harness::addons::feedrelay::write_pyth_feed;
use scenario_harness::core::*;
use scenario_harness::world::*;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

struct Fund { w: World, m: MarketId, oa: Address, cfg: Address, feed: Address, owner: Address, alice: UserId, bob: UserId, p0: u64 }
const ID: [u8; 32] = [7u8; 32];
const QTY: u64 = POS_SCALE;

/// `fund8h`: bps per 8 h, `step`: adapter funding bps per crank.
fn fund(price: u64, fund8h: u64, step: u64, usdc: u64) -> Fund {
    let mut w = World::new();
    w.auto_check = false;
    let oa = w.load("core_oracle_adapter");
    let kp = Keypair::new();
    let (auth, _) = derive_oracle_auth(&oa, &kp.pubkey());
    w.alloc_at(kp.pubkey(), &oa, ADAPTER_CFG_SIZE);
    let m = w.market_external(MarketParams { init_price: price, max_move_bps: 5, max_staleness: 9_000, funding_cfg: fund8h << 32, ..Default::default() }, auth);
    let (feed, owner) = (Keypair::new().pubkey(), Keypair::new().pubkey());
    write_pyth_feed(&mut w, &feed, &owner, &ID, price, 0);
    let (payer, core, mkt) = (w.payer.pubkey(), w.core, w.mkt(m));
    let ix = ix_adapter_init(oa, kp.pubkey(), payer, core, mkt, feed, 1, 60, 50, step, &ID);
    w.send_as(&[ix], &[&kp]).unwrap_or_else(|e| panic!("adapter init {e} {:?}", e.logs));
    let (alice, bob) = (w.user("alice", usdc), w.user("bob", usdc));
    w.deposit(alice, usdc).unwrap();
    w.deposit(bob, usdc).unwrap();
    let mut f = Fund { w, m, oa, cfg: kp.pubkey(), feed, owner, alice, bob, p0: price };
    f.w.warp(1);
    f.crank(price);
    f.w.trade(m, alice, bob, TRADE_OPEN, QTY).unwrap_or_else(|e| panic!("open {e} {:?}", e.logs));
    // Core's trade premium as fills 20% below the mark would leave it: the shorts owe funding, more than any cap used here.
    let mkt = f.w.mkt(m);
    let mut a = f.w.svm.get_account(&mkt).unwrap();
    a.data[352..360].copy_from_slice(&((1u64 << 62) - 200_000).to_le_bytes());
    f.w.svm.set_account(mkt, a).unwrap();
    f
}
impl Fund {
    fn crank(&mut self, price: u64) {
        write_pyth_feed(&mut self.w, &self.feed, &self.owner, &ID, price, 1);
        let ix = ix_adapter_crank(self.oa, self.cfg, self.w.mkt(self.m), self.feed, self.w.core);
        self.w.send_as(&[ix], &[]).unwrap_or_else(|e| panic!("crank {e} {:?}", e.logs));
    }
    /// What the long (alice) and the short (bob) have now.
    fn worth(&mut self) -> (i128, i128) {
        for u in [self.bob, self.alice] { self.w.refresh_leg(self.m, u, false).unwrap(); }
        let v = |w: &World, u| (w.equity_in_core(u) + w.pos_pnl(u, self.m)) as i128;
        (v(&self.w, self.alice), v(&self.w, self.bob))
    }
}

/// The feed at slot `t`: +`tick` in every odd window of `window` slots, 0 in every even one. Starts and ends at p0.
fn feed_at(p0: u64, tick: u64, window: u64, t: u64) -> u64 { if (t / window) % 2 == 1 { p0 + tick } else { p0 } }

/// Runs the path, cranks where `when(slot)`, and once at the end. Returns (long, short) change in dollars, number of cranks.
fn path(name: &str, fund8h: u64, step: u64, tick: u64, window: u64, slots: u64, when: impl Fn(u64) -> bool) -> (f64, f64) {
    let p0 = 88_000_000_000u64;
    let mut f = fund(p0, fund8h, step, 60_000);
    let start = f.w.slot();
    let (a0, b0) = f.worth();
    let mut n = 0;
    for t in 1..=slots {
        if !when(t) && t != slots { continue; }
        f.w.set_slot(start + t);
        f.crank(feed_at(p0, tick, window, t));
        n += 1;
    }
    let mark = f.w.mkt_u64(f.m, MKT_MARK_PRICE);
    assert_eq!(mark, f.p0, "the path ends where it began");
    let (a1, b1) = f.worth();
    let (a, b) = ((a1 - a0) as f64 / 1e6, (b1 - b0) as f64 / 1e6);
    println!("FUND cap {fund8h:>4} bps/8h | {name:<34} | {n:>5} cranks | long {a:+10.4} | short {b:+10.4} | end mark {mark}");
    (a, b)
}

/// Flat market, $88,000, tick 1 cent, feed changes every 150 slots (one minute), 14,400 slots (96 min). $88,000 each side.
fn zigzag(fund8h: u64, step: u64) {
    let (win, n) = (150u64, 14_400u64);
    let up = move |t: u64| (t / win) % 2 == 1;
    let plans: [(&str, &dyn Fn(u64) -> bool); 6] = [
        ("at each feed change", &|t| t % win == 0),
        ("only when the feed ticks up", &|t| t % win == 0 && up(t)),
        ("up at its last slot, down at first", &|t| (t % win == win - 1 && up(t)) || (t % win == 0 && !up(t))),
        ("up at its first slot, down at last", &|t| (t % win == 0 && up(t)) || (t % win == win - 1 && !up(t))),
        ("at each change + slot before", &|t| t % win == 0 || t % win == win - 1),
        ("every slot", &|_| true),
    ];
    for (name, when) in plans {
        // Every slot is paid at the cap rate. One update pays at most half of the largest step (2.5 bps here): only the 1000 bps cap with 300 slots between cranks gets there.
        let (mut owed, mut last) = (0.0, 0);
        for t in (1..=n).filter(|t| when(*t) || *t == n) {
            owed += 88_000.0 * (fund8h as f64 * (t - last) as f64 / 72_000.0).min(2.5) / 1e4;
            last = t;
        }
        let (long, short) = path(name, fund8h, step, 10_000, win, n, when);
        // 0.01%: the rounding of the settlements and one cent on the price.
        assert!((long - owed).abs() < owed * 1e-4 && (long + short).abs() < 1e-4, "{name}: the shorts owe {owed}, the longs got {long}");
    }
}
#[test] fn crank_order_zigzag_live() { zigzag(5, 1); }
#[test] fn crank_order_zigzag_max() { zigzag(1_000, 10_000); }
#[test] fn crank_order_funding_off() {
    for when in [|t: u64| t % 150 == 0, |t: u64| t % 150 == 149, |_: u64| true] {
        assert_eq!(path("funding off", 0, 1, 10_000, 150, 3_000, when), (0.0, 0.0));
    }
}

/// The feed account is written only when the price changes (every `win` slots, `step(k)` atoms at change k) and is NOT touched in
/// between, so an extra crank reads the old publication, up to 59.6 s old (limit 60 s). `extra`: slots before a change.
fn posted(name: &str, fund8h: u64, adp: u64, win: u64, changes: u64, moves: &[i64], extra: &[u64]) -> f64 {
    let p0 = 88_000_000_000u64;
    let mut f = fund(p0, fund8h, adp, 60_000);
    let start = f.w.slot();
    let (a0, _) = f.worth();
    let (mut feed, mut cranks) = (p0, 0u64);
    for k in 1..=changes {
        for e in extra.iter().filter(|e| **e < win) {
            f.w.set_slot(start + k * win - e);
            let ix = ix_adapter_crank(f.oa, f.cfg, f.w.mkt(f.m), f.feed, f.w.core);
            f.w.send_as(&[ix], &[]).unwrap_or_else(|e| panic!("extra crank {e} {:?}", e.logs));
            cranks += 1;
        }
        f.w.set_slot(start + k * win);
        feed = (feed as i64 + moves[(k as usize - 1) % moves.len()]) as u64;
        f.crank(feed);
        cranks += 1;
    }
    let mark = f.w.mkt_u64(f.m, MKT_MARK_PRICE);
    assert_eq!(mark, feed, "the mark follows the feed all the time");
    let (a1, _) = f.worth();
    let paid = (a1 - a0) as f64 / 1e6 - (mark as f64 - p0 as f64) / 1e6;
    let slots = win * changes;
    println!("POST cap {fund8h:>4} bps/8h | {name:<58} | {cranks:>5} cranks in {slots} slots | short pays long {paid:+.4} | end mark {mark}");
    paid
}

/// Bob is short and owes. The feed rises $1 a minute and is posted once a minute; an extra crank on the old post used to erase the minute (99% of the funding).
fn posted_all(c: u64, a: u64) {
    let up = [1_000_000i64];
    let base = posted("feed +$1 a minute, keeper at each change", c, a, 150, 96, &up, &[]);
    assert!(base > 0.0, "the shorts pay");
    for (name, extra) in [("+ 1 crank by Bob 1 slot before each change", vec![1u64]), ("+ 1 crank by Bob halfway", vec![75]), ("+ 1 crank by Bob 1 slot after", vec![149]), ("+ all three", vec![149, 75, 1])] {
        let got = posted(name, c, a, 150, 96, &up, &extra);
        assert!((got - base).abs() < base * 1e-3, "{name}: {got}, without it {base}");
    }
}
#[test] fn crank_order_posted_live() { posted_all(5, 1) }
#[test] fn crank_order_posted_max() { posted_all(1_000, 10_000) }
