//! What a bidder has won and not yet claimed, next to a Core that is another program. And the DEX account, which the
//! calls to the Core only read.
use super::*;
use crate::core_reward_tests::{Reward, ASKS, PENDING};
use crate::world::*;

const FEES: u64 = 400_000;

type Bidder = (Keypair, Address, Address, Keypair);

impl Reward {
    /// This reward with another program as its Core: the DEX and the market are records of that program.
    fn of_core(file: &str) -> Self {
        let mut r = Reward::new();
        let other = Address::new_unique();
        r.w.svm.add_program(other, &elf(file)).unwrap();
        for key in [r.w.dex, r.mkt] {
            let mut account = r.w.svm.get_account(&key).unwrap();
            account.owner = other;
            r.w.svm.set_account(key, account).unwrap();
        }
        r.w.core = other;
        r
    }

    fn put(&mut self, account: Address, at: usize, value: u64) {
        let mut held = self.w.svm.get_account(&account).unwrap();
        held.data[at..at + 8].copy_from_slice(&value.to_le_bytes());
        self.w.svm.set_account(account, held).unwrap();
    }

    /// The market's record says that it owes the reward this much.
    fn says(&mut self, accrued: u64) {
        self.put(self.mkt, field("Market", "rewardAccrued").0, accrued);
    }

    fn held(&self) -> u64 {
        token_amount(&self.w.svm, &self.quote)
    }

    /// Another bidder with 90 tokens takes the place of the one before, who is returned.
    fn next_bidder(&mut self) -> Bidder {
        let new = Keypair::new();
        self.w.svm.airdrop(&new.pubkey(), 1_000_000_000).unwrap();
        let source = create_tok_acc(&mut self.w.svm, &self.target, &new.pubkey(), 90 * U);
        let paid = create_tok_acc(&mut self.w.svm, &self.w.mint, &new.pubkey(), 0);
        let receipt = create_prog_acc_kp(&mut self.w.svm, &self.program, BID_SIZE);
        self.now(None, (new, source, paid, receipt)).1
    }

    /// From here on the calls are about this epoch and this bidder.
    fn now(&mut self, epoch: Option<Keypair>, bidder: Bidder) -> (Option<Keypair>, Bidder) {
        let epoch = epoch.map(|e| std::mem::replace(&mut self.epoch, e));
        let old = (std::mem::replace(&mut self.bidder, bidder.0), std::mem::replace(&mut self.source, bidder.1),
            std::mem::replace(&mut self.paid, bidder.2), std::mem::replace(&mut self.receipt, bidder.3));
        (epoch, old)
    }

    /// The Core pays `FEES` once. They are sold in one epoch to one bidder, who has not claimed yet. Returns the
    /// epoch, the bidder and what is owed; the next epoch and the next bidder stand ready.
    fn one_epoch(&mut self) -> (Keypair, Bidder, u64) {
        self.step(0);
        self.put(self.quote, 64, FEES);
        self.says(FEES);
        self.open_of_another_core().unwrap();
        self.step(2);
        self.step(3);
        let owed = read_u64(&self.w.svm, &self.config.pubkey(), PENDING);
        assert!(FEES * 9 / 10 < owed && owed < FEES);
        let next = create_prog_acc_kp(&mut self.w.svm, &self.program, EPOCH_SIZE);
        let first = std::mem::replace(&mut self.epoch, next);
        let bidder = self.next_bidder();
        (first, bidder, owed)
    }

    /// The next epoch, in a market that goes on and has paid new fees. A stranger wants its pot as small as it can be:
    /// 1,000 atoms of its own without the fees, and with them only if the program asks for that. Returns pot and reserve.
    fn smallest_pot(&mut self, traders: &mut [Owner; 2]) -> (u64, u64) {
        self.w.wait(2);
        self.w.price(self.mkt, PRICE);
        self.w.trade(self.mkt, &traders[0], &traders[1], 2 * U).unwrap();
        traders.reverse();
        self.epoch = create_prog_acc_kp(&mut self.w.svm, &self.program, EPOCH_SIZE);
        self.receipt = create_prog_acc_kp(&mut self.w.svm, &self.program, BID_SIZE);
        self.put(self.quote, 64, self.held() + 1_000);
        if self.send(1).is_err() {
            self.open().unwrap();
        }
        let epoch = self.epoch.pubkey();
        (read_u64(&self.w.svm, &epoch, 48), read_u64(&self.w.svm, &epoch, 56))
    }

    fn bids(&mut self, amount: u64) {
        let mut bid = self.ix(2);
        bid.data[1..9].copy_from_slice(&amount.to_le_bytes());
        self.send_ix(bid).unwrap();
    }

    fn rate(&self) -> u64 {
        read_u64(&self.w.svm, &self.config.pubkey(), 312)
    }

    /// Two traders, and a bidder who never runs out of tokens. Returns the traders.
    fn goes_on(&mut self, lowest: u64) -> [Owner; 2] {
        let mut set_up = self.ix(0);
        set_up.data[25..33].copy_from_slice(&lowest.to_le_bytes());
        self.send_ix(set_up).unwrap();
        self.put(self.source, 64, u64::MAX / 2);
        self.put(self.target, 36, u64::MAX / 2);
        [self.w.owner(5_000 * U), self.w.owner(5_000 * U)]
    }

    /// The bidder of the first epoch claims now, and gets all of it.
    fn first_is_paid(&mut self, epoch: Keypair, bidder: Bidder, owed: u64) {
        self.now(Some(epoch), bidder);
        println!("owed {owed}, in the vault {}", self.held());
        let claimed = self.send(4);
        println!("claim: {claimed:?}");
        assert_eq!((claimed.is_ok(), token_amount(&self.w.svm, &self.paid)), (true, owed));
    }
}

/// The market's record says more than what comes. The next epoch is sold and claimed, then the first bidder claims.
#[test]
fn row_a_record_that_says_more() {
    let mut r = Reward::of_core("noop.so");
    let (epoch, bidder, owed) = r.one_epoch();
    r.says(owed);
    r.open_of_another_core().unwrap();
    println!("the next pot {} with {} in the vault, of which {owed} are owed", read_u64(&r.w.svm, &r.epoch.pubkey(), 48),
        r.held());
    for _ in 0..8 {
        r.step(2);
    }
    r.step(3);
    println!("the next bidder claims: {:?}", r.send(4));
    r.first_is_paid(epoch, bidder, owed);
}

/// The Core uses the accounts and the signature that it is given.
#[test]
fn row_b_core_that_uses_what_it_gets() {
    let mut r = Reward::of_core("test_core.so");
    let (epoch, bidder, owed) = r.one_epoch();
    let elsewhere = create_tok_acc(&mut r.w.svm, &r.w.mint, &Address::new_unique(), 0);
    r.w.vault = elsewhere;
    r.says(1);
    let opened = r.open_of_another_core();
    println!("open: {opened:?}, in the vault {}, elsewhere {}", r.held(), token_amount(&r.w.svm, &elsewhere));
    assert_eq!((r.held(), token_amount(&r.w.svm, &elsewhere)), (FEES, 0));
    r.first_is_paid(epoch, bidder, owed);
}

/// The fees are asked for with a DEX account that is read-only.
#[test]
fn row_c_fees_with_a_read_only_dex() {
    let mut r = Reward::new();
    let fee = r.w.of_market(r.mkt, "rewardAccrued");
    assert!(fee > 0);
    r.step(0);
    let mut ix = r.ix(ASKS);
    let dex = r.w.dex;
    ix.accounts.iter_mut().filter(|a| a.pubkey == dex).for_each(|a| a.is_writable = false);
    let asked = r.send_ix(ix);
    println!("asked: {asked:?}");
    assert_eq!((asked.is_ok(), r.held()), (true, fee));
}

/// The market is resolved. It owes the reward less than the smallest batch, and Ann has not claimed her gain. Nothing
/// is sold before she does: her claim sends a buffer without a key to the reward. When nothing more comes, the small
/// rest is sold without a reserve price.
#[test]
fn row_e_the_last_gain_comes_first() {
    for buffer in [5 * U, 0] {
        let mut r = Reward::new();
        let (mkt, traders) = (r.mkt, r.w.portfolios.clone());
        let mut set_up = r.ix(0);
        set_up.data[9..17].copy_from_slice(&U.to_le_bytes()); // the smallest batch
        r.send_ix(set_up).unwrap();
        if buffer > 0 {
            r.w.donate(DEPOSIT_BUFFER, mkt, buffer);
        }
        r.w.prices_without_keeper(&[(mkt, 103 * U)]);
        r.w.wait(MAX_STALENESS + 1);
        r.w.send(r.w.market_ix(START_WIND_DOWN, mkt), &[]).unwrap();
        for pfl in &traders {
            r.w.refresh(*pfl);
            r.w.send(r.w.clear_ix(mkt, *pfl), &[]).unwrap();
        }
        r.w.send(r.w.market_ix(RESOLVE, mkt), &[]).unwrap();
        let fields = ["status", "totalPosPnl", "buffer", "rewardAccrued"];
        let left = |r: &Reward| fields.map(|f| r.w.of_market(mkt, f));
        assert_eq!(left(&r), [RESOLVED, 3 * U, buffer, FEES]);
        let early = r.open();
        println!("the next epoch before her claim, with {buffer} in the buffer: {early:?}");
        assert!(early.is_err_and(|e| e.contains("Custom(408)")));
        r.w.send(r.w.claim_ix(mkt, traders[0]), &[]).unwrap();
        assert_eq!(left(&r)[..3], [RESOLVED, 0, 0]);
        r.open().unwrap();
        let epoch = r.epoch.pubkey();
        let (pot, reserve) = (read_u64(&r.w.svm, &epoch, 48), read_u64(&r.w.svm, &epoch, 56));
        println!("the next epoch after it: {pot}, reserve bid {reserve}");
        assert_eq!((pot, reserve > 0), (FEES + buffer, buffer > 0));
    }
}

/// Ten bids of twice the reserve make the rate 1,024 times as high. They are bids for all the fees, however the pots are
/// opened. (This one and the next hold on the files of before too.)
#[test]
fn row_f_the_rate_goes_up_on_all_the_fees() {
    let mut r = Reward::new();
    let mut traders = r.goes_on(U);
    let mut bids = 0;
    for _ in 0..10 {
        let (_, reserve) = r.smallest_pot(&mut traders);
        r.bids(2 * reserve + 2);
        bids += 2 * reserve + 2;
        r.step(3);
    }
    println!("the next rate: {} after bids of {bids} atoms of the target", r.rate());
    assert_eq!(r.rate(), 1_024 * U);
    assert!(bids > 500 * U, "{bids} atoms are enough");
}

/// The rate falls only while nobody bids for all the fees. One bidder takes half the pot for one token each, when the
/// reserve allows that and the pot is worth looking at: more than 5,000 atoms.
#[test]
fn row_g_the_rate_goes_down_on_all_the_fees() {
    let mut r = Reward::new();
    let mut traders = r.goes_on(1);
    for _ in 0..10 {
        let (pot, reserve) = r.smallest_pot(&mut traders);
        if pot > 5_000 && reserve <= pot / 2 {
            r.bids(pot / 2);
        }
        r.step(3);
    }
    println!("the next rate: {}, with one bidder who looks", r.rate());
    assert!(r.rate() >= U / 4, "the rate is {}", r.rate());
}

/// Nobody trades but a stranger, so there are no fees to sell. With a smallest batch in each epoch, sent to the vault or
/// paid as the fee of its own trade, it moves the rate for little, on the files of before and on these.
#[test]
fn row_h_a_market_without_fees() {
    let mut r = Reward::new();
    let traders = r.goes_on(U);
    r.says(0);
    let (mut bids, mut trades) = (0, 0);
    for _ in 0..10 {
        r.w.wait(2);
        r.w.price(r.mkt, PRICE);
        r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
        r.receipt = create_prog_acc_kp(&mut r.w.svm, &r.program, BID_SIZE);
        r.put(r.quote, 64, r.held() + 1_000);
        if r.send(1).is_err() {
            r.w.trade(r.mkt, &traders[0], &traders[1], 2_500).unwrap(); // a fee of 1,000: it opens, closing is free
            trades += 1;
            r.open().unwrap();
        }
        let reserve = read_u64(&r.w.svm, &r.epoch.pubkey(), 56);
        r.bids(2 * reserve + 2);
        bids += 2 * reserve + 2;
        r.step(3);
    }
    println!("the next rate: {} after bids of {bids} atoms in a market without fees, {trades} own trades", r.rate());
    assert_eq!(r.rate(), 1_024 * U);
    assert!(bids < 5 * U);
}
