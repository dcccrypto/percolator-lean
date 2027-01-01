//! The reward program with the Core: fees of a market are sold for a token that is then burned.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const SLOTS: u64 = 32;
/// The lowest rate the reward of these stories is set up with: 0.3 target atoms per quote atom.
const LOWEST: u64 = 300_000;

pub(crate) struct Reward {
    pub(crate) w: World,
    pub(crate) program: Address,
    pub(crate) config: Keypair,
    pub(crate) authority: Address,
    pub(crate) mkt: Address,
    pub(crate) quote: Address,
    pub(crate) target: Address,
    pub(crate) escrow: Address,
    pub(crate) epoch: Keypair,
    pub(crate) bidder: Keypair,
    pub(crate) source: Address,
    pub(crate) paid: Address,
    pub(crate) receipt: Keypair,
}

/// The operation that asks the Core for the fees of the market.
pub(crate) const ASKS: u8 = 1;
/// The place of `pendingClaims` in the config.
pub(crate) const PENDING: usize = 344;

impl Reward {
    /// A market whose fees go to a reward, and one trade that paid some. The accounts are there; no call was made yet.
    pub(crate) fn new() -> Self {
        let mut w = World::new();
        let program = Address::new_unique();
        w.svm.add_program(program, &elf("reward_module.so")).unwrap();
        let config = create_prog_acc_kp(&mut w.svm, &program, REW_SIZE);
        let authority = Address::find_program_address(&[b"rewm", config.pubkey().as_ref()], &program).0;
        let terms = Terms { trade_fee_bps: 20, reward_recipient: authority, ..w.terms() };
        let mkt = w.market_with(&terms);
        let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
        w.trade(mkt, &ann, &bob, U).unwrap();
        let bidder = Keypair::new();
        let target = Address::new_unique();
        let data = make_spl_mint(6, 100 * U, &bidder.pubkey());
        let owner = TOKEN_PROGRAM_ID;
        w.svm.set_account(target, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 })
            .unwrap();
        w.svm.airdrop(&bidder.pubkey(), 1_000_000_000).unwrap();
        let quote = create_tok_acc(&mut w.svm, &w.mint, &authority, 0);
        let escrow = create_tok_acc(&mut w.svm, &target, &authority, 0);
        let source = create_tok_acc(&mut w.svm, &target, &bidder.pubkey(), 100 * U);
        let paid = create_tok_acc(&mut w.svm, &w.mint, &bidder.pubkey(), 0);
        let epoch = create_prog_acc_kp(&mut w.svm, &program, EPOCH_SIZE);
        let receipt = create_prog_acc_kp(&mut w.svm, &program, BID_SIZE);
        Reward { w, program, config, authority, mkt, quote, target, escrow, epoch, bidder, source, paid, receipt }
    }

    /// The five calls: set up, start an epoch, bid 10 tokens, settle, claim.
    pub(crate) fn ix(&self, op: u8) -> Instruction {
        let (w, config, bidder) = (&self.w, self.config.pubkey(), self.bidder.pubkey());
        let (changed, read) = (|k| AccountMeta::new(k, false), |k| AccountMeta::new_readonly(k, false));
        let accounts = match op {
            0 => vec![AccountMeta::new(config, true), read(w.core), read(w.dex), read(self.mkt), read(self.authority),
                read(w.mint), read(self.quote), read(self.target), read(self.escrow), read(TOKEN_PROGRAM_ID)],
            1 => vec![changed(config), AccountMeta::new(self.epoch.pubkey(), true), changed(w.dex), changed(self.mkt),
                read(self.authority), read(w.mint), changed(w.vault), changed(self.quote), read(TOKEN_PROGRAM_ID),
                read(w.core)],
            2 => vec![read(config), changed(self.epoch.pubkey()), AccountMeta::new(self.receipt.pubkey(), true),
                AccountMeta::new_readonly(bidder, true), changed(self.source), changed(self.escrow),
                changed(self.target), read(TOKEN_PROGRAM_ID)],
            3 => vec![changed(config), changed(self.epoch.pubkey()), read(self.authority), changed(self.escrow),
                changed(self.target), read(TOKEN_PROGRAM_ID)],
            _ => vec![changed(config), read(self.epoch.pubkey()), changed(self.receipt.pubkey()),
                AccountMeta::new(bidder, true), read(self.authority), changed(self.quote), changed(self.paid),
                read(w.mint), read(TOKEN_PROGRAM_ID)],
        };
        let numbers = match op {
            0 => vec![SLOTS, 1_000, U, LOWEST],
            2 => vec![10 * U],
            _ => vec![],
        };
        let data = [vec![op], numbers.iter().flat_map(|n| n.to_le_bytes()).collect()].concat();
        Instruction { program_id: self.program, accounts, data }
    }

    /// The market is asked for its fees and the next epoch starts.
    pub(crate) fn open(&mut self) -> Sent {
        self.send(1)
    }

    /// The same where the Core is another program.
    pub(crate) fn open_of_another_core(&mut self) -> Sent {
        self.send(1)
    }

    pub(crate) fn send(&mut self, op: u8) -> Sent {
        self.send_ix(self.ix(op))
    }

    pub(crate) fn send_ix(&mut self, ix: Instruction) -> Sent {
        let signers: Vec<&Keypair> = [&self.config, &self.epoch, &self.receipt, &self.bidder].into_iter()
            .filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect();
        self.w.send(ix, &signers)
    }

    /// The call `op` works, after the epoch is over if it settles.
    pub(crate) fn step(&mut self, op: u8) {
        if op == 3 {
            self.w.wait(SLOTS);
        }
        self.send(op).unwrap_or_else(|e| panic!("Op {op}: {e}"));
    }
}

/// The fee of the trade goes through an epoch to the bidder, and the tokens of the bid are burned.
#[test]
fn fees_are_sold_and_the_bid_is_burned() {
    let mut r = Reward::new();
    let fee = r.w.of_market(r.mkt, "rewardAccrued");
    assert!(fee > 0);
    for op in 0..=2 {
        r.step(op);
    }
    assert_eq!((r.w.of_market(r.mkt, "rewardAccrued"), token_amount(&r.w.svm, &r.quote)), (0, fee));
    r.w.check();
    r.send(3).expect_err("the epoch is still open");
    for op in 3..=4 {
        r.step(op);
    }
    // The bids B get B / (B + V) of the pot; at the first rate the reserve bid V is as large as the pot.
    let paid = fee * 10 * U / (10 * U + fee);
    assert_eq!((token_amount(&r.w.svm, &r.paid), token_amount(&r.w.svm, &r.quote)), (paid, fee - paid));
    assert_eq!((token_amount(&r.w.svm, &r.escrow), token_amount(&r.w.svm, &r.source)), (0, 90 * U));
    assert_eq!(read_u64(&r.w.svm, &r.target, 36), 90 * U, "the supply");
    assert_eq!(r.w.svm.get_account(&r.receipt.pubkey()).map_or(0, |a| a.lamports), 0);
}

/// Epochs without bids halve the rate, and it stops at the lowest rate that the reward was set up with.
#[test]
fn the_rate_stops_at_the_lowest() {
    let mut r = Reward::new();
    r.step(0);
    let mut rates = vec![];
    for _ in 0..3 {
        r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
        r.step(1);
        r.step(3);
        rates.push(read_u64(&r.w.svm, &r.config.pubkey(), 312));
    }
    assert_eq!(rates, [U / 2, LOWEST, LOWEST]);
}

/// Each account of the reward, the Core or the token program is too short or too long, with the right bytes as far as
/// it goes. The call is refused; nothing crashes. (#235)
#[test]
fn accounts_of_a_wrong_length() {
    let mut r = Reward::new();
    for op in 0..=4 {
        if op == 3 {
            r.w.wait(SLOTS);
        }
        let accounts: Vec<Address> = r.ix(op).accounts.iter().map(|a| a.pubkey).collect();
        for account in accounts {
            let ours = [r.program, r.w.core, TOKEN_PROGRAM_ID];
            let Some(right) = r.w.svm.get_account(&account).filter(|a| ours.contains(&a.owner)) else { continue };
            for length in [0, 1, 7, 8, right.data.len() - 1, right.data.len() + 1] {
                let mut wrong = right.clone();
                wrong.data.resize(length, 0);
                r.w.svm.set_account(account, wrong).unwrap();
                let error = r.send(op).expect_err(&format!("Op {op}, {} of {length} bytes", right.data.len()));
                let clean = ["InvalidAccountData", "InvalidSeeds", "Custom("].iter().any(|k| error.contains(k));
                assert!(clean, "Op {op}, {} of {length} bytes: {error}", right.data.len());
            }
            r.w.svm.set_account(account, right).unwrap();
        }
        r.send(op).unwrap();
    }
}

/// The setup, the epoch and the receipt of a bid each start in a new account. Without SOL it would be gone after the
/// transaction.
#[test]
fn new_records_need_sol() {
    let mut r = Reward::new();
    for (op, size) in [(0, REW_SIZE), (1, EPOCH_SIZE), (2, BID_SIZE)] {
        let (key, signers) = match op {
            0 => (&r.config, vec![]),
            1 => (&r.epoch, vec![]),
            _ => (&r.receipt, vec![&r.bidder]),
        };
        let ix = r.ix(op);
        r.w.svm.set_account(key.pubkey(), Account::default()).unwrap();
        r.w.needs_sol(key, r.program, size, ix, &signers);
    }
}
