//! The reward program with the Core: fees of a market are sold for a token that is then burned.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

const SLOTS: u64 = 32;
/// The lowest rate the reward of these stories is set up with: 0.3 target atoms per quote atom.
const LOWEST: u64 = 300_000;
/// The calls of one story: set up, collect the fees, start an epoch, bid 10 tokens, settle, claim.
pub(crate) const STORY: [u8; 6] = [0, 5, 1, 2, 3, 4];

pub(crate) struct Reward {
    pub(crate) w: World,
    pub(crate) program: Address,
    pub(crate) config: Keypair,
    pub(crate) authority: Address,
    /// The address that the market pays, and that signs `Collect`'s call to the Core.
    pub(crate) claim: Address,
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
pub(crate) const ASKS: u8 = 5;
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
        let claim = Address::find_program_address(&[b"rewc", config.pubkey().as_ref()], &program).0;
        let terms = Terms { trade_fee_bps: 20, reward_recipient: claim, ..w.terms() };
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
        Reward { w, program, config, authority, claim, mkt, quote, target, escrow, epoch, bidder, source, paid, receipt }
    }

    /// The calls of the program. `STORY` is the order in which they go.
    pub(crate) fn ix(&self, op: u8) -> Instruction {
        let (w, config, bidder) = (&self.w, self.config.pubkey(), self.bidder.pubkey());
        let (changed, read) = (|k| AccountMeta::new(k, false), |k| AccountMeta::new_readonly(k, false));
        let accounts = match op {
            0 => vec![AccountMeta::new(config, true), read(w.core), read(w.dex), read(self.mkt), read(self.authority),
                read(w.mint), read(self.quote), read(self.target), read(self.escrow), read(TOKEN_PROGRAM_ID)],
            1 => vec![changed(config), AccountMeta::new(self.epoch.pubkey(), true), read(self.mkt), read(self.claim),
                read(self.quote), read(TOKEN_PROGRAM_ID)],
            5 => vec![read(config), changed(self.mkt), read(self.claim), read(w.dex), read(w.mint), changed(w.vault),
                changed(self.quote), read(TOKEN_PROGRAM_ID), read(w.core)],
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
        self.send(ASKS)?;
        self.send(1)
    }

    /// The same where the Core is another program: after `Collect` its record says that nothing is left.
    pub(crate) fn open_of_another_core(&mut self) -> Sent {
        self.send(ASKS)?;
        let mut market = self.w.svm.get_account(&self.mkt).unwrap();
        let at = field("Market", "rewardAccrued").0;
        market.data[at..at + 8].fill(0);
        self.w.svm.set_account(self.mkt, market).unwrap();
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

    /// The quote vault holds this much.
    fn in_vault(&mut self, amount: u64) {
        let mut vault = self.w.svm.get_account(&self.quote).unwrap();
        vault.data[64..72].copy_from_slice(&amount.to_le_bytes());
        self.w.svm.set_account(self.quote, vault).unwrap();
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
    for op in [0, 5, 1, 2] {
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
    r.step(5);
    let mut rates = vec![];
    for _ in 0..3 {
        r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
        r.step(1);
        r.step(3);
        rates.push(read_u64(&r.w.svm, &r.config.pubkey(), 312));
    }
    assert_eq!(rates, [U / 2, LOWEST, LOWEST]);
}

/// Without money in the vault no epoch starts, and a second `Collect` moves nothing.
#[test]
fn only_money_that_is_there_is_sold() {
    let mut r = Reward::new();
    r.step(0);
    r.step(5);
    let held = token_amount(&r.w.svm, &r.quote);
    // While the market is live, a pot below the smallest batch waits.
    let full = r.w.svm.get_account(&r.quote).unwrap();
    for amount in [0, 999] {
        r.in_vault(amount);
        assert!(r.send(1).is_err_and(|e| e.contains("Custom(408)")), "{amount} is smaller than a batch");
    }
    r.w.svm.set_account(r.quote, full).unwrap();
    r.w.svm.expire_blockhash();
    r.w.svm.expire_blockhash();
    r.step(5);
    assert_eq!(token_amount(&r.w.svm, &r.quote), held);
    r.step(1);
    assert_eq!(read_u64(&r.w.svm, &r.epoch.pubkey(), 48), held, "the pot is what the vault holds");
}

/// A small pot is sold without a reserve price only when the market is over: here it is gone.
#[test]
fn a_small_last_pot_of_a_market_that_is_gone() {
    let mut r = Reward::new();
    r.step(0);
    r.step(5);
    let mut vault = r.w.svm.get_account(&r.quote).unwrap();
    vault.data[64..72].copy_from_slice(&999u64.to_le_bytes());
    r.w.svm.set_account(r.quote, vault).unwrap();
    r.send(1).expect_err("the market is live");
    r.w.svm.set_account(r.mkt, Account::default()).unwrap();
    r.w.svm.expire_blockhash();
    r.step(1);
    let epoch = r.epoch.pubkey();
    assert_eq!((read_u64(&r.w.svm, &epoch, 48), read_u64(&r.w.svm, &epoch, 56)), (999, 0));
}

/// The market is closed, too short, too long, somebody else's or made again: it is no longer this reward's. Nobody is
/// asked for the fees, and the small rest in the vault is sold.
#[test]
fn a_market_that_is_no_longer_there() {
    let other = |m: &mut Account| m.owner = Address::new_unique();
    let again = |m: &mut Account| m.data[field("Market", "marketId").0] ^= 1;
    let changes: [(&str, &dyn Fn(&mut Account)); 5] = [("closed", &|m| *m = Account::default()),
        ("short", &|m| m.data.truncate(m.data.len() - 1)), ("long", &|m| m.data.push(0)), ("other", &other),
        ("again", &again)];
    let mut wrong = vec![];
    for (name, change) in changes {
        let mut r = Reward::new();
        r.step(0);
        assert!(r.w.of_market(r.mkt, "rewardAccrued") > 0);
        let mut market = r.w.svm.get_account(&r.mkt).unwrap();
        change(&mut market);
        r.w.svm.set_account(r.mkt, market).unwrap();
        r.in_vault(999);
        case(&mut wrong, &format!("GONE.{name}.collect"), r.send(5), None);
        assert_eq!((r.w.inner.len(), token_amount(&r.w.svm, &r.quote)), (0, 999), "{name}");
        case(&mut wrong, &format!("GONE.{name}.the-last-pot"), r.send(1), None);
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// While the market owes the reward something no epoch opens, also not on coins that somebody sent, and the rate stays.
/// The fees can be collected at any time, and `Collect` and `StartEpoch` go through in one transaction.
#[test]
fn no_epoch_before_the_fees_are_there() {
    let mut r = Reward::new();
    r.step(0);
    let accrued = |r: &Reward| r.w.of_market(r.mkt, "rewardAccrued");
    let rate = |r: &Reward| read_u64(&r.w.svm, &r.config.pubkey(), 312);
    let fees = accrued(&r);
    r.in_vault(1_000);
    let early = r.send(1);
    assert!(early.as_ref().is_err_and(|e| e.contains("Custom(414)")), "{early:?}");
    assert_eq!((rate(&r), accrued(&r)), (U, fees));
    let both = [r.ix(5), r.ix(1)];
    let (units, bytes) = r.w.send_all(&both, &[&r.epoch]).unwrap();
    println!("Collect and StartEpoch in one transaction: {units} units, {bytes} bytes");
    assert_eq!((read_u64(&r.w.svm, &r.epoch.pubkey(), 48), accrued(&r)), (fees + 1_000, 0));
    // New fees while the epoch runs: the next one does not open without them, and nobody has to wait to collect them.
    let (ann, bob) = (r.w.owner(100 * U), r.w.owner(100 * U));
    r.w.trade(r.mkt, &ann, &bob, U).unwrap();
    let more = accrued(&r);
    assert!(more > 0);
    r.step(3);
    r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
    assert!(r.send(1).is_err_and(|e| e.contains("Custom(414)")));
    r.step(5);
    r.step(1);
    assert_eq!(read_u64(&r.w.svm, &r.epoch.pubkey(), 48), fees + 1_000 + more);
}

/// What bidders have not claimed yet is not sold again: the next pot is the rest, and the claim is paid in full.
#[test]
fn a_claim_that_is_owed_is_not_in_the_next_pot() {
    let mut r = Reward::new();
    for op in [0, 5, 1, 2, 3] {
        r.step(op);
    }
    let owed = read_u64(&r.w.svm, &r.config.pubkey(), PENDING);
    let held = token_amount(&r.w.svm, &r.quote);
    assert!(owed > 0 && owed < held);
    let next = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
    let first = std::mem::replace(&mut r.epoch, next);
    r.step(1);
    assert_eq!(read_u64(&r.w.svm, &r.epoch.pubkey(), 48), held - owed);
    let second = std::mem::replace(&mut r.epoch, first);
    r.step(4);
    assert_eq!(token_amount(&r.w.svm, &r.paid), owed);
    assert_eq!(token_amount(&r.w.svm, &r.quote), read_u64(&r.w.svm, &second.pubkey(), 48));
}

/// Each account of the reward, the Core or the token program is too short or too long, with the right bytes as far as
/// it goes. The call is refused; nothing crashes. (#235)
#[test]
fn accounts_of_a_wrong_length() {
    let mut r = Reward::new();
    for op in STORY {
        if op == 3 {
            r.w.wait(SLOTS);
        }
        let accounts: Vec<Address> = r.ix(op).accounts.iter().map(|a| a.pubkey).collect();
        for account in accounts {
            let ours = [r.program, r.w.core, TOKEN_PROGRAM_ID];
            let Some(right) = r.w.svm.get_account(&account).filter(|a| ours.contains(&a.owner)) else { continue };
            // A market of the wrong length is not this reward's market: `StartEpoch` and `Collect` take it as gone.
            if account == r.mkt && (op == 1 || op == 5) {
                continue;
            }
            for length in [0, 1, 7, 8, right.data.len() - 1, right.data.len() + 1] {
                // `StartEpoch` only reads the vault's amount; the token program makes no longer account.
                if op == 1 && account == r.quote && length > right.data.len() {
                    continue;
                }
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
        if op == 1 {
            r.step(5);
        }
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

/// One line per case, for the reader and for the mutants: what the program answered, and whether it is the answer.
fn case(wrong: &mut Vec<String>, name: &str, sent: Sent, answer: Option<u64>) {
    let right = match (&sent, answer) {
        (Ok(_), None) => true,
        (Err(e), Some(code)) => e.contains(&format!("Custom({code})")),
        _ => false,
    };
    println!("{} {name}: {sent:?}", if right { "ok" } else { "FAIL" });
    if !right {
        wrong.push(name.into());
    }
}

/// `Collect` and `StartEpoch` with one account that is not the reward's: each is refused with its own number.
#[test]
fn accounts_of_somebody_else() {
    let mut r = Reward::new();
    r.step(0);
    r.step(5);
    let (ann, bob) = (r.w.owner(100 * U), r.w.owner(100 * U));
    r.w.trade(r.mkt, &ann, &bob, U).unwrap();
    let other = r.w.market();
    let vault = create_tok_acc(&mut r.w.svm, &r.w.mint, &r.authority, U);
    let nobody = Address::new_unique();
    let mut wrong = vec![];
    for (name, op, at, account, code) in [
        ("COLLECT.core", 5, 8, nobody, 400), ("COLLECT.dex", 5, 3, nobody, 401), ("COLLECT.market", 5, 1, other, 402),
        ("COLLECT.mint", 5, 4, nobody, 403), ("COLLECT.vault", 5, 6, vault, 413), ("COLLECT.claim", 5, 2, nobody, 407),
        ("COLLECT.escrow", 5, 5, r.escrow, 413), ("COLLECT.token", 5, 7, nobody, 120),
        ("START.market", 1, 2, other, 402), ("START.claim", 1, 3, nobody, 407), ("START.vault", 1, 4, vault, 413),
    ] {
        let mut ix = r.ix(op);
        ix.accounts[at].pubkey = account;
        case(&mut wrong, name, r.send_ix(ix), Some(code));
    }
    // the vault belongs to the program that is given as the token program
    let right = r.w.svm.get_account(&r.quote).unwrap();
    r.w.svm.set_account(r.quote, Account { owner: nobody, ..right.clone() }).unwrap();
    let mut ix = r.ix(1);
    ix.accounts[5].pubkey = nobody;
    case(&mut wrong, "START.token", r.send_ix(ix), Some(120));
    r.w.svm.set_account(r.quote, right).unwrap();
    case(&mut wrong, "START.fees-first", r.send(1), Some(414));
    r.step(5);
    r.step(1);
    r.epoch = create_prog_acc_kp(&mut r.w.svm, &r.program, EPOCH_SIZE);
    case(&mut wrong, "START.one-is-open", r.send(1), Some(405));
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// The market pays another address now. `Collect` calls nobody, and what the vault holds is sold to the end, also a pot
/// that is smaller than a batch.
#[test]
fn a_market_that_pays_another_address() {
    let mut r = Reward::new();
    r.step(0);
    let mut market = r.w.svm.get_account(&r.mkt).unwrap();
    let at = field("Market", "rewardRecipient").0;
    market.data[at..at + 32].copy_from_slice(Address::new_unique().as_ref());
    r.w.svm.set_account(r.mkt, market).unwrap();
    let accrued = r.w.of_market(r.mkt, "rewardAccrued");
    assert!(accrued > 0);
    let mut wrong = vec![];
    case(&mut wrong, "OTHER.collect", r.send(5), None);
    assert_eq!((r.w.of_market(r.mkt, "rewardAccrued"), token_amount(&r.w.svm, &r.quote)), (accrued, 0));
    let mut vault = r.w.svm.get_account(&r.quote).unwrap();
    vault.data[64..72].copy_from_slice(&999u64.to_le_bytes());
    r.w.svm.set_account(r.quote, vault).unwrap();
    case(&mut wrong, "OTHER.the-last-pot", r.send(1), None);
    assert!(wrong.is_empty(), "{wrong:?}");
}
