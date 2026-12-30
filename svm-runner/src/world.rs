//! One DEX of the new Core with its markets and portfolios, for all tests.
//!
//! Fields are read by their names in `Percolator/Records.lean`, so there is no second table of offsets.
use super::*;
use crate::new_market::{market_at, Terms};

/// One contract, and one dollar.
pub(crate) const U: u64 = POS_SCALE;
/// The first price of a market here.
pub(crate) const PRICE: u64 = 100 * U;
pub(crate) const MAX_MOVE_BPS: u64 = 75;
pub(crate) const MAX_STALENESS: u64 = 50;

pub(crate) const ACTIVE: u64 = 0;
pub(crate) const WINDING_DOWN: u64 = 1;
pub(crate) const RESOLVED: u64 = 2;

// ---- records ----

/// Where a field lies in its record, and how many bytes it has.
pub(crate) fn field(record: &str, name: &str) -> (usize, usize) {
    type Known = std::collections::HashMap<String, (usize, usize)>;
    static KNOWN: std::sync::OnceLock<Known> = std::sync::OnceLock::new();
    let known = KNOWN.get_or_init(|| {
        let of = |r: &'static str| fields(r).map(move |(n, at, size)| (format!("{r}.{n}"), (at, size)));
        ["Dex", "Market", "Portfolio", "Leg"].into_iter().flat_map(of).collect()
    });
    *known.get(&format!("{record}.{name}")).unwrap_or_else(|| panic!("{record}.{name}"))
}

/// The fields of a record: `| name : type @ offset`.
fn fields(record: &str) -> impl Iterator<Item = (String, usize, usize)> {
    static TEXT: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let text = TEXT.get_or_init(|| std::fs::read_to_string(repo_root().join("Percolator/Records.lean")).unwrap());
    let start = text.find(&format!("svm_struct {record} ")).unwrap_or_else(|| panic!("no record {record}"));
    text[start..].lines().skip(1).map_while(|line| line.trim().strip_prefix("| ")).map(|line| {
        let words: Vec<&str> = line.split_whitespace().collect();
        let size = match words[2] {
            "u8" => 1,
            "u16" => 2,
            "u32" => 4,
            "u64" => 8,
            "pubkey" => 32,
            other => panic!("type {other}"),
        };
        (words[0].to_string(), words[4].parse().unwrap(), size)
    })
}

pub(crate) fn size(record: &str) -> usize {
    fields(record).map(|(_, at, size)| at + size).max().unwrap()
}

/// A number in a record that starts at `base`.
pub(crate) fn number(data: &[u8], base: usize, record: &str, name: &str) -> u64 {
    let (at, size) = field(record, name);
    let mut word = [0; 8];
    word[..size].copy_from_slice(&data[base + at..base + at + size]);
    u64::from_le_bytes(word)
}

/// A position in this market stands in this place.
fn holds(place: &[u8], mkt: Address) -> bool {
    let (at, bytes) = field("Leg", "market");
    number(place, 0, "Leg", "active") != 0 && place[at..at + bytes] == *mkt.as_ref()
}

// ---- the world ----

pub(crate) struct Owner {
    pub kp: Keypair,
    pub tok: Address,
    pub pfl: Address,
}

/// What two owners agree on in one market. Price 0 is the mark.
#[derive(Clone, Copy)]
pub(crate) struct Order {
    pub mkt: Address,
    pub units: u64,
    pub price: u64,
    pub buyer_only_reduces: bool,
    pub seller_only_reduces: bool,
}

impl Order {
    pub fn of(mkt: Address, units: u64) -> Self {
        Order { mkt, units, price: 0, buyer_only_reduces: false, seller_only_reduces: false }
    }
}

pub(crate) struct World {
    pub svm: LiteSVM,
    pub core: Address,
    pub payer: Keypair,
    /// Signs every price, and receives what a market has left for its creator.
    pub admin: Keypair,
    pub mint: Address,
    pub dex: Address,
    pub vault: Address,
    pub markets: Vec<Address>,
    pub portfolios: Vec<Address>,
    /// Every call that worked: its operation and its compute units.
    pub used: Vec<(u8, u64)>,
    /// The data of every call that the programs made to another program in the last transaction.
    pub inner: Vec<Vec<u8>>,
}

/// Compute units and bytes of a transaction, or its error.
pub(crate) type Sent = Result<(u64, usize), String>;

pub(crate) fn elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

impl World {
    pub fn new() -> Self {
        let mut svm = mainnet_svm();
        let core = Address::new_unique();
        svm.add_program(core, &elf("percolator.so")).unwrap();
        set_slot(&mut svm, 100);
        let (payer, admin) = (Keypair::new(), Keypair::new());
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&admin.pubkey(), 100_000_000_000).unwrap();
        let mint = Address::new_unique();
        let data = make_spl_mint(6, 100_000_000 * U, &admin.pubkey());
        let owner = TOKEN_PROGRAM_ID;
        svm.set_account(mint, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
        let (dex, vault) = (mint, mint); // replaced by `new_dex`
        let (markets, portfolios, used, inner) = (vec![], vec![], vec![], vec![]);
        let mut w = World { svm, core, payer, admin, mint, dex, vault, markets, portfolios, used, inner };
        w.new_dex();
        w
    }

    /// From here on everything happens in a new, empty DEX.
    pub fn new_dex(&mut self) {
        let dex = create_prog_acc_kp(&mut self.svm, &self.core, size("Dex"));
        self.dex = dex.pubkey();
        self.vault = derive_dex_vault(&self.core, &self.dex).0;
        self.markets.clear();
        self.portfolios.clear();
        self.send(self.new_dex_ix(), &[&dex]).unwrap();
    }

    /// Op 0. Nobody may freeze the money of this DEX.
    pub fn new_dex_ix(&self) -> Instruction {
        self.ix(vec![0, 0], vec![
            AccountMeta::new(self.dex, true),
            AccountMeta::new(self.payer.pubkey(), true),
            AccountMeta::new_readonly(self.mint, false),
            AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ])
    }

    /// 10% initial and 5% maintenance margin, 0.5% liquidation fee, no trade fee.
    pub fn terms(&self) -> Terms {
        Terms {
            liq_fee_bps: 50,
            max_move_bps: MAX_MOVE_BPS,
            max_staleness: MAX_STALENESS,
            ..Terms::of(self.admin.pubkey())
        }
    }

    pub fn market(&mut self) -> Address {
        self.market_with(&self.terms())
    }

    pub fn market_with(&mut self, terms: &Terms) -> Address {
        let (dex, mint) = (self.dex, self.mint);
        let mkt = market_at(&mut self.svm, &self.payer, self.core, dex, mint, &self.admin, PRICE, terms);
        self.markets.push(mkt);
        mkt
    }

    /// An owner whose portfolio holds `money`.
    pub fn owner(&mut self, money: u64) -> Owner {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), money);
        let pfl = create_prog_acc_kp(&mut self.svm, &self.core, size("Portfolio") + MAX_LEGS * size("Leg"));
        self.send(self.new_portfolio_ix(pfl.pubkey(), kp.pubkey()), &[&pfl, &kp]).unwrap();
        self.portfolios.push(pfl.pubkey());
        let o = Owner { kp, tok, pfl: pfl.pubkey() };
        self.send(self.pay_ix(DEPOSIT, o.pfl, o.kp.pubkey(), o.tok, money), &[&o.kp]).unwrap();
        o
    }

    /// Op 5. Both sign.
    pub fn new_portfolio_ix(&self, pfl: Address, owner: Address) -> Instruction {
        self.ix(vec![5], vec![
            AccountMeta::new_readonly(self.dex, false),
            AccountMeta::new(pfl, true),
            AccountMeta::new_readonly(owner, true),
        ])
    }

    pub fn ix(&self, data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
        Instruction { program_id: self.core, accounts, data }
    }

    pub fn send(&mut self, ix: Instruction, signers: &[&Keypair]) -> Sent {
        self.send_all(&[ix], signers)
    }

    /// Several instructions in one transaction.
    pub fn send_all(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Sent {
        self.svm.expire_blockhash();
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let message = Message::new(ixs, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&all, message, self.svm.latest_blockhash());
        let bytes = legacy_tx_wire_bytes(&tx);
        assert!(bytes <= 1_232, "{bytes} bytes: Solana takes no such transaction, but this machine does");
        let (result, meta) = match self.svm.send_transaction(tx) {
            Ok(meta) => (Ok(meta.compute_units_consumed), meta),
            Err(e) => (Err(format!("{:?}", e.err)), e.meta),
        };
        self.inner = meta.inner_instructions.into_iter().flatten().map(|i| i.instruction.data).collect();
        let units = result?;
        match ixs {
            [ix] if ix.program_id == self.core => self.used.push((ix.data[0], units)),
            _ => {}
        }
        Ok((units, bytes))
    }

    /// The program itself refuses: an error of its own or a missing signature, no crash and no lack of units.
    pub fn refused(&mut self, ix: Instruction, signers: &[&Keypair], why: &str) {
        let error = self.send(ix, signers).expect_err(why);
        let known = ["Custom(", "MissingRequiredSignature", "InvalidAccountOwner", "IllegalOwner",
            "InvalidAccountData", "NotEnoughAccountKeys", "InvalidArgument", "InvalidInstructionData",
            "UninitializedAccount", "AccountNotRentExempt", "IncorrectProgramId"];
        assert!(known.iter().any(|k| error.contains(k)), "{why}: {error}");
    }

    /// The account is too short or too long, with the right bytes as far as it goes. The program says no.
    pub fn wrong_lengths(&mut self, account: Address, ix: &Instruction, signers: &[&Keypair]) {
        let right = self.svm.get_account(&account).unwrap();
        for length in [0, 1, 7, 8, right.data.len() - 1, right.data.len() + 1] {
            let mut wrong = right.clone();
            wrong.data.resize(length, 0);
            self.svm.set_account(account, wrong).unwrap();
            let error = self.send(ix.clone(), signers).expect_err(&format!("{length} bytes"));
            assert!(error.contains("InvalidAccountData"), "{length} bytes: {error}");
        }
        self.svm.set_account(account, right).unwrap();
    }

    /// `key` becomes an account of `program` without SOL, and `ix` uses it in the same transaction: refused, and no
    /// account changes. In an account with SOL the same instruction works.
    pub fn needs_sol(&mut self, key: &Keypair, program: Address, size: usize, ix: Instruction, signers: &[&Keypair]) {
        let system = |data: &[u8]| {
            Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, data, vec![AccountMeta::new(key.pubkey(), true)])
        };
        let allocate = system(&[&8u32.to_le_bytes()[..], &(size as u64).to_le_bytes()].concat());
        let assign = system(&[&1u32.to_le_bytes()[..], program.as_ref()].concat());
        let accounts = |w: &World| ix.accounts.iter().map(|a| w.svm.get_account(&a.pubkey)).collect::<Vec<_>>();
        let before = accounts(self);
        let with_key = [&[key], signers].concat();
        let error = self.send_all(&[allocate, assign, ix.clone()], &with_key).expect_err("it has no SOL");
        assert_eq!(error, "InstructionError(2, AccountNotRentExempt)");
        assert!(accounts(self) == before, "a refused transaction changed an account");

        create_prog_acc_at(&mut self.svm, key.pubkey(), &program, size);
        let signs = ix.accounts.iter().any(|a| a.is_signer && a.pubkey == key.pubkey());
        self.send(ix, if signs { &with_key } else { signers }).unwrap();
    }

    // ---- reading ----

    pub fn data(&self, account: Address) -> Vec<u8> {
        self.svm.get_account(&account).unwrap().data
    }

    pub fn of_market(&self, mkt: Address, name: &str) -> u64 {
        number(&self.data(mkt), 0, "Market", name)
    }

    pub fn of_portfolio(&self, pfl: Address, name: &str) -> u64 {
        number(&self.data(pfl), 0, "Portfolio", name)
    }

    /// The bytes of the portfolio's position in this market.
    pub fn position(&self, pfl: Address, mkt: Address) -> Option<Vec<u8>> {
        self.places(pfl).into_iter().find(|p| holds(p, mkt))
    }

    /// The places for positions in a portfolio.
    fn places(&self, pfl: Address) -> Vec<Vec<u8>> {
        self.data(pfl)[size("Portfolio")..].chunks(size("Leg")).map(|p| p.to_vec()).collect()
    }

    /// Contracts in the position, before cuts of its side.
    pub fn units(&self, o: &Owner, mkt: Address) -> u64 {
        self.of_position(o, mkt, "rawBasis")
    }

    /// A number of the position in this market, 0 without one.
    pub fn of_position(&self, o: &Owner, mkt: Address, name: &str) -> u64 {
        self.position(o.pfl, mkt).map_or(0, |p| number(&p, 0, "Leg", name))
    }

    /// The markets of the portfolio's positions, in ascending market number.
    pub fn markets_of(&self, pfl: Address) -> Vec<Address> {
        self.markets.iter().copied().filter(|m| self.position(pfl, *m).is_some()).collect()
    }

    /// Free and locked money.
    pub fn money(&self, o: &Owner) -> u64 {
        self.of_portfolio(o.pfl, "capital") + self.of_portfolio(o.pfl, "totalLockedMm")
    }

    /// The vault holds exactly what the portfolios and markets say, and open markets have as many longs as shorts.
    pub fn check(&self) {
        let portfolios: u64 = self.portfolios.iter()
            .map(|p| self.of_portfolio(*p, "capital") + self.of_portfolio(*p, "totalLockedMm")).sum();
        let pots = ["realizedPool", "insurance", "rewardAccrued", "buffer"];
        let markets: u64 = self.markets.iter().flat_map(|m| pots.map(|pot| self.of_market(*m, pot))).sum();
        assert_eq!(token_amount(&self.svm, &self.vault), portfolios + markets, "the money in the vault");
        for m in &self.markets {
            if self.of_market(*m, "status") == ACTIVE {
                assert_eq!(self.of_market(*m, "oiLong"), self.of_market(*m, "oiShort"), "as many longs as shorts");
            }
        }
    }

    // ---- acting ----

    /// Every call that moves tokens, except the reward: `op` is one of the constants below, `place` is the portfolio
    /// or the market, and `who` signs.
    pub fn pay_ix(&self, op: u8, place: Address, who: Address, tok: Address, amount: u64) -> Instruction {
        let mut accounts = vec![
            AccountMeta::new_readonly(self.dex, false),
            AccountMeta::new(place, false),
            AccountMeta::new_readonly(who, true),
            AccountMeta::new(tok, false),
            AccountMeta::new_readonly(self.mint, false),
            AccountMeta::new(self.vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ];
        if op == WITHDRAW {
            accounts.extend(self.markets_of(place).into_iter().map(|m| AccountMeta::new_readonly(m, false)));
        }
        let data = [&[op][..], &amount.to_le_bytes()].concat();
        self.ix(data, accounts)
    }

    pub fn withdraw(&mut self, o: &Owner, amount: u64) -> Sent {
        self.send(self.pay_ix(WITHDRAW, o.pfl, o.kp.pubkey(), o.tok, amount), &[&o.kp])
    }

    /// Somebody new pays `amount` into the insurance or the buffer of a market.
    pub fn donate(&mut self, op: u8, mkt: Address, amount: u64) {
        let kp = Keypair::new();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), amount);
        self.send(self.pay_ix(op, mkt, kp.pubkey(), tok, amount), &[&kp]).unwrap();
    }

    /// Op 10: settles the whole portfolio at the newest prices. Anybody may do that.
    pub fn refresh(&mut self, pfl: Address) {
        self.send(self.whole_portfolio_ix(vec![10], pfl), &[]).unwrap();
    }

    /// Op 10 `[10]`, or Op 12 `[12]`, which closes what is broke.
    pub fn whole_portfolio_ix(&self, data: Vec<u8>, pfl: Address) -> Instruction {
        let mut accounts = vec![AccountMeta::new_readonly(self.dex, false), AccountMeta::new(pfl, false)];
        accounts.extend(self.markets_of(pfl).into_iter().map(|m| AccountMeta::new(m, false)));
        self.ix(data, accounts)
    }

    /// Op 11: `buyer` buys `units` from `seller`. Price 0 is the mark.
    pub fn trade_ix(&self, mkt: Address, buyer: &Owner, seller: &Owner, units: u64, price: u64) -> Instruction {
        self.trades_ix(buyer, seller, &[Order { price, ..Order::of(mkt, units) }])
    }

    /// Op 11 in several markets at once. All markets that are traded or that one of the two holds are passed, in
    /// ascending number.
    pub fn trades_ix(&self, buyer: &Owner, seller: &Owner, orders: &[Order]) -> Instruction {
        let mut accounts = vec![
            AccountMeta::new_readonly(self.dex, false),
            AccountMeta::new(buyer.pfl, false),
            AccountMeta::new(seller.pfl, false),
            AccountMeta::new_readonly(buyer.kp.pubkey(), true),
            AccountMeta::new_readonly(seller.kp.pubkey(), true),
        ];
        let theirs = [self.markets_of(buyer.pfl), self.markets_of(seller.pfl)].concat();
        let order = |m: &Address| orders.iter().find(|o| o.mkt == *m);
        let markets: Vec<Address> =
            self.markets.iter().copied().filter(|m| theirs.contains(m) || order(m).is_some()).collect();
        let mut data = vec![11];
        for m in &markets {
            let o = order(m).copied().unwrap_or(Order::of(*m, 0));
            data.extend([o.buyer_only_reduces as u8, o.seller_only_reduces as u8]);
            data.extend(o.units.to_le_bytes());
            data.extend(o.price.to_le_bytes());
        }
        accounts.extend(markets.iter().map(|m| AccountMeta::new(*m, false)));
        self.ix(data, accounts)
    }

    /// `buyer` buys `units` from `seller` at the mark.
    pub fn trade(&mut self, mkt: Address, buyer: &Owner, seller: &Owner, units: u64) -> Sent {
        self.send(self.trade_ix(mkt, buyer, seller, units, 0), &[&buyer.kp, &seller.kp])
    }

    /// Op 15: `taker` takes up to `contracts` of the loser's position. All markets that one of the two holds are
    /// passed, in ascending number.
    pub fn takeover_ix(&self, mkt: Address, loser: Address, taker: &Owner, contracts: u64) -> Instruction {
        let mut accounts = vec![
            AccountMeta::new_readonly(self.dex, false),
            AccountMeta::new(loser, false),
            AccountMeta::new(taker.pfl, false),
            AccountMeta::new_readonly(taker.kp.pubkey(), true),
        ];
        let theirs = [self.markets_of(loser), self.markets_of(taker.pfl)].concat();
        let mut data = vec![15];
        for m in self.markets.iter().filter(|m| theirs.contains(m)) {
            data.extend((if *m == mkt { contracts } else { 0 }).to_le_bytes());
            accounts.push(AccountMeta::new(*m, false));
        }
        self.ix(data, accounts)
    }

    /// `taker` takes what is needed.
    pub fn takeover(&mut self, mkt: Address, loser: &Owner, taker: &Owner) -> Sent {
        self.send(self.takeover_ix(mkt, loser.pfl, taker, u64::MAX), &[&taker.kp])
    }

    /// Op 13 closes one position of a market that winds down.
    pub fn clear_ix(&self, mkt: Address, pfl: Address) -> Instruction {
        self.ix(vec![13], vec![AccountMeta::new(mkt, false), AccountMeta::new(pfl, false)])
    }

    /// Op 17 pays the claim that is left after the end. The data names its place in the portfolio.
    pub fn claim_ix(&self, mkt: Address, pfl: Address) -> Instruction {
        let place = self.places(pfl).iter().position(|p| holds(p, mkt)).unwrap() as u8;
        self.ix(vec![17, place], vec![AccountMeta::new(mkt, false), AccountMeta::new(pfl, false)])
    }

    /// Op 14 starts the wind-down, Op 16 resolves. Anybody may call them.
    pub fn market_ix(&self, op: u8, mkt: Address) -> Instruction {
        self.ix(vec![op], vec![AccountMeta::new(mkt, false)])
    }

    /// Op 19: the owner closes the empty portfolio.
    pub fn close_portfolio_ix(&self, pfl: Address, owner: Address) -> Instruction {
        self.ix(vec![19], vec![AccountMeta::new(pfl, false), AccountMeta::new(owner, true)])
    }

    /// Op 26: the resolved, empty market goes, and its SOL goes to `rent_to`.
    pub fn close_market_ix(&self, mkt: Address, rent_to: Address) -> Instruction {
        self.ix(vec![26], vec![AccountMeta::new(mkt, false), AccountMeta::new(rent_to, false)])
    }

    /// Everybody without a position takes everything out. Returns what each one gets.
    pub fn all_withdraw<const N: usize>(&mut self, owners: [&Owner; N]) -> [u64; N] {
        owners.map(|o| {
            let (all, before) = (self.money(o), token_amount(&self.svm, &o.tok));
            self.withdraw(o, all).unwrap();
            assert_eq!(token_amount(&self.svm, &o.tok), before + all);
            all
        })
    }

    /// A keeper settles everybody. The second round hands out what the losers paid in the first.
    pub fn keeper(&mut self) {
        for _ in 0..2 {
            for pfl in self.portfolios.clone() {
                self.refresh(pfl);
            }
        }
    }

    /// A keeper who goes on when a portfolio is broke.
    pub fn keeper_if(&mut self) {
        for pfl in self.portfolios.clone() {
            let _ = self.send(self.whole_portfolio_ix(vec![10], pfl), &[]);
        }
    }

    /// One new price, in this slot.
    pub fn price(&mut self, mkt: Address, price: u64) {
        self.price_if(mkt, price).unwrap();
    }

    /// The same, where the market may refuse it, because it winds down.
    pub fn price_if(&mut self, mkt: Address, price: u64) -> Sent {
        let admin = self.admin.insecure_clone();
        self.send(ix_update_oracle(self.core, mkt, admin.pubkey(), price, 0, 0), &[&admin])
    }

    /// Prices go to these targets, all other active markets keep theirs, and nobody settles anything. Every market
    /// gets an update every two slots, each by the largest step or less.
    pub fn prices_without_keeper(&mut self, targets: &[(Address, u64)]) {
        while !self.update(targets) {}
    }

    /// The same, and the keeper settles after every update.
    pub fn prices(&mut self, targets: &[(Address, u64)]) {
        loop {
            let there = self.update(targets);
            self.keeper();
            if there {
                return;
            }
        }
    }

    /// Says whether all targets are reached.
    fn update(&mut self, targets: &[(Address, u64)]) -> bool {
        self.wait(2);
        let mut there = true;
        for mkt in self.markets.clone() {
            if self.of_market(mkt, "status") != ACTIVE {
                continue;
            }
            let old = self.of_market(mkt, "markPrice");
            let target = targets.iter().find(|(m, _)| *m == mkt).map_or(old, |(_, p)| *p);
            let most = old * MAX_MOVE_BPS / 10_000;
            let new = target.clamp(old - most, old + most);
            there &= new == target;
            self.price(mkt, new);
        }
        there
    }

    pub fn wait(&mut self, slots: u64) {
        let slot = get_slot(&self.svm) + slots;
        set_slot(&mut self.svm, slot);
    }
}

pub(crate) const DEPOSIT: u8 = 6;
pub(crate) const WITHDRAW: u8 = 7;
pub(crate) const DEPOSIT_INSURANCE: u8 = 8;
pub(crate) const WITHDRAW_INSURANCE: u8 = 9;
pub(crate) const DEPOSIT_BUFFER: u8 = 24;
pub(crate) const WITHDRAW_BUFFER: u8 = 25;
pub(crate) const START_WIND_DOWN: u8 = 14;
pub(crate) const RESOLVE: u8 = 16;
