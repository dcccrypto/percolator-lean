//! `World`: a LiteSVM bank with the live mainnet feature set, the Core ELFs, users, markets, and conservation checks
//! after every transaction.
//!
//! A scenario script calls `World` methods (`user`, `deposit`, `market`, `set_price`, `trade`, `liquidate`, ...). Every
//! method that lands a transaction runs [`World::check`] afterwards and records any broken invariant in
//! [`World::violations`] (it does not panic, so a scenario can report FAIL with the step that broke it).
use crate::core::*;
use crate::elfs;
use litesvm::LiteSVM;
use live_svm::{live_svm, Net};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UserId(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MarketId(pub usize);

pub struct User {
    pub name: String,
    pub kp: Keypair,
    pub tok: Address,
    pub pfl: Address,
}

pub enum Oracle {
    /// The market's oracle authority is this keypair and prices come from Core Op 4.
    Key(Keypair),
    /// Another program owns the price (FeedRelay PDA, adapter). `set_price` is not available.
    External(Address),
}

pub struct Market {
    pub addr: Address,
    pub id: u64,
    pub oracle: Oracle,
    pub params: MarketParams,
}

/// A failed transaction: the custom error code of the failing instruction when there is one.
#[derive(Clone, Debug)]
pub struct Fail {
    pub code: Option<u32>,
    pub ix_index: Option<usize>,
    pub text: String,
    pub logs: Vec<String>,
}
impl std::fmt::Display for Fail {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.text)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Sent {
    pub cu: u64,
    pub logs: Vec<String>,
}

/// Position of a user on a market, with the effective (post-ADL) size as `legCloseCapU64` computes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leg {
    pub side: u8,
    pub raw_basis: u64,
    pub effective: u64,
    pub pos_pnl: u64,
    pub entry_k: u64,
    pub locked_mm: u64,
}

pub struct World {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub admin: Keypair,
    pub core: Address,
    pub mint: Address,
    pub dex: Address,
    pub vault: Address,
    pub users: Vec<User>,
    pub markets: Vec<Market>,
    /// Extra portfolios and markets that were created by an add-on (CPI) and must be counted in the sums.
    pub extra_portfolios: Vec<Address>,
    pub extra_markets: Vec<Address>,
    /// true when every Core portfolio is registered (users + extra). Then Σ portfolio capital == C is exact.
    pub portfolios_complete: bool,
    pub violations: Vec<String>,
    pub trace: Vec<String>,
    pub steps: usize,
    pub auto_check: bool,
    pub net: Net,
}

fn token_mint_data(decimals: u8, supply: u64, auth: &Address) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..36].copy_from_slice(auth.as_ref());
    d[36..44].copy_from_slice(&supply.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    d
}

fn token_acct_data(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

pub fn parse_custom(text: &str) -> Option<u32> {
    let i = text.find("Custom(")?;
    let rest = &text[i + 7..];
    let j = rest.find(')')?;
    rest[..j].parse().ok()
}

impl World {
    /// Mainnet feature set, Core `percolator` loaded from the certified ELF at a fresh program id, a 6-decimal quote
    /// mint, an initialised Dex. Slot 100.
    pub fn new() -> World {
        Self::new_on(Net::Mainnet)
    }

    pub fn new_on(net: Net) -> World {
        let mut svm = live_svm(net);
        let core = Keypair::new().pubkey();
        svm.add_program(core, &elfs::load("core_percolator")).expect("load Core ELF");
        let payer = Keypair::new();
        let admin = Keypair::new();
        svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
        svm.airdrop(&admin.pubkey(), 10_000_000_000).unwrap();
        let mint = Keypair::new().pubkey();
        svm.set_account(
            mint,
            Account { lamports: 10_000_000, data: token_mint_data(6, 1_000_000_000_000_000, &admin.pubkey()), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 },
        )
        .unwrap();
        let dex = Keypair::new().pubkey();
        svm.set_account(dex, Account { lamports: 100_000_000, data: vec![0u8; DEX_SIZE], owner: core, executable: false, rent_epoch: 0 }).unwrap();
        let (vault, bump) = derive_dex_vault(&core, &dex);
        let mut w = World {
            svm,
            payer,
            admin,
            core,
            mint,
            dex,
            vault,
            users: vec![],
            markets: vec![],
            extra_portfolios: vec![],
            extra_markets: vec![],
            portfolios_complete: true,
            violations: vec![],
            trace: vec![],
            steps: 0,
            auto_check: true,
            net,
        };
        w.set_slot(100);
        let ix = ix_init_dex(core, dex, w.admin.pubkey(), mint, vault, bump, 6);
        let admin = w.admin.insecure_clone();
        w.send_as(&[ix], &[&admin]).expect("InitDex");
        w
    }

    // ---- clock -----------------------------------------------------------------------------------------------------
    pub fn slot(&self) -> u64 {
        let c: Clock = self.svm.get_sysvar();
        c.slot
    }
    pub fn set_slot(&mut self, slot: u64) {
        let mut c: Clock = self.svm.get_sysvar();
        c.slot = slot;
        // 400 ms per slot from a fixed genesis, so programs that read unix time and slot see one timeline
        c.unix_timestamp = 1_800_000_000 + (slot as i64) * 2 / 5;
        self.svm.set_sysvar(&c);
        self.svm.expire_blockhash();
    }
    pub fn warp(&mut self, slots: u64) {
        let s = self.slot() + slots;
        self.set_slot(s);
    }
    pub fn unix_time(&self) -> i64 {
        let c: Clock = self.svm.get_sysvar();
        c.unix_timestamp
    }

    // ---- raw sending -----------------------------------------------------------------------------------------------
    /// Send `ixs` signed by the world payer plus `signers`. Does not run the invariants.
    pub fn send_raw(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<Sent, Fail> {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, bh);
        match self.svm.send_transaction(tx) {
            Ok(r) => Ok(Sent { cu: r.compute_units_consumed, logs: r.logs }),
            Err(e) => {
                let text = format!("{:?}", e.err);
                let code = parse_custom(&text);
                let ix_index = text.strip_prefix("InstructionError(").and_then(|s| s.split(',').next()).and_then(|s| s.parse().ok());
                Err(Fail { code, ix_index, text, logs: e.meta.logs })
            }
        }
    }

    /// Like [`send_raw`] and then the invariants run (a landed tx is one scenario step).
    pub fn send_as(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<Sent, Fail> {
        let r = self.send_raw(ixs, signers);
        if r.is_ok() {
            self.steps += 1;
            if self.auto_check {
                self.check_labelled(&format!("step {}", self.steps));
            }
        }
        r
    }

    /// Send with the keypairs of the named users as signers.
    pub fn send_users(&mut self, ixs: &[Instruction], users: &[UserId]) -> Result<Sent, Fail> {
        let kps: Vec<Keypair> = users.iter().map(|u| self.users[u.0].kp.insecure_clone()).collect();
        let refs: Vec<&Keypair> = kps.iter().collect();
        self.send_as(ixs, &refs)
    }

    pub fn note(&mut self, s: impl Into<String>) {
        let s = s.into();
        self.trace.push(format!("[slot {}] {}", self.slot(), s));
    }

    // ---- programs --------------------------------------------------------------------------------------------------
    /// Load a certified add-on or Core companion ELF at a fresh program id.
    pub fn load(&mut self, elf: &str) -> Address {
        let id = Keypair::new().pubkey();
        self.load_at(elf, id);
        id
    }
    pub fn load_at(&mut self, elf: &str, id: Address) {
        let bytes = elfs::load(elf);
        self.svm.add_program(id, &bytes).unwrap_or_else(|e| panic!("load {elf}: {e:?}"));
        self.note(format!("loaded {elf} sha256 {} at {id}", &elfs::entry(elf).sha256[..8]));
    }

    /// A program-owned data account of `size` zero bytes, funded for rent.
    pub fn alloc(&mut self, owner: &Address, size: usize) -> Address {
        let a = Keypair::new().pubkey();
        self.alloc_at(a, owner, size);
        a
    }
    pub fn alloc_at(&mut self, a: Address, owner: &Address, size: usize) {
        self.svm
            .set_account(a, Account { lamports: 1_000_000_000, data: vec![0u8; size], owner: *owner, executable: false, rent_epoch: 0 })
            .unwrap();
    }
    pub fn set_data(&mut self, a: &Address, owner: &Address, data: Vec<u8>) {
        self.svm.set_account(*a, Account { lamports: 1_000_000_000, data, owner: *owner, executable: false, rent_epoch: 0 }).unwrap();
    }
    pub fn fund_sol(&mut self, a: &Address, lamports: u64) {
        self.svm.airdrop(a, lamports).unwrap();
    }

    // ---- users, tokens ---------------------------------------------------------------------------------------------
    /// New wallet with `usdc` whole quote tokens in its token account and an initialised Core portfolio (no deposit).
    pub fn user(&mut self, name: &str, usdc: u64) -> UserId {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        let tok = Keypair::new().pubkey();
        self.svm
            .set_account(tok, Account { lamports: 10_000_000, data: token_acct_data(&self.mint, &kp.pubkey(), usdc * 1_000_000), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
            .unwrap();
        let core = self.core;
        let pfl = self.alloc(&core, PFL_SIZE);
        let id = UserId(self.users.len());
        self.users.push(User { name: name.into(), kp, tok, pfl });
        let ix = ix_init_portfolio(core, self.dex, pfl, self.users[id.0].kp.pubkey());
        self.send_users(&[ix], &[id]).unwrap_or_else(|e| panic!("InitPortfolio {name}: {e}"));
        self.note(format!("user {name}: wallet {} tok {} pfl {}", self.users[id.0].kp.pubkey(), tok, pfl));
        id
    }

    /// The wallet address of a user.
    pub fn key(&self, u: UserId) -> Address {
        self.users[u.0].kp.pubkey()
    }
    /// The wallet that created the Dex (and every market, as `creator`).
    pub fn admin_key(&self) -> Address {
        self.admin.pubkey()
    }

    pub fn tok_balance(&self, tok: &Address) -> u64 {
        u64::from_le_bytes(self.svm.get_account(tok).expect("token account").data[64..72].try_into().unwrap())
    }
    pub fn wallet_usdc(&self, u: UserId) -> u64 {
        self.tok_balance(&self.users[u.0].tok)
    }

    /// Extra token account for `owner` holding `base_units` of the quote mint (for add-on flows).
    pub fn token_account(&mut self, owner: &Address, base_units: u64) -> Address {
        let tok = Keypair::new().pubkey();
        let mint = self.mint;
        self.svm
            .set_account(tok, Account { lamports: 10_000_000, data: token_acct_data(&mint, owner, base_units), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
            .unwrap();
        tok
    }

    /// Markets of the open legs of portfolio `pfl`, except `exclude`.
    pub fn other_leg_markets(&self, pfl: &Address, exclude: &Address) -> Vec<Address> {
        let mut out = vec![];
        for i in 0..MAX_LEGS {
            let base = LEG_HEADER + i * LEG_STRIDE;
            if self.read_u8(pfl, base + LEG_ACTIVE) != 0 && self.read_u8(pfl, base + LEG_SIDE) != 0 {
                let acc = self.svm.get_account(pfl).unwrap();
                let mut kb = [0u8; 32];
                kb.copy_from_slice(&acc.data[base + 16..base + 48]);
                let m = Address::from(kb);
                if &m != exclude && !out.contains(&m) {
                    out.push(m);
                }
            }
        }
        out
    }

    /// What a client does before an op that needs every other leg fresh: a RefreshLeg per other open leg of each portfolio
    /// (same tx, no signer) and the other legs' markets appended to `main` as trailing read-only accounts.
    pub fn with_fresh_legs(&self, mut main: Instruction, pfls: &[Address], mkt: &Address) -> Vec<Instruction> {
        let mut ixs = vec![];
        let mut trailing: Vec<Address> = vec![];
        for p in pfls {
            for om in self.other_leg_markets(p, mkt) {
                ixs.push(ix_refresh_leg(self.core, self.dex, om, *p, false));
                if !trailing.contains(&om) {
                    trailing.push(om);
                }
            }
        }
        for t in trailing {
            if !main.accounts.iter().any(|a| a.pubkey == t) {
                main.accounts.push(solana_instruction::AccountMeta::new_readonly(t, false));
            }
        }
        ixs.push(main);
        ixs
    }

    pub fn deposit(&mut self, u: UserId, usdc: u64) -> Result<Sent, Fail> {
        let us = &self.users[u.0];
        let ix = ix_collateral(self.core, self.dex, us.pfl, us.kp.pubkey(), us.tok, self.mint, self.vault, usdc * 1_000_000, false);
        self.send_users(&[ix], &[u])
    }
    pub fn withdraw(&mut self, u: UserId, base_units: u64) -> Result<Sent, Fail> {
        let us = &self.users[u.0];
        let ix = ix_collateral(self.core, self.dex, us.pfl, us.kp.pubkey(), us.tok, self.mint, self.vault, base_units, true);
        let none = Address::default();
        let ixs = self.with_fresh_legs(ix, &[us.pfl], &none);
        self.send_users(&ixs, &[u])
    }

    // ---- markets ---------------------------------------------------------------------------------------------------
    /// Create a market whose oracle authority is a fresh keypair (prices via `set_price`).
    pub fn market(&mut self, p: MarketParams) -> MarketId {
        let oracle = Keypair::new();
        self.svm.airdrop(&oracle.pubkey(), 1_000_000_000).unwrap();
        let oa = oracle.pubkey();
        self.market_with(p, oa, Oracle::Key(oracle))
    }

    /// Create a market whose oracle authority is `auth` (a program PDA); the caller drives prices through that program.
    pub fn market_external(&mut self, p: MarketParams, auth: Address) -> MarketId {
        self.market_with(p, auth, Oracle::External(auth))
    }

    fn market_with(&mut self, p: MarketParams, auth: Address, oracle: Oracle) -> MarketId {
        let core = self.core;
        let mkt = self.alloc(&core, MKT_SIZE);
        let creator = self.admin.insecure_clone();
        let ix = ix_create_market(core, self.dex, mkt, self.mint, auth, creator.pubkey(), &p);
        self.send_as(&[ix], &[&creator]).unwrap_or_else(|e| panic!("CreateMarket: {e}"));
        let id = self.read_u64(&mkt, MKT_MARKET_ID);
        let m = MarketId(self.markets.len());
        self.markets.push(Market { addr: mkt, id, oracle, params: p });
        self.note(format!("market {} id {} at {}", m.0, id, mkt));
        m
    }

    pub fn mkt(&self, m: MarketId) -> Address {
        self.markets[m.0].addr
    }

    /// Fund the market insurance bucket (Op 8) from `from`'s wallet.
    pub fn fund_insurance(&mut self, m: MarketId, from: UserId, usdc: u64) -> Result<Sent, Fail> {
        let us = &self.users[from.0];
        let ix = ix_pool(self.core, 8, self.dex, self.mkt(m), us.kp.pubkey(), us.tok, self.mint, self.vault, usdc * 1_000_000);
        self.send_users(&[ix], &[from])
    }
    /// Fund the market buffer bucket (Op 24).
    pub fn fund_buffer(&mut self, m: MarketId, from: UserId, usdc: u64) -> Result<Sent, Fail> {
        let us = &self.users[from.0];
        let ix = ix_pool(self.core, 24, self.dex, self.mkt(m), us.kp.pubkey(), us.tok, self.mint, self.vault, usdc * 1_000_000);
        self.send_users(&[ix], &[from])
    }

    /// Step the mark to `target` through Core's per-slot clamp (`maxMoveBps`), one slot per update. Panics if the market
    /// has no keypair oracle.
    pub fn set_price(&mut self, m: MarketId, target: u64) {
        let mkt = self.mkt(m);
        let max_move = self.read_u64(&mkt, MKT_MAX_MOVE_BPS);
        let mut cur = self.read_u64(&mkt, MKT_MARK_PRICE);
        let mut guard = 0;
        while cur != target {
            guard += 1;
            assert!(guard < 2000, "set_price did not converge: {cur} -> {target}");
            let next_slot = self.slot() + 1;
            self.set_slot(next_slot);
            let last = self.read_u64(&mkt, MKT_LAST_ORACLE_SLOT);
            let eff = if next_slot == last + 1 && max_move > 1 { max_move / 2 } else { max_move };
            let step = (((cur as u128 * eff as u128) / 10_000) as u64).max(1);
            let next = if target > cur { cur.saturating_add(step).min(target) } else { cur.saturating_sub(step).max(target) };
            let kp = match &self.markets[m.0].oracle {
                Oracle::Key(k) => k.insecure_clone(),
                Oracle::External(_) => panic!("market {} has an external oracle; drive it through its program", m.0),
            };
            let ix = ix_update_oracle(self.core, mkt, kp.pubkey(), next, 0, 0);
            self.send_as(&[ix], &[&kp]).unwrap_or_else(|e| panic!("UpdateOracle {cur}->{next}: {e}"));
            cur = next;
        }
        self.note(format!("market {} price -> {}", m.0, target as f64 / POS_SCALE as f64));
    }

    /// One oracle update to exactly `price` in a new slot (no stepping). Returns the error if Core refuses the move.
    pub fn try_set_price(&mut self, m: MarketId, price: u64) -> Result<Sent, Fail> {
        let next_slot = self.slot() + 1;
        self.set_slot(next_slot);
        let kp = match &self.markets[m.0].oracle {
            Oracle::Key(k) => k.insecure_clone(),
            Oracle::External(_) => panic!("external oracle"),
        };
        let ix = ix_update_oracle(self.core, self.mkt(m), kp.pubkey(), price, 0, 0);
        self.send_as(&[ix], &[&kp])
    }

    /// Op 11. `buyer` goes long / `seller` goes short (or the reverse for a close). Quantity in base units (POS_SCALE).
    pub fn trade(&mut self, m: MarketId, buyer: UserId, seller: UserId, mode: u8, qty: u64) -> Result<Sent, Fail> {
        let (b, s) = (&self.users[buyer.0], &self.users[seller.0]);
        let ix = ix_trade(self.core, self.dex, self.mkt(m), b.pfl, b.kp.pubkey(), s.pfl, s.kp.pubkey(), mode, qty, 0);
        let ixs = self.with_fresh_legs(ix, &[b.pfl, s.pfl], &self.mkt(m));
        self.send_users(&ixs, &[buyer, seller])
    }

    /// Op 12 from a keeper wallet `keeper` (token account receives the liquidation fee).
    pub fn liquidate(&mut self, m: MarketId, victim: UserId, keeper: UserId, mode: u8, req_qty: u64) -> Result<Sent, Fail> {
        let (v, k) = (&self.users[victim.0], &self.users[keeper.0]);
        let ix = ix_liquidate(self.core, self.dex, self.mkt(m), v.pfl, k.tok, self.mint, self.vault, mode, req_qty, None);
        let ixs = self.with_fresh_legs(ix, &[v.pfl], &self.mkt(m));
        self.send_as(&ixs, &[])
    }

    /// Op 12 mode 1: `liquidator` takes over the victim's leg (needs a portfolio with margin; solvent victims only).
    pub fn liquidate_takeover(&mut self, m: MarketId, victim: UserId, liquidator: UserId, req_qty: u64) -> Result<Sent, Fail> {
        let (v, l) = (&self.users[victim.0], &self.users[liquidator.0]);
        let ix = ix_liquidate(self.core, self.dex, self.mkt(m), v.pfl, l.tok, self.mint, self.vault, 1, req_qty, Some((l.pfl, l.kp.pubkey())));
        let ixs = self.with_fresh_legs(ix, &[v.pfl, l.pfl], &self.mkt(m));
        self.send_users(&ixs, &[liquidator])
    }

    /// Op 14. Anyone can start the wind-down once the oracle is stale (the caller signs).
    pub fn start_wind_down(&mut self, m: MarketId, caller: UserId) -> Result<Sent, Fail> {
        let ix = ix_start_wind_down(self.core, self.mkt(m), self.users[caller.0].kp.pubkey());
        self.send_users(&[ix], &[caller])
    }
    /// Op 16 (permissionless).
    pub fn resolve_market(&mut self, m: MarketId) -> Result<Sent, Fail> {
        let ix = ix_resolve_market(self.core, self.dex, self.mkt(m));
        self.send_as(&[ix], &[])
    }
    /// Op 17 (permissionless): settle the user's leg on a resolved market.
    pub fn claim_resolved(&mut self, m: MarketId, u: UserId) -> Result<Sent, Fail> {
        let ix = ix_dex_mkt_pfl(self.core, 17, self.dex, self.mkt(m), self.users[u.0].pfl);
        self.send_as(&[ix], &[])
    }
    /// Op 13 (permissionless).
    pub fn clear_dead_leg(&mut self, m: MarketId, u: UserId) -> Result<Sent, Fail> {
        let ix = ix_dex_mkt_pfl(self.core, 13, self.dex, self.mkt(m), self.users[u.0].pfl);
        self.send_as(&[ix], &[])
    }
    /// Op 21: the market's reward recipient (a user wallet here) claims accrued fees (`amount` 0 = all) to its token account.
    pub fn claim_reward(&mut self, m: MarketId, recipient: UserId, amount: u64) -> Result<Sent, Fail> {
        let r = &self.users[recipient.0];
        let ix = ix_claim_reward(self.core, self.dex, self.mkt(m), r.kp.pubkey(), r.tok, self.mint, self.vault, amount);
        self.send_users(&[ix], &[recipient])
    }
    /// Op 9 / 25: the insurance / buffer authority (the Dex `admin` wallet when the market was created with it) withdraws.
    pub fn pool_withdraw_admin(&mut self, m: MarketId, op: u8, dest: UserId, base_units: u64) -> Result<Sent, Fail> {
        let admin = self.admin.insecure_clone();
        let d = self.users[dest.0].tok;
        let ix = ix_pool(self.core, op, self.dex, self.mkt(m), admin.pubkey(), d, self.mint, self.vault, base_units);
        self.send_as(&[ix], &[&admin])
    }

    pub fn refresh_leg(&mut self, m: MarketId, u: UserId, force_haircut: bool) -> Result<Sent, Fail> {
        let ix = ix_refresh_leg(self.core, self.dex, self.mkt(m), self.users[u.0].pfl, force_haircut);
        self.send_as(&[ix], &[])
    }

    // ---- reads -----------------------------------------------------------------------------------------------------
    pub fn read_u64(&self, a: &Address, off: usize) -> u64 {
        let acc = self.svm.get_account(a).unwrap_or_else(|| panic!("account {a} missing"));
        u64::from_le_bytes(acc.data[off..off + 8].try_into().unwrap())
    }
    pub fn read_u8(&self, a: &Address, off: usize) -> u8 {
        self.svm.get_account(a).unwrap_or_else(|| panic!("account {a} missing")).data[off]
    }
    pub fn mkt_u64(&self, m: MarketId, off: usize) -> u64 {
        self.read_u64(&self.mkt(m), off)
    }
    pub fn dex_u64(&self, off: usize) -> u64 {
        self.read_u64(&self.dex, off)
    }
    pub fn capital(&self, u: UserId) -> u64 {
        self.read_u64(&self.users[u.0].pfl, PFL_CAPITAL)
    }
    pub fn locked_mm(&self, u: UserId) -> u64 {
        self.read_u64(&self.users[u.0].pfl, PFL_TOTAL_LOCKED_MM)
    }
    /// free capital + locked margin = what the portfolio owns outright (the quantity summed into C)
    pub fn equity_in_core(&self, u: UserId) -> u64 {
        self.capital(u) + self.locked_mm(u)
    }

    /// The user's open position on market `m` (None when flat; settled profit still waiting in the leg is `pos_pnl`).
    /// With the effective size (`legCloseCapU64`: min(oiSide, floor(raw * oiSide / rawSide))).
    pub fn pos_pnl(&self, u: UserId, m: MarketId) -> u64 {
        let pfl = self.users[u.0].pfl;
        let mid = self.markets[m.0].id;
        for i in 0..MAX_LEGS {
            let base = LEG_HEADER + i * LEG_STRIDE;
            if self.read_u8(&pfl, base + LEG_ACTIVE) != 0 && self.read_u64(&pfl, base + LEG_MARKET_ID) == mid {
                return self.read_u64(&pfl, base + LEG_POS_PNL);
            }
        }
        0
    }

    pub fn leg(&self, u: UserId, m: MarketId) -> Option<Leg> {
        let pfl = self.users[u.0].pfl;
        let mid = self.markets[m.0].id;
        for i in 0..MAX_LEGS {
            let base = LEG_HEADER + i * LEG_STRIDE;
            if self.read_u8(&pfl, base + LEG_ACTIVE) != 0 && self.read_u64(&pfl, base + LEG_MARKET_ID) == mid {
                let side = self.read_u8(&pfl, base + LEG_SIDE);
                let raw = self.read_u64(&pfl, base + LEG_RAW_BASIS);
                if raw == 0 {
                    continue;
                }
                let (oi, rs) = if side == SIDE_LONG {
                    (self.mkt_u64(m, MKT_OI_LONG), self.mkt_u64(m, MKT_RAW_BASIS_LONG))
                } else {
                    (self.mkt_u64(m, MKT_OI_SHORT), self.mkt_u64(m, MKT_RAW_BASIS_SHORT))
                };
                let eff = if raw == 0 || oi == 0 || rs == 0 {
                    0
                } else if oi == rs {
                    raw.min(oi)
                } else {
                    (((raw as u128 * oi as u128) / rs as u128) as u64).min(oi)
                };
                return Some(Leg {
                    side,
                    raw_basis: raw,
                    effective: eff,
                    pos_pnl: self.read_u64(&pfl, base + LEG_POS_PNL),
                    entry_k: self.read_u64(&pfl, base + LEG_ENTRY_K),
                    locked_mm: self.read_u64(&pfl, base + LEG_LOCKED_MM),
                });
            }
        }
        None
    }

    /// One-line state of a market, for traces.
    pub fn dump_market(&self, m: MarketId) -> String {
        let a = self.mkt(m);
        format!(
            "mkt{} px={:.4} status={} oiL={} oiS={} rawL={} rawS={} adlL={} adlS={} ins={} buf={} realized={} rewards={}",
            m.0,
            self.read_u64(&a, MKT_MARK_PRICE) as f64 / POS_SCALE as f64,
            self.read_u8(&a, MKT_STATUS),
            self.read_u64(&a, MKT_OI_LONG),
            self.read_u64(&a, MKT_OI_SHORT),
            self.read_u64(&a, MKT_RAW_BASIS_LONG),
            self.read_u64(&a, MKT_RAW_BASIS_SHORT),
            self.read_u64(&a, MKT_ADL_LONG),
            self.read_u64(&a, MKT_ADL_SHORT),
            self.read_u64(&a, MKT_INSURANCE),
            self.read_u64(&a, MKT_BUFFER),
            self.read_u64(&a, MKT_REALIZED_POOL),
            self.read_u64(&a, MKT_REWARD_ACCRUED),
        )
    }
    /// One-line state of a user, for traces.
    pub fn dump_user(&self, u: UserId, m: MarketId) -> String {
        format!(
            "{}: cap={} locked={} leg={:?} posPnl={}",
            self.users[u.0].name,
            self.capital(u),
            self.locked_mm(u),
            self.leg(u, m),
            self.pos_pnl(u, m)
        )
    }
    pub fn trace_state(&mut self, label: &str, m: MarketId, users: &[UserId]) {
        let mut s = format!("STATE {label}: {}", self.dump_market(m));
        for u in users {
            s.push_str(&format!("\n      {}", self.dump_user(*u, m)));
        }
        self.note(s);
    }

    // ---- invariants ------------------------------------------------------------------------------------------------
    pub fn all_markets(&self) -> Vec<Address> {
        let mut v: Vec<Address> = self.markets.iter().map(|m| m.addr).collect();
        v.extend(self.extra_markets.iter().cloned());
        v
    }
    pub fn all_portfolios(&self) -> Vec<Address> {
        let mut v: Vec<Address> = self.users.iter().map(|u| u.pfl).collect();
        v.extend(self.extra_portfolios.iter().cloned());
        v
    }

    /// Conservation and structure checks. Returns every violation found.
    ///  * V == SPL vault balance
    ///  * C + I + R + F + B == V  (5 buckets)
    ///  * Σ market insurance / realizedPool / rewardAccrued / buffer == the Dex totals
    ///  * Σ (portfolio capital + locked margin) == C  (exact when `portfolios_complete`, else <=)
    ///  * per market: OI long == OI short while Active, OI <= maxOi, OI <= raw basis, ADL index <= 1
    ///  * per portfolio: cached margins and legCount agree with the legs
    pub fn invariant_violations(&self) -> Vec<String> {
        let mut out = vec![];
        let v = self.dex_u64(DEX_VAULT_BALANCE);
        let (c, i, r, f, b) = (
            self.dex_u64(DEX_TOTAL_CAPITAL),
            self.dex_u64(DEX_TOTAL_INSURANCE),
            self.dex_u64(DEX_TOTAL_RESIDUAL),
            self.dex_u64(DEX_TOTAL_REWARDS),
            self.dex_u64(DEX_TOTAL_BUFFER),
        );
        let spl = self.tok_balance(&self.vault);
        if v != spl {
            out.push(format!("SPL != V: vault token balance {spl} != Dex.vaultBalance {v}"));
        }
        if c as u128 + i as u128 + r as u128 + f as u128 + b as u128 != v as u128 {
            out.push(format!("C+I+R+F+B != V: {c}+{i}+{r}+{f}+{b} != {v}"));
        }
        let (mut si, mut sr, mut sf, mut sb) = (0u64, 0u64, 0u64, 0u64);
        for m in self.all_markets() {
            let st = self.read_u8(&m, MKT_STATUS);
            let (ol, os) = (self.read_u64(&m, MKT_OI_LONG), self.read_u64(&m, MKT_OI_SHORT));
            let (rl, rs) = (self.read_u64(&m, MKT_RAW_BASIS_LONG), self.read_u64(&m, MKT_RAW_BASIS_SHORT));
            let max_oi = self.read_u64(&m, MKT_MAX_OI);
            if st == STATUS_ACTIVE && ol != os {
                out.push(format!("OI long != OI short on {m}: {ol} != {os}"));
            }
            if ol > max_oi || os > max_oi {
                out.push(format!("OI above maxOi on {m}: {ol}/{os} > {max_oi}"));
            }
            if ol > rl || os > rs {
                out.push(format!("OI above raw basis on {m}: {ol}/{os} vs {rl}/{rs}"));
            }
            if self.read_u64(&m, MKT_ADL_LONG) > ADL_ONE || self.read_u64(&m, MKT_ADL_SHORT) > ADL_ONE {
                out.push(format!("ADL index above 1 on {m}"));
            }
            si += self.read_u64(&m, MKT_INSURANCE);
            sr += self.read_u64(&m, MKT_REALIZED_POOL);
            sf += self.read_u64(&m, MKT_REWARD_ACCRUED);
            sb += self.read_u64(&m, MKT_BUFFER);
        }
        for (name, s, t) in [("insurance", si, i), ("realizedPool", sr, r), ("rewardAccrued", sf, f), ("buffer", sb, b)] {
            if s != t {
                out.push(format!("Σ market {name} {s} != Dex total {t}"));
            }
        }
        let mut sc = 0u64;
        for p in self.all_portfolios() {
            let free = self.read_u64(&p, PFL_CAPITAL);
            let locked = self.read_u64(&p, PFL_TOTAL_LOCKED_MM);
            let (mut mm, mut im, mut lk) = (0u64, 0u64, 0u64);
            for k in 0..MAX_LEGS {
                let base = LEG_HEADER + k * LEG_STRIDE;
                if self.read_u8(&p, base) != 0 {
                    mm += self.read_u64(&p, base + LEG_CACHED_MM);
                    im += self.read_u64(&p, base + LEG_CACHED_IM);
                    lk += self.read_u64(&p, base + LEG_LOCKED_MM);
                } else if self.read_u64(&p, base + LEG_LOCKED_MM) != 0 {
                    out.push(format!("inactive leg {k} of {p} holds locked margin"));
                }
            }
            if mm != self.read_u64(&p, PFL_TOTAL_MM) || im != self.read_u64(&p, PFL_TOTAL_IM) || lk != locked {
                out.push(format!("portfolio {p}: cached margin sums disagree with legs"));
            }
            sc += free + locked;
        }
        if self.portfolios_complete {
            if sc != c {
                out.push(format!("Σ portfolio (free+locked) {sc} != C {c}"));
            }
        } else if sc > c {
            out.push(format!("Σ known portfolio (free+locked) {sc} > C {c}"));
        }
        out
    }

    pub fn check_labelled(&mut self, label: &str) {
        for v in self.invariant_violations() {
            self.violations.push(format!("[{label}] {v}"));
        }
    }

    /// Run the checks now and return true when everything holds (including violations recorded earlier).
    pub fn check(&mut self) -> bool {
        let l = format!("step {} (explicit)", self.steps);
        self.check_labelled(&l);
        self.violations.is_empty()
    }
}

impl Default for World {
    fn default() -> Self {
        Self::new()
    }
}
