//! PositionCustody (certified ELF `position_custody`, df831cf6) driver: wire builders mirroring `client/custody.ts`,
//! parsers, the sale commitment, and [`CustodyStack`], which deploys the program on a [`World`] (upgrade authority, InitConfig)
//! and opens / drives / sells custody positions.
//!
//! Source of truth: `client/custody.ts` (builders, `parseCustodyRec`, `portfolioSnapshot`, `saleCommit`, `giftCommit`),
//! `e2e/custody-e2e.ts` (how the NFT mint, the opener token account and the cfg are set up) and `Companions/PositionCustody.lean`
//! (RecOff, CErr, handlers). Nothing here is trusted: a wrong byte makes the program refuse the instruction.
//!
//! Every portfolio custody creates is registered in `World::extra_portfolios` (after a landed Open), so the conservation checks
//! of the World stay exact (sum of portfolio capital + locked margin == C).
use crate::addons::feedrelay::{program_data_of, set_upgrade_authority};
use crate::core::*;
use crate::world::{Fail, Sent, UserId, World};
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const CUSTODY_REC_SIZE: usize = 144;
pub const CFG_SIZE: usize = 80;
pub const MINT_SIZE: usize = 82;
pub const TOKEN_ACCT_SIZE: usize = 165;
pub const SYSVAR_INSTRUCTIONS: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
pub const U64_MAX: u64 = u64::MAX;
pub const K_SCALE: u64 = 10_000;
/// Custody trailing-account limit on Withdraw / Trade / TradeWithMatcher.
pub const MAX_TRAILING: usize = 8;

/// Custody error codes (`CErr`, mirrors TS `CERR`).
pub mod cerr {
    pub const PROG_MISMATCH: u32 = 980;
    pub const DEX_MISMATCH: u32 = 981;
    pub const NOT_HOLDER: u32 = 982;
    pub const BAD_MINT: u32 = 983;
    pub const BAD_PDA: u32 = 984;
    pub const PFL_MISMATCH: u32 = 985;
    pub const BAD_TOKEN_ACCT: u32 = 986;
    pub const BAD_PARAMS: u32 = 987;
    pub const BAD_SIDE: u32 = 988;
    pub const BIRTH_MISMATCH: u32 = 989;
    pub const MINT_MISMATCH: u32 = 990;
    pub const BAD_CFG: u32 = 991;
    pub const NOT_UPGRADE_AUTH: u32 = 992;
    pub const SNAPSHOT_MISMATCH: u32 = 993;
    pub const SALE_EXPIRED: u32 = 994;
    pub const NOT_LAST_IX: u32 = 995;
    pub const LEG_MARKET_MISMATCH: u32 = 996;
    pub const VALUE_DRIFT: u32 = 997;
}
/// SPL Token error codes used by the rows (TokenError): 1 InsufficientFunds, 4 OwnerMismatch, 5 FixedSupply, 17 AccountFrozen.
pub mod spl_err {
    pub const INSUFFICIENT_FUNDS: u32 = 1;
    pub const FIXED_SUPPLY: u32 = 5;
    pub const ACCOUNT_FROZEN: u32 = 17;
}

/// Core `PErr.ownerMismatch` (Layout.lean:80): the signer is not the portfolio's owner.
pub const CORE_OWNER_MISMATCH: u32 = 111;
pub const SIDE_CUSTODY_LONG: u8 = 0;
pub const SIDE_CUSTODY_SHORT: u8 = 1;

pub fn derive_custody_pda(prog: &Address, rec: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"pcus", rec.as_ref()], prog)
}
pub fn derive_cfg_pda(prog: &Address) -> (Address, u8) {
    Address::find_program_address(&[b"pccf"], prog)
}

fn wr(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new(k, signer)
}
fn ro(k: Address, signer: bool) -> AccountMeta {
    AccountMeta::new_readonly(k, signer)
}

// ---- SPL account images -----------------------------------------------------------------------------------------------
/// An initialised classic SPL mint, decimals `decimals`, supply `supply`, mint authority `auth` (COption), freeze authority `freeze`.
pub fn mint_image(decimals: u8, supply: u64, auth: Option<&Address>, freeze: Option<&Address>) -> Vec<u8> {
    let mut d = vec![0u8; MINT_SIZE];
    if let Some(a) = auth {
        d[0..4].copy_from_slice(&1u32.to_le_bytes());
        d[4..36].copy_from_slice(a.as_ref());
    }
    d[36..44].copy_from_slice(&supply.to_le_bytes());
    d[44] = decimals;
    d[45] = 1;
    if let Some(f) = freeze {
        d[46..50].copy_from_slice(&1u32.to_le_bytes());
        d[50..82].copy_from_slice(f.as_ref());
    }
    d
}
/// An initialised (not frozen) classic SPL token account of `mint` owned by `owner`, no delegate, no close authority.
pub fn token_acct_image(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0u8; TOKEN_ACCT_SIZE];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

// ---- parsers ----------------------------------------------------------------------------------------------------------
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustodyRec {
    pub bump: u8,
    pub percolator: Address,
    pub dex: Address,
    pub portfolio: Address,
    pub nft_mint: Address,
    pub created_slot: u64,
}
fn key_at(d: &[u8], o: usize) -> Address {
    let mut b = [0u8; 32];
    b.copy_from_slice(&d[o..o + 32]);
    Address::from(b)
}
pub fn parse_rec(d: &[u8]) -> Option<CustodyRec> {
    if d.len() != CUSTODY_REC_SIZE || u32::from_le_bytes(d[0..4].try_into().unwrap()) != 0x5355_4350 {
        return None;
    }
    Some(CustodyRec {
        bump: d[4],
        percolator: key_at(d, 8),
        dex: key_at(d, 40),
        portfolio: key_at(d, 72),
        nft_mint: key_at(d, 104),
        created_slot: u64::from_le_bytes(d[136..144].try_into().unwrap()),
    })
}
/// `(magic u32, mint authority, supply, decimals, freeze authority)` of an SPL mint account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintView {
    pub mint_authority: Option<Address>,
    pub supply: u64,
    pub decimals: u8,
    pub freeze_authority: Option<Address>,
}
pub fn parse_mint(d: &[u8]) -> MintView {
    let opt = |o: usize| if u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) == 1 { Some(key_at(d, o + 4)) } else { None };
    MintView { mint_authority: opt(0), supply: u64::from_le_bytes(d[36..44].try_into().unwrap()), decimals: d[44], freeze_authority: opt(46) }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokView {
    pub mint: Address,
    pub owner: Address,
    pub amount: u64,
    pub frozen: bool,
}
pub fn parse_tok(d: &[u8]) -> TokView {
    TokView { mint: key_at(d, 0), owner: key_at(d, 32), amount: u64::from_le_bytes(d[64..72].try_into().unwrap()), frozen: d[108] == 2 }
}

// ---- instruction builders ---------------------------------------------------------------------------------------------
/// The accounts shared by ops 1-5 and 7: the record, the signing holder and the holder's NFT token account.
#[derive(Clone, Copy, Debug)]
pub struct Holder {
    pub rec: Address,
    pub holder: Address,
    pub holder_tok: Address,
    pub perc: Address,
    pub pda: Address,
}
fn prefix(h: &Holder, rec_w: bool, holder_w: bool, tok_w: bool) -> Vec<AccountMeta> {
    vec![
        if rec_w { wr(h.rec, false) } else { ro(h.rec, false) },
        if holder_w { wr(h.holder, true) } else { ro(h.holder, true) },
        if tok_w { wr(h.holder_tok, false) } else { ro(h.holder_tok, false) },
        ro(h.perc, false),
        ro(h.pda, false),
    ]
}

/// Op 0 Open (mirrors TS `open`). `rec` and `opener` sign.
#[allow(clippy::too_many_arguments)]
pub fn ix_open(prog: Address, rec: Address, opener: Address, perc: Address, pda: Address, dex: Address, pfl: Address, nft: Address, opener_tok: Address, cfg: Address, bump: u8) -> Instruction {
    Instruction {
        program_id: prog,
        data: vec![0, bump],
        accounts: vec![wr(rec, true), ro(opener, true), ro(perc, false), ro(pda, false), wr(dex, false), wr(pfl, false), wr(nft, false), wr(opener_tok, false), ro(TOKEN_PROGRAM_ID, false), ro(cfg, false)],
    }
}
/// Op 6 InitConfig (mirrors TS `initConfig`): `authority` (the custody upgrade authority) signs and pays.
pub fn ix_init_config(prog: Address, authority: Address, perc: Address, dex: Address) -> Instruction {
    let (cfg, bump) = derive_cfg_pda(&prog);
    Instruction {
        program_id: prog,
        data: vec![6, bump],
        accounts: vec![wr(cfg, false), wr(authority, true), ro(prog, false), ro(program_data_of(&prog), false), ro(perc, false), ro(dex, false), ro(SYSTEM_PROGRAM_ID, false)],
    }
}
/// Op 1 Withdraw (mirrors TS `withdraw`): `markets` are the freshness-witness trailing markets (at most 8).
#[allow(clippy::too_many_arguments)]
pub fn ix_withdraw(prog: Address, h: &Holder, dex: Address, pfl: Address, dest_tok: Address, mint: Address, vault: Address, amount: u64, markets: &[Address]) -> Instruction {
    let mut k = prefix(h, false, false, false);
    k.extend([wr(dex, false), wr(pfl, false), wr(dest_tok, false), ro(mint, false), wr(vault, false), ro(TOKEN_PROGRAM_ID, false)]);
    k.extend(markets.iter().map(|m| ro(*m, false)));
    let mut d = vec![1u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: prog, accounts: k, data: d }
}
/// Op 2 Trade (mirrors TS `trade`): `side` 0 = the custody portfolio goes long, 1 = short. `other_owner` signs.
#[allow(clippy::too_many_arguments)]
pub fn ix_trade_custody(prog: Address, h: &Holder, dex: Address, mkt: Address, cust_pfl: Address, other_pfl: Address, other_owner: Address, side: u8, mode: u8, qty: u64, exec_price: u64) -> Instruction {
    let mut k = prefix(h, false, false, false);
    k.extend([wr(dex, false), wr(mkt, false), wr(cust_pfl, false), wr(other_pfl, false), ro(other_owner, true)]);
    let mut d = vec![2u8, side, mode];
    d.extend_from_slice(&qty.to_le_bytes());
    d.extend_from_slice(&exec_price.to_le_bytes());
    Instruction { program_id: prog, accounts: k, data: d }
}
/// Op 4 SetMatcher (mirrors TS `setMatcher`): bind `ctx`, or clear when `None`.
pub fn ix_set_matcher(prog: Address, h: &Holder, pfl: Address, ctx: Option<Address>) -> Instruction {
    let mut k = prefix(h, false, false, false);
    k.push(wr(pfl, false));
    if let Some(c) = ctx {
        k.push(ro(c, false));
    }
    Instruction { program_id: prog, accounts: k, data: vec![4] }
}
/// Op 5 Close (mirrors TS `close`): rent of the portfolio, the record and the NFT account goes to the holder.
pub fn ix_close(prog: Address, h: &Holder, pfl: Address, nft: Address) -> Instruction {
    let mut k = prefix(h, true, true, true);
    k.extend([wr(pfl, false), wr(nft, false), ro(TOKEN_PROGRAM_ID, false)]);
    Instruction { program_id: prog, accounts: k, data: vec![5] }
}

/// One active leg as committed in Op 7: the leg side's K, the market status and the mark.
#[derive(Clone, Debug)]
pub struct LegCommit {
    pub market: Address,
    pub k: u64,
    pub status: u8,
    pub mark: u64,
}
/// The Op 7 sale commitment (TS `SaleCommit`).
#[derive(Clone, Debug)]
pub struct SaleCommit {
    pub snapshot: [u8; 32],
    pub deadline_slot: u64,
    pub max_value_drop: u64,
    pub max_mark_move: u64,
    pub legs: Vec<LegCommit>,
}
pub fn encode_transfer(c: &SaleCommit) -> Vec<u8> {
    let mut d = vec![7u8];
    d.extend_from_slice(&c.snapshot);
    d.extend_from_slice(&c.deadline_slot.to_le_bytes());
    d.extend_from_slice(&c.max_value_drop.to_le_bytes());
    d.extend_from_slice(&c.max_mark_move.to_le_bytes());
    for l in &c.legs {
        d.extend_from_slice(&l.k.to_le_bytes());
        d.push(l.status);
        d.extend_from_slice(&l.mark.to_le_bytes());
    }
    d
}
/// GIFT mode (TS `giftCommit`): zero snapshot, both bounds 2^64-1, no leg commitments (57 B).
pub fn gift_commit(deadline_slot: u64) -> SaleCommit {
    SaleCommit { snapshot: [0u8; 32], deadline_slot, max_value_drop: U64_MAX, max_mark_move: U64_MAX, legs: vec![] }
}
/// `sha256(portfolio key || its 976 data bytes)` (TS `portfolioSnapshot`).
pub fn portfolio_snapshot(pfl: &Address, data: &[u8]) -> [u8; 32] {
    assert_eq!(data.len(), PFL_SIZE);
    let mut h = Sha256::new();
    h.update(pfl.as_ref());
    h.update(data);
    h.finalize().into()
}
/// The buyer's commitment for the portfolio as it is now (TS `snapshotPosition` + `saleCommit`): the portfolio bytes, and per
/// active leg (slot order) the side's K, the market status and mark. Deadline = current slot + `window`.
pub fn priced_commit(w: &World, pfl: &Address, max_value_drop: u64, max_mark_move: u64, window: u64) -> SaleCommit {
    let data = w.svm.get_account(pfl).expect("portfolio").data;
    let mut legs = vec![];
    for i in 0..MAX_LEGS {
        let base = LEG_HEADER + i * LEG_STRIDE;
        if data[base + LEG_ACTIVE] != 0 {
            let market = key_at(&data, base + 16);
            let side = data[base + LEG_SIDE];
            let m = w.svm.get_account(&market).expect("leg market").data;
            let koff = if side == SIDE_LONG { MKT_K_LONG } else { MKT_K_SHORT };
            legs.push(LegCommit {
                market,
                k: u64::from_le_bytes(m[koff..koff + 8].try_into().unwrap()),
                status: m[MKT_STATUS],
                mark: u64::from_le_bytes(m[MKT_MARK_PRICE..MKT_MARK_PRICE + 8].try_into().unwrap()),
            });
        }
    }
    SaleCommit { snapshot: portfolio_snapshot(pfl, &data), deadline_slot: w.slot() + window, max_value_drop, max_mark_move, legs }
}
/// Op 7 Transfer (mirrors TS `transfer`): moves the NFT to `dest_tok` (fresh NFT-mint token account owned by `dest_owner`, who signs).
/// Must be the last instruction of its transaction. The leg markets of `commit` follow the Instructions sysvar.
pub fn ix_transfer(prog: Address, h: &Holder, pfl: Address, nft: Address, dest_tok: Address, dest_owner: Address, commit: &SaleCommit) -> Instruction {
    let mut k = prefix(h, false, false, true);
    k.extend([wr(pfl, false), ro(nft, false), wr(dest_tok, false), ro(TOKEN_PROGRAM_ID, false), ro(dest_owner, true), ro(SYSVAR_INSTRUCTIONS, false)]);
    k.extend(commit.legs.iter().map(|l| ro(l.market, false)));
    Instruction { program_id: prog, accounts: k, data: encode_transfer(commit) }
}
/// SPL Token Transfer (opcode 3).
pub fn ix_spl_transfer(src: Address, dst: Address, authority: Address, amount: u64) -> Instruction {
    let mut d = vec![3u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(src, false), wr(dst, false), ro(authority, true)], data: d }
}
/// SPL Token MintTo (opcode 7).
pub fn ix_spl_mint_to(mint: Address, dst: Address, authority: Address, amount: u64) -> Instruction {
    let mut d = vec![7u8];
    d.extend_from_slice(&amount.to_le_bytes());
    Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(mint, false), wr(dst, false), ro(authority, true)], data: d }
}
/// SPL Token SetAuthority (opcode 6), authority type 0 = MintTokens, to `new` (None when absent).
pub fn ix_spl_set_mint_authority(mint: Address, current: Address, new: Option<Address>) -> Instruction {
    let mut d = vec![6u8, 0];
    match new {
        Some(n) => {
            d.push(1);
            d.extend_from_slice(n.as_ref());
        }
        None => d.push(0),
    }
    Instruction { program_id: TOKEN_PROGRAM_ID, accounts: vec![wr(mint, false), ro(current, true)], data: d }
}

// ---- the stack --------------------------------------------------------------------------------------------------------
/// Options for [`CustodyStack::prepare`] (negative Open cases).
#[derive(Clone, Debug, Default)]
pub struct OpenOpts {
    /// Mint authority other than the custody PDA.
    pub mint_auth: Option<Address>,
    /// Freeze authority: `Some(None)` = no freeze authority, `Some(Some(k))` = `k`, `None` = the custody PDA.
    pub freeze: Option<Option<Address>>,
    pub decimals: u8,
    /// Token owner of the opener's NFT account other than the opener.
    pub tok_owner: Option<Address>,
}

/// The fresh accounts of one Open (record, custody PDA, portfolio, NFT mint, opener token account).
#[derive(Clone)]
pub struct Prepared {
    pub rec: Address,
    pub rec_kp: std::rc::Rc<Keypair>,
    pub pda: Address,
    pub bump: u8,
    pub pfl: Address,
    pub nft: Address,
    pub tok: Address,
}

/// A custody position: the record, the Core portfolio the custody PDA owns, the NFT mint and the token account that holds it now.
#[derive(Clone, Copy, Debug)]
pub struct Position {
    pub rec: Address,
    pub pda: Address,
    pub bump: u8,
    pub pfl: Address,
    pub nft: Address,
    pub holder_tok: Address,
}

pub struct CustodyStack {
    pub prog: Address,
    pub cfg: Address,
}

impl CustodyStack {
    /// Steps: load `position_custody`; make the Dex admin its upgrade authority (LiteSVM's `add_program` leaves it None);
    /// InitConfig (pins this Core and this Dex).
    pub fn deploy(w: &mut World) -> Self {
        let prog = w.load("position_custody");
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &prog, &admin.pubkey());
        let ix = ix_init_config(prog, admin.pubkey(), w.core, w.dex);
        w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitConfig: {e} {:?}", e.logs));
        let cfg = derive_cfg_pda(&prog).0;
        CustodyStack { prog, cfg }
    }

    pub fn holder(&self, w: &World, p: &Position, holder: Address, holder_tok: Address) -> Holder {
        Holder { rec: p.rec, holder, holder_tok, perc: w.core, pda: p.pda }
    }
    /// The current holder as a signer-side view (user `u`, with the position's recorded token account).
    pub fn holder_of(&self, w: &World, p: &Position, u: UserId) -> Holder {
        self.holder(w, p, w.key(u), p.holder_tok)
    }

    /// Create the fresh accounts of an Open: record (program-owned, signs), portfolio (Core-owned), NFT mint, opener token account.
    pub fn prepare(&self, w: &mut World, opener: &Address, o: &OpenOpts) -> Prepared {
        let rec_kp = Keypair::new();
        let rec = rec_kp.pubkey();
        w.alloc_at(rec, &self.prog, CUSTODY_REC_SIZE);
        let (pda, bump) = derive_custody_pda(&self.prog, &rec);
        let core = w.core;
        let pfl = w.alloc(&core, PFL_SIZE);
        let nft = Keypair::new().pubkey();
        let mint_auth = o.mint_auth.unwrap_or(pda);
        let freeze = match &o.freeze {
            None => Some(pda),
            Some(f) => *f,
        };
        w.svm
            .set_account(nft, Account { lamports: 10_000_000, data: mint_image(o.decimals, 0, Some(&mint_auth), freeze.as_ref()), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
            .unwrap();
        let tok = Keypair::new().pubkey();
        let tok_owner = o.tok_owner.unwrap_or(*opener);
        w.svm
            .set_account(tok, Account { lamports: 10_000_000, data: token_acct_image(&nft, &tok_owner, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
            .unwrap();
        Prepared { rec, rec_kp: std::rc::Rc::new(rec_kp), pda, bump, pfl, nft, tok }
    }

    /// Send Open for prepared accounts. On success the portfolio is registered in `extra_portfolios`.
    pub fn send_open(&self, w: &mut World, pr: &Prepared, opener: UserId) -> Result<Position, Fail> {
        let ix = ix_open(self.prog, pr.rec, w.key(opener), w.core, pr.pda, w.dex, pr.pfl, pr.nft, pr.tok, self.cfg, pr.bump);
        let kp = w.users[opener.0].kp.insecure_clone();
        let rk = pr.rec_kp.insecure_clone();
        w.send_as(&[ix], &[&rk, &kp])?;
        w.extra_portfolios.push(pr.pfl);
        w.note(format!("custody position opened: rec {} pda {} pfl {} nft {} holder tok {}", pr.rec, pr.pda, pr.pfl, pr.nft, pr.tok));
        Ok(Position { rec: pr.rec, pda: pr.pda, bump: pr.bump, pfl: pr.pfl, nft: pr.nft, holder_tok: pr.tok })
    }

    /// Prepare and Open in one go (the opener gets the NFT).
    pub fn open(&self, w: &mut World, opener: UserId) -> Result<Position, Fail> {
        let k = w.key(opener);
        let pr = self.prepare(w, &k, &OpenOpts::default());
        self.send_open(w, &pr, opener)
    }

    /// Core Op 6 into the custody portfolio from user `from`'s wallet (permissionless; no custody call).
    pub fn deposit(&self, w: &mut World, p: &Position, from: UserId, usdc: u64) -> Result<Sent, Fail> {
        let us = &w.users[from.0];
        let ix = ix_collateral(w.core, w.dex, p.pfl, us.kp.pubkey(), us.tok, w.mint, w.vault, usdc * 1_000_000, false);
        w.send_users(&[ix], &[from])
    }

    /// Op 2: the holder `h_user` trades the custody portfolio against `other` (a World user who signs). `side` 0 = custody long.
    /// Other legs of both portfolios are refreshed first, like a client does.
    pub fn trade(&self, w: &mut World, p: &Position, h: &Holder, holder_signer: UserId, m: crate::world::MarketId, other: UserId, side: u8, mode: u8, qty: u64) -> Result<Sent, Fail> {
        let mkt = w.mkt(m);
        let o = &w.users[other.0];
        let ix = ix_trade_custody(self.prog, h, w.dex, mkt, p.pfl, o.pfl, o.kp.pubkey(), side, mode, qty, 0);
        let ixs = w.with_fresh_legs(ix, &[p.pfl, o.pfl], &mkt);
        w.send_users(&ixs, &[holder_signer, other])
    }

    /// Op 1: withdraw `amount` base units to the wallet token account of user `dest`, with the freshness refreshes in front.
    pub fn withdraw(&self, w: &mut World, p: &Position, h: &Holder, holder_signer: UserId, dest: UserId, amount: u64) -> Result<Sent, Fail> {
        let dest_tok = w.users[dest.0].tok;
        let ix = ix_withdraw(self.prog, h, w.dex, p.pfl, dest_tok, w.mint, w.vault, amount, &[]);
        let none = Address::default();
        let mut ixs = w.with_fresh_legs(ix, &[p.pfl], &none);
        // the trailing markets appended by `with_fresh_legs` stay at the end of the custody Withdraw (<= 8)
        let _ = &mut ixs;
        w.send_users(&ixs, &[holder_signer])
    }

    /// Op 5: Close (needs a flat, empty portfolio).
    pub fn close(&self, w: &mut World, p: &Position, h: &Holder, holder_signer: UserId) -> Result<Sent, Fail> {
        let ix = ix_close(self.prog, h, p.pfl, p.nft);
        // the invariants run inside `send_users` while the portfolio is already closed, so take it off the list first and put it back on failure
        let was = w.extra_portfolios.iter().position(|x| *x == p.pfl);
        if let Some(i) = was {
            w.extra_portfolios.remove(i);
        }
        let r = w.send_raw(&[ix], &[&w.users[holder_signer.0].kp.insecure_clone()]);
        match r {
            Ok(s) => {
                w.steps += 1;
                w.check_labelled(&format!("step {}", w.steps));
                Ok(s)
            }
            Err(f) => {
                if was.is_some() {
                    w.extra_portfolios.push(p.pfl);
                }
                Err(f)
            }
        }
    }

    /// Core Op 10 on the custody portfolio's leg (permissionless).
    pub fn refresh(&self, w: &mut World, p: &Position, m: crate::world::MarketId) -> Result<Sent, Fail> {
        let ix = ix_refresh_leg(w.core, w.dex, w.mkt(m), p.pfl, false);
        w.send_as(&[ix], &[])
    }
    /// Core Op 12 mode 0 (bankruptcy) on the custody portfolio from `keeper` (permissionless).
    pub fn liquidate(&self, w: &mut World, p: &Position, m: crate::world::MarketId, keeper: UserId, mode: u8) -> Result<Sent, Fail> {
        let mkt = w.mkt(m);
        let k = &w.users[keeper.0];
        let ix = ix_liquidate(w.core, w.dex, mkt, p.pfl, k.tok, w.mint, w.vault, mode, 0, None);
        let ixs = w.with_fresh_legs(ix, &[p.pfl], &mkt);
        w.send_as(&ixs, &[])
    }
    /// Core Op 13 (permissionless) on the custody portfolio.
    pub fn clear_dead_leg(&self, w: &mut World, p: &Position, m: crate::world::MarketId) -> Result<Sent, Fail> {
        let ix = ix_dex_mkt_pfl(w.core, 13, w.dex, w.mkt(m), p.pfl);
        w.send_as(&[ix], &[])
    }
    /// Core Op 17 (permissionless) on the custody portfolio.
    pub fn claim_resolved(&self, w: &mut World, p: &Position, m: crate::world::MarketId) -> Result<Sent, Fail> {
        let ix = ix_dex_mkt_pfl(w.core, 17, w.dex, w.mkt(m), p.pfl);
        w.send_as(&[ix], &[])
    }

    /// A fresh Initialized NFT-mint token account for `owner` (what Op 7 needs as `dest_tok`).
    pub fn fresh_nft_tok(&self, w: &mut World, p: &Position, owner: &Address) -> Address {
        let tok = Keypair::new().pubkey();
        w.svm
            .set_account(tok, Account { lamports: 10_000_000, data: token_acct_image(&p.nft, owner, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 })
            .unwrap();
        tok
    }

    /// Op 7 alone (a gift or a move to one's own key when `commit` is [`gift_commit`]). `seller` is the holder, `buyer` the
    /// destination owner; both sign. On success the position's `holder_tok` becomes the new account.
    pub fn transfer(&self, w: &mut World, p: &mut Position, seller: UserId, buyer: UserId, commit: &SaleCommit) -> Result<Sent, Fail> {
        let dest = self.fresh_nft_tok(w, p, &w.key(buyer));
        let h = self.holder_of(w, p, seller);
        let ix = ix_transfer(self.prog, &h, p.pfl, p.nft, dest, w.key(buyer), commit);
        let r = w.send_users(&[ix], &[seller, buyer])?;
        p.holder_tok = dest;
        Ok(r)
    }

    /// A priced sale as one transaction: `[pay seller, (pay fee recipient), Op 7]` (Op 7 last, spec: Sale commitment checks).
    /// The payment legs are plain SPL transfers from the buyer's quote account (client-composed; custody does not see them).
    #[allow(clippy::too_many_arguments)]
    pub fn sale(&self, w: &mut World, p: &mut Position, seller: UserId, buyer: UserId, to_seller: u64, fee: Option<(UserId, u64)>, commit: &SaleCommit) -> Result<Sent, Fail> {
        let dest = self.fresh_nft_tok(w, p, &w.key(buyer));
        let h = self.holder_of(w, p, seller);
        let (bt, st) = (w.users[buyer.0].tok, w.users[seller.0].tok);
        let mut ixs = vec![ix_spl_transfer(bt, st, w.key(buyer), to_seller)];
        let mut signers = vec![seller, buyer];
        if let Some((fr, amt)) = fee {
            ixs.push(ix_spl_transfer(bt, w.users[fr.0].tok, w.key(buyer), amt));
        }
        ixs.push(ix_transfer(self.prog, &h, p.pfl, p.nft, dest, w.key(buyer), commit));
        signers.dedup();
        let r = w.send_users(&ixs, &signers)?;
        p.holder_tok = dest;
        Ok(r)
    }
}

// ---- reads ------------------------------------------------------------------------------------------------------------
pub fn pfl_owner(w: &World, pfl: &Address) -> Address {
    key_at(&w.svm.get_account(pfl).expect("portfolio").data, 56)
}
pub fn pfl_matcher_ctx(w: &World, pfl: &Address) -> Address {
    key_at(&w.svm.get_account(pfl).expect("portfolio").data, 112)
}
pub fn pfl_capital(w: &World, pfl: &Address) -> u64 {
    w.read_u64(pfl, PFL_CAPITAL)
}
/// The active leg of portfolio `pfl` on market `m` as `(side, raw basis, pos_pnl)`; `None` when flat.
pub fn pfl_leg(w: &World, pfl: &Address, m: crate::world::MarketId) -> Option<(u8, u64, u64)> {
    let mid = w.markets[m.0].id;
    for i in 0..MAX_LEGS {
        let base = LEG_HEADER + i * LEG_STRIDE;
        if w.read_u8(pfl, base + LEG_ACTIVE) != 0 && w.read_u64(pfl, base + LEG_MARKET_ID) == mid {
            let raw = w.read_u64(pfl, base + LEG_RAW_BASIS);
            if raw == 0 {
                return None;
            }
            return Some((w.read_u8(pfl, base + LEG_SIDE), raw, w.read_u64(pfl, base + LEG_POS_PNL)));
        }
    }
    None
}
/// Number of active legs (the `legCount` field is not trusted here: counted from the slots).
pub fn pfl_active_legs(w: &World, pfl: &Address) -> usize {
    (0..MAX_LEGS).filter(|i| w.read_u8(pfl, LEG_HEADER + i * LEG_STRIDE + LEG_ACTIVE) != 0).count()
}
pub fn tok_view(w: &World, tok: &Address) -> Option<TokView> {
    w.svm.get_account(tok).filter(|a| a.data.len() == TOKEN_ACCT_SIZE).map(|a| parse_tok(&a.data))
}
pub fn mint_view(w: &World, mint: &Address) -> MintView {
    parse_mint(&w.svm.get_account(mint).expect("mint").data)
}
pub fn lamports(w: &World, a: &Address) -> u64 {
    w.svm.get_account(a).map(|x| x.lamports).unwrap_or(0)
}
/// Sum of the quote-mint balances of every user's wallet token account plus the Core vault: the closed token system of a scenario
/// (extra token accounts the test created must be added by the caller).
pub fn quote_total(w: &World) -> u64 {
    w.users.iter().map(|u| w.tok_balance(&u.tok)).sum::<u64>() + w.tok_balance(&w.vault)
}
