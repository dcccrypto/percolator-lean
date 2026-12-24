//! EarnDirect (`companions/Companions/EarnDirect.lean`, ELF `earn_direct`): wire builders, state parsers and the exact whole-number model
//! (`EarnDirectModel.lean`), plus [`DirectStack`], a tranche on a new PercolatorVault. The vault's builders are those of `earn.rs`.
use crate::addons::earn::*;
use crate::core::*;
use crate::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const ED_CFG_SIZE: usize = 448;
pub const ED_TICKET_SIZE: usize = 104;
pub const ED_PINS_SIZE: usize = 72;
pub const ED_MAGIC_CFG: u32 = 0x5452_4445;
pub const ED_MAGIC_TKT: u32 = 0x4B54_4445;
pub const ED_SEED: &[u8] = b"edrt";
pub const ED_PINS_SEED: &[u8] = b"edpn";
pub const ED_DEAD: u64 = 1_000;
/// `maxBelowMark` of a deposit that takes any mark (tests that are not about it).
pub const ANY_MARK: u64 = 1 << 40;

/// `DErr`, the numbers `terr` does not have.
pub mod derr {
    pub const DELAY_ACTIVE: u32 = 1012;
    pub const QUEUED_VAULT: u32 = 1116;
    pub const MANY_MARKETS: u32 = 1118;
    pub const BELOW_MARK: u32 = 1119;
    pub const MATCHER_OPEN: u32 = 1120;
}

fn w_(a: Address, s: bool) -> AccountMeta {
    AccountMeta { pubkey: a, is_signer: s, is_writable: true }
}
fn r_(a: Address, s: bool) -> AccountMeta {
    AccountMeta { pubkey: a, is_signer: s, is_writable: false }
}
fn u64_at(b: &[u8], o: usize) -> u64 {
    u64::from_le_bytes(b[o..o + 8].try_into().unwrap())
}

#[derive(Clone, Debug)]
pub struct DirectParams {
    pub senior_target_bps: u64,
    pub junior_min_bps: u64,
    pub withdraw_delay: u64,
    pub junior_notice: u64,
    pub deposit_every: u64,
    pub deposit_window: u64,
}
impl Default for DirectParams {
    /// The numbers of `InitParams::default()` (30%, 10%, wait 6, window 8 of 16) and the shortest notice they allow.
    fn default() -> Self {
        Self { senior_target_bps: 3000, junior_min_bps: 1000, withdraw_delay: 6, junior_notice: 44, deposit_every: 16, deposit_window: 8 }
    }
}

/// Op 0. Account order as in the program's doc comment.
pub fn ix_ed_init(tp: Address, a: &[Address; 12], bump: u8, p: &DirectParams) -> Instruction {
    let mut d = vec![0u8; 56];
    d[1] = bump;
    for (i, v) in [p.senior_target_bps, p.junior_min_bps, p.withdraw_delay, p.junior_notice, p.deposit_every, p.deposit_window].iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&v.to_le_bytes());
    }
    let mut accounts = vec![w_(a[0], true)];
    accounts.extend(a[1..].iter().map(|k| r_(*k, false)));
    Instruction { program_id: tp, accounts, data: d }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DirectCfg {
    pub senior_shares: u64,
    pub junior_shares: u64,
    pub senior_dead: u64,
    pub junior_dead: u64,
    pub senior_claim: u64,
    pub mark_cap: u64,
    pub mark_shares: u64,
    pub pend_j: u64,
    pub ticket_seq: u64,
    pub open_tickets: u64,
    pub nav_last: u64,
}
pub fn parse_direct_cfg(b: &[u8]) -> DirectCfg {
    assert!(b.len() == ED_CFG_SIZE && b[0..4] == ED_MAGIC_CFG.to_le_bytes(), "not an EarnDirect cfg");
    let u = |o| u64_at(b, o);
    DirectCfg { senior_shares: u(344), junior_shares: u(352), senior_dead: u(360), junior_dead: u(368), senior_claim: u(376), mark_cap: u(384), mark_shares: u(432), pend_j: u(392), ticket_seq: u(400), open_tickets: u(408), nav_last: u(416) }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectTicket {
    pub cls: u8,
    pub shares: u64,
    pub request_slot: u64,
    pub no: u64,
    pub paid: u64,
}
pub fn parse_direct_ticket(b: &[u8]) -> Option<DirectTicket> {
    (b.len() == ED_TICKET_SIZE && b[0..4] == ED_MAGIC_TKT.to_le_bytes()).then(|| DirectTicket { cls: b[4], shares: u64_at(b, 72), request_slot: u64_at(b, 80), no: u64_at(b, 88), paid: u64_at(b, 96) })
}

/// `EarnDirectModel.St` and its steps, on `u128`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct M {
    pub r: u128,
    pub t: u128,
    pub cap: u128,
    pub c: u128,
    /// The mark: the vault's paid capital over its shares at the last high.
    pub mc: u128,
    pub mt: u128,
    pub s: u128,
    pub sd: u128,
    pub j: u128,
    pub jd: u128,
    pub pj: u128,
    pub bps: u128,
}
impl M {
    pub fn nav(&self) -> u128 {
        if self.t == 0 { 0 } else { self.r * self.cap / self.t }
    }
    /// The tranche's vault shares at the mark's price.
    pub fn hw(&self) -> u128 {
        if self.mt == 0 { 0 } else { self.r * self.mc / self.mt }
    }
    pub fn claim(&self) -> u128 {
        let (nav, hw) = (self.nav(), self.hw());
        if self.s <= self.sd || nav <= hw || hw == 0 { return self.c }
        let g = nav - hw;
        self.c + (g.min(g * self.c / hw) * self.bps / 10_000).min(nav.saturating_sub(self.c))
    }
    /// The mark follows the vault's price up while somebody has senior shares.
    pub fn raise(self) -> M {
        if self.s > self.sd && self.nav() > self.hw() { M { mc: self.cap, mt: self.t, ..self } } else { self }
    }
    pub fn sync(&self) -> M {
        M { c: self.claim(), ..self.clone() }.raise()
    }
    /// How far the vault's price is below the mark, in bps of the price, rounded up as the deposit's check does it: the least `maxBelowMark` that lands.
    pub fn below(&self) -> u128 {
        if self.mt == 0 { return 0 }
        let at_mark = self.t * self.mc / self.mt;
        if at_mark <= self.cap { 0 } else if self.cap == 0 { u64::MAX as u128 } else { ((at_mark - self.cap) * 10_000).div_ceil(self.cap) }
    }
    pub fn sv(&self) -> u128 {
        self.nav().min(self.claim())
    }
    pub fn jv(&self) -> u128 {
        self.nav() - self.sv()
    }
    /// Value of `x` shares of class `cls` now.
    pub fn value(&self, cls: u8, x: u64) -> u128 {
        let (v, n) = if cls == CLASS_SENIOR { (self.sv(), self.s) } else { (self.jv(), self.j) };
        if n == 0 { 0 } else { x as u128 * v / n }
    }
    /// A deposit of `a` (`Ev.vault`, then `Ev.sdep` / `Ev.jdep`): the vault mints whole shares and keeps all the money, the tranche shares that rise of the price out,
    /// and the depositor gets what the new shares are worth at it. The class shares minted and the state after it; `None`: refused.
    pub fn deposit(&self, cls: u8, a: u64) -> Option<(u128, M)> {
        const DEAD: u128 = 1_000;
        if self.cap == 0 { return None }
        let k = a as u128 * self.t / self.cap;
        let q = M { t: self.t + k, cap: self.cap + a as u128, ..self.clone() };
        if k == 0 || q.nav() < q.claim() { return None }
        let (v, n) = if cls == CLASS_SENIOR { (q.claim(), q.s) } else { (q.jv(), q.j) };
        let mut w = q.sync();
        w.r += k;
        let e = w.nav() - q.nav();
        let x = if n == 0 { e.checked_sub(DEAD)? } else if v == 0 { 0 } else { e * n / v };
        if x == 0 { return None }
        if cls == CLASS_SENIOR {
            if n == 0 { w.sd = DEAD; w.s = DEAD }
            w.s += x;
            w.c += e;
        } else {
            if n == 0 { w.jd = v + DEAD; w.j = v + DEAD }
            w.j += x;
        }
        Some((x, w.raise()))
    }
    /// The shares a deposit of `a` gets, and what they are worth right after it; 0 for a deposit that is refused.
    pub fn deposit_quote(&self, cls: u8, a: u64) -> (u128, u128) {
        self.deposit(cls, a).map_or((0, 0), |(x, m)| (x, m.value(cls, x as u64)))
    }
    /// What an exit of `x` shares pays, and the state after it (`Ev.sexit` / `Ev.jexit`).
    pub fn exit(&self, cls: u8, x: u64) -> (u64, M) {
        let v = self.value(cls, x);
        let q = v * self.t / self.cap;
        let paid = q * self.cap / self.t;
        let mut m = self.sync();
        m.r -= q;
        m.t -= q;
        m.cap -= paid;
        if cls == CLASS_SENIOR {
            m.c -= x as u128 * m.c / self.s;
            m.s -= x as u128;
        } else {
            m.j -= x as u128;
            m.pj -= x as u128;
        }
        (paid as u64, m.raise())
    }
}

pub struct DTicket {
    pub kp: Keypair,
    pub cls: u8,
    pub holder: Holder,
}
impl DTicket {
    pub fn addr(&self) -> Address {
        self.kp.pubkey()
    }
}

pub struct DirectStack {
    pub tp: Address,
    pub pv: Address,
    pub matcher: Address,
    pub pins: Address,
    pub cfg: Address,
    pub pda: Address,
    pub vault: Address,
    pub vault_pfl: Address,
    pub vault_auth: Address,
    pub fee_tok: Address,
    pub receipt: Address,
    pub s_mint: Address,
    pub j_mint: Address,
    pub markets: Vec<MarketId>,
    pub params: DirectParams,
    pub receipt_kp: Keypair,
}

/// The programs and the pins, once per world.
pub fn ed_programs(w: &mut World) -> (Address, Address, Address, Address) {
    ed_programs_of(w, "earn_direct")
}
/// The same with another build of the program.
pub fn ed_programs_of(w: &mut World, elf: &str) -> (Address, Address, Address, Address) {
    let (progs, ix) = ed_programs_unpinned_of(w, elf);
    let admin = w.admin.insecure_clone();
    w.send_as(&[ix], &[&admin]).unwrap_or_else(|e| panic!("InitPins: {e} {:?}", e.logs));
    progs
}
/// The programs before `InitPins`, and that instruction.
pub fn ed_programs_unpinned(w: &mut World) -> ((Address, Address, Address, Address), Instruction) {
    ed_programs_unpinned_of(w, "earn_direct")
}
fn ed_programs_unpinned_of(w: &mut World, elf: &str) -> ((Address, Address, Address, Address), Instruction) {
    let tp = w.load(elf);
    let pv = w.load("core_percolator_vault");
    let matcher = w.load("core_oracle_amm_matcher");
    let admin = w.admin.insecure_clone();
    set_upgrade_authority(w, &tp, &admin.pubkey());
    let (pins, bump) = Address::find_program_address(&[ED_PINS_SEED], &tp);
    let ix = ix_ed_pins(tp, admin.pubkey(), w.core, pv, pins, bump);
    ((tp, pv, matcher, pins), ix)
}
pub fn ix_ed_pins(tp: Address, authority: Address, core: Address, pv: Address, pins: Address, bump: u8) -> Instruction {
    Instruction { program_id: tp, accounts: vec![w_(pins, false), w_(authority, true), r_(tp, false), r_(program_data_of(&tp), false), r_(core, false), r_(pv, false), r_(SYSTEM_PROGRAM_ID, false)], data: vec![8, bump] }
}

impl DirectStack {
    pub fn deploy(w: &mut World, params: DirectParams, lockup: u64, markets: &[MarketId]) -> Self {
        let progs = ed_programs(w);
        Self::try_make(w, progs, params, lockup, 0, markets, |_, _| {}).unwrap_or_else(|e| panic!("InitTranche: {e} {:?}", e.logs))
    }
    /// A new vault and a tranche on it; `edit` may change the InitTranche instruction or the accounts before it is sent.
    pub fn try_make(w: &mut World, (tp, pv, matcher, pins): (Address, Address, Address, Address), params: DirectParams, lockup: u64, delay: u64, markets: &[MarketId], edit: impl FnOnce(&mut World, &mut Instruction)) -> Result<Self, Fail> {
        let (d, mut ix, cfg_kp) = Self::prepare(w, (tp, pv, matcher, pins), params, lockup, delay, markets);
        edit(w, &mut ix);
        w.send_as(&[ix], &[&cfg_kp])?;
        w.note(format!("EarnDirect tranche {} pda {} vault {} receipt {}", d.cfg, d.pda, d.vault, d.receipt));
        Ok(d)
    }
    /// A new vault, the empty accounts of a tranche on it, and the InitTranche that makes it.
    pub fn prepare(w: &mut World, (tp, pv, matcher, pins): (Address, Address, Address, Address), params: DirectParams, lockup: u64, delay: u64, markets: &[MarketId]) -> (Self, Instruction, Keypair) {
        let ids: Vec<u64> = markets.iter().map(|m| w.markets[m.0].id).collect();
        let v = make_pv_vault_multi(w, &pv, &matcher, &ids, lockup, delay);
        Self::prepare_at(w, (tp, pv, matcher, pins), params, v, markets)
    }
    /// Another tranche on a vault that is there already.
    pub fn try_make_at(w: &mut World, progs: (Address, Address, Address, Address), params: DirectParams, vault: (Address, Address, Address, Address), markets: &[MarketId]) -> Result<Self, Fail> {
        let (d, ix, cfg_kp) = Self::prepare_at(w, progs, params, vault, markets);
        w.send_as(&[ix], &[&cfg_kp])?;
        Ok(d)
    }
    fn prepare_at(w: &mut World, progs: (Address, Address, Address, Address), params: DirectParams, vault: (Address, Address, Address, Address), markets: &[MarketId]) -> (Self, Instruction, Keypair) {
        let cfg_kp = Keypair::new();
        let (pda, _) = Address::find_program_address(&[ED_SEED, cfg_kp.pubkey().as_ref()], &progs.0);
        let mk = |w: &mut World| {
            let m = Keypair::new().pubkey();
            w.svm.set_account(m, Account { lamports: 10_000_000, data: spl_mint_data(6, &pda), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            m
        };
        let mints = (mk(w), mk(w));
        Self::prepare_as(w, progs, params, vault, markets, cfg_kp, mints)
    }
    /// The same with a config key and share mints of the maker's choice.
    pub fn prepare_as(w: &mut World, (tp, pv, matcher, pins): (Address, Address, Address, Address), params: DirectParams, (vault, vault_pfl, vault_auth, fee_tok): (Address, Address, Address, Address), markets: &[MarketId], cfg_kp: Keypair, (s_mint, j_mint): (Address, Address)) -> (Self, Instruction, Keypair) {
        // the vault's matcher is bound before a tranche is made (1120); `Amm::new` puts the real one there
        let mut p: Account = w.svm.get_account(&vault_pfl).expect("vault portfolio").into();
        if p.data[112..144] == [0u8; 32] {
            p.data[112..144].copy_from_slice(matcher.as_ref());
            w.svm.set_account(vault_pfl, p).unwrap();
        }
        let cfg = cfg_kp.pubkey();
        w.alloc_at(cfg, &tp, ED_CFG_SIZE);
        let (pda, bump) = Address::find_program_address(&[ED_SEED, cfg.as_ref()], &tp);
        let receipt_kp = Keypair::new();
        let receipt = receipt_kp.pubkey();
        w.alloc_at(receipt, &pv, PV_RECEIPT_SIZE);
        let ix = ix_ed_init(tp, &[cfg, w.core, w.dex, w.mint, pv, vault, receipt, s_mint, j_mint, pda, vault_pfl, pins], bump, &params);
        (DirectStack { tp, pv, matcher, pins, cfg, pda, vault, vault_pfl, vault_auth, fee_tok, receipt, s_mint, j_mint, markets: markets.to_vec(), params, receipt_kp }, ix, cfg_kp)
    }

    pub fn holder(&self, w: &mut World, name: &str, usdc: u64) -> Holder {
        let u = w.user(name, usdc);
        let owner = w.key(u);
        let mk = |w: &mut World, mint: Address| {
            let t = Keypair::new().pubkey();
            w.svm.set_account(t, Account { lamports: 10_000_000, data: spl_token_data(&mint, &owner, 0), owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
            t
        };
        Holder { u, s_tok: mk(w, self.s_mint), j_tok: mk(w, self.j_mint) }
    }
    pub fn mint_of(&self, cls: u8) -> Address {
        if cls == CLASS_SENIOR { self.s_mint } else { self.j_mint }
    }

    // ---- reads
    pub fn cfg_state(&self, w: &World) -> DirectCfg {
        parse_direct_cfg(&w.svm.get_account(&self.cfg).expect("cfg").data)
    }
    pub fn ticket(&self, w: &World, t: &Address) -> Option<DirectTicket> {
        w.svm.get_account(t).and_then(|a| parse_direct_ticket(&a.data))
    }
    /// The chain as a model state.
    pub fn m(&self, w: &World) -> M {
        let c = self.cfg_state(w);
        let r = w.svm.get_account(&self.receipt).map_or(0, |a| if a.data[0..4] == 0x524c_5650u32.to_le_bytes() { u64_at(&a.data, PVREC_SHARES) } else { 0 });
        let cap = w.read_u64(&self.vault_pfl, PFL_CAPITAL) + w.read_u64(&self.vault_pfl, PFL_TOTAL_LOCKED_MM);
        M { r: r as u128, t: w.read_u64(&self.vault, PV_TOTAL_SHARES) as u128, cap: cap as u128, c: c.senior_claim as u128, mc: c.mark_cap as u128, mt: c.mark_shares as u128, s: c.senior_shares as u128, sd: c.senior_dead as u128, j: c.junior_shares as u128, jd: c.junior_dead as u128, pj: c.pend_j as u128, bps: self.params.senior_target_bps as u128 }
    }

    // ---- instructions. `extra`: the open legs' markets, then on a vault with positions `ammCtx` and one feed per market.
    pub fn deposit_ixs(&self, w: &World, h: &Holder, cls: u8, amount: u64, min_out: u64, extra: &[Address]) -> Vec<Instruction> {
        self.deposit_ixs_below(w, h, cls, amount, min_out, extra, ANY_MARK)
    }
    /// The same with the depositor's own `maxBelowMark` (the builds before it ignore these bytes).
    #[allow(clippy::too_many_arguments)]
    pub fn deposit_ixs_below(&self, w: &World, h: &Holder, cls: u8, amount: u64, min_out: u64, extra: &[Address], below: u64) -> Vec<Instruction> {
        let us = &w.users[h.u.0];
        let first = w.read_u64(&self.receipt, 0) == 0;
        let mut tail = pv_deposit_tail(self.vault, self.receipt, first, self.pda, us.tok, w.dex, self.vault_pfl, w.mint, w.vault, w.core);
        tail.extend(extra.iter().map(|k| r_(*k, false)));
        let mut ixs = ix_deposit(self.tp, self.cfg, us.kp.pubkey(), us.tok, self.mint_of(cls), h.tok_of(cls), self.pv, self.pda, tail, cls, amount, min_out);
        ixs[1].data.extend_from_slice(&below.to_le_bytes());
        ixs
    }
    /// Deposit in the current slot.
    pub fn deposit_here(&self, w: &mut World, h: &Holder, cls: u8, amount: u64, min_out: u64, extra: &[Address]) -> Result<Sent, Fail> {
        self.deposit_below(w, h, cls, amount, min_out, extra, ANY_MARK)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn deposit_below(&self, w: &mut World, h: &Holder, cls: u8, amount: u64, min_out: u64, extra: &[Address], below: u64) -> Result<Sent, Fail> {
        let ixs = self.deposit_ixs_below(w, h, cls, amount, min_out, extra, below);
        let user = w.users[h.u.0].kp.insecure_clone();
        let rk = self.receipt_kp.insecure_clone();
        if w.read_u64(&self.receipt, 0) == 0 { w.send_as(&ixs, &[&user, &rk]) } else { w.send_as(&ixs, &[&user]) }
    }
    /// Move the clock into the deposit window, then deposit.
    pub fn deposit(&self, w: &mut World, h: &Holder, cls: u8, amount: u64) -> Result<Sent, Fail> {
        self.to_window(w);
        self.deposit_here(w, h, cls, amount, 0, &[])
    }
    pub fn to_window(&self, w: &mut World) {
        let s = w.slot();
        let r = s % self.params.deposit_every;
        if r >= self.params.deposit_window {
            w.set_slot(s + self.params.deposit_every - r);
        }
    }
    pub fn sync_ix(&self, w: &World, extra: &[Address]) -> Instruction {
        let mut a = vec![w_(self.cfg, false), r_(self.vault, false), r_(self.receipt, false), r_(self.vault_pfl, false), r_(w.core, false)];
        a.extend(extra.iter().map(|k| r_(*k, false)));
        Instruction { program_id: self.tp, accounts: a, data: vec![2] }
    }
    pub fn request_ix(&self, w: &World, h: &Holder, ticket: Address, cls: u8, shares: u64) -> Instruction {
        ix_request_exit(self.tp, self.cfg, ticket, w.key(h.u), h.tok_of(cls), self.mint_of(cls), cls, shares, None)
    }
    pub fn request(&self, w: &mut World, h: &Holder, cls: u8, shares: u64) -> Result<DTicket, Fail> {
        let t = DTicket { kp: Keypair::new(), cls, holder: *h };
        w.alloc_at(t.addr(), &self.tp, ED_TICKET_SIZE);
        let ix = self.request_ix(w, h, t.addr(), cls, shares);
        let (user, tk) = (w.users[h.u.0].kp.insecure_clone(), t.kp.insecure_clone());
        w.send_as(&[ix], &[&user, &tk])?;
        Ok(t)
    }
    pub fn cancel_ix(&self, w: &World, t: &DTicket) -> Instruction {
        ix_cancel_exit(self.tp, self.cfg, t.addr(), w.key(t.holder.u), self.mint_of(t.cls), t.holder.tok_of(t.cls), self.pda)
    }
    pub fn cancel(&self, w: &mut World, t: &DTicket) -> Result<Sent, Fail> {
        let ix = self.cancel_ix(w, t);
        w.send_users(&[ix], &[t.holder.u])
    }
    /// Op 4. `shares` 0 = the whole ticket.
    pub fn exit_ix(&self, w: &World, t: &DTicket, shares: u64, min_out: u64, extra: &[Address]) -> Instruction {
        let mut tail = pv_withdraw_tail(self.vault, self.receipt, self.pda, w.users[t.holder.u.0].tok, w.dex, self.vault_pfl, self.vault_auth, w.mint, w.vault, w.core);
        tail.extend(extra.iter().map(|k| r_(*k, false)));
        let mut a = vec![w_(self.cfg, false), w_(t.addr(), false), w_(w.key(t.holder.u), true), r_(self.pv, false)];
        a.extend(tail);
        let mut d = vec![4u8];
        d.extend_from_slice(&shares.to_le_bytes());
        d.extend_from_slice(&min_out.to_le_bytes());
        Instruction { program_id: self.tp, accounts: a, data: d }
    }
    /// Exit in the current slot: what the owner's wallet gained.
    pub fn exit(&self, w: &mut World, t: &DTicket, shares: u64, min_out: u64, extra: &[Address]) -> Result<u64, Fail> {
        let before = w.wallet_usdc(t.holder.u);
        let ix = self.exit_ix(w, t, shares, min_out, extra);
        let n = ix.accounts.len();
        let sent = w.send_users(&[ix], &[t.holder.u])?;
        println!("EarnDirect exit: {} CU, {n} accounts", sent.cu);
        Ok(w.wallet_usdc(t.holder.u) - before)
    }
    /// Move the clock to the first slot in which the ticket's own wait is over.
    pub fn to_ripe(&self, w: &mut World, t: &DTicket) {
        let u = self.ticket(w, &t.addr()).expect("open ticket").request_slot + self.params.withdraw_delay;
        if w.slot() < u {
            w.set_slot(u);
        }
    }
    /// Fixture as in `EarnStack::move_value`: capital between two Core portfolios.
    pub fn move_value(&self, w: &mut World, from: &Address, to: &Address, d: u64) {
        for (a, add) in [(*from, false), (*to, true)] {
            let mut acc: Account = w.svm.get_account(&a).expect("portfolio").into();
            let cur = u64_at(&acc.data, PFL_CAPITAL);
            let nv = if add { cur + d } else { cur.checked_sub(d).expect("fixture source short") };
            acc.data[PFL_CAPITAL..PFL_CAPITAL + 8].copy_from_slice(&nv.to_le_bytes());
            w.svm.set_account(a, acc).unwrap();
        }
        w.check_labelled("after value fixture");
    }
}

/// Would the transaction land now? Nothing is committed.
pub fn simulate(w: &World, ixs: &[Instruction], users: &[UserId]) -> Result<(), Option<u32>> {
    let keys: Vec<&Keypair> = users.iter().map(|u| &w.users[u.0].kp).collect();
    simulate_keys(w, ixs, &keys).map_err(|t| parse_custom(&t))
}
/// The same with keypairs, and the error as text (`InstructionError(0, IllegalOwner)`).
pub fn simulate_keys(w: &World, ixs: &[Instruction], keys: &[&Keypair]) -> Result<(), String> {
    let mut all: Vec<&Keypair> = vec![&w.payer];
    // a key that no instruction asks for cannot sign (a test took the signer flag or the account away)
    all.extend(keys.iter().filter(|k| ixs.iter().flat_map(|i| &i.accounts).any(|a| a.is_signer && a.pubkey == k.pubkey())));
    let msg = solana_message::Message::new(ixs, Some(&w.payer.pubkey()));
    let tx = solana_transaction::Transaction::new(&all, msg, w.svm.latest_blockhash());
    w.svm.simulate_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

/// A holder of the vault itself, beside the tranche: the control of every comparison.
pub struct DirectLp {
    pub u: UserId,
    pub rec: Address,
    kp: Keypair,
    pub v: VaultRef,
}
#[derive(Clone, Copy)]
pub struct VaultRef {
    pub pv: Address,
    pub vault: Address,
    pub vault_pfl: Address,
    pub vault_auth: Address,
}
impl DirectLp {
    pub fn new(w: &mut World, v: VaultRef, name: &str, usdc: u64) -> Self {
        let kp = Keypair::new();
        w.alloc_at(kp.pubkey(), &v.pv, PV_RECEIPT_SIZE);
        Self::with_receipt(w, v, name, usdc, kp)
    }
    /// The same with an empty receipt that is there already.
    pub fn with_receipt(w: &mut World, v: VaultRef, name: &str, usdc: u64, kp: Keypair) -> Self {
        let u = w.user(name, usdc);
        DirectLp { u, rec: kp.pubkey(), kp, v }
    }
    pub fn shares(&self, w: &World) -> u64 {
        w.read_u64(&self.rec, PVREC_SHARES)
    }
    pub fn deposit(&self, w: &mut World, amount: u64, extra: &[Address]) -> Result<Sent, Fail> {
        let first = w.read_u64(&self.rec, 0) == 0;
        let mut a = pv_deposit_tail(self.v.vault, self.rec, first, w.key(self.u), w.users[self.u.0].tok, w.dex, self.v.vault_pfl, w.mint, w.vault, w.core);
        a[2].is_signer = true;
        a.extend(extra.iter().map(|k| r_(*k, false)));
        let mut d = vec![2u8];
        d.extend_from_slice(&amount.to_le_bytes());
        d.extend_from_slice(&0u64.to_le_bytes());
        let (user, rk) = (w.users[self.u.0].kp.insecure_clone(), self.kp.insecure_clone());
        let ix = Instruction { program_id: self.v.pv, accounts: a, data: d };
        if first { w.send_as(&[ix], &[&user, &rk]) } else { w.send_as(&[ix], &[&user]) }
    }
    pub fn withdraw_ix(&self, w: &World, shares: u64, extra: &[Address]) -> Instruction {
        let mut a = pv_withdraw_tail(self.v.vault, self.rec, w.key(self.u), w.users[self.u.0].tok, w.dex, self.v.vault_pfl, self.v.vault_auth, w.mint, w.vault, w.core);
        a[2].is_signer = true;
        a.extend(extra.iter().map(|k| r_(*k, false)));
        let mut d = vec![3u8];
        d.extend_from_slice(&shares.to_le_bytes());
        Instruction { program_id: self.v.pv, accounts: a, data: d }
    }
    pub fn withdraw(&self, w: &mut World, shares: u64, extra: &[Address]) -> Result<u64, Fail> {
        let before = w.wallet_usdc(self.u);
        let ix = self.withdraw_ix(w, shares, extra);
        w.send_users(&[ix], &[self.u])?;
        Ok(w.wallet_usdc(self.u) - before)
    }
    /// Would `withdraw` land now? Nothing is committed.
    pub fn would_withdraw(&self, w: &World, shares: u64, extra: &[Address]) -> Result<(), Option<u32>> {
        let ix = self.withdraw_ix(w, shares, extra);
        simulate(w, &[ix], &[self.u])
    }
}
impl DirectStack {
    pub fn vref(&self) -> VaultRef {
        VaultRef { pv: self.pv, vault: self.vault, vault_pfl: self.vault_pfl, vault_auth: self.vault_auth }
    }
}
