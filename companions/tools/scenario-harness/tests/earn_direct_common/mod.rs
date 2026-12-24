//! Shared by the EarnDirect tests: the vault's market maker (fixture of the council attackers' tests) and trades against it.
#![allow(dead_code)]
use scenario_harness::addons::earn::PV_TOTAL_SHARES;
use scenario_harness::addons::earn_direct::*;
use scenario_harness::core::*;
use scenario_harness::world::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

pub const CORE: &str = "core_percolator";
pub const VAULT: &str = "core_percolator_vault";
pub const AMM: &str = "core_oracle_amm_matcher";
pub const NEW: &[&str] = &[CORE, VAULT, AMM, "earn_direct"];

pub fn wr(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: true } }
pub fn ro(a: Address) -> AccountMeta { AccountMeta { pubkey: a, is_signer: false, is_writable: false } }
pub fn code<T>(r: &Result<T, Fail>) -> Option<u32> { r.as_ref().err().and_then(|f| f.code) }
pub fn why<T>(r: &Result<T, Fail>) -> String { match r { Ok(_) => "landed".into(), Err(f) => format!("reverted {:?} {}", f.code, f.text) } }

/// Makes the shares of a new vault dear, `each` atoms, with instructions anybody can send: a first holder leaves all but the locked shares, and money is paid into
/// the vault's portfolio. The vault mints whole shares, so from now on it rounds a deposit down by up to `each`.
pub fn dear(w: &mut World, d: &DirectStack, lockup: u64, each: u64) {
    let lp = DirectLp::new(w, d.vref(), "first", 10);
    lp.deposit(w, 1_000_000, &[]).unwrap();
    w.warp(lockup + 1);
    let q = lp.shares(w) - 1;
    lp.withdraw(w, q, &[]).unwrap();
    let t = w.read_u64(&d.vault, PV_TOTAL_SHARES);
    let u = w.user("giver", t * each / 1_000_000 + 1);
    let ix = ix_collateral(w.core, w.dex, d.vault_pfl, w.key(u), w.users[u.0].tok, w.mint, w.vault, t * each, false);
    w.send_users(&[ix], &[u]).unwrap();
}
/// Profit the vault's portfolio has not been paid.
pub fn unpaid(w: &World, pfl: &Address) -> u64 {
    (0..MAX_LEGS).map(|i| LEG_HEADER + i * LEG_STRIDE).filter(|b| w.read_u8(pfl, b + LEG_ACTIVE) != 0).map(|b| w.read_u64(pfl, b + LEG_POS_PNL)).sum()
}

/// The vault's oracle AMM over `markets`, one live feed each.
pub struct Amm {
    pub ctx: Address,
    pub pfl: Address,
    pub matcher: Address,
    pub markets: Vec<MarketId>,
    pub feeds: Vec<(Address, Address)>,
}
impl Amm {
    pub fn new(w: &mut World, vault_pfl: Address, matcher: Address, markets: &[MarketId]) -> Amm {
        let ctx = Keypair::new().pubkey();
        let mut d = vec![0u8; 1856];
        let p64 = |d: &mut Vec<u8>, o: usize, v: u64| d[o..o + 8].copy_from_slice(&v.to_le_bytes());
        d[0..4].copy_from_slice(&0x5445524Du32.to_le_bytes());
        d[80..112].copy_from_slice(vault_pfl.as_ref());
        d[112..144].copy_from_slice(w.dex.as_ref());
        d[272..304].copy_from_slice(w.core.as_ref());
        p64(&mut d, 144, 1);
        p64(&mut d, 152, 1);
        d[169] = markets.len() as u8;
        p64(&mut d, 248, 10_000);
        p64(&mut d, 256, 20_000);
        let mut feeds = vec![];
        for (i, m) in markets.iter().enumerate() {
            p64(&mut d, 176 + 8 * i, w.markets[m.0].id);
            let (feed, fown) = (Keypair::new().pubkey(), Keypair::new().pubkey());
            let b = 384 + 184 * i;
            d[b] = 1; // PythV2
            d[b + 6..b + 8].copy_from_slice(&500u16.to_le_bytes());
            p64(&mut d, b + 8, 1_000_000_000);
            p64(&mut d, b + 16, 1_000_000_000);
            p64(&mut d, b + 24, 1_000_000);
            p64(&mut d, b + 32, 100);
            p64(&mut d, b + 176, 1);
            d[b + 40..b + 72].copy_from_slice(feed.as_ref());
            d[b + 72..b + 104].copy_from_slice(fown.as_ref());
            feeds.push((feed, fown));
        }
        w.svm.set_account(ctx, Account { lamports: 1_000_000_000, data: d, owner: matcher, executable: false, rent_epoch: 0 }).unwrap();
        let mut v: Account = w.svm.get_account(&vault_pfl).unwrap().into();
        v.data[112..144].copy_from_slice(ctx.as_ref());
        w.svm.set_account(vault_pfl, v).unwrap();
        let a = Amm { ctx, pfl: vault_pfl, matcher, markets: markets.to_vec(), feeds };
        a.feed(w);
        a
    }
    /// Every feed says its market's mark price, now.
    pub fn feed(&self, w: &mut World) {
        for (m, (feed, fown)) in self.markets.iter().zip(&self.feeds) {
            let mut f = vec![0u8; 134];
            f[0..8].copy_from_slice(&[34u8, 241, 35, 99, 157, 126, 244, 205]);
            f[40] = 1;
            f[73..81].copy_from_slice(&w.mkt_u64(*m, MKT_MARK_PRICE).to_le_bytes());
            f[89..93].copy_from_slice(&(-6i32).to_le_bytes());
            f[93..101].copy_from_slice(&w.unix_time().to_le_bytes());
            f[125..133].copy_from_slice(&w.slot().to_le_bytes());
            w.svm.set_account(*feed, Account { lamports: 1_000_000_000, data: f, owner: *fown, executable: false, rent_epoch: 0 }).unwrap();
        }
    }
    /// A new slot with every oracle and feed at today's price and the vault's legs refreshed: the vault takes deposits and withdrawals.
    pub fn fresh(&self, w: &mut World) {
        let s = w.slot() + 1;
        w.set_slot(s);
        self.fresh_here(w);
    }
    /// The same in the current slot (no oracle may have been written in it yet).
    pub fn fresh_here(&self, w: &mut World) {
        for m in &self.markets {
            if w.read_u8(&w.mkt(*m), MKT_STATUS) != STATUS_ACTIVE { continue } // bad debt winds a market down: no more oracle updates
            let p = w.mkt_u64(*m, MKT_MARK_PRICE);
            let kp = match &w.markets[m.0].oracle { Oracle::Key(k) => k.insecure_clone(), Oracle::External(_) => panic!("external oracle") };
            let ix = ix_update_oracle(w.core, w.mkt(*m), kp.pubkey(), p, 0, 0);
            w.send_as(&[ix], &[&kp]).unwrap_or_else(|e| panic!("oracle: {e}"));
        }
        self.feed(w);
        self.refresh_vault(w);
    }
    pub fn refresh_vault(&self, w: &mut World) {
        for mk in self.open(w) {
            let ix = ix_refresh_leg(w.core, w.dex, mk, self.pfl, false);
            w.send_as(&[ix], &[]).unwrap_or_else(|e| panic!("refresh vault: {e}"));
        }
    }
    /// Markets the vault's portfolio has a leg in, closed ones with unpaid profit included.
    pub fn open(&self, w: &World) -> Vec<Address> {
        let d = w.svm.get_account(&self.pfl).unwrap().data;
        let legs: Vec<&[u8]> = (0..MAX_LEGS).map(|i| LEG_HEADER + i * LEG_STRIDE).filter(|b| d[b + LEG_ACTIVE] != 0).map(|b| &d[b + 16..b + 48]).collect();
        self.markets.iter().map(|m| w.mkt(*m)).filter(|a| legs.iter().any(|l| *l == a.as_ref())).collect()
    }
    /// The accounts a vault instruction wants behind its own list: the open legs' markets, and with initial margin in use `ammCtx` and their feeds.
    pub fn tail(&self, w: &World) -> Vec<Address> {
        let open = self.open(w);
        let mut t = open.clone();
        if w.read_u64(&self.pfl, PFL_TOTAL_IM) > 0 {
            t.push(self.ctx);
            t.extend(self.markets.iter().zip(&self.feeds).filter(|(m, _)| open.contains(&w.mkt(**m))).map(|(_, f)| f.0));
        }
        t
    }
    /// `u` trades `q` with the vault's AMM at the mark price: mode 0 opens, 1 closes `u`'s `long` position.
    pub fn take(&self, w: &mut World, m: MarketId, u: UserId, mode: u8, long: bool, q: u64) -> Result<(), Fail> {
        let i = self.markets.iter().position(|x| *x == m).unwrap();
        let p = w.mkt_u64(m, MKT_MARK_PRICE);
        let lim = if (mode == 1) != long { p / 100 * 101 } else { p / 100 * 99 };
        let mut d = vec![23u8, 1, mode, long as u8];
        d.extend_from_slice(&q.to_le_bytes());
        d.extend_from_slice(&lim.to_le_bytes());
        let (up, mk) = (w.users[u.0].pfl, w.mkt(m));
        let mut a = vec![wr(w.dex), wr(up), AccountMeta { pubkey: w.key(u), is_signer: true, is_writable: false }, wr(self.pfl), ro(self.matcher), wr(self.ctx), wr(mk), ro(self.feeds[i].0)];
        let mut others = w.other_leg_markets(&up, &mk);
        for o in w.other_leg_markets(&self.pfl, &mk) { if !others.contains(&o) { others.push(o) } }
        a.extend(others.iter().map(|o| ro(*o)));
        let mut ixs = vec![];
        for pfl in [self.pfl, up] {
            for o in w.other_leg_markets(&pfl, &Address::default()) { ixs.push(ix_refresh_leg(w.core, w.dex, o, pfl, false)) }
        }
        ixs.push(Instruction { program_id: w.core, accounts: a, data: d });
        w.send_users(&ixs, &[u]).map(|_| ())
    }
    pub fn refresh_user(&self, w: &mut World, m: MarketId, u: UserId) {
        if w.leg(u, m).is_none() { return }
        w.refresh_leg(m, u, false).unwrap_or_else(|e| panic!("refresh: {e}"));
    }
}
