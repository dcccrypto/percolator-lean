//! Rehearsal: every test starts on the old programs; after the UPG_AT-th transaction the programs are replaced in place, in release order.
use litesvm::{types::TransactionResult, LiteSVM};
use solana_account::Account;
use solana_address::Address;
use solana_transaction::Transaction;
use std::sync::{atomic::{AtomicUsize, Ordering}, OnceLock};

const ORDER: [&str; 6] = ["percolator", "oracle_adapter", "oracle_amm_matcher", "percolator_vault", "insurance_module", "reward_module"];
const BOOK: Address = Address::new_from_array([0xEE; 32]); // tx count, then (program index, id)
pub static SWAPS: AtomicUsize = AtomicUsize::new(0);

fn num(k: &str, d: u64) -> u64 { std::env::var(k).ok().and_then(|x| x.parse().ok()).unwrap_or(d) }
fn sets() -> &'static [(Vec<u8>, Vec<u8>); 6] {
    static S: OnceLock<[(Vec<u8>, Vec<u8>); 6]> = OnceLock::new();
    S.get_or_init(|| {
        let new = std::env::var("UPG_NEW").expect("UPG_NEW = directory with the new ELFs");
        ORDER.map(|n| (std::fs::read(crate::repo_root().join("build").join(format!("{n}.so"))).unwrap(), std::fs::read(format!("{new}/{n}.so")).unwrap()))
    })
}
pub trait Upg {
    fn upg_add(&mut self, id: impl Into<Address>, elf: &[u8]) -> Result<(), litesvm::error::LiteSVMError>;
    fn upg_send(&mut self, tx: Transaction) -> TransactionResult;
}
impl Upg for LiteSVM {
    fn upg_add(&mut self, id: impl Into<Address>, elf: &[u8]) -> Result<(), litesvm::error::LiteSVMError> {
        let id = id.into();
        if let Some(i) = sets().iter().position(|p| p.0 == elf) {
            let mut b = self.get_account(&BOOK).map(|a| a.data).unwrap_or_else(|| vec![0; 8]);
            b.push(i as u8);
            b.extend_from_slice(id.as_ref());
            self.set_account(BOOK, Account { lamports: 1_000_000_000, data: b, owner: Address::default(), executable: false, rent_epoch: 0 }).unwrap();
        }
        self.add_program(id, elf)
    }
    fn upg_send(&mut self, tx: Transaction) -> TransactionResult {
        if let Some(mut a) = self.get_account(&BOOK) {
            let n = u64::from_le_bytes(a.data[..8].try_into().unwrap());
            a.data[..8].copy_from_slice(&(n + 1).to_le_bytes());
            for p in a.data[8..].chunks(33) {
                // program i goes at UPG_AT + i * UPG_GAP; a program loaded later than that is already the new one at its first transaction
                if n >= num("UPG_AT", u64::MAX).saturating_add(p[0] as u64 * num("UPG_GAP", 0)) {
                    let id = Address::new_from_array(p[1..].try_into().unwrap());
                    let new = &sets()[p[0] as usize].1;
                    if n == num("UPG_AT", 0) + p[0] as u64 * num("UPG_GAP", 0) || !self.get_account(&program_data(&id)).is_some_and(|d| d.data[45..].starts_with(new)) {
                        self.add_program(id, new).unwrap();
                        SWAPS.fetch_add(1, Ordering::Relaxed);
                    }
                }
            }
            self.set_account(BOOK, a).unwrap();
        }
        self.send_transaction(tx)
    }
}
fn program_data(id: &Address) -> Address {
    Address::find_program_address(&[id.as_ref()], &Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111")).0
}
