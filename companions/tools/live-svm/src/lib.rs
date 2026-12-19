//! LiteSVM with the feature set that is live on mainnet or devnet.
//!
//! Why: `LiteSVM::new()` (0.18.x) uses a built-in feature list that does not include SIMD-0460
//! (`virtual_address_space_adjustments`, 7Vgieh...) or account-data direct mapping (CR3dVN...). Both are active on
//! mainnet and devnet. With them on, a load past an account's `data_len` faults. Without them it reads zero padding.
//! A harness built with `LiteSVM::new()` therefore passes programs that fail on the real cluster.
//!
//! Also: `LiteSVM::new().with_feature_set(fs)` does NOT rebuild the program runtime environment, so the VM keeps the
//! old memory layout (every program then fails VM creation). The feature set must be installed before `with_builtins`,
//! which is what [`live_svm`] does.
//!
//! The lists are pinned in `features/<net>.txt` (header: fetch time and finalized slot). Refresh with
//! `node features/fetch.mjs <mainnet|devnet> features/agave-4.3.2-feature-ids.txt features/<net>.txt` (read-only RPC).
use agave_feature_set::FeatureSet;
use litesvm::LiteSVM;
use solana_address::Address;
use std::str::FromStr;

/// SIMD-0460 `virtual_address_space_adjustments`.
pub const SIMD0460: &str = "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz";
/// `account_data_direct_mapping`.
pub const DIRECT_MAPPING: &str = "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Net {
    Mainnet,
    Devnet,
}

const MAINNET: &str = include_str!("../features/mainnet.txt");
const DEVNET: &str = include_str!("../features/devnet.txt");

/// The pinned list: `(feature id, activation slot)`.
pub fn pinned(net: Net) -> Vec<(Address, u64)> {
    let text = match net {
        Net::Mainnet => MAINNET,
        Net::Devnet => DEVNET,
    };
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| {
            let mut it = l.split_whitespace();
            let k = Address::from_str(it.next().unwrap()).expect("feature id");
            let s = it.next().expect("slot").parse::<u64>().expect("slot");
            (k, s)
        })
        .collect()
}

/// The header line of the pinned list (fetch time and slot).
pub fn pinned_header(net: Net) -> &'static str {
    let text = match net {
        Net::Mainnet => MAINNET,
        Net::Devnet => DEVNET,
    };
    text.lines().next().unwrap_or("")
}

/// The live feature set of `net`, optionally without some gates (for A/B runs).
pub fn live_feature_set_without(net: Net, without: &[&str]) -> FeatureSet {
    let skip: Vec<Address> = without.iter().map(|k| Address::from_str(k).unwrap()).collect();
    let mut fs = FeatureSet::default();
    for (k, slot) in pinned(net) {
        if !skip.contains(&k) {
            fs.activate(&k, slot);
        }
    }
    fs
}

pub fn live_feature_set(net: Net) -> FeatureSet {
    live_feature_set_without(net, &[])
}

/// Same steps as `LiteSVM::new()` (`into_basic`), with `fs` installed BEFORE `with_builtins` builds the program runtime
/// and before `with_sysvars` (the Rent sysvar follows the rent gates: 2575 lamports per byte on the live set).
pub fn svm_with(fs: FeatureSet) -> LiteSVM {
    LiteSVM::default()
        .with_feature_set(fs)
        .with_builtins()
        .with_lamports(1_000_000u64 * 1_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_default_programs()
        .with_sigverify(true)
        .with_blockhash_check(true)
}

/// LiteSVM with the live feature set of `net`. Use this instead of `LiteSVM::new()` in every harness.
pub fn live_svm(net: Net) -> LiteSVM {
    svm_with(live_feature_set(net))
}
