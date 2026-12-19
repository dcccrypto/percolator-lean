// Harness self-checks (no program needed).
use litesvm::LiteSVM;
use live_svm::{live_svm, pinned, Net, DIRECT_MAPPING, SIMD0460};
use solana_address::Address;
use solana_rent::Rent;
use std::str::FromStr;

/// Active = the feature account exists and holds `Some(activation slot)` (written by `with_feature_accounts`).
fn active(svm: &LiteSVM, k: &Address) -> bool {
    svm.get_account(k).map_or(false, |a| a.data.first() == Some(&1))
}
fn on(svm: &LiteSVM, k: &str) -> bool { active(svm, &Address::from_str(k).unwrap()) }

/// Documents the pitfall this crate exists for: the default constructor lacks both gates.
#[test]
fn litesvm_new_lacks_simd0460_and_direct_mapping() {
    let svm = LiteSVM::new();
    assert!(!on(&svm, SIMD0460), "LiteSVM::new() now has SIMD-0460: re-check the harness table");
    assert!(!on(&svm, DIRECT_MAPPING), "LiteSVM::new() now has direct mapping: re-check the harness table");
}

#[test]
fn live_svm_has_every_pinned_gate() {
    for net in [Net::Mainnet, Net::Devnet] {
        let svm = live_svm(net);
        let p = pinned(net);
        assert!(p.len() > 200, "{net:?}: pinned list too short ({})", p.len());
        for (k, _) in &p {
            assert!(active(&svm, k), "{net:?}: {k} not active");
        }
        assert!(on(&svm, SIMD0460) && on(&svm, DIRECT_MAPPING), "{net:?}: gates missing");
    }
}

/// Mainnet and devnet Rent sysvar: 2575 lamports per byte (set_lamports_per_byte_to_2575), threshold 1.0.
#[test]
fn live_svm_rent_matches_cluster() {
    for net in [Net::Mainnet, Net::Devnet] {
        let svm = live_svm(net);
        let r: Rent = svm.get_sysvar();
        assert_eq!(r.minimum_balance(0), 128 * 2575, "{net:?}: rent differs from the cluster (getMinimumBalanceForRentExemption(0) = 329600)");
    }
}
