//! Devnet track: EarnTranche is not upgraded with this set. Today's program (1798d50e) refuses a new tranche on the upgraded vault
//! (its accounts are 320 bytes, the program wants 304), so no new ones appear after the upgrade. The ones that exist: old_earn_probe and
//! exit_replay in deploy/devnet-track. The Earn scenarios of the release line stay on int/lean-1217, whose vault they are written for.
use scenario_harness::addons::earn::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn addon_earn_track_no_new_tranche() {
    run("addon-earn-track-no-new", file!(), Expect::Pass, &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"], |sc| {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { EarnStack::deploy(&mut sc.w, InitParams::default(), 6, MarketParams::default()); }));
        let why = match &r { Ok(_) => "it was made".to_string(), Err(e) => e.downcast_ref::<String>().cloned().unwrap_or_default() };
        sc.expect("today's Earn makes no tranche on the upgraded vault", why.starts_with("InitTranche: InstructionError(0, InvalidAccountData)"), &why[..why.len().min(80)]);
    });
}
