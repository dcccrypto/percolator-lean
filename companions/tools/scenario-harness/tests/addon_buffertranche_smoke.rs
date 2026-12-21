//! BufferTranche driver smoke: launcher market + IM pool + adapter + tranche Init.
use scenario_harness::addons::buffertranche::*;
use scenario_harness::scenario::{run, Expect};

#[test]
fn addon_buffertranche_smoke() {
    run("addon-buffertranche-smoke", file!(), Expect::Pass, &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"], |sc| {
        let mut st = BtStack::deploy(&mut sc.w);
        let r = st.init_tranche(&mut sc.w, TrParams::default());
        sc.expect_ok("InitTranche", r);
        let c = st.cfg(&sc.w);
        sc.expect("cfg v7, ledger empty", c.version == 7 && c.sv == 0 && c.jv == 0 && c.senior_shares == 0, format!("{c:?}"));
    });
}
