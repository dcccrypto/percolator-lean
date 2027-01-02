//! EarnTranche Op 8 (`InitPins`): a tranche program has one pins address, the PDA of `["etpn"]` with the canonical bump.
//! Runs on the program named by `SCENARIO_ELF_OVERRIDE=earn_tranche=<path>` (`deploy/backports/ours-companions-0101/verify-earn.sh`), and is ignored
//! without it: devnet keeps 1798d50e.
use scenario_harness::addons::earn::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

fn init_pins(tp: Address, auth: Address, pins: Address, bump: u8, core: Address, pv: Address) -> Instruction {
    let mut ix = ix_init_pins(tp, auth, core, pv);
    ix.accounts[0] = AccountMeta::new(pins, false);
    ix.data = vec![8, bump];
    ix
}

#[test]
#[ignore = "needs SCENARIO_ELF_OVERRIDE, see deploy/backports/ours-companions-0101/verify-earn.sh"]
fn addon_earn_pins_one_address() {
    run("addon-earn-pins-one-address", file!(), Expect::Pass, &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"], |sc| {
        let w = &mut sc.w;
        let (tp, pv, other) = (w.load("earn_tranche"), w.load("core_percolator_vault"), w.load("core_oracle_amm_matcher"));
        let admin = w.admin.insecure_clone();
        set_upgrade_authority(w, &tp, &admin.pubkey());
        let core = w.core;
        let (pins, bump) = derive_pins(&tp);
        let (alt, alt_bump) = (0..bump).rev()
            .find_map(|b| Address::create_program_address(&[PINS_SEED, &[b]], &tp).ok().map(|a| (a, b)))
            .expect("a second valid bump");

        let second = w.send_as(&[init_pins(tp, admin.pubkey(), alt, alt_bump, core, other)], &[&admin]);
        let code = second.as_ref().err().and_then(|f| f.code);
        sc.expect("another bump is refused", code == Some(terr::BAD_PINS), &format!("{code:?}"));
        let mixed = sc.w.send_as(&[init_pins(tp, admin.pubkey(), pins, alt_bump, core, other)], &[&admin]);
        let code = mixed.as_ref().err().and_then(|f| f.code);
        sc.expect("the canonical address needs its own bump", code == Some(terr::BAD_PINS), &format!("{code:?}"));
        let first = sc.w.send_as(&[init_pins(tp, admin.pubkey(), pins, bump, core, pv)], &[&admin]);
        sc.expect("the canonical one is made", first.is_ok(), "");
        let data = sc.w.svm.get_account(&pins).map(|a| a.data.to_vec()).unwrap_or_default();
        sc.expect("with its bump and programs", data.len() == PINS_SIZE && data[4] == bump && data[8..40] == *core.as_ref() && data[40..72] == *pv.as_ref(), "");
        let again = sc.w.send_as(&[init_pins(tp, admin.pubkey(), pins, bump, core, other)], &[&admin]);
        sc.expect("once", again.is_err(), "");

        // Op 0 reads the pins. With the canonical account it goes on to the vault; any other account stops it at the pins.
        let mut copy = data.clone();
        copy[4] = alt_bump;
        sc.w.set_data(&alt, &tp, copy);
        let mut init = |with: Address| {
            let w = &mut sc.w;
            let cfg_kp = Keypair::new();
            let cfg = cfg_kp.pubkey();
            w.alloc_at(cfg, &tp, TRANCHE_CFG_SIZE);
            let (pda, pda_bump) = derive_tranche_pda(&tp, &cfg);
            let vault = w.alloc(&pv, 1);
            let receipt = w.alloc(&pv, PV_RECEIPT_SIZE);
            let [s, j, pfl, cash] = [(); 4].map(|_| Keypair::new().pubkey());
            let ix = ix_init_tranche(tp, cfg, core, w.dex, w.mint, pv, vault, receipt, s, j, pda, pda_bump, pfl, with, cash, &InitParams::default());
            w.send_as(&[ix], &[&cfg_kp]).err().expect("a vault of one byte is refused").logs
        };
        let (own, others) = (init(pins), init(alt));
        let bad = format!("custom program error: {:#x}", terr::BAD_PINS);
        sc.expect("a tranche reads the canonical pins", !own.iter().any(|l| l.contains(&bad)), &format!("{:?}", own.last()));
        sc.expect("and no other pins", others.iter().any(|l| l.contains(&bad)), &format!("{:?}", others.last()));
    });
}
