//! #392 in OUR LongTailVault: `InitRoot` (Op 7) must refuse a `root` holding 0 lamports. A zero-lamport root is deleted at the end
//! of the transaction while the upgrade authority can write another root at the same address (the pinned Core / RC / FeedRelay
//! ids are what every vault trusts). Red-first: on the pre-fix ELF (`ad3be625`) the ghost root is accepted.
//! InitVault ghost `cfg` / relay: addon_392_ltv_relay.rs; ghost `rcfg` / `lpPfl` / `mkt` and DepositSenior ghost `holder`: addon_392_ltv_init.rs.
mod ghost_common;
use ghost_common::*;
use scenario_harness::addons::feedrelay::{program_data_of, set_upgrade_authority};
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const ROOT_SIZE: usize = 312; // RootOff.size
const MAGIC_ROOT: u32 = 0x52544C50; // "PLTR"

/// InitRoot (Op 7), mirrors `client/ltv.ts initRoot`: root (W,S), authority (S), selfProg, programData, percProg, rcProg, relayProg;
/// data 176 B `[7, pad*7, guardian@8, dialAuth@40, feedOwner0..2@72/104/136, exitLane@168]`.
fn ix_init_root(prog: Address, root: Address, authority: Address, perc: Address, rc: Address, relay: Address, guardian: Address) -> Instruction {
    let mut d = vec![0u8; 176];
    d[0] = 7;
    d[8..40].copy_from_slice(guardian.as_ref());
    d[72..104].copy_from_slice(Keypair::new().pubkey().as_ref());
    Instruction {
        program_id: prog,
        data: d,
        accounts: vec![
            AccountMeta::new(root, true),
            AccountMeta::new_readonly(authority, true),
            AccountMeta::new_readonly(prog, false),
            AccountMeta::new_readonly(program_data_of(&prog), false),
            AccountMeta::new_readonly(perc, false),
            AccountMeta::new_readonly(rc, false),
            AccountMeta::new_readonly(relay, false),
        ],
    }
}

#[test]
fn addon_392_ltv_unfunded_root() {
    run("addon-392-ltv", file!(), Expect::Pass, &["core_percolator", "long_tail_vault", "risk_controller_v8c", "feed_relay"], |sc| {
        let ltv = sc.w.load("long_tail_vault");
        let rc = sc.w.load("risk_controller_v8c");
        let relay = sc.w.load("feed_relay");
        let core = sc.w.core;
        let admin = sc.w.admin.insecure_clone();
        set_upgrade_authority(&mut sc.w, &ltv, &admin.pubkey());
        let guardian = Keypair::new().pubkey();

        // ghost root refused
        let root = Keypair::new();
        let ix = ix_init_root(ltv, root.pubkey(), admin.pubkey(), core, rc, relay, guardian);
        expect_ghost_refused(sc, "InitRoot: unfunded root is refused (AccountNotRentExempt at InitRoot)", &[(&root, ltv, ROOT_SIZE)], vec![ix], &[&admin]);
        sc.expect("InitRoot: the refused root does not exist afterwards", sc.w.svm.get_account(&root.pubkey()).is_none(), String::new());

        // the #392 attack: the same root address initialised again with other pins (second ghost tx)
        let rc2 = sc.w.load("risk_controller_v8c");
        let ix2 = ix_init_root(ltv, root.pubkey(), admin.pubkey(), core, rc2, relay, guardian);
        expect_ghost_refused(sc, "InitRoot: the same unfunded root address re-initialised with another RC is refused too", &[(&root, ltv, ROOT_SIZE)], vec![ix2], &[&admin]);

        // control: the SAME instruction with a funded root lands
        let root_ok = Keypair::new();
        sc.w.alloc_at(root_ok.pubkey(), &ltv, ROOT_SIZE);
        let ix3 = ix_init_root(ltv, root_ok.pubkey(), admin.pubkey(), core, rc, relay, guardian);
        let r = sc.w.send_as(&[ix3], &[&root_ok, &admin]);
        sc.expect_ok("InitRoot control: funded root initialises", r);
        let magic = sc.w.svm.get_account(&root_ok.pubkey()).map(|a| u32::from_le_bytes(a.data[0..4].try_into().unwrap()));
        sc.expect_eq("InitRoot control: root magic written", magic, Some(MAGIC_ROOT));
    });
}
