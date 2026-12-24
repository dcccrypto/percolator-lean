//! #392 in OUR BetaGate: `InitGate` must refuse a `cfg` holding 0 lamports. A zero-lamport cfg is deleted at the end of the
//! transaction while the launcher/authority named in it are trusted by address, so the same address could be initialised again
//! with other caps and another authority. Red-first: on the pre-fix ELF (`5ea86b11`) the ghost cfg is accepted.
//! No driver exists: the instruction is built from `BetaGate.lean` (handleInitGate, CapIx, validCaps).
mod ghost_common;
use ghost_common::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

const GATE_CFG_SIZE: usize = 192; // CfgOff.size
const MAGIC_GCFG: u32 = 0x54414742; // "BGAT"

/// InitGate (Op 0): accounts cfg (W,S), authority, launcherProg, percProg; data 64 B
/// `[0, pad*7, maxOiCap, minImBps, maxMoveBpsCap, maxStalenessCap, maxMarketsPerCreator, maxTradeFeeBps, open:u8, pad*7]`.
fn ix_init_gate(prog: Address, cfg: Address, authority: Address, launcher: Address, perc: Address, caps: [u64; 6], open: u8) -> Instruction {
    let mut d = vec![0u8; 64];
    for (i, c) in caps.iter().enumerate() {
        d[8 + 8 * i..16 + 8 * i].copy_from_slice(&c.to_le_bytes());
    }
    d[56] = open;
    Instruction {
        program_id: prog,
        data: d,
        accounts: vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(launcher, false),
            AccountMeta::new_readonly(perc, false),
        ],
    }
}

#[test]
fn addon_392_betagate_unfunded_cfg() {
    run("addon-392-betagate", file!(), Expect::Pass, &["core_percolator", "betagate"], |sc| {
        let bg = sc.w.load("betagate");
        let (authority, launcher, perc) = (Keypair::new().pubkey(), Keypair::new().pubkey(), Keypair::new().pubkey());
        let caps = [1_000_000u64, 500, 1_000, 100, 5, 100];

        // ghost cfg refused
        let cfg = Keypair::new();
        let ix = ix_init_gate(bg, cfg.pubkey(), authority, launcher, perc, caps, 1);
        expect_ghost_refused(sc, "InitGate: unfunded cfg is refused (AccountNotRentExempt at InitGate)", &[(&cfg, bg, GATE_CFG_SIZE)], vec![ix], &[]);
        sc.expect("InitGate: the refused cfg does not exist afterwards", sc.w.svm.get_account(&cfg.pubkey()).is_none(), String::new());

        // the #392 attack: the same cfg address initialised again with another authority / caps (second ghost tx)
        let ix2 = ix_init_gate(bg, cfg.pubkey(), Keypair::new().pubkey(), launcher, perc, [9_000_000, 100, 5_000, 900, 50, 900], 1);
        expect_ghost_refused(sc, "InitGate: the same unfunded cfg address re-initialised with another authority and caps is refused too", &[(&cfg, bg, GATE_CFG_SIZE)], vec![ix2], &[]);

        // control: the SAME instruction with a funded cfg lands (the refusal is about lamports, not the parameters)
        let cfg_ok = Keypair::new();
        sc.w.alloc_at(cfg_ok.pubkey(), &bg, GATE_CFG_SIZE);
        let ix3 = ix_init_gate(bg, cfg_ok.pubkey(), authority, launcher, perc, caps, 1);
        let r = sc.w.send_as(&[ix3], &[&cfg_ok]);
        sc.expect_ok("InitGate control: funded cfg initialises", r);
        let magic = sc.w.svm.get_account(&cfg_ok.pubkey()).map(|a| u32::from_le_bytes(a.data[0..4].try_into().unwrap()));
        sc.expect_eq("InitGate control: cfg magic written", magic, Some(MAGIC_GCFG));
    });
}
