//! S10: every certified ELF (Core + companions + both RC builds) deploys into ONE bank on the live mainnet feature set
//! (SIMD-0460 and direct mapping on) and answers an unknown opcode with a program error, not a VM fault. This is the
//! "is the whole stack loadable and runnable on the real feature set" check; it also proves each file is the table's sha256.
use scenario_harness::elfs;
use scenario_harness::scenario::{run, Expect};
use solana_instruction::{AccountMeta, Instruction};
use solana_signer::Signer;

#[test]
fn s10_all_certified_elfs_load() {
    let names: Vec<String> = elfs::table().into_iter().filter(|e| !e.draft || elfs::available(&e.name)).map(|e| e.name).collect(); // draft ELFs only when present
    let refs: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
    run("s10-all-certified-elfs-load", file!(), Expect::Pass, &refs, |sc| {
        for n in &names {
            let id = if n == "core_percolator" { sc.w.core } else { sc.w.load(n) };
            let ix = Instruction { program_id: id, accounts: vec![AccountMeta::new_readonly(sc.w.payer.pubkey(), true)], data: vec![250, 1, 2, 3] };
            let r = sc.w.send_raw(&[ix], &[]);
            match r {
                Err(f) if f.code.is_some() || f.text.contains("InvalidInstructionData") || f.text.contains("NotEnoughAccountKeys") => {
                    sc.expect(&format!("{n} runs and rejects an unknown opcode"), true, f.text)
                }
                Err(f) => sc.expect(&format!("{n} runs and rejects an unknown opcode"), false, format!("unexpected failure {} logs {:?}", f.text, f.logs)),
                Ok(_) => sc.expect(&format!("{n} runs and rejects an unknown opcode"), false, "an unknown opcode succeeded".to_string()),
            }
        }
    });
}
