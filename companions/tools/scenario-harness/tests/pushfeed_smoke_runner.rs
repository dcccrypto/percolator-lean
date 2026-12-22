//! Runner smoke (ci/run-pushfeed-mutants.py): load the `pushfeed` ELF (SCENARIO_ELF_OVERRIDE=pushfeed=<file>) and call an
//! unknown opcode; the program must refuse with PErr.invalidInstruction (123). Skipped when no override is given (the ELF is
//! not in certified.tsv yet). Replaced by the real pushfeed_* suite.
use scenario_harness::scenario::{run, Expect};
use solana_instruction::{AccountMeta, Instruction};
use solana_signer::Signer;

#[test]
fn pushfeed_smoke_runner_unknown_opcode() {
    if scenario_harness::elfs::override_path("pushfeed").is_none() {
        println!("SKIP pushfeed_smoke_runner: SCENARIO_ELF_OVERRIDE has no pushfeed entry");
        return;
    }
    run("pushfeed-smoke-runner", file!(), Expect::Pass, &["pushfeed"], |sc| {
        let prog = sc.w.load("pushfeed");
        let payer = sc.w.payer.pubkey();
        let ix = Instruction { program_id: prog, accounts: vec![AccountMeta::new_readonly(payer, false)], data: vec![250] };
        let r = sc.w.send_raw(&[ix], &[]);
        sc.expect_err("unknown opcode is refused (PErr.invalidInstruction 123)", r, Some(123));
    });
}
