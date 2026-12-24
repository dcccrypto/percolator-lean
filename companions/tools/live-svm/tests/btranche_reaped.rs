// BufferTranche on a closed (deleted) market, on the live mainnet feature set.
//
// Core CloseAccount (op 19) closes a market only with buffer 0 and the runtime then deletes the account (data_len 0).
// `liveNav` / `marketGate` are written to read such a market as "not live" (NAV 0, gate FINAL), so stakers can burn
// their shares and reclaim receipt rent. Before the fix both helpers loaded the market's magic and marketId ahead of the
// owner/size test (Lean hoists every `(← ...)` of a condition), so on the live cluster (SIMD-0460 + direct mapping)
// Sync, CompleteExit and JuniorWithdraw fault with AccountDataTooSmall on a closed market.
//
// ELF: env BT_SO, default ../../build/percolator_buffer_tranche_v6.so (ci/check-btranche-elf.sh builds it).
use live_svm::{live_feature_set_without, live_svm, svm_with, Net, DIRECT_MAPPING, SIMD0460};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::str::FromStr;

// layouts (Companions/BufferTranche.lean CfgOff / RecOff; Toly InsuranceModule InsPoolOff / InsRecOff; Core MktOff)
const MAGIC_BCFG: u32 = 0x4643_5442;
const MAGIC_BREC: u32 = 0x5252_5442;
const MAGIC_INS_RECPT: u32 = 1_381_191_241;
const MAGIC_MARKET: u32 = 1_347_701_581;
const CFG_SIZE: usize = 480;
const REC_SIZE: usize = 104;
const IMREC_SIZE: usize = 136;
const POOL_SIZE: usize = 168;
const MKT_SIZE: usize = 464;
const DEAD_SHARES: u64 = 1_000;
const BERR_INSUFFICIENT: u32 = 1076;
const BERR_NOTICE_REQUIRED: u32 = 1084;
const TOKEN_PROGRAM: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";

fn put32(d: &mut [u8], o: usize, v: u32) { d[o..o + 4].copy_from_slice(&v.to_le_bytes()); }
fn put64(d: &mut [u8], o: usize, v: u64) { d[o..o + 8].copy_from_slice(&v.to_le_bytes()); }
fn putk(d: &mut [u8], o: usize, k: &Address) { d[o..o + 32].copy_from_slice(k.as_ref()); }
fn get64(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
fn key() -> Address { Keypair::new().pubkey() }

fn elf() -> Vec<u8> {
    let p = std::env::var("BT_SO").unwrap_or_else(|_| format!("{}/../../build/percolator_buffer_tranche_v6.so", env!("CARGO_MANIFEST_DIR")));
    std::fs::read(&p).unwrap_or_else(|e| panic!("BufferTranche ELF {p}: {e} (build it with ./build-btranche.sh or set BT_SO)"))
}

#[derive(Clone, Copy, PartialEq)]
enum Mkt { Closed, Live }

struct W { svm: LiteSVM, prog: Address, cfg: Address, rec: Address, alice: Keypair, junior: Keypair, imrec: Address, pool: Address,
           mkt: Address, dex: Address, mint: Address, staging: Address, dex_vault: Address, dest: Address, pda: Address,
           perc: Address, im: Address }

fn world(mut svm: LiteSVM, mkt_state: Mkt) -> W {
    let prog = key();
    svm.add_program(prog, &elf()).unwrap();
    let (alice, junior) = (Keypair::new(), Keypair::new());
    svm.airdrop(&alice.pubkey(), 1_000_000_000).unwrap();
    svm.airdrop(&junior.pubkey(), 1_000_000_000).unwrap();
    let (cfg, rec, imrec, pool, mkt, dex, mint, staging, dex_vault, dest, perc, im) =
        (key(), key(), key(), key(), key(), key(), key(), key(), key(), key(), key(), key());
    let (pda, bump) = Address::find_program_address(&[b"btrn", cfg.as_ref()], &prog);
    let slot = svm.get_sysvar::<solana_clock::Clock>().slot;
    // tranche cfg: senior 100 (alice 100 shares + 1000 dead shares), junior 40, pinned accounts
    let mut c = vec![0u8; CFG_SIZE];
    put32(&mut c, 0, MAGIC_BCFG); c[4] = bump; c[5] = 6;
    putk(&mut c, 8, &perc); putk(&mut c, 40, &im); putk(&mut c, 72, &pool); putk(&mut c, 104, &mkt); putk(&mut c, 136, &dex);
    putk(&mut c, 168, &mint); putk(&mut c, 200, &junior.pubkey()); putk(&mut c, 296, &staging); putk(&mut c, 328, &imrec);
    put64(&mut c, 360, 8000); put64(&mut c, 368, 2000); put64(&mut c, 376, 40); put64(&mut c, 392, 1_000_000);
    put64(&mut c, 400, 100); put64(&mut c, 408, 100); put64(&mut c, 416, 40); put64(&mut c, 424, DEAD_SHARES + 100);
    put64(&mut c, 448, slot); put64(&mut c, 456, 100); put64(&mut c, 464, 40);
    svm.set_account(cfg, Account { lamports: 10_000_000, data: c, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
    // alice's receipt with a matured exit ticket for all 100 shares (cap 100)
    let mut r = vec![0u8; REC_SIZE];
    put32(&mut r, 0, MAGIC_BREC); putk(&mut r, 8, &cfg); putk(&mut r, 40, &alice.pubkey());
    put64(&mut r, 72, 100); put64(&mut r, 80, 100); put64(&mut r, 88, slot); put64(&mut r, 96, 100);
    svm.set_account(rec, Account { lamports: 2_000_000, data: r, owner: prog, executable: false, rent_epoch: 0 }).unwrap();
    // the tranche's IM receipt (500 of the pool's 500 shares) and the IM buffer pool of market id 7
    let mut ir = vec![0u8; IMREC_SIZE]; put32(&mut ir, 0, MAGIC_INS_RECPT); put64(&mut ir, 8, 500); putk(&mut ir, 16, &pool); putk(&mut ir, 48, &pda); // receipt.pool, receipt.owner = the tranche PDA (liveNav checks both, G2)
    svm.set_account(imrec, Account { lamports: 2_000_000, data: ir, owner: im, executable: false, rent_epoch: 0 }).unwrap();
    let mut p = vec![0u8; POOL_SIZE]; put64(&mut p, 16, 500); putk(&mut p, 24, &perc); put64(&mut p, 160, 7);
    svm.set_account(pool, Account { lamports: 2_000_000, data: p, owner: im, executable: false, rent_epoch: 0 }).unwrap();
    if mkt_state == Mkt::Live { // control: a live Core market of id 7 with buffer 140 (= sv + jv)
        let mut m = vec![0u8; MKT_SIZE]; put32(&mut m, 0, MAGIC_MARKET); put64(&mut m, 8, 7); put64(&mut m, 400, 140);
        svm.set_account(mkt, Account { lamports: 5_000_000, data: m, owner: perc, executable: false, rent_epoch: 0 }).unwrap();
    } // Closed: the account does not exist (CloseAccount drained it; the runtime deleted it)
    W { svm, prog, cfg, rec, alice, junior, imrec, pool, mkt, dex, mint, staging, dex_vault, dest, pda, perc, im }
}

fn send(w: &mut W, ix: Instruction, signer: &Keypair) -> Result<(), String> {
    w.svm.expire_blockhash();
    let tx = Transaction::new(&[signer], Message::new(&[ix], Some(&signer.pubkey())), w.svm.latest_blockhash());
    w.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?} | {:?}", e.err, e.meta.logs.iter().filter(|l| !l.contains("consumed")).collect::<Vec<_>>()))
}

fn sync(w: &mut W) -> Result<(), String> {
    let ix = Instruction { program_id: w.prog, data: vec![3], accounts: vec![AccountMeta::new(w.cfg, false),
        AccountMeta::new_readonly(w.imrec, false), AccountMeta::new_readonly(w.pool, false), AccountMeta::new_readonly(w.mkt, false)] };
    let payer = w.junior.insecure_clone();
    send(w, ix, &payer)
}

/// the 12 IM-side accounts shared by CompleteExit (after cfg, rec, owner, destTok) and JuniorWithdraw (after cfg, owner, destTok)
fn im_metas(w: &W) -> Vec<AccountMeta> {
    vec![AccountMeta::new(w.staging, false), AccountMeta::new_readonly(w.pda, false), AccountMeta::new(w.imrec, false),
         AccountMeta::new(w.pool, false), AccountMeta::new(w.dex, false), AccountMeta::new(w.mkt, false),
         AccountMeta::new_readonly(w.mint, false), AccountMeta::new(w.dex_vault, false),
         AccountMeta::new_readonly(Address::from_str(TOKEN_PROGRAM).unwrap(), false), AccountMeta::new_readonly(w.im, false),
         AccountMeta::new_readonly(w.perc, false)]
}

fn complete_exit(w: &mut W) -> Result<(), String> {
    let mut a = vec![AccountMeta::new(w.cfg, false), AccountMeta::new(w.rec, false), AccountMeta::new_readonly(w.alice.pubkey(), true),
                     AccountMeta::new(w.dest, false)];
    a.extend(im_metas(w));
    let ix = Instruction { program_id: w.prog, data: vec![5], accounts: a };
    let s = w.alice.insecure_clone();
    send(w, ix, &s)
}

fn close_receipt(w: &mut W) -> Result<(), String> {
    let ix = Instruction { program_id: w.prog, data: vec![10], accounts: vec![AccountMeta::new(w.rec, false), AccountMeta::new(w.alice.pubkey(), true)] };
    let s = w.alice.insecure_clone();
    send(w, ix, &s)
}

fn junior_withdraw(w: &mut W, amount: u64) -> Result<(), String> {
    let mut a = vec![AccountMeta::new(w.cfg, false), AccountMeta::new_readonly(w.junior.pubkey(), true), AccountMeta::new(w.dest, false)];
    a.extend(im_metas(w));
    let mut d = vec![7u8]; d.extend_from_slice(&amount.to_le_bytes());
    let ix = Instruction { program_id: w.prog, data: d, accounts: a };
    let s = w.junior.insecure_clone();
    send(w, ix, &s)
}

fn cfg64(w: &W, o: usize) -> u64 { get64(&w.svm.get_account(&w.cfg).unwrap().data, o) }

/// The fix, Sync (permissionless keeper call): on the live set a closed market reads as NAV 0, the books settle to 0.
#[test]
fn closed_market_sync() {
    let mut w = world(live_svm(Net::Mainnet), Mkt::Closed);
    assert!(w.svm.get_account(&w.mkt).map_or(true, |a| a.data.is_empty()), "market must be absent");
    sync(&mut w).expect("Sync on a closed market");
    assert_eq!((cfg64(&w, 400), cfg64(&w, 416)), (0, 0), "NAV 0 settles sv and jv to 0");
}

/// The fix, senior exit: alice burns her shares (payout 0, no CPI) and reclaims the receipt rent.
#[test]
fn closed_market_complete_exit_then_close_receipt() {
    let mut w = world(live_svm(Net::Mainnet), Mkt::Closed);
    complete_exit(&mut w).expect("CompleteExit on a closed market");
    let r = w.svm.get_account(&w.rec).unwrap();
    assert_eq!((get64(&r.data, 72), get64(&r.data, 80)), (0, 0), "shares burned, ticket cleared");
    assert_eq!(cfg64(&w, 424), DEAD_SHARES);
    let before = w.svm.get_account(&w.alice.pubkey()).unwrap().lamports;
    close_receipt(&mut w).expect("CloseReceipt after the exit");
    assert!(w.svm.get_account(&w.alice.pubkey()).unwrap().lamports > before, "receipt rent returned");
}

/// The fix, junior (marketGate): the gate answers FINAL and the withdrawal is refused cleanly (jv is 0 after the sync: 1076).
#[test]
fn closed_market_junior_withdraw_refused_cleanly() {
    let mut w = world(live_svm(Net::Mainnet), Mkt::Closed);
    let e = junior_withdraw(&mut w, 1).expect_err("nothing left for the junior");
    assert!(e.contains(&format!("Custom({BERR_INSUFFICIENT})")), "junior refused 1076 (gate FINAL, jv 0), not a fault: {e}");
}

/// Control: a live market of the pool's id still reads live (NAV = 500 * 140 / 500 = 140, books unchanged).
#[test]
fn live_market_still_reads_live() {
    let mut w = world(live_svm(Net::Mainnet), Mkt::Live);
    sync(&mut w).expect("Sync on a live market");
    assert_eq!((cfg64(&w, 400), cfg64(&w, 416)), (100, 40));
    // the world's market is flat (no open legs) and not FINAL, and the junior holds no matured notice: noticeRequired 1084
    let e = junior_withdraw(&mut w, 1).expect_err("a live, not-final market needs a matured JuniorNotice");
    assert!(e.contains(&format!("Custom({BERR_NOTICE_REQUIRED})")), "junior refused 1084 (noticeRequired), not a fault: {e}");
}

/// The harness gap: without SIMD-0460 + direct mapping (what LiteSVM::new() gives) the closed-market Sync lands on any ELF,
/// so a `LiteSVM::new()` harness cannot see the fault.
#[test]
fn without_the_two_gates_closed_market_sync_lands() {
    let mut w = world(svm_with(live_feature_set_without(Net::Mainnet, &[SIMD0460, DIRECT_MAPPING])), Mkt::Closed);
    sync(&mut w).expect("Sync with zero padding");
}
