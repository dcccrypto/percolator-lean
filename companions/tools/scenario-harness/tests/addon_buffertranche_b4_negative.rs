//! B4: negative cases from the e2e findings, each with the spec error code, each refusal moving nothing (wallets, Core buffer,
//! the tranche ledger and the receipts are snapshotted around it): InitPins by a non-upgrade-authority (1082), a stranger as junior
//! owner at Init (1067), Init floors (1068), zero / dust deposits (1074), a stranger depositing junior (1067), a forged tranche
//! PDA (1062), exits by the wrong owner (1070), more than owned (1076), nothing pending (1073), a second ticket (1072), before the
//! delay (1071), after the window (1080), the locked junior while a position is open (1088), the junior without / before a notice
//! (1084), a release into a live notice window (1086, deposits), the cushion (1069), and the matured notice used by a stranger (1067).
use scenario_harness::addons::buffertranche::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect, Scenario};
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault", "buffer_tranche"];
const USDC: u64 = 1_000_000;
macro_rules! ok {
    ($sc:ident, $name:expr, $e:expr) => {{
        let r = $e;
        $sc.expect_ok($name, r)
    }};
}

type Snap = (Vec<u64>, u64, u64, Led, u64, u64);
fn snap(sc: &Scenario, st: &BtStack, users: &[scenario_harness::world::UserId], recs: &[&solana_address::Address]) -> Snap {
    let c = st.cfg(&sc.w);
    let mut r: Vec<u64> = users.iter().map(|u| sc.w.wallet_usdc(*u)).collect();
    for k in recs {
        let t = st.receipt(&sc.w, k);
        r.extend([t.shares, t.pending, t.unlock, t.cap_val]);
    }
    (r, st.buffer(&sc.w), sc.w.dex_u64(DEX_TOTAL_BUFFER), c.led(), c.senior_shares, c.j_pending)
}
/// Run `f`, require it to fail with `code`, and require that nothing moved.
fn refused(sc: &mut Scenario, st: &BtStack, users: &[scenario_harness::world::UserId], recs: &[&solana_address::Address], name: &str, code: u32, f: impl FnOnce(&mut Scenario) -> Result<scenario_harness::world::Sent, scenario_harness::world::Fail>) {
    let before = snap(sc, st, users, recs);
    let r = f(sc);
    sc.expect_err(name, r, Some(code));
    let after = snap(sc, st, users, recs);
    sc.expect(&format!("{name}: nothing moved"), before == after, format!("{before:?} vs {after:?}"));
}

#[test]
fn addon_buffertranche_b4_negative() {
    run("addon-buffertranche-b4-negative", file!(), Expect::Pass, NEEDS, |sc| {
        let mut st = BtStack::deploy_with(&mut sc.w, false);
        let stranger_kp = Keypair::new();
        sc.w.fund_sol(&stranger_kp.pubkey(), 1_000_000_000);
        // ---- InitPins: only the program's upgrade authority
        let r = st.init_pins(&mut sc.w, &stranger_kp);
        sc.expect_err("InitPins by a stranger (notUpgradeAuth)", r, Some(berr::NOT_UPGRADE_AUTH));
        let admin = sc.w.admin.insecure_clone();
        ok!(sc, "InitPins by the upgrade authority", st.init_pins(&mut sc.w, &admin));
        let r = st.init_pins(&mut sc.w, &admin);
        sc.expect_err("a second InitPins is refused", r, None);

        // ---- InitTranche refusals
        let creator_kp = sc.w.users[st.creator.0].kp.insecure_clone();
        let base = TrParams::default();
        for (name, p) in [
            ("Init: seniorGainBps 10001 (badParams)", TrParams { senior_gain_bps: 10_001, ..base }),
            ("Init: juniorMinBps 999 < floor 1000 (badParams)", TrParams { junior_min_bps: 999, ..base }),
            ("Init: exitMode 1 (strict removed in v5, badParams)", TrParams { exit_mode: 1, ..base }),
            ("Init: exitDelay 19 < floor 20 (badParams)", TrParams { exit_delay: 19, exit_window: 4, ..base }),
            ("Init: exitWindow 0 (badParams)", TrParams { exit_window: 0, ..base }),
            ("Init: exitWindow 11 > exitDelay/4 (badParams)", TrParams { exit_window: 11, ..base }),
        ] {
            let a = st.init_args(&sc.w, p);
            let r = st.send_init(&mut sc.w, &a, &creator_kp);
            sc.expect_err(name, r, Some(berr::BAD_PARAMS));
        }
        let mut a = st.init_args(&sc.w, base);
        a.junior_owner = stranger_kp.pubkey();
        let r = st.send_init(&mut sc.w, &a, &stranger_kp);
        sc.expect_err("Init: a stranger names itself junior owner (record creator is someone else, notJuniorOwner)", r, Some(berr::NOT_JUNIOR_OWNER));
        ok!(sc, "InitTranche", st.init_tranche(&mut sc.w, base));
        let r = st.init_tranche(&mut sc.w, base);
        sc.expect_err("a second Init on the same cfg is refused", r, None);

        let (alice, bob, stranger) = (sc.w.user("alice", 1_000), sc.w.user("bob", 1_000), sc.w.user("stranger", 1_000));
        let creator = st.creator;
        let (carol, dave) = (sc.w.user("carol", 500), sc.w.user("dave", 500));
        ok!(sc, "junior 40", st.deposit_junior(&mut sc.w, creator, 40 * USDC, true));
        let (rec_a, rec_b) = (st.new_receipt(&mut sc.w), st.new_receipt(&mut sc.w));
        let kept = st.cfg(&sc.w).jv;
        ok!(sc, "alice 100", st.deposit_senior(&mut sc.w, alice, &rec_a, true, 100 * USDC, 0, kept));
        ok!(sc, "bob 60", st.deposit_senior(&mut sc.w, bob, &rec_b, true, 60 * USDC, 0, kept));
        let (ka, kb) = (rec_a.pubkey(), rec_b.pubkey());
        let us = [alice, bob, stranger, creator];
        let recs = [&ka, &kb];

        // ---- zero and dust deposits
        let rec_n = st.new_receipt(&mut sc.w);
        refused(sc, &st, &us, &recs, "senior deposit of 0 (belowMin)", berr::BELOW_MIN, |sc| st.deposit_senior(&mut sc.w, alice, &rec_a, false, 0, 0, kept));
        refused(sc, &st, &us, &recs, "senior deposit 999_999 < minDeposit (belowMin)", berr::BELOW_MIN, |sc| st.deposit_senior(&mut sc.w, alice, &rec_a, false, 999_999, 0, kept));
        refused(sc, &st, &us, &recs, "junior deposit of 0 (belowMin)", berr::BELOW_MIN, |sc| st.deposit_junior(&mut sc.w, creator, 0, false));
        refused(sc, &st, &us, &recs, "junior dust deposit (belowMin)", berr::BELOW_MIN, |sc| st.deposit_junior(&mut sc.w, creator, 500_000, false));
        let _ = rec_n;

        // ---- wrong authority
        refused(sc, &st, &us, &recs, "junior deposit by a stranger (notJuniorOwner)", berr::NOT_JUNIOR_OWNER, |sc| st.deposit_junior(&mut sc.w, stranger, 5 * USDC, false));
        refused(sc, &st, &us, &recs, "junior notice by a stranger (notJuniorOwner)", berr::NOT_JUNIOR_OWNER, |sc| st.junior_notice(&mut sc.w, stranger, 1_000_000));
        refused(sc, &st, &us, &recs, "senior deposit into alice's receipt signed by bob (notOwner)", berr::NOT_OWNER, |sc| st.deposit_senior(&mut sc.w, bob, &rec_a, false, 2 * USDC, 0, kept));
        refused(sc, &st, &us, &recs, "RequestExit on alice's receipt by bob (notOwner)", berr::NOT_OWNER, |sc| st.request_exit(&mut sc.w, bob, &ka, 1));
        refused(sc, &st, &us, &recs, "CancelExit on alice's receipt by bob (notOwner)", berr::NOT_OWNER, |sc| st.cancel_exit(&mut sc.w, bob, &ka));
        {
            // forged tranche PDA in the deposit (account 5)
            let e = st.env(&sc.w);
            let u = &sc.w.users[bob.0];
            let mut ix = ix_deposit_senior(&e, kb, false, u.kp.pubkey(), u.tok, 2 * USDC, 0, kept, false);
            ix.accounts[5].pubkey = stranger_kp.pubkey();
            refused(sc, &st, &us, &recs, "forged tranche PDA (badPda)", berr::BAD_PDA, |sc| sc.w.send_users(&[ix], &[bob]));
        }

        // ---- exits: more than owned, nothing pending, second ticket, early, expired
        let a_sh = st.receipt(&sc.w, &ka).shares;
        refused(sc, &st, &us, &recs, "RequestExit of owned + 1 shares (insufficient)", berr::INSUFFICIENT, |sc| st.request_exit(&mut sc.w, alice, &ka, a_sh + 1));
        refused(sc, &st, &us, &recs, "CompleteExit with no ticket (nothingPending)", berr::NOTHING_PENDING, |sc| st.complete_exit(&mut sc.w, alice, &ka));
        ok!(sc, "alice requests all her shares", st.request_exit(&mut sc.w, alice, &ka, a_sh));
        refused(sc, &st, &us, &recs, "second ticket on the receipt: the shares are locked in the first (exitPending)", berr::EXIT_PENDING, |sc| st.request_exit(&mut sc.w, alice, &ka, 1));
        refused(sc, &st, &us, &recs, "CompleteExit before the delay (timerActive)", berr::TIMER_ACTIVE, |sc| st.complete_exit(&mut sc.w, alice, &ka));
        refused(sc, &st, &us, &recs, "CompleteExit by bob on alice's ticket (notOwner)", berr::NOT_OWNER, |sc| st.complete_exit(&mut sc.w, bob, &ka));
        let unlock = st.receipt(&sc.w, &ka).unlock;
        sc.w.set_slot(unlock + st.params.exit_window + 2);
        refused(sc, &st, &us, &recs, "CompleteExit after the window (ticketExpired)", berr::TICKET_EXPIRED, |sc| st.complete_exit(&mut sc.w, alice, &ka));
        ok!(sc, "CancelExit clears the expired ticket", st.cancel_exit(&mut sc.w, alice, &ka));
        sc.expect_eq("cancel cleared pending and the value snapshot", {
            let r = st.receipt(&sc.w, &ka);
            (r.pending, r.cap_val, r.shares)
        }, (0, 0, a_sh));

        // ---- the locked junior: an open position keeps it locked while real stakers are in
        let m = st.market;
        ok!(sc, "carol deposits", sc.w.deposit(carol, 100));
        ok!(sc, "dave deposits", sc.w.deposit(dave, 100));
        ok!(sc, "carol long / dave short 1 (market OPEN)", sc.w.trade(m, carol, dave, TRADE_OPEN, POS_SCALE));
        let jv = st.cfg(&sc.w).jv;
        refused(sc, &st, &us, &recs, "creator takes 1 of the junior while a position is open (juniorLocked)", berr::JUNIOR_LOCKED, |sc| st.junior_withdraw(&mut sc.w, creator, USDC));
        refused(sc, &st, &us, &recs, "a stranger tries the same: the gate runs first (juniorLocked)", berr::JUNIOR_LOCKED, |sc| st.junior_withdraw(&mut sc.w, stranger, USDC));
        ok!(sc, "close the position (market FLAT)", sc.w.trade(m, carol, dave, TRADE_CLOSE, POS_SCALE));
        sc.expect_eq("no position left", (sc.w.mkt_u64(m, MKT_OI_LONG), sc.w.mkt_u64(m, MKT_OI_SHORT), sc.w.mkt_u64(m, MKT_ACTIVE_LEGS)), (0, 0, 0));
        refused(sc, &st, &us, &recs, "flat market, no notice (noticeRequired)", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, creator, USDC));
        refused(sc, &st, &us, &recs, "flat market, stranger, no notice (noticeRequired comes first)", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, stranger, USDC));
        refused(sc, &st, &us, &recs, "junior withdraw of 0 after the gate (badParams) is refused too", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, creator, 0));
        let small = 5 * USDC;
        ok!(sc, "creator posts a notice for 5 of the junior", st.junior_notice(&mut sc.w, creator, small));
        let c = st.cfg(&sc.w);
        sc.expect("notice matures after 2*delay + 2*window = 100 slots", c.j_pending == small && c.j_unlock >= sc.w.slot() + 2 * 40 + 2 * 10 - 1, format!("{c:?}"));
        refused(sc, &st, &us, &recs, "notice not matured (noticeRequired)", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, creator, USDC));
        sc.w.set_slot(c.j_unlock);
        let rec_x = st.new_receipt(&mut sc.w);
        let kept_now = c.jv - c.j_pending;
        refused(sc, &st, &us, &recs, "a senior deposit while the notice is usable (releaseWindow)", berr::RELEASE_WINDOW, |sc| st.deposit_senior(&mut sc.w, bob, &rec_x, true, 2 * USDC, 0, kept_now));
        refused(sc, &st, &us, &recs, "matured notice used by a stranger (notJuniorOwner)", berr::NOT_JUNIOR_OWNER, |sc| st.junior_withdraw(&mut sc.w, stranger, USDC));
        refused(sc, &st, &us, &recs, "5 + 1 atoms: more than the notice (noticeRequired)", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, creator, small + 1));
        ok!(sc, "creator posts a new notice for the whole junior", st.junior_notice(&mut sc.w, creator, jv));
        let c = st.cfg(&sc.w);
        sc.expect_eq("the new notice replaced the old one", c.j_pending, jv);
        sc.w.set_slot(c.j_unlock);
        refused(sc, &st, &us, &recs, "the whole junior while seniors need the cushion (ratioBreached)", berr::RATIO_BREACHED, |sc| st.junior_withdraw(&mut sc.w, creator, jv));
        refused(sc, &st, &us, &recs, "jv + 1: more than the notice (noticeRequired)", berr::NOTICE_REQUIRED, |sc| st.junior_withdraw(&mut sc.w, creator, jv + 1));
        refused(sc, &st, &us, &recs, "amount 0 (badParams)", berr::BAD_PARAMS, |sc| st.junior_withdraw(&mut sc.w, creator, 0));
        // the allowed part: down to the cushion ceil(minBps * sv / 10000)
        let c = st.cfg(&sc.w);
        let keep = (c.junior_min_bps as u128 * c.sv as u128 + 9_999) / 10_000;
        let allowed = c.jv - keep as u64;
        let w0 = sc.w.wallet_usdc(creator);
        ok!(sc, "junior takes exactly the part above the cushion", st.junior_withdraw(&mut sc.w, creator, allowed));
        let c2 = st.cfg(&sc.w);
        sc.expect("paid <= asked, cushion holds (jv*10000 >= minBps*sv), senior untouched", sc.w.wallet_usdc(creator) - w0 <= allowed && c2.jv as u128 * 10_000 >= c2.junior_min_bps as u128 * c2.sv as u128 && c2.sv == c.sv, format!("paid {} jv {} sv {}", sc.w.wallet_usdc(creator) - w0, c2.jv, c2.sv));
        refused(sc, &st, &us, &recs, "one atom more than the cushion allows (ratioBreached)", berr::RATIO_BREACHED, |sc| st.junior_withdraw(&mut sc.w, creator, (c2.jv - ((c2.junior_min_bps as u128 * c2.sv as u128 + 9_999) / 10_000) as u64) + 1));
        let inv = sc.w.invariant_violations();
        sc.expect("Core invariants clean", inv.is_empty(), format!("{inv:?}"));
    });
}
