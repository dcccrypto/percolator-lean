//! EarnTranche E4: exits and rounding. Full and partial exits are pro rata, rounding never favours the depositor / exiter
//! (class prices are non-decreasing across every deposit and exit; a round trip never returns more than was put in), tiny deposits
//! are refused or minted at floor, and a group of tickets launched together splits pro rata (`matNat`: the last ticket takes the rest).
//!
//! The world runs at a non-trivial price: the bed plus a 30 USDC gain (PV price 1.1, claim 103e6 after the sync).
use scenario_harness::addons::earn::*;
use scenario_harness::scenario::{run, Expect};

const NEEDS: &[&str] = &["core_percolator", "core_percolator_vault", "core_oracle_amm_matcher", "earn_tranche"];

fn price_not_lower(a_val: u64, a_tot: u64, b_val: u64, b_tot: u64) -> bool {
    // a_val / a_tot >= b_val / b_tot  (after vs before)
    a_val as u128 * b_tot as u128 >= b_val as u128 * a_tot as u128
}

fn gain_bed(sc: &mut scenario_harness::scenario::Scenario) -> Bed {
    let b = legacy_bed(&mut sc.w);
    b.e.gain(&mut sc.w, b.cp, 30_000_000);
    sc.w.warp(1);
    b.e.sync(&mut sc.w, false).unwrap();
    b
}

/// Tiny and odd-sized deposits into both classes: refused (PV mints 0 PV shares: 103; or the class mints 0: 1008) or minted at floor;
/// the class price never falls and the depositor's shares are never worth more than the atoms paid.
#[test]
fn addon_earn_e4a_tiny_deposits_round_down() {
    run("addon-earn-e4a-tiny-deposits-round-down", file!(), Expect::Pass, NEEDS, |sc| {
        let mut b = gain_bed(sc);
        let tok0 = b.e.total_tokens(&sc.w);
        let mut landed = 0;
        let mut refused = vec![];
        for (i, cls) in [CLASS_JUNIOR, CLASS_SENIOR].into_iter().enumerate() {
            for x in [1u64, 2, 3, 5, 10, 17, 99, 1_000, 1_001, 12_345, 1_000_001] {
                let h = b.e.holder(&mut sc.w, &format!("t{i}_{x}"), 10);
                let s0 = b.e.snap(&sc.w);
                sc.w.warp(1);
                let r = b.e.deposit_legacy(&mut sc.w, &h, cls, x, 0);
                let s1 = b.e.snap(&sc.w);
                let m = sc.w.tok_balance(&h.tok_of(cls));
                match r {
                    Ok(_) => {
                        landed += 1;
                        let (v1, t1, v0, t0) = if cls == CLASS_JUNIOR { (s1.junior_value(), s1.j_total(), s0.junior_value(), s0.j_total()) } else { (s1.senior_value(), s1.s_total(), s0.senior_value(), s0.s_total()) };
                        sc.expect(&format!("class {cls} deposit of {x}: class price per share did not fall"), price_not_lower(v1, t1, v0, t0), format!("{v0}/{t0} -> {v1}/{t1}"));
                        let worth = (m as u128 * v1 as u128 / t1 as u128) as u64;
                        sc.expect(&format!("class {cls} deposit of {x}: {m} shares are worth {worth} <= {x} paid"), worth <= x, String::new());
                        sc.expect(&format!("class {cls} deposit of {x}: minted shares <= atoms (price >= 1)"), m <= x, format!("{m}"));
                    }
                    Err(f) => {
                        refused.push((cls, x, f.code));
                        sc.expect(&format!("class {cls} deposit of {x}: refused deposit moved nothing"), s1.cfg.senior_shares == s0.cfg.senior_shares && s1.cfg.junior_shares == s0.cfg.junior_shares && s1.nav == s0.nav && s1.pv_total == s0.pv_total && m == 0, format!("{:?}", f.code));
                    }
                }
            }
        }
        println!("E4a refused: {refused:?}; landed {landed}");
        sc.expect("some tiny deposits are refused (a 1-atom deposit buys 0 PV shares at price 1.1: PV code 103)", refused.iter().any(|(_, x, c)| *x == 1 && *c == Some(103)), format!("{refused:?}"));
        sc.expect("the larger ones land", landed >= 8, format!("{landed}"));
        sc.expect_eq("every quote token is still where the books say (tokens only moved wallet -> vault)", b.e.total_tokens(&sc.w), tok0 + 22 * 10_000_000);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// Deposit then exit everything again, at a constant price: the exiter never gets more than the atoms put in, for both classes
/// and odd sizes. Exits too small to launch (0 PV shares) stay escrowed and cancel back exactly.
#[test]
fn addon_earn_e4b_round_trip_never_profits() {
    run("addon-earn-e4b-round-trip-never-profits", file!(), Expect::Pass, NEEDS, |sc| {
        let mut b = gain_bed(sc);
        let mut report = vec![];
        let mut done = 0;
        for cls in [CLASS_JUNIOR, CLASS_SENIOR] {
            for x in [3u64, 1_001, 123_457, 7_777_777, 50_000_001] {
                let h = b.e.holder(&mut sc.w, &format!("rt{cls}_{x}"), 100);
                let w0 = sc.w.wallet_usdc(h.u);
                sc.w.warp(1);
                if b.e.deposit_legacy(&mut sc.w, &h, cls, x, 0).is_err() {
                    report.push((cls, x, "deposit refused".to_string()));
                    continue;
                }
                let m = sc.w.tok_balance(&h.tok_of(cls));
                sc.w.warp(1);
                let t = match b.e.request_exit(&mut sc.w, &h, cls, m) {
                    Ok(t) => t,
                    Err(f) => {
                        report.push((cls, x, format!("request refused {:?}", f.code)));
                        continue;
                    }
                };
                match b.e.exit_cycle(&mut sc.w, &t) {
                    Ok(paid) => {
                        done += 1;
                        report.push((cls, x, format!("m {m} paid {paid}")));
                        sc.expect(&format!("class {cls}: round trip of {x} atoms returns {paid} <= {x}"), paid <= x && sc.w.wallet_usdc(h.u) == w0 - x + paid, String::new());
                    }
                    Err(f) => {
                        report.push((cls, x, format!("exit refused {:?} / ticket open {}", f.code, b.e.ticket_state(&sc.w, &t.addr()).is_some())));
                        // the ticket was not launched (dust): cancel returns the escrow exactly
                        sc.w.warp(1);
                        let c = b.e.cancel_exit(&mut sc.w, &t);
                        if c.is_ok() {
                            sc.expect(&format!("class {cls}: dust ticket of {x} cancels back exactly"), sc.w.tok_balance(&h.tok_of(cls)) == m, String::new());
                        } else {
                            report.push((cls, x, format!("cancel refused {:?}", c.err().map(|f| f.code))));
                        }
                    }
                }
            }
        }
        println!("E4b: {report:#?}");
        sc.expect("9 of the 10 round trips complete; the 3-atom junior ticket is too small to launch and cancels back", done == 9, format!("{done}"));
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// Partial exits: (1) a holder exits a third of his shares and keeps the rest at an unchanged price; (2) the ticket owner completes
/// a ticket in two pieces (`maxShares`): each piece is paid exactly PV's payout for the burnt PV shares, the pieces add up to at most the
/// launch value and to within a few atoms of it.
#[test]
fn addon_earn_e4c_partial_exits_pro_rata() {
    run("addon-earn-e4c-partial-exits-pro-rata", file!(), Expect::Pass, NEEDS, |sc| {
        let b = gain_bed(sc);
        let e = &b.e;
        let tok0 = e.total_tokens(&sc.w);
        let sam_sh = sc.w.tok_balance(&b.sam.s_tok);
        let third = sam_sh / 3;
        sc.expect_eq("sam holds 99_999_000 senior shares", sam_sh, 99_999_000);
        let s0 = e.snap(&sc.w);
        sc.expect_eq("synced claim 103e6 after the gain", s0.cfg.senior_claim, 103_000_000);

        // ---- (1) a third of the position: v = floor(33_333_000 * 103e6 / 100e6) = 34_332_990 ; q = floor(v * 300e6 / 330e6) = 31_211_809
        sc.w.warp(1);
        let t1 = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, third).unwrap();
        let paid1 = e.exit_cycle(&mut sc.w, &t1);
        let paid1 = sc.expect_ok("exit cycle of a third", paid1).unwrap_or(0);
        let v1 = third as u128 * 103_000_000 / 100_000_000;
        let q1 = v1 * 300_000_000 / 330_000_000;
        let want1 = q1 * 330_000_000 / 300_000_000;
        sc.expect_eq("a third pays exactly floor(q * cap / T) with q = floor(floor(s*C/S) * T / cap)", paid1 as u128, want1);
        sc.expect("paid <= the pro-rata value of a third (rounding against the exiter)", paid1 as u128 <= v1 && v1 - paid1 as u128 <= 1, format!("{paid1} vs {v1}"));
        sc.expect_eq("sam still holds the other two thirds", sc.w.tok_balance(&b.sam.s_tok), sam_sh - third);
        let s1 = e.snap(&sc.w);
        sc.expect("the senior price per share did not fall because a third left", price_not_lower(s1.senior_value(), s1.s_total(), s0.senior_value(), s0.s_total()), format!("{}/{} -> {}/{}", s0.senior_value(), s0.s_total(), s1.senior_value(), s1.s_total()));
        sc.expect("the junior price per share did not fall either", price_not_lower(s1.junior_value(), s1.j_total(), s0.junior_value(), s0.j_total()), String::new());
        sc.expect_eq("claim fell by the third's pro-rata part floor(p*C/S) = 34_332_990", s1.cfg.senior_claim, 103_000_000 - 34_332_990);

        // ---- (2) the owner completes the next third in two pieces
        sc.w.warp(1);
        let t2 = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, third).unwrap();
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_ok("launch", r);
        let s = e.snap(&sc.w);
        let (grp_v, grp_q) = (s.cfg.grp_s_val, s.cfg.grp_s_pv);
        // PV price is 1.1 still (cap 330e6 - 34e6 paid out / T likewise), the exact values come from the chain's launch
        sc.expect_eq("launch value is floor(p * min(NAV, C) / S)", grp_v as u128, third as u128 * s1.senior_value() as u128 / s1.s_total() as u128);
        e.to_unlock(&mut sc.w);
        let x = grp_q / 3;
        let w1 = sc.w.wallet_usdc(b.sam.u);
        let snap_pre = e.snap(&sc.w);
        let want_x = model::pv_pay(true, x as u128, snap_pre.pv_total as u128, snap_pre.cap as u128, snap_pre.rec_pending as u128, snap_pre.rec_exit_cap as u128) as u64;
        let r = e.complete(&mut sc.w, &t2, true, Some(x));
        sc.expect_ok("owner-signed partial of a third of the ticket's PV shares", r);
        let p1 = sc.w.wallet_usdc(b.sam.u) - w1;
        sc.expect_eq("the piece is paid exactly PV's payout min(live, snapshot share)", p1, want_x);
        let tk = e.ticket_state(&sc.w, &t2.addr());
        sc.expect("the ticket stays open with the remaining PV shares", tk.as_ref().map(|t| t.pv_shares) == Some(grp_q - x), format!("{tk:?}"));
        let snap_pre = e.snap(&sc.w);
        let want_rest = model::pv_pay(true, (grp_q - x) as u128, snap_pre.pv_total as u128, snap_pre.cap as u128, snap_pre.rec_pending as u128, snap_pre.rec_exit_cap as u128) as u64;
        let r = e.complete(&mut sc.w, &t2, true, None);
        sc.expect_ok("owner completes the rest", r);
        let p2 = sc.w.wallet_usdc(b.sam.u) - w1 - p1;
        sc.expect_eq("the rest is paid exactly PV's payout", p2, want_rest);
        sc.expect("the two pieces add up to at most the launch value and within 3 atoms of it", p1 + p2 <= grp_v && grp_v - (p1 + p2) <= 3, format!("{p1} + {p2} vs {grp_v}"));
        sc.expect_eq("ticket closed", e.ticket_state(&sc.w, &t2.addr()).is_none(), true);
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok0);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}

/// Two senior holders request in the same window: one group, one launch; their tickets split the group's PV shares pro rata
/// (`matNat`: `floor(s * rem / remSh)`, the last ticket takes the rest, so nothing is lost and nobody gets more than their share).
#[test]
fn addon_earn_e4d_group_pro_rata() {
    run("addon-earn-e4d-group-pro-rata", file!(), Expect::Pass, NEEDS, |sc| {
        let mut b = gain_bed(sc);
        let tok0 = b.e.total_tokens(&sc.w);
        let tom = b.e.holder(&mut sc.w, "tom", 1_000);
        let r = b.e.deposit_legacy(&mut sc.w, &tom, CLASS_SENIOR, 50_000_000, 0);
        sc.expect_ok("tom deposits 50 into the senior at the gain price", r);
        let e = &b.e;
        let (s_sam, s_tom) = (sc.w.tok_balance(&b.sam.s_tok), sc.w.tok_balance(&tom.s_tok));
        sc.w.warp(1);
        let ta = e.request_exit(&mut sc.w, &b.sam, CLASS_SENIOR, s_sam).unwrap();
        let tb = e.request_exit(&mut sc.w, &tom, CLASS_SENIOR, s_tom).unwrap();
        sc.w.warp(1);
        e.to_launch_window(&mut sc.w, 1);
        let r = e.launch(&mut sc.w);
        sc.expect_ok("one launch for both tickets", r);
        let s = e.snap(&sc.w);
        let (p, q, v) = (s.cfg.grp_s_sh, s.cfg.grp_s_pv, s.cfg.grp_s_val);
        sc.expect_eq("group shares = both escrows", p, s_sam + s_tom);
        sc.expect_eq("both tickets launched (launchedOpen)", s.cfg.launched_open, 2);
        e.to_unlock(&mut sc.w);
        let (wa0, wb0) = (sc.w.wallet_usdc(b.sam.u), sc.w.wallet_usdc(tom.u));
        // first completion: materialises its part floor(s * q / p), the second takes the rest
        let pre = e.snap(&sc.w);
        let pv_a = model::mat(s_sam as u128, p as u128, q as u128) as u64;
        let r = e.complete(&mut sc.w, &ta, false, None);
        sc.expect_ok("sam's ticket completes (stranger)", r);
        let mid = e.snap(&sc.w);
        let pay_a = sc.w.wallet_usdc(b.sam.u) - wa0;
        sc.expect_eq("sam paid exactly PV's payout for floor(s * q / p) PV shares", pay_a, model::pv_pay(true, pv_a as u128, pre.pv_total as u128, pre.cap as u128, pre.rec_pending as u128, pre.rec_exit_cap as u128) as u64);
        let pv_b = q - pv_a;
        // PV's cap for tom's part: floor(x * E / P) on the queue as PV left it after sam's burn; live = floor(x * cap / T). A stranger may pay only when
        // capLim <= live (`strangerMayPay`); integer rounding in the queue's reduction can leave capLim one atom above live, then the owner must sign.
        let (live, cap_lim) = (pv_b as u128 * mid.cap as u128 / mid.pv_total as u128, pv_b as u128 * mid.rec_exit_cap as u128 / mid.rec_pending as u128);
        sc.note(format!("tom's ticket: x {pv_b}, live {live}, capLim {cap_lim}"));
        let stranger = cap_lim <= live;
        if !stranger {
            let r = e.complete(&mut sc.w, &tb, false, None);
            sc.expect("OBSERVATION: a stranger cannot pay tom's ticket (capLim is 1 atom above live): the owner must sign", r.as_ref().err().map(|f| f.code.is_none() && f.text.contains("MissingRequiredSignature")) == Some(true), format!("{:?}", r.as_ref().err().map(|f| f.text.clone())));
        }
        let r = e.complete(&mut sc.w, &tb, !stranger, None);
        sc.expect_ok("tom's ticket completes (a stranger when capLim <= live, else the owner signs: strangerMayPay)", r);
        let pay_b = sc.w.wallet_usdc(tom.u) - wb0;
        sc.expect_eq("tom (the last ticket) takes the rest of the group's PV shares and is paid PV's payout for them", pay_b, model::pv_pay(true, pv_b as u128, mid.pv_total as u128, mid.cap as u128, mid.rec_pending as u128, mid.rec_exit_cap as u128) as u64);
        sc.expect("nothing lost, nobody over: total paid <= group launch value and within 4 atoms of it", pay_a + pay_b <= v && v - (pay_a + pay_b) <= 4, format!("{pay_a} + {pay_b} vs {v}"));
        sc.expect("each paid at most their exact pro-rata part of the group value", pay_a as u128 * p as u128 <= v as u128 * s_sam as u128 + p as u128 && pay_b as u128 * p as u128 <= v as u128 * s_tom as u128 + p as u128, String::new());
        let r = e.close_batch(&mut sc.w);
        sc.expect_ok("close", r);
        sc.expect_eq("every quote token is still where the books say", e.total_tokens(&sc.w), tok0 + 1_000_000_000);
        sc.expect("Core invariants clean at the end", sc.w.invariant_violations().is_empty(), format!("{:?}", sc.w.invariant_violations()));
    });
}
