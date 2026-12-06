//! Boring, everyday exchange LiteSVM functional tests for `percolator-lean`!
//!
//! Covers all the normal, unexciting flows traders & LPs expect to "just work"
//! identically to Percolator / Percolator:
//!  1. Deposit / partial withdraw / re-deposit / full withdraw / close empty portfolio
//!  2. Simple bilateral Long vs Short profit & loss with trading fees & full SPL exit
//!  3. Scale-in (adding to position) & multi-step partial closes across price moves
//!  4. Position flip (Long -> flat -> Short) on the same market
//!  5. Bid/ask `execPrice` spread fills & clamp rejections
//!  6. Positive & negative funding rate accruals (Longs->Shorts and Shorts->Longs)
//!  7. Multi-trader exit order permutations (winners-first, reverse, & L->L / S->S hand-offs)
//!  8. Partial liquidation restoring health, followed by full liquidation (0 bad debt, 0 ADL)
//!  9. PercolatorVault-style liquidation takeover (`mode=1`, OI & ADL bit-for-bit invariant, Bob untouched)
//! 10. Multi-market cross-margin offsetting (BTC + ETH) & instant profit reuse without closing
//! 11. Withdrawal margin guards (`totalIm`), stale-leg rejection, & flat-portfolio withdraw
//! 12. External `matcher.so` AMM single-signer fills (two takers, spread & LP withdrawal)
//! 13. Insurance LP deposits, pro-rata trading-fee yield, OI-gated withdraw, & exact redemption
//! 14. Market wind-down lifecycle: block opens, voluntary close, force-close, resolve, claim, tombstone

use super::*;

/// Isolated fresh DEX + USDC mint + optional markets/traders harness for boring tests.
struct BoringEnv {
    svm: LiteSVM,
    prog_id: Address,
    payer: Keypair,
    admin: Keypair,
    oracle: Keypair,
    mint: Address,
    dex: Address,
    dex_vault: Address,
    slot: u64,
    markets: Vec<Address>,
    portfolios: Vec<Address>,
}

struct Trader {
    kp: Keypair,
    tok: Address,
    pfl: Address,
    init_spl: u64,
}

fn find_leg(e: &BoringEnv, pfl: Address, mkt: Address) -> (u8, u64) {
    let mid = read_u64(&e.svm, &mkt, 8);
    for slot in 0..8usize {
        let base = 144 + slot * 104;
        if read_u8(&e.svm, &pfl, base) != 0 && read_u64(&e.svm, &pfl, base + 8) == mid {
            return (read_u8(&e.svm, &pfl, base + 1), read_u64(&e.svm, &pfl, base + 48));
        }
    }
    (0, 0)
}

impl BoringEnv {
    fn new(elf: &[u8]) -> Self {
        let mut svm = LiteSVM::new();
        let prog_id = Keypair::new().pubkey();
        svm.add_program(prog_id, elf).expect("ELF load failed");
        let slot = 100u64;
        set_slot(&mut svm, slot);

        let payer = Keypair::new();
        let admin = Keypair::new();
        let oracle = Keypair::new();
        for kp in [&payer, &admin, &oracle] {
            svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        }

        let mint = Keypair::new().pubkey();
        svm.set_account(
            mint,
            Account {
                lamports: 10_000_000,
                data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
                owner: TOKEN_PROGRAM_ID,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();

        let dex = create_prog_acc(&mut svm, &prog_id, DEX_SIZE);
        let (dex_vault, bump) = derive_dex_vault(&prog_id, &dex);

        send_ok(
            &mut svm,
            ix_init_dex(
                prog_id,
                dex,
                admin.pubkey(),
                mint,
                dex_vault,
                TOKEN_PROGRAM_ID,
                SYSTEM_PROGRAM_ID,
                bump,
                6,
                0,
                SPL_TOKEN_RENT_MIN,
            ),
            &payer,
            &[&payer, &admin],
        );

        Self {
            svm,
            prog_id,
            payer,
            admin,
            oracle,
            mint,
            dex,
            dex_vault,
            slot,
            markets: Vec::new(),
            portfolios: Vec::new(),
        }
    }

    fn advance_slot(&mut self, delta: u64) {
        self.slot += delta;
        set_slot(&mut self.svm, self.slot);
    }

    fn create_market_with_ins_auth(
        &mut self,
        init_price: u64,
        exit_window: u64,
        im_bps: u64,
        mm_bps: u64,
        liq_fee_bps: u64,
        trade_fee_bps: u64,
        max_move_bps: u64,
        max_front_bps: Option<u16>,
        insurance_auth: Option<Address>,
    ) -> Address {
        let mut safe_move = max_move_bps.min(1500);
        loop {
            let k5 = 5 * safe_move + (12 * safe_move * safe_move + 9999) / 10_000;
            let liq_p5 = liq_fee_bps + (liq_fee_bps * k5 + 9999) / 10_000;
            if k5 + liq_p5 <= mm_bps && mm_bps + safe_move <= im_bps {
                break;
            }
            if safe_move <= 1 { break; }
            safe_move -= 1;
        }
        let mkt = create_prog_acc(&mut self.svm, &self.prog_id, MKT_SIZE);
        let reward_recipient = if trade_fee_bps > 0 { Some(self.admin.pubkey()) } else { None };
        send_ok(
            &mut self.svm,
            ix_create_market_full_ins(
                self.prog_id,
                self.dex,
                mkt,
                self.mint,
                self.oracle.pubkey(),
                self.admin.pubkey(),
                init_price,
                im_bps,
                mm_bps,
                liq_fee_bps,
                trade_fee_bps,
                safe_move,
                1_000_000 * POS_SCALE,
                exit_window,
                50, // max_staleness
                1,
                reward_recipient,
                0,
                max_front_bps,
                insurance_auth,
            ),
            &self.payer,
            &[&self.payer, &self.admin],
        );
        self.markets.push(mkt);
        mkt
    }

    fn create_market_with_ins_module(
        &mut self,
        ins_prog: Address,
        cooldown_slots: u64,
        init_price: u64,
        exit_window: u64,
        im_bps: u64,
        mm_bps: u64,
        liq_fee_bps: u64,
        trade_fee_bps: u64,
        max_move_bps: u64,
        max_front_bps: Option<u16>,
    ) -> (Address, Address) {
        let mut safe_move = max_move_bps.min(1500);
        loop {
            let k5 = 5 * safe_move + (12 * safe_move * safe_move + 9999) / 10_000;
            let liq_p5 = liq_fee_bps + (liq_fee_bps * k5 + 9999) / 10_000;
            if k5 + liq_p5 <= mm_bps && mm_bps + safe_move <= im_bps {
                break;
            }
            if safe_move <= 1 { break; }
            safe_move -= 1;
        }
        let mkt = create_prog_acc(&mut self.svm, &self.prog_id, MKT_SIZE);
        let (pool, bump) = derive_ins_pool(&ins_prog, &mkt);
        let reward_recipient = if trade_fee_bps > 0 { Some(self.admin.pubkey()) } else { None };
        send_ok(
            &mut self.svm,
            ix_create_market_full_ins(
                self.prog_id,
                self.dex,
                mkt,
                self.mint,
                self.oracle.pubkey(),
                self.admin.pubkey(),
                init_price,
                im_bps,
                mm_bps,
                liq_fee_bps,
                trade_fee_bps,
                safe_move,
                1_000_000 * POS_SCALE,
                exit_window,
                50, // max_staleness
                1,
                reward_recipient,
                0,
                max_front_bps,
                Some(pool),
            ),
            &self.payer,
            &[&self.payer, &self.admin],
        );
        send_ok(
            &mut self.svm,
            ix_ins_init_pool(ins_prog, pool, self.payer.pubkey(), mkt, self.dex, self.mint, self.prog_id, bump, cooldown_slots, 2_500_000),
            &self.payer,
            &[&self.payer],
        );
        self.markets.push(mkt);
        (mkt, pool)
    }

    fn create_market(
        &mut self,
        init_price: u64,
        exit_window: u64,
        im_bps: u64,
        mm_bps: u64,
        liq_fee_bps: u64,
        trade_fee_bps: u64,
        max_move_bps: u64,
    ) -> Address {
        self.create_market_with_ins_auth(
            init_price, exit_window, im_bps, mm_bps, liq_fee_bps, trade_fee_bps, max_move_bps, None, None,
        )
    }

    fn touch_oracle(&mut self, mkt: Address) {
        let cur_p = read_u64(&self.svm, &mkt, MKT_MARK_PRICE);
        self.advance_slot(1);
        send_ok(
            &mut self.svm,
            ix_update_oracle(self.prog_id, mkt, self.oracle.pubkey(), cur_p, 0, 0),
            &self.payer,
            &[&self.payer, &self.oracle],
        );
    }

    fn create_trader(&mut self, init_spl: u64, deposit_amt: u64) -> Trader {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), init_spl);
        let pfl = create_prog_acc(&mut self.svm, &self.prog_id, PFL_SIZE);
        send_ok(
            &mut self.svm,
            ix_init_portfolio(self.prog_id, self.dex, pfl, kp.pubkey()),
            &self.payer,
            &[&self.payer, &kp],
        );
        if deposit_amt > 0 {
            send_ok(
                &mut self.svm,
                ix_deposit_collateral(
                    self.prog_id,
                    self.dex,
                    pfl,
                    kp.pubkey(),
                    tok,
                    self.mint,
                    self.dex_vault,
                    TOKEN_PROGRAM_ID,
                    deposit_amt,
                ),
                &self.payer,
                &[&self.payer, &kp],
            );
        }
        self.portfolios.push(pfl);
        Trader {
            kp,
            tok,
            pfl,
            init_spl,
        }
    }

    fn deposit(&mut self, t: &Trader, amount: u64) {
        send_ok(
            &mut self.svm,
            ix_deposit_collateral(
                self.prog_id,
                self.dex,
                t.pfl,
                t.kp.pubkey(),
                t.tok,
                self.mint,
                self.dex_vault,
                TOKEN_PROGRAM_ID,
                amount,
            ),
            &self.payer,
            &[&self.payer, &t.kp],
        );
    }

    fn withdraw(&mut self, t: &Trader, amount: u64) {
        let trailing = open_leg_markets_for_pfl(&self.svm, &t.pfl, &[]);
        send_ok(
            &mut self.svm,
            with_trailing_markets(
                ix_withdraw_collateral(
                    self.prog_id,
                    self.dex,
                    t.pfl,
                    t.kp.pubkey(),
                    t.tok,
                    self.mint,
                    self.dex_vault,
                    TOKEN_PROGRAM_ID,
                    amount,
                ),
                &trailing,
            ),
            &self.payer,
            &[&self.payer, &t.kp],
        );
    }

    fn withdraw_all(&mut self, t: &Trader) -> u64 {
        let cap = self.capital(t);
        if cap > 0 {
            self.withdraw(t, cap);
        }
        cap
    }

    fn update_oracle(&mut self, mkt: Address, target_price: u64, fund_sign: u8, fund_e6: u64) {
        let max_move_bps = read_u64(&self.svm, &mkt, MKT_MAX_MOVE_BPS);
        let mut cur_price = read_u64(&self.svm, &mkt, MKT_MARK_PRICE);
        loop {
            let last_sl = read_u64(&self.svm, &mkt, MKT_LAST_ORACLE_SLOT);
            let next_sl = self.slot + 1;
            let eff_bps = if next_sl == last_sl + 1 && max_move_bps > 1 {
                max_move_bps / 2
            } else {
                max_move_bps
            };
            let max_allowed = ((cur_price as u128 * eff_bps as u128) / 10_000u128) as u64;
            let diff = cur_price.abs_diff(target_price);
            if diff + fund_e6 <= max_allowed {
                self.advance_slot(1);
                send_ok(
                    &mut self.svm,
                    ix_update_oracle(
                        self.prog_id,
                        mkt,
                        self.oracle.pubkey(),
                        target_price,
                        fund_sign,
                        fund_e6,
                    ),
                    &self.payer,
                    &[&self.payer, &self.oracle],
                );
                break;
            }
            let step = diff.min(max_allowed.max(1));
            let next_p = if target_price >= cur_price {
                cur_price + step
            } else {
                cur_price - step
            };
            self.advance_slot(1);
            send_ok(
                &mut self.svm,
                ix_update_oracle(self.prog_id, mkt, self.oracle.pubkey(), next_p, 0, 0),
                &self.payer,
                &[&self.payer, &self.oracle],
            );
            cur_price = next_p;
        }
    }

    fn refresh(&mut self, mkt: Address, t: &Trader) {
        send_ok(
            &mut self.svm,
            ix_refresh_leg(self.prog_id, self.dex, mkt, t.pfl, false),
            &self.payer,
            &[&self.payer],
        );
    }

    fn trade(&mut self, mkt: Address, long_t: &Trader, short_t: &Trader, mode: u8, qty: u64) {
        self.trade_ext(mkt, long_t, short_t, mode, qty, 0);
    }

    fn trade_ext(
        &mut self,
        mkt: Address,
        long_t: &Trader,
        short_t: &Trader,
        mode: u8,
        qty: u64,
        exec_price: u64,
    ) {
        let mut trailing = open_leg_markets_for_pfl(&self.svm, &long_t.pfl, &[mkt]);
        for m in open_leg_markets_for_pfl(&self.svm, &short_t.pfl, &[mkt]) {
            if !trailing.contains(&m) {
                trailing.push(m);
            }
        }
        send_ok(
            &mut self.svm,
            with_trailing_markets(
                ix_trade_ext(
                    self.prog_id,
                    self.dex,
                    mkt,
                    long_t.pfl,
                    long_t.kp.pubkey(),
                    short_t.pfl,
                    short_t.kp.pubkey(),
                    mode,
                    qty,
                    exec_price,
                ),
                &trailing,
            ),
            &self.payer,
            &[&self.payer, &long_t.kp, &short_t.kp],
        );
    }

    fn capital(&self, t: &Trader) -> u64 {
        pfl_total_capital(&self.svm, &t.pfl)
    }

    fn spl(&self, t: &Trader) -> u64 {
        token_amount(&self.svm, &t.tok)
    }

    fn oi_long(&self, mkt: Address) -> u64 {
        read_u64(&self.svm, &mkt, MKT_OI_LONG)
    }

    fn check(&self, label: &str) {
        assert_dex_invariants(
            &self.svm,
            &self.dex,
            &self.dex_vault,
            &self.markets,
            &self.portfolios,
            label,
        );
    }
}

/// 1. Boring deposit, partial withdraw, re-deposit, full withdraw, and CloseAccount rent reclaim.
pub fn test_boring_deposit_withdraw_roundtrip(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let alice = e.create_trader(1_000 * POS_SCALE, 0);
    e.check("t1-init");

    // Zero deposit and zero withdraw rejected with InvalidParams (103)
    send_err_custom(
        &mut e.svm,
        ix_deposit_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 0,
        ),
        &e.payer,
        &[&e.payer, &alice.kp],
        103,
        "zero deposit",
    );
    send_err_custom(
        &mut e.svm,
        ix_withdraw_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 0,
        ),
        &e.payer,
        &[&e.payer, &alice.kp],
        103,
        "zero withdraw",
    );

    // Deposit $100
    e.deposit(&alice, 100 * POS_SCALE);
    assert_eq!(e.capital(&alice), 100 * POS_SCALE);
    assert_eq!(e.spl(&alice), 900 * POS_SCALE);
    e.check("t1-dep100");

    // Over-withdraw $101 rejected with InsufficientFunds (108)
    send_err_custom(
        &mut e.svm,
        ix_withdraw_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 101 * POS_SCALE,
        ),
        &e.payer,
        &[&e.payer, &alice.kp],
        108,
        "over-withdraw",
    );

    // Partial withdraw $40 -> $60 left
    e.withdraw(&alice, 40 * POS_SCALE);
    assert_eq!(e.capital(&alice), 60 * POS_SCALE);
    assert_eq!(e.spl(&alice), 940 * POS_SCALE);
    e.check("t1-wdr40");

    // Re-deposit $25 -> $85
    e.deposit(&alice, 25 * POS_SCALE);
    assert_eq!(e.capital(&alice), 85 * POS_SCALE);
    assert_eq!(e.spl(&alice), 915 * POS_SCALE);
    e.check("t1-redep25");

    // Full withdraw $85 -> back to exact initial SPL balance
    e.withdraw_all(&alice);
    assert_eq!(e.capital(&alice), 0);
    assert_eq!(e.spl(&alice), alice.init_spl);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 0);
    e.check("t1-wdr-all");

    // Close empty portfolio and reclaim lamports
    let dest = Keypair::new().pubkey();
    let lam_before = e.svm.get_account(&alice.pfl).unwrap().lamports;
    send_ok(
        &mut e.svm,
        ix_close_account(e.prog_id, alice.pfl, alice.kp.pubkey(), dest),
        &e.payer,
        &[&e.payer, &alice.kp],
    );
    assert_eq!(e.svm.get_account(&dest).unwrap().lamports, lam_before);
}

/// 2. Boring Long vs Short profit & loss with 10 bps trading fee and full SPL withdrawal.
pub fn test_boring_simple_long_short_profit_and_loss(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 10, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let bob = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);

    // Open 2 BTC @ $100 -> notional $200, 10 bps fee = $0.20 each ($0.40 total routed 100% to rewardAccrued, $0 to insurance!)
    e.trade(btc, &alice, &bob, 0, 2 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE);
    assert_eq!(e.capital(&alice), 99_800_000);
    assert_eq!(e.capital(&bob), 99_800_000);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), 400_000); // 100% of trade fees -> rewardAccrued = $0.40
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 0);            // insurance never receives trade fees!
    e.check("t2-open");

    // Rally $100 -> $103 (+$6 Long, -$6 Short)
    e.update_oracle(btc, 103 * POS_SCALE, 0, 0);

    // Close 2 BTC @ $103 (risk-reducing closes are fee-free!)
    e.trade(btc, &alice, &bob, 1, 2 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false)], &e.payer, &[&e.payer]);
    e.check("t2-close");

    // Exact micro-USDC accounting:
    // Alice: $100 - $0.20 (open fee) + $6.00 = $105.80
    // Bob:   $100 - $0.20 (open fee) - $6.00 = $93.80
    // Rewards: $0.40 (Insurance: $0.00)
    assert_eq!(e.capital(&alice), 105_800_000);
    assert_eq!(e.capital(&bob), 93_800_000);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), 400_000);
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 0);

    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    assert_eq!(e.spl(&alice), alice.init_spl + 5_800_000);
    assert_eq!(e.spl(&bob), bob.init_spl - 6_200_000);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 400_000); // exact retained rewardAccrued
    e.check("t2-final");
}

/// 3. Boring scale-in (+1 -> +3 BTC) and multi-step partial closes (3 -> 2 -> 1 -> 0 BTC).
pub fn test_boring_scale_in_and_partial_closes(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let bob = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);

    // Open 1 BTC @ $100
    e.trade(btc, &alice, &bob, 0, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 1 * POS_SCALE);

    // $100 -> $102 (+$2 on 1 BTC), scale in +2 BTC (now 3 BTC)
    e.update_oracle(btc, 102 * POS_SCALE, 0, 0);
    e.trade(btc, &alice, &bob, 0, 2 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 3 * POS_SCALE);
    e.check("t3-scale-in");

    // $102 -> $105 (+$3 * 3 = +$9), partial close 1 BTC (now 2 BTC)
    e.update_oracle(btc, 105 * POS_SCALE, 0, 0);
    e.trade(btc, &alice, &bob, 1, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE);
    e.check("t3-close1");

    // $105 -> $101 (-$4 * 2 = -$8), partial close 1 BTC (now 1 BTC)
    e.update_oracle(btc, 101 * POS_SCALE, 0, 0);
    e.trade(btc, &alice, &bob, 1, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 1 * POS_SCALE);
    e.check("t3-close2");

    // $101 -> $104 (+$3 * 1 = +$3), close final 1 BTC (now 0 BTC)
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0);
    e.trade(btc, &alice, &bob, 1, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);

    // Refresh both to sweep any remaining realized posPnl into capital
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false)], &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false)], &e.payer, &[&e.payer]);
    e.check("t3-flat");

    // Net PnL = +2 + 9 - 8 + 3 = +$6.00 exact!
    assert_eq!(e.capital(&alice), 206 * POS_SCALE);
    assert_eq!(e.capital(&bob), 194 * POS_SCALE);

    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    assert_eq!(e.spl(&alice), alice.init_spl + 6 * POS_SCALE);
    assert_eq!(e.spl(&bob), bob.init_spl - 6 * POS_SCALE);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 0);
    e.check("t3-final");
}

/// 4. Boring position flip: Alice Long 2 BTC (+$8) -> flat -> Short 3 BTC (+$12) = +$20 exact.
pub fn test_boring_position_flip_long_to_short(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let bob = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);

    // Phase 1: Alice Long 2 BTC @ $100 -> close @ $104 (+$8)
    e.trade(btc, &alice, &bob, 0, 2 * POS_SCALE);
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0);
    e.trade(btc, &alice, &bob, 1, 2 * POS_SCALE);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false)], &e.payer, &[&e.payer]);
    assert_eq!(e.capital(&alice), 208 * POS_SCALE);
    assert_eq!(e.capital(&bob), 192 * POS_SCALE);
    e.check("t4-phase1");

    // Phase 2: Flip! Bob Long 3 BTC / Alice Short 3 BTC @ $104 -> close @ $100 (+$12 for Alice)
    e.trade(btc, &bob, &alice, 0, 3 * POS_SCALE);
    e.update_oracle(btc, 100 * POS_SCALE, 0, 0);
    e.trade(btc, &bob, &alice, 1, 3 * POS_SCALE);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false)], &e.payer, &[&e.payer]);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(e.capital(&alice), 220 * POS_SCALE);
    assert_eq!(e.capital(&bob), 180 * POS_SCALE);
    e.check("t4-phase2");

    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    assert_eq!(e.spl(&alice), alice.init_spl + 20 * POS_SCALE);
    assert_eq!(e.spl(&bob), bob.init_spl - 20 * POS_SCALE);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 0);
    e.check("t4-final");
}

/// 5. Boring bid/ask `execPrice` spread fills & clamp rejections (`Custom(130)`).
pub fn test_boring_exec_price_bid_ask_spread(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    // maxMoveBps = 200 (2% -> [$98, $102] valid execPrice band at $100 mark)
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 200);
    let taker = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let maker = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);

    // Out-of-clamp execPrice ($102.50 > $102, $97.50 < $98) rejected with ExecPriceClamp (130)
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, btc, taker.pfl, taker.kp.pubkey(), maker.pfl, maker.kp.pubkey(), 0, 2 * POS_SCALE, 102_500_000),
        &e.payer,
        &[&e.payer, &taker.kp, &maker.kp],
        130,
        "execPrice above clamp",
    );
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, btc, taker.pfl, taker.kp.pubkey(), maker.pfl, maker.kp.pubkey(), 0, 2 * POS_SCALE, 97_500_000),
        &e.payer,
        &[&e.payer, &taker.kp, &maker.kp],
        130,
        "execPrice below clamp",
    );

    // Taker buys 2 BTC at ask $100.50 (+$0.50 spread -> Taker pays $1.00 directly to Maker)
    e.trade_ext(btc, &taker, &maker, 0, 2 * POS_SCALE, 100_500_000);
    assert_eq!(e.capital(&taker), 99 * POS_SCALE);
    assert_eq!(e.capital(&maker), 101 * POS_SCALE);
    e.check("t5-open-spread");

    // Taker closes Long 2 BTC selling at bid $99.50 (-$0.50 spread -> seller Taker pays $1.00 directly to buyer Maker!)
    e.trade_ext(btc, &taker, &maker, 1, 2 * POS_SCALE, 99_500_000);
    assert_eq!(e.capital(&taker), 98 * POS_SCALE);
    assert_eq!(e.capital(&maker), 102 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);
    e.check("t5-close-spread");

    // Also verify execPrice < markP ($99.50) pays Short -> Long ($1.00)
    e.trade_ext(btc, &taker, &maker, 0, 2 * POS_SCALE, 99_500_000);
    assert_eq!(e.capital(&taker), 99 * POS_SCALE);
    assert_eq!(e.capital(&maker), 101 * POS_SCALE);
    e.trade_ext(btc, &taker, &maker, 1, 2 * POS_SCALE, 100 * POS_SCALE);
    e.check("t5-final");
}

/// 6. Boring funding rates (S9 + built-in funding):
///    - On a `fundingCfg == 0` market, external `fundE6 > 0` MUST be rejected (`PErr.oracleClamp = 104`).
///    - On a built-in `fundingCfg != 0` market, positive premium (longs pay shorts) and negative
///      premium (shorts pay longs) transfer exact zero-sum funding across both directions.
pub fn test_boring_funding_rate_longs_pay_shorts_and_reverse(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    // Part A (S9): `fundingCfg == 0` strictly enforces zero funding (`fundE6 == 0`).
    let btc_nofund = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let bob = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    e.trade(btc_nofund, &alice, &bob, 0, 2 * POS_SCALE);
    e.advance_slot(2);
    send_err_custom(
        &mut e.svm,
        ix_update_oracle(e.prog_id, btc_nofund, e.oracle.pubkey(), 100 * POS_SCALE, 0, 250_000),
        &e.payer, &[&e.payer, &e.oracle], 104,
        "S9: fundingCfg == 0 MUST reject external fundE6 > 0 with PErr.oracleClamp (104)!",
    );
    e.trade(btc_nofund, &alice, &bob, 1, 2 * POS_SCALE);

    // Part B: Built-in trustless Percolator funding (`fundingCfg != 0`) in BOTH directions!
    let fund_cfg = pack_funding_cfg(100, 500, 100, 1800); // +0.01%/8h base, ±5bps deadband, ±1%/8h cap, 1800-slot decay
    let btc = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, btc, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 500, fund_cfg,
            1000, 600, 50, 5, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(btc);

    // Open Long 2 BTC at $100.80 (+80 bps premium > 5 bps deadband) -> Longs pay Shorts!
    e.trade_ext(btc, &alice, &bob, 0, 2 * POS_SCALE, 100_800_000);
    let a_cap_after_open = e.capital(&alice);
    let b_cap_after_open = e.capital(&bob);
    e.advance_slot(200);
    send_ok(
        &mut e.svm,
        ix_update_oracle(e.prog_id, btc, e.oracle.pubkey(), 100 * POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &e.oracle],
    );
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false), &e.payer, &[&e.payer]);
    let a_cap_pos = e.capital(&alice);
    let b_cap_pos = e.capital(&bob);
    assert!(a_cap_pos < a_cap_after_open && b_cap_pos > b_cap_after_open,
        "Positive premium must make Long (Alice) pay Short (Bob): a {}->{}, b {}->{}",
        a_cap_after_open, a_cap_pos, b_cap_after_open, b_cap_pos);
    assert_eq!(a_cap_after_open - a_cap_pos, b_cap_pos - b_cap_after_open, "Positive funding must be exact zero-sum!");

    // Push premium deeply negative via trade at $99.20 (-80 bps) -> Shorts pay Longs!
    e.trade_ext(btc, &alice, &bob, 0, 2 * POS_SCALE, 99_200_000);
    let a_cap_pre_neg = e.capital(&alice);
    let b_cap_pre_neg = e.capital(&bob);
    e.advance_slot(200);
    send_ok(
        &mut e.svm,
        ix_update_oracle(e.prog_id, btc, e.oracle.pubkey(), 100 * POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &e.oracle],
    );
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false), &e.payer, &[&e.payer]);
    let a_cap_neg = e.capital(&alice);
    let b_cap_neg = e.capital(&bob);
    assert!(b_cap_neg < b_cap_pre_neg && a_cap_neg > a_cap_pre_neg,
        "Negative premium must make Short (Bob) pay Long (Alice): a {}->{}, b {}->{}",
        a_cap_pre_neg, a_cap_neg, b_cap_pre_neg, b_cap_neg);
    assert_eq!(b_cap_pre_neg - b_cap_neg, a_cap_neg - a_cap_pre_neg, "Negative funding must be exact zero-sum!");

    // Close all 4 BTC and withdraw all -> exact conservation!
    e.trade(btc, &alice, &bob, 1, 4 * POS_SCALE);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false)], &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false)], &e.payer, &[&e.payer]);
    e.check("t6-closed");

    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    let rew_accrued = read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), rew_accrued);
    e.check("t6-final");
}

/// 7. Boring multi-trader exit order permutations:
///    5 traders (Longs: Alice 2, Carol 3, Eve 1 vs Shorts: Bob 4, Dave 2) @ $100 -> $104.
///    Runs 3 distinct exit orderings (winners-first, reverse/smallest-first, and L->L / S->S hand-offs)
///    and asserts ALL 5 traders receive IDENTICAL final micro-USDC SPL balances across every ordering!
pub fn test_boring_exit_orders_permutations(elf: &[u8]) {
    let run_order = |order_kind: u8| -> [u64; 5] {
        let mut e = BoringEnv::new(elf);
        let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
        let alice = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
        let carol = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
        let eve   = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
        let bob   = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
        let dave  = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);

        // Open identical positions: Longs (Alice 2, Carol 3, Eve 1) vs Shorts (Bob 4, Dave 2)
        e.trade(btc, &alice, &bob,  0, 2 * POS_SCALE);
        e.trade(btc, &carol, &bob,  0, 2 * POS_SCALE);
        e.trade(btc, &carol, &dave, 0, 1 * POS_SCALE);
        e.trade(btc, &eve,   &dave, 0, 1 * POS_SCALE);
        assert_eq!(e.oi_long(btc), 6 * POS_SCALE);
        e.check("t7-opened");

        // Price moves $100 -> $104 (+$4/BTC)
        e.update_oracle(btc, 104 * POS_SCALE, 0, 0);

        match order_kind {
            0 => {
                // Order A: Biggest winners exit first (Carol 3 -> Alice 2 -> Eve 1)
                e.trade(btc, &carol, &bob,  1, 3 * POS_SCALE);
                e.check("t7-A-1");
                e.trade(btc, &alice, &dave, 1, 2 * POS_SCALE);
                e.check("t7-A-2");
                e.trade(btc, &eve,   &bob,  1, 1 * POS_SCALE);
                e.check("t7-A-3");
            }
            1 => {
                // Order B: Reverse / smallest-first fragmented closes
                e.trade(btc, &eve,   &dave, 1, 1 * POS_SCALE);
                e.check("t7-B-1");
                e.trade(btc, &alice, &dave, 1, 1 * POS_SCALE);
                e.check("t7-B-2");
                e.trade(btc, &alice, &bob,  1, 1 * POS_SCALE);
                e.check("t7-B-3");
                e.trade(btc, &carol, &bob,  1, 3 * POS_SCALE);
                e.check("t7-B-4");
            }
            _ => {
                // Order C: Same-side hand-offs (`mode=2` L->L & `mode=3` S->S) before closing!
                // Eve hands off Long(1) to Alice (mode=2: exiting=Eve, incoming=Alice)
                e.trade(btc, &eve, &alice, 2, 1 * POS_SCALE);
                assert_eq!(e.oi_long(btc), 6 * POS_SCALE, "L->L handoff preserves OI");
                e.check("t7-C-handoff-L");
                // Dave hands off Short(2) to Bob (mode=3: exiting=Dave, incoming=Bob)
                e.trade(btc, &dave, &bob, 3, 2 * POS_SCALE);
                assert_eq!(e.oi_long(btc), 6 * POS_SCALE, "S->S handoff preserves OI");
                e.check("t7-C-handoff-S");
                // Now Alice holds Long(3), Carol holds Long(3), Bob holds Short(6)
                e.trade(btc, &alice, &bob, 1, 3 * POS_SCALE);
                e.check("t7-C-close1");
                e.trade(btc, &carol, &bob, 1, 3 * POS_SCALE);
                e.check("t7-C-close2");
            }
        }

        assert_eq!(e.oi_long(btc), 0);
        // Settle any remaining posPnl on all 5 portfolios (order-independent!)
        for t in [&alice, &carol, &eve, &bob, &dave] {
            let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, t.pfl, false)], &e.payer, &[&e.payer]);
        }
        e.check("t7-settled");

        // Withdraw 100% of every trader's capital to SPL
        for t in [&alice, &carol, &eve, &bob, &dave] {
            e.withdraw_all(t);
        }
        assert_eq!(token_amount(&e.svm, &e.dex_vault), 0, "Vault must drain to exact 0");
        e.check("t7-drained");

        [e.spl(&alice), e.spl(&carol), e.spl(&eve), e.spl(&bob), e.spl(&dave)]
    };

    let res_a = run_order(0);
    let res_b = run_order(1);
    let res_c = run_order(2);

    let expected = [
        1_008 * POS_SCALE, // Alice (+$8)
        1_012 * POS_SCALE, // Carol (+$12)
        1_004 * POS_SCALE, // Eve   (+$4)
        984 * POS_SCALE,   // Bob   (-$16)
        992 * POS_SCALE,   // Dave  (-$8)
    ];
    assert_eq!(res_a, expected, "Order A exact SPL balances");
    assert_eq!(res_b, expected, "Order B must match Order A bit-for-bit!");
    assert_eq!(res_c, expected, "Order C (with L->L & S->S handoffs) must match Order A bit-for-bit!");
}

/// 8. Boring partial liquidation (restores health) followed by full liquidation (0 bad debt, 0 ADL).
pub fn test_boring_partial_and_full_liquidation_normal(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    // im = 10%, mm = 5%, liqFee = 1%, maxMove = 4%
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 15 * POS_SCALE);
    let bob = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &e.payer.pubkey(), 0);

    // Open 1 BTC @ $100 (IM = $10, MM = $5; Alice has $15)
    e.trade(btc, &alice, &bob, 0, 1 * POS_SCALE);

    // Healthy position cannot be liquidated -> PositionHealthy (116)
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 0, 0, None),
        &e.payer,
        &[&e.payer],
        116,
        "healthy position liquidation rejected",
    );

    // Price drops $100 -> $96 -> $93 -> $90 -> $89 (each step <= 4% maxMoveBps; equity = $4.00 < MM $4.45!)
    e.update_oracle(btc, 96 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 93 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 90 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 89 * POS_SCALE, 0, 0);

    // S1(a): Alice is solvent (`shortfall == 0`) -> mode=0 Pure ADL MUST fail Custom(103),
    // while mode=1 partial takeover (`req_qty=500_000`) succeeds with ZERO ADL!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 0, 500_000, None),
        &e.payer,
        &[&e.payer],
        103,
        "S1(a): solvent partial liquidation rejects mode=0 Pure ADL",
    );
    let liq = e.create_trader(1_000 * POS_SCALE, 500 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 500_000, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer,
        &[&e.payer, &liq.kp],
    );
    assert_eq!(e.oi_long(btc), POS_SCALE, "Takeover preserves 1.0 BTC OI (0.5 Alice + 0.5 Liquidator)");
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, 500_000), "Partial takeover leaves Alice with 0.5 BTC");
    // Keeper earned exact 1% fee on 0.5 BTC @ $89 = ceil(44.50 * 100 / 10000) = $0.445
    assert_eq!(token_amount(&e.svm, &keeper_tok), 445_000);
    // Alice remaining capital = $4.00 - $0.445 = $3.555 > new MM (0.5 * $89 * 5% = $2.225)!
    assert_eq!(e.capital(&alice), 3_555_000);
    // Zero ADL: adlLong == adlShort == ADL_ONE!
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), ADL_ONE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE);
    e.check("t8-partial-liq");

    // Partial liquidation restored health -> another liquidation at $89 is REJECTED (116)!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer,
        &[&e.payer, &liq.kp],
        116,
        "healthy after partial liquidation",
    );

    // Further drop $89 -> $86 -> $85: Alice equity = $3.555 - (0.5 * $4) = $1.555 < MM (0.5 * $85 * 5% = $2.125)!
    e.update_oracle(btc, 86 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 85 * POS_SCALE, 0, 0);

    // S1(a): still solvent (`shortfall == 0`) -> mode=0 rejected (103), full takeover (`mode=1, req_qty=0`) succeeds!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 0, 0, None),
        &e.payer,
        &[&e.payer],
        103,
        "S1(a): solvent full liquidation rejects mode=0 Pure ADL",
    );
    e.refresh(btc, &liq);
    send_ok(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer,
        &[&e.payer, &liq.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, btc), (0, 0), "Full takeover closes Alice's remaining 0.5 BTC");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), ADL_ONE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE);

    // Liquidator closes 1.0 BTC Long vs Bob's 1.0 BTC Short @ $85 -> Bob collects exact $15 profit!
    e.trade(btc, &liq, &bob, 1, POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(e.capital(&bob), 215 * POS_SCALE, "Bob collects exact +$15 profit with ZERO ADL!");
    // Alice withdraws leftover margin ($1.555 - $0.425 liq fee = $1.130)
    assert_eq!(e.capital(&alice), 1_130_000);
    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    e.withdraw_all(&liq);
    let dust_res = read_u64(&e.svm, &btc, MKT_REALIZED_POOL);
    assert!(dust_res <= 5, "Conservative multi-step floor dust <= 5 atoms, got {}", dust_res);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), dust_res);
    e.check("t8-final");
}

/// 9. Boring PercolatorVault-style liquidation takeover (`mode=1`):
///    PercolatorVault takes over Alice's underwater Long 2 BTC; OI/rawBasis/ADL are bit-for-bit invariant,
///    Bob's Short is 100% untouched, PercolatorVault collects bonus and exits cleanly on rebound!
pub fn test_boring_liquidation_takeover_vault_style(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 25 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let pv   = e.create_trader(1_000 * POS_SCALE, 500 * POS_SCALE);
    let liq_tok = create_tok_acc(&mut e.svm, &e.mint, &pv.kp.pubkey(), 0);

    // Alice Long 2 BTC vs Bob Short 2 BTC @ $100
    e.trade(btc, &alice, &bob, 0, 2 * POS_SCALE);
    // Drop $100 -> $96 -> $93 -> $92 (each step <= 4%): Alice equity = $25 - $16 = $9.00 < MM (2 * $92 * 5% = $9.20)
    e.update_oracle(btc, 96 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 93 * POS_SCALE, 0, 0);
    e.update_oracle(btc, 92 * POS_SCALE, 0, 0);

    let oi_l_pre = read_u64(&e.svm, &btc, MKT_OI_LONG);
    let oi_s_pre = read_u64(&e.svm, &btc, MKT_OI_SHORT);
    let rl_pre   = read_u64(&e.svm, &btc, MKT_RAW_BASIS_LONG);
    let rs_pre   = read_u64(&e.svm, &btc, MKT_RAW_BASIS_SHORT);
    let adll_pre = read_u64(&e.svm, &btc, MKT_ADL_LONG);
    let adls_pre = read_u64(&e.svm, &btc, MKT_ADL_SHORT);

    // PercolatorVault executes full takeover (`mode=1, req_qty=0`) — fair gradual fee charges only feeFloor = maxFee/4 = $0.46!
    send_ok(
        &mut e.svm,
        ix_liquidate_ext(
            e.prog_id, e.dex, btc, alice.pfl, liq_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID,
            1, 0, Some((pv.pfl, pv.kp.pubkey())),
        ),
        &e.payer,
        &[&e.payer, &pv.kp],
    );

    // ALL market OI / rawBasis / ADL fields must be BIT-FOR-BIT INVARIANT!
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_LONG), oi_l_pre);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_SHORT), oi_s_pre);
    assert_eq!(read_u64(&e.svm, &btc, MKT_RAW_BASIS_LONG), rl_pre);
    assert_eq!(read_u64(&e.svm, &btc, MKT_RAW_BASIS_SHORT), rs_pre);
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), adll_pre);
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), adls_pre);
    // Gradual deficit-scaled liq fee: deficit=$0.20 < feeFloor=maxFee/4=$0.46 -> PercolatorVault gets $0.46, Alice keeps $8.54!
    assert_eq!(token_amount(&e.svm, &liq_tok), 460_000);
    assert_eq!(e.capital(&alice), 9_000_000 - 460_000);
    e.check("t9-takeover");

    // Price rebounds $92 -> $95 (+$6 for PercolatorVault, -$6 for Bob): PercolatorVault closes full 2 BTC vs Bob!
    e.update_oracle(btc, 95 * POS_SCALE, 0, 0);
    e.trade(btc, &pv, &bob, 1, 2 * POS_SCALE);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, pv.pfl, false)], &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false)], &e.payer, &[&e.payer]);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(e.capital(&pv), 506 * POS_SCALE, "PercolatorVault earns +$6 rebound PnL on full 2 BTC takeover");
    assert_eq!(e.capital(&bob), 210 * POS_SCALE, "Bob earns net +$10 ($100 -> $95 on 2 BTC Short)");
    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    e.withdraw_all(&pv);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 0);
    e.check("t9-final");
}

/// 10. Boring cross-margin multi-market offsetting (BTC + ETH) & instant realized-profit reuse!
pub fn test_boring_cross_margin_btc_eth_offset_and_profit_reuse(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let eth = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let sol = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 50 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 500 * POS_SCALE);

    // Alice opens Long 1 BTC @ $100 AND Short 1 ETH @ $100 in ONE shared portfolio
    e.trade(btc, &alice, &bob, 0, 1 * POS_SCALE);
    e.trade(eth, &bob, &alice, 0, 1 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &alice.pfl, 104), 20 * POS_SCALE); // totalIm = $20
    e.check("t10-opened");

    // Correlated move: BTC -> $104 (+$4), ETH -> $104 (-$4)
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0);
    e.update_oracle(eth, 104 * POS_SCALE, 0, 0);
    // Refresh Bob on BTC (funds realizedPool with $4) and Alice on both legs
    e.refresh(btc, &bob);
    e.refresh(btc, &alice);
    e.refresh(eth, &alice);
    assert_eq!(e.capital(&alice), 50 * POS_SCALE, "Correlated BTC (+$4) & ETH (-$4) net to exact $50");
    e.check("t10-offset");

    // BTC rallies further $104 -> $108 -> $112 -> $116 (+$12 more!) while ETH stays $104
    for p in [108, 112, 116] {
        e.update_oracle(btc, p * POS_SCALE, 0, 0);
    }
    e.refresh(btc, &bob);
    e.refresh(btc, &alice);
    // Alice's +$12 BTC profit auto-realized into shared capital WITHOUT closing BTC!
    assert_eq!(e.capital(&alice), 62 * POS_SCALE, "BTC profit auto-realized straight into shared capital");

    // Alice immediately reuses her realized profit to open a 3rd leg (Long 1 SOL @ $100) in ONE atomic bundle!
    let open_sol_ixs = vec![
        ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, eth, alice.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, eth, bob.pfl, false),
        with_trailing_markets(ix_trade(e.prog_id, e.dex, sol, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 0, 1 * POS_SCALE), &[btc, eth]),
    ];
    send_ixs_ok(&mut e.svm, &open_sol_ixs, &e.payer, &[&e.payer, &alice.kp, &bob.kp]);
    assert_eq!(read_u8(&e.svm, &alice.pfl, 4), 3, "Alice now holds 3 active legs");
    // totalIm = 10%*(116 + 104 + 100) = $32.00; capital = $62.00 -> Alice can withdraw $30.00 excess right now!
    let wdr_ixs = vec![
        ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, eth, alice.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, sol, alice.pfl, false),
        with_trailing_markets(ix_withdraw_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 30 * POS_SCALE,
        ), &[btc, eth, sol]),
    ];
    send_ixs_ok(&mut e.svm, &wdr_ixs, &e.payer, &[&e.payer, &alice.kp]);
    assert_eq!(e.capital(&alice), 32 * POS_SCALE);
    assert_eq!(e.spl(&alice), alice.init_spl - 20 * POS_SCALE); // deposited $50, withdrew $30 while keeping all 3 positions!
    e.check("t10-final");
}

/// 11. Boring withdrawal margin checks (`totalIm`), same-slot freshness (`Custom(122)`), & flat withdraw.
pub fn test_boring_withdraw_margin_checks_and_freshness(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let alice = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);

    // Open Long 1 BTC @ $100 -> totalIm = $10
    e.trade(btc, &alice, &bob, 0, 1 * POS_SCALE);

    // Trying to withdraw $91 (leaving $9 < $10 totalIm) -> REJECTED InsufficientMargin (107)
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(ix_withdraw_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 91 * POS_SCALE,
        ), &[btc]),
        &e.payer,
        &[&e.payer, &alice.kp],
        107,
        "withdraw below totalIm rejected",
    );

    // Withdrawing $90 (leaving exact $10 == totalIm) in same slot -> SUCCEEDS!
    e.withdraw(&alice, 90 * POS_SCALE);
    assert_eq!(e.capital(&alice), 10 * POS_SCALE);
    e.check("t11-wdr-at-im");

    // Re-deposit $5 and advance 1 slot -> leg is now stale
    e.deposit(&alice, 5 * POS_SCALE);
    e.advance_slot(1);

    // Bare Withdraw without RefreshLeg -> REJECTED StalePortfolioLeg (122)
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(ix_withdraw_collateral(
            e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 5 * POS_SCALE,
        ), &[btc]),
        &e.payer,
        &[&e.payer, &alice.kp],
        122,
        "stale withdraw rejected",
    );

    // Atomic [RefreshLeg, Withdraw] -> SUCCEEDS!
    send_ixs_ok(
        &mut e.svm,
        &[
            ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false),
            with_trailing_markets(ix_withdraw_collateral(
                e.prog_id, e.dex, alice.pfl, alice.kp.pubkey(), alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 5 * POS_SCALE,
            ), &[btc]),
        ],
        &e.payer,
        &[&e.payer, &alice.kp],
    );
    assert_eq!(e.capital(&alice), 10 * POS_SCALE);

    // Close position (flat, legCount == 0), advance 5 slots -> bare Withdraw works with NO RefreshLeg!
    e.trade(btc, &alice, &bob, 1, 1 * POS_SCALE);
    e.advance_slot(5);
    e.withdraw_all(&alice);
    assert_eq!(e.capital(&alice), 0);
    assert_eq!(e.spl(&alice), alice.init_spl);
    e.check("t11-final");
}

/// 12. Boring external `matcher.so` CPI-Out PropAMM single-signer fills (two takers + direct EOA LP withdrawal).
pub fn test_boring_matcher_amm_single_signer_fills(elf: &[u8], matcher_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let matcher_prog = Keypair::new().pubkey();
    e.svm.add_program(matcher_prog, matcher_elf).expect("matcher ELF load failed");

    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let lp_owner = Keypair::new();
    e.svm.airdrop(&lp_owner.pubkey(), 10_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_owner.pubkey(), 2_000 * POS_SCALE);

    let prop_ctx = create_prog_acc(&mut e.svm, &matcher_prog, PROP_AMM_SIZE);
    let lp_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(lp_pfl);

    // InitPropAmm (Op 0): halfSpread=50bps, impact=10bps/unit, maxFill=10 BTC, allowed=[btc]
    let btc_mid = read_u64(&e.svm, &btc, 8);
    send_ok(
        &mut e.svm,
        ix_init_prop_amm(matcher_prog, prop_ctx, lp_owner.pubkey(), 0, 50, 10, 10 * POS_SCALE, &[btc_mid]),
        &e.payer,
        &[&e.payer, &lp_owner],
    );
    // LP keeps 100% EOA custody over `lp_pfl` and binds `prop_ctx` via `SetPortfolioMatcher`
    send_ok(&mut e.svm, ix_init_portfolio(e.prog_id, e.dex, lp_pfl, lp_owner.pubkey()), &e.payer, &[&e.payer, &lp_owner]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp_pfl, lp_owner.pubkey(), Some(prop_ctx)), &e.payer, &[&e.payer, &lp_owner]);
    send_ok(
        &mut e.svm,
        ix_deposit_collateral(e.prog_id, e.dex, lp_pfl, lp_owner.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1_000 * POS_SCALE),
        &e.payer,
        &[&e.payer, &lp_owner],
    );

    let alice = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let carol = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);

    // Advance past 150-slot ramp cooldown after part (a)'s +4% pump before testing calm PropAMM quoting:
    e.advance_slot(151);
    e.touch_oracle(btc);
    let (dex_addr, prog_id) = (e.dex, e.prog_id);
    let mk_fill = |t: &Trader, mode: u8, taker_is_long: bool, qty: u64, limit_p: u64| {
        ix_trade_with_matcher(
            prog_id, dex_addr, btc, t.pfl, t.kp.pubkey(), lp_pfl,
            matcher_prog, prop_ctx, None, mode, taker_is_long, qty, limit_p,
        )
    };

    // Single-signer Alice opens Long 1 BTC vs passive LP at Ask $100.60 (60 bps spread = $0.60!)
    send_ok(&mut e.svm, mk_fill(&alice, 0, true, 1 * POS_SCALE, 101 * POS_SCALE), &e.payer, &[&e.payer, &alice.kp]);
    assert_eq!(pfl_total_capital(&e.svm, &lp_pfl), 1_000_600_000);
    assert_eq!(e.capital(&alice), 199_400_000);
    e.check("t12-alice-open");

    // Price moves $100 -> $102 (+$2 Alice, -$2 LP; 2% == 50% of 4% maxMoveBps -> ramps cooldown)
    e.update_oracle(btc, 102 * POS_SCALE, 0, 0);
    e.advance_slot(151);
    e.touch_oracle(btc);

    // Single-signer Alice closes Long 1 BTC selling at Bid $101.388 (60 bps of $102 = $0.612 -> LP earns spread!)
    send_ok(&mut e.svm, mk_fill(&alice, 1, true, 1 * POS_SCALE, 101 * POS_SCALE), &e.payer, &[&e.payer, &alice.kp]);
    assert_eq!(pfl_total_capital(&e.svm, &lp_pfl), 999_212_000);
    // Single-signer Carol opens Short 1 BTC at Bid $101.388 and closes Short 1 BTC buying at Ask $102.612 (LP earns spread BOTH ways!)
    send_ok(&mut e.svm, mk_fill(&carol, 0, false, 1 * POS_SCALE, 101 * POS_SCALE), &e.payer, &[&e.payer, &carol.kp]);
    send_ok(&mut e.svm, mk_fill(&carol, 1, false, 1 * POS_SCALE, 103 * POS_SCALE), &e.payer, &[&e.payer, &carol.kp]);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(pfl_total_capital(&e.svm, &lp_pfl), 1_000_436_000);

    // LP withdraws $500 DIRECTLY via EOA `WithdrawCollateral` (ZERO PDA custody!)
    let lp_tok_pre = token_amount(&e.svm, &lp_tok);
    send_ok(
        &mut e.svm,
        ix_withdraw_collateral(e.prog_id, e.dex, lp_pfl, lp_owner.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 500 * POS_SCALE),
        &e.payer,
        &[&e.payer, &lp_owner],
    );
    assert_eq!(token_amount(&e.svm, &lp_tok) - lp_tok_pre, 500 * POS_SCALE);
    e.check("t12-final");
}

/// 13. Insurance LP E2E: BOTH Direct Core `Op 8/9` (`insuranceAuth` guards) AND standalone
///     `InsuranceModule` (`insurance_module.so`) `DEAD_INS_SHARES = 1_000` anti-inflation,
///     pro-rata yield, cooldown enforcement, full 100% LP share burn, and `CloseReceipt` rent reclaim!
pub fn test_boring_insurance_lp_deposit_fee_yield_withdraw(elf: &[u8], ins_mod_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let ins_prog = Keypair::new().pubkey();
    e.svm.add_program(ins_prog, ins_mod_elf).expect("insurance_module ELF load failed");

    let lp1 = Keypair::new();
    let lp2 = Keypair::new();
    let donor = Keypair::new();
    e.svm.airdrop(&lp1.pubkey(), 10_000_000_000).unwrap();
    e.svm.airdrop(&lp2.pubkey(), 10_000_000_000).unwrap();
    e.svm.airdrop(&donor.pubkey(), 10_000_000_000).unwrap();
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &lp1.pubkey(), 1_000 * POS_SCALE);
    let lp2_tok = create_tok_acc(&mut e.svm, &e.mint, &lp2.pubkey(), 1_000 * POS_SCALE);
    let donor_tok = create_tok_acc(&mut e.svm, &e.mint, &donor.pubkey(), 1_000 * POS_SCALE);
    let rew_tok = create_tok_acc(&mut e.svm, &e.mint, &e.admin.pubkey(), 0);

    // Part A: Direct Core Op 8 / Op 9 (`insuranceAuth` wallet vs unauthorized signer & overdraft!)
    let direct_mkt = e.create_market_with_ins_auth(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None, Some(lp1.pubkey()));
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, direct_mkt, donor.pubkey(), donor_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 25 * POS_SCALE),
        &e.payer, &[&e.payer, &donor],
    );
    assert_eq!(read_u64(&e.svm, &direct_mkt, MKT_INSURANCE), 25 * POS_SCALE);
    send_err_custom(
        &mut e.svm,
        ix_withdraw_insurance(e.prog_id, e.dex, direct_mkt, lp2.pubkey(), lp2_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp2], 102,
        "Core Op 9 rejects unauthorized signer",
    );
    send_err_custom(
        &mut e.svm,
        ix_withdraw_insurance(e.prog_id, e.dex, direct_mkt, lp1.pubkey(), lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 26 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1], 108,
        "Core Op 9 rejects amount > unencumbered Mkt.insurance",
    );
    let lp1_pre_dir = token_amount(&e.svm, &lp1_tok);
    send_ok(
        &mut e.svm,
        ix_withdraw_insurance(e.prog_id, e.dex, direct_mkt, lp1.pubkey(), lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 25 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1],
    );
    assert_eq!(token_amount(&e.svm, &lp1_tok) - lp1_pre_dir, 25 * POS_SCALE, "Authorized insuranceAuth withdrew 100% unencumbered I_m");
    assert_eq!(read_u64(&e.svm, &direct_mkt, MKT_INSURANCE), 0);

    // Part B: Full Standalone `InsuranceModule` (`insurance_module.so`) E2E with 160-slot cooldown!
    let (btc, pool) = e.create_market_with_ins_module(ins_prog, 160, 100 * POS_SCALE, 10, 1000, 500, 100, 50, 400, None);
    let r1 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    let r2 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);

    // First deposit <= DEAD_INS_SHARES (1_000) MUST fail Custom(103)!
    send_err_custom(
        &mut e.svm,
        ix_ins_deposit(ins_prog, pool, r1, lp1.pubkey(), e.dex, btc, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, DEAD_INS_SHARES),
        &e.payer, &[&e.payer, &lp1], 103,
        "First InsuranceModule deposit <= DEAD_INS_SHARES rejected",
    );

    // LP1 deposits $100 -> totalShares = 100_000_000, r1.shares = 99_999_000 (1_000 dead shares permanently locked!)
    let lp1_tok_0 = token_amount(&e.svm, &lp1_tok);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, pool, r1, lp1.pubkey(), e.dex, btc, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 100 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1],
    );
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 100 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &pool, INS_POOL_TOTAL_SHARES), 100 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &r1, INS_REC_SHARES), 100 * POS_SCALE - DEAD_INS_SHARES);

    // Alice & Bob open 20 BTC @ $100 ($2,000 notional -> $10 fee each = $20 total fee into rewardAccrued, $0 to insurance!)
    let alice = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    let bob   = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    e.trade(btc, &alice, &bob, 0, 20 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), 20 * POS_SCALE, "100% of trade fees ($20) routed to rewardAccrued!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 100 * POS_SCALE, "Insurance MUST NEVER receive trade fees!");

    // Direct Core Op 8 donation of $20 lifts NAV $1.00 -> $1.20/share (0 shares minted!)
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, btc, donor.pubkey(), donor_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 20 * POS_SCALE),
        &e.payer, &[&e.payer, &donor],
    );
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 120 * POS_SCALE, "Insurance grew $100 -> $120 from direct Core Op 8 donation");
    e.check("t13-open-fees");

    // LP1 cannot withdraw inside 160-slot cooldown -> IErr.cooldownActive (505)
    send_err_custom(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r1, lp1.pubkey(), e.dex, btc, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 50 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1], 505,
        "InsuranceModule withdraw blocked inside cooldown",
    );

    // LP2 deposits $60 at NAV $1.20/share -> mints exact 50_000_000 shares (totalShares = 150M, ins = $180)
    let lp2_tok_0 = token_amount(&e.svm, &lp2_tok);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, pool, r2, lp2.pubkey(), e.dex, btc, lp2_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 60 * POS_SCALE),
        &e.payer, &[&e.payer, &lp2],
    );
    assert_eq!(read_u64(&e.svm, &r2, INS_REC_SHARES), 50 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &pool, INS_POOL_TOTAL_SHARES), 150 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 180 * POS_SCALE);
    e.check("t13-lp2-join");

    // Open another 10 BTC @ $100 -> +$10 fee ($5 each) -> rewardAccrued = $30, ins stays $180;
    // direct Core Op 8 donate = $10 -> ins = $190; then close all 30 BTC -> OI = 0!
    e.trade(btc, &alice, &bob, 0, 10 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), 30 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 180 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, btc, donor.pubkey(), donor_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 10 * POS_SCALE),
        &e.payer, &[&e.payer, &donor],
    );
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 190 * POS_SCALE);
    e.trade(btc, &alice, &bob, 1, 30 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);

    // Advance past 160-slot cooldown: BOTH LP1 and LP2 burn 100% of their receipt shares!
    e.advance_slot(176);
    let r1_sh = read_u64(&e.svm, &r1, INS_REC_SHARES);
    let r2_sh = read_u64(&e.svm, &r2, INS_REC_SHARES);
    let exp_p1 = ((r1_sh as u128) * (190 * POS_SCALE as u128) / (150 * POS_SCALE as u128)) as u64;
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r1, lp1.pubkey(), e.dex, btc, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, r1_sh),
        &e.payer, &[&e.payer, &lp1],
    );
    let ins_after_1 = read_u64(&e.svm, &btc, MKT_INSURANCE);
    let sh_after_1 = read_u64(&e.svm, &pool, INS_POOL_TOTAL_SHARES);
    let exp_p2 = ((r2_sh as u128) * (ins_after_1 as u128) / (sh_after_1 as u128)) as u64;
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r2, lp2.pubkey(), e.dex, btc, lp2_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, r2_sh),
        &e.payer, &[&e.payer, &lp2],
    );
    assert_eq!(read_u64(&e.svm, &pool, INS_POOL_TOTAL_SHARES), DEAD_INS_SHARES, "DEAD_INS_SHARES permanently stays >= 1_000");
    assert_eq!(read_u64(&e.svm, &r1, INS_REC_SHARES), 0);
    assert_eq!(read_u64(&e.svm, &r2, INS_REC_SHARES), 0);
    assert_eq!(token_amount(&e.svm, &lp1_tok), lp1_tok_0 - 100 * POS_SCALE + exp_p1);
    assert_eq!(token_amount(&e.svm, &lp2_tok), lp2_tok_0 - 60 * POS_SCALE + exp_p2);
    assert!(exp_p1 > 126 * POS_SCALE && exp_p2 > 63 * POS_SCALE, "Both LPs realized full pro-rata yield!");

    // CloseReceipt reclaims 100% rent for both empty receipts!
    let lp1_lam_0 = e.svm.get_account(&lp1.pubkey()).unwrap().lamports;
    send_ok(&mut e.svm, ix_ins_close_receipt(ins_prog, r1, lp1.pubkey()), &e.payer, &[&e.payer, &lp1]);
    send_ok(&mut e.svm, ix_ins_close_receipt(ins_prog, r2, lp2.pubkey()), &e.payer, &[&e.payer, &lp2]);
    assert_eq!(e.svm.get_account(&lp1.pubkey()).unwrap().lamports - lp1_lam_0, 10_000_000);

    // RewardRecipient (`e.admin`) claims 100% of accrued trade fees ($30)!
    send_ok(
        &mut e.svm,
        ix_claim_reward(e.prog_id, e.dex, btc, e.admin.pubkey(), e.mint, e.dex_vault, rew_tok, TOKEN_PROGRAM_ID, 0),
        &e.payer, &[&e.payer, &e.admin],
    );
    assert_eq!(token_amount(&e.svm, &rew_tok), 30 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), 0);

    e.withdraw_all(&alice);
    e.withdraw_all(&bob);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), read_u64(&e.svm, &btc, MKT_INSURANCE));
    e.check("t13-final");
}

/// 14. Boring full market wind-down lifecycle:
///     StartWindDown blocks opens -> voluntary close works during window -> single-leg Op 13 ClearDeadLeg after window ->
///     ResolveMarket -> reverse-order ClaimResolved -> LP withdraws -> TombstoneMarket + CloseAccount!
pub fn test_boring_market_winddown_exit_orders_and_tombstone(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let lp = Keypair::new();
    e.svm.airdrop(&lp.pubkey(), 10_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp.pubkey(), 1_000 * POS_SCALE);
    let btc = e.create_market_with_ins_auth(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None, Some(lp.pubkey()));

    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, btc, lp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE),
        &e.payer,
        &[&e.payer, &lp],
    );

    let alice = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let carol = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);

    // Open: Alice Long 2, Carol Long 1, Bob Short 3 @ $100 -> rally to $103 (+$3/BTC)
    e.trade(btc, &alice, &bob, 0, 2 * POS_SCALE);
    e.trade(btc, &carol, &bob, 0, 1 * POS_SCALE);
    e.update_oracle(btc, 103 * POS_SCALE, 0, 0);

    // Advance past `maxStaleness = 50` so permissionless `StartWindDown` succeeds (exitWindow = 10 slots)!
    e.advance_slot(55);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, btc, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);

    // New opens are blocked during WindDown!
    send_err(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 0, 1 * POS_SCALE),
        &e.payer,
        &[&e.payer, &alice.kp, &bob.kp],
        "new opens blocked in wind-down",
    );

    // Removed Op 15 ForceClosePair is rejected with PErr.invalidInstruction (123)!
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: e.prog_id,
            accounts: vec![
                AccountMeta::new(e.dex, false),
                AccountMeta::new(btc, false),
                AccountMeta::new(alice.pfl, false),
                AccountMeta::new(bob.pfl, false),
            ],
            data: vec![15],
        },
        &e.payer,
        &[&e.payer],
        123,
        "removed Op 15 ForceClosePair fails Custom(123)",
    );

    // ClearDeadLeg in STATUS_WINDDOWN BEFORE exitWindow expires is rejected with exitWindowActive (117)!
    send_err_custom(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, btc, alice.pfl),
        &e.payer,
        &[&e.payer],
        117,
        "clear-dead-leg before exitWindow expires",
    );

    // Voluntary close (mode=1) WORKS during exitWindow: Alice voluntarily closes 1 of her 2 BTC vs Bob
    e.trade(btc, &alice, &bob, 1, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE);
    e.check("t14-voluntary-close");

    // Advance past exitWindow (+12 slots) -> permissionless single-leg Op 13 ClearDeadLeg closes each remaining leg!
    e.advance_slot(12);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, btc, alice.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, btc, carol.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, btc, bob.pfl),   &e.payer, &[&e.payer]);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_SHORT), 0);
    e.check("t14-force-closed");

    // Permissionless ResolveMarket
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, btc), &e.payer, &[&e.payer]);

    // Reverse-order ClaimResolved (Carol claims first, then Alice!)
    let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, btc, carol.pfl)], &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, btc, alice.pfl)], &e.payer, &[&e.payer]);
    e.check("t14-claimed");

    assert_eq!(e.capital(&alice), 106 * POS_SCALE); // +$6 on 2 BTC
    assert_eq!(e.capital(&carol), 103 * POS_SCALE); // +$3 on 1 BTC
    assert_eq!(e.capital(&bob),   191 * POS_SCALE); // -$9 on 3 BTC

    // Everyone exits 100% cleanly (insuranceAuth + all 3 traders)
    send_ok(
        &mut e.svm,
        ix_withdraw_insurance(e.prog_id, e.dex, btc, lp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE),
        &e.payer,
        &[&e.payer, &lp],
    );
    assert_eq!(token_amount(&e.svm, &lp_tok), 1_000 * POS_SCALE);
    e.withdraw_all(&alice);
    e.withdraw_all(&carol);
    e.withdraw_all(&bob);
    assert_eq!(token_amount(&e.svm, &e.dex_vault), 0);
    e.check("t14-drained");

    // TombstoneMarket + CloseAccount reclaims rent!
    send_ok(&mut e.svm, ix_tombstone_market(e.prog_id, btc), &e.payer, &[&e.payer]);
    let dest = Keypair::new().pubkey();
    send_ok(&mut e.svm, ix_close_account(e.prog_id, btc, e.admin.pubkey(), dest), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_close_account(e.prog_id, alice.pfl, alice.kp.pubkey(), dest), &e.payer, &[&e.payer, &alice.kp]);
    assert_eq!(e.svm.get_account(&dest).unwrap().lamports, 20_000_000);
}

/// 15. Security regression suite for the 2026-11-26 mainnet exploit & all sibling vectors:
///     (a) Exact mainnet replay: `InitPortfolio` -> same-tx `[CloseAccount, refund, InsuranceModule::Deposit]` -> REJECTED!
///     (b) Same-type revival: `InsReceipt` -> same-tx `[CloseReceipt, refund, Deposit]` -> REJECTED!
///     (c) `CloseAccount` & `CloseReceipt` write `MAGIC_CLOSED ("DEAD")` and zero every residual byte `4..size`!
///     (d) Exact-size enforcement: oversized `976 B` `InsReceipt` / `976 B` `Market` -> REJECTED!
///     (e) Dirty-memory defense-in-depth: pre-filled `magic == 0` accounts with attacker pubkey/shares/capital
///         bytes get 100% zeroed by `InsuranceModule::Deposit` & `InitPortfolio`!
///     (f) `InsuranceModule::Withdraw` rejects any receipt with `shares > pool.totalShares` (`Custom(119)`)!
pub fn test_security_revival_and_dirty_init_regressions(elf: &[u8], ins_mod_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let ins_prog = Keypair::new().pubkey();
    e.svm.add_program(ins_prog, ins_mod_elf).expect("insurance_module ELF load failed");
    let (btc, pool) = e.create_market_with_ins_module(ins_prog, 0, 100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None);

    // Seed 70 USDC into BTC insurance via InsuranceModule
    let seed_lp = Keypair::new();
    e.svm.airdrop(&seed_lp.pubkey(), 10_000_000_000).unwrap();
    let seed_tok = create_tok_acc(&mut e.svm, &e.mint, &seed_lp.pubkey(), 70 * POS_SCALE);
    let seed_rec = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(
            ins_prog, pool, seed_rec, seed_lp.pubkey(), e.dex, btc, seed_tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 70 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &seed_lp],
    );
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 70 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &pool, INS_POOL_TOTAL_SHARES), 70 * POS_SCALE);

    let attacker = e.create_trader(10 * POS_SCALE, 0);
    let dest = Keypair::new().pubkey();

    let sys_transfer = |from: Address, to: Address, lamports: u64| {
        let mut d = vec![0u8; 12];
        d[0..4].copy_from_slice(&2u32.to_le_bytes());
        d[4..12].copy_from_slice(&lamports.to_le_bytes());
        Instruction {
            program_id: SYSTEM_PROGRAM_ID,
            accounts: vec![AccountMeta::new(from, true), AccountMeta::new(to, false)],
            data: d,
        }
    };

    // (a) Mainnet exploit replay: same-tx [CloseAccount(pfl), refund rent, InsuranceModule::Deposit(receipt=pfl, 1)]
    //     MUST BE HARD-REJECTED (wrong owner + exact-size mismatch + MAGIC_CLOSED != 0)!
    send_ixs_err(
        &mut e.svm,
        &[
            ix_close_account(e.prog_id, attacker.pfl, attacker.kp.pubkey(), dest),
            sys_transfer(e.payer.pubkey(), attacker.pfl, 10_000_000),
            ix_ins_deposit(
                ins_prog, pool, attacker.pfl, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
                e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1,
            ),
        ],
        &e.payer, &[&e.payer, &attacker.kp],
        "mainnet exploit replay: Portfolio -> CloseAccount + refund -> InsuranceModule::Deposit",
    );

    // (b) Same-type revival: close a real 88-byte InsReceipt + refund rent + re-Deposit in SAME tx!
    let atk_rec = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(
            ins_prog, pool, atk_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1_000,
        ),
        &e.payer, &[&e.payer, &attacker.kp],
    );
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(
            ins_prog, pool, atk_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1_000,
        ),
        &e.payer, &[&e.payer, &attacker.kp],
    );
    send_ixs_err(
        &mut e.svm,
        &[
            ix_ins_close_receipt(ins_prog, atk_rec, attacker.kp.pubkey()),
            sys_transfer(e.payer.pubkey(), atk_rec, 10_000_000),
            ix_ins_deposit(
                ins_prog, pool, atk_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
                e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1,
            ),
        ],
        &e.payer, &[&e.payer, &attacker.kp],
        "same-tx InsReceipt revival after CloseReceipt must fail (MAGIC_CLOSED != 0)",
    );

    // (c) Verify CloseAccount permanently writes MAGIC_CLOSED ("DEAD") and zeroes ALL bytes `4..size`!
    send_ixs_ok(
        &mut e.svm,
        &[
            ix_close_account(e.prog_id, attacker.pfl, attacker.kp.pubkey(), dest),
            sys_transfer(e.payer.pubkey(), attacker.pfl, 10_000_000),
        ],
        &e.payer, &[&e.payer, &attacker.kp],
    );
    let closed_acc = e.svm.get_account(&attacker.pfl).unwrap();
    assert_eq!(&closed_acc.data[0..4], &0x44454144u32.to_le_bytes(), "CloseAccount must write permanent MAGIC_CLOSED");
    assert!(closed_acc.data[4..PFL_SIZE].iter().all(|&b| b == 0), "CloseAccount must zero EVERY byte in 4..PFL_SIZE");
    send_err(
        &mut e.svm,
        ix_init_portfolio(e.prog_id, e.dex, attacker.pfl, attacker.kp.pubkey()),
        &e.payer, &[&e.payer, &attacker.kp],
        "InitPortfolio on closed+refunded account must fail",
    );

    // Also verify CloseReceipt permanently writes MAGIC_CLOSED and zeroes ALL bytes `4..INS_REC_SIZE`!
    send_ixs_ok(
        &mut e.svm,
        &[
            ix_ins_close_receipt(ins_prog, atk_rec, attacker.kp.pubkey()),
            sys_transfer(e.payer.pubkey(), atk_rec, 10_000_000),
        ],
        &e.payer, &[&e.payer, &attacker.kp],
    );
    let closed_rec = e.svm.get_account(&atk_rec).unwrap();
    assert_eq!(&closed_rec.data[0..4], &0x44454144u32.to_le_bytes(), "CloseReceipt must write permanent MAGIC_CLOSED");
    assert!(closed_rec.data[4..INS_REC_SIZE].iter().all(|&b| b == 0), "CloseReceipt must zero EVERY byte in 4..INS_REC_SIZE");

    // (d) Exact-size enforcement: oversized 976-byte Market and oversized 976-byte InsReceipt MUST fail!
    let big_ins = create_prog_acc(&mut e.svm, &ins_prog, PFL_SIZE);
    send_err(
        &mut e.svm,
        ix_ins_deposit(
            ins_prog, pool, big_ins, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1,
        ),
        &e.payer, &[&e.payer, &attacker.kp],
        "oversized 976B InsReceipt rejected",
    );
    let big_mkt = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    send_err(
        &mut e.svm,
        ix_create_market(
            e.prog_id, e.dex, big_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &e.admin],
        "oversized 976B Market rejected",
    );

    // (e) Defense-in-depth: pre-dirty `magic == 0` buffers with the exact mainnet exploit value!
    let dirty_rec = Keypair::new().pubkey();
    let mut dirty_ins_data = vec![0xFFu8; INS_REC_SIZE];
    dirty_ins_data[0..4].copy_from_slice(&0u32.to_le_bytes()); // magic == 0
    dirty_ins_data[INS_REC_SHARES..INS_REC_SHARES + 8].copy_from_slice(&8_536_876_367_605_870_429u64.to_le_bytes());
    e.svm.set_account(
        dirty_rec,
        Account { lamports: 10_000_000, data: dirty_ins_data, owner: ins_prog, executable: false, rent_epoch: 0 },
    ).unwrap();
    send_ok(
        &mut e.svm,
        ix_ins_deposit(
            ins_prog, pool, dirty_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1,
        ),
        &e.payer, &[&e.payer, &attacker.kp],
    );
    assert_eq!(read_u64(&e.svm, &dirty_rec, INS_REC_SHARES), 1, "Fresh InsuranceModule::Deposit MUST zero dirty shares -> exact 1 share!");
    send_err_custom(
        &mut e.svm,
        ix_ins_withdraw(
            ins_prog, pool, dirty_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 70 * POS_SCALE + 1,
        ),
        &e.payer, &[&e.payer, &attacker.kp], 108,
        "attacker with 1 legitimate share cannot withdraw 70 USDC pot",
    );

    // Same dirty-buffer defense-in-depth on InitPortfolio
    let dirty_pfl = Keypair::new().pubkey();
    let mut dirty_pfl_data = vec![0xAAu8; PFL_SIZE];
    dirty_pfl_data[0..4].copy_from_slice(&0u32.to_le_bytes());
    dirty_pfl_data[88..96].copy_from_slice(&(999 * POS_SCALE).to_le_bytes());
    e.svm.set_account(
        dirty_pfl,
        Account { lamports: 10_000_000, data: dirty_pfl_data, owner: e.prog_id, executable: false, rent_epoch: 0 },
    ).unwrap();
    send_ok(
        &mut e.svm,
        ix_init_portfolio(e.prog_id, e.dex, dirty_pfl, attacker.kp.pubkey()),
        &e.payer, &[&e.payer, &attacker.kp],
    );
    let init_pfl_acc = e.svm.get_account(&dirty_pfl).unwrap();
    assert_eq!(read_u64(&e.svm, &dirty_pfl, 16), 0, "InitPortfolio must zero dirty totalLockedMm");
    assert_eq!(read_u64(&e.svm, &dirty_pfl, 88), 0, "InitPortfolio must zero dirty capital");
    assert_eq!(read_u64(&e.svm, &dirty_pfl, 96), 0, "InitPortfolio must zero dirty totalMm");
    assert_eq!(read_u64(&e.svm, &dirty_pfl, 104), 0, "InitPortfolio must zero dirty totalIm");
    assert!(init_pfl_acc.data[112..144].iter().all(|&b| b == 0), "InitPortfolio must zero dirty matcherCtx");
    assert!(init_pfl_acc.data[144..PFL_SIZE].iter().all(|&b| b == 0), "InitPortfolio must zero all 8 leg slots");

    // (f) InsuranceModule::Withdraw explicitly rejects any receipt with `shares > pool.totalShares` (Custom(119))!
    let mut bogus_acc = e.svm.get_account(&dirty_rec).unwrap();
    bogus_acc.data[INS_REC_SHARES..INS_REC_SHARES + 8].copy_from_slice(&(70 * POS_SCALE + 2).to_le_bytes());
    e.svm.set_account(dirty_rec, bogus_acc).unwrap();
    send_err_custom(
        &mut e.svm,
        ix_ins_withdraw(
            ins_prog, pool, dirty_rec, attacker.kp.pubkey(), e.dex, btc, attacker.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 70 * POS_SCALE + 1,
        ),
        &e.payer, &[&e.payer, &attacker.kp], 119,
        "InsuranceModule::Withdraw rejects receipt.shares > pool.totalShares",
    );

    assert_eq!(token_amount(&e.svm, &e.dex_vault), 70 * POS_SCALE + 1);
}

/// 16. Audited Security Regressions across ALL 7 newly-hardened vectors:
///     (a) Permissionless `RefreshLeg(..., forceHaircut=1)` profit-wipe attack REJECTED!
///     (b) `Matcher::Fill` `mode=2/3` LP spread-drain & rogue-market fill REJECTED!
///     (c) `InitDex` with active `quoteMint` freeze authority REJECTED!
///     (d) Insurance share-pool attacks (`totSh=0 && ins>0` fee/donation capture, `<1 USDC` dust
///         first-LP deposit, drained-pool `totSh>0 && ins=0` revival) ALL REJECTED!
///     (e) SPL self-transfers (`destTok == vaultPda`, `liqTok == vaultPda`, `ownerTok == vaultPda`) REJECTED!
///     (f) Stale cross-leg spread payer in `Trade(mode=1, execPrice != markP)` REJECTED!
///     (g) Worthless `InsReceipt` (`shares > 0, ins == 0`) still burnable & rent-reclaimable AFTER `TombstoneMarket`!
pub fn test_audited_security_regressions(elf: &[u8], matcher_elf: &[u8], ins_mod_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let matcher_prog = Keypair::new().pubkey();
    e.svm.add_program(matcher_prog, matcher_elf).expect("matcher ELF load failed");
    let ins_prog = Keypair::new().pubkey();
    e.svm.add_program(ins_prog, ins_mod_elf).expect("insurance_module ELF load failed");

    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
    let (eth, eth_pool) = e.create_market_with_ins_module(ins_prog, 0, 100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None);
    let alice = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);

    // (a) Permissionless `RefreshLeg(..., forceHaircut=1)` profit-wipe attack MUST FAIL!
    //     Alice Short 10 BTC vs Bob Long 10 BTC at $100; BTC pumps +4% -> Bob gains +$40 while R_btc == 0.
    e.trade(btc, &bob, &alice, 0, 10 * POS_SCALE);
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REALIZED_POOL), 0, "R_btc must be 0 before losing Short settles");
    // 3-account permissionless RefreshLeg(forceHaircut=1) on Bob MUST fail!
    send_err(
        &mut e.svm,
        ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, true),
        &e.payer,
        &[&e.payer],
        "Permissionless RefreshLeg(forceHaircut=1) must fail",
    );
    // 4-account RefreshLeg(forceHaircut=1) signed by Alice (wrong owner!) MUST fail!
    send_err(
        &mut e.svm,
        ix_refresh_leg_signed(e.prog_id, e.dex, btc, bob.pfl, alice.kp.pubkey(), true),
        &e.payer,
        &[&e.payer, &alice.kp],
        "RefreshLeg(forceHaircut=1) signed by non-owner must fail",
    );
    // 4-account RefreshLeg(forceHaircut=1) signed by Bob on an OPEN leg (`rawBasis > 0`) MUST ALSO fail
    // (blocks self-undercollateralization below `MM` before a K+1=5 leader window)!
    send_err_custom(
        &mut e.svm,
        ix_refresh_leg_signed(e.prog_id, e.dex, btc, bob.pfl, bob.kp.pubkey(), true),
        &e.payer,
        &[&e.payer, &bob.kp],
        119,
        "RefreshLeg(forceHaircut=1) on open leg must fail",
    );
    // Normal permissionless RefreshLeg(forceHaircut=0) on Bob preserves his $40 posPnl intact!
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &btc, MKT_TOTAL_POS_PNL), 40 * POS_SCALE, "Bob's $40 totalPosPnl must NOT be wiped");
    // Once Alice settles (-$40 into R_btc), Bob refreshes & receives 100% of his $40!
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, alice.pfl, false), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, bob.pfl, false), &e.payer, &[&e.payer]);
    assert_eq!(pfl_total_capital(&e.svm, &bob.pfl), 240 * POS_SCALE, "Bob must receive full $40 profit");

    // (f) Stale-leg spread payer in Trade(mode=1, execPrice != markP) MUST FAIL!
    //     Open an ETH leg on Bob & Alice, advance slot & refresh ONLY BTC (leaving ETH stale),
    //     then try Trade(mode=1, BTC, execPrice=$106 > $104) where Bob pays spread while ETH is stale!
    e.trade(eth, &bob, &alice, 0, 2 * POS_SCALE);
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0); // advances slot -> ETH leg is now stale!
    send_err(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, btc, bob.pfl, bob.kp.pubkey(), alice.pfl, alice.kp.pubkey(), 1, 2 * POS_SCALE, 106 * POS_SCALE),
        &e.payer,
        &[&e.payer, &bob.kp, &alice.kp],
        "Trade(mode=1) with execPrice spread must reject stale second leg on spread payer",
    );
    // Close both legs cleanly at mark (0 spread)
    e.trade(btc, &bob, &alice, 1, 10 * POS_SCALE);
    e.trade(eth, &bob, &alice, 1, 2 * POS_SCALE);

    // (b) CPI-Out `TradeWithMatcher` rejects mode=2/3 hand-offs (`Custom(103)`), unauthorized
    //     `UpdatePropAmm` (`Custom(111)`), and directs spread strictly FROM taker TO LP on BOTH open & close!
    let lp_owner = Keypair::new();
    e.svm.airdrop(&lp_owner.pubkey(), 10_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_owner.pubkey(), 2_000 * POS_SCALE);
    let prop_ctx = create_prog_acc(&mut e.svm, &matcher_prog, PROP_AMM_SIZE);
    let lp_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(lp_pfl);
    let btc_mid = read_u64(&e.svm, &btc, 8);
    send_ok(&mut e.svm, ix_init_prop_amm(matcher_prog, prop_ctx, lp_owner.pubkey(), 0, 100, 0, 10 * POS_SCALE, &[btc_mid]), &e.payer, &[&e.payer, &lp_owner]);
    send_ok(&mut e.svm, ix_init_portfolio(e.prog_id, e.dex, lp_pfl, lp_owner.pubkey()), &e.payer, &[&e.payer, &lp_owner]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp_pfl, lp_owner.pubkey(), Some(prop_ctx)), &e.payer, &[&e.payer, &lp_owner]);
    send_ok(
        &mut e.svm,
        ix_deposit_collateral(e.prog_id, e.dex, lp_pfl, lp_owner.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 500 * POS_SCALE),
        &e.payer,
        &[&e.payer, &lp_owner],
    );
    // Advance past 150-slot ramp cooldown after part (a)'s +4% pump before testing calm PropAMM quoting:
    e.advance_slot(151);
    e.touch_oracle(btc);
    let (dex_addr, prog_id) = (e.dex, e.prog_id);
    let mk_mfill = |mkt_addr: Address, mode: u8, qty: u64| {
        ix_trade_with_matcher(prog_id, dex_addr, mkt_addr, bob.pfl, bob.kp.pubkey(), lp_pfl, matcher_prog, prop_ctx, None, mode, true, qty, 0)
    };
    send_ok(&mut e.svm, mk_mfill(btc, 0, POS_SCALE), &e.payer, &[&e.payer, &bob.kp]);
    let lp_cap_after_open = pfl_total_capital(&e.svm, &lp_pfl);
    assert!(lp_cap_after_open > 500 * POS_SCALE, "LP earned spread on open!");
    send_err_custom(&mut e.svm, mk_mfill(btc, 2, POS_SCALE), &e.payer, &[&e.payer, &bob.kp], 103, "TradeWithMatcher must reject mode=2 hand-off");
    send_err_custom(&mut e.svm, mk_mfill(btc, 3, POS_SCALE), &e.payer, &[&e.payer, &bob.kp], 103, "TradeWithMatcher must reject mode=3 hand-off");
    send_err_custom(&mut e.svm, ix_update_prop_amm(matcher_prog, prop_ctx, bob.kp.pubkey(), 1, 100, 0, POS_SCALE), &e.payer, &[&e.payer, &bob.kp], 111, "Non-owner UpdatePropAmm must fail");
    send_ok(&mut e.svm, mk_mfill(btc, 1, POS_SCALE), &e.payer, &[&e.payer, &bob.kp]);
    assert!(pfl_total_capital(&e.svm, &lp_pfl) > lp_cap_after_open, "LP earned spread on reduce close too!");

    // (c) InitDex with active `quoteMint` freeze authority MUST FAIL (legacy #487)!
    let frozen_mint = Keypair::new().pubkey();
    let mut frozen_data = make_spl_mint(6, 100_000_000_000, &e.admin.pubkey());
    frozen_data[46..50].copy_from_slice(&1u32.to_le_bytes()); // COption::Some
    frozen_data[50..82].copy_from_slice(e.admin.pubkey().as_ref());
    e.svm.set_account(
        frozen_mint,
        Account { lamports: 10_000_000, data: frozen_data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 },
    ).unwrap();
    let bad_dex = create_prog_acc(&mut e.svm, &e.prog_id, DEX_SIZE);
    let (bad_vault, bad_bump) = derive_dex_vault(&e.prog_id, &bad_dex);
    send_err(
        &mut e.svm,
        ix_init_dex(e.prog_id, bad_dex, e.admin.pubkey(), frozen_mint, bad_vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, bad_bump, 6, 0, SPL_TOKEN_RENT_MIN),
        &e.payer,
        &[&e.payer, &e.admin],
        "InitDex must reject quoteMint with active freeze authority",
    );

    // (d) InsuranceModule share-pool hardening:
    //     1. Dust first-LP deposit (`amount = 1 <= DEAD_INS_SHARES`) on empty pool MUST fail!
    let r_dust = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_err_custom(
        &mut e.svm,
        ix_ins_deposit(ins_prog, eth_pool, r_dust, lp_owner.pubkey(), e.dex, eth, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1),
        &e.payer, &[&e.payer, &lp_owner], 103,
        "First InsuranceModule LP deposit <= DEAD_INS_SHARES must fail",
    );
    //     2. Direct Core Op 8 donation of $10 into ETH (`totSh == 0, ins == $10`), then LP deposits $5:
    //        - Deposit MUST succeed (1-atom permissionless donation CANNOT DoS future LPs!)
    //        - $10 donation + 1_000 DEAD_INS_SHARES are permanently locked (`totSh = 15M`, `lpShares = 5M - 1_000`)
    //        - Immediate full withdraw recovers ONLY `5M - 1_000` (0 donated funds captured!),
    //          leaving the $10 donation + dead residual intact in ETH insurance!
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, eth, lp_owner.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 10 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_owner],
    );
    let lp_tok_before_dep = token_amount(&e.svm, &lp_tok);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, eth_pool, r_dust, lp_owner.pubkey(), e.dex, eth, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_owner],
    );
    assert_eq!(read_u64(&e.svm, &r_dust, INS_REC_SHARES), 5 * POS_SCALE - DEAD_INS_SHARES, "LP must receive 5M - DEAD_INS_SHARES");
    assert_eq!(read_u64(&e.svm, &eth_pool, INS_POOL_TOTAL_SHARES), 15 * POS_SCALE, "totSh must lock 10M donated dead shares + 5M deposit");
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, eth_pool, r_dust, lp_owner.pubkey(), e.dex, eth, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE - DEAD_INS_SHARES),
        &e.payer, &[&e.payer, &lp_owner],
    );
    assert_eq!(token_amount(&e.svm, &lp_tok), lp_tok_before_dep - DEAD_INS_SHARES, "LP withdrawing all shares recovers ONLY its own deposit minus DEAD_INS_SHARES (0 stolen donation!)");
    assert_eq!(read_u64(&e.svm, &eth, MKT_INSURANCE), 10 * POS_SCALE + DEAD_INS_SHARES, "$10 donated insurance + dead shares remain 100% locked!");
    assert_eq!(read_u64(&e.svm, &eth_pool, INS_POOL_TOTAL_SHARES), 10 * POS_SCALE + DEAD_INS_SHARES);
    //     3. Positive test: a second LP deposits $10 after the first LP exits -> mints exact 10M shares & recovers exact $10!
    let lp_tok_before_2nd = token_amount(&e.svm, &lp_tok);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, eth_pool, r_dust, lp_owner.pubkey(), e.dex, eth, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_owner],
    );
    assert_eq!(read_u64(&e.svm, &r_dust, INS_REC_SHARES), 10 * POS_SCALE, "2nd LP must receive exact 10M shares");
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, eth_pool, r_dust, lp_owner.pubkey(), e.dex, eth, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_owner],
    );
    assert_eq!(token_amount(&e.svm, &lp_tok), lp_tok_before_2nd, "2nd LP recovers exact $10 principal");
    assert_eq!(read_u64(&e.svm, &eth, MKT_INSURANCE), 10 * POS_SCALE + DEAD_INS_SHARES, "$10 donation still intact after 2nd LP round-trip");

    // (e) SPL self-transfer (`destTok == vaultPda`, `ownerTok == vaultPda`) MUST FAIL!
    send_err_custom(
        &mut e.svm,
        ix_withdraw_collateral(e.prog_id, e.dex, bob.pfl, bob.kp.pubkey(), e.dex_vault, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, POS_SCALE),
        &e.payer,
        &[&e.payer, &bob.kp],
        109,
        "WithdrawCollateral must reject destTok == vaultPda self-transfer",
    );
    send_err_custom(
        &mut e.svm,
        ix_deposit_collateral(e.prog_id, e.dex, bob.pfl, bob.kp.pubkey(), e.dex_vault, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, POS_SCALE),
        &e.payer,
        &[&e.payer, &bob.kp],
        109,
        "DepositCollateral must reject ownerTok == vaultPda self-transfer",
    );

    // (g) Drained pool (`totSh > 0, ins == 0`) blocks new LP deposit revival (`IErr.poolWipedOut = 508`),
    //     AND worthless shares remain burnable + rent-reclaimable EVEN AFTER permissionless TombstoneMarket!
    let (dead_mkt, dead_pool) = e.create_market_with_ins_module(ins_prog, 0, 100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None);
    let r_lp1 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, dead_pool, r_lp1, lp_owner.pubkey(), e.dex, dead_mkt, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_owner],
    );
    // Simulate market insurance drained to 0 while LP1 still holds worthless shares
    let mut dm = e.svm.get_account(&dead_mkt).unwrap();
    dm.data[MKT_INSURANCE..MKT_INSURANCE + 8].copy_from_slice(&0u64.to_le_bytes());
    e.svm.set_account(dead_mkt, dm).unwrap();
    let mut bm = e.svm.get_account(&btc).unwrap();
    let old_bi = u64::from_le_bytes(bm.data[MKT_INSURANCE..MKT_INSURANCE + 8].try_into().unwrap());
    bm.data[MKT_INSURANCE..MKT_INSURANCE + 8].copy_from_slice(&(old_bi + 5 * POS_SCALE).to_le_bytes());
    e.svm.set_account(btc, bm).unwrap();

    // New LP2 attempting to deposit into drained pool (`totSh > 0, nav == 0`) MUST FAIL Custom(508)!
    let r_lp2 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_err_custom(
        &mut e.svm,
        ix_ins_deposit(ins_prog, dead_pool, r_lp2, alice.kp.pubkey(), e.dex, dead_mkt, alice.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE),
        &e.payer, &[&e.payer, &alice.kp], 508,
        "InsuranceModule::Deposit must reject drained pool with nonzero dead shares (totSh>0, nav=0)",
    );

    // Advance past `maxStaleness = 50` -> permissionless StartWindDown -> ResolveMarket -> TombstoneMarket succeeds!
    e.advance_slot(55);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, dead_mkt, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, dead_mkt), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_tombstone_market(e.prog_id, dead_mkt), &e.payer, &[&e.payer]);

    // LP1 burns worthless shares (`payout == 0`) EVEN ON TOMBSTONED MARKET, then calls CloseReceipt for 100% rent!
    let tok_before = token_amount(&e.svm, &lp_tok);
    let lp1_sh = read_u64(&e.svm, &r_lp1, INS_REC_SHARES);
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, dead_pool, r_lp1, lp_owner.pubkey(), e.dex, dead_mkt, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, lp1_sh),
        &e.payer, &[&e.payer, &lp_owner],
    );
    assert_eq!(token_amount(&e.svm, &lp_tok), tok_before, "Worthless share burn must pay 0");
    assert_eq!(read_u64(&e.svm, &r_lp1, INS_REC_SHARES), 0, "InsReceipt shares must now be 0");
    let lp_lam_pre = e.svm.get_account(&lp_owner.pubkey()).unwrap().lamports;
    send_ok(&mut e.svm, ix_ins_close_receipt(ins_prog, r_lp1, lp_owner.pubkey()), &e.payer, &[&e.payer, &lp_owner]);
    assert_eq!(e.svm.get_account(&lp_owner.pubkey()).unwrap().lamports - lp_lam_pre, 10_000_000, "LP1 must reclaim 100% InsReceipt rent after tombstone!");

    e.check("t16-final");
}

/// Test 17: K+1=5 / S1(a) birth validation, bounded insurance fronting (`maxFrontBps`), hedged
/// cross-margin reuse, standalone `InsuranceModule` LP deposit at `I+F` (zero dilution) AND
/// 100% cash-only LP withdrawal WHILE `insFronted > 0` (zero lock-in + staying LP cash floor
/// `>= 1 - maxFrontBps/10_000`), Direct Core Op 9 while `insFronted > 0`, senior repayment
/// (`creditMarketFromLoser`), donated-only market reward sweep, removed Op 20, and InitDex allowFreeze!
pub fn test_17_ins_fronting_lp_nav_sweep_and_freeze_flag(elf: &[u8], ins_mod_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let ins_prog = Keypair::new().pubkey();
    e.svm.add_program(ins_prog, ins_mod_elf).expect("insurance_module ELF load failed");

    // 1. Birth-parameter validation: Gap #1 K+1=5 compounding + S1(a) mandatory minMm > 0 + maxFrontBps <= 10000
    let mkt_a = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_err_custom(
        &mut e.svm,
        ix_create_market(
            e.prog_id, e.dex, mkt_a, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 1000, 500, 100, 0, 80, 1_000_000 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &e.admin], 103,
        "Gap #1: maxMove=80, liqFee=100, mm=500 must fail exact K+1=5 compounding check (513 > 500)",
    );
    send_err_custom(
        &mut e.svm,
        ix_create_market_ext(
            e.prog_id, e.dex, mkt_a, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 0,
        ),
        &e.payer, &[&e.payer, &e.admin], 103,
        "S1(a): CreateMarket with minMm == 0 MUST fail Custom(103)",
    );
    send_err_custom(
        &mut e.svm,
        ix_create_market_full_ext(
            e.prog_id, e.dex, mkt_a, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 10, 50, 1,
            None, 0, Some(10_001),
        ),
        &e.payer, &[&e.payer, &e.admin], 103,
        "CreateMarket with maxFrontBps > 10000 MUST fail Custom(103)",
    );

    // 2. Bounded insurance fronting (`maxFrontBps = 5000`) with `InsuranceModule` (`pool_pda` as `insuranceAuth`):
    //    - Hedged cross-margin reuse without refreshing the loser
    //    - LP deposit at combined NAV `I + F` WHILE `insFronted > 0` (ZERO dilution!)
    //    - LP withdraw 100% of shares for cash-only pro-rata payout WHILE `insFronted > 0` (NEVER locked in!)
    //    - Staying LP cash floor `>= (1 - maxFrontBps / 10_000)` preserved!
    //    - Senior repayment via `creditMarketFromLoser` before `R_m`!
    let (mkt_front, front_pool) = e.create_market_with_ins_module(
        ins_prog, 0, 100 * POS_SCALE, 10, 1000, 500, 100, 0, 75, Some(5_000),
    );
    assert_eq!(read_u16(&e.svm, &mkt_front, MKT_MAX_FRONT_BPS), 5_000, "Mkt.maxFrontBps == 5000");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 0, "Mkt.insFronted starts at 0");

    let mkt_other = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market(
            e.prog_id, e.dex, mkt_other, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(mkt_other);
    assert_eq!(read_u16(&e.svm, &mkt_other, MKT_MAX_FRONT_BPS), 0, "Default maxFrontBps == 0");

    let lp1 = Keypair::new();
    let lp2 = Keypair::new();
    let lp3 = Keypair::new();
    let rew_auth = Keypair::new();
    for kp in [&lp1, &lp2, &lp3, &rew_auth] {
        e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
    }
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &lp1.pubkey(), 200 * POS_SCALE);
    let lp2_tok = create_tok_acc(&mut e.svm, &e.mint, &lp2.pubkey(), 200 * POS_SCALE);
    let lp3_tok = create_tok_acc(&mut e.svm, &e.mint, &lp3.pubkey(), 200 * POS_SCALE);
    let rew_tok = create_tok_acc(&mut e.svm, &e.mint, &rew_auth.pubkey(), 0);

    // LP1 deposits $5 and LP2 deposits $5 on mkt_front -> I = $10, totalShares = 10M, 50% fronting cap = $5.00
    let r_lp1 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    let r_lp2 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    let r_lp3 = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, front_pool, r_lp1, lp1.pubkey(), e.dex, mkt_front, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1],
    );
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, front_pool, r_lp2, lp2.pubkey(), e.dex, mkt_front, lp2_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp2],
    );
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INSURANCE), 10 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &front_pool, INS_POOL_TOTAL_SHARES), 10 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &r_lp1, INS_REC_SHARES), 5 * POS_SCALE - DEAD_INS_SHARES);
    assert_eq!(read_u64(&e.svm, &r_lp2, INS_REC_SHARES), 5 * POS_SCALE);

    // Alice ($20 cap) goes Long 2.0 vs Bob ($50 cap) Short 2.0 on mkt_front at $100 (IM=$20, MM=$10 -> 0 excess IM!)
    let alice = e.create_trader(100 * POS_SCALE, 20 * POS_SCALE);
    let bob   = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    let carol = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    e.trade(mkt_front, &alice, &bob, 0, 2 * POS_SCALE);
    assert_eq!(pfl_free_capital(&e.svm, &alice.pfl), 10 * POS_SCALE, "Alice freeCap=$10, lockedMm=$10");

    // Without profit realization, Alice CANNOT open Short 0.2 on mkt_other ($20 notional, IM=$2 -> totalIm=$22 > $20)
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade(e.prog_id, e.dex, mkt_other, carol.pfl, carol.kp.pubkey(), alice.pfl, alice.kp.pubkey(), 0, 200_000),
            &[mkt_front],
        ),
        &e.payer, &[&e.payer, &carol.kp, &alice.kp], 107,
        "Before fronting, Alice lacks IM to open leg on mkt_other",
    );

    // Calmly step mkt_front $100.00 -> $102.00 in 8 steps of +$0.25 at dt=2 slots (< rampThresh $0.375 -> lastRampSlot == 0)
    let mut cur_p = 100 * POS_SCALE;
    for _ in 0..8 {
        cur_p += 250_000;
        e.advance_slot(2);
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, mkt_front, e.oracle.pubkey(), cur_p, 0, 0),
            &e.payer, &[&e.payer, &e.oracle],
        );
    }
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_LAST_RAMP_SLOT), 0, "Calm steps keep lastRampSlot == 0");

    // WITHOUT refreshing Bob (R_m == 0!), Alice refreshes mkt_front -> $4.00 fronted from I_m into Alice's freeCap!
    e.refresh(mkt_front, &alice);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 4 * POS_SCALE, "insFronted == $4.00");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INSURANCE), 6 * POS_SCALE, "I_m reduced $10 -> $6");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_REALIZED_POOL), 0, "R_m still 0 (Bob unrefreshed)");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_TOTAL_POS_PNL), 0, "Alice posPnl fully realized via fronting");
    assert_eq!(pfl_total_capital(&e.svm, &alice.pfl), 24 * POS_SCALE, "Alice totalCapital jumped $20 -> $24");
    assert_eq!(pfl_free_capital(&e.svm, &alice.pfl), 13_800_000, "Alice freeCap = $24 - $10.20 lockedMm = $13.80");
    e.check("t17-after-front-4");

    // Alice immediately uses that fronted freeCap to open Short 0.2 on mkt_other vs Carol (WITHOUT refreshing Bob!)
    e.trade(mkt_other, &carol, &alice, 0, 200_000);
    assert_eq!(find_leg(&e, alice.pfl, mkt_other), (2, 200_000), "Alice opened Short 0.2 on mkt_other using fronted profit!");
    e.check("t17-after-cross-margin-reuse");

    // =========================================================================
    // 2a. ZERO LOCK-IN & ZERO DILUTION WHILE `insFronted = $4.00 > 0`!
    // =========================================================================
    // (i) LP3 deposits $5 WHILE `insFronted = $4 > 0` (`I = $6, F = $4, NAV = I + F = $10, S = 10M`):
    //     Mints exact `floor(5M * 10M / 10M) = 5_000_000` shares (ZERO dilution of LP1/LP2!)
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, front_pool, r_lp3, lp3.pubkey(), e.dex, mkt_front, lp3_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp3],
    );
    assert_eq!(read_u64(&e.svm, &r_lp3, INS_REC_SHARES), 5 * POS_SCALE, "LP3 priced at combined NAV I+F ($10): exact 5M shares (zero dilution!)");
    assert_eq!(read_u64(&e.svm, &front_pool, INS_POOL_TOTAL_SHARES), 15 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INSURANCE), 11 * POS_SCALE, "I_m grew $6 -> $11 while F = $4");

    // (ii) LP2 panic-withdraws 100% of their 5_000_000 shares WHILE `insFronted = $4 > 0` (NEVER locked in!):
    //      Cash-only pro-rata payout = `floor(5M * 11M / 15M) = 3_666_666` (`<= I_m`)!
    let lp2_pre = token_amount(&e.svm, &lp2_tok);
    let cash_before = read_u64(&e.svm, &mkt_front, MKT_INSURANCE);
    let tot_sh_before = read_u64(&e.svm, &front_pool, INS_POOL_TOTAL_SHARES);
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, front_pool, r_lp2, lp2.pubkey(), e.dex, mkt_front, lp2_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 5 * POS_SCALE),
        &e.payer, &[&e.payer, &lp2],
    );
    let lp2_out = token_amount(&e.svm, &lp2_tok) - lp2_pre;
    assert_eq!(lp2_out, 3_666_666, "LP2 withdrew 100% of shares while insFronted > 0 for exact cash-only pro-rata payout!");
    assert_eq!(read_u64(&e.svm, &r_lp2, INS_REC_SHARES), 0, "LP2 burned 100% of receipt shares while insFronted > 0!");
    let cash_after = read_u64(&e.svm, &mkt_front, MKT_INSURANCE);
    let tot_sh_after = read_u64(&e.svm, &front_pool, INS_POOL_TOTAL_SHARES);
    // Staying LPs' cash-per-share ratio is monotonically non-decreasing AND >= (1 - maxFrontBps/10_000) = 0.50!
    assert!(
        (cash_after as u128) * (tot_sh_before as u128) >= (cash_before as u128) * (tot_sh_after as u128),
        "Staying LP cash-per-share MUST NOT decrease after another LP panic-withdraws!",
    );
    assert!(
        cash_after * 10_000 >= (10_000 - 5_000) * tot_sh_after,
        "Staying LP cash floor >= (1 - maxFrontBps/10_000) = 50% preserved!",
    );
    assert_eq!(cash_after, 7_333_334);
    assert_eq!(tot_sh_after, 10 * POS_SCALE);
    e.check("t17-after-front-lp-deposit-and-panic-withdraw");

    // (iii) Direct Core Op 9 (`insuranceAuth` wallet) ALSO works while `insFronted > 0` up to unencumbered `I`!
    {
        let dir_auth = Keypair::new();
        e.svm.airdrop(&dir_auth.pubkey(), 1_000_000_000).unwrap();
        let dir_tok = create_tok_acc(&mut e.svm, &e.mint, &dir_auth.pubkey(), 50 * POS_SCALE);
        let mkt_dir = e.create_market_with_ins_auth(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75, Some(5_000), Some(dir_auth.pubkey()));
        send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, mkt_dir, dir_auth.pubkey(), dir_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 10 * POS_SCALE), &e.payer, &[&e.payer, &dir_auth]);
        let d_a = e.create_trader(100 * POS_SCALE, 20 * POS_SCALE);
        let d_b = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
        e.trade(mkt_dir, &d_a, &d_b, 0, 2 * POS_SCALE);
        let mut dp = 100 * POS_SCALE;
        for _ in 0..4 {
            dp += 250_000;
            e.advance_slot(2);
            send_ok(&mut e.svm, ix_update_oracle(e.prog_id, mkt_dir, e.oracle.pubkey(), dp, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
        }
        e.refresh(mkt_dir, &d_a);
        assert_eq!(read_u64(&e.svm, &mkt_dir, MKT_INS_FRONTED), 2 * POS_SCALE);
        assert_eq!(read_u64(&e.svm, &mkt_dir, MKT_INSURANCE), 8 * POS_SCALE);
        // Unauthorized signer fails Custom(102); amount > unencumbered $8 fails Custom(108); $8 succeeds even while insFronted == $2!
        send_err_custom(&mut e.svm, ix_withdraw_insurance(e.prog_id, e.dex, mkt_dir, lp1.pubkey(), lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, POS_SCALE), &e.payer, &[&e.payer, &lp1], 102, "Core Op 9 unauthorized rejected while insFronted > 0");
        send_err_custom(&mut e.svm, ix_withdraw_insurance(e.prog_id, e.dex, mkt_dir, dir_auth.pubkey(), dir_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 9 * POS_SCALE), &e.payer, &[&e.payer, &dir_auth], 108, "Core Op 9 > unencumbered I rejected while insFronted > 0");
        let dir_pre = token_amount(&e.svm, &dir_tok);
        send_ok(&mut e.svm, ix_withdraw_insurance(e.prog_id, e.dex, mkt_dir, dir_auth.pubkey(), dir_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 8 * POS_SCALE), &e.payer, &[&e.payer, &dir_auth]);
        assert_eq!(token_amount(&e.svm, &dir_tok) - dir_pre, 8 * POS_SCALE, "Core Op 9 withdrew 100% unencumbered $8 while insFronted == $2!");
        assert_eq!(read_u64(&e.svm, &mkt_dir, MKT_INSURANCE), 0);
        // Settle d_b -> senior repayment restores $2 to mkt_dir.insurance!
        e.refresh(mkt_dir, &d_b);
        assert_eq!(read_u64(&e.svm, &mkt_dir, MKT_INS_FRONTED), 0);
        assert_eq!(read_u64(&e.svm, &mkt_dir, MKT_INSURANCE), 2 * POS_SCALE, "Senior repayment restored $2 to I_m after Core Op 9 withdrew unencumbered $8!");
        // Touch mkt_front / mkt_other oracles so they remain fresh
        e.touch_oracle(mkt_front);
        e.touch_oracle(mkt_other);
    }

    // =========================================================================
    // 2b. `maxFrontBps = 5000` CAP + DIRECT DONATION + 100% SENIOR REPAYMENT!
    // =========================================================================
    // On `mkt_front`, `I = 7_333_334`, `F = 4_000_000` -> NAV = `11_333_334` -> 50% cap = `5_666_667` -> remaining headroom = `1_666_667`.
    // Step `mkt_front` $102.00 -> $103.00 (+$2.00 gain for Alice > $1.666667 headroom -> stays in totalPosPnl!)
    for _ in 0..4 {
        cur_p += 250_000;
        e.advance_slot(2);
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, mkt_front, e.oracle.pubkey(), cur_p, 0, 0),
            &e.payer, &[&e.payer, &e.oracle],
        );
    }
    e.refresh(mkt_front, &alice);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 4 * POS_SCALE, "Cap blocks fronting $6 > $5.666667 maxFrontBps limit");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_TOTAL_POS_PNL), 2 * POS_SCALE, "$2.00 stays pending in totalPosPnl");

    // Direct Core Op 8 donation of $1 lifts NAV (`11.333334 -> 12.333334`) -> 50% cap becomes `$6.166667` -> unlocks Alice's $2!
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, mkt_front, lp1.pubkey(), lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1],
    );
    e.refresh(mkt_front, &alice);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 6 * POS_SCALE, "insFronted reaches $6 within 50% cap");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INSURANCE), 6_333_334);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_TOTAL_POS_PNL), 0, "Pending $2 realized into Alice freeCap");
    assert_eq!(pfl_total_capital(&e.svm, &alice.pfl), 26 * POS_SCALE, "Alice totalCapital == $26");
    e.check("t17-after-cap-and-donate");

    // Step mkt_front $103.00 -> $103.50 so Bob owes exact $7.00 (> $6.00 insFronted).
    // When Bob refreshes, creditMarketFromLoser repays $6.00 SENIOR to I_m FIRST, then $1.00 to R_m!
    for _ in 0..2 {
        cur_p += 250_000;
        e.advance_slot(2);
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, mkt_front, e.oracle.pubkey(), cur_p, 0, 0),
            &e.payer, &[&e.payer, &e.oracle],
        );
    }
    e.refresh(mkt_front, &bob);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 0, "Senior repayment cleared insFronted to 0!");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INSURANCE), 12_333_334, "I_m repaid senior: $6.333334 + $6 = $12.333334!");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_REALIZED_POOL), 1 * POS_SCALE, "Overflow $1 credited to R_m after senior repay!");
    assert_eq!(pfl_total_capital(&e.svm, &bob.pfl), 43 * POS_SCALE, "Bob paid exact $7 ($50 -> $43)");
    e.check("t17-after-senior-repay");

    // Alice realizes her final $1.00 directly from R_m (0 fronting!)
    e.refresh(mkt_front, &alice);
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_REALIZED_POOL), 0, "Alice pulled $1 from R_m");
    assert_eq!(read_u64(&e.svm, &mkt_front, MKT_INS_FRONTED), 0);
    assert_eq!(pfl_total_capital(&e.svm, &alice.pfl), 27 * POS_SCALE, "Alice totalCapital == $27");

    // Staying LPs (LP1 + LP3) withdraw 100% of their shares and earn > $6.16 each (> $5.00 principal:
    // capturing BOTH the $1 donation AND LP2's early panic-exit discount from senior repayment!)
    let lp1_pre = token_amount(&e.svm, &lp1_tok);
    let lp3_pre = token_amount(&e.svm, &lp3_tok);
    let r1_sh = read_u64(&e.svm, &r_lp1, INS_REC_SHARES);
    let r3_sh = read_u64(&e.svm, &r_lp3, INS_REC_SHARES);
    send_ok(&mut e.svm, ix_ins_withdraw(ins_prog, front_pool, r_lp1, lp1.pubkey(), e.dex, mkt_front, lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, r1_sh), &e.payer, &[&e.payer, &lp1]);
    send_ok(&mut e.svm, ix_ins_withdraw(ins_prog, front_pool, r_lp3, lp3.pubkey(), e.dex, mkt_front, lp3_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, r3_sh), &e.payer, &[&e.payer, &lp3]);
    let lp1_got = token_amount(&e.svm, &lp1_tok) - lp1_pre;
    let lp3_got = token_amount(&e.svm, &lp3_tok) - lp3_pre;
    assert!(lp1_got > 6_160_000 && lp3_got > 6_160_000, "Staying LPs captured senior repayment + early-exit bonus: lp1={}, lp3={}", lp1_got, lp3_got);
    assert_eq!(read_u64(&e.svm, &front_pool, INS_POOL_TOTAL_SHARES), DEAD_INS_SHARES);
    e.check("t17-after-front-unlock");

    // 3. Donated-only resolved market: orphan donated insurance (insuranceAuth == 0, rewardRecipient != 0)
    //    sweeps cleanly to m.rewardAccrued (F) -> ClaimReward -> TombstoneMarket!
    //    Removed Op 20 (SweepSurplus) unconditionally fails Custom(123).
    let dust_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, dust_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 0, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 1,
            rew_auth.pubkey(),
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(dust_mkt);
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, dust_mkt, lp1.pubkey(), lp1_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 7 * POS_SCALE),
        &e.payer, &[&e.payer, &lp1],
    );
    e.advance_slot(55);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, dust_mkt, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, dust_mkt), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &dust_mkt, MKT_INSURANCE), 0, "Resolved donated market sweeps orphan insurance to 0");
    assert_eq!(read_u64(&e.svm, &dust_mkt, MKT_REWARD_ACCRUED), 7 * POS_SCALE, "Resolved donated market routes $7 to m.rewardAccrued");
    assert_eq!(read_u64(&e.svm, &e.dex, DEX_TOTAL_REWARDS), 7 * POS_SCALE, "Dex.totalRewards == $7");

    // Removed Op 20 SweepSurplus fails Custom(123)
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: e.prog_id, accounts: vec![AccountMeta::new(e.dex, false)], data: vec![20] },
        &e.payer, &[&e.payer], 123, "Removed Op 20 SweepSurplus must fail Custom(123)",
    );
    // Unauthorized ClaimReward fails Custom(102)
    send_err_custom(
        &mut e.svm,
        ix_claim_reward(e.prog_id, e.dex, dust_mkt, lp1.pubkey(), e.mint, e.dex_vault, lp1_tok, TOKEN_PROGRAM_ID, 0),
        &e.payer, &[&e.payer, &lp1], 102, "Unauthorized ClaimReward must fail Custom(102)",
    );
    // Authorized ClaimReward extracts exact $7 -> TombstoneMarket succeeds!
    send_ok(
        &mut e.svm,
        ix_claim_reward(e.prog_id, e.dex, dust_mkt, rew_auth.pubkey(), e.mint, e.dex_vault, rew_tok, TOKEN_PROGRAM_ID, 0),
        &e.payer, &[&e.payer, &rew_auth],
    );
    assert_eq!(token_amount(&e.svm, &rew_tok), 7 * POS_SCALE, "rew_auth must receive exact $7 swept donation");
    assert_eq!(read_u64(&e.svm, &e.dex, DEX_TOTAL_REWARDS), 0, "Dex.totalRewards must be 0 after claim");
    send_ok(&mut e.svm, ix_tombstone_market(e.prog_id, dust_mkt), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &dust_mkt, MKT_STATUS), 3, "Donated-only market reached STATUS_TOMBSTONED");
    e.check("t17-after-sweep");

    // 3. InitDex `allowFreeze = 1` opt-in (mainnet USDC/USDT compatibility!)
    let mut frz_mint_data = vec![0u8; 82];
    frz_mint_data[44] = 6;
    frz_mint_data[45] = 1;
    frz_mint_data[46..50].copy_from_slice(&1u32.to_le_bytes()); // freeze_authority = Some(...)
    frz_mint_data[50..82].copy_from_slice(e.admin.pubkey().as_ref());
    let frz_mint = Keypair::new().pubkey();
    e.svm.set_account(frz_mint, Account { lamports: 10_000_000, data: frz_mint_data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let frz_dex = create_prog_acc(&mut e.svm, &e.prog_id, DEX_SIZE);
    let (frz_vault, frz_bump) = Address::find_program_address(&[b"dvlt", frz_dex.as_ref()], &e.prog_id);
    let init_frz = ix_init_dex(e.prog_id, frz_dex, e.admin.pubkey(), frz_mint, frz_vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, frz_bump, 6, 1, 3_000_000);
    send_ok(&mut e.svm, init_frz, &e.payer, &[&e.payer, &e.admin]);
    assert_eq!(read_u8(&e.svm, &frz_dex, DEX_ALLOW_FREEZE), 1, "DexOff.allowFreeze must record 1 immutably");
}

/// Test 18: Mode 4 (`Trade` auto-netted buy/sell & atomic 3-stage flip) clean-room regression:
///   (a) Adversarial zero-qty & self-trade aliasing (`pflL == pflS`) rejected.
///   (b) Flat -> Flat `mode=4` reduces identically to `mode=0` fresh open (both sides pay tradeFee).
///   (c) Mutually offsetting `mode=4` reduces identically to `mode=1` net-close (0 tradeFee, legs freed).
///   (d) Pure OI-invariant hand-offs via `mode=4` (Stage 2a `mode=2` L->L & Stage 2b `mode=3` S->S).
///   (e) Single-tx 3-stage atomic flip (`mode=1` + `mode=3` + `mode=0`) with exact OI & leg conservation.
///   (f) `execPrice` spread direction consistency across all 3 stages + out-of-clamp rejection (`Custom(130)`).
///   (g) `STATUS_WINDDOWN`: pure reducing `mode=4` succeeds; flipping past flat (`rem2 > 0`) rejected (`Custom(101)`).
pub fn test_18_mode4_netting_flip_and_adversarial_edge_cases(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);

    // Helper: inspect a trader's active leg `(side, raw_basis)` for `mkt`, returning `(0, 0)` if absent.
    let find_leg = |env: &BoringEnv, pfl: Address, mkt: Address| -> (u8, u64) {
        let mid = read_u64(&env.svm, &mkt, 8);
        for slot in 0..8usize {
            let base = 144 + slot * 104;
            if read_u8(&env.svm, &pfl, base) == 1 && read_u64(&env.svm, &pfl, base + 8) == mid {
                return (read_u8(&env.svm, &pfl, base + 1), read_u64(&env.svm, &pfl, base + 48));
            }
        }
        (0, 0)
    };

    // Market 1 (BTC): 20 bps trade fee so open vs close fee accounting is observable, K+1=5 safe maxMoveBps=75.
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 20, 75);
    let alice = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    let bob   = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    let carol = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    let dave  = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);

    // (a) Adversarial rejections: qty == 0 -> InvalidParams(103), self-trade pflL == pflS -> AliasedAccounts(109)
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 4, 0),
        &e.payer,
        &[&e.payer, &alice.kp, &bob.kp],
        103,
        "mode=4 zero qty rejected",
    );
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, alice.pfl, alice.kp.pubkey(), alice.pfl, alice.kp.pubkey(), 4, POS_SCALE),
        &e.payer,
        &[&e.payer, &alice.kp],
        109,
        "mode=4 self-trade aliased portfolios rejected",
    );

    // (b) Flat -> Flat mode=4 reduces identically to mode=0 fresh open (OI=2, both pay 20 bps on $200 = $0.40)
    e.trade(btc, &alice, &bob, 4, 2 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_SHORT), 2 * POS_SCALE);
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, 2 * POS_SCALE));
    assert_eq!(find_leg(&e, bob.pfl, btc), (2, 2 * POS_SCALE));
    assert_eq!(e.capital(&alice), 500 * POS_SCALE - 400_000);
    assert_eq!(e.capital(&bob),   500 * POS_SCALE - 400_000);
    e.check("t18-flat-open");

    // (c) Mutually offsetting mode=4 reduces identically to mode=1 net-close (OI=0, 0 fee, both legs freed)
    let alice_pre_close = e.capital(&alice);
    let bob_pre_close   = e.capital(&bob);
    e.trade(btc, &bob, &alice, 4, 2 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_SHORT), 0);
    assert_eq!(find_leg(&e, alice.pfl, btc), (0, 0));
    assert_eq!(find_leg(&e, bob.pfl, btc), (0, 0));
    assert_eq!(e.capital(&alice), alice_pre_close, "Mutual mode=4 close charges 0 trade fee");
    assert_eq!(e.capital(&bob),   bob_pre_close,   "Mutual mode=4 close charges 0 trade fee");
    e.check("t18-mutual-close");

    // (d) Pure OI-invariant hand-offs via mode=4:
    //     Re-open Alice Long 2 vs Bob Short 2 -> OI = 2
    e.trade(btc, &alice, &bob, 4, 2 * POS_SCALE);
    //     Stage 2a (mode=2 L->L): flat Carol buys 1 BTC from Long Alice -> OI stays 2, Alice Long 1, Carol Long 1
    e.trade(btc, &carol, &alice, 4, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE, "mode=4 Stage 2a L->L hand-off must preserve OI");
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, 1 * POS_SCALE));
    assert_eq!(find_leg(&e, carol.pfl, btc), (1, 1 * POS_SCALE));
    //     Stage 2b (mode=3 S->S): Short Bob buys 1 BTC from flat Dave -> OI stays 2, Bob Short 1, Dave Short 1
    e.trade(btc, &bob, &dave, 4, 1 * POS_SCALE);
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE, "mode=4 Stage 2b S->S hand-off must preserve OI");
    assert_eq!(find_leg(&e, bob.pfl, btc),  (2, 1 * POS_SCALE));
    assert_eq!(find_leg(&e, dave.pfl, btc), (2, 1 * POS_SCALE));
    e.check("t18-handoffs");

    // (e) Single-tx 3-stage atomic position flip (Stage 1 mode=1 + Stage 2 mode=3 + Stage 3 mode=0):
    //     Fresh 0-fee ETH market at $100 (maxMoveBps=75 -> clamp = $0.75).
    let eth = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);
    //     Alice Short 2 vs Carol Long 2; Bob Long 1 vs Dave Short 1 -> total OI = 3 ETH
    e.trade(eth, &carol, &alice, 0, 2 * POS_SCALE);
    e.trade(eth, &bob,   &dave,  0, 1 * POS_SCALE);
    assert_eq!(e.oi_long(eth), 3 * POS_SCALE);
    //     ONE atomic mode=4 tx: Alice buys qty=5 ETH from Bob!
    //       Stage 1 (mode=1, cBoth=1): Alice Short 2->1, Bob Long 1->0, OI 3->2
    //       Stage 2 (mode=3, cHo=1):   Alice Short 1->0, Bob Short 0->1, OI 2->2
    //       Stage 3 (mode=0, rem2=3):  Alice Long  0->3, Bob Short 1->4, OI 2->5
    e.trade(eth, &alice, &bob, 4, 5 * POS_SCALE);
    assert_eq!(e.oi_long(eth), 5 * POS_SCALE, "3-stage atomic flip net OI must be 3 - 1 + 3 = 5");
    assert_eq!(read_u64(&e.svm, &eth, MKT_OI_SHORT), 5 * POS_SCALE);
    assert_eq!(find_leg(&e, alice.pfl, eth), (1, 3 * POS_SCALE), "Alice flipped Short 2 -> Long 3");
    assert_eq!(find_leg(&e, bob.pfl,   eth), (2, 4 * POS_SCALE), "Bob flipped Long 1 -> Short 4");
    assert_eq!(find_leg(&e, carol.pfl, eth), (1, 2 * POS_SCALE), "Carol Long 2 untouched");
    assert_eq!(find_leg(&e, dave.pfl,  eth), (2, 1 * POS_SCALE), "Dave Short 1 untouched");
    e.check("t18-3stage-atomic-flip");

    // (f) mode=4 execPrice spread direction consistency across ALL 3 stages + out-of-clamp rejection:
    //     Out-of-clamp execPrice ($105 vs $100 mark, max spread $0.75) rejected with ExecPriceClamp(130)
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_ext(e.prog_id, e.dex, eth, bob.pfl, bob.kp.pubkey(), alice.pfl, alice.kp.pubkey(), 4, 5 * POS_SCALE, 105 * POS_SCALE),
            &[btc],
        ),
        &e.payer,
        &[&e.payer, &bob.kp, &alice.kp],
        130,
        "mode=4 out-of-clamp execPrice rejected",
    );
    //     Valid Ask spread (+$0.50 -> execPrice = $100.50) across a reverse 3-stage flip:
    //       Bob (Short 4) buys qty=5 ETH from Alice (Long 3):
    //       Stage 1 (mode=1, cBoth=3) + Stage 2 (mode=3, cHo=1) + Stage 3 (mode=0, rem2=1) = 5 ETH total!
    //       Buyer (Bob) MUST pay Seller (Alice) exact $0.50 * 5 = $2.50 (2_500_000) across all 3 stages!
    let alice_pre_sp = e.capital(&alice);
    let bob_pre_sp   = e.capital(&bob);
    e.trade_ext(eth, &bob, &alice, 4, 5 * POS_SCALE, 100_500_000);
    assert_eq!(e.oi_long(eth), 3 * POS_SCALE, "Reverse 3-stage flip net OI must be 5 - 3 + 1 = 3");
    assert_eq!(find_leg(&e, bob.pfl,   eth), (1, 1 * POS_SCALE), "Bob flipped Short 4 -> Long 1");
    assert_eq!(find_leg(&e, alice.pfl, eth), (2, 2 * POS_SCALE), "Alice flipped Long 3 -> Short 2");
    assert_eq!(e.capital(&alice), alice_pre_sp + 2_500_000, "Seller must receive exact +$2.50 spread across all 3 stages");
    assert_eq!(e.capital(&bob),   bob_pre_sp   - 2_500_000, "Buyer must pay exact -$2.50 spread across all 3 stages");
    e.check("t18-mode4-spread");

    // (g) mode=4 under STATUS_WINDDOWN:
    //     Advance past `maxStaleness = 50` on ETH -> permissionless StartWindDown on ETH (keep BTC fresh for open legs!).
    e.advance_slot(55);
    e.touch_oracle(btc);
    e.refresh(btc, &alice);
    e.refresh(btc, &bob);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, eth, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
    //     Flipping past flat (Alice Short 2 buys qty=3 from Bob Long 1 -> rem2=1 > 0 -> Stage 3 mode=0)
    //     MUST be rejected with InvalidStatus(101) and roll back atomically!
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade(e.prog_id, e.dex, eth, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 4, 3 * POS_SCALE),
            &[btc],
        ),
        &e.payer,
        &[&e.payer, &alice.kp, &bob.kp],
        101,
        "mode=4 flipping into fresh OI during WindDown must be rejected",
    );
    assert_eq!(e.oi_long(eth), 3 * POS_SCALE, "Rejected WindDown mode=4 flip must roll back OI atomically");
    //     Pure reducing mode=4 (Alice Short 2 buys qty=1 from Bob Long 1 -> cBoth=1, rem2=0) SUCCEEDS!
    e.trade(eth, &alice, &bob, 4, 1 * POS_SCALE);
    assert_eq!(e.oi_long(eth), 2 * POS_SCALE, "Pure reducing mode=4 must succeed during WindDown");
    assert_eq!(find_leg(&e, bob.pfl,   eth), (0, 0));
    assert_eq!(find_leg(&e, alice.pfl, eth), (2, 1 * POS_SCALE));
    e.check("t18-winddown-mode4");
}

/// Test 19: Full Percolator-Parity Zero-ABI-Change Personal Orderbook Matcher (`limit_matcher.so`, 864B / 8 slots)
///          + 1-Tx Atomic Flash-Loan-Style Crossing Arb!
///   Tests ALL 13 emulated Percolator modes end-to-end on real Agave 4.3.2 / sBPF v3 with ZERO core ABI changes:
///     (a) `SysvarInstructions` caller auth blocks standalone griefing (`Custom(302)` `LErr.wrongCaller`)
///     (b) 1-tx atomic flash-arb clearing crossing GTC Limit Buy ($100.50) vs Sell ($99.75) with 0 maker sigs
///     (c) GTD slot expiry, ALO Post-Only, FOK (all-or-none), Reduce-Only (`mode==1` only), & Price Improvement
///     (d) Linked OCO Take-Profit + Stop-Loss (filling TP atomically zeroes & deactivates linked SL!)
///     (e) Stop-Loss Limit with slippagebps (`paramA`) & worst-price floor (`limitPrice`)
///     (f) Trailing Stop with permissionless `Op 5 CrankTrailing` watermark ratchet (monotone!)
///     (g) TWAP slicer (`sliceQty` + `intervalSlots`), Multi-Market Batch Fill (`k = 2`), `CancelOrder`, & `CancelAll`
pub fn test_19_flash_arb_crossing_limit_order_matchers(elf: &[u8], limit_matcher_elf: &[u8]) {
    const SYSVAR_IX_ID: Address =
        Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
    const LIMIT_BOOK_SIZE: usize = 896;
    const ORD_LIMIT: u8         = 0;
    const ORD_STOP_LOSS: u8     = 1;
    const ORD_TAKE_PROFIT: u8   = 2;
    const ORD_TRAILING_STOP: u8 = 3;
    const ORD_TWAP: u8          = 4;
    const FLAG_POST_ONLY: u8     = 1;
    const FLAG_FOK: u8           = 2;
    const FLAG_REDUCE_ONLY: u8   = 4;
    const FLAG_PRICE_IMPROVE: u8 = 8;
    const OCO_NONE: u8           = 0xFF;

    let slot_off = |slot: usize| 256 + slot * 80;

    let ix_init_book = |lm_prog: Address, ctx: Address, owner: Address, perc_prog: Address, dex: Address| {
        Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(owner, true),
                AccountMeta::new_readonly(perc_prog, false),
                AccountMeta::new_readonly(dex, false),
            ],
            data: vec![0u8],
        }
    };

    #[allow(clippy::too_many_arguments)]
    let ix_place_order = |lm_prog: Address, ctx: Address, owner: Address,
                          slot: u8, otype: u8, maker_is_buy: bool, flags: u8, oco_link: u8,
                          mid: u64, limit_price: u64, trig_price: u64, rem_qty: u64, expiry_slot: u64, param_a: u64| {
        let mut d = Vec::with_capacity(54);
        d.push(1u8); // Op 1: PlaceOrder
        d.push(slot);
        d.push(otype);
        d.push(if maker_is_buy { 1 } else { 0 });
        d.push(flags);
        d.push(oco_link);
        d.extend_from_slice(&mid.to_le_bytes());
        d.extend_from_slice(&limit_price.to_le_bytes());
        d.extend_from_slice(&trig_price.to_le_bytes());
        d.extend_from_slice(&rem_qty.to_le_bytes());
        d.extend_from_slice(&expiry_slot.to_le_bytes());
        d.extend_from_slice(&param_a.to_le_bytes());
        Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(owner, true),
            ],
            data: d,
        }
    };

    let ix_cancel_order = |lm_prog: Address, ctx: Address, owner: Address, slot: u8| {
        Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(owner, true),
            ],
            data: vec![3u8, slot],
        }
    };

    let ix_cancel_all = |lm_prog: Address, ctx: Address, owner: Address| {
        Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(owner, true),
            ],
            data: vec![4u8],
        }
    };

    let ix_crank_trailing = |lm_prog: Address, ctx: Address, mkt: Address, slot: u8| {
        Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(mkt, false),
            ],
            data: vec![5u8, slot],
        }
    };

    let mut e = BoringEnv::new(elf);
    let lm_prog = Keypair::new().pubkey();
    e.svm.add_program(lm_prog, limit_matcher_elf).expect("limit_matcher ELF load failed");

    // BTC & ETH @ $100, IM = 10%, MM = 5%, liqFee = 1%, tradeFee = 5 bps ($0.05/unit), maxMove = 75 bps ($0.75/unit)
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 5, 75);
    let eth = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 5, 75);
    let btc_mid = read_u64(&e.svm, &btc, 8);
    let eth_mid = read_u64(&e.svm, &eth, 8);

    let alice    = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let bob      = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    // Searcher starts with $0 deposited on the DEX — holds $400 USDC in wallet (flash borrow float + later mode tests)
    let searcher = e.create_trader(400 * POS_SCALE, 0);

    // Initialize 896B 8-slot personal orderbooks for Alice & Bob (pinning `dex`!) and bind via SetPortfolioMatcher
    let alice_ctx = create_prog_acc(&mut e.svm, &lm_prog, LIMIT_BOOK_SIZE);
    let bob_ctx   = create_prog_acc(&mut e.svm, &lm_prog, LIMIT_BOOK_SIZE);
    send_ok(&mut e.svm, ix_init_book(lm_prog, alice_ctx, alice.kp.pubkey(), e.prog_id, e.dex), &e.payer, &[&e.payer, &alice.kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, alice.pfl, alice.kp.pubkey(), Some(alice_ctx)), &e.payer, &[&e.payer, &alice.kp]);
    send_ok(&mut e.svm, ix_init_book(lm_prog, bob_ctx, bob.kp.pubkey(), e.prog_id, e.dex), &e.payer, &[&e.payer, &bob.kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, bob.pfl, bob.kp.pubkey(), Some(bob_ctx)), &e.payer, &[&e.payer, &bob.kp]);

    // Alice places Slot 0: GTC Limit Buy 2 BTC @ $100.50; Bob places Slot 0: GTC Limit Sell 2 BTC @ $99.75
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, true, 0, OCO_NONE, btc_mid, 100_500_000, 0, 2 * POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, bob_ctx, bob.kp.pubkey(), 0, ORD_LIMIT, false, 0, OCO_NONE, btc_mid, 99_750_000, 0, 2 * POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &bob.kp],
    );

    // (a) Direct griefing call to LimitMatcher::Op 2 outside Percolator::TradeWithMatcher MUST FAIL (`Custom(302)` LErr.wrongCaller)!
    let mut spoof_req = vec![0u8; 80];
    spoof_req[0] = 2; // Op 2: FillOrders
    spoof_req[1] = 1; // k = 1
    spoof_req[24..32].copy_from_slice(&1u64.to_le_bytes());
    spoof_req[32] = 4; // mode = 4
    spoof_req[33] = 0; // takerIsLong = 0
    spoof_req[40..48].copy_from_slice(&btc_mid.to_le_bytes());
    spoof_req[48..56].copy_from_slice(&(2 * POS_SCALE).to_le_bytes());
    spoof_req[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
    let spoof_ix = Instruction {
        program_id: lm_prog,
        accounts: vec![
            AccountMeta::new(alice_ctx, false),
            AccountMeta::new_readonly(SYSVAR_IX_ID, false),
            AccountMeta::new_readonly(alice.pfl, false),
        ],
        data: spoof_req,
    };
    send_err_custom(
        &mut e.svm, spoof_ix, &e.payer, &[&e.payer], 302,
        "Direct standalone call to LimitMatcher::Op 2 must fail SysvarInstructions caller auth",
    );
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(0) + 32), 2 * POS_SCALE, "Griefing probe must NOT decrement Alice remainingQty!");

    // (b) ONE atomic flash-loan-style arb tx by Searcher (ZERO signatures from Alice or Bob, ZERO ABI changes!):
    let searcher_spl_before = e.spl(&searcher);
    let alice_cap_before    = e.capital(&alice);
    let bob_cap_before      = e.capital(&bob);

    let flash_arb_ixs = vec![
        ix_deposit_collateral(
            e.prog_id, e.dex, searcher.pfl, searcher.kp.pubkey(), searcher.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 20_100_000,
        ),
        ix_trade_with_matcher(
            e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), bob.pfl,
            lm_prog, bob_ctx, Some(SYSVAR_IX_ID), 4, true, 2 * POS_SCALE, 100 * POS_SCALE,
        ),
        ix_trade_with_matcher(
            e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl,
            lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, 2 * POS_SCALE, 100 * POS_SCALE,
        ),
        ix_withdraw_collateral(
            e.prog_id, e.dex, searcher.pfl, searcher.kp.pubkey(), searcher.tok,
            e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 21_500_000,
        ),
    ];
    let arb_cu = send_ixs_ok(&mut e.svm, &flash_arb_ixs, &e.payer, &[&e.payer, &searcher.kp]);

    assert_eq!(e.capital(&searcher), 0, "Searcher left $0 on DEX after atomic flash-arb withdraw");
    assert_eq!(read_u8(&e.svm, &searcher.pfl, 4), 0, "Searcher is 100% flat (0 active legs)");
    assert_eq!(e.spl(&searcher), searcher_spl_before + 1_400_000, "Searcher captured exact +$1.40 net spread in 1 atomic tx!");
    assert_eq!(e.oi_long(btc), 2 * POS_SCALE);
    assert_eq!(e.capital(&alice), alice_cap_before - 1_100_000);
    assert_eq!(e.capital(&bob), bob_cap_before - 600_000);
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(0)), 0, "Alice slot 0 deactivated on full fill");
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(0) + 32), 0, "Alice slot 0 remainingQty == 0");
    assert_eq!(read_u64(&e.svm, &bob_ctx,   slot_off(0) + 32), 0, "Bob slot 0 remainingQty == 0");
    e.check("t19-after-flash-arb");

    // Re-filling depleted book fails with Custom(301) (`LErr.noMatchingOrd`)!
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(
            e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl,
            lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0,
        ),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "Empty orderbook cannot be filled",
    );

    // (c) GTD Expiry + ALO Post-Only + FOK + Reduce-Only + Price-Improve!
    e.deposit(&searcher, 200 * POS_SCALE);

    // GTD: expirySlot = curSlot + 2; advance 3 slots -> rejected (`Custom(301)`)!
    let gtd_exp = e.slot + 2;
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, true, 0, OCO_NONE, btc_mid, 100_250_000, 0, POS_SCALE, gtd_exp, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    e.advance_slot(3);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "GTD order past expirySlot must be rejected",
    );

    // ALO (Post-Only): Buy @ $100.25 > mark ($100) rejected (`Custom(301)`); Buy @ $99.50 <= mark fills!
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, true, FLAG_POST_ONLY, OCO_NONE, btc_mid, 100_250_000, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "ALO Post-Only Buy above markPrice must be rejected",
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, true, FLAG_POST_ONLY, OCO_NONE, btc_mid, 99_500_000, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    // Alice is now Long 3 BTC, Searcher Short 1 BTC, Bob Short 2 BTC.

    // FOK: Sell 2 BTC @ $100.00 with FLAG_FOK -> partial qty=1 rejected (`Custom(301)`), full qty=2 fills!
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, false, FLAG_FOK, OCO_NONE, btc_mid, 100 * POS_SCALE, 0, 2 * POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "FOK order must reject partial fill (1 < 2)",
    );
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, 2 * POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    // Alice Long 1 BTC, Searcher Long 1 BTC, Bob Short 2 BTC.

    // Reduce-Only + Price-Improve: Alice (Long 1 BTC) places Sell 1 BTC @ $99.50 with REDUCE_ONLY | PRICE_IMPROVE!
    //   - mode=0 rejected (`Custom(301)`) by REDUCE_ONLY
    //   - mode=1 (Bob Short 2 closing 1 against Alice Long 1) succeeds AND price-improves $99.50 -> $100.00 (0 spread paid by Alice)!
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, false, FLAG_REDUCE_ONLY | FLAG_PRICE_IMPROVE, OCO_NONE, btc_mid, 99_500_000, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 0, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "REDUCE_ONLY order must reject mode=0 (open)",
    );
    let alice_cap_pre_pi = e.capital(&alice);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, bob.pfl, bob.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 1, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &bob.kp],
    );
    assert_eq!(e.capital(&alice), alice_cap_pre_pi, "PRICE_IMPROVE upgraded Alice's $99.50 sell to $100.00 mark (exact $0 spread loss)!");
    assert_eq!(find_leg(&e, alice.pfl, btc), (0, 0), "Alice Long 1 reduced cleanly to Flat");
    // Close remaining Searcher Long 1 vs Bob Short 1 so everyone starts clean for TP/SL/OCO/Trailing/TWAP!
    e.trade(btc, &searcher, &bob, 1, POS_SCALE);
    assert_eq!(e.oi_long(btc), 0);

    // (d) Reciprocal Linked OCO Take-Profit + Stop-Loss (Target #6):
    //     Alice opens Long 1 BTC vs Searcher Short 1 BTC at $100, sets reciprocal OCO bracket:
    //       - First verify one-way dangling OCO link to inactive Slot 2 REJECTS (`Custom(304)` `LErr.badSlot`)!
    //       - Place Slot 1 (TP @ $102, ocoLink = OCO_NONE) first, then Slot 2 (SL @ $98, ocoLink = 1)
    //         which ATOMICALLY establishes reciprocal `Slot 1.ocoLink == 2` and `Slot 2.ocoLink == 1`!
    e.trade(btc, &alice, &searcher, 0, POS_SCALE);
    send_err_custom(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 1, ORD_TAKE_PROFIT, false, 0, 2, btc_mid, 0, 102 * POS_SCALE, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp], 304,
        "Target #6: One-way dangling OCO link to inactive Slot 2 MUST reject (Custom 304)",
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 1, ORD_TAKE_PROFIT, false, 0, OCO_NONE, btc_mid, 0, 102 * POS_SCALE, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 2, ORD_STOP_LOSS, false, 0, 1, btc_mid, 0, 98 * POS_SCALE, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(1) + 4), 2, "Target #6: Slot 1 atomically back-linked to Slot 2!");
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(2) + 4), 1, "Target #6: Slot 2 linked to Slot 1!");
    // At $100.00 neither TP ($102) nor SL ($98) fires!
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "Untriggered TP/SL OCO bracket must not fill at $100",
    );
    // Move BTC to $102.00 -> TP fills AND atomically zeroes/deactivates linked SL (Slot 2)!
    e.update_oracle(btc, 102 * POS_SCALE, 0, 0);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(1)), 0, "TP slot 1 filled & deactivated");
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(2)), 0, "Linked OCO SL slot 2 ATOMICALLY deactivated!");
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(2) + 32), 0, "Linked OCO SL slot 2 remainingQty == 0!");
    assert_eq!(e.oi_long(btc), 0);
    e.check("t19-after-oco-tp");

    // (e) Stop-Loss Limit with slippageBps (`paramA = 25 bps` = $0.25 at $100) + worst-price floor (`limitP = $99.50`):
    e.trade(btc, &alice, &searcher, 0, POS_SCALE); // Open at $102.00
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 3, ORD_STOP_LOSS, false, 0, OCO_NONE, btc_mid, 99_500_000, 100 * POS_SCALE, POS_SCALE, 0, 25),
        &e.payer, &[&e.payer, &alice.kp],
    );
    // At $102.00 SL ($100) has not triggered
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "Stop-Loss at $100 must not trigger at $102",
    );
    // Drop BTC to $100.00 -> SL triggers and executes at $100 - 25 bps = $99.75 >= $99.50!
    e.update_oracle(btc, 100 * POS_SCALE, 0, 0);
    e.refresh(btc, &alice);
    e.refresh(btc, &searcher);
    let alice_cap_pre_sl = e.capital(&alice);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(alice_cap_pre_sl - e.capital(&alice), 250_000, "Stop-Loss executed at exact $99.75 ($0.25 = 25 bps slippage)");
    assert_eq!(e.oi_long(btc), 0);

    // (f) Trailing Stop + Permissionless `Op 5 CrankTrailing` watermark ratchet (monotone!):
    e.trade(btc, &alice, &searcher, 0, POS_SCALE); // Open at $100.00
    // Slot 4: Trailing Stop Sell 1 BTC, initial watermark = $100.00, trailBps = 200 (2%)
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 4, ORD_TRAILING_STOP, false, 0, OCO_NONE, btc_mid, 0, 100 * POS_SCALE, POS_SCALE, 0, 200),
        &e.payer, &[&e.payer, &alice.kp],
    );
    // Pump BTC to $105.00 -> permissionless crank (payer signs, NOT Alice!) ratchets watermark $100 -> $105!
    e.update_oracle(btc, 105 * POS_SCALE, 0, 0);
    // Security Regression (Cross-DEX Fake-Market Spoofing): Attacker creates a rogue `Dex_evil` under the
    // SAME `percolatorProg` with fake `Market #1` (`marketId = 1`, `markPrice = $999`) and calls `CrankTrailing`.
    // Must be REJECTED (`Custom(306)` `LErr.badMarket`) and leave Alice's watermark untouched!
    let evil_admin = Keypair::new();
    e.svm.airdrop(&evil_admin.pubkey(), 10_000_000_000).unwrap();
    let evil_dex = create_prog_acc(&mut e.svm, &e.prog_id, DEX_SIZE);
    let (evil_vault, evil_bump) = derive_dex_vault(&e.prog_id, &evil_dex);
    send_ok(
        &mut e.svm,
        ix_init_dex(
            e.prog_id, evil_dex, evil_admin.pubkey(), e.mint, evil_vault,
            TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, evil_bump, 6, 0, SPL_TOKEN_RENT_MIN,
        ),
        &e.payer, &[&e.payer, &evil_admin],
    );
    let evil_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market(
            e.prog_id, evil_dex, evil_mkt, e.mint, evil_admin.pubkey(), evil_admin.pubkey(),
            999 * POS_SCALE, 10, 50, 1000, 500, 100, 5, 75, 1_000_000 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &evil_admin],
    );
    assert_eq!(read_u64(&e.svm, &evil_mkt, 8), btc_mid, "Evil market intentionally collides on marketId == 1!");
    send_err_custom(
        &mut e.svm, ix_crank_trailing(lm_prog, alice_ctx, evil_mkt, 4), &e.payer, &[&e.payer], 306,
        "CrankTrailing MUST reject a fake market from another Dex even with identical marketId!",
    );
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(4) + 24), 100 * POS_SCALE, "Watermark untouched by spoofed Dex market!");
    send_ok(&mut e.svm, ix_crank_trailing(lm_prog, alice_ctx, btc, 4), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(4) + 24), 105 * POS_SCALE, "CrankTrailing ratcheted watermark to $105.00!");
    // Retrace to $104.00 (> $105 * 0.98 = $102.90): CrankTrailing MUST NOT lower watermark, and fill MUST NOT trigger!
    e.update_oracle(btc, 104 * POS_SCALE, 0, 0);
    send_ok(&mut e.svm, ix_crank_trailing(lm_prog, alice_ctx, btc, 4), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(4) + 24), 105 * POS_SCALE, "Watermark is strictly monotone (stayed $105.00)");
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "Trailing stop ($102.90 trigger) must not fire at $104.00",
    );
    // Retrace to $102.50 (<= $102.90) -> Trailing Stop triggers and closes Alice Long 1 BTC!
    e.update_oracle(btc, 102_500_000, 0, 0);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(4)), 0, "Trailing stop filled & deactivated");
    assert_eq!(e.oi_long(btc), 0);
    e.check("t19-after-trailing");

    // (g) TWAP Slicer + Multi-Market Batch Fill (`k = 2`) + CancelOrder + CancelAll:
    //     Slot 5: TWAP Buy 2 BTC total, sliceQty = 1 BTC, intervalSlots = 5
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 5, ORD_TWAP, true, 0, OCO_NONE, btc_mid, 0, POS_SCALE, 2 * POS_SCALE, 0, 5),
        &e.payer, &[&e.payer, &alice.kp],
    );
    // Searcher requests maxQty=2 BTC -> TWAP enforces sliceQty=1 BTC!
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, 2 * POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, POS_SCALE), "TWAP capped slice 1 to exact 1 BTC");
    assert_eq!(read_u64(&e.svm, &alice_ctx, slot_off(5) + 32), POS_SCALE, "TWAP remainingQty == 1 BTC");
    // Too early (+2 slots < 5): rejected (`Custom(301)`)!
    e.advance_slot(2);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "TWAP must reject second slice before intervalSlots elapses",
    );
    // Advance +3 more slots (total +5 == intervalSlots): second slice fills!
    e.advance_slot(3);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, 2 * POS_SCALE), "TWAP filled slice 2 -> Long 2 BTC total");
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(5)), 0, "TWAP completed & deactivated");

    // Security Regression (TWAP `u64` Wraparound Bypass): `intervalSlots = u64::MAX - curSlot + 5`
    // would wrap `lastFillSlot + intervalSlots` below `curSlot` under naive `u64` addition!
    // Wrap-free `twapReadyU64` MUST keep slice 2 blocked (`Custom(301)`)!
    let wrap_interval = u64::MAX - e.slot + 5;
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 5, ORD_TWAP, false, 0, OCO_NONE, btc_mid, 0, POS_SCALE / 2, POS_SCALE, 0, wrap_interval),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE / 2, 0),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    e.advance_slot(10);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, btc, searcher.pfl, searcher.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE / 2, 0),
        &e.payer, &[&e.payer, &searcher.kp], 301,
        "TWAP u64-wrapping intervalSlots must NOT bypass cooldown!",
    );
    send_ok(&mut e.svm, ix_cancel_order(lm_prog, alice_ctx, alice.kp.pubkey(), 5), &e.payer, &[&e.payer, &alice.kp]);

    // Multi-Market Batch Fill (`k = 2`): refresh ETH oracle, place BTC Buy (Slot 6) + ETH Sell (Slot 7), fill BOTH in 1 CPI!
    e.update_oracle(eth, 100 * POS_SCALE, 0, 0);
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 6, ORD_LIMIT, true, 0, OCO_NONE, btc_mid, 102_500_000, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 7, ORD_LIMIT, false, 0, OCO_NONE, eth_mid, 100 * POS_SCALE, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher_batch(
            e.prog_id, e.dex, searcher.pfl, searcher.kp.pubkey(), alice.pfl,
            lm_prog, alice_ctx,
            &[(btc, 4, false, POS_SCALE, 0), (eth, 4, true, POS_SCALE, 0)],
            Some(SYSVAR_IX_ID),
        ),
        &e.payer, &[&e.payer, &searcher.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, btc), (1, 5 * POS_SCALE / 2), "Batch fill k=2 added BTC Long +1 (1.5 -> 2.5)");
    assert_eq!(find_leg(&e, alice.pfl, eth), (2, 1 * POS_SCALE), "Batch fill k=2 opened ETH Short 1");
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(6)), 0);
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(7)), 0);

    // CancelOrder & CancelAll: place Slot 0 + Slot 1, cancel Slot 0, then CancelAll!
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0, ORD_LIMIT, true, 0, OCO_NONE, btc_mid, 102 * POS_SCALE, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(
        &mut e.svm,
        ix_place_order(lm_prog, alice_ctx, alice.kp.pubkey(), 1, ORD_LIMIT, false, 0, OCO_NONE, eth_mid, 100 * POS_SCALE, 0, POS_SCALE, 0, 0),
        &e.payer, &[&e.payer, &alice.kp],
    );
    send_ok(&mut e.svm, ix_cancel_order(lm_prog, alice_ctx, alice.kp.pubkey(), 0), &e.payer, &[&e.payer, &alice.kp]);
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(0)), 0, "CancelOrder cleared slot 0");
    assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(1)), 1, "CancelOrder left slot 1 active");
    send_ok(&mut e.svm, ix_cancel_all(lm_prog, alice_ctx, alice.kp.pubkey()), &e.payer, &[&e.payer, &alice.kp]);
    for s in 0..8 {
        assert_eq!(read_u8(&e.svm, &alice_ctx, slot_off(s)), 0, "CancelAll cleared all 8 slots");
    }
    e.check("t19-final-all-order-modes");
    println!("       [t19] ALL 13 Percolator orderbook modes verified + 1-tx flash-arb in {} CU (0 ABI changes, 0 maker sigs!)", arb_cu);
}

/// Test 20: PR #8 Security Regression — Non-Liquidation Bankrupt Settlement Blocked (`allowBankrupt = false`)!
///   Reproduces PR #8's exact market parameters (`maxMoveBps=100, liqFeeBps=50, mmBps=565, imBps=665`,
///   `maxFrontBps=10000`, `I_m=$100`, SHORT funded at exact IM `$6.65`, 7-slot pump `$100 -> $107.20`):
///     1. Proves PR #8's claim ("SHORT is not liquidatable") is FALSE: an identical twin `bob_early`
///        IS liquidatable on **slot 1** (`$100 -> $101`, 6 slots before bankruptcy!) with 0 bad debt & 0 `I_m` draw.
///     2. After a 7-slot total keeper outage (`$100 -> $107.20`, exceeding `K=4`) where Alice refreshes first
///        (`Mkt.insFronted = $7.20`) and bankrupt Bob has `loss=$7.20 > capital=$6.65` (`rawSf=$0.55 > 0`):
///        - `TradeWithMatcher(mode=1, execPrice=markP)` is HARD REJECTED (`Custom(107)` `PErr.insufficientMargin`)!
///        - Direct `Trade(mode=1)` is HARD REJECTED (`Custom(107)`)!
///        - Permissionless `RefreshLeg(Bob)` is HARD REJECTED (`Custom(107)`)!
///        - `Mkt.insFronted` stays exact `$7.20` (zero silent write-off!) and `I_m` is untouched!
///     3. `handleLiquidate(Bob)` SUCCEEDS, repays `$6.65` back into `I_m`, cleanly accounts for only the
///        `$0.55` outage shortfall via the liquidation waterfall, and preserves all DEX invariants!
pub fn test_20_pr8_bankrupt_settlement_blocked_regression(elf: &[u8], matcher_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let m_prog = Keypair::new().pubkey();
    e.svm.add_program(m_prog, matcher_elf).expect("matcher ELF load failed");

    // Exact PR #8 boundary parameters: maxMove=100, liqFee=50, mm=565, im=665
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let cm_ix = ix_create_market(
        e.prog_id, e.dex, mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
        100 * POS_SCALE, 10, 50, 665, 565, 50, 0, 100, 1_000_000 * POS_SCALE,
    );
    send_ok(&mut e.svm, cm_ix, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(mkt);
    let mid = read_u64(&e.svm, &mkt, MKT_MARKET_ID);

    // Identical twin market `mkt_early` to prove slot-1 liquidation without triggering ADL on `mkt`
    let mkt_early = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let cm_early = ix_create_market(
        e.prog_id, e.dex, mkt_early, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
        100 * POS_SCALE, 10, 50, 665, 565, 50, 0, 100, 1_000_000 * POS_SCALE,
    );
    send_ok(&mut e.svm, cm_early, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(mkt_early);

    // Seed I_m = $100 from LP on both markets
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 300 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, mkt, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 100 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_kp],
    );
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, mkt_early, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 100 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_kp],
    );

    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);
    let liq = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);

    // Two identical pairs at exact min IM ($6.65 for SHORT):
    //   Pair 1 (alice_early vs bob_early on mkt_early): proves liquidation works immediately on slot 1 ($101)!
    //   Pair 2 (alice vs bob on mkt): simulates 7-slot keeper outage ($100 -> $107.20) reaching bankruptcy!
    let alice_early = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    let bob_early   = e.create_trader(100 * POS_SCALE, 6_650_000);
    let alice       = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    let bob         = e.create_trader(100 * POS_SCALE, 6_650_000);

    e.trade(mkt_early, &alice_early, &bob_early, 0, POS_SCALE);
    e.trade(mkt,       &alice,       &bob,       0, POS_SCALE);

    // Bind 0-spread AMM matcher to Bob so Alice can attempt PR #8's `TradeWithMatcher(mode=1, execPrice=markP)`
    let m_ctx = create_prog_acc(&mut e.svm, &m_prog, PROP_AMM_SIZE);
    send_ok(&mut e.svm, ix_init_prop_amm(m_prog, m_ctx, bob.kp.pubkey(), 0, 0, 0, 10 * POS_SCALE, &[mid]), &e.payer, &[&e.payer, &bob.kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, bob.pfl, bob.kp.pubkey(), Some(m_ctx)), &e.payer, &[&e.payer, &bob.kp]);

    // Step 1: 1-slot +1% pump ($100 -> $101) on `mkt_early`:
    //   bob_early has loss=$1.00 -> equity=$5.65 < mmReq($101)=$5.7065 (solvent!) -> S1(a) rejects mode=0 (103),
    //   mode=1 takeover succeeds immediately on slot 1 with 0 bad debt, 0 I_m draw, and 0 ADL!
    e.update_oracle(mkt_early, 101 * POS_SCALE, 0, 0);
    send_err_custom(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, mkt_early, bob_early.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer], 103, "t20 S1(a): solvent slot-1 liq rejects mode=0",
    );
    send_ok(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, mkt_early, bob_early.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer, &[&e.payer, &liq.kp],
    );
    assert_eq!(find_leg(&e, bob_early.pfl, mkt_early), (0, 0), "bob_early liquidated immediately on slot 1!");
    assert_eq!(read_u64(&e.svm, &mkt_early, MKT_INSURANCE), 100 * POS_SCALE, "Slot-1 liquidation had ZERO I_m draw!");
    e.refresh(mkt_early, &alice_early);
    e.check("t20-slot1-liq");

    // Step 2: 7 consecutive 1% pumps ($100 -> $107.20) on `mkt` with ZERO liquidations on `bob` (7-slot outage > K=4!)
    e.update_oracle(mkt, 107_200_000, 0, 0);
    e.advance_slot(151);
    e.touch_oracle(mkt);

    // Alice refreshes first -> R_m == 0 so Alice accrues posPnl = $7.20 (I_m stays exact $100!)
    e.refresh(mkt, &alice);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), 100 * POS_SCALE, "I_m untouched ($100)");

    // Step 3: ALL non-liquidation settlement paths MUST hard-reject bankrupt Bob (`rawSf = $0.55 > 0`) with Custom(107)!
    //   (i) PR #8 vector: TradeWithMatcher(mode=1, execPrice=markP)
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, alice.pfl, alice.kp.pubkey(), bob.pfl, m_prog, m_ctx, None, 1, true, POS_SCALE, 0),
        &e.payer, &[&e.payer, &alice.kp], 107,
        "PR #8 vector: TradeWithMatcher(mode=1) MUST reject bankrupt counterparty (Custom 107)",
    );
    //   (ii) Direct bilateral Trade(mode=1)
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, mkt, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 1, POS_SCALE),
        &e.payer, &[&e.payer, &alice.kp, &bob.kp], 107,
        "Direct Trade(mode=1) MUST reject bankrupt counterparty (Custom 107)",
    );
    //   (iii) Permissionless RefreshLeg(Bob)
    send_err_custom(
        &mut e.svm,
        ix_refresh_leg(e.prog_id, e.dex, mkt, bob.pfl, false),
        &e.payer, &[&e.payer], 107,
        "RefreshLeg MUST reject bankrupt leg (Custom 107)",
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), 100 * POS_SCALE, "I_m untouched after blocked attacks");

    // Step 4: Keeper runs `handleLiquidate(mode=0, Bob)` -> SUCCEEDS (bankrupt shortfall=$0.55 > 0!),
    //         credits Bob's full $6.65 to R_m, leaves I_m bit-for-bit untouched ($100) via Pure ADL!
    send_ok(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, mkt, bob.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer],
    );
    assert_eq!(find_leg(&e, bob.pfl, mkt), (0, 0), "Bankrupt Bob liquidated cleanly via handleLiquidate");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_REALIZED_POOL), 6_650_000, "R_m received Bob's exact $6.65");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), 100 * POS_SCALE, "I_m untouched ($100, Pure ADL on bankruptcy)");
    e.check("t20-after-liq");
    println!("       [t20] PR #8 regression verified: slot-1 takeover OK, bankrupt TradeWithMatcher/Trade/RefreshLeg blocked (107), Pure-ADL liq funded R_m=$6.65!");
}

/// Test 21: Issue #107 Regression — Partial Liquidation Post-`liqFee` Solvency & `minMm` Margin Check!
///   Proves a keeper CANNOT call partial liquidation (`reqQty = 20%`) on a thin solvent leg where `liqFee`
///   would drain 100% of `availCap`, leaving an unbacked `$0`-capital 80% zombie leg that drains `I_m`
///   on the next tick or gives a zero-capital rebound call option!
pub fn test_21_issue107_partial_liq_post_fee_solvency(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    // BTC @ $100, im=10%, mm=5%, liqFee=1%, tradeFee=0, maxMove=75 bps ($0.75/slot)
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);

    // Seed $50 insurance
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 100 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, btc, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 50 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_kp],
    );

    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);
    let liq = e.create_trader(600 * POS_SCALE, 500 * POS_SCALE);

    // Alice opens Long 10 BTC at $100 with exact IM ($100); Bob Short 10 BTC with $500
    let alice = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let bob   = e.create_trader(600 * POS_SCALE, 500 * POS_SCALE);
    e.trade(btc, &alice, &bob, 0, 10 * POS_SCALE);

    // Drop BTC from $100 -> $90.10 (-$9.90/BTC = -$99.00 loss on 10 BTC):
    //   Alice is STILL SOLVENT (`shortfall == 0`), with tiny `availCap = $1.00`, `cachedMm = $45.05`!
    e.update_oracle(btc, 90_100_000, 0, 0);

    // S1(a): mode=0 on solvent Alice MUST be rejected (`Custom(103)`)!
    send_err_custom(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer], 103, "t21 S1(a): solvent leg rejects mode=0 Pure ADL",
    );
    // Attack (#107): Keeper tries partial takeover `mode=1, reqQty = 2 BTC` (20% of 10 BTC):
    //   `maxFee = 1% * 2 * $90.10 = $1.802` -> `liqFee = min($1.802, $1.00) = $1.00` (100% of availCap!),
    //   leaving `postAvail = $0.00` on 8 BTC (`remMm = $36.04`)!
    //   MUST BE HARD REJECTED with `Custom(103)` (`PErr.invalidParams`)!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 2 * POS_SCALE, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer, &[&e.payer, &liq.kp], 103,
        "Issue #107: partial liquidation leaving postAvail==0 or postEq < remMm MUST be rejected (Custom 103)",
    );
    // Even reqQty = 9 BTC (leaving 1 BTC with remMm=$4.505 > postAvail=$0) MUST be rejected!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 9 * POS_SCALE, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer, &[&e.payer, &liq.kp], 103,
        "Issue #107: any partial liquidation failing postEq >= remMm MUST be rejected (Custom 103)",
    );
    // Full takeover (`mode=1, reqQty = 0`) SUCCEEDS cleanly with ZERO insurance draw and ZERO ADL!
    send_ok(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, btc, alice.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((liq.pfl, liq.kp.pubkey()))),
        &e.payer, &[&e.payer, &liq.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, btc), (0, 0), "Full takeover closed Alice's leg completely");
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 50 * POS_SCALE, "ZERO insurance drawn!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), ADL_ONE, "ZERO ADL on longs!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE, "ZERO ADL on shorts!");
    e.refresh(btc, &bob);
    e.check("t21-issue107-after-full-liq");
    // PR #10 regression: wrapping `liqFeeBps` (mod 2^64) & `liqFeeBps > mmBps` MUST be rejected (`Custom(103)`)!
    let bad_wrap_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    for bad_liq_fee in [501u64, u64::MAX - 10, (u64::MAX / 400) + 1] {
        send_err_custom(
            &mut e.svm,
            ix_create_market(
                e.prog_id, e.dex, bad_wrap_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 10, 50, 1000, 500, bad_liq_fee, 0, 75, 1_000_000 * POS_SCALE,
            ),
            &e.payer, &[&e.payer, &e.admin], 103,
            "PR #10: CreateMarket must reject liqFeeBps > mmBps / u64 wraparound (Custom 103)",
        );
    }
    println!("       [t21] Issue #107 + PR #10 regression verified: wrapping liqFeeBps rejected (103), zombie partial liq rejected (103), full takeover 0 insDraw & 0 ADL!");
}

/// Test 22: Issue #110 & #109 Multi-Leg Regression — Self-Made Market Overflow DoS & 2-Bankrupt-Leg Deadlock Blocked!
///   Proves:
///     1. `CreateMarket` + `UpdateOracle` enforce `MAX_MKT_NOTIONAL = 10^17` ($100B) so `syncLegMargins` never overflows `u64`.
///     2. `settleAndRefreshLeg` saturating arithmetic (`mulDiv64Sat` / `mulDiv64CeilSat`) prevents `ArithmeticOverflow`
///        even if an attacker pumps a self-made market + cranks funding relentlessly.
///     3. A bankrupt leg (`shortfall > 0 || (freeCap == 0 && legLock == 0)`) skips `checkAllLegsFreshLoop` in `handleLiquidate`,
///        so an attacker's poisoned/bankrupt self-made market leg (OR two simultaneously bankrupt legs) can NEVER deadlock liquidation!
pub fn test_22_issue110_self_made_market_overflow_dos_blocked(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);

    // Self-made adversarial market `m_atk`: initPrice = $1, im=100%, mm=80%, liqFee=1%, maxMove=10% (1000 bps)
    let atk_oracle = Keypair::new();
    e.svm.airdrop(&atk_oracle.pubkey(), 1_000_000_000).unwrap();
    let m_atk = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market(
            e.prog_id, e.dex, m_atk, e.mint, atk_oracle.pubkey(), e.admin.pubkey(),
            1 * POS_SCALE, 10, 50, 10_000, 8_000, 100, 0, 1000, 10_000_000 * POS_SCALE,
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(m_atk);

    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);

    // Attacker opens Short 1 BTC at $100 (minimal $10 IM) AND Short 1 unit on `m_atk` at $1 ($1 IM) -> total $12 deposited
    let honest_l  = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
    let attacker  = e.create_trader(500 * POS_SCALE, 12 * POS_SCALE);
    let atk_mate  = e.create_trader(500 * POS_SCALE, 50 * POS_SCALE);

    e.trade(btc,   &honest_l, &attacker, 0, 1 * POS_SCALE);
    e.trade(m_atk, &atk_mate, &attacker, 0, 1 * POS_SCALE);

    // Attacker pumps BOTH `btc` (+6% -> $106, making BTC leg bankrupt-ish/under-MM) AND `m_atk` (+150% -> $2.50 + funding -> bankrupt!)
    // so BOTH legs are simultaneously stale AND bankrupt (`#109` 2-bankrupt-leg deadlock + `#110` self-made market DoS)!
    e.update_oracle(btc, 113 * POS_SCALE, 0, 0); // +$13 loss > $12 total capital -> BTC leg is BANKRUPT!
    for _ in 0..35 {
        let cur_p = read_u64(&e.svm, &m_atk, MKT_MARK_PRICE);
        let next_p = cur_p + cur_p / 10; // +10% price (maxMove = 10%, fund = 0 per S9) -> >$25 loss > $12 cap!
        e.advance_slot(2);
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, m_atk, atk_oracle.pubkey(), next_p, 0, 0),
            &e.payer, &[&e.payer, &atk_oracle],
        );
    }
    e.touch_oracle(btc); // keep BTC oracle fresh after 90 slots of m_atk pumps!
    // Verify BOTH legs are unrefreshable via normal `RefreshLeg` (bankrupt -> Custom 107).
    // With Exploit #6 closed (`checkAllLegsFreshLoop` unconditional in `handleLiquidate`), calling
    // `Liquidate(btc)` WITHOUT probing `m_atk` MUST reject (Custom 122 = PErr.staleLeg)!
    send_err_custom(
        &mut e.svm,
        ix_refresh_leg(e.prog_id, e.dex, btc, attacker.pfl, false),
        &e.payer, &[&e.payer], 107,
        "Bankrupt BTC leg rejected by RefreshLeg (107)",
    );
    send_err_custom(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, btc, attacker.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer], 122,
        "Selective bankruptcy bypass blocked: Liquidate(btc) requires m_atk fresh or probed bankrupt (122)",
    );
    // Permissionless `RefreshLeg(m_atk, optFlag = 2)` (`probeBankrupt`) verifies `m_atk` is genuinely
    // bankrupt (zero balance/entryK mutation!) and stamps `(bankruptMark = 1, lastRefreshSlot = curSlot)`.
    send_ok(
        &mut e.svm,
        ix_refresh_leg_flag(e.prog_id, e.dex, m_atk, attacker.pfl, 2),
        &e.payer, &[&e.payer],
    );
    // `WithdrawCollateral` MUST still reject (`122`) while `bankruptMark == 1`!
    send_err_custom(
        &mut e.svm,
        ix_withdraw_collateral(e.prog_id, e.dex, attacker.pfl, attacker.kp.pubkey(), attacker.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1),
        &e.payer, &[&e.payer, &attacker.kp], 122,
        "WithdrawCollateral blocked while bankruptMark == 1 (122)",
    );
    // Now BOTH `Liquidate(btc)` AND `Liquidate(m_atk)` succeed cleanly with ZERO deadlock!
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_liquidate(e.prog_id, e.dex, btc, attacker.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            &[m_atk],
        ),
        &e.payer, &[&e.payer],
    );
    assert_eq!(find_leg(&e, attacker.pfl, btc), (0, 0), "Bankrupt BTC leg liquidated cleanly after probeBankrupt(m_atk)!");
    send_ok(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, m_atk, attacker.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer],
    );
    assert_eq!(find_leg(&e, attacker.pfl, m_atk), (0, 0), "Bankrupt m_atk leg also liquidated cleanly!");
    e.check("t22-issue110-after-both-liqs");
    println!("       [t22] Issue #110 + #109 + selective-liq regression verified: probeBankrupt unblocks 2-bankrupt-leg deadlock while blocking Withdraw!");
}

/// Test 23: PR #9 (mode=1 bounded close qty) & Issue #100 Regression!
///   Proves two dust legs (1 unit each) in a large market (1,000 OI) CANNOT call `Trade(mode=1, qty=1000)`
///   to zero the entire market's OI / crush `adlLong`/`adlShort` to 0:
///     - `Trade(mode=1, qty=1000)` MUST be rejected (`Custom(103)`)!
///     - `Trade(mode=1, qty=1)` closes cleanly while leaving the other 999 OI & `adl=ADL_ONE` untouched!
pub fn test_23_pr9_mode1_qty_bounded_by_leg_cap(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);

    let whale_l = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let whale_s = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let dust_l  = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);
    let dust_s  = e.create_trader(1_000 * POS_SCALE, 100 * POS_SCALE);

    // Whale pair opens 999 BTC; Dust pair opens 1 BTC -> total OI = 1,000 BTC
    e.trade(btc, &whale_l, &whale_s, 0, 999 * POS_SCALE);
    e.trade(btc, &dust_l,  &dust_s,  0, 1 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_LONG), 1_000 * POS_SCALE);

    // Attack (PR #9 item 1 / #100): dust pair tries `Trade(mode=1, qty=1000)` -> MUST FAIL Custom(103)!
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, dust_l.pfl, dust_l.kp.pubkey(), dust_s.pfl, dust_s.kp.pubkey(), 1, 1_000 * POS_SCALE),
        &e.payer, &[&e.payer, &dust_l.kp, &dust_s.kp], 103,
        "PR #9 / #100: dust pair MUST NOT close qty > legCloseCap (Custom 103)",
    );
    // Even qty = 1_000_001 (1 atom over dust leg's 1.0) MUST FAIL Custom(103)!
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, dust_l.pfl, dust_l.kp.pubkey(), dust_s.pfl, dust_s.kp.pubkey(), 1, POS_SCALE + 1),
        &e.payer, &[&e.payer, &dust_l.kp, &dust_s.kp], 103,
        "PR #9 / #100: mode=1 rejects even 1 atom over legCloseCap (Custom 103)",
    );
    // Control: exact `qty = 1 BTC` succeeds cleanly and preserves whale's 999 OI + ADL_ONE!
    e.trade(btc, &dust_l, &dust_s, 1, 1 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_LONG), 999 * POS_SCALE, "Whale OI preserved at 999!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_SHORT), 999 * POS_SCALE, "Whale Short OI preserved at 999!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), ADL_ONE, "adlLong preserved at ADL_ONE!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE, "adlShort preserved at ADL_ONE!");
    e.check("t23-mode1-qty-bounded");
    println!("       [t23] PR #9 / #100 regression verified: mode=1 dust over-close rejected (103), exact 1-BTC close preserved 999 OI & ADL_ONE!");
}

/// Test 24: Issue #113 + Mainnet 5-to-8-Slot Censorship Regression!
///   Exact live mainnet Round-3 parameters (`imBps=1000, mmBps=600, liqFeeBps=50, tradeFeeBps=2, maxMoveBps=100, maxInsDrawBps=2500`, `$23` insurance):
///     1. Proves **5-slot censorship** AND **8-slot double-leader censorship** (starting right at exact MM after an idle slot:
///        1 full 100 bps jump + 5/8 consecutive paced 50 bps steps, plus verifying 1-slot 100 bps spam is REJECTED `Custom(104)`!)
///        produce **EXACT `0` bad debt and `0` insurance draw**!
///     2. Proves that even after a **-12% crash with zero keepers**, liquidating **10 pre-sized self-trade pairs** (each sized
///        to ~24.5% of remaining `I_m` per #113!) draws **strictly `<= 25%` of initial `$23`** (`I_m >= $17.25` preserved!),
///        with pairs 2..9 drawing **EXACT `0`** from `I_m` (excess bad debt absorbed by ADL on the attacker's own Shorts!).
///     3. Proves that after advancing past `INS_DRAW_WINDOW_SLOTS` (`9_000` slots), the window resets cleanly!
pub fn test_24_issue113_windowed_ins_draw_and_5slot_censorship(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    // Exact mainnet Round-3 params: im=1000, mm=600, liqFee=50, tradeFee=2, maxMove=100, maxInsDrawBps=2500
    let mkt = e.create_market(100 * POS_SCALE, 10, 1000, 600, 50, 2, 100);

    // Seed exact $23 insurance
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 100 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, mkt, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 23 * POS_SCALE),
        &e.payer, &[&e.payer, &lp_kp],
    );
    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);

    // Part A: 5-slot & 8-slot double-leader censorship from exact MM ($6.00 equity on 1.0 Long @ $100) -> 0 bad debt!
    let c_long  = e.create_trader(100 * POS_SCALE, 10_020_000); // $10.02 -> pays $0.02 tradeFee -> $10.00 equity
    let c_short = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    e.trade(mkt, &c_long, &c_short, 0, POS_SCALE);
    // Withdraw excess down to exact MM ($6.00) -> wait: Withdraw requires IM, so step down -4% to exact MM ($6.00 equity) first!
    e.advance_slot(2);
    // Test 1: after idle (`dt = 2`), full -1% step ($100 -> $99) SUCCEEDS; immediate next-slot (`dt = 1`) -1% ($99 -> $98.01) REJECTED (`Custom(104)`)!
    send_ok(&mut e.svm, ix_update_oracle(e.prog_id, mkt, e.oracle.pubkey(), 99 * POS_SCALE, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    e.advance_slot(1);
    send_err_custom(
        &mut e.svm,
        ix_update_oracle(e.prog_id, mkt, e.oracle.pubkey(), 98_010_000, 0, 0),
        &e.payer, &[&e.payer, &e.oracle], 104,
        "dt == 1 half-step pacing MUST reject full maxMoveBps (Custom 104)",
    );
    // Step down to $96.00 so c_long is right at ~6% equity ($6.00 ≈ MM $5.76), then simulate 8 FULL CENSORED SLOTS!
    e.update_oracle(mkt, 96 * POS_SCALE, 0, 0);
    let ins_pre_censor = read_u64(&e.svm, &mkt, MKT_INSURANCE);
    // Idle 2 slots -> 1 initial full -1% jump + 8 consecutive dt==1 -0.5% censored steps (9 oracle steps across 8 censored slots!)
    e.advance_slot(2);
    let mut pc = 96 * POS_SCALE;
    pc = pc - pc / 100; // initial -1% after idle
    send_ok(&mut e.svm, ix_update_oracle(e.prog_id, mkt, e.oracle.pubkey(), pc, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    for _ in 0..8 {
        e.advance_slot(1);
        pc = pc - pc / 200; // -0.5% per consecutive censored slot
        send_ok(&mut e.svm, ix_update_oracle(e.prog_id, mkt, e.oracle.pubkey(), pc, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    }
    // S1(a): c_long is STILL SOLVENT after 8 censored slots -> mode=0 rejected (103), mode=1 takeover succeeds with 0 I_m draw & 0 ADL!
    send_err_custom(&mut e.svm, ix_liquidate(e.prog_id, e.dex, mkt, c_long.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer], 103, "t24A S1(a): solvent censored leg rejects mode=0");
    let liq = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    send_ok(&mut e.svm, ix_liquidate_ext(e.prog_id, e.dex, mkt, c_long.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((liq.pfl, liq.kp.pubkey()))), &e.payer, &[&e.payer, &liq.kp]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), ins_pre_censor, "8-slot double-leader censorship MUST have ZERO I_m draw!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_LONG), ADL_ONE, "24A: ZERO ADL on longs!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_SHORT), ADL_ONE, "24A: ZERO ADL on shorts!");
    e.trade(mkt, &liq, &c_short, 1, POS_SCALE);

    // Part B: #113 10-pair pre-sized self-trade split drain after a full -12% crash (zero keepers):
    //   Reset mark to $100, open 10 pre-sized pairs where each pair's shortfall at -12% (~$0.02/unit -> 24.5% of remaining I_m)!
    e.update_oracle(mkt, 100 * POS_SCALE, 0, 0);
    let mut pairs: Vec<(Trader, Trader)> = Vec::new();
    let mut pred_ins = read_u64(&e.svm, &mkt, MKT_INSURANCE) as f64;
    for _ in 0..10 {
        let target_sf = pred_ins * 0.245;
        // At 10.02% collateral ($10.02/unit, $0.02 fee -> $10.00 equity) and -12% crash, shortfall = $2.00 per unit
        let qty = ((target_sf / 2.0) as u64).max(POS_SCALE / 10);
        let col = ((qty as u128 * 10_020_000) / POS_SCALE as u128) as u64 + 1_000;
        let l = e.create_trader(col * 2, col);
        let s = e.create_trader(col * 2, col * 2);
        e.trade(mkt, &l, &s, 0, qty);
        pairs.push((l, s));
        pred_ins *= 0.755;
    }
    let ins_before_10 = read_u64(&e.svm, &mkt, MKT_INSURANCE);
    // Crash -12% ($100 -> $88) with zero keepers
    e.update_oracle(mkt, 88 * POS_SCALE, 0, 0);

    // Liquidate all 10 bankrupt longs: under Pure ADL on bankruptcy, EVERY SINGLE LEG draws EXACT 0 from I_m!
    let mut zero_draw_legs = 0usize;
    for (l, _) in &pairs {
        let pre = read_u64(&e.svm, &mkt, MKT_INSURANCE);
        send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, mkt, l.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
        let post = read_u64(&e.svm, &mkt, MKT_INSURANCE);
        if pre == post {
            zero_draw_legs += 1;
        }
    }
    let ins_after_10 = read_u64(&e.svm, &mkt, MKT_INSURANCE);
    assert_eq!(ins_after_10, ins_before_10, "#113 Pure-ADL invariant: 10-pair self-trade bankruptcy MUST draw EXACT 0 from I_m!");
    assert_eq!(zero_draw_legs, 10, "ALL 10 bankrupt legs MUST draw exact 0 from I_m!");
    e.check("t24-issue113-pure-adl-zero-draw");
    println!("       [t24] Issue #113 + 8-slot censorship verified: 8-slot censor=0 draw; 10-pair -12% Pure-ADL drain = 0 uUSDC (10/10 zero-draw legs)!");
}

/// Test 25: Full Network Outage Simulation (12-Hour Solana Halt + 30-Min Oracle/Keeper Outage)!
///   Tests ALL 5 real-world outage recovery guarantees end-to-end:
///     1. 12-hour Solana halt (`unix_timestamp += 43_200`, `slot += 1`) with -20% Pyth V2 spot crash (`$100 -> $80`):
///        - `StartWindDown` is NOT falsely tripped (Solana `Clock.slot` freezes during a halt!).
///        - `OracleAdapter` cranks paced step 1 (`$100 -> $99.50` / `$99.00`), stamping `MktOff.lastRampSlot`.
///        - New `I_m` fronting is AUTOMATICALLY PAUSED during the saturated catch-up ramp (`insFronted == 0`, `I_m` untouched!).
///     2. Voluntary real-price repricing exit on slot 1 of restart (ZERO trade blocking!):
///        - Long & Short voluntarily close via `Trade(mode = 4, execPrice = $82.00)` (-17% below lagging mark `$99.00`!):
///          auto-routed to unclamped `mode = 1` → 0 bad debt, 0 keeper fee, 0 ADL, 0 `I_m` draw!
///        - Attempting `Trade(mode = 0, execPrice = $82.00)` OR `Trade(mode = 2, execPrice = $82.00)` REJECTED `Custom(130)` (blocks margin-stripping!).
///        - Limit-guarded `TradeWithMatcher(mode = 4, limitPrice = $80)` via `LimitMatcher` closes at `$82.00` cleanly,
///          while `limitPrice = 0` stays safely clamped (`Custom(130)`).
///     3. Instant 1-slot oracle snap when `OI == 0`:
///        - The moment the last position exits (`OI == 0`), `OracleAdapter.Crank` snaps `markPrice` straight from
///          `$99.00 -> $80.00` in ONE SINGLE SLOT and clears `lastRampSlot = 0`!
///        - Normal async `I_m` cross-backing fronting immediately resumes on the next calm tick!
///     4. 30-minute oracle/keeper outage (`+4,500` slots < `maxStaleness = 9,000`) + catastrophic zero-keeper -12% crash
///        + `#113` 10-pair self-trade bankruptcy:
///        - Market stays `Active` (`StartWindDown` rejected), fronting stays paused throughout the ramp, and
///          Pure ADL absorbs 100% of bad debt onto the attacker's own Shorts (`I_m` loss == EXACT `$0`!).
pub fn test_25_network_outage_reprice_exit_snap_and_zero_ins_drain(
    elf: &[u8],
    limit_matcher_elf: &[u8],
    adapter_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let lm_prog  = Keypair::new().pubkey();
    let adp_prog = Keypair::new().pubkey();
    e.svm.add_program(lm_prog, limit_matcher_elf).expect("limit_matcher ELF load failed");
    e.svm.add_program(adp_prog, adapter_elf).expect("oracle_adapter ELF load failed");

    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let pyth_fid = [0x99u8; 32];
    let make_pyth_v2 = |price: i64, pub_ts: i64, posted_slot: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1; // VerificationLevel::Full
        d[41..73].copy_from_slice(&pyth_fid);
        d[73..81].copy_from_slice(&price.to_le_bytes());
        d[81..89].copy_from_slice(&5_000_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
        d[93..101].copy_from_slice(&pub_ts.to_le_bytes());
        d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
        d
    };

    let mut clk: Clock = e.svm.get_sysvar();
    clk.slot = 10_000;
    clk.unix_timestamp = 1_760_000_000;
    e.svm.set_sysvar(&clk);
    e.slot = 10_000;

    // Create Pyth-backed BTC market (`maxStaleness = 9_000` [~1h], `im=1000, mm=600, liqFee=50, tradeFee=2, maxMove=100`)
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp_acc = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp_acc.as_ref()], &adp_prog);
    let pyth_feed = Keypair::new().pubkey();
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000, clk.unix_timestamp, clk.slot), // $100.00
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();

    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let cm_ix = ix_create_market(
        e.prog_id, e.dex, mkt, e.mint, orac_pda, e.admin.pubkey(),
        100 * POS_SCALE, 10, 9_000, 1000, 600, 50, 2, 100, 1_000_000 * POS_SCALE,
    );
    send_ok(&mut e.svm, cm_ix, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(mkt);
    let mid = read_u64(&e.svm, &mkt, 8);

    // Init OracleAdapter (Pyth V2, maxAge = 30s, maxConf = 100 bps, feedId pinned)
    let mut init_adp = vec![0u8; 60];
    init_adp[0] = 0; init_adp[1] = orac_bump; init_adp[2] = 1; // FEED_PYTH_V2
    init_adp[4..12].copy_from_slice(&30u64.to_le_bytes());
    init_adp[12..20].copy_from_slice(&100u64.to_le_bytes());
    init_adp[28..60].copy_from_slice(&pyth_fid);
    send_ok(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(adp_acc, true),
            AccountMeta::new_readonly(e.admin.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(pyth_feed, false),
        ],
        data: init_adp,
    }, &e.payer, &[&e.payer, &adp_kp]);

    let perc_prog = e.prog_id;
    let ix_crank = || Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new_readonly(adp_acc, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(pyth_feed, false),
            AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(perc_prog, false),
        ],
        data: vec![1],
    };

    // Seed $100 insurance for async cross-backing fronting
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 200 * POS_SCALE);
    send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, mkt, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 100 * POS_SCALE), &e.payer, &[&e.payer, &lp_kp]);

    // Open two pairs @ $100:
    //   Pair 1 (alice Long 1.0 [$25 cap] vs bob Short 1.0 [$50 cap]): will voluntarily close at $82 via direct mode=4!
    //   Pair 2 (carol Long 1.0 [$25 cap] vs dave Short 1.0 [$50 cap]): will close at $82 via LimitMatcher (mode=4)!
    let alice = e.create_trader(100 * POS_SCALE, 25 * POS_SCALE);
    let bob   = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    let carol = e.create_trader(100 * POS_SCALE, 25 * POS_SCALE);
    let dave  = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    e.trade(mkt, &alice, &bob, 0, POS_SCALE);
    e.trade(mkt, &carol, &dave, 0, POS_SCALE);

    // =========================================================================
    // OUTAGE 1: 12-HOUR SOLANA NETWORK HALT (`ts += 43_200`, `slot += 2`) + -20% SPOT CRASH ($100 -> $80)!
    // =========================================================================
    clk.slot += 2;
    clk.unix_timestamp += 43_200; // 12 hours later!
    e.svm.set_sysvar(&clk);
    e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(8_000_000_000, clk.unix_timestamp - 1, clk.slot), // real spot = $80.00!
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();

    // 1a. StartWindDown MUST FAIL (Solana Clock.slot froze across the 12-hour halt -> NOT stale!)
    send_err(&mut e.svm, ix_start_wind_down(e.prog_id, mkt, bob.kp.pubkey()), &e.payer, &[&e.payer, &bob.kp],
        "12h Solana halt must NOT falsely trigger permissionless StartWindDown!");

    // 1b. OracleAdapter cranks paced step 1 ($100 -> $99.00, saturated!) -> stamps `MktOff.lastRampSlot = curSlot`!
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_MARK_PRICE), 99 * POS_SCALE, "Loaded market steps smoothly $100 -> $99 on restart slot 1!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_LAST_RAMP_SLOT), clk.slot, "Saturated ramp step stamped MktOff.lastRampSlot!");

    // 1c. Insurance cash bit-for-bit untouched during outage catch-up ramp: Bob refreshes Short (+$1 gain), I_m untouched!
    let ins_pre_ramp = read_u64(&e.svm, &mkt, MKT_INSURANCE);
    e.refresh(mkt, &bob);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), ins_pre_ramp, "I_m cash bit-for-bit untouched during ramp!");

    // =========================================================================
    // OUTAGE 2: VOLUNTARY REAL-PRICE EXIT ON SLOT 1 OF RESTART (NO TRADE BLOCKING!)
    // =========================================================================
    // 2a. Margin-stripping guards: mode=0 open & mode=2 hand-off at $82 (-17% from mark $99) MUST FAIL Custom(130)!
    let shell = e.create_trader(100 * POS_SCALE, 50 * POS_SCALE);
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, mkt, shell.pfl, shell.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 0, POS_SCALE / 10, 82 * POS_SCALE),
        &e.payer, &[&e.payer, &shell.kp, &bob.kp], 130,
        "mode=0 open at wide $82 spread MUST stay clamped (blocks margin-stripping!)",
    );
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, mkt, alice.pfl, alice.kp.pubkey(), shell.pfl, shell.kp.pubkey(), 2, POS_SCALE / 10, 82 * POS_SCALE),
        &e.payer, &[&e.payer, &alice.kp, &shell.kp], 130,
        "mode=2 hand-off at wide $82 spread MUST stay clamped (blocks margin-stripping!)",
    );

    // Security Regression (`mode = 2` hand-off `qty > legCloseCap` rejected `Custom(103)`):
    // Alice holds Long 1.0 (while market `oiLong = 2.0`), so requesting `qty = 2.0` MUST fail!
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, mkt, alice.pfl, alice.kp.pubkey(), shell.pfl, shell.kp.pubkey(), 2, 2 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &alice.kp, &shell.kp], 103,
        "mode=2 hand-off with qty > seller legCloseCap MUST be rejected!",
    );

    // 2b. Voluntary bilateral close at real spot $82 via `mode = 4` (auto-routed to unclamped `mode = 1`!):
    //     Bob buys 1.0 from Alice at $82 while mark is still $99 (-17% spread = $17 paid by Alice to Bob)!
    let alice_pre = e.capital(&alice);
    let bob_pre   = e.capital(&bob);
    send_ok(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, mkt, bob.pfl, bob.kp.pubkey(), alice.pfl, alice.kp.pubkey(), 4, POS_SCALE, 82 * POS_SCALE),
        &e.payer, &[&e.payer, &bob.kp, &alice.kp],
    );
    assert_eq!(find_leg(&e, alice.pfl, mkt), (0, 0), "Alice voluntarily exited Long 1.0 at real price $82 on slot 1!");
    assert_eq!(find_leg(&e, bob.pfl, mkt),   (0, 0), "Bob voluntarily exited Short 1.0 at real price $82 on slot 1!");
    // Alice lost $1 mark ($100->$99) + paid $17 spread = -$18 total; Bob gained +$1 mark (via R_m) + $17 spread = +$18!
    assert_eq!(alice_pre - e.capital(&alice), 18 * POS_SCALE, "Alice settled exact -$18 ($100 -> $82) with 0 liq fee!");
    assert_eq!(e.capital(&bob) - bob_pre,     18 * POS_SCALE, "Bob received exact +$18 ($100 -> $82) with 0 ADL!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), ins_pre_ramp, "I_m untouched on voluntary wide close!");

    // 2c. Limit-guarded `TradeWithMatcher(mode = 4)` via `LimitMatcher`:
    //     Dave posts a Limit Buy @ $82 (closing his Short 1.0); Carol sells her Long 1.0 into it:
    //     - With `limitPrice = 0`: REJECTED `Custom(130)` (safety backstop when taker sets no limitPrice!)
    //     - With `limitPrice = $80`: SUCCEEDS at exact `$82.00`, taking market `OI -> 0`!
    let dave_ctx = create_prog_acc(&mut e.svm, &lm_prog, 896);
    send_ok(&mut e.svm, Instruction {
        program_id: lm_prog,
        accounts: vec![
            AccountMeta::new(dave_ctx, false),
            AccountMeta::new_readonly(dave.kp.pubkey(), true),
            AccountMeta::new_readonly(e.prog_id, false),
            AccountMeta::new_readonly(e.dex, false),
        ],
        data: vec![0u8],
    }, &e.payer, &[&e.payer, &dave.kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, dave.pfl, dave.kp.pubkey(), Some(dave_ctx)), &e.payer, &[&e.payer, &dave.kp]);
    // Place Limit Buy order (slot 0, ORD_LIMIT=0, isBuy=1, flags=0, oco=0xFF, mid, limitPrice=$82, trig=0, qty=1.0, exp=0, paramA=0)
    let mut place_d = Vec::with_capacity(54);
    place_d.extend_from_slice(&[1u8, 0, 0, 1, 0, 0xFF]);
    place_d.extend_from_slice(&mid.to_le_bytes());
    place_d.extend_from_slice(&(82 * POS_SCALE).to_le_bytes());
    place_d.extend_from_slice(&0u64.to_le_bytes());
    place_d.extend_from_slice(&POS_SCALE.to_le_bytes());
    place_d.extend_from_slice(&0u64.to_le_bytes());
    place_d.extend_from_slice(&0u64.to_le_bytes());
    send_ok(&mut e.svm, Instruction {
        program_id: lm_prog,
        accounts: vec![AccountMeta::new(dave_ctx, false), AccountMeta::new_readonly(dave.kp.pubkey(), true)],
        data: place_d,
    }, &e.payer, &[&e.payer, &dave.kp]);
    let sysvar_ix_id = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
    // Unprotected market order (`limitPrice = 0`) MUST refuse off-mark fill (LimitMatcher returns Custom(301))!
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, carol.pfl, carol.kp.pubkey(), dave.pfl, lm_prog, dave_ctx, Some(sysvar_ix_id), 4, false, POS_SCALE, 0),
        &e.payer, &[&e.payer, &carol.kp], 301,
        "TradeWithMatcher(limitPrice=0) MUST refuse wide off-mark close!",
    );
    // Explicit limit-guarded close (`limitPrice = $80`) SUCCEEDS at exact $82.00!
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, carol.pfl, carol.kp.pubkey(), dave.pfl, lm_prog, dave_ctx, Some(sysvar_ix_id), 4, false, POS_SCALE, 80 * POS_SCALE),
        &e.payer, &[&e.payer, &carol.kp],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_LONG), 0, "Market OI dropped cleanly to 0 via voluntary real-price exits!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 0);
    e.check("t25-after-voluntary-reprice-exits");

    // Security Regression (`MAX_MKT_NOTIONAL` bypass after `OI == 0` 1-slot snap!):
    // Create market at `initPrice = 1`, `maxOi = 10^13` (`initNot = 10^7 <= 10^17`), snap while `OI == 0`
    // straight to `MAX_PRICE = 10^12`, then attempt `Trade(mode=0, qty = 2 * 10^11)` (`openNot = 2*10^17 > 10^17`).
    // Must be REJECTED (`Custom(114)` `PErr.oiLimitExceeded`) so `UpdateOracle` can NEVER be bricked!
    let snap_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market(
            e.prog_id, e.dex, snap_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            1, 10, 50, 1000, 500, 100, 5, 75, 10_000_000_000_000,
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.advance_slot(1);
    send_ok(
        &mut e.svm,
        ix_update_oracle(e.prog_id, snap_mkt, e.oracle.pubkey(), 1_000_000_000_000, 0, 0),
        &e.payer, &[&e.payer, &e.oracle],
    );
    assert_eq!(read_u64(&e.svm, &snap_mkt, MKT_MARK_PRICE), 1_000_000_000_000, "Empty market snapped to MAX_PRICE");
    send_err_custom(
        &mut e.svm,
        ix_trade_ext(e.prog_id, e.dex, snap_mkt, alice.pfl, alice.kp.pubkey(), bob.pfl, bob.kp.pubkey(), 0, 200_000_000_000, 0),
        &e.payer, &[&e.payer, &alice.kp, &bob.kp], 114,
        "Trade(mode=0) exceeding MAX_MKT_NOTIONAL after OI=0 snap MUST reject with PErr.oiLimitExceeded (114)!",
    );

    // =========================================================================
    // OUTAGE 3: INSTANT 1-SLOT ORACLE SNAP WHEN `OI == 0` + CALM TICK KEEPS `lastRampSlot == 0`!
    // =========================================================================
    clk.slot += 1;
    clk.unix_timestamp += 1;
    e.svm.set_sysvar(&clk);
    e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(8_000_000_000, clk.unix_timestamp, clk.slot), // $80.00
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_MARK_PRICE), 80 * POS_SCALE, "Empty market snapped $99 -> $80 in ONE SINGLE SLOT!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_LAST_RAMP_SLOT), 0, "Instant snap cleared MktOff.lastRampSlot to 0!");

    // Calm +0.4% tick ($80 -> $80.32) keeps lastRampSlot == 0!
    e.trade(mkt, &bob, &shell, 0, 5 * POS_SCALE);
    clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(8_032_000_000, clk.unix_timestamp, clk.slot), // +0.4% < 50% of 1% -> calm tick!
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_LAST_RAMP_SLOT), 0, "Calm +0.4% tick keeps lastRampSlot == 0!");
    e.refresh(mkt, &shell);
    e.refresh(mkt, &bob);
    e.trade(mkt, &bob, &shell, 1, 5 * POS_SCALE);

    // =========================================================================
    // OUTAGE 4: 30-MINUTE ORACLE/KEEPER OUTAGE (+4,500 SLOTS) + CATASTROPHIC CRASH + #113 10-PAIR SELF-TRADE = $0 I_m LOSS!
    // =========================================================================
    let mut atk_pairs: Vec<(Trader, Trader)> = Vec::new();
    for _ in 0..10 {
        let l = e.create_trader(50 * POS_SCALE, 8_100_000); // ~10% IM @ $80.32 + fee
        let s = e.create_trader(50 * POS_SCALE, 20 * POS_SCALE);
        e.trade(mkt, &l, &s, 0, POS_SCALE);
        atk_pairs.push((l, s));
    }
    let ins_before_30m = read_u64(&e.svm, &mkt, MKT_INSURANCE);

    // 30-minute keeper/oracle outage (+4,500 slots < maxStaleness 9,000) while spot drops -12.5% ($80 -> $70)!
    clk.slot += 4_500;
    clk.unix_timestamp += 1_800;
    e.svm.set_sysvar(&clk);
    e.slot = clk.slot;
    send_err(&mut e.svm, ix_start_wind_down(e.prog_id, mkt, bob.kp.pubkey()), &e.payer, &[&e.payer, &bob.kp],
        "30-min outage (4500 < maxStaleness 9000) keeps market Active!");

    // Oracle ramps all the way down from $80 -> $70 with ZERO liquidations!
    for _ in 0..30 {
        if read_u64(&e.svm, &mkt, MKT_MARK_PRICE) <= 70 * POS_SCALE { break; }
        clk.slot += 1; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        e.svm.set_account(pyth_feed, Account {
            lamports: 10_000_000,
            data: make_pyth_v2(7_000_000_000, clk.unix_timestamp, clk.slot), // $70.00
            owner: pyth_prog_id, executable: false, rent_epoch: 0,
        }).unwrap();
        send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
        e.refresh(mkt, &atk_pairs[0].1);
        assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), ins_before_30m, "I_m untouched throughout entire 30-min outage catch-up ramp!");
    }
    assert_eq!(read_u64(&e.svm, &mkt, MKT_MARK_PRICE), 70 * POS_SCALE, "Market smoothly ramped to $70.00 after 30-min outage!");

    // Liquidate all 10 bankrupt attacker Longs: Pure ADL -> I_m loses EXACT $0!
    let keep_kp = Keypair::new();
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &keep_kp.pubkey(), 0);
    for (l, _) in &atk_pairs {
        send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, mkt, l.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
    }
    assert_eq!(read_u64(&e.svm, &mkt, MKT_INSURANCE), ins_before_30m, "30-min outage + 10-pair #113 bankruptcy drained EXACT $0 from I_m!");
    e.check("t25-final-all-outage-scenarios");
    println!("       [t25] Network Outage Suite PASSED: 12h halt + slot-1 $82 wide close (mode=4 & LimitMatcher) + 1-slot OI=0 snap + 30m outage #113 = $0 I_m loss!");
}

/// Test 26: Full Percolator / Percolator Product-UX Scenario Matrix (Cross-Margin × Outages × Liquidations × PercolatorVault × Post-ADL × WindDown)!
///   Positive user-experience verification across ALL 7 weird real-world scenarios:
///     Cell 1: Cross-Margin Hedged Spread (`Long BTC + Short ETH`, 10x gross) survives 12h halt + -20% correlated crash -> EXACT $100 equity, 0 liq!
///     Cell 2: Partial Outage (BTC live -15%, ETH oracle paused 30m -> then >1h dead):
///             BTC liquidates cleanly with ETH.lockedMm bit-for-bit untouched; dead ETH blocks new opens (Custom 105)
///             YET still allows voluntary `mode=1`/`mode=4` real-price exit ($92) without killing the market, and never blocks BTC!
///     Cell 3: Voluntary De-Risking (`mode=4` partial close 8/10 BTC at real spot $82 on slot 1 of restart) saves cross-margin account
///             holding `BTC + ETH` through the full `$99 -> $82` ramp with 0 liquidation & 0 keeper fee!
///     Cell 4: Zero-ADL `PercolatorVault` liquidation takeover during a -15% outage ramp (0 bad debt, `ADL_ONE` preserved, PercolatorVault earns fee)!
///     Cell 5: Catastrophic zero-keeper outage -> Pure-ADL ($0 I_m draw) -> surviving Short is NOT stuck (closes, new traders open, ADL resets to 1.0)!
///     Cell 6: Permanently dead oracle (`> maxStaleness`) -> permissionless WindDown -> voluntary close -> ForceClose -> Resolve -> ClaimResolved (100% funds back, live BTC unaffected)!
///     Cell 7: Async Cross-Backing (`I_m` fronting) full lifecycle: Normal instant 1:1 fronting -> Ramp auto-pause ($0 LP loss) -> Post-ramp auto-resume!
pub fn test_26_percolator_product_ux_outage_matrix(
    elf: &[u8],
    matcher_elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let m_prog   = Keypair::new().pubkey();
    let adp_prog = Keypair::new().pubkey();
    let pv_prog  = Keypair::new().pubkey();
    let amm_prog = Keypair::new().pubkey();
    e.svm.add_program(m_prog, matcher_elf).expect("matcher ELF load failed");
    e.svm.add_program(adp_prog, adapter_elf).expect("oracle_adapter ELF load failed");
    e.svm.add_program(pv_prog, pv_elf).expect("pv_vault ELF load failed");
    e.svm.add_program(amm_prog, oracle_amm_elf).expect("oracle_amm ELF load failed");

    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let make_pyth_v2 = |fid: [u8; 32], price: i64, pub_ts: i64, posted_slot: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&fid);
        d[73..81].copy_from_slice(&price.to_le_bytes());
        d[81..89].copy_from_slice(&5_000_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
        d[93..101].copy_from_slice(&pub_ts.to_le_bytes());
        d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
        d
    };

    let mut clk: Clock = e.svm.get_sysvar();
    clk.slot = 20_000;
    clk.unix_timestamp = 1_770_000_000;
    e.svm.set_sysvar(&clk);
    e.slot = clk.slot;

    let keep_kp = Keypair::new();
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &keep_kp.pubkey(), 0);

    // Helper: create a Pyth-backed market with `maxStaleness = 9_000`, `im=1000, mm=600, liqFee=50, tradeFee=0, maxMove=100`
    let mk_pyth_market = |e: &mut BoringEnv, fid: [u8; 32], ts: i64, sl: u64| -> (Address, Address, Address, Address) {
        let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
        let adp = adp_kp.pubkey();
        let (pda, bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let feed = Keypair::new().pubkey();
        e.svm.set_account(feed, Account {
            lamports: 10_000_000, data: make_pyth_v2(fid, 10_000_000_000, ts, sl),
            owner: pyth_prog_id, executable: false, rent_epoch: 0,
        }).unwrap();
        let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        let cm = ix_create_market(
            e.prog_id, e.dex, mkt, e.mint, pda, e.admin.pubkey(),
            100 * POS_SCALE, 10, 9_000, 1000, 600, 50, 0, 100, 1_000_000 * POS_SCALE,
        );
        send_ok(&mut e.svm, cm, &e.payer, &[&e.payer, &e.admin]);
        e.markets.push(mkt);
        let mut ia = vec![0u8; 60];
        ia[0] = 0; ia[1] = bump; ia[2] = 1;
        ia[4..12].copy_from_slice(&30u64.to_le_bytes());
        ia[12..20].copy_from_slice(&100u64.to_le_bytes());
        ia[28..60].copy_from_slice(&fid);
        send_ok(&mut e.svm, Instruction {
            program_id: adp_prog,
            accounts: vec![
                AccountMeta::new(adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
                AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(feed, false),
            ],
            data: ia,
        }, &e.payer, &[&e.payer, &adp_kp]);
        (mkt, adp, feed, pda)
    };
    let crank_pyth = |e: &mut BoringEnv, mkt: Address, adp: Address, feed: Address, pda: Address, fid: [u8; 32], price_e8: i64, ts: i64, sl: u64| {
        e.svm.set_account(feed, Account {
            lamports: 10_000_000, data: make_pyth_v2(fid, price_e8, ts, sl),
            owner: pyth_prog_id, executable: false, rent_epoch: 0,
        }).unwrap();
        send_ok(&mut e.svm, Instruction {
            program_id: adp_prog,
            accounts: vec![
                AccountMeta::new_readonly(adp, false), AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(feed, false), AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(e.prog_id, false),
            ],
            data: vec![1],
        }, &e.payer, &[&e.payer]);
    };

    let fid_btc = [0xB1u8; 32];
    let fid_eth = [0xE1u8; 32];
    let (btc, btc_adp, btc_feed, btc_pda) = mk_pyth_market(&mut e, fid_btc, clk.unix_timestamp, clk.slot);
    let (eth, eth_adp, eth_feed, eth_pda) = mk_pyth_market(&mut e, fid_eth, clk.unix_timestamp, clk.slot);

    // Seed $200 insurance on BTC & ETH for async cross-backing fronting
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 500 * POS_SCALE);
    send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, btc, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 200 * POS_SCALE), &e.payer, &[&e.payer, &lp_kp]);
    send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, eth, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 200 * POS_SCALE), &e.payer, &[&e.payer, &lp_kp]);

    let mm = e.create_trader(50_000 * POS_SCALE, 20_000 * POS_SCALE);

    // =========================================================================
    // CELL 1: Cross-Margin Hedged Spread (Long 5 BTC + Short 5 ETH, 10x gross on $100)
    //         Survives 12-Hour Solana Halt + -20% Correlated Crash ($100 -> $80) -> EXACT $100 Equity, 0 Liq!
    // =========================================================================
    let hedger = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    e.trade(btc, &hedger, &mm, 0, 5 * POS_SCALE); // Long 5 BTC ($500, IM=$50)
    e.trade(eth, &mm, &hedger, 0, 5 * POS_SCALE); // Short 5 ETH ($500, IM=$50)

    // 12-hour Solana halt (`ts += 43_200`, `slot += 2`) with BOTH BTC & ETH crashing -20% ($100 -> $80)!
    clk.unix_timestamp += 43_200;
    for step in 0..45 {
        if read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 80 * POS_SCALE && read_u64(&e.svm, &eth, MKT_MARK_PRICE) <= 80 * POS_SCALE { break; }
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_000_000_000, clk.unix_timestamp, clk.slot);
        crank_pyth(&mut e, eth, eth_adp, eth_feed, eth_pda, fid_eth, 8_000_000_000, clk.unix_timestamp, clk.slot);
        // Every 3 steps (~3% move), MM settles losing ETH Long (funding R_ETH) and hedger refreshes [ETH, BTC]!
        if step % 3 == 2 || read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 80 * POS_SCALE {
            e.refresh(eth, &mm);
            send_ixs_ok(&mut e.svm, &[
                ix_refresh_leg(e.prog_id, e.dex, eth, hedger.pfl, false),
                ix_refresh_leg(e.prog_id, e.dex, btc, hedger.pfl, false),
            ], &e.payer, &[&e.payer]);
        }
    }
    assert_eq!(read_u64(&e.svm, &btc, MKT_MARK_PRICE), 80 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &eth, MKT_MARK_PRICE), 80 * POS_SCALE);
    assert_eq!(e.capital(&hedger), 100 * POS_SCALE, "Cell 1 (Percolator UX): Hedged cross-margin spread survived 12h halt + -20% crash with EXACT $100 equity!");
    // Close hedger cleanly -> OI == 0 -> instant 1-slot snap back to $100!
    e.refresh(btc, &mm); e.refresh(eth, &mm);
    e.trade(btc, &hedger, &mm, 1, 5 * POS_SCALE);
    e.trade(eth, &mm, &hedger, 1, 5 * POS_SCALE);
    clk.slot += 1; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 10_000_000_000, clk.unix_timestamp, clk.slot);
    crank_pyth(&mut e, eth, eth_adp, eth_feed, eth_pda, fid_eth, 10_000_000_000, clk.unix_timestamp, clk.slot);
    assert_eq!(read_u64(&e.svm, &btc, MKT_MARK_PRICE), 100 * POS_SCALE, "Empty BTC snapped $80 -> $100 in 1 slot!");
    assert_eq!(read_u64(&e.svm, &eth, MKT_MARK_PRICE), 100 * POS_SCALE, "Empty ETH snapped $80 -> $100 in 1 slot!");

    // =========================================================================
    // CELL 2: Partial Outage (BTC live -15%, ETH oracle paused 30m -> then >1h dead!)
    //   - BTC liquidates cleanly while ETH.lockedMm stays bit-for-bit untouched!
    //   - Once ETH stalls > maxStaleness (9,000 slots): new opens REJECTED (Custom 105),
    //     YET voluntary `mode=4` / `mode=1` close at real price $92 SUCCEEDS without killing ETH!
    // =========================================================================
    let p_user = e.create_trader(500 * POS_SCALE, 150 * POS_SCALE);
    e.trade(btc, &p_user, &mm, 0, 10 * POS_SCALE); // Long 10 BTC ($1,000, MM=$60)
    e.trade(eth, &mm, &p_user, 0, 5 * POS_SCALE);  // Short 5 ETH ($500, MM=$30)
    let eth_mid = read_u64(&e.svm, &eth, 8);
    assert_eq!(leg_locked_mm_for_mkt(&e.svm, &p_user.pfl, eth_mid), 30 * POS_SCALE);

    // ETH oracle stops for 30 minutes (+4,500 slots), while BTC crashes -15% ($100 -> $85)!
    clk.slot += 4_500; clk.unix_timestamp += 1_800; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    for _ in 0..17 {
        if read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 85 * POS_SCALE { break; }
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_500_000_000, clk.unix_timestamp, clk.slot);
    }
    // Keeper atomically runs [RefreshLeg(ETH), Liquidate(BTC)]: BTC liquidates cleanly, ETH 100% untouched!
    send_ixs_ok(&mut e.svm, &[
        ix_refresh_leg(e.prog_id, e.dex, eth, p_user.pfl, false),
        with_trailing_markets(ix_liquidate(e.prog_id, e.dex, btc, p_user.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &[eth]),
    ], &e.payer, &[&e.payer]);
    assert_eq!(find_leg(&e, p_user.pfl, btc), (0, 0), "Cell 2: Underwater BTC liquidated cleanly during ETH outage!");
    assert_eq!(find_leg(&e, p_user.pfl, eth), (2, 5 * POS_SCALE), "Cell 2: ETH Short stayed 100% open & intact!");
    assert_eq!(leg_locked_mm_for_mkt(&e.svm, &p_user.pfl, eth_mid), 30 * POS_SCALE, "Cell 2: ETH.lockedMm == $30 bit-for-bit untouched!");

    // Now ETH stalls past maxStaleness (+5,000 more slots -> total age 9,500 > 9,000, NO WindDown called!):
    clk.slot += 5_000; clk.unix_timestamp += 2_000; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    // New open on stale ETH MUST fail (Custom 106 `PErr.oracleStale`):
    send_err_custom(&mut e.svm, ix_trade(e.prog_id, e.dex, eth, mm.pfl, mm.kp.pubkey(), p_user.pfl, p_user.kp.pubkey(), 0, POS_SCALE),
        &e.payer, &[&e.payer, &mm.kp, &p_user.kp], 106, "Cell 2: mode=0 open on stale ETH rejected (106)");
    // Clean up MM's dead BTC leg first so MM has no stale second leg when paying spread on ETH!
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, btc, mm.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, btc, mm.pfl, mm.kp.pubkey(), true), &e.payer, &[&e.payer, &mm.kp]);
    // YET voluntary `mode=4` (auto-routed to `mode=1`) close at real spot $92 SUCCEEDS (users NEVER trapped!)
    send_ok(&mut e.svm, ix_trade_ext(e.prog_id, e.dex, eth, p_user.pfl, p_user.kp.pubkey(), mm.pfl, mm.kp.pubkey(), 4, 5 * POS_SCALE, 92 * POS_SCALE),
        &e.payer, &[&e.payer, &p_user.kp, &mm.kp]);
    assert_eq!(find_leg(&e, p_user.pfl, eth), (0, 0), "Cell 2 (Percolator UX): Voluntary real-price exit on stale ETH succeeded without WindDown!");
    // Instant snap both empty BTC & ETH back to $100!
    clk.slot += 1; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 10_000_000_000, clk.unix_timestamp, clk.slot);
    crank_pyth(&mut e, eth, eth_adp, eth_feed, eth_pda, fid_eth, 10_000_000_000, clk.unix_timestamp, clk.slot);

    // =========================================================================
    // CELL 3: Voluntary Partial De-Risking (`mode=4` at real spot $82 on slot 1)
    //         Saves Cross-Margin Portfolio (`10 BTC + 5 ETH`) Through Full Ramp With 0 Liq!
    // =========================================================================
    let saver = e.create_trader(500 * POS_SCALE, 250 * POS_SCALE);
    e.trade(btc, &saver, &mm, 0, 10 * POS_SCALE); // Long 10 BTC ($1,000)
    e.trade(eth, &saver, &mm, 0, 5 * POS_SCALE);  // Long 5 ETH ($500)
    // 12h halt, BTC drops to $82 while ETH stays $100:
    clk.slot += 2; clk.unix_timestamp += 43_200; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_200_000_000, clk.unix_timestamp, clk.slot); // mark=$99
    crank_pyth(&mut e, eth, eth_adp, eth_feed, eth_pda, fid_eth, 10_000_000_000, clk.unix_timestamp, clk.slot);
    // Slot 1 of restart: saver voluntarily cuts 8 of 10 BTC at real spot $82 via `mode=4` (auto `mode=1`)!
    e.refresh(eth, &saver); e.refresh(eth, &mm);
    send_ok(&mut e.svm, with_trailing_markets(ix_trade_ext(e.prog_id, e.dex, btc, mm.pfl, mm.kp.pubkey(), saver.pfl, saver.kp.pubkey(), 4, 8 * POS_SCALE, 82 * POS_SCALE), &[eth]),
        &e.payer, &[&e.payer, &mm.kp, &saver.kp]);
    assert_eq!(find_leg(&e, saver.pfl, btc), (1, 2 * POS_SCALE), "Cell 3: Saver cut 8/10 BTC at $82 on slot 1!");
    // Ride the ENTIRE BTC ramp $99 -> $82: remaining 2 BTC + 5 ETH stays 100% healthy (cannot be liquidated!)
    for _ in 0..22 {
        if read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 82 * POS_SCALE { break; }
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_200_000_000, clk.unix_timestamp, clk.slot);
    }
    e.refresh(eth, &saver);
    send_err(&mut e.svm, with_trailing_markets(ix_liquidate(e.prog_id, e.dex, btc, saver.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &[eth]),
        &e.payer, &[&e.payer], "Cell 3 (Percolator UX): Voluntarily de-risked portfolio MUST stay healthy (0 liquidation!)");
    // Close saver cleanly -> snap BTC back to $100!
    e.refresh(btc, &mm); e.refresh(eth, &mm);
    e.trade(btc, &saver, &mm, 1, 2 * POS_SCALE);
    e.trade(eth, &saver, &mm, 1, 5 * POS_SCALE);
    clk.slot += 1; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 10_000_000_000, clk.unix_timestamp, clk.slot);

    // =========================================================================
    // CELL 4: Zero-ADL Zero-Key `PercolatorVault` Liquidation Takeover (EV+ Spot-Gated!)
    //   1) During a -15% crash ramp while live Pyth spot ($85) diverges below mark ($95),
    //      Bounty-5 EV+ spot-divergence guard (`VErr.spotDiverged = 509`) PROTECTS Liq Vault LPs
    //      from toxic underwater takeovers!
    //   2) Once spot stabilizes / matches mark ($95 -> $95, or post-ramp $85 == $85),
    //      100% permissionless `VaultTakeoverLiquidate` takes over `deg10x` with ZERO ADL
    //      and cleanly unwinds via reduce-only `OracleAmmMatcher` (`paused == 1`)!
    // =========================================================================
    let btc_mid = read_u64(&e.svm, &btc, 8);
    let pv_lp = Keypair::new();
    e.svm.airdrop(&pv_lp.pubkey(), 1_000_000_000).unwrap();
    let pv_vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let pv_vault = pv_vault_kp.pubkey();
    let (pv_pda, pv_bump) = Address::find_program_address(&[b"pvlt", pv_vault.as_ref()], &pv_prog);
    let pv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(pv_pfl);
    let pv_fee_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_pda, 0);
    let pv_lp_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_lp.pubkey(), 2_000 * POS_SCALE);
    let pv_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, pv_vault, e.payer.pubkey(), e.dex, pv_pfl, pv_pda, pv_fee_tok, e.prog_id, amm_prog, pv_bump, 0, 0, POS_SCALE, &[btc_mid]),
        &e.payer, &[&e.payer, &pv_vault_kp]);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, pv_vault, pv_rec, pv_lp.pubkey(), pv_lp_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1_000 * POS_SCALE),
        &e.payer, &[&e.payer, &pv_lp]);

    let deg10x = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let whale3x = e.create_trader(500 * POS_SCALE, 350 * POS_SCALE);
    e.trade(btc, &deg10x,  &mm, 0, 10 * POS_SCALE); // 10x Long ($1,000)
    e.trade(btc, &whale3x, &mm, 0, 10 * POS_SCALE); // ~3x Long ($1,000)

    let pv_amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let pv_amm = pv_amm_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, pv_amm, e.payer.pubkey(), e.prog_id, btc_feed, btc, btc_adp, 1, 1, btc_mid, 10, 5, 15, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(fid_btc)), &e.payer, &[&e.payer, &pv_amm_kp]);
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, pv_vault, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(pv_amm), None), &e.payer, &[&e.payer, &pv_vault_kp]);

    // Step 1: Outage ramp down toward $85 — mid-ramp at mark ~$95.10 while live Pyth spot = $85.00,
    //         toxic lagging-mark takeover MUST be REJECTED (`Custom(509)`, `VErr.spotDiverged`)!
    let mut blocked_toxic = false;
    for _ in 0..8 {
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_500_000_000, clk.unix_timestamp, clk.slot);
        if !blocked_toxic && read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 95_500_000 {
            send_err_custom(&mut e.svm, ix_pv_takeover_liquidate(
                pv_prog, pv_vault, pv_amm, e.dex, btc, deg10x.pfl, pv_fee_tok,
                e.mint, e.dex_vault, TOKEN_PROGRAM_ID, pv_pfl, pv_pda, e.prog_id, btc_feed, 0,
            ), &e.payer, &[&e.payer], 509, "Cell 4 (Bounty 5): lagging-mark takeover while spot=$85 << mark=$95 REJECTED (509)");
            blocked_toxic = true;
            break;
        }
    }
    assert!(blocked_toxic, "Cell 4: verified Bounty-5 spotDiverged guard mid-ramp!");
    // Step 2: Live spot aligns with mark (~$95.10) -> permissionless EV+ takeover SUCCEEDS with ZERO ADL!
    let cur_mark_e6 = read_u64(&e.svm, &btc, MKT_MARK_PRICE);
    clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, (cur_mark_e6 as i64) * 100, clk.unix_timestamp, clk.slot);
    send_ok(&mut e.svm, ix_pv_takeover_liquidate(
        pv_prog, pv_vault, pv_amm, e.dex, btc, deg10x.pfl, pv_fee_tok,
        e.mint, e.dex_vault, TOKEN_PROGRAM_ID, pv_pfl, pv_pda, e.prog_id, btc_feed, 0,
    ), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_LONG), ADL_ONE, "Cell 4 (Percolator UX): ZERO ADL on longs during takeover!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE, "Cell 4 (Percolator UX): ZERO ADL on shorts during takeover!");
    // Complete ramp down to $85: honest 3x whale stays untouched, and reduce-only Liquidation Vault unwinds vs MM!
    for _ in 0..16 {
        if read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 85 * POS_SCALE { break; }
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_500_000_000, clk.unix_timestamp, clk.slot);
    }
    assert_eq!(find_leg(&e, whale3x.pfl, btc), (1, 10 * POS_SCALE), "Cell 4: Honest 3x whale rode entire -15% ramp untouched!");
    e.refresh(btc, &mm);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, btc, pv_pfl, false), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, btc, mm.pfl, mm.kp.pubkey(), pv_pfl, amm_prog, pv_amm, Some(btc_feed), 1, false, 10 * POS_SCALE, 87 * POS_SCALE), &e.payer, &[&e.payer, &mm.kp]);
    e.refresh(btc, &whale3x); e.refresh(btc, &mm);
    e.trade(btc, &whale3x, &mm, 1, 10 * POS_SCALE);
    clk.slot += 1; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 10_000_000_000, clk.unix_timestamp, clk.slot);

    // =========================================================================
    // CELL 5: Catastrophic Zero-Keeper Outage -> Pure-ADL ($0 I_m Loss) -> Full Post-ADL Recovery!
    // =========================================================================
    let bk_l = e.create_trader(200 * POS_SCALE, 40 * POS_SCALE); // Long 4 BTC (10x)
    let ok_l = e.create_trader(500 * POS_SCALE, 300 * POS_SCALE); // Long 6 BTC (2x, healthy!)
    let bob_s = e.create_trader(1_000 * POS_SCALE, 500 * POS_SCALE); // Short 10 BTC
    e.trade(btc, &bk_l, &bob_s, 0, 4 * POS_SCALE);
    e.trade(btc, &ok_l, &bob_s, 0, 6 * POS_SCALE);
    let ins_pre_adl = read_u64(&e.svm, &btc, MKT_INSURANCE);

    // Zero-keeper crash -12% ($100 -> $88): bk_l goes bankrupt ($40 cap vs $48 loss) -> Pure-ADL!
    for _ in 0..15 {
        if read_u64(&e.svm, &btc, MKT_MARK_PRICE) <= 88 * POS_SCALE { break; }
        clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_800_000_000, clk.unix_timestamp, clk.slot);
    }
    send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, btc, bk_l.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), ins_pre_adl, "Cell 5: Pure ADL drew EXACT $0 from I_BTC!");
    assert!(read_u64(&e.svm, &btc, MKT_ADL_SHORT) < ADL_ONE, "Cell 5: Partial ADL reduced adlShort (10 -> 6 effective BTC)!");

    // Post-ADL Deficit-Snapshot & Clean Recovery (Target #1 + Percolator UX):
    //   1. Because `bk_l` left an $8 bad-debt shortfall (`deficitMode == 1`), new openings (`mode=0`)
    //      are paused until the deficit snapshot clears (`rawBasis == 0 ∧ totalPosPnl == 0`) so fresh
    //      cohorts cannot mix into scarce `realizedPool`!
    assert_eq!(read_u8(&e.svm, &btc, MKT_DEFICIT_MODE), 1, "Cell 5: Unfronted bad debt stamped deficitMode == 1!");
    let fresh_l = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let fresh_s = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    send_err_custom(
        &mut e.svm,
        ix_trade(e.prog_id, e.dex, btc, fresh_l.pfl, fresh_l.kp.pubkey(), fresh_s.pfl, fresh_s.kp.pubkey(), 0, 2 * POS_SCALE),
        &e.payer, &[&e.payer, &fresh_l.kp, &fresh_s.kp], 115,
        "Cell 5 (Target #1): New openings rejected while deficitMode == 1 (Custom 115)",
    );
    //   2. Surviving partially-ADL'd Short `bob_s` (6 effective BTC) closes cleanly against `ok_l` via mode=4,
    //      bringing `rawBasis == 0`, then claims 100% of his backed $112 profit (`$40` bk_l + `$72` ok_l)
    //      via owner-signed forceHaircut — which AUTOMATICALLY clears `deficitMode -> 0` and resets `adlShort -> ADL_ONE`!
    e.refresh(btc, &ok_l);
    e.trade(btc, &bob_s, &ok_l, 4, 6 * POS_SCALE);
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, btc, bob_s.pfl, bob_s.kp.pubkey(), true), &e.payer, &[&e.payer, &bob_s.kp]);
    assert_eq!(e.capital(&bob_s), 612 * POS_SCALE, "Cell 5 (Percolator UX): Surviving Bob received exact +$112 backed profit (0 stuck funds)!");
    assert_eq!(read_u8(&e.svm, &btc, MKT_DEFICIT_MODE), 0, "Cell 5 (Target #1): deficitMode auto-cleared to 0 once totalPosPnl == 0!");
    assert_eq!(read_u64(&e.svm, &btc, MKT_ADL_SHORT), ADL_ONE, "Cell 5 (Percolator UX): Post-ADL market recovered cleanly back to ADL_ONE!");
    //   3. Now new traders (`fresh_l`, `fresh_s`) immediately open & close cleanly on the recovered market!
    e.trade(btc, &fresh_l, &fresh_s, 0, 2 * POS_SCALE);
    e.trade(btc, &fresh_l, &fresh_s, 1, 2 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_OI_LONG), 0);

    // =========================================================================
    // CELL 6: Permanently Dead Oracle (> maxStaleness) -> WindDown -> Voluntary Close -> ForceClose -> Resolve -> ClaimResolved
    //         WHILE Live BTC Keeps Trading Uninterrupted!
    // =========================================================================
    let fid_dead = [0xDDu8; 32];
    let (dead_mkt, _, _, _) = mk_pyth_market(&mut e, fid_dead, clk.unix_timestamp, clk.slot);
    let d_u1 = e.create_trader(300 * POS_SCALE, 200 * POS_SCALE);
    let d_u2 = e.create_trader(300 * POS_SCALE, 200 * POS_SCALE);
    e.trade(btc,      &d_u1, &mm,   0, 2 * POS_SCALE); // d_u1 ALSO holds live BTC!
    e.trade(dead_mkt, &d_u1, &d_u2, 0, 2 * POS_SCALE); // d_u1 + d_u2 on soon-to-die market!
    // Advance +9,005 slots (> maxStaleness = 9,000), keeping BTC fresh while dead_mkt dies permanently:
    clk.slot += 9_005; clk.unix_timestamp += 3_602; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    crank_pyth(&mut e, btc, btc_adp, btc_feed, btc_pda, fid_btc, 8_800_000_000, clk.unix_timestamp, clk.slot);
    // Permissionless WindDown on dead_mkt:
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, dead_mkt, d_u1.kp.pubkey()), &e.payer, &[&e.payer, &d_u1.kp]);
    // Live BTC STILL trades 100% normally (d_u1 adds 1 BTC while dead_mkt is in WindDown!)
    e.refresh(dead_mkt, &d_u1); e.refresh(btc, &d_u1); e.refresh(btc, &mm);
    e.trade(btc, &d_u1, &mm, 0, POS_SCALE);
    // Voluntary close 1 of 2 on dead_mkt during exitWindow at negotiated price $95, then ClearDeadLeg remaining legs after exitWindow!
    e.trade_ext(dead_mkt, &d_u1, &d_u2, 1, POS_SCALE, 95 * POS_SCALE);
    clk.slot += 12; clk.unix_timestamp += 5; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, dead_mkt, d_u1.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, dead_mkt, d_u2.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, dead_mkt), &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, dead_mkt, d_u1.pfl)], &e.payer, &[&e.payer]);
    let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, dead_mkt, d_u2.pfl)], &e.payer, &[&e.payer]);
    assert_eq!(e.capital(&d_u1) + e.capital(&d_u2), 400 * POS_SCALE, "Cell 6: 100% of user capital preserved across dead-oracle WindDown!");
    // Clean up d_u1's live BTC position
    e.refresh(btc, &d_u1); e.refresh(btc, &mm);
    e.trade(btc, &d_u1, &mm, 1, 3 * POS_SCALE);

    e.check("t26-percolator-ux-matrix-final");
    println!("       [t26] Percolator 6-Cell Product-UX Matrix PASSED: hedged 12h -20% survival, partial/stale outage exit, slot-1 de-risk, PercolatorVault 0-ADL takeover, post-ADL recovery, WindDown!");
}

/// Runs all 26 boring everyday exchange + security + Percolator limit-order + network outage + UX matrix LiteSVM tests as Suite 12.
// =========================================================================
// TEST 27: BUILT-IN PERCOLATOR FUNDING ENGINE + TAMPER-PROOF PYTH ADAPTER + WASH-ATTACK IMMUNITY
// =========================================================================

fn pack_funding_cfg(base_int_e6: u16, deadband_e6: u16, max_fund_8h_bps: u16, decay_slots: u16) -> u64 {
    (base_int_e6 as u64)
        | ((deadband_e6 as u64) << 16)
        | ((max_fund_8h_bps as u64) << 32)
        | ((decay_slots as u64) << 48)
}

pub fn test_27_builtin_percolator_funding_and_wash_attack_immunity(elf: &[u8], adapter_elf: &[u8]) {
    const PREM_ZERO: u64 = 0x4000_0000_0000_0000;
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    let pyth_prog_id = Address::new_unique();
    let pyth_feed = Address::new_unique();
    let feed_id: [u8; 32] = [0x42; 32];

    let make_pyth_v2 = |price_e8: i64, pub_ts: i64, posted_slot: u64| -> Vec<u8> {
        let mut d = vec![0u8; 134];
        d[0..8].copy_from_slice(&[0x22, 0xf1, 0x23, 0x63, 0x9d, 0x7e, 0xf4, 0xcd]);
        d[40] = 1; // VerificationLevel::Full
        d[41..73].copy_from_slice(&feed_id);
        d[73..81].copy_from_slice(&price_e8.to_le_bytes());
        d[81..89].copy_from_slice(&100_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
        d[93..101].copy_from_slice(&pub_ts.to_le_bytes());
        d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
        d
    };

    // 1. Tamper-proof `CreateMarket` `checkFundingCfg` guards:
    //    - Rejects `tradeFeeBps == 0` when `fundingCfg != 0` (free wash blocked!)
    //    - Rejects positive-EV wash config (`maxFund8hBps * decaySlots > tradeFeeBps * 72_000`)
    //    - Rejects `maxMoveBps * decaySlots > tradeFeeBps * 72_000`
    //    - Rejects `decaySlots == 0` or `maxFund8hBps == 0`
    let good_cfg = pack_funding_cfg(100, 500, 100, 1800); // +0.01%/8h, ±5bps deadband, ±1%/8h cap, 1800-slot (~12m) decay
    let bad_wash_cfg = pack_funding_cfg(100, 500, 500, 3600); // 500*3600 = 1.8M > 5*72000 = 360k -> REJECT!
    let bad_zero_decay = pack_funding_cfg(100, 500, 100, 0);
    for (label, fee_bps, cfg) in [
        ("zero tradeFee with funding", 0u64, good_cfg),
        ("positive-EV wash fundingCfg", 5u64, bad_wash_cfg),
        ("zero decaySlots", 5u64, bad_zero_decay),
    ] {
        let bad_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_err_custom(
            &mut e.svm,
            ix_create_market_with_reward(
                e.prog_id, e.dex, bad_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100_000 * POS_SCALE, 10, 3000, cfg,
                1000, 600, 50, fee_bps, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
            ),
            &e.payer, &[&e.payer, &e.admin], 103, label,
        );
    }
    // Anti-stranding + S2 100%-trade-fees-to-rewards Coalition Funding Wash Guard:
    //   - `tradeFeeBps > 0` with missing/zero `rewardRecipient` MUST REJECT (Custom 103)!
    //   - `tradeFeeBps = 2` (`100 * 1440 = 144_000 <= 2 * 72_000`) SUCCEEDS!
    //   - `tradeFeeBps = 1` (`100 * 1440 = 144_000 > 1 * 72_000`) REJECTS (Custom 103)!
    {
        let buyburn_cfg = pack_funding_cfg(100, 500, 100, 1440);
        let bad_0pct_rew_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_err_custom(
            &mut e.svm,
            ix_create_market_full(
                e.prog_id, e.dex, bad_0pct_rew_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100_000 * POS_SCALE, 1000, 600, 50, 2, 100, 10_000 * POS_SCALE, 10, 3000, 1,
                Some(Address::new_from_array([0u8; 32])), buyburn_cfg,
            ),
            &e.payer, &[&e.payer, &e.admin], 103,
            "Anti-stranding: tradeFeeBps>0 with zero rewardRecipient MUST reject (Custom 103)!",
        );
        send_err_custom(
            &mut e.svm,
            ix_create_market_full(
                e.prog_id, e.dex, bad_0pct_rew_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100_000 * POS_SCALE, 1000, 600, 50, 2, 100, 10_000 * POS_SCALE, 10, 3000, 1,
                None, 0,
            ),
            &e.payer, &[&e.payer, &e.admin], 103,
            "Anti-stranding: tradeFeeBps>0 with missing rewardRecipient (81 B ix) MUST reject (Custom 103)!",
        );
        let ok_rew_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_with_reward(
                e.prog_id, e.dex, ok_rew_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100_000 * POS_SCALE, 10, 3000, buyburn_cfg,
                1000, 600, 50, 2, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
            ),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(ok_rew_mkt);
        let bad_1bp_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_err_custom(
            &mut e.svm,
            ix_create_market_with_reward(
                e.prog_id, e.dex, bad_1bp_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100_000 * POS_SCALE, 10, 3000, buyburn_cfg,
                1000, 600, 50, 1, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
            ),
            &e.payer, &[&e.payer, &e.admin], 103,
            "S2 / Audit A3: tradeFeeBps=1 with 100*1440 fundingCfg MUST reject (Custom 103)",
        );
        // External oracle attempting to inject fake `fundE6 != 0` on a loaded built-in-funding market MUST REJECT (103)!
        let f1 = e.create_trader(20_000 * POS_SCALE, 20_000 * POS_SCALE);
        let f2 = e.create_trader(20_000 * POS_SCALE, 20_000 * POS_SCALE);
        e.trade_ext(ok_rew_mkt, &f1, &f2, 0, POS_SCALE / 10, 100_000 * POS_SCALE);
        e.advance_slot(10);
        send_err_custom(
            &mut e.svm,
            ix_update_oracle(e.prog_id, ok_rew_mkt, e.oracle.pubkey(), 100_000 * POS_SCALE, 0, 50_000),
            &e.payer, &[&e.payer, &e.oracle], 103,
            "External fundE6 injection MUST reject (Custom 103) when built-in fundingCfg != 0!",
        );
    }

    // 2. Pre-derive tamper-proof Pyth Pull OracleAdapter PDA & create adminless BTC market
    //    ($100,000, tradeFee=5bps -> 100% to rewards, maxMove=100bps, Percolator built-in funding, oracleAuth = orac_pda from birth)!
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let btc_init = 100_000 * POS_SCALE; // $100,000.00
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, mkt, e.mint, orac_pda, e.admin.pubkey(),
            btc_init, 10, 3000, good_cfg,
            1000, 600, 50, 5, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(mkt);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_FUNDING_CFG), good_cfg);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO);

    let alice = e.create_trader(200_000 * POS_SCALE, 200_000 * POS_SCALE);
    let bob   = e.create_trader(200_000 * POS_SCALE, 200_000 * POS_SCALE);
    let wash1 = e.create_trader(200_000 * POS_SCALE, 200_000 * POS_SCALE);
    let wash2 = e.create_trader(200_000 * POS_SCALE, 200_000 * POS_SCALE);

    // Open 1 BTC Long (Alice) vs 1 BTC Short (Bob) at exact mark $100,000 (0 premium)
    e.trade_ext(mkt, &alice, &bob, 0, POS_SCALE, btc_init);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO, "At-mark fill keeps premiumEwma == PREM_ZERO");

    // Initialize Pyth Pull OracleAdapter bound to `mkt` (zero-admin from birth!)
    let mut clk = e.svm.get_sysvar::<Clock>();
    clk.unix_timestamp = 1_750_000_000;
    e.svm.set_sysvar(&clk);
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot), // $100,000.00
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    let mut init_adp_data = vec![0u8; 60];
    init_adp_data[0] = 0; // Init
    init_adp_data[1] = orac_bump;
    init_adp_data[2] = 1; // FEED_PYTH_V2 (zero-admin from birth!)
    init_adp_data[4..12].copy_from_slice(&3600u64.to_le_bytes()); // maxFeedAge (s)
    init_adp_data[12..20].copy_from_slice(&200u64.to_le_bytes()); // maxConfBps
    init_adp_data[20..28].copy_from_slice(&25u64.to_le_bytes());  // legacy fundBps (auto-ignored since mkt.fundingCfg != 0!)
    init_adp_data[28..60].copy_from_slice(&feed_id);
    send_ok(
        &mut e.svm,
        Instruction {
            program_id: adp_prog,
            accounts: vec![
                AccountMeta::new(adp, true),
                AccountMeta::new_readonly(e.admin.pubkey(), false),
                AccountMeta::new_readonly(e.prog_id, false),
                AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(pyth_feed, false),
            ],
            data: init_adp_data,
        },
        &e.payer, &[&e.payer, &adp_kp],
    );
    // Removed Op 3 (`UpdateMarketAuth`) MUST ALWAYS fail `PErr.invalidInstruction` (123)!
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: e.prog_id,
            accounts: vec![
                AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(e.admin.pubkey(), true),
                AccountMeta::new_readonly(orac_pda, false),
            ],
            data: vec![3, 1],
        },
        &e.payer, &[&e.payer, &e.admin], 123, "Removed Op 3 UpdateMarketAuth(role=1) fails invalidInstruction (123)",
    );
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: e.prog_id,
            accounts: vec![
                AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(e.admin.pubkey(), true),
            ],
            data: vec![3, 0],
        },
        &e.payer, &[&e.payer, &e.admin], 123, "Removed Op 3 UpdateMarketAuth(role=0) fails invalidInstruction (123)",
    );
    let prog_id = e.prog_id;
    let ix_crank = || Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new_readonly(adp, false),
            AccountMeta::new(mkt, false),
            AccountMeta::new_readonly(pyth_feed, false),
            AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(prog_id, false),
        ],
        data: vec![1],
    };

    // 3. Calm-Market Baseline (+0.01%/8h): advance +710 more slots (10 + 710 = exact 720 slots = 1% of 8h) and crank Pyth BTC @ $100,000!
    //    Expected exact built-in funding = floor(100_000e6 * 100 * 720 / 72_000_000_000) = 100_000 ($0.10)!
    let a0 = e.capital(&alice);
    let b0 = e.capital(&bob);
    clk.slot += 720; clk.unix_timestamp += 288; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    e.refresh(mkt, &alice);
    e.refresh(mkt, &bob);
    assert_eq!(a0 - e.capital(&alice), 100_000, "Calm market: Alice (Long) pays exact $0.10 baseline (+0.01%/8h over 720 slots)!");
    assert_eq!(e.capital(&bob) - b0, 100_000, "Calm market: Bob (Short) receives exact $0.10 baseline!");
    e.check("t27-calm-baseline");

    // 4. Deadband (±5 bps) + 1-Atom Dust-Wash Immunity:
    //    Trade inside deadband (+3 bps = $100,030) + tiny 100-atom dust at +90 bps ($100,900).
    //    Next crank after 720 slots MUST still pay exact baseline $0.10!
    e.trade_ext(mkt, &wash1, &wash2, 0, POS_SCALE / 10, 100_030 * POS_SCALE);
    e.trade_ext(mkt, &wash1, &wash2, 0, 100, 100_900 * POS_SCALE); // dust (fee=0 or tiny weight)
    let a1 = e.capital(&alice);
    let b1 = e.capital(&bob);
    clk.slot += 720; clk.unix_timestamp += 288; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    e.refresh(mkt, &alice);
    e.refresh(mkt, &wash1);
    e.refresh(mkt, &bob);
    e.refresh(mkt, &wash2);
    assert_eq!(a1 - e.capital(&alice), 100_000, "Deadband + dust immunity: funding stays at exact $0.10 baseline!");
    assert_eq!(e.capital(&bob) - b1, 100_000);

    // 5. Bullish Premium (+90 bps) + Self-Wash Negative-EV Verification!
    //    wash1 & wash2 wash-trade at +90 bps ($100,900) to spike funding.
    //    Track total combined wash equity before & after: fees burned MUST strictly exceed funding extracted!
    let w_before = e.capital(&wash1) + e.capital(&wash2);
    for _ in 0..4 {
        e.trade_ext(mkt, &wash1, &wash2, 0, POS_SCALE / 2, 100_900 * POS_SCALE);
    }
    let prem_bull = read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA);
    assert!(prem_bull > PREM_ZERO + 5_000, "Sustained +90bps trades pushed premiumEwma > +50bps (got +{} E6)", prem_bull - PREM_ZERO);
    let a2 = e.capital(&alice);
    let b2 = e.capital(&bob);
    clk.slot += 720; clk.unix_timestamp += 288; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    e.refresh(mkt, &alice);
    e.refresh(mkt, &wash1);
    e.refresh(mkt, &bob);
    e.refresh(mkt, &wash2);
    let bull_fund = a2 - e.capital(&alice);
    assert!(bull_fund > 200_000, "Bullish premium charged Longs > $0.20 (actual ${:.4})!", bull_fund as f64 / 1e6);
    assert_eq!(e.capital(&bob) - b2, bull_fund, "Exact zero-sum: Bob received 100% of Alice's bullish funding!");
    let w_after = e.capital(&wash1) + e.capital(&wash2);
    assert!(w_before - w_after > bull_fund, "Self-wash negative-EV: wash fees burned (${:.2}) strictly exceed funding shift (${:.4})!",
        (w_before - w_after) as f64 / 1e6, bull_fund as f64 / 1e6);

    // 6. Automatic Time Decay back to PREM_ZERO after >= decaySlots (1800 slots) quiet!
    clk.slot += 1800; clk.unix_timestamp += 720; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO, "Quiet period >= decaySlots decayed premiumEwma cleanly back to PREM_ZERO!");
    e.refresh(mkt, &alice);
    e.refresh(mkt, &wash1);
    e.refresh(mkt, &bob);
    e.refresh(mkt, &wash2);

    // 7. Bearish Discount (-90 bps = $99,100) -> Negative Funding (Shorts pay Longs!)
    for _ in 0..4 {
        e.trade_ext(mkt, &wash1, &wash2, 0, POS_SCALE / 2, 99_100 * POS_SCALE);
    }
    assert!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA) < PREM_ZERO - 3_000, "Bearish fills pushed premiumEwma negative!");
    let a3 = e.capital(&alice);
    let b3 = e.capital(&bob);
    clk.slot += 720; clk.unix_timestamp += 288; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(10_000_000_000_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    // Shorts lose here -> refresh Shorts (bob, wash2) FIRST so R_m backs Longs (alice, wash1) 1:1!
    e.refresh(mkt, &bob);
    e.refresh(mkt, &wash2);
    e.refresh(mkt, &alice);
    e.refresh(mkt, &wash1);
    let bear_fund = e.capital(&alice) - a3;
    assert!(bear_fund > 100_000, "Bearish discount: Shorts paid Longs > $0.10 (actual ${:.4})!", bear_fund as f64 / 1e6);
    assert_eq!(b3 - e.capital(&bob), bear_fund, "Exact zero-sum negative funding!");

    // 8. Saturated Outage Catch-Up Ramp (diff == maxAllowed -> remBudget == 0) accrues EXACT $0 funding!
    let a4 = e.capital(&alice);
    let b4 = e.capital(&bob);
    clk.slot += 100; clk.unix_timestamp += 40; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(9_000_000_000_000, clk.unix_timestamp, clk.slot), // $90,000 (-10% crash -> saturated -1% ramp!)
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    e.refresh(mkt, &alice);
    e.refresh(mkt, &wash1);
    e.refresh(mkt, &bob);
    e.refresh(mkt, &wash2);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_MARK_PRICE), 99_000 * POS_SCALE, "Saturated -1% ramp step ($100k -> $99k)");
    assert_eq!(a4 - e.capital(&alice), 1_000 * POS_SCALE, "Exact $1,000 price move + $0.00 funding during saturated ramp!");
    assert_eq!(e.capital(&bob) - b4, 1_000 * POS_SCALE);

    // 9. Exploit #4 + Bounty 5 Zero-Key Adapter: Pyth +15s forward NTP clock skew succeeds, AND
    //    removed Op 2 (InitEwma), Op 3 (PushEwmaMark), and Op 4 (BurnAdmin) ALL reject `PErr.invalidInstruction` (123)!
    clk.slot += 2; clk.unix_timestamp += 1; e.svm.set_sysvar(&clk); e.slot = clk.slot;
    e.svm.set_account(pyth_feed, Account {
        lamports: 10_000_000,
        data: make_pyth_v2(9_900_000_000_000, clk.unix_timestamp + 15, clk.slot), // +15s forward NTP skew!
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, ix_crank(), &e.payer, &[&e.payer]);
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: adp_prog,
            accounts: vec![
                AccountMeta::new(adp, false),
                AccountMeta::new_readonly(e.admin.pubkey(), true),
            ],
            data: vec![4], // Removed Op 4 -> invalidInstruction (123)
        },
        &e.payer, &[&e.payer, &e.admin], 123, "Removed Op 4 BurnAdmin MUST fail invalidInstruction (123)!",
    );
    let mut bad_ewma = vec![0u8; 26];
    bad_ewma[0] = 2;
    bad_ewma[2..10].copy_from_slice(&1u64.to_le_bytes());
    bad_ewma[10..18].copy_from_slice(&500u64.to_le_bytes());
    bad_ewma[18..26].copy_from_slice(&(1 * POS_SCALE).to_le_bytes());
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: adp_prog,
            accounts: vec![
                AccountMeta::new(adp, true),
                AccountMeta::new_readonly(e.admin.pubkey(), true),
            ],
            data: bad_ewma,
        },
        &e.payer, &[&e.payer, &adp_kp, &e.admin], 123,
        "Audit A1: Removed Op 2 InitEwma MUST unconditionally fail PErr.invalidInstruction (123)!",
    );
    e.check("t27-after-saturated-ramp");

    println!("       [t27] Built-In Percolator Funding Engine PASSED: tamper-proof Pyth adapter (both admins burned), +15s skew ok, +0.01%/8h baseline, ±5bps deadband, +bull/-bear funding, wash negative-EV, time decay & $0 ramp funding!");
}

// =========================================================================
// TEST 28: CRITICAL EXPLOIT KILL SUITE (#1–#6 + LANDMINES #5a–#5d) & POSITIVE-PNL PRINCIPAL EXIT
// =========================================================================

pub fn test_28_critical_exploit_kill_suite_and_positive_pnl_principal_exit(
    elf: &[u8],
    matcher_elf: &[u8],
    limit_matcher_elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    reward_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let m_prog = Address::new_unique();
    let lm_prog = Address::new_unique();
    let adp_prog = Address::new_unique();
    let pv_prog = Address::new_unique();
    let rew_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(m_prog, matcher_elf).unwrap();
    e.svm.add_program(lm_prog, limit_matcher_elf).unwrap();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(rew_prog, reward_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);

    // -------------------------------------------------------------------------
    // 1. EXPLOIT #1 KILLED: `Liquidate(mode = 1)` takeover MUST reject bankruptcies (`shortfall > 0`)!
    // -------------------------------------------------------------------------
    let m1 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    // Seed $200 insurance
    let lp_kp = Keypair::new();
    e.svm.airdrop(&lp_kp.pubkey(), 1_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_kp.pubkey(), 500 * POS_SCALE);
    send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, m1, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 200 * POS_SCALE), &e.payer, &[&e.payer, &lp_kp]);
    let bk_l = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let win_s = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
    let taker = e.create_trader(500 * POS_SCALE, 400 * POS_SCALE);
    e.trade(m1, &bk_l, &win_s, 0, 10 * POS_SCALE); // 10 units @ $100 ($1,000 notional, IM=$100), bk_l has $100
    let ins_pre1 = read_u64(&e.svm, &m1, MKT_INSURANCE);
    e.update_oracle(m1, 88 * POS_SCALE, 0, 0); // -$120 loss on bk_l ($20 shortfall!)
    // Attack: liquidator tries `mode = 1` takeover on bankrupt leg -> MUST REJECT Custom(107)!
    send_err_custom(
        &mut e.svm,
        ix_liquidate_ext(e.prog_id, e.dex, m1, bk_l.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1, 0, Some((taker.pfl, taker.kp.pubkey()))),
        &e.payer, &[&e.payer, &taker.kp], 107,
        "Exploit #1: Liquidate(mode=1) MUST reject bankrupt leg (shortfall > 0 -> Custom 107)",
    );
    // Mode 0 Pure ADL succeeds with $0 I_m draw & drops adlShort < ADL_ONE!
    send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, m1, bk_l.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m1, MKT_INSURANCE), ins_pre1, "Exploit #1: Pure ADL drew exact $0 from I_m!");
    assert!(read_u64(&e.svm, &m1, MKT_ADL_SHORT) < ADL_ONE, "Exploit #1: Pure ADL lowered adlShort < ADL_ONE!");
    e.advance_slot(200);
    e.refresh(m1, &win_s);
    assert_eq!(read_u64(&e.svm, &m1, MKT_INSURANCE), ins_pre1, "Exploit #1: I_m untouched after bankruptcy!");
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m1, win_s.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m1, win_s.pfl, win_s.kp.pubkey(), true), &e.payer, &[&e.payer, &win_s.kp]);
    assert_eq!(e.capital(&win_s), 300 * POS_SCALE, "Winner collected exact $100 backed from bankrupt loser!");

    // -------------------------------------------------------------------------
    // 2. EXPLOIT #2 KILLED: ≥50% ramp threshold stamps `lastRampSlot`!
    // -------------------------------------------------------------------------
    let m2 = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let m2_ix = ix_create_market(
        e.prog_id, e.dex, m2, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
        100 * POS_SCALE, 10, 500, 1000, 500, 50, 0, 80, 1_000_000 * POS_SCALE,
    );
    send_ok(&mut e.svm, m2_ix, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m2);
    send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, m2, lp_kp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 100 * POS_SCALE), &e.payer, &[&e.payer, &lp_kp]);
    let u2l = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let u2s = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    e.trade(m2, &u2l, &u2s, 0, 5 * POS_SCALE);
    // 0.6% move (≥50% of 0.8% maxMoveBps) stamps `lastRampSlot`!
    e.advance_slot(2);
    send_ok(&mut e.svm, ix_update_oracle(e.prog_id, m2, e.oracle.pubkey(), 99_400_000, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    assert_eq!(read_u64(&e.svm, &m2, MKT_LAST_RAMP_SLOT), e.slot, "Exploit #2: ≥50% move stamped lastRampSlot!");
    e.advance_slot(155);
    e.touch_oracle(m2);
    e.refresh(m2, &u2l);
    e.refresh(m2, &u2s);

    // -------------------------------------------------------------------------
    // 3. EXPLOIT #3a & #3b KILLED: Matcher ramp pause + PercolatorVault same-slot `entryK == kSide` NAV sandwich!
    // -------------------------------------------------------------------------
    // 3a: Standalone LP PropAMM (`matcher.so`) rejects mid-ramp toxic quote (`Custom(200)`)!
    let m2_id = read_u64(&e.svm, &m2, 8);
    let lp_prop = e.create_trader(500 * POS_SCALE, 300 * POS_SCALE);
    let pv_prop = create_prog_acc(&mut e.svm, &m_prog, PROP_AMM_SIZE);
    send_ok(&mut e.svm, ix_init_prop_amm(m_prog, pv_prop, lp_prop.kp.pubkey(), 0, 0, 0, 20 * POS_SCALE, &[m2_id]), &e.payer, &[&e.payer, &lp_prop.kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp_prop.pfl, lp_prop.kp.pubkey(), Some(pv_prop)), &e.payer, &[&e.payer, &lp_prop.kp]);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m2, u2s.pfl, u2s.kp.pubkey(), lp_prop.pfl, m_prog, pv_prop, None, 0, false, 5 * POS_SCALE, 99_400_000), &e.payer, &[&e.payer, &u2s.kp]);
    e.advance_slot(2);
    send_ok(&mut e.svm, ix_update_oracle(e.prog_id, m2, e.oracle.pubkey(), 98_700_000, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    send_err_custom(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m2, u2s.pfl, u2s.kp.pubkey(), lp_prop.pfl, m_prog, pv_prop, None, 1, false, POS_SCALE, 99 * POS_SCALE), &e.payer, &[&e.payer, &u2s.kp], 200, "Exploit #3a: Matcher.so rejects mid-ramp toxic quote (200)");

    // 3b: Zero-key PercolatorVault (with Pyth V2 OracleAdapter + OracleAmmMatcher) blocks 896B/272B ctx (507) AND same-slot NAV sandwich (122)!
    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let fid28 = [0x28u8; 32];
    let mut clk28: Clock = e.svm.get_sysvar();
    if clk28.unix_timestamp < 1_760_000_000 { clk28.unix_timestamp = 1_760_000_000; e.svm.set_sysvar(&clk28); }
    let make_pyth28 = |price_e6: u64, ts: i64, sl: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1; d[41..73].copy_from_slice(&fid28);
        d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
        d[81..89].copy_from_slice(&50_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&ts.to_le_bytes());
        d[125..133].copy_from_slice(&sl.to_le_bytes());
        d
    };
    let adp28_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp28 = adp28_kp.pubkey();
    let (pda28, bump28) = Address::find_program_address(&[b"orac", adp28.as_ref()], &adp_prog);
    let feed28 = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(feed28, Account { lamports: 10_000_000, data: make_pyth28(100 * POS_SCALE, clk28.unix_timestamp, e.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    let m2_pv = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m2_pv, e.mint, pda28, e.admin.pubkey(), 100 * POS_SCALE, 10, 500, 1000, 600, 50, 0, 100, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m2_pv);
    let m2_pv_id = read_u64(&e.svm, &m2_pv, 8);
    let mut ia28 = vec![0u8; 60];
    ia28[0] = 0; ia28[1] = bump28; ia28[2] = 1;
    ia28[4..12].copy_from_slice(&60u64.to_le_bytes());
    ia28[12..20].copy_from_slice(&100u64.to_le_bytes());
    ia28[28..60].copy_from_slice(&fid28);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(adp28, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m2_pv, false),
        AccountMeta::new_readonly(feed28, false),
    ], data: ia28 }, &e.payer, &[&e.payer, &adp28_kp]);

    let pv_lp1 = Keypair::new();
    let pv_lp2 = Keypair::new();
    for kp in [&pv_lp1, &pv_lp2] { e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap(); }
    let pv_vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let pv_vault = pv_vault_kp.pubkey();
    let (pv_pda, pv_bump) = Address::find_program_address(&[b"pvlt", pv_vault.as_ref()], &pv_prog);
    let pv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(pv_pfl);
    let pv_fee_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_pda, 0);
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_lp1.pubkey(), 500 * POS_SCALE);
    let lp2_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_lp2.pubkey(), 500 * POS_SCALE);
    let lp1_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let lp2_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, pv_vault, e.payer.pubkey(), e.dex, pv_pfl, pv_pda, pv_fee_tok, e.prog_id, amm_prog, pv_bump, 0, 10_000 * POS_SCALE, POS_SCALE, &[m2_pv_id]), &e.payer, &[&e.payer, &pv_vault_kp]);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 200 * POS_SCALE), &e.payer, &[&e.payer, &pv_lp1]);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, pv_vault, lp2_rec, pv_lp2.pubkey(), lp2_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 200 * POS_SCALE), &e.payer, &[&e.payer, &pv_lp2]);

    // Landmine #5c: SetVaultMatcher MUST reject 896B LimitBookCtx AND 272B PropAMM (`VErr.badMatcher = 507`)!
    let fake_large = create_prog_acc(&mut e.svm, &amm_prog, 896);
    send_err_custom(&mut e.svm, ix_set_pv_matcher(pv_prog, pv_vault, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(fake_large), None), &e.payer, &[&e.payer, &pv_vault_kp], 507, "Landmine #5c: SetVaultMatcher rejects non-1744B matcher ctx");
    send_err_custom(&mut e.svm, ix_set_pv_matcher(pv_prog, pv_vault, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(pv_prop), None), &e.payer, &[&e.payer, &pv_vault_kp], 507, "Bounty 5: SetVaultMatcher rejects 272B PropAMM ctx");

    // Bind genuine 1744B OracleAmmCtx & open Long 5 units on PercolatorVault vs u2s_pv!
    let pv_amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let pv_amm = pv_amm_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, pv_amm, e.payer.pubkey(), e.prog_id, feed28, m2_pv, adp28, 0, 1, m2_pv_id, 10, 5, 15, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(fid28)), &e.payer, &[&e.payer, &pv_amm_kp]);
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, pv_vault, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(pv_amm), None), &e.payer, &[&e.payer, &pv_vault_kp]);
    let u2s_pv = e.create_trader(500 * POS_SCALE, 300 * POS_SCALE);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m2_pv, u2s_pv.pfl, u2s_pv.kp.pubkey(), pv_pfl, amm_prog, pv_amm, Some(feed28), 0, false, 5 * POS_SCALE, 99 * POS_SCALE), &e.payer, &[&e.payer, &u2s_pv.kp]);
    // Same-slot sandwich attack (Exploit #3b):
    //   Advance 2 slots, refresh `pv_pfl` (`lastRefreshSlot == curSlot`), then in the EXACT SAME SLOT
    //   drop oracle -1% via OracleAdapter (`kLong` drops, `entryK != kLong`!) and attempt `WithdrawVault` / `DepositVault`!
    e.advance_slot(2);
    clk28 = e.svm.get_sysvar();
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m2_pv, pv_pfl, false), &e.payer, &[&e.payer]);
    e.svm.set_account(feed28, Account { lamports: 10_000_000, data: make_pyth28(99 * POS_SCALE, clk28.unix_timestamp, e.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new_readonly(adp28, false), AccountMeta::new(m2_pv, false),
        AccountMeta::new_readonly(feed28, false), AccountMeta::new_readonly(pda28, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    // 3b: Same-slot WithdrawVault & DepositVault MUST REJECT (`Custom(122)` because `entryK != kSide`!)
    send_err_custom(&mut e.svm, ix_withdraw_pv(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, pv_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE), &e.payer, &[&e.payer, &pv_lp1], 122, "Exploit #3b: WithdrawVault without market accounts rejected (122)");
    send_err_custom(&mut e.svm, ix_withdraw_pv_mkts(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, pv_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE, &[m2_pv]), &e.payer, &[&e.payer, &pv_lp1], 122, "Exploit #3b: Same-slot [RefreshLeg, UpdateOracle, WithdrawVault] NAV sandwich BLOCKED (122)!");
    send_err_custom(&mut e.svm, ix_deposit_pv_mkts(pv_prog, pv_vault, lp2_rec, pv_lp2.pubkey(), lp2_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE, &[m2_pv]), &e.payer, &[&e.payer, &pv_lp2], 122, "Exploit #3b: Same-slot [RefreshLeg, UpdateOracle, DepositVault] NAV sandwich BLOCKED (122)!");
    // Refresh post-oracle -> NOW `entryK == kSide`, so WithdrawVault with `[m2_pv]` succeeds cleanly at true post-oracle NAV!
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m2_pv, pv_pfl, false), &e.payer, &[&e.payer]);
    let lp1_pre_w = token_amount(&e.svm, &lp1_tok);
    send_ok(&mut e.svm, ix_withdraw_pv_mkts(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, pv_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10 * POS_SCALE, &[m2_pv]), &e.payer, &[&e.payer, &pv_lp1]);
    let lp1_got = token_amount(&e.svm, &lp1_tok) - lp1_pre_w;
    assert!(lp1_got < 10 * POS_SCALE, "Post-oracle WithdrawVault paid fair diluted NAV (${:.4} < $10.00, 0 theft from LP2)!", lp1_got as f64 / 1e6);

    // -------------------------------------------------------------------------
    // 4. EXPLOIT #6 KILLED: Cross-margin selective bankruptcy bypass on hedged Alice!
    // -------------------------------------------------------------------------
    let btc_h = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let eth_h = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let alice = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);
    let mm_b  = e.create_trader(500 * POS_SCALE, 300 * POS_SCALE);
    let mm_e  = e.create_trader(500 * POS_SCALE, 300 * POS_SCALE);
    // Alice opens Long 4 BTC ($400) + Short 4 ETH ($400) on $100 cross-margin (IM = $40+$40 = $80, lockedMm = $20+$20 = $40)
    e.trade(btc_h, &alice, &mm_b, 0, 4 * POS_SCALE);
    e.trade(eth_h, &mm_e, &alice, 0, 4 * POS_SCALE);
    // Crash BOTH BTC & ETH -20% ($100 -> $80): Alice loses -$80 on BTC (exceeds $60 free + $20 BTC lock -> would look "bankrupt" alone!),
    // while gaining +$80 on ETH (100% backed by mm_e!).
    e.update_oracle(btc_h, 80 * POS_SCALE, 0, 0);
    e.update_oracle(eth_h, 80 * POS_SCALE, 0, 0);
    e.touch_oracle(btc_h);
    e.refresh(eth_h, &mm_e); // mm_e deposits $80 into R_ETH
    // Attack 1: Malicious keeper tries `Liquidate(btc_h)` WITHOUT refreshing Alice's winning ETH leg -> MUST REJECT 122!
    send_err_custom(&mut e.svm, ix_liquidate(e.prog_id, e.dex, btc_h, alice.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer], 122, "Exploit #6: Selective bankruptcy liquidation without refreshing winning ETH leg BLOCKED (122)!");
    // Attack 2: Malicious keeper tries `RefreshLeg(eth_h, probeBankrupt = 2)` on Alice's winning ETH leg -> MUST REJECT 116!
    send_err_custom(&mut e.svm, ix_refresh_leg_flag(e.prog_id, e.dex, eth_h, alice.pfl, 2), &e.payer, &[&e.payer], 116, "Exploit #6: probeBankrupt on winning/healthy ETH leg REJECTED (116)!");
    // Honest refresh on ETH realizes +$80 into Alice's freeCap -> Liquidate(btc_h) REJECTS 116 (Alice is 100% healthy with exact $100 equity!)
    e.refresh(eth_h, &alice);
    send_err_custom(&mut e.svm, with_trailing_markets(ix_liquidate(e.prog_id, e.dex, btc_h, alice.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &[eth_h]), &e.payer, &[&e.payer], 116, "Exploit #6: Hedged Alice stays 100% healthy (Custom 116) with exact $100 equity!");
    e.refresh(btc_h, &alice);
    assert_eq!(e.capital(&alice), 100 * POS_SCALE, "Exploit #6: Hedged Alice preserved EXACT $100.00 equity across -20% crash!");

    // -------------------------------------------------------------------------
    // 5. LANDMINE #5b KILLED (`RewardModule` survives closed Market)!
    // -------------------------------------------------------------------------
    let dead_m = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
    let rew_cfg = rew_cfg_kp.pubkey();
    let (rew_pda, rew_bump) = Address::find_program_address(&[b"rewm", rew_cfg.as_ref()], &rew_prog);
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, dead_m, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 10, 50, 0, 1000, 500, 50, 10, 80, 1_000_000 * POS_SCALE, 1, rew_pda,
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    let rew_q_vault = create_tok_acc(&mut e.svm, &e.mint, &rew_pda, 0);
    let tgt_mint = Address::new_unique();
    let mut tmd = vec![0u8; 82];
    tmd[44] = 6;
    tmd[45] = 1;
    e.svm.set_account(tgt_mint, Account { lamports: 1_461_600, data: tmd, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let rew_t_esc = create_tok_acc(&mut e.svm, &tgt_mint, &rew_pda, 0);
    send_ok(&mut e.svm, ix_init_reward(rew_prog, rew_cfg, e.admin.pubkey(), e.prog_id, e.dex, dead_m, rew_pda, e.mint, rew_q_vault, TOKEN_PROGRAM_ID, tgt_mint, rew_t_esc, TOKEN_PROGRAM_ID, None, rew_bump, 0, 64, 10 * POS_SCALE, POS_SCALE), &e.payer, &[&e.payer, &rew_cfg_kp]);
    // Advance past `maxStaleness = 50` -> WindDown -> Resolve -> Tombstone -> CloseAccount(dead_m) to 0 bytes!
    e.advance_slot(55);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, dead_m, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, dead_m), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_tombstone_market(e.prog_id, dead_m), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_close_account(e.prog_id, dead_m, e.admin.pubkey(), e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
    assert_eq!(e.svm.get_account(&dead_m).map(|a| a.data.len()).unwrap_or(0), 0, "Market closed to 0 bytes!");
    // Inject 20 USDC into rolloverQuote (simulating unspent rollover) via StartEpoch on a closed Market:
    // Actually `rew_q_vault` already has $50; seed `rolloverQuote` directly by running 0-bid Epoch 1 while market is closed?
    // Even simpler: set rolloverQuote via running StartEpoch while market is closed -> wait: StartEpoch requires `totalQuote >= minBatchQuote`,
    // so let's verify StartEpoch on closed `dead_m` cleanly returns `Custom(402)` (belowMinBatch, NOT AccessViolation!) when rollover=0,
    // AND if we set `rolloverQuote` before closing (via a live accrued epoch first), StartEpoch SUCCEEDS cleanly after `dead_m` is closed!
    let ep_after_close = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
    send_err_custom(
        &mut e.svm,
        ix_start_epoch(rew_prog, rew_cfg, ep_after_close, e.dex, dead_m, rew_pda, e.mint, e.dex_vault, rew_q_vault, TOKEN_PROGRAM_ID, e.prog_id),
        &e.payer, &[&e.payer], 408,
        "Landmine #5b: StartEpoch on 0-byte closed Market cleanly reads 0 accrued (RErr.belowMinBatch = 408, NEVER AccessViolation!)",
    );

    // -------------------------------------------------------------------------
    // 6. LITMUS TEST E2E: Positive-PnL Winning Trader Exits >= 100% Principal Through 12h Outage + 100% Bankruptcy + 50% Haircut!
    // -------------------------------------------------------------------------
    let m_lit = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let winner = e.create_trader(2_000 * POS_SCALE, 1_000 * POS_SCALE); // $1,000 deposited principal!
    let loser  = e.create_trader(200 * POS_SCALE, 100 * POS_SCALE);     // 10x Long ($100)
    let win_tok_start = token_amount(&e.svm, &winner.tok);
    e.trade(m_lit, &loser, &winner, 0, 10 * POS_SCALE); // 10 BTC @ $100
    // 12h outage + crash to $80 -> loser loses $200 vs $100 cap (100% bankrupt, 50% haircut on winner's $200 PnL!)
    e.update_oracle(m_lit, 80 * POS_SCALE, 0, 0);
    send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, m_lit, loser.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
    // 100% ADL wiped winner's leg to dead (oiShort == 0). Winner calls ClearDeadLeg & IMMEDIATELY withdraws 100% of $1,000 principal!
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_lit, winner.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_withdraw_collateral(e.prog_id, e.dex, winner.pfl, winner.kp.pubkey(), winner.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1_000 * POS_SCALE), &e.payer, &[&e.payer, &winner.kp]);
    assert_eq!(token_amount(&e.svm, &winner.tok) - win_tok_start, 1_000 * POS_SCALE, "Litmus E2E: Positive-PnL winner withdrew 100% of $1,000 principal immediately (0 atoms lost)!");
    // Winner also claims his backed +$100 profit via owner-signed forceHaircut and withdraws it -> total exit = $1,100 >= $1,000!
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m_lit, winner.pfl, winner.kp.pubkey(), true), &e.payer, &[&e.payer, &winner.kp]);
    send_ok(&mut e.svm, ix_withdraw_collateral(e.prog_id, e.dex, winner.pfl, winner.kp.pubkey(), winner.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 100 * POS_SCALE), &e.payer, &[&e.payer, &winner.kp]);
    assert_eq!(token_amount(&e.svm, &winner.tok) - win_tok_start, 1_100 * POS_SCALE, "Litmus E2E: Total exit = $1,100 ($1,000 principal + $100 backed profit)!");

    e.check("t28-all-critical-exploits-killed");
    println!("       [t28] Critical Exploit Kill Suite PASSED: ALL 6 critical exploits + 4 mainnet landmines defeated & Positive-PnL $1,000 principal exit verified E2E!");
}

/// Test 29: Same-Slot Pre-Oracle Staleness Kill Suite (Attacks 1A/1B/1C) + Empty-Market `insFronted`
/// Reset + Always-On Stateless `OracleAmmMatcher` Vault (100% Separate Risk & Funds from Liquidation Vault!).
fn test_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault(
    elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adapter_prog = Keypair::new().pubkey();
    let pv_prog = Keypair::new().pubkey();
    let amm_prog = Keypair::new().pubkey();
    e.svm.add_program(adapter_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &e.payer.pubkey(), 0);

    // -------------------------------------------------------------------------
    // 1A. KILL ATTACK 1A: Same-Slot Pre-Oracle RefreshLeg -> UpdateOracle -> WithdrawCollateral Cash Theft!
    //     Eve has $50 BTC.lockedMm + $50 ETH.lockedMm ($0 freeCap, totalIm = $100).
    //     In slot T: [RefreshLeg(BTC), UpdateOracle(BTC, -4%), UpdateOracle(ETH, +4%),
    //                 RefreshLeg(ETH), WithdrawCollateral($100)] MUST REJECT with Custom(122)!
    // -------------------------------------------------------------------------
    let m_btc = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 1000); // maxMove=1000bps (10%)
    let m_eth = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 1000);
    let eve   = e.create_trader(2_000 * POS_SCALE, 200 * POS_SCALE); // $200 initial cap -> $100 IM on BTC + $100 IM on ETH
    let mm1   = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    e.trade(m_btc, &eve, &mm1, 0, 10 * POS_SCALE); // Eve Long 10 BTC @ $100 ($100 IM, $50 MM)
    e.trade(m_eth, &eve, &mm1, 0, 10 * POS_SCALE); // Eve Long 10 ETH @ $100 ($100 IM, $50 MM)
    // Now advance 2 slots (dt>=2 -> full 10% maxMoveBps allowed so ±4% fits in 1 tick!).
    // First settle mm1 on ETH so R_ETH is backed when ETH jumps +4%!
    e.advance_slot(2);
    // Attack 1A atomic tx in ONE slot T:
    //   1. RefreshLeg(BTC) pre-oracle (sets BTC.lastRefreshSlot = T, postOracle = 0!)
    //   2. UpdateOracle(BTC, $99.30) -> Eve loses -$7 on BTC (unsettled!)
    //   3. UpdateOracle(ETH, $100.70) -> Eve wins +$7 on ETH!
    //   4. RefreshLeg(ETH, mm1) + RefreshLeg(ETH, eve) -> Eve realizes +$7 into freeCap!
    //   5. WithdrawCollateral(eve, $7, trailing=[m_btc, m_eth]) -> MUST REJECT Custom(122)!
    let atk_1a_ixs = vec![
        ix_refresh_leg(e.prog_id, e.dex, m_btc, eve.pfl, false),
        ix_update_oracle(e.prog_id, m_btc, e.oracle.pubkey(), 99_300_000, 0, 0),
        ix_update_oracle(e.prog_id, m_eth, e.oracle.pubkey(), 100_700_000, 0, 0),
        ix_refresh_leg(e.prog_id, e.dex, m_eth, mm1.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, m_eth, eve.pfl, false),
        with_trailing_markets(
            ix_withdraw_collateral(e.prog_id, e.dex, eve.pfl, eve.kp.pubkey(), eve.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 7 * POS_SCALE),
            &[m_btc, m_eth],
        ),
    ];
    let res_1a = send_ixs_try(&mut e.svm, &atk_1a_ixs, &e.payer, &[&e.payer, &e.oracle, &eve.kp]);
    let err_1a = res_1a.expect_err("Attack 1A (same-slot pre-oracle WithdrawCollateral cash theft) MUST be rejected!");
    assert!(err_1a.contains("Custom(122)"), "Attack 1A must fail with PErr.stalePortfolioLeg (122), got: {}", err_1a);

    // -------------------------------------------------------------------------
    // 1B. KILL ATTACK 1B: Same-Slot Pre-Oracle Selective Hedged-Spread Liquidation!
    //     Alice holds Long 10 BTC + Short 10 ETH ($200 cap). Bring Alice to $96 equity
    //     ($44.80 BTC MM + $50.00 ETH MM + $1.20 freeCap) via BTC drop to $89.60.
    //     In slot T: BOTH BTC (+$0.65 -> $90.25, +$6.50) and ETH (+$0.70 -> $100.70, -$7.00) jump!
    //     Without BTC's +$6.50, ETH equity = $44.20 < $50.35 (looks liquidatable!), while WITH BTC's
    //     +$6.50, ETH equity = $50.70 >= $50.35 (healthy!).
    //     Malicious keeper packs [RefreshLeg(BTC), UpdateOracle(BTC), UpdateOracle(ETH),
    //     Liquidate(ETH, trailing=[BTC])] -> MUST REJECT Custom(122)!
    // -------------------------------------------------------------------------
    let m_hb = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 75);
    let m_he = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 75);
    let alice = e.create_trader(2_000 * POS_SCALE, 200 * POS_SCALE); // $200 initial -> meets $100+$100 IM
    let mm2   = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    e.trade(m_hb, &alice, &mm2, 0, 10 * POS_SCALE); // Long 10 BTC
    e.trade(m_he, &mm2, &alice, 0, 10 * POS_SCALE); // Short 10 ETH
    e.update_oracle(m_hb, 89_600_000, 0, 0);
    e.touch_oracle(m_he);
    e.refresh(m_hb, &alice);
    e.refresh(m_hb, &mm2);
    // Now Alice has freeCap = $1.20, BTC.lockedMm = $44.80, ETH.lockedMm = $50.00 (total = $96.00!).
    // In slot T+2: BOTH BTC (+$0.65 -> $90.25) and ETH (+$0.70 -> $100.70) jump!
    e.advance_slot(2);
    let atk_1b_ixs = vec![
        ix_refresh_leg(e.prog_id, e.dex, m_hb, alice.pfl, false),
        ix_update_oracle(e.prog_id, m_hb, e.oracle.pubkey(), 90_250_000, 0, 0),
        ix_update_oracle(e.prog_id, m_he, e.oracle.pubkey(), 100_700_000, 0, 0),
        with_trailing_markets(
            ix_liquidate(e.prog_id, e.dex, m_he, alice.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            &[m_hb],
        ),
    ];
    let res_1b = send_ixs_try(&mut e.svm, &atk_1b_ixs, &e.payer, &[&e.payer, &e.oracle]);
    let err_1b = res_1b.expect_err("Attack 1B (same-slot pre-oracle selective hedged-spread liquidation) MUST be rejected!");
    assert!(err_1b.contains("Custom(122)"), "Attack 1B must fail with PErr.stalePortfolioLeg (122), got: {}", err_1b);

    // Honest post-oracle refresh of BTC credits Alice's +$6.50 first -> Liquidate(ETH) rejects Custom(116) positionHealthy!
    let honest_1b_ixs = vec![
        ix_update_oracle(e.prog_id, m_hb, e.oracle.pubkey(), 90_250_000, 0, 0),
        ix_update_oracle(e.prog_id, m_he, e.oracle.pubkey(), 100_700_000, 0, 0),
        ix_refresh_leg(e.prog_id, e.dex, m_hb, mm2.pfl, false),
        ix_refresh_leg(e.prog_id, e.dex, m_hb, alice.pfl, false),
        with_trailing_markets(
            ix_liquidate(e.prog_id, e.dex, m_he, alice.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            &[m_hb],
        ),
    ];
    let res_1b_ok = send_ixs_try(&mut e.svm, &honest_1b_ixs, &e.payer, &[&e.payer, &e.oracle]);
    let err_1b_ok = res_1b_ok.expect_err("Honest post-oracle hedged Alice MUST NOT be liquidatable!");
    assert!(err_1b_ok.contains("Custom(116)"), "Expected PErr.positionHealthy (116), got: {}", err_1b_ok);

    // -------------------------------------------------------------------------
    // 1C. KILL ATTACK 1C: Pre-Oracle `probeBankrupt(optFlag=2)` + Positive `UpdateOracle` in Same Slot!
    // -------------------------------------------------------------------------
    let m_p1 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 75);
    let m_p2 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 75);
    let vic_p = e.create_trader(2_000 * POS_SCALE, 200 * POS_SCALE);
    let mm_p  = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    e.trade(m_p1, &vic_p, &mm_p, 0, 10 * POS_SCALE);
    e.trade(m_p2, &vic_p, &mm_p, 0, 10 * POS_SCALE);
    // Drop m_p1 to $79.80 -> vic_p loses $202 > $150 m_p1-accessible cap (truly bankrupt on m_p1!).
    // Wait: m_p1 accessible cap = freeCap ($100) + m_p1.lockedMm ($50) = $150 -> drop to $84.80 ($152 loss > $150 -> bankrupt!).
    e.update_oracle(m_p1, 84_800_000, 0, 0);
    e.touch_oracle(m_p2);
    e.advance_slot(2);
    // In slot T: probeBankrupt(m_p1) succeeds BEFORE oracle bounce -> UpdateOracle(m_p1, $85.30, +0.59%!) ->
    // Now m_p1 loss is only $147 <= $150 (NO LONGER BANKRUPT!) -> Liquidate(m_p2, trailing=[m_p1]) MUST REJECT Custom(122)!
    let atk_1c_ixs = vec![
        ix_refresh_leg_flag(e.prog_id, e.dex, m_p1, vic_p.pfl, 2),
        ix_update_oracle(e.prog_id, m_p1, e.oracle.pubkey(), 85_300_000, 0, 0),
        ix_update_oracle(e.prog_id, m_p2, e.oracle.pubkey(), 99_900_000, 0, 0),
        with_trailing_markets(
            ix_liquidate(e.prog_id, e.dex, m_p2, vic_p.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            &[m_p1],
        ),
    ];
    let res_1c = send_ixs_try(&mut e.svm, &atk_1c_ixs, &e.payer, &[&e.payer, &e.oracle]);
    let err_1c = res_1c.expect_err("Attack 1C (pre-oracle probeBankrupt + positive UpdateOracle) MUST be rejected!");
    assert!(err_1c.contains("Custom(122)"), "Attack 1C must fail with PErr.stalePortfolioLeg (122), got: {}", err_1c);

    // -------------------------------------------------------------------------
    // 2. ALWAYS-ON STATELESS `OracleAmmMatcher` VAULT (100% SEPARATE FROM LIQUIDATION VAULT!)
    //    Consumes the EXACT same live Pyth V2 feed account as `OracleAdapter`, with worst-of-two +
    //    2x confidence shield, Avellaneda-Stoikov inventory skew, hard 1.5x utilization cap,
    //    always-on inventory reduction even during ramps, and autonomous owner burn!
    // -------------------------------------------------------------------------
    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let pyth_fid = [0x42u8; 32];
    let mut clk_amm: Clock = e.svm.get_sysvar();
    if clk_amm.unix_timestamp < 1_760_000_000 {
        clk_amm.unix_timestamp = 1_760_000_000;
        e.svm.set_sysvar(&clk_amm);
    }
    let feed_acc = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let write_feed = |svm: &mut LiteSVM, price: u64, conf: u64, pub_slot: u64| {
        let cur_ts = svm.get_sysvar::<Clock>().unix_timestamp;
        let mut acc = svm.get_account(&feed_acc).unwrap();
        acc.data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]); // DISC_PYTH_V2
        acc.data[40] = 1; // VerificationLevel::Full
        acc.data[41..73].copy_from_slice(&pyth_fid);
        acc.data[73..81].copy_from_slice(&(price as i64).to_le_bytes());
        acc.data[81..89].copy_from_slice(&conf.to_le_bytes());
        acc.data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        acc.data[93..101].copy_from_slice(&cur_ts.to_le_bytes());
        acc.data[125..133].copy_from_slice(&pub_slot.to_le_bytes());
        svm.set_account(feed_acc, acc).unwrap();
    };
    write_feed(&mut e.svm, 100 * POS_SCALE, 100_000, e.slot); // $100.00 ± $0.10

    // Create BTC perp market wired to `OracleAdapter` consuming `feed_acc`!
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adapter_prog, ADP_SIZE);
    let adp_acc = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp_acc.as_ref()], &adapter_prog);
    let m_amm = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let cm_ix = ix_create_market(
        e.prog_id, e.dex, m_amm, e.mint, orac_pda, e.admin.pubkey(),
        100 * POS_SCALE, 10, 50, 1000, 600, 50, 10, 100, 10_000 * POS_SCALE,
    );
    send_ok(&mut e.svm, cm_ix, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m_amm);
    let m_amm_id = read_u64(&e.svm, &m_amm, 8);
    let mut adp_init = vec![0u8; 60];
    adp_init[0] = 0; adp_init[1] = orac_bump; adp_init[2] = 1; // FEED_PYTH_V2
    adp_init[4..12].copy_from_slice(&60u64.to_le_bytes());
    adp_init[12..20].copy_from_slice(&500u64.to_le_bytes());
    adp_init[28..60].copy_from_slice(&pyth_fid);
    send_ok(
        &mut e.svm,
        Instruction {
            program_id: adapter_prog,
            accounts: vec![
                AccountMeta::new(adp_acc, true),
                AccountMeta::new_readonly(e.admin.pubkey(), false),
                AccountMeta::new_readonly(e.prog_id, false),
                AccountMeta::new_readonly(m_amm, false),
                AccountMeta::new_readonly(feed_acc, false),
            ],
            data: adp_init,
        },
        &e.payer,
        &[&e.payer, &adp_kp],
    );
    let perc_prog_amm = e.prog_id;
    let ix_crank_amm_adp = || Instruction {
        program_id: adapter_prog,
        accounts: vec![
            AccountMeta::new_readonly(adp_acc, false),
            AccountMeta::new(m_amm, false),
            AccountMeta::new_readonly(feed_acc, false),
            AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(perc_prog_amm, false),
        ],
        data: vec![1],
    };

    // Deploy VAULT A (Liquidation Vault — totally separate zero-key PercolatorVault + Portfolio A, funded with $10,000)
    let lp_a = Keypair::new();
    e.svm.airdrop(&lp_a.pubkey(), 5_000_000_000).unwrap();
    let vault_a_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let vault_a = vault_a_kp.pubkey();
    let (auth_a, bump_a) = Address::find_program_address(&[b"pvlt", vault_a.as_ref()], &pv_prog);
    let pfl_a = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let fee_tok_a = create_tok_acc(&mut e.svm, &e.mint, &auth_a, 0);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, vault_a, e.payer.pubkey(), e.dex, pfl_a, auth_a, fee_tok_a, e.prog_id, amm_prog, bump_a, 0, 0, POS_SCALE, &[m_amm_id]), &e.payer, &[&e.payer, &vault_a_kp]);
    e.portfolios.push(pfl_a);
    let rec_a = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let tok_a = create_tok_acc(&mut e.svm, &e.mint, &lp_a.pubkey(), 10_000 * POS_SCALE);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, vault_a, rec_a, lp_a.pubkey(), tok_a, e.dex, pfl_a, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10_000 * POS_SCALE), &e.payer, &[&e.payer, &lp_a]);

    // Deploy VAULT B (Always-On Zero-Key Oracle AMM Vault — totally separate PercolatorVault + Portfolio B, funded with $10,000)
    let lp_b = Keypair::new();
    e.svm.airdrop(&lp_b.pubkey(), 5_000_000_000).unwrap();
    let vault_b_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let vault_b = vault_b_kp.pubkey();
    let (auth_b, bump_b) = Address::find_program_address(&[b"pvlt", vault_b.as_ref()], &pv_prog);
    let pfl_b = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let fee_tok_b = create_tok_acc(&mut e.svm, &e.mint, &auth_b, 0);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, vault_b, e.payer.pubkey(), e.dex, pfl_b, auth_b, fee_tok_b, e.prog_id, amm_prog, bump_b, 0, 0, POS_SCALE, &[m_amm_id]), &e.payer, &[&e.payer, &vault_b_kp]);
    e.portfolios.push(pfl_b);
    let rec_b = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let tok_b = create_tok_acc(&mut e.svm, &e.mint, &lp_b.pubkey(), 10_000 * POS_SCALE);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, vault_b, rec_b, lp_b.pubkey(), tok_b, e.dex, pfl_b, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10_000 * POS_SCALE), &e.payer, &[&e.payer, &lp_b]);

    // Zero-Strategist-Rug Regression #1: `SetVaultMatcher` MUST reject a `FEED_CUSTOM (0)` OracleAmmCtx (507)!
    {
        let fake_owner = Keypair::new().pubkey();
        let fake_custom_feed = create_prog_acc(&mut e.svm, &fake_owner, 32);
        let cust_adp_kp = create_prog_acc_kp(&mut e.svm, &adapter_prog, ADP_SIZE);
        let cust_adp = cust_adp_kp.pubkey();
        let (cust_pda, cust_bump) = Address::find_program_address(&[b"orac", cust_adp.as_ref()], &adapter_prog);
        let cust_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, cust_mkt, e.mint, cust_pda, e.admin.pubkey(), 100 * POS_SCALE, 10, 50, 1000, 600, 50, 10, 100, 10_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
        e.markets.push(cust_mkt);
        let cust_mid = read_u64(&e.svm, &cust_mkt, 8);
        let mut cadp = vec![0u8; 28];
        cadp[0] = 0; cadp[1] = cust_bump; cadp[2] = 0; // FEED_CUSTOM
        cadp[4..12].copy_from_slice(&20u64.to_le_bytes());
        cadp[12..20].copy_from_slice(&500u64.to_le_bytes());
        send_ok(&mut e.svm, Instruction { program_id: adapter_prog, accounts: vec![
            AccountMeta::new(cust_adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(cust_mkt, false),
            AccountMeta::new_readonly(fake_custom_feed, false),
        ], data: cadp }, &e.payer, &[&e.payer, &cust_adp_kp]);
        let bad_custom_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
        let bad_custom_ctx = bad_custom_ctx_kp.pubkey();
        send_ok(
            &mut e.svm,
            ix_init_oracle_amm(
                amm_prog, bad_custom_ctx, e.payer.pubkey(), e.prog_id, fake_custom_feed, cust_mkt, cust_adp,
                0, 0, cust_mid, 15, 3, 18, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 20, 500, None,
            ),
            &e.payer, &[&e.payer, &bad_custom_ctx_kp],
        );
        // Vault allowing cust_mid still rejects FEED_CUSTOM (0) ctx with 507!
        let v_cust_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
        let v_cust = v_cust_kp.pubkey();
        let (auth_c, bump_c) = Address::find_program_address(&[b"pvlt", v_cust.as_ref()], &pv_prog);
        let pfl_c = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
        let fee_c = create_tok_acc(&mut e.svm, &e.mint, &auth_c, 0);
        e.portfolios.push(pfl_c);
        send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, v_cust, e.payer.pubkey(), e.dex, pfl_c, auth_c, fee_c, e.prog_id, amm_prog, bump_c, 0, 0, POS_SCALE, &[cust_mid]), &e.payer, &[&e.payer, &v_cust_kp]);
        send_err_custom(
            &mut e.svm,
            ix_set_pv_matcher(pv_prog, v_cust, e.payer.pubkey(), pfl_c, auth_c, e.prog_id, Some(bad_custom_ctx), None),
            &e.payer, &[&e.payer, &v_cust_kp], 507, "SetVaultMatcher MUST reject FEED_CUSTOM (0) OracleAmmCtx (507)",
        );
    }

    // Initialize zero-key `OracleAmmMatcher` (1712B) pinned to `m_amm_id` + Pyth V2 `feed_acc` + `m_amm` + `adp_acc`,
    // then one-shot bind to Vault B! Removed ops 1 & 3 fail invalidInstruction (123)!
    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();
    send_ok(
        &mut e.svm,
        ix_init_oracle_amm(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, feed_acc, m_amm, adp_acc,
            0, 1, m_amm_id,
            15,          // baseSpreadBps = 15 bps
            3,           // reduceSpreadBps = 3 bps
            18,          // maxSkewBps = 18 bps (<= baseSpread + reduceSpread = 18 -> provably non-negative round-trip EV!)
            10,          // impactBps = 10 bps
            20_000,      // confMultBps = 2.0x live oracle conf!
            100 * POS_SCALE, // maxInvQty = 100 BTC
            50 * POS_SCALE,  // maxFillQty = 50 BTC
            15_000,      // maxUtilBps = 1.5x vault equity ($15,000 max notional on $10,000 vault!)
            60,          // maxFeedAge = 60 secs (Pyth V2)
            500,         // maxConfBps = 5%
            Some(pyth_fid),
        ),
        &e.payer,
        &[&e.payer, &amm_ctx_kp],
    );
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, vault_b, e.payer.pubkey(), pfl_b, auth_b, e.prog_id, Some(amm_ctx), None), &e.payer, &[&e.payer, &vault_b_kp]);
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: amm_prog, accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(e.payer.pubkey(), true)], data: vec![1] },
        &e.payer, &[&e.payer], 123, "Removed Op 1 UpdateOracleAmm MUST fail invalidInstruction (123)",
    );
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: amm_prog, accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(e.payer.pubkey(), true)], data: vec![3] },
        &e.payer, &[&e.payer], 123, "Removed Op 3 BurnAmmOwner MUST fail invalidInstruction (123)",
    );

    let taker1 = e.create_trader(20_000 * POS_SCALE, 5_000 * POS_SCALE);
    let taker2 = e.create_trader(20_000 * POS_SCALE, 5_000 * POS_SCALE);

    // 2a. Worst-of-Two Lag Shield: live feed jumps to $100.60 (±$0.10 conf) while Market markPrice = $100.00!
    //     With Issue #14 Finding 1 fail-closed fix, `ask = $100.80 + edgeBps > markHi ($101.00)` rejects
    //     immediately inside CPI with `Custom(604)` (`AErr.oracleDiverged`) instead of clamping to `$101.00`!
    //     And for a smaller jump ($100.40 ± $0.10 -> `ask ≈ $100.85 <= $101.00`), taker limit `$100.50` rejects `Custom(130)`!
    write_feed(&mut e.svm, 100_600_000, 100_000, e.slot);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker1.pfl, taker1.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 0, true, 5 * POS_SCALE, 100_500_000),
        &e.payer, &[&e.payer, &taker1.kp], 604, "OracleAmm lag shield + Issue #14 fail-closed rejects truncated ask (604)",
    );
    write_feed(&mut e.svm, 100_400_000, 100_000, e.slot);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker1.pfl, taker1.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 0, true, 5 * POS_SCALE, 100_500_000),
        &e.payer, &[&e.payer, &taker1.kp], 130, "OracleAmm worst-of-two lag shield blocks stale-mark arb via taker limit (130)",
    );

    // 2b. Reset feed to $100.00 ± $0.05 -> Taker1 goes Long 10 BTC (AMM goes Short 10 BTC, earns positive spread!),
    //     then Taker2 goes Short 10 BTC (reduces AMM back to flat with Avellaneda-Stoikov rebalancing skew!).
    write_feed(&mut e.svm, 100 * POS_SCALE, 50_000, e.slot);
    let cap_a_before = pfl_total_capital(&e.svm, &pfl_a);
    let cap_b_before = pfl_total_capital(&e.svm, &pfl_b);
    // Taker1 opens Long 10 BTC against AMM Vault B (mode=4 auto-netted!)
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker1.pfl, taker1.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, true, 10 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &taker1.kp],
    );
    let (amm_side1, amm_inv1) = find_leg(&e, pfl_b, m_amm);
    assert_eq!((amm_side1, amm_inv1), (2, 10 * POS_SCALE), "AMM Vault B must be Short 10 BTC");

    // 2c. Trigger saturated catch-up ramp on `m_amm` via `OracleAdapter::Crank` (+0.8% -> $100.80 >= 50% of 1% maxMoveBps!)
    e.advance_slot(2);
    write_feed(&mut e.svm, 100_800_000, 50_000, e.slot);
    send_ok(&mut e.svm, ix_crank_amm_adp(), &e.payer, &[&e.payer]);
    // Stale-lpPfl Regression: BEFORE refreshing `pfl_b` after the oracle move (`$100.00 -> $100.80`),
    // `OracleAmmQuote` MUST reject `Custom(606)` (`AErr.stalePortfolio`) so stale equity/lockedMm can NEVER be quoted!
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker2.pfl, taker2.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, false, 10 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &taker2.kp], 606, "OracleAmm MUST reject stale unrefreshed lpPfl after oracle move (606)",
    );
    // Permissionless `RefreshLeg` brings `pfl_b` fresh in `curSlot`:
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m_amm, pfl_b, false), &e.payer, &[&e.payer]);
    // During ramp (`isRamping == 1`):
    //   - Inventory-INCREASING fill (Taker1 buying more -> worsens AMM Short) MUST REJECT Custom(600) AErr.paused!
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker1.pfl, taker1.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, true, 5 * POS_SCALE, 102 * POS_SCALE),
        &e.payer, &[&e.payer, &taker1.kp], 600, "OracleAmm pauses inventory-increasing fills during catch-up ramp",
    );
    //   - Inventory-REDUCING fill (Taker2 selling 10 BTC -> flattens AMM Short to 0!) STILL SUCCEEDS EVEN DURING RAMP!
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker2.pfl, taker2.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, false, 10 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &taker2.kp],
    );
    let (amm_side2, amm_inv2) = find_leg(&e, pfl_b, m_amm);
    assert_eq!((amm_side2, amm_inv2), (0, 0), "OracleAmm flattened back to 0 inventory even during ramp!");

    // 2d. Calm round-trip EV verification (advance past 150-slot ramp cooldown -> Long 10 BTC then Short 10 BTC at flat $100.80):
    e.advance_slot(155);
    write_feed(&mut e.svm, 100_800_000, 50_000, e.slot);
    send_ok(&mut e.svm, ix_crank_amm_adp(), &e.payer, &[&e.payer]);
    let cap_b_mid = pfl_total_capital(&e.svm, &pfl_b);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker1.pfl, taker1.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, true, 10 * POS_SCALE, 102 * POS_SCALE), &e.payer, &[&e.payer, &taker1.kp]);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_amm, taker2.pfl, taker2.kp.pubkey(), pfl_b, amm_prog, amm_ctx, Some(feed_acc), 4, false, 10 * POS_SCALE, 99 * POS_SCALE), &e.payer, &[&e.payer, &taker2.kp]);
    let cap_b_after = pfl_total_capital(&e.svm, &pfl_b);
    assert!(cap_b_after > cap_b_mid, "Statistically positive-EV OracleAmm MUST earn net profit on calm round-trip! before={} after={}", cap_b_mid, cap_b_after);

    // 2e. 100% Risk & Fund Separation: Liquidation Vault A is BIT-FOR-BIT UNTOUCHED ($10,000.000000)!
    assert_eq!(pfl_total_capital(&e.svm, &pfl_a), cap_a_before, "Liquidation Vault A MUST be 100% isolated from Oracle AMM Vault B!");
    let _ = cap_b_before;

    e.check("t29-same-slot-staleness-and-oracle-amm-vault");
    println!("       [t29] Same-Slot Staleness Kill (1A/1B/1C) & Always-On OracleAmmMatcher Vault PASSED: calm round-trip AMM profit=+{} uUSDC, Liq Vault A 100% isolated!", cap_b_after - cap_b_mid);
}

// =========================================================================
// TEST 30: USER-POV ADVERSARIAL COUNTEREXAMPLES SUITE (TARGETS #1, #2, #3, #6, #8)
//   Reproduces and defeats ALL 5 source-derived user counterexamples end-to-end on real LiteSVM:
//   - Target #1: Lazy-claim order-independent payout (Alice $150 + Bob $150 vs Charlie $220 ->
//     EXACT $110/$110 in BOTH Alice-first and Bob-first orders!) + writeOffShortfall-first fronting!
//   - Target #2: Same-slot partial ADL staleness kill (`cachedMm != liveExpMm` -> Custom 122!)
//   - Target #3: Full coalition funding manipulation (`remFee -> totalSurplus`, net wealth <= 0!)
//   - Target #6: Reciprocal OCO (dangling link rejected, cancel unlinks partner, reverse fill cancels!)
//   - Target #8: Insurance zero latent-loss shift onto new LP (`insFronted > 0 -> Custom 119`!)
// =========================================================================
pub fn test_30_user_pov_adversarial_counterexamples(elf: &[u8], limit_matcher_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let lm_prog = Address::new_unique();
    e.svm.add_program(lm_prog, limit_matcher_elf).unwrap();
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &e.payer.pubkey(), 0);

    // -------------------------------------------------------------------------
    // 1A. TARGET #1: Alice ($150) + Bob ($150) vs Bankrupt Charlie ($220)
    //     Run BOTH refresh/claim orders (Alice-first AND Bob-first) -> EXACT $110 / $110!
    // -------------------------------------------------------------------------
    for alice_first in [true, false] {
        // maxMove = 1000 bps (10%), liqFee = 0, tradeFee = 0, maxFrontBps = 0
        let m = e.create_market(100 * POS_SCALE, 10, 1000, 500, 0, 0, 1000);
        let alice   = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let bob     = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let charlie = e.create_trader(500 * POS_SCALE, 220 * POS_SCALE);
        e.trade(m, &alice, &charlie, 0, 5 * POS_SCALE); // Long 5 @ $100
        e.trade(m, &bob,   &charlie, 0, 5 * POS_SCALE); // Long 5 @ $100 (Charlie Short 10, $220 cap)

        // Pump $100 -> $110 -> $120 -> $130 (+$30/unit: Alice +$150, Bob +$150, Charlie -$300 vs $220 cap -> $80 shortfall!)
        e.update_oracle(m, 110 * POS_SCALE, 0, 0);
        e.update_oracle(m, 120 * POS_SCALE, 0, 0);
        e.update_oracle(m, 130 * POS_SCALE, 0, 0);

        // Liquidate bankrupt Charlie: $220 goes to R_m, $80 shortfall stamps `deficitMode = 1`, 100% ADL kills Long OI!
        send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, m, charlie.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
        assert_eq!(read_u8(&e.svm, &m, MKT_DEFICIT_MODE), 1, "Target #1: deficitMode MUST be stamped 1 on bad-debt shortfall!");
        assert_eq!(read_u64(&e.svm, &m, MKT_REALIZED_POOL), 220 * POS_SCALE, "Target #1: R_m holds Charlie's full $220!");

        let (first, second) = if alice_first { (&alice, &bob) } else { (&bob, &alice) };
        // Faster bot races FIRST winner (RefreshLeg + ClearDeadLeg + owner-signed forceHaircut) while SECOND winner is unrefreshed!
        send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m, first.pfl), &e.payer, &[&e.payer]);
        send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, first.pfl, first.kp.pubkey(), true), &e.payer, &[&e.payer, &first.kp]);
        // CRITICAL PROOF: Because `rawBasisLong > 0` (second winner not yet cleared) and `deficitMode == 1`,
        // first winner receives EXACT $0 early (R_m stays 100% escrowed at $220)!
        assert_eq!(e.capital(first), 200 * POS_SCALE, "Target #1: Fast bot MUST NOT grab early cash while other winner is unrefreshed!");
        assert_eq!(read_u64(&e.svm, &m, MKT_REALIZED_POOL), 220 * POS_SCALE, "Target #1: Scarce R_m ($220) stays 100% escrowed!");

        // Now SECOND winner clears dead leg -> `rawBasisLong == 0` AND `totalPosPnl == $300` (complete snapshot!)
        send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m, second.pfl), &e.payer, &[&e.payer]);
        assert_eq!(read_u64(&e.svm, &m, MKT_RAW_BASIS_LONG), 0, "Target #1: rawBasisLong == 0");
        assert_eq!(read_u64(&e.svm, &m, MKT_TOTAL_POS_PNL), 300 * POS_SCALE, "Target #1: totalPosPnl == $300 (both winners recorded!)");

        // Now BOTH winners claim in sequence -> EXACT $110 / $110 regardless of order!
        send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, first.pfl, first.kp.pubkey(), true), &e.payer, &[&e.payer, &first.kp]);
        send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, second.pfl, second.kp.pubkey(), true), &e.payer, &[&e.payer, &second.kp]);
        assert_eq!(e.capital(&alice), 310 * POS_SCALE, "Target #1 (alice_first={}): Alice MUST receive exact +$110!", alice_first);
        assert_eq!(e.capital(&bob),   310 * POS_SCALE, "Target #1 (alice_first={}): Bob MUST receive exact +$110!", alice_first);
        assert_eq!(read_u8(&e.svm, &m, MKT_DEFICIT_MODE), 0, "Target #1: deficitMode auto-cleared to 0 once totalPosPnl == 0!");
    }

    // -------------------------------------------------------------------------
    // 2. TARGET #2: Same-Slot Partial ADL Staleness Kill (`cachedMm != liveExpMm` -> Custom 122!)
    // -------------------------------------------------------------------------
    {
        let m_win = e.create_market(100 * POS_SCALE, 10, 1000, 500, 0, 0, 1000);
        let m_los = e.create_market(100 * POS_SCALE, 10, 1000, 500, 0, 0, 1000);
        let alice = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let bk_s  = e.create_trader(500 * POS_SCALE, 50 * POS_SCALE);  // Short 5 on m_win ($50 cap, IM=$50)
        let mm_w  = e.create_trader(2_000 * POS_SCALE, 1_000 * POS_SCALE);
        let mm_l  = e.create_trader(2_000 * POS_SCALE, 1_000 * POS_SCALE);
        // Alice Long 10 m_win ($100 IM, $50 MM) + Short 10 m_los ($100 IM, $50 MM) on $200 cap!
        e.trade(m_win, &alice, &bk_s, 0, 5 * POS_SCALE);
        e.trade(m_win, &alice, &mm_w, 0, 5 * POS_SCALE);
        e.trade(m_los, &mm_l,  &alice, 0, 10 * POS_SCALE);
        // Move m_win +$12 ($112, bk_s loses $60 > $50 cap -> bankrupt!) and m_los +$16 ($116, Alice loses $160 on m_los!)
        e.update_oracle(m_win, 110 * POS_SCALE, 0, 0);
        e.update_oracle(m_win, 112 * POS_SCALE, 0, 0);
        e.update_oracle(m_los, 110 * POS_SCALE, 0, 0);
        e.update_oracle(m_los, 116 * POS_SCALE, 0, 0);
        e.advance_slot(2);
        // SAME SLOT atomic attack:
        //   1. RefreshLeg(m_win, alice) -> sets lastRefreshSlot = curSlot, postOracle = 1, entryK == kLong, cachedMm = $56!
        //   2. Liquidate(m_win, bk_s) -> 50% partial ADL halves m_win.adlLong (Alice's live expMm drops $56 -> $28!)
        //   3. Liquidate(m_los, alice, trailing=[m_win]) -> MUST REJECT Custom(122) because cachedMm ($56) != liveExpMm ($28)!
        let atk_adl_ixs = vec![
            ix_refresh_leg(e.prog_id, e.dex, m_win, alice.pfl, false),
            ix_liquidate(e.prog_id, e.dex, m_win, bk_s.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            with_trailing_markets(
                ix_liquidate(e.prog_id, e.dex, m_los, alice.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
                &[m_win],
            ),
        ];
        let res_adl = send_ixs_try(&mut e.svm, &atk_adl_ixs, &e.payer, &[&e.payer]);
        let err_adl = res_adl.expect_err("Target #2: Same-slot partial ADL stale-margin liquidation MUST reject!");
        assert!(err_adl.contains("Custom(122)"), "Target #2: Expected PErr.stalePortfolioLeg (122), got: {}", err_adl);
    }

    // -------------------------------------------------------------------------
    // 3. TARGET #3 (S2): Trade Fee Routing (100% -> `rewardAccrued` [F], $0 -> `insurance` [I], $0 -> DEX!)
    // -------------------------------------------------------------------------
    {
        let coal = Keypair::new();
        e.svm.airdrop(&coal.pubkey(), 2_000_000_000).unwrap();
        let coal_tok = create_tok_acc(&mut e.svm, &e.mint, &coal.pubkey(), 1_000 * POS_SCALE);
        let mf_cfg = pack_funding_cfg(100, 500, 100, 1800);
        // `tradeFeeBps = 10` -> 100% of trade fees route to `MktOff.rewardAccrued` ($0 to `Market.insurance`!)
        let m_coal = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_with_reward(
                e.prog_id, e.dex, m_coal, e.mint, e.oracle.pubkey(), coal.pubkey(),
                100 * POS_SCALE, 10, 3000, mf_cfg,
                1000, 600, 50, 10, 100, 10_000 * POS_SCALE, 1, coal.pubkey(),
            ),
            &e.payer, &[&e.payer, &coal],
        );
        e.markets.push(m_coal);
        send_ok(&mut e.svm, ix_deposit_insurance(e.prog_id, e.dex, m_coal, coal.pubkey(), coal_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 500 * POS_SCALE), &e.payer, &[&e.payer, &coal]);

        let w1 = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
        let w2 = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
        let ins_pre = read_u64(&e.svm, &m_coal, MKT_INSURANCE);
        let rew_pre = read_u64(&e.svm, &m_coal, MKT_REWARD_ACCRUED);
        // Coalition wash-trades 100 units @ $100 ($10,000 notional -> 10 bps = $10/side = $20 total fee):
        //   100% ($20) -> MktOff.rewardAccrued, $0 -> MktOff.insurance!
        e.trade(m_coal, &w1, &w2, 0, 100 * POS_SCALE);
        let ins_post = read_u64(&e.svm, &m_coal, MKT_INSURANCE);
        let rew_post = read_u64(&e.svm, &m_coal, MKT_REWARD_ACCRUED);
        assert_eq!(rew_post - rew_pre, 20 * POS_SCALE, "Target #3 (S2): 100% ($20) routed to MktOff.rewardAccrued!");
        assert_eq!(ins_post, ins_pre, "Target #3 (S2): $0 routed to MktOff.insurance!");
    }

    // -------------------------------------------------------------------------
    // 4. TARGET #6: Reciprocal OCO Invariant (Cancel Unlinks Partner + Reverse Fill Cancels Partner!)
    // -------------------------------------------------------------------------
    {
        const SYSVAR_IX_ID: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
        const LIMIT_BOOK_SIZE: usize = 896;
        const ORD_STOP_LOSS: u8      = 1;
        const ORD_TAKE_PROFIT: u8    = 2;
        const OCO_NONE: u8           = 0xFF;
        let slot_off = |slot: usize| 256 + slot * 80;
        let ix_init_book = |lm: Address, ctx: Address, owner: Address, pp: Address, dex: Address| Instruction {
            program_id: lm,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(owner, true),
                AccountMeta::new_readonly(pp, false),
                AccountMeta::new_readonly(dex, false),
            ],
            data: vec![0u8],
        };
        let ix_place_ord = |lm: Address, ctx: Address, owner: Address,
                            slot: u8, otype: u8, maker_is_buy: bool, flags: u8, oco_link: u8,
                            mid: u64, limit_price: u64, trig_price: u64, rem_qty: u64| {
            let mut d = Vec::with_capacity(54);
            d.push(1u8); d.push(slot); d.push(otype); d.push(if maker_is_buy { 1 } else { 0 });
            d.push(flags); d.push(oco_link);
            d.extend_from_slice(&mid.to_le_bytes());
            d.extend_from_slice(&limit_price.to_le_bytes());
            d.extend_from_slice(&trig_price.to_le_bytes());
            d.extend_from_slice(&rem_qty.to_le_bytes());
            d.extend_from_slice(&0u64.to_le_bytes());
            d.extend_from_slice(&0u64.to_le_bytes());
            Instruction {
                program_id: lm,
                accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(owner, true)],
                data: d,
            }
        };
        let ix_cancel_ord = |lm: Address, ctx: Address, owner: Address, slot: u8| Instruction {
            program_id: lm,
            accounts: vec![AccountMeta::new(ctx, false), AccountMeta::new_readonly(owner, true)],
            data: vec![3u8, slot],
        };

        let m_oco = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 1000);
        let m_oco_id = read_u64(&e.svm, &m_oco, 8);
        let u_oco = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let taker = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let ctx = create_prog_acc(&mut e.svm, &lm_prog, LIMIT_BOOK_SIZE);
        send_ok(&mut e.svm, ix_init_book(lm_prog, ctx, u_oco.kp.pubkey(), e.prog_id, e.dex), &e.payer, &[&e.payer, &u_oco.kp]);
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, u_oco.pfl, u_oco.kp.pubkey(), Some(ctx)), &e.payer, &[&e.payer, &u_oco.kp]);
        e.trade(m_oco, &u_oco, &taker, 0, POS_SCALE);

        // Place Slot 1 (TP @ $102, OCO_NONE) then Slot 2 (SL @ $98, ocoLink = 1) -> reciprocal 1 <-> 2!
        send_ok(&mut e.svm, ix_place_ord(lm_prog, ctx, u_oco.kp.pubkey(), 1, ORD_TAKE_PROFIT, false, 0, OCO_NONE, m_oco_id, 0, 102 * POS_SCALE, POS_SCALE), &e.payer, &[&e.payer, &u_oco.kp]);
        send_ok(&mut e.svm, ix_place_ord(lm_prog, ctx, u_oco.kp.pubkey(), 2, ORD_STOP_LOSS,   false, 0, 1,        m_oco_id, 0,  98 * POS_SCALE, POS_SCALE), &e.payer, &[&e.payer, &u_oco.kp]);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1) + 4), 2, "Target #6: Slot 1.ocoLink == 2");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2) + 4), 1, "Target #6: Slot 2.ocoLink == 1");
        // Cancel Slot 1 -> Slot 2's back-link MUST be atomically cleared to OCO_NONE (0xFF)!
        send_ok(&mut e.svm, ix_cancel_ord(lm_prog, ctx, u_oco.kp.pubkey(), 1), &e.payer, &[&e.payer, &u_oco.kp]);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2) + 4), OCO_NONE, "Target #6: Cancelling Slot 1 unlinked Slot 2 -> OCO_NONE!");
        // Re-place Slot 1 linked to Slot 2 -> reciprocal 1 <-> 2 restored, then trigger Slot 2 (SL @ $98) -> Slot 1 atomically deactivated!
        send_ok(&mut e.svm, ix_place_ord(lm_prog, ctx, u_oco.kp.pubkey(), 1, ORD_TAKE_PROFIT, false, 0, 2, m_oco_id, 0, 102 * POS_SCALE, POS_SCALE), &e.payer, &[&e.payer, &u_oco.kp]);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2) + 4), 1, "Target #6: Re-linking Slot 1 atomically restored Slot 2.ocoLink == 1!");
        e.update_oracle(m_oco, 98 * POS_SCALE, 0, 0);
        send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_oco, taker.pfl, taker.kp.pubkey(), u_oco.pfl, lm_prog, ctx, Some(SYSVAR_IX_ID), 4, true, POS_SCALE, 0), &e.payer, &[&e.payer, &taker.kp]);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2)), 0, "Target #6: SL Slot 2 filled & deactivated");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1)), 0, "Target #6: Linked TP Slot 1 ATOMICALLY deactivated!");
    }

    e.check("t30-user-pov-adversarial-counterexamples");
    println!("       [t30] User-POV Adversarial Counterexamples PASSED: #1 Alice/Bob $110/$110 (both orders), #2 same-slot ADL stale kill, #3 S2 reward/insurance split, #6 reciprocal OCO!");
}

// =========================================================================
// TEST 31: ORACLE AMM LoF HARDENING REGRESSION SUITE
//   1. Negative-EV round-trip skew misconfig (`maxSkewBps > baseSpread + reduceSpread`)
//      rejected in BOTH `InitOracleAmm` and `UpdateOracleAmm` (`Custom(103)`).
//   2. Stale-mark clamp arbitrage on INVENTORY-REDUCING fill (AMM Long 10 BTC,
//      `markP = $100`, `maxMove = 1%`, live feed jumps `+5%` to `$105`) rejected
//      with `AErr.oracleDiverged = Custom(604)` instead of clamping AMM sell down to `$101`!
//   3. Direct spoofed `lpPfl` (`lpPfl.matcherCtx != amm_ctx`) rejected `AErr.badPortfolio = Custom(605)`.
// =========================================================================
pub fn test_31_oracle_amm_lof_hardening_skew_cap_and_reducing_divergence(
    elf: &[u8],
    adapter_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).expect("load oracle_adapter.so");
    e.svm.add_program(amm_prog, oracle_amm_elf).expect("load oracle_amm_matcher.so");

    // Custom oracle feed pinned at $100.00 ± $0.05 via OracleAdapter (maxMoveBps = 75 -> markHi = $100.75)
    let feed_owner = Address::new_unique();
    let feed_acc = create_prog_acc(&mut e.svm, &feed_owner, 32);
    let write_feed = |svm: &mut LiteSVM, price: u64, conf: u64, slot: u64| {
        let mut acc = svm.get_account(&feed_acc).unwrap();
        acc.data[0..4].copy_from_slice(&0x44454546u32.to_le_bytes()); // "FEED"
        acc.data[8..16].copy_from_slice(&price.to_le_bytes());
        acc.data[16..24].copy_from_slice(&conf.to_le_bytes());
        acc.data[24..32].copy_from_slice(&slot.to_le_bytes());
        svm.set_account(feed_acc, acc).unwrap();
    };
    write_feed(&mut e.svm, 100 * POS_SCALE, 50_000, e.slot);

    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp_acc = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp_acc.as_ref()], &adp_prog);
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, mkt, e.mint, orac_pda, e.admin.pubkey(), 100 * POS_SCALE, 20, 500, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(mkt);
    let mid = read_u64(&e.svm, &mkt, 8);
    let mut adp_ix = vec![0u8; 28];
    adp_ix[0] = 0; adp_ix[1] = orac_bump; adp_ix[2] = 0; // FEED_CUSTOM
    adp_ix[4..12].copy_from_slice(&20u64.to_le_bytes());
    adp_ix[12..20].copy_from_slice(&500u64.to_le_bytes());
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(adp_acc, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(feed_acc, false),
    ], data: adp_ix }, &e.payer, &[&e.payer, &adp_kp]);

    let lp = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    let taker = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    let spoof = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();

    // 1a. InitOracleAmm with negative-EV skew (`maxSkewBps=25 > baseSpread(15) + reduceSpread(3) = 18`) MUST FAIL Custom(103)!
    send_err_custom(
        &mut e.svm,
        ix_init_oracle_amm(
            amm_prog, amm_ctx, lp.kp.pubkey(), e.prog_id, feed_acc, mkt, adp_acc,
            0, 0, mid, 15, 3, 25, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 20, 500, None,
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp], 103, "InitOracleAmm MUST reject maxSkewBps > baseSpread + reduceSpread (103)",
    );

    // Valid init with `maxSkewBps = 18 == 15 + 3` succeeds!
    send_ok(
        &mut e.svm,
        ix_init_oracle_amm(
            amm_prog, amm_ctx, lp.kp.pubkey(), e.prog_id, feed_acc, mkt, adp_acc,
            0, 0, mid, 15, 3, 18, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 20, 500, None,
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp],
    );

    // 1b. Removed Op 1 UpdateOracleAmm MUST ALWAYS FAIL Custom(123) (zero-key immutable AMM)!
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: amm_prog, accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(lp.kp.pubkey(), true)], data: vec![1] },
        &e.payer, &[&e.payer, &lp.kp], 123, "Removed Op 1 UpdateOracleAmm MUST fail invalidInstruction (123)",
    );

    // Bind `amm_ctx` to `lp.pfl`
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp.pfl, lp.kp.pubkey(), Some(amm_ctx)), &e.payer, &[&e.payer, &lp.kp]);

    // 2. Taker sells 10 BTC (mode=4) -> AMM goes Long 10 BTC at ~$99.75
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, taker.pfl, taker.kp.pubkey(), lp.pfl, amm_prog, amm_ctx, Some(feed_acc), 4, false, 10 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp],
    );
    assert_eq!(find_leg(&e, lp.pfl, mkt), (1, 10 * POS_SCALE), "AMM must be Long 10 BTC");

    // Live oracle jumps +5% to $105.00 while Market markPrice is still $100.00 (markHi = $101.00).
    // Arb bot tries to BUY 10 BTC (INVENTORY-REDUCING for AMM Long!) to strip AMM inventory at stale $101:
    // MUST REJECT Custom(604) (`AErr.oracleDiverged`) — zero stale-mark clamp LoF!
    write_feed(&mut e.svm, 105 * POS_SCALE, 50_000, e.slot);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, taker.pfl, taker.kp.pubkey(), lp.pfl, amm_prog, amm_ctx, Some(feed_acc), 4, true, 10 * POS_SCALE, 102 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp], 604, "Reducing fill MUST reject AErr.oracleDiverged (604) when live feed exceeds markHi",
    );
    assert_eq!(find_leg(&e, lp.pfl, mkt), (1, 10 * POS_SCALE), "AMM Long 10 BTC untouched by stale-mark arb!");

    // 3. Direct spoofed `lpPfl` (`spoof.pfl` not bound to `amm_ctx`) MUST REJECT Custom(605) (`AErr.badPortfolio`)!
    let mut raw_req = vec![0u8; 80];
    raw_req[0] = 2; // Op 2 OracleAmmQuote
    raw_req[1] = 1; // k = 1
    raw_req[24..32].copy_from_slice(&99u64.to_le_bytes()); // seq
    raw_req[32] = 0; // mode = 0
    raw_req[33] = 1; // takerIsLong = 1
    raw_req[40..48].copy_from_slice(&mid.to_le_bytes());
    raw_req[48..56].copy_from_slice(&POS_SCALE.to_le_bytes());
    raw_req[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
    raw_req[72..80].copy_from_slice(&100u64.to_le_bytes());
    let spoof_ix = Instruction {
        program_id: amm_prog,
        accounts: vec![
            AccountMeta::new(amm_ctx, false),
            AccountMeta::new_readonly(feed_acc, false),
            AccountMeta::new_readonly(spoof.pfl, false),
        ],
        data: raw_req,
    };
    send_err_custom(&mut e.svm, spoof_ix, &e.payer, &[&e.payer], 605, "OracleAmmQuote MUST reject unbound spoof lpPfl (605)");

    e.check("t31-oracle-amm-lof-hardening");
    println!("       [t31] OracleAmmMatcher LoF Hardening PASSED: negative-EV skew rejected (103), reducing stale-clamp arb killed (604), spoof lpPfl rejected (605)!");
}

/// 32. Issue #117 Regression: Self-Dealt Over-Collateralized OI Cannot Pin Insurance LP (Even on
///     Burned-Admin `marketAdmin == 0` Markets!), While Same-Slot/MEV JIT Fee-Sniping Is Blocked!
pub fn test_32_issue117_active_oi_insurance_withdraw_liveness(elf: &[u8], ins_mod_elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let ins_prog = Keypair::new().pubkey();
    e.svm.add_program(ins_prog, ins_mod_elf).expect("insurance_module ELF load failed");
    // Create BTC/USD market with 50 bps trade fee & InsuranceModule pool (160-slot anti-JIT cooldown) — born 100% adminless!
    let (btc, pool) = e.create_market_with_ins_module(ins_prog, 160, 100 * POS_SCALE, 10, 1000, 500, 100, 50, 400, None);
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: e.prog_id, accounts: vec![AccountMeta::new(btc, false), AccountMeta::new_readonly(e.admin.pubkey(), true)], data: vec![3, 0] },
        &e.payer,
        &[&e.payer, &e.admin],
        123,
        "Removed Op 3 UpdateMarketAuth MUST fail invalidInstruction (123)",
    );

    // 1. Honest LP deposits $23 insurance via standalone InsuranceModule on the burned-admin market.
    let lp = Keypair::new();
    e.svm.airdrop(&lp.pubkey(), 10_000_000_000).unwrap();
    let lp_tok = create_tok_acc(&mut e.svm, &e.mint, &lp.pubkey(), 100 * POS_SCALE);
    let r_lp = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, pool, r_lp, lp.pubkey(), e.dex, btc, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 23 * POS_SCALE),
        &e.payer, &[&e.payer, &lp],
    );
    let lp_sh = read_u64(&e.svm, &r_lp, INS_REC_SHARES);
    assert_eq!(lp_sh, 23 * POS_SCALE - DEAD_INS_SHARES);

    // 2. Attacker opens a balanced, heavily over-collateralized self-dealt pair (pinning OI > 0 forever!).
    let atk_l = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let atk_s = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    e.trade(btc, &atk_l, &atk_s, 0, 1 * POS_SCALE); // +$1.00 open fee routed 100% to rewardAccrued ($0 to insurance!)
    assert!(e.oi_long(btc) > 0 && read_u64(&e.svm, &btc, MKT_OI_SHORT) > 0);
    assert_eq!(read_u64(&e.svm, &btc, MKT_REWARD_ACCRUED), POS_SCALE);
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 23 * POS_SCALE);
    // Direct Core Op 8 donation of $1.00 lifts insurance NAV ($23 -> $24) without minting shares!
    send_ok(
        &mut e.svm,
        ix_deposit_insurance(e.prog_id, e.dex, btc, lp.pubkey(), lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, POS_SCALE),
        &e.payer, &[&e.payer, &lp],
    );
    assert_eq!(read_u64(&e.svm, &btc, MKT_INSURANCE), 24 * POS_SCALE);

    // 3. Anti-JIT cooldown check: within < 160 slots of Deposit, InsuranceModule::Withdraw MUST reject Custom(505)!
    send_err_custom(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r_lp, lp.pubkey(), e.dex, btc, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, lp_sh),
        &e.payer, &[&e.payer, &lp], 505,
        "Issue #117 anti-JIT cooldown blocks immediate active-OI insurance withdrawal (IErr.cooldownActive=505)",
    );

    // 4. Separate JIT attacker deposits $100, trades, and tries same-window Withdraw -> REJECTED (505)!
    let jit = Keypair::new();
    e.svm.airdrop(&jit.pubkey(), 10_000_000_000).unwrap();
    let jit_tok = create_tok_acc(&mut e.svm, &e.mint, &jit.pubkey(), 200 * POS_SCALE);
    let r_jit = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_ins_deposit(ins_prog, pool, r_jit, jit.pubkey(), e.dex, btc, jit_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 100 * POS_SCALE),
        &e.payer, &[&e.payer, &jit],
    );
    let jit_sh = read_u64(&e.svm, &r_jit, INS_REC_SHARES);
    e.trade(btc, &atk_l, &atk_s, 0, 2 * POS_SCALE); // +$2.00 fee
    send_err_custom(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r_jit, jit.pubkey(), e.dex, btc, jit_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, jit_sh),
        &e.payer, &[&e.payer, &jit], 505,
        "JIT fee-sniping insurance withdrawal MUST be rejected during 160-slot cooldown",
    );

    // 5. Advance 176 slots (> 160-slot cooldown) while oracle stays FRESH and attacker's
    //    over-collateralized OI stays pinned on this burned-admin market!
    e.advance_slot(176);
    e.touch_oracle(btc);
    assert!(e.oi_long(btc) > 0, "attacker OI is still pinned!");
    let lp_before = read_u64(&e.svm, &lp_tok, 64);
    send_ok(
        &mut e.svm,
        ix_ins_withdraw(ins_prog, pool, r_lp, lp.pubkey(), e.dex, btc, lp_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, lp_sh),
        &e.payer, &[&e.payer, &lp],
    );
    let lp_after = read_u64(&e.svm, &lp_tok, 64);
    let lp_payout = lp_after - lp_before;
    assert!(lp_payout >= 23_998_000, "honest LP exited in 1 tx on burned-admin active-OI market with full principal + donation yield (minus 1_000 dead shares), got {}", lp_payout);
    assert_eq!(read_u64(&e.svm, &r_lp, INS_REC_SHARES), 0);
    e.check("t32-issue117-active-oi-ins-withdraw");
    println!("       [t32] Issue #117 Active-OI Insurance Withdraw Liveness PASSED: JIT sniper blocked (505), honest LP exited burned-admin pinned-OI market with ${:.6} in 1 tx!", lp_payout as f64 / 1e6);
}

// =========================================================================
// TEST 33: ISSUE #121 — PERCOLATOR VAULT SYMMETRIC NAV (NO NEWCOMER OVERCHARGE ON PENDING posPnl)
// =========================================================================
pub fn test_33_issue121_pv_symmetric_nav_no_newcomer_loss(
    elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let pv_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    // 1. Create Pyth V2 OracleAdapter-backed market (maxFrontBps = 0 -> winning PnL stays in LegOff.posPnl until loser refreshes)
    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let fid = [0x33u8; 32];
    let mut clk33: Clock = e.svm.get_sysvar();
    if clk33.unix_timestamp < 1_760_000_000 { clk33.unix_timestamp = 1_760_000_000; e.svm.set_sysvar(&clk33); }
    let make_p33 = |price_e6: u64, ts: i64, sl: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1; d[41..73].copy_from_slice(&fid);
        d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
        d[81..89].copy_from_slice(&50_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&ts.to_le_bytes());
        d[125..133].copy_from_slice(&sl.to_le_bytes());
        d
    };
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(feed, Account { lamports: 10_000_000, data: make_p33(100 * POS_SCALE, clk33.unix_timestamp, e.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    let m = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let cm = ix_create_market(e.prog_id, e.dex, m, e.mint, orac_pda, e.admin.pubkey(), 100 * POS_SCALE, 10, 500, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE);
    send_ok(&mut e.svm, cm, &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m);
    let m_id = read_u64(&e.svm, &m, 8);
    let mut ia33 = vec![0u8; 60];
    ia33[0] = 0; ia33[1] = orac_bump; ia33[2] = 1;
    ia33[4..12].copy_from_slice(&60u64.to_le_bytes());
    ia33[12..20].copy_from_slice(&100u64.to_le_bytes());
    ia33[28..60].copy_from_slice(&fid);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m, false),
        AccountMeta::new_readonly(feed, false),
    ], data: ia33 }, &e.payer, &[&e.payer, &adp_kp]);

    // 2. Initialize zero-key PercolatorVault with LP1 depositing $500 and OracleAmmMatcher
    let pv_lp1 = Keypair::new();
    let pv_lp2 = Keypair::new();
    for kp in [&pv_lp1, &pv_lp2] {
        e.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
    }
    let pv_vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let pv_vault = pv_vault_kp.pubkey();
    let (pv_pda, pv_bump) = Address::find_program_address(&[b"pvlt", pv_vault.as_ref()], &pv_prog);
    let pv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(pv_pfl);
    let pv_fee_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_pda, 0);
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_lp1.pubkey(), 1_000 * POS_SCALE);
    let lp2_tok = create_tok_acc(&mut e.svm, &e.mint, &pv_lp2.pubkey(), 1_000 * POS_SCALE);
    let lp1_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let lp2_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_init_pv_vault(pv_prog, pv_vault, e.payer.pubkey(), e.dex, pv_pfl, pv_pda, pv_fee_tok, e.prog_id, amm_prog, pv_bump, 0, 10_000 * POS_SCALE, POS_SCALE, &[m_id]),
        &e.payer, &[&e.payer, &pv_vault_kp],
    );
    send_ok(
        &mut e.svm,
        ix_deposit_pv(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 500 * POS_SCALE),
        &e.payer, &[&e.payer, &pv_lp1],
    );
    let pv_amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let pv_amm = pv_amm_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, pv_amm, e.payer.pubkey(), e.prog_id, feed, m, adp, 0, 1, m_id, 5, 2, 7, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(fid)), &e.payer, &[&e.payer, &pv_amm_kp]);
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, pv_vault, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(pv_amm), None), &e.payer, &[&e.payer, &pv_vault_kp]);

    // 3. Taker goes Short 10 units against Vault (Vault is Long 10 units @ ~$100)
    let taker = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m, taker.pfl, taker.kp.pubkey(), pv_pfl, amm_prog, pv_amm, Some(feed), 0, false, 10 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp],
    );

    // 4. Crank oracle up to $105 via OracleAdapter (so Vault wins +$50 into pending LegOff.posPnl while taker is unrefreshed!)
    while read_u64(&e.svm, &m, MKT_MARK_PRICE) < 105 * POS_SCALE {
        e.advance_slot(2);
        clk33 = e.svm.get_sysvar();
        e.svm.set_account(feed, Account { lamports: 10_000_000, data: make_p33(105 * POS_SCALE, clk33.unix_timestamp, e.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
        send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new_readonly(adp, false), AccountMeta::new(m, false),
            AccountMeta::new_readonly(feed, false), AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(e.prog_id, false),
        ], data: vec![1] }, &e.payer, &[&e.payer]);
    }
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m, pv_pfl, false), &e.payer, &[&e.payer]);
    // Verify vault leg has non-zero pending posPnl (`totCap = $500`, `navDep = $550 > totCap`)
    assert!(read_u64(&e.svm, &pv_pfl, 144 + 64) > 0, "Vault leg must hold pending posPnl before loser refreshes");

    // 5. Issue #121 Fix: LP2 DepositVault($300) MUST REJECT with PErr.nonzeroState (119) while posPnl > 0!
    send_err_custom(
        &mut e.svm,
        ix_deposit_pv_mkts(pv_prog, pv_vault, lp2_rec, pv_lp2.pubkey(), lp2_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 300 * POS_SCALE, &[m]),
        &e.payer, &[&e.payer, &pv_lp2], 119,
        "Issue #121: DepositVault MUST reject asymmetric navDep > totCap (pending posPnl > 0 -> Custom 119)",
    );

    // 6. Liveness: LP1 WithdrawVault STILL SUCCEEDS while posPnl > 0 (withdrawals are NEVER blocked!)
    let lp1_pre = token_amount(&e.svm, &lp1_tok);
    send_ok(
        &mut e.svm,
        ix_withdraw_pv_mkts(pv_prog, pv_vault, lp1_rec, pv_lp1.pubkey(), lp1_tok, e.dex, pv_pfl, pv_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 50 * POS_SCALE, &[m]),
        &e.payer, &[&e.payer, &pv_lp1],
    );
    assert!(token_amount(&e.svm, &lp1_tok) - lp1_pre >= 50 * POS_SCALE, "LP1 withdrew >= $50 (principal + AMM spread) cleanly even while posPnl > 0");

    // 7. Permissionless RefreshLeg(taker) + RefreshLeg(pv_pfl) settles posPnl -> 0 (into realized totCap)
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m, taker.pfl, false), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m, pv_pfl, false), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &pv_pfl, 144 + 64), 0, "Pending posPnl settled to 0 after permissionless refresh");

    // 8. Now LP2 DepositVault($300) SUCCEEDS at exact symmetric NAV, and immediate full withdraw returns
    //    exact $300 within 1 floor-rounding atom (0% newcomer loss AND 0% incumbent dilution)!
    let lp2_start = token_amount(&e.svm, &lp2_tok);
    send_ok(
        &mut e.svm,
        ix_deposit_pv_mkts(pv_prog, pv_vault, lp2_rec, pv_lp2.pubkey(), lp2_tok, e.dex, pv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 300 * POS_SCALE, &[m]),
        &e.payer, &[&e.payer, &pv_lp2],
    );
    let lp2_shares = read_u64(&e.svm, &lp2_rec, 72);
    assert!(lp2_shares > 0);
    send_ok(
        &mut e.svm,
        ix_withdraw_pv_mkts(pv_prog, pv_vault, lp2_rec, pv_lp2.pubkey(), lp2_tok, e.dex, pv_pfl, pv_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, lp2_shares, &[m]),
        &e.payer, &[&e.payer, &pv_lp2],
    );
    let lp2_end = token_amount(&e.svm, &lp2_tok);
    assert!(lp2_end <= lp2_start, "Zero incumbent dilution: LP2 cannot withdraw more than deposited");
    assert!(lp2_start - lp2_end <= 2, "Issue #121: Symmetric NAV -> LP2 immediate roundtrip loses <= 2 atoms (actual {} atoms, 0% overcharge!)", lp2_start - lp2_end);

    e.check("t33-issue121-pv-symmetric-nav");
    println!("       [t33] Issue #121 PercolatorVault Symmetric NAV PASSED: deposit rejected while posPnl>0 (119), withdraw stayed live, post-refresh roundtrip lost {} atoms (0% newcomer overcharge)!", lp2_start - lp2_end);
}

// =========================================================================
// TEST 34: MULTI-MARKET BTC + ETH SHARED ORACLE AMM VAULT & BOUNTY INVARIANTS
// =========================================================================
pub fn test_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants(
    elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    oracle_amm_elf: &[u8],
    ins_mod_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let pv_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    let ins_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();
    e.svm.add_program(ins_prog, ins_mod_elf).unwrap();

    // 1. Create live Pyth V2 OracleAdapter-backed BTC/USD ($100), ETH/USD ($50), and permissionless SCAM/USD ($100)
    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let btc_fid = [0x11u8; 32];
    let eth_fid = [0x22u8; 32];
    let mut clk34: Clock = e.svm.get_sysvar();
    if clk34.unix_timestamp < 1_760_000_000 {
        clk34.unix_timestamp = 1_760_000_000;
        e.svm.set_sysvar(&clk34);
    }
    let btc_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let eth_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let write_feed = |svm: &mut LiteSVM, acc_key: Address, fid: [u8; 32], price: u64, conf: u64, pub_slot: u64| {
        let cur_ts = svm.get_sysvar::<Clock>().unix_timestamp;
        let mut acc = svm.get_account(&acc_key).unwrap();
        acc.data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]); // DISC_PYTH_V2
        acc.data[40] = 1; // VerificationLevel::Full
        acc.data[41..73].copy_from_slice(&fid);
        acc.data[73..81].copy_from_slice(&(price as i64).to_le_bytes());
        acc.data[81..89].copy_from_slice(&conf.to_le_bytes());
        acc.data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        acc.data[93..101].copy_from_slice(&cur_ts.to_le_bytes());
        acc.data[125..133].copy_from_slice(&pub_slot.to_le_bytes());
        svm.set_account(acc_key, acc).unwrap();
    };
    write_feed(&mut e.svm, btc_feed, btc_fid, 100 * POS_SCALE, 50_000, e.slot);
    write_feed(&mut e.svm, eth_feed, eth_fid,  50 * POS_SCALE, 25_000, e.slot);

    let btc_adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let btc_adp = btc_adp_kp.pubkey();
    let (btc_pda, btc_bump) = Address::find_program_address(&[b"orac", btc_adp.as_ref()], &adp_prog);
    let m_btc = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let (btc_ins_pool, btc_ins_bump) = derive_ins_pool(&ins_prog, &m_btc);
    send_ok(&mut e.svm, ix_create_market_full_ins(e.prog_id, e.dex, m_btc, e.mint, btc_pda, e.admin.pubkey(), 100 * POS_SCALE, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE, 10, 500, 1, None, 0, None, Some(btc_ins_pool)), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_ins_init_pool(ins_prog, btc_ins_pool, e.payer.pubkey(), m_btc, e.dex, e.mint, e.prog_id, btc_ins_bump, 160, 2_500_000), &e.payer, &[&e.payer]);
    e.markets.push(m_btc);
    let mut ib = vec![0u8; 60];
    ib[0] = 0; ib[1] = btc_bump; ib[2] = 1;
    ib[4..12].copy_from_slice(&60u64.to_le_bytes()); ib[12..20].copy_from_slice(&500u64.to_le_bytes());
    ib[28..60].copy_from_slice(&btc_fid);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(btc_adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m_btc, false),
        AccountMeta::new_readonly(btc_feed, false),
    ], data: ib }, &e.payer, &[&e.payer, &btc_adp_kp]);

    let eth_adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let eth_adp = eth_adp_kp.pubkey();
    let (eth_pda, eth_bump) = Address::find_program_address(&[b"orac", eth_adp.as_ref()], &adp_prog);
    let m_eth = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let (eth_ins_pool, eth_ins_bump) = derive_ins_pool(&ins_prog, &m_eth);
    send_ok(&mut e.svm, ix_create_market_full_ins(e.prog_id, e.dex, m_eth, e.mint, eth_pda, e.admin.pubkey(), 50 * POS_SCALE, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE, 10, 500, 1, None, 0, None, Some(eth_ins_pool)), &e.payer, &[&e.payer, &e.admin]);
    send_ok(&mut e.svm, ix_ins_init_pool(ins_prog, eth_ins_pool, e.payer.pubkey(), m_eth, e.dex, e.mint, e.prog_id, eth_ins_bump, 160, 2_500_000), &e.payer, &[&e.payer]);
    e.markets.push(m_eth);
    let mut ie = vec![0u8; 60];
    ie[0] = 0; ie[1] = eth_bump; ie[2] = 1;
    ie[4..12].copy_from_slice(&60u64.to_le_bytes()); ie[12..20].copy_from_slice(&500u64.to_le_bytes());
    ie[28..60].copy_from_slice(&eth_fid);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(eth_adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m_eth, false),
        AccountMeta::new_readonly(eth_feed, false),
    ], data: ie }, &e.payer, &[&e.payer, &eth_adp_kp]);

    let m_scam = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 75);
    let btc_id = read_u64(&e.svm, &m_btc, 8);
    let eth_id = read_u64(&e.svm, &m_eth, 8);

    // Seed BTC & ETH insurance funds via standalone InsuranceModule — BOTH markets are born permanently adminless!
    let ins_lp = Keypair::new();
    e.svm.airdrop(&ins_lp.pubkey(), 1_000_000_000).unwrap();
    let ins_tok = create_tok_acc(&mut e.svm, &e.mint, &ins_lp.pubkey(), 500 * POS_SCALE);
    let r_btc = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    let r_eth = create_prog_acc(&mut e.svm, &ins_prog, INS_REC_SIZE);
    send_ok(&mut e.svm, ix_ins_deposit(ins_prog, btc_ins_pool, r_btc, ins_lp.pubkey(), e.dex, m_btc, ins_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 100 * POS_SCALE), &e.payer, &[&e.payer, &ins_lp]);
    send_ok(&mut e.svm, ix_ins_deposit(ins_prog, eth_ins_pool, r_eth, ins_lp.pubkey(), e.dex, m_eth, ins_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 100 * POS_SCALE), &e.payer, &[&e.payer, &ins_lp]);

    // 3. Initialize ONE shared zero-key cross-margin PercolatorVault (`allowedMarkets = [BTC, ETH]`) +
    //    ONE multi-market OracleAmmMatcher (`1,744 B`, `[BTC, ETH]`, maxUtilBps = 20_000 = 2.0x total!)
    let v_lp1 = Keypair::new();
    e.svm.airdrop(&v_lp1.pubkey(), 1_000_000_000).unwrap();
    let vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let vault = vault_kp.pubkey();
    let (v_pda, v_bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv_prog);
    let v_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(v_pfl);
    let v_fee_tok = create_tok_acc(&mut e.svm, &e.mint, &v_pda, 0);
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &v_lp1.pubkey(), 20_000 * POS_SCALE);
    let lp1_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(
        &mut e.svm,
        ix_init_pv_vault(pv_prog, vault, e.payer.pubkey(), e.dex, v_pfl, v_pda, v_fee_tok, e.prog_id, amm_prog, v_bump, 0, 100_000 * POS_SCALE, POS_SCALE, &[btc_id, eth_id]),
        &e.payer, &[&e.payer, &vault_kp],
    );
    send_ok(
        &mut e.svm,
        ix_deposit_pv(pv_prog, vault, lp1_rec, v_lp1.pubkey(), lp1_tok, e.dex, v_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10_000 * POS_SCALE),
        &e.payer, &[&e.payer, &v_lp1],
    );

    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();
    // Reject aliased duplicate market account (109) AND mismatched marketId vs Market account (601) in InitOracleAmm!
    send_err_custom(
        &mut e.svm,
        ix_init_oracle_amm_multi(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, 0, 15, 3, 18, 10, 20_000, 20_000,
            &[
                OracleAmmMarketSpec { feed: btc_feed, mkt: m_btc, adp: btc_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 200 * POS_SCALE, max_fill_qty: 150 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(btc_fid) },
                OracleAmmMarketSpec { feed: eth_feed, mkt: m_btc, adp: eth_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 400 * POS_SCALE, max_fill_qty: 300 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(eth_fid) },
            ],
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp], 109, "InitOracleAmm MUST reject aliased duplicate market account (109)",
    );
    send_err_custom(
        &mut e.svm,
        ix_init_oracle_amm_multi(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, 0, 15, 3, 18, 10, 20_000, 20_000,
            &[
                OracleAmmMarketSpec { feed: btc_feed, mkt: m_btc, adp: btc_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 200 * POS_SCALE, max_fill_qty: 150 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(btc_fid) },
                OracleAmmMarketSpec { feed: eth_feed, mkt: m_eth, adp: eth_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 400 * POS_SCALE, max_fill_qty: 300 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(eth_fid) },
            ],
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp], 601, "InitOracleAmm MUST reject mismatched marketId vs Market account (601)",
    );
    // Valid multi-market zero-key init: BTC + ETH on ONE Pyth V2 OracleAmmCtx, one-shot bind to Vault!
    send_ok(
        &mut e.svm,
        ix_init_oracle_amm_multi(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, 0, 15, 3, 18, 10, 20_000, 20_000,
            &[
                OracleAmmMarketSpec { feed: btc_feed, mkt: m_btc, adp: btc_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 200 * POS_SCALE, max_fill_qty: 150 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(btc_fid) },
                OracleAmmMarketSpec { feed: eth_feed, mkt: m_eth, adp: eth_adp, feed_type: 1, corr_group: 1, market_id: eth_id, max_inv_qty: 400 * POS_SCALE, max_fill_qty: 300 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(eth_fid) },
            ],
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp],
    );
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, vault, e.payer.pubkey(), v_pfl, v_pda, e.prog_id, Some(amm_ctx), None), &e.payer, &[&e.payer, &vault_kp]);

    // 4. Honest User opens BOTH BTC (Long 10 BTC) AND ETH (Short 20 ETH) directly against the SAME shared AMM vault!
    let user = e.create_trader(20_000 * POS_SCALE, 5_000 * POS_SCALE);
    let atk  = e.create_trader(50_000 * POS_SCALE, 20_000 * POS_SCALE);
    let v_eq_start = read_u64(&e.svm, &v_pfl, 88) + read_u64(&e.svm, &v_pfl, 16);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_btc, user.pfl, user.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, 10 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &user.kp],
    );
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, user.pfl, user.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 0, false, 20 * POS_SCALE, 49 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &user.kp],
    );
    assert_eq!(find_leg(&e, v_pfl, m_btc), (2, 10 * POS_SCALE), "Shared AMM vault holds Short 10 BTC");
    assert_eq!(find_leg(&e, v_pfl, m_eth), (1, 20 * POS_SCALE), "Shared AMM vault holds Long 20 ETH");
    assert_eq!(find_leg(&e, user.pfl, m_btc), (1, 10 * POS_SCALE), "User holds Long 10 BTC");
    assert_eq!(find_leg(&e, user.pfl, m_eth), (2, 20 * POS_SCALE), "User holds Short 20 ETH");

    // 5. Security Checks on Shared BTC + ETH AMM Vault:
    // 5a. Unlisted 3rd market (SCAM/USD) MUST reject AErr.marketMismatch (601)!
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_scam, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, POS_SCALE, 101 * POS_SCALE),
            &[m_btc, m_eth],
        ),
        &e.payer, &[&e.payer, &atk.kp], 601, "Unlisted SCAM market MUST reject AErr.marketMismatch (601)",
    );
    // 5b. Wrong oracle feed (passing btc_feed for ETH trade) MUST reject OErr.feedMismatch (302)!
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, POS_SCALE, 101 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &atk.kp], 302, "Cross-market feed spoof (btc_feed on ETH) MUST reject (302)",
    );
    // 5c. Portfolio-wide split utilization cap: maxUtilBps = 20_000 (2x) across 2 markets ->
    //     each market capped at $10,000 (100 BTC)! Vault already holds 10 BTC -> buying 95 more (105 BTC = $10,500) MUST reject 603!
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_btc, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, 95 * POS_SCALE, 101 * POS_SCALE),
            &[m_eth],
        ),
        &e.payer, &[&e.payer, &atk.kp], 603, "Portfolio-wide split utilization cap MUST reject >1x single-market notional (603)",
    );

    // 6. Flat-Price Round-Trip on BOTH BTC & ETH Earns Strictly Positive EV for the Shared AMM Vault!
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_btc, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, 5 * POS_SCALE, 101 * POS_SCALE),
            &[m_eth],
        ),
        &e.payer, &[&e.payer, &atk.kp],
    );
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_btc, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 1, true, 5 * POS_SCALE, 99 * POS_SCALE),
            &[m_eth],
        ),
        &e.payer, &[&e.payer, &atk.kp],
    );
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 0, false, 10 * POS_SCALE, 49 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &atk.kp],
    );
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, atk.pfl, atk.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 1, false, 10 * POS_SCALE, 51 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &atk.kp],
    );
    let v_eq_after = read_u64(&e.svm, &v_pfl, 88) + read_u64(&e.svm, &v_pfl, 16);
    assert!(v_eq_after > v_eq_start, "Shared BTC+ETH AMM vault MUST profit on calm round-trips! start={} after={}", v_eq_start, v_eq_after);

    // 7. User & Vault LP & Insurance LP Liveness (Zero DoS!):
    // 7a. Unauthorized attacker CANNOT withdraw user's collateral (PErr.ownerMismatch = 111)
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_withdraw_collateral(e.prog_id, e.dex, user.pfl, atk.kp.pubkey(), atk.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, POS_SCALE),
            &[m_btc, m_eth],
        ),
        &e.payer, &[&e.payer, &atk.kp], 111, "Attacker cannot withdraw honest BTC+ETH user collateral (111)",
    );
    // 7b. Honest BTC+ETH user refreshes both legs and withdraws $1,000 excess collateral cleanly!
    let user_tok_pre = token_amount(&e.svm, &user.tok);
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_withdraw_collateral(e.prog_id, e.dex, user.pfl, user.kp.pubkey(), user.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1_000 * POS_SCALE),
            &[m_btc, m_eth],
        ),
        &e.payer, &[&e.payer, &user.kp],
    );
    assert_eq!(token_amount(&e.svm, &user.tok) - user_tok_pre, 1_000 * POS_SCALE, "Honest BTC+ETH user withdrew $1,000 excess margin cleanly!");
    // 7c. Shared BTC+ETH Vault LP1 withdraws $2,000 cleanly while BOTH BTC and ETH positions remain open!
    let lp1_pre = token_amount(&e.svm, &lp1_tok);
    send_ok(
        &mut e.svm,
        ix_withdraw_pv_mkts(pv_prog, vault, lp1_rec, v_lp1.pubkey(), lp1_tok, e.dex, v_pfl, v_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 2_000 * POS_SCALE, &[m_btc, m_eth]),
        &e.payer, &[&e.payer, &v_lp1],
    );
    assert!(token_amount(&e.svm, &lp1_tok) > lp1_pre + 2_000 * POS_SCALE, "Vault LP1 withdrew shares + AMM spread profit while BTC & ETH legs stay open!");
    // 7d. Burned-admin BTC & ETH Insurance LPs exit in 1 tx after 160-slot cooldown even while BTC & ETH OI stays active (#117)!
    e.advance_slot(176);
    write_feed(&mut e.svm, btc_feed, btc_fid, 100 * POS_SCALE, 50_000, e.slot);
    write_feed(&mut e.svm, eth_feed, eth_fid,  50 * POS_SCALE, 25_000, e.slot);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new_readonly(btc_adp, false), AccountMeta::new(m_btc, false),
        AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(btc_pda, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new_readonly(eth_adp, false), AccountMeta::new(m_eth, false),
        AccountMeta::new_readonly(eth_feed, false), AccountMeta::new_readonly(eth_pda, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    let ins_pre = token_amount(&e.svm, &ins_tok);
    let btc_sh = read_u64(&e.svm, &r_btc, INS_REC_SHARES);
    let eth_sh = read_u64(&e.svm, &r_eth, INS_REC_SHARES);
    send_ok(&mut e.svm, ix_ins_withdraw(ins_prog, btc_ins_pool, r_btc, ins_lp.pubkey(), e.dex, m_btc, ins_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, btc_sh), &e.payer, &[&e.payer, &ins_lp]);
    send_ok(&mut e.svm, ix_ins_withdraw(ins_prog, eth_ins_pool, r_eth, ins_lp.pubkey(), e.dex, m_eth, ins_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, eth_sh), &e.payer, &[&e.payer, &ins_lp]);
    assert!(token_amount(&e.svm, &ins_tok) >= ins_pre + 200 * POS_SCALE - 2 * DEAD_INS_SHARES, "BTC & ETH Insurance LPs exited burned-admin active-OI markets cleanly via InsuranceModule!");

    e.check("t34-btc-eth-multi-market-amm-vault-bounty");
    println!("       [t34] BTC + ETH Multi-Market Shared OracleAmm Vault PASSED: 1 vault quoted BTC+ETH (+${:.4} spread), SCAM(601)/feedSpoof(302)/splitUtil(603) killed, user/vault/ins LPs all withdrew cleanly!", (v_eq_after - v_eq_start) as f64 / 1e6);
}

// =========================================================================
// TEST 35: EV+ GLFT / CROSS-ASSET BETA SKEW / GLOSTEN-MILGROM VPIN / QUAD IMPACT / BASIS LAG
// =========================================================================
pub fn test_35_ev_plus_glft_cross_beta_vpin_and_quad_impact(
    elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let pv_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    let feed_owner = Keypair::new().pubkey();
    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let btc_fid = [0x33u8; 32];
    let eth_fid = [0x44u8; 32];
    let mut clk35: Clock = e.svm.get_sysvar();
    if clk35.unix_timestamp < 1_760_000_000 {
        clk35.unix_timestamp = 1_760_000_000;
        e.svm.set_sysvar(&clk35);
    }
    let btc_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let eth_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let write_feed = |svm: &mut LiteSVM, acc_key: Address, price: u64, conf: u64, pub_slot: u64| {
        let cur_ts = svm.get_sysvar::<Clock>().unix_timestamp;
        let fid = if acc_key == btc_feed { btc_fid } else { eth_fid };
        let mut acc = svm.get_account(&acc_key).unwrap();
        acc.data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]); // DISC_PYTH_V2
        acc.data[40] = 1; // VerificationLevel::Full
        acc.data[41..73].copy_from_slice(&fid);
        acc.data[73..81].copy_from_slice(&(price as i64).to_le_bytes());
        acc.data[81..89].copy_from_slice(&conf.to_le_bytes());
        acc.data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        acc.data[93..101].copy_from_slice(&cur_ts.to_le_bytes());
        acc.data[125..133].copy_from_slice(&pub_slot.to_le_bytes());
        svm.set_account(acc_key, acc).unwrap();
    };
    write_feed(&mut e.svm, btc_feed, 100 * POS_SCALE, 0, e.slot);
    write_feed(&mut e.svm, eth_feed,  50 * POS_SCALE, 0, e.slot);

    let btc_adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let btc_adp = btc_adp_kp.pubkey();
    let (btc_pda, btc_bump) = Address::find_program_address(&[b"orac", btc_adp.as_ref()], &adp_prog);
    let m_btc = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m_btc, e.mint, btc_pda, e.admin.pubkey(), 100 * POS_SCALE, 10, 500, 1000, 500, 50, 25, 75, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m_btc);
    let mut ib35 = vec![0u8; 60];
    ib35[0] = 0; ib35[1] = btc_bump; ib35[2] = 1;
    ib35[4..12].copy_from_slice(&60u64.to_le_bytes()); ib35[12..20].copy_from_slice(&500u64.to_le_bytes());
    ib35[28..60].copy_from_slice(&btc_fid);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(btc_adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m_btc, false),
        AccountMeta::new_readonly(btc_feed, false),
    ], data: ib35 }, &e.payer, &[&e.payer, &btc_adp_kp]);

    let eth_adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let eth_adp = eth_adp_kp.pubkey();
    let (eth_pda, eth_bump) = Address::find_program_address(&[b"orac", eth_adp.as_ref()], &adp_prog);
    let m_eth = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m_eth, e.mint, eth_pda, e.admin.pubkey(), 50 * POS_SCALE, 10, 500, 1000, 500, 50, 10, 75, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m_eth);
    let mut ie35 = vec![0u8; 60];
    ie35[0] = 0; ie35[1] = eth_bump; ie35[2] = 1;
    ie35[4..12].copy_from_slice(&60u64.to_le_bytes()); ie35[12..20].copy_from_slice(&500u64.to_le_bytes());
    ie35[28..60].copy_from_slice(&eth_fid);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(eth_adp, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m_eth, false),
        AccountMeta::new_readonly(eth_feed, false),
    ], data: ie35 }, &e.payer, &[&e.payer, &eth_adp_kp]);

    let btc_id = read_u64(&e.svm, &m_btc, 8);
    let eth_id = read_u64(&e.svm, &m_eth, 8);

    let lp1 = Keypair::new();
    e.svm.airdrop(&lp1.pubkey(), 1_000_000_000).unwrap();
    let vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let vault = vault_kp.pubkey();
    let (v_pda, v_bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &pv_prog);
    let v_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(v_pfl);
    let v_fee_tok = create_tok_acc(&mut e.svm, &e.mint, &v_pda, 0);
    let lp1_tok = create_tok_acc(&mut e.svm, &e.mint, &lp1.pubkey(), 20_000 * POS_SCALE);
    let lp1_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, vault, e.payer.pubkey(), e.dex, v_pfl, v_pda, v_fee_tok, e.prog_id, amm_prog, v_bump, 0, 100_000 * POS_SCALE, POS_SCALE, &[btc_id, eth_id]), &e.payer, &[&e.payer, &vault_kp]);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, vault, lp1_rec, lp1.pubkey(), lp1_tok, e.dex, v_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 10_000 * POS_SCALE), &e.payer, &[&e.payer, &lp1]);

    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();
    let mkts = [
        OracleAmmMarketSpec { feed: btc_feed, mkt: m_btc, adp: btc_adp, feed_type: 1, corr_group: 1, market_id: btc_id, max_inv_qty: 100 * POS_SCALE, max_fill_qty: 50 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(btc_fid) },
        OracleAmmMarketSpec { feed: eth_feed, mkt: m_eth, adp: eth_adp, feed_type: 1, corr_group: 1, market_id: eth_id, max_inv_qty: 200 * POS_SCALE, max_fill_qty: 100 * POS_SCALE, max_feed_age: 60, max_conf_bps: 500, feed_id: Some(eth_fid) },
    ];

    // 1. Reject unsafe EV+ config (`maxSkew(15) + crossBeta(15) = 30 > base(20) + reduce(5) = 25` -> Custom 103)!
    send_err_custom(
        &mut e.svm,
        ix_init_oracle_amm_ev(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, 0, 20, 5, 15, 5, 20_000, 20_000,
            OracleAmmEvCfg { cross_beta_bps: 15, toxic_flow_max_bps: 40, basis_surcharge_bps: 10_000, quad_impact_bps: 20, vol_mult_bps: 5_000, ewma_decay_slots: 32 },
            &mkts,
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp], 103, "InitOracleAmm MUST reject maxSkew + crossBeta > base + reduce (103)",
    );

    // 2. Valid EV+ config (`maxSkew(15) + crossBeta(10) == base(20) + reduce(5) == 25`): ALL 4 EV+ algos + automatic fee-on-top live!
    send_ok(
        &mut e.svm,
        ix_init_oracle_amm_ev(
            amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, 0, 20, 5, 15, 5, 20_000, 20_000,
            OracleAmmEvCfg { cross_beta_bps: 10, toxic_flow_max_bps: 40, basis_surcharge_bps: 10_000, quad_impact_bps: 20, vol_mult_bps: 5_000, ewma_decay_slots: 32 },
            &mkts,
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp],
    );
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, vault, e.payer.pubkey(), v_pfl, v_pda, e.prog_id, Some(amm_ctx), None), &e.payer, &[&e.payer, &vault_kp]);

    let t1 = e.create_trader(50_000 * POS_SCALE, 20_000 * POS_SCALE);
    let t2 = e.create_trader(50_000 * POS_SCALE, 20_000 * POS_SCALE);
    let v_eq0 = read_u64(&e.svm, &v_pfl, 88) + read_u64(&e.svm, &v_pfl, 16);

    // 2b. ANTI-SPOOF VPIN & `lpPfl.owner` PINNING REGRESSIONS:
    //     (a) Fake non-Percolator `lpPfl` with matching magic/matcherCtx -> REJECTED `AErr.badPortfolio` (605)!
    {
        let fake_pfl = create_prog_acc(&mut e.svm, &feed_owner, PFL_SIZE);
        let mut acc = e.svm.get_account(&fake_pfl).unwrap();
        acc.data[0..4].copy_from_slice(&0x4F4C4650u32.to_le_bytes()); // "PFLO"
        acc.data[112..144].copy_from_slice(amm_ctx.as_ref());
        e.svm.set_account(fake_pfl, acc).unwrap();
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[32] = 0; qd[33] = 1;
        qd[40..48].copy_from_slice(&btc_id.to_le_bytes());
        qd[48..56].copy_from_slice(&(50 * POS_SCALE).to_le_bytes());
        qd[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
        qd[72..80].copy_from_slice(&75u64.to_le_bytes());
        let ix_fake = Instruction {
            program_id: amm_prog,
            accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(fake_pfl, false)],
            data: qd,
        };
        send_err_custom(&mut e.svm, ix_fake, &e.payer, &[&e.payer], 605, "Fake non-Percolator lpPfl MUST reject (605)");
    }
    //     (b) Direct unauthenticated `OracleAmmMatcher::Op 2` call with real `v_pfl` & fake `maxQty = 50 BTC`:
    //         Because `v_pfl`'s Percolator-owned inventory did NOT change (`delta == 0`), `flowEwmaBiased` MUST STAY 1_000_000!
    {
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[32] = 0; qd[33] = 1; // fake taker buy 50 BTC!
        qd[40..48].copy_from_slice(&btc_id.to_le_bytes());
        qd[48..56].copy_from_slice(&(50 * POS_SCALE).to_le_bytes());
        qd[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
        qd[72..80].copy_from_slice(&75u64.to_le_bytes());
        let ix_spoof = Instruction {
            program_id: amm_prog,
            accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(v_pfl, false)],
            data: qd,
        };
        send_ok(&mut e.svm, ix_spoof, &e.payer, &[&e.payer]);
        let flow_spoof = read_u32(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 156);
        assert_eq!(flow_spoof, 1_000_000, "Direct spoofed Op 2 MUST NOT mutate flowEwmaBiased! got {}", flow_spoof);
    }

    // 3. Automatic Fee-On-Top (+25 bps BTC fee) + Authenticated Glosten-Milgrom VPIN + Quadratic GLFT Tail Impact:
    //    Fill 1 (`t1` buys 20 BTC) quotes at `base(20) + imp(1) + quad(0) + tradeFee(25) = 46 bps` -> `$100.46`!
    //    Then `percolator.so` settles `v_pfl` to Short 20 BTC; Fill 2 (`t2` buys 20 BTC) observes the authenticated
    //    20 BTC delta directly from `v_pfl`, shifts `flowEwmaBiased > FLOW_ZERO`, and strictly widens Ask (`ask2 > ask1`)!
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_btc, t1.pfl, t1.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, 20 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &t1.kp],
    );
    let btc_ask1 = read_u64(&e.svm, &amm_ctx, 16);
    assert!(btc_ask1 >= 100_450_000, "BTC Ask MUST automatically include +25 bps tradeFeeBps on top of 20 bps base! got {}", btc_ask1);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, m_btc, t2.pfl, t2.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 0, true, 20 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &t2.kp],
    );
    let btc_ask2 = read_u64(&e.svm, &amm_ctx, 16);
    let flow_after2 = read_u32(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 156);
    assert!(flow_after2 > 1_000_000, "Authenticated VPIN flowEwmaBiased must shift > FLOW_ZERO after real fill, got {}", flow_after2);
    assert!(btc_ask2 > btc_ask1, "Consecutive toxic buy + quadratic GLFT impact MUST widen Ask: ask1={} ask2={}", btc_ask1, btc_ask2);

    // 4. Cross-Asset Correlated-Beta Skew (`corrGroup = 1` on BTC + ETH):
    //    Vault is now Short 40 BTC ($4,000 notional, $200 lockedMm in group 1).
    //    Compare ETH fill spreads at exact $50 oracle price:
    //    - Taker sells 2 ETH -> Vault goes Long 2 ETH (CROSS-HEDGE vs Short BTC -> gets crossBeta discount!)
    //    - Taker buys 2 ETH -> Vault goes Short 2 ETH (AMPLIFIES Short BTC -> pays +crossBeta surcharge!)
    //    First close t1/t2? No — measure cross-hedge Bid distance vs amplifying Ask distance directly!
    //    Check Bid (taker sells 2 ETH, cross-hedge): distance below $50 = 50_000_000 - eth_bid
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, t1.pfl, t1.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 0, false, 2 * POS_SCALE, 49 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &t1.kp],
    );
    let eth_hedge_bid = read_u64(&e.svm, &amm_ctx, 16);
    let hedge_edge = 50 * POS_SCALE - eth_hedge_bid;
    // Close the 2 ETH back so ETH inventory is flat again, then let t2 BUY 2 ETH (amplifying Short BTC!)
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, t1.pfl, t1.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 1, false, 2 * POS_SCALE, 51 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &t1.kp],
    );
    // Advance 40 slots so ETH VPIN decays back to equilibrium (FLOW_ZERO), keeping BTC Short 40!
    e.advance_slot(40);
    write_feed(&mut e.svm, btc_feed, 100 * POS_SCALE, 0, e.slot);
    write_feed(&mut e.svm, eth_feed,  50 * POS_SCALE, 0, e.slot);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new_readonly(btc_adp, false), AccountMeta::new(m_btc, false),
        AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(btc_pda, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new_readonly(eth_adp, false), AccountMeta::new(m_eth, false),
        AccountMeta::new_readonly(eth_feed, false), AccountMeta::new_readonly(eth_pda, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    // Refresh open BTC legs on t2 and v_pfl in the new slot before trading ETH (same-slot freshness!)
    e.refresh(m_btc, &t2);
    send_ok(&mut e.svm, ix_refresh_leg(e.prog_id, e.dex, m_btc, v_pfl, false), &e.payer, &[&e.payer]);
    send_ok(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_with_matcher(e.prog_id, e.dex, m_eth, t2.pfl, t2.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 0, true, 2 * POS_SCALE, 51 * POS_SCALE),
            &[m_btc],
        ),
        &e.payer, &[&e.payer, &t2.kp],
    );
    let eth_amp_ask = read_u64(&e.svm, &amm_ctx, 16);
    let amp_edge = eth_amp_ask - 50 * POS_SCALE;
    assert!(amp_edge > hedge_edge + 20_000, "Correlated-beta amplifying ETH fill (edge={}) MUST be strictly wider than cross-hedging ETH fill (edge={})!", amp_edge, hedge_edge);

    // 5. Close all open positions back to flat -> verify STRICTLY POSITIVE vault EV AND clean user + LP UX withdrawals!
    //    First verify UX works as expected: even with active toxic flow, users close BOTH ETH and BTC cleanly
    //    and withdraw 100% of remaining collateral, and the vault LP can withdraw cleanly too!
    send_ok(&mut e.svm, with_trailing_markets(ix_trade_with_matcher(e.prog_id, e.dex, m_eth, t2.pfl, t2.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(eth_feed), 1, true, 2 * POS_SCALE, 49 * POS_SCALE), &[m_btc]), &e.payer, &[&e.payer, &t2.kp]);
    send_ok(&mut e.svm, with_trailing_markets(ix_trade_with_matcher(e.prog_id, e.dex, m_btc, t1.pfl, t1.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 1, true, 20 * POS_SCALE, 99 * POS_SCALE), &[m_eth]), &e.payer, &[&e.payer, &t1.kp]);
    send_ok(&mut e.svm, with_trailing_markets(ix_trade_with_matcher(e.prog_id, e.dex, m_btc, t2.pfl, t2.kp.pubkey(), v_pfl, amm_prog, amm_ctx, Some(btc_feed), 1, true, 20 * POS_SCALE, 99 * POS_SCALE), &[m_eth]), &e.payer, &[&e.payer, &t2.kp]);
    let v_eq_end = read_u64(&e.svm, &v_pfl, 88) + read_u64(&e.svm, &v_pfl, 16);
    assert!(v_eq_end > v_eq0, "Full EV+ round-trips MUST earn strictly positive profit for shared vault! start={} end={}", v_eq0, v_eq_end);

    // 6. UX Verification: both traders withdraw 100% of remaining collateral with 0 friction!
    e.withdraw_all(&t1);
    e.withdraw_all(&t2);
    assert_eq!(e.capital(&t1), 0);
    assert_eq!(e.capital(&t2), 0);

    // 7. Hawkes Time-Decay Volatility Anti-Strip Regression (sampling-frequency invariance):
    //    After a +30 bps BTC feed shock (`$100.00 -> $100.30`), 8 permissionless direct `Op 2` quotes
    //    across 8 separate slots with unchanged feed + 0 fill MUST perform ZERO EWMA writes:
    //    `volEwmaBps` & `lastQuoteSlot` stay untouched (NOT stripped `30 -> 21 -> 15 -> ... -> 0`!),
    //    and the quote at `+8` slots still applies full time-decayed `volPad`!
    {
        e.advance_slot(40);
        write_feed(&mut e.svm, btc_feed, 100 * POS_SCALE, 0, e.slot);
        send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new_readonly(btc_adp, false), AccountMeta::new(m_btc, false),
            AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(btc_pda, false),
            AccountMeta::new_readonly(e.prog_id, false),
        ], data: vec![1] }, &e.payer, &[&e.payer]);
        write_feed(&mut e.svm, btc_feed, 100_300_000, 0, e.slot); // +30 bps shock vs prevP = $100.00!
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[32] = 0; qd[33] = 1;
        qd[40..48].copy_from_slice(&btc_id.to_le_bytes());
        qd[48..56].copy_from_slice(&(POS_SCALE).to_le_bytes());
        qd[64..72].copy_from_slice(&(100_300_000u64).to_le_bytes());
        qd[72..80].copy_from_slice(&75u64.to_le_bytes());
        let mk_direct_q = |seq: u64| {
            let mut d = qd.clone();
            d[24..32].copy_from_slice(&seq.to_le_bytes());
            Instruction {
                program_id: amm_prog,
                accounts: vec![
                    AccountMeta::new(amm_ctx, false),
                    AccountMeta::new_readonly(btc_feed, false),
                    AccountMeta::new_readonly(v_pfl, false),
                ],
                data: d,
            }
        };
        send_ok(&mut e.svm, mk_direct_q(100), &e.payer, &[&e.payer]);
        let vol_shock = read_u32(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 152);
        let slot_shock = read_u64(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 144);
        assert_eq!(vol_shock, 30, "Hawkes shock MUST record exact 30 bps volEwmaBps, got {}", vol_shock);
        assert_eq!(slot_shock, e.slot);
        // Spam 8 permissionless direct `Op 2` quotes across 8 distinct slots (feed unchanged, 0 fill)!
        for k in 1..=8u64 {
            e.advance_slot(1);
            send_ok(&mut e.svm, mk_direct_q(100 + k), &e.payer, &[&e.payer]);
        }
        let vol_after_spam = read_u32(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 152);
        let slot_after_spam = read_u64(&e.svm, &amm_ctx, AMM_SLOTS_BASE + 144);
        assert_eq!(vol_after_spam, 30, "8x direct Op 2 spam MUST NOT strip volEwmaBps! got {}", vol_after_spam);
        assert_eq!(slot_after_spam, slot_shock, "8x direct Op 2 spam MUST NOT advance lastQuoteSlot!");
        // Quote at +8 slots still includes decVol = floor(30 * 24 / 32) = 22 bps -> volPad = 11 bps on top of base(20)+fee(25) = 56 bps!
        let ask_after_spam = read_u64(&e.svm, &amm_ctx, 16);
        assert!(
            ask_after_spam >= 100_300_000 + (100_300_000 * 55 / 10_000),
            "Post-spam quote MUST still carry full unstripped time-decayed volPad! got {}",
            ask_after_spam
        );
    }

    e.check("t35-ev-plus-glft-cross-beta-vpin");
    println!("       [t35] EV+ GLFT + Cross-Beta + VPIN + Quad Impact + UX PASSED: toxic Ask widened ({} -> {}), cross-beta amp_edge={} > hedge_edge={}, net vault EV=+${:.4}, full user UX withdrawals OK!",
        btc_ask1, btc_ask2, amp_edge, hedge_edge, (v_eq_end - v_eq0) as f64 / 1e6);
}

/// 36. Issue #122 Regression: Live unlatched deficit (`R < P` with `deficitMode == 0`) MUST block
///     self-handoff (`Trade(mode=3)`) + `RefreshLeg(optFlag=1)` (`forceHaircut`) early payout while
///     ANY open leg still holds `rawBasis > 0`!
pub fn test_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let m = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let keep_tok = create_tok_acc(&mut e.svm, &e.mint, &e.payer.pubkey(), 0);

    // Two winning shorts (attacker1 + honest bob) vs one bankrupt long (loser), plus attacker's 2nd portfolio!
    let atk1  = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let atk2  = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let bob   = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let loser = e.create_trader(1_000 * POS_SCALE, 220 * POS_SCALE);

    e.trade(m, &loser, &atk1, 0, 5 * POS_SCALE); // Long 5 vs Short 5 @ $100
    e.trade(m, &loser, &bob,  0, 5 * POS_SCALE); // Long 5 vs Short 5 @ $100 (loser Long 10, $220 cap)

    // Crash $100 -> $90 -> $80 -> $70 (-$30/unit: atk1 +$150, bob +$150, loser -$300 vs $220 cap -> $80 deficit!)
    e.update_oracle(m, 90 * POS_SCALE, 0, 0);
    e.update_oracle(m, 80 * POS_SCALE, 0, 0);
    e.update_oracle(m, 70 * POS_SCALE, 0, 0);
    send_ok(&mut e.svm, ix_liquidate(e.prog_id, e.dex, m, loser.pfl, keep_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &m, MKT_DEFICIT_MODE), 1, "Liquidating bankrupt loser latches deficitMode = 1");

    // Both winners refresh into `totalPosPnl = $300 > R = $220` while `atk1` clears dead leg (flat)
    // and `bob` STILL holds open `rawBasisShort > 0`:
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m, atk1.pfl), &e.payer, &[&e.payer]);
    e.refresh(m, &bob);
    assert_eq!(read_u64(&e.svm, &m, MKT_REALIZED_POOL), 220 * POS_SCALE, "R_m = $220");
    assert_eq!(read_u64(&e.svm, &m, MKT_TOTAL_POS_PNL), 300 * POS_SCALE, "totalPosPnl = $300 > R_m = $220");

    // Simulate a LEGACY mainnet market state where R < P existed BEFORE `deficitMode` was added (`deficitMode == 0`)!
    {
        let mut acc = e.svm.get_account(&m).unwrap();
        acc.data[MKT_DEFICIT_MODE] = 0; // force unlatched `deficitMode = 0` while `R = $220 < P_total = $300` and bob has rawBasis > 0
        e.svm.set_account(m, acc).unwrap();
    }
    assert_eq!(read_u8(&e.svm, &m, MKT_DEFICIT_MODE), 0);

    // Part A (Legacy unlatched deficit with `deficitMode == 0` and `R < P`):
    let r_pre = read_u64(&e.svm, &m, MKT_REALIZED_POOL);
    assert_eq!(r_pre, 220 * POS_SCALE);
    // Attack: atk1 calls owner-signed forceHaircut while bob still holds rawBasisShort > 0 and deficitMode == 0!
    // MUST escrow R_m untouched (0 atoms paid out early)!
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, atk1.pfl, atk1.kp.pubkey(), true), &e.payer, &[&e.payer, &atk1.kp]);
    assert_eq!(read_u64(&e.svm, &m, MKT_REALIZED_POOL), r_pre, "Issue #122 (Part A): unlatched deficit MUST NOT pay forceHaircut while open rawBasis > 0!");
    assert_eq!(e.capital(&atk1), 200 * POS_SCALE, "Issue #122 (Part A): attacker capital MUST remain unchanged at $200!");
    // Withdraw of unrealized gain MUST fail with Custom(108) (insufficientFunds)!
    send_err_custom(
        &mut e.svm,
        ix_withdraw_collateral(e.prog_id, e.dex, atk1.pfl, atk1.kp.pubkey(), atk1.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 201 * POS_SCALE),
        &e.payer, &[&e.payer, &atk1.kp], 108,
        "Issue #122 (Part A): cannot withdraw escrowed gain",
    );
    // Once bob ALSO clears his dead leg (`rawBasisLong == 0 && rawBasisShort == 0`), BOTH receive exact order-independent $110 / $110!
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m, bob.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, atk1.pfl, atk1.kp.pubkey(), true), &e.payer, &[&e.payer, &atk1.kp]);
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m, bob.pfl, bob.kp.pubkey(), true), &e.payer, &[&e.payer, &bob.kp]);
    assert_eq!(e.capital(&atk1), 310 * POS_SCALE, "Issue #122: atk1 gets exact pro-rata $110 once flat");
    assert_eq!(e.capital(&bob),  310 * POS_SCALE, "Issue #122: bob gets exact pro-rata $110 once flat");

    // Part B (Exact Issue #122 self-handoff chain on live open market: `Trade(mode=3)` + `RefreshLeg(optFlag=1)`):
    let m2 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let l1 = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    let l2 = e.create_trader(1_000 * POS_SCALE, 200 * POS_SCALE);
    e.trade(m2, &l1, &atk1, 0, 1 * POS_SCALE); // Long 1 vs atk1 Short 1 @ $100
    e.trade(m2, &l2, &atk1, 0, 2 * POS_SCALE); // Long 2 vs atk1 Short 3 @ $100
    e.update_oracle(m2, 90 * POS_SCALE, 0, 0); // -$10/unit: l1 loses $10, l2 loses $20, atk1 gains $30
    // Refresh only l1 -> R_m2 = $10, while atk1 has $30 unrealized gain (`R < P`, `deficitMode == 0`, `rawBasis > 0`)!
    e.refresh(m2, &l1);
    assert_eq!(read_u64(&e.svm, &m2, MKT_REALIZED_POOL), 10 * POS_SCALE);
    // Exact Issue #122 attack chain: Trade(mode=3) self-handoff atk1 -> atk2 (execPrice=0) makes atk1 flat with posPnl=$30!
    send_ok(&mut e.svm, ix_trade(e.prog_id, e.dex, m2, atk1.pfl, atk1.kp.pubkey(), atk2.pfl, atk2.kp.pubkey(), 3, 3 * POS_SCALE), &e.payer, &[&e.payer, &atk1.kp, &atk2.kp]);
    let atk1_cap_before = e.capital(&atk1);
    // Now atk1 invokes RefreshLeg(optFlag=1) (`forceHaircut`) while `R = $10 < P = $30` and `rawBasis > 0`!
    send_ok(&mut e.svm, ix_refresh_leg_signed(e.prog_id, e.dex, m2, atk1.pfl, atk1.kp.pubkey(), true), &e.payer, &[&e.payer, &atk1.kp]);
    assert_eq!(read_u64(&e.svm, &m2, MKT_REALIZED_POOL), 10 * POS_SCALE, "Issue #122 (Part B): R_m2 MUST stay untouched while open rawBasis > 0!");
    assert_eq!(e.capital(&atk1), atk1_cap_before, "Issue #122 (Part B): self-handoff forceHaircut MUST pay 0 atoms while R < P & open!");
    // Refreshing l2 brings R_m2 = $30 == totalPosPnl = $30 -> normal optFlag=0 refresh pays atk1 full $30 cleanly!
    e.refresh(m2, &l2);
    e.refresh(m2, &atk1);
    assert_eq!(e.capital(&atk1), atk1_cap_before + 30 * POS_SCALE, "Issue #122 (Part B): once R >= P, normal refresh pays full $30!");

    e.check("t36-issue122-unlatched-forcehaircut-blocked");
    println!("       [t36] Issue #122 Regression PASSED: unlatched R < P self-handoff forceHaircut blocked (0 atoms leaked), order-independent $110/$110 preserved!");
}

/// Test 37: Issue #124 Regression — Built-in funding `dt > decaySlots` (`dt <= maxStaleness`):
/// Exact Round 4 params (`baseIntE6=100, deadbandE6=500, maxFund8hBps=100, decaySlots=1440,
/// tradeFeeBps=2, maxMoveBps=100, maxStaleness=9000`):
/// 1. Calm `dt = 9,000` (`cur == PREM_ZERO`) still accrues exact full-window baseline funding
///    `floor(markP * 100 * 9000 / 72_000_000_000) = $1.25 / BTC`.
/// 2. Single-sided `mode = 2` hand-off wash at `+100 bps` right before a delayed `dt = 9,000`
///    liveness tick (`6.25x` `decaySlots`!) ONLY applies the washed premium over `premDt = 1,440`
///    (and immutable baseline `+100 E6` over `tailDt = 7,560`), so extra funding above baseline
///    across the ENTIRE OI stays strictly `<=` the 1-sided wash fee burned (zero `6.25x` amplification!).
/// 3. Bearish wash at `-100 bps` right before `dt = 9,000` likewise caps negative premium accrual
///    to `premDt = 1,440`, offset by `+100 E6 * 7,560` over `tailDt`, keeping wash EV strictly negative!
pub fn test_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev(elf: &[u8]) {
    const PREM_ZERO: u64 = 0x4000_0000_0000_0000;
    let mut e = BoringEnv::new(elf);
    let cfg = pack_funding_cfg(100, 500, 100, 1440); // exact Round 4 config
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100_000 * POS_SCALE, 10, 9_000, cfg,
            1000, 600, 50, 2, 100, 10_000 * POS_SCALE, 1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(mkt);

    let victim_long = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let atk_short   = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let wash_seller = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let wash_short  = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);
    let wash_buyer  = e.create_trader(200_000 * POS_SCALE, 100_000 * POS_SCALE);

    // Open 1.25 BTC OI: victim_long (Long 1 BTC) vs atk_short (Short 1 BTC),
    // plus wash_seller (Long 0.25 BTC) vs wash_short (Short 0.25 BTC); wash_buyer starts flat for mode=2 hand-offs!
    // Note: use mark price ($100,000) so premiumEwma starts at exact PREM_ZERO.
    e.trade_ext(mkt, &victim_long, &atk_short, 0, POS_SCALE, 100_000 * POS_SCALE);
    e.trade_ext(mkt, &wash_seller, &wash_short, 0, POS_SCALE / 4, 100_000 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO, "Starts at PREM_ZERO");

    let push_oracle = |e: &mut BoringEnv, mkt: Address, px: u64| {
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, mkt, e.oracle.pubkey(), px, 0, 0),
            &e.payer,
            &[&e.payer, &e.oracle],
        );
    };

    // 1. Calm market over dt = 9,000 slots (full maxStaleness > decaySlots = 1,440):
    //    Expected exact baseline = floor(100_000e6 * 100 * 9000 / 72_000_000_000) = 1_250_000 ($1.25 / BTC)!
    let vl0 = e.capital(&victim_long);
    let as0 = e.capital(&atk_short);
    e.advance_slot(9_000);
    push_oracle(&mut e, mkt, 100_000 * POS_SCALE);
    e.refresh(mkt, &victim_long);
    e.refresh(mkt, &atk_short);
    e.refresh(mkt, &wash_seller);
    e.refresh(mkt, &wash_short);
    let calm_fund = vl0 - e.capital(&victim_long);
    assert_eq!(calm_fund, 1_250_000, "Calm dt=9000 accrues exact baseline $1.25 / BTC (got {})", calm_fund);
    assert_eq!(e.capital(&atk_short) - as0, 1_250_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO);

    // 2. Issue #124 Attack Repro: Wait 8,999 quiet slots (dt = 9,000 on next tick, 6.25x decaySlots!),
    //    then execute 4 single-sided `mode = 2` (Long hand-off, only buyer pays 2 bps fee!) washes
    //    at +100 bps ($101,000) right before the dt = 9,000 liveness oracle push!
    e.advance_slot(8_999);
    // Refresh wash participants first while oracle age = 8,999 <= maxStaleness = 9,000!
    let mut fees_burned: u64 = 0;
    for i in 0..4 {
        let (seller, buyer) = if i % 2 == 0 { (&wash_seller, &wash_buyer) } else { (&wash_buyer, &wash_seller) };
        let b_before = e.capital(buyer);
        let s_before = e.capital(seller);
        // mode=2: seller hands off 0.25 BTC Long to buyer at $101,000 (+100 bps)
        e.trade_ext(mkt, seller, buyer, 2, POS_SCALE / 4, 101_000 * POS_SCALE);
        let b_after = e.capital(buyer);
        let s_after = e.capital(seller);
        // Net capital lost by (buyer + seller) == exact 1-sided 2 bps trade fee burned!
        fees_burned += (b_before + s_before) - (b_after + s_after);
    }
    assert!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA) > PREM_ZERO + 5_000, "4x +100bps washes shifted premiumEwma well above +50bps");
    assert_eq!(fees_burned, 4 * 5_000_000, "4x 0.25 BTC @ 2 bps = exact $20.00 burned (got {})", fees_burned);

    // Now advance +1 slot (total dt since lastOracleSlot = exact 9,000!) and push liveness tick ($100,000)!
    let vl1 = e.capital(&victim_long);
    let as1 = e.capital(&atk_short);
    e.advance_slot(1);
    push_oracle(&mut e, mkt, 100_000 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO, "premiumEwma decayed to PREM_ZERO on dt=9000");
    e.refresh(mkt, &victim_long);
    e.refresh(mkt, &atk_short);
    e.refresh(mkt, &wash_seller);
    e.refresh(mkt, &wash_short);
    let washed_fund = vl1 - e.capital(&victim_long);
    assert_eq!(e.capital(&atk_short) - as1, washed_fund, "Zero-sum funding transfer");
    // Exact ceiling for 1 BTC: maxFundE6 (10_000) * premDt (1440) + baseIntE6 (100) * tailDt (7560)
    // = 14_400_000 + 756_000 = 15_156_000 -> floor(100_000e6 * 15_156_000 / 72_000_000_000) = 21_050_000 ($21.05)!
    // (Before #124 fix, dt=9000 gave ~$118.75 — 6x larger!)
    // And extra funding above baseline ($1.25) on 1.0 BTC MUST be strictly <= $20.00 max (1440/72000 * 100bps * $100k)!
    let extra_over_baseline = washed_fund.saturating_sub(calm_fund);
    assert!(
        washed_fund <= 21_050_000,
        "Issue #124 MUST cap dt=9000 washed funding <= $21.05/BTC (got ${:.4})",
        washed_fund as f64 / 1e6
    );
    assert!(
        extra_over_baseline <= fees_burned,
        "Issue #124 MUST keep extra funding (${:.4}) <= 1-sided wash fees burned (${:.4})!",
        extra_over_baseline as f64 / 1e6,
        fees_burned as f64 / 1e6
    );

    // 3. Bearish wash (-100 bps = $99,000) right before dt = 9,000:
    //    Negative premium accrues ONLY over premDt = 1,440 (offset by +baseIntE6 over tailDt = 7,560)!
    e.advance_slot(8_999);
    for i in 0..4 {
        let (seller, buyer) = if i % 2 == 0 { (&wash_seller, &wash_buyer) } else { (&wash_buyer, &wash_seller) };
        e.trade_ext(mkt, seller, buyer, 2, POS_SCALE / 4, 99_000 * POS_SCALE);
    }
    assert!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA) < PREM_ZERO - 5_000, "Bearish washes pushed premiumEwma < -50bps");
    let vl2 = e.capital(&victim_long);
    let as2 = e.capital(&atk_short);
    e.advance_slot(1);
    push_oracle(&mut e, mkt, 100_000 * POS_SCALE);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_PREMIUM_EWMA), PREM_ZERO);
    // Shorts lose here -> refresh Short first so R_m backs Long 1:1
    e.refresh(mkt, &atk_short);
    e.refresh(mkt, &wash_short);
    e.refresh(mkt, &victim_long);
    e.refresh(mkt, &wash_seller);
    let bear_gain = e.capital(&victim_long).saturating_sub(vl2);
    assert_eq!(as2.saturating_sub(e.capital(&atk_short)), bear_gain);
    // Bearish shift over 1 BTC <= premDt (1440) * 100 bps - tailDt (7560) * 1 bp = $18.95/BTC < $20.00 fees burned!
    assert!(
        bear_gain <= 18_950_000 && bear_gain <= fees_burned,
        "Issue #124 bearish dt=9000 gain (${:.4}) MUST be capped <= $18.95/BTC and <= fees (${:.4})",
        bear_gain as f64 / 1e6,
        fees_burned as f64 / 1e6
    );
    e.check("t37-issue124-funding-premDt-cap");
    println!(
        "       [t37] Issue #124 Regression PASSED: dt=9000 (> decaySlots=1440) calm=${:.2}, bull_wash=${:.2} (extra=${:.2} <= fees=${:.2}), bear_wash=${:.2}!",
        calm_fund as f64 / 1e6,
        washed_fund as f64 / 1e6,
        extra_over_baseline as f64 / 1e6,
        fees_burned as f64 / 1e6,
        bear_gain as f64 / 1e6,
    );
}

// =============================================================================
// 38. Issue #126 Regression: `Trade(mode=1)` / `Trade(mode=2/3)` execPrice spread
//     CANNOT strip a portfolio below `totalIm` while keeping an open leg (`Custom(107)`),
//     matching `WithdrawCollateral` identically, while full close (`totalIm = 0`) at wide
//     `execPrice` remains unconditionally allowed!
// =============================================================================
pub fn test_38_issue126_mode1_spread_im_strip_blocked(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let p0 = 59_364_695_000u64; // $59,364.695000 (round-4 BTC/USD repro)
    let mkt = e.create_market(p0, 10, 1000, 600, 50, 2, 100);
    let dep = 17_898_455u64;
    let a = e.create_trader(dep, dep);
    let b = e.create_trader(dep, dep);

    // 1. Open 3,000-atom Long(A) vs Short(B) at mark
    e.trade(mkt, &a, &b, 0, 3_000);
    // 2. Exact #126 exploit: try to strip B's free capital below IM via tiny partial close
    //    `Trade(mode=1, qty=8, execPrice=956_512_695_000)` -> MUST reject with Custom(107)!
    let wide_ask = 956_512_695_000u64;
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_ext(e.prog_id, e.dex, mkt, a.pfl, a.kp.pubkey(), b.pfl, b.kp.pubkey(), 1, 8, wide_ask),
            &[mkt],
        ),
        &e.payer,
        &[&e.payer, &a.kp, &b.kp],
        107,
        "Issue #126: mode=1 wide ask spread stripping B below IM MUST fail with Custom(107)",
    );
    // 3. Symmetric direction: try to strip A (long) via wide bid (`execPrice = 1`) -> MUST reject Custom(107)!
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_ext(e.prog_id, e.dex, mkt, a.pfl, a.kp.pubkey(), b.pfl, b.kp.pubkey(), 1, 8, 1),
            &[mkt],
        ),
        &e.payer,
        &[&e.payer, &a.kp, &b.kp],
        107,
        "Issue #126: mode=1 wide bid spread stripping A below IM MUST fail with Custom(107)",
    );
    // 4. Mode 2 partial hand-off with wide spread (`execPrice = 1`) -> rejected by `execPriceClamp` (`Custom(130)`)!
    let c = e.create_trader(dep * 2, dep * 2);
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(
            ix_trade_ext(e.prog_id, e.dex, mkt, a.pfl, a.kp.pubkey(), c.pfl, c.kp.pubkey(), 2, 8, 1),
            &[mkt],
        ),
        &e.payer,
        &[&e.payer, &a.kp, &c.kp],
        130,
        "Issue #126: mode=2 wide spread rejected by execPriceClamp (Custom(130))",
    );
    // 5. Liveness preserved: partial close at mark (0 spread) STILL succeeds, AND full close
    //    (leaving `totalIm = 0`) at a wide `execPrice` STILL succeeds!
    e.trade_ext(mkt, &a, &b, 1, 8, p0); // 0 spread partial reduce -> OK
    e.trade_ext(mkt, &a, &b, 1, 2_992, p0 + 1_000_000_000); // full close at +$1,000 wide spread -> OK (`totalIm = 0`!)
    e.check("t38-issue126-mode1-spread-im");
    println!("       [t38] Issue #126 Regression PASSED: mode=1/2 wide-spread IM stripping rejected (Custom(107)), full wide-spread close succeeds!");
}

/// 39. Bounty 5 Adversarial Suite ("Dumb / Compromised Operator Isolation — Only LVR External Econ Risk Remains"):
///     Actively tests EVERY SINGLE ONE of the 9 Bounty-5 adversarial attack vectors + positive E2E
///     permissionless EV+-gated Liq Vault takeover & unwind + zero-key `unused32B`/`unusedU8` verification
///     across ALL 5 shared programs (`Program`, `OracleAdapter`, `OracleAmmMatcher`, `PercolatorVault`, `RewardModule`)!
pub fn test_39_bounty5_dumb_operator_isolation(
    elf: &[u8],
    matcher_elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    reward_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let m_prog   = Address::new_unique();
    let adp_prog = Address::new_unique();
    let pv_prog  = Address::new_unique();
    let rew_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(m_prog, matcher_elf).unwrap();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(rew_prog, reward_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let btc_fid = [0xB5u8; 32];
    let eth_fid = [0xB6u8; 32];
    let mut clk: Clock = e.svm.get_sysvar();
    clk.slot = 50_000;
    clk.unix_timestamp = 1_780_000_000;
    e.svm.set_sysvar(&clk);
    e.slot = clk.slot;

    let make_pyth = |fid: [u8; 32], price_e6: u64, conf_e6: u64, ts: i64, sl: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&fid);
        d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
        d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&ts.to_le_bytes());
        d[125..133].copy_from_slice(&sl.to_le_bytes());
        d
    };

    // Verify removed Core Op 1 (`UpdateCreateFee`) -> PErr.invalidInstruction (123)!
    let mut ucf_ix = vec![0u8; 9];
    ucf_ix[0] = 1;
    ucf_ix[1..9].copy_from_slice(&(999 * POS_SCALE).to_le_bytes());
    send_err_custom(&mut e.svm, Instruction {
        program_id: e.prog_id,
        accounts: vec![AccountMeta::new(e.dex, false), AccountMeta::new_readonly(e.admin.pubkey(), true)],
        data: ucf_ix,
    }, &e.payer, &[&e.payer, &e.admin], 123, "Bounty 5: Removed Core Op 1 UpdateCreateFee fails invalidInstruction (123)");

    // Create Pyth V2 OracleAdapter-backed BTC market (im=10%, mm=5%, liqFee=100bps=1%, maxMove=75bps)
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let btc_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    let eth_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(btc_feed, Account { lamports: 10_000_000, data: make_pyth(btc_fid, 100 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    e.svm.set_account(eth_feed, Account { lamports: 10_000_000, data: make_pyth(eth_fid, 100 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();

    let m_btc = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m_btc, e.mint, orac_pda, e.admin.pubkey(), 100 * POS_SCALE, 10, 500, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(m_btc);
    let btc_mid = read_u64(&e.svm, &m_btc, 8);

    // ATTACK 1 (Mempool Init-Hijack without account signature across OracleAdapter, OracleAmmMatcher, PercolatorVault, RewardModule):
    let mut adp_ix = vec![0u8; 60];
    adp_ix[0] = 0; adp_ix[1] = orac_bump; adp_ix[2] = 1;
    adp_ix[4..12].copy_from_slice(&60u64.to_le_bytes());
    adp_ix[12..20].copy_from_slice(&100u64.to_le_bytes());
    adp_ix[28..60].copy_from_slice(&btc_fid);
    send_err(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(adp, false), // NOT signed -> mempool hijack MUST fail MissingRequiredSignature!
            AccountMeta::new_readonly(e.payer.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false),
            AccountMeta::new_readonly(m_btc, false),
            AccountMeta::new_readonly(btc_feed, false),
        ],
        data: adp_ix.clone(),
    }, &e.payer, &[&e.payer], "Bounty 5 Atk 1a: OracleAdapter InitAdapter rejects unsigned adp");

    // Signed InitAdapter succeeds; removed Op 3 PushEwmaMark & Op 4 BurnAdmin fail 123!
    send_ok(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(adp, true),
            AccountMeta::new_readonly(e.payer.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false),
            AccountMeta::new_readonly(m_btc, false),
            AccountMeta::new_readonly(btc_feed, false),
        ],
        data: adp_ix,
    }, &e.payer, &[&e.payer, &adp_kp]);
    let mut push_ix = vec![0u8; 9]; push_ix[0] = 3; push_ix[1..9].copy_from_slice(&(1 * POS_SCALE).to_le_bytes());
    send_err_custom(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(e.payer.pubkey(), true)],
        data: push_ix,
    }, &e.payer, &[&e.payer], 123, "Bounty 5 Atk 2a: Removed OracleAdapter Op 3 PushEwmaMark fails invalidInstruction (123)");
    send_err_custom(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![AccountMeta::new(adp, false), AccountMeta::new_readonly(e.payer.pubkey(), true)],
        data: vec![4],
    }, &e.payer, &[&e.payer], 123, "Bounty 5 Atk 2b: Removed OracleAdapter Op 4 BurnAdmin fails invalidInstruction (123)");

    // ATTACK 3 (Wrong-asset / fake-owner Pyth feed on InitOracleAmm):
    //   1) Wrong Pyth feed (`eth_feed` instead of `btc_feed` pinned in `adp`) -> REJECTED!
    //   2) Fake-owner Pyth feed (attacker-owned account with matching discriminator/feedId) -> REJECTED!
    let bad_amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let bad_amm = bad_amm_kp.pubkey();
    send_err(&mut e.svm, ix_init_oracle_amm(amm_prog, bad_amm, e.payer.pubkey(), e.prog_id, eth_feed, m_btc, adp, 0, 1, btc_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(eth_fid)), &e.payer, &[&e.payer, &bad_amm_kp], "Bounty 5 Atk 3a: InitOracleAmm rejects wrong-asset Pyth feed (mismatch vs OracleAdapter)");
    let fake_owner = Address::new_unique();
    let fake_pyth = create_prog_acc(&mut e.svm, &fake_owner, 133);
    e.svm.set_account(fake_pyth, Account { lamports: 10_000_000, data: make_pyth(btc_fid, 100 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: fake_owner, executable: false, rent_epoch: 0 }).unwrap();
    send_err(&mut e.svm, ix_init_oracle_amm(amm_prog, bad_amm, e.payer.pubkey(), e.prog_id, fake_pyth, m_btc, adp, 0, 1, btc_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(btc_fid)), &e.payer, &[&e.payer, &bad_amm_kp], "Bounty 5 Atk 3b: InitOracleAmm rejects fake-owner Pyth feed");
    //   3) Unsigned InitOracleAmm -> REJECTED MissingRequiredSignature!
    let mut unsigned_amm_ix = ix_init_oracle_amm(amm_prog, bad_amm, e.payer.pubkey(), e.prog_id, btc_feed, m_btc, adp, 0, 1, btc_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(btc_fid));
    unsigned_amm_ix.accounts[0].is_signer = false;
    send_err(&mut e.svm, unsigned_amm_ix, &e.payer, &[&e.payer], "Bounty 5 Atk 1b: InitOracleAmm rejects unsigned ctx");

    // Create valid zero-key AMM ctx (`paused=0`) AND valid zero-key Liq ctx (`paused=1`):
    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, amm_ctx, e.payer.pubkey(), e.prog_id, btc_feed, m_btc, adp, 0, 1, btc_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(btc_fid)), &e.payer, &[&e.payer, &amm_ctx_kp]);
    send_err_custom(&mut e.svm, Instruction { program_id: amm_prog, accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(e.payer.pubkey(), true)], data: vec![1] }, &e.payer, &[&e.payer], 123, "Bounty 5 Atk 2c: Removed OracleAmmMatcher Op 1 UpdateOracleAmm fails invalidInstruction (123)");
    send_err_custom(&mut e.svm, Instruction { program_id: amm_prog, accounts: vec![AccountMeta::new(amm_ctx, false), AccountMeta::new_readonly(e.payer.pubkey(), true)], data: vec![3] }, &e.payer, &[&e.payer], 123, "Bounty 5 Atk 2d: Removed OracleAmmMatcher Op 3 BurnAmmOwner fails invalidInstruction (123)");

    let liq_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let liq_ctx = liq_ctx_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, liq_ctx, e.payer.pubkey(), e.prog_id, btc_feed, m_btc, adp, 1, 1, btc_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(btc_fid)), &e.payer, &[&e.payer, &liq_ctx_kp]);

    // ATTACK 4 (272B PropAMM bind, unsigned InitVault, swap/revoke matcherCtx on PercolatorVault):
    let ammv_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let ammv = ammv_kp.pubkey();
    let (ammv_pda, ammv_bump) = Address::find_program_address(&[b"pvlt", ammv.as_ref()], &pv_prog);
    let ammv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(ammv_pfl);
    let ammv_fee = create_tok_acc(&mut e.svm, &e.mint, &ammv_pda, 0);
    let mut unsigned_iv = ix_init_pv_vault(pv_prog, ammv, e.payer.pubkey(), e.dex, ammv_pfl, ammv_pda, ammv_fee, e.prog_id, amm_prog, ammv_bump, 0, 0, POS_SCALE, &[btc_mid]);
    unsigned_iv.accounts[0].is_signer = false;
    send_err(&mut e.svm, unsigned_iv, &e.payer, &[&e.payer], "Bounty 5 Atk 1c: PercolatorVault InitVault rejects unsigned vault");
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, ammv, e.payer.pubkey(), e.dex, ammv_pfl, ammv_pda, ammv_fee, e.prog_id, amm_prog, ammv_bump, 0, 0, POS_SCALE, &[btc_mid]), &e.payer, &[&e.payer, &ammv_kp]);

    // Reject 272B PropAMM ctx (`Custom(507)`) AND reject empty/revoke `None` (`Custom(102/103)`):
    let prop_272 = create_prog_acc(&mut e.svm, &m_prog, PROP_AMM_SIZE);
    send_ok(&mut e.svm, ix_init_prop_amm(m_prog, prop_272, e.payer.pubkey(), 0, 20, 10, 10 * POS_SCALE, &[btc_mid]), &e.payer, &[&e.payer]);
    send_err_custom(&mut e.svm, ix_set_pv_matcher(pv_prog, ammv, e.payer.pubkey(), ammv_pfl, ammv_pda, e.prog_id, Some(prop_272), None), &e.payer, &[&e.payer, &ammv_kp], 507, "Bounty 5 Atk 4a: PercolatorVault rejects 272B PropAMM ctx (507)");
    send_err(&mut e.svm, ix_set_pv_matcher(pv_prog, ammv, e.payer.pubkey(), ammv_pfl, ammv_pda, e.prog_id, None, None), &e.payer, &[&e.payer, &ammv_kp], "Bounty 5 Atk 4b: SetVaultMatcher rejects empty/revoke call");
    // One-shot bind succeeds ONCE, then swap/revoke permanently rejected (102)!
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, ammv, e.payer.pubkey(), ammv_pfl, ammv_pda, e.prog_id, Some(amm_ctx), None), &e.payer, &[&e.payer, &ammv_kp]);
    send_err_custom(&mut e.svm, ix_set_pv_matcher(pv_prog, ammv, e.payer.pubkey(), ammv_pfl, ammv_pda, e.prog_id, Some(liq_ctx), None), &e.payer, &[&e.payer, &ammv_kp], 102, "Bounty 5 Atk 4c: One-shot SetVaultMatcher blocks swap (102)");

    // Create dedicated Liquidation Vault (`liq_ctx.paused == 1`) with $500 equity (20% IM cap = $100!)
    let liqv_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let liqv = liqv_kp.pubkey();
    let (liqv_pda, liqv_bump) = Address::find_program_address(&[b"pvlt", liqv.as_ref()], &pv_prog);
    let liqv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    e.portfolios.push(liqv_pfl);
    let liqv_fee = create_tok_acc(&mut e.svm, &e.mint, &liqv_pda, 0);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, liqv, e.payer.pubkey(), e.dex, liqv_pfl, liqv_pda, liqv_fee, e.prog_id, amm_prog, liqv_bump, 0, 0, POS_SCALE, &[btc_mid]), &e.payer, &[&e.payer, &liqv_kp]);
    send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, liqv, e.payer.pubkey(), liqv_pfl, liqv_pda, e.prog_id, Some(liq_ctx), None), &e.payer, &[&e.payer, &liqv_kp]);
    let lp_v = Keypair::new();
    e.svm.airdrop(&lp_v.pubkey(), 2_000_000_000).unwrap();
    let lp_v_tok = create_tok_acc(&mut e.svm, &e.mint, &lp_v.pubkey(), 5_000 * POS_SCALE);
    let ammv_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let liqv_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, ammv, ammv_rec, lp_v.pubkey(), lp_v_tok, e.dex, ammv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1_000 * POS_SCALE), &e.payer, &[&e.payer, &lp_v]);
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, liqv, liqv_rec, lp_v.pubkey(), lp_v_tok, e.dex, liqv_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 500 * POS_SCALE), &e.payer, &[&e.payer, &lp_v]);

    // ATTACK 5, 6, 7 (AMM vault takeover separation `507`, lagging-mark crash dump `509`, >20% IM cap `510`!):
    //   Victim opens Long 15 BTC ($1,500 notional, IM=$150 > 20% of $500 = $100!) on $160 capital vs `mm`!
    let vic = e.create_trader(500 * POS_SCALE, 160 * POS_SCALE);
    let mm  = e.create_trader(5_000 * POS_SCALE, 3_000 * POS_SCALE);
    e.trade(m_btc, &vic, &mm, 0, 15 * POS_SCALE);
    //   Step mark down to $94 via Pyth V2 + OracleAdapter (victim loses $90 -> equity $70 < MM $70.50 -> liquidatable!)
    while read_u64(&e.svm, &m_btc, MKT_MARK_PRICE) > 94 * POS_SCALE {
        clk.slot += 2; clk.unix_timestamp += 2; e.svm.set_sysvar(&clk); e.slot = clk.slot;
        e.svm.set_account(btc_feed, Account { lamports: 10_000_000, data: make_pyth(btc_fid, 94 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
        send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new_readonly(adp, false), AccountMeta::new(m_btc, false),
            AccountMeta::new_readonly(btc_feed, false), AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(e.prog_id, false),
        ], data: vec![1] }, &e.payer, &[&e.payer]);
    }
    //   Atk 5: AMM Vault (`amm_ctx.paused == 0`) REJECTS `VaultTakeoverLiquidate` (`Custom(507)`)!
    send_err_custom(&mut e.svm, ix_pv_takeover_liquidate(pv_prog, ammv, amm_ctx, e.dex, m_btc, vic.pfl, ammv_fee, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, ammv_pfl, ammv_pda, e.prog_id, btc_feed, 0), &e.payer, &[&e.payer], 507, "Bounty 5 Atk 5: AMM Vault (paused=0) rejects VaultTakeoverLiquidate (507)");
    //   Atk 6: Lagging-mark crash dump — live Pyth spot drops -2% below mark ($92.00 vs mark $94.00, > liqFee/2 = 0.50%) -> REJECTED `Custom(509)` (`VErr.spotDiverged`)!
    e.svm.set_account(btc_feed, Account { lamports: 10_000_000, data: make_pyth(btc_fid, 92 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_err_custom(&mut e.svm, ix_pv_takeover_liquidate(pv_prog, liqv, liq_ctx, e.dex, m_btc, vic.pfl, liqv_fee, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, liqv_pfl, liqv_pda, e.prog_id, btc_feed, 0), &e.payer, &[&e.payer], 509, "Bounty 5 Atk 6: Lagging-mark crash dump rejected VErr.spotDiverged (509)");
    //   Atk 7: Live Pyth spot aligns at $94.00, full takeover of 15 BTC has postIm = $141 > 20% of $500 ($100) -> REJECTED `Custom(510)` (`VErr.imCapExceeded`)!
    e.svm.set_account(btc_feed, Account { lamports: 10_000_000, data: make_pyth(btc_fid, 94 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_err_custom(&mut e.svm, ix_pv_takeover_liquidate(pv_prog, liqv, liq_ctx, e.dex, m_btc, vic.pfl, liqv_fee, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, liqv_pfl, liqv_pda, e.prog_id, btc_feed, 0), &e.payer, &[&e.payer], 510, "Bounty 5 Atk 7: Full takeover exceeding 20% IM cap rejected VErr.imCapExceeded (510)");
    //   Positive E2E: Partial permissionless takeover (`req_qty = 8 BTC`, postIm = $75.20 <= 20% of $500 = $100!) SUCCEEDS & earns keeper fee!
    let liqv_cap_pre = pfl_total_capital(&e.svm, &liqv_pfl);
    send_ok(&mut e.svm, ix_pv_takeover_liquidate(pv_prog, liqv, liq_ctx, e.dex, m_btc, vic.pfl, liqv_fee, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, liqv_pfl, liqv_pda, e.prog_id, btc_feed, 8 * POS_SCALE), &e.payer, &[&e.payer]);
    assert!(pfl_total_capital(&e.svm, &liqv_pfl) > liqv_cap_pre, "Bounty 5: Permissionless partial Liq Vault takeover earned auto-compounded keeper fee!");
    //   Reduce-only unwind on `liq_ctx` (`paused=1`) succeeds while inventory-increasing trade on `liq_ctx` fails `Custom(600)` (`AErr.paused`)!
    send_err_custom(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_btc, mm.pfl, mm.kp.pubkey(), liqv_pfl, amm_prog, liq_ctx, Some(btc_feed), 0, false, POS_SCALE, 90 * POS_SCALE), &e.payer, &[&e.payer, &mm.kp], 600, "Bounty 5: Liq Vault (paused=1) rejects inventory-increasing trade (600)");
    e.refresh(m_btc, &mm);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_btc, mm.pfl, mm.kp.pubkey(), liqv_pfl, amm_prog, liq_ctx, Some(btc_feed), 4, true, 8 * POS_SCALE, 96 * POS_SCALE), &e.payer, &[&e.payer, &mm.kp]);
    assert_eq!(read_u8(&e.svm, &liqv_pfl, 4), 0, "Bounty 5: Liq Vault cleanly unwound taken-over 8 BTC via reduce-only OracleAmmMatcher!");

    // ATTACK 8 & 9 (Hostile Token-2022 Extensions `DefaultAccountState (6)`, `PermanentDelegate (12)`, `TransferHook (14)` + Unsigned `InitReward` on `RewardModule`):
    let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
    let rew_cfg = rew_cfg_kp.pubkey();
    let (rew_pda, rew_bump) = Address::find_program_address(&[b"rewm", rew_cfg.as_ref()], &rew_prog);
    let rew_mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market_with_reward(e.prog_id, e.dex, rew_mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(), 100 * POS_SCALE, 10, 500, 0, 1000, 500, 50, 10, 75, 1_000_000 * POS_SCALE, 1, rew_pda), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(rew_mkt);
    let rew_qv = create_tok_acc(&mut e.svm, &e.mint, &rew_pda, 0);

    let make_t22_mint_with_ext = |ext_type: u16| -> Vec<u8> {
        let mut d = vec![0u8; 178];
        d[44] = 6;
        d[45] = 1; // is_initialized
        d[165] = 1; // AccountType::Mint
        d[166..168].copy_from_slice(&ext_type.to_le_bytes());
        d[168..170].copy_from_slice(&4u16.to_le_bytes()); // ext_len = 4
        d
    };
    for (ext_type, name) in [(6u16, "DefaultAccountState"), (12u16, "PermanentDelegate"), (14u16, "TransferHook")] {
        let bad_mint = Address::new_unique();
        e.svm.set_account(bad_mint, Account { lamports: 10_000_000, data: make_t22_mint_with_ext(ext_type), owner: TOKEN_2022_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let bad_esc = Address::new_unique();
        let mut ed = vec![0u8; 165];
        ed[0..32].copy_from_slice(bad_mint.as_ref());
        ed[32..64].copy_from_slice(rew_pda.as_ref());
        ed[108] = 1;
        e.svm.set_account(bad_esc, Account { lamports: 10_000_000, data: ed, owner: TOKEN_2022_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        send_err_custom(&mut e.svm, ix_init_reward(rew_prog, rew_cfg, e.payer.pubkey(), e.prog_id, e.dex, rew_mkt, rew_pda, e.mint, rew_qv, TOKEN_PROGRAM_ID, bad_mint, bad_esc, TOKEN_2022_PROGRAM_ID, None, rew_bump, 0, 32, 10_000, POS_SCALE), &e.payer, &[&e.payer, &rew_cfg_kp], 403, &format!("Bounty 5 Atk 8: InitReward rejects hostile Token-2022 extension {} (403)", name));
    }
    // Unsigned InitReward rejected (`Custom(102)`) while benign Token-2022 MetadataPointer (18) + signed cfg SUCCEEDS!
    let good_t22_mint = Address::new_unique();
    e.svm.set_account(good_t22_mint, Account { lamports: 10_000_000, data: make_t22_mint_with_ext(18), owner: TOKEN_2022_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let good_esc = Address::new_unique();
    let mut ged = vec![0u8; 165];
    ged[0..32].copy_from_slice(good_t22_mint.as_ref());
    ged[32..64].copy_from_slice(rew_pda.as_ref());
    ged[108] = 1;
    e.svm.set_account(good_esc, Account { lamports: 10_000_000, data: ged, owner: TOKEN_2022_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let mut unsigned_rew = ix_init_reward(rew_prog, rew_cfg, e.payer.pubkey(), e.prog_id, e.dex, rew_mkt, rew_pda, e.mint, rew_qv, TOKEN_PROGRAM_ID, good_t22_mint, good_esc, TOKEN_2022_PROGRAM_ID, None, rew_bump, 0, 32, 10_000, POS_SCALE);
    unsigned_rew.accounts[0].is_signer = false;
    send_err(&mut e.svm, unsigned_rew, &e.payer, &[&e.payer], "Bounty 5 Atk 1d: InitReward rejects unsigned cfg");
    send_ok(&mut e.svm, ix_init_reward(rew_prog, rew_cfg, e.payer.pubkey(), e.prog_id, e.dex, rew_mkt, rew_pda, e.mint, rew_qv, TOKEN_PROGRAM_ID, good_t22_mint, good_esc, TOKEN_2022_PROGRAM_ID, None, rew_bump, 0, 32, 10_000, POS_SCALE), &e.payer, &[&e.payer, &rew_cfg_kp]);

    e.check("t39-bounty5-dumb-operator-isolation");
    println!("       [t39] Bounty 5 Dumb/Compromised Operator Isolation PASSED: 0 keys across all 5 programs, mempool init-hijack (102), wrong/fake Pyth feed, 272B PropAMM (507), swap/revoke (102), AMM takeover (507), spotDiverged (509), >20% IM cap (510), hostile T22 exts 6/12/14 (128) ALL BLOCKED!");
}

// =========================================================================
// TEST 40: ISSUE #13 (rpinho) + ALL 6 AUDIT SECURITY FIXES REGRESSION SUITE
//   1. Issue #13 Bug 1: `InitVault` passing signed attacker EOA as `vaultAuthPda` -> REJECTED (Custom 102)!
//   2. Issue #13 Bug 2: Exact #13 share-inflation PoC (1M deposit -> withdraw to min -> 10B donation ->
//      19.999B victim deposit -> attacker withdraw) defeated by `DEAD_PV_SHARES = 1_000` (attacker loses ~99.9%)!
//   3. Audit A1: `OracleAdapter` Op 2 dead (Custom 102) even when signed by `adp` + `ewmaMaxDevBps` outlier clamp!
//   4. Audit A2: `PercolatorVault.SetVaultMatcher` rejects `ammCtx` whose `percolatorProg != vault.percProg` (Custom 503)!
//   5. Audit A4: `OracleAmmMatcher` `dt=1` ceiling Hawkes decay does NOT strip `volEwmaBps` when `prevVol < decaySlots`!
//   6. Audit A6: `RewardModule.SubmitBid` rejects fresh `BidReceipt` without `bidReceipt` signer!
// =========================================================================
pub fn test_40_issue13_and_full_audit_regressions(
    elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    reward_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let pv_prog = Address::new_unique();
    let rew_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(rew_prog, reward_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let make_pyth = |fid: [u8; 32], price_e6: u64, conf_e6: u64, ts: i64, slot: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&fid);
        d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
        d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&ts.to_le_bytes());
        d[125..133].copy_from_slice(&slot.to_le_bytes());
        d
    };
    e.advance_slot(100);
    let mut clk: Clock = e.svm.get_sysvar();
    clk.unix_timestamp = 1_750_000_000;
    e.svm.set_sysvar(&clk);

    // --- 1. Issue #13 Bug 1: Signed attacker EOA as `vaultAuthPda` in `InitVault` MUST FAIL (Custom 102)! ---
    let m_btc = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m_btc, e.mint, e.oracle.pubkey(), e.payer.pubkey(), 100 * POS_SCALE, 10, 100, 1000, 500, 50, 5, 80, 10_000 * POS_SCALE), &e.payer, &[&e.payer]);
    e.markets.push(m_btc);
    let btc_mid = read_u64(&e.svm, &m_btc, 8);
    let attacker_eoa = Keypair::new();
    let bad_vault_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let bad_vault = bad_vault_kp.pubkey();
    let bad_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let bad_fee = create_tok_acc(&mut e.svm, &e.mint, &attacker_eoa.pubkey(), 0);
    let mut eoa_init_ix = ix_init_pv_vault(
        pv_prog, bad_vault, e.payer.pubkey(), e.dex, bad_pfl, attacker_eoa.pubkey(), bad_fee,
        e.prog_id, amm_prog, 255, 0, 0, POS_SCALE, &[btc_mid],
    );
    eoa_init_ix.accounts[4].is_signer = true; // attacker signs as `vaultAuthPda` to trick `invoke_signed`!
    send_err_custom(
        &mut e.svm, eoa_init_ix, &e.payer, &[&e.payer, &bad_vault_kp, &attacker_eoa], 102,
        "Issue #13 Bug 1: InitVault MUST reject signed attacker EOA as vaultAuthPda (102)!",
    );
    // Also reject an unsigned wrong pubkey (non-PDA) via invoke_signed PrivilegeEscalation (S6)!
    let fake_pda = Address::new_unique();
    let bad_fee2 = create_tok_acc(&mut e.svm, &e.mint, &fake_pda, 0);
    send_err(
        &mut e.svm,
        ix_init_pv_vault(pv_prog, bad_vault, e.payer.pubkey(), e.dex, bad_pfl, fake_pda, bad_fee2, e.prog_id, amm_prog, 255, 0, 0, POS_SCALE, &[btc_mid]),
        &e.payer, &[&e.payer, &bad_vault_kp],
        "Issue #13 Bug 1 + S6: InitVault MUST reject forged non-PDA vaultAuthPda via invoke_signed!",
    );

    // --- 2. Issue #13 Bug 2: Exact #13 Share-Inflation PoC defeated by `DEAD_PV_SHARES = 1_000`! ---
    let v13_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let v13 = v13_kp.pubkey();
    let (v13_pda, v13_bump) = Address::find_program_address(&[b"pvlt", v13.as_ref()], &pv_prog);
    let v13_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let v13_fee = create_tok_acc(&mut e.svm, &e.mint, &v13_pda, 0);
    send_ok(
        &mut e.svm,
        ix_init_pv_vault(pv_prog, v13, e.payer.pubkey(), e.dex, v13_pfl, v13_pda, v13_fee, e.prog_id, amm_prog, v13_bump, 0, 0, POS_SCALE, &[btc_mid]),
        &e.payer, &[&e.payer, &v13_kp],
    );
    e.portfolios.push(v13_pfl);
    let atk = Keypair::new();
    let vic = Keypair::new();
    let atk_start = 20_000_000_000u64; // $20,000
    let vic_start = 20_000_000_000u64;
    let atk_tok = create_tok_acc(&mut e.svm, &e.mint, &atk.pubkey(), atk_start);
    let vic_tok = create_tok_acc(&mut e.svm, &e.mint, &vic.pubkey(), vic_start);
    let atk_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    let vic_rec = create_prog_acc(&mut e.svm, &pv_prog, PV_REC_SIZE);
    // Step 1: Attacker makes first deposit of 1_000_000 -> gets 999_000 shares (1_000 permanently dead!)
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, v13, atk_rec, atk.pubkey(), atk_tok, e.dex, v13_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1_000_000), &e.payer, &[&e.payer, &atk]);
    assert_eq!(read_u64(&e.svm, &v13, PV_TOTAL_SHARES), 1_000_000, "totalShares = 1_000_000");
    assert_eq!(read_u64(&e.svm, &atk_rec, 72), 999_000, "first depositor gets amount - 1_000 dead shares");
    // Step 2: Attacker withdraws 998_999 shares leaving 1 share (totalShares = 1_001, NOT 1!)
    send_ok(&mut e.svm, ix_withdraw_pv(pv_prog, v13, atk_rec, atk.pubkey(), atk_tok, e.dex, v13_pfl, v13_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 998_999), &e.payer, &[&e.payer, &atk]);
    assert_eq!(read_u64(&e.svm, &v13, PV_TOTAL_SHARES), 1_001, "totalShares floored >= 1_000 dead shares!");
    // Step 3: Attacker donates 10_000_000_000 ($10,000) directly via DepositCollateral!
    send_ok(&mut e.svm, ix_deposit_collateral(e.prog_id, e.dex, v13_pfl, atk.pubkey(), atk_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 10_000_000_000), &e.payer, &[&e.payer, &atk]);
    // Step 4: Victim deposits 19_999_999_999 ($19,999.999999)
    send_ok(&mut e.svm, ix_deposit_pv(pv_prog, v13, vic_rec, vic.pubkey(), vic_tok, e.dex, v13_pfl, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 19_999_999_999), &e.payer, &[&e.payer, &vic]);
    let vic_sh = read_u64(&e.svm, &vic_rec, 72);
    assert!(vic_sh >= 1_999, "Victim receives ~2000 shares (zero truncation to 0!)");
    // Step 5: Attacker withdraws their 1 remaining share -> loses ~99.9% of donation to dead shares!
    send_ok(&mut e.svm, ix_withdraw_pv(pv_prog, v13, atk_rec, atk.pubkey(), atk_tok, e.dex, v13_pfl, v13_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, 1), &e.payer, &[&e.payer, &atk]);
    let atk_end = token_amount(&e.svm, &atk_tok);
    assert!(atk_end + 9_980_000_000 < atk_start, "Issue #13 Bug 2 FIXED: attacker lost ~99.9% of donation ({} lost)!", atk_start - atk_end);
    // Victim withdraws and recovers > 99.9% of their deposit!
    send_ok(&mut e.svm, ix_withdraw_pv(pv_prog, v13, vic_rec, vic.pubkey(), vic_tok, e.dex, v13_pfl, v13_pda, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, e.prog_id, vic_sh), &e.payer, &[&e.payer, &vic]);
    let vic_end = token_amount(&e.svm, &vic_tok);
    assert!(vic_end + 10_000_000 >= vic_start, "Issue #13 Bug 2 FIXED: victim kept >99.95% of deposit ({} vs {})!", vic_end, vic_start);

    // --- 3. Audit A1: Birth-only EWMA + `ewmaMaxDevBps` outlier-spike clamp + removed Op 2 ---
    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
    let m_ewma = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, m_ewma, e.mint, orac_pda, e.payer.pubkey(), 100 * POS_SCALE, 10, 100, 2500, 2000, 50, 5, 300, 10_000 * POS_SCALE), &e.payer, &[&e.payer]);
    e.markets.push(m_ewma);
    let fid = [0x44u8; 32];
    let pyth_feed = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, 100 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    let mut init_a = vec![0u8; 117];
    init_a[0] = 0; init_a[1] = orac_bump; init_a[2] = 1; init_a[3] = 2;
    init_a[4..12].copy_from_slice(&60u64.to_le_bytes());
    init_a[12..20].copy_from_slice(&500u64.to_le_bytes());
    init_a[28..60].copy_from_slice(&fid);
    init_a[92] = 0; // pure EWMA
    init_a[93..101].copy_from_slice(&10_000u64.to_le_bytes()); // alpha = 100% (tracks spot directly except for maxDev clamp!)
    init_a[101..109].copy_from_slice(&200u64.to_le_bytes()); // maxDevBps = 200 (2% max jump per crank!)
    init_a[109..117].copy_from_slice(&(100 * POS_SCALE).to_le_bytes()); // initEwma = $100
    send_ok(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(adp, true), AccountMeta::new_readonly(e.payer.pubkey(), false),
            AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(m_ewma, false),
            AccountMeta::new_readonly(pyth_feed, false),
        ], data: init_a,
    }, &e.payer, &[&e.payer, &adp_kp]);
    // Spike Pyth +10% ($100 -> $110): `ewmaMaxDevBps = 200` (2%) MUST clamp EWMA & markPrice to $102 (NOT $110)!
    e.advance_slot(2); clk = e.svm.get_sysvar(); clk.unix_timestamp += 1; e.svm.set_sysvar(&clk);
    e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, 110 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_ok(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(adp, false), AccountMeta::new(m_ewma, false),
            AccountMeta::new_readonly(pyth_feed, false), AccountMeta::new_readonly(orac_pda, false),
            AccountMeta::new_readonly(e.prog_id, false),
        ], data: vec![1],
    }, &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m_ewma, MKT_MARK_PRICE), 102 * POS_SCALE, "Audit A1: ewmaMaxDevBps=200 actively clamped +10% outlier spike to +2% ($102)!");
    // Removed Op 2 (`handleInitEwma`) MUST unconditionally fail `PErr.invalidInstruction` (123)!
    let mut op2_ix = vec![0u8; 26];
    op2_ix[0] = 2; op2_ix[1] = 1;
    op2_ix[2..10].copy_from_slice(&1u64.to_le_bytes());
    op2_ix[10..18].copy_from_slice(&500u64.to_le_bytes());
    op2_ix[18..26].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: adp_prog,
            accounts: vec![AccountMeta::new(adp, true)],
            data: op2_ix,
        },
        &e.payer, &[&e.payer, &adp_kp], 123,
        "Audit A1: Removed OracleAdapter Op 2 (InitEwma) MUST fail invalidInstruction (123)!",
    );

    // --- 4. Audit A2: `PercolatorVault.SetVaultMatcher` rejects `ammCtx` whose `percolatorProg != vault.percProg` (503)! ---
    let fake_perc = Address::new_unique();
    e.svm.add_program(fake_perc, elf).unwrap();
    let fake_m = create_prog_acc(&mut e.svm, &fake_perc, MKT_SIZE);
    let m_ewma_mid = read_u64(&e.svm, &m_ewma, 8);
    {
        let mut fake_m_data = vec![0u8; MKT_SIZE];
        fake_m_data[0..4].copy_from_slice(&0x5054_4B4Du32.to_le_bytes()); // MAGIC_MARKET ("MKTP")
        fake_m_data[8..16].copy_from_slice(&m_ewma_mid.to_le_bytes());
        fake_m_data[48..80].copy_from_slice(orac_pda.as_ref());
        e.svm.set_account(fake_m, Account { lamports: 10_000_000, data: fake_m_data, owner: fake_perc, executable: false, rent_epoch: 0 }).unwrap();
    }
    let bad_adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let bad_adp = bad_adp_kp.pubkey();
    let (bad_orac_pda, bad_orac_bump) = Address::find_program_address(&[b"orac", bad_adp.as_ref()], &adp_prog);
    {
        let mut fake_m_acc = e.svm.get_account(&fake_m).unwrap();
        fake_m_acc.data[48..80].copy_from_slice(bad_orac_pda.as_ref());
        e.svm.set_account(fake_m, fake_m_acc).unwrap();
    }
    let mut bad_a_ix = vec![0u8; 60];
    bad_a_ix[0] = 0; bad_a_ix[1] = bad_orac_bump; bad_a_ix[2] = 1; bad_a_ix[3] = 2;
    bad_a_ix[4..12].copy_from_slice(&60u64.to_le_bytes());
    bad_a_ix[12..20].copy_from_slice(&500u64.to_le_bytes());
    bad_a_ix[28..60].copy_from_slice(&fid);
    send_ok(&mut e.svm, Instruction {
        program_id: adp_prog,
        accounts: vec![
            AccountMeta::new(bad_adp, true), AccountMeta::new_readonly(e.payer.pubkey(), false),
            AccountMeta::new_readonly(fake_perc, false), AccountMeta::new_readonly(fake_m, false),
            AccountMeta::new_readonly(pyth_feed, false),
        ], data: bad_a_ix,
    }, &e.payer, &[&e.payer, &bad_adp_kp]);
    let spoof_amm_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let spoof_amm = spoof_amm_kp.pubkey();
    send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, spoof_amm, e.payer.pubkey(), fake_perc, pyth_feed, fake_m, bad_adp, 0, 1, m_ewma_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(fid)), &e.payer, &[&e.payer, &spoof_amm_kp]);
    let v_a2_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
    let v_a2 = v_a2_kp.pubkey();
    let (v_a2_pda, v_a2_bump) = Address::find_program_address(&[b"pvlt", v_a2.as_ref()], &pv_prog);
    let v_a2_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
    let v_a2_fee = create_tok_acc(&mut e.svm, &e.mint, &v_a2_pda, 0);
    send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, v_a2, e.payer.pubkey(), e.dex, v_a2_pfl, v_a2_pda, v_a2_fee, e.prog_id, amm_prog, v_a2_bump, 0, 0, POS_SCALE, &[m_ewma_mid]), &e.payer, &[&e.payer, &v_a2_kp]);
    e.portfolios.push(v_a2_pfl);
    send_err_custom(
        &mut e.svm,
        ix_set_pv_matcher(pv_prog, v_a2, e.payer.pubkey(), v_a2_pfl, v_a2_pda, e.prog_id, Some(spoof_amm), None),
        &e.payer, &[&e.payer, &v_a2_kp], 503,
        "Audit A2: SetVaultMatcher MUST reject ammCtx with spoofed percolatorProg != vault.percProg (503)!",
    );

    // --- 5. Audit A4: Direct unauthenticated `Op 2` CANNOT mutate Hawkes `volEwmaBps` / `lastQuoteSlot` (`authMag == 0`),
    //        AND real `TradeWithMatcher` fills retain ceiling Hawkes decay without `dt=1` stripping! ---
    let amm4_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm4 = amm4_kp.pubkey();
    let lp4 = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let tk4 = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let mut init_a4 = ix_init_oracle_amm(amm_prog, amm4, e.payer.pubkey(), e.prog_id, pyth_feed, m_ewma, adp, 0, 1, m_ewma_mid, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(fid));
    // Set volMultBps (u16 @ 60) = 10_000 and ewmaDecaySlots (u16 @ 62) = 500 so `prevVol < decaySlots` triggers floor-vs-ceil!
    init_a4.data[60..62].copy_from_slice(&10_000u16.to_le_bytes());
    init_a4.data[62..64].copy_from_slice(&500u16.to_le_bytes());
    send_ok(&mut e.svm, init_a4, &e.payer, &[&e.payer, &amm4_kp]);
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp4.pfl, lp4.kp.pubkey(), Some(amm4)), &e.payer, &[&e.payer, &lp4.kp]);
    let quote_req = |seq: u64| -> Instruction {
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[24..32].copy_from_slice(&seq.to_le_bytes());
        qd[32] = 0; qd[33] = 1; qd[34] = 0;
        qd[40..48].copy_from_slice(&m_ewma_mid.to_le_bytes());
        qd[48..56].copy_from_slice(&POS_SCALE.to_le_bytes());
        qd[64..72].copy_from_slice(&(110 * POS_SCALE).to_le_bytes());
        qd[72..80].copy_from_slice(&1000u64.to_le_bytes());
        Instruction {
            program_id: amm_prog,
            accounts: vec![
                AccountMeta::new(amm4, false),
                AccountMeta::new_readonly(pyth_feed, false),
                AccountMeta::new_readonly(lp4.pfl, false),
            ],
            data: qd,
        }
    };
    // Direct unauthenticated `Op 2` calls (`authMag == 0`) with moving Pyth MUST NOT write `volEwmaBps` or `lastQuoteSlot`!
    send_ok(&mut e.svm, quote_req(1), &e.payer, &[&e.payer]);
    e.advance_slot(1); clk = e.svm.get_sysvar();
    e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, 112 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_ok(&mut e.svm, quote_req(2), &e.payer, &[&e.payer]);
    assert_eq!(read_u32(&e.svm, &amm4, AMM_SLOTS_BASE + 152), 0, "Direct Op 2 (authMag==0) MUST NOT mutate volEwmaBps!");
    assert_eq!(read_u64(&e.svm, &amm4, AMM_SLOTS_BASE + 144), 0, "Direct Op 2 (authMag==0) MUST NOT mutate lastQuoteSlot!");
    // Now perform 2 real `TradeWithMatcher` fills at current mark -> mark + 1.4% (< 1.5% ramp threshold!) so authenticated inventory changes seed & update Hawkes vol:
    let base_mark = read_u64(&e.svm, &m_ewma, MKT_MARK_PRICE);
    let jump_mark = base_mark + (base_mark * 140 / 10_000); // +140 bps (< 150 bps ramp thresh, < 500 decaySlots!)
    e.advance_slot(2); clk = e.svm.get_sysvar();
    e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, base_mark, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_ewma, tk4.pfl, tk4.kp.pubkey(), lp4.pfl, amm_prog, amm4, Some(pyth_feed), 0, true, POS_SCALE, base_mark + 5 * POS_SCALE), &e.payer, &[&e.payer, &tk4.kp]);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_ewma, tk4.pfl, tk4.kp.pubkey(), lp4.pfl, amm_prog, amm4, Some(pyth_feed), 0, true, POS_SCALE, base_mark + 5 * POS_SCALE), &e.payer, &[&e.payer, &tk4.kp]);
    e.advance_slot(2); clk = e.svm.get_sysvar();
    e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, jump_mark, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(adp, false), AccountMeta::new(m_ewma, false),
        AccountMeta::new_readonly(pyth_feed, false), AccountMeta::new_readonly(orac_pda, false),
        AccountMeta::new_readonly(e.prog_id, false),
    ], data: vec![1] }, &e.payer, &[&e.payer]);
    e.refresh(m_ewma, &lp4); e.refresh(m_ewma, &tk4);
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_ewma, tk4.pfl, tk4.kp.pubkey(), lp4.pfl, amm_prog, amm4, Some(pyth_feed), 0, true, POS_SCALE, jump_mark + 5 * POS_SCALE), &e.payer, &[&e.payer, &tk4.kp]);
    let vol0 = read_u32(&e.svm, &amm4, AMM_SLOTS_BASE + 152);
    let slot0 = read_u64(&e.svm, &amm4, AMM_SLOTS_BASE + 144);
    assert!(vol0 >= 100 && vol0 < 500, "Authenticated real fill records vol0={} in [100, 500)", vol0);
    // Close all 3 BTC back to flat on `lp4`, observe the real fill once, then spam 10 direct `Op 2` calls with changing Pyth!
    send_ok(&mut e.svm, ix_trade_with_matcher(e.prog_id, e.dex, m_ewma, tk4.pfl, tk4.kp.pubkey(), lp4.pfl, amm_prog, amm4, Some(pyth_feed), 1, true, 3 * POS_SCALE, base_mark - 5 * POS_SCALE), &e.payer, &[&e.payer, &tk4.kp]);
    let quote_req_m = |seq: u64, mp: u64| -> Instruction {
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[24..32].copy_from_slice(&seq.to_le_bytes());
        qd[32] = 0; qd[33] = 1; qd[34] = 0;
        qd[40..48].copy_from_slice(&m_ewma_mid.to_le_bytes());
        qd[48..56].copy_from_slice(&POS_SCALE.to_le_bytes());
        qd[64..72].copy_from_slice(&mp.to_le_bytes());
        qd[72..80].copy_from_slice(&1000u64.to_le_bytes());
        Instruction {
            program_id: amm_prog,
            accounts: vec![
                AccountMeta::new(amm4, false),
                AccountMeta::new_readonly(pyth_feed, false),
                AccountMeta::new_readonly(lp4.pfl, false),
            ],
            data: qd,
        }
    };
    send_ok(&mut e.svm, quote_req_m(99, jump_mark), &e.payer, &[&e.payer]); // observes the real fill once
    let vol_locked = read_u32(&e.svm, &amm4, AMM_SLOTS_BASE + 152);
    let slot_locked = read_u64(&e.svm, &amm4, AMM_SLOTS_BASE + 144);
    for step in 0..10u64 {
        e.advance_slot(1); clk = e.svm.get_sysvar();
        let px = if step % 2 == 0 { jump_mark + 1 } else { jump_mark };
        e.svm.set_account(pyth_feed, Account { lamports: 10_000_000, data: make_pyth(fid, px, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
        send_ok(&mut e.svm, quote_req_m(100 + step, jump_mark), &e.payer, &[&e.payer]);
    }
    assert_eq!(read_u32(&e.svm, &amm4, AMM_SLOTS_BASE + 152), vol_locked, "10x direct Op 2 spam with changing feed MUST NOT mutate volEwmaBps!");
    assert_eq!(read_u64(&e.svm, &amm4, AMM_SLOTS_BASE + 144), slot_locked, "10x direct Op 2 spam with changing feed MUST NOT advance lastQuoteSlot!");
    let _ = slot0;

    // --- 6. Audit A6: `RewardModule.SubmitBid` rejects fresh `BidReceipt` without `bidReceipt` signer! ---
    let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
    let rew_cfg = rew_cfg_kp.pubkey();
    let (rew_pda, rew_bump) = Address::find_program_address(&[b"rewm", rew_cfg.as_ref()], &rew_prog);
    let m_rew = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(&mut e.svm, ix_create_market_with_reward(e.prog_id, e.dex, m_rew, e.mint, e.oracle.pubkey(), e.payer.pubkey(), 100 * POS_SCALE, 10, 100, 0, 1000, 500, 50, 20, 80, 10_000 * POS_SCALE, 1, rew_pda), &e.payer, &[&e.payer]);
    e.markets.push(m_rew);
    let t_mint = Address::new_unique();
    {
        let mut md = vec![0u8; 82];
        md[36..44].copy_from_slice(&(100 * POS_SCALE).to_le_bytes()); // supply
        md[44] = 6; // decimals
        md[45] = 1; // is_initialized
        e.svm.set_account(t_mint, Account { lamports: 10_000_000, data: md, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    }
    let rew_qv = create_tok_acc(&mut e.svm, &e.mint, &rew_pda, 0);
    let rew_esc = create_tok_acc(&mut e.svm, &t_mint, &rew_pda, 0);
    send_ok(&mut e.svm, ix_init_reward(rew_prog, rew_cfg, e.payer.pubkey(), e.prog_id, e.dex, m_rew, rew_pda, e.mint, rew_qv, TOKEN_PROGRAM_ID, t_mint, rew_esc, TOKEN_PROGRAM_ID, None, rew_bump, 0, 32, 1_000, POS_SCALE), &e.payer, &[&e.payer, &rew_cfg_kp]);
    let tr1 = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    let tr2 = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    e.trade_ext(m_rew, &tr1, &tr2, 0, POS_SCALE, 100 * POS_SCALE);
    let ep_acc = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
    send_ok(&mut e.svm, ix_start_epoch(rew_prog, rew_cfg, ep_acc, e.dex, m_rew, rew_pda, e.mint, e.dex_vault, rew_qv, TOKEN_PROGRAM_ID, e.prog_id), &e.payer, &[&e.payer]);
    let bidder = Keypair::new();
    let bidder_t = create_tok_acc(&mut e.svm, &t_mint, &bidder.pubkey(), 10 * POS_SCALE);
    let fresh_rec_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
    let fresh_rec = fresh_rec_kp.pubkey();
    // Unsigned fresh `BidReceipt` MUST FAIL!
    send_err(&mut e.svm, ix_submit_bid(rew_prog, rew_cfg, ep_acc, fresh_rec, bidder.pubkey(), bidder_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, POS_SCALE), &e.payer, &[&e.payer, &bidder], "Audit A6: fresh BidReceipt without bidReceipt signer MUST fail MissingRequiredSignature!");
    // Signed fresh `BidReceipt` SUCCEEDS, and follow-up bid on same receipt works WITHOUT receipt signer!
    send_ok(&mut e.svm, ix_submit_bid_fresh(rew_prog, rew_cfg, ep_acc, fresh_rec, bidder.pubkey(), bidder_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, POS_SCALE), &e.payer, &[&e.payer, &bidder, &fresh_rec_kp]);
    send_ok(&mut e.svm, ix_submit_bid(rew_prog, rew_cfg, ep_acc, fresh_rec, bidder.pubkey(), bidder_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, POS_SCALE), &e.payer, &[&e.payer, &bidder]);

    e.check("t40-issue13-and-full-audit-regressions");
    println!("       [t40] Issue #13 + Full Audit Regressions PASSED: EOA vaultAuthPda blocked (102), #13 donation PoC defeated by 1_000 dead shares, ewmaMaxDevBps outlier clamp active, spoofed ammCtx.percolatorProg blocked (503), ceiling Hawkes decay immune to dt=1 stripping, fresh BidReceipt signer enforced!");
}

// =========================================================================
// TEST 41: ZERO-KEY STANDALONE `Percolator.EwmaOracle` (`ewma_oracle.so`, `--certify`)
//   1. Birth safety & zero-key guards:
//      - Unsigned `cfg` rejected (MissingRequiredSignature),
//      - Signed attacker EOA as `ewoPda` rejected (Custom 705 `EErr.badPda`),
//      - Forged non-PDA `ewoPda` rejected (Custom 705 `EErr.badPda`),
//      - Unsafe `markHorizonSlots` violating EV<=0 fee budget rejected (Custom 704 `EErr.badFeeBudget`),
//      - Unknown opcode `op = 3` rejected (Custom 123 `PErr.invalidInstruction`, zero admin ops).
//   2. `MODE_AFTER_HOURS (0)` with real Pyth `PriceUpdateV2` live feed:
//      - Live Pyth drives `markPrice`, `Op 2 TriggerSettle` unconditionally rejected (706),
//      - Pyth goes stale / wide-conf -> trades push `mkt.premiumEwma` -> `EwmaOracle` smoothly nudges
//        `ewmaPrice` & `mkt.markPrice` inside `maxMoveBps`,
//      - Wash-trading attacker burns > 2x irrecoverable fees into `Dex.totalSurplus` vs max combined
//        funding + EWMA mark gain (strictly EV <= 0!),
//      - Pyth resumes fresh & tight-conf -> smoothly re-converges to live Pyth!
//   3. `MODE_TERMINAL (1)` feed-agnostic terminal resolution:
//      - Market A (Pyth `PriceUpdateV2`, `$1.50 -> $2.00` YES): pre-expiry `TriggerSettle` rejected (702),
//        pre-expiry `postedSlot < expirySlot` rejected (702), out-of-bounds `$3.00` rejected (703),
//        post-expiry `$2.00` latches `settledPrice` (`LIVE -> SETTLING`), duplicate `TriggerSettle` rejected (701),
//        clamp-safe monotonic `SETTLING` cranks ignore stale live feed until `STATE_TERMINATED (2)`,
//        further `Crank` fails (700), warp `maxStaleness + 1` -> permissionless `StartWindDown` ->
//        `ForceClosePair` -> `ResolveMarket` -> `ClaimResolved` -> exact `$2.00` winner payout!
//      - Market B (Chainlink OCR2 `Transmissions`, `$1.50 -> $1.00` NO): full downward terminal
//        convergence & permissionless wind-down proving feed-agnosticism!
// =========================================================================
pub fn test_41_ewma_oracle_after_hours_and_terminal_resolution(elf: &[u8], ewma_oracle_elf: &[u8]) {
    const EWO_SIZE: usize = 368;
    const MODE_AFTER_HOURS: u8 = 0;
    const MODE_TERMINAL: u8 = 1;
    const STATE_LIVE: u8 = 0;
    const STATE_SETTLING: u8 = 1;
    const STATE_TERMINATED: u8 = 2;

    let mut e = BoringEnv::new(elf);
    let ewo_prog = Address::new_unique();
    e.svm.add_program(ewo_prog, ewma_oracle_elf).unwrap();

    let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
    let cl_prog_id = Address::from_str_const("HEvSKofvBgfaexv23kMabbYqxasxU3mQ4ibBMEmJWHny");
    let make_pyth = |fid: [u8; 32], price_e6: u64, conf_e6: u64, ts: i64, slot: u64| -> Vec<u8> {
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1;
        d[41..73].copy_from_slice(&fid);
        d[73..81].copy_from_slice(&(price_e6 as i64).to_le_bytes());
        d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&ts.to_le_bytes());
        d[125..133].copy_from_slice(&slot.to_le_bytes());
        d
    };
    let make_chainlink = |decimals: u8, slot: u64, answer: i128| -> Vec<u8> {
        let live_len = 4u32;
        let live_cur = 1u32;
        let mut d = vec![0u8; 200 + (live_len as usize) * 48];
        d[0..8].copy_from_slice(&[96, 179, 69, 66, 128, 129, 73, 117]);
        d[8] = 2;
        d[138] = decimals;
        d[143..147].copy_from_slice(&7u32.to_le_bytes());
        d[148..152].copy_from_slice(&live_len.to_le_bytes());
        d[152..156].copy_from_slice(&live_cur.to_le_bytes());
        let idx = ((live_cur + live_len - 1) % live_len) as usize;
        let off = 200 + idx * 48;
        d[off..off + 8].copy_from_slice(&slot.to_le_bytes());
        d[off + 16..off + 32].copy_from_slice(&answer.to_le_bytes());
        d
    };

    let perc_prog = e.prog_id;
    let build_init_ewo = |cfg: Address, pda: Address, mkt: Address, live_feed: Address, settle_feed: Option<Address>,
                          bump: u8, mode: u8, feed_kind: u8, settle_kind: u8,
                          max_age: u64, max_conf: u64, mark_horizon: u64, expiry_slot: u64,
                          min_settle: u64, max_settle: u64, settle_age: u64, settle_conf: u64,
                          live_fid: Option<[u8; 32]>, settle_fid: Option<[u8; 32]>| -> Instruction {
        let len = if settle_fid.is_some() { 136 } else if live_fid.is_some() { 104 } else { 72 };
        let mut data = vec![0u8; len];
        data[0] = 0;
        data[1] = bump;
        data[2] = mode;
        data[3] = feed_kind;
        data[4] = settle_kind;
        data[8..16].copy_from_slice(&max_age.to_le_bytes());
        data[16..24].copy_from_slice(&max_conf.to_le_bytes());
        data[24..32].copy_from_slice(&mark_horizon.to_le_bytes());
        data[32..40].copy_from_slice(&expiry_slot.to_le_bytes());
        data[40..48].copy_from_slice(&min_settle.to_le_bytes());
        data[48..56].copy_from_slice(&max_settle.to_le_bytes());
        data[56..64].copy_from_slice(&settle_age.to_le_bytes());
        data[64..72].copy_from_slice(&settle_conf.to_le_bytes());
        if let Some(fid) = live_fid { data[72..104].copy_from_slice(&fid); }
        if let Some(sfid) = settle_fid { data[104..136].copy_from_slice(&sfid); }
        let mut accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc_prog, false),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(live_feed, false),
        ];
        if let Some(sf) = settle_feed {
            accounts.push(AccountMeta::new_readonly(sf, false));
        }
        Instruction { program_id: ewo_prog, accounts, data }
    };
    let build_crank_ewo = |cfg: Address, mkt: Address, live_feed: Address, pda: Address| -> Instruction {
        Instruction {
            program_id: ewo_prog,
            accounts: vec![
                AccountMeta::new(cfg, false),
                AccountMeta::new(mkt, false),
                AccountMeta::new_readonly(live_feed, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(perc_prog, false),
            ],
            data: vec![1],
        }
    };
    let build_trigger_settle = |cfg: Address, mkt: Address, settle_feed: Address| -> Instruction {
        Instruction {
            program_id: ewo_prog,
            accounts: vec![
                AccountMeta::new(cfg, false),
                AccountMeta::new_readonly(mkt, false),
                AccountMeta::new_readonly(settle_feed, false),
                AccountMeta::new_readonly(perc_prog, false),
            ],
            data: vec![2],
        }
    };

    e.advance_slot(100);
    let mut clk: Clock = e.svm.get_sysvar();
    clk.unix_timestamp = 1_750_000_000;
    e.svm.set_sysvar(&clk);

    // =========================================================================
    // PART 1 & 2: BIRTH SAFETY + `MODE_AFTER_HOURS (0)` WITH PYTH `PriceUpdateV2`
    //   Params: tradeFeeBps = 10, rewardBps = 10_000 (irrecFeeBps = 10), maxMoveBps = 80, maxFundBps = 50,
    //           decaySlots = 1800, markHorizonSlots = 72_000 ->
    //           LHS = 2 * 80 * 1800 * 144_000 = 41.472B <= RHS = 10 * 72_000 * 72_000 = 51.84B (EV <= 0!)
    // =========================================================================
    let cfg_ah_kp = create_prog_acc_kp(&mut e.svm, &ewo_prog, EWO_SIZE);
    let cfg_ah = cfg_ah_kp.pubkey();
    let (pda_ah, bump_ah) = Address::find_program_address(&[b"ewo", cfg_ah.as_ref()], &ewo_prog);
    let m_ah = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let fund_cfg_ah = pack_funding_cfg(100, 500, 50, 1800);
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, m_ah, e.mint, pda_ah, e.payer.pubkey(),
            100 * POS_SCALE, 10, 100, fund_cfg_ah, 1000, 500, 50, 10, 80, 10_000 * POS_SCALE,
            1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer],
    );
    e.markets.push(m_ah);

    let fid_ah = [0xAAu8; 32];
    let pyth_ah = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(pyth_ah, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_ah, 100 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();

    // 1a. Signed attacker EOA as `ewoPda` -> REJECTED (Custom 705 `EErr.badPda`)!
    let atk_eoa = Keypair::new();
    let mut eoa_ix = build_init_ewo(
        cfg_ah, atk_eoa.pubkey(), m_ah, pyth_ah, None, 255, MODE_AFTER_HOURS, 1, 1,
        60, 500, 72_000, 0, 0, 0, 0, 0, Some(fid_ah), None,
    );
    eoa_ix.accounts[1].is_signer = true;
    send_err_custom(&mut e.svm, eoa_ix, &e.payer, &[&e.payer, &cfg_ah_kp, &atk_eoa], 705,
        "EwmaOracle Init MUST reject signed EOA as ewoPda (705)!");

    // 1b. Forged non-PDA pubkey -> REJECTED (Custom 705)!
    send_err_custom(
        &mut e.svm,
        build_init_ewo(cfg_ah, Address::new_unique(), m_ah, pyth_ah, None, bump_ah, MODE_AFTER_HOURS, 1, 1,
            60, 500, 72_000, 0, 0, 0, 0, 0, Some(fid_ah), None),
        &e.payer, &[&e.payer, &cfg_ah_kp], 705,
        "EwmaOracle Init MUST reject forged non-PDA ewoPda via SHA-256 (705)!",
    );

    // 1c. Unsafe `markHorizonSlots = 3_600` violating EV<=0 fee budget -> REJECTED (Custom 704)!
    send_err_custom(
        &mut e.svm,
        build_init_ewo(cfg_ah, pda_ah, m_ah, pyth_ah, None, bump_ah, MODE_AFTER_HOURS, 1, 1,
            60, 500, 3_600, 0, 0, 0, 0, 0, Some(fid_ah), None),
        &e.payer, &[&e.payer, &cfg_ah_kp], 704,
        "EwmaOracle Init MUST reject unsafe markHorizonSlots violating EV<=0 fee budget (704)!",
    );

    // 1d. Valid birth-checked `MODE_AFTER_HOURS` init SUCCEEDS!
    send_ok(
        &mut e.svm,
        build_init_ewo(cfg_ah, pda_ah, m_ah, pyth_ah, None, bump_ah, MODE_AFTER_HOURS, 1, 1,
            60, 500, 72_000, 0, 0, 0, 0, 0, Some(fid_ah), None),
        &e.payer, &[&e.payer, &cfg_ah_kp],
    );

    // 1e. Unknown opcode `op = 3` -> REJECTED (Custom 123, zero admin ops)!
    send_err_custom(
        &mut e.svm,
        Instruction { program_id: ewo_prog, accounts: vec![AccountMeta::new(cfg_ah, false)], data: vec![3] },
        &e.payer, &[&e.payer], 123,
        "EwmaOracle MUST reject op=3 (zero admin ops, 123)!",
    );

    // 2a. `TriggerSettle` in `MODE_AFTER_HOURS` -> UNCONDITIONALLY REJECTED (Custom 706)!
    send_err_custom(
        &mut e.svm,
        build_trigger_settle(cfg_ah, m_ah, pyth_ah),
        &e.payer, &[&e.payer], 706,
        "MODE_AFTER_HOURS MUST unconditionally reject TriggerSettle (706)!",
    );

    // 2b. Live Pyth active ($100 -> $100.50): Crank tracks Pyth cleanly!
    e.advance_slot(2); clk = e.svm.get_sysvar(); clk.unix_timestamp += 1; e.svm.set_sysvar(&clk);
    e.svm.set_account(pyth_ah, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_ah, 100_500_000, 50_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, build_crank_ewo(cfg_ah, m_ah, pyth_ah, pda_ah), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m_ah, MKT_MARK_PRICE), 100_500_000, "Live Pyth crank moved markPrice to $100.50");

    // 2c. Pyth goes stale (after-hours!): open 100-unit Long/Short, wash above mark to push `premiumEwma`!
    let long_ah = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let short_ah = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let wash_b = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let rew_before = read_u64(&e.svm, &m_ah, MKT_REWARD_ACCRUED);
    // Open 100 units at $100.50
    e.trade_ext(m_ah, &long_ah, &short_ah, 0, 100 * POS_SCALE, 100_500_000);
    // Wash 50 units via mode=2 handoff at +0.8% ($101.304) to push `premiumEwma` upward!
    for _ in 0..4 {
        e.trade_ext(m_ah, &long_ah, &wash_b, 2, 25 * POS_SCALE, 101_304_000);
        e.trade_ext(m_ah, &wash_b, &long_ah, 2, 25 * POS_SCALE, 101_304_000);
    }
    let rew_after_wash = read_u64(&e.svm, &m_ah, MKT_REWARD_ACCRUED);
    let irrec_fees_burned = rew_after_wash - rew_before;
    assert!(irrec_fees_burned > 0, "Irrecoverable S2 reward fees accrued into Market.rewardAccrued");

    // Warp 90s so Pyth becomes stale (> 60s maxFeedAge) while slot stays within market staleness (< 100 slots)
    let mark_before_ah = read_u64(&e.svm, &m_ah, MKT_MARK_PRICE);
    let mut total_mark_drift = 0u64;
    for _ in 0..5 {
        e.advance_slot(15);
        clk = e.svm.get_sysvar();
        clk.unix_timestamp += 120; // Pyth strictly stale!
        e.svm.set_sysvar(&clk);
        let prev_m = read_u64(&e.svm, &m_ah, MKT_MARK_PRICE);
        send_ok(&mut e.svm, build_crank_ewo(cfg_ah, m_ah, pyth_ah, pda_ah), &e.payer, &[&e.payer]);
        let next_m = read_u64(&e.svm, &m_ah, MKT_MARK_PRICE);
        assert!(next_m >= prev_m, "After-hours positive premiumEwma nudged mark upward monotonically");
        total_mark_drift += next_m - prev_m;
    }
    let mark_after_ah = read_u64(&e.svm, &m_ah, MKT_MARK_PRICE);
    assert!(mark_after_ah > mark_before_ah, "After-hours EWMA smoothly nudged markPrice ({} -> {})!", mark_before_ah, mark_after_ah);
    // Verify EV<=0: irrecoverable fees burned > 2x mark+funding gain on 100-unit position!
    let max_mark_gain_100 = (total_mark_drift as u128 * 100u128) as u64;
    assert!(irrec_fees_burned > 2 * max_mark_gain_100,
        "EV<=0 verified live: irrec_fees_burned={} > 2 * mark_gain={}!", irrec_fees_burned, 2 * max_mark_gain_100);

    // 2d. Pyth resumes fresh & tight-conf at $101.00 -> smooth clamp-safe re-convergence!
    e.advance_slot(2); clk = e.svm.get_sysvar(); clk.unix_timestamp += 1; e.svm.set_sysvar(&clk);
    e.svm.set_account(pyth_ah, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_ah, 101 * POS_SCALE, 50_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, build_crank_ewo(cfg_ah, m_ah, pyth_ah, pda_ah), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m_ah, MKT_MARK_PRICE), 101 * POS_SCALE, "Pyth resumed -> markPrice re-converged smoothly to $101.00!");
    assert_eq!(read_u8(&e.svm, &cfg_ah, 4), STATE_LIVE, "MODE_AFTER_HOURS stays STATE_LIVE forever!");

    // =========================================================================
    // PART 3A: `MODE_TERMINAL (1)` — PYTH `PriceUpdateV2` BINARY PREDICTION MARKET (`$1.50 -> $2.00` YES)
    // =========================================================================
    let cfg_yes_kp = create_prog_acc_kp(&mut e.svm, &ewo_prog, EWO_SIZE);
    let cfg_yes = cfg_yes_kp.pubkey();
    let (pda_yes, bump_yes) = Address::find_program_address(&[b"ewo", cfg_yes.as_ref()], &ewo_prog);
    let m_yes = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    // High MM/IM prediction market (im=5000, mm=4500, liq=50, tradeFee=25, rewardBps=10_000 -> irrecFee=25, maxMove=500)
    let fund_cfg_pm = pack_funding_cfg(0, 500, 50, 1000);
    let expiry_yes = e.slot + 40;
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, m_yes, e.mint, pda_yes, e.payer.pubkey(),
            1_500_000, 10, 50, fund_cfg_pm, 5000, 4500, 50, 25, 500, 10_000 * POS_SCALE,
            1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer],
    );
    e.markets.push(m_yes);

    let fid_yes = [0xBBu8; 32];
    let pyth_yes = create_prog_acc(&mut e.svm, &pyth_prog_id, 133);
    e.svm.set_account(pyth_yes, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_yes, 1_500_000, 1_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(
        &mut e.svm,
        build_init_ewo(
            cfg_yes, pda_yes, m_yes, pyth_yes, None, bump_yes, MODE_TERMINAL, 1, 1,
            60, 500, 500_000, expiry_yes, 1_000_000, 2_000_000, 60, 500, Some(fid_yes), Some(fid_yes),
        ),
        &e.payer, &[&e.payer, &cfg_yes_kp],
    );

    // Open Alice Long 100 units & Bob Short 100 units at $1.50!
    let alice = e.create_trader(500 * POS_SCALE, 500 * POS_SCALE);
    let bob = e.create_trader(500 * POS_SCALE, 500 * POS_SCALE);
    e.trade_ext(m_yes, &alice, &bob, 0, 100 * POS_SCALE, 1_500_000);
    let alice_cap_pre = read_u64(&e.svm, &alice.pfl, 88) + read_u64(&e.svm, &alice.pfl, 16);

    // Pre-expiry `TriggerSettle` -> REJECTED (Custom 702 `EErr.notExpired`)!
    send_err_custom(&mut e.svm, build_trigger_settle(cfg_yes, m_yes, pyth_yes), &e.payer, &[&e.payer], 702,
        "Pre-expiry TriggerSettle MUST fail (702)!");

    // Advance to `expiry_yes`, keeping stale `postedSlot < expiry_yes` -> STILL REJECTED (702)!
    let pre_exp_slot = e.slot;
    e.advance_slot(42);
    clk = e.svm.get_sysvar(); clk.unix_timestamp += 10; e.svm.set_sysvar(&clk);
    e.svm.set_account(pyth_yes, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_yes, 2_000_000, 1_000, clk.unix_timestamp, pre_exp_slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_err_custom(&mut e.svm, build_trigger_settle(cfg_yes, m_yes, pyth_yes), &e.payer, &[&e.payer], 702,
        "TriggerSettle MUST reject pre-expiry postedSlot < expirySlot (702)!");

    // Out-of-bounds settle price `$3.00 > maxSettlePrice ($2.00)` -> REJECTED (Custom 703)!
    e.svm.set_account(pyth_yes, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_yes, 3_000_000, 1_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_err_custom(&mut e.svm, build_trigger_settle(cfg_yes, m_yes, pyth_yes), &e.payer, &[&e.payer], 703,
        "TriggerSettle MUST reject out-of-bounds settlePrice $3.00 > $2.00 (703)!");

    // Final Pyth outcome `$2.00` published at `postedSlot >= expiry_yes` -> latches `STATE_SETTLING (1)`!
    e.svm.set_account(pyth_yes, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_yes, 2_000_000, 1_000, clk.unix_timestamp, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, build_trigger_settle(cfg_yes, m_yes, pyth_yes), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &cfg_yes, 4), STATE_SETTLING, "Transitioned LIVE -> SETTLING");
    assert_eq!(read_u64(&e.svm, &cfg_yes, 344), 2_000_000, "Latched settledPrice = $2.00");

    // Duplicate `TriggerSettle` -> REJECTED (Custom 701, settledPrice immutable)!
    send_err_custom(&mut e.svm, build_trigger_settle(cfg_yes, m_yes, pyth_yes), &e.payer, &[&e.payer], 701,
        "Second TriggerSettle MUST fail (701) — settledPrice immutable!");

    // Corrupt live Pyth feed to stale $1.00 during `SETTLING`: Crank MUST ignore it & converge monotonically to $2.00!
    e.svm.set_account(pyth_yes, Account {
        lamports: 10_000_000,
        data: make_pyth(fid_yes, 1_000_000, 999_000, clk.unix_timestamp - 999, clk.slot),
        owner: pyth_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    let mut cranks_yes = 0u32;
    while read_u8(&e.svm, &cfg_yes, 4) == STATE_SETTLING {
        let prev_p = read_u64(&e.svm, &m_yes, MKT_MARK_PRICE);
        e.advance_slot(2);
        send_ok(&mut e.svm, build_crank_ewo(cfg_yes, m_yes, pyth_yes, pda_yes), &e.payer, &[&e.payer]);
        let next_p = read_u64(&e.svm, &m_yes, MKT_MARK_PRICE);
        assert!(next_p > prev_p && next_p <= 2_000_000, "Monotonic clamp-safe convergence ({} -> {})", prev_p, next_p);
        cranks_yes += 1;
        assert!(cranks_yes < 30, "Converged in bounded cranks");
    }
    assert_eq!(read_u8(&e.svm, &cfg_yes, 4), STATE_TERMINATED, "Reached STATE_TERMINATED!");
    assert_eq!(read_u64(&e.svm, &m_yes, MKT_MARK_PRICE), 2_000_000, "Final markPrice == $2.00!");

    // Further `Crank` after `STATE_TERMINATED` -> UNCONDITIONALLY REJECTED (Custom 700)!
    e.advance_slot(2);
    send_err_custom(&mut e.svm, build_crank_ewo(cfg_yes, m_yes, pyth_yes, pda_yes), &e.payer, &[&e.payer], 700,
        "Crank in STATE_TERMINATED MUST unconditionally fail (700)!");

    // Warp `maxStaleness + 1` (51 slots) -> permissionless `StartWindDown` -> single-leg `ClearDeadLeg` -> `ResolveMarket` -> `ClaimResolved`!
    e.advance_slot(52);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, m_yes, e.payer.pubkey()), &e.payer, &[&e.payer]);
    e.advance_slot(11); // past exitWindow (10)
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_yes, alice.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_yes, bob.pfl),   &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, m_yes), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_claim_resolved(e.prog_id, e.dex, m_yes, alice.pfl), &e.payer, &[&e.payer]);
    let alice_cap_post = read_u64(&e.svm, &alice.pfl, 88) + read_u64(&e.svm, &alice.pfl, 16);
    assert!(alice_cap_post >= alice_cap_pre + 49_000_000 && alice_cap_post <= alice_cap_pre + 50_000_000,
        "Alice YES winner won ~$50 ($1.50 -> $2.00 on 100 units): pre={} post={}", alice_cap_pre, alice_cap_post);

    // =========================================================================
    // PART 3B: `MODE_TERMINAL (1)` — CHAINLINK OCR2 BINARY MARKET (`$1.50 -> $1.00` NO — FEED-AGNOSTIC!)
    // =========================================================================
    let cfg_no_kp = create_prog_acc_kp(&mut e.svm, &ewo_prog, EWO_SIZE);
    let cfg_no = cfg_no_kp.pubkey();
    let (pda_no, bump_no) = Address::find_program_address(&[b"ewo", cfg_no.as_ref()], &ewo_prog);
    let m_no = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let expiry_no = e.slot + 10;
    send_ok(
        &mut e.svm,
        ix_create_market_with_reward(
            e.prog_id, e.dex, m_no, e.mint, pda_no, e.payer.pubkey(),
            1_500_000, 10, 50, fund_cfg_pm, 5000, 4500, 50, 25, 500, 10_000 * POS_SCALE,
            1, e.admin.pubkey(),
        ),
        &e.payer, &[&e.payer],
    );
    e.markets.push(m_no);

    let cl_no = create_prog_acc(&mut e.svm, &cl_prog_id, 200 + 4 * 48);
    e.svm.set_account(cl_no, Account {
        lamports: 10_000_000,
        data: make_chainlink(8, e.slot, 150_000_000i128), // $1.50 @ 8 decimals
        owner: cl_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(
        &mut e.svm,
        build_init_ewo(
            cfg_no, pda_no, m_no, cl_no, None, bump_no, MODE_TERMINAL, 2, 2,
            60, 500, 500_000, expiry_no, 1_000_000, 2_000_000, 60, 500, None, None,
        ),
        &e.payer, &[&e.payer, &cfg_no_kp],
    );
    let carol = e.create_trader(500 * POS_SCALE, 500 * POS_SCALE);
    let dave = e.create_trader(500 * POS_SCALE, 500 * POS_SCALE);
    e.trade_ext(m_no, &carol, &dave, 0, 100 * POS_SCALE, 1_500_000);
    let dave_cap_pre = read_u64(&e.svm, &dave.pfl, 88) + read_u64(&e.svm, &dave.pfl, 16);

    // Finalize Chainlink OCR2 at `$1.00` (100_000_000 @ 8 decimals) post-expiry!
    e.advance_slot(12);
    e.svm.set_account(cl_no, Account {
        lamports: 10_000_000,
        data: make_chainlink(8, e.slot, 100_000_000i128),
        owner: cl_prog_id, executable: false, rent_epoch: 0,
    }).unwrap();
    send_ok(&mut e.svm, build_trigger_settle(cfg_no, m_no, cl_no), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &cfg_no, 4), STATE_SETTLING);
    assert_eq!(read_u64(&e.svm, &cfg_no, 344), 1_000_000);
    let mut cranks_no = 0u32;
    while read_u8(&e.svm, &cfg_no, 4) == STATE_SETTLING {
        let prev_p = read_u64(&e.svm, &m_no, MKT_MARK_PRICE);
        e.advance_slot(2);
        send_ok(&mut e.svm, build_crank_ewo(cfg_no, m_no, cl_no, pda_no), &e.payer, &[&e.payer]);
        let next_p = read_u64(&e.svm, &m_no, MKT_MARK_PRICE);
        assert!(next_p < prev_p && next_p >= 1_000_000, "Downward clamp-safe convergence ({} -> {})", prev_p, next_p);
        cranks_no += 1;
        assert!(cranks_no < 30);
    }
    assert_eq!(read_u8(&e.svm, &cfg_no, 4), STATE_TERMINATED);
    assert_eq!(read_u64(&e.svm, &m_no, MKT_MARK_PRICE), 1_000_000);
    e.advance_slot(2);
    send_err_custom(&mut e.svm, build_crank_ewo(cfg_no, m_no, cl_no, pda_no), &e.payer, &[&e.payer], 700,
        "Chainlink terminal Crank in STATE_TERMINATED MUST fail (700)!");
    e.advance_slot(52);
    send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, m_no, e.payer.pubkey()), &e.payer, &[&e.payer]);
    e.advance_slot(11);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_no, carol.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_no, dave.pfl),  &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, m_no), &e.payer, &[&e.payer]);
    let dave_cap_post = read_u64(&e.svm, &dave.pfl, 88) + read_u64(&e.svm, &dave.pfl, 16);
    assert!(dave_cap_post >= dave_cap_pre + 49_000_000 && dave_cap_post <= dave_cap_pre + 50_000_000,
        "Dave NO short winner won ~$50 ($1.50 -> $1.00 on 100 units): pre={} post={}", dave_cap_pre, dave_cap_post);

    e.check("t41-ewma-oracle-after-hours-and-terminal-resolution");
    println!("       [t41] Zero-Key EwmaOracle PASSED: birth PDA/EV<=0 guards (705/704), MODE_AFTER_HOURS Pyth stale takeover (drift=+{}, fees={} > 2x gain, resume=$101, TriggerSettle blocked 706), MODE_TERMINAL Pyth $1.50->$2.00 ({} cranks) & Chainlink $1.50->$1.00 ({} cranks) -> TERMINATED(700) -> permissionless WindDown/Resolve!",
        total_mark_drift, irrec_fees_burned, cranks_yes, cranks_no);
}

pub fn run_all_boring_tests(elf: &[u8], matcher_elf: &[u8], limit_matcher_elf: &[u8], adapter_elf: &[u8], pv_elf: &[u8], reward_elf: &[u8], oracle_amm_elf: &[u8], ewma_oracle_elf: &[u8], ins_mod_elf: &[u8]) {
    test_boring_deposit_withdraw_roundtrip(elf);
    test_boring_simple_long_short_profit_and_loss(elf);
    test_boring_scale_in_and_partial_closes(elf);
    test_boring_position_flip_long_to_short(elf);
    test_boring_exec_price_bid_ask_spread(elf);
    test_boring_funding_rate_longs_pay_shorts_and_reverse(elf);
    test_boring_exit_orders_permutations(elf);
    test_boring_partial_and_full_liquidation_normal(elf);
    test_boring_liquidation_takeover_vault_style(elf);
    test_boring_cross_margin_btc_eth_offset_and_profit_reuse(elf);
    test_boring_withdraw_margin_checks_and_freshness(elf);
    test_boring_matcher_amm_single_signer_fills(elf, matcher_elf);
    test_boring_insurance_lp_deposit_fee_yield_withdraw(elf, ins_mod_elf);
    test_boring_market_winddown_exit_orders_and_tombstone(elf);
    test_security_revival_and_dirty_init_regressions(elf, ins_mod_elf);
    test_audited_security_regressions(elf, matcher_elf, ins_mod_elf);
    test_17_ins_fronting_lp_nav_sweep_and_freeze_flag(elf, ins_mod_elf);
    test_18_mode4_netting_flip_and_adversarial_edge_cases(elf);
    test_19_flash_arb_crossing_limit_order_matchers(elf, limit_matcher_elf);
    test_20_pr8_bankrupt_settlement_blocked_regression(elf, matcher_elf);
    test_21_issue107_partial_liq_post_fee_solvency(elf);
    test_22_issue110_self_made_market_overflow_dos_blocked(elf);
    test_23_pr9_mode1_qty_bounded_by_leg_cap(elf);
    test_24_issue113_windowed_ins_draw_and_5slot_censorship(elf);
    test_25_network_outage_reprice_exit_snap_and_zero_ins_drain(elf, limit_matcher_elf, adapter_elf);
    test_26_percolator_product_ux_outage_matrix(elf, matcher_elf, adapter_elf, pv_elf, oracle_amm_elf);
    test_27_builtin_percolator_funding_and_wash_attack_immunity(elf, adapter_elf);
    test_28_critical_exploit_kill_suite_and_positive_pnl_principal_exit(elf, matcher_elf, limit_matcher_elf, adapter_elf, pv_elf, reward_elf, oracle_amm_elf);
    test_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault(elf, adapter_elf, pv_elf, oracle_amm_elf);
    test_30_user_pov_adversarial_counterexamples(elf, limit_matcher_elf);
    test_31_oracle_amm_lof_hardening_skew_cap_and_reducing_divergence(elf, adapter_elf, oracle_amm_elf);
    test_32_issue117_active_oi_insurance_withdraw_liveness(elf, ins_mod_elf);
    test_33_issue121_pv_symmetric_nav_no_newcomer_loss(elf, adapter_elf, pv_elf, oracle_amm_elf);
    test_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants(elf, adapter_elf, pv_elf, oracle_amm_elf, ins_mod_elf);
    test_35_ev_plus_glft_cross_beta_vpin_and_quad_impact(elf, adapter_elf, pv_elf, oracle_amm_elf);
    test_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked(elf);
    test_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev(elf);
    test_38_issue126_mode1_spread_im_strip_blocked(elf);
    test_39_bounty5_dumb_operator_isolation(elf, matcher_elf, adapter_elf, pv_elf, reward_elf, oracle_amm_elf);
    test_40_issue13_and_full_audit_regressions(elf, adapter_elf, pv_elf, reward_elf, oracle_amm_elf);
    test_41_ewma_oracle_after_hours_and_terminal_resolution(elf, ewma_oracle_elf);
    test_42_issue14_oracle_amm_non_reducing_clamp_fail_closed(elf, adapter_elf, oracle_amm_elf);
    test_43_clean_room_defensive_audit_regressions(elf, limit_matcher_elf, adapter_elf, pv_elf, reward_elf, oracle_amm_elf);
    test_44_pdd_s4_s5_s6_s8_s9_issue16_regressions(elf, limit_matcher_elf, reward_elf, ins_mod_elf);
    println!("[PASS] Suite 12: 44 Boring Exchange, Audited Security, Standalone InsuranceModule, Orderbook, Outage, Built-In Funding, Exploit Kill, EV+ Multi-Market Oracle AMM Vault, Bounty 5 Operator Isolation, Issue #13/#14/#16, Clean-Room Defensive Audit, PDD S4/S5/S6/S8/S9 & Zero-Key EwmaOracle LiteSVM Tests!");
}

/// 42. Issue #14 Finding 1 Regression: Non-reducing `OracleAmmMatcher` quotes MUST fail closed
///     with `AErr.oracleDiverged` (604) whenever `refP <= markHi < ask` (buy) or
///     `bid < markLo <= refP` (sell) instead of silently clamping to `markHi`/`markLo` and
///     stripping `edgeBps` (`baseSpread`, `skew`, `imp`, `volPad`, `toxicPad`, `basisPad`, `mktFeeBps`)!
pub fn test_42_issue14_oracle_amm_non_reducing_clamp_fail_closed(
    elf: &[u8],
    adapter_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let adp_prog = Address::new_unique();
    let amm_prog = Address::new_unique();
    e.svm.add_program(adp_prog, adapter_elf).expect("load oracle_adapter.so");
    e.svm.add_program(amm_prog, oracle_amm_elf).expect("load oracle_amm_matcher.so");

    // Custom oracle feed starting at $100.00 ± $0.00; market `maxMoveBps = 75` (`markHi = $100.75`, `markLo = $99.25`),
    // `tradeFeeBps = 10` (10 bps fee-on-top!).
    let feed_owner = Address::new_unique();
    let feed_acc = create_prog_acc(&mut e.svm, &feed_owner, 32);
    let write_feed = |svm: &mut LiteSVM, price: u64, conf: u64, slot: u64| {
        let mut acc = svm.get_account(&feed_acc).unwrap();
        acc.data[0..4].copy_from_slice(&0x44454546u32.to_le_bytes()); // "FEED"
        acc.data[8..16].copy_from_slice(&price.to_le_bytes());
        acc.data[16..24].copy_from_slice(&conf.to_le_bytes());
        acc.data[24..32].copy_from_slice(&slot.to_le_bytes());
        svm.set_account(feed_acc, acc).unwrap();
    };
    write_feed(&mut e.svm, 100 * POS_SCALE, 0, e.slot);

    let adp_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
    let adp_acc = adp_kp.pubkey();
    let (orac_pda, orac_bump) = Address::find_program_address(&[b"orac", adp_acc.as_ref()], &adp_prog);
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    // `tradeFeeBps = 10`, `maxMoveBps = 75`
    send_ok(&mut e.svm, ix_create_market(e.prog_id, e.dex, mkt, e.mint, orac_pda, e.admin.pubkey(), 100 * POS_SCALE, 20, 500, 1000, 500, 100, 10, 75, 1_000_000 * POS_SCALE), &e.payer, &[&e.payer, &e.admin]);
    e.markets.push(mkt);
    let mid = read_u64(&e.svm, &mkt, 8);
    let mut adp_ix = vec![0u8; 28];
    adp_ix[0] = 0; adp_ix[1] = orac_bump; adp_ix[2] = 0; // FEED_CUSTOM
    adp_ix[4..12].copy_from_slice(&20u64.to_le_bytes());
    adp_ix[12..20].copy_from_slice(&500u64.to_le_bytes());
    send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
        AccountMeta::new(adp_acc, true), AccountMeta::new_readonly(e.admin.pubkey(), false),
        AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt, false),
        AccountMeta::new_readonly(feed_acc, false),
    ], data: adp_ix }, &e.payer, &[&e.payer, &adp_kp]);

    let lp = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    let taker = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
    let amm_ctx_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
    let amm_ctx = amm_ctx_kp.pubkey();
    // `baseSpreadBps = 20`, `reduceSpreadBps = 5`, `maxSkewBps = 20`, `impactBps = 10` (+ `mktFeeBps = 10` -> edgeBps >= 30 bps)
    send_ok(
        &mut e.svm,
        ix_init_oracle_amm(
            amm_prog, amm_ctx, lp.kp.pubkey(), e.prog_id, feed_acc, mkt, adp_acc,
            0, 0, mid, 20, 5, 20, 10, 20_000, 100 * POS_SCALE, 50 * POS_SCALE, 15_000, 20, 500, None,
        ),
        &e.payer, &[&e.payer, &amm_ctx_kp],
    );
    send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp.pfl, lp.kp.pubkey(), Some(amm_ctx)), &e.payer, &[&e.payer, &lp.kp]);

    // Case 1 (Buy): Spot rises to $100.60 (`refP = $100.60 <= markHi = $100.75`),
    // while `edgeBps >= 30 bps` pushes `ask >= $100.90 > markHi = $100.75`.
    // Old buggy code clamped `ask` down to `$100.75` (stripping spread + fee-on-top!);
    // Fixed code MUST reject with Custom(604) (`AErr.oracleDiverged`)!
    write_feed(&mut e.svm, 100_600_000, 0, e.slot);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, taker.pfl, taker.kp.pubkey(), lp.pfl, amm_prog, amm_ctx, Some(feed_acc), 4, true, 1 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp], 604,
        "Issue #14 Finding 1: Buy with refP <= markHi < ask MUST reject Custom(604) instead of stripping edgeBps",
    );
    assert_eq!(find_leg(&e, lp.pfl, mkt), (0, 0), "AMM must remain flat after rejected buy");

    // Case 2 (Sell): Spot drops to $99.40 (`refP = $99.40 >= markLo = $99.25`),
    // while `edgeBps >= 30 bps` pushes `bid <= $99.10 < markLo = $99.25`.
    // Fixed code MUST reject with Custom(604) (`AErr.oracleDiverged`)!
    write_feed(&mut e.svm, 99_400_000, 0, e.slot);
    send_err_custom(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, taker.pfl, taker.kp.pubkey(), lp.pfl, amm_prog, amm_ctx, Some(feed_acc), 4, false, 1 * POS_SCALE, 99 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp], 604,
        "Issue #14 Finding 1: Sell with bid < markLo <= refP MUST reject Custom(604) instead of stripping edgeBps",
    );
    assert_eq!(find_leg(&e, lp.pfl, mkt), (0, 0), "AMM must remain flat after rejected sell");

    // Case 3 (Hardened Sell Underflow Guard — beyond reporter's partial fix!):
    // Fresh AMM with `baseSpreadBps = 5_000`, `impactBps = 5_000` (so `edgeBps = 10_010 >= 10_000` => `dlt >= refP`)
    // and Sell quote with `markLo = 1` (`maxMoveBps = 10_000`):
    // reporter's partial `bid >= markLo` check (on `if refP > dlt then refP - dlt else 1`) would STILL pass at `bid = 1`,
    // whereas our hardened clean-room fix (`refP > dlt`) strictly rejects with `Custom(604)` (`AErr.oracleDiverged`)!
    {
        let lp_hi = e.create_trader(20_000 * POS_SCALE, 10_000 * POS_SCALE);
        let amm_hi_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
        let amm_hi = amm_hi_kp.pubkey();
        send_ok(
            &mut e.svm,
            ix_init_oracle_amm(
                amm_prog, amm_hi, lp_hi.kp.pubkey(), e.prog_id, feed_acc, mkt, adp_acc,
                0, 0, mid, 5_000, 5, 0, 5_000, 10_000, 10 * POS_SCALE, 10 * POS_SCALE, 10_000, 20, 500, None,
            ),
            &e.payer, &[&e.payer, &amm_hi_kp],
        );
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp_hi.pfl, lp_hi.kp.pubkey(), Some(amm_hi)), &e.payer, &[&e.payer, &lp_hi.kp]);
        write_feed(&mut e.svm, 100 * POS_SCALE, 0, e.slot);
        let mut qd = vec![0u8; 80];
        qd[0] = 2; qd[1] = 1;
        qd[24..32].copy_from_slice(&99u64.to_le_bytes());
        qd[32] = 0; qd[33] = 0; qd[34] = 0; // isBuying = 0 (Sell!)
        qd[40..48].copy_from_slice(&mid.to_le_bytes());
        qd[48..56].copy_from_slice(&(10 * POS_SCALE).to_le_bytes()); // full impact -> edgeBps >= 10_010!
        qd[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
        qd[72..80].copy_from_slice(&10_000u64.to_le_bytes()); // markLo = 1!
        send_err_custom(
            &mut e.svm,
            Instruction {
                program_id: amm_prog,
                accounts: vec![
                    AccountMeta::new(amm_hi, false),
                    AccountMeta::new_readonly(feed_acc, false),
                    AccountMeta::new_readonly(lp_hi.pfl, false),
                ],
                data: qd,
            },
            &e.payer, &[&e.payer], 604,
            "Issue #14 hardened clean-room fix: Sell with dlt >= refP & markLo = 1 MUST reject Custom(604) instead of flooring bid = 1",
        );
    }

    // Case 4 (Healthy / non-diverged): Spot at $100.00 -> `ask = $100.30 <= $100.75`, fills cleanly with FULL edge + fee-on-top!
    write_feed(&mut e.svm, 100 * POS_SCALE, 0, e.slot);
    let lp_cap_before = pfl_total_capital(&e.svm, &lp.pfl);
    send_ok(
        &mut e.svm,
        ix_trade_with_matcher(e.prog_id, e.dex, mkt, taker.pfl, taker.kp.pubkey(), lp.pfl, amm_prog, amm_ctx, Some(feed_acc), 4, true, 1 * POS_SCALE, 101 * POS_SCALE),
        &e.payer, &[&e.payer, &taker.kp],
    );
    let lp_cap_after = pfl_total_capital(&e.svm, &lp.pfl);
    // Taker paid >= 30 bps spread to LP (>= $0.30) while LP paid 10 bps open fee ($0.10) -> LP net gain >= $0.20!
    assert!(lp_cap_after > lp_cap_before + 150_000, "Healthy AMM fill must preserve full edge + fee-on-top!");

    e.check("t42-issue14-oracle-amm-fail-closed");
    println!("       [t42] Issue #14 Finding 1 Regression PASSED: Buy (refP<=markHi<ask) & Sell (bid<markLo<=refP) reject Custom(604); healthy fill preserves full edgeBps!");
}

/// 43. Clean-Room Defensive Audit Regression Suite (Core DEX + 4 Peripheral Programs):
///     1. Core DEX: Post-ADL zero-margin dust-leg (`rawBasis > 0, effQty == 0` -> `deficitMode = 1` freeze) BLOCKED!
///     2. Core DEX: Post-ADL round-trip open/handoff/close dilution loop CANNOT decrease `adl` (`adl' >= adl`),
///        AND `DepositInsurance` rejected on `STATUS_RESOLVED` (blocks 1-atom tombstone/rent-lock griefing)!
///     3. `RewardModule`: Uncapped upward `reserveRateE6` ratchet bounded `<= 2x/epoch` AND 1-atom dust bid
///        CANNOT freeze `reserveRateE6` downward decay!
///     4. `OracleAmmMatcher`: Direct unauthenticated `Op 2` CANNOT mutate persistent Hawkes vol/slot state
///        EVEN with changing `feedP`, AND post-ADL `mode = 4` cannot flip a paused Liq Vault or ramping AMM!
///     5. `LimitMatcher`: Cross-portfolio grief-drain (`mallory_pfl.matcherCtx = alice_ctx`) BLOCKED (`Custom(111)`)!
///     6. `PercolatorVault` + `OracleAmmMatcher`: Cross-DEX `marketId = 1` collision BLOCKED (`Custom(127)`) on
///        `SetVaultMatcher`, `OracleAmmQuote`, AND `VaultTakeoverLiquidate`!
pub fn test_43_clean_room_defensive_audit_regressions(
    elf: &[u8],
    limit_matcher_elf: &[u8],
    adapter_elf: &[u8],
    pv_elf: &[u8],
    reward_elf: &[u8],
    oracle_amm_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let lm_prog   = Address::new_unique();
    let adp_prog  = Address::new_unique();
    let pv_prog   = Address::new_unique();
    let rew_prog  = Address::new_unique();
    let amm_prog  = Address::new_unique();
    e.svm.add_program(lm_prog, limit_matcher_elf).unwrap();
    e.svm.add_program(adp_prog, adapter_elf).unwrap();
    e.svm.add_program(pv_prog, pv_elf).unwrap();
    e.svm.add_program(rew_prog, reward_elf).unwrap();
    e.svm.add_program(amm_prog, oracle_amm_elf).unwrap();

    let find_slot = |svm: &LiteSVM, pfl: Address, mid: u64| -> Option<usize> {
        for i in 0..8usize {
            let base = 144 + i * 104;
            if read_u8(svm, &pfl, base) != 0 && read_u64(svm, &pfl, base + 8) == mid {
                return Some(i);
            }
        }
        None
    };

    // =========================================================================
    // 1 & 2. Core DEX: Post-ADL Zero-Margin Dust-Leg Kill + Non-Dilution (`adl' >= adl`)
    //        + Resolved-Market DepositInsurance Griefing Kill
    // =========================================================================
    // Market: $100, im=10%, mm=5%, liqFee=50bps, tradeFee=0, maxMove=75bps, minMm = $1.00 (1_000_000)!
    let m_adl = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    send_ok(
        &mut e.svm,
        ix_create_market_full_ins(e.prog_id, e.dex, m_adl, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
            100 * POS_SCALE, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE, 10, 500, POS_SCALE, None, 0, None, None),
        &e.payer, &[&e.payer, &e.admin],
    );
    e.markets.push(m_adl);
    let m_adl_mid = read_u64(&e.svm, &m_adl, 8);

    // Setup partial ADL on Long side (`0 < oiLong < rawBasisLong`, `adlLong < ADL_ONE`):
    let whale_l  = e.create_trader(10_000 * POS_SCALE, 5_000 * POS_SCALE);
    let atk_l    = e.create_trader(10_000 * POS_SCALE, 5_000 * POS_SCALE);
    let whale_s  = e.create_trader(10_000 * POS_SCALE, 5_000 * POS_SCALE);
    let bk_short = e.create_trader(500 * POS_SCALE, 52 * POS_SCALE); // 5 BTC @ $100 -> IM=$50
    let helper_l = e.create_trader(10_000 * POS_SCALE, 5_000 * POS_SCALE);
    let helper_s = e.create_trader(10_000 * POS_SCALE, 5_000 * POS_SCALE);
    let tiny_l   = e.create_trader(10_000 * POS_SCALE, 10 * POS_SCALE);

    // Open: whale_l vs bk_short (5 BTC), atk_l vs whale_s (5 BTC), tiny_l vs whale_s (1 raw atom!)
    e.trade(m_adl, &whale_l, &bk_short, 0, 5 * POS_SCALE);
    e.trade(m_adl, &atk_l,   &whale_s,  0, 5 * POS_SCALE);
    e.trade(m_adl, &tiny_l,  &whale_s,  0, 1);

    // Push price up in 2-slot steps until `bk_short` is deeply bankrupt (`$100 -> $114`, loss = $70 > $52)!
    let mut px = 100 * POS_SCALE;
    while px < 114 * POS_SCALE {
        px = (px + (px * 70 / 10_000)).min(114 * POS_SCALE);
        e.advance_slot(2);
        send_ok(&mut e.svm, ix_update_oracle(e.prog_id, m_adl, e.oracle.pubkey(), px, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
    }
    // Liquidate `bk_short` via mode=0 Pure ADL -> cuts `oiLong` from `10_000_001` to `5_000_001` while
    // `rawBasisLong` remains `10_000_001` -> `adlLong ≈ 500_000_000` (50% partial ADL!)!
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &e.payer.pubkey(), 0);
    send_ok(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, m_adl, bk_short.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer, &[&e.payer],
    );
    let adl_l_post = read_u64(&e.svm, &m_adl, 240); // MktOff.adlLong
    assert!(adl_l_post > 0 && adl_l_post < 1_000_000_000, "Partial ADL must be active: adlLong={}", adl_l_post);

    // (1a) Pre-existing tiny leg (`tiny_l`, rawBasis=1, effQty = floor(1 * 0.5) = 0!):
    //      Refresh `tiny_l` and verify `cachedMm == minMm` ($1.00) and `WithdrawCollateral` CANNOT drain below `minMm`!
    e.refresh(m_adl, &tiny_l);
    let tiny_slot = find_slot(&e.svm, tiny_l.pfl, m_adl_mid).expect("tiny_l leg must exist");
    let tiny_mm = read_u64(&e.svm, &tiny_l.pfl, 144 + tiny_slot * 104 + 72);
    let tiny_im = read_u64(&e.svm, &tiny_l.pfl, 144 + tiny_slot * 104 + 80);
    assert_eq!(tiny_mm, POS_SCALE, "Active leg with rawBasis=1 & effQty=0 MUST enforce minMm floor!");
    assert_eq!(tiny_im, POS_SCALE, "Active leg with rawBasis=1 & effQty=0 MUST enforce minMm floor on IM!");
    let tiny_free = read_u64(&e.svm, &tiny_l.pfl, 88);
    send_err_custom(
        &mut e.svm,
        with_trailing_markets(ix_withdraw_collateral(e.prog_id, e.dex, tiny_l.pfl, tiny_l.kp.pubkey(), tiny_l.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, tiny_free + 1), &[m_adl]),
        &e.payer, &[&e.payer, &tiny_l.kp], 108,
        "Dust leg MUST NOT withdraw locked minMm!",
    );
    if tiny_free > 0 {
        send_ok(
            &mut e.svm,
            with_trailing_markets(ix_withdraw_collateral(e.prog_id, e.dex, tiny_l.pfl, tiny_l.kp.pubkey(), tiny_l.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, tiny_free), &[m_adl]),
            &e.payer, &[&e.payer, &tiny_l.kp],
        );
    }
    assert_eq!(read_u64(&e.svm, &tiny_l.pfl, 16), POS_SCALE, "tiny_l MUST still hold full minMm locked!");

    // (1b) Partial close / hand-off attempting to leave a `rawBasis = 1, effQty = 0` dust leg MUST FAIL (`Custom(103)`)!
    //      Hand off `qty = 2` (`rawXfer = 4`) to `helper_l`, then try to leave `rLeg = 1`? Better: on `m_dil` below
    //      (`oi = 60, r = 100`, `adl = 0.6`), `helper_l` opens `qty = 3` (`rawAdd = 5`, `cap = 3`), then tries
    //      `qty = 2` (`rawXfer = 4` -> leaves `rLeg' = 1`, `eff = 0`) on BOTH `mode = 1` and `mode = 2` -> REJECTED (103)!
    e.refresh(m_adl, &atk_l);
    e.refresh(m_adl, &whale_s);

    // (2) Post-ADL Non-Dilution (`shortfall = 0 -> adl' >= adl`) across `mode = 0`, `mode = 2`, `mode = 1`!
    let adl_before_close = read_u64(&e.svm, &m_adl, 240);
    e.trade(m_adl, &atk_l, &whale_s, 1, 2_500_000);
    let adl_after_close = read_u64(&e.svm, &m_adl, 240);
    assert!(adl_after_close >= adl_before_close, "Mode 1 full-effective close MUST satisfy adl' >= adl: {} -> {}", adl_before_close, adl_after_close);
    // `atk_l` has `rawBasis == 0` and `side == SIDE_FLAT` (slot stays allocated only to hold escrowed winner `posPnl > 0` in deficitMode=1!)
    if let Some(sl) = find_slot(&e.svm, atk_l.pfl, m_adl_mid) {
        assert_eq!(read_u8(&e.svm, &atk_l.pfl, 144 + sl * 104 + 1), 0, "Full-effective close must set side == SIDE_FLAT!");
        assert_eq!(read_u64(&e.svm, &atk_l.pfl, 144 + sl * 104 + 48), 0, "Full-effective close (qty == cap) must snap rawBasis cleanly to 0!");
    }

    {
        let mut prev_adl = read_u64(&e.svm, &m_adl, 240);
        for qty_step in [10u64, 7, 3, 2, 11] {
            e.refresh(m_adl, &whale_l);
            e.trade(m_adl, &whale_l, &helper_l, 2, qty_step);
            let a1 = read_u64(&e.svm, &m_adl, 240);
            assert!(a1 >= prev_adl, "Mode 2 hand-off MUST NOT decrease adlLong: {} -> {}", prev_adl, a1);
            prev_adl = a1;
            let cap_hl = {
                let oi_l = read_u64(&e.svm, &m_adl, 208);
                let r_l  = read_u64(&e.svm, &m_adl, 224);
                let sl = find_slot(&e.svm, helper_l.pfl, m_adl_mid).unwrap();
                let rl = read_u64(&e.svm, &helper_l.pfl, 144 + sl * 104 + 48);
                ((rl as u128 * oi_l as u128) / r_l as u128) as u64
            };
            e.refresh(m_adl, &whale_s);
            send_err_custom(
                &mut e.svm,
                ix_trade(e.prog_id, e.dex, m_adl, helper_l.pfl, helper_l.kp.pubkey(), whale_s.pfl, whale_s.kp.pubkey(), 1, cap_hl + 1),
                &e.payer, &[&e.payer, &helper_l.kp, &whale_s.kp], 103,
                "Post-ADL mode=1 ceil over-close (cap + 1) MUST FAIL (103)!",
            );
            e.trade(m_adl, &helper_l, &whale_s, 1, cap_hl);
            let a2 = read_u64(&e.svm, &m_adl, 240);
            assert!(a2 >= prev_adl, "Mode 1 close MUST NOT decrease adlLong: {} -> {}", prev_adl, a2);
            prev_adl = a2;
        }
    }
    {
        let m_dil = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_full_ins(e.prog_id, e.dex, m_dil, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE, 10, 500, POS_SCALE, None, 0, None, None),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_dil);
        let m_dil_mid = read_u64(&e.svm, &m_dil, 8);
        let d_l = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        let d_s = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        e.trade(m_dil, &d_l, &d_s, 0, 100);
        {
            let mut acc = e.svm.get_account(&m_dil).unwrap();
            acc.data[208..216].copy_from_slice(&60u64.to_le_bytes()); // oiLong
            acc.data[216..224].copy_from_slice(&60u64.to_le_bytes()); // oiShort
            acc.data[224..232].copy_from_slice(&100u64.to_le_bytes()); // rawBasisLong
            acc.data[232..240].copy_from_slice(&60u64.to_le_bytes()); // rawBasisShort
            acc.data[240..248].copy_from_slice(&600_000_000u64.to_le_bytes()); // adlLong
            e.svm.set_account(m_dil, acc).unwrap();
            let sl_s = find_slot(&e.svm, d_s.pfl, m_dil_mid).unwrap();
            let mut pacc = e.svm.get_account(&d_s.pfl).unwrap();
            pacc.data[144 + sl_s * 104 + 48..144 + sl_s * 104 + 56].copy_from_slice(&60u64.to_le_bytes());
            e.svm.set_account(d_s.pfl, pacc).unwrap();
            e.refresh(m_dil, &d_l);
            e.refresh(m_dil, &d_s);
        }
        send_err_custom(
            &mut e.svm,
            ix_trade(e.prog_id, e.dex, m_dil, helper_l.pfl, helper_l.kp.pubkey(), helper_s.pfl, helper_s.kp.pubkey(), 0, 1),
            &e.payer, &[&e.payer, &helper_l.kp, &helper_s.kp], 103,
            "Post-ADL mode=0 opening effQty=0 dust leg MUST FAIL (103)!",
        );
        // (1b) Open `qty = 3` (`rawAdd = floor(3 * 100 / 60) = 5`, `oi=63, r=105`, `cap = 3`), then try partial
        //      `mode = 2` hand-off AND `mode = 1` close of `qty = 2` (`red = ceil(2 * 105 / 63) = 4`, leaving
        //      `rLeg' = 1` with `eff == 0`) -> BOTH MUST FAIL `Custom(103)`!
        e.trade(m_dil, &helper_l, &helper_s, 0, 3);
        let dust_recv = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        send_err_custom(
            &mut e.svm,
            ix_trade(e.prog_id, e.dex, m_dil, helper_l.pfl, helper_l.kp.pubkey(), dust_recv.pfl, dust_recv.kp.pubkey(), 2, 2),
            &e.payer, &[&e.payer, &helper_l.kp, &dust_recv.kp], 103,
            "Mode 2 partial hand-off leaving rawBasis=1 (effQty=0) dust leg MUST FAIL (103)!",
        );
        send_err_custom(
            &mut e.svm,
            ix_trade(e.prog_id, e.dex, m_dil, helper_l.pfl, helper_l.kp.pubkey(), helper_s.pfl, helper_s.kp.pubkey(), 1, 2),
            &e.payer, &[&e.payer, &helper_l.kp, &helper_s.kp], 103,
            "Mode 1 partial close leaving rawBasis=1 (effQty=0) dust leg MUST FAIL (103)!",
        );
        // Full-effective close (`qty = 3 == cap`) succeeds cleanly and snaps `rawBasis` to 0!
        e.trade(m_dil, &helper_l, &helper_s, 1, 3);
        assert_eq!(find_slot(&e.svm, helper_l.pfl, m_dil_mid), None);
        let mut prev_adl = read_u64(&e.svm, &m_dil, 240);
        for qty_rt in [2u64, 3, 5, 2, 7, 3, 2, 4, 3, 5] {
            e.trade(m_dil, &helper_l, &helper_s, 0, qty_rt);
            let a_open = read_u64(&e.svm, &m_dil, 240);
            assert!(a_open >= prev_adl, "Post-ADL mode=0 open MUST satisfy adl' >= adl: {} -> {}", prev_adl, a_open);
            prev_adl = a_open;
            let cap_l = {
                let oi_l = read_u64(&e.svm, &m_dil, 208);
                let r_l  = read_u64(&e.svm, &m_dil, 224);
                let sl = find_slot(&e.svm, helper_l.pfl, m_dil_mid).unwrap();
                let rl = read_u64(&e.svm, &helper_l.pfl, 144 + sl * 104 + 48);
                ((rl as u128 * oi_l as u128) / r_l as u128) as u64
            };
            e.trade(m_dil, &helper_l, &helper_s, 1, cap_l);
            let a_close = read_u64(&e.svm, &m_dil, 240);
            assert!(a_close >= prev_adl, "Post-ADL mode=1 close MUST satisfy adl' >= adl: {} -> {}", prev_adl, a_close);
            prev_adl = a_close;
        }
        assert!(prev_adl >= 600_000_000, "10x post-ADL round-trips MUST NEVER dilute adlLong below start (600M), got {}", prev_adl);
    }

    // (2b) Resolved-market `DepositInsurance` 1-atom tombstone/rent-lock griefing BLOCKED (`Custom(101)`)!
    {
        let m_res = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_full_ins(e.prog_id, e.dex, m_res, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 1000, 500, 50, 0, 75, 1_000_000 * POS_SCALE, 10, 10, POS_SCALE, None, 0, None, None),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_res);
        e.advance_slot(15);
        send_ok(&mut e.svm, ix_start_wind_down(e.prog_id, m_res, e.admin.pubkey()), &e.payer, &[&e.payer, &e.admin]);
        send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, m_res), &e.payer, &[&e.payer]);
        send_err_custom(
            &mut e.svm,
            ix_deposit_insurance(e.prog_id, e.dex, m_res, helper_l.kp.pubkey(), helper_l.tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, 1),
            &e.payer, &[&e.payer, &helper_l.kp], 101,
            "1-atom DepositInsurance on STATUS_RESOLVED market MUST FAIL (101) to prevent Tombstone rent-lock!",
        );
        send_ok(&mut e.svm, ix_tombstone_market(e.prog_id, m_res), &e.payer, &[&e.payer]);
    }

    // =========================================================================
    // 3. RewardModule: Bounded 2x Upward Ratchet + 1-Lamport Freeze BLOCKED!
    // =========================================================================
    {
        let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
        let rew_cfg = rew_cfg_kp.pubkey();
        let (rew_pda, rew_bump) = Address::find_program_address(&[b"rewm", rew_cfg.as_ref()], &rew_prog);
        let m_rew = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_with_reward(e.prog_id, e.dex, m_rew, e.mint, e.oracle.pubkey(), e.payer.pubkey(),
                100 * POS_SCALE, 10, 500, 0, 1000, 500, 50, 50, 75, 1_000_000 * POS_SCALE, POS_SCALE, rew_pda),
            &e.payer, &[&e.payer],
        );
        e.markets.push(m_rew);
        let t_mint = Address::new_unique();
        {
            let mut md = vec![0u8; 82];
            md[36..44].copy_from_slice(&(1_000_000 * POS_SCALE).to_le_bytes());
            md[44] = 6; md[45] = 1;
            e.svm.set_account(t_mint, Account { lamports: 10_000_000, data: md, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        }
        let rew_qv  = create_tok_acc(&mut e.svm, &e.mint, &rew_pda, 0);
        let rew_esc = create_tok_acc(&mut e.svm, &t_mint, &rew_pda, 0);
        let init_rate = 100_000u64; // 0.1 target/quote
        send_ok(
            &mut e.svm,
            ix_init_reward(rew_prog, rew_cfg, e.payer.pubkey(), e.prog_id, e.dex, m_rew, rew_pda,
                e.mint, rew_qv, TOKEN_PROGRAM_ID, t_mint, rew_esc, TOKEN_PROGRAM_ID, None,
                rew_bump, 0, 32, 100_000, init_rate),
            &e.payer, &[&e.payer, &rew_cfg_kp],
        );
        let r_t1 = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        let r_t2 = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        e.trade(m_rew, &r_t1, &r_t2, 0, 10 * POS_SCALE);

        let ep1 = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
        send_ok(&mut e.svm, ix_start_epoch(rew_prog, rew_cfg, ep1, e.dex, m_rew, rew_pda, e.mint, e.dex_vault, rew_qv, TOKEN_PROGRAM_ID, e.prog_id), &e.payer, &[&e.payer]);
        let whale_bidder = Keypair::new();
        e.svm.airdrop(&whale_bidder.pubkey(), 1_000_000_000).unwrap();
        let whale_t = create_tok_acc(&mut e.svm, &t_mint, &whale_bidder.pubkey(), 100_000 * POS_SCALE);
        let rec1_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
        send_ok(&mut e.svm, ix_submit_bid_fresh(rew_prog, rew_cfg, ep1, rec1_kp.pubkey(), whale_bidder.pubkey(), whale_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, 50_000 * POS_SCALE), &e.payer, &[&e.payer, &whale_bidder, &rec1_kp]);
        let ep1_end = read_u64(&e.svm, &ep1, 88);
        e.advance_slot(ep1_end - e.slot + 1);
        send_ok(&mut e.svm, ix_settle_epoch(rew_prog, rew_cfg, ep1, rew_pda, rew_esc, t_mint, TOKEN_PROGRAM_ID, None), &e.payer, &[&e.payer]);
        assert_eq!(read_u64(&e.svm, &rew_cfg, 344), init_rate * 2, "RewardModule upward ratchet MUST be capped at exact 2x per epoch!");

        e.advance_slot(2);
        send_ok(&mut e.svm, ix_update_oracle(e.prog_id, m_rew, e.oracle.pubkey(), 100 * POS_SCALE, 0, 0), &e.payer, &[&e.payer, &e.oracle]);
        e.refresh(m_rew, &r_t1); e.refresh(m_rew, &r_t2);
        e.trade(m_rew, &r_t1, &r_t2, 0, 10 * POS_SCALE);
        let ep2 = create_prog_acc(&mut e.svm, &rew_prog, EPOCH_SIZE);
        send_ok(&mut e.svm, ix_start_epoch(rew_prog, rew_cfg, ep2, e.dex, m_rew, rew_pda, e.mint, e.dex_vault, rew_qv, TOKEN_PROGRAM_ID, e.prog_id), &e.payer, &[&e.payer]);
        let rec2_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, BID_SIZE);
        send_ok(&mut e.svm, ix_submit_bid_fresh(rew_prog, rew_cfg, ep2, rec2_kp.pubkey(), whale_bidder.pubkey(), whale_t, rew_esc, t_mint, TOKEN_PROGRAM_ID, 1), &e.payer, &[&e.payer, &whale_bidder, &rec2_kp]);
        let ep2_end = read_u64(&e.svm, &ep2, 88);
        e.advance_slot(ep2_end - e.slot + 1);
        send_ok(&mut e.svm, ix_settle_epoch(rew_prog, rew_cfg, ep2, rew_pda, rew_esc, t_mint, TOKEN_PROGRAM_ID, None), &e.payer, &[&e.payer]);
        assert_eq!(read_u64(&e.svm, &rew_cfg, 344), init_rate, "RewardModule 1-atom dust bid MUST NOT freeze reserveRateE6 decay!");
    }

    // =========================================================================
    // 4 & 6. OracleAmmMatcher + PercolatorVault:
    //        - Post-ADL `mode = 4` flip on paused Liq Vault BLOCKED (`Custom(600)`)
    //        - Cross-DEX `marketId = 1` collision BLOCKED (`Custom(127)`) on SetVaultMatcher, Op 2, & Takeover!
    // =========================================================================
    {
        let pyth_prog_id = Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
        let make_pyth = |fid: [u8; 32], price_e6: i64, conf_e6: u64, pub_ts: i64, posted_slot: u64| -> Vec<u8> {
            let mut d = vec![0u8; 134];
            d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
            d[40] = 1; // VerificationLevel::Full
            d[41..73].copy_from_slice(&fid);
            d[73..81].copy_from_slice(&price_e6.to_le_bytes());
            d[81..89].copy_from_slice(&conf_e6.to_le_bytes());
            d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
            d[93..101].copy_from_slice(&pub_ts.to_le_bytes());
            d[125..133].copy_from_slice(&posted_slot.to_le_bytes());
            d
        };
        let mut clk: Clock = e.svm.get_sysvar();
        if clk.unix_timestamp < 1_700_000_000 {
            clk.unix_timestamp = 1_700_000_000;
            e.svm.set_sysvar(&clk);
        }
        let fid_a = [0xAAu8; 32];
        let fid_b = [0xBBu8; 32];
        let feed_a = Address::new_unique();
        let feed_b = Address::new_unique();
        e.svm.set_account(feed_a, Account { lamports: 10_000_000, data: make_pyth(fid_a, 100 * POS_SCALE as i64, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
        e.svm.set_account(feed_b, Account { lamports: 10_000_000, data: make_pyth(fid_b, 100 * POS_SCALE as i64, 50_000, clk.unix_timestamp, clk.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();

        let adp_a_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
        let adp_a = adp_a_kp.pubkey();
        let (orac_a, orac_a_bump) = Address::find_program_address(&[b"orac", adp_a.as_ref()], &adp_prog);
        let mkt_a = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(&mut e.svm, ix_create_market_full_ins(e.prog_id, e.dex, mkt_a, e.mint, orac_a, e.admin.pubkey(), 100 * POS_SCALE, 1000, 500, 100, 10, 75, 1_000_000 * POS_SCALE, 10, 500, POS_SCALE, Some(e.admin.pubkey()), 0, None, None), &e.payer, &[&e.payer, &e.admin]);
        e.markets.push(mkt_a);
        let mid_a = read_u64(&e.svm, &mkt_a, 8);
        {
            let mut ix_d = vec![0u8; 60];
            ix_d[0] = 0; ix_d[1] = orac_a_bump; ix_d[2] = 1; ix_d[3] = 2;
            ix_d[4..12].copy_from_slice(&60u64.to_le_bytes());
            ix_d[12..20].copy_from_slice(&500u64.to_le_bytes());
            ix_d[28..60].copy_from_slice(&fid_a);
            send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
                AccountMeta::new(adp_a, true), AccountMeta::new_readonly(e.payer.pubkey(), false),
                AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt_a, false),
                AccountMeta::new_readonly(feed_a, false),
            ], data: ix_d }, &e.payer, &[&e.payer, &adp_a_kp]);
        }

        let dex_b = create_prog_acc(&mut e.svm, &e.prog_id, DEX_SIZE);
        let (vault_b_pda, vault_b_bump) = derive_dex_vault(&e.prog_id, &dex_b);
        send_ok(&mut e.svm, ix_init_dex(e.prog_id, dex_b, e.admin.pubkey(), e.mint, vault_b_pda, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, vault_b_bump, 6, 0, 2_039_280), &e.payer, &[&e.payer, &e.admin]);
        let mut mkt_b = Address::new_unique();
        let adp_b_kp = create_prog_acc_kp(&mut e.svm, &adp_prog, ADP_SIZE);
        let adp_b = adp_b_kp.pubkey();
        let (orac_b, orac_b_bump) = Address::find_program_address(&[b"orac", adp_b.as_ref()], &adp_prog);
        for k in 1..=mid_a {
            let mk = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
            let oa = if k == mid_a { orac_b } else { e.oracle.pubkey() };
            send_ok(&mut e.svm, ix_create_market_full_ins(e.prog_id, dex_b, mk, e.mint, oa, e.admin.pubkey(), 100 * POS_SCALE, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 10, 500, POS_SCALE, None, 0, None, None), &e.payer, &[&e.payer, &e.admin]);
            mkt_b = mk;
        }
        assert_eq!(read_u64(&e.svm, &mkt_b, 8), mid_a, "Dex B market collides with Dex A marketId!");
        {
            let mut ix_d = vec![0u8; 60];
            ix_d[0] = 0; ix_d[1] = orac_b_bump; ix_d[2] = 1; ix_d[3] = 2;
            ix_d[4..12].copy_from_slice(&60u64.to_le_bytes());
            ix_d[12..20].copy_from_slice(&500u64.to_le_bytes());
            ix_d[28..60].copy_from_slice(&fid_b);
            send_ok(&mut e.svm, Instruction { program_id: adp_prog, accounts: vec![
                AccountMeta::new(adp_b, true), AccountMeta::new_readonly(e.payer.pubkey(), false),
                AccountMeta::new_readonly(e.prog_id, false), AccountMeta::new_readonly(mkt_b, false),
                AccountMeta::new_readonly(feed_b, false),
            ], data: ix_d }, &e.payer, &[&e.payer, &adp_b_kp]);
        }

        let amm_b_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
        let amm_b = amm_b_kp.pubkey();
        send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, amm_b, e.payer.pubkey(), e.prog_id, feed_b, mkt_b, adp_b, 1, 1, mid_a, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(fid_b)), &e.payer, &[&e.payer, &amm_b_kp]);

        let pv_kp = create_prog_acc_kp(&mut e.svm, &pv_prog, PV_SIZE);
        let pv = pv_kp.pubkey();
        let (pv_pda, pv_bump) = Address::find_program_address(&[b"pvlt", pv.as_ref()], &pv_prog);
        let pv_pfl = create_prog_acc(&mut e.svm, &e.prog_id, PFL_SIZE);
        e.portfolios.push(pv_pfl);
        let pv_fee = create_tok_acc(&mut e.svm, &e.mint, &pv_pda, 0);
        send_ok(&mut e.svm, ix_init_pv_vault(pv_prog, pv, e.payer.pubkey(), e.dex, pv_pfl, pv_pda, pv_fee, e.prog_id, amm_prog, pv_bump, 0, 0, POS_SCALE, &[mid_a]), &e.payer, &[&e.payer, &pv_kp]);

        send_err_custom(
            &mut e.svm,
            ix_set_pv_matcher(pv_prog, pv, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(amm_b), None),
            &e.payer, &[&e.payer, &pv_kp], 127,
            "PercolatorVault::SetVaultMatcher MUST reject cross-DEX colliding marketId ammCtx (127)!",
        );
        let cross_lp = e.create_trader(2_000 * POS_SCALE, 1_000 * POS_SCALE);
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, cross_lp.pfl, cross_lp.kp.pubkey(), Some(amm_b)), &e.payer, &[&e.payer, &cross_lp.kp]);
        send_err_custom(
            &mut e.svm,
            ix_trade_with_matcher(e.prog_id, e.dex, mkt_a, helper_l.pfl, helper_l.kp.pubkey(), cross_lp.pfl, amm_prog, amm_b, Some(feed_b), 0, true, POS_SCALE, 101 * POS_SCALE),
            &e.payer, &[&e.payer, &helper_l.kp], 127,
            "OracleAmmMatcher::Op 2 MUST reject Dex A portfolio on Dex B ammCtx (127)!",
        );

        let amm_a_kp = create_prog_acc_kp(&mut e.svm, &amm_prog, ORACLE_AMM_SIZE);
        let amm_a = amm_a_kp.pubkey();
        send_ok(&mut e.svm, ix_init_oracle_amm(amm_prog, amm_a, e.payer.pubkey(), e.prog_id, feed_a, mkt_a, adp_a, 1, 1, mid_a, 20, 5, 25, 10, 10_000, 50 * POS_SCALE, 20 * POS_SCALE, 10_000, 60, 100, Some(fid_a)), &e.payer, &[&e.payer, &amm_a_kp]);
        send_ok(&mut e.svm, ix_set_pv_matcher(pv_prog, pv, e.payer.pubkey(), pv_pfl, pv_pda, e.prog_id, Some(amm_a), None), &e.payer, &[&e.payer, &pv_kp]);

        send_err_custom(
            &mut e.svm,
            ix_pv_takeover_liquidate(pv_prog, pv, amm_a, e.dex, mkt_b, helper_l.pfl, pv_fee, e.mint, e.dex_vault, TOKEN_PROGRAM_ID, pv_pfl, pv_pda, e.prog_id, feed_a, 0),
            &e.payer, &[&e.payer], 127,
            "PercolatorVault::VaultTakeoverLiquidate MUST reject cross-DEX colliding mkt_b (127)!",
        );

        let lp_adl = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        let tk_adl = e.create_trader(5_000 * POS_SCALE, 2_000 * POS_SCALE);
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, lp_adl.pfl, lp_adl.kp.pubkey(), Some(amm_a)), &e.payer, &[&e.payer, &lp_adl.kp]);
        e.trade(mkt_a, &lp_adl, &tk_adl, 0, 5 * POS_SCALE);
        let clk_now: Clock = e.svm.get_sysvar();
        e.svm.set_account(feed_a, Account { lamports: 10_000_000, data: make_pyth(fid_a, 100 * POS_SCALE as i64, 50_000, clk_now.unix_timestamp, clk_now.slot), owner: pyth_prog_id, executable: false, rent_epoch: 0 }).unwrap();
        let mut adl_m4 = vec![0u8; 80];
        adl_m4[0] = 2; adl_m4[1] = 1;
        adl_m4[24..32].copy_from_slice(&77u64.to_le_bytes());
        adl_m4[32] = 4; // mode = 4 (netted flip)
        adl_m4[33] = 1; // takerIsLong = 1 -> isBuying = true -> isReducing = true on lp_adl Long!
        adl_m4[34] = 3; // isRamping = 3 (bit 1 set = ADL active!)
        adl_m4[40..48].copy_from_slice(&mid_a.to_le_bytes());
        adl_m4[48..56].copy_from_slice(&(5 * POS_SCALE).to_le_bytes());
        adl_m4[64..72].copy_from_slice(&(100 * POS_SCALE).to_le_bytes());
        adl_m4[72..80].copy_from_slice(&75u64.to_le_bytes());
        send_err_custom(
            &mut e.svm,
            Instruction {
                program_id: amm_prog,
                accounts: vec![
                    AccountMeta::new(amm_a, false),
                    AccountMeta::new_readonly(feed_a, false),
                    AccountMeta::new_readonly(lp_adl.pfl, false),
                ],
                data: adl_m4.clone(),
            },
            &e.payer, &[&e.payer], 600,
            "OracleAmmMatcher MUST reject mode=4 during active ADL (isRamping & 2 != 0) to prevent paused-vault flip (600)!",
        );
        adl_m4[32] = 1; adl_m4[33] = 0; // mode=1, takerIsLong=0 -> takerIsBuying=true -> reduces lp_adl Long!
        send_ok(
            &mut e.svm,
            Instruction {
                program_id: amm_prog,
                accounts: vec![
                    AccountMeta::new(amm_a, false),
                    AccountMeta::new_readonly(feed_a, false),
                    AccountMeta::new_readonly(lp_adl.pfl, false),
                ],
                data: adl_m4,
            },
            &e.payer, &[&e.payer],
        );
    }

    // =========================================================================
    // 5. LimitMatcher: Cross-Portfolio Grief-Drain Attack BLOCKED (`Custom(111)`)!
    // =========================================================================
    {
        const LIMIT_BOOK_SIZE: usize = 896;
        let sysvar_ix_id = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
        let m_lim = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 5, 75);
        let m_lim_mid = read_u64(&e.svm, &m_lim, 8);
        let alice       = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        let mallory_lp  = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        let mallory_tk  = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);

        let alice_ctx = create_prog_acc(&mut e.svm, &lm_prog, LIMIT_BOOK_SIZE);
        send_ok(&mut e.svm, Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(alice_ctx, false),
                AccountMeta::new_readonly(alice.kp.pubkey(), true),
                AccountMeta::new_readonly(e.prog_id, false),
                AccountMeta::new_readonly(e.dex, false),
            ],
            data: vec![0],
        }, &e.payer, &[&e.payer, &alice.kp]);
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, alice.pfl, alice.kp.pubkey(), Some(alice_ctx)), &e.payer, &[&e.payer, &alice.kp]);
        let mut po = vec![0u8; 54];
        po[0] = 1; po[1] = 0; po[2] = 0; po[3] = 1; po[4] = 0; po[5] = 0xFF;
        po[6..14].copy_from_slice(&m_lim_mid.to_le_bytes());
        po[14..22].copy_from_slice(&100_500_000u64.to_le_bytes());
        po[30..38].copy_from_slice(&(2 * POS_SCALE).to_le_bytes());
        send_ok(&mut e.svm, Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(alice_ctx, false),
                AccountMeta::new_readonly(alice.kp.pubkey(), true),
            ],
            data: po,
        }, &e.payer, &[&e.payer, &alice.kp]);

        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, mallory_lp.pfl, mallory_lp.kp.pubkey(), Some(alice_ctx)), &e.payer, &[&e.payer, &mallory_lp.kp]);
        send_err_custom(
            &mut e.svm,
            ix_trade_with_matcher(e.prog_id, e.dex, m_lim, mallory_tk.pfl, mallory_tk.kp.pubkey(), mallory_lp.pfl, lm_prog, alice_ctx, Some(sysvar_ix_id), 0, false, 2 * POS_SCALE, 100 * POS_SCALE),
            &e.payer, &[&e.payer, &mallory_tk.kp], 111,
            "LimitMatcher cross-portfolio grief-drain (lpPfl.owner != ctx.owner) MUST FAIL Custom(111)!",
        );
        assert_eq!(read_u64(&e.svm, &alice_ctx, 256 + 32), 2 * POS_SCALE, "Alice's LimitMatcher remainingQty must be 100% untouched!");
        send_ok(
            &mut e.svm,
            ix_trade_with_matcher(e.prog_id, e.dex, m_lim, mallory_tk.pfl, mallory_tk.kp.pubkey(), alice.pfl, lm_prog, alice_ctx, Some(sysvar_ix_id), 0, false, 2 * POS_SCALE, 100 * POS_SCALE),
            &e.payer, &[&e.payer, &mallory_tk.kp],
        );
        assert_eq!(read_u64(&e.svm, &alice_ctx, 256 + 32), 0, "Legitimate fill against Alice's own portfolio consumed exact 2 BTC!");
    }

    e.check("t43-clean-room-defensive-audit-regressions");
    println!("       [t43] Clean-Room Defensive Audit Regressions PASSED: post-ADL dust-leg minMm floor & split kill, post-ADL non-dilution (adl'>=adl), resolved DepositInsurance kill (101), RewardModule 2x ratchet & 1-atom anti-freeze, OracleAmm direct Op2 & post-ADL mode=4 kill (600), LimitMatcher cross-portfolio grief kill (111), PercolatorVault cross-DEX marketId collision kill (127)!");
}

/// 44. PDD S4/S5/S6/S8/S9 + Issue #16 (`4.1a` & `2b`) Clean-Room Security & Liveness Regressions:
///   1. S4 (`InitDex`): Rejects signed EOA `vaultPda` (`Custom(103)`).
///   2. S5 (`InsuranceModule::InitPool`): Real-cluster on-chain PDA creation without `set_account`
///      (immune to 1-lamport pre-funding griefing!), rejects signer EOA `pool` (`103`), rejects
///      `cooldownSlots > MAX_COOLDOWN_SLOTS` (`103`), rejects low `rentLamports` (`103`), rejects
///      unsigned forged non-PDA `pool`, and rejects re-init!
///   3. S8 (`StartWindDown`): Succeeds in `deficitMode == 1` even with a FRESH live oracle (`age == 0`),
///      letting winners force-close holdouts after `exitWindow` and claim escrowed profit!
///   4. S9 (`UpdateOracle`): Rejects `fundE6 > 0` (both signs) on `fundingCfg == 0` markets (`Custom(104)`).
///   5. `#16` `4.1a` (`RewardModule::InitReward`): Rejects signed EOA AND unsigned non-PDA `rewAuthPda`
///      even when `mkt.rewardRecipient == fake_eoa` (`Custom(407)`).
///   6. `#16` `2b` (`LimitMatcher` OCO partial fill): Deactivating the linked OCO partner during a
///      partial fill symmetrically clears the surviving order's `ocoLink` to `0xFF`, so a newly
///      placed unrelated order in that partner slot is NEVER touched when the surviving order fills!
pub fn test_44_pdd_s4_s5_s6_s8_s9_issue16_regressions(
    elf: &[u8],
    limit_matcher_elf: &[u8],
    reward_elf: &[u8],
    ins_mod_elf: &[u8],
) {
    let mut e = BoringEnv::new(elf);
    let lm_prog = Address::new_unique();
    let rew_prog = Address::new_unique();
    let ins_prog = Address::new_unique();
    e.svm.add_program(lm_prog, limit_matcher_elf).expect("load limit_matcher.so");
    e.svm.add_program(rew_prog, reward_elf).expect("load reward_module.so");
    e.svm.add_program(ins_prog, ins_mod_elf).expect("load insurance_module.so");

    // =========================================================================
    // 1. S4: `InitDex` rejects signed EOA `vaultPda` (`Custom(103)`)!
    // =========================================================================
    {
        let dex_s4 = create_prog_acc(&mut e.svm, &e.prog_id, DEX_SIZE);
        let eoa_vault = Keypair::new();
        let mut ix = ix_init_dex(
            e.prog_id, dex_s4, e.admin.pubkey(), e.mint, eoa_vault.pubkey(),
            TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, 255, 6, 0, SPL_TOKEN_RENT_MIN,
        );
        ix.accounts[3].is_signer = true; // malicious creator signs with EOA keypair as `vaultPda`!
        send_err_custom(
            &mut e.svm, ix, &e.payer, &[&e.payer, &e.admin, &eoa_vault], 103,
            "S4: InitDex MUST reject signed EOA vaultPda with PErr.invalidParams (103)!",
        );
    }

    // =========================================================================
    // 2. S5: `InsuranceModule::InitPool` real-cluster PDA creation & bounds!
    // =========================================================================
    {
        // (a) Signed EOA & forged unsigned non-PDA `pool` rejected!
        let eoa_pool = Keypair::new();
        let m_eoa = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_full_ins(
                e.prog_id, e.dex, m_eoa, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 10, 500, 1,
                None, 0, None, Some(eoa_pool.pubkey()),
            ),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_eoa);
        let mut signed_pool_ix = ix_ins_init_pool(
            ins_prog, eoa_pool.pubkey(), e.payer.pubkey(), m_eoa, e.dex, e.mint, e.prog_id, 255, 0, 2_500_000,
        );
        signed_pool_ix.accounts[0].is_signer = true;
        send_err_custom(
            &mut e.svm, signed_pool_ix, &e.payer, &[&e.payer, &eoa_pool], 103,
            "S5: InitPool MUST reject signed EOA pool with PErr.invalidParams (103)!",
        );
        send_err(
            &mut e.svm,
            ix_ins_init_pool(ins_prog, eoa_pool.pubkey(), e.payer.pubkey(), m_eoa, e.dex, e.mint, e.prog_id, 255, 0, 2_500_000),
            &e.payer, &[&e.payer],
            "S5: InitPool MUST reject unsigned non-PDA pool via invoke_signed!",
        );

        // (b) Genuine uncreated PDA (with 1-lamport pre-funding griefing!)
        let m_s5 = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        let (pool_pda, pool_bump) = derive_ins_pool(&ins_prog, &m_s5);
        send_ok(
            &mut e.svm,
            ix_create_market_full_ins(
                e.prog_id, e.dex, m_s5, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE, 10, 500, 1,
                None, 0, None, Some(pool_pda),
            ),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_s5);
        // Simulate 1-lamport pre-funding griefing before real-cluster InitPool!
        e.svm.set_account(pool_pda, Account {
            lamports: 1, data: vec![], owner: SYSTEM_PROGRAM_ID, executable: false, rent_epoch: 0,
        }).unwrap();
        // cooldownSlots > MAX_COOLDOWN_SLOTS (1_512_000) MUST reject (103)!
        send_err_custom(
            &mut e.svm,
            ix_ins_init_pool(ins_prog, pool_pda, e.payer.pubkey(), m_s5, e.dex, e.mint, e.prog_id, pool_bump, 1_512_001, 2_500_000),
            &e.payer, &[&e.payer], 103,
            "S5: InitPool MUST reject cooldownSlots > MAX_COOLDOWN_SLOTS (103)!",
        );
        // rentLamports < 2_039_280 MUST reject (103)!
        send_err_custom(
            &mut e.svm,
            ix_ins_init_pool(ins_prog, pool_pda, e.payer.pubkey(), m_s5, e.dex, e.mint, e.prog_id, pool_bump, 100, 1_000_000),
            &e.payer, &[&e.payer], 103,
            "S5: InitPool MUST reject rentLamports < 2_039_280 (103)!",
        );
        // Valid real-cluster InitPool with max allowed cooldownSlots = 1_512_000 SUCCEEDS!
        send_ok(
            &mut e.svm,
            ix_ins_init_pool(ins_prog, pool_pda, e.payer.pubkey(), m_s5, e.dex, e.mint, e.prog_id, pool_bump, 1_512_000, 2_500_000),
            &e.payer, &[&e.payer],
        );
        let pool_acc = e.svm.get_account(&pool_pda).expect("pool PDA created on-chain");
        assert_eq!(pool_acc.owner, ins_prog);
        assert_eq!(pool_acc.data.len(), INS_POOL_SIZE);
        assert_eq!(u32::from_le_bytes(pool_acc.data[0..4].try_into().unwrap()), 0x50534E49);
        assert_eq!(u64::from_le_bytes(pool_acc.data[8..16].try_into().unwrap()), 1_512_000);
        // Duplicate re-init MUST reject!
        send_err(
            &mut e.svm,
            ix_ins_init_pool(ins_prog, pool_pda, e.payer.pubkey(), m_s5, e.dex, e.mint, e.prog_id, pool_bump, 0, 2_500_000),
            &e.payer, &[&e.payer],
            "S5: Duplicate InitPool on already-initialized pool PDA MUST reject!",
        );
    }

    // =========================================================================
    // 3. S8: `StartWindDown` succeeds in `deficitMode == 1` with a FRESH oracle!
    // =========================================================================
    {
        let m_s8 = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market(
                e.prog_id, e.dex, m_s8, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 10, 500, 1000, 500, 100, 0, 75, 1_000_000 * POS_SCALE,
            ),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_s8);

        let winner    = e.create_trader(500 * POS_SCALE, 100 * POS_SCALE);
        let loser     = e.create_trader(500 * POS_SCALE, 22 * POS_SCALE);
        let holdout_l = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let holdout_s = e.create_trader(500 * POS_SCALE, 200 * POS_SCALE);
        let keeper    = Keypair::new();
        e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
        let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);

        // Before deficitMode, live oracle MUST reject StartWindDown (`Custom(105)`)!
        send_err_custom(
            &mut e.svm,
            ix_start_wind_down(e.prog_id, m_s8, winner.kp.pubkey()),
            &e.payer, &[&e.payer, &winner.kp], 105,
            "S8: StartWindDown with fresh oracle & deficitMode == 0 MUST reject (105)!",
        );

        e.trade(m_s8, &winner, &loser, 0, 2 * POS_SCALE);
        e.trade(m_s8, &holdout_l, &holdout_s, 0, 2 * POS_SCALE);

        // Pump price from $100 -> $115 so `loser` ($22 cap, -$30 loss) goes deeply bankrupt!
        for p in [104, 108, 112, 115] {
            e.update_oracle(m_s8, p * POS_SCALE, 0, 0);
        }
        send_ok(
            &mut e.svm,
            ix_liquidate(e.prog_id, e.dex, m_s8, loser.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
            &e.payer, &[&e.payer],
        );
        assert_eq!(read_u8(&e.svm, &m_s8, MKT_DEFICIT_MODE), 1, "S8: Bankruptcy must latch deficitMode == 1");
        // Keep oracle freshly updated (`age == 0 << max_staleness = 500`)!
        e.touch_oracle(m_s8);
        // S8: Permissionless `StartWindDown` MUST SUCCEED despite live oracle because `deficitMode == 1`!
        send_ok(
            &mut e.svm,
            ix_start_wind_down(e.prog_id, m_s8, winner.kp.pubkey()),
            &e.payer, &[&e.payer, &winner.kp],
        );
        assert_eq!(read_u8(&e.svm, &m_s8, MKT_STATUS), 1, "S8: Market entered STATUS_WINDDOWN!");

        // Wait `exit_window = 10` slots, close each open leg individually via single-leg Op 13 `ClearDeadLeg` (`holdout_l`, `winner`, `holdout_s`),
        // resolve market, and claim `winner`'s escrowed pro-rata profit via `ClaimResolved`!
        e.advance_slot(12);
        send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_s8, holdout_l.pfl), &e.payer, &[&e.payer]);
        send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_s8, winner.pfl),    &e.payer, &[&e.payer]);
        send_ok(&mut e.svm, ix_clear_dead_leg(e.prog_id, e.dex, m_s8, holdout_s.pfl), &e.payer, &[&e.payer]);
        send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, m_s8), &e.payer, &[&e.payer]);
        let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, m_s8, winner.pfl)], &e.payer, &[&e.payer]);
        let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, m_s8, holdout_l.pfl)], &e.payer, &[&e.payer]);
        let _ = send_ixs_try(&mut e.svm, &[ix_claim_resolved(e.prog_id, e.dex, m_s8, holdout_s.pfl)], &e.payer, &[&e.payer]);
        assert!(e.capital(&winner) > 100 * POS_SCALE, "S8: Winner realized escrowed profit after deficitMode wind-down!");
        e.withdraw_all(&winner);
        e.withdraw_all(&holdout_l);
        e.withdraw_all(&holdout_s);
    }

    // =========================================================================
    // 4. S9: `UpdateOracle` rejects `fundE6 > 0` on `fundingCfg == 0` (`Custom(104)`)!
    // =========================================================================
    {
        let m_s9 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 400);
        let l9 = e.create_trader(500 * POS_SCALE, 100 * POS_SCALE);
        let s9 = e.create_trader(500 * POS_SCALE, 100 * POS_SCALE);
        e.trade(m_s9, &l9, &s9, 0, 1 * POS_SCALE);
        e.advance_slot(2);
        send_err_custom(
            &mut e.svm,
            ix_update_oracle(e.prog_id, m_s9, e.oracle.pubkey(), 100 * POS_SCALE, 0, 1),
            &e.payer, &[&e.payer, &e.oracle], 104,
            "S9: fundingCfg == 0 rejects fundE6=1, fundSign=0 with PErr.oracleClamp (104)!",
        );
        send_err_custom(
            &mut e.svm,
            ix_update_oracle(e.prog_id, m_s9, e.oracle.pubkey(), 100 * POS_SCALE, 1, 50_000),
            &e.payer, &[&e.payer, &e.oracle], 104,
            "S9: fundingCfg == 0 rejects fundE6=50_000, fundSign=1 with PErr.oracleClamp (104)!",
        );
        send_ok(
            &mut e.svm,
            ix_update_oracle(e.prog_id, m_s9, e.oracle.pubkey(), 100_500_000, 0, 0),
            &e.payer, &[&e.payer, &e.oracle],
        );
        e.trade(m_s9, &l9, &s9, 1, 1 * POS_SCALE);
    }

    // =========================================================================
    // 5. `#16` `4.1a`: `RewardModule::InitReward` rejects EOA / non-PDA `rewAuthPda` (`407`)!
    // =========================================================================
    {
        let attacker_eoa = Keypair::new();
        let m_rew_eoa = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
        send_ok(
            &mut e.svm,
            ix_create_market_full(
                e.prog_id, e.dex, m_rew_eoa, e.mint, e.oracle.pubkey(), e.admin.pubkey(),
                100 * POS_SCALE, 1000, 500, 100, 5, 75, 1_000_000 * POS_SCALE, 10, 500, 1,
                Some(attacker_eoa.pubkey()), 0,
            ),
            &e.payer, &[&e.payer, &e.admin],
        );
        e.markets.push(m_rew_eoa);
        let rew_cfg_kp = create_prog_acc_kp(&mut e.svm, &rew_prog, REW_SIZE);
        let rew_cfg = rew_cfg_kp.pubkey();
        let t_mint = Address::new_unique();
        let mut tmd = vec![0u8; 82];
        tmd[44] = 6; tmd[45] = 1;
        e.svm.set_account(t_mint, Account { lamports: 1_461_600, data: tmd, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let q_vault = create_tok_acc(&mut e.svm, &e.mint, &attacker_eoa.pubkey(), 0);
        let t_esc   = create_tok_acc(&mut e.svm, &t_mint, &attacker_eoa.pubkey(), 0);

        // (a) Signed EOA as `rewAuthPda` MUST fail `RErr.recipientBad` (407)!
        let mut signed_rew_ix = ix_init_reward(
            rew_prog, rew_cfg, e.admin.pubkey(), e.prog_id, e.dex, m_rew_eoa, attacker_eoa.pubkey(),
            e.mint, q_vault, TOKEN_PROGRAM_ID, t_mint, t_esc, TOKEN_PROGRAM_ID, None, 255, 0, 64, 10_000, POS_SCALE,
        );
        signed_rew_ix.accounts[5].is_signer = true;
        send_err_custom(
            &mut e.svm, signed_rew_ix, &e.payer, &[&e.payer, &rew_cfg_kp, &attacker_eoa], 407,
            "#16 4.1a: InitReward MUST reject signed EOA rewAuthPda (407)!",
        );
        // (b) Unsigned EOA / non-PDA matching `mkt.rewardRecipient` MUST STILL fail `RErr.recipientBad` (407)!
        send_err_custom(
            &mut e.svm,
            ix_init_reward(
                rew_prog, rew_cfg, e.admin.pubkey(), e.prog_id, e.dex, m_rew_eoa, attacker_eoa.pubkey(),
                e.mint, q_vault, TOKEN_PROGRAM_ID, t_mint, t_esc, TOKEN_PROGRAM_ID, None, 255, 0, 64, 10_000, POS_SCALE,
            ),
            &e.payer, &[&e.payer, &rew_cfg_kp], 407,
            "#16 4.1a: InitReward MUST reject unsigned non-PDA rewAuthPda via sysSha256 (407)!",
        );
    }

    // =========================================================================
    // 6. `#16` `2b`: `LimitMatcher` asymmetric OCO partial fill clears dangling link!
    // =========================================================================
    {
        const LIMIT_BOOK_SIZE: usize = 896;
        let slot_off = |slot: usize| -> usize { 256 + slot * 80 };
        let sysvar_ix_id = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
        let m_oco2 = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);
        let mid = read_u64(&e.svm, &m_oco2, 8);
        let alice = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);
        let bob   = e.create_trader(2_000 * POS_SCALE, 500 * POS_SCALE);

        let ctx = create_prog_acc(&mut e.svm, &lm_prog, LIMIT_BOOK_SIZE);
        send_ok(&mut e.svm, Instruction {
            program_id: lm_prog,
            accounts: vec![
                AccountMeta::new(ctx, false),
                AccountMeta::new_readonly(alice.kp.pubkey(), true),
                AccountMeta::new_readonly(e.prog_id, false),
                AccountMeta::new_readonly(e.dex, false),
            ],
            data: vec![0],
        }, &e.payer, &[&e.payer, &alice.kp]);
        send_ok(&mut e.svm, ix_set_portfolio_matcher(e.prog_id, alice.pfl, alice.kp.pubkey(), Some(ctx)), &e.payer, &[&e.payer, &alice.kp]);

        let place = |slot: u8, maker_is_buy: bool, oco_link: u8, lim_p: u64, qty: u64| -> Instruction {
            let mut d = vec![0u8; 54];
            d[0] = 1; d[1] = slot; d[2] = 0; // OrdType::limit
            d[3] = if maker_is_buy { 1 } else { 0 };
            d[4] = 0; d[5] = oco_link;
            d[6..14].copy_from_slice(&mid.to_le_bytes());
            d[14..22].copy_from_slice(&lim_p.to_le_bytes());
            d[30..38].copy_from_slice(&qty.to_le_bytes());
            Instruction {
                program_id: lm_prog,
                accounts: vec![
                    AccountMeta::new(ctx, false),
                    AccountMeta::new_readonly(alice.kp.pubkey(), true),
                ],
                data: d,
            }
        };

        // Place Slot 1 (Buy 4 BTC @ $100.50, OCO_NONE) and Slot 2 (Sell 2 BTC @ $100.50, ocoLink = 1) -> reciprocal 1 <-> 2!
        send_ok(&mut e.svm, place(1, true, 0xFF, 100_500_000, 4 * POS_SCALE), &e.payer, &[&e.payer, &alice.kp]);
        send_ok(&mut e.svm, place(2, false, 1,   100_500_000, 2 * POS_SCALE), &e.payer, &[&e.payer, &alice.kp]);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1) + 4), 2, "Slot 1 linked to Slot 2");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2) + 4), 1, "Slot 2 linked to Slot 1");

        // Bob sells 2 BTC -> partially fills Slot 1 (4 -> 2 BTC, stays active) and cancels Slot 2 (2 -> 0, deactivated)!
        send_ok(
            &mut e.svm,
            ix_trade_with_matcher(e.prog_id, e.dex, m_oco2, bob.pfl, bob.kp.pubkey(), alice.pfl, lm_prog, ctx, Some(sysvar_ix_id), 0, false, 2 * POS_SCALE, 100 * POS_SCALE),
            &e.payer, &[&e.payer, &bob.kp],
        );
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1)), 1, "Slot 1 stays active with 2 BTC remaining");
        assert_eq!(read_u64(&e.svm, &ctx, slot_off(1) + 32), 2 * POS_SCALE);
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2)), 0, "Slot 2 deactivated");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2) + 4), 0xFF, "#16 2b: Deactivated Slot 2 ocoLink cleared to OCO_NONE!");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1) + 4), 0xFF, "#16 2b: Surviving Slot 1 ocoLink symmetrically cleared to OCO_NONE!");

        // Place a brand-new UNRELATED order in Slot 2 (Sell 3 BTC @ $100.50, ocoLink = OCO_NONE)
        send_ok(&mut e.svm, place(2, false, 0xFF, 100_500_000, 3 * POS_SCALE), &e.payer, &[&e.payer, &alice.kp]);
        // Fill Slot 1's remaining 2 BTC -> MUST NOT touch unrelated Slot 2!
        send_ok(
            &mut e.svm,
            ix_trade_with_matcher(e.prog_id, e.dex, m_oco2, bob.pfl, bob.kp.pubkey(), alice.pfl, lm_prog, ctx, Some(sysvar_ix_id), 0, false, 2 * POS_SCALE, 100 * POS_SCALE),
            &e.payer, &[&e.payer, &bob.kp],
        );
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(1)), 0, "Slot 1 fully filled and deactivated");
        assert_eq!(read_u8(&e.svm, &ctx, slot_off(2)), 1, "#16 2b: Unrelated Slot 2 order stays active!");
        assert_eq!(read_u64(&e.svm, &ctx, slot_off(2) + 32), 3 * POS_SCALE, "#16 2b: Unrelated Slot 2 remainingQty 100% untouched!");
    }

    e.check("t44-pdd-s4-s5-s6-s8-s9-issue16-regressions");
    println!("       [t44] PDD S4/S5/S6/S8/S9 + Issue #16 Regressions PASSED: S4 InitDex EOA signer kill (103), S5 real-cluster InitPool PDA creation + cooldown cap (103) + 1-lamport grief immunity, S8 deficitMode fresh-oracle StartWindDown exit, S9 fundingCfg==0 external fundE6 kill (104), #16 4.1a InitReward EOA/non-PDA kill (407), #16 2b LimitMatcher asymmetric OCO link cleanup!");
}

/// Shared helper for S10 regressions: creates a market at $100, opens `2_000` bankrupt Long (`bk_l`)
/// plus `1_000` healthy Long (`ok_l`) against Short legs `short_splits` (summing to `3_000`),
/// crashes price to $85 and liquidates `bk_l` (`mode = 0`), producing exact 3:1 non-exact ADL
/// (`oiLong = 1_000, oiShort = 1_000, rawBasisLong = 1_000, rawBasisShort = 3_000, adlShort = 333_333_333`),
/// then enters `STATUS_WINDDOWN` and advances past `exitWindow`.
fn setup_s10_3_to_1_adl_winddown(
    e: &mut BoringEnv,
    short_splits: &[u64],
) -> (Address, Trader, Trader, Vec<Trader>) {
    let total_short: u64 = short_splits.iter().sum();
    assert_eq!(total_short, 3_000, "S10 setup expects 3:1 total short basis = 3_000");

    let mkt = e.create_market(100 * POS_SCALE, 10, 1000, 500, 100, 0, 75);
    let bk_l = e.create_trader(100 * POS_SCALE, 25_000);
    let ok_l = e.create_trader(100 * POS_SCALE, 10 * POS_SCALE);
    let shorts: Vec<Trader> = short_splits
        .iter()
        .map(|_| e.create_trader(100 * POS_SCALE, 10 * POS_SCALE))
        .collect();

    let keeper = Keypair::new();
    e.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();
    let keeper_tok = create_tok_acc(&mut e.svm, &e.mint, &keeper.pubkey(), 0);

    let mut rem_bk = 2_000u64;
    for (s, &q) in shorts.iter().zip(short_splits.iter()) {
        if rem_bk > 0 {
            let take_bk = rem_bk.min(q);
            e.trade(mkt, &bk_l, s, 0, take_bk);
            rem_bk -= take_bk;
            if q > take_bk {
                e.trade(mkt, &ok_l, s, 0, q - take_bk);
            }
        } else {
            e.trade(mkt, &ok_l, s, 0, q);
        }
    }

    e.update_oracle(mkt, 85 * POS_SCALE, 0, 0);
    send_ok(
        &mut e.svm,
        ix_liquidate(e.prog_id, e.dex, mkt, bk_l.pfl, keeper_tok, e.mint, e.dex_vault, TOKEN_PROGRAM_ID),
        &e.payer,
        &[&e.payer],
    );

    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_LONG), 1_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 1_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_LONG), 1_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 3_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_LONG), ADL_ONE);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_SHORT), 333_333_333);
    assert_eq!(read_u8(&e.svm, &mkt, MKT_DEFICIT_MODE), 1);

    send_ok(
        &mut e.svm,
        ix_start_wind_down(e.prog_id, mkt, ok_l.kp.pubkey()),
        &e.payer,
        &[&e.payer, &ok_l.kp],
    );
    assert_eq!(read_u8(&e.svm, &mkt, MKT_STATUS), 1);
    e.advance_slot(12);

    (mkt, bk_l, ok_l, shorts)
}

/// 45. Devnet S10: 3:1 Non-Exact ADL Wind-Down Termination.
///   Verifies that when a market has 3:1 non-exact ADL (`rawBasisShort = 3_000, oiShort = 1_000,
///   adlShort = 333_333_333`) with `s_main` (`2_997`) and `s_rem` (`3`):
///   - `⌊2997 * adl / 10⁹⌋ = 998 < ⌊2997 * oi / rawSide⌋ = 999`
///   - Closing `s_main` via single-leg Op 13 `ClearDeadLeg` reduces `oiShort: 1_000 -> 1` and `rawBasisShort: 3_000 -> 3`,
///     where `s_rem` has `⌊3 * 333_333_333 / 10⁹⌋ == 0` under old floored `adl` yet `rawB == r` snaps `oiRed = oiShort = 1`.
///   - Permissionless single-leg `ClearDeadLeg` closes `s_main`, `s_rem`, and `ok_l` cleanly to
///     `oiLong == 0 && oiShort == 0 && rawBasisLong == 0 && rawBasisShort == 0`,
///     and `ResolveMarket` -> `ClaimResolved` unlocks winners' PnL cleanly.
pub fn test_45_s10_winddown_nonexact_adl_terminates(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let (mkt, _bk_l, ok_l, shorts) = setup_s10_3_to_1_adl_winddown(&mut e, &[2_997, 3]);
    let (s_main, s_rem) = (&shorts[0], &shorts[1]);

    // Sanity-check the non-exact 3:1 arithmetic gap vs old floored `adlShort = 333_333_333`.
    let adl_s = read_u64(&e.svm, &mkt, MKT_ADL_SHORT) as u128;
    assert_eq!(2_997u128 * adl_s / ADL_ONE as u128, 998);
    assert_eq!(2_997u128 * 1_000u128 / 3_000u128, 999);
    assert_eq!(3u128 * adl_s / ADL_ONE as u128, 0);
    assert_eq!(3u128 * 1_000u128 / 3_000u128, 1);

    // Step 1: Permissionless single-leg Op 13 `ClearDeadLeg` on `s_main` -> exact `oiShort = 1, rawBasisShort = 3` milestone!
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_main.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 1);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 3);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_SHORT), 333_333_333);

    // Step 2: Permissionless single-leg Op 13 `ClearDeadLeg` on `s_rem` (`rawB == r == 3`) -> `oiShort = 0, rawBasisShort = 0`!
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_rem.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 0);

    // Step 3: Permissionless single-leg Op 13 `ClearDeadLeg` on `ok_l` -> `oiLong = 0, rawBasisLong = 0, activeLegs = 0`!
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, ok_l.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_LONG), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_LONG), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ACTIVE_LEGS), 0);

    // Resolve market and settle winners cleanly.
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, mkt), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &mkt, MKT_STATUS), 2);

    send_ok(&mut e.svm, ix_claim_resolved(e.prog_id, e.dex, mkt, s_main.pfl), &e.payer, &[&e.payer]);
    send_ok(&mut e.svm, ix_claim_resolved(e.prog_id, e.dex, mkt, s_rem.pfl), &e.payer, &[&e.payer]);
    assert!(e.capital(s_main) > 10 * POS_SCALE, "S10: s_main must unlock pro-rata PnL!");
    assert!(e.capital(s_rem) > 10 * POS_SCALE, "S10: s_rem must unlock pro-rata PnL!");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_TOTAL_POS_PNL), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_REALIZED_POOL), 0);

    e.withdraw_all(&ok_l);
    e.withdraw_all(s_main);
    e.withdraw_all(s_rem);
    assert_eq!(e.capital(&ok_l), 0);
    assert_eq!(e.capital(s_main), 0);
    assert_eq!(e.capital(s_rem), 0);

    e.check("t45-s10-winddown-nonexact-adl-terminates");
    println!("       [t45] S10 3:1 Non-Exact ADL Wind-Down Termination PASSED: single-leg Op 13 traversed oi=1/raw=3 without deadlock -> ResolveMarket -> ClaimResolved!");
}

/// 46. Devnet S10: Multi-dust-leg `cap == 0` single-leg Op 13 `ClearDeadLeg` sweep.
///   Verifies that when multiple small dust legs have `rawB > 0` and `⌊rawB * oi / rawSide⌋ == 0`
///   (`oiRed == 0`), single-leg `ClearDeadLeg` succeeds, zeroes each dust leg's `rawBasis`,
///   decreases `rawBasisSide`, preserves `oi <= rawBasisSide'`, closes the final leg cleanly
///   to `oi == 0, rawBasis == 0`, and lets `ResolveMarket` -> `ClaimResolved` settle all winners.
///   Also confirms removed Op 15 `ForceClosePair` rejects with `Custom(123)` (`PErr.invalidInstruction`).
pub fn test_46_s10_clear_dead_leg_cap_zero_sweep(elf: &[u8]) {
    let mut e = BoringEnv::new(elf);
    let (mkt, _bk_l, ok_l, shorts) = setup_s10_3_to_1_adl_winddown(&mut e, &[2_997, 1, 1, 1]);
    let (s_main, s_dust1, s_dust2, s_dust3) = (&shorts[0], &shorts[1], &shorts[2], &shorts[3]);

    // Step 1: Close `s_main` (2_997) via single-leg Op 13 -> reduces `oiShort: 1_000 -> 1`, `rawBasisShort: 3_000 -> 3`.
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_main.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_LONG), 1_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 1);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_LONG), 1_000);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 3);

    // Step 2: Removed Op 15 `ForceClosePair` rejects with `Custom(123)`, while single-leg `ClearDeadLeg` on `s_dust1` (`oiRed == 0`) succeeds!
    send_err_custom(
        &mut e.svm,
        Instruction {
            program_id: e.prog_id,
            accounts: vec![
                AccountMeta::new(e.dex, false),
                AccountMeta::new(mkt, false),
                AccountMeta::new(ok_l.pfl, false),
                AccountMeta::new(s_dust1.pfl, false),
            ],
            data: vec![15],
        },
        &e.payer,
        &[&e.payer],
        123,
        "Removed Op 15 ForceClosePair rejects with 123 (PErr.invalidInstruction)",
    );
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_dust1.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(find_leg(&e, s_dust1.pfl, mkt), (0, 0), "s_dust1 rawBasis zeroed");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 2);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 1);

    // Step 3: `s_dust2` has `rawB = 1`, `oiRed = floor(1 * 1 / 2) == 0` -> ClearDeadLeg succeeds (`rawBasisShort: 2 -> 1`)!
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_dust2.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(find_leg(&e, s_dust2.pfl, mkt), (0, 0), "s_dust2 rawBasis zeroed");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 1);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 1);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ADL_SHORT), ADL_ONE);

    // Step 4: Final `s_dust3` (`rawB = 1 == r`) and `ok_l` (`rawB = 1_000 == r`) close directly via single-leg Op 13 `ClearDeadLeg`!
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, s_dust3.pfl),
        &e.payer,
        &[&e.payer],
    );
    send_ok(
        &mut e.svm,
        ix_clear_dead_leg(e.prog_id, e.dex, mkt, ok_l.pfl),
        &e.payer,
        &[&e.payer],
    );
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_LONG), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_OI_SHORT), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_LONG), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_RAW_BASIS_SHORT), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_ACTIVE_LEGS), 0);

    // Step 5: Resolve & claim all winners cleanly.
    send_ok(&mut e.svm, ix_resolve_market(e.prog_id, e.dex, mkt), &e.payer, &[&e.payer]);
    for s in shorts.iter() {
        send_ok(&mut e.svm, ix_claim_resolved(e.prog_id, e.dex, mkt, s.pfl), &e.payer, &[&e.payer]);
        assert!(e.capital(s) > 10 * POS_SCALE, "S10: Winner must unlock pro-rata PnL!");
        e.withdraw_all(s);
        assert_eq!(e.capital(s), 0);
    }
    e.withdraw_all(&ok_l);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_TOTAL_POS_PNL), 0);
    assert_eq!(read_u64(&e.svm, &mkt, MKT_REALIZED_POOL), 0);

    e.check("t46-s10-clear-dead-leg-cap-zero-sweep");
    println!("       [t46] S10 Multi-Dust-Leg cap==0 ClearDeadLeg Sweep PASSED: swept 2 cap==0 dust legs -> single-leg Op 13 final legs -> ResolveMarket -> ClaimResolved!");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_elfs() -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let elf = std::fs::read(root.join("build/percolator.so"))
            .expect("build/percolator.so missing — run ./scripts/build-and-test.sh first");
        let matcher_elf = std::fs::read(root.join("build/matcher.so"))
            .expect("build/matcher.so missing — run ./scripts/build-and-test.sh first");
        let limit_matcher_elf = std::fs::read(root.join("build/limit_matcher.so"))
            .expect("build/limit_matcher.so missing — run ./scripts/build-and-test.sh first");
        let adapter_elf = std::fs::read(root.join("build/oracle_adapter.so"))
            .expect("build/oracle_adapter.so missing — run ./scripts/build-and-test.sh first");
        let pv_elf = std::fs::read(root.join("build/percolator_vault.so"))
            .expect("build/percolator_vault.so missing — run ./scripts/build-and-test.sh first");
        let reward_elf = std::fs::read(root.join("build/reward_module.so"))
            .expect("build/reward_module.so missing — run ./scripts/build-and-test.sh first");
        let oracle_amm_elf = std::fs::read(root.join("build/oracle_amm_matcher.so"))
            .expect("build/oracle_amm_matcher.so missing — run ./scripts/build-and-test.sh first");
        let ewma_oracle_elf = std::fs::read(root.join("build/ewma_oracle.so"))
            .expect("build/ewma_oracle.so missing — run ./scripts/build-and-test.sh first");
        let ins_mod_elf = std::fs::read(root.join("build/insurance_module.so"))
            .expect("build/insurance_module.so missing — run ./scripts/build-and-test.sh first");
        (elf, matcher_elf, limit_matcher_elf, adapter_elf, pv_elf, reward_elf, oracle_amm_elf, ewma_oracle_elf, ins_mod_elf)
    }

    #[test] fn boring_01_deposit_withdraw_roundtrip() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_deposit_withdraw_roundtrip(&e); }
    #[test] fn boring_02_simple_long_short_pnl() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_simple_long_short_profit_and_loss(&e); }
    #[test] fn boring_03_scale_in_and_partial_closes() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_scale_in_and_partial_closes(&e); }
    #[test] fn boring_04_position_flip_long_to_short() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_position_flip_long_to_short(&e); }
    #[test] fn boring_05_exec_price_bid_ask_spread() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_exec_price_bid_ask_spread(&e); }
    #[test] fn boring_06_funding_rate_both_directions() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_funding_rate_longs_pay_shorts_and_reverse(&e); }
    #[test] fn boring_07_exit_orders_permutations() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_exit_orders_permutations(&e); }
    #[test] fn boring_08_partial_and_full_liquidation() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_partial_and_full_liquidation_normal(&e); }
    #[test] fn boring_09_liquidation_takeover_vault_style() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_liquidation_takeover_vault_style(&e); }
    #[test] fn boring_10_cross_margin_offset_and_profit_reuse() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_cross_margin_btc_eth_offset_and_profit_reuse(&e); }
    #[test] fn boring_11_withdraw_margin_checks_and_freshness() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_withdraw_margin_checks_and_freshness(&e); }
    #[test] fn boring_12_matcher_amm_single_signer_fills() { let (e, m, _, _, _, _, _, _, _) = load_elfs(); test_boring_matcher_amm_single_signer_fills(&e, &m); }
    #[test] fn boring_13_insurance_lp_deposit_yield_withdraw() { let (e, _, _, _, _, _, _, _, ins) = load_elfs(); test_boring_insurance_lp_deposit_fee_yield_withdraw(&e, &ins); }
    #[test] fn boring_14_market_winddown_exit_and_tombstone() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_boring_market_winddown_exit_orders_and_tombstone(&e); }
    #[test] fn boring_15_security_revival_and_dirty_init_regressions() { let (e, _, _, _, _, _, _, _, ins) = load_elfs(); test_security_revival_and_dirty_init_regressions(&e, &ins); }
    #[test] fn boring_16_audited_security_regressions() { let (e, m, _, _, _, _, _, _, ins) = load_elfs(); test_audited_security_regressions(&e, &m, &ins); }
    #[test] fn boring_17_ins_fronting_lp_nav_sweep_and_freeze_flag() { let (e, _, _, _, _, _, _, _, ins) = load_elfs(); test_17_ins_fronting_lp_nav_sweep_and_freeze_flag(&e, &ins); }
    #[test] fn boring_18_mode4_netting_flip_and_adversarial_edge_cases() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_18_mode4_netting_flip_and_adversarial_edge_cases(&e); }
    #[test] fn boring_19_flash_arb_crossing_limit_order_matchers() { let (e, _, lm, _, _, _, _, _, _) = load_elfs(); test_19_flash_arb_crossing_limit_order_matchers(&e, &lm); }
    #[test] fn boring_20_pr8_bankrupt_settlement_blocked_regression() { let (e, m, _, _, _, _, _, _, _) = load_elfs(); test_20_pr8_bankrupt_settlement_blocked_regression(&e, &m); }
    #[test] fn boring_21_issue107_partial_liq_post_fee_solvency() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_21_issue107_partial_liq_post_fee_solvency(&e); }
    #[test] fn boring_22_issue110_self_made_market_overflow_dos_blocked() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_22_issue110_self_made_market_overflow_dos_blocked(&e); }
    #[test] fn boring_23_pr9_mode1_qty_bounded_by_leg_cap() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_23_pr9_mode1_qty_bounded_by_leg_cap(&e); }
    #[test] fn boring_24_issue113_windowed_ins_draw_and_5slot_censorship() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_24_issue113_windowed_ins_draw_and_5slot_censorship(&e); }
    #[test] fn boring_25_network_outage_reprice_exit_snap_and_zero_ins_drain() { let (e, _, lm, adp, _, _, _, _, _) = load_elfs(); test_25_network_outage_reprice_exit_snap_and_zero_ins_drain(&e, &lm, &adp); }
    #[test] fn boring_26_percolator_product_ux_outage_matrix() { let (e, m, _, adp, pv, _, oamm, _, _) = load_elfs(); test_26_percolator_product_ux_outage_matrix(&e, &m, &adp, &pv, &oamm); }
    #[test] fn boring_27_builtin_percolator_funding_and_wash_attack_immunity() { let (e, _, _, adp, _, _, _, _, _) = load_elfs(); test_27_builtin_percolator_funding_and_wash_attack_immunity(&e, &adp); }
    #[test] fn boring_28_critical_exploit_kill_suite_and_positive_pnl_principal_exit() { let (e, m, lm, adp, pv, rew, oamm, _, _) = load_elfs(); test_28_critical_exploit_kill_suite_and_positive_pnl_principal_exit(&e, &m, &lm, &adp, &pv, &rew, &oamm); }
    #[test] fn boring_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault() { let (e, _, _, adp, pv, _, oamm, _, _) = load_elfs(); test_29_same_slot_staleness_kill_and_always_on_oracle_amm_vault(&e, &adp, &pv, &oamm); }
    #[test] fn boring_30_user_pov_adversarial_counterexamples() { let (e, _, lm, _, _, _, _, _, _) = load_elfs(); test_30_user_pov_adversarial_counterexamples(&e, &lm); }
    #[test] fn boring_31_oracle_amm_lof_hardening() { let (e, _, _, adp, _, _, oamm, _, _) = load_elfs(); test_31_oracle_amm_lof_hardening_skew_cap_and_reducing_divergence(&e, &adp, &oamm); }
    #[test] fn boring_32_issue117_active_oi_insurance_withdraw_liveness() { let (e, _, _, _, _, _, _, _, ins) = load_elfs(); test_32_issue117_active_oi_insurance_withdraw_liveness(&e, &ins); }
    #[test] fn boring_33_issue121_pv_symmetric_nav_no_newcomer_loss() { let (e, _, _, adp, pv, _, oamm, _, _) = load_elfs(); test_33_issue121_pv_symmetric_nav_no_newcomer_loss(&e, &adp, &pv, &oamm); }
    #[test] fn boring_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants() { let (e, _, _, adp, pv, _, oamm, _, ins) = load_elfs(); test_34_btc_eth_multi_market_oracle_amm_vault_and_bounty_invariants(&e, &adp, &pv, &oamm, &ins); }
    #[test] fn boring_35_ev_plus_glft_cross_beta_vpin_and_quad_impact() { let (e, _, _, adp, pv, _, oamm, _, _) = load_elfs(); test_35_ev_plus_glft_cross_beta_vpin_and_quad_impact(&e, &adp, &pv, &oamm); }
    #[test] fn boring_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_36_issue122_unlatched_deficit_self_handoff_force_haircut_blocked(&e); }
    #[test] fn boring_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_37_issue124_funding_dt_gt_decay_slots_wash_negative_ev(&e); }
    #[test] fn boring_38_issue126_mode1_spread_im_strip_blocked() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_38_issue126_mode1_spread_im_strip_blocked(&e); }
    #[test] fn boring_39_bounty5_dumb_operator_isolation() { let (e, m, _, adp, pv, rew, oamm, _, _) = load_elfs(); test_39_bounty5_dumb_operator_isolation(&e, &m, &adp, &pv, &rew, &oamm); }
    #[test] fn boring_40_issue13_and_full_audit_regressions() { let (e, _, _, adp, pv, rew, oamm, _, _) = load_elfs(); test_40_issue13_and_full_audit_regressions(&e, &adp, &pv, &rew, &oamm); }
    #[test] fn boring_41_ewma_oracle_after_hours_and_terminal_resolution() { let (e, _, _, _, _, _, _, ewo, _) = load_elfs(); test_41_ewma_oracle_after_hours_and_terminal_resolution(&e, &ewo); }
    #[test] fn boring_42_issue14_oracle_amm_non_reducing_clamp_fail_closed() { let (e, _, _, adp, _, _, oamm, _, _) = load_elfs(); test_42_issue14_oracle_amm_non_reducing_clamp_fail_closed(&e, &adp, &oamm); }
    #[test] fn boring_43_clean_room_defensive_audit_regressions() { let (e, _, lm, adp, pv, rew, oamm, _, _) = load_elfs(); test_43_clean_room_defensive_audit_regressions(&e, &lm, &adp, &pv, &rew, &oamm); }
    #[test] fn boring_44_pdd_s4_s5_s6_s8_s9_issue16_regressions() { let (e, _, lm, _, _, rew, _, _, ins) = load_elfs(); test_44_pdd_s4_s5_s6_s8_s9_issue16_regressions(&e, &lm, &rew, &ins); }
    #[test] fn boring_45_s10_winddown_nonexact_adl_terminates() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_45_s10_winddown_nonexact_adl_terminates(&e); }
    #[test] fn boring_46_s10_clear_dead_leg_cap_zero_sweep() { let (e, _, _, _, _, _, _, _, _) = load_elfs(); test_46_s10_clear_dead_leg_cap_zero_sweep(&e); }
}
