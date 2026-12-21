//! L5: Activate on a launched class-0 market (Toly OracleAdapter priced by a mock Pyth push PDA). Needed only to make the market
//! `verified` (listing label); trades on an unactivated launched market already work (L1 / L2 in `addon_launcher_core.rs`).
//!
//! Flow, as `e2e/launcher-e2e.ts` rows A*: protocolOwner registers the feed in the cfg's FeedRegistry, the creator-side steps
//! (adapter InitAdapter with the canonical terms, IM InitPool for the buffer) follow the LaunchMarket, then crank + Activate in one tx.
//! BindVault with a real PercolatorVault (seed deposit, receipts) is NOT driven here (see the report).
use scenario_harness::addons::feedrelay::derive_push_feed;
use scenario_harness::addons::launcher::*;
use scenario_harness::core::*;
use scenario_harness::scenario::{run, Expect};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const NEEDS: &[&str] = &["core_percolator", "launcher", "core_insurance_module", "core_oracle_adapter", "core_percolator_vault"];
const FEED_ID: [u8; 32] = [0xb7; 32];

#[test]
fn l5_activate() {
    run("addon-launcher-l5-activate", file!(), Expect::Pass, NEEDS, |sc| {
        let st = LauncherStack::deploy(&mut sc.w, InitParams::default());
        let creator = Keypair::new();
        let p = LaunchParams::default();
        let l = st.launch(&mut sc.w, &creator, &p);
        let m = l.market;
        let (feed, fbump) = derive_push_feed(&st.push_prog, 0, &FEED_ID);
        post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100 * POS_SCALE);
        let po = st.protocol_owner.insecure_clone();

        // registry: only protocolOwner registers; the Pyth leg must be the push PDA of the pinned program
        let stranger = Keypair::new();
        sc.w.fund_sol(&stranger.pubkey(), 1_000_000_000);
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, stranger.pubkey(), feed, FEED_PYTH_V2, 0, fbump);
        let r = sc.w.send_as(&[ix], &[&stranger]);
        sc.expect_err("FR1: a stranger registers a feed (notAuthorized 919)", r, Some(lerr::NOT_AUTHORIZED));
        let rogue = Keypair::new().pubkey();
        post_feed(&mut sc.w, &st.pyth_owner, &rogue, &FEED_ID, 100 * POS_SCALE);
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, po.pubkey(), rogue, FEED_PYTH_V2, 0, 255);
        let r = sc.w.send_as(&[ix], &[&po]);
        sc.expect_err("FR2: a receiver-owned keypair account is not the push PDA (notPushFeed 1099)", r, Some(lerr::NOT_PUSH_FEED));
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, po.pubkey(), feed, FEED_PYTH_V2, 0, fbump);
        let r = sc.w.send_as(&[ix], &[&po]);
        sc.expect_ok("FR3: protocolOwner registers the push-PDA feed", r);
        let ix = ix_register_feed(st.lp, st.cfg, st.registry, po.pubkey(), feed, FEED_PYTH_V2, 0, fbump);
        let r = sc.w.send_as(&[ix], &[&po]);
        sc.expect_err("FR4: the same feed twice (badRegistry 1096)", r, Some(lerr::BAD_REGISTRY));

        // the adapter cfg (Toly InitAdapter, canonical terms: 60 s age, 50 bps conf, pinned feed id) for THIS market
        let adp = l.oracle_cfg.insecure_clone();
        sc.w.alloc_at(adp.pubkey(), &st.oa, 312);
        let payer = sc.w.payer.pubkey();
        let ix = ix_adapter_init(st.oa, adp.pubkey(), payer, sc.w.core, m, feed, FEED_PYTH_V2, 60, 50, &FEED_ID);
        let r = sc.w.send_as(&[ix], &[&adp]);
        sc.expect_ok("InitAdapter for the launched market", r);

        let act = |_sc: &scenario_harness::scenario::Scenario, adapter: Address, pool: Address| ix_activate(st.lp, st.cfg, l.rec(), m, adapter, pool, st.registry, &[(feed, 0)]);
        // before the IM buffer pool exists
        sc.w.warp(2);
        post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100 * POS_SCALE);
        let crank = ix_adapter_crank(st.oa, adp.pubkey(), m, feed, sc.w.core);
        let ix = act(sc, adp.pubkey(), l.buf_pool);
        let r = sc.w.send_as(&[crank.clone(), ix], &[]);
        sc.expect_err("A0: Activate before the IM buffer pool exists (badBufferAuth 911)", r, Some(lerr::BAD_BUFFER_AUTH));
        let ix = ix_ins_init_pool(st.im, payer, m, sc.w.dex, sc.w.mint, sc.w.core, 0, 300);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_ok("IM InitPool (buffer kind, cooldown 0, delay 300) for the launched market", r);
        sc.expect_eq("buffer pool is owned by the InsuranceModule", sc.w.svm.get_account(&l.buf_pool).map(|a| a.owner), Some(st.im));
        // an adapter cfg that is not the launch's
        let other = Keypair::new();
        sc.w.alloc_at(other.pubkey(), &st.oa, 312);
        let ix = act(sc, other.pubkey(), l.buf_pool);
        let r = sc.w.send_as(&[crank.clone(), ix], &[]);
        sc.expect("A1: Activate with an adapter cfg other than the one named at launch is refused", r.is_err(), format!("{:?}", r.as_ref().err().map(|e| (e.code, e.text.clone()))));
        sc.expect_eq("record still unverified", st.record_of(&sc.w, &l).verified, 0);

        // honest: feed fresh, crank + Activate in one tx
        sc.w.warp(1);
        post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100 * POS_SCALE);
        let ix = act(sc, adp.pubkey(), l.buf_pool);
        let r = sc.w.send_as(&[crank.clone(), ix], &[]);
        sc.expect_ok("A2: crank + Activate", r);
        let rec = st.record_of(&sc.w, &l);
        sc.expect(
            "A2: record verified == 1, adapter cfg and oracleBump stored",
            rec.verified == 1 && rec.adapter_cfg == adp.pubkey() && rec.oracle_bump == l.oracle_bump && rec.oracle_class == 0,
            format!("{rec:?}"),
        );
        sc.expect_eq("A2: mark == feed price", mkt_u64(&sc.w, &m, MKT_MARK_PRICE), 100 * POS_SCALE);
        sc.w.warp(1);
        let ix = act(sc, adp.pubkey(), l.buf_pool);
        let r = sc.w.send_as(&[ix], &[]);
        sc.expect_err("A3: second Activate (alreadyActive 915)", r, Some(lerr::ALREADY_ACTIVE));

        // trading + oracle after Activate: the adapter PDA moves the mark inside Core's clamp, a trade accrues at the new mark
        let a = sc.w.user("alice", 1_000);
        let b = sc.w.user("bob", 1_000);
        sc.w.deposit(a, 500).unwrap();
        sc.w.deposit(b, 500).unwrap();
        let r = trade(&mut sc.w, &m, a, b, TRADE_OPEN, 10 * POS_SCALE);
        sc.expect_ok("trade on the activated market", r);
        sc.w.warp(2);
        post_feed(&mut sc.w, &st.pyth_owner, &feed, &FEED_ID, 100_300_000);
        let r = sc.w.send_as(&[ix_adapter_crank(st.oa, adp.pubkey(), m, feed, sc.w.core)], &[]);
        sc.expect_ok("adapter crank toward 100.30", r);
        let mk = mkt_u64(&sc.w, &m, MKT_MARK_PRICE);
        sc.expect("mark rose within the 50 bps clamp", mk > 100 * POS_SCALE && mk <= 100 * POS_SCALE + 100 * POS_SCALE * 50 / 10_000, format!("{mk}"));
        let toks = st.dist_tokens(&mut sc.w, &l);
        let r = st.distribute(&mut sc.w, &l, toks);
        sc.expect_ok("Distribute after Activate", r);
        let rr = st.record_of(&sc.w, &l);
        sc.expect_eq("the same split on the activated market (A = 2_000_000)", (rr.cum_protocol, rr.cum_buffer, rr.cum_creator, rr.held_lp), (400_000, 240_000, 720_000, 640_000));
    });
}
