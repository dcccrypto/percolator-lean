//! Core on the real virtual machine, without a trade: money in and out, and the life of a market.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// Only the owner takes money out, and an empty portfolio gives its SOL back.
#[test]
fn money_in_and_out() {
    let mut w = World::new();
    let (ann, bob) = (w.owner(100 * U), w.owner(50 * U));
    let theft = w.pay_ix(WITHDRAW, ann.pfl, bob.kp.pubkey(), bob.tok, U);
    w.refused(theft, &[&bob.kp], "somebody else's portfolio");
    w.withdraw(&ann, 100 * U + 1).expect_err("more than there is");
    w.withdraw(&ann, 40 * U).unwrap();
    w.refresh(ann.pfl);
    assert_eq!((w.money(&ann), token_amount(&w.svm, &ann.tok)), (60 * U, 40 * U));
    w.check();
    let close = w.close_portfolio_ix(ann.pfl, ann.kp.pubkey());
    w.refused(close.clone(), &[&ann.kp], "there is still money in it");
    w.withdraw(&ann, 60 * U).unwrap();
    let sol = |w: &World| w.svm.get_account(&ann.kp.pubkey()).unwrap().lamports;
    let before = sol(&w);
    let rent = w.svm.get_account(&ann.pfl).unwrap().lamports;
    w.send(close, &[&ann.kp]).unwrap();
    assert_eq!(sol(&w), before + rent);
    assert_eq!(token_amount(&w.svm, &w.vault), 50 * U);
}

/// The price dies. Anybody ends the market, each pot goes to the one it belongs to, and the SOL of the account too.
#[test]
fn an_empty_market_ends() {
    let mut w = World::new();
    let admin = w.admin.insecure_clone();
    let (insurer, backer, rent_to) = (Keypair::new(), Keypair::new(), Address::new_unique());
    let terms =
        Terms { insurance_auth: insurer.pubkey(), buffer_auth: backer.pubkey(), rent_to, ..w.terms() };
    let mkt = w.market_with(&terms);
    w.donate(DEPOSIT_INSURANCE, mkt, 7 * U);
    w.donate(DEPOSIT_BUFFER, mkt, 5 * U);
    w.check();
    let (start, resolve, close) =
        (w.market_ix(START_WIND_DOWN, mkt), w.market_ix(RESOLVE, mkt), w.close_market_ix(mkt, rent_to));
    w.wait(MAX_STALENESS);
    w.refused(start.clone(), &[], "the price is exactly as old as allowed");
    w.wait(1);
    w.refused(resolve.clone(), &[], "it is still active");
    w.send(start, &[]).unwrap();
    assert_eq!(w.of_market(mkt, "status"), WINDING_DOWN);
    let price = ix_update_oracle(w.core, mkt, admin.pubkey(), PRICE, 0, 0);
    w.refused(price, &[&admin], "no price after the end");
    w.send(resolve, &[]).unwrap();
    assert_eq!(w.of_market(mkt, "status"), RESOLVED);
    // the buffer has a key: it still takes money, and the key takes it out below. The insurance takes none
    let (late, backer_pot) = (Keypair::new(), 5 * U + 3 * U);
    let tok = create_tok_acc(&mut w.svm, &w.mint, &late.pubkey(), 3 * U);
    w.refused(w.pay_ix(DEPOSIT_INSURANCE, mkt, late.pubkey(), tok, U), &[&late], "the insurance of a resolved market");
    w.send(w.pay_ix(DEPOSIT_BUFFER, mkt, late.pubkey(), tok, 3 * U), &[&late]).unwrap();
    assert_eq!(w.of_market(mkt, "buffer"), backer_pot);
    w.check();
    for (op, who, amount) in [(WITHDRAW_INSURANCE, &insurer, 7 * U), (WITHDRAW_BUFFER, &backer, backer_pot)] {
        w.refused(close.clone(), &[], "there is still money in it");
        let tok = create_tok_acc(&mut w.svm, &w.mint, &who.pubkey(), 0);
        let theft = w.pay_ix(op, mkt, admin.pubkey(), tok, amount);
        w.refused(theft, &[&admin], "somebody else's pot");
        w.send(w.pay_ix(op, mkt, who.pubkey(), tok, amount), &[who]).unwrap();
        assert_eq!(token_amount(&w.svm, &tok), amount);
    }
    w.check();
    let rent = w.svm.get_account(&mkt).unwrap().lamports;
    w.send(close, &[]).unwrap();
    assert_eq!(w.svm.get_account(&rent_to).unwrap().lamports, rent);
}

/// A buffer without a key belongs to nobody. Once the market is resolved it takes nothing more: nobody could take it out.
#[test]
fn a_resolved_buffer_without_a_key_takes_nothing() {
    let mut w = World::new();
    let terms = Terms { insurance_auth: Address::new_unique(), buffer_auth: Address::default(), ..w.terms() };
    let mkt = w.market_with(&terms);
    w.wait(MAX_STALENESS + 1);
    let (start, resolve) = (w.market_ix(START_WIND_DOWN, mkt), w.market_ix(RESOLVE, mkt));
    w.send(start, &[]).unwrap();
    w.donate(DEPOSIT_BUFFER, mkt, U);
    w.send(resolve, &[]).unwrap();
    assert_eq!((w.of_market(mkt, "status"), w.of_market(mkt, "buffer")), (RESOLVED, 0));
    let late = Keypair::new();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &late.pubkey(), U);
    w.refused(w.pay_ix(DEPOSIT_BUFFER, mkt, late.pubkey(), tok, U), &[&late], "a buffer that nobody holds");
    w.check();
}
