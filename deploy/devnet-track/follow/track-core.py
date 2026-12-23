#!/usr/bin/env python3
"""track-core.py TREE : turn the two upstream #342 tests into the strict rule and add TRACK.md. Source patch: patches/no342-src.patch.
Fails if upstream changed the text it edits."""
import sys
t = sys.argv[1]
p = t + '/svm-runner/src/boring_tests.rs'
s = open(p).read()
def rep(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a[:90])
    s = s.replace(a, b)
rep("/// `#342`: the funded pro-rata share of a fresh sibling gain counts for opening-trade IM, never for withdrawals.",
    "/// Track rule (`#342` taken out, see TRACK.md): a sibling gain, funded or not, counts neither for opening-trade IM nor for withdrawals.")
rep("""    // +1 BTC needs IM $36 <= $30 + $10.
    let ix = open_btc(&e, POS_SCALE);
    send_ok(&mut e.svm, ix, &e.payer, &[&e.payer, &t.kp, &mm.kp]);
    assert_eq!(read_u64(&e.svm, &t.pfl, 104), 36 * POS_SCALE);
    assert_eq!(e.capital(&t), 30 * POS_SCALE);
    withdraw_4_fails(&mut e, "#342 nothing withdrawable after a credited trade");
    e.check("t342-credited-open");
""", """    // +1 BTC needs IM $36 against $30 of real money: refused although $10 of the gain is funded.
    buy_fails(&mut e, POS_SCALE, "track: a funded sibling gain gives no opening margin");
    assert_eq!(read_u64(&e.svm, &t.pfl, 104), 27 * POS_SCALE);
    assert_eq!(e.capital(&t), 30 * POS_SCALE);
    e.check("t342-no-credit");
""")
rep("/// `#342`: a funded gain on a flat sibling leg stops counting once that market's oracle goes stale.",
    "/// Track rule (`#342` taken out): a funded gain on a flat sibling leg never counts, stale or fresh.")
rep("""    // Same state with a fresh ETH oracle: the trade passes.
""", """    // Same state with a fresh ETH oracle: still refused.
""")
rep("""    let ix = open_btc(&e, 3 * POS_SCALE);
    send_ok(&mut e.svm, ix, &e.payer, &[&e.payer, &t.kp, &mm.kp]);
    assert_eq!(read_u64(&e.svm, &t.pfl, 104), 36 * POS_SCALE);
    assert_eq!(e.capital(&t), 30 * POS_SCALE);
    e.check("t342-stale-then-fresh");
""", """    let ix = open_btc(&e, 3 * POS_SCALE);
    send_err_custom(&mut e.svm, ix, &e.payer, &[&e.payer, &t.kp, &mm.kp], 107, "track: fresh funded gain gives no opening margin");
    // $30 covers IM $27: +2 BTC passes.
    let ix = open_btc(&e, 2 * POS_SCALE);
    send_ok(&mut e.svm, ix, &e.payer, &[&e.payer, &t.kp, &mm.kp]);
    assert_eq!(read_u64(&e.svm, &t.pfl, 104), 27 * POS_SCALE);
    assert_eq!(e.capital(&t), 30 * POS_SCALE);
    e.check("t342-no-credit-fresh");
""")
open(p, 'w').write(s)
open(t + '/TRACK.md', 'w').write("""# Devnet track

This branch is upstream `main` with one change: the sibling-gain credit for opening trades (upstream #342) is taken out.
Upstream #380 and #381 are open against it.

- Opens and buys (Ops 11 and 23) need full initial margin in real money (`requirePortfolioIm`), as before upstream `b6d44bbb`.
- Everything else is upstream. Upstream docs still describe the credit; for this branch this file is right.
- `Percolator/Verify/TypedCertifiedCore.lean` and `TypedCertifiedIndex.lean` pin the Core bytes of this branch.
""")
print('ok')
