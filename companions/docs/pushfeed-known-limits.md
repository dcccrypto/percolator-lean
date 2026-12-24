# PushFeed: known limits (for users)

Applies to the PushFeed program (`Companions/PushFeed.lean`, client `client/pushfeed.ts`). Written for the add-on product-safety checklist
(PROD-046, item 6). Each line says what PushFeed does not do, or does only under a stated condition. The claims PushFeed does make are the
theorem statements in `Companions/PushFeedModel.lean` and `Companions/PushFeedVerify.lean` and the header of `Companions/PushFeed.lean`.

## Version 2, markets of users (read this first)

What is different from the points below for a feed of version 2 (FeedRelay source type 4, RiskController `FeedCheck`):
- **Two stolen pusher keys of three** still make the price. The mark then moves by at most 10 % a minute, nobody can open with the pool once it is further than the pool's spread (at most 0.3 %) from
  the posted price, and the guardian can halt the market or pause the feed. It goes on until somebody does. Nothing halts by itself.
- **A real crash is paid in full.** The limit slows the mark down, it does not change where it ends. Who was short before a fall of 95 % is paid for it by
  the pool, up to `capUsd` of open interest. `capUsd` is per feed and each market has the cap for itself: five markets on one feed can lose five times.
- **The posted price is late, and the pool pays for it.** It is an average over 15 to 30 s. Who watches the DEX pools himself can open before it moves
  and keeps the jump less his costs, again and again on a volatile token. Only a wide spread and a small cap hold it down (`docs/risk-spec-2.11.md`).
- **The mark is late.** A token that loses 95 % at once needs about half an hour until the mark is there. All that time nobody can open, and
  holders close at the late mark.
- **A crash costs the market's buffer more than its traders' losses.** The price check is only at the pool. Somebody can trade with himself in Core at the late
  mark: his losing account goes broke, it is closed some seconds later, and the buffer pays what the price fell in between to his winning account.
  Measured in a fall of 95 %: 1.8 % of the size, and he can do it again while the mark walks. The pool and other markets do not pay. The same is so in every
  market whose mark is behind its price.
- **Very fast markets.** The pushers read the pools at slightly different moments. When the price runs by more than about 15 % a minute they can differ by
  more than the band, and then there is no price: no opening and no liquidation until they agree again.
- **No price for longer than the market's `maxStaleness`** (1,500 to 9,000 slots, we use 4,500: 18 to 30 minutes, by how fast the network makes slots): anybody can end the market at the last mark.
  Somebody who can hold two sources apart for that long can end it.
- A set of 2 of 3 cannot grow to 5 keys (point 15). The change to 3 of 5 for mainnet is a new set, new feeds and new markets.

## Where it runs

1. **Devnet only.** PushFeed is not deployed on mainnet. Markets on it are beta candidates only if it clears its gate (council PASS and a clean
   7-day devnet soak).
2. **The program is upgradeable.** The upgrade authority can replace the ELF at once: on devnet it is a plain key held by us, with no
   timelock and no multisig (the add/loosen timelock of claim 10 in the spec covers keys and parameters, not the program). Compare the
   on-chain bytes with the certified hash (`solana program dump`, then `shasum -a 256`, see ci/pushfeed-elf-hashes.txt) before relying on it.

## Whose prices these are

3. **Prices come from our own pushers, not from an oracle network.** N registered keys (beta minimum 3, mainnet plan 5), each run by us, post a
   price per market. The program publishes the lower median of the fresh posts only when at least `k` posts are fresh and at least `k` of them
   agree within `bandBps` (at most 1 %) of that median. With fewer than `k` dishonest keys the published price is within the band of an honest
   post; with dishonest posts a strict minority of the fresh posts it lies between two honest prices. **If `k` or more keys are compromised, they
   set the price.** For a market with open positions, what then bounds the damage is the market's per-slot price clamp in Core (`maxMoveBps`,
   chosen when the market is created: the devnet soak-market script `e2e/pushfeed-soak-markets.ts` defaults to 20 bps; PushFeed does not
   check it) and how fast we pause the feed. A market with no open positions can take the feed price in one step, so the first trader into
   an empty market can trade at the attackers' price.
4. **Same code, same sources.** All pushers run our code and read similar sources. A bug shared by all pushers, or a manipulated source all of
   them read, is not caught by the quorum. Our pusher refuses a market unless a policy file it read at start-up hashes to the feed's on-chain policy hash. The
   program itself checks only a 4-byte tag of that hash on each post, so a key running other software can post
   with a matching tag. No automatic monitor pauses a feed today: a pause is a manual action.
5. **Thin pools can be pushed.** For long-tail tokens the pushers read DEX pools with a 15-30 s TWAP plus aggregator APIs. Someone who moves the
   pools and the aggregators for longer than that can move our price. Open-interest caps are not sized per market yet: the devnet
   soak-market script defaults to one flat cap ($100,000) for every market.
   **One moved source can stop a long-tail market.** A pusher posts nothing for a market whose fresh sources disagree by more than the policy's
   `maxSpreadBps` (200 bps for long-tail). The test includes every fresh source, so holding one pinned pool just over 2 % away (longer than its
   TWAP) stops all pushers for that market even when the other sources agree. Held past the market's staleness limit, this leads to 6.

## Liveness

6. **No quorum, no price.** If fewer than `k` pushers post fresh agreeing prices (outage, disagreement > band, pause), the record stops updating.
   Core then treats the market as stale: once the price is older than the market's `maxStaleness` (set at creation: 600 slots, about 4 min,
   by default in the devnet soak-market script; for these markets (oracle class 0) the Launcher requires at least 316 slots, about 2 min; Core counts the age from its last
   accepted crank, which may itself use a record up to 150 slots old) it becomes reduce-only and anyone may start its wind-down,
   which is final. This is the same rule Pyth-priced markets follow today.
7. **A pause stops the price at once.** The guardian, the admin, or one of two pauser keys can pause feeds. A pause makes the record unreadable
   at once (the same transaction sets price and publish slot to 0), so the market goes stale as in 6. A pauser key can pause once (up to 28 feeds in that one
   call) and is then disarmed until the guardian re-arms it; with more than 28 feeds one pauser key cannot stop them all. Pausers cannot unpause.
8. **The publish slot is when posts landed, not when the price was observed.** Source data behind a fresh record can be up to the pusher's TWAP
   window plus `maxAgeSecs` (at most 60 s) plus the source's own age old, plus whatever record age the reader accepts (Toly's OracleAdapter:
   its `maxFeedAge`, 150 slots for our markets).

## Governance

9. **Most loosening waits 24 hours; tightening does not.** Adding a key, lowering `k`, widening any limit, changing a market's source policy and closing
   a feed take effect only `addDelaySlots` (at least 216,000 slots, about 24 h) after they are proposed, and expire if not applied within 7 times
   that after the effective slot (8 delays after the proposal). The guardian or the admin can cancel them. Removing a key, Tighten (no parameter looser; it also cancels a pending AddKey or
   SetParams) and pausing take effect immediately. A tightening SetParams still waits the delay.
   Three immediate actions loosen: unpausing a feed (admin or guardian), SetPausers (the guardian replaces both pauser keys and re-arms
   them), and the guardian's RevertTighten, which puts back the parameters that were in force before the admin's last Tighten
   (only that one earlier set, re-checked against the limits and the live key count). The next Tighten or an applied SetParams
   replaces that saved set.
10. **The guardian can stop markets but cannot set a price.** A compromised guardian can pause feeds or remove keys, which can end push markets
    (see 6); it can also unpause a feed that was paused for a reason, replace the pauser keys, and RevertTighten (see 9), which puts back
    the `k` and limits saved before the last Tighten at once (a lower `k` only if that Tighten raised it). It has no instruction that writes
    a price.
11. **The source policy is a hash.** On chain each feed stores the sha256 of its source policy. A pusher reads its local policy directory once, at
    start-up, and serves a market only if one of those files hashes to that on-chain value; editing or removing a file takes effect only after a restart. Not covered by the hash and not signed: the pusher code and its environment (source base URLs, the pool RPC, the shared
    source cache directory), so whoever controls a pusher host controls the data its key posts. The policy text itself is not on chain.
    **A policy change is not instant for posts already made.** After a SetPolicy is applied, posts made under the old policy still count
    until they age out (`maxAgeSlots` / `maxAgeSecs`, at most 100 slots / 60 s), so the first records under the new policy hash can be computed
    from old-policy prices.

## Wire and readers

12. **Batch size on the wire.** The program accepts up to 28 entries per Post. Our pusher puts the set and every feed it serves in its lookup table and adds no
    compute-budget instructions, so 28 entries fit (1,201 of 1,232 bytes); with both compute-budget instructions and the set outside the table
    only 26 fit. The pusher splits batches by measured size.
13. **A paused feed reads as "no price" only to careful readers.** Pause writes price 0 and publish slot 0. Toly's parser refuses the
    record unless a reader asks for stale data (`allowStale`); then it gets `(0, 0)` and must treat that as no price.
14. **A closed feed's address can be reused.** CloseFeed moves all lamports out, so the account disappears. Whoever holds the feed
    keypair (the operator who created it), together with the admin's signature (InitFeed is admin-only), could then create a new
    feed at the same address under another set. Nothing on chain
    detects that in this version: Toly's OracleAdapter pins the feed address and its owner program, not the set, and FeedRelay and the
    Launcher cannot register a PushFeed feed yet. The planned FeedRelay/Launcher identity change (a separate PR) is designed to record the
    set at registration and refuse a changed set. Until then, close a feed only after the markets that read it are wound down.
15. **Small key sets cannot grow.** Adding a key needs `2k > nLive + 1` and `k <= nLive + 1`; setting a new `k` (SetParams or
    Tighten) needs, for that new `k`, `2k > nLive` and `k + 1 <= nLive`. So a 2-of-3 set (the beta minimum and both devnet sets) can never have more than 3 live keys or raise `k` (after a
    removal it can add a replacement): moving to the mainnet plan of 5 keys needs a new set, new feeds and new markets. A set with fewer than
    3 live keys and fewer than `k - 1` of them (e.g. `k = 3` with 1 live key) cannot be revived by AddKey or SetParams. Feeds stay bound to their set for life.
16. **Units.** A feed's price is an integer in the feed's own `unitExp` (fixed at InitFeed: SOL-USD -6, JUP-USD -9, BONK-USD -12 on devnet).
    Toly's OracleAdapter reads it as-is and no reader checks `unitExp`, so a market's position unit follows it: for JUP one unit is 1,000 JUP
    and for BONK 1,000,000 BONK.
