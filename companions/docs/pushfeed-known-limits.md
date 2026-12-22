# PushFeed: known limits (for users)

Applies to the PushFeed program (`Companions/PushFeed.lean`, client `client/pushfeed.ts`). Written for the add-on product-safety checklist
(PROD-046, item 6). Each line says what PushFeed does not do, or does only under a stated condition. The claims PushFeed does make are the
theorem statements in `Companions/PushFeedModel.lean` and `Companions/PushFeedVerify.lean` and the header of `Companions/PushFeed.lean`.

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
   set the price.** What then bounds the damage is Core's per-slot price clamp (`maxMoveBps`, at most 20 bps for push markets) and how fast we
   pause the feed.
4. **Same code, same sources.** All pushers run our code and read similar sources. A bug shared by all pushers, or a manipulated source all of
   them read, is not caught by the quorum. Mitigations (different RPCs and source order per pusher, a reference monitor that can pause) reduce
   this; they do not remove it.
5. **Thin pools can be pushed.** For long-tail tokens the pushers read DEX pools with a 15-30 s TWAP plus aggregator APIs. Someone who moves the
   pools and the aggregators for longer than that can move our price. Open-interest caps per market are sized to this.

## Liveness

6. **No quorum, no price.** If fewer than `k` pushers post fresh agreeing prices (outage, disagreement > band, pause), the record stops updating.
   Core then treats the market as stale: after 3 to 11 minutes from the last good price it becomes reduce-only and anyone may start its wind-down,
   which is final. This is the same rule Pyth-priced markets follow today.
7. **A pause stops the price at once.** The guardian, the admin, or one of two pauser keys can pause feeds. A pause makes the record unreadable
   in the next slot (price and publish slot set to 0), so the market goes stale as in 6. A pauser key can pause once (any number of feeds in one
   call) and is then disarmed until the guardian re-arms it; pausers cannot unpause.
8. **The publish slot is when posts landed, not when the price was observed.** Source data behind a fresh record can be up to the pusher's TWAP
   window plus `maxAgeSecs` (at most 60 s) plus the source's own age old.

## Governance

9. **Loosening waits 24 hours; tightening does not.** Adding a key, lowering `k`, widening any limit, changing a market's source policy and closing
   a feed take effect only `addDelaySlots` (at least 216,000 slots, about 24 h) after they are proposed, and expire if not applied within 7 times
   that. The guardian or the admin can cancel them. Removing a key, tightening limits and pausing take effect immediately.
10. **The guardian can stop markets but cannot set a price.** A compromised guardian can pause feeds or remove keys, which can end push markets
    (see 6). It has no instruction that writes a price.
11. **The source policy is a hash.** On chain each feed stores the sha256 of its source policy; pushers serve only policies on their signed
    allowlist. The policy text itself is not on chain.

## Wire and readers

12. **At most 26 feeds per Post on the wire.** The program accepts up to 28 entries, but a v0 transaction with 26 entries and both
    compute-budget instructions is already 1,216 of the 1,232 bytes. The pusher splits batches by measured size.
13. **A paused feed reads as "no price" only to careful readers.** Pause writes price 0 and publish slot 0. Toly's parser refuses the
    record unless a reader asks for stale data (`allowStale`); then it gets `(0, 0)` and must treat that as no price.
14. **A closed feed's address can be reused.** CloseFeed moves all lamports out, so the account disappears. Whoever holds the feed
    keypair could create a new feed at the same address under another set. FeedRelay and the Launcher record the set at
    registration and refuse a feed whose set changed.
