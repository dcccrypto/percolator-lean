# #384, #387 and the reward auction: decision and evidence (23 Dec)

## #384 the order of refreshes can decide whether a position becomes bad debt
Decision: no code fix before 30 Dec. Keeper mitigation plus a known-limit line.

Why no code fix
- Upstream fixed it on 24 Dec on his main branch: Op 10 and Op 12 settle the whole portfolio, and the refresh of one position is gone. That is a redesign of Core with other instructions, and his PercolatorVault and OracleAmm matcher are not ported to it yet. Our stack needs both, so this release cannot take it. We move to it when we move to his main.
- The two smaller designs (own lock pays first; a refresh never locks more) reopen #366 according to upstream's model: the honest market gets $0 instead of $47. "A refresh never locks more" alone leaves the order deciding in 46 of 500 cases.

Evidence (TESTED, `rf_384_known_limit_and_refresh_cadence`, compiled release Core)
- One gap (+20% / -14.5%), nobody refreshes: rising position first gives $50 bad debt and market B winds down; falling position first gives none.
- Same path with a keeper that refreshes the falling position and takes over after every step: no bad debt in either order at steps of 3.6% or less; at 4.8% $31.67 in BOTH orders (ordinary gap risk); at 7.2% the order decides again.
- 100 random two-position portfolios (20 to 99 contracts each, first leg up to 30% up or down, second up to 30% down, 5% maintenance margin): no keeper: bad debt in 30, the order decides in 11. Keeper at least every 2.5% of price move: 0 bad debt in both orders.
- Not covered: more than two positions, short positions, keeper without enough takeover capital.

Operating rule: the keeper must refresh falling positions and take over at least every 2.5% of price move (half the maintenance margin). With `maxMoveBps` <= 100 that is 3 or more price updates.

Known-limit line: "If prices gap by more than half the maintenance margin while nobody refreshes positions, the order in which a trader's positions are refreshed can decide whether a loss becomes bad debt. This is upstream issue #384, fixed there by a redesign that this release does not contain. Not eligible."

## #387 a market without a new price for `maxStaleness` slots can be wound down by anyone
Decision: no program change. Second price pusher plus a known-limit line.

Why no code fix
- Upstream only raises Core's maximum from 9,000 to 1,512,000 slots. Our Launcher allows 300 to 1,500, so Core's maximum does not bind our markets.
- A longer limit is not free: until it passes, people can still open, withdraw and be liquidated at the last price. At 1,500 slots (about 10 minutes) that window is short.

What this means for #389 and #404 (TESTED, `rf_387_known_limit_wind_down_before_the_withdrawal`): the exit check starts at the same age at which anyone may start the wind-down. Alice can send wind-down, refresh and withdraw in one transaction. She leaves with $4,000, the $70 price is then refused, and Bob gets $0 of $3,000. The old program has the same route. So the exit check protects Bob only if the price is back before Alice acts, and the real protection is that prices keep arriving.
- Upstream decided the same rule: money stays in until the price returns or the market is wound down, and Core gets no new rule for #387.
- Possible change, not made: let the wind-down wait for a second period after `maxStaleness`. Alice would then need twice the silence. It does not remove the route, it keeps people in a dead market for longer, and it changes Core's wind-down rule and its proofs away from upstream.

Three more ways to leave near an old price. The old programs have all of them.
- The first price after an outage (TESTED, `rf_389_known_limit_first_price_after_an_outage`). A price moves at most `maxMoveBps` per update, half of that on back-to-back slots. After an outage it is young but still near the old one until it has caught up. On an adapter market anyone can bring the first price, also Alice, in the same transaction as her withdrawal. With the real price at $70 and a step of 0.87% she takes out $3,921.70 at $99.13, and it needs 40 more updates to reach $70 (about twice as many on back-to-back slots). Bob gets $1,078.30 of $3,000. If the price reaches $70 before she acts, he gets all of it. With a smaller step the price needs longer, so the time to catch up can be much longer than `maxStaleness`.
- An own pair (TESTED, `rf_389_known_limit_close_against_an_own_pair`). Closing at the market's own price works at any age. Alice has opened a long and a short portfolio with $1,100 each earlier. She moves her position to the short one and leaves with $6,100. Bob gets $1,100, which is what her long one still holds.
- A silent feed on an oracle_adapter market (TESTED, `rf_389_known_limit_silent_feed_on_an_adapter_market`). The age counts from the last crank, and a crank takes a publication up to `maxFeedAge` slots old. So a feed that stopped counts as young for up to `maxFeedAge` + `maxStaleness` slots. A relay market is the same with the relay's source age limit (measured 451 slots with `maxStaleness` 300 and a limit of 150).
- A relay that holds updates (TESTED on the release set, 24 Dec). The relay waits while a funding payment would be lost in rounding (cheap tokens, or a side cut by a bankruptcy). The price gets older meanwhile, also with a live source. The relay stops waiting when half of `maxStaleness`, at most 300 slots, or an eighth of it if that is more, is left (theorem `hold_tolerance`: 150 of 300, 300 of 1,500). With `maxStaleness` 1,500 a silence of 452 slots ends a market at $0.003 (1,642 on the old release); at $1 it takes 1,651.

A portfolio with a position in one dead market, also the one of an LP, cannot open a position or take the other side of a new trade in any other market until that price returns or somebody winds the dead market down.

Evidence (TESTED, `rf_387_known_limit_and_second_pusher`): wind-down is refused at the limit and accepted one slot later. One update inside each window, by anyone who can send it, keeps the market active through four windows of silence.

Operating rule: launch markets with `maxStaleness` 1,500 (the app default). Before mainnet run a second keeper process that only pushes prices (`LEAN_ROLE=price`, and `LEAN_ROLE=relay` for FeedRelay markets) on another host, with its own key and RPC provider. Both processes read the price age from the chain and push on a heartbeat (adapter markets: at most 100 slots; relay markets: the relay's hold interval, below the launcher's age limit), so either one alone keeps the market alive. The second process must share neither the RPC provider nor the IP address with the first: in a devnet trial on 23 Dec both used the same free public RPC from one machine, the RPC limited both, and one market went past its limit of 1,500 slots without a price (seen during the trial, no log kept). TESTED on an offline chain with two adapter markets (limit 60 slots, mock prices): with both processes the oldest price was 26 slots, after one was killed 25, after both were stopped 119. Not tested: FeedRelay markets, separate payer keys, two real providers.

Known-limit line: "A market whose price feed is silent for longer than its `maxStaleness` (at most 1,500 slots, about 10 minutes, for launched markets) can be wound down by anyone, for good. Positions settle at the last price, also when the real price has moved and also when a trader starts the wind-down just before their own withdrawal. The age counts from the last crank, so the age the source may have at a crank comes on top. On feed_relay markets the silence can be shorter: held updates do not make the price younger, and after the last held update half of `maxStaleness` is left, at most 300 slots (about 2 minutes) or an eighth of it if that is more. This is upstream issue #387. Not eligible."

Known-limit line: "After an outage the price returns in steps of at most `maxMoveBps` per update. Until it has caught up, trades, closes and withdrawals use a price between the old and the real one, and a trader can leave in that time, also with the first new price. A trader can also close at the market's own price, at any age, against a portfolio of their own. Not eligible."

## The reward auction needs a second bidder
Decision: no program change beyond #408. Run our own bidder and use long epochs.

Evidence (TESTED, `rf_408_known_limit_single_bidder`): each epoch without bids halves the lowest price. A single bidder in the last slot then pays what suits them. Gold with 9 decimals, the bid with the largest gain (TESTED, `rf_408_known_limit_best_single_bid`): after 10 quiet epochs $674 for $10,279 of fees (old program about the same); after 20 quiet epochs $44 for $20,956 (old program: $1,301 for $19,607). Even a bid of $0.92 gets $19,091 (old program: $924 for that). So after a long quiet time the lower floor makes this about 30 times cheaper or more. Anyone can crank the quiet epochs. One more bidder who goes up to the market price removes the discount (`rf_408_quiet_time_then_market_price`). A higher `minBatchQuote` does not help: a large pot can also be left unsold until the price is low.

Operating rule: before a market with a reward module goes live, run a bidder that goes up to the market price in every epoch. ASSUMED: we have no such process yet.

Known-limit line: "RewardModule sells fees in an open auction whose lowest price halves after each epoch without bids. If only one party bids, it can buy the fees for almost nothing after a long quiet time. Not eligible."
