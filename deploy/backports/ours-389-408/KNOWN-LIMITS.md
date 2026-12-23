# #384, #387 and the reward auction: decision and evidence (23 Dec)

## #384 the order of refreshes can decide whether a position becomes bad debt
Decision: no code fix before 30 Dec. Keeper mitigation plus a known-limit line.

Why no code fix
- Upstream decided on one instruction that refreshes the whole portfolio, pays each loss from its own lock before free cash, and removes the per-position refresh. It changes RefreshLeg, Trade, Liquidate, ClearDeadLeg, the Vault, the OracleAmm matcher and their proofs. It is not landed (issue open, "not landed and not certified yet").
- The two smaller designs (own lock pays first; a refresh never locks more) reopen #366 according to upstream's model: the honest market gets $0 instead of $47. "A refresh never locks more" alone leaves the order deciding in 46 of 500 cases.

Evidence (TESTED, `rf_384_known_limit_and_refresh_cadence`, compiled release Core)
- One gap (+20% / -14.5%), nobody refreshes: rising position first gives $50 bad debt and market B winds down; falling position first gives none.
- Same path with a keeper that refreshes the falling position and takes over after every step: no bad debt in either order at steps of 3.6% or less; at 4.8% $31.67 in BOTH orders (ordinary gap risk); at 7.2% the order decides again.
- 100 random two-position portfolios (20 to 99 contracts each, first leg up to 30% up or down, second up to 30% down, 5% maintenance margin): no keeper: bad debt in 30, the order decides in 11. Keeper at least every 2.5% of price move: 0 bad debt in both orders.
- Not covered: more than two positions, short positions, keeper without enough takeover capital.

Operating rule: the keeper must refresh falling positions and take over at least every 2.5% of price move (half the maintenance margin). With `maxMoveBps` <= 100 that is 3 or more price updates.

Known-limit line: "If prices gap by more than half the maintenance margin while nobody refreshes positions, the order in which a trader's positions are refreshed can decide whether a loss becomes bad debt. This is upstream issue #384. Not eligible."

## #387 a market without a new price for `maxStaleness` slots can be wound down by anyone
Decision: no program change. Second price pusher plus a known-limit line.

Why no code fix
- Upstream only raises Core's maximum from 9,000 to 1,512,000 slots. Our Launcher allows 300 to 1,500, so Core's maximum does not bind our markets.
- A longer limit is not free: until it passes, people can still open, withdraw and be liquidated at the last price. At 1,500 slots (about 10 minutes) that window is short.

What this means for #389 and #404 (TESTED, `rf_387_known_limit_wind_down_before_the_withdrawal`): the exit check starts at the same age at which anyone may start the wind-down. Alice can send wind-down, refresh and withdraw in one transaction. She leaves with $4,000, the $70 price is then refused, and Bob gets $0 of $3,000. The old program has the same route. So the exit check protects Bob only if a price arrives before Alice acts, and the real protection is that prices keep arriving.
- Upstream decided the same rule: money stays in until the price returns or the market is wound down, and Core gets no new rule for #387.
- Possible change, not made: let the wind-down wait for a second period after `maxStaleness`. Alice would then need twice the silence. It does not remove the route, it keeps people in a dead market for longer, and it changes Core's wind-down rule and its proofs away from upstream.

Evidence (TESTED, `rf_387_known_limit_and_second_pusher`): wind-down is refused at the limit and accepted one slot later. One update inside each window, by anyone who can send it, keeps the market active through four windows of silence.

Operating rule: launch markets with `maxStaleness` 1,500 (the app default). Before mainnet run a second keeper process that only pushes prices (`LEAN_ROLE=price`, and `LEAN_ROLE=relay` for FeedRelay markets) on another host, with its own key and RPC provider. Both processes read the price age from the chain and push on a heartbeat (adapter markets: at most 100 slots; relay markets: the relay's hold interval, below the launcher's age limit), so either one alone keeps the market alive. The second process must share neither the RPC provider nor the IP address with the first: in a devnet trial on 23 Dec both used the same free public RPC from one machine, the RPC limited both, and one market went 1,866 slots without a price (limit 1,500). TESTED on an offline chain with two adapter markets (limit 60 slots, mock prices): with both processes the oldest price was 26 slots, after one was killed 25, after both were stopped 119. Not tested: FeedRelay markets, separate payer keys, two real providers.

Known-limit line: "A market whose price feed is silent for longer than its `maxStaleness` (at most 1,500 slots, about 10 minutes, for launched markets) can be wound down by anyone, for good. Positions settle at the last price, also when the real price has moved and also when a trader starts the wind-down just before their own withdrawal. This is upstream issue #387. Not eligible."

## The reward auction needs a second bidder
Decision: no program change beyond #408. Run our own bidder and use long epochs.

Evidence (TESTED, `rf_408_known_limit_single_bidder`): each epoch without bids halves the lowest price. After 20 quiet epochs one bidder in the last slot gets $21,000 of fees for tokens worth $5,250 (old program: $20,630 for $5,158). Anyone can crank the quiet epochs. One more bidder who goes up to the market price removes the discount (`rf_408_quiet_time_then_market_price`). A higher `minBatchQuote` does not help: a large pot can also be left unsold until the price is low.

Operating rule: before a market with a reward module goes live, run a bidder that goes up to the market price in every epoch. ASSUMED: we have no such process yet.

Known-limit line: "RewardModule sells fees in an open auction whose lowest price halves after each epoch without bids. If only one party bids, it can buy far under the market price. Not eligible."
