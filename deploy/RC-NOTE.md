# Release candidate for the mainnet bounty: what changed and what is known

Base: Core 19499573 and its add-ons. Everything below is our own fix; if upstream lands a different one, we switch to it.

## What changed
| Problem (upstream issue) | Before | Now |
|---|---|---|
| A trader could take out free cash while the price of an open position was too old (#389, #404) | Alice withdraws $3,980 while she owes $3,000; Bob ends with $1,020 of his $3,000 | Refused (106) until a new price arrives or the market winds down. Anyone can start the wind-down at that age, see the limits |
| Funding was rounded to zero when someone updated the price every slot (#406) | $0 of $1.25 paid | at least 99% paid from $5 up |
| Two price updates in a row moved the price too slowly; an update that could not move the price still counted as fresh (#405) | At 5 bps the price moves 20% slower than allowed when someone updates it every slot; a market with a very low price stays "fresh" for ever | Exactly half a step in back-to-back slots; when a falling price reaches the point where it can no longer move, updates are refused, so holders can wind the market down |
| Reward fees could not buy expensive tokens (#408) | $0 of $25,000 spent on gold in 25 epochs | $23,778 spent |
| On oracle_adapter markets the timing of an update decided who pays funding (#412) | An extra update before a price change erases the charge; with 2 bp of noise 5% of the funding is paid when someone updates every slot | The charge follows the premium of recent trades and covers every slot since the last update, whoever sends it |
| On feed_relay markets, funding below one price unit was lost at every update (our own follow-up to #406) | At $0.10 and 5 bps per 8 h, an update every 30 slots pays $0; at $58 with 6 bp jumps, an update every slot pays $0 of $0.000725 per unit | The relay counts in 1/10,000 price units like Core and carries the rest, so paid plus carried equals price x rate x time while the carry has room |
| After a bankruptcy the side that was cut paid funding above its cap, because Core rounds up per original unit at every update (found in review of #412) | Cut to 1/10 at $0.0177 with an update every slot: 144,000 atoms where the cap is 17,731 | Never above the cap. oracle_adapter and feed_relay cut each amount to what divides evenly, and feed_relay counts what Core really charges |
| Records could be opened in accounts without lamports, which the runtime deletes (#392) | A 1-cent position in a vanished account blocks the market for ever and leaves a $1,500 gain unpaid | Refused in all 14 programs of the release |
| The creator of a buffer_tranche could take the depositors' share of later gains (our own finding): their own insurance deposit in the tranche's receipt was booked as a junior claim, which stayed after they had taken the money back | $30 of fees arrive, Alice's senior deposit gets $0 instead of $24, the creator risks nothing | Only a receipt of the pinned insurance program and pool that belongs to the tranche is counted |

## Known limits (not eligible for the bounty)
- If prices gap by more than half the maintenance margin while nobody refreshes positions, the order in which a trader's positions are refreshed can decide whether a loss becomes bad debt. This is upstream issue #384, fixed there by a redesign that this release does not contain. Not eligible.
- A market whose price feed is silent for longer than its `maxStaleness` (at most 1,500 slots, about 10 minutes, for launched markets) can be wound down by anyone, for good. Positions settle at the last price, also when the real price has moved and also when a trader starts the wind-down just before their own withdrawal. On feed_relay markets the silence can be shorter: the relay holds updates while a payment would be lost in rounding (cheap tokens, or a side cut by a bankruptcy), and held updates do not make the price younger. The time left after the last held update is half of `maxStaleness`, at most 300 slots (about 2 minutes) or an eighth of it if that is more. Measured at $0.003: a silence of 452 slots ends a market with `maxStaleness` 1,500 (1,642 on the old release); at $1 it takes 1,651. This is upstream issue #387. Not eligible.
- After an outage the price returns in steps of at most `maxMoveBps` per update. Until it has caught up, trades, closes and withdrawals use a price between the old and the real one, and a trader can leave in that time, also with the first new price. A trader can also close at the market's own price, at any age, against a portfolio of their own. Not eligible.
- The age of a price counts from the last crank, so the age that the source may have at a crank (`maxFeedAge`, on feed_relay markets the relay's source age limit) comes on top of `maxStaleness`. Measured: 451 slots with `maxStaleness` 300 and a source limit of 150.
- A portfolio with a position in one dead market cannot open new positions anywhere until that price returns or the market is wound down.
- RewardModule sells fees in an open auction whose lowest price halves after each epoch without bids. If only one party bids, it can buy the fees for almost nothing after a long quiet time ($44 for $20,956 after 20 quiet epochs; $1,301 for $19,607 on the old program). Not eligible.
- A trader who controls a market's price can lose money there on purpose to an own account, from a position opened before (#366, #398). Not eligible.
- RewardModule cannot sell fees for a token whose smallest unit is worth more than $1.
- Markets with a very low price: below 10,000 for price units x `maxMoveBps` ($0.002 at 5 bps) the price cannot move while positions are open. At the first such price ($0.001999 at 5 bps) anyone can wind the market down after `maxStaleness`, so holders can leave; this also works on an empty market at that price, with a tiny position. At lower prices the price stays frozen until the market is empty. The launcher refuses such markets.
- Funding below one K unit per update still rounds to zero: at 5 bps per 8 h and an update every slot, below $0.0144. A feed that publishes rarely pays less when the price is updated between its publications.
- Funding on oracle_adapter markets follows trades away from the mark. Without such trades only the base rate of the market is paid (set by the creator in `fundingCfg`, fixed for the market). A trade just before an update counts for the whole gap since the last update (over 30 slots at most $0.04 on $100,000). One update pays at most half of the largest price step, so a very long gap at a high funding cap can lose part of it.
- Funding on feed_relay markets: an update at which the source is further from the price than the largest step plus about 5 bp pays no funding. The relay carries it, but once the carry is full the rest is lost. Measured with the rate at the cap and an update every 30 slots: a source that jumps up and down by more than the step pays about 50%, one that keeps moving the same way 0.6%. With the rate at the cap and an update every slot (6 bp jumps, 5 bps), $0.01 pays nothing, $0.10 pays 86%, $1 pays 99.3%.
- After a bankruptcy the side that was cut is charged funding only in amounts that divide evenly, so it never pays more than the cap. For a cheap token this means less funding: cut to 1/10 at 5 bps per 8 h, with an update every slot, an oracle_adapter market pays 97% of the cap at $0.89 and nothing below $0.144; a very deep cut costs also at high prices (cut to 1/806 at $58: 80% of the cap). Whoever owes can update every slot to pay less. feed_relay carries the rest and pays it later as long as its carry has room; what comes after that is lost. While its source moves more than 5 bp between updates a cheap token pays less (cut to 1/10, 6 bp moves, an update every slot: $58 pays 99.9%, $1 86%, $0.03 nothing). Where the two sides do not divide evenly, the receiver gets a little less than the payer pays; the difference stays in the pool. It is under 0.1% at $58 with one side cut. With both sides cut and an update every slot it can be about two thirds of the payment for a token near $0.05 (in one run 2,610 paid, 990 received). Not eligible.
- On feed_relay markets the funding that the relay still carries belongs to the market, not to a position: who opens while it is full pays or receives it, at most the cap for 1,200 slots ($0.83 per $100,000 at 5 bps per 8 h, $16.67 at 100 bps). Never faster than the cap. Not eligible.
- A percolator_vault with open positions pays a leaving depositor only while the market price equals the source price. On a feed_relay market a held update can delay that, measured up to 368 slots (about 2.5 minutes) for a $0.01 token with a side cut to 1/100.
- Core refuses a price that puts the open interest of a market above 10^17 units of the quote token ($100 billion for a dollar token with 6 decimals). The price then stays, and after `maxStaleness` anyone can wind the market down.
- While someone keeps the price fresh, a holder needs a counterparty to close; the way out that needs nobody else is the wind-down, and it needs an old price.
- All trade fees go to the market's reward recipient. A trader who is that recipient pays no net fee for trades with themselves, so only the funding cap limits how far they can push funding on an oracle_adapter market.

## What operators must do
- Keeper: refresh falling positions and take over at least every 2.5% of price move (#384); prefer takeover accounts without an old-price position (percolator-oracle-keeper#585).
- Before a market with a reward module goes live, run a bidder that goes up to the market price in every epoch (#408).
- Run a second price process on another host with its own key and RPC provider (#387). If both share an RPC or an IP address, a rate limit stops both. Tested offline for adapter markets: one process is killed and prices stay inside the limit.
- Set `decaySlots` to 0 on oracle_adapter markets (#412). With decay on, whoever owes funding can lower the premium by updating every slot.
- Check `fundingCfg` of open oracle_adapter markets before an upgrade. The old adapter read only the cap from it; the new one also applies its base rate, deadband and decay from the first update on, and they cannot be changed later (deploy/backports/ours-412/README.md).
- Upgrade order: percolator first, then oracle_adapter and feed_relay. In the other order updates are refused, and after `maxStaleness` anyone can wind markets down.
- Upgrading a live program: first extend it by 10,240 bytes. The loader refuses smaller extensions, and every program of this release is 56 to 4,088 bytes larger than before (rehearsed on a local validator with all 14 programs, 24 Dec).
- The new buffer_tranche does not repair a false junior claim that the old one has already stored. The stored numbers cannot show it, because an honest loss leaves the same ones. So do not upgrade a tranche that holds deposits: open a new tranche on the new program and let depositors move.
- The upgrade is tested offline only: positions opened on the old release and finished on the new programs at 35 upgrade points (the six Core programs), relay markets upgraded with open positions in 12 cases, and all 14 programs with the real loader on a local validator. It was not run on devnet.

## Hashes
Core source fix412/rc @ 12f0f3232, lean-svm 24dcb46.

| Program | sha256 | bytes |
|---|---|---|
| percolator | fd9db8c63d8214c68efbeb9ab075af6703a406ba996c17badff74a5b386b9516 | 114,528 |
| oracle_adapter | d07239a61450397417c2e2d40001b350d6a480763f386e5281a139ab1d64c99c | 27,728 |
| reward_module | 02d536f010946e5459e013f019c017ce9d6feeedc5c049d375aa5068fee8ddb2 | 38,448 |
| insurance_module | 44cb24e7cdbf745e4bbe122c37ececf4c3fe41ad632b106c4b6af5bb799750b9 | 28,112 |
| oracle_amm_matcher | 406f95eeba75e8d5ec4a7a3119bb371cd283a510f203c31570a796db69e23ce6 | 35,600 |
| percolator_vault | 84040ad304aa09b585628d507ac0ec3d2c738322bc623a08c9c3c3589cf0fd00 | 63,456 |
| launcher | c913a53930d3295122e1c7f4f61d957011a15e85d2bf38790b639db0a7027997 | 76,928 |
| feed_relay | cbe15c027a767c0c9ebc6757fbb2b6ea98406a48702c39a0d7cc5e34e74726a9 | 56,936 |
| buffer_tranche | 5c8374a4539a40e190e0401c8348c56eedb92dfef852419a255a5784acad1e35 | 67,056 |
| position_custody | 52588f108716d20681d8519ba2d5cc5c64e572ab9aa06557dccf444bf9582908 | 57,320 |
| long_tail_vault | bb2fbf4d10d614b474726b80c85c61ad5639bd8673441d10c1b108f370eb0734 | 51,720 |
| earn_tranche | 6058e9e3a8cd547eec2769e6ff1360a8649c6ea94922601441e241d7e8cdc9bc | 89,592 |
| betagate | 7b42609cb05f61c587876a0716b24faf1bab3c257a32e17e99225e18cfc36665 | 15,776 |
| risk_controller | 7abe31dffae7fb0a0620ed54f11cbf802d9f300180a8f0fdfe20ad551693e475 | 102,008 |
