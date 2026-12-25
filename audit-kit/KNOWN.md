# Known on 25 December 2026, evening

Write your own ideas down first. Our worst bug was found by somebody who had not read a list like this.
Being fixed now unless it says otherwise. A new way to the same harm, or a fix that does not hold, is a finding.

## Controller and pools
- Op 23 (closing longs against shorts) is refused when the token's price is under the mark. One person on both sides can use it: a pool lost 28 to 37 % at 100 times the price. In every version up to c33.
- After a halt of the chain an old price counts as young, and a signed fill from before the halt can still land.
- A forced close and the owner's own wish on one seat get in each other's way: a partial close, a dropped price limit, a wish that keeps an old clock.
- A thin seat and a fall of 40 % cost a pool 3 to 4 %. Rows 1 to 7 of docs/closed-dex.md, up to 26 % with a keeper.
- Pushing the price of a token with little liquidity pays against a large pool. No rule removes it; size against depth does (docs/pool-orders.md).
- Our app makes markets whose funding never decays: one trade pins it on one side (#20, found by 0x-SquidSol).
- The upgrade key is one key on devnet and can lock or take the money.
- Upgrade and way back: controller first, then keeper and SDK; no way back while a forced close is open.

## Price servers
- Six orders that expire can stop fast fills for an hour when one server has no price.
- One bad server of three can lead every order and sign 0.5 % off.
- An order for a seat that a server does not know dies in it. An honest trader can be banned for a day when one node is a slot ahead.
- The feed for orders does not compare pools; one missed read cuts the size limit for a day.
- With the keeper away a pool can lose everything. #98 lets the servers do the keeper's work; off by default until it is reviewed.

## Keeper and price robots
- The mark moves on prices 61 to 150 slots old while the pool's stops wait for younger ones: 75 % lost when one robot is away in a pump.
- One wrong answer of a node: a slot far ahead, a short list, an older price, a clock set back.
- Fees and retries after 429; bursts at 240 requests a minute; small seats before large ones; false alarms.
- Jupiter's last price is taken as new. A missed read turns a two-pool market into a one-pool one.

## App, faucet, SDK
- Limits of the faucet and the registrar are used up although nothing was sent; one visitor can fill shared limits; charts and icons under a crowd.
- A bankrupt neighbour blocks a winner's way out of a market that is ending. A creator's gain is hidden in some lists.
- SDK: "not filled" and filled later when the node lies about the time; `send` hangs when the seat changed; the quickstart can leave money behind after a node that goes back in time, and signs a close at any price when the node lies.

## Not in this launch
BTC, ETH and SOL markets, limit and stop orders, mainnet, the old site on percolatorlaunch.com, `PositionCustody`, `BufferTranche`, `LongTailVault`, and Toly's own repositories.
