# Known on 26 December 2026, 01:00 London

Write your own ideas down first. Our worst bug was found by somebody who had not read a list like this.
Being fixed now unless it says otherwise. A new way to the same harm, or a fix that does not hold, is a finding.

## Controller and pools (c34e)
Fixed in c34e, please try to break the fix: closing longs against shorts (op 23) was refused when the price was under the mark; an old price counted as young after a halt of the chain; a stranger could put off the owner's close for ever.
Left as they are, small:
- An expired wish of the owner can still be carried out beside a close by the pool. SetKey on a Pyth market counts the wrong wait.
- Four posts of the price robots that disagree: the mark still moves for a while when ops 16, 22 and 23 already wait.
- A thin seat and a fall of 40 % cost a pool 3 to 4 %. Rows 1 to 7 of docs/closed-dex.md, up to 26 % with a keeper.
- Pushing the price of a token with little liquidity pays against a large pool. No rule removes it; size against depth does (docs/pool-orders.md).
- Our app makes markets whose funding never decays (#20, found by 0x-SquidSol). The app is being changed.
- The upgrade key is one key on devnet and can lock or take the money. Upgrade: controller first, then keeper and SDK; no way back while a forced close is open.

## Price servers
- **Open, high:** a stranger's bad orders take the places of somebody else's seat, and that person's fast orders are refused. Closing on chain works.
- **Open, high:** with the safeguard on (#98), the servers move the mark on prices that are too old for the pool's own stops.
- One bad server of three can lead orders. Orders that fail on purpose can wear out limits or strike an honest server off. Bans that hit the wrong person or can be dodged.
- A pool added while the servers run is not watched at once.

## Keeper and price robots
- A keeper that has just started may close the wrong side first. A winner with a leftover wish is skipped for up to 150 slots.
- One wrong answer of a node: a slot far ahead, a short list, an older price, a clock set back.
- Fees and retries after 429; bursts at 240 requests a minute; small seats before large ones; false alarms.
- Jupiter's last price is taken as new. A missed read turns a two-pool market into a one-pool one.

## App, faucet, SDK
- Limits of the faucet and the registrar are used up although nothing was sent; one visitor can fill shared limits; charts and icons under a crowd.
- A bankrupt neighbour blocks a winner's way out of a market that is ending. A creator's gain is hidden in some lists.
- SDK: "not filled" and filled later when the node lies about the time; `send` hangs when the seat changed; the quickstart can leave money behind after a node that goes back in time, and signs a close at any price when the node lies.

## Not in this launch
BTC, ETH and SOL markets, limit and stop orders, mainnet, the old site on percolatorlaunch.com, `PositionCustody`, `BufferTranche`, `LongTailVault`, and Toly's own repositories.
