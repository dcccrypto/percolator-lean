# Every way the last fees and the last staker leave a market

One page, read off the code of Core, the InsuranceModule and the Launcher, for the program update of `buffer-end.md`. `e2e/litesvm/exits.ts` tries it in random orders on the real programs: stakes, trades, losses, gifts, payouts, requests, the end and the last claim, by three stakers.
After every step it compares the money with these rules to the unit; the way out is tried at the end, for everybody, in random order.

## Money: where it lies, how it gets in, how it gets out

| Pot | In | Out | Who can stop it |
|---|---|---|---|
| **Fees that wait** (`rewardAccrued`) | Trades. When the last gain is paid (Core 16 or 17): what the winners' pool has left over, and insurance that somebody gave. After that nothing more. | Launcher `Distribute` only, by anybody, in every status, all four parts or nothing. | Nobody for good. An account of the creator's that is frozen, closed or given away is refused (908); any other token account of theirs does, and anybody can make one (BE6). |
| **The buffer** | Stakes, only while the market is active. The 16 % of a payout, if the pool has 2,000 shares. Gifts, by anybody, at any time. | A debt that a broke account cannot pay (never after the resolve). The stakers' withdrawals. | Nobody. Core asks neither for the status nor for the price. |

The 16 % go to the creator's side instead **when the pool has fewer than 2,000 shares at that moment**: no pool, no stake yet, or everybody has left.
One exception: somebody gave the buffer $0.001 or more **before the first stake**. Then 2,000 shares or more are locked, and after everybody has left the 16 % still go into the buffer, where they cover losses and otherwise belong to nobody. A stranger can do that to a market without stakes for $0.002 (row BE8; with the line at 20,000 shares it took $0.02). After a gift of $0.001 one dollar staked before the fees come gets 99.8 % of them back. A launch that makes the first stake itself leaves no room for it.

A config that keeps (`market-end.md`, for a Core that takes no payment into the buffer of a resolved market) is different after the end: the 16 % are not paid into the buffer but kept for the stakers, `Distribute` needs data `[2, 1]`, and a staker leaves by `Leave`, which pays both parts.

## A staker: from every state there is a way out

Pay out first (`Distribute`; 909 means that nothing waits, and is no obstacle). Then only two cases are left:

| Your part of the buffer | Way out | In |
|---|---|---|
| less than one unit | Give the shares up and close the receipt. An open request does not matter. | one transaction |
| one unit or more | Ask, wait the pool's waiting time, pay out and withdraw. An open request that covers all shares goes on; else cancel and ask again. | the waiting time: on a launched market at least 1,500 slots, about 10 minutes; planned are 4,500, 18 to 30 minutes |

- If a loss comes while you wait and takes everything, you are in the first case. If a gift comes just before you give up, you are in the second one, for one more wait. After the resolve no loss can come, so a gift cannot send you back again.
- **While the market runs or winds down**, a request pays at most what the shares were worth when you asked, with their part of the fees that waited. That limit counts all fees that waited, not only the buffer's 16 % of them, so what comes in later is still yours up to it; above it, it goes to those who stay. Cancel and ask again to have all of it.
- Before the resolve somebody who has waited can leave in front of a loss that is there already but not booked: a broke account that nobody has closed yet. Then the other stakers bear it or, when nobody is left, the winners ($186.50 in a random run of #127). No program prevents it; closing broke accounts at once does.
- **When the market is resolved** the limit does not count any more. Everybody gets their shares' part, in any order. Where the pool program still counts it (Toly's, which a config that keeps is for, [market-end.md](market-end.md)): cancel and ask again.
- The market is closed, or made again: nothing was behind the shares (Core closes only an empty one). Give them up.

## What stays behind, and whose it was

| What | Whose, and how much | |
|---|---|---|
| The part of the locked shares | Nobody's: 1,000 shares of the first stake ($0.001), and one for each unit that somebody gave before the first stake. They own their part of whatever comes in: a millionth of $1,000 when the first stake is $1,000; half in a pool of 2,000 shares. After a gift of $0.001 before the first stake 2,000 shares are locked: when everybody has left then, the buffer is still paid, and all of it is nobody's (BE8). | by design; with the gift a known limit |
| A part of fees that waited while others had the stakes | Whoever stakes just before a payout gets their shares' part of it, asks at once and leaves after the wait. Those who were in before get that much less. The more often `Distribute` is called, the less there is to take (`launcher-known-limits.md`, 8a). | known limit |
| What the limit held back from the last one, if they leave **before** the resolve | Theirs. They were told, and could cancel and ask again. As long as the market runs it still covers losses. | known limit |
| Fees that nobody paid out before the last one left | The last one's 16 %; they go to the creator's side. | the app has to pay out in front (`buffer-end.md`) |
| Gifts to a buffer without stakes | The giver's; and from $0.001 on, once somebody has staked, the creator's 16 % as soon as nobody has a stake any more (BE8). | known limit |
| The rent of the market account, as much as was paid in (0.0038 SOL with `core2/create.ts`), if the buffer keeps one unit or more | The creator's. That is so after every stake, and after any gift. A market of a config that keeps is never closed, and its rent stays for good ([market-end.md](market-end.md)). | known limit |

## Cases that were open

| Case | Who lost what | Now |
|---|---|---|
| Resolved before the fees were paid out | stakers, 16 % of what waited | closed (BE1) |
| One unit left after a loss | later stakers, the pool for good | closed (BE2) |
| Given up while fees wait | the staker, their part | closed (BE3) |
| Asked while fees wait | the staker, their part | closed (BE4) |
| Asked, then the market ended, with fees that came in between or only with the last claim | the last staker, 16 % of those fees ($80 of $500 in the test) | closed (BE5): no limit after the resolve |
| Whoever was first in gives the buffer money, so that shares are dear, and leaves with 95 % of it | those who stay, all later fees, to the creator's side: $1,000 lent and $50 spent shut out stakes of up to $949 | closed (BE7): the line is at 2,000 shares instead of 20,000. Now shutting out one stake costs at least as much as it is worth, and a few cost nearly that (each one's rounding takes less than a share off). Only for many stakes that each round down to one share it can be nearly nothing (with two shares each it is still half): what their rounding costs them goes to whoever is in, and that is he. 999 stakes of one share each, worth $100 to $200, are shut out for $99.90 if his own first stake was just over $0.001, for $9.19 if it was $0.011, for $1.09 if it was $0.101; he has to lend $100, $1,100 and $10,100 for it (`buffer-model.ts`, MANY); one more share ends it. |
