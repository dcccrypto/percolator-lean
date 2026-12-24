# The fast lane: a price and the mark in one transaction

**What it is.** Two of our pushers sign one transaction. It brings their two prices, FeedRelay checks them and moves the mark, all at once and as often as a slot.
Without it the mark can only follow a Pyth account, whose times are whole seconds.

**FeedRelay op 8 `FastCrank`** (`client/feedrelay.ts` `fastCrank`). Refused unless:

| rule | code |
|---|---|
| two different live keys of the source's pusher set signed, and the set wants exactly two | 986 |
| the registrar has opened the lane for this source | 985 |
| the prices differ by at most 15 bps | 987 |
| the time is newer than the last one and not older than the Pyth price, at most 30 s ahead, landed within 12 slots of the slot that the signers saw | 988 |

The mean of the two is held within a band round the fully verified Pyth price, then the mark takes its usual limited step. `Crank` (op 3) refuses a Pyth price that
is older than the last fast one (984), so nobody can pull the mark back.

**FeedRelay op 9 `SetFast`**: the registrar opens or shuts the lane for a source, band at most 200 bps, 0 = shut. Shut by default.

**The pool's price check** (RiskController `FeedCheck`) compares the mark with the newer of the two prices; a fast price counts for 25 slots.

**When it stops.** Nothing to switch: the next Pyth price that is newer than the last fast one moves the mark again. Until then openings are refused after 25 slots,
closing works.

**A token without a Pyth feed.** Two `Post`s and `FastCrank` fit one transaction. The mark goes on following PushFeed's limited price; the pair's own price is only
kept in the relay's cfg. After a jump the limited price sets out one transaction later, because the first of the two posts still meets the old median.

**Cost.** One market 4,753 units; three markets 13,524 units and 940 bytes. Two signatures, 10,000 lamports. The check of the pool: 1,291 units.

**What the band is worth** if two of three keys are stolen (`e2e/rw/fastlane.ts`, section `stolen`), gain per round trip of the size: band 25 bps 20 bps, 50: 70,
100: 170, 200: 371. Use 25 to 50.

**Steps.** For a jump of 100 bps or more a price in every second slot is as fast as one in every slot: the relay takes a full step every second slot.

Proved (`Companions/FastLaneVerify.lean`): the target is inside the band, it is the mean when that is inside, one wrong key moves it by at most half of what the
two may differ, source times never go back. The program's checks are written one comparison at a time; that they are the same as the proved functions is tested, not proved.

Before use on real money: a council, and pushers on two machines run with separate keys. No account changes; markets of version 3 relays can use it after the upgrade.
