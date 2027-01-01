# Design note: orders priced by a later post (built in another form)

Built since as `docs/pool-orders.md`: the order is signed off chain and filled in one transaction at the first price made after it. This note is the older idea.

The open gate (`docs/risk-spec-2.11.md`) stops orders at a mark that is behind the last price on chain. It cannot stop somebody who knows the next price
before it is posted. With pushers that post an average of 15 to 30 s this is worth most of a jump (`e2e/rw/usermarket.ts`, rows `J2`: 2.7 % of the
order at a jump of 3 % with a spread of 0.2 %). A wider spread helps only if it is as wide as the jump.
On Pyth markets the same holds between two posts: with a post every 20 s the pool still loses 25 to 40 % in a modelled week (`docs/risk-known-limits.md`,
point 2).

**Idea.** The order is written down first and filled later, at a price that did not exist when it was written.
1. `Ask` (signed by the trader): an account holds side, size, worst price, the slot, and a deposit for the filler.
2. `Fill` (anybody): needs a source price whose window began after the slot of `Ask`. For Pyth: publish time later than that of the slot. For pushers:
   the whole averaging window later, so at least 30 s; a time-weighted price cannot be used sooner without giving part of the jump away.
3. The same band as today between mark and that price. Not filled within N slots: anybody closes it and the deposit goes back.

**What has to be decided.**
- Core's Trade wants the owner's signature. A later fill by somebody else needs Core's delegate or a session key, or the trader signs twice.
- `Ask` must not be free to cancel after the price is known, or it is an option on the pool. Either no cancel, or a fee of at least the spread.
- Money may be gone at the fill: the order is then refused and the fee kept.
- Closing stays as it is: at once, at the mark.

**Cost to users:** 30 s and more to open in a market on pushers, about 1 to 3 s on Pyth. Until it exists, markets of volatile tokens need a wide spread and a
small cap.
