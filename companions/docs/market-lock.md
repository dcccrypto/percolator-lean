# Locked market: a creator gives up his rights

Program: RiskController op 23 `Lock` (`Companions/RiskController.lean`). Client: `lock`, `creatorPowers` in `client/risk.ts`. Tests: `e2e/rw/lock.ts`. Proofs: `Companions/LockVerify.lean`.

## What it does

`Lock` `[rcfg(W), who(S)]`, data `[23, 0 x7, stay u64 @8]`. `who` is the dial setter (`riskAuth`), or the report key where there is no dial setter.

- Both keys in the pool's cfg become zero. SetDials and Report are refused from then on (1028), and no instruction puts a key back.
- `stay` is a unix second. Before it, LpWithdraw is refused (1019) while the market is ACTIVE. 0: none. 2^64-1: until the market ends. Only the LP authority may set one, and in a
  locked pool only a later one (else 1023). When the market is winding down, resolved or closed, the money is free.
- A loss buffer deposit is Toly's module and is not covered. Its 4,500 slot wait stays the only rule.

## How to read it

Bytes 136 to 167 and 200 to 231 of the cfg are all zero: locked. Then bytes 424 to 431 are `stay`. `creatorPowers` also checks that the cfg is the pool of this market and
creator (its address), and that the creator is not the guardian of the market's relay account. It throws if an account is not the right one: show no badge then.

## What it does not mean

- We can still replace the programs with our upgrade key, and that can undo a lock. We can halt a market's price.
- It says nothing about the token itself: who can mint or freeze it, who holds it, what it is worth.
- The creator still gets his share of the fees, can trade, and can close his own positions.

## What is proven, tested, assumed

- Proven, about the compiled functions: SetDials and Report need a key that is not zero, and its signature; Lock leaves both fields zero, and the time never falls; LpWithdraw from a
  locked pool on an ACTIVE market needs a clock at or past the time.
- Tested, on the real programs: every instruction number signed by the creator leaves the keys, the time and the dials as they were; trading, prices, exits and wind-down go on.
- A check of the text (`ci/check-lock-fields.py`): only InitRisk and Lock write the three fields.
- Assumed: the runtime lets only the owner program write an account; the clock sysvar is right.
