import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TransactionHandlerAccepted
import Percolator.MatcherRequest
import Percolator.Core.Audit.Trade
import Percolator.Core.Program

/-!
# Op 23 `TradeWithMatcher`: what it adds to a trade

Accounts: the dex, the taker's portfolio, the taker (signs), the maker's portfolio, the matcher program, the matcher's
account for this maker, the instructions sysvar (with it a matcher can see which instruction it runs in, so an order
book can refuse everybody but Core), then the markets (`Passed`). Data: `[23]`, then per passed market
`[only reduce, taker buys, largest quantity : u64, limit price : u64]` (`OrderLine`: `flag1`, `flag2`, `qty`, `price`).

A traded market needs a limit price, also for a seller; who accepts anything signs an extreme number.

The matcher is asked once, with `request`, and answers in its own account. The taker's limit is not told: the matcher
names its price, and Core refuses what is worse than the limit (`Asked`). All markets of one call or none.
WARNING: a matcher may fill each market anywhere from 1 unit to your quantity, so a ratio between markets is not
protected.
WARNING, for makers: your matcher can trade you into anything that 1 and 4 allow, and at any price when both only
close (after a long silence the mark lags, and that is then how anybody gets out). Whoever controls the matcher program
controls your portfolio's free money. A matcher that writes the number but not every quote leaves old quotes standing,
and the program cannot tell; they are still bound by 1, 4 and the taker's limits.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-! ### What the taker asks -/

/-- The taker's orders in the words of `Asked`. -/
def asked (os : List OrderLine) : List Request :=
  os.map fun o => ⟨o.market, o.flag2, o.flag1, o.qty.toNat, o.price.toNat⟩

/-- One fill for each traded market, at the size and price of the quote for it in the matcher's account `answer`: row
`j` of the request and quote `j` are about the `j`-th traded market. "Only reduce" is the taker's own: the maker's side
does whatever its positions give. -/
def fillsAt (taker maker : Pubkey) (os : List OrderLine) (answer : ByteArray) : List Fill := os.zipIdx.map fun (o, j) =>
  { market := o.market, buyer := if o.flag2 then taker else maker, seller := if o.flag2 then maker else taker,
    qty := (byteArrayReadU64 answer (MatcherAnswerAt.qty j)).toNat,
    price := (byteArrayReadU64 answer (MatcherAnswerAt.price j)).toNat,
    buyerOnlyReduces := o.flag2 && o.flag1, sellerOnlyReduces := !o.flag2 && o.flag1 }

/-! ### What the matcher is told -/

/-- So that a row of the request can say whether the price is young. -/
instance (c : Chain) (m : Rec.Market) : Decidable (Young c m) := by unfold Young; infer_instance

/-- The number that the answer to this call has to carry: one more than stood in the account before. So an answer that
was already standing there never passes: a matcher that writes nothing is refused. -/
def number (c : Chain) (ctx : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty ctx).data MatcherAnswerAt.number + 1

/-- One row of the request, all from the chain before the call. -/
def row (c : Chain) (maker : Pubkey) (o : OrderLine) : MatcherAsk :=
  let m := marketAt c o.market
  { takerBuys := o.flag2
    oldPrice := decide ¬(m.status = STATUS_ACTIVE ∧ Young c m)
    cut := decide ¬(m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort)
    makerSide := match legsIn c maker o.market with
      | l :: _ => l.side
      | [] => SIDE_FLAT
    makerContracts := UInt64.ofNat (position c maker o.market).natAbs
    marketId := m.marketId, qty := o.qty, mark := m.markPrice, bandBps := m.imBps - m.mmBps }

def request (c : Chain) (maker ctx : Pubkey) (os : List OrderLine) : MatcherRequest :=
  ⟨number c ctx, os.map (row c maker)⟩

/-- What the matcher is given: its own account to write, the maker's portfolio and the instructions sysvar to read.
Nobody's signature. -/
def given (ctx maker instructions : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(ctx, true, false), (maker, false, false), (instructions, false, false)]

/-- 14. **The matcher is called once**, with what `given` lists and `request` says. It always sees the maker's
portfolio, so it knows whom it trades for. -/
def CalledOnce (c : Chain) (calls : List CpiCall) (matcher ctx maker instructions : Pubkey)
    (os : List OrderLine) : Prop :=
  ∃ made, calls = [made] ∧ made.Is matcher (given ctx maker instructions) (request c maker ctx os).bytes

/-! ### What counts as an answer -/

/-- The account's data after the call is a good answer to `request`, as a matcher promises it
(`MatcherRequest.GoodAnswer`). Who owns the account is checked before the call (13). -/
def Answered (c : Chain) (maker ctx : Pubkey) (os : List OrderLine) (answer : ByteArray) : Prop :=
  MatcherRequest.GoodAnswer answer (number c ctx) os.length
    (MatcherRequest.row ⟨(request c maker ctx os).bytes.toArray⟩)

/-- Every quoted price is within the taker's limit. The matcher never sees the limit, so this is Core's side. -/
def WithinLimits (os : List OrderLine) (answer : ByteArray) : Prop := ∀ o ∈ os.zipIdx,
  let price := byteArrayReadU64 answer (MatcherAnswerAt.price o.2)
  if o.1.flag2 then price ≤ o.1.price else o.1.price ≤ price

/-- **The matcher answers well**: it accepts the call, and whatever it leaves, its account still has lamports and
holds a good answer within the limits that both can trade. A matcher that changes the length of its account is not
covered by 18. -/
def MatcherAnswers (cpi : VerifyCpiHandler) (c : Chain) (matcher ctx taker maker instructions : Pubkey)
    (os : List OrderLine) : Prop :=
  (c.acctOrEmpty ctx).executable = false ∧
  Accepts cpi matcher (request c maker ctx os).bytes (given ctx maker instructions) c ∧
  ∀ c₂, AfterCall cpi matcher (request c maker ctx os).bytes (given ctx maker instructions) c c₂ →
    let answer := (c₂.acctOrEmpty ctx).data
    (c₂.acctOrEmpty ctx).lamports ≠ 0 ∧
    Answered c maker ctx os answer ∧ WithinLimits os answer ∧ CanTrade c taker maker (fillsAt taker maker os answer)

/-- 5, for the maker: up to date BEFORE the call in all their markets, the traded ones too. A matcher sees settled
numbers of the portfolio that it trades for, and needs no check of its own for that. -/
def MakerWasUpToDate (d : Deal) : Prop := Fresh d.before d.b []

/-! ### The call -/

accounts Accounts := dex, taker, takerOwner, maker, matcher, ctx, instructions
svm_call Call accounts Accounts entry Percolator.Core.program opcode IxOp.tradeWithMatcher
  records dex : Rec.Dex, taker : Rec.Portfolio, maker : Rec.Portfolio passed markets : Rec.Market

namespace Call
variable (t : Call)

def keys : List Pubkey := t.markets.map (·.key)
def orders : List OrderLine := traded t.keys t.ix

/-- The trade of a successful call: what the matcher's account says. The program does not write that account. -/
def fills : List Fill := fillsAt t.taker.key t.maker.key t.orders t.ctx.new.data

/-- The successful call as one trade. -/
def deal : Deal := ⟨t.c, t.after, t.pid, t.dex.key, t.taker.key, t.maker.key, t.fills⟩

def Happened : Prop := t.ok ∧ Sane t.c t.pid t.dex.key ∧ NotATokenProgram t.pid

/-- The accounts and the data. The taker's owner signs; the maker signs nothing: its portfolio names the matcher
account, and the program that is asked is the one that owns that account. It is not a token program: Core never calls
one for a matcher, so no vault can be named as a matcher account. Core does not check that the matcher is a program:
Solana decides what can be called. The two owners are different. -/
def Accounts : Prop :=
  t.taker.key ≠ t.maker.key ∧ (∀ k ∈ t.keys, k ≠ t.takerOwner.key) ∧
  t.taker.writable ∧ t.maker.writable ∧ t.ctx.writable ∧ (∀ m ∈ t.markets, m.writable) ∧
  1 + 18 * t.markets.length ≤ t.ix.size ∧ DexOf t.c t.pid t.dex.key ∧
  PortfolioOf t.c t.pid t.dex.key t.taker.key ∧ PortfolioOf t.c t.pid t.dex.key t.maker.key ∧
  t.takerOwner.signed ∧ t.taker.before.owner = t.takerOwner.key ∧ t.maker.before.owner ≠ t.takerOwner.key ∧
  t.maker.before.matcherCtx = t.ctx.key ∧ t.ctx.key ≠ Pubkey.zero ∧
  t.ctx.old.owner = t.matcher.key ∧ t.ctx.old.lamports ≠ 0 ∧ MatcherAnswerAt.size ≤ t.ctx.old.data.size ∧
  t.matcher.key ≠ t.pid ∧
  t.matcher.key ≠ splTokenProgId ∧ t.matcher.key ≠ splToken2022ProgId ∧
  t.instructions.key = DslIxSysvar.sysvarInstructionsId ∧
  Passed t.c t.pid t.dex.key t.taker.key t.maker.key t.keys

/-- **What the program asks of a call before it asks the matcher**: every successful call meets it. -/
def Allowed : Prop :=
  t.Accounts ∧ t.orders.length ≤ 8 ∧
  -- a limit, in a market that has had its first price and is not resolved
  (∀ o ∈ t.orders, o.price ≠ 0 ∧ 0 < (marketAt t.c o.market).markPrice ∧
    ((marketAt t.c o.market).status = STATUS_ACTIVE ∨ (marketAt t.c o.market).status = STATUS_WINDDOWN)) ∧
  -- 5: the taker is up to date in the markets that are not traded, the maker in all
  Fresh t.c t.taker.key (t.orders.map (·.market)) ∧ Fresh t.c t.maker.key [] ∧
  EightPlaces t.c t.taker.key (t.orders.map (·.market)) ∧ EightPlaces t.c t.maker.key (t.orders.map (·.market))
end Call

/-- 13. A successful call is allowed: in particular the taker's owner signed, and the maker's owner chose this matcher
account and is somebody else. -/
def OnlyIf : Prop := ∀ t : Call, t.Happened → t.Allowed

/-- What every successful call did: the sentences of every trade, no more than was asked, and both gave their
consent. -/
def WhatItDoes : Prop := ∀ t : Call, t.Happened →
  Sentences t.deal [t.ctx.key] ∧ Asked t.deal (asked t.orders) ∧ Signed t.deal (.ours t.metas t.sg t.ix t.calls) ∧
  MakerWasUpToDate t.deal

/-- 14. The matcher is called once. -/
def AskedOnce : Prop := ∀ t : Call, t.Happened →
  CalledOnce t.c t.calls t.matcher.key t.ctx.key t.maker.key t.instructions.key t.orders

/-- 15. **Only a good answer to this very call counts.** -/
def OnlyGoodAnswers : Prop := ∀ t : Call, t.Happened →
  Answered t.c t.maker.key t.ctx.key t.orders t.ctx.new.data ∧ WithinLimits t.orders t.ctx.new.data

/-- 18. **A call succeeds if the matcher answers well** and both can afford the answer (`CanTrade`), as in 17: also in a
market that a liquidation has cut, with the same `cushion` and the same exception. -/
def AnsweredTradesWork : Prop := ∀ (t : Call) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid →
  MatcherAnswers t.cpi t.c t.matcher.key t.ctx.key t.taker.key t.maker.key t.instructions.key t.orders → t.ok

def Promises : Prop :=
  OnlyIf ∧ WhatItDoes ∧ AskedOnce ∧ OnlyGoodAnswers ∧ AnsweredTradesWork ∧ CreditIsThere

/-- The sentences are about something: a call that closes in one market and opens in another; one with "only reduce";
one that opens with exactly the initial margins in cash afterwards, while the taker has an unpaid gain, which counts
nothing; and one that meets everything that 18 asks for. -/
def PromisesNV : Prop :=
  (∃ t : Call, t.Happened ∧ (∃ f ∈ t.fills, 0 < f.bothClose t.c) ∧ ∃ f ∈ t.fills, 0 < f.bothOpen t.c) ∧
  (∃ t : Call, t.Happened ∧ ∃ o ∈ t.orders, o.flag1) ∧
  (∃ t : Call, t.Happened ∧ (∃ f ∈ t.fills, 0 < f.adds t.c t.taker.key) ∧
    cash t.after t.taker.key = initialMargins t.after t.taker.key ∧
    cash t.after t.taker.key < equity t.after t.taker.key) ∧
  ∃ (t : Call) (vault : Pubkey), t.Allowed ∧ Sane t.c t.pid t.dex.key ∧ 0 < tokens t.c vault ∧
    VaultCovers t.c t.pid t.dex.key vault ∧ LocalTxSetup t.c t.metas t.sg t.ix t.pid ∧
    MatcherAnswers t.cpi t.c t.matcher.key t.ctx.key t.taker.key t.maker.key t.instructions.key t.orders

end Percolator.Core.Audit.TradeOp23
