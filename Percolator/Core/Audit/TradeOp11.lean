import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerTransfer
import Percolator.Core.Audit.Trade
import Percolator.Core.Program

/-!
# Op 11 `Trade`: a trade between two signers

Accounts: the dex, the buyer's portfolio, the seller's portfolio, the buyer (signs), the seller (signs), then the
markets (`Passed`). Data: `[11]`, then per passed market
`[buyer only reduces, seller only reduces, quantity : u64, price : u64]` (`OrderLine`: `flag1`, `flag2`). The first
portfolio buys and the second sells, in every traded market.

Price 0 is the mark price. It is the one way to get out that a moving mark cannot spoil: with a stated price the mark
can move before the call lands, then one side pays a difference, and a payer needs more than that (4).

**What both signed is what happens**: the trade is `Call.fills`, one fill for each market with a quantity, exactly.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

accounts Accounts := dex, buyer, seller, buyerOwner, sellerOwner
svm_call Call accounts Accounts entry Percolator.Core.program opcode IxOp.trade
  records dex : Rec.Dex, buyer : Rec.Portfolio, seller : Rec.Portfolio passed markets : Rec.Market

namespace Call
variable (t : Call)

def keys : List Pubkey := t.markets.map (·.key)

def fills : List Fill := (traded t.keys t.ix).map fun o =>
  { market := o.market, buyer := t.buyer.key, seller := t.seller.key, qty := o.qty.toNat, price := o.price.toNat,
    buyerOnlyReduces := o.flag1, sellerOnlyReduces := o.flag2 }

/-- The successful call as one trade. -/
def deal : Deal := ⟨t.c, t.after, t.pid, t.dex.key, t.buyer.key, t.seller.key, t.fills⟩

def Happened : Prop := t.ok ∧ Sane t.c t.pid t.dex.key ∧ NotATokenProgram t.pid

/-- The accounts and the data: real accounts of one DEX, two different portfolios, each with its owner, the two owners
two different keys, both signing. Every passed market has to be writable only because the framework asks it: traded
ones are written, looked-at ones are not. This costs parallelism. -/
def Accounts : Prop :=
  t.buyer.key ≠ t.seller.key ∧ t.buyerOwner.key ≠ t.sellerOwner.key ∧
  (∀ k ∈ t.keys, k ≠ t.buyerOwner.key ∧ k ≠ t.sellerOwner.key) ∧
  t.buyer.writable ∧ t.seller.writable ∧ (∀ m ∈ t.markets, m.writable) ∧
  1 + 18 * t.markets.length ≤ t.ix.size ∧ DexOf t.c t.pid t.dex.key ∧
  PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧ PortfolioOf t.c t.pid t.dex.key t.seller.key ∧
  t.buyerOwner.signed ∧ t.buyer.before.owner = t.buyerOwner.key ∧
  t.sellerOwner.signed ∧ t.seller.before.owner = t.sellerOwner.key ∧
  Passed t.c t.pid t.dex.key t.buyer.key t.seller.key t.keys

/-- **What the program asks of a call**, as far as it can be said before the trade: every successful call meets it.
It is not enough for success: the money has to be there, after the trade (`CanTrade` is enough, sentence 17). -/
def Allowed : Prop :=
  t.Accounts ∧ t.fills.length ≤ 8 ∧ (∀ f ∈ t.fills, f.Fits t.c) ∧
  (∀ p ∈ [t.buyer.key, t.seller.key],
    -- 5: up to date elsewhere, and the losses that the trade books are covered
    Ready t.c p t.fills ∧ EightPlaces t.c p (t.fills.map (·.market)) ∧
    -- 4: who pays or opens has a young price everywhere
    (NeedsInitial t.c p t.fills ∨ 0 < (t.fills.map (·.cost t.c p)).sum → Priced t.c p))
end Call

/-- A successful call is allowed. -/
def OnlyIf : Prop := ∀ t : Call, t.Happened → t.Allowed

/-- What every successful call did (`Sentences`), with the consent of both (12). -/
def WhatItDoes : Prop := ∀ t : Call, t.Happened →
  Sentences t.deal [] ∧ Signed t.deal (.ours t.metas t.sg t.ix t.calls)

/-! ### It works -/

/-- 16. **Two owners who only reduce at the mark always can.** Both hold the quantity and are ready. Then the call
succeeds, however old the price is and however short they stay. Nothing is needed from anybody else.
It covers markets that a liquidation has cut. -/
def ReducingAtTheMarkWorks : Prop := ∀ (t : Call) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid →
  (∀ f ∈ t.fills, f.price = 0 ∧
    (f.qty : Int) ≤ -position t.c f.buyer f.market ∧ (f.qty : Int) ≤ position t.c f.seller f.market) → t.ok

/-- 17. **Every other trade works too** (`CanTrade`). In a market that a liquidation has cut,
rounding can make a position slightly larger, so a small cushion on the margin is asked there (`cushion`). While one
side has units and no contract left, nothing can be opened: `ClearPosition` ends that, and anybody may call it
(`Portfolio`, 14). Who is not `Fresh` refreshes first: after UpdatePortfolio a portfolio is
(`Proofs.Portfolio.refreshed_is_fresh`), so a refresh and the trade can go in one transaction. -/
def TradingWorks : Prop := ∀ (t : Call) (vault : Pubkey), t.Allowed → Sane t.c t.pid t.dex.key →
  VaultCovers t.c t.pid t.dex.key vault → LocalTxSetup t.c t.metas t.sg t.ix t.pid →
  CanTrade t.c t.buyer.key t.seller.key t.fills → t.ok

def Promises : Prop := OnlyIf ∧ WhatItDoes ∧ ReducingAtTheMarkWorks ∧ TradingWorks ∧ CreditIsThere

/-- The sentences are about something. Trades happen, at a price off the mark with a fee: both open, both close, and a
position is handed over; one call with "only reduce"; one that trades two markets; one trade that opens with exactly the
initial margins in cash afterwards, while the trader has an unpaid gain, which counts nothing; and
one of 16, all of whose conditions hold, where the buyer has less cash than their maintenance margins. -/
def PromisesNV : Prop :=
  (∀ part ∈ [Fill.bothOpen, Fill.bothClose, Fill.handedOver], ∃ t : Call, t.Happened ∧
    ∃ f ∈ t.fills, 0 < part f t.c ∧ f.price ≠ 0 ∧ f.price ≠ f.mark t.c ∧ 0 < (f.m t.c).tradeFeeBps) ∧
  (∃ t : Call, t.Happened ∧ ∃ f ∈ t.fills, f.buyerOnlyReduces) ∧
  (∃ t : Call, t.Happened ∧ 2 ≤ t.fills.length) ∧
  (∃ t : Call, t.Happened ∧ (∃ f ∈ t.fills, 0 < f.adds t.c t.buyer.key) ∧
    cash t.after t.buyer.key = initialMargins t.after t.buyer.key ∧
    cash t.after t.buyer.key < equity t.after t.buyer.key) ∧
  ∃ (t : Call) (vault : Pubkey), t.Happened ∧ VaultCovers t.c t.pid t.dex.key vault ∧
    LocalTxSetup t.c t.metas t.sg t.ix t.pid ∧ t.fills ≠ [] ∧
    cash t.c t.buyer.key < (portfolioAt t.c t.buyer.key).totalMm.toNat ∧ ∀ f ∈ t.fills, f.price = 0 ∧
      (f.qty : Int) ≤ -position t.c f.buyer f.market ∧ (f.qty : Int) ≤ position t.c f.seller f.market

end Percolator.Core.Audit.TradeOp11
