import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Proofs.TradeExamples
import Percolator.Core.Proofs.TradeRunsOk
import Percolator.Core.Proofs.KernelRecords

/-!
# Op 11: the chain of the example, and the calculation on it

A buyer and a seller trade in two markets and look at a third, at prices off the mark, with a trading fee.

- Market A (key 11): the buyer is short 1, the seller long 1; the buyer buys 2. Both close 1, both open 1.
- Market B (key 12): the buyer is short 1, the seller has nothing; the buyer buys 1 and only reduces. It is handed over.
- Market C (key 13): the buyer has an unpaid gain of 20 that the market can pay. It is only passed.

The buyer has 8 of cash. He gets 1.1 in market A and 1 in market B, because he buys below the mark, and pays a fee of
0.1. That leaves 10, exactly the initial margin afterwards. The gain of 20 counts nothing towards it.

The kernel evaluates the whole calculation once, in `checked`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.TradeExamples

/-- The dex's token account. It holds what the records owe: 8 of the buyer, 105 of the seller, 20 of market C. -/
def vault : ChainAcct := ⟨key 14, splTokenProgId, 1, ⟨⟨blank 64 ++ u64 133000000 ++ blank 93⟩⟩, false⟩

def chain : Chain := WitnessAuto.mkChain 1
  [dex, vault, buyer, seller, market 11 1 1000000 1000000 2 0 0, market 12 2 1000000 1000000 2 0 0,
    market 13 3 0 0 1 20000000 20000000]

def data : ByteArray := ⟨⟨[IxOp.trade] ++ order 0 2000000 99450000 ++ order 1 1000000 99000000 ++ order 0 0 0⟩⟩

def metas : List TxAccMeta :=
  [⟨key 10, false⟩, ⟨key 20, true⟩, ⟨key 21, true⟩, ⟨key 30, false⟩, ⟨key 31, false⟩, ⟨key 11, true⟩,
    ⟨key 12, true⟩, ⟨key 13, true⟩]

def signers : List Pubkey := [key 30, key 31]


/-! ### The call, and what it gives -/

open LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Impl.Trade (call)
open Percolator.Core.Audit.TradeText (cash)
open LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelRead Percolator.Core.Proofs.KernelRecords

def trade : Call where
  c := chain
  pid := key 1
  sg := signers
  ix := data
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

def inputs : Inputs (Fin 5) :=
  trailingInputs chain metas signers data (key 1) (prefixIndex 5 (by decide : 5 ≤ metas.length)) 5

/-- The first pass, with reads that the kernel can run. -/
def beforeFast : { f : Inputs (Fin 5) → UInt64 →
    Except UInt64 (OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St) //
    ∀ x slot, OfferCall.before call x slot = f x slot } := by
  refine ⟨?f, fun x slot => ?is⟩
  case is =>
    kernel_call [call, Impl.Trade.reads, Impl.TradeRecords.marketAsk, Impl.TradeRecords.position, Impl.Trade.order]

/-- The second pass, likewise. -/
def afterFast : { f : Inputs (Fin 5) → Inputs (Fin 5) → OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St →
    Except UInt64 (List (Pubkey × ByteArray)) // ∀ x y b, OfferCall.after call x y b () = f x y b } := by
  refine ⟨?f, fun x y b => ?is⟩
  case is =>
    kernel_call [call, Impl.Trade.reads, Impl.Trade.perAnswer, Impl.TradeRecords.atEnd, Impl.TradeRecords.topUp,
      Impl.TradeRecords.market, Impl.TradeRecords.position, Impl.Trade.order]

/-- The new data of the written accounts, computed. -/
def written : Option (List (Pubkey × ByteArray)) :=
  match beforeFast.1 inputs chain.slot with
  | .error _ => none
  | .ok b => (afterFast.1 inputs inputs b).toOption

def accounts : List ChainAcct :=
  [dex, vault, buyer, seller, market 11 1 1000000 1000000 2 0 0, market 12 2 1000000 1000000 2 0 0,
    market 13 3 0 0 1 20000000 20000000]

/-- The chain with the new data. -/
def afterOf (o : List (Pubkey × ByteArray)) : Chain :=
  WitnessAuto.mkChain 1 (accounts.map fun a => { a with data := (o.lookup a.key).getD a.data })

def good (o : List (Pubkey × ByteArray)) : Bool :=
  o.map Prod.fst = [key 11, key 12, key 20, key 21] && exactFast.1 (afterOf o) (key 20)

theorem checkedB : written.any good = true := by decide +kernel

/-- The call succeeds as a calculation, writes these four accounts, and leaves the buyer with exactly the initial margins
in cash, next to an unpaid gain. -/
theorem checked : ∃ o b, OfferCall.before call inputs chain.slot = .ok b ∧
    OfferCall.after call inputs inputs b () = .ok o ∧ o.map Prod.fst = [key 11, key 12, key 20, key 21] ∧
    cash (afterOf o) (key 20) = TradeText.initialMargins (afterOf o) (key 20) ∧
    cash (afterOf o) (key 20) < TradeText.equity (afterOf o) (key 20) := by
  obtain ⟨o, some, is⟩ : ∃ o, written = some o ∧ good o = true := by
    cases e : written with
    | none =>
      have := checkedB
      rw [e] at this
      cases this
    | some o =>
      have := checkedB
      rw [e] at this
      exact ⟨o, rfl, this⟩
  obtain ⟨keys, less⟩ := Bool.and_eq_true_iff.mp is
  have is := And.intro (of_decide_eq_true keys) (of_decide_eq_true ((exactFast.2 ..).trans less))
  unfold written at some
  cases first : beforeFast.1 inputs chain.slot with
  | error _ => rw [first] at some; cases some
  | ok b =>
    rw [first] at some
    cases last : afterFast.1 inputs inputs b with
    | error _ =>
      dsimp only at some
      rw [last] at some
      cases some
    | ok out =>
      dsimp only at some
      rw [last] at some
      cases some
      exact ⟨o, b, (beforeFast.2 ..).trans first, (afterFast.2 ..).trans last, is⟩

theorem ok : trade.ok := by
  obtain ⟨o, b, before, after, -⟩ := checked
  exact Percolator.Core.Proofs.TradeRuns.attempt_ok trade (by decide) (by decide +kernel) (by decide +kernel)
    (b := b) before (out := o) after

end Percolator.Core.Audit.TradeOp11.Example
