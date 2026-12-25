import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Never

/-! # A closed DEX: who can be in it

Over the same histories as the page of what never happens: whatever anybody does, other programs included. A DEX is
closed if its byte 7 (`Rec.Dex.closed`) is not 0. Op 0 sets it when it makes the DEX. If the key of the DEX is an
address that only one program signs for, then that program decides about every portfolio in it.

Not said here: what that program does. And a closed DEX does not make a price right or a trader solvent. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.ClosedDex

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions

def Closed (c : Chain) (dex : Pubkey) : Prop := (dexNow c dex).closed ≠ 0

/-- `e` is an Op 5 that the DEX's own key signed, with the account `p` in it. -/
def LetIn (dex p : Pubkey) (e : TxEntry) : Prop := ∃ metas sg data calls, e = .ours metas sg data calls ∧
  byteArrayRead data 0 = IxOp.initPortfolio ∧ p ∈ metas.map (·.key) ∧ dex ∈ sg

/-- **1. Only Op 5 makes a portfolio, and in a closed DEX only if the DEX's own key signs.** No other call of the
    program and no other program makes one, in any DEX. -/
def OnlyItsKeyLetsIn : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (e : TxEntry),
  Next dep dex c e c' → ¬ PortfolioOf c dep.progId dex p → PortfolioOf c' dep.progId dex p →
  (∃ metas sg data calls, e = .ours metas sg data calls ∧ byteArrayRead data 0 = IxOp.initPortfolio) ∧
  (Closed c dex → LetIn dex p e)

/-- **2. A closed DEX stays closed, and an open one open.** So nobody can be let in first and the door shut later. -/
def ClosedForGood : Prop := ∀ (dep : Deployment) (dex : Pubkey) (c c' : Chain) (e : TxEntry), Next dep dex c e c' →
  DexOf c' dep.progId dex ∧ (Closed c' dex ↔ Closed c dex)

/-- **3. Every portfolio in a closed DEX was let in by its key.** From the first moment of the program: the history
    holds an Op 5, signed by the DEX's key, that names this account. -/
def EverybodyWasLetIn : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (first c : Chain) (history : List TxEntry),
  dep.entrypoint = Percolator.Core.program → dep.progId ≠ systemProgId →
  (∀ k, (first.acctOrEmpty k).owner ≠ dep.progId) → HistoryPath (EntryStep dep) first history c →
  Closed c dex → PortfolioOf c dep.progId dex p → ∃ e ∈ history, LetIn dex p e

/-- **4. No position without a portfolio.** `ps` are portfolios of the closed DEX, and each of them was let in. Every
    market of the DEX counts exactly the units and the positions that they hold (`Exact.Counted`), nothing else. -/
def EveryPositionIsOfSomebodyLetIn : Prop := ∀ (dep : Deployment) (dex : Pubkey) (first c : Chain)
    (history : List TxEntry),
  dep.entrypoint = Percolator.Core.program → dep.progId ≠ systemProgId →
  (∀ k, (first.acctOrEmpty k).owner ≠ dep.progId) → HistoryPath (EntryStep dep) first history c → Closed c dex →
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf c dep.progId dex p ∧ ∃ e ∈ history, LetIn dex p e) ∧
    ∀ k, MarketOf c dep.progId dex k → Exact.Counted c ps k

/-- **The door does open and shut.** An Op 5 in a closed DEX that its key signed works, and there is one that is refused
    and differs only in this: the key did not sign. -/
def BothWays : Prop := ∃ d e : Cranks.NewPfl, d.dex.before.closed ≠ 0 ∧ d.ok ∧ ¬ e.ok ∧ e.c = d.c ∧ e.pid = d.pid ∧
  e.ix = d.ix ∧ e.metas = d.metas ∧ d.sg = d.dex.key :: e.sg

end Percolator.Core.Audit.ClosedDex
