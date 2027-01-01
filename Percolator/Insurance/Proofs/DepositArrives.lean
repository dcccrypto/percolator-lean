import LeanSVM.Verify.DslCalleeCompRouterInv
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.Program
import Percolator.Insurance.Proofs.DepositPromises
import Percolator.Insurance.Proofs.WithdrawArrives

/-!
# Percolator.Insurance.Proofs.DepositArrives

Op 1 `Deposit`: sentence 7 of `Audit/InsuranceDeposit.lean`. The call ran one instruction of Percolator Core, and Core's
own promises (`Core/Audit/PayIn.lean`) say what that instruction did.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositArrives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Audit (marketAt MarketOf)
open Percolator.Core.Audit.PayIn (Goal)
open DepositAllowed DepositPromises WithdrawArrives

/-- Core's name for the money of this kind of pool. -/
def goalOf : PoolKind → Goal
  | .insurance => .insurance
  | .buffer => .buffer

/-- One instruction of Core with the accounts and data of the payment. -/
theorem coreTakes (kind : PoolKind) {core dex market owner source mint vault token : Pubkey} {amount : UInt64}
    {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program ((goalOf kind).op :: u64ToLeBytes amount)
      [(dex, false, false), (market, true, false), (owner, false, true), (source, true, false), (mint, false, false),
        (vault, true, false), (token, false, false)] c c') :
    Transferred c c' (Percolator.Rec.Dex.readBytes (c.acctOrEmpty dex).data).quoteMint source vault owner amount ∧
    mint = (Percolator.Rec.Dex.readBytes (c.acctOrEmpty dex).data).quoteMint ∧
    vault = (Percolator.Rec.Dex.readBytes (c.acctOrEmpty dex).data).vaultPda ∧
    c'.acctOrEmpty market = { c.acctOrEmpty market with data := (c'.acctOrEmpty market).data } ∧
    (c'.acctOrEmpty market).data.size = (c.acctOrEmpty market).data.size ∧
    (c.acctOrEmpty market).data.size = Percolator.Rec.Market.size.toNat ∧
    (cashIn kind (marketAt c market)) + amount.toNat < 2 ^ 64 ∧
    (goalOf kind).Got (c.acctOrEmpty market).data (c'.acctOrEmpty market).data amount ∧
    MarketOf c' core dex market ∧ c'.acctOrEmpty dex = c.acctOrEmpty dex := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, rfl⟩ := ran
  obtain ⟨amountIs, long, byte⟩ := askedIs data
  let d : Percolator.Core.Audit.PayIn.Call (goalOf kind) :=
    ⟨c, core, signers, ix, metasOf [(dex, false, false), (market, true, false), (owner, false, true),
        (source, true, false), (mint, false, false), (vault, true, false), (token, false, false)],
      inner, linked, returns, (by decide : 7 ≤ 7), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := run
  have ok : d.ok := ⟨post, entry⟩
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [entry]
  have allowed := Percolator.Core.Audit.PayIn.allowedOfOk (goalOf kind) d ok
  obtain ⟨_, distinct, _, _, _, _, _, takes, _, vaultIs, mintIs, _, _, _, _, room⟩ := allowed
  have sized : (c.acctOrEmpty market).data.size = Percolator.Rec.Market.size.toNat := by
    cases kind
    all_goals exact takes.1.2.2.1
  have paid := (Percolator.Core.Audit.PayIn.tokensArrive (goalOf kind) d ok).2.2.2
  obtain ⟨got, ⟨live, only, size⟩, still, _⟩ := Percolator.Core.Audit.PayIn.goalGetsIt (goalOf kind) d ok
  have stays : (d.after.acctOrEmpty market).lamports ≠ 0 := by
    intro none
    exact live ((congrArg (·.lamports) only).symm.trans none)
  have new : d.goal.new = d.committed.acctOrEmpty market := d.after_survivor ok stays
  rw [show d.amount = amount from amountIs] at paid room got
  rw [new] at only size got still
  rw [← committed]
  have market' : MarketOf d.committed core dex market := by
    cases kind
    all_goals exact ⟨still.1.2.1, still.1.2.2.1, still.1.2.2.2, still.2.1⟩
  have dexStays : d.committed.acctOrEmpty dex = c.acctOrEmpty dex := by
    refine (Percolator.Core.Audit.PayIn.nothingElseChanges (goalOf kind) d ok).1 dex fun changed => ?_
    have apart := (List.nodup_cons.mp distinct).1
    change dex ∈ [market, source, vault] at changed
    change dex ∉ [market, owner, source, mint, vault, token] at apart
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at changed apart
    rcases changed with same | same | same
    · exact apart.1 same
    · exact apart.2.2.1 same
    · exact apart.2.2.2.2.1 same
  refine ⟨paid, mintIs, vaultIs, only, size, sized, ?_, got, market', dexStays⟩
  have held : cashIn kind (marketAt c market) = ((goalOf kind).holds d.goal.old.data).toNat := by
    cases kind
    all_goals rfl
  rw [held]
  exact room

theorem linkedRun (d : Audit.Deposit) (ok : d.ok) :
    RanLinked d.linked d.cpi (Handler.entry deposit getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls := by
  have count : d.metas.length = 10 := (did d ok).1.1.1
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  rw [d.at_start (Attempt.Routes.of_rows dispatch_rows row (by decide))] at run
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked,
    (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2, committed, calls.symm⟩

/-- One instruction of Core ran on what the accounts held before the deposit. The accounts that it may write to (not the
dex) hold afterwards what it left there. -/
theorem coreRan (d : Audit.Deposit) (ok : d.ok) (deployed : d.CoreIsDeployed) :
    ∃ c₀ after, CalleeRan d.core.key Percolator.Core.program d.request d.asked c₀ after ∧
      (∀ k ∈ [d.dex.key, d.mkt.key, d.src.key, d.vault.key], Same (d.c.acctOrEmpty k) (c₀.acctOrEmpty k)) ∧
      ∀ k ∈ [d.mkt.key, d.src.key, d.vault.key],
        (after.acctOrEmpty k).data.size = (c₀.acctOrEmpty k).data.size → (c₀.acctOrEmpty k).data.size ≤ 1024 →
          Same (d.committed.acctOrEmpty k) (after.acctOrEmpty k) := by
  obtain ⟨may, _⟩ := did d ok
  obtain ⟨count, distinct, _, v, new, read, computed⟩ := ((allowed_iff d).mpr may).1
  obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2.2.2
  obtain rfl : new = plan d := ((price_iff d new).mp computed).2.2.2.2.2
  have all := Handler.accepted_all deposit (safe _) (bounded _) sized (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl d.fits (linkedRun d ok) d.enough read computed rfl
    deployed.1
  dsimp only at all
  rw [data_eq] at all
  obtain ⟨c₁, c₀, after, wrote, same, run, holds⟩ := all.ran deployed
  have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
  have untouched (k : Pubkey) (member : k ∈ [d.dex.key, d.mkt.key, d.src.key, d.vault.key]) :
      c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others _ fun written => ?_
    change k ∈ [d.key 0, d.key 1] at written
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member written
    rcases member with rfl | rfl | rfl | rfl
    all_goals
      rcases written with is | is
      all_goals exact different _ _ (by decide) is
  have start (k : Pubkey) (member : k ∈ [d.dex.key, d.mkt.key, d.src.key, d.vault.key]) :
      Same (c₀.acctOrEmpty k) (d.c.acctOrEmpty k) := by
    have passed : ∃ w, (k, w, false) ∈ d.asked := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact ⟨false, by simp [Audit.Deposit.asked]⟩
      all_goals exact ⟨true, by simp [Audit.Deposit.asked]⟩
    obtain ⟨_, listed⟩ := passed
    have is := same_of (same _ listed)
    rw [untouched k member] at is
    exact is
  refine ⟨c₀, after, run, fun k member =>
    ⟨(start k member).1.symm, (start k member).2.1.symm, (start k member).2.2.symm⟩, fun k member unresized small => ?_⟩
  have among : k ∈ [d.dex.key, d.mkt.key, d.src.key, d.vault.key] := .tail _ member
  have writable : (k, true, false) ∈ d.asked := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals simp [Audit.Deposit.asked]
  have size : (c₀.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size :=
    congrArg ByteArray.size (start k among).2.2
  refine same_of (holds k false writable ?_ ?_)
  · rw [untouched k among, unresized, size]
  · rw [untouched k among, ← size]
    exact Nat.le_trans small (by decide)

/-- The market is still there afterwards, and still belongs to the same dex. -/
theorem marketStays (d : Audit.Deposit) (ok : d.ok) (deployed : d.CoreIsDeployed) :
    MarketOf d.committed d.core.key d.dex.key d.mkt.key := by
  obtain ⟨c₀, after, run, same, holds⟩ := coreRan d ok deployed
  have request : d.request = (goalOf d.kind).op :: u64ToLeBytes (byteArrayReadU64 d.ix 1) := by
    unfold Audit.Deposit.request Audit.Deposit.kind
    split
    all_goals rfl
  rw [request] at run
  obtain ⟨-, -, -, -, size, sized, -, -, market, -⟩ := coreTakes d.kind run
  have new := holds d.mkt.key (.head _) size (by
    rw [sized]
    decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [new.1]
    exact market.1
  · rw [new.2.2]
    exact market.2.1
  · rw [new.2.2]
    exact market.2.2.1
  · unfold marketAt
    rw [new.2.2]
    exact market.2.2.2

theorem moneyArrives : Deposit.TheMoneyArrives := fun d ok deployed => by
  obtain ⟨may, _⟩ := did d ok
  have mint : d.pool.before.quoteMint = d.mint.key := by
    obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, mint, _⟩, _⟩, _⟩ := may
    exact mint
  obtain ⟨c₀, after, run, same, holds⟩ := coreRan d ok deployed
  have request : d.request = (goalOf d.kind).op :: u64ToLeBytes (byteArrayReadU64 d.ix 1) := by
    unfold Audit.Deposit.request Audit.Deposit.kind
    split
    all_goals rfl
  rw [request] at run
  obtain ⟨paid, mintIs, vaultKey, only, size, sized, room, got, -⟩ := coreTakes d.kind run
  rw [← mintIs, ← mint] at paid
  have dexIs := same d.dex.key (.head _)
  have mktIs := And.intro (same d.mkt.key (.tail _ (.head _))) (holds d.mkt.key (.head _))
  have srcIs := And.intro (same d.src.key (.tail _ (.tail _ (.head _)))) (holds d.src.key (.tail _ (.head _)))
  have vaultIs := And.intro (same d.vault.key (.tail _ (.tail _ (.tail _ (.head _)))))
    (holds d.vault.key (.tail _ (.tail _ (.head _))))
  have long : (c₀.acctOrEmpty d.mkt.key).data.size ≤ 1024 := by
    rw [sized]
    decide
  have mktNew := mktIs.2 size long
  have srcNew := srcIs.2 paid.sourceBytes.2.1 (by
    rw [paid.source.2.1]
    decide)
  have vaultNew := vaultIs.2 paid.destinationBytes.2.1 (by
    rw [paid.destination.2.1]
    decide)
  have moved := transferred_same srcIs.1 vaultIs.1 srcNew vaultNew paid
  have pays : (UInt64.ofNat d.amount) = byteArrayReadU64 d.ix 1 := UInt64.ofNat_toNat
  rw [← pays] at moved got room
  have amount : (UInt64.ofNat d.amount).toNat = d.amount := by
    rw [pays]
    rfl
  have before : marketAt c₀ d.mkt.key = marketAt d.c d.mkt.key := by
    unfold marketAt
    rw [mktIs.1.2.2]
  have now : marketAt d.committed d.mkt.key = marketAt after d.mkt.key := by
    unfold marketAt
    rw [mktNew.2.2]
  have cash : d.cash = cashIn d.kind (marketAt d.c d.mkt.key) := by
    unfold Audit.Deposit.cash Audit.Deposit.kind cashIn
    split
    all_goals rfl
  rw [amount] at room
  rw [before] at room
  have took : (goalOf d.kind).Got (d.c.acctOrEmpty d.mkt.key).data (after.acctOrEmpty d.mkt.key).data
      (UInt64.ofNat d.amount) := mktIs.1.2.2.symm ▸ got
  have sum (a : UInt64) (fits : a.toNat + d.amount < 2 ^ 64) :
      (a + UInt64.ofNat d.amount).toNat = a.toNat + d.amount := by
    rw [UInt64.toNat_add, amount, Nat.mod_eq_of_lt fits]
  refine ⟨?_, moved, ?_⟩
  · change d.vault.key = (Percolator.Rec.Dex.readBytes (d.c.acctOrEmpty d.dex.key).data).vaultPda
    rw [vaultKey, dexIs.2.2]
  rw [now, cash, show d.mkt.before = marketAt d.c d.mkt.key from rfl]
  revert took room
  generalize d.kind = kind
  intro room took
  cases kind
  all_goals
    have is : marketAt after d.mkt.key = _ := took
    rw [is]
    exact ⟨sum _ room, rfl⟩

end Percolator.Insurance.Proofs.DepositArrives

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.DepositArrives."
