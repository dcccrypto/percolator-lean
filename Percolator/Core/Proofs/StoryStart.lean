import Percolator.Core.Proofs.StoryCalls
import Percolator.Core.Proofs.CreateMarketExample

/-!
# One history of Core: a DEX and a market
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl

variable {w w' : World}

/-! ### Op 0: a DEX -/

def initMetas (d v : Pubkey) : List TxAccMeta :=
  [⟨d, true⟩, ⟨payer, true⟩, ⟨mint, false⟩, ⟨v, true⟩, ⟨splTokenProgId, false⟩, ⟨systemProgId, false⟩]

/-- The key of the account `d` and the payer make a DEX of it. Nobody may freeze the mint. -/
def initCall (small : Small w) (d v : Pubkey) (once : ((initMetas d v).map TxAccMeta.key).Nodup) : InitDex.Call :=
  call w (initMetas d v) [d, payer] ⟨⟨[0, 0]⟩⟩ (Nat.le_refl 6) ⟨by decide, rfl⟩
    (setup small (show 6 ≤ MAX_TX_ACCOUNTS by decide) (by decide) once)

theorem of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (is : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [is]

theorem one_bump {seeds : List UInt8} {pid k : Pubkey} {a b : UInt8} (one : CanonicalBump seeds pid k a)
    (two : CanonicalBump seeds pid k b) : a = b := by
  unfold CanonicalBump at one two
  rw [one] at two
  exact congrArg Prod.snd (Option.some.inj two)

theorem init_step (small : Small w) (dk v : Pubkey) (once : ((initMetas dk v).map TxAccMeta.key).Nodup)
    (old new : Body) (lamports paid : UInt64)
    (was : old.at_ dk ∈ allAccounts w)
    (vaultWas : (⟨systemProgId, lamports, ByteArray.empty⟩ : Body).at_ v ∈ allAccounts w)
    (payerWas : w.payer = ⟨systemProgId, w.payer.lamports, ByteArray.empty⟩)
    (chainOk : (initCall small dk v once).OnChain) (allowed : (initCall small dk v once).Allowed)
    (like : new.owner = old.owner ∧ new.lamports = old.lamports ∧ new.lamports ≠ 0)
    (will : IsBody new Rec.Dex.size Rec.Dex.marker) (bump : UInt8)
    (canonical : CanonicalBump (InitDex.vaultSeeds dk) program v bump)
    (record : Rec.Dex.readBytes new.data = { Rec.Dex.readBytes ByteArray.empty with
      vaultBump := bump, decimals := 6, allowFreeze := 0, quoteMint := mint, vaultPda := v, nextMarketId := 1 })
    (rent : max lamports.toNat (rentExemptMinBalance ({} : RentSysvar) 165) = tokenRent.toNat)
    (pays : tokenRent.toNat + paid.toNat = lamports.toNat + w.payer.lamports.toNat) (slot : w'.slot = w.slot)
    (known : ∀ m ∈ initMetas dk v, m.isWritable = true → m.key ∈ keys)
    (signs : ∀ k ∈ [dk, payer], ed25519IsOffCurve k = false)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨
      a ∈ [new.at_ dk, (⟨systemProgId, paid, ByteArray.empty⟩ : Body).at_ payer, (tokensOf v 0).at_ v])
    (in_ : ∀ a ∈ [new.at_ dk, (⟨systemProgId, paid, ByteArray.empty⟩ : Body).at_ payer, (tokensOf v 0).at_ v],
      a ∈ allAccounts w') :
    Leads w (initMetas dk v) [dk, payer] ⟨⟨[0, 0]⟩⟩ w' := by
  let d := initCall small dk v once
  have ok : d.ok := (InitDex.works d).2 chainOk allowed
  obtain ⟨onlyData, isDex, bump', bumpIs, after⟩ := InitDex.dexAsAsked d ok
  obtain ⟨made, -, -⟩ := InitDex.vaultIsNew d ok
  have made : CreatedToken d.c d.committed payer v mint v := made
  have dexWas : d.c.acctOrEmpty dk = old.at_ dk := holds was
  have vaultBefore : d.c.acctOrEmpty v = (⟨systemProgId, lamports, ByteArray.empty⟩ : Body).at_ v := holds vaultWas
  have payerBefore : d.c.acctOrEmpty payer = w.payer.at_ payer := holds payer_in
  have same : bump' = bump := one_bump (seeds := InitDex.vaultSeeds dk) (pid := program) (k := v) bumpIs canonical
  have rentIs := made.rent
  have paidIs := made.paid
  rw [vaultBefore] at rentIs paidIs
  rw [payerBefore] at paidIs
  have rentIs : (d.committed.acctOrEmpty v).lamports.toNat = tokenRent.toNat := rentIs.trans rent
  have paidNow : (d.committed.acctOrEmpty payer).lamports = paid := by
    apply UInt64.toNat_inj.mp
    change _ = lamports.toNat + w.payer.lamports.toNat at paidIs
    omega
  refine leads [new.at_ dk, (⟨systemProgId, paid, ByteArray.empty⟩ : Body).at_ payer, (tokensOf v 0).at_ v] ok
    (InitDex.nothingElse d ok).1 slot known signs kept fun a member => ⟨in_ a member, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine data_now ok dexWas onlyData.2.1 like (dex_is isDex will ?_)
    refine Eq.trans after ?_
    rw [record, same]
    have dec : byteArrayRead d.mint.old.data 44 = 6 := by
      rw [show d.mint.old = mintBody.at_ mint from holds (mint_in (w := w))]
      rfl
    have open_ : d.flags = 0 := rfl
    rw [dec, InitDex.Call.allowFreeze, open_, ite_eq_right (show ¬ (2 : UInt8) ≤ 0 by decide)]
    rfl
  · have is := made.payerKept
    rw [paidNow, payerBefore, payerWas] at is
    exact is
  · refine (of_some made.there).trans ?_
    rw [vaultBefore, show (d.committed.acctOrEmpty v).lamports = tokenRent from UInt64.toNat_inj.mp rentIs]
    rfl

/-! ### Op 2: a market -/

def createMetas (x : Which) (oracle : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨x.place, true⟩, ⟨mint, false⟩, ⟨oracle, false⟩]

/-- The key of the account makes a market of it, with these terms. -/
def createCall (small : Small w) (x : Which) (oracle : Pubkey) (t : CreateMarket.Terms)
    (once : ((createMetas x oracle).map TxAccMeta.key).Nodup) : Audit.CreateMarket.Call :=
  call w (createMetas x oracle) [x.place] (CreateMarket.dataOf t) (Nat.le_refl 4) ⟨show 0 < 217 by decide, rfl⟩
    (setup small (show 4 ≤ MAX_TX_ACCOUNTS by decide) (show 217 ≤ _ by decide) once)

/-- `oracle` is the price key of the market. -/
theorem create_step (small : Small w) (x : Which) (oracle : Pubkey) (t : CreateMarket.Terms) (b m : Body)
    (once : ((createMetas x oracle).map TxAccMeta.key).Nodup)
    (allowed : (createCall small x oracle t once).Allowed)
    (likeDex : b.owner = w.dex.owner ∧ b.lamports = w.dex.lamports ∧ b.lamports ≠ 0)
    (likeMarket : m.owner = (w.mkt x).owner ∧ m.lamports = (w.mkt x).lamports ∧ m.lamports ≠ 0)
    (willDex : IsBody b Rec.Dex.size Rec.Dex.marker) (willMarket : IsBody m Rec.Market.size Rec.Market.marker)
    (dexRecord : (createCall small x oracle t once).dex.after = { (createCall small x oracle t once).dex.before with
      nextMarketId := (createCall small x oracle t once).dex.before.nextMarketId + 1 } →
        (createCall small x oracle t once).dex.after = Rec.Dex.readBytes b.data)
    (record : CreateMarket.marketOf (CreateMarket.seen (createCall small x oracle t once)) w.slot =
      Rec.Market.readBytes m.data) :
    Leads w (createMetas x oracle) [x.place] (CreateMarket.dataOf t) { w.setMkt x m with dex := b } := by
  let d := createCall small x oracle t once
  have ok : d.ok := (CreateMarket.works d).mpr allowed
  obtain ⟨only, -, dexData, dexAfter⟩ := CreateMarket.nothingElseChanges d ok
  obtain ⟨marketData, isMarket, -⟩ := CreateMarket.exactlyAsAsked d ok
  have wasDex : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker := allowed.2.2.2.2.2.2.1
  have isDex : IsRecord d.dex.new d.pid Rec.Dex.size Rec.Dex.marker := by
    refine ⟨?_, ?_, dexData.2.2.trans wasDex.2.2.1, ?_⟩
    · rw [dexData.2.1]
      exact wasDex.1
    · rw [dexData.2.1]
      exact wasDex.2.1
    · rw [(CreateMarket.effect d ok).2.2.2.2.1]
      exact Rec.Dex.set_marker _ _ (Nat.le_of_eq wasDex.2.2.1.symm) wasDex.2.2.2
  refine leads [b.at_ dex, m.at_ x.place] ok only (setMkt_slot x m) ?_ ?_ ?_ fun a member => ?_
  · intro k member writable
    simp only [createMetas, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · decide +kernel
    · cases x
      all_goals decide +kernel
    · cases writable
    · cases writable
  · cases x
    all_goals decide +kernel
  · cases x
    all_goals
      unfold World.setMkt Which.place
      others
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨by stands, data_now (o := w.dex) ok (holds dex_in) dexData.2.1 likeDex
      (dex_is isDex willDex (dexRecord dexAfter))⟩
  · refine ⟨?_, data_now (o := w.mkt x) ok (holds (mkt_in x)) marketData.2.1 likeMarket
      (market_is isMarket willMarket ((CreateMarket.market_is d ok).trans record))⟩
    cases x
    all_goals
      unfold World.setMkt Which.place
      stands

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
