import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerCreateWorks
import LeanSVM.Verify.TransactionHandlerCreateToken
import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.Records
import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.WithdrawSane
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.MemBytesCore
import Percolator.Core.Proofs.Program

/-!
# Proofs of the sentences of `Percolator.Core.Audit.InitDex`
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.InitDex
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.InitDex
open Percolator.Core.Audit (DexOf)
open Percolator.Core.Proofs.Never (OpStep opStep_of_handler counters_refl SaneOpStep saneOpStep_of of_handler)

/-- The body that is certified is the entry that the theorems speak about. -/
theorem body_eq : initDexBody =
    fun input => Handler.createAccountEntry (.token dexVault) initDex (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- A call of this operation runs its handler. -/
theorem routed : Attempt.Routes Percolator.Core.program IxOp.initDex initDexEntry := routes (by simp [rows])

theorem safe (signer : PdaSigner (Fin InitDexAcc.count)) (now : UInt64) : (initDex signer now).toUpdateN.Safe := by
  refine (initDex signer now).safe (tSpecs := fun _ => blankDex)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Dex.set_fits _ _ (by decide)

theorem bounded (signer : PdaSigner (Fin InitDexAcc.count)) (now : UInt64) :
    (initDex signer now).toUpdateN.Bounded := by
  refine (initDex signer now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [initDex, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨trivial, show (0 : Nat) + 4 ≤ Rec.Dex.size.toNat by decide⟩
    all_goals exact ⟨trivial, trivial⟩
  · have size : UInt64.ofNat (x.acct InitDexAcc.mint).data.size = 82 :=
      (sat (InitDexAcc.mint, mintSpec) (by simp [initDex])).exactSize 82 rfl
    have inside : ∀ (off : UInt64) (width : Nat), off.toNat + width ≤ 82 → Fits x InitDexAcc.mint off width :=
      fun off width h => by
        unfold Fits AccountRegion.fits
        rw [size]
        exact h
    have two : 2 ≤ x.ix.size := long
    exact ⟨trivial, fun _ _ => ⟨two, fun _ _ => ⟨inside 44 1 (by decide), fun _ _ => ⟨inside 45 1 (by decide),
      fun _ _ => ⟨inside 46 4 (by decide), fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

/-- The accounts and the data as the handler saw them. -/
abbrev seen (d : Call) : Inputs (Fin InitDexAcc.count) :=
  trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex InitDexAcc.count d.enough) InitDexAcc.count

/-- What a successful call did, in the words of the handler. -/
theorem did (d : Call) (ok : d.ok) :
    let x := seen d
    let g := initDex (dexVault.address.gate.signer x) d.c.slot
    d.metas.length = InitDexAcc.count ∧ ∃ (v : InitDexRead) (new : Unit), 2 ≤ d.ix.size ∧
      Saw x d.c d.metas d.sg d.ix d.pid ∧ (∀ i j, i ≠ j → x.key i ≠ x.key j) ∧
      dexVault.address.matchesPda x = true ∧ x.key InitDexAcc.payer ∈ d.sg ∧ x.key InitDexAcc.sys = systemProgId ∧
      x.key InitDexAcc.token = splTokenProgId ∧ x.key InitDexAcc.mint ≠ nativeMintPubkey ∧
      (∀ p ∈ g.specs, p.2.Sat x p.1) ∧ g.read.eval x = .ok v ∧ (g.compute v d.c.slot).eval = .ok new ∧
      CreatedToken d.c d.committed (x.key InitDexAcc.payer) (x.key InitDexAcc.vault) (x.key InitDexAcc.mint)
        (x.key InitDexAcc.vault) ∧
      (∀ call ∈ d.calls, call.programIs systemProgId ∨ call.programIs splTokenProgId) ∧
      WroteBut d.c d.committed d.pid [(x.key InitDexAcc.dex, (g.fields 0 v d.c.slot new).words)]
        [x.key InitDexAcc.payer, x.key InitDexAcc.vault] := by
  intro x g
  obtain ⟨length, ran⟩ := RanCalling.exactly d.fits (d.ran_routed routed ok)
  rw [body_eq] at ran
  obtain ⟨count, v, new, long, saw, apart, pda, signs, sys, token, plain, specs, read, computed, -, created, called,
    wrote⟩ := Handler.ran_create_token initDex (create := dexVault) (safe · _) (bounded · _) d.fits ran
      (fun _ _ => ⟨show (0 : Fin 6) ≠ 1 by decide, show (0 : Fin 6) ≠ 3 by decide⟩)
  exact ⟨length, v, new, long, saw, apart, pda, signs, sys, token, plain, specs, read, computed, created, called, wrote⟩

/-- The positions of the accounts. -/
theorem keys (d : Call) (ok : d.ok) (i : Fin InitDexAcc.count) : d.key i = (seen d).key i := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  exact Attempt.key_eq d saw i

/-- A new token account has no delegate and is not a wrapped SOL account. -/
theorem tokenOptions (mint authority : Pubkey) : byteArrayReadU32 (tokenAccountData mint authority) 72 = 0 ∧
    byteArrayReadU32 (tokenAccountData mint authority) 109 = 0 := by
  have zero : ∀ off, (∀ i < 4, byteArrayRead (tokenAccountData mint authority) (off + i) = 0) →
      byteArrayReadU32 (tokenAccountData mint authority) off = 0 := fun off bytes => by
    unfold byteArrayReadU32
    rw [show byteArrayRead (tokenAccountData mint authority) off = 0 from bytes 0 (by decide),
      bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide)]
    rfl
  exact ⟨zero 72 fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
    zero 109 fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩

theorem vaultIsNew : ExactlyAnEmptyVault := by
  intro d ok
  obtain ⟨-, v, new, -, saw, -, -, -, -, -, -, -, -, -, created, -⟩ := did d ok
  change CreatedToken d.c d.committed (d.key InitDexAcc.payer) (d.key InitDexAcc.vault) (d.key InitDexAcc.mint)
    (d.key InitDexAcc.vault) ∧ _
  rw [keys d ok, keys d ok, keys d ok]
  have same : d.after.acctOrEmpty (d.key InitDexAcc.vault) = d.committed.acctOrEmpty (d.key InitDexAcc.vault) := by
    rw [keys d ok]
    exact d.after_acct ok (.inl created.stays)
  refine ⟨created, same, ?_⟩
  change byteArrayReadU32 (d.after.acctOrEmpty (d.key InitDexAcc.vault)).data 109 = 0
  have there := created.there
  rw [same, keys d ok]
  unfold Chain.acctOrEmpty
  rw [there]
  exact (tokenOptions _ _).2

theorem nothingElse : NothingElseChanges := by
  intro d ok
  obtain ⟨-, v, new, -, saw, -, -, -, -, -, -, -, -, -, -, called, wrote⟩ := did d ok
  refine ⟨fun k out => ?_, called⟩
  change k ∉ [d.key InitDexAcc.dex, d.key InitDexAcc.payer, d.key InitDexAcc.vault] at out
  rw [keys d ok, keys d ok, keys d ok] at out
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  exact wrote.others k (by simpa using out.1) (by simpa using out.2)

/-- The address of the vault is made of `vaultSeeds`. -/
theorem canonical_eq (d : Call) (ok : d.ok) :
    dexVault.address.canonical (seen d) = tryFindPda (vaultSeeds d.dex.key) (pubkeyToBytes d.pid) := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  change _ = tryFindPda (vaultSeeds (d.key InitDexAcc.dex)) _
  rw [keys d ok, show d.pid = (seen d).pid from saw.program.symm]
  unfold PdaSeeds.canonical
  exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))

/-- The bytes of the dex after a successful call, and that it is still there. -/
theorem dexWritten (d : Call) (ok : d.ok) :
    ∃ v : InitDexRead, (initDex (dexVault.address.gate.signer (seen d)) d.c.slot).read.eval (seen d) = .ok v ∧
      (d.c.acctOrEmpty d.dex.key).owner = d.pid ∧ (d.c.acctOrEmpty d.dex.key).lamports ≠ 0 ∧
      (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat ∧
      d.after.acctOrEmpty d.dex.key = { d.c.acctOrEmpty d.dex.key with
        data := DslLifecycle.applyWordsBytes (d.c.acctOrEmpty d.dex.key).data
          (newDex (dexVault.address.gate.bump (seen d)) v).words } := by
  obtain ⟨-, v, new, -, saw, apart, -, -, -, -, -, specs, read, -, -, -, wrote⟩ := did d ok
  have dexKey : d.dex.key = (seen d).key InitDexAcc.dex := keys d ok InitDexAcc.dex
  have blank := specs (InitDexAcc.dex, blankDex) (by simp [initDex])
  have at_ : (seen d).acct InitDexAcc.dex = d.c.acctOrEmpty d.dex.key := by
    rw [saw.acct, dexKey]
  have owner : (d.c.acctOrEmpty d.dex.key).owner = d.pid := by
    rw [← at_, ← saw.program]
    exact blank.owner
  have lamports : (d.c.acctOrEmpty d.dex.key).lamports ≠ 0 := at_ ▸ blank.lamports rfl
  have size : (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
    have exact_ := blank.exactSize Rec.Dex.size rfl
    rw [at_] at exact_
    have small : (d.c.acctOrEmpty d.dex.key).data.size < 2 ^ 64 := by
      have room := d.fits.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le (InitDexAcc.dex).isLt d.enough))
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
    have := congrArg UInt64.toNat exact_
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  have found : ∃ a, d.c.accts d.dex.key = some a := by
    cases get : d.c.accts d.dex.key with
    | some a => exact ⟨a, rfl⟩
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) lamports
  obtain ⟨a, get⟩ := found
  have here : d.c.acctOrEmpty d.dex.key = a := by simp only [Chain.acctOrEmpty, get]
  have written := wrote.written (d.dex.key, (newDex (dexVault.address.gate.bump (seen d)) v).words)
    (by
      rw [dexKey]
      exact List.mem_singleton.mpr rfl)
    (by
      rw [dexKey]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart _ _ (show (0 : Fin 6) ≠ 1 by decide), apart _ _ (show (0 : Fin 6) ≠ 3 by decide)⟩)
    a get
  have committed : d.committed.acctOrEmpty d.dex.key = { d.c.acctOrEmpty d.dex.key with
      data := DslLifecycle.applyWordsBytes (d.c.acctOrEmpty d.dex.key).data
        (newDex (dexVault.address.gate.bump (seen d)) v).words } := by
    rw [here]
    simp only [Chain.acctOrEmpty, written, TypedRecord.afterWrites_eq]
  refine ⟨v, read, owner, lamports, size, ?_⟩
  rw [d.after_acct ok (.inl ?_), committed]
  rw [committed]
  exact lamports

/-- What the handler read. -/
theorem readValues (d : Call) (ok : d.ok) (v : InitDexRead)
    (read : (initDex (dexVault.address.gate.signer (seen d)) d.c.slot).read.eval (seen d) = .ok v) :
    v = { ixLen := UInt64.ofNat d.ix.size, allowFreeze := d.flags, decimals := byteArrayRead d.mint.old.data 44
          ready := byteArrayRead d.mint.old.data 45, freezeTag := byteArrayReadU32 d.mint.old.data 46
          quoteMint := d.mint.key, vault := d.vault.key } := by
  obtain ⟨-, -, -, -, saw, -⟩ := did d ok
  have mint : (seen d).acct InitDexAcc.mint = d.mint.old := by
    rw [saw.acct, ← keys d ok]
    rfl
  have mintKey : (seen d).key InitDexAcc.mint = d.mint.key := (keys d ok _).symm
  have vaultKey : (seen d).key InitDexAcc.vault = d.vault.key := (keys d ok _).symm
  cases read
  rw [mint, mintKey, vaultKey, saw.data]
  rfl

theorem dexAsAsked : ExactlyThisDex := by
  intro d ok
  obtain ⟨v, read, owner, lamports, size, after⟩ := dexWritten d ok
  obtain ⟨-, -, -, -, saw, -, pda, -⟩ := did d ok
  have values := readValues d ok v read
  have fits : Rec.Dex.size.toNat ≤ (d.c.acctOrEmpty d.dex.key).data.size := Nat.le_of_eq size.symm
  have length : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
    rw [after]
    exact (DslLifecycle.applyWordsBytes_size ..).trans size
  have still : (d.after.acctOrEmpty d.dex.key).lamports ≠ 0 := by
    rw [after]
    exact lamports
  refine ⟨⟨lamports, ?_, ?_⟩, ⟨still, ?_, length, ?_⟩, dexVault.address.gate.bump (seen d), ?_, ?_⟩
  · change d.after.acctOrEmpty d.dex.key =
      { d.c.acctOrEmpty d.dex.key with data := (d.after.acctOrEmpty d.dex.key).data }
    rw [after]
  · exact length.trans size.symm
  · change (d.after.acctOrEmpty d.dex.key).owner = d.pid
    rw [after]
    exact owner
  · change byteArrayReadU32 (d.after.acctOrEmpty d.dex.key).data 0 = Rec.Dex.marker
    rw [after]
    exact Rec.Dex.init_marker _ _ fits
  · have at_ : dexVault.address.matchesPda (seen d) = true := pda
    rw [PdaCheck.matchesPda_iff, canonical_eq d ok] at at_
    change tryFindPda (vaultSeeds d.dex.key) (pubkeyToBytes d.pid) = some (pubkeyToBytes d.vault.key, _)
    rw [show d.vault.key = (seen d).key dexVault.address.account from keys d ok _]
    exact at_
  · change Rec.Dex.readBytes (d.after.acctOrEmpty d.dex.key).data = _
    rw [after, values]
    exact Rec.Dex.readBytes_init _ _ fits

/-! ### What is sane stays sane -/

/-- The sizes of the accounts that this instruction changes: none, a token account, a dex. -/
def Small (n : Nat) : Prop := n = 0 ∨ n = 165 ∨ n = Rec.Dex.size.toNat

/-- No record of a market or a portfolio has such a size. -/
theorem Small.not_record {n : Nat} (small : Small n) :
    n ≠ Rec.Market.size.toNat ∧ n ≠ Rec.Portfolio.accountSize.toNat := by
  rcases small with rfl | rfl | rfl <;> decide

open Percolator.Core.Audit Percolator.Core.Audit.Positions in
/-- Only accounts that are neither a market nor a portfolio, before and after, changed. -/
theorem sane_of_same {c c' : Chain} {pid dex : Pubkey}
    (same : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k ∨
      Small (c.acctOrEmpty k).data.size ∧ Small (c'.acctOrEmpty k).data.size)
    (sane : Sane c pid dex) (dexSol : DexOf c' pid dex → (c'.acctOrEmpty dex).lamports ≠ 0)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) : Sane c' pid dex := by
  refine Proofs.Withdraw.sane_records_dex (later := later) sane (fun k is => (same k).elim id fun ⟨old,
      new⟩ => ?_) dexSol
  rcases is with h | h | h | h
  · exact absurd h.2.1 old.not_record.1
  · exact absurd h.2.1 old.not_record.2
  · exact absurd h.2.1 new.not_record.1
  · exact absurd h.2.1 new.not_record.2

/-- An account that the end of the transaction removes has no data. -/
theorem emptied (old new : Chain) (k : Pubkey) :
    (removeEmptied old new).acctOrEmpty k = new.acctOrEmpty k ∨
      ((removeEmptied old new).acctOrEmpty k).data.size = 0 := by
  cases get : new.accts k with
  | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)
    · have removed : (removeEmptied old new).accts k = none := by
        simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
      refine .inr ?_
      simp only [Chain.acctOrEmpty, removed]
      rfl
    · have found : (removeEmptied old new).accts k = some a := by
        simp only [removeEmptied, get, gone, ↓reduceIte]
      exact .inl (by simp only [Chain.acctOrEmpty, found, get])

/-- The first word of the dex account was 0. -/
theorem wasBlank (d : Call) (ok : d.ok) : byteArrayReadU32 (d.c.acctOrEmpty d.dex.key).data 0 = 0 := by
  obtain ⟨-, v, new, -, saw, -, -, -, -, -, -, specs, -⟩ := did d ok
  have blank := specs (InitDexAcc.dex, blankDex) (by simp [initDex])
  have at_ : (seen d).acct InitDexAcc.dex = d.c.acctOrEmpty d.dex.key := by
    rw [saw.acct, show d.dex.key = (seen d).key InitDexAcc.dex from keys d ok InitDexAcc.dex]
  exact at_ ▸ blank.tag 0 0 rfl

/-- At the end of the instruction, every account is as before, or it is one of the small ones that this
instruction changes, and held no record before: its first word was 0, or it had no data. -/
theorem changed (d : Call) (ok : d.ok) (k : Pubkey) :
    d.committed.acctOrEmpty k = d.c.acctOrEmpty k ∨
      (Small (d.c.acctOrEmpty k).data.size ∧ Small (d.committed.acctOrEmpty k).data.size ∧
        (byteArrayReadU32 (d.c.acctOrEmpty k).data 0 = 0 ∨ (d.c.acctOrEmpty k).data.size = 0)) := by
  by_cases isDex : k = d.dex.key
  · obtain ⟨v, -, -, -, size, after⟩ := dexWritten d ok
    have long : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := by
      rw [after]
      exact (DslLifecycle.applyWordsBytes_size ..).trans size
    have still : d.after.acctOrEmpty d.dex.key = d.committed.acctOrEmpty d.dex.key := by
      rw [d.after_eq ok]
      rcases emptied d.c d.committed d.dex.key with eq | none_
      · exact eq
      · rw [d.after_eq ok, none_] at long
        exact absurd long (by decide)
    subst isDex
    exact .inr ⟨.inr (.inr size), .inr (.inr (still ▸ long)), .inl (wasBlank d ok)⟩
  obtain ⟨made, still⟩ := vaultIsNew d ok
  by_cases isVault : k = d.vault.key
  · subst isVault
    refine .inr ⟨.inl made.unused.2, .inr (.inl ?_), .inr made.unused.2⟩
    change (d.committed.acctOrEmpty d.vault.key).data.size = 165
    have there := made.there
    unfold Chain.acctOrEmpty
    rw [there]
    change (tokenAccountData _ _).size = 165
    rfl
  by_cases isPayer : k = d.payer.key
  · subst isPayer
    by_cases short : (d.c.acctOrEmpty d.vault.key).lamports.toNat < rentExemptMinBalance d.c.rent 165
    · have empty : (d.c.acctOrEmpty d.payer.key).data.size = 0 := made.payerEmpty short
      have now : (d.committed.acctOrEmpty d.payer.key).data.size = 0 := by
        rw [made.payerKept]
        exact empty
      exact .inr ⟨.inl empty, .inl now, .inr empty⟩
    · refine .inl ?_
      have rent := made.rent
      have paid := made.paid
      have record : (d.committed.acctOrEmpty d.vault.key).lamports.toNat =
          (d.c.acctOrEmpty d.vault.key).lamports.toNat := by
        rw [rent]
        exact Nat.max_eq_left (Nat.le_of_not_lt short)
      have lamports : (d.committed.acctOrEmpty d.payer.key).lamports =
          (d.c.acctOrEmpty d.payer.key).lamports := by
        apply UInt64.toNat_inj.mp
        change (d.committed.acctOrEmpty d.vault.key).lamports.toNat +
            (d.committed.acctOrEmpty d.payer.key).lamports.toNat = _ at paid
        omega
      rw [made.payerKept, lamports]
  · refine .inl ((nothingElse d ok).1 k ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨isDex, isPayer, isVault⟩

/-- Every account is as before, or was and is neither a market nor a portfolio. -/
theorem untouched (d : Call) (ok : d.ok) (k : Pubkey) :
    d.after.acctOrEmpty k = d.c.acctOrEmpty k ∨
      Small (d.c.acctOrEmpty k).data.size ∧ Small (d.after.acctOrEmpty k).data.size := by
  rcases changed d ok k with same | ⟨before, now, -⟩
  · exact .inl ((d.after_acct ok (.inr same)).trans same)
  · refine .inr ⟨before, ?_⟩
    rw [d.after_eq ok]
    rcases emptied d.c d.committed k with eq | none_
    · rw [eq]
      exact now
    · exact .inl none_

/-- A DEX account holds SOL when the instruction ends, if it did before: the new one does, and no other one paid. -/
theorem dex_committed (d : Call) (ok : d.ok) {dex : Pubkey}
    (sol : DexOf d.c d.pid dex → (d.c.acctOrEmpty dex).lamports ≠ 0) (isDex : DexOf d.committed d.pid dex) :
    (d.committed.acctOrEmpty dex).lamports ≠ 0 := by
  by_cases new : dex = d.dex.key
  · subst new
    have funded : (d.after.acctOrEmpty d.dex.key).lamports ≠ 0 := (dexAsAsked d ok).2.1.1
    rwa [← show d.committed.acctOrEmpty d.dex.key = d.after.acctOrEmpty d.dex.key from
      (d.after_survivor ok funded).symm] at funded
  have made := (vaultIsNew d ok).1
  by_cases vault : dex = d.vault.key
  · have size : (d.committed.acctOrEmpty dex).data.size = 165 := by
      subst vault
      unfold Chain.acctOrEmpty
      rw [made.there]
      rfl
    exact absurd (size.symm.trans isDex.2.1) (by decide)
  by_cases payer : dex = d.payer.key
  · subst payer
    have was : DexOf d.c d.pid d.payer.key := by
      unfold DexOf at isDex ⊢
      rw [made.payerKept] at isDex
      exact isDex
    have enough : ¬ (d.c.acctOrEmpty d.vault.key).lamports.toNat < rentExemptMinBalance d.c.rent (165 : UInt64).toNat :=
      fun short => absurd ((made.payerEmpty short).symm.trans was.2.1) (by decide)
    have rent : (d.committed.acctOrEmpty d.vault.key).lamports.toNat =
        max (d.c.acctOrEmpty d.vault.key).lamports.toNat (rentExemptMinBalance d.c.rent (165 : UInt64).toNat) :=
      made.rent
    have paid : (d.committed.acctOrEmpty d.vault.key).lamports.toNat +
          (d.committed.acctOrEmpty d.payer.key).lamports.toNat =
        (d.c.acctOrEmpty d.vault.key).lamports.toNat + (d.c.acctOrEmpty d.payer.key).lamports.toNat := made.paid
    have kept : (d.committed.acctOrEmpty d.payer.key).lamports = (d.c.acctOrEmpty d.payer.key).lamports :=
      UInt64.toNat_inj.mp (by omega)
    rw [kept]
    exact sol was
  have same : d.committed.acctOrEmpty dex = d.c.acctOrEmpty dex := (nothingElse d ok).1 dex (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨new, payer, vault⟩)
  rw [same]
  unfold DexOf at isDex
  rw [same] at isDex
  exact sol isDex

theorem keepsSane (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Audit.Positions.Sane d.c d.pid dex) :
    Audit.Positions.Sane d.after d.pid dex := by
  refine sane_of_same (later := Percolator.DexSol.later d ok) (untouched d ok) sane fun isDex => ?_
  have same : d.after.acctOrEmpty dex = d.committed.acctOrEmpty dex := by
    have size := isDex.2.1
    rw [d.after_eq ok] at size ⊢
    rcases emptied d.c d.committed dex with eq | none_
    · exact eq
    · exact absurd (none_.symm.trans size) (by decide)
  have was : DexOf d.committed d.pid dex := by
    unfold DexOf at isDex ⊢
    rwa [same] at isDex
  rw [same]
  exact dex_committed d ok (fun old => sane.2.2.2 dex (.inl ⟨rfl, old⟩)) was

open Percolator.Core.Audit Percolator.Core.Audit.Positions in
theorem startsBacked : StartsBacked := by
  intro d ok fresh
  have noMarket : ∀ k, ¬ MarketOf d.after d.pid d.dex.key k := by
    intro k is
    rcases untouched d ok k with eq | ⟨-, new⟩
    · exact (fresh k).1 (by simpa only [MarketOf, marketAt, eq] using is)
    · exact new.not_record.1 is.2.1
  have noPortfolio : ∀ k, ¬ PortfolioOf d.after d.pid d.dex.key k := by
    intro k is
    rcases untouched d ok k with eq | ⟨-, new⟩
    · exact (fresh k).2 (by simpa only [PortfolioOf, portfolioAt, eq] using is)
    · exact new.not_record.2 is.2.1
  have sane : Sane d.c d.pid d.dex.key := by
    refine ⟨fun _ _ _ k is => absurd is (fresh k).1, fun p is => absurd is (fresh p).2,
      fun k is => absurd is (fresh k).1, fun k is => ?_⟩
    rcases is with ⟨rfl, isDex⟩ | is | is
    · exact absurd ((wasBlank d ok).symm.trans isDex.2.2) (by decide)
    · exact absurd is (fresh k).1
    · exact absurd is (fresh k).2
  refine ⟨keepsSane d ok _ sane, fun ks unique => ?_⟩
  have none_ : ∀ k, owedBy d.after d.pid d.dex.key k = 0 := fun k => by
    simp only [owedBy, noMarket k, noPortfolio k, ↓reduceIte]
  have zero : owedByAll d.after d.pid d.dex.key ks = 0 := by
    unfold owedByAll
    clear unique
    induction ks with
    | nil => rfl
    | cons k rest ih => rw [List.map_cons, List.sum_cons, none_ k, ih]
  omega

/-! ### Exactly these calls succeed -/

/-- A guard that the computation passed. -/
theorem passed_ (b : Bool) (err : UInt64) (rest : Unit → Scalar Unit) (r : Unit)
    (run : (Scalar.require b err >>= rest).eval = .ok r) : b = true ∧ (rest ()).eval = .ok r := by
  cases b
  · cases run
  · exact ⟨rfl, run⟩

/-- Different positions hold different accounts. -/
theorem distinct_at (d : Call) (distinct : d.Distinct) {i j : Fin InitDexAcc.count} (same : d.key i = d.key j) :
    i = j := by
  have hi : i.val < d.metas.length := Nat.lt_of_lt_of_le i.isLt d.enough
  have hj : j.val < d.metas.length := Nat.lt_of_lt_of_le j.isLt d.enough
  have apart := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp distinct)
  have at_ : ∀ (k : Fin InitDexAcc.count) (h : k.val < (d.metas.map (·.key)).length),
      (d.metas.map (·.key))[k.val] = d.key k := fun k _ => List.getElem_map ..
  have longI : i.val < (d.metas.map (·.key)).length := by rwa [List.length_map]
  have longJ : j.val < (d.metas.map (·.key)).length := by rwa [List.length_map]
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact absurd ((at_ i longI).trans (same.trans (at_ j longJ).symm)) (apart _ _ longI longJ less)
  · exact Fin.ext equal
  · exact absurd ((at_ j longJ).trans (same.symm.trans (at_ i longI).symm)) (apart _ _ longJ longI more)

theorem onlyIfAllowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨length, v, new, -, saw, apart, pda, signs, sys, token, plain, specs, read, computed, -, -, -⟩ := did d ok
  obtain ⟨made, -⟩ := vaultIsNew d ok
  obtain ⟨-, -, -, -, -, -⟩ := dexWritten d ok
  have values := readValues d ok v read
  have dex := specs (InitDexAcc.dex, blankDex) (by simp [initDex])
  have payer := specs (InitDexAcc.payer, { writable := true, signer := true }) (by simp [initDex])
  have vault := specs (InitDexAcc.vault, { writable := true }) (by simp [initDex])
  have mint := specs (InitDexAcc.mint, mintSpec) (by simp [initDex])
  have small : ∀ i : Fin InitDexAcc.count, ((seen d).acct i).data.size < 2 ^ 64 := fun i => by
    have room := d.fits.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt d.enough))
    rw [saw.acct, ← keys d ok]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
  have at_ : ∀ i : Fin InitDexAcc.count, (seen d).acct i = d.c.acctOrEmpty (d.key i) := fun i => by
    rw [saw.acct, ← keys d ok]
  have sized : ∀ (i : Fin InitDexAcc.count) (n : UInt64), UInt64.ofNat ((seen d).acct i).data.size = n →
      (d.c.acctOrEmpty (d.key i)).data.size = n.toNat := fun i n eq => by
    have := congrArg UInt64.toNat eq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small i), at_] at this
    exact this
  have writable : ∀ i : Fin InitDexAcc.count, (seen d).writable i = true →
      metaIsWritable d.metas (d.key i) = true := fun i w => by
    rw [keys d ok, ← saw.writable]
    exact w
  have signed : ∀ i : Fin InitDexAcc.count, (seen d).signer i = true → d.key i ∈ d.sg := fun i h => by
    rw [keys d ok]
    exact of_decide_eq_true ((saw.signer i).symm.trans h)
  have fine : (v.ixLen == 2) = true ∧ decide (v.allowFreeze ≤ 3) = true ∧ (v.ready == 1) = true ∧
      ((v.allowFreeze &&& 1) != 0 || v.freezeTag == 0) = true := by
    obtain ⟨a, computed⟩ := passed_ _ _ _ _ computed
    obtain ⟨b, computed⟩ := passed_ _ _ _ _ computed
    obtain ⟨c, computed⟩ := passed_ _ _ _ _ computed
    refine ⟨a, b, c, ?_⟩
    generalize ((v.allowFreeze &&& 1) != 0 || v.freezeTag == 0) = e at computed ⊢
    cases e
    · cases computed
    · rfl
  rw [values] at fine
  obtain ⟨two, atMost, ready, freeze⟩ := fine
  have two : d.ix.size = 2 := by
    have bytes : d.ix.size < 2 ^ 64 := by
      have room := d.fits.2.2
      omega
    have := congrArg UInt64.toNat (eq_of_beq two)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bytes] at this
  have ready : byteArrayRead d.mint.old.data 45 = 1 := eq_of_beq ready
  have freeze : d.allowFreeze = 0 → byteArrayReadU32 d.mint.old.data 46 = 0 := fun none_ => by
    change (d.allowFreeze != 0 || byteArrayReadU32 d.mint.old.data 46 == 0) = true at freeze
    rw [none_] at freeze
    exact eq_of_beq freeze
  have mintOwner : d.mint.old.owner = splTokenProgId := by
    change (d.c.acctOrEmpty (d.key InitDexAcc.mint)).owner = _
    rw [← at_, ← token]
    exact mint.owner
  have mintLamports : d.mint.old.lamports ≠ 0 := by
    change (d.c.acctOrEmpty (d.key InitDexAcc.mint)).lamports ≠ 0
    rw [← at_]
    exact mint.lamports rfl
  have mintSize : d.mint.old.data.size = 82 := sized InitDexAcc.mint 82 (mint.exactSize 82 rfl)
  have mintKey : d.mint.key ≠ nativeMintPubkey := by
    change d.key InitDexAcc.mint ≠ _
    rw [keys d ok]
    exact plain
  have distinct : d.Distinct := by
    have all : d.metas.take InitDexAcc.count = d.metas := List.take_of_length_le (Nat.le_of_eq length)
    unfold Attempt.Distinct
    rw [← all, saw.keys]
    refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj less => ?_)
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact apart _ _ fun same => Nat.ne_of_lt less (congrArg Fin.val same)
  have record : IsRecord d.dex.old d.pid Rec.Dex.size 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (d.c.acctOrEmpty (d.key InitDexAcc.dex)).lamports ≠ 0
      rw [← at_]
      exact dex.lamports rfl
    · change (d.c.acctOrEmpty (d.key InitDexAcc.dex)).owner = d.pid
      rw [← at_, ← saw.program]
      exact dex.owner
    · exact sized InitDexAcc.dex _ (dex.exactSize _ rfl)
    · change byteArrayReadU32 (d.c.acctOrEmpty (d.key InitDexAcc.dex)).data 0 = 0
      rw [← at_]
      exact dex.tag 0 0 rfl
  have canPay : CanPay d.payer (missing d.c.rent d.vault 165) := by
    refine ⟨signed _ (payer.signer rfl), writable _ (payer.writable rfl), fun short => ?_⟩
    have less : (d.c.acctOrEmpty d.vault.key).lamports.toNat < rentExemptMinBalance d.c.rent 165 := by
      change 0 < rentExemptMinBalance d.c.rent 165 - (d.c.acctOrEmpty d.vault.key).lamports.toNat at short
      omega
    refine ⟨⟨made.payerSystem less, made.payerEmpty less⟩, ?_⟩
    change rentExemptMinBalance d.c.rent 165 - (d.c.acctOrEmpty d.vault.key).lamports.toNat ≤
      (d.c.acctOrEmpty d.payer.key).lamports.toNat
    have rent : (d.committed.acctOrEmpty d.vault.key).lamports.toNat =
        max (d.c.acctOrEmpty d.vault.key).lamports.toNat (rentExemptMinBalance d.c.rent 165) := made.rent
    have paid : (d.committed.acctOrEmpty d.vault.key).lamports.toNat +
          (d.committed.acctOrEmpty d.payer.key).lamports.toNat =
        (d.c.acctOrEmpty d.vault.key).lamports.toNat + (d.c.acctOrEmpty d.payer.key).lamports.toNat := made.paid
    omega
  have atCanonical : AtCanonical (vaultSeeds d.dex.key) d.pid d.vault.key := by
    have at_ : dexVault.address.matchesPda (seen d) = true := pda
    rw [PdaCheck.matchesPda_iff, canonical_eq d ok] at at_
    refine ⟨dexVault.address.bump (seen d), ?_⟩
    change tryFindPda (vaultSeeds d.dex.key) (pubkeyToBytes d.pid) = some (pubkeyToBytes d.vault.key, _)
    rw [show d.vault.key = (seen d).key dexVault.address.account from keys d ok _]
    exact at_
  refine ⟨length, distinct, two, writable _ (dex.writable rfl), signed _ (dex.signer rfl), record,
    writable _ (payer.writable rfl), signed _ (payer.signer rfl), canPay, ?_, ?_,
    ⟨mintLamports, mintOwner, mintSize, ready, mintKey⟩, of_decide_eq_true atMost,
    fun none_ => ⟨mintOwner, mintSize, ready, freeze none_⟩, atCanonical, writable _ (vault.writable rfl), made.unused⟩
  · change d.key InitDexAcc.token = _
    rw [keys d ok]
    exact token
  · change d.key InitDexAcc.sys = _
    rw [keys d ok]
    exact sys

theorem ifAllowed (d : Call) (chain : d.OnChain) (allowed : d.Allowed) : d.ok := by
  obtain ⟨length, distinct, two, dexW, dexS, record, payerW, payerS, canPay, tokenKey, sysKey, money, atMost,
    freeze, atCanonical, vaultW, unused⟩ := allowed
  obtain ⟨mintLamports, mintOwner, mintSize, ready, mintKey⟩ := money
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  change ∃ post, Percolator.Core.program ACC_MEM_LO d.start = .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post
  rw [d.at_start routed]
  change ∃ post, CheckedDispatch.exactly InitDexAcc.count initDexBody Err.invalidArgument ACC_MEM_LO d.start =
    .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post
  rw [CheckedDispatch.exactly_run d.fits same, length, ite_eq_right (Nat.lt_irrefl _),
    ite_eq_right (Nat.lt_irrefl _), body_eq]
  have unique : ((d.metas.take InitDexAcc.count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq length)]
    exact distinct
  have saw : Saw (seen d) d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have key : ∀ i : Fin InitDexAcc.count, (seen d).key i = d.key i := fun i => rfl
  have at_ : ∀ i : Fin InitDexAcc.count, (seen d).acct i = d.c.acctOrEmpty (d.key i) := fun i => saw.acct i
  have writable : ∀ i : Fin InitDexAcc.count, metaIsWritable d.metas (d.key i) = true →
      (seen d).writable i = true := fun i w => (saw.writable i).trans w
  have signed : ∀ i : Fin InitDexAcc.count, d.key i ∈ d.sg → (seen d).signer i = true :=
    fun i h => (saw.signer i).trans (decide_eq_true h)
  have size : ∀ (i : Fin InitDexAcc.count) (n : UInt64), (d.c.acctOrEmpty (d.key i)).data.size = n.toNat →
      UInt64.ofNat ((seen d).acct i).data.size = n := fun i n h => by
    rw [at_, h]
    exact UInt64.ofNat_toNat
  have atSeeds : dexVault.address.matchesPda (seen d) = true := by
    obtain ⟨bump, found⟩ := atCanonical
    have canonical : dexVault.address.canonical (seen d) = some (pubkeyToBytes d.vault.key, bump) := by
      refine Eq.trans ?_ found
      unfold PdaSeeds.canonical
      exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))
    have same : dexVault.address.bump (seen d) = bump := by
      unfold PdaCheck.bump
      rw [canonical]
      rfl
    rw [PdaCheck.matchesPda_iff, canonical, same]
    rfl
  let g := initDex (dexVault.address.gate.signer (seen d)) d.c.slot
  have blank : blankDex.Sat (seen d) InitDexAcc.dex := by
    refine ⟨fun _ => writable _ dexW, fun _ => signed _ dexS, ?_, fun _ => ?_, nofun, fun off expected found => ?_,
      fun _ => ?_, fun n found => ?_⟩
    · change ((seen d).acct InitDexAcc.dex).owner = (seen d).pid
      rw [at_]
      exact record.2.1
    · change Rec.Dex.size ≤ _
      rw [size InitDexAcc.dex Rec.Dex.size record.2.2.1]
      decide
    · cases found
      rw [at_]
      exact record.2.2.2
    · rw [at_]
      exact record.1
    · cases found
      exact size InitDexAcc.dex Rec.Dex.size record.2.2.1
  have payer : ({ writable := true, signer := true } : AccountSpec (Fin InitDexAcc.count)).Sat (seen d)
      InitDexAcc.payer :=
    ⟨fun _ => writable _ payerW, fun _ => signed _ payerS, trivial, fun h => absurd h (by decide), nofun, nofun,
      nofun, nofun⟩
  have vault : ({ writable := true } : AccountSpec (Fin InitDexAcc.count)).Sat (seen d) InitDexAcc.vault :=
    ⟨fun _ => writable _ vaultW, nofun, trivial, fun h => absurd h (by decide), nofun, nofun, nofun, nofun⟩
  have mint : mintSpec.Sat (seen d) InitDexAcc.mint := by
    have length82 : (d.c.acctOrEmpty (d.key InitDexAcc.mint)).data.size = (82 : UInt64).toNat := mintSize
    refine ⟨nofun, nofun, ?_, fun _ => ?_, nofun, nofun, fun _ => ?_, fun n found => ?_⟩
    · change ((seen d).acct InitDexAcc.mint).owner = (seen d).key InitDexAcc.token
      rw [at_, key, show d.key InitDexAcc.token = splTokenProgId from tokenKey]
      exact mintOwner
    · change (82 : UInt64) ≤ _
      rw [size InitDexAcc.mint 82 length82]
      decide
    · rw [at_]
      exact mintLamports
    · cases found
      exact size InitDexAcc.mint 82 length82
  have can : dexVault.CanCreate (seen d) d.sg d.c.rent :=
    { atItsAddress := atSeeds
      seedsInside := ⟨trivial, trivial, trivial, trivial⟩
      system := sysKey
      signs := payerS
      different := fun eq => by
        have := distinct_at d distinct (i := InitDexAcc.payer) (j := InitDexAcc.vault) eq
        exact absurd this (by decide)
      writable := ⟨writable _ payerW, writable _ vaultW⟩
      unused := by
        change (d.c.acctOrEmpty d.vault.key).owner = systemProgId ∧ _
        exact ⟨unused.1, unused.2, chain.vaultNoProgram⟩
      pays := fun short => by
        have short : (d.c.acctOrEmpty d.vault.key).lamports.toNat < rentExemptMinBalance d.c.rent 165 := by
          have short : ((seen d).acct InitDexAcc.vault).lamports.toNat < rentExemptMinBalance d.c.rent 165 := short
          rwa [at_] at short
        have owes : 0 < missing d.c.rent d.vault 165 := by
          change 0 < rentExemptMinBalance d.c.rent 165 - (d.c.acctOrEmpty d.vault.key).lamports.toNat
          omega
        obtain ⟨⟨system, empty⟩, enough⟩ := canPay.2.2 owes
        have enough : rentExemptMinBalance d.c.rent 165 - (d.c.acctOrEmpty d.vault.key).lamports.toNat ≤
            (d.c.acctOrEmpty d.payer.key).lamports.toNat := enough
        refine ⟨?_, ?_, ?_, ?_⟩
        · change ((seen d).acct InitDexAcc.payer).owner = systemProgId
          rw [at_]
          exact system
        · change ((seen d).acct InitDexAcc.payer).data.size = 0
          rw [at_]
          exact empty
        · change ((seen d).acct InitDexAcc.payer).executable = false
          rw [at_]
          exact chain.payerNoProgram
        · change rentExemptMinBalance d.c.rent 165 ≤ ((seen d).acct InitDexAcc.vault).lamports.toNat +
            ((seen d).acct InitDexAcc.payer).lamports.toNat
          rw [at_, at_]
          change _ ≤ (d.c.acctOrEmpty d.vault.key).lamports.toNat + (d.c.acctOrEmpty d.payer.key).lamports.toNat
          omega
      rent := chain.usualRent
      tokenProgram := tokenKey
      mintOwned := by
        change ((seen d).acct InitDexAcc.mint).owner = splTokenProgId
        rw [at_]
        exact mintOwner
      mintSize := by
        change ((seen d).acct InitDexAcc.mint).data.size = 82
        rw [at_]
        exact mintSize
      mintReady := by
        change byteArrayRead ((seen d).acct InitDexAcc.mint).data 45 = 1
        rw [at_]
        exact ready
      plain := mintKey }
  refine Handler.createTokenEntry_runs dexVault initDex (dupErr := _) (returns := d.returns) d.policy d.unlinked
    chain.notToken d.fits d.enough unique (by
      rw [two]
      decide) (x := seen d) rfl (safe _ _) (bounded _ _)
    (v := ⟨UInt64.ofNat d.ix.size, d.flags, byteArrayRead d.mint.old.data 44, byteArrayRead d.mint.old.data 45,
      byteArrayReadU32 d.mint.old.data 46, d.mint.key, d.vault.key⟩) (new := ()) (fun p member => ?_)
    (fun p member => by cases member) ?_ ?_ can (by seeds_apart)
  · simp only [initDex, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact blank
    · exact payer
    · exact vault
    · exact mint
  · have mintData : (seen d).acct InitDexAcc.mint = d.mint.old := at_ InitDexAcc.mint
    change Except.ok _ = Except.ok _
    refine congrArg Except.ok ?_
    change InitDexRead.mk (UInt64.ofNat (seen d).ix.size) (byteArrayRead (seen d).ix 1)
      (byteArrayRead ((seen d).acct InitDexAcc.mint).data 44) (byteArrayRead ((seen d).acct InitDexAcc.mint).data 45)
      (byteArrayReadU32 ((seen d).acct InitDexAcc.mint).data 46) ((seen d).key InitDexAcc.mint)
      ((seen d).key InitDexAcc.vault) = _
    rw [mintData, saw.data]
    rfl
  · have first : (UInt64.ofNat d.ix.size == 2) = true := by
      rw [two]
      rfl
    have third : (byteArrayRead d.mint.old.data 45 == 1) = true := by
      rw [ready]
      rfl
    have last : (d.allowFreeze != 0 || byteArrayReadU32 d.mint.old.data 46 == 0) = true := by
      by_cases none_ : d.allowFreeze = 0
      · rw [(freeze none_).2.2.2, Bool.or_eq_true]
        exact .inr rfl
      · rw [Bool.or_eq_true]
        exact .inl (bne_iff_ne.mpr none_)
    change (Scalar.require (UInt64.ofNat d.ix.size == 2) _ >>= fun _ =>
      Scalar.require (decide (d.flags ≤ 3)) _ >>= fun _ =>
      Scalar.require (byteArrayRead d.mint.old.data 45 == 1) _ >>= fun _ =>
      Scalar.require (d.allowFreeze != 0 || byteArrayReadU32 d.mint.old.data 46 == 0) _).eval = .ok ()
    rw [first, decide_eq_true atMost, third, last]
    rfl

theorem works : Works := fun d => ⟨onlyIfAllowed d, ifAllowed d⟩

/-! ### The vault is locked -/

/-- Eight bytes that are those of a word are read as that word. `s` is any state: the word is written to it and
read back. -/
theorem word_back (s : SvmState) (ba : ByteArray) (off : Nat) (w : UInt64)
    (bytes : ∀ i < 8, (u64ToLeBytes w)[i]? = some (byteArrayRead ba (off + i))) : byteArrayReadU64 ba off = w := by
  have read : (s.writeU64 0 w).readU64 0 = w := readU64_writeU64_same' ..
  refine (MemBytes.readU64_byteArray_of_mem (s := s.writeU64 0 w) (p := 0) fun i small => ?_).symm.trans read
  have here := HandlerCpiWriteback.u64ToLeBytes_readU64_get (s.writeU64 0 w) 0 i small
  rw [read, bytes i small, Option.some.injEq, UInt64.zero_add] at here
  rw [UInt64.zero_add]
  exact here.symm

/-- Bytes 32 to 63 of a new token account are its authority. -/
theorem authority_bytes (mint authority : Pubkey) (j : Nat) (small : j < 32) :
    some (byteArrayRead (tokenAccountData mint authority) (32 + j)) = (pubkeyToBytes authority)[j]? := by
  have long (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl
  have size : (tokenAccountData mint authority).size = 165 := rfl
  have inside : 32 + j < (tokenAccountData mint authority).size := by omega
  rw [byteArrayRead, dite_eq_left inside]
  change some ((tokenAccountData mint authority).data[32 + j]'inside) = _
  rw [← Array.getElem?_eq_getElem]
  change (pubkeyToBytes mint ++ pubkeyToBytes authority ++ List.replicate 44 0 ++ [1] ++
    List.replicate 56 0).toArray[32 + j]? = _
  rw [List.getElem?_toArray, List.getElem?_append_left, List.getElem?_append_left, List.getElem?_append_left,
    List.getElem?_append_right]
  · rw [long, Nat.add_sub_cancel_left]
  all_goals
    simp only [List.length_append, List.length_replicate, List.length_singleton, long]
    omega

/-- The authority of a new token account is read from its bytes. -/
theorem authority_back (s : SvmState) (mint authority : Pubkey) :
    byteArrayReadPubkey (tokenAccountData mint authority) 32 = authority := by
  have word : ∀ (at_ : Nat) (w : UInt64), (∀ i < 8, (pubkeyToBytes authority)[at_ + i]? = (u64ToLeBytes w)[i]?) →
      at_ + 8 ≤ 32 → byteArrayReadU64 (tokenAccountData mint authority) (32 + at_) = w := fun at_ w same fits => by
    refine word_back s _ _ w fun i small => ?_
    rw [← same i small, ← authority_bytes mint authority (at_ + i) (by omega), Nat.add_assoc]
  have w0 : byteArrayReadU64 (tokenAccountData mint authority) 32 = authority.w0 :=
    word 0 authority.w0 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w1 : byteArrayReadU64 (tokenAccountData mint authority) (32 + 8) = authority.w1 :=
    word 8 authority.w1 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w2 : byteArrayReadU64 (tokenAccountData mint authority) (32 + 16) = authority.w2 :=
    word 16 authority.w2 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  have w3 : byteArrayReadU64 (tokenAccountData mint authority) (32 + 24) = authority.w3 :=
    word 24 authority.w3 (fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl) (by decide)
  unfold byteArrayReadPubkey
  rw [w0, w1, w2, w3]

theorem vaultIsLocked : VaultIsLocked := by
  intro d ok chain
  obtain ⟨⟨made, same, -⟩⟩ := And.intro (vaultIsNew d ok) True.intro
  have vault : d.after.acctOrEmpty d.vault.key = { d.c.acctOrEmpty d.vault.key with
      owner := splTokenProgId, lamports := (d.committed.acctOrEmpty d.vault.key).lamports,
      data := tokenAccountData d.mint.key d.vault.key } := by
    change d.vault.new = _
    rw [same]
    change d.committed.acctOrEmpty d.vault.key = _
    have there := made.there
    generalize (d.committed.acctOrEmpty d.vault.key).lamports = l at there
    unfold Chain.acctOrEmpty
    rw [there]
    rfl
  unfold Percolator.Core.Audit.Locked
  rw [vault]
  exact ⟨fun eq => chain.notToken eq.symm, authority_back d.start _ _, (tokenOptions _ _).1, chain.vaultNoKey⟩

/-! ### A call that succeeds -/

def exampleProgram : Pubkey := ⟨1, 0, 0, 0⟩
def exampleDex : Pubkey := ⟨2, 0, 0, 0⟩
def examplePayer : Pubkey := ⟨3, 0, 0, 0⟩
def exampleMint : Pubkey := ⟨4, 0, 0, 0⟩

/-- The three accounts of the example that are there: a blank dex, a payer with SOL and a mint that nobody can
freeze. -/
def dexAccount : ChainAcct :=
  { key := exampleDex, owner := exampleProgram, lamports := 1000000, data := ⟨(List.replicate 80 0).toArray⟩ }

def payerAccount : ChainAcct :=
  { key := examplePayer, owner := systemProgId, lamports := 1000000000, data := ByteArray.empty }

def mintAccount : ChainAcct :=
  { key := exampleMint, owner := splTokenProgId, lamports := 1000000,
    data := ⟨((List.replicate 82 0).set 45 1).toArray⟩ }

def chain : Chain where
  accts k := if k = exampleDex then some dexAccount else if k = examplePayer then some payerAccount
    else if k = exampleMint then some mintAccount else none
  keysConsistent k a found := by
    split at found
    · next same =>
      cases found
      exact same.symm
    split at found
    · next same =>
      cases found
      exact same.symm
    split at found
    · next same =>
      cases found
      exact same.symm
    cases found

def metas (vault : Pubkey) : List TxAccMeta :=
  [⟨exampleDex, true⟩, ⟨examplePayer, true⟩, ⟨exampleMint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩,
    ⟨systemProgId, false⟩]

def signers : List Pubkey := [exampleDex, examplePayer]

def data : ByteArray := ⟨#[IxOp.initDex, 0]⟩

/-- The successful call of the example, with what it was called on. -/
theorem exampleCall (vault : Pubkey) (atSeeds : AtCanonical (vaultSeeds exampleDex) exampleProgram vault)
    (apart : vault ∉ [exampleDex, examplePayer, exampleMint, splTokenProgId, systemProgId]) :
    ∃ d : Call, d.OnChain ∧ d.ok ∧ d.vault.key = vault ∧ d.c = chain ∧ d.pid = exampleProgram ∧ d.sg = signers ∧
      d.metas = metas vault := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  obtain ⟨notDex, notPayer, notMint, notToken, notSystem⟩ := apart
  have absent : chain.acctOrEmpty vault = emptyChainAcct vault := by
    simp only [Chain.acctOrEmpty, chain, notDex, notPayer, notMint, ↓reduceIte]
    rfl
  have bounds : AgaveTxBounds chain (metas vault) signers data := by
    refine ⟨show 6 ≤ 255 by decide, fun m member => ?_, ?_⟩
    · simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · change (chain.acctOrEmpty vault).data.size + _ < _
        rw [absent]
        change 0 + ABI.accStrideRoundAdd.toNat < 2 ^ 64
        decide +kernel
      all_goals decide +kernel
    · have dexIs : chain.acctOrEmpty exampleDex = dexAccount := rfl
      have payerIs : chain.acctOrEmpty examplePayer = payerAccount := rfl
      have mintIs : chain.acctOrEmpty exampleMint = mintAccount := rfl
      simp +decide [txAccSpecs, txAccSpecsAux, findKeyIdx, metaIsWritable, metas, signers, dexIs, payerIs, mintIs,
        absent, totalAccsBytes, accOffsetNat, SerializedAccSpec.stride, show exampleDex ≠ vault from Ne.symm notDex,
        show examplePayer ≠ vault from Ne.symm notPayer, show exampleMint ≠ vault from Ne.symm notMint,
        show vault ≠ splTokenProgId from notToken, show vault ≠ systemProgId from notSystem]
      simp only [show chain.acctOrEmpty splTokenProgId = emptyChainAcct splTokenProgId from rfl,
        show chain.acctOrEmpty systemProgId = emptyChainAcct systemProgId from rfl, emptyChainAcct, dexAccount,
        payerAccount, mintAccount]
      decide +kernel
  let d : Audit.InitDex.Call :=
    { c := chain, pid := exampleProgram, sg := signers, ix := data, metas := metas vault, cpi := defaultCpiHandler
      linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := bounds
      opcode := ⟨by decide, rfl⟩, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have vaultIs : d.vault.old = emptyChainAcct vault := absent
  have onChain : d.OnChain :=
    { usualRent := show UsualRent chain.rent from ⟨by decide, by decide, .inl rfl⟩
      notToken := show exampleProgram ≠ splTokenProgId by decide
      payerNoProgram := rfl
      vaultNoProgram := by
        rw [vaultIs]
        rfl
      vaultNoKey := fun member => by
        change vault ∈ [exampleDex, examplePayer] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same
        · exact notDex same
        · exact notPayer same }
  have writableVault : metaIsWritable (metas vault) vault = true := by
    simp [metaIsWritable, metas]
  have writableDex : metaIsWritable (metas vault) exampleDex = true := by
    simp [metaIsWritable, metas]
  have writablePayer : metaIsWritable (metas vault) examplePayer = true := by
    simp [metaIsWritable, metas]
  have allowed : d.Allowed := by
    refine ⟨rfl, ?_, rfl, writableDex, show exampleDex ∈ signers by decide, ?_, writablePayer,
      show examplePayer ∈ signers by decide, ?_, rfl, rfl, ?_, show (0 : UInt8) ≤ 3 by decide, fun _ => ?_,
        atSeeds, writableVault, ?_⟩
    · change [exampleDex, examplePayer, exampleMint, vault, splTokenProgId, systemProgId].Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨by decide, by decide, Ne.symm notDex, by decide, by decide⟩,
        ⟨by decide, Ne.symm notPayer, by decide, by decide⟩, ⟨Ne.symm notMint, by decide, by decide⟩,
        ⟨notToken, notSystem⟩, by decide⟩
    · exact ⟨show (1000000 : UInt64) ≠ 0 by decide, rfl, rfl, by
        change byteArrayReadU32 dexAccount.data 0 = 0
        decide +kernel⟩
    · refine ⟨show examplePayer ∈ signers by decide, writablePayer, fun _ => ⟨⟨rfl, rfl⟩, ?_⟩⟩
      change rentExemptMinBalance chain.rent 165 - d.vault.old.lamports.toNat ≤ 1000000000
      rw [vaultIs]
      change rentExemptMinBalance chain.rent 165 - 0 ≤ 1000000000
      decide +kernel
    · refine ⟨show (1000000 : UInt64) ≠ 0 by decide, rfl, rfl, ?_, show exampleMint ≠ nativeMintPubkey by decide⟩
      change byteArrayRead mintAccount.data 45 = 1
      decide +kernel
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · change byteArrayRead mintAccount.data 45 = 1
        decide +kernel
      · change byteArrayReadU32 mintAccount.data 46 = 0
        decide +kernel
    · change d.vault.old.owner = systemProgId ∧ d.vault.old.data.size = 0
      rw [vaultIs]
      exact ⟨rfl, rfl⟩
  exact ⟨d, onChain, ifAllowed d onChain allowed, rfl, rfl, rfl, rfl, rfl⟩

/-- The address of the example's vault. -/
def exampleVault : Pubkey := ⟨6700022240891051887, 4338780936251917932, 10326499443491287751, 12378113775935735527⟩

/-- The kernel runs the search for the address. -/
theorem exampleVault_is : AtCanonical (vaultSeeds exampleDex) exampleProgram exampleVault :=
  ⟨254, by
    unfold CanonicalBump
    decide +kernel⟩

theorem exampleVault_apart :
    exampleVault ∉ [exampleDex, examplePayer, exampleMint, splTokenProgId, systemProgId] := by decide

theorem exampleExists : Example :=
  have ⟨d, onChain, ok, _⟩ := exampleCall exampleVault exampleVault_is exampleVault_apart
  ⟨d, onChain, ok⟩

/-! ### The step of a history -/

/-- A call that succeeds passed exactly the six accounts. -/
theorem exact_count (run : Attempt Percolator.Core.program IxOp.initDex 0) (ok : run.ok) :
    run.metas.length = InitDexAcc.count := by
  obtain ⟨post, done, -⟩ := ok
  rw [run.at_start routed] at done
  have same : run.start.mem = (serializeTx run.c run.metas run.sg run.ix run.pid).mem := rfl
  change CheckedDispatch.exactly InitDexAcc.count initDexBody Err.invalidArgument ACC_MEM_LO run.start =
    .ok () post at done
  rw [CheckedDispatch.exactly_run run.fits same] at done
  split at done
  · cases done
  split at done
  · cases done
  omega

open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Proofs.Never in
/-- Over histories, InitDex takes no dex, market or portfolio away and names none. -/
theorem opStep_initDex : OpStep IxOp.initDex :=
  opStep_of_handler Percolator.Core.itself fun _ run ran _ _ _ => by
    let d : Call := { run with enough := Nat.le_of_eq (exact_count run ran).symm }
    have ok : d.ok := ran
    change Step d.pid d.c d.committed
    -- an account that holds a record afterwards, or a dex before, is as before
    have record : ∀ k, ¬ Small (d.committed.acctOrEmpty k).data.size →
        d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k big =>
      (changed d ok k).elim id fun h => absurd h.2.1 big
    have big : ∀ k, (d.committed.acctOrEmpty k).data.size = Rec.Market.size.toNat ∨
        (d.committed.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat →
        d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k long => record k fun small =>
      long.elim small.not_record.1 small.not_record.2
    refine ⟨fun x live => ?_, fun x k is => ?_, fun x k is => ?_, fun x is => ?_, fun x live => ?_⟩
    · have long : (d.c.acctOrEmpty x).data.size = Rec.Dex.size.toNat := live.1.2.1
      have same : d.committed.acctOrEmpty x = d.c.acctOrEmpty x := by
        refine (changed d ok x).elim id fun ⟨_, _, blank⟩ => ?_
        rcases blank with zero | none_
        · exact absurd (live.1.2.2.symm.trans zero) (by decide)
        · exact absurd (long.symm.trans none_) (by decide)
      unfold LiveDex DexOf dexAt
      rw [same]
      exact ⟨live, UInt64.le_refl _⟩
    · have same := big k (.inl is.2.1)
      refine .inl ⟨?_, ?_⟩
      · unfold MarketOf marketAt at is ⊢
        rwa [same] at is
      · unfold marketAt
        rw [same]
        exact counters_refl _
    · have same := big k (.inr is.2.1)
      refine .inl ?_
      unfold PortfolioOf portfolioAt at is ⊢
      rwa [same] at is
    · by_cases dex : x = d.dex.key
      · subst dex
        have made := dexAsAsked d ok
        obtain ⟨-, isNew, _, -, asked⟩ := made
        have funded : (d.after.acctOrEmpty d.dex.key).lamports ≠ 0 := isNew.1
        have same : d.committed.acctOrEmpty d.dex.key = d.after.acctOrEmpty d.dex.key :=
          (d.after_survivor ok funded).symm
        refine .inr ⟨same ▸ funded, ?_⟩
        have next : (dexAt d.after d.dex.key).nextMarketId = 1 := by
          change d.dex.after.nextMarketId = 1
          rw [asked]
        unfold dexAt
        rw [same]
        change (dexAt d.after d.dex.key).nextMarketId ≠ 0
        rw [next]
        decide
      · refine .inl ?_
        have made := (vaultIsNew d ok).1
        unfold DexOf at is ⊢
        by_cases vault : x = d.vault.key
        · have size : (d.committed.acctOrEmpty d.vault.key).data.size = 165 := by
            unfold Chain.acctOrEmpty
            rw [made.there]
            rfl
          exact absurd (size.symm.trans (vault ▸ is.2.1)) (by decide)
        by_cases payer : x = d.payer.key
        · subst payer
          rw [made.payerKept] at is
          exact is
        rw [(nothingElse d ok).1 x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨dex, payer, vault⟩)] at is
        exact is
    · have long : (d.c.acctOrEmpty x).data.size = Rec.Dex.size.toNat := live.1.2.1
      have same : d.committed.acctOrEmpty x = d.c.acctOrEmpty x := by
        refine (changed d ok x).elim id fun ⟨_, _, blank⟩ => ?_
        rcases blank with zero | none_
        · exact absurd (live.1.2.2.symm.trans zero) (by decide)
        · exact absurd (long.symm.trans none_) (by decide)
      unfold dexAt
      rw [same]

/-- Op 0 over a history: it keeps every DEX sane, for it only makes accounts too small to be a record. -/
theorem saneOpStep_initDex : SaneOpStep IxOp.initDex :=
  saneOpStep_of opStep_initDex fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler Percolator.Core.itself
      (Q := fun _ b => ∀ dex, Percolator.Core.Audit.Positions.Sane b dep.progId dex) reached byte step fun run ran pid same dex => by
        let d : Call := { run with enough := Nat.le_of_eq (exact_count run ran).symm }
        refine sane_of_same (later := Percolator.DexSol.committed_later d ran)
            (fun k => (changed d ran k).imp id fun h => ⟨h.1, h.2.1⟩) ?_
          (by
            rw [← pid]
            refine dex_committed d ran fun was => ?_
            change (run.c.acctOrEmpty dex).lamports ≠ 0
            rw [same]
            refine (sane dex).2.2.2 dex (.inl ⟨rfl, ?_⟩)
            rw [← same, ← pid]
            exact was)
        change Percolator.Core.Audit.Positions.Sane run.c dep.progId dex
        rw [same]
        exact sane dex


theorem promises : Promises :=
  ⟨works, dexAsAsked, vaultIsNew, nothingElse, startsBacked, vaultIsLocked, exampleExists⟩

end Percolator.Core.Proofs.InitDex

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.InitDex."
