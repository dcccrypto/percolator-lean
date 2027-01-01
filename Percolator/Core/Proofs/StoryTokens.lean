import Percolator.Core.Proofs.StoryCalls
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Proofs.WithdrawSane

/-!
# One history of Core: payments in and out
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit

variable {w w' : World}

/-! ### Token accounts -/

theorem around {a b b' c : List UInt8} (i : Nat) (same : b.length = b'.length)
    (outside : i < a.length ∨ a.length + b.length ≤ i) : (a ++ (b ++ c))[i]? = (a ++ (b' ++ c))[i]? := by
  rcases outside with low | high
  · rw [List.getElem?_append_left low, List.getElem?_append_left low]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), same]

/-- Two token accounts of one owner differ only in the balance. -/
theorem token_bytes (owner : Pubkey) (n m : UInt64) (i : Nat) (outside : i < 64 ∨ 72 ≤ i) :
    byteArrayRead (tokenData owner n) i = byteArrayRead (tokenData owner m) i := by
  have long (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl
  have eight (v : UInt64) : (u64ToLeBytes v).length = 8 := rfl
  have get (v : UInt64) : byteArrayRead (tokenData owner v) i = (((pubkeyToBytes mint ++ pubkeyToBytes owner) ++
      (u64ToLeBytes v ++ (List.replicate 36 0 ++ [1] ++ List.replicate 56 0)))[i]?).getD 0 := by
    unfold byteArrayRead tokenData
    simp only [List.append_assoc]
    split
    · next h =>
      change (List.toArray _)[i]'h = _
      rw [List.getElem_toArray, List.getElem?_eq_getElem, Option.getD_some]
    · next h =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
      rfl
  rw [get, get, around i ((eight n).trans (eight m).symm)
    (by simpa only [List.length_append, long, eight] using outside)]

theorem token_half (owner : Pubkey) (n : UInt64) (off : Nat)
    (zero : ∀ i < 4, byteArrayRead (tokenData owner n) (off + i) = 0) :
    byteArrayReadU32 (tokenData owner n) off = 0 := by
  unfold byteArrayReadU32
  rw [show byteArrayRead (tokenData owner n) off = 0 from zero 0 (by decide), zero 1 (by decide), zero 2 (by decide),
    zero 3 (by decide)]
  rfl

theorem token_amount (owner : Pubkey) (n : UInt64) : byteArrayReadU64 (tokenData owner n) 64 = n :=
  word_in fun i small => match i, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem token_size (owner : Pubkey) (n : UInt64) : (tokenData owner n).size = 165 := by
  change (_ ++ List.replicate 56 (0 : UInt8)).length = 165
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  exact congrArg (fun x => x + 36 + 1 + 56) (show (pubkeyToBytes mint).length + (pubkeyToBytes owner).length +
    (u64ToLeBytes n).length = 72 from rfl)

theorem token_plain (owner : Pubkey) (n : UInt64) (k : Pubkey) : ((tokensOf owner n).at_ k).splIsNative = 0 ∧
    ((tokensOf owner n).at_ k).splDelegateOpt = 0 :=
  ⟨token_half owner n 109 fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
    token_half owner n 72 fun i small => match i, small with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩

/-- A call keeps the address of an account and whether it is a program. -/
theorem shell {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey) :
    (d.committed.acctOrEmpty k).key = (d.c.acctOrEmpty k).key ∧
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  have key_of (c : Chain) : (c.acctOrEmpty k).key = k := by
    unfold Chain.acctOrEmpty
    split
    · exact c.keysConsistent _ _ ‹_›
    · rfl
  refine ⟨(key_of _).trans (key_of _).symm, ?_⟩
  unfold Attempt.committed
  split
  · next post _ =>
    by_cases writable : metaIsWritable d.metas k = true
    · obtain ⟨_, _, _, _, now⟩ := DslCreateRecord.commitIx_writable_slot d.c d.metas d.sg post writable
      rw [show (commitIx d.c d.metas d.sg post).acctOrEmpty k = _ from by
        unfold Chain.acctOrEmpty
        rw [now]]
      rfl
    · have kept := (commitIx_accts_cases d.c d.metas d.sg post k).resolve_right
        fun ⟨_, _, _, yes, _⟩ => writable yes
      unfold Chain.acctOrEmpty
      rw [kept]
  · rfl

theorem same_account {a b : ChainAcct} (key : a.key = b.key) (owner : a.owner = b.owner)
    (lamports : a.lamports = b.lamports) (data : a.data = b.data) (program_ : a.executable = b.executable) : a = b := by
  cases a
  cases b
  cases key
  cases owner
  cases lamports
  cases data
  cases program_
  rfl

/-- A token account of which only the balance changes, from `n` to `m`. -/
theorem token_now {entry : Ptr → SolanaM Unit} {op : UInt8} {len : Nat} {d : Attempt entry op len}
    {k owner : Pubkey} {n m : UInt64} (old : d.c.acctOrEmpty k = (tokensOf owner n).at_ k)
    (only : LeanSVM.Verify.OnlyBalance (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k))
    (amount : (d.committed.acctOrEmpty k).splAmount = m) :
    d.committed.acctOrEmpty k = (tokensOf owner m).at_ k := by
  have same := shell d k
  rw [old] at only same
  have like : LeanSVM.Verify.OnlyBalance ((tokensOf owner n).at_ k) ((tokensOf owner m).at_ k) :=
    ⟨rfl, (token_size owner m).trans (token_size owner n).symm, fun _ => rfl,
      fun i outside => token_bytes owner m n i outside⟩
  have data := same_token only like (amount.trans (token_amount owner m).symm)
  exact same_account same.1 only.1 (only.2.2.1 (token_plain owner n k).1) data same.2

/-! ### Ops 6, 8 and 24: a payment in -/

open Percolator.Core.Audit.PayIn Percolator.Core.Impl

/-- The data of a call whose only argument is an amount. -/
def amountData (op : UInt8) (n : UInt64) : ByteArray := ⟨⟨op :: u64ToLeBytes n⟩⟩

theorem amount_reads (op : UInt8) (n : UInt64) : byteArrayReadU64 (amountData op n) 1 = n :=
  word_in fun i small => match i, small with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

def payMetas (goal who from_ : Pubkey) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨goal, true⟩, ⟨who, false⟩, ⟨from_, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩]

/-- `who` pays `n` tokens from `from_` into `goal`. -/
def payCall (small : Small w) (kind : Goal) (goal who from_ : Pubkey) (n : UInt64)
    (once : ((payMetas goal who from_).map TxAccMeta.key).Nodup) : PayIn.Call kind :=
  call w (payMetas goal who from_) [who] (amountData kind.op n) (Nat.le_refl 7) ⟨show 0 < 9 by decide, rfl⟩
    (setup small (show 7 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) once)

theorem pay_step (small : Small w) (kind : Goal) (goal who from_ : Pubkey) (n : UInt64)
    (once : ((payMetas goal who from_).map TxAccMeta.key).Nodup) (o b : Body) (had left held holds_ : UInt64)
    (was : o.at_ goal ∈ allAccounts w) (source : (tokensOf who had).at_ from_ ∈ allAccounts w)
    (pool : (tokensOf vault held).at_ vault ∈ allAccounts w)
    (allowed : (payCall small kind goal who from_ n once).Allowed)
    (ready : (payCall small kind goal who from_ n once).TokensReady)
    (like : b.owner = o.owner ∧ b.lamports = o.lamports ∧ b.lamports ≠ 0)
    (data : ∀ x, kind.Got o.data x.data n → kind.Takes x program dex →
      (kind = .portfolio → ∀ j < 8, positionIn x.data j = positionIn o.data j) → x.data = b.data)
    (sums : left.toNat + n.toNat = had.toNat ∧ holds_.toNat = held.toNat + n.toNat) (slot : w'.slot = w.slot)
    (known : ∀ m ∈ payMetas goal who from_, m.isWritable = true → m.key ∈ keys)
    (signs : ed25519IsOffCurve who = false)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨
      a ∈ [b.at_ goal, (tokensOf who left).at_ from_, (tokensOf vault holds_).at_ vault])
    (new : ∀ a ∈ [b.at_ goal, (tokensOf who left).at_ from_, (tokensOf vault holds_).at_ vault], a ∈ allAccounts w') :
    Leads w (payMetas goal who from_) [who] (amountData kind.op n) w' := by
  let d := payCall small kind goal who from_ n once
  have set := setup (w := w) (metas := payMetas goal who from_) (sg := [who]) (ix := amountData kind.op n) small
    (show 7 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) once
  have ok : d.ok := PayIn.works kind d allowed ready set
  obtain ⟨got, onlyData, takes, places⟩ := goalGetsIt kind d ok
  obtain ⟨-, -, -, moved⟩ := tokensArrive kind d ok
  have amount : d.amount = n := amount_reads _ _
  have before : d.goal.old = o.at_ goal := holds was
  have from_was : d.c.acctOrEmpty from_ = (tokensOf who had).at_ from_ := holds source
  have pool_was : d.c.acctOrEmpty vault = (tokensOf vault held).at_ vault := holds pool
  rw [before, amount] at got
  rw [before] at places
  have moved : Transferred d.c d.committed d.dex.before.quoteMint from_ vault who n := amount ▸ moved
  have plain := token_plain who had from_
  rw [← from_was] at plain
  have leftIs := moved.left
  have arrived := moved.arrived
  rw [from_was, show ((tokensOf who had).at_ from_).splAmount = had from token_amount who had] at leftIs
  rw [pool_was, show ((tokensOf vault held).at_ vault).splAmount = held from token_amount vault held] at arrived
  have fromNow : (d.committed.acctOrEmpty from_).splAmount = left := UInt64.toNat_inj.mp (by omega)
  have poolNow : (d.committed.acctOrEmpty vault).splAmount = holds_ := UInt64.toNat_inj.mp (by omega)
  refine leads [b.at_ goal, (tokensOf who left).at_ from_, (tokensOf vault holds_).at_ vault] ok
    (nothingElseChanges kind d ok).1 slot known (fun k in_ => List.mem_singleton.mp in_ ▸ signs) kept
    fun a member => ⟨new a member, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact data_now ok before onlyData.2.1 like (data _ got takes places)
  · exact token_now from_was (moved.sourceByOwner plain.2) fromNow
  · exact token_now pool_was moved.destinationBytes poolNow

/-! ### Op 7: a withdrawal -/

def withdrawMetas (who : Who) (to : Pubkey) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨who.place, true⟩, ⟨who.key, false⟩, ⟨to, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩,
    ⟨market, false⟩]

/-- `who` takes `n` out, to the token account `to`. The market is passed too, for an open position. -/
def withdrawCall (small : Small w) (who : Who) (to : Pubkey) (n : UInt64)
    (once : ((withdrawMetas who to).map TxAccMeta.key).Nodup) : Withdraw.Call :=
  call w (withdrawMetas who to) [who.key] (amountData IxOp.withdrawCollateral n) (show 7 ≤ 8 by decide)
    ⟨show 0 < 9 by decide, rfl⟩
    (setup small (show 8 ≤ MAX_TX_ACCOUNTS by decide) (show 9 ≤ _ by decide) once)

/-- The portfolio is one after a withdrawal too. -/
theorem withdraw_record (d : Withdraw.Call) (ok : d.ok) :
    IsRecord d.pfl.new d.pid Rec.Portfolio.accountSize Rec.Portfolio.marker := by
  have was := (Withdraw.allowed_of_ok d ok).1.2.2.2.2.2.2.1
  obtain ⟨p⟩ : Nonempty (Withdraw.Did d) := ⟨Withdraw.did ok⟩
  have new := p.pflAfter ok
  have only := (Withdraw.yourFreeMoneyPays d ok).2.1
  refine ⟨?_, ?_, only.2.2.trans was.2.2.1, Withdraw.capital_marker new was.2.2.2⟩
  · rw [only.2.1]
    exact was.1
  · rw [only.2.1]
    exact was.2.1

theorem withdraw_step (small : Small w) (who : Who) (to owner : Pubkey) (n : UInt64)
    (once : ((withdrawMetas who to).map TxAccMeta.key).Nodup) (b : Body) (had now_ held left : UInt64)
    (dest : (tokensOf owner had).at_ to ∈ allAccounts w)
    (pool : (tokensOf vault held).at_ vault ∈ allAccounts w)
    (allowed : (withdrawCall small who to n once).Allowed)
    (ready : (withdrawCall small who to n once).TokensReady)
    (like : b.owner = (w.of who).owner ∧ b.lamports = (w.of who).lamports ∧ b.lamports ≠ 0)
    (will : IsBody b Rec.Portfolio.accountSize Rec.Portfolio.marker)
    (record : let old := Rec.Portfolio.readBytes (w.of who).data
      { old with capital := old.capital - n } = Rec.Portfolio.readBytes b.data)
    (places : ∀ j < 8, positionIn b.data j = positionIn (w.of who).data j)
    (sums : left.toNat + n.toNat = held.toNat ∧ now_.toNat = had.toNat + n.toNat) (slot : w'.slot = w.slot)
    (known : ∀ m ∈ withdrawMetas who to, m.isWritable = true → m.key ∈ keys)
    (kept : ∀ a ∈ allAccounts w', a ∈ allAccounts w ∨
      a ∈ [b.at_ who.place, (tokensOf owner now_).at_ to, (tokensOf vault left).at_ vault])
    (new : ∀ a ∈ [b.at_ who.place, (tokensOf owner now_).at_ to, (tokensOf vault left).at_ vault],
      a ∈ allAccounts w') :
    Leads w (withdrawMetas who to) [who.key] (amountData IxOp.withdrawCollateral n) w' := by
  let d := withdrawCall small who to n once
  have ok : d.ok := Withdraw.works d allowed ready
  obtain ⟨after, onlyData, samePlaces⟩ := Withdraw.yourFreeMoneyPays d ok
  have before : d.pfl.old = (w.of who).at_ who.place := holds (of_in who)
  have amount : d.amount = n := amount_reads _ _
  have newRecord : Rec.Portfolio.readBytes d.pfl.new.data = Rec.Portfolio.readBytes b.data := by
    rw [← record, ← amount]
    refine Eq.trans after ?_
    unfold AttemptAccount.before
    rw [before]
    rfl
  have newPlaces : ∀ j < 8, positionIn d.pfl.new.data j = positionIn b.data j := fun j low => by
    rw [samePlaces j low, before]
    exact (places j low).symm
  have to_was : d.c.acctOrEmpty to = (tokensOf owner had).at_ to := holds dest
  have pool_was : d.c.acctOrEmpty vault = (tokensOf vault held).at_ vault := holds pool
  have plain := token_plain vault held vault
  have funded : FundedTransfer d.vault.old d.dest.old d.amount := by
    refine ⟨?_, ?_, fun no => absurd ?_ no⟩
    · change (d.c.acctOrEmpty vault).lamports ≠ 0
      rw [pool_was]
      exact show tokenRent ≠ 0 by decide +kernel
    · change (d.c.acctOrEmpty to).lamports ≠ 0
      rw [to_was]
      exact show tokenRent ≠ 0 by decide +kernel
    · change (d.c.acctOrEmpty vault).splIsNative = 0
      rw [pool_was]
      exact plain.1
  have moved := Withdraw.tokensArrive d ok funded
  have moved : Transferred d.c d.after d.dex.before.quoteMint vault to vault n := amount ▸ moved
  rw [← pool_was] at plain
  have leftIs := moved.left
  have arrived := moved.arrived
  rw [pool_was, show ((tokensOf vault held).at_ vault).splAmount = held from token_amount vault held] at leftIs
  rw [to_was, show ((tokensOf owner had).at_ to).splAmount = had from token_amount owner had] at arrived
  -- both token accounts have SOL, so they are the same before the empty accounts are removed
  have both := moved.sourceByOwner plain.2
  have poolSame := committed_of_new d ok vault (by
    rw [both.2.2.1 plain.1, pool_was]
    exact show tokenRent ≠ 0 by decide +kernel)
  have toSame := committed_of_new d ok to (by
    rw [moved.unwrapped plain.1, to_was]
    exact show tokenRent ≠ 0 by decide +kernel)
  have poolBytes := both
  have toBytes := moved.destinationBytes
  rw [← poolSame] at poolBytes leftIs
  rw [← toSame] at toBytes arrived
  have poolNow : (d.committed.acctOrEmpty vault).splAmount = left := UInt64.toNat_inj.mp (by omega)
  have toNow : (d.committed.acctOrEmpty to).splAmount = now_ := UInt64.toNat_inj.mp (by omega)
  refine leads [b.at_ who.place, (tokensOf owner now_).at_ to, (tokensOf vault left).at_ vault] ok
    (Withdraw.nothingElseChanges d ok).1 slot known (fun k in_ => List.mem_singleton.mp in_ ▸ ?_) kept
    fun a member => ⟨new a member, ?_⟩
  · cases who
    all_goals decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact data_now (o := w.of who) ok before onlyData.2.1 like
      (portfolio_is (withdraw_record d ok) will newRecord newPlaces)
  · exact token_now to_was toBytes toNow
  · exact token_now pool_was poolBytes poolNow

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
