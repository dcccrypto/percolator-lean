import Percolator.Insurance.Proofs.DepositPromises
import Percolator.Insurance.Proofs.WithdrawAllowed

/-!
# Percolator.Insurance.Proofs.WithdrawPromises

Op 2 and Op 8 `Withdraw`: sentences 1 to 6 of `Audit/InsuranceWithdraw.lean`.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open WithdrawAllowed
open Percolator.Insurance.Proofs.DepositPromises (withWords)
open Percolator.Insurance.Proofs.DepositAllowed (nat)

variable {kind : PoolKind} (d : Audit.Withdraw kind)

/-- The declared handler in the form that `Meets` asks for. -/
abbrev handler (kind : PoolKind) (now : UInt64) : Handler 2 (Fin InsuranceModule.Withdraw.count) 17 WithdrawV
    WithdrawOut := { withdraw kind now with }

theorem cash_eq : (view d).cash.toNat = d.cash := by
  cases kind
  all_goals rfl

theorem pay_eq : pay (view d) = d.payout := by
  unfold pay part most Audit.Withdraw.payout
  rw [cash_eq]
  by_cases limited : d.waits ∧ ¬ d.ended
  · rw [ite_eq_left limited, ite_eq_left (show (view d).delay ≠ 0 ∧ ¬ (view d).status = STATUS_RESOLVED from limited)]
    rfl
  · rw [ite_eq_right limited, ite_eq_right (show ¬ ((view d).delay ≠ 0 ∧ ¬ (view d).status = STATUS_RESOLVED) from limited)]
    rfl

theorem fine_iff : Fine (view d) d.c.slot ↔ d.Due ∧ 0 < d.least ∧ d.least ≤ d.payout := by
  unfold Fine
  rw [pay_eq]
  constructor
  · rintro ⟨some_, least, held, total, cool, wait, enough⟩
    exact ⟨⟨some_, held, total, cool, wait⟩, least, enough⟩
  · rintro ⟨⟨some_, held, total, cool, wait⟩, least, enough⟩
    exact ⟨some_, least, held, total, cool, wait, enough⟩

/-- What the program checks is what the promise says. -/
theorem allowed_iff : (d.Meets (handler kind d.c.slot) ∧ (withdrawGate kind).matchesPda d.inputs = true ∧
    17 ≤ d.ix.size) ↔ d.Allowed := by
  constructor
  · rintro ⟨⟨count, distinct, sat, v, new, read, computed⟩, gate, long⟩
    obtain ⟨⟨poolW, pool⟩, ⟨receiptW, receipt⟩, signed, ⟨mktW, live, mine, size, mark⟩, destW, vaultW⟩ :=
      (specs_iff d).mp sat
    obtain ⟨other, kinds, dex, market, mint, core, id, ofPool, owner, token, rfl⟩ := (reads_iff d v).mp read
    obtain ⟨due, least, enough⟩ := (fine_iff d).mp ((compute_iff kind d.c.slot _ _ new).mp computed).1
    exact ⟨⟨count, long, distinct, signed, receipt, ofPool, owner, pool, market, dex, mint, core, other, kinds,
      (gate_iff d pool.2.1 market).mp gate, ⟨poolW, receiptW, mktW, destW, vaultW⟩, token⟩,
      ⟨live, mine.trans core.symm, size, mark, id.symm⟩, due, least, enough⟩
  · rintro ⟨⟨count, long, distinct, signed, receipt, ofPool, owner, pool, market, dex, mint, core, other, kinds, gate,
      ⟨poolW, receiptW, mktW, destW, vaultW⟩, token⟩, ⟨live, mine, size, mark, id⟩, due, least, enough⟩
    exact ⟨⟨count, distinct, (specs_iff d).mpr ⟨⟨poolW, pool⟩, ⟨receiptW, receipt⟩, signed,
      ⟨mktW, live, mine.trans core, size, mark⟩, destW, vaultW⟩, view d, outOf (view d),
      (reads_iff d _).mpr ⟨other, kinds, dex, market, mint, core, id.symm, ofPool, owner, token, rfl⟩,
      (compute_iff kind d.c.slot _ _ _).mpr ⟨(fine_iff d).mpr ⟨due, least, enough⟩, rfl⟩⟩,
      (gate_iff d pool.2.1 market).mpr gate, long⟩

theorem room (kind : PoolKind) : STACK_MEM_LO.toNat + (withdrawCpi kind).ixReserve.toNat +
    (withdrawCpi kind).reserve.toNat + 344 ≤ STACK_MEM_HI.toNat := by
  cases kind
  all_goals decide

/-- Everything that a success says. -/
theorem did (ok : d.ok) : d.Allowed ∧ d.CallMade (handler kind d.c.slot) (withdrawCpi kind)
    (fun _ _ _ => true) (view d) (outOf (view d)) := by
  obtain ⟨met, gate, made⟩ := d.met_signed (withdraw kind) dispatch_rows (row kind) (safe kind _) (bounded kind _)
    (sized kind) ok (room := room kind)
  have long : 17 ≤ d.ix.size := d.signed_long (withdraw kind) dispatch_rows (row kind) ok
  have may := (allowed_iff d).mp ⟨met, gate, long⟩
  refine ⟨may, ?_⟩
  obtain ⟨_, _, _, v, new, read, computed⟩ := met
  have is := (reads_iff d v).mp read
  obtain rfl : view d = v := is.2.2.2.2.2.2.2.2.2.2
  obtain rfl : outOf (view d) = new := ((compute_iff kind d.c.slot _ _ new).mp computed).2
  exact (made _ _ read computed).1

theorem data_eq : ((withdrawCpi kind).data (view d) d.c.slot (outOf (view d))).toBytes = d.request := by
  unfold Audit.Withdraw.request
  rw [← pay_eq]
  cases kind
  all_goals rfl

/-- What the program writes: the new data of the pool and of the receipt. -/
abbrev written : List (Pubkey × Contract.Words) := d.writes (handler kind d.c.slot) (view d) (outOf (view d))

/-- It succeeds when Core accepts the payment on the chain that the program made. -/
theorem works_when (may : d.Allowed) (plain : ∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false)
    (asks : ∀ c₁, Wrote d.c c₁ d.pid (written d) → Accepts d.cpi d.core.key d.request d.asked c₁) : d.ok := by
  obtain ⟨met, gate, long⟩ := (allowed_iff d).mpr may
  obtain ⟨⟨_, _, _, _, receipt, _, _, pool, _, _, _, core, _, _, _, ⟨_, _, mktW, destW, vaultW⟩, _⟩, _⟩ := may
  have inPool (off width : Nat) (within : off + width ≤ Pool.size.toNat) :
      off + width ≤ (UInt64.ofNat (d.c.acctOrEmpty (d.key InsuranceModule.Withdraw.pool)).data.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (size_small d _)]
    exact Nat.le_trans within (Nat.le_of_eq pool.2.2.1.symm)
  have count : d.metas.length = InsuranceModule.Withdraw.count := met.count
  have distinct := met.distinct
  refine d.meets_signed (withdraw kind) dispatch_rows (row kind) (safe kind _) (bounded kind _) (sized kind)
    (by dsl_each decide) long met ?_ gate ?_ (room := room kind) (inside := ?_)
  · exact ⟨⟨trivial, trivial, inPool 8 8 (by decide), inPool 152 8 (by decide), inPool 4 1 (by decide)⟩, trivial⟩
  · intro v new read computed _
    obtain rfl : view d = v := ((reads_iff d v).mp read).2.2.2.2.2.2.2.2.2.2
    obtain rfl : outOf (view d) = new := ((compute_iff kind d.c.slot _ _ new).mp computed).2
    have target : TargetKey.eval d.inputs (withdrawCpi kind).target = d.core.key := core
    refine ⟨⟨target.symm, ?_, fun e listed writes => ?_, fun e listed signs => ?_⟩, fun c₁ wrote => ?_⟩
    · change [d.key 3, d.key 4, d.key 0, d.key 5, d.key 6, d.key 7, d.key 8].Nodup
      have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals exact different _ _ (by decide)
    · change e ∈ [((3 : Fin 10), false, false), (4, true, false), (0, false, true), (5, true, false),
        (6, false, false), (7, true, false), (8, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · cases writes
      · exact ⟨mktW, plain _ (.head _)⟩
      · cases writes
      · exact ⟨destW, plain _ (.tail _ (.head _))⟩
      · cases writes
      · exact ⟨vaultW, plain _ (.tail _ (.tail _ (.head _)))⟩
      · cases writes
    · change e ∈ [((3 : Fin 10), false, false), (4, true, false), (0, false, true), (5, true, false),
        (6, false, false), (7, true, false), (8, false, false)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      · cases signs
      · cases signs
      · exact .head _
      · cases signs
      · cases signs
      · cases signs
      · cases signs
    · rw [target]
      rw [data_eq]
      exact asks c₁ wrote
  · exact inPool 24 32 (by decide)

theorem works_if (may : d.Allowed) (accepts : d.CoreAccepts) : d.ok := by
  refine works_when d may accepts.1 fun c₁ wrote => ?_
  obtain ⟨⟨_, _, _, _, receipt, _, _, pool, _⟩, _⟩ := may
  have writes : (written d).map Prod.fst =
      [d.pool.key, d.receipt.key] := rfl
  have others (k : Pubkey) (a : k ≠ d.pool.key) (b : k ≠ d.receipt.key) :
      c₁.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine wrote.others k ?_
    rw [writes]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  refine accepts.2 c₁ others fun k => ?_
  by_cases listed : k ∈ (written d).map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    cases get : d.c.accts p.1 with
    | none =>
      have live : (d.c.acctOrEmpty p.1).lamports ≠ 0 := by
        rw [writes] at listed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with is | is
        · rw [is]
          exact pool.1
        · rw [is]
          exact receipt.1
      exact absurd (by rw [Chain.acctOrEmpty, get]) live
    | some a =>
      unfold Chain.acctOrEmpty
      rw [wrote.written p member a get, get]
      exact ⟨rfl, (congrArg ByteArray.size (DslLifecycle.contract_words_apply_data ..)).trans
        (DslLifecycle.applyWordsBytes_size _ _)⟩
  · rw [wrote.others k listed]
    exact ⟨rfl, rfl⟩

theorem onlyAndAlways : Withdraw.OnlyAndAlwaysIfAllowed := by
  refine ⟨?_, fun d => ⟨fun ok => (did d ok).1, works_if d⟩⟩
  exact fun {kind} => Attempt.exactlyOf (inner := Handler.signedEntry (withdrawGate kind) (withdraw kind)
    (withdrawCpi kind) (dupErr := PErr.aliasedAccounts)) (tooMany := Err.invalidArgument) fun d ok =>
    d.row dispatch_rows (row kind) ok (by decide)

theorem pays : Withdraw.AsksCoreForThePayout := fun d ok => by
  obtain ⟨_, made⟩ := did d ok
  obtain ⟨one, single, is⟩ := made.called
  rw [data_eq] at is
  exact ⟨one, single, is⟩

/-- What is written into the receipt. -/
def receiptFields : List Receipt.Put :=
  let left := d.receipt.before.shares - byteArrayReadU64 d.ix 1
  let out := outOf (view d)
  [.shares left, .pendingWithdrawShares out.requested, .withdrawUnlockSlot out.unlockSlot,
    .exitCapPayout out.limit,
    .minShares (if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left)]

/-- The two accounts of the program, after the call: only the written fields are new. -/
theorem records (ok : d.ok) :
    d.pool.new = withWords d.pool.old
      (Pool.set [.totalShares (d.pool.before.totalShares - byteArrayReadU64 d.ix 1)]).words ∧
    d.receipt.new = withWords d.receipt.old (Receipt.set (receiptFields d)).words := by
  obtain ⟨may, made⟩ := did d ok
  obtain ⟨⟨count, _, distinct, _, receipt, _, _, pool, _⟩, _⟩ := may
  have different (i j : Fin 10) (other : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct other
  have free (i : Fin 10) (apart : i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 7) :
      d.key i ∉ [d.key 4, d.key 5, d.key 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨different _ _ apart.1, different _ _ apart.2.1, different _ _ apart.2.2⟩
  have first := d.newData ok made.wrote (i := InsuranceModule.Withdraw.pool) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    (free 0 (by decide)) pool.1 Pool.readBytes
  have second := d.newData ok made.wrote (i := InsuranceModule.Withdraw.receipt) (List.mem_ofFn.mpr ⟨1, rfl⟩)
    (free 1 (by decide)) receipt.1 Receipt.readBytes
  rw [show afterWrites _ _ = _ from DslLifecycle.contract_words_apply_data ..] at first second
  exact ⟨first, second⟩

theorem onlyData {R : Type} {a : AttemptAccount R} {words : Contract.Words} (live : a.old.lamports ≠ 0)
    (new : a.new = withWords a.old words) : a.OnlyDataChanges := by
  refine ⟨live, by
    rw [new]
    rfl, ?_⟩
  rw [new]
  exact DslLifecycle.applyWordsBytes_size _ _

theorem stays_record {a : ChainAcct} {pid : Pubkey} (ps : List Receipt.Put)
    (is : IsRecord a pid Receipt.size Receipt.marker) :
    IsRecord (withWords a (Receipt.set ps).words) pid Receipt.size Receipt.marker :=
  ⟨is.1, is.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans is.2.2.1,
    Receipt.set_marker _ _ (Nat.le_of_eq is.2.2.1.symm) is.2.2.2⟩

theorem poolHasFewer : Withdraw.PoolHasFewer := fun d ok => by
  obtain ⟨⟨⟨_, _, _, _, _, _, _, pool, _⟩, _, ⟨_, held, total, _⟩, _⟩, _⟩ := did d ok
  have new := (records d ok).1
  have long : Pool.size.toNat ≤ d.pool.old.data.size := Nat.le_of_eq pool.2.2.1.symm
  have after : d.pool.after = { d.pool.before with
      totalShares := d.pool.before.totalShares - byteArrayReadU64 d.ix 1 } := by
    change Pool.readBytes d.pool.new.data = _
    rw [new]
    exact Pool.readBytes_set _ _ long
  have fewer := Nat.le_trans held total
  refine ⟨?_, ?_, onlyData pool.1 new, ?_⟩
  · rw [after]
  · rw [after]
    change (d.pool.before.totalShares - byteArrayReadU64 d.ix 1).toNat + _ = d.pool.before.totalShares.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fewer)]
    exact Nat.sub_add_cancel fewer
  · rw [new]
    exact ⟨pool.1, pool.2.1, (DslLifecycle.applyWordsBytes_size _ _).trans pool.2.2.1, Pool.set_marker _ _ long
      pool.2.2.2⟩

theorem receiptHasFewer : Withdraw.ReceiptHasFewer := fun {kind} d ok => by
  obtain ⟨⟨⟨_, _, _, _, receipt, _⟩, _, ⟨some_, held, _, _, wait⟩, _⟩, _⟩ := did d ok
  have new := (records d ok).2
  have long : Receipt.size.toNat ≤ d.receipt.old.data.size := Nat.le_of_eq receipt.2.2.1.symm
  let burnt := byteArrayReadU64 d.ix 1
  let left := d.receipt.before.shares - burnt
  have rest : left.toNat + d.shares = d.receipt.before.shares.toNat := by
    change (d.receipt.before.shares - burnt).toNat + _ = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr held)]
    exact Nat.sub_add_cancel held
  have after : d.receipt.after = { d.receipt.before with
      shares := left, pendingWithdrawShares := (outOf (view d)).requested
      withdrawUnlockSlot := (outOf (view d)).unlockSlot
      exitCapPayout := (outOf (view d)).limit
      minShares := if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left } := by
    change Receipt.readBytes d.receipt.new.data = _
    rw [new]
    exact Receipt.readBytes_set _ _ long
  have least : (if d.receipt.before.minShares ≤ left then d.receipt.before.minShares else left) =
      Min.min d.receipt.before.minShares left := rfl
  refine ⟨?_, onlyData receipt.1 new, ?_, fun free => ?_, fun waits => ?_⟩
  · rw [after]
    exact rest
  · rw [new]
    exact stays_record _ receipt
  · have none : (view d).delay = 0 := Classical.not_not.mp free
    rw [after]
    unfold outOf
    simp only [none, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, least]
    rfl
  · obtain ⟨asked, _⟩ := wait waits
    have some_ : (view d).delay ≠ 0 := waits
    have out : outOf (view d) =
        { payout := UInt64.ofNat (pay (view d)), requested := d.receipt.before.pendingWithdrawShares - burnt
          unlockSlot := if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else
            d.receipt.before.withdrawUnlockSlot
          limit := if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else
            d.receipt.before.exitCapPayout - UInt64.ofNat (most (view d)) } := by
      unfold outOf
      simp only [some_, ite_false, ne_eq, not_false_eq_true, true_and]
      rfl
    have sub : (d.receipt.before.pendingWithdrawShares - burnt).toNat + d.shares = d.requested := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr asked)]
      exact Nat.sub_add_cancel asked
    rw [after, out, least]
    refine ⟨sub, rfl, ?_⟩
    change (if d.receipt.before.pendingWithdrawShares - burnt = 0 then (0 : UInt64) else
      d.receipt.before.exitCapPayout - UInt64.ofNat (most (view d))).toNat =
      if d.receipt.before.pendingWithdrawShares - burnt = 0 then 0 else
        d.receipt.before.exitCapPayout.toNat - most (view d)
    split
    · rfl
    · have le : most (view d) ≤ d.receipt.before.exitCapPayout.toNat := share_le asked
      have is := nat (Nat.lt_of_le_of_lt le (UInt64.toNat_lt _))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [is]; exact le)), is]

theorem othersDoNotLose : Withdraw.OthersDoNotLose := fun d ok => by
  obtain ⟨⟨_, _, ⟨_, held, total, _⟩, _⟩, _⟩ := did d ok
  have le := Nat.le_trans held total
  have part_ : d.payout ≤ d.shares * d.cash / d.total := by
    unfold Audit.Withdraw.payout
    dsimp only
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  refine ⟨Nat.le_trans part_ (share_le le), ?_⟩
  have most_ : d.payout * d.total ≤ d.shares * d.cash :=
    Nat.le_trans (Nat.mul_le_mul_right _ part_) (Nat.div_mul_le_self _ _)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm d.cash d.shares]
  exact Nat.sub_le_sub_left most_ _

theorem theEndPaysEverybody : Withdraw.TheEndPaysEverybody := fun d ok ended => by
  obtain ⟨⟨_, _, ⟨some_, held, total, _⟩, _⟩, _⟩ := did d ok
  have le : d.shares ≤ d.total := Nat.le_trans held total
  have pays : d.payout = d.shares * d.cash / d.total := by
    unfold Audit.Withdraw.payout
    exact ite_eq_right fun h => h.2 ended
  refine ⟨pays, ?_⟩
  have pos : 0 < d.total := Nat.lt_of_lt_of_le some_ le
  have floor : d.shares * d.cash < d.payout * d.total + d.total := by
    rw [pays]
    exact Nat.lt_div_mul_add pos
  have some' : d.shares * d.cash ≤ d.total * d.cash := Nat.mul_le_mul_right _ le
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm d.cash]
  omega

/-- After the handler's own writes, the call takes nothing from the accounts of this program. -/
theorem ours_kept (ok : d.ok) : ∃ v b, d.KeepsOurs { withdraw kind d.c.slot with } v b := by
  have done := (did d ok).1
  obtain ⟨_, _, _, v, new, read, computed⟩ := ((allowed_iff d).mpr done).1
  have other : d.core.key ≠ d.pid := done.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨v, new, d.signed_calls_keep_ours (fun _ => withdraw kind) dispatch_rows (row kind) (fun _ => safe kind _)
    (fun _ => bounded kind _) (sized kind) other ok read computed (unsigned := fun _ _ _ => rfl)
    (room := room kind)⟩

theorem nothingElse : Withdraw.NothingElse := fun {kind} d ok => ⟨fun k out => by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  obtain ⟨a, b, m, t, v⟩ := out
  refine (did d ok).2.wrote.others k ?_ ?_
  · change k ∉ [d.pool.key, d.receipt.key]
    simp [a, b]
  · change k ∉ [d.mkt.key, d.dest.key, d.vault.key]
    simp [m, t, v], fun q pool receipt own => by
  obtain ⟨_, _, kept⟩ := ours_kept d ok
  exact kept.others d (fun i => match i with
      | 0 => pool
      | 1 => receipt) own⟩

end Percolator.Insurance.Proofs.WithdrawPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawPromises."
