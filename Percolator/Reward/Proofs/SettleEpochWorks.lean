import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslPdaQueryCore
import LeanSVM.Verify.TransactionHandlerSignedWorks
import LeanSVM.Verify.BurnAccepted
import Percolator.Reward.Proofs.SettleEpochPromises

/-!
# Percolator.Reward.Proofs.SettleEpochWorks

Op 3 `SettleEpoch`: an allowed settlement whose `Burn` can go through succeeds; all promises together.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslBoundCpiExt
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SettleEpoch

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : SettleRead :=
  { pot := d.epoch.before.pot, virtBids := d.epoch.before.virtBids, total := d.epoch.before.totalBids,
    endSlot := d.epoch.before.endSlot, rate := d.config.before.rate, minRate := d.config.before.minRate,
    pending := d.config.before.pendingClaims, epochId := d.epoch.before.epochId }

private theorem read_ok {d : Call} (A : d.Allowed) {x : Query.Inputs (Fin 6)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (named : Keys d x) : settleRead.eval x = .ok (readOf d) := by
  have cfg : (x.acct Settle.config).data = d.cfgData d.c := by
    rw [saw.acct, named.config]
    rfl
  have epoch : (x.acct Settle.epoch).data = d.epochData d.c := by
    rw [saw.acct, named.epoch]
    rfl
  have live : (0 : UInt64) < rewActiveQuote (d.cfgData d.c) := UInt64.lt_iff_toNat_lt.mpr A.config.2.1
  have current : d.epoch.key = rewActiveEpochAcc (d.cfgData d.c) := A.config.2.2.symm
  have parent : epCfg (d.epochData d.c) = d.config.key := A.epoch.2.1
  have unsettled : epSettled (d.epochData d.c) = 0 := A.epoch.2.2.1
  have escrow : d.escrow.key = rewTargetEscrow (d.cfgData d.c) := A.accounts.1
  have mint : d.mint.key = rewTargetMint (d.cfgData d.c) := A.accounts.2.1
  have token : d.token.key = splTokenProgId := A.accounts.2.2
  have mintAcct : (x.acct Settle.mint).lamports = d.mint.old.lamports := by
    rw [saw.acct, named.mint]
    rfl
  have live' : (epTotalBids (d.epochData d.c) == 0 || (x.acct Settle.mint).lamports != 0) = true := by
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, mintAcct]
    by_cases none : d.epoch.before.totalBids = 0
    · exact Or.inl none
    · exact Or.inr (A.mintLive none)
  unfold settleRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
  simp only [cfg, epoch, named.config, named.epoch, named.escrow, named.mint, named.token]
  refine ⟨live, decide_eq_true current, decide_eq_true parent, unsettled, decide_eq_true escrow,
    decide_eq_true mint, ?_, (x.acct Settle.mint).lamports, rfl, live', rfl⟩
  rw [token]
  exact (LeanSVM.Verify.DslArith.pubkeyEq4_eq_true_iff _ _).mpr rfl

/-- The rate is computed without overflow from any record. -/
private theorem rate_runs (a : SettleRead) : ∃ r, (nextRate a).eval = .ok r := by
  unfold nextRate
  by_cases covers : (a.total ≥ a.virtBids && a.total > 0 && a.pot > 0) = true
  · rw [covers]
    by_cases big : a.total / a.pot ≥ 1000000
    · rw [show decide (a.total / a.pot ≥ 1000000) = true from decide_eq_true big]
      exact ⟨_, rfl⟩
    · rw [show decide (a.total / a.pot ≥ 1000000) = false from decide_eq_false big]
      have zero : (0 : UInt64).toNat = 0 := rfl
      have million : (1000000 : UInt64).toNat = 1000000 := rfl
      have some_ : 0 < a.pot.toNat := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, zero] at covers
        exact covers.2
      have small : a.total.toNat / a.pot.toNat < 1000000 := Nat.lt_of_not_le fun le => big (by
        change (1000000 : UInt64) ≤ a.total / a.pot
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, million]
        exact le)
      have quotient : a.total.toNat * (1000000 : UInt64).toNat / a.pot.toNat < 2 ^ 64 := by
        rw [million]
        refine (Nat.div_lt_iff_lt_mul some_).mpr ?_
        have below : a.total.toNat < 1000000 * a.pot.toNat := (Nat.div_lt_iff_lt_mul some_).mp small
        have := Nat.mul_lt_mul_of_pos_right below (show 0 < 1000000 by decide)
        omega
      have nonzero : a.pot ≠ 0 := fun h => by
        rw [h, zero] at some_
        exact Nat.lt_irrefl 0 some_
      have divided : (Query.Scalar.mulDiv a.total 1000000 a.pot).eval =
          .ok (UInt64.ofNat (a.total.toNat * (1000000 : UInt64).toNat / a.pot.toNat)) := by
        change (if a.pot ≠ 0 ∧ _ then _ else _) = _
        exact ite_eq_left ⟨nonzero, quotient⟩
      change ∃ r, (Query.Scalar.bind _ _).eval = .ok r
      exact ⟨_, Query.Scalar.eval_ok_bind.mpr ⟨_, divided, rfl⟩⟩
  · rw [Bool.not_eq_true] at covers
    rw [covers]
    exact ⟨_, rfl⟩

private theorem plan_ok {d : Call} (A : d.Allowed) : ∃ b, (settlePlan (readOf d) d.c.slot).eval = .ok b ∧
    b.paid.toNat = d.paid := by
  obtain ⟨bids, owed⟩ := A.room
  have ended : (readOf d).endSlot ≤ d.c.slot := UInt64.le_iff_toNat_le.mpr A.epoch.2.2.2
  have sum : (d.epoch.before.totalBids + d.epoch.before.virtBids).toNat =
      d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt bids]
  have share : d.paid ≤ d.epoch.before.pot.toNat := by
    unfold Call.paid
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm d.epoch.before.pot.toNat]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have small : d.paid < 2 ^ 64 := Nat.lt_of_le_of_lt share (UInt64.toNat_lt _)
  have value : (UInt64.ofNat d.paid).toNat = d.paid := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have added : (Query.Scalar.add (readOf d).total (readOf d).virtBids).eval =
      .ok (d.epoch.before.totalBids + d.epoch.before.virtBids) := by
    change (if d.epoch.before.totalBids.toNat + d.epoch.before.virtBids.toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left bids
  have paid : (Query.Scalar.ite ((readOf d).total == 0) (Query.Scalar.pure 0)
      (Query.Scalar.mulDiv (readOf d).pot (readOf d).total
        (d.epoch.before.totalBids + d.epoch.before.virtBids))).eval = .ok (UInt64.ofNat d.paid) := by
    by_cases none : d.epoch.before.totalBids = 0
    · have zero : d.paid = 0 := by
        unfold Call.paid
        rw [none, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div]
      rw [show ((readOf d).total == 0) = true from beq_iff_eq.mpr none, zero]
      rfl
    · have positive : d.epoch.before.totalBids + d.epoch.before.virtBids ≠ 0 := fun h => by
        have least : d.epoch.before.totalBids.toNat ≠ 0 := fun z => none (UInt64.toNat_inj.mp z)
        have := congrArg UInt64.toNat h
        rw [sum, UInt64.toNat_zero] at this
        omega
      have quotient : d.epoch.before.pot.toNat * d.epoch.before.totalBids.toNat /
          (d.epoch.before.totalBids + d.epoch.before.virtBids).toNat = d.paid := by
        rw [sum]
        rfl
      rw [show ((readOf d).total == 0) = false from beq_eq_false_iff_ne.mpr none]
      change (if d.epoch.before.totalBids + d.epoch.before.virtBids ≠ 0 ∧
        d.epoch.before.pot.toNat * d.epoch.before.totalBids.toNat /
          (d.epoch.before.totalBids + d.epoch.before.virtBids).toNat < 2 ^ 64 then _ else _) = _
      rw [ite_eq_left (And.intro positive (quotient.symm ▸ small))]
      exact congrArg (fun n => Except.ok (UInt64.ofNat n)) quotient
  have pend : (Query.Scalar.add (readOf d).pending (UInt64.ofNat d.paid)).eval =
      .ok ((readOf d).pending + UInt64.ofNat d.paid) := by
    change (if (readOf d).pending.toNat + (UInt64.ofNat d.paid).toNat < 2 ^ 64 then _ else _) = _
    exact ite_eq_left (value.symm ▸ owed)
  obtain ⟨rate, next⟩ := rate_runs (readOf d)
  refine ⟨⟨UInt64.ofNat d.paid,
    (readOf d).pending + UInt64.ofNat d.paid, rate⟩, ?_, value⟩
  unfold settlePlan
  exact Query.Scalar.eval_ok_bind.mpr ⟨(), Query.Scalar.eval_ok_require.mpr (decide_eq_true ended),
    Query.Scalar.eval_ok_bind.mpr ⟨_, added, Query.Scalar.eval_ok_bind.mpr ⟨_, paid,
      Query.Scalar.eval_ok_bind.mpr ⟨_, pend, Query.Scalar.eval_ok_bind.mpr ⟨_, next, rfl⟩⟩⟩⟩⟩

theorem works : Works := by
  intro d A grants ready
  have count : 6 ≤ d.metas.length := d.enough
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 count) 6
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 6).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Settle.config).symm, (d.key_eq saw Settle.epoch).symm, (d.key_eq saw Settle.authority).symm,
      (d.key_eq saw Settle.escrow).symm, (d.key_eq saw Settle.mint).symm, (d.key_eq saw Settle.token).symm⟩
  have unique : ((d.metas.take 6).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  have injective : Function.Injective x.key := by
    have nodup : (List.ofFn x.key).Nodup := keys ▸ unique
    have pairs := List.pairwise_iff_getElem.mp nodup
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (pairs i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (pairs j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  have apart : ∀ i j : Fin 6, i ≠ j → x.key i ≠ x.key j := fun i j ne same => ne (injective same)
  have aConfig : x.acct Settle.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, named.config]
  have aEpoch : x.acct Settle.epoch = d.c.acctOrEmpty d.epoch.key := by rw [saw.acct, named.epoch]
  have aEscrow : x.acct Settle.escrow = d.c.acctOrEmpty d.escrow.key := by rw [saw.acct, named.escrow]
  have exactly : ∀ (i : Fin 6) (w : UInt64), (x.acct i).data.size = w.toNat → UInt64.ofNat (x.acct i).data.size = w :=
    fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize : UInt64.ofNat (x.acct Settle.config).data.size = Rec.Reward.size :=
    exactly _ _ (by rw [aConfig]; exact A.config.1.2.2.1)
  have epochSize : UInt64.ofNat (x.acct Settle.epoch).data.size = Rec.Epoch.size :=
    exactly _ _ (by rw [aEpoch]; exact A.epoch.1.2.2.1)
  have flag : ∀ (i : Fin 6) (key : Pubkey), x.key i = key → metaIsWritable d.metas key = true → x.writable i = true :=
    fun i key named_ yes => (saw.writable i).trans (named_ ▸ yes)
  have sat : ∀ q ∈ (settleEpoch d.c.slot).specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ _ named.config A.writable.1
        owner := by
          change (x.acct Settle.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.1.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Settle.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact A.config.1.2.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact A.config.1.1
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ _ named.epoch A.writable.2.1
        owner := by
          change (x.acct Settle.epoch).owner = x.pid
          rw [aEpoch, saw.program]
          exact A.epoch.1.2.1
        minSize := fun _ => by
          change Rec.Epoch.size ≤ UInt64.ofNat (x.acct Settle.epoch).data.size
          rw [epochSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aEpoch]
          exact A.epoch.1.2.2.2
        lamports := fun _ => by
          rw [aEpoch]
          exact A.epoch.1.1
        exactSize := fun _ h => by
          cases h
          exact epochSize },
      List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h), tag := fun _ _ h => (nomatch h)
        writable := fun _ => flag _ _ named.escrow A.writable.2.2
        owner := by
          change (x.acct Settle.escrow).owner = x.key Settle.token
          rw [aEscrow, named.token, A.accounts.2.2]
          exact A.escrow.2.1
        minSize := fun _ => by
          change 165 ≤ UInt64.ofNat (x.acct Settle.escrow).data.size
          rw [aEscrow]
          refine UInt64.le_iff_toNat_le.mpr ?_
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt
            (show (d.c.acctOrEmpty d.escrow.key).data.size < 2 ^ 64 by
              rw [← named.escrow, ← d.key_eq saw Settle.escrow]
              exact d.small Settle.escrow)]
          exact A.escrow.2.2
        lamports := fun _ => by
          rw [aEscrow]
          exact A.escrow.1
        exactSize := fun _ h => (nomatch h) },
      fun _ none => (nomatch none)⟩⟩⟩
  obtain ⟨b, computed, -⟩ := plan_ok A
  have address : (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff).matchesPda x = true := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
    · rw [aConfig, saw.program]
      exact A.config.1.2.1
    · have held := A.authority
      rw [← named.config, ← named.authority, ← saw.program] at held
      have data : d.config.before.pdaBump =
          byteArrayRead (x.acct Settle.config).data Rec.Reward.pdaBumpOff.toNat := by
        rw [aConfig]
        rfl
      rw [data] at held
      exact held
  have bounded : (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff).bounded x := by
    have size : Rec.Reward.pdaBumpOff.toNat + 1 ≤ (UInt64.ofNat (x.acct Settle.config).data.size).toNat := by
      rw [configSize]
      decide
    change (settleAuthority.withBump (.field Settle.config Rec.Reward.pdaBumpOff)).bounded x
    exact ⟨⟨trivial, trivial, trivial, trivial, size⟩, trivial⟩
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  have routed : dep.entrypoint ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) =
      settleSigned ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) := by
    change Handlers.dispatch ACC_MEM_LO _ = _
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2]
    change CheckedDispatch.exactly Settle.count handleSettleEpoch Err.invalidArgument ACC_MEM_LO _ = _
    rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same, ite_eq_right (by simp [A.count, Settle.count]),
      ite_eq_right (by simp [A.count, Settle.count]), handle_eq]
  have nonzero : ((readOf d).total != 0) = true → d.epoch.before.totalBids ≠ 0 := fun h => bne_iff_ne.mp h
  obtain ⟨_, _, _, _, _, post, success, _⟩ :=
    Handler.works_signed (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) settleEpoch (call := burnCall)
      (when_ := fun a _ _ => a.total != 0) (dupErr := PErr.aliasedAccounts) (settle_safe _) (settle_bounded _)
      sized dep (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count unique
      (by
        change 1 ≤ d.ix.size
        exact d.opcode.1)
      (v := readOf d) (new := b) bounded address sat
      (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact apart _ _ (by decide)) (read_ok A saw named) computed
      (fun yes => by
        obtain ⟨mintWritable, mintPlain, escrowPlain⟩ := grants (nonzero yes)
        refine
          { program := rfl
            different := ?_
            writable := fun e listed flag_ => ?_
            signed := fun e listed flag_ => ?_ }
        · change ([Settle.escrow, Settle.mint, Settle.authority].map x.key).Nodup
          refine List.pairwise_map.mpr (List.Pairwise.imp (fun {a b : Fin 6} (ne : a ≠ b) => apart a b ne) ?_)
          decide
        · change e ∈ [(Settle.escrow, true, false), (Settle.mint, true, false), (Settle.authority, false, true)]
            at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl
          · refine ⟨flag _ _ named.escrow A.writable.2.2, ?_⟩
            rw [aEscrow]
            exact escrowPlain
          · refine ⟨flag _ _ named.mint mintWritable, ?_⟩
            rw [saw.acct, named.mint]
            exact mintPlain
          · cases flag_
        · change e ∈ [(Settle.escrow, true, false), (Settle.mint, true, false), (Settle.authority, false, true)]
            at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl
          · cases flag_
          · cases flag_
          · exact List.mem_cons_self ..)
      (fun yes c₁ wrote => by
        have untouched : ∀ i : Fin 6, i ≠ Settle.config → i ≠ Settle.epoch →
            c₁.acctOrEmpty (x.key i) = d.c.acctOrEmpty (x.key i) := fun i one two => by
          refine wrote.others _ ?_
          change x.key i ∉ [x.key Settle.config, x.key Settle.epoch]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨apart _ _ one, apart _ _ two⟩
        have escrow : c₁.acctOrEmpty d.escrow.key = d.c.acctOrEmpty d.escrow.key :=
          named.escrow ▸ untouched _ (by decide) (by decide)
        have mint : c₁.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key :=
          named.mint ▸ untouched _ (by decide) (by decide)
        have held : SplBurn.BurnReady c₁ d.escrow.key d.mint.key d.authority.key d.epoch.before.totalBids := by
          have r := ready (nonzero yes)
          exact
            { source := by
                unfold IsTokenAccount
                rw [escrow]
                exact r.source
              mintAccount := by rw [mint]; exact r.mintAccount
              initialized := by rw [mint, escrow]; exact r.initialized
              native := by rw [escrow]; exact r.native
              allowed := by rw [escrow]; exact r.allowed
              balance := by rw [escrow]; exact r.balance
              supply := by rw [mint]; exact r.supply }
        have target : burnCall.target.eval x = splTokenProgId := named.token.trans A.accounts.2.2
        have data : (burnCall.data (readOf d) d.c.slot b).toBytes = SplBurn.data d.epoch.before.totalBids := rfl
        have accounts : Handler.calledWith x burnCall (readOf d) d.c.slot b =
            SplBurn.accounts d.escrow.key d.mint.key d.authority.key := by
          rw [← named.escrow, ← named.mint, ← named.authority]
          rfl
        rw [target, data, accounts]
        refine SplBurn.accepts_of_ready d.policy ?_ held
        rw [← named.escrow, ← named.mint, ← named.authority]
        change ([Settle.escrow, Settle.mint, Settle.authority].map x.key).Nodup
        refine List.pairwise_map.mpr (List.Pairwise.imp (fun {a b : Fin 6} (ne : a ≠ b) => apart a b ne) ?_)
        decide)
  have run := routed.trans success
  exact ⟨post, run⟩

theorem all : Promises :=
  ⟨onlyIf, works, potIsShared, burnsTheBids, tokensAreBurned, settlesTheEpoch, setsTheNextRate, nothingElseChanges⟩

end Percolator.Reward.Proofs.SettleEpoch
