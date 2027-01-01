import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionHandlerSigned
import Percolator.Reward.Proofs.Market
import Percolator.Reward.Proofs.CollectCall

/-!
# Percolator.Reward.Proofs.CollectRun

Op 5 `Collect`: what a successful run of the dispatcher checked and called.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Collect

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.Collect
open Percolator.Reward.Proofs.Market (Live market_ok)
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

/-- What the read of a successful run checked, and what it returned. -/
structure Checked (x : Query.Inputs (Fin 9)) (a : MarketRead) : Prop where
  core : x.key Collect.core = rewPercProg (x.acct Collect.config).data
  dex : x.key Collect.dex = rewDex (x.acct Collect.config).data
  market : x.key Collect.market = rewMarket (x.acct Collect.config).data
  quoteMint : x.key Collect.quoteMint = rewQuoteMint (x.acct Collect.config).data
  quoteVault : x.key Collect.quoteVault = rewQuoteVault (x.acct Collect.config).data
  token : x.key Collect.token = splTokenProgId
  notEscrow : x.key Collect.dexVault ≠
    byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.targetEscrowOff.toNat
  signerNotEscrow : x.key Collect.authority ≠
    byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.targetEscrowOff.toNat
  claim : a.accrued = if Live Collect.config Collect.market Collect.authority x then
    byteArrayReadU64 (x.acct Collect.market).data Percolator.Rec.Market.rewardAccruedOff.toNat else 0

theorem checked {x : Query.Inputs (Fin 9)} {a : MarketRead} (h : collectRead.eval x = .ok a)
    (size : (x.acct Collect.market).data.size < 2 ^ 64) : Checked x a := by
  dsl_unpack collectRead at h
  obtain ⟨core, dex, market, quoteMint, quoteVault, token, signerNotEscrow, notEscrow, hm⟩ := h
  have hM := market_ok _ _ _ hm size
  exact ⟨core, dex, market, quoteMint, quoteVault, (DslArith.pubkeyEq4_eq_true_iff _ _).mp token,
    by simpa using notEscrow, by simpa using signerNotEscrow, hM.1⟩

theorem safe (now : UInt64) : (collect now).toUpdateN.Safe := by
  refine (collect now).safe (tSpecs := nofun) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
    (fun i => nomatch i) (fun _ _ _ _ _ _ _ _ _ i => nomatch i)

theorem bounded (now : UInt64) : (collect now).toUpdateN.Bounded := by
  refine (collect now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [collect, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact ⟨trivial, by decide⟩
  change collectRead.bounded x
  svm_query_bounds [collectRead, marketRead]
  all_goals first
    | (show LeanSVM.Verify.Query.Fits _ _ _ _
       apply fits_of_specs sat
       case mem => dsl_mem
       all_goals decide)
    -- The market's counter and status: read only when the first branch found the market ours and whole.
    | (rename_i seen alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | (rename_i seen _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | (rename_i seen _ _ _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | (rename_i seen _ _ _ _ _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | skip

theorem claim_sized : Handler.WellSized collectCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 7 ≤ 544
    decide
  · change STACK_MEM_LO.toNat + 16 + 0 + 544 ≤ (STACK_MEM_HI - 40).toNat
    decide

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The instruction as `signedEntry` runs it. -/
noncomputable abbrev collectRun : Ptr → SolanaM Unit :=
  Handler.signedEntry collectAuthority (fun now => (collect now).toVerifiedHandlerN) collectCall
    (fun a _ _ => a.accrued != 0) PErr.aliasedAccounts

theorem handle_eq (input : Ptr) : handleCollect input = collectRun input :=
  DslEvent.verifiedBody_eq _ _

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5) :
    dispatch ACC_MEM_LO st = collectEntry ACC_MEM_LO st := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 5 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 hPos
    rw [hOp] at h
    exact (congrFun hSt _).trans h
  unfold Handlers.dispatch
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [hTag]
  rfl

/-- The accounts the handler names are those of the call. -/
structure Keys (d : Call) (x : Query.Inputs (Fin 9)) : Prop where
  config : x.key Collect.config = d.config.key
  market : x.key Collect.market = d.market.key
  authority : x.key Collect.authority = d.authority.key
  dex : x.key Collect.dex = d.dex.key
  quoteMint : x.key Collect.quoteMint = d.quoteMint.key
  dexVault : x.key Collect.dexVault = d.dexVault.key
  quoteVault : x.key Collect.quoteVault = d.quoteVault.key
  token : x.key Collect.token = d.token.key
  core : x.key Collect.core = d.core.key

/-- What a successful `Collect` saw, checked and called. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 9)) (a : MarketRead) (b : Unit) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  nine : d.metas.length = Collect.count
  named : Keys d x
  distinct : (List.ofFn x.key).Nodup
  address : collectAuthority.matchesPda x = true
  sat : ∀ q ∈ (collect d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  called : Handler.Called x (if a.accrued != 0 then some collectCall else none) a d.c.slot b d.calls
  wrote : WroteBut d.c d.committed d.pid []
    (Handler.passedTo x (if a.accrued != 0 then some collectCall else none) a d.c.slot b)
  isInputs : ∀ count : 9 ≤ d.metas.length,
    x = Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9
  readEval : (collect d.c.slot).read.eval x = .ok a
  computed : ((collect d.c.slot).compute a d.c.slot).eval = .ok b

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  have routed : RanCalling collectEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨nine, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling collectRun d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rw [← show handleCollect = collectRun from funext handle_eq]
    exact inner
  have apart : StrictInput.Prefix 9 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits same (by decide : 9 < 2 ^ 64)
      (by
        unfold collectRun Handler.signedEntry at run
        exact run)).2
  obtain ⟨count, a, b, saw, address, sat, read, computed, _, made, _, wrote, -⟩ :=
    Handler.ran_signed (fun now => (collect now).toVerifiedHandlerN) (safe _) (bounded _) claim_sized d.fits called
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9) :=
    ⟨(d.key_eq saw Collect.config).symm, (d.key_eq saw Collect.market).symm, (d.key_eq saw Collect.authority).symm,
      (d.key_eq saw Collect.dex).symm, (d.key_eq saw Collect.quoteMint).symm, (d.key_eq saw Collect.dexVault).symm,
      (d.key_eq saw Collect.quoteVault).symm, (d.key_eq saw Collect.token).symm, (d.key_eq saw Collect.core).symm⟩
  refine ⟨_, a, b, ⟨saw, nine, named, keys ▸ apart.unique, address, sat, checked read ?_,
    made, wrote, fun _ => rfl, read, computed⟩⟩
  rw [congrArg (fun a : ChainAcct => a.data.size) (saw.acct Collect.market)]
  change (d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9).key
    Collect.market)).data.size < 2 ^ 64
  rw [named.market]
  exact d.small Collect.market

end Percolator.Reward.Proofs.Collect
