import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TypedRecordLemmas
import Percolator.Reward.Audit.InitReward

/-!
# Percolator.Reward.Proofs.InitRewardSeen

What a successful `InitReward` saw, checked and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.InitReward

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPubkeyQuery
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto LeanSVM.Verify.CallRecord
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.InitReward

/-! ### The handler is safe, and its checks read inside the accounts -/

/-- The 46 words of the record lie one after another from the start of the config. -/
theorem setup_offsets (bump : UInt8) (a : SetupRead) :
    (setupWrites bump a).words.map Prod.fst =
    [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152,
      160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312,
      320, 328, 336, 344, 352, 360] := rfl

theorem setup_safe (signer : PdaSigner (Fin 10)) (now : UInt64) : (initReward signer now).toUpdateN.Safe := by
  refine (initReward signer now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => ((initReward signer now).specs[0]'(Nat.zero_lt_succ _)).2)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ a _ _ _ _ _ _ _ _ => ?_)
  intro f listed
  have all : ((setupWrites signer.bump a).words.map Prod.fst).all (fun o => decide (o.toNat + 8 ≤ 368)) = true := by
    rw [setup_offsets]
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all f.1 (List.mem_map_of_mem listed))

theorem setup_bounded (signer : PdaSigner (Fin 10)) (now : UInt64) : (initReward signer now).toUpdateN.Bounded := by
  refine (initReward signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [initReward, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  change setupRead.bounded x
  svm_query_bounds [setupRead, emptyVault]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

/-! ### How the program reaches the handler -/

theorem handle_eq (input : Ptr) : handleInitReward input = CheckedDispatch.exactly 10
    (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts) (input := input) := by
  have body : (fun input => unroll_entry (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input))) = fun input => Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input) := funext fun _ => DslEvent.verifiedBody_eq _ _
  unfold handleInitReward
  rw [body]

theorem routed : Attempt.Routes Handlers.dispatch 0 (CheckedDispatch.exactly 10
    (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts)) := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  refine Eq.trans ?_ (handle_eq _ |> fun e => congrFun e st)
  unfold Handlers.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-! ### What a successful setup saw, checked and wrote -/

structure Ran (d : Call) (a : SetupRead) : Prop where
  count : d.metas.length = 10
  distinct : d.Distinct
  long : 33 ≤ d.ix.size
  sat : ∀ q ∈ (initReward (rewardAuthority.gate.signer d.inputs) d.c.slot).specs, q.2.Sat d.inputs q.1
  read : setupRead.eval d.inputs = .ok a
  computed : (setupCheck a d.c.slot).eval = .ok ()
  address : rewardAuthority.matchesPda d.inputs = true
  calls : d.calls = []
  wrote : Wrote d.c d.committed d.pid [(d.config.key, (setupWrites (rewardAuthority.bump d.inputs) a).words)]

theorem ran (d : Call) (ok : d.ok) : ∃ a, Ran d a := by
  have run := d.ran_routed routed ok
  obtain ⟨count, run⟩ := RanCalling.exactly d.fits run (by decide)
  have long : (33 : UInt64).toNat ≤ d.ix.size := by
    obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, done, -, -⟩ := id run
    obtain ⟨_, _, _, _, _, _, long, _⟩ :=
      Handler.ran_pda_from initReward (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) d.fits same stack now
        none done
    exact long
  obtain ⟨_, a, _, saw, address, sat, read, computed, _, calls, wrote⟩ :=
    Handler.ran_pda_no_call initReward (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) (fun _ _ _ _ => rfl)
      d.fits run
  obtain ⟨met, -⟩ := d.met_pda_routed initReward routed (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) ok
  exact ⟨a, met.count, met.distinct, long, sat, read, computed, address, calls, wrote⟩

/-- What the checks of a successful setup say about the accounts `x`. -/
structure Checked (x : Query.Inputs (Fin 10)) (a : SetupRead) : Prop where
  usesDex : x.key Setup.dex = byteArrayReadPubkey (x.acct Setup.market).data Percolator.Rec.Market.dexOff.toNat
  quote : x.key Setup.quoteMint = byteArrayReadPubkey (x.acct Setup.dex).data Percolator.Rec.Dex.quoteMintOff.toNat
  vault : (Query.requireLamports Setup.quoteVault RErr.vaultMismatch : Query (Fin 10) 33 Unit).eval x = .ok () ∧
    byteArrayReadPubkey (x.acct Setup.quoteVault).data 0 = x.key Setup.quoteMint ∧
    byteArrayReadPubkey (x.acct Setup.quoteVault).data 32 = x.key Setup.authority ∧
    byteArrayReadU64 (x.acct Setup.quoteVault).data 64 = 0 ∧ byteArrayReadU32 (x.acct Setup.quoteVault).data 72 = 0 ∧
    byteArrayRead (x.acct Setup.quoteVault).data 108 = 1 ∧ byteArrayReadU32 (x.acct Setup.quoteVault).data 129 = 0 ∧
    byteArrayReadU32 (x.acct Setup.quoteVault).data 109 = 0
  escrow : (Query.requireLamports Setup.targetEscrow RErr.vaultMismatch : Query (Fin 10) 33 Unit).eval x = .ok () ∧
    byteArrayReadPubkey (x.acct Setup.targetEscrow).data 0 = x.key Setup.targetMint ∧
    byteArrayReadPubkey (x.acct Setup.targetEscrow).data 32 = x.key Setup.authority ∧
    byteArrayReadU64 (x.acct Setup.targetEscrow).data 64 = 0 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 72 = 0 ∧ byteArrayRead (x.acct Setup.targetEscrow).data 108 = 1 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 129 = 0 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 109 = 0
  quoteLive : byteArrayRead (x.acct Setup.quoteMint).data 45 = 1
  targetLive : byteArrayRead (x.acct Setup.targetMint).data 45 = 1
  noFreeze : byteArrayReadU32 (x.acct Setup.targetMint).data 46 = 0
  read : a = { epochSlots := byteArrayReadU64 x.ix 1, minBatch := byteArrayReadU64 x.ix 9,
               rate := byteArrayReadU64 x.ix 17, minRate := byteArrayReadU64 x.ix 25,
               quoteDecimals := byteArrayRead (x.acct Setup.quoteMint).data 44,
               targetDecimals := byteArrayRead (x.acct Setup.targetMint).data 44,
               quoteFreeze := byteArrayReadU32 (x.acct Setup.quoteMint).data 46,
               allowFreeze := byteArrayRead (x.acct Setup.dex).data Percolator.Rec.Dex.allowFreezeOff.toNat,
               marketId := byteArrayReadU64 (x.acct Setup.market).data Percolator.Rec.Market.marketIdOff.toNat,
               coreKey := x.key Setup.core, dexKey := x.key Setup.dex, marketKey := x.key Setup.market,
               quoteMintKey := x.key Setup.quoteMint, quoteVaultKey := x.key Setup.quoteVault,
               targetMintKey := x.key Setup.targetMint, targetEscrowKey := x.key Setup.targetEscrow,
               tokenKey := x.key Setup.token }

theorem lamports_ok {x : Query.Inputs (Fin 10)} {i : Fin 10} {err : UInt64} (live : (x.acct i).lamports ≠ 0) :
    (Query.requireLamports i err : Query (Fin 10) 33 Unit).eval x = .ok () := by
  simp only [Query.query_bind, Query.requireLamports, Query.lamports, Query.check, Query.succeeds_test, bne_iff_ne]
  exact ⟨_, rfl, live, trivial⟩

theorem has_lamports {x : Query.Inputs (Fin 10)} {i : Fin 10} {err : UInt64}
    (passed : (Query.requireLamports i err : Query (Fin 10) 33 Unit).eval x = .ok ()) : (x.acct i).lamports ≠ 0 := by
  simp only [Query.query_bind, Query.requireLamports, Query.lamports, Query.check, Query.succeeds_test,
    bne_iff_ne] at passed
  obtain ⟨_, is, live, -⟩ := passed
  cases is
  exact live

theorem checked {x : Query.Inputs (Fin 10)} {a : SetupRead} (hRead : setupRead.eval x = .ok a) : Checked x a := by
  dsl_unpack setupRead at hRead
  dsl_unpack emptyVault at hRead
  obtain ⟨usesDex, quote, vault, escrow, quoteLive, targetLive, noFreeze, rfl⟩ := hRead
  exact ⟨usesDex.symm ▸ rfl, quote.symm ▸ rfl, vault, escrow, quoteLive, targetLive, noFreeze,
    rfl⟩

/-! ### The accounts of an attempt -/

theorem saw (d : Call) : Saw d.inputs d.c d.metas d.sg d.ix d.pid := by
  have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough
  exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩

/-- The length of a passed account fits in a word, so the exact size of a spec is its size. -/
theorem size_of_exact (d : Call) (i : Fin 10) {n : UInt64} (exact_ : UInt64.ofNat (d.inputs.acct i).data.size = n) :
    (d.inputs.acct i).data.size = n.toNat := by
  have small : (d.inputs.acct i).data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    change (d.c.acctOrEmpty (d.metas[i.val]'_).key).data.size < _
    omega
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem key_eq (d : Call) (i : Fin 10) :
    d.inputs.key i = (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)).key := by
  unfold Attempt.inputs
  rfl

/-- The address search of the handler is the one of the promise: seeds `"rewm"` and the config, this program. -/
theorem search (d : Call) :
    rewardAuthority.canonical d.inputs = tryFindPda d.seeds (pubkeyToBytes d.pid) := by
  have seeds : rewardAuthority.flatBytes d.inputs = d.seeds := by
    have key : d.inputs.key Setup.config = d.config.key := key_eq d 0
    simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, rewardAuthority, Query.Key.get, List.append_nil, key,
      Call.seeds]
  have program : rewardAuthority.prog.get d.inputs = d.pid := (saw d).program
  unfold PdaSeeds.canonical
  rw [seeds, program]

theorem canonical (d : Call) (address : rewardAuthority.matchesPda d.inputs = true) :
    CanonicalBump d.seeds d.pid d.authority.key (rewardAuthority.bump d.inputs) := by
  have found := (rewardAuthority.matchesPda_iff d.inputs).mp address
  rw [search] at found
  exact found

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.InitReward."

end Percolator.Reward.Proofs.InitReward
