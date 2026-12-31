import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.MemBytesCore
import LeanSVM.Verify.TransactionHandlerSignedWorks
import Percolator.Reward.Proofs.CollectPromises

/-!
# Percolator.Reward.Proofs.CollectWorks

Op 5 `Collect`: an allowed one succeeds, given what the runtime grants and that the core program accepts the claim.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Collect

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.Collect
open Percolator.Reward.Proofs.Market (Live market_value)
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

/-- `MarketRead.over`. `Collect` computes it with the rest of the market and does not use it. -/
def overOf (d : Call) : Prop := ¬ d.live ∨
  (byteArrayRead d.marketData Percolator.Rec.Market.statusOff.toNat = STATUS_RESOLVED ∧
    byteArrayReadU64 d.marketData Percolator.Rec.Market.totalPosPnlOff.toNat = 0 ∧
    byteArrayReadU64 d.marketData Percolator.Rec.Market.rewardAccruedOff.toNat = 0)

instance (d : Call) : Decidable (overOf d) := by
  unfold overOf
  infer_instance

/-- What the checks read from an allowed call. -/
def readOf (d : Call) : MarketRead := { accrued := d.claim, over := decide (overOf d) }

theorem read_ok {d : Call} (A : d.Allowed) {x : Query.Inputs (Fin 9)} (saw : Saw x d.c d.metas d.sg d.ix d.pid)
    (named : Keys d x) : collectRead.eval x = .ok (readOf d) := by
  have configData : (x.acct Collect.config).data = d.cfgData := by
    rw [saw.acct, named.config]
    rfl
  have marketData : (x.acct Collect.market).data = d.marketData := by
    rw [saw.acct, named.market]
    rfl
  have live_iff : Live Collect.config Collect.market Collect.authority x ↔ d.live := by
    have owner : (x.acct Collect.market).owner = d.market.old.owner := by
      rw [saw.acct, named.market]
      rfl
    have percProg : rewPercProg (x.acct Collect.config).data = d.core.key := by
      rw [configData]
      exact A.accounts.1.symm
    have dex : rewDex (x.acct Collect.config).data = d.dex.key := by
      rw [configData]
      exact A.accounts.2.1.symm
    unfold Live Call.live
    rw [owner, percProg, dex, marketData, named.authority, configData]
    exact Iff.rfl
  have size : (x.acct Collect.market).data.size < 2 ^ 64 := by
    rw [saw.acct, named.market]
    exact d.small Collect.market
  have hm : (marketRead (l := 1) Collect.config Collect.market Collect.authority).eval x = .ok (readOf d) := by
    refine market_value _ _ _ size ?_ ?_
    · show d.claim = _
      unfold Call.claim
      rw [marketData]
      by_cases yes : d.live
      · rw [ite_eq_left (live_iff.mpr yes), ite_eq_left yes]
        rfl
      · rw [ite_eq_right (fun h => yes (live_iff.mp h)), ite_eq_right yes]
    · unfold overOf
      rw [live_iff, marketData]
  have kCore : x.key Collect.core = byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.percProgOff.toNat := by
    rw [configData, named.core]
    exact A.accounts.1
  have kDex : x.key Collect.dex = byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.dexOff.toNat := by
    rw [configData, named.dex]
    exact A.accounts.2.1
  have kMarket : x.key Collect.market =
      byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.marketOff.toNat := by
    rw [configData, named.market]
    exact A.accounts.2.2.1
  have kMint : x.key Collect.quoteMint =
      byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.quoteMintOff.toNat := by
    rw [configData, named.quoteMint]
    exact A.accounts.2.2.2.1
  have kVault : x.key Collect.quoteVault =
      byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.quoteVaultOff.toNat := by
    rw [configData, named.quoteVault]
    exact A.accounts.2.2.2.2.1
  have kEscrow : x.key Collect.dexVault ≠
      byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.targetEscrowOff.toNat := by
    rw [configData, named.dexVault]
    exact A.notEscrow.1
  have kSigner : x.key Collect.authority ≠
      byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.targetEscrowOff.toNat := by
    rw [configData, named.authority]
    exact A.notEscrow.2
  unfold collectRead
  svm_query_ok [LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField, hm]
  refine ⟨decide_eq_true kCore, decide_eq_true kDex, decide_eq_true kMarket, decide_eq_true kMint,
    decide_eq_true kVault, ?_, ?_, ?_⟩
  · rw [named.token, A.accounts.2.2.2.2.2]
    exact (DslArith.pubkeyEq4_eq_true_iff _ _).mpr rfl
  · exact (Bool.not_eq_true' _).mpr (decide_eq_false kSigner)
  · exact (Bool.not_eq_true' _).mpr (decide_eq_false kEscrow)

theorem works : Works := by
  intro d A grants core
  have count : 9 ≤ d.metas.length := d.enough
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9
  have saw : Saw x d.c d.metas d.sg d.ix d.pid := by
    have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keys : (d.metas.take 9).map TxAccMeta.key = List.ofFn x.key := saw.keys
  have named : Keys d x :=
    ⟨(d.key_eq saw Collect.config).symm, (d.key_eq saw Collect.market).symm,
      (d.key_eq saw Collect.authority).symm, (d.key_eq saw Collect.dex).symm,
      (d.key_eq saw Collect.quoteMint).symm, (d.key_eq saw Collect.dexVault).symm,
      (d.key_eq saw Collect.quoteVault).symm, (d.key_eq saw Collect.token).symm, (d.key_eq saw Collect.core).symm⟩
  have unique : ((d.metas.take 9).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq A.count)]
    exact A.distinct
  have injective : Function.Injective x.key := by
    have apart := List.pairwise_iff_getElem.mp (keys ▸ unique)
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (apart i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (apart j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  have aConfig : x.acct Collect.config = d.c.acctOrEmpty d.config.key := by rw [saw.acct, named.config]
  have configSize : UInt64.ofNat (x.acct Collect.config).data.size = Rec.Reward.size := by
    have h : (x.acct Collect.config).data.size = Rec.Reward.size.toNat := by
      rw [aConfig]
      exact A.config.2.2.1
    rw [h, UInt64.ofNat_toNat]
  have sat : ∀ q ∈ (collect d.c.slot).specs, q.2.Sat x q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        writable := fun h => (nomatch h)
        owner := by
          change (x.acct Collect.config).owner = x.pid
          rw [aConfig, saw.program]
          exact A.config.2.1
        minSize := fun _ => by
          change Rec.Reward.size ≤ UInt64.ofNat (x.acct Collect.config).data.size
          rw [configSize]
          exact UInt64.le_refl _
        tag := fun _ _ h => by
          cases h
          rw [aConfig]
          exact A.config.2.2.2
        lamports := fun _ => by
          rw [aConfig]
          exact A.config.1
        exactSize := fun _ h => by
          cases h
          exact configSize },
      fun _ none => (nomatch none)⟩
  have hRead : collectRead.eval x = .ok (readOf d) := read_ok A saw named
  have hComp : ((collect d.c.slot).compute (readOf d) d.c.slot).eval = .ok () := rfl
  have address : collectAuthority.matchesPda x = true := by
    have seeds : collectAuthority.flatBytes x = d.claimSeeds := by
      simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, collectAuthority, Query.Key.get,
        List.append_nil, named.config, Call.claimSeeds]
    have search : collectAuthority.canonical x = tryFindPda d.claimSeeds (pubkeyToBytes d.pid) := by
      have program : collectAuthority.prog.get x = d.pid := saw.program
      unfold PdaSeeds.canonical
      rw [seeds, program]
    obtain ⟨bump, found⟩ := A.authority
    refine (collectAuthority.matchesPda_iff x).mpr ?_
    have same : collectAuthority.canonical x = some (pubkeyToBytes d.authority.key, bump) := search.trans found
    have eq : collectAuthority.bump x = bump := by
      unfold PdaCheck.bump
      rw [same]
      rfl
    rw [eq, show x.key collectAuthority.account = d.authority.key from named.authority]
    exact same
  have inside : collectCall.target.fits x := by
    change Rec.Reward.percProgOff.toNat + 32 ≤ (UInt64.ofNat (x.acct Collect.config).data.size).toNat
    rw [configSize]
    decide
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handlers.dispatch, isOffCurve := fun _ => False, isProgPda := fun _ => False
      userSigns := fun _ => True, pdaSigns := fun _ => False }
  have routed : dep.entrypoint ACC_MEM_LO
        (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) =
      collectRun ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns) := by
    have same : (Handler.start d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns).mem =
      (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
    change Handlers.dispatch ACC_MEM_LO _ = _
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2]
    change CheckedDispatch.exactly Collect.count handleCollect Err.invalidArgument ACC_MEM_LO _ = _
    rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same, ite_eq_right (by simp [A.count, Collect.count]),
      ite_eq_right (by simp [A.count, Collect.count]), handle_eq]
  have program : x.key collectCall.progSlot = d.core.key := named.core
  have target : collectCall.target.eval x = d.core.key := by
    change byteArrayReadPubkey (x.acct Collect.config).data Rec.Reward.percProgOff.toNat = d.core.key
    rw [aConfig]
    exact A.accounts.1.symm
  have when_ : ((readOf d).accrued != 0) = true → d.claim ≠ 0 := fun h => bne_iff_ne.mp h
  obtain ⟨_, _, _, _, _, post, success, -⟩ :=
    Handler.works_signed (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix)
      (fun now => (collect now).toVerifiedHandlerN) (call := collectCall) (when_ := fun a _ _ => a.accrued != 0) (dupErr := PErr.aliasedAccounts) (safe _) (bounded _)
      claim_sized dep (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked routed
      (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits count unique
      (by
        change 1 ≤ d.ix.size
        exact d.opcode.1)
      (v := readOf d) (new := ()) ⟨trivial, trivial, trivial, trivial⟩ address sat
      (fun q hq => nomatch hq) hRead hComp
      (fun yes => by
        refine
          { program := program.trans target.symm
            different := ?_
            writable := fun e listed flag => ?_
            signed := fun e listed flag => ?_ }
        · change ([Collect.dex, Collect.market, Collect.authority, Collect.quoteMint, Collect.dexVault,
            Collect.quoteVault, Collect.token].map x.key).Nodup
          refine List.pairwise_map.mpr (List.Pairwise.imp
            (fun {a b : Fin 9} (ne : a ≠ b) same => ne (injective same)) ?_)
          decide
        · have granted : ∀ i : Fin 9, x.key i ∈ [d.market.key, d.dexVault.key, d.quoteVault.key] →
              x.writable i = true ∧ (x.acct i).executable = false := fun i listed => by
            obtain ⟨mw, vw, qw, me, ve, qe⟩ := grants (when_ yes)
            have both : metaIsWritable d.metas (x.key i) = true ∧ (d.c.acctOrEmpty (x.key i)).executable = false := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
              rcases listed with h | h | h
              · rw [h]
                exact ⟨mw, me⟩
              · rw [h]
                exact ⟨vw, ve⟩
              · rw [h]
                exact ⟨qw, qe⟩
            obtain ⟨w, ex⟩ := both
            exact ⟨(saw.writable i).trans w, by rw [saw.acct]; exact ex⟩
          change e ∈ [(Collect.dex, false, false), (Collect.market, true, false), (Collect.authority, false, true),
            (Collect.quoteMint, false, false), (Collect.dexVault, true, false), (Collect.quoteVault, true, false),
            (Collect.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · cases flag
          · exact granted _ (named.market ▸ by simp)
          · cases flag
          · cases flag
          · exact granted _ (named.dexVault ▸ by simp)
          · exact granted _ (named.quoteVault ▸ by simp)
          · cases flag
        · change e ∈ [(Collect.dex, false, false), (Collect.market, true, false), (Collect.authority, false, true),
            (Collect.quoteMint, false, false), (Collect.dexVault, true, false), (Collect.quoteVault, true, false),
            (Collect.token, false, false)] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (cases flag; done)
            | exact List.mem_cons_self ..)
      (fun yes c₁ wrote => by
        have data : (collectCall.data (readOf d) d.c.slot ()).toBytes = d.coreData := rfl
        have accounts : Handler.calledWith x collectCall (readOf d) d.c.slot () = d.coreAccounts := by
          unfold Call.coreAccounts
          rw [← named.dex, ← named.market, ← named.authority, ← named.quoteMint, ← named.dexVault,
            ← named.quoteVault, ← named.token]
          rfl
        intro mem inv shown
        rw [target, data, accounts] at shown
        have same : ∀ k, c₁.acctOrEmpty k = d.c.acctOrEmpty k := fun k => wrote.others k (by simp)
        have was : Presents mem inv d.core.key d.coreData d.coreAccounts d.c :=
          { shown with
            infos := shown.infos.trans (List.map_congr_left fun a _ => congrArg CpiAccountSnapshot.of (same a.1))
            executable := fun i a info declared found plain =>
              shown.executable i a info declared found (same a.1 ▸ plain) }
        exact core (when_ yes) mem inv was)
      (inside := inside)
  have run := routed.trans success
  exact ⟨post, run⟩

theorem all : Promises := ⟨onlyIf, works, claimsWhatAccrued, nothingElseChanges⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Collect."

end Percolator.Reward.Proofs.Collect
