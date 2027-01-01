import LeanSVM.Verify.DslAuto
import Percolator.Reward.Proofs.CollectRun

/-!
# Percolator.Reward.Proofs.CollectPromises

Op 5 `Collect`: proofs of the promises in `Audit/Collect.lean`, but that an allowed one succeeds.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Collect

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.Collect
open Percolator.Reward.Proofs.Market (Live)
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

variable {d : Call} {x : Query.Inputs (Fin 9)} {a : MarketRead} {b : Unit}

theorem Ran.data (r : Ran d x a b) (i : Fin 9) : (x.acct i).data = (d.c.acctOrEmpty (x.key i)).data :=
  congrArg ChainAcct.data (r.saw.acct i)

theorem Ran.small (r : Ran d x a b) (i : Fin 9) : (d.c.acctOrEmpty (x.key i)).data.size < 2 ^ 64 :=
  d.key_eq r.saw i ▸ d.small i

theorem Ran.configData (r : Ran d x a b) : (x.acct Collect.config).data = d.cfgData := by
  rw [r.data, r.named.config]
  rfl

theorem Ran.marketData (r : Ran d x a b) : (x.acct Collect.market).data = d.marketData := by
  rw [r.data, r.named.market]
  rfl

theorem Ran.configSat (r : Ran d x a b) :
    AccountSpec.Sat x Collect.config ((collect d.c.slot).specs[0]'(Nat.zero_lt_succ _)).2 :=
  r.sat _ (List.mem_cons_self ..)

theorem Ran.live (r : Ran d x a b) : Live Collect.config Collect.market Collect.authority x ↔ d.live := by
  have owner : (x.acct Collect.market).owner = d.market.old.owner := by
    rw [r.saw.acct, r.named.market]
    rfl
  have percProg : rewPercProg (x.acct Collect.config).data = d.core.key := by
    rw [← r.read.core, r.named.core]
  have dex : rewDex (x.acct Collect.config).data = d.dex.key := by rw [← r.read.dex, r.named.dex]
  unfold Live Call.live
  rw [owner, percProg, dex, r.marketData, r.named.authority, r.configData]
  exact Iff.rfl

theorem Ran.claim (r : Ran d x a b) : a.accrued = d.claim := by
  unfold Call.claim
  rw [r.read.claim, r.marketData]
  by_cases live : d.live
  · rw [ite_eq_left (r.live.mpr live), ite_eq_left live]
    rfl
  · rw [ite_eq_right (fun h => live (r.live.mp h)), ite_eq_right live]

theorem Ran.injective (r : Ran d x a b) : Function.Injective x.key := by
  have apart := List.pairwise_iff_getElem.mp r.distinct
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact (apart i.val j.val (by simp) (by simp) less (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same)).elim
  · exact Fin.ext equal
  · exact (apart j.val i.val (by simp) (by simp) more (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact same.symm)).elim

theorem claimsWhatAccrued : ClaimsWhatAccrued := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have called := r.called
  rw [r.claim] at called
  split
  · next none =>
    simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Handler.Called] at called
    exact called
  · next some_ =>
    have some' : (d.claim != 0) = true := bne_iff_ne.mpr some_
    simp only [some', ↓reduceIte, Handler.Called] at called
    obtain ⟨made, is, shape⟩ := called
    refine ⟨made, is, ?_⟩
    have program : x.key collectCall.progSlot = d.core.key := r.named.core
    have entries : Handler.calledWith x collectCall a d.c.slot b =
        [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
          (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
          (d.token.key, false, false)] := by
      rw [← r.named.dex, ← r.named.market, ← r.named.authority, ← r.named.quoteMint, ← r.named.dexVault,
        ← r.named.quoteVault, ← r.named.token]
      rfl
    have data : (collectCall.data a d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := by
      rw [← r.claim]
      rfl
    rw [program, entries, data] at shape
    exact shape

/-- The claim address of a successful run is the canonical one. -/
theorem canonical (r : Ran d x a b) : AtCanonical d.claimSeeds d.pid d.authority.key := by
  have seeds : collectAuthority.flatBytes x = d.claimSeeds := by
    simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, collectAuthority, Query.Key.get, List.append_nil,
      r.named.config, Call.claimSeeds]
  have search : collectAuthority.canonical x = tryFindPda d.claimSeeds (pubkeyToBytes d.pid) := by
    have program : collectAuthority.prog.get x = d.pid := r.saw.program
    unfold PdaSeeds.canonical
    rw [seeds, program]
  have found := (collectAuthority.matchesPda_iff x).mp r.address
  rw [search, show x.key collectAuthority.account = d.authority.key from r.named.authority] at found
  exact ⟨_, found⟩

/-- What the run checked about the config, said of the record the promises read. -/
private theorem listed (r : Ran d x a b) :
    d.core.key = d.config.before.percProg ∧ d.dex.key = d.config.before.dex ∧
    d.market.key = d.config.before.market ∧ d.quoteMint.key = d.config.before.quoteMint ∧
    d.quoteVault.key = d.config.before.quoteVault ∧ d.token.key = splTokenProgId ∧
    d.dexVault.key ≠ d.config.before.targetEscrow ∧ d.authority.key ≠ d.config.before.targetEscrow := by
  have core := r.named.core.symm.trans r.read.core
  have dex := r.named.dex.symm.trans r.read.dex
  have market := r.named.market.symm.trans r.read.market
  have quoteMint := r.named.quoteMint.symm.trans r.read.quoteMint
  have quoteVault := r.named.quoteVault.symm.trans r.read.quoteVault
  have token := r.named.token.symm.trans r.read.token
  have escrow := r.read.notEscrow
  have signer := r.read.signerNotEscrow
  rw [r.named.dexVault, r.configData] at escrow
  rw [r.named.authority, r.configData] at signer
  rw [r.configData] at core dex market quoteMint quoteVault
  have record : d.config.before = Rec.Reward.readBytes d.cfgData := rfl
  rw [record]
  generalize d.cfgData = data at core dex market quoteMint quoteVault escrow signer ⊢
  exact ⟨core, dex, market, quoteMint, quoteVault, token, escrow, signer⟩

theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  have cfg : (x.acct Collect.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have held : x.acct Collect.config = d.c.acctOrEmpty d.config.key := by rw [r.saw.acct, r.named.config]
  have size : (d.c.acctOrEmpty d.config.key).data.size = Rec.Reward.size.toNat := by
    have exact_ : UInt64.ofNat (x.acct Collect.config).data.size = Rec.Reward.size := r.configSat.exactSize _ rfl
    rw [held] at exact_
    exact (ofNat_eq_iff (by
      have h := r.small Collect.config
      rw [r.named.config] at h
      exact h)).mp exact_
  have l := listed r
  have record : IsRecord (d.c.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
    refine ⟨held ▸ r.configSat.lamports rfl, held ▸ cfg, size, held ▸ r.configSat.tag 0 _ rfl⟩
  refine
    { count := r.nine
      distinct := ?_
      config := record
      accounts := ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2.1, l.2.2.2.2.2.1⟩
      notEscrow := l.2.2.2.2.2.2
      authority := canonical r }
  · have all : d.metas.take 9 = d.metas := List.take_of_length_le (Nat.le_of_eq r.nine)
    have keys : (d.metas.take 9).map TxAccMeta.key = List.ofFn x.key := r.saw.keys
    unfold Attempt.Distinct
    rw [← all, keys]
    exact r.distinct

/-- A call with another number of accounts than nine is refused. -/
private theorem nineOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := d.ran ok
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  exact (RanCalling.exactly (entry := handleCollect) d.fits
    ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after, recorded⟩
    (by decide)).1

theorem onlyIf : OnlyIf := ⟨allowed, nineOnly⟩

/-- The keys that the call may write. -/
theorem passed_eq (x : Query.Inputs (Fin 9)) (a : MarketRead) (slot : UInt64) (b : Unit) :
    Handler.passedTo x (if a.accrued != 0 then some collectCall else none) a slot b =
      if a.accrued != 0 then [x.key Collect.market, x.key Collect.dexVault, x.key Collect.quoteVault] else [] := by
  split
  · rfl
  · rfl

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  intro k outside
  refine r.wrote.others k (by simp) ?_
  rw [passed_eq, r.claim]
  split
  · next yes =>
    rw [r.named.market, r.named.dexVault, r.named.quoteVault]
    have some_ : d.claim ≠ 0 := bne_iff_ne.mp yes
    rw [ite_eq_right some_] at outside
    exact outside
  · exact List.not_mem_nil

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Collect."

end Percolator.Reward.Proofs.Collect
