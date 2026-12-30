import Percolator.Core.Proofs.PotPayoutRuns
import Percolator.Core.Proofs.RealCall
import Percolator.Insurance.Proofs.WithdrawAfterRequest
import Percolator.Insurance.Proofs.WithdrawArrives
import Percolator.Insurance.Proofs.WithdrawExamples
import Percolator.Insurance.Proofs.WithdrawEnded
import Percolator.Insurance.Proofs.WithdrawOrForfeit
import Percolator.Insurance.Proofs.WithdrawPremises

/-!
# Percolator.Insurance.Proofs.WithdrawRealCore

Op 2 and Op 8 `Withdraw` with the real Core.

1b: if Core would pay (`CoreWouldPay`) and a call that would succeed does succeed (`AnswersIfRuns`), the withdrawal
succeeds. That the payment would succeed is Core's own promise (`PotPayout.runs`).

11: the premises can all hold. `answering` is a `cpi` that runs the real Core on whatever data the pool has when Core is
asked.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawRealCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (Call)
open WithdrawExamples WithdrawArrives

variable {kind : PoolKind} (d : Audit.Withdraw kind)

/-- What `Allowed` says about the money: the payout is part of the cash. -/
theorem payout_le (may : d.Allowed) : d.payout ≤ d.cash := by
  obtain ⟨_, _, ⟨_, held, total, _⟩, _⟩ := may
  have part : d.shares * d.cash / d.total ≤ d.cash :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_trans held total))
  unfold Audit.Withdraw.payout
  dsimp only
  split
  · exact Nat.le_trans (Nat.min_le_left ..) part
  · exact part

/-- Core's call for the payment, on a chain where the pool and the receipt have other data, obeys Core's rules. -/
theorem still (may : d.Allowed) (would : d.CoreWouldPay) {c₁ : Chain}
    (others : ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k)
    (same : ∀ k, (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) :
    ∃ core : Call (potOf kind), core.c = c₁ ∧ core.pid = d.core.key ∧ core.metas = metasOf d.asked ∧
      core.ix.data.toList = d.request ∧ core.sg = [d.pool.key] ∧ core.Allowed ∧ core.TokensReady ∧
      LocalTxSetup core.c core.metas core.sg core.ix core.pid := by
  have most := payout_le d may
  obtain ⟨⟨count, _, distinct, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, mktW, destW, vaultW⟩, token⟩, _, _, least,
    enough⟩ := may
  obtain ⟨dexRec, mktRec, sameDex, named, nonzero, atVault, atMint, destLives, vaultLives, ready, _, _, sizes⟩ := would
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j := d.apart_of_distinct count distinct ne
  have kept (i : Fin 10) (ne : i ≠ 0 ∧ i ≠ 1) : c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) :=
    others _ (different _ _ ne.1) (different _ _ ne.2)
  let ix : ByteArray := ⟨d.request.toArray⟩
  have data : ix.data.toList = d.request := by simp [ix]
  have code : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
    cases kind
    all_goals rfl
  obtain ⟨amount, nonEmpty, opcode⟩ := WithdrawArrives.askedIs (data.trans code)
  have long : ix.size = 9 := by
    change d.request.toArray.size = 9
    rw [List.size_toArray, code]
    rfl
  have small : ∀ m ∈ metasOf d.asked, (c₁.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro m member
    obtain ⟨a, listed, rfl⟩ := List.mem_map.mp member
    exact (same a.1).symm ▸ sizes a listed
  have keys : ((metasOf d.asked).map TxAccMeta.key).Nodup := by
    change [d.key 3, d.key 4, d.key 0, d.key 5, d.key 6, d.key 7, d.key 8].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals exact different _ _ (by decide)
  have packet : ix.size ≤ PACKET_DATA_SIZE := by
    rw [long]
    decide
  have few : (metasOf d.asked).length ≤ MAX_TX_ACCOUNTS := by
    change 7 ≤ MAX_TX_ACCOUNTS
    decide
  let core : Call (potOf kind) :=
    { c := c₁
      pid := d.core.key
      sg := [d.pool.key]
      ix := ix
      metas := metasOf d.asked
      cpi := defaultCpiHandler
      linked := []
      returns := fun _ _ => none
      enough := Nat.le_refl 7
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes few packet small
      opcode := ⟨nonEmpty, opcode⟩
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have dexOld : core.dex.old = d.dex.old := kept 3 (by decide)
  have mktOld : core.mkt.old = d.mkt.old := kept 4 (by decide)
  have destOld : core.dest.old = d.dest.old := kept 5 (by decide)
  have mintOld : core.mint.old = d.mint.old := kept 6 (by decide)
  have vaultOld : core.vault.old = d.vault.old := kept 7 (by decide)
  have dexRead : core.dex.before = Percolator.Rec.Dex.readBytes d.dex.old.data := by
    change Percolator.Rec.Dex.readBytes core.dex.old.data = _
    rw [dexOld]
  have mktRead : core.mkt.before = d.mkt.before := by
    change Percolator.Rec.Market.readBytes core.mkt.old.data = Percolator.Rec.Market.readBytes d.mkt.old.data
    rw [mktOld]
  have paid : core.amount = UInt64.ofNat d.payout := amount
  have cash : d.cash = ((potOf kind).held d.mkt.before).toNat := by
    cases kind
    all_goals rfl
  have toNat : (UInt64.ofNat d.payout).toNat = d.payout := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (cash ▸ most) (UInt64.toNat_lt _)
  have writes (k : Pubkey) (listed : (⟨k, true⟩ : TxAccMeta) ∈ metasOf d.asked) :
      metaIsWritable (metasOf d.asked) k = true :=
    List.any_eq_true.mpr ⟨_, listed, by simp⟩
  have allowed : core.Allowed := by
    have key : (potOf kind).key d.mkt.before = d.pool.key := by
      rw [← named]
      cases kind
      all_goals rfl
    refine ⟨rfl, keys, Nat.le_of_eq long.symm, writes d.mkt.key ?_, writes d.dest.key ?_, writes d.vault.key ?_,
      dexOld.symm ▸ dexRec, mktOld.symm ▸ mktRec, mktRead ▸ sameDex, mktRead ▸ key, List.mem_singleton_self _,
      mktRead ▸ key ▸ nonzero, dexRead ▸ atVault, dexRead ▸ atMint, token, destOld.symm ▸ destLives,
      vaultOld.symm ▸ vaultLives, ?_, ?_⟩
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · rw [paid, UInt64.lt_iff_toNat_lt, toNat]
      exact Nat.lt_of_lt_of_le least enough
    · rw [paid, mktRead, UInt64.le_iff_toNat_le, toNat, ← cash]
      exact most
  have tokens : core.TokensReady := by
    unfold Percolator.Core.Audit.PotPayout.Call.TokensReady
    rw [dexRead, paid, vaultOld, mintOld, destOld]
    exact ready
  exact ⟨core, rfl, rfl, rfl, data, rfl, allowed, tokens, small, few, packet, keys⟩

theorem coreAccepts (may : d.Allowed) (would : d.CoreWouldPay) (answers : d.CoreAnswers) : d.CoreAccepts := by
  have formed := may.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, plain, other, _⟩ := id would
  refine ⟨plain, fun c₁ others same => ?_⟩
  have apart : d.core.key ≠ d.pid := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, apart, _⟩ := formed
    exact apart
  obtain ⟨core, onChain, isCore, listed, data, signed, allowed, ready, setup⟩ :=
    still d may would others fun k => (same k).2
  have run := Percolator.Core.Audit.PotPayout.runs core allowed ready setup (caller := d.pid)
    (by exact other) (accounts := d.asked) listed (fun key => by
      rw [signed]
      simp [Audit.Withdraw.asked])
  rw [isCore, data, onChain] at run
  exact answers c₁ others same apart run

theorem succeeds : Withdraw.SucceedsWithTheRealCore := fun d may would answers =>
  WithdrawPromises.works_if d may (coreAccepts d may would answers)

/-- Who may withdraw, and how much, does not depend on the called programs. -/
theorem same_rules {kind : PoolKind} (d : Audit.Withdraw kind) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (policy : CpiPolicyNested d.pid cpi) (unlinked : PinnedUnlinked linked) :
    let e : Audit.Withdraw kind := { d with cpi, linked, policy, unlinked }
    (d.Allowed → e.Allowed) ∧ d.payout = e.payout := by
  obtain ⟨c, pid, sg, ix, metas, _, _, _, _, _, _, _, _⟩ := d
  exact ⟨id, rfl⟩

/-! ### The assumptions can all hold

A `cpi` that runs the real Core on whatever data the pool has when Core is asked, so that every premise of
`succeeds` holds together with `CoreIsDeployed`. -/

section Witness
variable (may : d.Allowed) (would : d.CoreWouldPay)

/-- The chain as it is, with other data in the pool. -/
def chainAt (b : ByteArray) : Chain :=
  { d.c with
    accts := fun k => if k = d.pool.key then some { d.c.acctOrEmpty d.pool.key with data := b } else d.c.accts k
    keysConsistent := fun k a found => by
      split at found
      · next is =>
        cases found
        exact (HandlerCpiWriteback.acctOrEmpty_key d.c d.pool.key).trans is.symm
      · exact d.c.keysConsistent k a found }

theorem chainAt_other (b : ByteArray) {k : Pubkey} (ne : k ≠ d.pool.key) :
    (chainAt d b).acctOrEmpty k = d.c.acctOrEmpty k := by
  simp only [Chain.acctOrEmpty, chainAt, ite_eq_right ne]

theorem chainAt_pool (b : ByteArray) :
    (chainAt d b).acctOrEmpty d.pool.key = { d.c.acctOrEmpty d.pool.key with data := b } := by
  simp only [Chain.acctOrEmpty, chainAt, ite_true]

/-- The data that the pool can have when Core is asked. -/
abbrev PoolData : Type := { b : ByteArray // b.size = (d.c.acctOrEmpty d.pool.key).data.size }

theorem chainAt_same (b : PoolData d) (k : Pubkey) :
    ((chainAt d b.val).acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size := by
  by_cases is : k = d.pool.key
  · rw [is, chainAt_pool]
    exact b.property
  · rw [chainAt_other d _ is]

/-- What one successful instruction of Core leaves, on `chainAt`. -/
theorem instruction (formed : d.WellFormed) (b : PoolData d)
    (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0) (k : Call (potOf kind))
    (onChain : k.c = chainAt d b.val) (isCore : k.pid = d.core.key) (isAsked : k.metas = metasOf d.asked)
    (data : k.ix.data.toList = d.request) (signed : k.sg = [d.pool.key]) (allowed : k.Allowed)
    (ready : k.TokensReady) (setup : LocalTxSetup k.c k.metas k.sg k.ix k.pid) :
    CalleeRan d.core.key Percolator.Core.program d.request d.asked (chainAt d b.val) k.committed ∧
    (∀ a ∈ d.asked, (k.committed.acctOrEmpty a.1).owner = ((chainAt d b.val).acctOrEmpty a.1).owner ∧
      (k.committed.acctOrEmpty a.1).lamports = ((chainAt d b.val).acctOrEmpty a.1).lamports ∧
      (k.committed.acctOrEmpty a.1).data.size = ((chainAt d b.val).acctOrEmpty a.1).data.size) ∧
    ∀ a ∈ d.asked, ((chainAt d b.val).acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  have ok : k.ok := Percolator.Core.Audit.PotPayout.works _ _ allowed ready setup
  have ran : CalleeRan d.core.key Percolator.Core.program d.request d.asked (chainAt d b.val) k.committed := by
    obtain ⟨post, run⟩ := ok
    have committed : k.committed = commitIx k.c k.metas k.sg post := by
      unfold Attempt.committed
      rw [run]
    have entry : Percolator.Core.program ACC_MEM_LO k.start = .ok () post := run
    rw [committed, onChain, isAsked]
    refine ⟨k.cpi, k.linked, k.returns, k.sg, k.ix, post, isCore ▸ k.policy, k.unlinked, data, fun key => ?_, ?_,
      ?_, ?_⟩
    · rw [signed]
      simp [Audit.Withdraw.asked]
    · rw [← onChain, ← isAsked]
      exact k.fits
    · rw [← onChain, ← isAsked, ← isCore]
      exact entry
    · rfl
  have only := (Percolator.Core.Audit.PotPayout.nothingElseChanges _ _ ok).1
  unfold Attempt.OnlyChanges at only
  have seven : k.metas.length = 7 := by
    rw [isAsked]
    rfl
  have mktKey : k.mkt.key = d.mkt.key := by
    change (k.metas[1]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  have destKey : k.dest.key = d.dest.key := by
    change (k.metas[3]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  have vaultKey : k.vault.key = d.vault.key := by
    change (k.metas[5]'(by omega)).key = _
    rw [List.getElem_of_eq isAsked]
    rfl
  rw [mktKey, destKey, vaultKey, onChain] at only
  have paid := WithdrawArrives.corePays (potOf kind) (core := d.core.key) (dex := d.dex.key) (market := d.mkt.key)
    (pool := d.pool.key) (dest := d.dest.key) (mint := d.mint.key) (vault := d.vault.key) (token := d.token.key)
    (amount := UInt64.ofNat d.payout) (c := chainAt d b.val) (c' := k.committed) (by
      have code : d.request = (potOf kind).op :: u64ToLeBytes (UInt64.ofNat d.payout) := by
        cases kind
        all_goals rfl
      rw [← code]
      exact ran)
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j :=
    d.apart_of_distinct formed.1 formed.2.2.1 ne
  have plain (key : Pubkey) (member : key ∈ [d.vault.key, d.dest.key]) :
      ((chainAt d b.val).acctOrEmpty key).splIsNative = 0 := by
    have notPool : key ≠ d.pool.key := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact different 7 0 (by decide)
      · exact different 5 0 (by decide)
    rw [chainAt_other d _ notPool]
    exact natives key member
  refine ⟨ran, fun a _ => ?_, fun a member => ?_⟩
  · obtain ⟨moved, _, _, market, size, _⟩ := paid
    by_cases here : a.1 ∈ [d.mkt.key, d.dest.key, d.vault.key]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with is | is | is
      · rw [is]
        exact ⟨congrArg (·.owner) market, congrArg (·.lamports) market, size⟩
      · rw [is]
        have bytes := moved.destinationBytes
        exact ⟨bytes.1, bytes.2.2.1 (plain _ (by simp)), bytes.2.1⟩
      · rw [is]
        have bytes := moved.sourceBytes
        exact ⟨bytes.1, bytes.2.2.1 (plain _ (by simp)), bytes.2.1⟩
    · rw [only a.1 here]
      exact ⟨rfl, rfl, rfl⟩
  · rw [← onChain]
    have listedKey : (⟨a.1, a.2.1⟩ : TxAccMeta) ∈ k.metas := by
      rw [isAsked]
      exact List.mem_map.mpr ⟨a, member, rfl⟩
    exact setup.sizes _ listedKey

/-- The payment as one instruction of Core, run on `chainAt`. -/
noncomputable def paymentAt (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0)
    (b : PoolData d) : Core.Proofs.RealCall :=
  have found := still d may would (fun _ ne _ => chainAt_other d b.val ne) (chainAt_same d b)
  have spec := Classical.choose_spec found
  have facts := instruction d may.1 b natives (Classical.choose found) spec.1 spec.2.1 spec.2.2.1 spec.2.2.2.1
    spec.2.2.2.2.1 spec.2.2.2.2.2.1 spec.2.2.2.2.2.2.1 spec.2.2.2.2.2.2.2
  { program := d.core.key
    entry := Percolator.Core.program
    data := d.request
    accounts := d.asked
    start := chainAt d b.val
    left := (Classical.choose found).committed
    ran := facts.1
    kept := facts.2.1
    small := facts.2.2 }

open Classical in
/-- Answers a call of Core that shows the accounts as they are, with any data in the pool. -/
noncomputable def answering (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0) :
    VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = d.core.key then
    if h : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val) then
      (0, (paymentAt d may would natives h.choose).written mem inv)
    else (1, mem)
  else defaultCpiHandler mem inv

include may would in
/-- The premises about the called programs hold together: Core deployed, the Solana rules, and Core's answer. -/
theorem premises_together (natives : ∀ k ∈ [d.vault.key, d.dest.key], (d.c.acctOrEmpty k).splIsNative = 0)
    (notToken : d.core.key ≠ splTokenProgId) (notSystem : d.core.key ≠ systemProgId)
    (ownerless : ∀ k ∈ [d.mkt.key, d.dest.key, d.vault.key], (d.c.acctOrEmpty k).owner ≠ d.pid) :
    CpiPolicyNested d.pid (answering d may would natives) ∧
      Deployed d.core.key Percolator.Core.program (answering d may would natives) [pubkeyToBytes d.core.key] ∧
      ∀ c₁ : Chain, (∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → c₁.acctOrEmpty k = d.c.acctOrEmpty k) →
        (∀ k, c₁.acctOrEmpty k = { d.c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
          (c₁.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size) →
        Accepts (answering d may would natives) d.core.key d.request d.asked c₁ := by
  classical
  let r := paymentAt d may would natives
  have different (i j : Fin 10) (ne : i ≠ j) : d.key i ≠ d.key j :=
    d.apart_of_distinct may.1.1 may.1.2.2.1 ne
  let cpi : VerifyCpiHandler := answering d may would natives
  have some_ (mem inv) : ∃ b, cpi mem inv = (r b).cpi mem inv := by
    by_cases core : memReadPubkey mem inv.progKeyPtr = d.core.key
    · by_cases h : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val)
      · refine ⟨h.choose, ?_⟩
        change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
          (if Presents mem inv d.core.key d.request d.asked (chainAt d h.choose.val)
            then (0, (r h.choose).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
        simp only [cpi, answering, ite_eq_left core, dite_eq_left h, ite_eq_left h.choose_spec]
        rfl
      · refine ⟨⟨_, rfl⟩, ?_⟩
        change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
          (if Presents mem inv d.core.key d.request d.asked (chainAt d (d.c.acctOrEmpty d.pool.key).data)
            then (0, (r ⟨_, rfl⟩).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
        have not_ : ¬ Presents mem inv d.core.key d.request d.asked
            (chainAt d (d.c.acctOrEmpty d.pool.key).data) := fun p => h ⟨⟨_, rfl⟩, p⟩
        simp only [cpi, answering, ite_eq_left core, dite_eq_right h, ite_eq_right not_]
    · refine ⟨⟨_, rfl⟩, ?_⟩
      change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then _ else defaultCpiHandler mem inv
      simp only [cpi, answering, ite_eq_right core]
  have writable (b : PoolData d) : ∀ a ∈ d.asked, a.2.1 = true →
      ((chainAt d b.val).acctOrEmpty a.1).owner ≠ d.pid := by
    intro a member writes
    have listed : a.1 ∈ [d.mkt.key, d.dest.key, d.vault.key] := by
      simp only [Audit.Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp at writes ⊢
    have notPool : a.1 ≠ d.pool.key := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with is | is | is
      · rw [is]
        exact different 4 0 (by decide)
      · rw [is]
        exact different 5 0 (by decide)
      · rw [is]
        exact different 7 0 (by decide)
    rw [chainAt_other d _ notPool]
    exact ownerless _ listed
  have policy (b : PoolData d) : CpiPolicyNested d.pid (r b).cpi :=
    (r b).policy notToken notSystem (writable b)
  change CpiPolicyNested d.pid cpi ∧ Deployed _ _ cpi _ ∧ ∀ c₁ : Chain, _
  refine ⟨⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩,
    ⟨List.mem_singleton.mpr rfl, fun mem inv mem' data accounts c₁ shown run => ?_⟩, fun c₁ others same => ?_⟩
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is]
    exact (policy b).1 mem inv known
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is] at run
    exact (policy b).2 mem mem' inv other self run
  · obtain ⟨b, is⟩ := some_ mem inv
    rw [is] at run
    exact (r b).deployed.2 mem inv mem' data accounts c₁ shown run
  · intro mem inv shown
    let b : PoolData d := ⟨(c₁.acctOrEmpty d.pool.key).data, (same d.pool.key).2⟩
    have held : ∀ a ∈ d.asked, c₁.acctOrEmpty a.1 = (chainAt d b.val).acctOrEmpty a.1 := by
      intro a member
      by_cases is : a.1 = d.pool.key
      · rw [is, chainAt_pool]
        exact (same d.pool.key).1
      · have notReceipt : a.1 ≠ d.receipt.key := by
          simp only [Audit.Withdraw.asked, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact different 3 1 (by decide)
          · exact different 4 1 (by decide)
          · exact different 0 1 (by decide)
          · exact different 5 1 (by decide)
          · exact different 6 1 (by decide)
          · exact different 7 1 (by decide)
          · exact different 8 1 (by decide)
        rw [chainAt_other d _ is]
        exact others _ is notReceipt
    have here : ∃ b : PoolData d, Presents mem inv d.core.key d.request d.asked (chainAt d b.val) :=
      ⟨b, { shown with
        infos := shown.infos.trans (List.map_congr_left fun a member =>
          congrArg CpiAccountSnapshot.of (held a member))
        executable := fun i a info declared found plain =>
          shown.executable i a info declared found ((held a (List.mem_of_getElem? declared)).symm ▸ plain) }⟩
    have core : memReadPubkey mem inv.progKeyPtr = d.core.key :=
      pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
    obtain ⟨written, answered, limits⟩ := (r here.choose).accepts (fun _ _ => rfl) mem inv here.choose_spec
    refine ⟨written, ?_, limits⟩
    obtain ⟨b', is⟩ := some_ mem inv
    change cpi mem inv = _
    have : cpi mem inv = (r here.choose).cpi mem inv := by
      change _ = if memReadPubkey mem inv.progKeyPtr = d.core.key then
        (if Presents mem inv d.core.key d.request d.asked (chainAt d here.choose.val)
          then (0, (r here.choose).written mem inv) else (1, mem)) else defaultCpiHandler mem inv
      simp only [cpi, answering, ite_eq_left core, dite_eq_left here, ite_eq_left here.choose_spec]
      rfl
    exact this.trans answered

end Witness

/-! ### An example with every premise -/

theorem wouldPay (kind : PoolKind) : (WithdrawExamples.attempt kind false false).CoreWouldPay := by
  unfold Audit.Withdraw.CoreWouldPay
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases kind
    all_goals
      unfold IsRecord
      decide +kernel
  · cases kind
    all_goals
      unfold IsRecord
      decide +kernel
  all_goals cases kind
  all_goals
    first
      | decide +kernel
      | (refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
         constructor
         all_goals decide +kernel)

/-- For both kinds: a withdrawal with the real Core that meets every premise. -/
theorem real (kind : PoolKind) : ∃ d : Audit.Withdraw kind,
    d.ok ∧ d.Allowed ∧ d.CoreWouldPay ∧ d.CoreAnswers ∧ d.CoreIsDeployed ∧
    Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key := by
  have would := wouldPay kind
  have formed : (WithdrawExamples.attempt kind false false).WellFormed := WithdrawExamples.formed ..
  have may : (WithdrawExamples.attempt kind false false).Allowed :=
    ⟨formed, WithdrawExamples.lives .., (WithdrawExamples.due ..).1, (WithdrawExamples.due ..).2⟩
  have natives : ∀ k ∈ [(WithdrawExamples.attempt kind false false).vault.key,
      (WithdrawExamples.attempt kind false false).dest.key],
      ((WithdrawExamples.attempt kind false false).c.acctOrEmpty k).splIsNative = 0 := by
    cases kind
    all_goals decide +kernel
  have notToken : (WithdrawExamples.attempt kind false false).core.key ≠ splTokenProgId := by
    cases kind
    all_goals decide +kernel
  have notSystem : (WithdrawExamples.attempt kind false false).core.key ≠ systemProgId := by
    cases kind
    all_goals decide +kernel
  have ownerless : ∀ k ∈ [(WithdrawExamples.attempt kind false false).mkt.key,
      (WithdrawExamples.attempt kind false false).dest.key, (WithdrawExamples.attempt kind false false).vault.key],
      ((WithdrawExamples.attempt kind false false).c.acctOrEmpty k).owner ≠
        (WithdrawExamples.attempt kind false false).pid := by
    cases kind
    all_goals decide +kernel
  obtain ⟨policy, deployed, accepts⟩ :=
    premises_together _ may would natives notToken notSystem ownerless
  let d : Audit.Withdraw kind :=
    { WithdrawExamples.attempt kind false false with
      cpi := answering _ may would natives
      linked := [pubkeyToBytes (WithdrawExamples.attempt kind false false).core.key]
      policy := policy
      unlinked := by
        cases kind
        all_goals
          unfold PinnedUnlinked
          decide +kernel }
  have may' : d.Allowed := (same_rules _ d.cpi d.linked policy d.unlinked).1 may
  have would' : d.CoreWouldPay := would
  have request : d.request = (WithdrawExamples.attempt kind false false).request := by
    have payout : d.payout = (WithdrawExamples.attempt kind false false).payout :=
      (same_rules _ d.cpi d.linked policy d.unlinked).2.symm
    unfold Audit.Withdraw.request
    rw [payout]
    cases kind
    all_goals rfl
  have answers : d.CoreAnswers := fun c₁ others same _ _ => by
    rw [request]
    exact accepts c₁ others same
  exact ⟨d, succeeds d may' would' answers, may', would', answers, deployed, WithdrawPremises.covered kind⟩

theorem promises : Withdraw.Promises :=
  ⟨WithdrawPromises.onlyAndAlways, succeeds, WithdrawPromises.pays, WithdrawPromises.poolHasFewer,
    WithdrawPromises.receiptHasFewer, WithdrawPromises.othersDoNotLose, WithdrawPromises.nothingElse,
    WithdrawOrForfeit.nobody_is_stuck, payoutArrives, WithdrawAfterRequest.leadsOut,
    WithdrawPromises.theEndPaysEverybody, stand_in.1,
    stand_in.2, WithdrawAfterRequest.example_, WithdrawEnded.example_, WithdrawPremises.stuck_premises, real⟩

end Percolator.Insurance.Proofs.WithdrawRealCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawRealCore."
