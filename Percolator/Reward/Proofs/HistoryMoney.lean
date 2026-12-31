import Percolator.Reward.Proofs.HistoryMoneyOps
import Percolator.Reward.Proofs.ClaimArrives

/-!
# Percolator.Reward.Proofs.HistoryMoney

`InitReward`, `StartEpoch`, what other programs do and the passing of time keep the money of every reward in order, so
histories do: `VaultCoversDebts` and `EscrowHoldsBids`, and with them all sentences about histories.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg : Pubkey}

/-! ### `InitReward` -/

theorem record_rest (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    let r := Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
    r.pdaBump = bump ∧ r.targetMint = targetMint ∧ r.activeQuote = 0 ∧ r.pendingClaims = 0 := by
  intro r
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l8 : ([bump, 0, q, t] : List UInt8).length = 4 := rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have each : ∀ b : ByteArray, let r := Reward.Rec.Reward.readBytes b
      r.pdaBump = byteArrayRead b 4 ∧ r.targetMint = byteArrayReadPubkey b 168 ∧
      r.activeQuote = byteArrayReadU64 b 328 ∧ r.pendingClaims = byteArrayReadU64 b 344 :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have zero (l : List UInt8) (o : Nat) (zeros : ∀ i, i < 8 → l.getD (o + i) 0 = 0) :
      byteArrayReadU64 ⟨l.toArray⟩ o = 0 := by
    have at_ (i : Nat) (small : i < 8) : byteArrayRead ⟨l.toArray⟩ (o + i) = 0 :=
      (read_list l (o + i)).trans (zeros i small)
    unfold byteArrayReadU64 byteArrayReadU32
    rw [show byteArrayRead ⟨l.toArray⟩ o = 0 from at_ 0 (by omega), at_ 1 (by omega), at_ 2 (by omega),
      at_ 3 (by omega), show byteArrayRead ⟨l.toArray⟩ (o + 4) = 0 from at_ 4 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 1) = 0 from at_ 5 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 2) = 0 from at_ 6 (by omega),
      show byteArrayRead ⟨l.toArray⟩ (o + 4 + 3) = 0 from at_ 7 (by omega)]
    rfl
  obtain ⟨bumpAt, mintAt, activeAt, pendingAt⟩ := each ⟨(Audit.InitReward.record bump q t core dex market
    quoteMint quoteVault targetMint targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
  dsimp only [r]
  rw [bumpAt, mintAt, activeAt, pendingAt]
  unfold Audit.InitReward.record
  simp only [List.append_assoc]
  refine ⟨rfl, ?_, zero _ _ fun i small => ?_, zero _ _ fun i small => ?_, zero _ _ fun i small => ?_⟩
  · simp (discharger := simp only [l32, l8, lpk, Nat.reduceSub, Nat.reduceLeDiff]) only
      [readPubkey_skip, l32, l8, lpk, Nat.reduceSub, readPubkey_head]
  all_goals
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (discharger := simp only [l32, l8, lpk, l64, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff]) only
        [List.getD_eq_getElem?_getD, List.getElem?_append_right, l32, l8, lpk, l64, Nat.reduceAdd, Nat.reduceSub]
      rfl

theorem init_money (d : Audit.InitReward.Call) (ok : d.ok) (start : Before d.pid cfg d.c)
    (zeroed : Blank d.pid d.c d.committed) (reward : IsReward d.committed d.pid cfg) :
    Funds d.pid cfg d.committed := by
  have only := InitReward.nothingElseChanges d ok
  have once := InitReward.setUpOnce d ok
  have vaults := InitReward.vaultsAreEmpty d ok
  obtain ⟨bump, canonical, bytes⟩ := InitReward.configRecords d ok
  have new := init_record d ok bump bytes
  have books := books_init d ok start.books zeroed
  have blank : byteArrayReadU32 (d.c.acctOrEmpty d.config.key).data 0 = 0 := once.2.2.2.2
  have own : (d.c.acctOrEmpty d.config.key).owner = d.pid := once.2.2.1
  have notReward : ¬ IsReward d.c d.pid d.config.key := fun is => absurd (blank.symm.trans is.2.2.2) (by decide)
  have unchanged : ∀ k, k ≠ d.config.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    only.2.1 k fun h => ne (List.mem_singleton.mp h)
  have program : d.pid ≠ splTokenProgId := start.program
  -- the two token accounts are not the config
  have token (w : Pubkey) (mint : Pubkey)
      (empty : Audit.InitReward.EmptyVault (d.c.acctOrEmpty w) mint d.authority.key) :
      Held (d.committed.acctOrEmpty w) mint d.authority.key := by
    obtain ⟨live, owner, size, mint_, owned, -, delegate, state, close, plain⟩ := empty
    have program_ : (d.c.acctOrEmpty w).owner = splTokenProgId := owner
    have other : w ≠ d.config.key := fun h => program (own.symm.trans (h ▸ program_))
    rw [unchanged w other]
    exact ⟨⟨program_, size, state⟩, live, mint_, owned, delegate, close, plain⟩
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have out : Outside d.pid d.c d.committed [d.config.key] := outside start.books zeroed fun k free _ =>
      .same (only.2.1 k free)
    have record := out.reward (k := cfg) fun h => notConfig (List.mem_singleton.mp h)
    have was := record.1.mp reward
    have funds := start.funds was
    obtain ⟨auth, -, heldV, heldE⟩ := funds.accounts
    have apart : ∀ k mint, Held (d.c.acctOrEmpty k) mint auth → d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
      fun k mint held => unchanged k (outside_keys held program own)
    refine funds.mono (record.2 was) (fun e isE _ _ => ?_) (.same (apart _ _ heldV)) (.same (apart _ _ heldE))
    have notConf : e ≠ d.config.key := fun h =>
      absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) new.1) (by decide)
    have at_ := out.epoch (k := e) fun h => notConf (List.mem_singleton.mp h)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have fields := record_fields bump (Audit.InitReward.decimals d.quoteMint.old)
    (Audit.InitReward.decimals d.targetMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
    d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate
  have rest := record_rest bump (Audit.InitReward.decimals d.quoteMint.old)
    (Audit.InitReward.decimals d.targetMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
    d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate
  have record : rewardAt d.committed d.config.key = Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump
      (Audit.InitReward.decimals d.quoteMint.old) (Audit.InitReward.decimals d.targetMint.old) d.core.key d.dex.key
      d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots
      d.minBatch d.rate d.market.before.marketId d.minRate).toArray⟩ := by
    unfold rewardAt
    rw [new.2]
  rw [← record] at fields rest
  obtain ⟨-, -, -, quoteMint, quoteVault, escrow⟩ := fields
  obtain ⟨pdaBump, targetMint, active, pending⟩ := rest
  have isAuth : IsAuthority d.committed d.pid d.config.key d.authority.key := by
    unfold IsAuthority
    rw [pdaBump, LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_eq_true_iff]
    have found : tryFindPda d.seeds (pubkeyToBytes d.pid) = some (pubkeyToBytes d.authority.key, bump) := canonical
    obtain ⟨-, -, digest, -, offCurve, -⟩ := tryFindPda_some_spec d.seeds (pubkeyToBytes d.pid) found
    refine ⟨?_, offCurve⟩
    rw [digest]
    simp [LeanSVM.Verify.DslPdaQuery.flattenSeedBytes, Audit.InitReward.Call.seeds, List.append_assoc]
  refine ⟨⟨d.authority.key, isAuth, ?_, ?_⟩, ?_, fun e isE ofCfg _ => ?_⟩
  · rw [quoteVault, quoteMint]
    exact token _ _ vaults.2.2.1
  · rw [escrow, targetMint]
    exact token _ _ vaults.2.2.2
  · rw [pending, active]
    exact Nat.zero_le _
  · have notConf : e ≠ d.config.key := fun h =>
      absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) new.1) (by decide)
    have same : d.committed.acctOrEmpty e = d.c.acctOrEmpty e := unchanged e notConf
    have was : IsEpoch d.c d.pid e := by
      unfold IsEpoch at isE ⊢
      rwa [same] at isE
    have at_ : epochAt d.committed e = epochAt d.c e := by
      unfold epochAt
      rw [same]
    have home := start.books.reward e was
    rw [← at_, ofCfg] at home
    exact absurd home notReward

/-! ### `Collect` -/

theorem collect_linked (d : Audit.Collect.Call) (ok : d.ok) :
    RanLinked d.linked d.cpi Collect.collectRun d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  rw [Collect.dispatch_eq (st := d.start) d.fits rfl d.opcode.1 d.opcode.2] at run
  unfold collectEntry at run
  have inner := (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2
  rw [Collect.handle_eq] at inner
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, inner,
    committed, calls.symm⟩

/-- The claim address that signs is not the vault authority of a reward. -/
theorem claim_not_authority (d : Audit.Collect.Call) (ok : d.ok) {cfg auth : Pubkey}
    (own : OwnAuthority d.c d.pid cfg) (is : IsAuthority d.c d.pid cfg auth) : d.authority.key ≠ auth := fun same =>
  have allowed := Collect.onlyIf.1 d ok
  own.2 d.config.key auth allowed.config is (same ▸ allowed.authority)

/-- What the call of a `Collect` does to an account that a reward's address holds: the callee gets the claim address's
signature, and nobody can give it the vault authority's. So such an account loses nothing. -/
theorem collect_call {dep : Deployment} (d : Audit.Collect.Call) (ok : d.ok) (inv : Inv d.pid d.c)
    (good : CalleeKeepsTokenRule dep d.cpi) {auth mint : Pubkey}
    (notTheirs : d.authority.key ≠ auth) (external : ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth)
    {k : Pubkey} (held : Held (d.c.acctOrEmpty k) mint auth) :
    Grows (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k) := by
  have allowed := Collect.onlyIf.1 d ok
  have claims := Collect.claimsWhatAccrued d ok
  have other : d.core.key ≠ d.pid := by
    rw [allowed.accounts.1]
    exact ((inv d.config.key).2 ⟨allowed.config.2.1, allowed.config.2.2⟩).core
  obtain ⟨x, a, b, r⟩ := Collect.ran d ok
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_tokens (d := dep)
    (fun _ now => (collect now).toVerifiedHandlerN)
    (fun _ => Collect.safe _) (fun _ => Collect.bounded _) Collect.claim_sized
    (unsigned := fun _ _ _ => rfl) d.fits (collect_linked d ok) good
  have inputs := r.isInputs count
  have slot : x.key collectCall.progSlot = d.core.key := r.named.core
  have builtin : ∀ made ∈ d.calls, ∃ op, made.data.head? = some op ∧ op ∉ modelledTokenOps ∧
      op.toUInt32 ∉ modelledSystemOps := fun made member => by
    split at claims
    · rw [claims] at member
      exact nomatch member
    obtain ⟨only, calls, -, -, data⟩ := claims
    rw [calls, List.mem_singleton] at member
    subst member
    exact ⟨IxOp.claimReward, by rw [data]; rfl, by decide, by decide⟩
  obtain ⟨c₁, wrote, done⟩ := kept (inputs ▸ slot.symm ▸ other) (fun _ => builtin)
  -- nothing was written before the call
  have free : c₁.acctOrEmpty k = d.c.acctOrEmpty k := wrote.others k (by simp)
  rcases done with ⟨-, same⟩ | ⟨made, calls, ⟨⟨signers, signs, rules⟩, -⟩⟩
  · exact .same ((same k).trans free)
  intro mint' auth' held'
  have owners : auth' = auth := held'.owner.symm.trans held.owner
  subst owners
  have rule := rules k (free ▸ held.token)
  rw [free] at rule
  refine Grows.rule rule (fun listed => ?_) mint' _ held'
  rw [held'.owner] at listed
  rcases signs _ listed with ⟨w, signer⟩ | can
  · split at claims
    · rw [claims] at calls
      exact nomatch calls
    obtain ⟨only, calls_, -, accounts, -⟩ := claims
    rw [calls_] at calls
    obtain ⟨rfl, -⟩ := List.cons.inj calls
    rw [accounts] at signer
    obtain ⟨a, inList, same⟩ := List.mem_map.mp signer
    have key : a.1 = _ := pubkeyToBytes_injective (congrArg Prod.fst same)
    have flag : a.2.2 = true := congrArg (·.2.2) same
    simp only [Audit.Collect.Call.coreAccounts, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Bool.false_ne_true flag
      | exact notTheirs key
  · exact can external

theorem collect_money {dep : Deployment} (d : Audit.Collect.Call) (ok : d.ok) (start : Before d.pid cfg d.c)
    (inv : Inv d.pid d.c) (zeroed : Blank d.pid d.c d.committed) (good : CalleeKeepsTokenRule dep d.cpi)
    (external : ∀ auth, IsAuthority d.c d.pid cfg auth →
      ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg d.committed := by
  have out : Outside d.pid d.c d.committed [] :=
    outside start.books zeroed fun k _ own => collect_rest d ok inv k own
  have record := out.reward (k := cfg) List.not_mem_nil
  have was := record.1.mp reward
  have funds := start.funds was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  have notTheirs := claim_not_authority d ok (start.alone was) isAuth
  refine funds.mono (record.2 was) (fun e isE _ _ => ?_)
    (collect_call d ok inv good notTheirs (external _ isAuth) heldV)
    (collect_call d ok inv good notTheirs (external _ isAuth) heldE)
  have at_ := out.epoch (k := e) List.not_mem_nil
  exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩

/-! ### `StartEpoch` -/

theorem start_money (d : Audit.StartEpoch.Call) (ok : d.ok) (start : Before d.pid cfg d.c)
    (zeroed : Blank d.pid d.c d.committed)
    (reward : IsReward d.committed d.pid cfg) : Funds d.pid cfg d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have sells := StartEpoch.sellsOnlyWhatIsThere d ok
  have configNow : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok changes.2.2.1.1).symm
  have epochNow : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok opened.2.1).symm
  have epochNew : IsEpoch d.committed d.pid d.epoch.key := by
    unfold IsEpoch
    rw [epochNow]
    exact opened.2
  have epochAfter : epochAt d.committed d.epoch.key = d.epoch.after := by
    unfold epochAt
    rw [epochNow]
    rfl
  have out : Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    outside start.books zeroed fun k free _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      exact start_rest d ok k free.1 free.2
  have free : ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → k ∉ [d.config.key, d.epoch.key] := fun k a b => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨a, b⟩
  have notEpoch : cfg ≠ d.epoch.key := fun same =>
    absurd (one_kind (same ▸ reward : IsReward d.committed d.pid d.epoch.key) epochNew) (by decide)
  have was : IsReward d.c d.pid cfg := by
    by_cases isConfig : cfg = d.config.key
    · exact isConfig ▸ allowed.config.1
    exact (out.reward (free cfg isConfig notEpoch)).1.mp reward
  have funds := start.funds was
  obtain ⟨auth, isAuth, heldV, heldE⟩ := funds.accounts
  -- the token accounts are not among the two that change
  have kept (k mint : Pubkey) (held : Held (d.c.acctOrEmpty k) mint auth) :
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    refine changes.2.2.2.2.1 _ fun listed => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h
    · exact outside_keys held start.program allowed.config.1.2.1 h
    · exact outside_keys held start.program allowed.blank.2.1 h
  have configKept : IsRecord (d.committed.acctOrEmpty d.config.key) d.pid Rec.Reward.size Rec.Reward.marker := by
    rw [configNow]
    exact changes.2.2.1
  have notConfigEpoch (e : Pubkey) (isE : IsEpoch d.committed d.pid e) : e ≠ d.config.key := fun h =>
    absurd (one_kind (h ▸ isE : IsEpoch d.committed d.pid d.config.key) configKept) (by decide)
  by_cases mine : d.config.key = cfg
  case neg =>
    have notConfig : cfg ≠ d.config.key := Ne.symm mine
    have record := out.reward (free cfg notConfig notEpoch)
    refine funds.mono (record.2 was) (fun e isE ofCfg _ => ?_) (.same (kept _ _ heldV)) (.same (kept _ _ heldE))
    by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochAfter, opened.1] at ofCfg
      exact absurd ofCfg mine
    have at_ := out.epoch (free e (notConfigEpoch e isE) isEpoch)
    exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩
  subst mine
  have after : rewardAt d.committed d.config.key = d.config.after := by
    unfold rewardAt
    rw [configNow]
    rfl
  have before : rewardAt d.c d.config.key = d.config.before := rfl
  have activeZero : d.config.before.activeQuote = 0 := allowed.config.2
  have old (e : Pubkey) (isE : IsEpoch d.committed d.pid e) (notNew : e ≠ d.epoch.key)
      (ofCfg : (epochAt d.committed e).cfg = d.config.key) (open_ : (epochAt d.committed e).settled = 0) : False := by
    have at_ := out.epoch (free e (notConfigEpoch e isE) notNew)
    have before_ := at_.1.mp isE
    rw [at_.2 before_] at ofCfg open_
    have running := (start.books.running e before_ open_).2.1
    rw [ofCfg, before] at running
    exact running activeZero
  have vaultKept := kept _ _ heldV
  have escrowKept := kept _ _ heldE
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, fun e isE ofCfg open_ => ?_⟩
  · unfold IsAuthority at isAuth ⊢
    rw [after, changes.1]
    exact isAuth
  · rw [after, changes.1]
    change Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).quoteVault)
      (rewardAt d.c d.config.key).quoteMint auth
    rw [vaultKept]
    exact heldV
  · rw [after, changes.1]
    change Held (d.committed.acctOrEmpty (rewardAt d.c d.config.key).targetEscrow)
      (rewardAt d.c d.config.key).targetMint auth
    rw [escrowKept]
    exact heldE
  · have vaultIs : (rewardAt d.c d.config.key).quoteVault = d.quoteVault.key := allowed.accounts.2.1.symm
    have vaultSame : (rewardAt d.committed d.config.key).quoteVault = (rewardAt d.c d.config.key).quoteVault := by
      rw [after, changes.1]
      rfl
    have pending : d.config.after.pendingClaims = d.config.before.pendingClaims := by
      rw [changes.1]
    unfold vaultHolds
    rw [vaultSame, vaultKept, after, pending, vaultIs]
    exact sells.2
  · by_cases isEpoch : e = d.epoch.key
    · subst isEpoch
      rw [epochAfter, opened.1, after, sells.1]
      refine ⟨Nat.zero_le _, ?_⟩
      change (UInt64.ofNat d.pot).toNat ≤ _
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le ..
    exact (old e isE isEpoch ofCfg open_).elim

end Percolator.Reward.Proofs.History
