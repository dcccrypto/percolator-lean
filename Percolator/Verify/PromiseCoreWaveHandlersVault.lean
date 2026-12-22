/-
  Percolator.Verify.PromiseCoreWaveHandlersVault — The `vault` field of `#200` G1 (`WaveHandlers`, 7 of 21 ops):
  `vaultOpsKept`, `vaultOps_spec` (`VaultOpSpec`), and their joint postcondition for opcodes 6, 7, 8, 9, 21, 24, 25.
-/
import Percolator.Verify.PromiseCoreWaveHandlers

namespace Percolator.Verify.PromiseCoreWaveHandlersVault

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs LeanSVM.Verify.AgaveAuto Percolator.Verify.PromiseCoreWaveHandlers

private def ClassicAccounting (ms : List TxAccMeta) (c t : AccountDb) : Prop :=
  slotKey ms 6 = splTokenProgId → NativeAccounting c t

section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {φ : Type} {F : Market → φ}
theorem dirtyOK_token {canRetire : Bool} {c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hsz : pre.data.size = 165)
    (hsz' : post.data.size = 165) (hO : post.owner = pre.owner)
    (hM : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) : DirtyOK w F canRetire c c' k :=
  DirtyOK.sized hPre hPost (hsz ▸ by decide) (hsz' ▸ by decide) (hsz' ▸ by decide)
    fun hr => ⟨hO.trans hr.1, hsz' ▸ by decide, hM.trans hr.2.2⟩
section Transfer
variable {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas signers ix w.progId 7}
  {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
private theorem slot_eq_of_key {i : Fin 7} {key : Pubkey} {a : ChainAcct}
    (hit : b.key i = key) (old : c.accts key = some a) : b.acct i = a :=
  (congrArg c.acctOrEmpty hit).trans (acctOrEmpty_eq_of_lookup old)
private theorem different_sizes {i : Fin 7} {key : Pubkey} {a : ChainAcct} (old : c.accts key = some a)
    (left : (b.acct i).data.size = n) (right : a.data.size = m) (ne : n ≠ m) : b.key i ≠ key :=
  fun hit => ne (left.symm.trans (slot_eq_of_key hit old ▸ right))
private theorem vault_credit (P : SplPostGen b src dst mint amount sPost)
    (hOth : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    {v : ChainAcct} (lookup : c.accts w.vaultKey = some v) (init : v.isInitSplTokenV1)
    (d0 : b.key 0 ≠ w.vaultKey) (d1 : b.key 1 ≠ w.vaultKey) (dSrc : b.key src ≠ w.vaultKey) :
    ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
      v'.splMint = v.splMint ∧ v'.splOwner = v.splOwner ∧ v'.splDelegateOpt = v.splDelegateOpt ∧
      v'.splCloseAuthOpt = v.splCloseAuthOpt ∧
      v'.splAmount.toNat = v.splAmount.toNat + if b.key dst = w.vaultKey then amount.toNat else 0 := by
  by_cases dest : b.key dst = w.vaultKey
  · obtain rfl : b.acct dst = v := slot_eq_of_key dest lookup
    obtain ⟨v', hv', owner, size, mint, auth, state, delegate, bound, balance, -, close⟩ := P.dstCommit
    exact ⟨v', dest ▸ hv', ⟨owner.trans P.dstOwner, size, state⟩, mint.trans P.dstMintPre.symm,
      auth, delegate, close, by rw [balance, UInt64.toNat_add, Nat.mod_eq_of_lt bound, ite_eq_left dest]⟩
  · obtain ⟨v', hv', owner, data⟩ := hOth _ _ d0.symm d1.symm dSrc.symm (Ne.symm dest) lookup
    obtain ⟨token, mint, auth, delegate, balance, close⟩ := spl_eq_of_data_eq owner data
    exact ⟨v', hv', token.mpr init, mint, auth, delegate, close, by rw [balance, ite_eq_right dest, Nat.add_zero]⟩
private inductive VaultMove {o : LiveOp} (b : TxSlotBundle c metas signers ix w.progId 7) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (authority : b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : VaultMove b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl) (outflow : o.isOutflow = true)
      (scope : w.VaultSeedScope o metas) (seed : b.key sl.vault ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes w.progId) =
          pubkeyToBytes (b.key sl.vault))
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      VaultMove b amount du sl.vault sl.counterparty sl.mint
private def DexMoved (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7) (du : Dex → Dex)
    (c c' : AccountDb) : Prop :=
  ∀ d, c.accts w.dexKey = some d → IsDexAcct w.progId d →
    ∃ d', c'.accts w.dexKey = some d' ∧
      ((b.key 0 ≠ w.dexKey ∧ dexOf d' = dexOf d) ∨
       (b.key 0 = w.dexKey ∧ dexOf d' = du (dexOf d) ∧ DexBucketsConserved (dexOf d')))
private theorem transferStep {hCpi : VerifyCpiHandler} (hInv : w.Inv c)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (pre : PreGen codec b stSz stMagic) (post : PostGen codec b src dst mint amount du au hCpi sPost)
    (move : VaultMove (o := o) b amount du src dst mint)
    (state : DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧ (du d).quoteMint = d.quoteMint := by
      exact fun _ => ⟨rfl, rfl, rfl⟩) (size : stSz.toNat ≠ Dex.size.toNat ∧ stSz.toNat ≠ 165 := by decide) :
    (StepKept w F o c (commitTx c metas signers sPost) ∧ ClassicAccounting metas c (commitTx c metas signers sPost)) ∧
      DexMoved w b du c (commitTx c metas signers sPost) := by
  obtain ⟨d', lookup, owner', size', read⟩ := post.dexCommit
  obtain ⟨dA0, vA, hD0, -, -, hCon, hV, hVi, -, -, -, -, -, -⟩ := id hInv
  have d0 := different_sizes hV pre.dexSize hVi.2.1 (by decide)
  have d1 := different_sizes hV pre.stSize hVi.2.1 size.2
  have keep22 (hTok22 : b.key 6 = splToken2022ProgId) {k : Pubkey} {a : ChainAcct}
      (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hOwn : a.owner ≠ splToken2022ProgId) (hk : c.accts k = some a) :
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
    have of22 (s : Fin 7) (hs : s = src ∨ s = dst) (ek : b.key s = k) :
        ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
      subst ek
      exact (post.tok22Keep hTok22 s hs fun h =>
        hOwn ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup hk)).symm.trans h)).1 a hk
    if hs : b.key src = k then exact of22 src (.inl rfl) hs
    else if hd' : b.key dst = k then exact of22 dst (.inr rfl) hd'
    else exact post.others k a h0 h1 (Ne.symm hs) (Ne.symm hd') hk
  have untrkD {d : ChainAcct} (trk : b.key 0 ≠ w.dexKey) (hd : c.accts w.dexKey = some d)
      (isDex : IsDexAcct w.progId d) :
      ∃ d2, (commitTx c metas signers sPost).accts w.dexKey = some d2 ∧ d2.owner = d.owner ∧ d2.data = d.data := by
    rcases post.tokProg with hTok1 | hTok22
    · let spl := post.spl hTok1
      exact post.others _ _ (Ne.symm trk) (different_sizes hd pre.stSize isDex.2.1 size.1).symm
        (different_sizes hd spl.srcSize isDex.2.1 (by decide)).symm
        (different_sizes hd spl.dstSize isDex.2.1 (by decide)).symm hd
    · exact keep22 hTok22 (Ne.symm trk) (different_sizes hd pre.stSize isDex.2.1 size.1).symm
        (isDex.1 ▸ w.hProgNe2022) hd
  have accounting : ClassicAccounting metas c (commitTx c metas signers sPost) := fun classic =>
    (post.spl ((slotKey_eq b (i := 6)).symm.trans classic)).accounting
      (fun h => absurd (pre.dexSize.symm.trans h) (by decide)) (fun h => size.2 (pre.stSize.symm.trans h))
  refine ⟨⟨stepFacts_core hInv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
      (fun k a nk ha => post.others k a (by simp_all) (by simp_all) (by simp_all) (by simp_all) ha)
      (fun k nk hn => post.othersNone k (by simp_all) (by simp_all) (by simp_all) (by simp_all) hn)
        ?_ ?_, accounting⟩, ?_⟩
  · have slot_ok (i : Fin 7) (hi : i = src ∨ i = dst) :
        DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) (b.key i) := by
      rcases post.tokProg with hTok1 | hTok22
      · let spl := post.spl hTok1
        rcases hi with rfl | rfl
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg, -⟩ := spl.srcCommit
          exact dirtyOK_token (token_slot_present spl.srcSize) hsc spl.srcSize hssz hso hsmg
        · obtain ⟨_, hsc, hso, hssz, -, -, -, -, -, -, hsmg, -⟩ := spl.dstCommit
          exact dirtyOK_token (token_slot_present spl.dstSize) hsc spl.dstSize hssz hso hsmg
      · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
        · have ownA (a : ChainAcct) (ha : c.accts (b.key i) = some a) : a.owner = splToken2022ProgId :=
            (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact ⟨fun _ ha hm _ => absurd hm.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ ha hp _ => absurd hp.1 (post.tok22NoEsc hTok22 h22 i hi hOwn _ ha),
            fun _ _ ha hm _ => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022,
            fun _ _ ha hr => absurd (hr.1.symm.trans (ownA _ ha)) w.hProgNe2022,
            fun _ _ ha hm => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022⟩
        · exact DirtyOK.unchanged hInv (post.tok22Keep hTok22 i hi hOwn).1 (post.tok22Keep hTok22 i hi hOwn).2
    rintro k (rfl | rfl | rfl | rfl)
    · have hdx : (b.acct 0).data.size ≠ Market.size.toNat := pre.dexSize ▸ by decide
      exact DirtyOK.sized pre.dexPresent lookup hdx (size' ▸ hdx) (size' ▸ pre.dexSize ▸ by decide)
        (absurd · (not_retired pre.dexMagic))
    · exact state
    · exact slot_ok src (.inl rfl)
    · exact slot_ok dst (.inr rfl)
  · intro d v hd hv isDex vault conserved token mintKey owner delegate closed backed
    have depFail (auth : Authorization b vaultSlots)
        (authority : (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) (hit : b.key 3 = w.vaultKey) :=
      (slot_eq_of_key hit hv ▸ authority).elim
        (fun key => w.vaultKey_not_mem_signers sign (owner.symm.trans key ▸ auth.signer))
        fun del => absurd (delegate.symm.trans del) (by decide)
    have source (hTok1 : b.key 6 = splTokenProgId) (hit : b.key src = w.vaultKey) : b.key 0 = w.dexKey := by
      cases move with
      | deposit auth authority _ => exact (depFail auth (authority hTok1) hit).elim
      | withdraw _ outflow scope seed _ _ =>
        obtain ⟨bump, pda⟩ := seed (hit ▸ w.vaultKey_not_mem_signers sign)
        exact (w.vaultPdaTargetSeedUnique _ bump (scope outflow (Nat.lt_of_lt_of_le (by decide) b.hLen) bump)
          (hit ▸ pda)).1
    by_cases tracked : b.key 0 = w.dexKey
    · obtain rfl : b.acct 0 = d := slot_eq_of_key tracked hd
      obtain ⟨magic, pda, quote⟩ := fields (dexOf (b.acct 0))
      obtain ⟨_, lookup', _, _, buckets⟩ := post.conservationCommit conserved
      cases lookup'.symm.trans lookup
      have good : IsDexAcct w.progId d' := ⟨owner'.trans isDex.1, size'.trans isDex.2.1,
        (congrArg Dex.magic read).trans (magic.trans isDex.2.2)⟩
      have lookup' : (commitTx c metas signers sPost).accts w.dexKey = some d' := tracked ▸ lookup
      change DexBucketsConserved (dexOf d') at buckets
      change dexOf d' = du (dexOf (b.acct 0)) at read
      rw [read] at buckets
      refine ⟨d', ?_⟩
      simp only [lookup', good, buckets, read, pda, quote, vault, true_and]
      cases move with
      | deposit auth authority credit =>
        have dstKey : b.key 5 = w.vaultKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
        have hTok1 : b.key 6 = splTokenProgId :=
          (auth.vaultOwner.symm.trans (congrArg (·.owner) (slot_eq_of_key dstKey hv))).trans token.1
        obtain ⟨v', hv', init, mint', owner', del', cls, balance⟩ :=
          vault_credit (post.spl hTok1) post.others hv token d0 d1 (depFail auth (authority hTok1))
        rw [ite_eq_left dstKey] at balance
        refine ⟨v', hv', init, mint'.trans mintKey, owner'.trans owner, del'.trans delegate, cls.trans closed, ?_⟩
        rw [credit]
        svm_u64_arith
      | withdraw auth outflow _ _ funded debit =>
        have srcKey := auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans vault)
        obtain rfl : b.acct _ = v := slot_eq_of_key srcKey hv
        let spl := post.spl (auth.vaultOwner.symm.trans token.1)
        obtain ⟨v', hv', ho, sz, hm, hw, hs, del, bound, balance, -, cls⟩ := spl.srcCommit
        refine ⟨v', srcKey ▸ hv', ⟨ho.trans spl.srcOwner, sz, hs⟩, hm.trans (spl.srcMintPre.symm.trans mintKey),
          hw.trans owner, del delegate, cls.trans closed, ?_⟩
        simp only [debit, balance, outflow, Bool.true_eq_false, false_implies, and_true]
        rw [MathAuto.toNat_sub_eq funded, MathAuto.toNat_sub_eq bound]
        omega
    · obtain ⟨d2, hdc, ho, bytes⟩ := untrkD tracked hd isDex
      have read2 : dexOf d2 = dexOf d := congrArg Dex.readBytes bytes
      rcases post.tokProg with hTok1 | hTok22
      · obtain ⟨v', hv', init, hm, hw, del, cls, bal⟩ :=
          vault_credit (post.spl hTok1) post.others hv token d0 d1 (tracked ∘ source hTok1)
        let _ := congrArg (fun x : Dex => x.vaultBalance.toNat) read2
        exact ⟨d2, v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read2 ▸ vault, read2 ▸ conserved,
          congrArg Dex.quoteMint read2, hv', init, read2 ▸ hm.trans mintKey, hw.trans owner, del.trans delegate,
          cls.trans closed, by omega, by omega, fun _ => by omega⟩
      · obtain ⟨v', hv', vo, vd⟩ := keep22 hTok22 d0.symm d1.symm (token.1 ▸ by decide) hv
        obtain ⟨init, hm, hw, del, balance, cls⟩ := spl_eq_of_data_eq vo vd
        exact ⟨d2, v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read2 ▸ vault, read2 ▸ conserved,
          congrArg Dex.quoteMint read2, hv', init.mpr token, read2 ▸ hm.trans mintKey, hw.trans owner,
          del.trans delegate, cls.trans closed, read2 ▸ balance ▸ backed, read2 ▸ balance ▸ Nat.le_refl _,
          fun _ => Nat.le_of_eq (congrArg UInt64.toNat balance.symm)⟩
  · intro dA hda isDex
    by_cases tracked : b.key 0 = w.dexKey
    · obtain rfl : dA0 = b.acct 0 := Option.some.inj (hD0.symm.trans (tracked ▸ pre.dexPresent))
      obtain rfl : b.acct 0 = dA := slot_eq_of_key tracked hda
      obtain ⟨_, lookup', _, _, buckets⟩ := post.conservationCommit hCon
      cases lookup'.symm.trans lookup
      exact ⟨d', tracked ▸ lookup, .inr ⟨tracked, read, buckets⟩⟩
    · obtain ⟨d2, hdc, -, bytes⟩ := untrkD tracked hda isDex
      exact ⟨d2, hdc, .inl ⟨tracked, congrArg Dex.readBytes bytes⟩⟩
end Transfer
end Commit

/-- Whether tx slot 0 is the tracked DEX key `w.dexKey`. -/
def isTrackedDex (w : TypedWorld) (ms : List TxAccMeta) : Prop :=
  ms[0]?.map TxAccMeta.key = some w.dexKey
private abbrev depDex (w : TypedWorld) (ms : List TxAccMeta) (d' d : Dex) (amt : UInt64) (u : Dex) :=
  (¬ isTrackedDex w ms ∧ d' = d) ∨ (isTrackedDex w ms ∧ d.vaultBalance.toNat + amt.toNat < 2 ^ 64 ∧ d' = u)
private abbrev wdrDex (w : TypedWorld) (ms : List TxAccMeta) (d' d : Dex) (amt b : UInt64) (u : Dex) :=
  (¬ isTrackedDex w ms ∧ d' = d) ∨
    (isTrackedDex w ms ∧ amt.toNat ≤ d.vaultBalance.toNat ∧ amt.toNat ≤ b.toNat ∧ d' = u)
private abbrev mktAuth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (f : Market → Pubkey) :=
  ∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧ f (mktOf m) ≠ Pubkey.zero ∧
    f (mktOf m) = slotKey ms 2 ∧ slotKey ms 2 ∈ sg

/-- Typed DEX bucket delta, non-overflow/funded bounds, and authorizing signer across all 7 vault opcodes. -/
def VaultOpSpec (w : TypedWorld) (o : LiveOp) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (c' : AccountDb) : Prop :=
  let amt := byteArrayReadU64 ix 1
  let d := dexOf (c.acctOrEmpty w.dexKey)
  let d' := dexOf (c'.acctOrEmpty w.dexKey)
  match o with
  | .depositCollateral => slotKey ms 2 ∈ sg ∧ 0 < amt.toNat ∧
      depDex w ms d' d amt { d with vaultBalance := d.vaultBalance + amt, totalCapital := d.totalCapital + amt }
  | .withdrawCollateral => (∃ p, c.accts (slotKey ms 1) = some p ∧ IsPflAcct w.progId p ∧
        (pflOf p).owner = slotKey ms 2 ∧ slotKey ms 2 ∈ sg) ∧ 0 < amt.toNat ∧
      wdrDex w ms d' d amt d.totalCapital
        { d with vaultBalance := d.vaultBalance - amt, totalCapital := d.totalCapital - amt }
  | .depositInsurance => slotKey ms 2 ∈ sg ∧ 0 < amt.toNat ∧
      depDex w ms d' d amt { d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt }
  | .withdrawInsurance => mktAuth w c ms sg Market.insuranceAuth ∧ 0 < amt.toNat ∧
      wdrDex w ms d' d amt d.totalInsurance
        { d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt }
  | .depositBuffer => slotKey ms 2 ∈ sg ∧ 0 < amt.toNat ∧
      depDex w ms d' d amt { d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt }
  | .withdrawBuffer => mktAuth w c ms sg Market.bufferAuth ∧ 0 < amt.toNat ∧
      wdrDex w ms d' d amt d.totalBuffer
        { d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt }
  | .claimReward => ∃ claimAmt : UInt64, 0 < claimAmt.toNat ∧
      (∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧ (mktOf m).rewardRecipient ≠ Pubkey.zero ∧
        (mktOf m).rewardRecipient = slotKey ms 2 ∧ slotKey ms 2 ∈ sg ∧
        claimAmt = if amt == 0 then (mktOf m).rewardAccrued else amt) ∧
      wdrDex w ms d' d claimAmt d.totalRewards
        { d with vaultBalance := d.vaultBalance - claimAmt, totalRewards := d.totalRewards - claimAmt }
  | _ => False

section Ops
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}

private theorem trackedDex_iff {b : TxSlotBundle c metas signers ix w.progId 7} :
    isTrackedDex w metas ↔ b.key 0 = w.dexKey := by
  have h0 : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
  have hs := slotKey_eq b (i := 0)
  simp only [isTrackedDex, slotKey, Fin.val_zero, List.getElem?_eq_getElem h0, Option.map_some,
    Option.getD_some, Option.some.injEq] at hs ⊢
  rw [← hs]

private theorem dm_dep {amt : UInt64} {du : Dex → Dex} {b : TxSlotBundle c metas signers ix w.progId 7}
    (hInv : w.Inv c) (dm : DexMoved w b du c (commitTx c metas signers sPost))
    (hNw : (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amt.toNat < 2 ^ 64) :
    depDex w metas (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) (dexOf (c.acctOrEmpty w.dexKey))
      amt (du (dexOf (c.acctOrEmpty w.dexKey))) := by
  obtain ⟨dA, -, hD, hDl, -⟩ := id hInv
  obtain ⟨d', hd', hMv⟩ := dm dA hD hDl
  rw [acctOrEmpty_eq_of_lookup hD, acctOrEmpty_eq_of_lookup hd']
  exact hMv.imp (fun ⟨ntrk, eq⟩ => ⟨(not_congr trackedDex_iff).mpr ntrk, eq⟩)
    fun ⟨trk, eq, _⟩ => ⟨trackedDex_iff.mpr trk, slot_eq_of_key trk hD ▸ hNw, eq⟩

private theorem dm_wdr_bucket {amt : UInt64} {du : Dex → Dex} {b : TxSlotBundle c metas signers ix w.progId 7}
    (f : Dex → UInt64) (r : Dex → Nat) (hInv : w.Inv c) (dm : DexMoved w b du c (commitTx c metas signers sPost))
    (hLe : amt.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
    (hSum : ∀ d, DexBucketsConserved d → (f d).toNat + r d = d.vaultBalance.toNat)
    (hR : ∀ d, r (du d) = r d) (hf : ∀ d, f (du d) = f d - amt) (hv : ∀ d, (du d).vaultBalance = d.vaultBalance - amt) :
    wdrDex w metas (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) (dexOf (c.acctOrEmpty w.dexKey))
      amt (f (dexOf (c.acctOrEmpty w.dexKey))) (du (dexOf (c.acctOrEmpty w.dexKey))) := by
  obtain ⟨dA, -, hD, hDl, -, hC1, -⟩ := id hInv
  obtain ⟨d', hd', hMv⟩ := dm dA hD hDl
  rw [acctOrEmpty_eq_of_lookup hD, acctOrEmpty_eq_of_lookup hd']
  rcases hMv with ⟨ntrk, eq⟩ | ⟨trk, eq, hC2⟩
  · exact .inl ⟨(not_congr trackedDex_iff).mpr ntrk, eq⟩
  · obtain rfl : b.acct 0 = dA := slot_eq_of_key trk hD
    refine .inr ⟨trackedDex_iff.mpr trk, hLe, ?_, eq⟩
    by_cases h : amt.toNat ≤ (f (dexOf (b.acct 0))).toNat
    · exact h
    · have := (f (dexOf (b.acct 0))).toNat_lt
      have := amt.toNat_lt
      have h1 := hSum (dexOf (b.acct 0)) hC1
      have h2 := hSum (du (dexOf (b.acct 0))) (eq ▸ hC2)
      rw [hf _, hv _, UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega), MathAuto.toNat_sub_eq hLe, hR _] at h2
      omega

private theorem mktDirty {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint : Fin 7} {amt : UInt64}
    {du : Dex → Dex} {au : Market → Market} (hInv : w.Inv c)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (post : PostGen (svm_codec Market) b src dst mint amt du au hCpi sPost)
    (hF : ∀ m, (au m).magic = m.magic ∧ (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧
      (MktGlobalInv m → MktGlobalInv (au m)) ∧ opKept ix o (au m) = opKept ix o m) :
    DirtyOK w (opKept ix o) (o == .closeAccount) c (commitTx c metas signers sPost) (b.key 1) := by
  obtain ⟨a, lookup, owner, size, read⟩ := post.stateCommit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, -⟩ := id hInv
  have old : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have hr : mktOf a = au (mktOf (b.acct 1)) := read
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF (mktOf (b.acct 1))
  exact dirtyOK_market pre.stPresent lookup owner size old (hr ▸ ⟨f2, f3, f1, f4, f5⟩)
    (hMk _ _ pre.stPresent old)
end Ops

private theorem vaultOpsBoth (w : TypedWorld) (o : LiveOp) (ho : o.code ∈ tokenOpCodes) :
    HandlerPost w o (fun ms sg ix c t =>
      (StepKept w (opKept ix o) o c t ∧ ClassicAccounting ms c t) ∧ VaultOpSpec w o c ms sg ix t) := by
  cases o
  all_goals first
    | exact absurd ho (by decide : ¬ _ ∈ tokenOpCodes)
    | intro c metas signers ix hCpi sPost hB hInv hPol h22 hSig hRun hScope
  case depositCollateral =>
    obtain ⟨b, Auth, hPos, -, source, Pre, ⟨Post, _⟩, ⟨_, lookup, legs⟩, -, nwV⟩ :=
      handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨_, lookup', -, size, read⟩ := Post.stateCommit
    cases lookup.symm.trans lookup'
    obtain ⟨kept, dm⟩ := transferStep (o := .depositCollateral) hInv h22 hSig Pre Post
      (.deposit Auth source fun _ => rfl) (dirtyOK_portfolio_upd hInv Pre.stPresent lookup size Pre.stOwner
        Pre.stSize Pre.stMagic (au := fun p => {p with capital := p.capital + byteArrayReadU64 ix 1})
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) read legs)
    exact ⟨kept, slotKey_eq b (i := 2) ▸ Auth.signer, UInt64.lt_iff_toNat_lt.mp hPos, dm_dep hInv dm nwV⟩
  case withdrawCollateral =>
    obtain ⟨b, Auth, hPos, -, seed, funded, Pre, ⟨Post, _⟩, ⟨_, lookup, legs⟩, -, ownerEq, _⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hScope.funds .empty hRun
    obtain ⟨_, lookup', -, size, read⟩ := Post.stateCommit
    cases lookup.symm.trans lookup'
    obtain ⟨kept, dm⟩ := transferStep (o := .withdrawCollateral) hInv h22 hSig Pre Post
      (.withdraw Auth rfl hScope.seed seed funded fun _ => rfl) (dirtyOK_portfolio_upd hInv Pre.stPresent lookup size
        Pre.stOwner Pre.stSize Pre.stMagic (au := fun p => {p with capital := p.capital - byteArrayReadU64 ix 1})
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) read legs)
    have rd : pflOf (b.acct 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) := Pre.stRead
    exact ⟨kept, ⟨_, slotKey_eq b (i := 1) ▸ Pre.stPresent, ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩,
        slotKey_eq b (i := 2) ▸ rd ▸ ownerEq, slotKey_eq b (i := 2) ▸ Auth.signer⟩, UInt64.lt_iff_toNat_lt.mp hPos,
      dm_wdr_bucket Dex.totalCapital (fun d => d.totalInsurance.toNat + d.totalResidual.toNat +
          d.totalRewards.toNat + d.totalBuffer.toNat)
        hInv dm funded (fun _ h => by grind [DexBucketsConserved]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  case depositInsurance =>
    obtain ⟨b, Auth, hPos, -, -, hAuthF, Pre, Post, _, nwV⟩ :=
      handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨kept, dm⟩ := transferStep (o := .depositInsurance) hInv h22 hSig Pre Post
      (.deposit Auth hAuthF fun _ => rfl)
      (mktDirty (o := .depositInsurance) hInv Pre Post fun _ => ⟨rfl, rfl, rfl, id, rfl⟩)
    exact ⟨kept, slotKey_eq b (i := 2) ▸ Auth.signer, UInt64.lt_iff_toNat_lt.mp hPos, dm_dep hInv dm nwV⟩
  case depositBuffer =>
    obtain ⟨b, Auth, hPos, -, -, hAuthF, Pre, Post, _, nwV⟩ :=
      handleDepositBuffer_gen_noWrap hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨kept, dm⟩ := transferStep (o := .depositBuffer) hInv h22 hSig Pre Post (.deposit Auth hAuthF fun _ => rfl)
      (mktDirty (o := .depositBuffer) hInv Pre Post fun _ => ⟨rfl, rfl, rfl, id, rfl⟩)
    exact ⟨kept, slotKey_eq b (i := 2) ▸ Auth.signer, UInt64.lt_iff_toNat_lt.mp hPos, dm_dep hInv dm nwV⟩
  case withdrawInsurance =>
    obtain ⟨b, Auth, -, nz, eqK, hPos, -, hPda, hLeV, Pre, Post⟩ :=
      handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨kept, dm⟩ := transferStep (o := .withdrawInsurance) hInv h22 hSig Pre Post
      (.withdraw Auth rfl hScope.seed hPda hLeV fun _ => rfl)
      (mktDirty (o := .withdrawInsurance) hInv Pre Post fun _ => ⟨rfl, rfl, rfl, id, rfl⟩)
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
    exact ⟨kept, ⟨_, slotKey_eq b (i := 1) ▸ Pre.stPresent, ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩, rd ▸ nz,
        slotKey_eq b (i := 2) ▸ rd ▸ eqK, slotKey_eq b (i := 2) ▸ Auth.signer⟩, UInt64.lt_iff_toNat_lt.mp hPos,
      dm_wdr_bucket Dex.totalInsurance (fun d => d.totalCapital.toNat + d.totalResidual.toNat +
          d.totalRewards.toNat + d.totalBuffer.toNat)
        hInv dm hLeV (fun _ h => by grind [DexBucketsConserved]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  case claimReward =>
    obtain ⟨b, Auth, -, nz, eqK, hPos, -, hPda, hLeV, Pre, ⟨Post, _⟩⟩ :=
      handleClaimReward_complete hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨kept, dm⟩ := transferStep (o := .claimReward) hInv h22 hSig Pre Post
      (.withdraw Auth rfl hScope.seed hPda hLeV fun _ => rfl)
      (mktDirty (o := .claimReward) hInv Pre Post fun _ => ⟨rfl, rfl, rfl, id, rfl⟩)
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
    rw [← rd] at hPos hLeV dm
    dsimp only at hPos hLeV dm
    generalize hCa : (if byteArrayReadU64 ix 1 == 0 then (mktOf (b.acct 1)).rewardAccrued
      else byteArrayReadU64 ix 1) = ca at hPos hLeV dm
    exact ⟨kept, ca, UInt64.lt_iff_toNat_lt.mp hPos, ⟨_, slotKey_eq b (i := 1) ▸ Pre.stPresent,
        ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩, rd ▸ nz, slotKey_eq b (i := 2) ▸ rd ▸ eqK,
        slotKey_eq b (i := 2) ▸ Auth.signer, hCa.symm⟩,
      dm_wdr_bucket Dex.totalRewards (fun d => d.totalCapital.toNat + d.totalInsurance.toNat +
          d.totalResidual.toNat + d.totalBuffer.toNat)
        hInv dm hLeV (fun _ h => by grind [DexBucketsConserved]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  case withdrawBuffer =>
    obtain ⟨b, Auth, -, nz, eqK, hPos, -, hPda, hLeV, Pre, Post⟩ :=
      handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hScope.funds hRun
    obtain ⟨kept, dm⟩ := transferStep (o := .withdrawBuffer) hInv h22 hSig Pre Post
      (.withdraw Auth rfl hScope.seed hPda hLeV fun _ => rfl)
      (mktDirty (o := .withdrawBuffer) hInv Pre Post fun _ => ⟨rfl, rfl, rfl, id, rfl⟩)
    have rd : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := Pre.stRead
    exact ⟨kept, ⟨_, slotKey_eq b (i := 1) ▸ Pre.stPresent, ⟨Pre.stOwner, Pre.stSize, Pre.stMagic⟩, rd ▸ nz,
        slotKey_eq b (i := 2) ▸ rd ▸ eqK, slotKey_eq b (i := 2) ▸ Auth.signer⟩, UInt64.lt_iff_toNat_lt.mp hPos,
      dm_wdr_bucket Dex.totalBuffer (fun d => d.totalCapital.toNat + d.totalInsurance.toNat +
          d.totalResidual.toNat + d.totalRewards.toNat)
        hInv dm hLeV (fun _ h => by grind [DexBucketsConserved]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

/-- All 7 compiled vault handlers preserve the invariant, frozen fields, ledger inequality, and `opKept`. -/
theorem vaultOpsKept (w : TypedWorld) (o : LiveOp) (ho : o.code ∈ tokenOpCodes) : HandlerKept w o :=
  HandlerPost.map (vaultOpsBoth w o ho) fun _ _ _ _ _ hb => hb.1.1

/-- All seven successful classic SPL vault operations preserve the reserve of every native account. -/
theorem vaultOps_accounting (w : TypedWorld) (o : LiveOp) (ho : o.code ∈ tokenOpCodes) :
    HandlerPost w o (fun ms _ _ c t => slotKey ms 6 = splTokenProgId → NativeAccounting c t) :=
  HandlerPost.map (vaultOpsBoth w o ho) fun _ _ _ _ _ hb => hb.1.2

/-- Per-opcode DEX delta and authorizing signer across the 7 compiled vault handlers. -/
theorem vaultOps_spec (w : TypedWorld) (o : LiveOp) (ho : o.code ∈ tokenOpCodes) :
    HandlerPost w o (fun ms sg ix c => VaultOpSpec w o c ms sg ix) :=
  HandlerPost.map (vaultOpsBoth w o ho) fun _ _ _ _ _ hb => hb.2

end Percolator.Verify.PromiseCoreWaveHandlersVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersVault."
