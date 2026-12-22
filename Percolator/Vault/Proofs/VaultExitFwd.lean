import Percolator.Vault.CrossAudit
import Percolator.Verify.PromiseVaultPayFwd

/-!
# Percolator.Vault.Proofs.VaultExitFwd

Kernel-pure proofs of the universal (`∀`) forward exit-liveness promises in
`Percolator.Vault.CrossAudit` (`#253`), reusing `Percolator.Verify.PromiseVaultPayFwd`
directly (zero re-peeling of Core Op 7, SPL Token, NAV scan, or Pyth V2 spot alignment):
- `withdrawVaultSettles_proved : WithdrawVaultSettles` (Op 3, flat + open legs, partial + full
  burn, `pay > 0` + `pay = 0`, linked to REAL `Percolator.Core.dispatch` + classic SPL Token)
- `settleMaturedWithdrawSettles_proved : SettleMaturedWithdrawSettles` (Op 9, permissionless
  `sg = []`, Issue `#194` recipient pinning, flat + open legs, partial + full burn,
  `pay > 0` + `pay = 0`, linked to REAL `Percolator.Core.dispatch` + classic SPL Token)
-/
namespace Percolator.Vault.Proofs.ExitFwd

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiSlotEffect
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels.Specs
open Percolator.Vault.Audit Percolator.Vault.CrossAudit
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd Percolator.Verify.PromiseCoreDebitFwd

/-! ### 1. Pure Bridge Lemmas (`CrossAudit` <-> `PromiseVaultPayFwd`) -/

theorem readLegAt_eq_legOf (a : ChainAcct) (j : Nat) :
    readLegAt a.data j = TypedChainComposition.legOf a j := rfl

theorem auditLegPosPnlSum_eq (a : ChainAcct) :
    auditLegPosPnlSum a.data = TypedChainComposition.legSum Leg.posPnl a := rfl

theorem ixReq_withdrawVaultIx (burn : UInt64) :
    ixReq (withdrawVaultIx burn) = burn := by
  let st : SvmState := SvmState.empty.writeU64 1 burn
  have hRead : st.readU64 1 = burn := readU64_writeU64_same' SvmState.empty 1 burn
  have hBytes : ∀ j : Nat, j < 8 →
      byteArrayRead (withdrawVaultIx burn) (1 + j) = byteArrayRead (readByteArray st 0 9) (1 + j) := by
    intro j hj
    have hRd : byteArrayRead (readByteArray st 0 9) (1 + j) = st.mem (0 + UInt64.ofNat (1 + j)) :=
      byteArrayRead_readByteArray st 0 9 (1 + j) (by omega)
    rw [hRd, UInt64.zero_add]
    have hG := HandlerCpiWriteback.u64ToLeBytes_readU64_get st 1 j hj
    rw [hRead] at hG
    have hAdd : (1 : UInt64) + UInt64.ofNat j = UInt64.ofNat (1 + j) := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1]
      simp only [UInt64.toNat_ofNat', Nat.reducePow]
      omega
    have hLen : (u64ToLeBytes burn).length = 8 := rfl
    have hG' : (u64ToLeBytes burn)[j]'(by omega) = st.mem (1 + UInt64.ofNat j) := by
      have hOpt : (u64ToLeBytes burn)[j]? = some ((u64ToLeBytes burn)[j]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      exact Option.some.inj (hOpt.symm.trans hG)
    rw [← hAdd, ← hG']
    unfold byteArrayRead withdrawVaultIx
    have hSz : ({ data := #[3] ++ (u64ToLeBytes burn).toArray } : ByteArray).size = 9 := by
      simp [ByteArray.size, hLen]
    have hLt : 1 + j < ({ data := #[3] ++ (u64ToLeBytes burn).toArray } : ByteArray).size := by omega
    simp only [hLt, ↓reduceDIte]
    change (#[3] ++ (u64ToLeBytes burn).toArray)[1 + j]'(by simpa [ByteArray.size] using hLt) =
      (u64ToLeBytes burn)[j]'(by omega)
    rw [Array.getElem_append_right (by simp)]
    simp [Nat.add_sub_cancel_left]
  have hEq := byteArrayReadU64_eq_of_bytes hBytes
  have hRb := byteArrayReadU64_readByteArray st 0 9 1 (by decide) (by decide)
  have h1 : (0 : UInt64) + UInt64.ofNat 1 = 1 := rfl
  rw [h1] at hRb
  exact hEq.trans (hRb.trans hRead)

private theorem auditProRata_eq (a b d : UInt64) : auditProRata a b d = proRata a b d := by
  unfold auditProRata proRata floorMulDiv
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd]

theorem auditWithdrawPayout_eq (c : Chain) (vault receipt pfl : Pubkey) (burn : UInt64) :
    auditWithdrawPayout c vault receipt pfl burn =
      vaultWithdrawPayout c vault receipt pfl (withdrawVaultIx burn) := by
  dsimp only [auditWithdrawPayout, vaultWithdrawPayout]
  rw [ixReq_withdrawVaultIx burn, auditProRata_eq, auditProRata_eq]
  rfl

theorem nodup_key_ne {ms : List TxAccMeta} (hNd : (ms.map TxAccMeta.key).Nodup)
    {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (hlt : i < j) :
    (ms[i]'hi).key ≠ (ms[j]'hj).key := by
  have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hNd)
  have h := hPw i j (by simp [hi]) (by simp [hj]) hlt
  simp only [List.getElem_map] at h
  exact h

theorem auditPortfolioFresh_len_le64
    {c : Chain} {ms : List TxAccMeta} {vault pfl corePid : Pubkey} {m : Nat}
    {hLenM : 11 + m ≤ ms.length}
    (hF : AuditPortfolioFresh c ms vault pfl corePid m hLenM) :
    ms.length ≤ 64 := by
  cases hF with
  | flat _ _ _ _ _ hMEq hMLe => omega
  | openPfl _ _ hMLe hLenEq _ _ _ _ _ _ _ _ _ => omega

theorem prefix_of_localSetup {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (_hn : n ≤ ms.length)
    (S : LocalTxSetup c ms sg ix pid) (hCnt : ms.length ≤ 64) (hIx : ix.size ≤ 64)
    (hSz : ∀ a ∈ ms, (c.acctOrEmpty a.key).data.size ≤ 1856) :
    Prefix n c ms sg ix pid := by
  have hTotal : totalAccsBytes (txAccSpecs c ms sg) ≤ 1024 * 1024 := by
    have hBound : ∀ specs : List SerializedAccSpec,
        (∀ s ∈ specs, s.dataLen.toNat ≤ 1856) →
        totalAccsBytes specs ≤ specs.length * (10344 + 1856) := by
      intro specs hs
      unfold totalAccsBytes
      have hAux : ∀ (k : Nat), k ≤ specs.length →
          accOffsetNat specs k ≤ k * (10344 + 1856) := by
        intro k
        induction specs generalizing k with
        | nil =>
          intro hk
          cases k with
          | zero => simp [accOffsetNat]
          | succ _ => simp at hk
        | cons sp rest ih =>
          intro hk
          cases k with
          | zero => simp [accOffsetNat]
          | succ k' =>
            simp only [accOffsetNat]
            have hSp : sp.dataLen.toNat ≤ 1856 := hs sp List.mem_cons_self
            have hStr : sp.stride.toNat ≤ 10344 + 1856 := by
              unfold SerializedAccSpec.stride
              split
              · decide
              · have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
                have hAnd : ((sp.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
                    (sp.dataLen + ABI.accStrideRoundAdd).toNat := Nat.and_le_left ..
                rw [u64_add_toNat_noWrap (by omega), hR] at hAnd
                omega
            have hRest := ih (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) k' (Nat.le_of_succ_le_succ hk)
            rw [Nat.succ_mul]
            omega
      exact hAux specs.length (Nat.le_refl _)
    have hSpecLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
    have hSpecData : ∀ s ∈ txAccSpecs c ms sg, s.dataLen.toNat ≤ 1856 := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      have hiM : i < ms.length := hSpecLen ▸ hi
      by_cases hDup : ((txAccSpecs c ms sg)[i]'hi).isDup = false
      · have hDl := (txAccSpecs_nonDup_fields c ms sg hiM hDup).2.2.2.2.2.2
        have hM := hSz (ms[i]'hiM) (List.getElem_mem hiM)
        rw [hDl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hM
      · have hT : ((txAccSpecs c ms sg)[i]'hi).isDup = true := by
          cases hB : ((txAccSpecs c ms sg)[i]'hi).isDup
          · exact absurd hB hDup
          · rfl
        have hDl : ((txAccSpecs c ms sg)[i]'hi).dataLen = 0 := by
          have hAux : ∀ (seen : List Pubkey) (rest : List TxAccMeta) (j : Nat)
              (hj : j < (txAccSpecsAux c ms sg seen rest).length),
              ((txAccSpecsAux c ms sg seen rest)[j]'hj).isDup = true →
              ((txAccSpecsAux c ms sg seen rest)[j]'hj).dataLen = 0 := by
            intro seen rest
            induction rest generalizing seen with
            | nil =>
              intro j hj
              simp [txAccSpecsAux] at hj
            | cons m0 tl ih =>
              intro j hj hJ
              cases j with
              | zero =>
                simp only [txAccSpecsAux, List.getElem_cons_zero] at hJ ⊢
                cases hFk : findKeyIdx m0.key seen.reverse with
                | none => simp [hFk] at hJ
                | some _ => simp
              | succ j' =>
                simp only [txAccSpecsAux, List.getElem_cons_succ] at hJ ⊢
                exact ih (m0.key :: seen) j' (by simpa [txAccSpecsAux] using hj) hJ
          exact hAux [] ms i hi hT
        rw [hDl]
        decide
    have hB := hBound _ hSpecData
    rw [hSpecLen] at hB
    exact Nat.le_trans hB (Nat.le_trans (Nat.mul_le_mul_right _ hCnt) (by decide))
  refine ⟨⟨Nat.le_trans hCnt (by decide),
    fun m0 hm0 => Nat.lt_of_le_of_lt (Nat.add_le_add_right (hSz m0 hm0) _) (by decide),
    by
      have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega⟩,
    S.keys.sublist ((List.take_sublist n ms).map TxAccMeta.key)⟩

theorem auditOpenLegFresh_to_openCoreLegFresh
    {c : Chain} {ms : List TxAccMeta} {corePid : Pubkey} {m : Nat} {hLenM : 11 + m ≤ ms.length}
    {L : Leg} (hK10 : (ms[10]'(by omega)).key = corePid)
    (h : AuditOpenLegFresh c ms corePid m hLenM L) :
    OpenCoreLegFresh c ms m hLenM L := by
  obtain ⟨hRef, hBk, hMm, hMkt, hOwn, hSz, hMag, hEk, hPost, hNotl, hMmFit, hMmEq, hImFit, hImEq⟩ := h
  exact ⟨hRef, hBk, hMm, hMkt, hK10.symm ▸ hOwn, hSz, hMag, hEk, hPost,
    ⟨hNotl, hMmFit, hMmEq⟩, hNotl, hImFit, hImEq⟩

theorem auditMarketSpotReady_to_marketSpotReady
    {c : Chain} {ms : List TxAccMeta} {vault corePid : Pubkey} {m : Nat}
    {hLenM : 11 + m ≤ ms.length} {hLenEq : ms.length = 12 + 2 * m}
    (hNodup : (ms.map TxAccMeta.key).Nodup)
    (hK0 : (ms[0]'(by omega)).key = vault) (hK10 : (ms[10]'(by omega)).key = corePid)
    (k : Fin m) (h : AuditMarketSpotReady c ms vault corePid m hLenM hLenEq k) :
    MarketSpotReady c ms m hLenM hLenEq k :=
  ⟨hK0.symm ▸ hK10.symm ▸ h, fun _ j hj =>
    nodup_key_ne hNodup (by
      have := k.isLt
      omega) (by
      have := k.isLt
      omega) hj⟩

theorem auditPortfolioFresh_to_clockReady
    {c : Chain} {ms : List TxAccMeta} {vault pfl corePid : Pubkey} {m : Nat}
    {hLenM : 11 + m ≤ ms.length}
    (hNodup : (ms.map TxAccMeta.key).Nodup)
    (hK0 : (ms[0]'(by omega)).key = vault) (hK5 : (ms[5]'(by omega)).key = pfl)
    (hK10 : (ms[10]'(by omega)).key = corePid)
    (hF : AuditPortfolioFresh c ms vault pfl corePid m hLenM) :
    VaultClockReady c ms m hLenM := by
  cases hF with
  | flat hIm0 hFlat hPnl hCap hNav _ _ =>
    refine VaultClockReady.of_idle_flat hLenM (hK5.symm ▸ hIm0) ?_ ?_ (hK5.symm ▸ hCap) ?_
    · intro i hi
      dsimp only
      rw [hK5]
      exact hFlat i hi
    · rw [hK5, ← auditLegPosPnlSum_eq]
      exact hPnl
    · rw [hK5, ← auditLegPosPnlSum_eq]
      exact hNav
  | openPfl hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmK hAmmO hAmmSz hAmmMag hSpot =>
    refine VaultClockReady.of_open hLenM (hK5.symm ▸ hImNz) hMPos hMLe hLenEq ?_ ?_
      (hK5.symm ▸ hCap) ?_ ?_ (hK5.symm ▸ hAmmK) (hK0.symm ▸ hAmmO) hAmmSz hAmmMag ?_
    · intro i hi
      dsimp only
      rw [hK5]
      intro hAct hSide
      exact auditOpenLegFresh_to_openCoreLegFresh hK10 (hOpen i hi hAct hSide)
    · rw [hK5, ← auditLegPosPnlSum_eq]
      exact hPnl
    · rw [hK5, ← auditLegPosPnlSum_eq]
      exact hNav
    · intro j hj
      exact nodup_key_ne hNodup (by omega) (by omega) hj
    · intro k
      exact auditMarketSpotReady_to_marketSpotReady hNodup hK0 hK10 k (hSpot k)

theorem auditPortfolioFresh_to_collatFresh
    {c : Chain} {ms : List TxAccMeta} {vault pfl corePid : Pubkey} {m : Nat}
    {hLenM : 11 + m ≤ ms.length}
    (hK5 : (ms[5]'(by omega)).key = pfl) (hK10 : (ms[10]'(by omega)).key = corePid)
    (hPflSz : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat)
    (hF : AuditPortfolioFresh c ms vault pfl corePid m hLenM) :
    CollatFreshFor c ms m hLenM := by
  refine collatFresh_of_open hLenM (hK5.symm ▸ hPflSz) ?_
  intro i hi
  dsimp only
  rw [hK5]
  intro hAct hSide
  cases hF with
  | flat _ hFlat _ _ _ _ _ => exact absurd (hFlat i hi hAct) hSide
  | openPfl _ _ _ _ hOpen _ _ _ _ _ _ _ _ =>
    exact auditOpenLegFresh_to_openCoreLegFresh hK10 (hOpen i hi hAct hSide)

theorem auditPortfolioFresh_mktCount
    {c : Chain} {ms : List TxAccMeta} {vault pfl corePid : Pubkey} {m : Nat}
    {hLenM : 11 + m ≤ ms.length} (hCnt : ms.length ≤ 64)
    (hK5 : (ms[5]'(by omega)).key = pfl)
    (hF : AuditPortfolioFresh c ms vault pfl corePid m hLenM) :
    m = (if (PortfolioHeader.readBytes (c.acctOrEmpty (ms[5]'(by omega)).key).data).totalIm == 0
      then UInt64.ofNat ms.length - 11 else (UInt64.ofNat ms.length - 12) >>> 1).toNat ∧ m ≤ 8 := by
  rw [hK5]
  cases hF with
  | flat hIm0 _ _ _ _ hMEq hMLe =>
    simp only [hIm0, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, hMLe⟩
    have hSub : (UInt64.ofNat ms.length - (11 : UInt64)).toNat = ms.length - 11 := by
      have hGe : (11 : UInt64) ≤ UInt64.ofNat ms.length := UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        change 11 ≤ ms.length
        omega)
      rw [UInt64.toNat_sub_of_le _ _ hGe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rfl
    omega
  | openPfl hImNz hMPos hMLe hLenEq _ _ _ _ _ _ _ _ _ =>
    have hNzB : ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0) = false :=
      beq_false_of_ne hImNz
    simp only [hNzB, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hMLe⟩
    have hGe : (12 : UInt64) ≤ UInt64.ofNat ms.length := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change 12 ≤ ms.length
      omega)
    have hSub : (UInt64.ofNat ms.length - (12 : UInt64)).toNat = 2 * m := by
      rw [UInt64.toNat_sub_of_le _ _ hGe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      change ms.length - 12 = 2 * m
      omega
    have hSh : ((UInt64.ofNat ms.length - 12) >>> 1).toNat = (UInt64.ofNat ms.length - 12).toNat / 2 := by
      rw [UInt64.toNat_shiftRight]
      have hMod : (1 : UInt64).toNat % 64 = 1 := rfl
      rw [hMod, Nat.shiftRight_eq_div_pow]
    rw [hSh, hSub]
    omega

private theorem metaIsWritable_withdrawVaultMetas
    (vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid : Pubkey)
    (trail : List Pubkey) :
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid trail
    metaIsWritable ms vault = true ∧
    metaIsWritable ms receipt = true ∧
    metaIsWritable ms owner = true ∧
    metaIsWritable ms destTok = true ∧
    metaIsWritable ms dex = true ∧
    metaIsWritable ms pfl = true ∧
    metaIsWritable ms dexVault = true := by
  simp [withdrawVaultMetas, metaIsWritable]

theorem coreSplRegistered {pid corePid : Pubkey}
    (hPidTok : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (hCoreTok : corePid ≠ splTokenProgId) (hCore22 : corePid ≠ splToken2022ProgId)
    (hCoreSys : corePid ≠ systemProgId) :
    Registered corePid (fun k => if k == corePid then some Core.dispatch else none)
      (fun mem inv => (defaultCpiHandler mem inv, none)) pid [] :=
  { dispatch := by simp
    not22 := hCore22
    covered := fun k hk => by
      have hNe : (k == corePid) = false := beq_false_of_ne fun he => hk (he ▸ List.mem_cons_self)
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    token := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hCoreTok, Ne.symm hPidTok⟩
    system := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hCoreSys, Ne.symm hPidSys⟩
    policy := defaultCpiHandler_satisfies_cpiPolicyAgave _ }

private theorem live_of_size_pos {c : Chain} {k : Pubkey} (hF : LedgerFunds c)
    (hPos : 0 < (c.acctOrEmpty k).data.size) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  unfold Chain.acctOrEmpty at hPos ⊢
  cases h : c.accts k with
  | none =>
    rw [h] at hPos
    exact absurd hPos (by simp)
  | some a =>
    exact hF.1 k a h

private theorem localContract_apply_lamports (k1 k2 k : Pubkey)
    {α β : Type} (ev : Except UInt64 (α × β × Contract.Words × Contract.Words))
    (db : HandlerContract.AccountDb) :
    ((Query.CpiUpdate2.localContract k1 k2 ev).apply db k).lamports = (db k).lamports := by
  cases ev with
  | error e => rfl
  | ok p =>
    rcases p with ⟨v, b, fs1, fs2⟩
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    have hW (k0 : Pubkey) (fs : Contract.Words) (d : HandlerContract.AccountDb) :
        ((Contract.words k0 fs).apply d k).lamports = (d k).lamports := by
      induction fs generalizing d with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [Contract.words, Contract.apply]
        rw [ih]
        split
        · rfl
        · rfl
    rw [hW, hW]

private theorem localContract_apply_other (k1 k2 k : Pubkey)
    {α β : Type} (ev : Except UInt64 (α × β × Contract.Words × Contract.Words))
    (db : HandlerContract.AccountDb) (h1 : k ≠ k1) (h2 : k ≠ k2) :
    (Query.CpiUpdate2.localContract k1 k2 ev).apply db k = db k := by
  cases ev with
  | error e => rfl
  | ok p =>
    rcases p with ⟨v, b, fs1, fs2⟩
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    have hW (k0 : Pubkey) (hNe : k ≠ k0) (fs : Contract.Words) (d : HandlerContract.AccountDb) :
        (Contract.words k0 fs).apply d k = d k := by
      induction fs generalizing d with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [Contract.words, Contract.apply]
        rw [ih]
        exact ite_eq_right hNe
    rw [hW k2 h2, hW k1 h1]

/-! ### 2. `WithdrawPayEffects` / `WithdrawZeroEffects` Extractors -/

private theorem withdrawAction_eval_extract
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hLen : 11 ≤ wm.length} {rd : WithdrawRead} {plan : WithdrawPlan} {fs1 fs2 : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (rd, plan, fs1, fs2)) :
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    fs1 = [(PvOff.totalPendingShares, plan.newVaultPend), (PvOff.totalShares, plan.newTotSh)] ∧
    fs2 = [(PvRecOff.cumShareSlots, plan.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, plan.newRecSh), (PvRecOff.minShares, plan.newMin),
      (PvRecOff.pendingWithdrawShares, plan.newRecPend),
      (PvRecOff.withdrawRequestSlot, plan.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, plan.newUnlock),
      (PvRecOff.exitCapPayout, plan.newExitCap)] ∧
    plan.newVaultPend = v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares (ixReq ix) ∧
    plan.newRecPend =
      (if ixReq ix ≥ r0.pendingWithdrawShares then 0 else r0.pendingWithdrawShares - ixReq ix) ∧
    plan.newReqSlot = pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawRequestSlot ∧
    plan.newUnlock = pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawUnlockSlot ∧
    (ixReq ix ≠ r0.shares →
      plan.newExitCap = pvQueueCapAfter r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout
        (withdrawUsedCap r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout)) := by
  intro vault receipt v0 r0
  obtain ⟨_, hQ, hC, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hQ
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hQ
  dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hC
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hC
  obtain ⟨_, _, _, _, newVaultPend, hSubPend, _, _, _, _, _, _, _, _, usedCap, hUsedCap, rfl⟩ := hC
  have hPendSubEq : newVaultPend =
      v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares (ixReq ix) := by
    change (if withdrawPendDec r0.pendingWithdrawShares (ixReq ix) ≤ v0.totalPendingShares then
      Except.ok (v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares (ixReq ix))
      else Except.error Err.arithmeticOverflow) = Except.ok newVaultPend at hSubPend
    split at hSubPend
    · exact (Except.ok.inj hSubPend).symm
    · cases hSubPend
  refine ⟨hFs1.symm, hFs2.symm, hPendSubEq, rfl, rfl, rfl, fun hPartial => ?_⟩
  change pvQueueCapAfter r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout usedCap =
    pvQueueCapAfter r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout
      (withdrawUsedCap r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout)
  unfold pvQueueCapAfter
  by_cases hP0 : (r0.pendingWithdrawShares == 0) = true
  · simp only [hP0, ↓reduceIte]
  · simp only [hP0, Bool.false_eq_true, ↓reduceIte]
    by_cases hGe : ixReq ix ≥ r0.pendingWithdrawShares
    · simp only [hGe, ↓reduceIte]
    · simp only [hGe, ↓reduceIte]
      have hPendPos : 0 < r0.pendingWithdrawShares := by
        have hNe0 : r0.pendingWithdrawShares ≠ 0 := fun h => hP0 (beq_iff_eq.mpr h)
        exact UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hNe0 (UInt64.toNat_inj.mp h))
      have hBurnLt : ixReq ix < r0.pendingWithdrawShares :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun h => hGe (UInt64.le_iff_toNat_le.mpr h)))
      have hNeed1 : pvNeedCap v0.withdrawDelaySlots r0.shares (ixReq ix) r0.pendingWithdrawShares = 1 := by
        unfold pvNeedCap
        by_cases hD : v0.withdrawDelaySlots > 0
        · simp only [hD, ↓reduceIte]
        · simp only [hD, ↓reduceIte]
          have hNeSh : (r0.shares != ixReq ix) = true := bne_iff_ne.mpr hPartial.symm
          have hPosB : decide (r0.pendingWithdrawShares > 0) = true := decide_eq_true hPendPos
          have hLtB : decide (ixReq ix < r0.pendingWithdrawShares) = true := decide_eq_true hBurnLt
          simp only [hNeSh, hPosB, hLtB, Bool.and_self, ↓reduceIte]
      have hUsedEq : usedCap = withdrawUsedCap r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout := by
        let nc := pvNeedCap v0.withdrawDelaySlots r0.shares (ixReq ix) r0.pendingWithdrawShares
        have hNeedNz : (nc != 0) = true := by
          change (pvNeedCap v0.withdrawDelaySlots r0.shares (ixReq ix)
            r0.pendingWithdrawShares != 0) = true
          rw [hNeed1]
          decide
        change (Query.Scalar.mulDiv (if nc != 0 then ixReq ix else 0) r0.exitCapPayout
          (if nc != 0 then r0.pendingWithdrawShares else 1)).eval = Except.ok usedCap at hUsedCap
        rw [hNeedNz] at hUsedCap
        simp only [↓reduceIte, Query.Scalar.mulDiv] at hUsedCap
        split at hUsedCap
        · have hOk := (Except.ok.inj hUsedCap).symm
          unfold withdrawUsedCap
          have hPosB : decide (0 < r0.pendingWithdrawShares) = true := decide_eq_true hPendPos
          have hLtB : decide (ixReq ix < r0.pendingWithdrawShares) = true := decide_eq_true hBurnLt
          simp only [hPosB, hLtB, Bool.and_self, ↓reduceIte]
          exact hOk
        · cases hUsedCap
      rw [hUsedEq]

private theorem words_apply_eq_of_at (k : Pubkey) (fs : Contract.Words)
    (db1 db2 : HandlerContract.AccountDb) (hEq : db1 k = db2 k) :
    (Contract.words k fs).apply db1 k = (Contract.words k fs).apply db2 k := by
  induction fs generalizing db1 db2 with
  | nil => exact hEq
  | cons hd tl ih =>
    dsimp only [Contract.words, Contract.apply]
    apply ih
    rw [ite_eq_left rfl, ite_eq_left rfl, hEq]

/-- Extract exact `vault.totalPendingShares` decrement and (on partial burn) all 4 receipt
    queue/cap fields from `vaultWithdrawLocal` whenever `eval` succeeds (`#253`). -/
theorem withdrawLocal_queue_effects_of_eval
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hLen : 11 ≤ wm.length} {vault receipt : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault) (hK1 : (wm[1]'(by omega)).key = receipt)
    (hNeVR : vault ≠ receipt)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (hEvEx : ∃ p, (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok p) :
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let dV := ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault).data
    let dR := ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt).data
    byteArrayReadU64 dV PvOff.totalPendingShares.toNat =
      v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares (ixReq ix) ∧
    byteArrayReadU64 dR PvRecOff.pendingWithdrawShares.toNat =
      (if ixReq ix ≥ r0.pendingWithdrawShares then 0 else r0.pendingWithdrawShares - ixReq ix) ∧
    byteArrayReadU64 dR PvRecOff.withdrawRequestSlot.toNat =
      pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawRequestSlot ∧
    byteArrayReadU64 dR PvRecOff.withdrawUnlockSlot.toNat =
      pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawUnlockSlot ∧
    (ixReq ix ≠ r0.shares →
      byteArrayReadU64 dR PvRecOff.exitCapPayout.toNat =
        pvQueueCapAfter r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout
          (withdrawUsedCap r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout)) := by
  intro v0 r0 dV dR
  obtain ⟨⟨rd, plan, fs1, fs2⟩, hEv⟩ := hEvEx
  obtain ⟨hFs1, hFs2, hVPend, hRPend, hRReq, hRUnl, hRCap⟩ := withdrawAction_eval_extract hEv
  rw [hK0] at hVPend
  rw [hK1] at hVPend hRPend hRReq hRUnl hRCap
  have hSzP (ba : ByteArray) (off : Nat) (w : UInt64) : (patch ba off (u64ToLeBytes w)).size = ba.size :=
    patch_size ..
  have hIn0 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
      (withdrawAction (UInt64.ofNat wm.length)).first = vault := hK0
  have hIn1 : (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)).key
      (withdrawAction (UInt64.ofNat wm.length)).second = receipt := hK1
  have hDV : dV = ((Contract.words vault fs1).apply c.acctOrEmpty vault).data := by
    dsimp only [dV, vaultWithdrawLocal, Query.CpiUpdate2.localModel]
    rw [hEv, hIn0, hIn1]
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    rw [hFs2]
    dsimp only [Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_right hNeVR]
  have hDR : dR = ((Contract.words receipt fs2).apply c.acctOrEmpty receipt).data := by
    dsimp only [dR, vaultWithdrawLocal, Query.CpiUpdate2.localModel]
    rw [hEv, hIn0, hIn1]
    dsimp only [Query.CpiUpdate2.localContract, Contract.apply]
    have hSkipV : (Contract.words vault fs1).apply c.acctOrEmpty receipt = c.acctOrEmpty receipt := by
      rw [hFs1]
      dsimp only [Contract.words, Contract.apply]
      rw [ite_eq_right hNeVR.symm, ite_eq_right hNeVR.symm]
    exact congrArg ChainAcct.data (words_apply_eq_of_at receipt fs2 _ _ hSkipV)
  have hFitR (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvRecOff.size.toNat) : off.toNat + 8 ≤ ba.size := hB ▸ ho
  refine ⟨?_, ?_, ?_, ?_, fun hPartial => ?_⟩
  · rw [hDV, hFs1]
    dsimp only [Contract.words, Contract.apply]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by
      rw [hSzP, hVSz]
      decide) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (by
      rw [hVSz]
      decide)]
    exact hVPend
  · rw [hDR, hFs2]
    dsimp only [Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    iterate 3 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))]
    exact hRPend
  · rw [hDR, hFs2]
    dsimp only [Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    iterate 2 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))]
    exact hRReq
  · rw [hDR, hFs2]
    dsimp only [Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))]
    exact hRUnl
  · rw [hDR, hFs2]
    dsimp only [Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))]
    exact hRCap hPartial

/-- Extract exact `vault.totalPendingShares` decrement and (on partial burn) all 4 receipt
    queue/cap fields from `vaultWithdrawLocal` whenever it is enabled (`#253`). -/
theorem withdrawLocal_queue_effects
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hLen : 11 ≤ wm.length} {vault receipt : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault) (hK1 : (wm[1]'(by omega)).key = receipt)
    (hNeVR : vault ≠ receipt)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (hEn : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let dV := ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault).data
    let dR := ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt).data
    byteArrayReadU64 dV PvOff.totalPendingShares.toNat =
      v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares (ixReq ix) ∧
    byteArrayReadU64 dR PvRecOff.pendingWithdrawShares.toNat =
      (if ixReq ix ≥ r0.pendingWithdrawShares then 0 else r0.pendingWithdrawShares - ixReq ix) ∧
    byteArrayReadU64 dR PvRecOff.withdrawRequestSlot.toNat =
      pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawRequestSlot ∧
    byteArrayReadU64 dR PvRecOff.withdrawUnlockSlot.toNat =
      pvQueueSlotAfter r0.pendingWithdrawShares (ixReq ix) r0.withdrawUnlockSlot ∧
    (ixReq ix ≠ r0.shares →
      byteArrayReadU64 dR PvRecOff.exitCapPayout.toNat =
        pvQueueCapAfter r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout
          (withdrawUsedCap r0.pendingWithdrawShares (ixReq ix) r0.exitCapPayout)) :=
  withdrawLocal_queue_effects_of_eval hK0 hK1 hNeVR hVSz hRSz (by
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel at hEn
    cases hE : (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot with
    | error e =>
      rw [hE] at hEn
      cases hEn
    | ok p => exact ⟨p, rfl⟩)

/-- Derive successful `withdrawAction.eval` from a partial `WithdrawSettled` when `ixReq ix ≠ 0`. -/
theorem withdrawLocal_eval_of_settled
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {runtime : VerifyCpiHandler} {linked : List (List UInt8)} {pay : UInt64}
    {receipt destTok dex pfl dexVault : Pubkey}
    (hK1 : (wm[1]'(by omega)).key = receipt) (hK3 : (wm[3]'(by omega)).key = destTok)
    (hK4 : (wm[4]'(by omega)).key = dex) (hK5 : (wm[5]'(by omega)).key = pfl)
    (hK8 : (wm[8]'(by omega)).key = dexVault)
    (hNeRD : receipt ≠ destTok) (hNeRDex : receipt ≠ dex)
    (hNeRP : receipt ≠ pfl) (hNeRDV : receipt ≠ dexVault)
    (hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hWrR : metaIsWritable wm receipt = true)
    (hBurnNe : ixReq ix ≠ 0)
    (hSet : WithdrawSettled c wm sg ix pid hLenM runtime linked pay) :
    ∃ p, (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)))
      c.slot = .ok p := by
  obtain ⟨_, hAccts, _, _, hRecSh, _⟩ := hSet
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  cases hE : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot with
  | ok p => exact ⟨p, rfl⟩
  | error e =>
    exfalso
    have hApp : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt =
        c.acctOrEmpty receipt := by
      dsimp only [vaultWithdrawFull, coreCollatContract, Contract.splTransfer, Contract.words,
        Contract.apply]
      rw [hK3, hK4, hK5, hK8]
      simp only [hNeRDex, hNeRP, hNeRDV, hNeRD, ↓reduceIte]
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
      rw [hE]
      rfl
    have hCommitR : (runVaultFull c pid wm sg ix runtime linked).accts receipt =
        (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c receipt :=
      congrFun hAccts receipt
    have hPostR : (runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt =
        c.acctOrEmpty receipt := by
      unfold Chain.acctOrEmpty
      rw [hCommitR]
      unfold Contract.commit
      have hF : ((c.acctOrEmpty receipt).lamports == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hRecLive (beq_iff_eq.mp h)
      rw [hApp]
      simp only [hWrR, ↓reduceIte, hF, Bool.false_eq_true]
      rfl
    have hRecSh' : (recOf (runVaultFull c pid wm sg ix runtime linked) receipt).shares =
        (recOf c receipt).shares - ixReq ix := hK1 ▸ hRecSh
    unfold recOf at hRecSh'
    rw [hPostR] at hRecSh'
    have hEq0 : byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.shares.toNat - ixReq ix =
        byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.shares.toNat := hRecSh'.symm
    have hZ : ixReq ix = 0 := by
      have hAdd : byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.shares.toNat - ixReq ix +
          ixReq ix = byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.shares.toNat + ixReq ix :=
        congrArg (· + ixReq ix) hEq0
      rw [UInt64.sub_add_cancel] at hAdd
      have hToNat := congrArg UInt64.toNat hAdd
      rw [UInt64.toNat_add] at hToNat
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hLtA : (byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.shares.toNat).toNat < 2 ^ 64 :=
        UInt64.toNat_lt _
      have hLtB : (ixReq ix).toNat < 2 ^ 64 := UInt64.toNat_lt _
      exact UInt64.toNat_inj.mp (by
        rw [h0]
        omega)
    exact hBurnNe hZ

private theorem payEffects_of_partialSettled
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {runtime : VerifyCpiHandler} {linked : List (List UInt8)} {pay : UInt64}
    {vault receipt owner destTok dex pfl dexVault : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault) (hK1 : (wm[1]'(by omega)).key = receipt)
    (hK3 : (wm[3]'(by omega)).key = destTok) (hK4 : (wm[4]'(by omega)).key = dex)
    (hK5 : (wm[5]'(by omega)).key = pfl) (hK8 : (wm[8]'(by omega)).key = dexVault)
    (hNeVR : vault ≠ receipt)
    (hNeRD : receipt ≠ destTok) (hNeRDex : receipt ≠ dex)
    (hNeRP : receipt ≠ pfl) (hNeRDV : receipt ≠ dexVault)
    (hNeOV : owner ≠ vault) (hNeOR : owner ≠ receipt)
    (hNeOD : owner ≠ destTok) (hNeODex : owner ≠ dex)
    (hNeOP : owner ≠ pfl) (hNeODV : owner ≠ dexVault)
    (hRecLive : (c.acctOrEmpty receipt).lamports ≠ 0)
    (hWrR : metaIsWritable wm receipt = true) (hFunded : LedgerFunds c)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat)
    (hPartial : ixReq ix ≠ (readReceipt (c.acctOrEmpty receipt).data).shares)
    (hEn : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hSet : WithdrawSettled c wm sg ix pid hLenM runtime linked pay) :
    vaultFullOk c pid wm sg ix runtime linked = true ∧
    WithdrawPayEffects c (runVaultFull c pid wm sg ix runtime linked)
      vault receipt owner destTok dex pfl dexVault (ixReq ix) pay false := by
  obtain ⟨hSucc, hAccts, hTotSh, hTotPend, hRecSh, hRecPend, _, _, hDexCap, _, hDexBal, _, hPflCap, _,
    hDvAmt, _, hDstAmt, _, _, _, _⟩ := hSet
  have hOther (k : Pubkey) (hV : k ≠ vault) (hR : k ≠ receipt) (hD : k ≠ destTok)
      (hDex : k ≠ dex) (hP : k ≠ pfl) (hDV : k ≠ dexVault) :
      (runVaultFull c pid wm sg ix runtime linked).accts k = c.accts k := by
    have hCk : (runVaultFull c pid wm sg ix runtime linked).accts k =
        (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c k := congrFun hAccts k
    rw [hCk]
    unfold Contract.commit
    by_cases hW : metaIsWritable wm k = true
    · simp only [hW, ↓reduceIte]
      have hAppEq : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty k =
          c.acctOrEmpty k := by
        dsimp only [vaultWithdrawFull, coreCollatContract, Contract.splTransfer, Contract.words,
          Contract.apply]
        rw [hK3, hK4, hK5, hK8]
        simp only [hDex, hP, hDV, hD, ↓reduceIte]
        exact localContract_apply_other _ _ k _ _
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hV)
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hR)
      rw [hAppEq]
      cases hLk : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      | some a =>
        have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
        have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
        unfold Chain.acctOrEmpty
        rw [hLk]
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
    · simp only [hW, Bool.false_eq_true, ↓reduceIte]
  have hAppR : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply
        c.acctOrEmpty receipt := by
    dsimp only [vaultWithdrawFull, coreCollatContract, Contract.splTransfer, Contract.words,
      Contract.apply]
    rw [hK3, hK4, hK5, hK8]
    simp only [hNeRDex, hNeRP, hNeRDV, hNeRD, ↓reduceIte]
  have hPostR : (runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply
        c.acctOrEmpty receipt := by
    have hAppLam : ((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt).lamports =
        (c.acctOrEmpty receipt).lamports := hAppR ▸ localContract_apply_lamports ..
    have hCommitR : (runVaultFull c pid wm sg ix runtime linked).accts receipt =
        (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c receipt :=
      congrFun hAccts receipt
    unfold Chain.acctOrEmpty
    rw [hCommitR]
    unfold Contract.commit
    have hF : (((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt).lamports == 0) =
        false := Bool.eq_false_iff.mpr fun h => hRecLive (hAppLam ▸ beq_iff_eq.mp h)
    simp only [hWrR, ↓reduceIte, hF, Bool.false_eq_true]
    exact hAppR
  have hRLam : ((runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt).lamports =
      (c.acctOrEmpty receipt).lamports := hPostR ▸ localContract_apply_lamports ..
  obtain ⟨_, _, hRReq, hRUnl, hRCap⟩ := withdrawLocal_queue_effects hK0 hK1 hNeVR hVSz hRSz hEn
  refine ⟨hSucc, ?_⟩
  unfold WithdrawPayEffects
  dsimp only
  rw [hK0] at hTotSh hTotPend
  rw [hK1] at hTotPend hRecSh hRecPend
  rw [hK4] at hDexCap hDexBal
  rw [hK5] at hPflCap
  rw [hK8] at hDvAmt
  rw [hK3] at hDstAmt
  exact ⟨hTotSh, hTotPend,
    ⟨hRecSh, hRecPend,
     by
       change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
       rw [hPostR]
       exact hRReq,
     by
       change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
       rw [hPostR]
       exact hRUnl,
     by
       change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
       rw [hPostR]
       exact hRCap hPartial,
     hRLam, hOther owner hNeOV hNeOR hNeOD hNeODex hNeOP hNeODV⟩,
    hDexCap, hDexBal, hPflCap, hDvAmt, hDstAmt,
    fun k hV hR _ hD hDex hP hDV => hOther k hV hR hD hDex hP hDV⟩

private theorem payEffects_of_fullSettled
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} {hLenM : 11 + m ≤ wm.length}
    {runtime : VerifyCpiHandler} {linked : List (List UInt8)} {pay : UInt64}
    {vault receipt owner destTok dex pfl dexVault : Pubkey}
    (hK0 : (wm[0]'(by omega)).key = vault) (hK1 : (wm[1]'(by omega)).key = receipt)
    (hK2 : (wm[2]'(by omega)).key = owner) (hK3 : (wm[3]'(by omega)).key = destTok)
    (hK4 : (wm[4]'(by omega)).key = dex) (hK5 : (wm[5]'(by omega)).key = pfl)
    (hK8 : (wm[8]'(by omega)).key = dexVault) (hFunded : LedgerFunds c)
    (hSet : WithdrawFullSettled c wm sg ix pid hLenM runtime linked pay) :
    vaultFullOk c pid wm sg ix runtime linked = true ∧
    WithdrawPayEffects c (runVaultFull c pid wm sg ix runtime linked)
      vault receipt owner destTok dex pfl dexVault (ixReq ix) pay true := by
  obtain ⟨hSucc, hAccts, hTotSh, hTotPend, hRecNone, _, _, hOwnLam, _, hDexCap, _, hDexBal, _, hPflCap, _,
    hDvAmt, _, hDstAmt, _, _, _, _⟩ := hSet
  refine ⟨hSucc, ?_⟩
  unfold WithdrawPayEffects
  dsimp only
  rw [hK0] at hTotSh hTotPend
  rw [hK1] at hTotPend hRecNone hOwnLam
  rw [hK2] at hOwnLam
  rw [hK4] at hDexCap hDexBal
  rw [hK5] at hPflCap
  rw [hK8] at hDvAmt
  rw [hK3] at hDstAmt
  refine ⟨hTotSh, hTotPend, ⟨hRecNone, hOwnLam⟩, hDexCap, hDexBal, hPflCap, hDvAmt, hDstAmt,
    fun k hV hR hO hD hDex hP hDV => ?_⟩
  have hCk : (runVaultFull c pid wm sg ix runtime linked).accts k =
      (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c k := congrFun hAccts k
  rw [hCk]
  unfold Contract.commit
  by_cases hW : metaIsWritable wm k = true
  · simp only [hW, ↓reduceIte]
    have hAppEq : (vaultWithdrawFullBurn c wm sg ix pid hLenM pay).apply c.acctOrEmpty k =
        c.acctOrEmpty k := by
      have hCore (db : HandlerContract.AccountDb) :
          (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key
            (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[3]'(by omega)).key
            db pay).apply db k = db k := by
        dsimp only [coreCollatContract, Contract.splTransfer, Contract.words, Contract.apply]
        rw [hK3, hK4, hK5, hK8]
        simp only [hDex, hP, hDV, hD, ↓reduceIte]
      have hClose (db : HandlerContract.AccountDb) :
          (pvCloseReceiptContract (wm[1]'(by omega)).key (wm[2]'(by omega)).key
            (c.acctOrEmpty (wm[1]'(by omega)).key).lamports).apply db k = db k := by
        dsimp only [pvCloseReceiptContract, Contract.apply]
        rw [hK1, hK2]
        simp only [hR, hO, ↓reduceIte]
      let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
      let pre := vaultWithdrawFullZero c wm sg ix pid hLen
      change (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[3]'(by omega)).key
        (pre.apply c.acctOrEmpty) pay).apply (pre.apply c.acctOrEmpty) k = c.acctOrEmpty k
      rw [hCore]
      change (pvCloseReceiptContract (wm[1]'(by omega)).key (wm[2]'(by omega)).key
        (c.acctOrEmpty (wm[1]'(by omega)).key).lamports).apply
        ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) k = c.acctOrEmpty k
      rw [hClose]
      exact localContract_apply_other _ _ k _ _
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK0] using hV)
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction, hK1] using hR)
    rw [hAppEq]
    cases hLk : c.accts k with
    | none =>
      unfold Chain.acctOrEmpty
      rw [hLk]
      rfl
    | some a =>
      have hLive : a.lamports ≠ 0 := hFunded.1 k a hLk
      have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => hLive (beq_iff_eq.mp h)
      unfold Chain.acctOrEmpty
      rw [hLk]
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]

/-! ### 3. Zero-Payout (`pay = 0`) Direct Execution Under Arbitrary `(runtime, linked)` -/

theorem op3_clock_swapCpi
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio =
      (wm[5]'(by omega)).key)
    (hMagP : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO)
    (clkReady : VaultClockReady c wm m hLenM)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) :
    let st := swapCpi runtime linked S.slots.sPre
    ∃ wClk, TxForward.TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
        (S.slots.slotPtr 10)) st c.slot wClk := by
  let st := swapCpi runtime linked S.slots.sPre
  have hRoom0 : StackRoom st 41 := by
    refine ⟨?_, ?_⟩
    · change 41 ≤ STACK_MEM_HI.toNat
      decide
    · exact Nat.le_refl _
  have hAlign0 : st.stackSp.toNat % 8 = 0 := by
    change STACK_MEM_HI.toNat % 8 = 0
    decide
  obtain ⟨s1, hClk, hPl1, hMem1, hSp1⟩ := getClockSlot_plain_pv st hRoom0 hAlign0
  rcases hPl1 with ⟨m1, sp1, hS1Eq⟩
  have hSl1 : s1.slot = c.slot := by
    rw [hS1Eq]
    rfl
  have hTs1 : s1.unixTimestamp = c.unixTimestamp := by
    rw [hS1Eq]
    rfl
  have hEp1 : s1.epoch = st.epoch := by
    rw [hS1Eq]
  have hMemPre1 : MemStackOr S.slots.sPre s1 (fun _ => False) := hMem1
  have hS1Lo : 1337 ≤ s1.stackSp.toNat := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
    omega
  have hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    omega
  have hS1Al : s1.stackSp.toNat % 8 = 0 := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
    omega
  have hLenS : 11 + m ≤ S.slots.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hWmLt64 : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using this
  have hAgreeAcc : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = S.slots.sPre.mem x := fun x hx =>
    hMemPre1 x fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hx hLo
      · exact hF
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hB0 := slot_bounds S.slots.validInput (show 0 < S.slots.specs.length by omega) (hNdSpec 0 (by omega))
  have hB5 := slot_bounds S.slots.validInput (show 5 < S.slots.specs.length by omega) (hNdSpec 5 (by omega))
  have hImg0 := AccountImage.of_input (bundleM S hLenM) (st := S.slots.sPre) rfl ⟨0, by omega⟩ rfl
  have hImg5 := AccountImage.of_input (bundleM S hLenM) (st := S.slots.sPre) rfl ⟨5, by omega⟩ rfl
  have h0B1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
  have h5B1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat := hB5.1.1
  have h0End : (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat < 2 ^ 64 := by
    have h0 := hB0.1.2
    have hL : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat = PvOff.size.toNat :=
      hImg0.2.size.trans hSzV
    change (S.slots.slotPtr 0).toNat + (88 + (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat) <
      2 ^ 64 at h0
    rw [hL] at h0
    omega
  have h5End : (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat < 2 ^ 64 := by
    have h0 := hB5.1.2
    have hL : (S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat :=
      hImg5.2.size.trans hSzP
    change (S.slots.slotPtr 5).toNat + (88 + (S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat) <
      2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (AccountView.dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hKey1 : readPubkey s1 (AccountView.keyPtr (S.slots.slotPtr 5)) =
      readPubkey s1 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) := by
    have hK5Pre : readPubkey s1 (AccountView.keyPtr (S.slots.slotPtr 5)) = (wm[5]'(by omega)).key := by
      have hKP : (AccountView.keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hEq : readPubkey s1 (AccountView.keyPtr (S.slots.slotPtr 5)) =
          readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 5)) :=
        readPubkey_eq_of_mem_agree (by omega) fun z hz => hAgreeAcc z (by
          have := hz.1
          omega)
      exact hEq.trans hImg5.1
    have hVPPre : readPubkey s1 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) =
        (wm[5]'(by omega)).key := by
      have hSpan0V : SpanValid (AccountView.dataPtr (S.slots.slotPtr 0)) PvVault.size :=
        ⟨by omega, by
          have : PvVault.size.toNat = 304 := rfl
          have : PvOff.size.toNat = 304 := rfl
          omega⟩
      have hVRead : PvVault.read s1 (AccountView.dataPtr (S.slots.slotPtr 0)) =
          PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data := by
        refine (((svm_codec PvVault) : TypedStructCodec PvVault).readBytes_eq hSpan0V fun k hk => ?_).symm
        have hkV : k < (c.acctOrEmpty (wm[0]'(by omega)).key).data.size := by
          rw [hSzV]
          exact hk
        have hB := hImg0.2.bytes k hkV
        have hkLe : k < PvOff.size.toNat := Nat.lt_of_lt_of_le hk (by decide)
        have hAdd : (AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k).toNat =
            (AccountView.dataPtr (S.slots.slotPtr 0)).toNat + k :=
          u64_add_ofNat_toNat_noWrap (k := k) (by omega)
        exact hB.trans (hAgreeAcc _ (by
          change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k).toNat
          rw [hAdd]
          omega)).symm
      change (PvVault.read s1 (AccountView.dataPtr (S.slots.slotPtr 0))).portfolio = _
      rw [hVRead]
      exact hVPfl
    exact hK5Pre.trans hVPPre.symm
  have hLen1 : s1.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size := by
    have hOff : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hEq : s1.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun z hz => hAgreeAcc z (by
        have := hz.1
        omega)
    exact hEq.trans (hImg5.2.length hSzP)
  have hPreIm1 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) =
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm := by
    have hSpan5 : SpanValid (AccountView.dataPtr (S.slots.slotPtr 5)) PflOff.size := ⟨by omega, by omega⟩
    have hBytes : ∀ k, k < PflOff.size.toNat →
        byteArrayRead (c.acctOrEmpty (wm[5]'(by omega)).key).data k =
          s1.mem (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k) := by
      intro k hk
      have hAdd : (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k).toNat =
          (AccountView.dataPtr (S.slots.slotPtr 5)).toNat + k :=
        u64_add_ofNat_toNat_noWrap (k := k) (by omega)
      exact (hImg5.2.bytes k (hSzP.symm ▸ hk)).trans (hAgreeAcc _ (by
        change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k).toNat
        rw [hAdd]
        omega)).symm
    exact (rb_u64_of_mem hBytes hSpan5 (by decide)).symm
  have hNc10Gt (hGtU : UInt64.ofNat wm.length > 11) :
      AccountView.nextCursor (S.slots.slotPtr 10) s1 = .ok (S.slots.slotPtr 11) s1 := by
    have hGt : 11 < wm.length := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hGtU
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64] at h1
      exact h1
    have hB10 := slot_bounds S.slots.validInput (show 10 < S.slots.specs.length by omega) (hNdSpec 10 (by omega))
    have h10B1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 10).toNat := hB10.1.1
    have h10B2 : (S.slots.slotPtr 10).toNat + 88 < 2 ^ 64 := by
      have := hB10.1.2
      change (S.slots.slotPtr 10).toNat + (88 + _) < 2 ^ 64 at this
      omega
    have hMark : s1.readU8 (S.slots.slotPtr 10) = S.slots.sPre.readU8 (S.slots.slotPtr 10) :=
      hAgreeAcc _ h10B1
    have hDL : s1.readU64 (S.slots.slotPtr 10 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 10 + ABI.accDataLenOffset) := by
      have hOff : (S.slots.slotPtr 10 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 10).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      exact readU64_eq_of_mem_agree (by omega) fun z hz => hAgreeAcc z (by
        have := hz.1
        omega)
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [hMark, hDL]
    exact ((nextCursor_ok_iff ..).mp (S.slots.validInput.nextCursor_at (by omega))).2
  cases clkReady with
  | idle hIm0 hFlat hPnl hCap hNav =>
    have hPreIm0 : s1.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) = 0 := hPreIm1.trans hIm0
    let nMktU := UInt64.ofNat wm.length - 1 - 10
    have hMktCnt : pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) s1 = .ok nMktU s1 := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKey1).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ s1 = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen1))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm0]
      rfl
    let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
    obtain ⟨hMem2, hTail⟩ := withdrawClock_idle_tail S hLenM hMemPre1 hSzV hSzP hOwnP hVPfl hMagP
      hIm0 hFlat hPnl hCap hNav (by omega) hS1Hi mktStart
    have hSp2 : (s1.stackSp - 24).toNat ≤ st.stackSp.toNat := by
      have hSub : (s1.stackSp - 24).toNat = s1.stackSp.toNat - 24 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          change 24 ≤ s1.stackSp.toNat
          omega))
      have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      omega
    refine ⟨_, ⟨?_, hMem1.trans_same hMem2, hSp2, hSl1, hTs1, hEp1⟩⟩
    unfold withdrawClock
    refine (bind_ok (show PercolatorVault.getClockSlot st = .ok c.slot s1 from hClk)).trans ?_
    refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
    rw [hPreIm0]
    refine (bind_ok hMktCnt).trans ?_
    by_cases hGt : UInt64.ofNat wm.length > 11
    · rw [ite_eq_left hGt]
      have hMktEq : mktStart = S.slots.slotPtr 11 := ite_eq_left hGt
      refine (bind_ok (hNc10Gt hGt)).trans ?_
      simpa only [hMktEq] using hTail
    · rw [ite_eq_right hGt]
      have hMktEq : mktStart = 0 := ite_eq_right hGt
      refine (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) s1 = .ok 0 s1)).trans ?_
      simpa only [hMktEq] using hTail
  | openPfl hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmNd hAmmK hAmmO hAmmSz hAmmMag hSpot =>
    have hMktCnt : pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) s1 = .ok (UInt64.ofNat m) s1 := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKey1).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ s1 = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLen1))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
      rw [hPreIm1, ite_eq_right (by
        rw [beq_false_of_ne hImNz]
        decide)]
      have hWmSub1 : UInt64.ofNat wm.length - 1 = UInt64.ofNat (11 + 2 * m) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
            change 1 ≤ wm.length
            omega)),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64, Nat.mod_eq_of_lt (by omega)]
        change wm.length - 1 = 11 + 2 * m
        omega
      rw [hWmSub1]
      have hFinCheck : ∀ x : Fin 8,
          (decide (UInt64.ofNat (11 + 2 * (x.val + 1)) ≥ 13) &&
            ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) &&& 1 == 0)) = true ∧
          ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) >>> 1) = UInt64.ofNat (x.val + 1) := by decide
      obtain ⟨hCond, hDiv⟩ := hFinCheck ⟨m - 1, by omega⟩
      have hEqM : m - 1 + 1 = m := by omega
      rw [hEqM] at hCond hDiv
      refine (bind_ok (require_succeeds _ _ _ hCond)).trans ?_
      rw [hDiv]
      rfl
    have hGt11 : UInt64.ofNat wm.length > 11 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
      change 11 < wm.length
      omega)
    obtain ⟨wClk, hPl3, hMem3, hSp3, hTail⟩ := withdrawClock_open_tail S hLenM hMemPre1 hSl1 hTs1
      hSzV hSzP hOwnP hVPfl hMagP hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmNd hAmmK hAmmO
      hAmmSz hAmmMag hSpot hS1Lo hS1Hi hS1Al
    rcases hPl3 with ⟨_, _, hW3Eq⟩
    have hSpW : wClk.stackSp.toNat ≤ st.stackSp.toNat := by
      have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      omega
    refine ⟨wClk, ⟨?_, hMem1.trans_same hMem3, hSpW, by
        rw [hW3Eq]
        exact hSl1, by
        rw [hW3Eq]
        exact hTs1, by
        rw [hW3Eq]
        exact hEp1⟩⟩
    unfold withdrawClock
    refine (bind_ok (show PercolatorVault.getClockSlot st = .ok c.slot s1 from hClk)).trans ?_
    refine (bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _)).trans ?_
    rw [hPreIm1]
    refine (bind_ok hMktCnt).trans ?_
    rw [ite_eq_left hGt11]
    exact (bind_ok (hNc10Gt hGt11)).trans hTail

private theorem withdrawVault_eval_pay
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hLen : 11 ≤ wm.length} {v : WithdrawRead} {res : WithdrawPlan} {fs1 fs2 : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs1, fs2)) :
    res.newTotSh = (vaultOf c (wm[0]'(by omega)).key).totalShares - ixReq ix ∧
    res.newRecSh = (recOf c (wm[1]'(by omega)).key).shares - ixReq ix ∧
    res.payout = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key
      (wm[5]'(by omega)).key ix := by
  obtain ⟨_, hQ, hC, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hQ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hQ
  dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hC
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hC
  obtain ⟨_, _, _, _, _, _, _, cap, hCap, live, hLive, _, _, _, used, hUsed, hEq⟩ := hC
  simp only [Query.Scalar.add, Query.Scalar.mulDiv] at hCap hLive hUsed
  split at hCap
  · obtain rfl := Except.ok.inj hCap
    split at hLive
    · rename_i hLiveOk
      obtain rfl := Except.ok.inj hLive
      have hPr (a b d : UInt64) (_hd : d ≠ 0) : proRata a b d = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
        unfold proRata floorMulDiv
        simp
      have hLiveNz : (vaultOf c (wm[0]'(by omega)).key).totalShares ≠ 0 := hLiveOk.1
      split at hUsed
      · rename_i hNeed
        split at hUsed
        · rename_i hUsedOk
          obtain rfl := Except.ok.inj hUsed
          cases hEq
          refine ⟨rfl, rfl, ?_⟩
          have hNeed' : (pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
              (recOf c (wm[1]'(by omega)).key).shares (ixReq ix)
              (recOf c (wm[1]'(by omega)).key).pending != 0) = true := hNeed
          have hPendNz : (recOf c (wm[1]'(by omega)).key).pending ≠ 0 := hUsedOk.1
          dsimp only [vaultWithdrawPayout]
          rw [hPr _ _ _ hLiveNz, ite_eq_left hNeed', ite_eq_left hNeed', hPr _ _ _ hPendNz]
          rfl
        · cases hUsed
      · rename_i hNoNeed
        split at hUsed
        · obtain rfl := Except.ok.inj hUsed
          cases hEq
          refine ⟨rfl, rfl, ?_⟩
          have hNoNeed' : ¬ (pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
              (recOf c (wm[1]'(by omega)).key).shares (ixReq ix)
              (recOf c (wm[1]'(by omega)).key).pending != 0) = true := hNoNeed
          dsimp only [vaultWithdrawPayout]
          rw [hPr _ _ _ hLiveNz, ite_eq_right hNoNeed', ite_eq_right hNoNeed', hPr _ _ _ (by decide)]
          rfl
        · cases hUsed
    · cases hLive
  · cases hCap

private theorem op3_zero_swapCpi
    {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3)
    (hEn : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (hPay0 : vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key
      (wm[5]'(by omega)).key ix = 0)
    (hFullLam : ixReq ix = (recOf c (wm[1]'(by omega)).key).shares →
      (c.acctOrEmpty (wm[2]'(by omega)).key).lamports.toNat +
      (c.acctOrEmpty (wm[1]'(by omega)).key).lamports.toNat < 2 ^ 64)
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (hSzR : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat)
    (hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hOwnP : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hVPfl : (PvVault.readBytes (c.acctOrEmpty (wm[0]'(by omega)).key).data).portfolio =
      (wm[5]'(by omega)).key)
    (hMagP : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).magic = MAGIC_PORTFOLIO)
    (hCapFit : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital.toNat +
      (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm.toNat < 2 ^ 64)
    (hWrV : metaIsWritable wm (wm[0]'(by omega)).key = true)
    (hWrR : metaIsWritable wm (wm[1]'(by omega)).key = true)
    (hWrO : metaIsWritable wm (wm[2]'(by omega)).key = true)
    (hWrP : metaIsWritable wm (wm[5]'(by omega)).key = true)
    (funded : LedgerFunds c)
    (clkReady : VaultClockReady c wm m hLenM)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) :
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    vaultFullOk c pid wm sg ix runtime linked = true ∧
    WithdrawZeroEffects c (runVaultFull c pid wm sg ix runtime linked)
      vault receipt owner (ixReq ix) (ixReq ix == (recOf c receipt).shares) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let st := swapCpi runtime linked S.slots.sPre
  obtain ⟨⟨rd, plan, fs1, fs2⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm)
    (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp hEn
  obtain ⟨hNewTot, hNewRec, hPayEq⟩ := withdrawVault_eval_pay hEv
  have hPayZero : plan.payout = 0 := hPayEq.trans hPay0
  obtain ⟨wClk, hClkExec⟩ :=
    op3_clock_swapCpi S hLenM hSzV hSzP hOwnP hVPfl hMagP clkReady runtime linked
  have hReqNd : ∀ pos : WithdrawPos, S.slots.nonDup (withdrawVaultIndex hLen pos) = true := by
    intro pos
    apply S.full
    cases pos
    all_goals dsimp only [withdrawVaultIndex]
    all_goals omega
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hRoute : PercolatorVault.dispatch ACC_MEM_LO st =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10)) (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st := by
    have hIxPos : 0 < ix.size := by
      obtain ⟨h9, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
      dsimp only [Query.inputs] at h9
      have h9Nat : (9 : UInt64).toNat = 9 := rfl
      omega
    have hOp : CheckedDispatch.OpcodeInput 3 ACC_MEM_LO st := by
      obtain ⟨n0, a0, slice, pidPtr, hP, hL, hB⟩ := StrictInput.opcode S.bounds tag (by decide) pid STACK_MEM_HI
      have hv0 : ValidSerializedInput (vEntry S STACK_MEM_HI) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
        Contract.stack_input STACK_MEM_HI S.slots.validInput
      have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
      exact ⟨n0, a0, slice, pidPtr, hInj.1 ▸ hValidSt.parseIxOnly_valid, hL, hB⟩
    refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).trans ?_
    change handleWithdrawVault ACC_MEM_LO st = _
    unfold handleWithdrawVault
    have hLenS : 11 + m ≤ S.slots.specs.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
    have hGe11 : decide (UInt64.ofNat wm.length ≥ 11) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      have hWLt : wm.length < 2 ^ 64 := by
        have := S.slots.validInput.lenLt64
        simpa only [TxSlotBundle.specs, txAccSpecs_length] using this
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWLt]
      change 11 ≤ wm.length
      omega))
    have hInj := SvmStep.ok.inj
      (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
    rw [bind_ok (hInj.1 ▸ hValidSt.parseIxOnly_valid)]
    dsimp only
    rw [bind_ok (require_succeeds _ _ _ hGe11)]
    have hNc (j : Nat) (hj : j < 10) :
        AccountView.nextCursor (S.slots.slotPtr j) st = .ok (S.slots.slotPtr (j + 1)) st :=
      hValidSt.nextCursor_at (by omega)
    have hNd (j : Nat) (hj : j < 11) :
        PercolatorVault.requireNonDup (S.slots.slotPtr j) st = .ok () st := by
      have hSv := hValidSt.slotsValid j (by omega)
      have hJWm : j < wm.length := by omega
      have hJSp : j < S.slots.specs.length := by omega
      have hD : (S.slots.specs[j]'hJSp).isDup = false :=
        S.slots.hNonDup ⟨j, hJWm⟩ (S.full ⟨j, hJWm⟩ (Nat.lt_of_lt_of_le hj (Nat.le_add_right 11 m)))
      simp only [ValidAccSlot, hD, Bool.false_eq_true, ↓reduceIte] at hSv
      unfold PercolatorVault.requireNonDup
      refine (bind_ok (rfl : rawLoadU8 (S.slots.slotPtr j) st = .ok (st.readU8 (S.slots.slotPtr j)) st)).trans ?_
      have hSv1 : st.readU8 (S.slots.slotPtr j) = ABI.nonDupMarker := hSv.1
      rw [hSv1]
      exact require_succeeds _ _ _ rfl
    rw [bind_ok (hNc 0 (by decide)), bind_ok (hNc 1 (by decide)), bind_ok (hNc 2 (by decide)),
      bind_ok (hNc 3 (by decide)), bind_ok (hNc 4 (by decide)), bind_ok (hNc 5 (by decide)),
      bind_ok (hNc 6 (by decide)), bind_ok (hNc 7 (by decide)), bind_ok (hNc 8 (by decide)),
      bind_ok (hNc 9 (by decide)),
      bind_ok (hNd 0 (by decide)), bind_ok (hNd 1 (by decide)), bind_ok (hNd 2 (by decide)),
      bind_ok (hNd 3 (by decide)), bind_ok (hNd 4 (by decide)), bind_ok (hNd 5 (by decide)),
      bind_ok (hNd 6 (by decide)), bind_ok (hNd 7 (by decide)), bind_ok (hNd 8 (by decide)),
      bind_ok (hNd 9 (by decide)), bind_ok (hNd 10 (by decide))]
    rfl
  obtain ⟨hRunMid, hMidEnc⟩ := Query.CpiUpdate2.run_to_mid_state
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (withdrawVault_bounded _)
    S.slots (withdrawVaultIndex hLen) hReqNd (st := st) rfl c.slot hClkExec hEv
  let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs1 fs2
  have hSpLen : S.slots.specs.length = wm.length := by simp [TxSlotBundle.specs, txAccSpecs_length]
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hNeVR : vault ≠ receipt := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have h5B := slot_bounds hValidSt (show 5 < S.slots.specs.length by omega) (hNdSpec 5 (by omega))
  have h5DL : (st.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
    have hL : st.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size :=
      (AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨5, by omega⟩ rfl).2.length hSzP
    rw [hL]
  have h5BEnd : (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat < 2 ^ 64 := by
    have h0 := h5B.1.2
    change (S.slots.slotPtr 5).toNat +
      (88 + (st.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [h5DL] at h0
    omega
  have hD5 : (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hMid5 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      mid.readU64 (S.slots.dataPtr 5 + off) = byteArrayReadU64 (c.acctOrEmpty pfl).data off.toNat := by
    intro off ho
    have hEnc5 : readChainAcctFromSlot mid pfl (S.slots.slotPtr 5) (c.acctOrEmpty pfl).executable =
        (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty pfl :=
      hMidEnc 5 (by
        change 5 < wm.length
        omega) hWrP (hNdSpec 5 (by omega))
    have hApp5 : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty pfl = c.acctOrEmpty pfl :=
      localContract_apply_other _ _ pfl _ _
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using
          prefix_key_ne S hLenM (by omega) (by omega) (by decide))
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using
          prefix_key_ne S hLenM (by omega) (by omega) (by decide))
    rw [hApp5] at hEnc5
    have hLen5 : (mid.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
      have hSz := congrArg (fun a => a.data.size) hEnc5
      simp only [readChainAcctFromSlot, readByteArray_size] at hSz
      exact hSz.trans hSzP
    have hBytes : ∀ k, k < PflOff.size.toNat →
        byteArrayRead (c.acctOrEmpty pfl).data k = mid.mem (S.slots.dataPtr 5 + UInt64.ofNat k) := by
      intro k hk
      have hD := congrArg (fun a => byteArrayRead a.data k) hEnc5
      simp only [readChainAcctFromSlot] at hD
      exact hD.symm.trans (byteArrayRead_readByteArray mid (S.slots.dataPtr 5) _ k (hLen5.symm ▸ hk))
    have hSpan5 : SpanValid (S.slots.dataPtr 5) PflOff.size := by
      have hB51 := h5B.1.1
      change STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat at hB51
      exact ⟨by omega, by omega⟩
    exact (rb_u64_of_mem hBytes hSpan5 ho).symm
  have hSzPatch (ba : ByteArray) (off : Nat) (w : UInt64) :
      (patch ba off (u64ToLeBytes w)).size = ba.size := patch_size ..
  have hLocTotV : byteArrayReadU64 ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault).data
      PvOff.totalShares.toNat = (vaultOf c vault).totalShares - ixReq ix := by
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv]
    obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    rw [← hFs1, ← hFs2]
    have hSkipR : ∀ (fs : Contract.Words) (d : HandlerContract.AccountDb),
        (Contract.words receipt fs).apply d vault = d vault := by
      intro fs
      induction fs with
      | nil =>
        intro d
        rfl
      | cons hd tl ih =>
        intro d
        dsimp only [Contract.words, Contract.apply]
        rw [ih]
        exact ite_eq_right hNeVR
    change byteArrayReadU64 ((Contract.words receipt (withdrawReceiptWrites rd c.slot plan).words).apply
        ((Contract.words vault (withdrawVaultWrites rd c.slot plan).words).apply c.acctOrEmpty) vault).data
        PvOff.totalShares.toNat = _
    rw [hSkipR]
    dsimp only [withdrawVaultWrites, Writes.words, Writes.put, Writes.nil, Contract.words, Contract.apply]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [Contract.byteArrayReadU64_patch_u64 (by
      rw [hSzPatch, hSzV]
      decide)]
    exact hNewTot
  have hCommitLive (ct : Contract) (hA : (runVaultFull c pid wm sg ix runtime linked).accts =
      ct.commit ⟨pid, wm, sg⟩ c) (k : Pubkey) (hW : metaIsWritable wm k = true)
      (hL : (ct.apply c.acctOrEmpty k).lamports ≠ 0) :
      (runVaultFull c pid wm sg ix runtime linked).acctOrEmpty k = ct.apply c.acctOrEmpty k := by
    have hF : ((ct.apply c.acctOrEmpty k).lamports == 0) = false :=
      Bool.eq_false_iff.mpr fun h => hL (beq_iff_eq.mp h)
    unfold Chain.acctOrEmpty
    rw [congrFun hA k]
    unfold Contract.commit
    rw [ite_eq_left hW, ite_eq_right (by
      rw [hF]
      decide)]
    rfl
  have hCommitSame (ct : Contract) (hA : (runVaultFull c pid wm sg ix runtime linked).accts =
      ct.commit ⟨pid, wm, sg⟩ c) (k : Pubkey) (hApp : ct.apply c.acctOrEmpty k = c.acctOrEmpty k) :
      (runVaultFull c pid wm sg ix runtime linked).accts k = c.accts k := by
    rw [congrFun hA k]
    unfold Contract.commit
    by_cases hW : metaIsWritable wm k = true
    · simp only [hW, ↓reduceIte, hApp]
      cases hLk : c.accts k with
      | none =>
        unfold Chain.acctOrEmpty
        rw [hLk]
        rfl
      | some a =>
        have hF : (a.lamports == 0) = false := Bool.eq_false_iff.mpr fun h => funded.1 k a hLk (beq_iff_eq.mp h)
        unfold Chain.acctOrEmpty
        rw [hLk]
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
    · simp only [hW, Bool.false_eq_true, ↓reduceIte]
  have hVLive : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_size_pos funded (by
    change 0 < (c.acctOrEmpty (wm[0]'(by omega)).key).data.size
    rw [hSzV]
    decide)
  have hRLive : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_size_pos funded (by
    change 0 < (c.acctOrEmpty (wm[1]'(by omega)).key).data.size
    rw [hSzR]
    decide)
  dsimp only
  by_cases hFull : ixReq ix = (recOf c receipt).shares
  · have hBeqT : (ixReq ix == (recOf c receipt).shares) = true := beq_iff_eq.mpr hFull
    rw [hBeqT]
    have hRem0 : plan.newRecSh = 0 := by
      rw [hNewRec, hFull]
      exact UInt64.sub_self _
    have hLamFit := hFullLam hFull
    have hB1 := slot_bounds hValidSt (show 1 < S.slots.specs.length by omega) (hNdSpec 1 (by omega))
    have hB2 := slot_bounds hValidSt (show 2 < S.slots.specs.length by omega) (hNdSpec 2 (by omega))
    have h1DL : (st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat = PvRecOff.size.toNat := by
      have hL : st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size :=
        (AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨1, by omega⟩ rfl).2.length hSzR
      rw [hL]
    have hDisj12 := slot_disj_of_nonDup S (a := 1) (b := 2) (by omega) (by omega) (by decide)
      (hNdSpec 1 (by omega)) (hNdSpec 2 (by omega))
    have hLam1 : mid.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt).lamports :=
      (congrArg ChainAcct.lamports (hMidEnc 1 (by
        change 1 < wm.length
        omega) hWrR (hNdSpec 1 (by omega)))).trans
        (localContract_apply_lamports ..)
    have hLam2 : mid.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = (c.acctOrEmpty owner).lamports :=
      (congrArg ChainAcct.lamports (hMidEnc 2 (by
        change 2 < wm.length
        omega) hWrO (hNdSpec 2 (by omega)))).trans
        (localContract_apply_lamports ..)
    have hB1Nat : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 := by
      have h0 := hB1.1.2
      change (S.slots.slotPtr 1).toNat +
        (88 + (st.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
      rw [h1DL] at h0
      omega
    have hB2Nat : (S.slots.slotPtr 2).toNat + 88 < 2 ^ 64 := by
      have h0 := hB2.1.2
      change (S.slots.slotPtr 2).toNat +
        (88 + (st.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
      omega
    obtain ⟨tClose, hCloseRun, _, _, _, hOut, _, _, _, _⟩ :=
      pvCloseReceipt_fwd (rSlot := S.slots.slotPtr 1) (oSlot := S.slots.slotPtr 2) (s := mid)
        hB1Nat hB2Nat
        (by
          rcases hDisj12 with hL | hR
          · left
            change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty (wm[1]'(by omega)).key).data.size ≤
              (S.slots.slotPtr 2).toNat at hL
            rw [hSzR] at hL
            exact hL
          · right
            change (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty (wm[2]'(by omega)).key).data.size ≤
              (S.slots.slotPtr 1).toNat at hR
            omega)
        (by
          rw [hLam1, hLam2]
          exact hLamFit)
    have hGate : pvRequireExitGate (S.slots.dataPtr 5) 0 tClose = .ok () tClose := by
      have hDisj15 := slot_disj_of_nonDup S (a := 1) (b := 5) (by omega) (by omega) (by decide)
        (hNdSpec 1 (by omega)) (hNdSpec 5 (by omega))
      have hDisj25 := slot_disj_of_nonDup S (a := 2) (b := 5) (by omega) (by omega) (by decide)
        (hNdSpec 2 (by omega)) (hNdSpec 5 (by omega))
      have hRd5 (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
          tClose.readU64 (S.slots.dataPtr 5 + off) = byteArrayReadU64 (c.acctOrEmpty pfl).data off.toNat := by
        have hAdd : (S.slots.dataPtr 5 + off).toNat = (S.slots.dataPtr 5).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        have hEq : tClose.readU64 (S.slots.dataPtr 5 + off) = mid.readU64 (S.slots.dataPtr 5 + off) := by
          refine readU64_eq_of_mem_agree (by omega) fun z hz => hOut z ?_ ?_ ?_
          · intro hIn
            have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            rcases hDisj15 with hL | hR
            · change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty (wm[1]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 5).toNat at hL
              rw [hSzR] at hL
              have := hIn.2
              have := hz.1
              omega
            · change (S.slots.slotPtr 5).toNat + 88 + (c.acctOrEmpty (wm[5]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 1).toNat at hR
              rw [hSzP] at hR
              have := hIn.1
              have := hz.2
              omega
          · intro hIn
            have hOL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            rcases hDisj25 with hL | hR
            · change (S.slots.slotPtr 2).toNat + 88 + (c.acctOrEmpty (wm[2]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 5).toNat at hL
              have := hIn.2
              have := hz.1
              omega
            · change (S.slots.slotPtr 5).toNat + 88 + (c.acctOrEmpty (wm[5]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 2).toNat at hR
              rw [hSzP] at hR
              have := hIn.1
              have := hz.2
              omega
          · intro hIn
            have hRL1 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            rcases hDisj15 with hL | hR
            · change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty (wm[1]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 5).toNat at hL
              rw [hSzR] at hL
              have := hIn.2
              have := hz.1
              omega
            · change (S.slots.slotPtr 5).toNat + 88 + (c.acctOrEmpty (wm[5]'(by omega)).key).data.size ≤
                (S.slots.slotPtr 1).toNat at hR
              rw [hSzP] at hR
              have := hIn.1
              have := hz.2
              omega
        exact hEq.trans (hMid5 off ho)
      exact pvRequireExitGate_zero (hRd5 PflOff.capital (by decide)) (hRd5 PflOff.totalLockedMm (by decide)) hCapFit
    have hAfter : (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () tClose := by
      dsimp only [withdrawAction, withdrawAfter]
      rw [hRem0, hPayZero]
      simp only [beq_self_eq_true, ↓reduceIte, show ¬ ((0 : UInt64) > 0) from by decide]
      exact (bind_ok hCloseRun).trans hGate
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () tClose :=
      hRoute.trans (hRunMid.trans hAfter)
    have hCloseEnc : Contract.Encodes c ⟨pid, wm, sg⟩
        ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty) tClose :=
      pvCloseReceipt_encodes S (by omega) hLenM hEn hMidEnc hLamFit hCloseRun
    have hAccts : (runVaultFull c pid wm sg ix runtime linked).accts =
        (vaultWithdrawFullZero c wm sg ix pid hLen).commit ⟨pid, wm, sg⟩ c := by
      unfold runVaultFull executeChainTxn
      have hDisp' : PercolatorVault.dispatch ACC_MEM_LO
          { serializeTx c wm sg ix pid with cpiHandler := runtime, linkedCalleeProgs := linked } =
          .ok () tClose := hDisp
      dsimp only
      rw [hDisp']
      exact Contract.commit_eq hCloseEnc
    refine ⟨by
      unfold vaultFullOk vaultDispatchFull Contract.succeeded
      have hDisp' : PercolatorVault.dispatch ACC_MEM_LO
          { serializeTx c wm sg ix pid with cpiHandler := runtime, linkedCalleeProgs := linked } =
          .ok () tClose := hDisp
      rw [hDisp'], ?_⟩
    unfold WithdrawZeroEffects
    dsimp only
    have hNeVO : vault ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
    have hNeRO : receipt ≠ owner := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
    have hAppV : (vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty vault =
        (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault := by
      dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right hNeVR, ite_eq_right hNeVO, ite_eq_right hNeVR]
    have hPostV := hCommitLive _ hAccts vault hWrV (by
      rw [hAppV]
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
      rw [localContract_apply_lamports]
      exact hVLive)
    have hRecNone : (runVaultFull c pid wm sg ix runtime linked).accts receipt = none := by
      rw [congrFun hAccts receipt]
      unfold Contract.commit
      have hWrR' : metaIsWritable wm receipt = true := hWrR
      rw [ite_eq_left hWrR']
      have hLam0 : ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty receipt).lamports = 0 := by
        dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
        rw [ite_eq_left rfl, ite_eq_left rfl]
        dsimp only
        unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
        rw [localContract_apply_lamports]
        exact UInt64.sub_self _
      simp [hLam0]
    have hAppO : ((vaultWithdrawFullZero c wm sg ix pid hLen).apply c.acctOrEmpty owner).lamports =
        (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
      dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
      rw [ite_eq_right hNeRO.symm, ite_eq_left rfl, ite_eq_right hNeRO.symm]
      dsimp only
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
      rw [localContract_apply_lamports]
    have hSumPos : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0 := by
      intro h0
      have h1 : ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports).toNat = 0 :=
        congrArg UInt64.toNat h0
      rw [u64_add_toNat_noWrap hLamFit] at h1
      exact hRLive (UInt64.toNat_inj.mp (Nat.eq_zero_of_add_eq_zero_left h1))
    have hOwnLam : ((runVaultFull c pid wm sg ix runtime linked).acctOrEmpty owner).lamports =
        (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports := by
      rw [hCommitLive _ hAccts owner hWrO (hAppO ▸ hSumPos)]
      exact hAppO
    obtain ⟨hVPend, _, _, _, _⟩ := withdrawLocal_queue_effects rfl rfl hNeVR hSzV hSzR hEn
    refine ⟨by
        change byteArrayReadU64 _ PvOff.totalShares.toNat = _
        rw [hPostV, hAppV]
        exact hLocTotV,
      by
        change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
        rw [hPostV, hAppV]
        exact hVPend,
      ⟨hRecNone, hOwnLam⟩, fun k hV hR hO => hCommitSame _ hAccts k (by
        dsimp only [vaultWithdrawFullZero, pvCloseReceiptContract, Contract.apply]
        have hNeR : k ≠ (wm[1]'(by omega)).key := hR
        have hNeO : k ≠ (wm[2]'(by omega)).key := hO
        rw [ite_eq_right hNeR, ite_eq_right hNeO, ite_eq_right hNeR]
        exact localContract_apply_other _ _ k _ _
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using hV)
          (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using hR))⟩
  · have hBeqF : (ixReq ix == (recOf c receipt).shares) = false := beq_false_of_ne hFull
    rw [hBeqF]
    have hRemNz : plan.newRecSh ≠ 0 := by
      rw [hNewRec]
      intro h0
      have hLe : ixReq ix ≤ (recOf c receipt).shares := by
        obtain ⟨_, hQ, hC, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
        svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hQ
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hQ
        dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hC
        simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hC
        obtain ⟨_, _, _, _, _, _, hReqB, _⟩ := hC
        simp only [Query.Scalar.require] at hReqB
        split at hReqB
        · rename_i hB
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          exact hB.1.1.2
        · cases hReqB
      have hLeNat := UInt64.le_iff_toNat_le.mp hLe
      have hSub : ((recOf c receipt).shares - ixReq ix).toNat =
          (recOf c receipt).shares.toNat - (ixReq ix).toNat :=
        UInt64.toNat_sub_of_le _ _ hLe
      have hZ : ((recOf c receipt).shares - ixReq ix).toNat = 0 := congrArg UInt64.toNat h0
      exact hFull (UInt64.toNat_inj.mp (by omega))
    have hGate : pvRequireExitGate (S.slots.dataPtr 5) 0 mid = .ok () mid :=
      pvRequireExitGate_zero (hMid5 PflOff.capital (by decide)) (hMid5 PflOff.totalLockedMm (by decide)) hCapFit
    have hAfter : (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () mid := by
      dsimp only [withdrawAction, withdrawAfter]
      rw [beq_false_of_ne hRemNz, hPayZero]
      simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((0 : UInt64) > 0) from by decide]
      exact hGate
    have hDisp : PercolatorVault.dispatch ACC_MEM_LO st = .ok () mid :=
      hRoute.trans (hRunMid.trans hAfter)
    have hAccts : (runVaultFull c pid wm sg ix runtime linked).accts =
        (vaultWithdrawLocal c wm sg ix pid hLen).commit ⟨pid, wm, sg⟩ c := by
      unfold runVaultFull executeChainTxn
      have hDisp' : PercolatorVault.dispatch ACC_MEM_LO
          { serializeTx c wm sg ix pid with cpiHandler := runtime, linkedCalleeProgs := linked } =
          .ok () mid := hDisp
      dsimp only
      rw [hDisp']
      exact Contract.commit_eq hMidEnc
    have hNeOV : owner ≠ vault := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
    have hNeOR : owner ≠ receipt := prefix_key_ne S hLenM (by omega) (by omega) (by decide)
    have hCommitK (k : Pubkey) (hV : k ≠ vault) (hR : k ≠ receipt) :
        (runVaultFull c pid wm sg ix runtime linked).accts k = c.accts k :=
      hCommitSame _ hAccts k (localContract_apply_other _ _ k _ _
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using hV)
        (by simpa [Query.inputs, withdrawVaultIndex, withdrawAction] using hR))
    have hPostV := hCommitLive _ hAccts vault hWrV (by
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
      rw [localContract_apply_lamports]
      exact hVLive)
    have hPostR := hCommitLive _ hAccts receipt hWrR (by
      unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
      rw [localContract_apply_lamports]
      exact hRLive)
    obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    obtain ⟨hVPend, hRPend, hRReq, hRUnl, hRCap⟩ := withdrawLocal_queue_effects rfl rfl hNeVR hSzV hSzR hEn
    refine ⟨by
      unfold vaultFullOk vaultDispatchFull Contract.succeeded
      have hDisp' : PercolatorVault.dispatch ACC_MEM_LO
          { serializeTx c wm sg ix pid with cpiHandler := runtime, linkedCalleeProgs := linked } =
          .ok () mid := hDisp
      rw [hDisp'], ?_⟩
    unfold WithdrawZeroEffects
    dsimp only
    refine ⟨by
        change byteArrayReadU64 _ PvOff.totalShares.toNat = _
        rw [hPostV]
        exact hLocTotV,
      by
        change byteArrayReadU64 _ PvOff.totalPendingShares.toNat = _
        rw [hPostV]
        exact hVPend,
      ⟨?_,
       by
        change byteArrayReadU64 _ PvRecOff.pendingWithdrawShares.toNat = _
        rw [hPostR]
        exact hRPend,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawRequestSlot.toNat = _
        rw [hPostR]
        exact hRReq,
       by
        change byteArrayReadU64 _ PvRecOff.withdrawUnlockSlot.toNat = _
        rw [hPostR]
        exact hRUnl,
       by
        change byteArrayReadU64 _ PvRecOff.exitCapPayout.toNat = _
        rw [hPostR]
        exact hRCap hFull,
       hCommitK owner hNeOV hNeOR⟩, fun k hV hR _ => hCommitK k hV hR⟩
    change byteArrayReadU64 ((runVaultFull c pid wm sg ix runtime linked).acctOrEmpty receipt).data
        PvRecOff.shares.toNat = (recOf c receipt).shares - ixReq ix
    rw [hPostR]
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv, ← hFs1, ← hFs2]
    have hSkipV : (Contract.words vault (withdrawVaultWrites rd c.slot plan).words).apply c.acctOrEmpty receipt =
        c.acctOrEmpty receipt := by
      dsimp only [withdrawVaultWrites, Writes.words, Writes.put, Writes.nil, Contract.words, Contract.apply]
      rw [ite_eq_right hNeVR.symm, ite_eq_right hNeVR.symm]
    change byteArrayReadU64 ((Contract.words receipt (withdrawReceiptWrites rd c.slot plan).words).apply
        ((Contract.words vault (withdrawVaultWrites rd c.slot plan).words).apply c.acctOrEmpty) receipt).data
        PvRecOff.shares.toNat = _
    dsimp only [withdrawReceiptWrites, Writes.words, Writes.put, Writes.nil, Contract.words, Contract.apply]
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hSkipV]
    have hFitR (ba : ByteArray) (hB : ba.size = PvRecOff.size.toNat) :
        PvRecOff.shares.toNat + 8 ≤ ba.size := by
      rw [hB]
      decide
    iterate 5 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by
        simp only [hSzPatch]
        exact hSzR)) (by decide)]
    rw [Contract.byteArrayReadU64_patch_u64 (hFitR _ (by
      simp only [hSzPatch]
      exact hSzR))]
    exact hNewRec

/-! ### 4. Proof of `WithdrawVaultSettles` (Op 3 Universal Forward Exit Liveness) -/

theorem withdrawVaultSettles_proved : WithdrawVaultSettles := by
  intro c pid corePid vault receipt owner destTok dex pfl auth mint dexVault
    trail sg burn m ms ix v0 r0 pay hLenM hSetup hSz1856 hSigned hPre hDelayOk needCap hCapQuotFit
    hFresh hCoreSpl
  have hLen11 : 11 ≤ ms.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hIxSz : ix.size = 9 := rfl
  have hIxTag : byteArrayRead ix 0 = 3 := rfl
  have hReq : ixReq ix = burn := ixReq_withdrawVaultIx burn
  have hCnt64 : ms.length ≤ 64 := auditPortfolioFresh_len_le64 hFresh
  have hPref : Prefix (11 + m) c ms sg ix pid :=
    prefix_of_localSetup hLenM hSetup hCnt64 (by
      rw [hIxSz]
      decide) hSz1856
  have hWr := metaIsWritable_withdrawVaultMetas vault receipt owner destTok dex pfl auth mint
    dexVault splTokenProgId corePid trail
  have hK0 : (ms[0]'(by omega)).key = vault := rfl
  have hK1 : (ms[1]'(by omega)).key = receipt := rfl
  have hK2 : (ms[2]'(by omega)).key = owner := rfl
  have hK3 : (ms[3]'(by omega)).key = destTok := rfl
  have hK4 : (ms[4]'(by omega)).key = dex := rfl
  have hK5 : (ms[5]'(by omega)).key = pfl := rfl
  have hK6 : (ms[6]'(by omega)).key = auth := rfl
  have hK7 : (ms[7]'(by omega)).key = mint := rfl
  have hK8 : (ms[8]'(by omega)).key = dexVault := rfl
  have hK9 : (ms[9]'(by omega)).key = splTokenProgId := rfl
  have hK10 : (ms[10]'(by omega)).key = corePid := rfl
  have hBase : VaultWithdrawBase c ms sg ix pid hLen11 :=
    { ixLen := by
        rw [hIxSz]
        decide
      signed := hSigned
      wrVault := hWr.1
      wrRec := hWr.2.1
      wrOwner := hWr.2.2.1
      vaultOwner := hPre.vaultOwner
      vaultSize := hPre.vaultSize
      vaultMagic := hPre.vaultMagic
      vaultPerc := hPre.vaultPerc
      vaultDex := hPre.vaultDex
      tokProg := Or.inl rfl
      recOwner := hPre.recOwner
      recSize := hPre.recSize
      recMagic := hPre.recMagic
      recVault := hPre.recVault
      recHolder := hPre.recHolder
      vaultPfl := hPre.vaultPfl
      pflOwner := hPre.pflOwner
      pflSize := hPre.pflSize
      pflMagic := hPre.pflMagic
      lockupFit := hPre.lockupFit
      lockupDone := hPre.lockupDone
      sameSlotOk := hPre.sameSlotOk
      pendCover := by
        rw [hReq, hK0, hK1]
        exact hPre.pendCover
      burnPos := hReq.symm ▸ hPre.burnPos
      totCover := hPre.totCover
      deadKeep := hReq.symm ▸ hPre.deadKeep
      capFit := hPre.capFit
      liveFit := hReq.symm ▸ hPre.liveFit
      capQuotFit := by
        rw [hReq, hK0, hK1]
        exact hCapQuotFit }
  have hEn : (vaultWithdrawLocal c ms sg ix pid hLen11).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
    vaultWithdrawLocal_enabled_of_base hPref hLenM hBase (hReq.symm ▸ hPre.burnLeShares) (by
      rw [hReq, hK0, hK1]
      exact hDelayOk)
  have hClk : VaultClockReady c ms m hLenM :=
    auditPortfolioFresh_to_clockReady hSetup.keys hK0 hK5 hK10 hFresh
  have hPayEq : pay = vaultWithdrawPayout c vault receipt pfl ix :=
    auditWithdrawPayout_eq c vault receipt pfl burn
  by_cases hPayPos : 0 < pay
  · simp only [hPayPos, ↓reduceIte]
    have hCS := hCoreSpl hPayPos
    obtain ⟨hMktEq, hMktLim⟩ := auditPortfolioFresh_mktCount hCnt64 hK5 hFresh
    have hLedger : VaultCoreLedger hPref hLenM [] [pubkeyToBytes corePid] pay :=
      { noReentry := by simp
        directToken := by
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
          intro hEq
          exact hPre.coreNotTok (pubkeyToBytes_injective hEq).symm
        tokenProg := rfl
        wrDest := hWr.2.2.2.1
        wrDex := hWr.2.2.2.2.1
        wrPfl := hWr.2.2.2.2.2.1
        wrDexVault := hWr.2.2.2.2.2.2
        authMax := Nat.le_trans (hSz1856 ⟨auth, false⟩ (by simp [ms, withdrawVaultMetas])) (by decide)
        tokenMax := Nat.le_trans (hSz1856 ⟨splTokenProgId, false⟩ (by simp [ms, withdrawVaultMetas])) (by decide)
        trailMax := fun k => Nat.le_trans
          (hSz1856 (ms[11 + k.val]'(by omega)) (List.getElem_mem _)) (by decide)
        authPda := hCS.authPda
        authCurve := hCS.authOffCurve
        dexOwner := hCS.dexOwner
        dexNonExec := hCS.dexNonExec
        dexSize := hCS.dexSize
        dexMagic := hCS.dexMagic
        dexMint := hCS.dexMint
        dexVault := hCS.dexVaultPda
        dexTotalCap := hCS.dexTotalCap
        dexBalance := hCS.dexBalance
        pflNonExec := hCS.pflNonExec
        pflDex := hCS.pflDex
        pflOwner := hCS.pflOwner
        pflCapital := hCS.pflCapital
        pflExitGate := hCS.pflExitGate
        destOwner := hCS.destOwner
        transfer := hCS.transfer
        vaultPda := hCS.vaultPda
        vaultCurve := hCS.vaultOffCurve
        mktCountEq := hMktEq
        mktLimit := hMktLim
        collatFresh := auditPortfolioFresh_to_collatFresh hK5 hK10 hPre.pflSize hFresh }
    have hCfg := coreSplRegistered hPre.pidNotTok hPre.pidNotSys
      hPre.coreNotTok hPre.coreNot22 hPre.coreNotSys
    by_cases hFull : burn = (readReceipt (c.acctOrEmpty receipt).data).shares
    · have hBeqT : (burn == (readReceipt (c.acctOrEmpty receipt).data).shares) = true :=
        beq_iff_eq.mpr hFull
      rw [hBeqT]
      have hSet := withdrawVault_full_cpi_settled (d := 0) hPref hLenM hIxTag hEn hPayPos hPayEq
        (hReq.trans hFull) (hPre.fullLamFit hFull) hPre.ledgerFunds hLedger hCfg
        List.mem_cons_self hClk hPre.pidNotTok
      obtain ⟨hOk, hEff⟩ := payEffects_of_fullSettled hK0 hK1 hK2 hK3 hK4 hK5 hK8 hPre.ledgerFunds hSet
      rw [hReq] at hEff
      exact ⟨hOk, hEff⟩
    · have hBeqF : (burn == (readReceipt (c.acctOrEmpty receipt).data).shares) = false :=
        beq_false_of_ne hFull
      rw [hBeqF]
      have hLt : burn < (readReceipt (c.acctOrEmpty receipt).data).shares :=
        UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne
          (UInt64.le_iff_toNat_le.mp hPre.burnLeShares) (fun h => hFull (UInt64.toNat_inj.mp h)))
      have hSet := withdrawVault_cpi_settled (d := 0) hPref hLenM hIxTag hEn hPayPos hPayEq
        (hReq.symm ▸ hLt) hPre.ledgerFunds hLedger hCfg List.mem_cons_self hClk hPre.pidNotTok
      have hNe (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :=
        prefix_key_ne hPref hLenM hi hj hne
      obtain ⟨hOk, hEff⟩ := payEffects_of_partialSettled hK0 hK1 hK3 hK4 hK5 hK8
        (hNe 0 1 (by omega) (by omega) (by decide))
        (hNe 1 3 (by omega) (by omega) (by decide)) (hNe 1 4 (by omega) (by omega) (by decide))
        (hNe 1 5 (by omega) (by omega) (by decide)) (hNe 1 8 (by omega) (by omega) (by decide))
        (hNe 2 0 (by omega) (by omega) (by decide)) (hNe 2 1 (by omega) (by omega) (by decide))
        (hNe 2 3 (by omega) (by omega) (by decide)) (hNe 2 4 (by omega) (by omega) (by decide))
        (hNe 2 5 (by omega) (by omega) (by decide)) (hNe 2 8 (by omega) (by omega) (by decide))
        (live_of_size_pos hPre.ledgerFunds (by
          rw [hPre.recSize]
          decide))
        hWr.2.1 hPre.ledgerFunds hPre.vaultSize hPre.recSize (hReq.symm ▸ hFull) hEn hSet
      rw [hReq] at hEff
      exact ⟨hOk, hEff⟩
  · simp only [hPayPos, ↓reduceIte]
    have hPay0 : vaultWithdrawPayout c vault receipt pfl ix = 0 := by
      rw [← hPayEq]
      have hZ : pay.toNat = 0 := by
        have hNot := mt UInt64.lt_iff_toNat_lt.mpr hPayPos
        change ¬ (0 < pay.toNat) at hNot
        omega
      exact UInt64.toNat_inj.mp hZ
    obtain ⟨hOk, hEff⟩ := op3_zero_swapCpi hPref hLenM hIxTag hEn hPay0
      (fun hF => hPre.fullLamFit (hReq.symm.trans hF))
      hPre.vaultSize hPre.recSize hPre.pflSize hPre.pflOwner hPre.vaultPfl hPre.pflMagic
      hPre.capFit hWr.1 hWr.2.1 hWr.2.2.1 hWr.2.2.2.2.2.1 hPre.ledgerFunds hClk
      (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid]
    rw [hReq] at hEff
    exact ⟨hOk, hEff⟩

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.ExitFwd.")

end Percolator.Vault.Proofs.ExitFwd
