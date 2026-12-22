import Percolator.Vault.Audit.VaultSpotEquity
import Percolator.Vault.Proofs.VaultCpiWithdraw
import Percolator.Vault.Proofs.VaultCpiDepSettle
import LeanSVM.Verify.CpiCallerFrame

/-!
# Percolator.Vault.Proofs.VaultSpotEquity

Kernel-pure proofs of Issue `#200` Story S03 (`Percolator/Vault/Audit/VaultSpotEquity.lean`)
directly over REAL compiled `Percolator.PercolatorVault.dispatch`:
- **Half 1 (`S03.b`):** `withdrawVaultSpotEquityCap_proved : WithdrawVaultSpotEquityCap`
  (lifting `PromiseCompBackwardSafety.handleWithdrawVault_payout_le_spot_equity` for Op 3 and
  proving the matching spot-equity payout bound for Op 9 `SettleMaturedWithdrawVault`, with
  observable `WithdrawCpiPayout` on `post.cpiTrace` and committed `v1.totalShares`).
- **Half 2 (`S03.a`):** `vaultSpotNoDilution_proved : VaultSpotNoDilution`
  (`dispatch_spot_no_dilution` for Op 2 `DepositVault`, with Ops 3 & 9 withdrawal non-dilution
  covered by `WithdrawVaultSpotEquityCap` + `withdraw_no_dilution_nat`).
-/
namespace Percolator.Vault.Proofs.SpotCpiBase

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi
open Percolator.Verify

/-! ### 1. Arithmetic & NAV Non-Dilution Helpers -/

private theorem u64_sub_lt_iff_bounds {a p k : UInt64} (hFit : p.toNat + k.toNat < 2 ^ 64) :
    a - p < k ↔ p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + k.toNat := by
  rw [UInt64.lt_iff_toNat_lt]
  by_cases hLe : p ≤ a
  · rw [UInt64.toNat_sub_of_le a p hLe]
    have hLeN : p.toNat ≤ a.toNat := UInt64.le_iff_toNat_le.mp hLe
    omega
  · have hLt : a.toNat < p.toNat := Nat.lt_of_not_ge (fun h => hLe (UInt64.le_iff_toNat_le.mpr h))
    have hWrap : (a - p).toNat = 2 ^ 64 - p.toNat + a.toNat := by
      have h1 : (a - p).toNat = (2 ^ 64 - p.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a p
      have h2 : 2 ^ 64 - p.toNat + a.toNat < 2 ^ 64 := by omega
      rw [h1, Nat.mod_eq_of_lt h2]
    rw [hWrap]
    omega

theorem payout_le_equity_of_cap {pay burn equity shares : Nat}
    (hBurnLe : burn ≤ shares) (hCap : pay ≤ burn * equity / shares) :
    pay ≤ equity := by
  by_cases hS : shares = 0
  · subst hS
    simp at hCap
    omega
  · have h1 : burn * equity ≤ shares * equity := Nat.mul_le_mul_right equity hBurnLe
    have h2 : burn * equity / shares ≤ shares * equity / shares := Nat.div_le_div_right h1
    rw [Nat.mul_div_cancel_left equity (Nat.pos_of_ne_zero hS)] at h2
    exact Nat.le_trans hCap h2

theorem withdraw_no_dilution_nat {pay burn equity shares : Nat}
    (hBurnLe : burn ≤ shares) (hCap : pay ≤ burn * equity / shares) :
    equity * (shares - burn) ≤ (equity - pay) * shares := by
  have hPayLe : pay ≤ equity := payout_le_equity_of_cap hBurnLe hCap
  have h1 : pay * shares ≤ (burn * equity / shares) * shares := Nat.mul_le_mul_right shares hCap
  have h2 : pay * shares ≤ burn * equity := Nat.le_trans h1 (Nat.div_mul_le_self _ _)
  have hL : equity * (shares - burn) + burn * equity = equity * shares := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm burn equity]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left equity hBurnLe)
  have hR : (equity - pay) * shares + pay * shares = equity * shares := by
    rw [Nat.mul_sub_right_distrib]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_right shares hPayLe)
  omega

theorem deposit_no_dilution_nat {minted deposit equity shares : Nat}
    (hCap : minted ≤ deposit * shares / equity) :
    equity * (shares + minted) ≤ (equity + deposit) * shares := by
  have h1 : equity * minted ≤ equity * (deposit * shares / equity) := Nat.mul_le_mul_left equity hCap
  have h2 : equity * (deposit * shares / equity) ≤ deposit * shares := by
    rw [Nat.mul_comm equity]
    exact Nat.div_mul_le_self (deposit * shares) equity
  have h3 : equity * minted ≤ deposit * shares := Nat.le_trans h1 h2
  rw [Nat.mul_add, Nat.add_mul]
  omega

/-! ### 2. `S.slots` Geometry & `commitTx` Vault Readback -/

theorem slot_isDup_false {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false := by
  exact S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)

theorem slotPtr_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    let sp := S.slots.slotPtr j
    let spec := (txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)
    ACC_MEM_LO.toNat ≤ sp.toNat ∧
    sp.toNat + spec.stride.toNat < 2 ^ 64 ∧
    sp.toNat + ABI.accDataOffset.toNat + MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64 ∧
    88 + spec.dataLen.toNat + ABI.maxPermittedDataIncrease.toNat + 8 ≤ spec.stride.toNat := by
  have hv := S.slots.hB.valid_input pid
  have hLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hNd := slot_isDup_false S hj
  have hPtr := hv.accPtr_toNat (k := j) (by omega)
  have hTot := accOffsetNat_add_stride_le_total (accs := txAccSpecs c ms sg) (k := j) (hLen ▸ hj)
  have hStrideGe := nonDup_stride_ge hv (hLen ▸ hj) hNd
  have hNoWrap := hv.noWrap
  have hAccLo := hv.aboveAccLo
  have hTotBd : totalAccsBytes (txAccSpecs c ms sg) < 2 ^ 40 := by
    have hGo : ∀ (l : List SerializedAccSpec),
        (∀ sp ∈ l, sp.dataLen.toNat ≤ MAX_PERMITTED_DATA_LENGTH) →
        totalAccsBytes l ≤ l.length * (MAX_PERMITTED_DATA_LENGTH + 11000) := by
      intro l
      induction l with
      | nil =>
        intro _
        simp [totalAccsBytes, accOffsetNat]
      | cons hd tl ih =>
        intro hAll
        have hHdLe : hd.stride.toNat ≤ MAX_PERMITTED_DATA_LENGTH + 11000 := by
          have hDL := hAll hd List.mem_cons_self
          unfold SerializedAccSpec.stride
          split
          · decide
          · have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
            have hM : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
            have hB := accStride_bounds hd.dataLen (by omega)
            have hP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            omega
        have hTl := ih (fun sp hsp => hAll sp (List.mem_cons_of_mem hd hsp))
        have hStep : totalAccsBytes (hd :: tl) = hd.stride.toNat + totalAccsBytes tl := rfl
        rw [hStep, List.length_cons, Nat.succ_mul]
        omega
    have hAll : ∀ sp ∈ txAccSpecs c ms sg, sp.dataLen.toNat ≤ MAX_PERMITTED_DATA_LENGTH := by
      have hAux : ∀ (l : List TxAccMeta) (sRev : List Pubkey),
          (∀ m ∈ l, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
          ∀ sp ∈ txAccSpecsAux c ms sg sRev l, sp.dataLen.toNat ≤ MAX_PERMITTED_DATA_LENGTH := by
        intro l
        induction l with
        | nil =>
          intro _ _ _ h
          cases h
        | cons m rest ih =>
          intro sRev hSz sp hsp
          unfold txAccSpecsAux at hsp
          rcases List.mem_cons.mp hsp with rfl | hTl
          · dsimp only
            cases findKeyIdx m.key sRev.reverse with
            | some _ => exact Nat.zero_le _
            | none =>
              have hM := hSz m List.mem_cons_self
              have hLt : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
                have : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
                omega
              simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hLt] using hM
          · exact ih (m.key :: sRev) (fun m' hm' => hSz m' (List.mem_cons_of_mem m hm')) sp hTl
      exact hAux ms [] S.sizes
    have h1 := hGo (txAccSpecs c ms sg) hAll
    rw [txAccSpecs_length] at h1
    have hCnt : ms.length ≤ MAX_TX_ACCOUNTS := S.count
    have hMul : ms.length * (MAX_PERMITTED_DATA_LENGTH + 11000) ≤
        MAX_TX_ACCOUNTS * (MAX_PERMITTED_DATA_LENGTH + 11000) :=
      Nat.mul_le_mul_right _ hCnt
    have hConst : MAX_TX_ACCOUNTS * (MAX_PERMITTED_DATA_LENGTH + 11000) < 2 ^ 40 := by
      unfold MAX_TX_ACCOUNTS MAX_PERMITTED_DATA_LENGTH
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 hMul) hConst
  have hSpEq : (S.slots.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) j := hPtr
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hDataOffVal : ABI.accDataOffset.toNat = 88 := rfl
  have hMaxAccVal : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  refine ⟨?_, ?_, ?_, hStrideGe⟩
  · omega
  · omega
  · rw [hSpEq]
    omega

theorem commit_slot0_totalShares {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (hPos : 0 < ms.length) {post : SvmState}
    (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post)
    (hWr0 : (ms[0]'hPos).isWritable = true)
    (hLamNz : (c.acctOrEmpty (ms[0]'hPos).key).lamports ≠ 0)
    (hLamEq : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      (c.acctOrEmpty (ms[0]'hPos).key).lamports)
    (hLenEq : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size)
    {val : UInt64}
    (hTotEq : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) = val) :
    (readVault ((runVaultWith c pid ms sg ix cpiH).acctOrEmpty (ms[0]'hPos).key).data).totalShares =
      val := by
  have hExec : runVaultWith c pid ms sg ix cpiH = commitTx c ms sg post :=
    ChainLiveness.executeChainTxn_of_ok c pid
      (fun ptr s => Percolator.PercolatorVault.dispatch ptr { s with cpiHandler := cpiH })
      ms sg ix hOk
  have hMetaWr : metaIsWritable ms (ms[0]'hPos).key = true := by
    unfold metaIsWritable
    rw [List.any_eq_true]
    exact ⟨ms[0]'hPos, List.getElem_mem hPos, by simp [hWr0]⟩
  have hNd0 := slot_isDup_false S hPos
  have hPostLam : (readChainAcctFromSlot post (ms[0]'hPos).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (c.acctOrEmpty (ms[0]'hPos).key).executable).lamports ≠ 0 := by
    change post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) ≠ 0
    rw [hLamEq]
    exact hLamNz
  have hLive := commitTx_slot_live c ms sg post hMetaWr hPos rfl hNd0 hPostLam
  rw [hExec, Chain.acctOrEmpty, hLive]
  dsimp only [readVault, byteArrayReadU64]
  have hByte : ∀ k : Nat, k < 8 →
      byteArrayRead (readChainAcctFromSlot post (ms[0]'hPos).key
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
        (c.acctOrEmpty (ms[0]'hPos).key).executable).data (PvOff.totalShares.toNat + k) =
      post.mem (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares + UInt64.ofNat k) := by
    intro k hk
    have hIn : PvOff.totalShares.toNat + k <
        (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat := by
      change PvOff.totalShares.toNat + k < (post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat
      rw [hLenEq]
      have : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
      omega
    rw [readChainAcctFromSlot_byte post _ _ _ _ hIn]
    congr 1
    change AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (PvOff.totalShares.toNat + k) =
      AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares + UInt64.ofNat k
    rw [UInt64.ofNat_add, u64_add_assoc]
    rfl
  rw [← hTotEq]
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU32
  have h0 := hByte 0 (by decide)
  have h1 := hByte 1 (by decide)
  have h2 := hByte 2 (by decide)
  have h3 := hByte 3 (by decide)
  have h4 := hByte 4 (by decide)
  have h5 := hByte 5 (by decide)
  have h6 := hByte 6 (by decide)
  have h7 := hByte 7 (by decide)
  have h0' : (UInt64.ofNat 0 : UInt64) = 0 := rfl
  have h1' : (UInt64.ofNat 1 : UInt64) = 1 := rfl
  have h2' : (UInt64.ofNat 2 : UInt64) = 2 := rfl
  have h3' : (UInt64.ofNat 3 : UInt64) = 3 := rfl
  have h4' : (UInt64.ofNat 4 : UInt64) = 4 := rfl
  have h5' : (UInt64.ofNat 5 : UInt64) = 5 := rfl
  have h6' : (UInt64.ofNat 6 : UInt64) = 6 := rfl
  have h7' : (UInt64.ofNat 7 : UInt64) = 7 := rfl
  rw [Nat.add_zero, h0', u64_add_0] at h0
  rw [h1'] at h1
  rw [h2'] at h2
  rw [h3'] at h3
  rw [h4'] at h4
  rw [h5'] at h5
  rw [h6'] at h6
  rw [h7'] at h7
  simp only [Nat.add_assoc, u64_add_assoc, UInt64.reduceAdd]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [u64_add_assoc]

/-! ### 3. Universal `sysInvokeSignedC` Preservation Helpers (Stack ixData, KeyPtr, Slot 0) -/

private theorem callerSlotPrivileges_isSome_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {p : UInt64} (hGe : ACC_MEM_LO.toNat ≤ p.toNat)
    (hSome : (S.slots.sPre.callerSlotPrivileges p).isSome = true) :
    ∃ (j : Nat) (_hj : j < ms.length), p = S.slots.slotPtr j + ABI.accLamportsOffset := by
  have hNe0 : p ≠ 0 := by
    intro h0
    subst h0
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hZ : (0 : UInt64).toNat = 0 := rfl
    omega
  change (pinCpiCallerSlots (fun p =>
    let specs := txAccSpecs c ms sg
    let idxs := List.range specs.length
    (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
      match specs[i]? with
      | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
      | none => none) p).isSome = true at hSome
  unfold pinCpiCallerSlots at hSome
  simp only [beq_eq_false_iff_ne.mpr hNe0, Bool.false_eq_true, ↓reduceIte] at hSome
  cases hFind : (List.range (txAccSpecs c ms sg).length).find?
      (fun i => p == accPtr ACC_MEM_LO (txAccSpecs c ms sg) i + ABI.accLamportsOffset) with
  | none =>
    rw [hFind] at hSome
    simp at hSome
  | some j =>
    have hMem := List.mem_of_find?_eq_some hFind
    have hPred := List.find?_some hFind
    rw [List.mem_range, txAccSpecs_length] at hMem
    exact ⟨j, hMem, beq_iff_eq.mp hPred⟩

private theorem decodeCpiInfos_mem_infoPtr (mem : UInt64 → UInt8) :
    ∀ (n : Nat) (base : UInt64) {info : CpiAccountInfo},
      info ∈ decodeCpiInfos mem base n →
      ∃ k : Nat, k < n ∧ info.infoPtr = base + UInt64.ofNat (56 * k)
  | 0, _, _, h => by cases h
  | n + 1, base, info, h => by
    unfold decodeCpiInfos at h
    rcases List.mem_cons.mp h with rfl | hTl
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · obtain ⟨k, hk, hEq⟩ := decodeCpiInfos_mem_infoPtr mem n (base + 56) hTl
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      rw [hEq, u64_add_assoc]
      congr 1
      change (56 : UInt64) + UInt64.ofNat (56 * k) = UInt64.ofNat (56 * (k + 1))
      rw [show 56 * (k + 1) = 56 + 56 * k by omega, UInt64.ofNat_add]
      rfl

private theorem sysInvoke_valid_infos {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s t : SvmState} (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    cpiAccountInfosValid s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) = true := by
  unfold sysInvokeSignedC at hRun
  split at hRun
  · cases hRun
  · dsimp only at hRun
    split at hRun
    · cases hRun
    · rename_i hV
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hV
      exact hV.2

private theorem active_info_slot_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {buf infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hBuf : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat)
    (hLen : infosLen.toNat ≤ 15)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hRun : sysInvokeSignedC buf (buf + 280) infosLen seedsPtr seedsLen s = .ok 0 t)
    {info : CpiAccountInfo}
    (hAct : info ∈ cpiActiveInfos s.mem
      (decodeCpiInvocation s.mem buf (buf + 280) infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens)) :
    ∃ (j : Nat) (_hj : j < ms.length) (k : Nat),
      k < infosLen.toNat ∧
      info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset ∧
      info.lamportsPtr.toNat = (S.slots.slotPtr j).toNat + 72 ∧
      info.ownerPtr.toNat = (S.slots.slotPtr j).toNat + 40 ∧
      (info.lamportsPtr + 8).toNat = (S.slots.slotPtr j).toNat + 80 ∧
      info.dataPtr.toNat = (S.slots.slotPtr j).toNat + 88 ∧
      (info.infoPtr + 16).toNat = buf.toNat + 280 + 56 * k + 16 := by
  have hValid := sysInvoke_valid_infos hRun
  have hPin : cpiAccountInfoPinned info = true := by
    unfold cpiAccountInfosValid at hValid
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hValid
    exact hValid.1 info hAct
  have hSlotSome : (s.callerSlotPrivileges info.lamportsPtr).isSome = true := by
    unfold cpiAccountInfosValid at hValid
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hValid
    have h0 := hValid.2 info hAct
    have hPin0 : (s.callerSlotPrivileges 0).isSome = true := by
      rw [hPriv]
      rfl
    simpa [decodeCpiInvocation, hPin0] using h0
  have hLamGe : ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat := by
    unfold cpiAccountInfoPinned at hPin
    simp only [Bool.and_eq_true, ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hPin
    exact hPin.1.1.1
  have hOwnEq : info.ownerPtr = info.lamportsPtr - 32 := by
    unfold cpiAccountInfoPinned at hPin
    simp only [Bool.and_eq_true, beq_iff_eq] at hPin
    exact hPin.1.2
  have hDatEq : info.dataPtr = info.lamportsPtr + 16 := by
    unfold cpiAccountInfoPinned at hPin
    simp only [Bool.and_eq_true, beq_iff_eq] at hPin
    exact hPin.2
  obtain ⟨j, hj, hLamSlot⟩ := callerSlotPrivileges_isSome_slot S hLamGe (hPriv ▸ hSlotSome)
  have hBnd := slotPtr_bounds S hj
  have hMem : info ∈ (decodeCpiInvocation s.mem buf (buf + 280) infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens).infos := cpiActiveInfos_mem hAct
  obtain ⟨k, hk, hInfoPtr⟩ := decodeCpiInfos_mem_infoPtr s.mem infosLen.toNat (buf + 280) hMem
  have hStackHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hBndD := hBnd
  dsimp only at hBndD
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInfoPtrNat : (info.infoPtr + 16).toNat = buf.toNat + 280 + 56 * k + 16 := by
    have h280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by
      change buf.toNat + 280 < 2 ^ 64
      omega)
    have h56k : (UInt64.ofNat (56 * k)).toNat = 56 * k := by
      change (56 * k) % 2 ^ 64 = 56 * k
      exact Nat.mod_eq_of_lt (by omega)
    have hIP : info.infoPtr.toNat = buf.toNat + 280 + 56 * k := by
      rw [hInfoPtr, u64_add_toNat_noWrap (by omega), h280, h56k]
    rw [u64_add_toNat_noWrap (by
      change info.infoPtr.toNat + 16 < 2 ^ 64
      omega), hIP]
    rfl
  have hLamNat : info.lamportsPtr.toNat = (S.slots.slotPtr j).toNat + 72 := by
    rw [hLamSlot, u64_add_toNat_noWrap]
    · rfl
    · have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega
  have hOwnNat : info.ownerPtr.toNat = (S.slots.slotPtr j).toNat + 40 := by
    rw [hOwnEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 32 ≤ info.lamportsPtr.toNat
      omega))]
    change info.lamportsPtr.toNat - 32 = _
    omega
  have hLam8Nat : (info.lamportsPtr + 8).toNat = (S.slots.slotPtr j).toNat + 80 := by
    rw [u64_add_toNat_noWrap]
    · change info.lamportsPtr.toNat + 8 = _
      omega
    · change info.lamportsPtr.toNat + 8 < 2 ^ 64
      omega
  have hDatNat : info.dataPtr.toNat = (S.slots.slotPtr j).toNat + 88 := by
    rw [hDatEq, u64_add_toNat_noWrap]
    · change info.lamportsPtr.toNat + 16 = _
      omega
    · change info.lamportsPtr.toNat + 16 < 2 ^ 64
      omega
  exact ⟨j, hj, k, hk, hLamSlot, hLamNat, hOwnNat, hLam8Nat, hDatNat, hInfoPtrNat⟩

private theorem cpiAccountWritable_false_of_disjoint
    (origMem propMem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo)
    (a : UInt64) (mode : CpiWritebackMode)
    (h1 : ¬ (a - info.lamportsPtr < 8))
    (h2 : ¬ (a - info.ownerPtr < 32))
    (h3 : ¬ (a - (info.infoPtr + 16) < 8))
    (h4 : ¬ (a - (info.lamportsPtr + 8) < 8))
    (h5 : ∀ m : UInt64,
      (m = 0 ∨ m = cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))) →
      ¬ (a - info.dataPtr < m)) :
    cpiAccountWritable origMem propMem inv info a mode = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  by_cases hAl : (!cpiMetaAllowsWrite origMem inv info) = true
  · simp [hAl]
  · have hAlF : (!cpiMetaAllowsWrite origMem inv info) = false := Bool.eq_false_iff.mpr hAl
    simp only [hAlF, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
    have hm : ¬ (a - info.dataPtr <
        if (mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr) = true then
          cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16)) else 0) := by
      split
      · exact h5 _ (Or.inr rfl)
      · exact h5 _ (Or.inl rfl)
    simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, decide_eq_false h4,
      decide_eq_false hm, Bool.and_false, Bool.or_false]

private theorem cpiWritebackDataLen_le_max (origLen newLen : UInt64) :
    (cpiWritebackDataLen origLen newLen).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  unfold cpiWritebackDataLen
  split
  · rename_i hLe
    exact UInt64.le_iff_toNat_le.mp hLe
  · exact Nat.le_refl _

private theorem cpiWritebackDataLen_le_realloc (origLen newLen : UInt64)
    (hNoWrap : origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen origLen newLen).toNat ≤
      origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have hLe := cpiWritebackDataLen_le (origLen := origLen) (newLen := newLen)
    (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hNoWrap]
      omega))
  have hN := UInt64.le_iff_toNat_le.mp hLe
  rwa [u64_add_toNat_noWrap hNoWrap] at hN

theorem sysInvoke_preserves_ixData {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {buf infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hBuf : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat)
    (hLen : infosLen.toNat ≤ 15)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hRun : sysInvokeSignedC buf (buf + 280) infosLen seedsPtr seedsLen s = .ok 0 t) :
    ∀ a : UInt64, buf.toNat + 1120 ≤ a.toNat → a.toNat < buf.toNat + 1129 →
      t.mem a = s.mem a := by
  have hNW := (sysInvokeSignedC_preserves_non_writable buf (buf + 280) infosLen seedsPtr seedsLen
    s t 0 hRun).2
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  intro a haLo haHi
  apply hNW a
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hAct
  obtain ⟨j, hj, k, hk, _, hLamNat, hOwnNat, hLam8Nat, hDatNat, hInfoPtrNat⟩ :=
    active_info_slot_facts S hBuf hLen hPriv hRun hAct
  have hBnd := slotPtr_bounds S hj
  dsimp only at hBnd
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  apply Bool.eq_false_iff.mp
  refine cpiAccountWritable_false_of_disjoint _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · intro m hm
    have hML : m.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      rcases hm with rfl | rfl
      · exact Nat.zero_le _
      · exact cpiWritebackDataLen_le_max _ _
    rw [u64_sub_lt_iff_bounds (by omega)]
    omega

theorem sysInvoke_preserves_keyPtr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {buf infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hBuf : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat)
    (hLen : infosLen.toNat ≤ 15)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hDataLens : ∀ info ∈ decodeCpiInfos s.mem (buf + 280) infosLen.toNat,
      ∀ (j : Nat) (hj : j < ms.length),
        info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset →
        info.dataLen = ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).dataLen)
    (hRun : sysInvokeSignedC buf (buf + 280) infosLen seedsPtr seedsLen s = .ok 0 t)
    {pIdx : Nat} (hpIdx : pIdx < ms.length) :
    ∀ a : UInt64,
      (S.slots.slotPtr pIdx).toNat + 8 ≤ a.toNat → a.toNat < (S.slots.slotPtr pIdx).toNat + 40 →
      t.mem a = s.mem a := by
  have hNW := (sysInvokeSignedC_preserves_non_writable buf (buf + 280) infosLen seedsPtr seedsLen
    s t 0 hRun).2
  have hv := S.slots.hB.valid_input pid
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hBndP := slotPtr_bounds S hpIdx
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  intro a haLo haHi
  apply hNW a
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hAct
  obtain ⟨j, hj, k, hk, hLamSlot, hLamNat, hOwnNat, hLam8Nat, hDatNat, hInfoPtrNat⟩ :=
    active_info_slot_facts S hBuf hLen hPriv hRun hAct
  have hBndJ := slotPtr_bounds S hj
  dsimp only at hBndP hBndJ
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hReEq : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  have hDL := hDataLens info (cpiActiveInfos_mem hAct) j hj hLamSlot
  have hDisjOrEq : j = pIdx ∨
      (S.slots.slotPtr j).toNat + ((txAccSpecs c ms sg)[j]'(hLenS ▸ hj)).stride.toNat ≤
        (S.slots.slotPtr pIdx).toNat ∨
      (S.slots.slotPtr pIdx).toNat + ((txAccSpecs c ms sg)[pIdx]'(hLenS ▸ hpIdx)).stride.toNat ≤
        (S.slots.slotPtr j).toNat := by
    by_cases hEq : j = pIdx
    · exact Or.inl hEq
    · have hD := hv.slots_disjoint (hLenS ▸ hj) (hLenS ▸ hpIdx) hEq
      unfold spansDisjoint at hD
      exact Or.inr hD
  apply Bool.eq_false_iff.mp
  refine cpiAccountWritable_false_of_disjoint _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [u64_sub_lt_iff_bounds (by omega)]
    rcases hDisjOrEq with rfl | hLt | hGt
    all_goals omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    rcases hDisjOrEq with rfl | hLt | hGt
    all_goals omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    rcases hDisjOrEq with rfl | hLt | hGt
    all_goals omega
  · intro m hm
    have hML : m.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        m.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
      rcases hm with rfl | rfl
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨cpiWritebackDataLen_le_max _ _,
          cpiWritebackDataLen_le_realloc _ _ (by
            rw [hDL]
            omega)⟩
    rw [u64_sub_lt_iff_bounds (by omega)]
    rcases hDisjOrEq with rfl | hLt | hGt
    · omega
    · rw [hDL] at hML
      omega
    · omega

theorem sysInvoke_preserves_slot0 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {buf infosLen seedsPtr seedsLen : UInt64} {s t : SvmState}
    (hBuf : 1208 ≤ buf.toNat ∧ buf.toNat + 1208 ≤ STACK_MEM_HI.toNat)
    (hLen : infosLen.toNat ≤ 15)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hNoSlot0 : ∀ info ∈ decodeCpiInfos s.mem (buf + 280) infosLen.toNat,
      info.lamportsPtr ≠ S.slots.slotPtr 0 + ABI.accLamportsOffset)
    (hRun : sysInvokeSignedC buf (buf + 280) infosLen seedsPtr seedsLen s = .ok 0 t)
    (hPos : 0 < ms.length) :
    ∀ a : UInt64,
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ hPos)).stride.toNat →
      t.mem a = s.mem a := by
  have hNW := (sysInvokeSignedC_preserves_non_writable buf (buf + 280) infosLen seedsPtr seedsLen
    s t 0 hRun).2
  have hv := S.slots.hB.valid_input pid
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hBnd0 := slotPtr_bounds S hPos
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  intro a haLo haHi
  apply hNW a
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hAct
  obtain ⟨j, hj, k, hk, hLamSlot, hLamNat, hOwnNat, hLam8Nat, hDatNat, hInfoPtrNat⟩ :=
    active_info_slot_facts S hBuf hLen hPriv hRun hAct
  have hNe0 : j ≠ 0 := by
    intro h0
    subst h0
    exact hNoSlot0 info (cpiActiveInfos_mem hAct) hLamSlot
  have hBndJ := slotPtr_bounds S hj
  dsimp only at hBnd0 hBndJ
  have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hSlotGe : (S.slots.slotPtr 0).toNat +
      ((txAccSpecs c ms sg)[0]'(hLenS ▸ hPos)).stride.toNat ≤ (S.slots.slotPtr j).toNat := by
    have hP0 : (S.slots.slotPtr 0).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) 0 :=
      hv.accPtr_toNat (k := 0) (by omega)
    have hPj : (S.slots.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) j :=
      hv.accPtr_toNat (k := j) (by omega)
    have hSucc : accOffsetNat (txAccSpecs c ms sg) 1 =
        accOffsetNat (txAccSpecs c ms sg) 0 + ((txAccSpecs c ms sg)[0]'(hLenS ▸ hPos)).stride.toNat :=
      accOffsetNat_succ (accs := txAccSpecs c ms sg) (k := 0) (hLenS ▸ hPos)
    have hMono := accOffsetNat_mono (accs := txAccSpecs c ms sg) (i := 1) (j := j) (by omega) (by omega)
    rw [hP0, hPj]
    omega
  apply Bool.eq_false_iff.mp
  refine cpiAccountWritable_false_of_disjoint _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · rw [u64_sub_lt_iff_bounds (by omega)]
    omega
  · intro m hm
    have hML : m.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      rcases hm with rfl | rfl
      · exact Nat.zero_le _
      · exact cpiWritebackDataLen_le_max _ _
    rw [u64_sub_lt_iff_bounds (by omega)]
    omega

end Percolator.Vault.Proofs.SpotCpiBase

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotCpiBase.")
