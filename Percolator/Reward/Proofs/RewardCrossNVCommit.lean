import Percolator.Reward.Proofs.RewardCrossNVCommitHelpers

/-!
# Percolator.Reward.Proofs.RewardCrossNVCommit

Lifts `cross_coreClaimRewardCpi_step` (`RewardCrossNVCore`) to the full `CoreClaimRewardCpi`
contract (`cross_coreClaimRewardCpi`) for the real 2-level linked handler
`coreLinkedCpiRuntime rewPid abiVaultPid` on `crossChain`, discharging all outside-data byte
framing, in-slot unchanged byte framing, and exact `Dex`/`Market`/`SPL` U64 deltas.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Core.Abi Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreDebitFwd (subtract)

/-- Full concrete `CoreClaimRewardCpi` contract for `coreLinkedCpiRuntime rewPid abiVaultPid`
    on `crossChain` (claiming `40_000` quote atoms from Core into RewardModule's quote vault). -/
theorem cross_coreClaimRewardCpi :
    CoreClaimRewardCpi crossChain (Percolator.Audit.coreLinkedCpiRuntime rewPid abiVaultPid)
      rewPid abiVaultPid abiDexKey abiWMktKey rewAuthKey abiWMintKey
      abiVaultKey rewQuoteVaultKey 40_000 := by
  intro mem inv i0 i1 i2 i3 i4 i5 i6 _hCaller hReent hProg hDLen hDPtr hOp hAmt
    hPriv _hInfosValid _hMetasRes hInfos ⟨views, hGeom⟩ hMetaLen hEx4 hEx5
    hW0 hW1 hW4 hW5 hS2 hMLen hM0 hM1 hM2 hM3 hM4 hM5 hM6
    hK0 hK1 hK2 hK3 hK4 hK5 hK6 hO0 hO1 hO3 hO4 hO5 hL0 hL1 hL3 hL4 hL5
    hB0 hB1 hB3 hB4 hB5 hAlloc
  have hL := cross_lookups
  have hB0' : ∀ k, k < DexOff.size.toNat → mem (i0.dataPtr + UInt64.ofNat k) = byteArrayRead crossDex0.data k := by
    intro k hk
    have h1 := hB0 k hk
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.1] at h1
    exact h1
  have hB1' : ∀ k, k < MktOff.size.toNat → mem (i1.dataPtr + UInt64.ofNat k) = byteArrayRead crossMkt0.data k := by
    intro k hk
    have h1 := hB1 k hk
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1] at h1
    exact h1
  have hB3' : ∀ k, k < 82 → mem (i3.dataPtr + UInt64.ofNat k) = byteArrayRead crossMint0.data k := by
    intro k hk
    have h1 := hB3 k hk
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.1] at h1
    exact h1
  have hB4' : ∀ k, k < 165 → mem (i4.dataPtr + UInt64.ofNat k) = byteArrayRead crossDv0.data k := by
    intro k hk
    have h1 := hB4 k hk
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.2.1] at h1
    exact h1
  have hB5' : ∀ k, k < 165 → mem (i5.dataPtr + UInt64.ofNat k) = byteArrayRead crossQv0.data k := by
    intro k hk
    have h1 := hB5 k hk
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.2.2] at h1
    exact h1
  obtain ⟨sCallee, t, hRes, hNd, hW0', hW1', hW2', hW3', hW4', hW5', hW6', hMar, hValid,
    hAmtC, hChk, hDataFr, hXferFr, hDeb, hCred, hDepth, hCommOk, hLensOk, hInc0⟩ :=
    cross_coreClaimRewardCpi_step hReent hProg hDLen hDPtr hOp hAmt hPriv hInfos hGeom hMetaLen
      hEx4 hEx5 hW0 hW1 hW4 hW5 hS2 hMLen hM0 hM1 hM2 hM3 hM4 hM5 hM6
      hK0 hK1 hK2 hK3 hK4 hK5 hK6 hO0 hO1 hO3 hO4 hO5 hL0 hL1 hL3 hL4 hL5
      hB0' hB1' hB3' hB4' hB5' hAlloc
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSpecLen : (cpiCalleeAccSpecs mem inv).length = 7 := cpiCalleeAccSpecs_length hRes
  have hResLen : ([i0, i1, i2, i3, i4, i5, i6] : List CpiAccountInfo).length = 7 := rfl
  have hFullAt (j : Nat) (hj : j < 7) : ((cpiCalleeAccSpecs mem inv)[j]'(hSpecLen ▸ hj)).isDup = false :=
    hChk.nd j hj
  have hSlotDataEq (j : Nat) (hj : j < 7) (off : Nat)
      (hoff : off < ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat) :
      sCallee.mem (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) =
        mem (([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + UInt64.ofNat off) :=
    marshalCpiCalleeState_data_byte hMar hRes (hResLen ▸ hj) (hFullAt j hj) hoff
  have hSlotDP (j : Nat) (hj : j < 7) :
      (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j).toNat + 88 := by
    have hSj := slot_bounds hValid (hSpecLen ▸ hj) (hFullAt j hj)
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hSj.1.2
      omega)
  have hSlotDisj (a b : Nat) (ha : a < 7) (hb : b < 7) (hne : a ≠ b) (y : Ptr)
      (hyA : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) a))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) a + ABI.accDataLenOffset)) y)
      (hyB : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) b))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) b + ABI.accDataLenOffset)) y) :
      False := by
    have hSa := slot_bounds hValid (hSpecLen ▸ ha) (hFullAt a ha)
    have hSb := slot_bounds hValid (hSpecLen ▸ hb) (hFullAt b hb)
    have hDa := hSlotDP a ha
    have hDb := hSlotDP b hb
    have hDisj := hValid.slots_disjoint (hSpecLen ▸ ha) (hSpecLen ▸ hb) hne
    unfold spansDisjoint at hDisj
    unfold inSpan at hyA hyB
    have hSa2 := hSa.2
    have hSb2 := hSb.2
    omega
  have hT_eq_sCallee_data (j : Nat) (hj : j < 7)
      (hLenJ : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accDataLenOffset) =
        ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen)
      (off : Nat) (hoff : off < ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat)
      (hNotM : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + Market.rewardAccruedOff) 8
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off))
      (hNotTr : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + Dex.totalRewardsOff) 8
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off))
      (hNotVb : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + Dex.vaultBalanceOff) 8
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off))
      (hNotS4 : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4) + 64) 8
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off))
      (hNotS5 : ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5) + 64) 8
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off)) :
      t.mem (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) =
        mem (([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + UInt64.ofNat off) := by
    have hSj := slot_bounds hValid (hSpecLen ▸ hj) (hFullAt j hj)
    have hDj := hSlotDP j hj
    have hYLo : STACK_MEM_HI.toNat ≤
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off).toNat := by
      have h1 := hSj.1.1
      have h2 := hSj.1.2
      rw [hLenJ] at h2
      have hY := u64_add_ofNat_toNat_noWrap
        (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)) (k := off) (by omega)
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have h1 : t.mem (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) =
        (claimStaged sCallee (cpiCalleeAccSpecs mem inv)).mem
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) :=
      hXferFr _ fun h => by
        rcases h with hSt | h4 | h5
        · omega
        · exact hNotS4 h4
        · exact hNotS5 h5
    have h2 : (claimStaged sCallee (cpiCalleeAccSpecs mem inv)).mem
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) =
        sCallee.mem (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat off) :=
      hChk.ledger _ fun h => by
        rcases h with hSt | hM | hTr | hVb
        · omega
        · exact hNotM hM
        · exact hNotTr hTr
        · exact hNotVb hVb
    exact h1.trans (h2.trans (hSlotDataEq j hj off hoff))
  have hSubOff {base off : Ptr} {w n : UInt64} (hBase : base.toNat + n.toNat < 2 ^ 64)
      (hOff : off.toNat + w.toNat ≤ n.toNat) {k : Nat} (hk : k < n.toNat)
      (hIn : inSpan (base + off) w (base + UInt64.ofNat k)) :
      off.toNat ≤ k ∧ k < off.toNat + w.toNat := by
    unfold inSpan at hIn
    have h1 := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
    have h2 := u64_add_ofNat_toNat_noWrap (a := base) (k := k) (by omega)
    omega
  have hDataByteFrame (j : Nat) (hj : j < 7)
      (hW : cpiMetaAllowsWrite mem inv ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)) = true)
      (hLenJ : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accDataLenOffset) =
        ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen)
      (n : UInt64) (hN : ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen = n)
      (x : Ptr) (hx : inSpan ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr n x)
      (hSafe : ∀ (k : Nat), k < n.toNat →
        x = ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + UInt64.ofNat k →
        ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + Market.rewardAccruedOff) 8
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat k) ∧
        ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + Dex.totalRewardsOff) 8
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat k) ∧
        ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + Dex.vaultBalanceOff) 8
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat k) ∧
        ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4) + 64) 8
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat k) ∧
        ¬ inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5) + 64) 8
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat k)) :
      commitCpiCalleeWritable mem inv t x = mem x := by
    have shJ := hGeom.shape j (hResLen ▸ hj)
    obtain ⟨-, -, -, dtNW, -⟩ := shJ.ptrs
    have aNW := shJ.accNW
    unfold inSpan at hx
    let k := x.toNat - ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr.toNat
    have hk : k < n.toNat := by omega
    have hNn : ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat = n.toNat :=
      congrArg UInt64.toNat hN
    have hxEq : x = ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    obtain ⟨hNM, hNTr, hNVb, hNS4, hNS5⟩ := hSafe k hk hxEq
    have hRB := (commitCpiCalleeWritable_slot_readback (cs' := t) hRes hNd hGeom (hResLen ▸ hj) hW).2.2.2.2
    rw [hxEq]
    exact (hRB k (hN ▸ hk)).trans (hT_eq_sCallee_data j hj hLenJ k (hN ▸ hk) hNM hNTr hNVb hNS4 hNS5)
  have hSubInSlot (j : Nat) (hj : j < 7) (off : Ptr)
      (hFit : off.toNat + 8 ≤
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accDataLenOffset)).toNat)
      (y : Ptr) (hy : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) 8 y) :
      inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accDataLenOffset)) y := by
    have hSj := slot_bounds hValid (hSpecLen ▸ hj) (hFullAt j hj)
    have hDj := hSlotDP j hj
    have h1 := u64_add_toNat_noWrap
      (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)) (b := off) (by
        have := hSj.1.2
        omega)
    unfold inSpan at hy ⊢
    omega
  have hLenAt (j : Nat) (hj : j < 7) :
      sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j + ABI.accDataLenOffset) =
        ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen := by
    have hVal := hValid.slotsValid j (hSpecLen ▸ hj)
    unfold ValidAccSlot at hVal
    rw [hFullAt j hj] at hVal
    simp only [Bool.false_eq_true, ↓reduceIte] at hVal
    have hFull' : ((cpiCalleeAccSpecsOf mem inv [i0, i1, i2, i3, i4, i5, i6])[j]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hResLen ▸ hj)).isDup = false := by
      have h1 := hFullAt j hj
      simp only [cpiCalleeAccSpecs, hRes] at h1
      exact h1
    have hSp := cpiCalleeAccSpecsOf_nonDup_eq mem inv [i0, i1, i2, i3, i4, i5, i6] (hResLen ▸ hj) hFull'
    rw [hVal.2.2.2.2.2.2.2.1]
    simp only [cpiCalleeAccSpecs, hRes]
    rw [hSp]
    rfl
  have hLen0 : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accDataLenOffset) = i0.dataLen :=
    hLenAt 0 (by decide)
  have hLen1 : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset) = i1.dataLen :=
    hLenAt 1 (by decide)
  have hLen4 : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4 + ABI.accDataLenOffset) = i4.dataLen :=
    hLenAt 4 (by decide)
  have hLen5 : sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5 + ABI.accDataLenOffset) = i5.dataLen :=
    hLenAt 5 (by decide)
  have hU64Pre (j : Nat) (hj : j < 7) (off : UInt64)
      (hoff : off.toNat + 8 ≤ ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat) :
      sCallee.readU64 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) =
        memReadU64 mem (([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + off) := by
    have shJ := hGeom.shape j (hResLen ▸ hj)
    obtain ⟨-, -, -, dtNW, -⟩ := shJ.ptrs
    have aNW := shJ.accNW
    have hEq := memReadU64_eq_of_8bytes_ptrs (m1 := sCallee.mem) (m2 := mem)
      (p1 := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off)
      (p2 := ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + off) fun k hk => by
      have h1 : dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off + UInt64.ofNat k =
          dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + UInt64.ofNat (off.toNat + k) :=
        ptr_add_ofNat_eq' (by omega)
      have h2 : ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + off + UInt64.ofNat k =
          ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataPtr + UInt64.ofNat (off.toNat + k) :=
        ptr_add_ofNat_eq' (by omega)
      rw [h1, h2]
      exact hSlotDataEq j hj (off.toNat + k) (by omega)
    exact (memReadU64_eq_readU64 sCallee _).symm.trans hEq
  have hT_readU64_eq_stg (j : Nat) (hj : j < 7) (hNe4 : j ≠ 4) (hNe5 : j ≠ 5)
      (off : UInt64) (hoff : off.toNat + 8 ≤ ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat) :
      t.readU64 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) =
        (claimStaged sCallee (cpiCalleeAccSpecs mem inv)).readU64
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) := by
    have hSj := slot_bounds hValid (hSpecLen ▸ hj) (hFullAt j hj)
    have hDj := hSlotDP j hj
    have hLenJ := hLenAt j hj
    have h1 := u64_add_toNat_noWrap
      (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)) (b := off) (by
        have := hSj.1.2
        rw [hLenJ] at this
        omega)
    refine readU64_eq_of_memEqRange (by
      have := hSj.1.2
      rw [hLenJ] at this
      omega) fun x hx => ?_
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hXLo : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpan at hx
      have := hSj.1.1
      omega
    have hInJ := hSubInSlot j hj off (by
      rw [hLenJ]
      exact hoff) x hx
    exact hXferFr x fun h => by
      rcases h with hSt' | h4 | h5
      · omega
      · exact hSlotDisj j 4 hj (by decide) hNe4 x hInJ (hSubInSlot 4 (by decide) 64 (by
          rw [hLen4, hL4]
          decide) x h4)
      · exact hSlotDisj j 5 hj (by decide) hNe5 x hInJ (hSubInSlot 5 (by decide) 64 (by
          rw [hLen5, hL5]
          decide) x h5)
  have hStg_readU64_eq_pre (j : Nat) (hj : j < 7) (hNe0 : j ≠ 0) (hNe1 : j ≠ 1)
      (off : UInt64) (hoff : off.toNat + 8 ≤ ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat) :
      (claimStaged sCallee (cpiCalleeAccSpecs mem inv)).readU64
          (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) =
        sCallee.readU64 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j) + off) := by
    have hSj := slot_bounds hValid (hSpecLen ▸ hj) (hFullAt j hj)
    have hDj := hSlotDP j hj
    have hLenJ := hLenAt j hj
    have h1 := u64_add_toNat_noWrap
      (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) j)) (b := off) (by
        have := hSj.1.2
        rw [hLenJ] at this
        omega)
    refine readU64_eq_of_memEqRange (by
      have := hSj.1.2
      rw [hLenJ] at this
      omega) fun x hx => ?_
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hXLo : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpan at hx
      have := hSj.1.1
      omega
    have hInJ := hSubInSlot j hj off (by
      rw [hLenJ]
      exact hoff) x hx
    exact hChk.ledger x fun h => by
      rcases h with hSt' | hM | hTr | hVb
      · omega
      · exact hSlotDisj j 1 hj (by decide) hNe1 x hInJ (hSubInSlot 1 (by decide) Market.rewardAccruedOff (by
          rw [hLen1, hL1]
          decide) x hM)
      · exact hSlotDisj j 0 hj (by decide) hNe0 x hInJ (hSubInSlot 0 (by decide) Dex.totalRewardsOff (by
          rw [hLen0, hL0]
          decide) x hTr)
      · exact hSlotDisj j 0 hj (by decide) hNe0 x hInJ (hSubInSlot 0 (by decide) Dex.vaultBalanceOff (by
          rw [hLen0, hL0]
          decide) x hVb)
  obtain ⟨hStgVb, hStgTr, hStgMkt⟩ := hChk.staged_deltas
  rw [hAmtC] at hStgVb hStgTr hStgMkt
  have hS0Bounds := slot_bounds hValid (hSpecLen ▸ (by decide : 0 < 7)) (hFullAt 0 (by decide))
  have hS1Bounds := slot_bounds hValid (hSpecLen ▸ (by decide : 1 < 7)) (hFullAt 1 (by decide))
  have hD0P := hSlotDP 0 (by decide)
  have hD1P := hSlotDP 1 (by decide)
  have hDexSzEq : Dex.size.toNat = DexOff.size.toNat := rfl
  have hMktSzEq : Market.size.toNat = MktOff.size.toNat := rfl
  have hDexVbEq : Dex.vaultBalanceOff.toNat = DexOff.vaultBalance.toNat := rfl
  have hDexTrEq : Dex.totalRewardsOff.toNat = DexOff.totalRewards.toNat := rfl
  have hMktRewEq : Market.rewardAccruedOff.toNat = MktOff.rewardAccrued.toNat := rfl
  refine ⟨commitCpiCalleeWritable mem inv t, hDepth, hCommOk, hLensOk, hInc0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hO0x hO1x hO4x hO5x
    by_cases hAny : ∃ (j : Nat) (hj : j < 7),
        (x.toNat < (views[j]'(hGeom.lenEq ▸ hResLen ▸ hj)).toNat + 88 +
            ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).dataLen.toNat ∧
          (views[j]'(hGeom.lenEq ▸ hResLen ▸ hj)).toNat ≤ x.toNat) ∨
        (([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).infoPtr.toNat + 16 ≤ x.toNat ∧
          x.toNat < ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj)).infoPtr.toNat + 24)
    · obtain ⟨j, hj, hIn⟩ := hAny
      have hMemI := hMetaLen ([i0, i1, i2, i3, i4, i5, i6][j]'(hResLen ▸ hj))
        (hInfos.symm ▸ List.getElem_mem (hResLen ▸ hj))
      rcases j with _ | _ | _ | _ | _ | _ | _ | k
      · refine commitCpiCalleeWritable_wr_header_unchanged hRes hNd hGeom hValid hDataFr
          (i := 0) (hResLen ▸ (by decide)) hW0' hMemI.1 hMemI.2.1 x ?_
        rcases hIn with ⟨hHi, hLo⟩ | hInf
        · left
          refine ⟨?_, hLo⟩
          have sh0 := hGeom.shape 0 (hResLen ▸ (by decide))
          obtain ⟨-, -, -, dtNW, -⟩ := sh0.ptrs
          change i0.dataPtr.toNat = (views[0]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
          change x.toNat < (views[0]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i0.dataLen.toNat at hHi
          exact Classical.byContradiction fun hGe => hO0x (by
            unfold inSpan
            have hL0' : i0.dataLen.toNat = DexOff.size.toNat := congrArg UInt64.toNat hL0
            omega)
        · exact Or.inr hInf
      · refine commitCpiCalleeWritable_wr_header_unchanged hRes hNd hGeom hValid hDataFr
          (i := 1) (hResLen ▸ (by decide)) hW1' hMemI.1 hMemI.2.1 x ?_
        rcases hIn with ⟨hHi, hLo⟩ | hInf
        · left
          refine ⟨?_, hLo⟩
          have sh1 := hGeom.shape 1 (hResLen ▸ (by decide))
          obtain ⟨-, -, -, dtNW, -⟩ := sh1.ptrs
          change i1.dataPtr.toNat = (views[1]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
          change x.toNat < (views[1]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i1.dataLen.toNat at hHi
          exact Classical.byContradiction fun hGe => hO1x (by
            unfold inSpan
            have hL1' : i1.dataLen.toNat = MktOff.size.toNat := congrArg UInt64.toNat hL1
            omega)
        · exact Or.inr hInf
      · exact commitCpiCalleeWritable_ro_self hRes hNd hGeom (i := 2) (hResLen ▸ (by decide)) hW2' x hIn
      · exact commitCpiCalleeWritable_ro_self hRes hNd hGeom (i := 3) (hResLen ▸ (by decide)) hW3' x hIn
      · refine commitCpiCalleeWritable_wr_header_unchanged hRes hNd hGeom hValid hDataFr
          (i := 4) (hResLen ▸ (by decide)) hW4' hMemI.1 hMemI.2.1 x ?_
        rcases hIn with ⟨hHi, hLo⟩ | hInf
        · left
          refine ⟨?_, hLo⟩
          have sh4 := hGeom.shape 4 (hResLen ▸ (by decide))
          obtain ⟨-, -, -, dtNW, -⟩ := sh4.ptrs
          change i4.dataPtr.toNat = (views[4]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
          change x.toNat < (views[4]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i4.dataLen.toNat at hHi
          exact Classical.byContradiction fun hGe => hO4x (by
            unfold inSpan
            have hL4' : i4.dataLen.toNat = (165 : UInt64).toNat := congrArg UInt64.toNat hL4
            omega)
        · exact Or.inr hInf
      · refine commitCpiCalleeWritable_wr_header_unchanged hRes hNd hGeom hValid hDataFr
          (i := 5) (hResLen ▸ (by decide)) hW5' hMemI.1 hMemI.2.1 x ?_
        rcases hIn with ⟨hHi, hLo⟩ | hInf
        · left
          refine ⟨?_, hLo⟩
          have sh5 := hGeom.shape 5 (hResLen ▸ (by decide))
          obtain ⟨-, -, -, dtNW, -⟩ := sh5.ptrs
          change i5.dataPtr.toNat = (views[5]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
          change x.toNat < (views[5]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i5.dataLen.toNat at hHi
          exact Classical.byContradiction fun hGe => hO5x (by
            unfold inSpan
            have hL5' : i5.dataLen.toNat = (165 : UInt64).toNat := congrArg UInt64.toNat hL5
            omega)
        · exact Or.inr hInf
      · exact commitCpiCalleeWritable_ro_self hRes hNd hGeom (i := 6) (hResLen ▸ (by decide)) hW6' x hIn
      · omega
    · refine commitCpiCalleeWritable_outside_views hRes hNd hGeom fun j hj => ?_
      have hj7 : j < 7 := hResLen ▸ hj
      have hNot : ¬ ((x.toNat < (views[j]'(hGeom.lenEq ▸ hj)).toNat + 88 +
          ([i0, i1, i2, i3, i4, i5, i6][j]'hj).dataLen.toNat ∧
          (views[j]'(hGeom.lenEq ▸ hj)).toNat ≤ x.toNat) ∨
        (([i0, i1, i2, i3, i4, i5, i6][j]'hj).infoPtr.toNat + 16 ≤ x.toNat ∧
          x.toNat < ([i0, i1, i2, i3, i4, i5, i6][j]'hj).infoPtr.toNat + 24)) :=
        fun h => hAny ⟨j, hj7, h⟩
      omega
  · intro x hx hNVb hNTr
    refine hDataByteFrame 0 (by decide) hW0' hLen0 DexOff.size hL0 x hx fun k hk hxEq => ?_
    change x = i0.dataPtr + UInt64.ofNat k at hxEq
    have hIn0 : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + ABI.accDataLenOffset))
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat k) := by
      unfold inSpan
      rw [hChk.dexSize]
      have h1 := u64_add_ofNat_toNat_noWrap
        (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) (k := k) (by
          have := hS0Bounds.1.2
          rw [hChk.dexSize] at this
          omega)
      omega
    have sh0 := hGeom.shape 0 (hResLen ▸ (by decide))
    obtain ⟨-, -, -, dtNW, -⟩ := sh0.ptrs
    have aNW := sh0.accNW
    change i0.dataPtr.toNat = (views[0]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
    change (views[0]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i0.dataLen.toNat < 2 ^ 64 at aNW
    have hL0' : i0.dataLen.toNat = DexOff.size.toNat := congrArg UInt64.toNat hL0
    have hTrFit : DexOff.totalRewards.toNat + 8 ≤ DexOff.size.toNat := by decide
    have hVbFit : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
    refine ⟨fun h => hSlotDisj 0 1 (by decide) (by decide) (by decide) _ hIn0
        (hSubInSlot 1 (by decide) Market.rewardAccruedOff (by
          rw [hLen1, hL1]
          decide) _ h),
      fun h => by
        have hRange := hSubOff (by
          have := hS0Bounds.1.2
          rw [hChk.dexSize] at this
          omega) (by decide : Dex.totalRewardsOff.toNat + 8 ≤ DexOff.size.toNat) hk h
        apply hNTr
        rw [hxEq]
        unfold inSpan
        have h1 := u64_add_toNat_noWrap (a := i0.dataPtr) (b := DexOff.totalRewards) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := i0.dataPtr) (k := k) (by omega)
        omega,
      fun h => by
        have hRange := hSubOff (by
          have := hS0Bounds.1.2
          rw [hChk.dexSize] at this
          omega) (by decide : Dex.vaultBalanceOff.toNat + 8 ≤ DexOff.size.toNat) hk h
        apply hNVb
        rw [hxEq]
        unfold inSpan
        have h1 := u64_add_toNat_noWrap (a := i0.dataPtr) (b := DexOff.vaultBalance) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := i0.dataPtr) (k := k) (by omega)
        omega,
      fun h => hSlotDisj 0 4 (by decide) (by decide) (by decide) _ hIn0
        (hSubInSlot 4 (by decide) 64 (by
          rw [hLen4, hL4]
          decide) _ h),
      fun h => hSlotDisj 0 5 (by decide) (by decide) (by decide) _ hIn0
        (hSubInSlot 5 (by decide) 64 (by
          rw [hLen5, hL5]
          decide) _ h)⟩
  · have hRB := commitCpiCalleeWritable_slot_data_u64 (cs' := t) hRes hNd hGeom (i := 0)
      (hResLen ▸ (by decide)) hW0' (off := DexOff.vaultBalance) (by
        change DexOff.vaultBalance.toNat + 8 ≤ i0.dataLen.toNat
        rw [hL0]
        decide)
    exact hRB.trans ((hT_readU64_eq_stg 0 (by decide) (by decide) (by decide) DexOff.vaultBalance (by
      change DexOff.vaultBalance.toNat + 8 ≤ i0.dataLen.toNat
      rw [hL0]
      decide)).trans (hStgVb.trans (congrArg (· - 40_000) (hU64Pre 0 (by decide) DexOff.vaultBalance (by
        change DexOff.vaultBalance.toNat + 8 ≤ i0.dataLen.toNat
        rw [hL0]
        decide)))))
  · have hRB := commitCpiCalleeWritable_slot_data_u64 (cs' := t) hRes hNd hGeom (i := 0)
      (hResLen ▸ (by decide)) hW0' (off := DexOff.totalRewards) (by
        change DexOff.totalRewards.toNat + 8 ≤ i0.dataLen.toNat
        rw [hL0]
        decide)
    exact hRB.trans ((hT_readU64_eq_stg 0 (by decide) (by decide) (by decide) DexOff.totalRewards (by
      change DexOff.totalRewards.toNat + 8 ≤ i0.dataLen.toNat
      rw [hL0]
      decide)).trans (hStgTr.trans (congrArg (· - 40_000) (hU64Pre 0 (by decide) DexOff.totalRewards (by
        change DexOff.totalRewards.toNat + 8 ≤ i0.dataLen.toNat
        rw [hL0]
        decide)))))
  · intro x hx hNM
    refine hDataByteFrame 1 (by decide) hW1' hLen1 MktOff.size hL1 x hx fun k hk hxEq => ?_
    change x = i1.dataPtr + UInt64.ofNat k at hxEq
    have hIn1 : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + ABI.accDataLenOffset))
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + UInt64.ofNat k) := by
      unfold inSpan
      rw [hChk.marketSize]
      have h1 := u64_add_ofNat_toNat_noWrap
        (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)) (k := k) (by
          have := hS1Bounds.1.2
          rw [hChk.marketSize] at this
          omega)
      omega
    have sh1 := hGeom.shape 1 (hResLen ▸ (by decide))
    obtain ⟨-, -, -, dtNW, -⟩ := sh1.ptrs
    have aNW := sh1.accNW
    change i1.dataPtr.toNat = (views[1]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
    change (views[1]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i1.dataLen.toNat < 2 ^ 64 at aNW
    have hL1' : i1.dataLen.toNat = MktOff.size.toNat := congrArg UInt64.toNat hL1
    have hMkFit : MktOff.rewardAccrued.toNat + 8 ≤ MktOff.size.toNat := by decide
    refine ⟨fun h => by
        have hRange := hSubOff (by
          have := hS1Bounds.1.2
          rw [hChk.marketSize] at this
          omega) (by decide : Market.rewardAccruedOff.toNat + 8 ≤ MktOff.size.toNat) hk h
        apply hNM
        rw [hxEq]
        unfold inSpan
        have h1 := u64_add_toNat_noWrap (a := i1.dataPtr) (b := MktOff.rewardAccrued) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := i1.dataPtr) (k := k) (by omega)
        omega,
      fun h => hSlotDisj 1 0 (by decide) (by decide) (by decide) _ hIn1
        (hSubInSlot 0 (by decide) Dex.totalRewardsOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => hSlotDisj 1 0 (by decide) (by decide) (by decide) _ hIn1
        (hSubInSlot 0 (by decide) Dex.vaultBalanceOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => hSlotDisj 1 4 (by decide) (by decide) (by decide) _ hIn1
        (hSubInSlot 4 (by decide) 64 (by
          rw [hLen4, hL4]
          decide) _ h),
      fun h => hSlotDisj 1 5 (by decide) (by decide) (by decide) _ hIn1
        (hSubInSlot 5 (by decide) 64 (by
          rw [hLen5, hL5]
          decide) _ h)⟩
  · have hRB := commitCpiCalleeWritable_slot_data_u64 (cs' := t) hRes hNd hGeom (i := 1)
      (hResLen ▸ (by decide)) hW1' (off := MktOff.rewardAccrued) (by
        change MktOff.rewardAccrued.toNat + 8 ≤ i1.dataLen.toNat
        rw [hL1]
        decide)
    exact hRB.trans ((hT_readU64_eq_stg 1 (by decide) (by decide) (by decide) MktOff.rewardAccrued (by
      change MktOff.rewardAccrued.toNat + 8 ≤ i1.dataLen.toNat
      rw [hL1]
      decide)).trans (hStgMkt.trans (congrArg (· - 40_000) (hU64Pre 1 (by decide) MktOff.rewardAccrued (by
        change MktOff.rewardAccrued.toNat + 8 ≤ i1.dataLen.toNat
        rw [hL1]
        decide)))))
  · intro x hx hN64
    refine hDataByteFrame 4 (by decide) hW4' hLen4 165 hL4 x hx fun k hk hxEq => ?_
    change x = i4.dataPtr + UInt64.ofNat k at hxEq
    have hS4Bounds := slot_bounds hValid (hSpecLen ▸ (by decide : 4 < 7)) (hFullAt 4 (by decide))
    have hD4P := hSlotDP 4 (by decide)
    have hIn4 : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4 + ABI.accDataLenOffset))
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4) + UInt64.ofNat k) := by
      unfold inSpan
      rw [hLen4, hL4]
      have h1 := u64_add_ofNat_toNat_noWrap
        (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 4)) (k := k) (by
          have := hS4Bounds.1.2
          rw [hLen4, hL4] at this
          omega)
      omega
    have sh4 := hGeom.shape 4 (hResLen ▸ (by decide))
    obtain ⟨-, -, -, dtNW, -⟩ := sh4.ptrs
    have aNW := sh4.accNW
    change i4.dataPtr.toNat = (views[4]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
    change (views[4]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i4.dataLen.toNat < 2 ^ 64 at aNW
    have hL4' : i4.dataLen.toNat = (165 : UInt64).toNat := congrArg UInt64.toNat hL4
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    refine ⟨fun h => hSlotDisj 4 1 (by decide) (by decide) (by decide) _ hIn4
        (hSubInSlot 1 (by decide) Market.rewardAccruedOff (by
          rw [hLen1, hL1]
          decide) _ h),
      fun h => hSlotDisj 4 0 (by decide) (by decide) (by decide) _ hIn4
        (hSubInSlot 0 (by decide) Dex.totalRewardsOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => hSlotDisj 4 0 (by decide) (by decide) (by decide) _ hIn4
        (hSubInSlot 0 (by decide) Dex.vaultBalanceOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => by
        have hRange := hSubOff (by
          have := hS4Bounds.1.2
          rw [hLen4, hL4] at this
          omega) (by decide : (64 : UInt64).toNat + 8 ≤ (165 : UInt64).toNat) hk h
        apply hN64
        rw [hxEq]
        unfold inSpan
        have h1 := u64_add_toNat_noWrap (a := i4.dataPtr) (b := 64) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := i4.dataPtr) (k := k) (by omega)
        omega,
      fun h => hSlotDisj 4 5 (by decide) (by decide) (by decide) _ hIn4
        (hSubInSlot 5 (by decide) 64 (by
          rw [hLen5, hL5]
          decide) _ h)⟩
  · have hRB := commitCpiCalleeWritable_slot_data_u64 (cs' := t) hRes hNd hGeom (i := 4)
      (hResLen ▸ (by decide)) hW4' (off := 64) (by
        change (64 : UInt64).toNat + 8 ≤ i4.dataLen.toNat
        rw [hL4]
        decide)
    exact hRB.trans (hDeb.trans (congrArg (· - 40_000) ((hStg_readU64_eq_pre 4 (by decide)
      (by decide) (by decide) 64 (by
        change (64 : UInt64).toNat + 8 ≤ i4.dataLen.toNat
        rw [hL4]
        decide)).trans (hU64Pre 4 (by decide) 64 (by
          change (64 : UInt64).toNat + 8 ≤ i4.dataLen.toNat
          rw [hL4]
          decide)))))
  · intro x hx hN64
    refine hDataByteFrame 5 (by decide) hW5' hLen5 165 hL5 x hx fun k hk hxEq => ?_
    change x = i5.dataPtr + UInt64.ofNat k at hxEq
    have hS5Bounds := slot_bounds hValid (hSpecLen ▸ (by decide : 5 < 7)) (hFullAt 5 (by decide))
    have hD5P := hSlotDP 5 (by decide)
    have hIn5 : inSpan (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5))
        (sCallee.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5 + ABI.accDataLenOffset))
        (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5) + UInt64.ofNat k) := by
      unfold inSpan
      rw [hLen5, hL5]
      have h1 := u64_add_ofNat_toNat_noWrap
        (a := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 5)) (k := k) (by
          have := hS5Bounds.1.2
          rw [hLen5, hL5] at this
          omega)
      omega
    have sh5 := hGeom.shape 5 (hResLen ▸ (by decide))
    obtain ⟨-, -, -, dtNW, -⟩ := sh5.ptrs
    have aNW := sh5.accNW
    change i5.dataPtr.toNat = (views[5]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 at dtNW
    change (views[5]'(hGeom.lenEq ▸ hResLen ▸ (by decide))).toNat + 88 + i5.dataLen.toNat < 2 ^ 64 at aNW
    have hL5' : i5.dataLen.toNat = (165 : UInt64).toNat := congrArg UInt64.toNat hL5
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    refine ⟨fun h => hSlotDisj 5 1 (by decide) (by decide) (by decide) _ hIn5
        (hSubInSlot 1 (by decide) Market.rewardAccruedOff (by
          rw [hLen1, hL1]
          decide) _ h),
      fun h => hSlotDisj 5 0 (by decide) (by decide) (by decide) _ hIn5
        (hSubInSlot 0 (by decide) Dex.totalRewardsOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => hSlotDisj 5 0 (by decide) (by decide) (by decide) _ hIn5
        (hSubInSlot 0 (by decide) Dex.vaultBalanceOff (by
          rw [hLen0, hL0]
          decide) _ h),
      fun h => hSlotDisj 5 4 (by decide) (by decide) (by decide) _ hIn5
        (hSubInSlot 4 (by decide) 64 (by
          rw [hLen4, hL4]
          decide) _ h),
      fun h => by
        have hRange := hSubOff (by
          have := hS5Bounds.1.2
          rw [hLen5, hL5] at this
          omega) (by decide : (64 : UInt64).toNat + 8 ≤ (165 : UInt64).toNat) hk h
        apply hN64
        rw [hxEq]
        unfold inSpan
        have h1 := u64_add_toNat_noWrap (a := i5.dataPtr) (b := 64) (by omega)
        have h2 := u64_add_ofNat_toNat_noWrap (a := i5.dataPtr) (k := k) (by omega)
        omega⟩
  · have hRB := commitCpiCalleeWritable_slot_data_u64 (cs' := t) hRes hNd hGeom (i := 5)
      (hResLen ▸ (by decide)) hW5' (off := 64) (by
        change (64 : UInt64).toNat + 8 ≤ i5.dataLen.toNat
        rw [hL5]
        decide)
    exact hRB.trans (hCred.trans (congrArg (· + 40_000) ((hStg_readU64_eq_pre 5 (by decide)
      (by decide) (by decide) 64 (by
        change (64 : UInt64).toNat + 8 ≤ i5.dataLen.toNat
        rw [hL5]
        decide)).trans (hU64Pre 5 (by decide) 64 (by
          change (64 : UInt64).toNat + 8 ≤ i5.dataLen.toNat
          rw [hL5]
          decide)))))

end Percolator.Reward.Proofs
