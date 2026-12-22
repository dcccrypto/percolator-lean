import Percolator.Reward.Proofs.RewardCrossPrep

/-!
# Percolator.Reward.Proofs.RewardCrossGuards

Discharges all Agave CPI privilege, info-pinning, meta-resolution, and active-info guards
(`cpiPrivilegesValid`, `cpiAccountInfosValid`, `cpiMetasResolveOk`, `cpiActiveInfos`,
`cpiMetaAllowsWrite`) for the 7-account `RewardModule.cpiClaimReward` stack frame built by
`cpiClaimReward_build_prefix`. ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem ptr_ne_zero' {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

private theorem memEq32_of_keys {s : SvmState} {p q : Ptr} :
    memEq32 s.mem p q = decide (readPubkey s p = readPubkey s q) := by
  have h1 := memEq32_iff_readPubkey s p q
  cases h : memEq32 s.mem p q
  · symm
    exact decide_eq_false (fun he => by
      have := h1.mpr he
      rw [h] at this
      cases this)
  · symm
    exact decide_eq_true (h1.mp h)

/-- Discharged CPI guard bundle for the 7-account `cpiClaimReward` invocation. -/
theorem cpiClaimReward_guards {c : Chain} {rewPid corePid cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {dex0 mkt0 dv0 qv0 : ChainAcct} {bump : UInt8}
    {sBuf : SvmState} {buf : Ptr} {inv : CpiInvocation}
    {i0 i1 i2 i3 i4 i5 i6 : CpiAccountInfo}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hLkDex : c.accts dex = some dex0) (hLkMkt : c.accts mkt = some mkt0)
    (hLkDv : c.accts dexVault = some dv0) (hLkQv : c.accts qVault = some qv0)
    (hDexEx : dex0.executable = false) (hMktEx : mkt0.executable = false)
    (hDvEx : dv0.executable = false) (hQvEx : qv0.executable = false)
    (hPdaReady : RewPdaReady cfgKey rewAuth rewPid bump)
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat)
    (hAboveBuf : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sBuf.mem x = S.slots.sPre.mem x)
    (hBufCaller : sBuf.callerProgramId = pubkeyToBytes rewPid)
    (hBufPriv : sBuf.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hBufOrigLens : sBuf.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hInvMp : inv.metasPtr = buf + 40) (hInvMl : inv.metasLen = 7)
    (hInvSP : inv.seedsPtr = buf + 560 + 56) (hInvSL : inv.seedsLen = 1)
    (hInvCaller : inv.callerProgramId = sBuf.callerProgramId)
    (hInvPriv : inv.callerSlotPrivileges = sBuf.callerSlotPrivileges)
    (hInvCS : inv.callerSlots = decodeCpiCallerSlots sBuf.mem sBuf.callerSlotOrigDataLens)
    (hInvInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6])
    (hM0 : sBuf.readU64 (buf + 40) = keyPtr (S.slots.slotPtr 2) ∧
      sBuf.mem (buf + 40 + 8) = 1 ∧ sBuf.mem (buf + 40 + 9) = 0)
    (hM1 : sBuf.readU64 (buf + 40 + 16) = keyPtr (S.slots.slotPtr 3) ∧
      sBuf.mem (buf + 40 + 24) = 1 ∧ sBuf.mem (buf + 40 + 25) = 0)
    (hM2 : sBuf.readU64 (buf + 40 + 32) = keyPtr (S.slots.slotPtr 4) ∧
      sBuf.mem (buf + 40 + 40) = 0 ∧ sBuf.mem (buf + 40 + 41) = 1)
    (hM3 : sBuf.readU64 (buf + 40 + 48) = keyPtr (S.slots.slotPtr 5) ∧
      sBuf.mem (buf + 40 + 56) = 0 ∧ sBuf.mem (buf + 40 + 57) = 0)
    (hM4 : sBuf.readU64 (buf + 40 + 64) = keyPtr (S.slots.slotPtr 6) ∧
      sBuf.mem (buf + 40 + 72) = 1 ∧ sBuf.mem (buf + 40 + 73) = 0)
    (hM5 : sBuf.readU64 (buf + 40 + 80) = keyPtr (S.slots.slotPtr 7) ∧
      sBuf.mem (buf + 40 + 88) = 1 ∧ sBuf.mem (buf + 40 + 89) = 0)
    (hM6 : sBuf.readU64 (buf + 40 + 96) = keyPtr (S.slots.slotPtr 8) ∧
      sBuf.mem (buf + 40 + 104) = 0 ∧ sBuf.mem (buf + 40 + 105) = 0)
    (hP0 : i0.keyPtr = keyPtr (S.slots.slotPtr 2) ∧ i0.lamportsPtr = S.slots.slotPtr 2 + ABI.accLamportsOffset ∧
      i0.dataPtr = dataPtr (S.slots.slotPtr 2) ∧ i0.ownerPtr = ownerPtr (S.slots.slotPtr 2))
    (hP1 : i1.keyPtr = keyPtr (S.slots.slotPtr 3) ∧ i1.lamportsPtr = S.slots.slotPtr 3 + ABI.accLamportsOffset ∧
      i1.dataPtr = dataPtr (S.slots.slotPtr 3) ∧ i1.ownerPtr = ownerPtr (S.slots.slotPtr 3))
    (hP2 : i2.keyPtr = keyPtr (S.slots.slotPtr 4) ∧ i2.lamportsPtr = S.slots.slotPtr 4 + ABI.accLamportsOffset ∧
      i2.dataPtr = dataPtr (S.slots.slotPtr 4) ∧ i2.ownerPtr = ownerPtr (S.slots.slotPtr 4))
    (hP3 : i3.keyPtr = keyPtr (S.slots.slotPtr 5) ∧ i3.lamportsPtr = S.slots.slotPtr 5 + ABI.accLamportsOffset ∧
      i3.dataPtr = dataPtr (S.slots.slotPtr 5) ∧ i3.ownerPtr = ownerPtr (S.slots.slotPtr 5))
    (hP4 : i4.keyPtr = keyPtr (S.slots.slotPtr 6) ∧ i4.lamportsPtr = S.slots.slotPtr 6 + ABI.accLamportsOffset ∧
      i4.dataPtr = dataPtr (S.slots.slotPtr 6) ∧ i4.ownerPtr = ownerPtr (S.slots.slotPtr 6))
    (hP5 : i5.keyPtr = keyPtr (S.slots.slotPtr 7) ∧ i5.lamportsPtr = S.slots.slotPtr 7 + ABI.accLamportsOffset ∧
      i5.dataPtr = dataPtr (S.slots.slotPtr 7) ∧ i5.ownerPtr = ownerPtr (S.slots.slotPtr 7))
    (hP6 : i6.keyPtr = keyPtr (S.slots.slotPtr 8) ∧ i6.lamportsPtr = S.slots.slotPtr 8 + ABI.accLamportsOffset ∧
      i6.dataPtr = dataPtr (S.slots.slotPtr 8) ∧ i6.ownerPtr = ownerPtr (S.slots.slotPtr 8))
    (hTag : sBuf.readU32 (buf + 560) = TAG_REW_AUTH)
    (hBump : sBuf.mem (buf + 560 + 4) = bump)
    (hSe0 : sBuf.readU64 (buf + 560 + 8 + 0) = buf + 560)
    (hSe1 : sBuf.readU64 (buf + 560 + 8 + 8) = 4)
    (hSe2 : sBuf.readU64 (buf + 560 + 8 + 16) = keyPtr (S.slots.slotPtr 0))
    (hSe3 : sBuf.readU64 (buf + 560 + 8 + 24) = 32)
    (hSe4 : sBuf.readU64 (buf + 560 + 8 + 32) = buf + 560 + 4)
    (hSe5 : sBuf.readU64 (buf + 560 + 8 + 40) = 1)
    (hSg0 : sBuf.readU64 (buf + 560 + 56 + 0) = buf + 560 + 8)
    (hSg1 : sBuf.readU64 (buf + 560 + 56 + 8) = 3) :
    cpiPrivilegesValid sBuf.mem inv = true ∧
    cpiAccountInfosValid sBuf.mem inv = true ∧
    cpiMetasResolveOk sBuf.mem inv = true ∧
    (i0 ∈ cpiActiveInfos sBuf.mem inv ∧ cpiMetaAllowsWrite sBuf.mem inv i0 = true) ∧
    (i1 ∈ cpiActiveInfos sBuf.mem inv ∧ cpiMetaAllowsWrite sBuf.mem inv i1 = true) ∧
    (i4 ∈ cpiActiveInfos sBuf.mem inv ∧ cpiMetaAllowsWrite sBuf.mem inv i4 = true) ∧
    (i5 ∈ cpiActiveInfos sBuf.mem inv ∧ cpiMetaAllowsWrite sBuf.mem inv i5 = true) ∧
    cpiMetaAllowsSign sBuf.mem inv i2 = true := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufLim : buf.toNat + 632 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    exact hI.1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  have hKeyBuf (j : Nat) (hj : j < 10) :
      memReadPubkey sBuf.mem (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
    have hK := (S.facts j hj).key
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hKLo : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hEq : readPubkey sBuf (keyPtr (S.slots.slotPtr j)) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr j)) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hAboveBuf x (by omega)
    exact hEq.trans hK
  have hOff1 (a : UInt64) (aN : Nat) (hA : a.toNat = aN) (h : aN ≤ 632) :
      (buf + a).toNat = buf.toNat + aN := by
    have h1 := u64_add_toNat_noWrap (a := buf) (b := a) (by omega)
    omega
  have hOff2 (a b : UInt64) (aN bN : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN) (h : aN + bN ≤ 632) :
      (buf + a + b).toNat = buf.toNat + aN + bN := by
    have h1 := hOff1 a aN hA (by omega)
    have h2 := u64_add_toNat_noWrap (a := buf + a) (b := b) (by omega)
    omega
  have hA2 : S.slots.acct ⟨2, by simp [startEpochMetas]⟩ = dex0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDex
  have hA3 : S.slots.acct ⟨3, by simp [startEpochMetas]⟩ = mkt0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkMkt
  have hA6 : S.slots.acct ⟨6, by simp [startEpochMetas]⟩ = dv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDv
  have hA7 : S.slots.acct ⟨7, by simp [startEpochMetas]⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hSigned : cpiSignedBySeeds sBuf.mem inv.callerProgramId (keyPtr (S.slots.slotPtr 4))
      inv.seedsPtr inv.seedsLen = true := by
    have hK0 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) = cfgKey :=
      (S.facts 0 (by simp [startEpochMetas])).key
    have hK4 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) = rewAuth :=
      (S.facts 4 (by simp [startEpochMetas])).key
    have hOff : ConcreteIsOffCurvePda (accKey S.slots.sPre (S.slots.slotPtr 4)) := by
      unfold ConcreteIsOffCurvePda accKey
      rw [hK4]
      exact hPdaReady.2
    have hDer : pdaDerive (pda3SeedsBytes TAG_REW_AUTH
        (readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0))) bump)
        S.slots.sPre.callerProgramId =
        pubkeyToBytes (accKey S.slots.sPre (S.slots.slotPtr 4)) := by
      unfold accKey
      rw [hK0, hK4]
      change pdaDerive (pda3SeedsBytes TAG_REW_AUTH cfgKey bump)
        (pubkeyToBytes rewPid) = pubkeyToBytes rewAuth
      rw [hPdaReady.1]
      unfold pdaDerive pda3SeedsBytes expectedRewAuthPda
      rw [pubkeyToBytes_bytesToPubkey _ (Sha256.hash_length _)]
    have hSbufEq : buf + 528 + 32 = buf + 560 := by
      apply UInt64.toNat_inj.mp
      rw [hOff2 528 32 528 32 rfl rfl (by decide), hOff1 560 560 rfl (by decide)]
    have hSeedsEq : buf + 528 + 40 = buf + 560 + 8 := by
      apply UInt64.toNat_inj.mp
      rw [hOff2 528 40 528 40 rfl rfl (by decide), hOff2 560 8 560 8 rfl rfl (by decide)]
    have hSigEq : buf + 528 + 88 = buf + 560 + 56 := by
      apply UInt64.toNat_inj.mp
      rw [hOff2 528 88 528 88 rfl rfl (by decide), hOff2 560 56 560 56 rfl rfl (by decide)]
    have hB528 : (buf + 528).toNat = buf.toNat + 528 := hOff1 528 528 rfl (by decide)
    have hLo0 := hSlotLo 0 (by decide)
    have hHi0 := hSlotHi 0 (by decide)
    have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hLo4 := hSlotLo 4 (by decide)
    have hHi4 := hSlotHi 4 (by decide)
    have hK4N : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hCallerPre : sBuf.callerProgramId = S.slots.sPre.callerProgramId := hBufCaller
    have hCallerLen : S.slots.sPre.callerProgramId.length = 32 := rfl
    rw [hInvCaller, hInvSP, hInvSL, ← hSigEq]
    refine pda3_signedBySeeds_ok S.slots.sPre sBuf sBuf
      (keyPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 4) TAG_REW_AUTH bump (buf + 528)
      hCallerLen hCallerPre (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ _ => rfl) hAboveBuf
      (by
        rw [hSbufEq]
        exact hTag)
      (by
        rw [hSbufEq]
        exact hBump)
      (by
        rw [hSeedsEq, hSbufEq]
        exact hSe0)
      (by
        rw [hSeedsEq]
        exact hSe1)
      (by
        rw [hSeedsEq]
        exact hSe2)
      (by
        rw [hSeedsEq]
        exact hSe3)
      (by
        rw [hSeedsEq, hSbufEq]
        exact hSe4)
      (by
        rw [hSeedsEq]
        exact hSe5)
      (by
        rw [hSigEq, hSeedsEq]
        exact hSg0)
      (by
        rw [hSigEq]
        exact hSg1)
      hDer hOff
  have hEqKey (a b : Nat) (ha : a < 10) (hb : b < 10) :
      memEq32 sBuf.mem (keyPtr (S.slots.slotPtr a)) (keyPtr (S.slots.slotPtr b)) =
        decide (a = b) := by
    rw [memEq32_of_keys (s := sBuf)]
    change decide (memReadPubkey sBuf.mem (keyPtr (S.slots.slotPtr a)) =
      memReadPubkey sBuf.mem (keyPtr (S.slots.slotPtr b))) = decide (a = b)
    rw [hKeyBuf a ha, hKeyBuf b hb]
    by_cases h : a = b
    · subst h
      simp
    · exact (decide_eq_false (S.key_ne (Fin.ne_of_val_ne h))).trans (decide_eq_false h).symm
  have hAddM (a b c : UInt64) (hab : a + b = c) (h : 40 + a.toNat + b.toNat ≤ 632) :
      buf + 40 + a + b = buf + 40 + c := by
    rw [← hab]
    apply UInt64.toNat_inj.mp
    have h1 := hOff2 40 a 40 a.toNat rfl rfl (by omega)
    have h2 := u64_add_toNat_noWrap (a := a) (b := b) (by omega)
    have h3 := u64_add_toNat_noWrap (a := buf + 40 + a) (b := b) (by omega)
    have h4 := hOff2 40 (a + b) 40 (a + b).toNat rfl rfl (by omega)
    omega
  have hDecMetasBuf : decodeCpiMetas sBuf.mem (buf + 40) 7 =
      [⟨keyPtr (S.slots.slotPtr 2), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr 3), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr 4), false, true⟩,
       ⟨keyPtr (S.slots.slotPtr 5), false, false⟩,
       ⟨keyPtr (S.slots.slotPtr 6), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr 7), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr 8), false, false⟩] := by
    have hR64 (p : Ptr) : memReadU64 sBuf.mem p = sBuf.readU64 p := rfl
    simp only [decodeCpiMetas, hR64,
      hAddM 16 16 32 rfl (by decide), hAddM 32 16 48 rfl (by decide),
      hAddM 48 16 64 rfl (by decide), hAddM 64 16 80 rfl (by decide),
      hAddM 80 16 96 rfl (by decide),
      hAddM 16 8 24 rfl (by decide), hAddM 16 9 25 rfl (by decide),
      hAddM 32 8 40 rfl (by decide), hAddM 32 9 41 rfl (by decide),
      hAddM 48 8 56 rfl (by decide), hAddM 48 9 57 rfl (by decide),
      hAddM 64 8 72 rfl (by decide), hAddM 64 9 73 rfl (by decide),
      hAddM 80 8 88 rfl (by decide), hAddM 80 9 89 rfl (by decide),
      hAddM 96 8 104 rfl (by decide), hAddM 96 9 105 rfl (by decide),
      hM0.1, hM0.2.1, hM0.2.2, hM1.1, hM1.2.1, hM1.2.2, hM2.1, hM2.2.1, hM2.2.2,
      hM3.1, hM3.2.1, hM3.2.2, hM4.1, hM4.2.1, hM4.2.2, hM5.1, hM5.2.1, hM5.2.2,
      hM6.1, hM6.2.1, hM6.2.2]
    rfl
  have hPrivWr (j : Nat) (hj : j < 10) (info : CpiAccountInfo)
      (hL : info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset)
      (hW : metaIsWritable
        (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
        (S.slots.key ⟨j, hj⟩) = true) :
      (cpiCallerPrivileges inv.callerSlotPrivileges sBuf.mem info).2 = true := by
    have hP := S.slots.bundle_callerSlotPrivileges_at (S.nonDup ⟨j, hj⟩)
    have hCW := S.accCallerWritable hW
    unfold accCallerWritable at hCW
    rw [hP] at hCW
    rw [hInvPriv, hBufPriv]
    simp only [cpiCallerPrivileges, hL, hP]
    exact hCW
  have hW2 := hPrivWr 2 (by decide) i0 hP0.2.1 (S.metaWritable ⟨2, by simp [startEpochMetas]⟩ rfl)
  have hW3 := hPrivWr 3 (by decide) i1 hP1.2.1 (S.metaWritable ⟨3, by simp [startEpochMetas]⟩ rfl)
  have hW6 := hPrivWr 6 (by decide) i4 hP4.2.1 (S.metaWritable ⟨6, by simp [startEpochMetas]⟩ rfl)
  have hW7 := hPrivWr 7 (by decide) i5 hP5.2.1 (S.metaWritable ⟨7, by simp [startEpochMetas]⟩ rfl)
  have hSeedsValid := cpiSignerSeedsValid_of_signed_one (inv := inv) hInvSL hSigned
  have hMpNe0 : (buf + 40 == 0) = false := beq_false_of_ne (ptr_ne_zero' (by
    rw [hOff1 40 40 rfl (by decide)]
    omega))
  have hMetaFlags : cpiMetaFlagsValid sBuf.mem (buf + 40) 7 = true := by
    simp only [cpiMetaFlagsValid, hAddM 16 16 32 rfl (by decide), hAddM 32 16 48 rfl (by decide),
      hAddM 48 16 64 rfl (by decide), hAddM 64 16 80 rfl (by decide),
      hAddM 80 16 96 rfl (by decide),
      hAddM 16 8 24 rfl (by decide), hAddM 16 9 25 rfl (by decide),
      hAddM 32 8 40 rfl (by decide), hAddM 32 9 41 rfl (by decide),
      hAddM 48 8 56 rfl (by decide), hAddM 48 9 57 rfl (by decide),
      hAddM 64 8 72 rfl (by decide), hAddM 64 9 73 rfl (by decide),
      hAddM 80 8 88 rfl (by decide), hAddM 80 9 89 rfl (by decide),
      hAddM 96 8 104 rfl (by decide), hAddM 96 9 105 rfl (by decide),
      hM0.2.1, hM0.2.2, hM1.2.1, hM1.2.2, hM2.2.1, hM2.2.2, hM3.2.1, hM3.2.2,
      hM4.2.1, hM4.2.2, hM5.2.1, hM5.2.2, hM6.2.1, hM6.2.2]
    rfl
  have hF0 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 2))) = some i0 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hEqKey 2 2 (by decide) (by decide)]
  have hF1 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 3))) = some i1 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hEqKey 2 3 (by decide) (by decide), hEqKey 3 3 (by decide) (by decide)]
  have hF2 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 4))) = some i2 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hP2.1, hEqKey 2 4 (by decide) (by decide),
      hEqKey 3 4 (by decide) (by decide), hEqKey 4 4 (by decide) (by decide)]
  have hF3 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 5))) = some i3 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hP2.1, hP3.1, hEqKey 2 5 (by decide) (by decide),
      hEqKey 3 5 (by decide) (by decide), hEqKey 4 5 (by decide) (by decide),
      hEqKey 5 5 (by decide) (by decide)]
  have hF4 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 6))) = some i4 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hP2.1, hP3.1, hP4.1, hEqKey 2 6 (by decide) (by decide),
      hEqKey 3 6 (by decide) (by decide), hEqKey 4 6 (by decide) (by decide),
      hEqKey 5 6 (by decide) (by decide), hEqKey 6 6 (by decide) (by decide)]
  have hF5 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 7))) = some i5 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hP2.1, hP3.1, hP4.1, hP5.1, hEqKey 2 7 (by decide) (by decide),
      hEqKey 3 7 (by decide) (by decide), hEqKey 4 7 (by decide) (by decide),
      hEqKey 5 7 (by decide) (by decide), hEqKey 6 7 (by decide) (by decide),
      hEqKey 7 7 (by decide) (by decide)]
  have hF6 : (inv.infos.find? fun x => memEq32 sBuf.mem x.keyPtr (keyPtr (S.slots.slotPtr 8))) = some i6 := by
    rw [hInvInfos]
    simp [List.find?, hP0.1, hP1.1, hP2.1, hP3.1, hP4.1, hP5.1, hP6.1, hEqKey 2 8 (by decide) (by decide),
      hEqKey 3 8 (by decide) (by decide), hEqKey 4 8 (by decide) (by decide),
      hEqKey 5 8 (by decide) (by decide), hEqKey 6 8 (by decide) (by decide),
      hEqKey 7 8 (by decide) (by decide), hEqKey 8 8 (by decide) (by decide)]
  have hCS : inv.callerSlots = decodeCpiCallerSlots sBuf.mem S.slots.sPre.callerSlotOrigDataLens := by
    rw [hInvCS, hBufOrigLens]
  have hSlotCons (j : Nat) (hj : j < 10) (wr : Bool)
      (hEx : (!wr || !(S.slots.acct ⟨j, hj⟩).executable) = true) :
      AgaveAuto.CallerSlotConsistent S.slots.sPre (S.slots.slotPtr j) wr :=
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩) hEx
  have hPrivValid : cpiPrivilegesValid sBuf.mem inv = true := by
    unfold cpiPrivilegesValid
    rw [hSeedsValid, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMpNe0,
      show (7 : UInt64).toNat = 7 from rfl, hMetaFlags, hDecMetasBuf,
      show ((7 : UInt64) > 255) = false by decide, show ((7 : UInt64) != 0) = true by decide,
      show ((7 : UInt64) == 0) = false by decide, Bool.and_false, List.all_cons, List.all_nil, Bool.and_true]
    cases hEmp : inv.callerSlots.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNotEmp : inv.callerSlots ≠ [] := fun h => by
        rw [h] at hEmp
        cases hEmp
      have hLkWr (j : Nat) (hj : j < 10) (info : CpiAccountInfo)
          (hKP : info.keyPtr = keyPtr (S.slots.slotPtr j))
          (hLP : info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset)
          (hEx : (S.slots.acct ⟨j, hj⟩).executable = false)
          (hW : (cpiCallerPrivileges inv.callerSlotPrivileges sBuf.mem info).2 = true) :
          ∃ cs, cpiCallerSlotLookup sBuf.mem inv (keyPtr (S.slots.slotPtr j)) = some cs ∧
            cs.isExecutable = false ∧ (cpiCallerPrivileges inv.callerSlotPrivileges sBuf.mem cs.info).2 = true := by
        rcases (hSlotCons j hj true (by simp [hEx])).to_match hAboveBuf hCS hKP hLP with h | ⟨cs, hLk, hNE, hPr⟩
        · exact absurd h hNotEmp
        · exact ⟨cs, hLk, by simpa using hNE, by
            rw [← hPr]
            exact hW⟩
      have hLkRo (j : Nat) (hj : j < 10) :
          ∃ cs, cpiCallerSlotLookup sBuf.mem inv (keyPtr (S.slots.slotPtr j)) = some cs ∧
            cs.info.keyPtr = keyPtr (S.slots.slotPtr j) := by
        rcases hSlotCons j hj false rfl with ⟨_, hEmpFn⟩ | ⟨cs, _, _, hCsK, _, hFindCs⟩
        · exact absurd (hCS.trans (hEmpFn sBuf.mem hAboveBuf)) hNotEmp
        · exact ⟨cs, by
            unfold cpiCallerSlotLookup
            rw [hCS]
            exact hFindCs sBuf.mem hAboveBuf, hCsK⟩
      obtain ⟨cs2, hLk2, hEx2, hPr2⟩ := hLkWr 2 (by decide) i0 hP0.1 hP0.2.1 (hA2 ▸ hDexEx) hW2
      obtain ⟨cs3, hLk3, hEx3, hPr3⟩ := hLkWr 3 (by decide) i1 hP1.1 hP1.2.1 (hA3 ▸ hMktEx) hW3
      obtain ⟨cs4, hLk4, hK4⟩ := hLkRo 4 (by decide)
      obtain ⟨cs5, hLk5, _⟩ := hLkRo 5 (by decide)
      obtain ⟨cs6, hLk6, hEx6, hPr6⟩ := hLkWr 6 (by decide) i4 hP4.1 hP4.2.1 (hA6 ▸ hDvEx) hW6
      obtain ⟨cs7, hLk7, hEx7, hPr7⟩ := hLkWr 7 (by decide) i5 hP5.1 hP5.2.1 (hA7 ▸ hQvEx) hW7
      obtain ⟨cs8, hLk8, _⟩ := hLkRo 8 (by decide)
      have hSig4 : cpiSignedBySeeds sBuf.mem inv.callerProgramId cs4.info.keyPtr inv.seedsPtr inv.seedsLen = true := by
        rw [hK4]
        exact hSigned
      simp only [hLk2, hLk3, hLk4, hLk5, hLk6, hLk7, hLk8, hF0, hF1, hF2, hF3, hF4, hF5, hF6,
        hEx2, hEx3, hEx6, hEx7, hPr2, hPr3, hPr6, hPr7, hSig4, Option.isSome_some, decide_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.or_true,
        Bool.and_true]
    · simp only [↓reduceIte, hF0, hF1, hF2, hF3, hF4, hF5, hF6]
      have hSigI2 : cpiSignedBySeeds sBuf.mem inv.callerProgramId i2.keyPtr inv.seedsPtr inv.seedsLen = true := by
        rw [hP2.1]
        exact hSigned
      simp only [hW2, hW3, hW6, hW7, hSigI2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.true_or, Bool.or_true, Bool.and_true]
  have hInfosValid : cpiAccountInfosValid sBuf.mem inv = true := by
    apply cpiAccountInfosValid_of_all
    · rw [hInvInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hPin (j : Nat) (hj : j < 10) (info : CpiAccountInfo)
          (hP : info.keyPtr = keyPtr (S.slots.slotPtr j) ∧
            info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset ∧
            info.dataPtr = dataPtr (S.slots.slotPtr j) ∧
            info.ownerPtr = ownerPtr (S.slots.slotPtr j)) :
          cpiAccountInfoPinned info = true := by
        unfold cpiAccountInfoPinned
        rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]
        have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
        dsimp only at hI
        have hL : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have hK : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hO : (ownerPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have h64 : (64 : UInt64).toNat = 64 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩, ?_⟩, ?_⟩
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hK, hL, h64]
          omega
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hO, hL, h32]
          omega
        · unfold dataPtr ABI.accLamportsOffset
          rw [UInt64.add_assoc]
          rfl
      exact (Bool.and_eq_true _ _).mpr ⟨hPin 2 (by decide) i0 hP0,
        (Bool.and_eq_true _ _).mpr ⟨hPin 3 (by decide) i1 hP1,
        (Bool.and_eq_true _ _).mpr ⟨hPin 4 (by decide) i2 hP2,
        (Bool.and_eq_true _ _).mpr ⟨hPin 5 (by decide) i3 hP3,
        (Bool.and_eq_true _ _).mpr ⟨hPin 6 (by decide) i4 hP4,
        (Bool.and_eq_true _ _).mpr ⟨hPin 7 (by decide) i5 hP5,
          hPin 8 (by decide) i6 hP6⟩⟩⟩⟩⟩⟩
    · rw [hInvInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hSl (j : Nat) (hj : j < 10) (info : CpiAccountInfo)
          (hL : info.lamportsPtr = S.slots.slotPtr j + ABI.accLamportsOffset) :
          (!(inv.callerSlotPrivileges 0).isSome || (inv.callerSlotPrivileges info.lamportsPtr).isSome) = true := by
        rw [hInvPriv, hBufPriv, hL, S.slots.bundle_callerSlotPrivileges_at (S.nonDup ⟨j, hj⟩)]
        simp
      exact (Bool.and_eq_true _ _).mpr ⟨hSl 2 (by decide) i0 hP0.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl 3 (by decide) i1 hP1.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl 4 (by decide) i2 hP2.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl 5 (by decide) i3 hP3.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl 6 (by decide) i4 hP4.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl 7 (by decide) i5 hP5.2.1,
          hSl 8 (by decide) i6 hP6.2.1⟩⟩⟩⟩⟩⟩
  have hWrAllow (j : Nat) (hj : j < 10) (info : CpiAccountInfo)
      (hKP : info.keyPtr = keyPtr (S.slots.slotPtr j))
      (hW : (cpiCallerPrivileges inv.callerSlotPrivileges sBuf.mem info).2 = true)
      (hIsWr : j = 2 ∨ j = 3 ∨ j = 6 ∨ j = 7) :
      cpiMetaAllowsWrite sBuf.mem inv info = true := by
    unfold cpiMetaAllowsWrite
    rw [hW, hInvMp, hInvMl]
    simp only [Bool.not_true, hMpNe0, show ((7 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte, show (7 : UInt64).toNat = 7 from rfl, hDecMetasBuf,
      List.any_cons, List.any_nil, Bool.or_false, hKP]
    rcases hIsWr with rfl | rfl | rfl | rfl
    · simp [hEqKey 2 2 (by decide) (by decide)]
    · simp [hEqKey 3 3 (by decide) (by decide)]
    · simp [hEqKey 6 6 (by decide) (by decide)]
    · simp [hEqKey 7 7 (by decide) (by decide)]
  have hWr0 := hWrAllow 2 (by decide) i0 hP0.1 hW2 (Or.inl rfl)
  have hWr1 := hWrAllow 3 (by decide) i1 hP1.1 hW3 (Or.inr (Or.inl rfl))
  have hWr4 := hWrAllow 6 (by decide) i4 hP4.1 hW6 (Or.inr (Or.inr (Or.inl rfl)))
  have hWr5 := hWrAllow 7 (by decide) i5 hP5.1 hW7 (Or.inr (Or.inr (Or.inr rfl)))
  have hSg2 : cpiMetaAllowsSign sBuf.mem inv i2 = true := by
    unfold cpiMetaAllowsSign
    rw [hInvMp, hInvMl]
    simp [hMpNe0, show (7 : UInt64).toNat = 7 from rfl, hDecMetasBuf, hP2.1, hSigned,
      hEqKey 4 4 (by decide) (by decide)]
  exact ⟨hPrivValid, hInfosValid, hPrivValid,
    ⟨mem_cpiActiveInfos_of_writable_head sBuf.mem inv i0 [i1, i2, i3, i4, i5, i6] hInvInfos hPrivValid hWr0, hWr0⟩,
    ⟨mem_cpiActiveInfos_of_writable_find? sBuf.mem inv i1 hPrivValid hWr1 (by
      rw [hP1.1]
      exact hF1), hWr1⟩,
    ⟨mem_cpiActiveInfos_of_writable_find? sBuf.mem inv i4 hPrivValid hWr4 (by
      rw [hP4.1]
      exact hF4), hWr4⟩,
    ⟨mem_cpiActiveInfos_of_writable_find? sBuf.mem inv i5 hPrivValid hWr5 (by
      rw [hP5.1]
      exact hF5), hWr5⟩,
    hSg2⟩

theorem cpiWriteWindowOf_contains_data {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {a : UInt64}
    (hWr : cpiMetaAllowsWrite origMem inv info = true)
    (hLenEq : memReadU64 propMem (info.infoPtr + 16) = info.dataLen)
    (hCap : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hIn : inSpan info.dataPtr info.dataLen a)
    (hNoWrap : info.dataPtr.toNat + info.dataLen.toNat < 2 ^ 64) :
    ∃ w, cpiWriteWindowOf origMem propMem inv info .committed = some w ∧ w.contains a = true := by
  unfold cpiWriteWindowOf
  simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLenEq]
  refine ⟨_, rfl, ?_⟩
  unfold CpiWriteWindow.contains cpiWritebackDataLen cpiCappedDataLen
  have hSub : (a - info.dataPtr).toNat = a.toNat - info.dataPtr.toNat :=
    u64_sub_toNat_noWrap hIn.1
  have hLt : a - info.dataPtr < info.dataLen :=
    UInt64.lt_iff_toNat_lt.mpr (by
      rw [hSub]
      have h1 := hIn.1
      have h2 := hIn.2
      omega)
  have hNotGt : ¬ (info.dataLen > info.dataLen) := UInt64.lt_irrefl _
  have hComm : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp only [hComm, Bool.true_or, Bool.or_true, ↓reduceIte, hNotGt, hCap, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (Or.inr hLt)

theorem decodeCpiInfos_mem_dataLen (mem : UInt64 → UInt8) :
    ∀ (p : Ptr) (n : Nat) (info : CpiAccountInfo),
      info ∈ decodeCpiInfos mem p n → memReadU64 mem (info.infoPtr + 16) = info.dataLen
  | _, 0, _, h => by cases h
  | p, n + 1, info, h => by
    unfold decodeCpiInfos at h
    rcases List.mem_cons.mp h with rfl | hTl
    · rfl
    · exact decodeCpiInfos_mem_dataLen mem (p + 56) n info hTl

theorem cpiCommittedWriteback_eq_prop_of_four {sBuf : SvmState} {prop : UInt64 → UInt8}
    {inv : CpiInvocation} {i0 i1 i4 i5 : CpiAccountInfo}
    (hMode : cpiModeOf sBuf inv = .committed)
    (hAct0 : i0 ∈ cpiActiveInfos sBuf.mem inv) (hAct1 : i1 ∈ cpiActiveInfos sBuf.mem inv)
    (hAct4 : i4 ∈ cpiActiveInfos sBuf.mem inv) (hAct5 : i5 ∈ cpiActiveInfos sBuf.mem inv)
    (hWr0 : cpiMetaAllowsWrite sBuf.mem inv i0 = true)
    (hWr1 : cpiMetaAllowsWrite sBuf.mem inv i1 = true)
    (hWr4 : cpiMetaAllowsWrite sBuf.mem inv i4 = true)
    (hWr5 : cpiMetaAllowsWrite sBuf.mem inv i5 = true)
    (hLen0 : memReadU64 prop (i0.infoPtr + 16) = i0.dataLen)
    (hLen1 : memReadU64 prop (i1.infoPtr + 16) = i1.dataLen)
    (hLen4 : memReadU64 prop (i4.infoPtr + 16) = i4.dataLen)
    (hLen5 : memReadU64 prop (i5.infoPtr + 16) = i5.dataLen)
    (hDL0 : i0.dataLen = DexOff.size) (hDL1 : i1.dataLen = MktOff.size)
    (hDL4 : i4.dataLen = 165) (hDL5 : i5.dataLen = 165)
    (hSp0 : i0.dataPtr.toNat + DexOff.size.toNat < 2 ^ 64)
    (hSp1 : i1.dataPtr.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSp4 : i4.dataPtr.toNat + 165 < 2 ^ 64)
    (hSp5 : i5.dataPtr.toNat + 165 < 2 ^ 64)
    (hOutProp : ∀ x,
      ¬ inSpan i0.dataPtr DexOff.size x → ¬ inSpan i1.dataPtr MktOff.size x →
      ¬ inSpan i4.dataPtr 165 x → ¬ inSpan i5.dataPtr 165 x →
      prop x = sBuf.mem x) :
    ∀ a, (if ((cpiActiveInfos sBuf.mem inv).filterMap
        (cpiWriteWindowOf sBuf.mem prop inv · (cpiModeOf sBuf inv))).any (·.contains a)
      then prop a else sBuf.mem a) = prop a := by
  intro a
  by_cases hIn :
      inSpan i0.dataPtr DexOff.size a ∨ inSpan i1.dataPtr MktOff.size a ∨
      inSpan i4.dataPtr 165 a ∨ inSpan i5.dataPtr 165 a
  · have hAny : ((cpiActiveInfos sBuf.mem inv).filterMap
        (cpiWriteWindowOf sBuf.mem prop inv · (cpiModeOf sBuf inv))).any (·.contains a) = true := by
      rw [hMode, List.any_eq_true]
      rcases hIn with h0 | h1 | h4 | h5
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr0 hLen0
          (by
            rw [hDL0]
            decide) (hDL0.symm ▸ h0) (by
            rw [hDL0]
            exact hSp0)
        exact ⟨w, List.mem_filterMap.mpr ⟨i0, hAct0, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr1 hLen1
          (by
            rw [hDL1]
            decide) (hDL1.symm ▸ h1) (by
            rw [hDL1]
            exact hSp1)
        exact ⟨w, List.mem_filterMap.mpr ⟨i1, hAct1, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr4 hLen4
          (by
            rw [hDL4]
            decide) (hDL4.symm ▸ h4) (by
            rw [hDL4]
            exact hSp4)
        exact ⟨w, List.mem_filterMap.mpr ⟨i4, hAct4, hw⟩, hc⟩
      · obtain ⟨w, hw, hc⟩ := cpiWriteWindowOf_contains_data hWr5 hLen5
          (by
            rw [hDL5]
            decide) (hDL5.symm ▸ h5) (by
            rw [hDL5]
            exact hSp5)
        exact ⟨w, List.mem_filterMap.mpr ⟨i5, hAct5, hw⟩, hc⟩
    rw [ite_eq_left hAny]
  · have hEq := hOutProp a
      (fun h => hIn (Or.inl h)) (fun h => hIn (Or.inr (Or.inl h)))
      (fun h => hIn (Or.inr (Or.inr (Or.inl h)))) (fun h => hIn (Or.inr (Or.inr (Or.inr h))))
    split
    · rfl
    · exact hEq.symm

end Percolator.Reward.Proofs
