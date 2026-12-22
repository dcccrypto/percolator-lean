import Percolator.Reward.CrossAudit
import Percolator.Reward.Proofs.RewardCrossGuards

/-!
# Percolator.Reward.Proofs.RewardCrossStep

Steps `RewardModule.cpiClaimReward` under `CoreClaimRewardCpi` in `.committed` linked mode,
using `cpiClaimReward_build_prefix` (`RewardCrossPrep`) and `cpiClaimReward_guards`
(`RewardCrossGuards`), and proving exact post-CPI memory (`∀ a, sPost.mem a = prop a`).
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit

private theorem ptr_ne_zero_step {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

/-- Execute `RewardModule.cpiClaimReward` under `CoreClaimRewardCpi` in `.committed` linked mode,
    returning exact post-CPI memory `∀ a, sPost.mem a = prop a` and exact Core book/SPL deltas. -/
theorem cpiClaimReward_fwd {c : Chain} {rewPid corePid cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    {cpi : VerifyCpiHandler} {accs7Ptr : Ptr} {s : SvmState}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hCoreCpi : CoreClaimRewardCpi c cpi rewPid corePid dex mkt rewAuth qMint dexVault qVault
      (Market.readBytes mkt0.data).rewardAccrued)
    (hA0 : s.readU64 accs7Ptr = S.slots.slotPtr 2)
    (hA1 : s.readU64 (accs7Ptr + 8) = S.slots.slotPtr 3)
    (hA2 : s.readU64 (accs7Ptr + 16) = S.slots.slotPtr 4)
    (hA3 : s.readU64 (accs7Ptr + 24) = S.slots.slotPtr 5)
    (hA4 : s.readU64 (accs7Ptr + 32) = S.slots.slotPtr 6)
    (hA5 : s.readU64 (accs7Ptr + 40) = S.slots.slotPtr 7)
    (hA6 : s.readU64 (accs7Ptr + 48) = S.slots.slotPtr 8)
    (hRoom : StackRoom s 633)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x)
    (hCpiH : s.cpiHandler = cpi)
    (hLinked : s.linkedCalleeProgs = [pubkeyToBytes corePid])
    (hBaseNone : s.cpiBaselineMem = none)
    (hTxAlloc : s.txDataAllocated = 0)
    (hCaller : s.callerProgramId = pubkeyToBytes rewPid)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrigLens : s.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hSlot : s.slot = c.slot) :
    let avail := (Market.readBytes mkt0.data).rewardAccrued
    ∃ sPost prop,
      cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0))
        (rewPdaBump cfg0.data) s = .ok () sPost ∧
      (∀ a, sPost.mem a = prop a) ∧
      (∀ x,
        ¬ inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        STACK_MEM_HI.toNat ≤ x.toNat →
        prop x = S.slots.sPre.mem x) ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) - avail ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 6) + 64) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 6) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 6) + 64) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) + avail ∧
      sPost.stackSp = s.stackSp - 632 ∧ sPost.slot = c.slot := by
  intro avail
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    exact hI.1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  have hSlotDP (j : Nat) (hj : j < 10) : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
    have hHi := hSlotHi j hj
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hSlotDataSpan (j : Nat) (hj : j < 10) :
      (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, hj⟩).data.size < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    have hDP := hSlotDP j hj
    omega
  let buf := s.stackSp - 632
  have h632 : (632 : UInt64).toNat = 632 := rfl
  have hBufN : buf.toNat = s.stackSp.toNat - 632 := u64_sub_toNat_noWrap (by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega)
  have hBufPos : 0 < buf.toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega
  have hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    have h2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
    omega
  have hBufLim : buf.toNat + 632 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hOff1 (a : UInt64) (aN : Nat) (hA : a.toNat = aN) (h : aN ≤ 632) :
      (buf + a).toNat = buf.toNat + aN := by
    have h1 := u64_add_toNat_noWrap (a := buf) (b := a) (by omega)
    omega
  have hOff2 (a b : UInt64) (aN bN : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN) (h : aN + bN ≤ 632) :
      (buf + a + b).toNat = buf.toNat + aN + bN := by
    have h1 := hOff1 a aN hA (by omega)
    have h2 := u64_add_toNat_noWrap (a := buf + a) (b := b) (by omega)
    omega
  obtain ⟨sBuf, hRun, hPl, hSpBuf, hOutBuf, hI0, hI1, hI2, hI3, hI4, hD0, hD1,
    hM0, hM1, hM2, hM3, hM4, hM5, hM6, hDecInfos, hTag, hBump,
    hSe0, hSe1, hSe2, hSe3, hSe4, hSe5, hSg0, hSg1⟩ :=
    cpiClaimReward_build_prefix (cfg := S.slots.slotPtr 0) (claimAmt := avail) (bump := rewPdaBump cfg0.data)
      hA0 hA1 hA2 hA3 hA4 hA5 hA6
      ⟨hSlotLo 2 (by decide), hSlotLo 3 (by decide), hSlotLo 4 (by decide), hSlotLo 5 (by decide),
       hSlotLo 6 (by decide), hSlotLo 7 (by decide), hSlotLo 8 (by decide)⟩
      ⟨hSlotHi 2 (by decide), hSlotHi 3 (by decide), hSlotHi 4 (by decide), hSlotHi 5 (by decide),
       hSlotHi 6 (by decide), hSlotHi 7 (by decide), hSlotHi 8 (by decide)⟩
      hRoom
  change ∀ x, ¬ inSpanNat buf 632 x → sBuf.mem x = s.mem x at hOutBuf
  change sBuf.readU64 buf = keyPtr (S.slots.slotPtr 9) at hI0
  change sBuf.readU64 (buf + 8) = buf + 40 at hI1
  change sBuf.readU64 (buf + 16) = 7 at hI2
  change sBuf.readU64 (buf + 24) = buf + 544 at hI3
  change sBuf.readU64 (buf + 32) = 9 at hI4
  change sBuf.mem (buf + 544) = IxOp.claimReward at hD0
  change sBuf.readU64 (buf + 544 + 1) = avail at hD1
  change sBuf.readU64 (buf + 40) = _ ∧ sBuf.mem (buf + 40 + 8) = 1 ∧ sBuf.mem (buf + 40 + 9) = 0 at hM0
  change sBuf.readU64 (buf + 40 + 16) = _ ∧ sBuf.mem (buf + 40 + 24) = 1 ∧ sBuf.mem (buf + 40 + 25) = 0 at hM1
  change sBuf.readU64 (buf + 40 + 32) = _ ∧ sBuf.mem (buf + 40 + 40) = 0 ∧ sBuf.mem (buf + 40 + 41) = 1 at hM2
  change sBuf.readU64 (buf + 40 + 48) = _ ∧ sBuf.mem (buf + 40 + 56) = 0 ∧ sBuf.mem (buf + 40 + 57) = 0 at hM3
  change sBuf.readU64 (buf + 40 + 64) = _ ∧ sBuf.mem (buf + 40 + 72) = 1 ∧ sBuf.mem (buf + 40 + 73) = 0 at hM4
  change sBuf.readU64 (buf + 40 + 80) = _ ∧ sBuf.mem (buf + 40 + 88) = 1 ∧ sBuf.mem (buf + 40 + 89) = 0 at hM5
  change sBuf.readU64 (buf + 40 + 96) = _ ∧ sBuf.mem (buf + 40 + 104) = 0 ∧ sBuf.mem (buf + 40 + 105) = 0 at hM6
  change sBuf.readU32 (buf + 560) = TAG_REW_AUTH at hTag
  change sBuf.mem (buf + 560 + 4) = rewPdaBump cfg0.data at hBump
  change sBuf.readU64 (buf + 560 + 8 + 0) = buf + 560 at hSe0
  change sBuf.readU64 (buf + 560 + 8 + 8) = 4 at hSe1
  change sBuf.readU64 (buf + 560 + 8 + 16) = keyPtr (S.slots.slotPtr 0) at hSe2
  change sBuf.readU64 (buf + 560 + 8 + 24) = 32 at hSe3
  change sBuf.readU64 (buf + 560 + 8 + 32) = buf + 560 + 4 at hSe4
  change sBuf.readU64 (buf + 560 + 8 + 40) = 1 at hSe5
  change sBuf.readU64 (buf + 560 + 56 + 0) = buf + 560 + 8 at hSg0
  change sBuf.readU64 (buf + 560 + 56 + 8) = 3 at hSg1
  have hAboveBuf (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sBuf.mem x = S.slots.sPre.mem x :=
    (hOutBuf x (fun hIn => by
      unfold inSpanNat at hIn
      omega)).trans (hAbove x hx)
  obtain ⟨_, _, hPlEq⟩ := hPl
  have hBufCpi : sBuf.cpiHandler = cpi := hPlEq ▸ hCpiH
  have hBufLinked : sBuf.linkedCalleeProgs = [pubkeyToBytes corePid] := hPlEq ▸ hLinked
  have hBufBase : sBuf.cpiBaselineMem = none := hPlEq ▸ hBaseNone
  have hBufAlloc : sBuf.txDataAllocated = 0 := hPlEq ▸ hTxAlloc
  have hBufCaller : sBuf.callerProgramId = pubkeyToBytes rewPid := hPlEq ▸ hCaller
  have hBufPriv : sBuf.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hPlEq ▸ hPriv
  have hBufOrigLens : sBuf.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := hPlEq ▸ hOrigLens
  have hBufSlot : sBuf.slot = c.slot := hPlEq ▸ hSlot
  let inv := decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
    sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges
    sBuf.slot sBuf.epochStartTimestamp sBuf.epoch sBuf.leaderScheduleEpoch
    sBuf.unixTimestamp sBuf.rent sBuf.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = keyPtr (S.slots.slotPtr 9) := hI0
  have hInvMp : inv.metasPtr = buf + 40 := hI1
  have hInvMl : inv.metasLen = 7 := hI2
  have hInvDp : inv.dataPtr = buf + 544 := hI3
  have hInvDl : inv.dataLen = 9 := hI4
  have hKeyBuf (j : Nat) (hj : j < 10) :
      memReadPubkey sBuf.mem (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ := by
    have hK := (S.facts j hj).key
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hKLo : (keyPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAboveBuf x (by omega)).trans hK
  have hOwnBuf (j : Nat) (hj : j < 10) :
      memReadPubkey sBuf.mem (ownerPtr (S.slots.slotPtr j)) = (S.slots.acct ⟨j, hj⟩).owner := by
    have hO := (S.facts j hj).owner
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hOLo : (ownerPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAboveBuf x (by omega)).trans hO
  have hDLPre (j : Nat) (hj : j < 10) :
      s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct ⟨j, hj⟩).data.size := by
    have hDL := (S.facts j hj).dataLen
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hDLo : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat =
        (S.slots.slotPtr j).toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hAbove x (by omega)).trans hDL
  have hPreSave := hPre
  rcases hPre with ⟨hNePid, _, _, hLkDex, hLkMkt, hLkDv, hLkQv,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hDexOwn, hDexSz, hDexEx, hMktOwn, hMktSz, hMktEx,
    _, _, _, _, _, hMintOwn, hMintSz, hDvOwn, hDvSz, hDvExec, hQvOwn, hQvSz, hQvExec,
    _, _, _, _, hPdaReady⟩
  have hA2 : S.slots.acct ⟨2, by simp [startEpochMetas]⟩ = dex0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDex
  have hA3' : S.slots.acct ⟨3, by simp [startEpochMetas]⟩ = mkt0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkMkt
  have hA6' : S.slots.acct ⟨6, by simp [startEpochMetas]⟩ = dv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkDv
  have hA7' : S.slots.acct ⟨7, by simp [startEpochMetas]⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hDL2 : s.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = DexOff.size := by
    rw [hDLPre 2 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨2, by simp [startEpochMetas]⟩).data.size = DexOff.size
    rw [hA2, hDexSz]
    rfl
  have hDL3 : s.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = MktOff.size := by
    rw [hDLPre 3 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨3, by simp [startEpochMetas]⟩).data.size = MktOff.size
    rw [hA3', hMktSz]
    rfl
  have hDL5 : s.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = 82 := by
    rw [hDLPre 5 (by decide)]
    change UInt64.ofNat (c.acctOrEmpty qMint).data.size = 82
    rw [hMintSz]
    rfl
  have hDL6 : s.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) = 165 := by
    rw [hDLPre 6 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨6, by simp [startEpochMetas]⟩).data.size = 165
    rw [hA6', hDvSz]
    rfl
  have hDL7 : s.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) = 165 := by
    rw [hDLPre 7 (by decide)]
    change UInt64.ofNat (S.slots.acct ⟨7, by simp [startEpochMetas]⟩).data.size = 165
    rw [hA7', hQvSz]
    rfl
  let mkInfo (p : Ptr) (j : Nat) : CpiAccountInfo :=
    { infoPtr := p, keyPtr := keyPtr (S.slots.slotPtr j),
      lamportsPtr := S.slots.slotPtr j + ABI.accLamportsOffset,
      dataLen := s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset),
      dataPtr := dataPtr (S.slots.slotPtr j), ownerPtr := ownerPtr (S.slots.slotPtr j),
      isSigner := s.mem (S.slots.slotPtr j + ABI.accIsSignerOffset) != 0,
      isWritable := s.mem (S.slots.slotPtr j + ABI.accIsWritableOffset) != 0 }
  let i0 := mkInfo (buf + 152) 2
  let i1 := mkInfo (buf + 152 + 56) 3
  let i2 := mkInfo (buf + 152 + 112) 4
  let i3 := mkInfo (buf + 152 + 168) 5
  let i4 := mkInfo (buf + 152 + 224) 6
  let i5 := mkInfo (buf + 152 + 280) 7
  let i6 := mkInfo (buf + 152 + 336) 8
  have hInvInfos : inv.infos = [i0, i1, i2, i3, i4, i5, i6] := by
    show decodeCpiInfos sBuf.mem (buf + 152) (7 : UInt64).toNat = _
    exact hDecInfos
  obtain ⟨hPrivValid, hInfosValid, hMetasRes, ⟨hAct0, hWr0⟩, ⟨hAct1, hWr1⟩, ⟨hAct4, hWr4⟩, ⟨hAct5, hWr5⟩, hSg2⟩ :=
    cpiClaimReward_guards S hLkDex hLkMkt hLkDv hLkQv hDexEx hMktEx hDvExec hQvExec hPdaReady
      hBufPos hBufHi hAboveBuf hBufCaller hBufPriv hBufOrigLens
      hInvMp hInvMl rfl rfl rfl rfl rfl hInvInfos
      hM0 hM1 hM2 hM3 hM4 hM5 hM6
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      hTag hBump hSe0 hSe1 hSe2 hSe3 hSe4 hSe5 hSg0 hSg1
  have hByteAgree (j : Nat) (hj : j < 10) (n : Nat) (hSz : (S.slots.acct ⟨j, hj⟩).data.size = n)
      (k : Nat) (hk : k < n) :
      sBuf.mem (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k) =
        byteArrayRead (S.slots.acct ⟨j, hj⟩).data k := by
    have hLo := hSlotLo j hj
    have hDP := hSlotDP j hj
    have hSp := hSlotDataSpan j hj
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := UInt64.ofNat k) (by omega)
    rw [hAboveBuf _ (by omega)]
    have hR := (S.facts j hj).readU8 (UInt64.ofNat k) (by omega)
    rw [hK] at hR
    exact hR
  have hNotReent : isIndirectReentrancy inv [rewPid] corePid = false := by
    unfold isIndirectReentrancy
    simp [hNePid.symm]
  have hInfoDlEq (j : Nat) (hj : j < 10) :
      s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct ⟨j, hj⟩).data.size := by
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hEq := readU64_eq_of_memEqRange (s1 := s) (s2 := S.slots.sPre)
      (a := S.slots.slotPtr j + ABI.accDataLenOffset) (by omega) fun x hx => by
        unfold inSpan at hx
        exact hAbove x (by omega)
    exact hEq.trans (S.facts j hj).dataLen
  have hInfoDlBound (j : Nat) (hj : j < 10) :
      s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
    rw [hInfoDlEq j hj]
    have hSz : (S.slots.acct ⟨j, hj⟩).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
      S.sizes (S.slots.accMeta ⟨j, hj⟩) (List.getElem_mem hj)
    have hEqMax : MAX_PERMITTED_DATA_LENGTH = MAX_ACCOUNT_DATA_LEN.toNat := by decide
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have : MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64 := by decide
      omega)]
    omega
  have hInfoLenLam (j : Nat) (hj : j < 10) :
      s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        memReadU64 sBuf.mem ((S.slots.slotPtr j + ABI.accLamportsOffset) + 8) := by
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hAdd : (S.slots.slotPtr j + ABI.accLamportsOffset) + 8 =
        S.slots.slotPtr j + ABI.accDataLenOffset := by
      rw [UInt64.add_assoc]
      rfl
    rw [hAdd]
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNw := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hEq : ({ mem := sBuf.mem } : SvmState).readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
        s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact (hAboveBuf x (by omega)).trans (hAbove x (by omega)).symm
    exact hEq.symm
  have hGeom7 : CpiCommitAuto.CpiSlotsGeom [i0, i1, i2, i3, i4, i5, i6]
      [S.slots.slotPtr 2, S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 5,
       S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8] := by
    have hShape (p : Ptr) (j : Nat) (hj : j < 10) (hP : p.toNat + 56 ≤ STACK_MEM_HI.toNat) :
        CpiCommitAuto.InfoSlotShape (mkInfo p j) (S.slots.slotPtr j) := by
      have hLo := hSlotLo j hj
      have hHi := hSlotHi j hj
      have hDP := hSlotDP j hj
      have hSp := hSlotDataSpan j hj
      have hDL := hInfoDlEq j hj
      have hSzLt : (S.slots.acct ⟨j, hj⟩).data.size < 2 ^ 64 := by omega
      have hDLNat : (mkInfo p j).dataLen.toNat = (S.slots.acct ⟨j, hj⟩).data.size := by
        change (s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat = _
        rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
      exact ⟨rfl, rfl, rfl, rfl, hP, by omega, by omega⟩
    have hSlotOrd (a b : Nat) (ha : a < 10) (hb : b < 10) (hne : a ≠ b) :
        (S.slots.slotPtr a).toNat + 88 + (s.readU64 (S.slots.slotPtr a + ABI.accDataLenOffset)).toNat ≤
          (S.slots.slotPtr b).toNat ∨
        (S.slots.slotPtr b).toNat + 88 + (s.readU64 (S.slots.slotPtr b + ABI.accDataLenOffset)).toNat ≤
          (S.slots.slotPtr a).toNat := by
      have hLoA := hSlotLo a ha
      have hHiA := hSlotHi a ha
      have hDPA := hSlotDP a ha
      have hSpA := hSlotDataSpan a ha
      have hLoB := hSlotLo b hb
      have hHiB := hSlotHi b hb
      have hDPB := hSlotDP b hb
      have hSpB := hSlotDataSpan b hb
      have hDLA : (s.readU64 (S.slots.slotPtr a + ABI.accDataLenOffset)).toNat =
          (S.slots.acct ⟨a, ha⟩).data.size := by
        rw [hInfoDlEq a ha, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDLB : (s.readU64 (S.slots.slotPtr b + ABI.accDataLenOffset)).toNat =
          (S.slots.acct ⟨b, hb⟩).data.size := by
        rw [hInfoDlEq b hb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hDLA, hDLB]
      by_cases hLe : (S.slots.slotPtr a).toNat ≤ (S.slots.slotPtr b).toNat
      · left
        exact Classical.byContradiction fun hGt =>
          slot_inSlotFull_disjoint S (i := a) (j := b) (x := S.slots.slotPtr b) ha hb hne
            (by
              unfold inSlotFull inSpanNat
              omega)
            (by
              unfold inSlotFull inSpanNat
              omega)
      · right
        exact Classical.byContradiction fun hGt =>
          slot_inSlotFull_disjoint S (i := a) (j := b) (x := S.slots.slotPtr a) ha hb hne
            (by
              unfold inSlotFull inSpanNat
              omega)
            (by
              unfold inSlotFull inSpanNat
              omega)
    have hP0 := hOff1 152 152 rfl (by decide)
    have hP1 := hOff2 152 56 152 56 rfl rfl (by decide)
    have hP2 := hOff2 152 112 152 112 rfl rfl (by decide)
    have hP3 := hOff2 152 168 152 168 rfl rfl (by decide)
    have hP4 := hOff2 152 224 152 224 rfl rfl (by decide)
    have hP5 := hOff2 152 280 152 280 rfl rfl (by decide)
    have hP6 := hOff2 152 336 152 336 rfl rfl (by decide)
    have hInfoPos (j : Nat) (hj : j < 7) :
        ([i0, i1, i2, i3, i4, i5, i6][j]'hj).infoPtr.toNat = buf.toNat + 152 + 56 * j := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | k
      · exact hP0
      · exact hP1
      · exact hP2
      · exact hP3
      · exact hP4
      · exact hP5
      · exact hP6
      · omega
    have hViewIdx (j : Nat) (hj : j < 7) :
        ([S.slots.slotPtr 2, S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 5,
          S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8][j]'hj) =
          S.slots.slotPtr (j + 2) := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    have hInfoEq (j : Nat) (hj : j < 7) :
        ([i0, i1, i2, i3, i4, i5, i6][j]'hj) =
          mkInfo (([i0, i1, i2, i3, i4, i5, i6][j]'hj).infoPtr) (j + 2) := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    have hLen7 : [i0, i1, i2, i3, i4, i5, i6].length = 7 := rfl
    refine ⟨rfl, fun j hj => ?_, fun j1 j2 h1 h2 hne => ?_⟩
    · rw [hViewIdx j (by omega), hInfoEq j (by omega)]
      exact hShape _ (j + 2) (by omega) (by
        have := hInfoPos j (by omega)
        omega)
    · rw [hViewIdx j1 (by omega), hViewIdx j2 (by omega), hInfoEq j1 (by omega), hInfoEq j2 (by omega)]
      have hIp1 := hInfoPos j1 (by omega)
      have hIp2 := hInfoPos j2 (by omega)
      refine ⟨hSlotOrd (j1 + 2) (j2 + 2) (by omega) (by omega) (by omega), ?_⟩
      change ([i0, i1, i2, i3, i4, i5, i6][j1]'h1).infoPtr.toNat + 24 ≤
          ([i0, i1, i2, i3, i4, i5, i6][j2]'h2).infoPtr.toNat ∨
        ([i0, i1, i2, i3, i4, i5, i6][j2]'h2).infoPtr.toNat + 24 ≤
          ([i0, i1, i2, i3, i4, i5, i6][j1]'h1).infoPtr.toNat
      omega
  have hInfosMetaOk : ∀ info ∈ inv.infos,
      memReadU64 sBuf.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen = memReadU64 sBuf.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem
    have hM1 : memReadU64 sBuf.mem (info.infoPtr + 16) = info.dataLen :=
      decodeCpiInfos_mem_dataLen sBuf.mem (buf + 152) 7 info (hDecInfos ▸ hInvInfos ▸ hMem)
    rw [hInvInfos] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hM1, hInfoLenLam 2 (by decide), hInfoDlBound 2 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 3 (by decide), hInfoDlBound 3 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 4 (by decide), hInfoDlBound 4 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 5 (by decide), hInfoDlBound 5 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 6 (by decide), hInfoDlBound 6 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 7 (by decide), hInfoDlBound 7 (by decide)⟩
    · exact ⟨hM1, hInfoLenLam 8 (by decide), hInfoDlBound 8 (by decide)⟩
  have hExec0 (j : Nat) (hj : j < 10) (hEx : (S.slots.acct ⟨j, hj⟩).executable = false) :
      sBuf.mem (keyPtr (S.slots.slotPtr j) - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0 := by
    have hLo := hSlotLo j hj
    have hHi := hSlotHi j hj
    have hSub : keyPtr (S.slots.slotPtr j) - ABI.accKeyOffset = S.slots.slotPtr j := by
      apply UInt64.toNat_inj.mp
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have hK := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accKeyOffset) (by omega)
      have hKeyDef : keyPtr (S.slots.slotPtr j) = S.slots.slotPtr j + ABI.accKeyOffset := rfl
      rw [hKeyDef, u64_sub_toNat_noWrap (by omega)]
      omega
    rw [hSub]
    have hExOff : ABI.accIsExecutableOffset.toNat = 3 := rfl
    have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accIsExecutableOffset) (by omega)
    rw [hAboveBuf _ (by omega)]
    have hLenS : j < S.slots.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact hj
    have hVal := S.slots.validInput.slotsValid j hLenS
    unfold ValidAccSlot at hVal
    have hnd' := S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)
    have hIsDup : (S.slots.specs[j]'hLenS).isDup = false := hnd'
    rw [hIsDup] at hVal
    simp only [Bool.false_eq_true, ↓reduceIte] at hVal
    have hFlds := txAccSpecs_nonDup_fields c _ [] hj hnd'
    have hExRd : S.slots.sPre.readU8 (S.slots.slotPtr j + ABI.accIsExecutableOffset) =
        if (S.slots.acct ⟨j, hj⟩).executable then 1 else 0 := hVal.2.2.2.1.trans hFlds.2.2.2.2.2.1
    rw [hEx] at hExRd
    exact hExRd
  obtain ⟨prop, hCpiCall, hCommOk, hLensOk, hInc0, hOutProp, hDexOut, hDexVb, hDexTr,
    hMktOut, hMktRew, hDvOut, hDvAmt, hQvOut, hQvAmt⟩ :=
    hCoreCpi sBuf.mem inv i0 i1 i2 i3 i4 i5 i6
      hBufCaller hNotReent
      (by
        rw [hInvProg]
        exact hKeyBuf 9 (by decide))
      hInvDl
      (by
        rw [hInvDp]
        have := hOff1 544 544 rfl (by decide)
        omega)
      (by
        rw [hInvDp]
        exact hD0)
      (by
        rw [hInvDp]
        exact hD1)
      hPrivValid hInfosValid hMetasRes hInvInfos ⟨_, hGeom7⟩ hInfosMetaOk
      (hExec0 6 (by decide) (by
        rw [hA6']
        exact hDvExec))
      (hExec0 7 (by decide) (by
        rw [hA7']
        exact hQvExec))
      hWr0 hWr1 hWr4 hWr5 hSg2
      hInvMl
      ⟨by
        rw [hInvMp]
        exact hM0.1,
       by
        rw [hInvMp]
        exact hM0.2.1,
       by
        rw [hInvMp]
        exact hM0.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM1.1,
       by
        rw [hInvMp]
        exact hM1.2.1,
       by
        rw [hInvMp]
        exact hM1.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM2.1,
       by
        rw [hInvMp]
        exact hM2.2.1,
       by
        rw [hInvMp]
        exact hM2.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM3.1,
       by
        rw [hInvMp]
        exact hM3.2.1,
       by
        rw [hInvMp]
        exact hM3.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM4.1,
       by
        rw [hInvMp]
        exact hM4.2.1,
       by
        rw [hInvMp]
        exact hM4.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM5.1,
       by
        rw [hInvMp]
        exact hM5.2.1,
       by
        rw [hInvMp]
        exact hM5.2.2⟩
      ⟨by
        rw [hInvMp]
        exact hM6.1,
       by
        rw [hInvMp]
        exact hM6.2.1,
       by
        rw [hInvMp]
        exact hM6.2.2⟩
      (hKeyBuf 2 (by decide)) (hKeyBuf 3 (by decide)) (hKeyBuf 4 (by decide)) (hKeyBuf 5 (by decide))
      (hKeyBuf 6 (by decide)) (hKeyBuf 7 (by decide)) (hKeyBuf 8 (by decide))
      ((hOwnBuf 2 (by decide)).trans (hA2 ▸ hDexOwn)) ((hOwnBuf 3 (by decide)).trans (hA3' ▸ hMktOwn))
      ((hOwnBuf 5 (by decide)).trans hMintOwn) ((hOwnBuf 6 (by decide)).trans (hA6' ▸ hDvOwn))
      ((hOwnBuf 7 (by decide)).trans (hA7' ▸ hQvOwn))
      hDL2 hDL3 hDL5 hDL6 hDL7
      (fun k hk => hByteAgree 2 (by decide) DexOff.size.toNat (hA2 ▸ hDexSz) k hk)
      (fun k hk => hByteAgree 3 (by decide) MktOff.size.toNat (hA3' ▸ hMktSz) k hk)
      (fun k hk => hByteAgree 5 (by decide) 82 hMintSz k hk)
      (fun k hk => hByteAgree 6 (by decide) 165 (hA6' ▸ hDvSz) k hk)
      (fun k hk => hByteAgree 7 (by decide) 165 (hA7' ▸ hQvSz) k hk)
      (by
        change sBuf.txDataAllocated ≤ MAX_TX_DATA_ALLOC
        rw [hBufAlloc]
        exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have hModeComm : cpiModeOf sBuf inv = .committed := by
    simp only [cpiModeOf, hBufLinked]
    have hLo9 := hSlotLo 9 (by decide)
    have hHi9 := hSlotHi 9 (by decide)
    have hK9 : (keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hMB : memReadBytes sBuf.mem inv.progKeyPtr 32 = pubkeyToBytes corePid := by
      rw [hInvProg, memReadBytes_32_eq_pubkeyToBytes sBuf (keyPtr (S.slots.slotPtr 9))]
      exact congrArg pubkeyToBytes (hKeyBuf 9 (by decide))
    simp [hMB]
  have hSys := sysInvokeSignedC_succeeds buf (buf + 152) 7 (buf + 560 + 56) 1 sBuf inv prop
    (ptr_ne_zero_step hBufPos) (.inr (ptr_ne_zero_step (by
      rw [hOff1 152 152 rfl (by decide)]
      omega)))
    (by decide) rfl hPrivValid hInfosValid (by simp [hBufBase])
    (by
      rw [hBufCpi]
      exact hCpiCall)
    (fun _ => hCommOk) hLensOk
    (by
      rw [hInc0, UInt64.add_zero]
      exact UInt64.le_refl _)
    (by
      rw [hInc0, UInt64.add_zero, hBufAlloc]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have hCallOk : cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0))
      (rewPdaBump cfg0.data) s = .ok () _ :=
    (hRun _ rfl).trans (bind_ok hSys (f := fun rc => SolanaM.require (rc == 0) rc))
  have hRead64Eq {m1 m2 : UInt64 → UInt8} {p : Ptr} (hFit : p.toNat + 8 < 2 ^ 64)
      (hEq : ∀ x, inSpanNat p 8 x → m1 x = m2 x) : memReadU64 m1 p = memReadU64 m2 p := by
    have h1 : ({ mem := m1 } : SvmState).readU64 p = ({ mem := m2 } : SvmState).readU64 p :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by
        unfold inSpan at hx
        unfold inSpanNat
        exact hx)
    exact h1
  have hInfoLenUnch (info : CpiAccountInfo) (hHiI : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat)
      (hMemI : info ∈ decodeCpiInfos sBuf.mem (buf + 152) 7) :
      memReadU64 prop (info.infoPtr + 16) = info.dataLen := by
    have hLenB := decodeCpiInfos_mem_dataLen sBuf.mem (buf + 152) 7 info hMemI
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hAdd := u64_add_toNat_noWrap (a := info.infoPtr) (b := 16) (by omega)
    have hEq := hRead64Eq (m1 := prop) (m2 := sBuf.mem) (p := info.infoPtr + 16) (by omega)
      (fun x hx => by
        unfold inSpanNat at hx
        apply hOutProp x
        · intro h
          have hLo := hSlotLo 2 (by decide)
          have hDP := hSlotDP 2 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 3 (by decide)
          have hDP := hSlotDP 3 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 6 (by decide)
          have hDP := hSlotDP 6 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 6)) 165 x at h
          unfold inSpan at h
          omega
        · intro h
          have hLo := hSlotLo 7 (by decide)
          have hDP := hSlotDP 7 (by decide)
          change inSpan (dataPtr (S.slots.slotPtr 7)) 165 x at h
          unfold inSpan at h
          omega)
    exact hEq.trans hLenB
  have hMemEqProp := cpiCommittedWriteback_eq_prop_of_four hModeComm hAct0 hAct1 hAct4 hAct5
    hWr0 hWr1 hWr4 hWr5
    (hInfoLenUnch i0 (by
      rw [hOff1 152 152 rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_self ..))
    (hInfoLenUnch i1 (by
      rw [hOff2 152 56 152 56 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (hInfoLenUnch i4 (by
      rw [hOff2 152 224 152 224 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    (hInfoLenUnch i5 (by
      rw [hOff2 152 280 152 280 rfl rfl (by decide)]
      omega) (by
      rw [hDecInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    hDL2 hDL3 hDL6 hDL7
    (by
      have h := hSlotDataSpan 2 (by decide)
      rw [hA2, hDexSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 3 (by decide)
      rw [hA3', hMktSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 6 (by decide)
      rw [hA6', hDvSz] at h
      exact h)
    (by
      have h := hSlotDataSpan 7 (by decide)
      rw [hA7', hQvSz] at h
      exact h)
    hOutProp
  have hPre64 (j : Nat) (hj : j < 10) (o : UInt64) (ho : o.toNat + 8 ≤ (S.slots.acct ⟨j, hj⟩).data.size) :
      memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr j) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr j) + o) := by
    have hLo := hSlotLo j hj
    have hDP := hSlotDP j hj
    have hSp := hSlotDataSpan j hj
    have hAdd := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr j)) (b := o) (by omega)
    exact hRead64Eq (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hAboveBuf x (by omega)
  refine ⟨_, prop, hCallOk, hMemEqProp,
    fun x h0 h1 h4 h5 hAb => (hOutProp x h0 h1 h4 h5).trans (hAboveBuf x hAb),
    fun x hIn h1 h2 => (hDexOut x hIn h1 h2).trans (hAboveBuf x (by
      have hLo := hSlotLo 2 (by decide)
      have hDP := hSlotDP 2 (by decide)
      unfold inSpan at hIn
      omega)),
    hDexVb.trans (congrArg (· - avail) (hPre64 2 (by decide) DexOff.vaultBalance (by
      rw [hA2, hDexSz]
      decide))),
    hDexTr.trans (congrArg (· - avail) (hPre64 2 (by decide) DexOff.totalRewards (by
      rw [hA2, hDexSz]
      decide))),
    fun x hIn h1 => (hMktOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 3 (by decide)
      have hDP := hSlotDP 3 (by decide)
      unfold inSpan at hIn
      omega)),
    hMktRew.trans (congrArg (· - avail) (hPre64 3 (by decide) MktOff.rewardAccrued (by
      rw [hA3', hMktSz]
      decide))),
    fun x hIn h1 => (hDvOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 6 (by decide)
      have hDP := hSlotDP 6 (by decide)
      unfold inSpan at hIn
      omega)),
    hDvAmt.trans (congrArg (· - avail) (hPre64 6 (by decide) 64 (by
      rw [hA6', hDvSz]
      decide))),
    fun x hIn h1 => (hQvOut x hIn h1).trans (hAboveBuf x (by
      have hLo := hSlotLo 7 (by decide)
      have hDP := hSlotDP 7 (by decide)
      unfold inSpan at hIn
      omega)),
    hQvAmt.trans (congrArg (· + avail) (hPre64 7 (by decide) 64 (by
      rw [hA7', hQvSz]
      decide))),
    hSpBuf, hBufSlot⟩

end Percolator.Reward.Proofs
