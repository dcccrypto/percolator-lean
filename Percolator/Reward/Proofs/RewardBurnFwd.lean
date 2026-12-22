import Percolator.Reward.Audit.RewardLiveness
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CryptoPda
import Percolator.Reward.Proofs.RewardHelpers
import Percolator.Reward.Proofs.RewardBurnPrep

/-!
# Percolator.Reward.Proofs.RewardBurnFwd

General forward execution proof for `RewardModule.tokenBurnSigned` (PDA-signed classic SPL
Token v1 `Burn`, op 8) under `defaultCpiHandler`. Mirrors `ConstructivePdaTransferAuto.pdaTransfer_ok`
with exact escrow debit, exact mint supply debit, 2-word memory frame, and `SlotsKept`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-- Two 8-byte SPL Burn write windows: `escrow.amount` (data+64) and `mint.supply` (data+36). -/
abbrev burnWrites (esc mint : AccountView) : UInt64 → Prop :=
  fun x => inSpan (dataPtr esc + 64) 8 x ∨ inSpan (dataPtr mint + 36) 8 x

private theorem ptr_ne_zero {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h


private theorem burn_defaultCpiHandler_ok (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (infoEsc infoMint infoAuth : CpiAccountInfo) (amt escAmt mintSup : UInt64)
    (hRes : resolveDefaultCpiInfos mem inv = some [infoEsc, infoMint, infoAuth])
    (hTok0 : memReadU64 mem inv.progKeyPtr = 0x93a165d7e1f6dd06)
    (hTok1 : memReadU64 mem (inv.progKeyPtr + 8) = 0xac79ebce46e1cbd9)
    (hTok2 : memReadU64 mem (inv.progKeyPtr + 16) = 0x91375b5fed85b41c)
    (hTok3 : memReadU64 mem (inv.progKeyPtr + 24) = 0xa900ff7e85f58c3a)
    (hDl : inv.dataLen = 9)
    (hD0 : mem inv.dataPtr = 8)
    (hD1 : memReadU64 mem (inv.dataPtr + 1) = amt)
    (hEscLen : infoEsc.dataLen = 165) (hMintLen : infoMint.dataLen = 82)
    (hWr0 : cpiCalleeIsWritable mem inv 0 infoEsc = true)
    (hWr1 : cpiCalleeIsWritable mem inv 1 infoMint = true)
    (hSig2 : cpiCalleeIsSigner mem inv 2 infoAuth = true)
    (hEscOwn : memEq32 mem infoEsc.ownerPtr inv.progKeyPtr = true)
    (hMintOwn : memEq32 mem infoMint.ownerPtr inv.progKeyPtr = true)
    (hMintInit : mem (infoMint.dataPtr + 45) = 1)
    (hEscState : mem (infoEsc.dataPtr + 108) = 1)
    (hEscNat : memReadU32 mem (infoEsc.dataPtr + 109) = 0)
    (hEscMint : memEq32 mem infoEsc.dataPtr infoMint.keyPtr = true)
    (hEscOwner : memEq32 mem (infoEsc.dataPtr + 32) infoAuth.keyPtr = true)
    (hNoDel : (memReadU32 mem (infoEsc.dataPtr + 72) == 1 &&
      memEq32 mem (infoEsc.dataPtr + 76) infoAuth.keyPtr) = false)
    (hEscAmt : memReadU64 mem (infoEsc.dataPtr + 64) = escAmt)
    (hMintSup : memReadU64 mem (infoMint.dataPtr + 36) = mintSup)
    (hLeEsc : amt ≤ escAmt) (hLeSup : amt ≤ mintSup) :
    defaultCpiHandler mem inv =
      (0, memWriteU64 (memWriteU64 mem (infoEsc.dataPtr + 64) (escAmt - amt))
        (infoMint.dataPtr + 36) (mintSup - amt)) := by
  unfold defaultCpiHandler
  rw [hRes, hTok0, hTok1, hTok2, hTok3]
  dsimp only
  rw [hDl, hD0, hD1, hEscLen, hMintLen, hWr0, hWr1, hSig2, hEscOwn, hMintOwn,
    hMintInit, hEscState, hEscNat, hEscMint, hEscOwner, hNoDel, hEscAmt, hMintSup]
  have h1 : decide (escAmt < amt) = false := decide_eq_false (UInt64.not_lt.mpr hLeEsc)
  have h2 : decide (mintSup < amt) = false := decide_eq_false (UInt64.not_lt.mpr hLeSup)
  simp [h1, h2]

private theorem burn_sysInvoke_step (buf : Ptr) (sPreInv : SvmState) (inv : CpiInvocation)
    (propMem : UInt64 → UInt8)
    (hBufNz : buf ≠ 0) (hInfNz : buf + 88 ≠ 0)
    (hInvDef : inv = decodeCpiInvocation sPreInv.mem buf (buf + 88) 3 (buf + 272 + 56) 1
      sPreInv.callerProgramId sPreInv.txDataAllocated sPreInv.callerSlotPrivileges
      sPreInv.slot sPreInv.epochStartTimestamp sPreInv.epoch sPreInv.leaderScheduleEpoch
      sPreInv.unixTimestamp sPreInv.rent sPreInv.callerSlotOrigDataLens)
    (hPrivValid : cpiPrivilegesValid sPreInv.mem inv = true)
    (hInfosValid : cpiAccountInfosValid sPreInv.mem inv = true)
    (hBaseNone : sPreInv.cpiBaselineMem = none)
    (hCall : sPreInv.cpiHandler sPreInv.mem inv = (0, propMem))
    (hModeDirect : cpiModeOf sPreInv inv = .direct)
    (hLensValid : cpiDataLensValid sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = true)
    (hDataInc0 : cpiTotalDataIncrease sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = 0)
    (hTxAlloc : sPreInv.txDataAllocated = 0) :
    ∃ t, (do
        let rc ← sysInvokeSignedC buf (buf + 88) 3 (buf + 272 + 56) 1
        SolanaM.require (rc == 0) rc) sPreInv = .ok () t ∧
      (∀ a, t.mem a = if ((cpiActiveInfos sPreInv.mem inv).filterMap
          (cpiWriteWindowOf sPreInv.mem propMem inv · (cpiModeOf sPreInv inv))).any (·.contains a)
        then propMem a else sPreInv.mem a) ∧
      t.callerSlotPrivileges = sPreInv.callerSlotPrivileges ∧
      t.callerSlotOrigDataLens = sPreInv.callerSlotOrigDataLens ∧
      t.stackSp = sPreInv.stackSp ∧ t.slot = sPreInv.slot := by
  have hSys := sysInvokeSignedC_succeeds buf (buf + 88) 3 (buf + 272 + 56) 1 sPreInv inv propMem
    hBufNz (.inr hInfNz) (by decide)
    hInvDef hPrivValid hInfosValid (by simp [hBaseNone]) hCall
    (by
      intro h
      rw [hModeDirect] at h
      cases h)
    hLensValid
    (by
      rw [hDataInc0, UInt64.add_zero]
      exact UInt64.le_refl _)
    (by
      rw [hDataInc0, UInt64.add_zero, hTxAlloc]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  have hBind := bind_ok hSys (f := fun rc => SolanaM.require (rc == 0) rc)
  exact ⟨_, hBind, fun _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem burn_propMem_lens {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iEsc iMint iAuth : Fin ms.length} {sPreInv : SvmState} {buf amt : UInt64}
    {infoEsc infoMint infoAuth : CpiAccountInfo} {inv : CpiInvocation}
    (hNeEM : iEsc ≠ iMint)
    (hEscSz : (S.slots.acct iEsc).data.size = 165) (hMintSz : (S.slots.acct iMint).data.size = 82)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hAbovePre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPreInv.mem x = S.slots.sPre.mem x)
    (hInvInfos : inv.infos = [infoEsc, infoMint, infoAuth])
    (hDecInfos : decodeCpiInfos sPreInv.mem (buf + 88) 3 = [infoEsc, infoMint, infoAuth])
    (hIE : infoEsc.dataPtr = dataPtr (S.slots.slotPtr iEsc.val) ∧
      infoEsc.lamportsPtr = S.slots.slotPtr iEsc.val + ABI.accLamportsOffset ∧ infoEsc.dataLen = 165)
    (hIM : infoMint.dataPtr = dataPtr (S.slots.slotPtr iMint.val) ∧
      infoMint.lamportsPtr = S.slots.slotPtr iMint.val + ABI.accLamportsOffset ∧ infoMint.dataLen = 82)
    (hIA : infoAuth.lamportsPtr = S.slots.slotPtr iAuth.val + ABI.accLamportsOffset ∧
      infoAuth.dataLen = UInt64.ofNat (S.slots.acct iAuth).data.size)
    (hEscWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoEsc = true)
    (hMintWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoMint = true)
    (hAuthNotWr : cpiMetaAllowsWrite sPreInv.mem inv infoAuth = false)
    (hEscOwnEq : memEq32 sPreInv.mem infoEsc.ownerPtr inv.progKeyPtr = true)
    (hMintOwnEq : memEq32 sPreInv.mem infoMint.ownerPtr inv.progKeyPtr = true) :
    let propMem := memWriteU64 (memWriteU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64)
        ((S.slots.acct iEsc).splAmount - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (splMintSupply (S.slots.acct iMint).data - amt)
    spansDisjoint (dataPtr (S.slots.slotPtr iEsc.val) + 64) 8 (dataPtr (S.slots.slotPtr iMint.val) + 36) 8 ∧
    (∀ x, ¬ burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val) x → propMem x = sPreInv.mem x) ∧
    (∀ info, (info = infoEsc ∨ info = infoMint ∨ info = infoAuth) →
      memReadU64 propMem (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 propMem (info.lamportsPtr + 8) = info.dataLen) ∧
    cpiTotalDataIncrease sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = 0 ∧
    cpiDataLensValid sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = true := by
  dsimp only
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := by omega
  have hLoGtSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv64 {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hhi : p.toNat + 8 < 2 ^ 64) :
      sPreInv.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange (Nat.le_of_lt hhi) fun x hx => hAbovePre x (by
      unfold inSpan at hx
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega)
  have hDataPtrN (j : Fin ms.length) :
      (dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88 ∧
      ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j.val).toNat ∧
      (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    exact ⟨u64_add_ofNat_toNat_noWrap (k := 88) (by omega), hI.1, by omega⟩
  have hEscDataN := hDataPtrN iEsc
  have hMintDataN := hDataPtrN iMint
  let escAmt := (S.slots.acct iEsc).splAmount
  let mintSup := splMintSupply (S.slots.acct iMint).data
  let propMem : UInt64 → UInt8 :=
    memWriteU64 (memWriteU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)
  have hEsc64N : (dataPtr (S.slots.slotPtr iEsc.val) + 64).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hMint36N : (dataPtr (S.slots.slotPtr iMint.val) + 36).toNat = (dataPtr (S.slots.slotPtr iMint.val)).toNat + 36 :=
    u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  have hDisjEM : spansDisjoint (dataPtr (S.slots.slotPtr iEsc.val) + 64) 8
      (dataPtr (S.slots.slotPtr iMint.val) + 36) 8 := by
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have h170 : (170 : UInt64).toNat = 170 := rfl
    have hSep := S.slotSpanDisjoint (wi := 253) (wj := 170) hNeEM
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hEscSz, h253]
        omega))
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hMintSz, h170]
        omega))
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold spansDisjoint at hSep ⊢
    omega
  have hPropOut : ∀ x, ¬ burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val) x →
      propMem x = sPreInv.mem x := fun x hx => by
    have hNotE : ¬ inSpan (dataPtr (S.slots.slotPtr iEsc.val) + 64) 8 x := fun h => hx (.inl h)
    have hNotM : ¬ inSpan (dataPtr (S.slots.slotPtr iMint.val) + 36) 8 x := fun h => hx (.inr h)
    dsimp only [propMem]
    rw [memWriteU64_outside _ _ _ _ (by omega) hNotM,
        memWriteU64_outside _ _ _ _ (by omega) hNotE]
  have hPropInfoLen (p : Ptr) (hp : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
      memReadU64 propMem p = memReadU64 sPreInv.mem p := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    let sP : SvmState := { sPreInv with mem := propMem }
    change memReadU64 sP.mem p = memReadU64 sPreInv.mem p
    rw [memReadU64_eq_readU64, memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hPropOut x (by
      unfold inSpan at hx
      rintro (hE | hM)
      · unfold inSpan at hE
        omega
      · unfold inSpan at hM
        omega)
  have hInfoLenEq (info : CpiAccountInfo)
      (hMem : info = infoEsc ∨ info = infoMint ∨ info = infoAuth) :
      memReadU64 propMem (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 propMem (info.lamportsPtr + 8) = info.dataLen := by
    have hSlotLen (j : Fin ms.length) (hLP : info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset)
        (hDL : info.dataLen = UInt64.ofNat (S.slots.acct j).data.size) :
        memReadU64 propMem (info.lamportsPtr + 8) = info.dataLen := by
      have hI := S.slots.slot_info (S.nonDup j)
      dsimp only at hI
      have hLP8 : info.lamportsPtr + 8 = S.slots.slotPtr j.val + ABI.accDataLenOffset := by
        rw [hLP, UInt64.add_assoc]
        rfl
      have hDlN : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hEq : memReadU64 propMem (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
          sPreInv.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) := by
        let sP : SvmState := { sPreInv with mem := propMem }
        change memReadU64 sP.mem (S.slots.slotPtr j.val + ABI.accDataLenOffset) = _
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hPropOut x (by
          unfold inSpan at hx
          rintro (hE | hM)
          · unfold inSpan at hE
            by_cases hj : j = iEsc
            · subst hj
              omega
            · have hInJ : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
                unfold inSlotFull inSpanNat
                omega
              have hInE : inSlotFull (S.slots.slotPtr iEsc.val) (S.slots.acct iEsc).data.size x := by
                unfold inSlotFull inSpanNat
                rw [hEscSz]
                omega
              exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
                iEsc.isLt j.isLt (fun h => hj (Fin.ext h.symm))
                (S.slots.hNonDup iEsc (S.nonDup iEsc)) (S.slots.hNonDup j (S.nonDup j)) hInJ hInE
          · unfold inSpan at hM
            by_cases hj : j = iMint
            · subst hj
              omega
            · have hInJ : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
                unfold inSlotFull inSpanNat
                omega
              have hInM : inSlotFull (S.slots.slotPtr iMint.val) (S.slots.acct iMint).data.size x := by
                unfold inSlotFull inSpanNat
                rw [hMintSz]
                omega
              exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
                iMint.isLt j.isLt (fun h => hj (Fin.ext h.symm))
                (S.slots.hNonDup iMint (S.nonDup iMint)) (S.slots.hNonDup j (S.nonDup j)) hInJ hInM)
      rw [hLP8, hEq, hAbv64 (by omega) (by omega), (S.facts j.val j.isLt).dataLen, hDL]
    have hDecInf := hDecInfos
    have hPtr2 : buf + 88 + 56 + 56 = buf + 88 + 112 := by
      apply UInt64.toNat_inj.mp
      have h1 : (buf + 88 + 56 + 56).toNat = buf.toNat + 200 := add_abc_lt' 88 56 56 hBufLim (by decide)
      have h2 : (buf + 88 + 112).toNat = buf.toNat + 200 := add_ab_lt' 88 112 hBufLim (by decide)
      rw [h1, h2]
    simp only [decodeCpiInfos, hPtr2, List.cons.injEq, and_true] at hDecInf
    rcases hMem with rfl | rfl | rfl
    · have hD := congrArg CpiAccountInfo.dataLen hDecInf.1
      have hP := congrArg CpiAccountInfo.infoPtr hDecInf.1
      have h16 : (buf + 88 + 16).toNat = buf.toNat + 104 := add_ab_lt' 88 16 hBufLim (by decide)
      refine ⟨?_, hSlotLen iEsc hIE.2.1 (by
        rw [hEscSz, hIE.2.2]
        rfl)⟩
      rw [← hP]
      exact (hPropInfoLen (buf + 88 + 16) (by omega)).trans hD
    · have hD := congrArg CpiAccountInfo.dataLen hDecInf.2.1
      have hP := congrArg CpiAccountInfo.infoPtr hDecInf.2.1
      have h16 : (buf + 88 + 56 + 16).toNat = buf.toNat + 160 := add_abc_lt' 88 56 16 hBufLim (by decide)
      refine ⟨?_, hSlotLen iMint hIM.2.1 (by
        rw [hMintSz, hIM.2.2]
        rfl)⟩
      rw [← hP]
      exact (hPropInfoLen (buf + 88 + 56 + 16) (by omega)).trans hD
    · have hD := congrArg CpiAccountInfo.dataLen hDecInf.2.2
      have hP := congrArg CpiAccountInfo.infoPtr hDecInf.2.2
      have h16 : (buf + 88 + 112 + 16).toNat = buf.toNat + 216 := add_abc_lt' 88 112 16 hBufLim (by decide)
      refine ⟨?_, hSlotLen iAuth hIA.1 hIA.2⟩
      rw [← hP]
      exact (hPropInfoLen (buf + 88 + 112 + 16) (by omega)).trans hD
  have hDataInc0 : cpiTotalDataIncrease sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = 0 :=
    cpiNoGrowth sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) fun info hm => by
      have hMem := cpiActiveInfos_mem hm
      rw [hInvInfos] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      exact (hInfoLenEq info hMem).1
  have hLensValid : cpiDataLensValid sPreInv.mem propMem inv (cpiActiveInfos sPreInv.mem inv) = true := by
    have hOrigSlot (j : Fin ms.length) (info : CpiAccountInfo)
        (hLP : info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset)
        (hDL : info.dataLen = UInt64.ofNat (S.slots.acct j).data.size) :
        memReadU64 sPreInv.mem (info.lamportsPtr + 8) = info.dataLen := by
      have hI := S.slots.slot_info (S.nonDup j)
      dsimp only at hI
      have hLP8 : info.lamportsPtr + 8 = S.slots.slotPtr j.val + ABI.accDataLenOffset := by
        rw [hLP, UInt64.add_assoc]
        rfl
      have hDlN : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      rw [hLP8, memReadU64_eq_readU64, hAbv64 (by omega) (by omega), (S.facts j.val j.isLt).dataLen, hDL]
    apply cpiDataLensValid_active
    unfold cpiDataLensValid
    rw [hInvInfos]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hEscWrAllows, hEscOwnEq,
      hMintWrAllows, hMintOwnEq, hAuthNotWr, Bool.not_true, Bool.not_false, Bool.or_self,
      Bool.true_or, ↓reduceIte, Bool.false_eq_true]
    have hLE := hInfoLenEq infoEsc (.inl rfl)
    have hLM := hInfoLenEq infoMint (.inr (.inl rfl))
    have hOE := hOrigSlot iEsc infoEsc hIE.2.1 (by
      rw [hEscSz, hIE.2.2]
      rfl)
    have hOM := hOrigSlot iMint infoMint hIM.2.1 (by
      rw [hMintSz, hIM.2.2]
      rfl)
    rw [hLE.1, hLE.2, hOE, hLM.1, hLM.2, hOM, hIE.2.2, hIM.2.2]
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have h82 : (82 : UInt64).toNat = 82 := rfl
    have hLe1 : ((165 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN) := UInt64.le_iff_toNat_le.mpr (by omega)
    have hLe2 : ((82 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN) := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, and_true]
    exact ⟨⟨⟨hLe1, Nat.le_add_right _ _⟩, hLe1⟩, ⟨⟨hLe2, Nat.le_add_right _ _⟩, hLe2⟩⟩
  exact ⟨hDisjEM, hPropOut, hInfoLenEq, hDataInc0, hLensValid⟩

private theorem burn_writeback_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iEsc iMint iAuth : Fin ms.length} {sPreInv : SvmState} {buf amt : UInt64}
    {infoEsc infoMint infoAuth : CpiAccountInfo} {inv : CpiInvocation}
    (hNeEM : iEsc ≠ iMint)
    (hEscSz : (S.slots.acct iEsc).data.size = 165) (hMintSz : (S.slots.acct iMint).data.size = 82)
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hAbovePre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPreInv.mem x = S.slots.sPre.mem x)
    (hPrivPre : sPreInv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrigPre : sPreInv.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hBaseNone : sPreInv.cpiBaselineMem = none) (hLinkedNil : sPreInv.linkedCalleeProgs = [])
    (hTxAlloc : sPreInv.txDataAllocated = 0)
    (hInvDef : inv = decodeCpiInvocation sPreInv.mem buf (buf + 88) 3 (buf + 272 + 56) 1
      sPreInv.callerProgramId sPreInv.txDataAllocated sPreInv.callerSlotPrivileges
      sPreInv.slot sPreInv.epochStartTimestamp sPreInv.epoch sPreInv.leaderScheduleEpoch
      sPreInv.unixTimestamp sPreInv.rent sPreInv.callerSlotOrigDataLens)
    (hInvInfos : inv.infos = [infoEsc, infoMint, infoAuth])
    (hDecInfos : decodeCpiInfos sPreInv.mem (buf + 88) 3 = [infoEsc, infoMint, infoAuth])
    (hIE : infoEsc.dataPtr = dataPtr (S.slots.slotPtr iEsc.val) ∧
      infoEsc.lamportsPtr = S.slots.slotPtr iEsc.val + ABI.accLamportsOffset ∧ infoEsc.dataLen = 165)
    (hIM : infoMint.dataPtr = dataPtr (S.slots.slotPtr iMint.val) ∧
      infoMint.lamportsPtr = S.slots.slotPtr iMint.val + ABI.accLamportsOffset ∧ infoMint.dataLen = 82)
    (hIA : infoAuth.lamportsPtr = S.slots.slotPtr iAuth.val + ABI.accLamportsOffset ∧
      infoAuth.dataLen = UInt64.ofNat (S.slots.acct iAuth).data.size)
    (hPrivValid : cpiPrivilegesValid sPreInv.mem inv = true)
    (hInfosValid : cpiAccountInfosValid sPreInv.mem inv = true)
    (hActEsc : infoEsc ∈ cpiActiveInfos sPreInv.mem inv)
    (hActMint : infoMint ∈ cpiActiveInfos sPreInv.mem inv)
    (hEscWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoEsc = true)
    (hMintWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoMint = true)
    (hAuthNotWr : cpiMetaAllowsWrite sPreInv.mem inv infoAuth = false)
    (hEscOwnEq : memEq32 sPreInv.mem infoEsc.ownerPtr inv.progKeyPtr = true)
    (hMintOwnEq : memEq32 sPreInv.mem infoMint.ownerPtr inv.progKeyPtr = true)
    (hCall : sPreInv.cpiHandler sPreInv.mem inv = (0,
      memWriteU64 (memWriteU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64)
          ((S.slots.acct iEsc).splAmount - amt))
        (dataPtr (S.slots.slotPtr iMint.val) + 36)
        (splMintSupply (S.slots.acct iMint).data - amt))) :
    ∃ t, (do
        let rc ← sysInvokeSignedC buf (buf + 88) 3 (buf + 272 + 56) 1
        SolanaM.require (rc == 0) rc) sPreInv = .ok () t ∧
      t.readU64 (dataPtr (S.slots.slotPtr iEsc.val) + 64) = (S.slots.acct iEsc).splAmount - amt ∧
      t.readU64 (dataPtr (S.slots.slotPtr iMint.val) + 36) = splMintSupply (S.slots.acct iMint).data - amt ∧
      MemStackOr S.slots.sPre t (burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val)) ∧
      SlotsKept S.slots.sPre t ∧ t.stackSp = sPreInv.stackSp ∧ t.slot = sPreInv.slot := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := by omega
  have hDataPtrN (j : Fin ms.length) :
      (dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88 ∧
      (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    exact ⟨u64_add_ofNat_toNat_noWrap (k := 88) (by omega), by omega⟩
  have hEscDataN := hDataPtrN iEsc
  have hMintDataN := hDataPtrN iMint
  let escAmt := (S.slots.acct iEsc).splAmount
  let mintSup := splMintSupply (S.slots.acct iMint).data
  let propMem : UInt64 → UInt8 :=
    memWriteU64 (memWriteU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)
  have hEsc64N : (dataPtr (S.slots.slotPtr iEsc.val) + 64).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hMint36N : (dataPtr (S.slots.slotPtr iMint.val) + 36).toNat = (dataPtr (S.slots.slotPtr iMint.val)).toNat + 36 :=
    u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  obtain ⟨hDisjEM, hPropOut, hInfoLenEq, hDataInc0, hLensValid⟩ :=
    burn_propMem_lens S (iEsc := iEsc) (iMint := iMint) (iAuth := iAuth) (amt := amt) hNeEM hEscSz hMintSz
      hBufHi hAbovePre hInvInfos hDecInfos hIE hIM hIA
      hEscWrAllows hMintWrAllows hAuthNotWr hEscOwnEq hMintOwnEq
  have hModeDirect : cpiModeOf sPreInv inv = .direct := by
    unfold cpiModeOf
    rw [hLinkedNil]
    rfl
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := add_k_lt' 88 hBufLim (by decide)
  obtain ⟨t, hK, hTMem, hTPriv, hTOrig, hTSp, hTSlot⟩ :=
    burn_sysInvoke_step buf sPreInv inv propMem (ptr_ne_zero hBufPos) (ptr_ne_zero (by omega))
      hInvDef hPrivValid hInfosValid hBaseNone hCall hModeDirect hLensValid hDataInc0 hTxAlloc
  have hMemEqProp : ∀ a, t.mem a = propMem a := fun a => by
    rw [hTMem a]
    by_cases hIn : burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val) a
    · have hWin : ((cpiActiveInfos sPreInv.mem inv).filterMap
          (cpiWriteWindowOf sPreInv.mem propMem inv · (cpiModeOf sPreInv inv))).any (·.contains a) = true := by
        rw [List.any_eq_true]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rcases hIn with hE | hM
        · unfold inSpan at hE
          have hW : ∃ w, cpiWriteWindowOf sPreInv.mem propMem inv infoEsc (cpiModeOf sPreInv inv) = some w ∧
              w.contains a = true := by
            unfold cpiWriteWindowOf
            rw [hModeDirect, hEscWrAllows, hEscOwnEq]
            refine ⟨_, rfl, ?_⟩
            unfold CpiWriteWindow.contains
            rw [(hInfoLenEq infoEsc (.inl rfl)).1, hIE.1, hIE.2.2]
            have hW165 : cpiWritebackDataLen 165 165 = 165 := by decide
            rw [hW165]
            have hInD : a - dataPtr (S.slots.slotPtr iEsc.val) < 165 := by
              rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
              have h165 : (165 : UInt64).toNat = 165 := rfl
              omega
            simp [hInD]
          obtain ⟨w, hw, hwc⟩ := hW
          exact ⟨w, List.mem_filterMap.mpr ⟨infoEsc, hActEsc, hw⟩, hwc⟩
        · unfold inSpan at hM
          have hW : ∃ w, cpiWriteWindowOf sPreInv.mem propMem inv infoMint (cpiModeOf sPreInv inv) = some w ∧
              w.contains a = true := by
            unfold cpiWriteWindowOf
            rw [hModeDirect, hMintWrAllows, hMintOwnEq]
            refine ⟨_, rfl, ?_⟩
            unfold CpiWriteWindow.contains
            rw [(hInfoLenEq infoMint (.inr (.inl rfl))).1, hIM.1, hIM.2.2]
            have hW82 : cpiWritebackDataLen 82 82 = 82 := by decide
            rw [hW82]
            have hInD : a - dataPtr (S.slots.slotPtr iMint.val) < 82 := by
              rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
              have h82 : (82 : UInt64).toNat = 82 := rfl
              omega
            simp [hInD]
          obtain ⟨w, hw, hwc⟩ := hW
          exact ⟨w, List.mem_filterMap.mpr ⟨infoMint, hActMint, hw⟩, hwc⟩
      simp only [hWin, ↓reduceIte]
    · have hOut := hPropOut a hIn
      change propMem a = sPreInv.mem a at hOut
      rw [hOut]
      split
      · rfl
      · rfl
  have hPropEqWrite : propMem =
      (SvmState.writeU64 (SvmState.writeU64 sPreInv (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
        (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)).mem := by
    dsimp only [propMem]
    rw [memWriteU64_eq_writeU64_fun sPreInv, memWriteU64_eq_writeU64_fun]
  have hEscPost : t.readU64 (dataPtr (S.slots.slotPtr iEsc.val) + 64) = escAmt - amt := by
    let sW := SvmState.writeU64 (SvmState.writeU64 sPreInv (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)
    have hEqP : t.readU64 (dataPtr (S.slots.slotPtr iEsc.val) + 64) =
        sW.readU64 (dataPtr (S.slots.slotPtr iEsc.val) + 64) :=
      readU64_eq_of_memEqRange (by omega) (fun x _ => (hMemEqProp x).trans (congrFun hPropEqWrite x))
    rw [hEqP]
    dsimp only [sW]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (spansDisjoint_symm hDisjEM)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hMintPost : t.readU64 (dataPtr (S.slots.slotPtr iMint.val) + 36) = mintSup - amt := by
    let sW := SvmState.writeU64 (SvmState.writeU64 sPreInv (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)
    have hEqP : t.readU64 (dataPtr (S.slots.slotPtr iMint.val) + 36) =
        sW.readU64 (dataPtr (S.slots.slotPtr iMint.val) + 36) :=
      readU64_eq_of_memEqRange (by omega) (fun x _ => (hMemEqProp x).trans (congrFun hPropEqWrite x))
    rw [hEqP]
    dsimp only [sW]
    exact SvmState.readU64_writeU64_same _ _ _
  have hFrame : MemStackOr S.slots.sPre t (burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val)) := by
    intro x hx
    have hNotLt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt (fun h => hx (.inl h))
    have hNotBw : ¬ burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val) x := fun h => hx (.inr h)
    exact (hMemEqProp x).trans ((hPropOut x hNotBw).trans (hAbovePre x hNotLt))
  exact ⟨t, hK, hEscPost, hMintPost, hFrame, ⟨hTPriv.trans hPrivPre, hTOrig.trans hOrigPre⟩, hTSp, hTSlot⟩

/-- General forward execution theorem for `RewardModule.tokenBurnSigned` (SPL Token v1 `Burn`,
    op 8) on any serialized `LocalTxSetup` after a stack-only prefix step. -/
theorem pdaBurn_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iTok iEsc iMint iAuth iCfg : Fin ms.length} {amt : UInt64} {bump : UInt8}
    {s : SvmState}
    (hNeEM : iEsc ≠ iMint) (hNeEA : iEsc ≠ iAuth) (hNeMA : iMint ≠ iAuth)
    (hTokKey : S.slots.key iTok = splTokenProgId)
    (hWrEsc : metaIsWritable ms (S.slots.key iEsc) = true)
    (hWrMint : metaIsWritable ms (S.slots.key iMint) = true)
    (hEscReady : RewSplSrcReady (S.slots.acct iEsc) (S.slots.key iMint) (S.slots.key iAuth))
    (hMintReady : RewSplMintReady (S.slots.acct iMint) (splMintDecimals (S.slots.acct iMint).data))
    (hEscAmt : amt ≤ (S.slots.acct iEsc).splAmount)
    (hMintSup : amt ≤ splMintSupply (S.slots.acct iMint).data)
    (hPda : RewPdaReady (S.slots.key iCfg) (S.slots.key iAuth) pid bump)
    (hPlain : PlainStep S.slots.sPre s)
    (hStack : MemStackOr S.slots.sPre s (fun _ => False))
    (hRoom : StackRoom s 345) :
    ∃ t,
      tokenBurnSigned (S.slots.slotPtr iTok.val) (S.slots.slotPtr iEsc.val)
        (S.slots.slotPtr iMint.val) (S.slots.slotPtr iAuth.val) amt
        (keyPtr (S.slots.slotPtr iCfg.val)) bump s = .ok () t ∧
      t.readU64 (dataPtr (S.slots.slotPtr iEsc.val) + 64) =
        (S.slots.acct iEsc).splAmount - amt ∧
      t.readU64 (dataPtr (S.slots.slotPtr iMint.val) + 36) =
        splMintSupply (S.slots.acct iMint).data - amt ∧
      MemStackOr S.slots.sPre t (burnWrites (S.slots.slotPtr iEsc.val) (S.slots.slotPtr iMint.val)) ∧
      SlotsKept S.slots.sPre t ∧ t.stackSp.toNat = s.stackSp.toNat - 344 ∧ t.slot = S.slots.sPre.slot := by
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hEscOwn, hEscSz, _, hEscExec, hEscState, hEscMint, hEscNat, hEscAuth, hEscNoDel⟩ := hEscReady
  obtain ⟨hMintOwn, hMintSz, _, hMintExec, hMintInit, _⟩ := hMintReady
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  have hBufN : (s.stackSp - 344).toNat = s.stackSp.toNat - 344 :=
    u64_sub_toNat_noWrap (by
      change 344 ≤ s.stackSp.toNat
      omega)
  have hInfoEsc := S.slots.slot_info (S.nonDup iEsc)
  have hInfoMint := S.slots.slot_info (S.nonDup iMint)
  have hInfoAuth := S.slots.slot_info (S.nonDup iAuth)
  have hInfoTok := S.slots.slot_info (S.nonDup iTok)
  have hInfoCfg := S.slots.slot_info (S.nonDup iCfg)
  dsimp only at hInfoEsc hInfoMint hInfoAuth hInfoTok hInfoCfg
  obtain ⟨sPreInv, P⟩ := tokenBurnSigned_build_prefix
    (tok := S.slots.slotPtr iTok.val) (esc := S.slots.slotPtr iEsc.val)
    (mint := S.slots.slotPtr iMint.val) (auth := S.slots.slotPtr iAuth.val)
    (cfg := S.slots.slotPtr iCfg.val) (amt := amt) (bump := bump)
    hInfoEsc.1 (by omega) hInfoMint.1 (by omega) hInfoAuth.1 (by omega) hRoom
  generalize hBufDef : s.stackSp - 344 = buf at hBufN P
  have hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have hBufPos : 0 < buf.toNat := by omega
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hAbovePre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPreInv.mem x = S.slots.sPre.mem x := fun x hx =>
    (P.outside x (fun h => by
      unfold inSpanNat at h
      omega)).trans (hStack x (fun h => by
        rcases h with hLt | hF
        · omega
        · exact hF))
  have hMetaPre : PlainStep S.slots.sPre sPreInv := by
    obtain ⟨_, _, rfl⟩ := hPlain
    obtain ⟨_, _, rfl⟩ := P.plain
    exact ⟨_, _, rfl⟩
  have hCpiMeta := hMetaPre.cpiMeta
  have hHand : sPreInv.cpiHandler = defaultCpiHandler := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  have hCallerPre : sPreInv.callerProgramId = S.slots.sPre.callerProgramId := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  have hTxAlloc : sPreInv.txDataAllocated = 0 := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  have hBaseNone : sPreInv.cpiBaselineMem = none := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  have hLinkedNil : sPreInv.linkedCalleeProgs = [] := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  have hPrivPre : sPreInv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hCpiMeta.1
  have hOrigPre : sPreInv.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := hCpiMeta.2.1
  have hSlotPre : sPreInv.slot = S.slots.sPre.slot := by
    obtain ⟨_, _, rfl⟩ := hMetaPre
    rfl
  let inv := decodeCpiInvocation sPreInv.mem buf (buf + 88) 3 (buf + 272 + 56) 1
    sPreInv.callerProgramId sPreInv.txDataAllocated sPreInv.callerSlotPrivileges
    sPreInv.slot sPreInv.epochStartTimestamp sPreInv.epoch sPreInv.leaderScheduleEpoch
    sPreInv.unixTimestamp sPreInv.rent sPreInv.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = keyPtr (S.slots.slotPtr iTok.val) := by
    simpa [inv, decodeCpiInvocation, memReadU64_eq_readU64] using P.ixProg
  have hInvMp : inv.metasPtr = buf + 40 := by
    simpa [inv, decodeCpiInvocation, memReadU64_eq_readU64] using P.ixMp
  have hInvMl : inv.metasLen = 3 := by
    simpa [inv, decodeCpiInvocation, memReadU64_eq_readU64] using P.ixMl
  have hInvDp : inv.dataPtr = buf + 256 := by
    simpa [inv, decodeCpiInvocation, memReadU64_eq_readU64] using P.ixDp
  have hInvDl : inv.dataLen = 9 := by
    simpa [inv, decodeCpiInvocation, memReadU64_eq_readU64] using P.ixDl
  have hInvMetas : decodeCpiMetas sPreInv.mem inv.metasPtr inv.metasLen.toNat =
      [⟨keyPtr (S.slots.slotPtr iEsc.val), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr iMint.val), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr iAuth.val), false, true⟩] := by
    rw [hInvMp, hInvMl]
    have h3n : (3 : UInt64).toNat = 3 := rfl
    rw [h3n]
    have h16_16 : buf + 40 + 16 + 16 = buf + 40 + 32 := by
      apply UInt64.toNat_inj.mp
      have h1 : (buf + 40 + 16 + 16).toNat = buf.toNat + 72 := add_abc_lt' 40 16 16 hBufLim (by decide)
      have h2 : (buf + 40 + 32).toNat = buf.toNat + 72 := add_ab_lt' 40 32 hBufLim (by decide)
      rw [h1, h2]
    simp only [decodeCpiMetas, memReadU64_eq_readU64, h16_16]
    rw [P.m0K, P.m0W, P.m0S, P.m1K, P.m1W, P.m1S, P.m2K, P.m2W, P.m2S]
    rfl
  have hSlotHdr (j : Fin ms.length) :
      s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (S.slots.acct j).data.size ∧
      s.mem (S.slots.slotPtr j.val + ABI.accIsSignerOffset) =
        S.slots.sPre.mem (S.slots.slotPtr j.val + ABI.accIsSignerOffset) ∧
      s.mem (S.slots.slotPtr j.val + ABI.accIsWritableOffset) =
        S.slots.sPre.mem (S.slots.slotPtr j.val + ABI.accIsWritableOffset) := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    have hAbv (p : Ptr) (hp : ACC_MEM_LO.toNat ≤ p.toNat) : s.mem p = S.slots.sPre.mem p :=
      hStack p (fun h => by
        rcases h with hLt | hF
        · omega
        · exact hF)
    have hDlN : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hSigN : (S.slots.slotPtr j.val + ABI.accIsSignerOffset).toNat = (S.slots.slotPtr j.val).toNat + 1 :=
      u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    have hWrN : (S.slots.slotPtr j.val + ABI.accIsWritableOffset).toNat = (S.slots.slotPtr j.val).toNat + 2 :=
      u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
    have hDlEq : s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAbv x (by omega))
    exact ⟨hDlEq.trans (S.facts j.val j.isLt).dataLen, hAbv _ (by omega), hAbv _ (by omega)⟩
  let infoEsc : CpiAccountInfo :=
    { infoPtr := buf + 88, keyPtr := keyPtr (S.slots.slotPtr iEsc.val),
      lamportsPtr := S.slots.slotPtr iEsc.val + ABI.accLamportsOffset,
      dataLen := 165, dataPtr := dataPtr (S.slots.slotPtr iEsc.val),
      ownerPtr := ownerPtr (S.slots.slotPtr iEsc.val),
      isSigner := S.slots.sPre.mem (S.slots.slotPtr iEsc.val + ABI.accIsSignerOffset) != 0,
      isWritable := S.slots.sPre.mem (S.slots.slotPtr iEsc.val + ABI.accIsWritableOffset) != 0 }
  let infoMint : CpiAccountInfo :=
    { infoPtr := buf + 88 + 56, keyPtr := keyPtr (S.slots.slotPtr iMint.val),
      lamportsPtr := S.slots.slotPtr iMint.val + ABI.accLamportsOffset,
      dataLen := 82, dataPtr := dataPtr (S.slots.slotPtr iMint.val),
      ownerPtr := ownerPtr (S.slots.slotPtr iMint.val),
      isSigner := S.slots.sPre.mem (S.slots.slotPtr iMint.val + ABI.accIsSignerOffset) != 0,
      isWritable := S.slots.sPre.mem (S.slots.slotPtr iMint.val + ABI.accIsWritableOffset) != 0 }
  let infoAuth : CpiAccountInfo :=
    { infoPtr := buf + 88 + 112, keyPtr := keyPtr (S.slots.slotPtr iAuth.val),
      lamportsPtr := S.slots.slotPtr iAuth.val + ABI.accLamportsOffset,
      dataLen := UInt64.ofNat (S.slots.acct iAuth).data.size,
      dataPtr := dataPtr (S.slots.slotPtr iAuth.val),
      ownerPtr := ownerPtr (S.slots.slotPtr iAuth.val),
      isSigner := S.slots.sPre.mem (S.slots.slotPtr iAuth.val + ABI.accIsSignerOffset) != 0,
      isWritable := S.slots.sPre.mem (S.slots.slotPtr iAuth.val + ABI.accIsWritableOffset) != 0 }
  have hInvInfos : inv.infos = [infoEsc, infoMint, infoAuth] := by
    have hE := hSlotHdr iEsc
    have hM := hSlotHdr iMint
    have hA := hSlotHdr iAuth
    have hInf := P.infos
    rw [hE.1, hE.2.1, hE.2.2, hM.1, hM.2.1, hM.2.2, hA.1, hA.2.1, hA.2.2, hEscSz, hMintSz] at hInf
    exact hInf
  -- Memory read helpers above `STACK_MEM_HI`
  have hF_Esc := S.facts iEsc.val iEsc.isLt
  have hF_Mint := S.facts iMint.val iMint.isLt
  have hF_Auth := S.facts iAuth.val iAuth.isLt
  have hF_Tok := S.facts iTok.val iTok.isLt
  have hF_Cfg := S.facts iCfg.val iCfg.isLt
  have hKeyPtrN (j : Fin ms.length) :
      (keyPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 8 ∧
      (keyPtr (S.slots.slotPtr j.val)).toNat + 32 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    have h1 : (keyPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ⟨h1, by omega⟩
  have hOwnPtrN (j : Fin ms.length) :
      (ownerPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 40 ∧
      (ownerPtr (S.slots.slotPtr j.val)).toNat + 32 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    have h1 : (ownerPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    exact ⟨h1, by omega⟩
  have hDataPtrN (j : Fin ms.length) :
      (dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88 := by
    have hI := S.slots.slot_info (S.nonDup j)
    dsimp only at hI
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hAbv64 {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
      sPreInv.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange hnw (fun x hx => by
      unfold inSpan at hx
      exact hAbovePre x (by omega))
  have hAbv32u {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 4 ≤ 2 ^ 64) :
      sPreInv.readU32 p = S.slots.sPre.readU32 p :=
    readU32_eq_of_memEqRange hnw (fun x hx => by
      unfold inSpan at hx
      exact hAbovePre x (by omega))
  have hAbv32 {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 32 < 2 ^ 64) :
      readPubkey sPreInv p = readPubkey S.slots.sPre p := by
    have h8 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have h16 : (p + 16).toNat = p.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
    have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
    unfold readPubkey
    rw [hAbv64 hp (by omega), hAbv64 (by omega) (by omega),
        hAbv64 (by omega) (by omega), hAbv64 (by omega) (by omega)]
  have hKeyRead (j : Fin ms.length) :
      readPubkey sPreInv (keyPtr (S.slots.slotPtr j.val)) = S.slots.key j := by
    have hI := S.slots.slot_info (S.nonDup j)
    have hK := hKeyPtrN j
    dsimp only at hI
    exact (hAbv32 (by omega) hK.2).trans (S.facts j.val j.isLt).key
  have hOwnRead (j : Fin ms.length) :
      readPubkey sPreInv (ownerPtr (S.slots.slotPtr j.val)) = (S.slots.acct j).owner := by
    have hI := S.slots.slot_info (S.nonDup j)
    have hO := hOwnPtrN j
    dsimp only at hI
    exact (hAbv32 (by omega) hO.2).trans (S.facts j.val j.isLt).owner
  have hMemEq32_t {p q : Ptr} (hEq : readPubkey sPreInv p = readPubkey sPreInv q) :
      memEq32 sPreInv.mem p q = true :=
    (memEq32_iff_readPubkey sPreInv p q).mpr hEq
  have hMemEq32_f {p q : Ptr} (hNe : readPubkey sPreInv p ≠ readPubkey sPreInv q) :
      memEq32 sPreInv.mem p q = false := by
    cases hm : memEq32 sPreInv.mem p q
    · rfl
    · exact absurd ((memEq32_iff_readPubkey sPreInv p q).mp hm) hNe
  have hEqEE : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iEsc.val)) = true :=
    hMemEq32_t rfl
  have hEqMM : memEq32 sPreInv.mem infoMint.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = true :=
    hMemEq32_t rfl
  have hEqAA : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = true :=
    hMemEq32_t rfl
  have hNeEM_b : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = false :=
    hMemEq32_f (by
      rw [hKeyRead iEsc, hKeyRead iMint]
      exact S.key_ne hNeEM)
  have hNeEA_b : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = false :=
    hMemEq32_f (by
      rw [hKeyRead iEsc, hKeyRead iAuth]
      exact S.key_ne hNeEA)
  have hNeMA_b : memEq32 sPreInv.mem infoMint.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = false :=
    hMemEq32_f (by
      rw [hKeyRead iMint, hKeyRead iAuth]
      exact S.key_ne hNeMA)
  have hNeAE_b : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iEsc.val)) = false :=
    hMemEq32_f (by
      rw [hKeyRead iAuth, hKeyRead iEsc]
      exact S.key_ne (Ne.symm hNeEA))
  have hNeAM_b : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = false :=
    hMemEq32_f (by
      rw [hKeyRead iAuth, hKeyRead iMint]
      exact S.key_ne (Ne.symm hNeMA))
  -- PDA signer seeds check via `pda3_signedBySeeds_ok`
  have hSignedAuth :
      cpiSignedBySeeds sPreInv.mem inv.callerProgramId infoAuth.keyPtr inv.seedsPtr inv.seedsLen = true := by
    have hOff : ConcreteIsOffCurvePda (accKey S.slots.sPre (S.slots.slotPtr iAuth.val)) := by
      unfold ConcreteIsOffCurvePda
      rw [hF_Auth.key]
      exact hPda.2
    have hDer : pdaDerive (pda3SeedsBytes TAG_REW_AUTH
        (readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr iCfg.val))) bump)
        S.slots.sPre.callerProgramId =
        pubkeyToBytes (accKey S.slots.sPre (S.slots.slotPtr iAuth.val)) := by
      have hKCfg : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr iCfg.val)) = S.slots.key iCfg := hF_Cfg.key
      rw [hKCfg, hF_Auth.key]
      change pdaDerive (pda3SeedsBytes TAG_REW_AUTH (S.slots.key iCfg) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (S.slots.key iAuth)
      rw [hPda.1]
      unfold pdaDerive pda3SeedsBytes expectedRewAuthPda
      rw [pubkeyToBytes_bytesToPubkey _ (Sha256.hash_length _)]
    have hSbufEq : buf + 240 + 32 = buf + 272 := by
      apply UInt64.toNat_inj.mp
      have h1 : (buf + 240 + 32).toNat = buf.toNat + 272 := add_ab_lt' 240 32 hBufLim (by decide)
      have h2 : (buf + 272).toNat = buf.toNat + 272 := add_k_lt' 272 hBufLim (by decide)
      rw [h1, h2]
    have hSeedsEq : buf + 240 + 40 = buf + 272 + 8 := by
      apply UInt64.toNat_inj.mp
      have h1 : (buf + 240 + 40).toNat = buf.toNat + 280 := add_ab_lt' 240 40 hBufLim (by decide)
      have h2 : (buf + 272 + 8).toNat = buf.toNat + 280 := add_ab_lt' 272 8 hBufLim (by decide)
      rw [h1, h2]
    have hSigEq : buf + 240 + 88 = buf + 272 + 56 := by
      apply UInt64.toNat_inj.mp
      have h1 : (buf + 240 + 88).toNat = buf.toNat + 328 := add_ab_lt' 240 88 hBufLim (by decide)
      have h2 : (buf + 272 + 56).toNat = buf.toNat + 328 := add_ab_lt' 272 56 hBufLim (by decide)
      rw [h1, h2]
    have hB240 : (buf + 240).toNat = buf.toNat + 240 := add_k_lt' 240 hBufLim (by decide)
    have hCfgK := hKeyPtrN iCfg
    have hCallerLen : S.slots.sPre.callerProgramId.length = 32 := rfl
    change cpiSignedBySeeds sPreInv.mem sPreInv.callerProgramId
      (keyPtr (S.slots.slotPtr iAuth.val)) (buf + 272 + 56) 1 = true
    rw [← hSigEq]
    refine pda3_signedBySeeds_ok S.slots.sPre sPreInv sPreInv
      (keyPtr (S.slots.slotPtr iCfg.val)) (S.slots.slotPtr iAuth.val) TAG_REW_AUTH bump (buf + 240)
      hCallerLen hCallerPre (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ _ => rfl) hAbovePre
      (hSbufEq.symm ▸ P.tag) (hSbufEq.symm ▸ P.bumpB)
      (by
        rw [hSeedsEq, hSbufEq]
        exact P.se0)
      (by
        rw [hSeedsEq]
        exact P.se1)
      (by
        rw [hSeedsEq]
        exact P.se2)
      (by
        rw [hSeedsEq]
        exact P.se3)
      (by
        rw [hSeedsEq, hSbufEq]
        exact P.se4)
      (by
        rw [hSeedsEq]
        exact P.se5)
      (by
        rw [hSigEq, hSeedsEq]
        exact P.sg0)
      (by
        rw [hSigEq]
        exact P.sg1) hDer hOff
  obtain ⟨hPrivValid, hInfosValid, hRes, hActEsc, hActMint, hCalleeWr0, hCalleeWr1, hCalleeSig2,
    hEscWrAllows, hMintWrAllows, hAuthNotWr⟩ :=
    burn_guards_ok S (_iTok := iTok) (iEsc := iEsc) (iMint := iMint) (iAuth := iAuth)
      hBufPos hBufHi hWrEsc hWrMint hEscExec hMintExec hPrivPre hAbovePre
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      P.m0W P.m0S P.m1W P.m1S P.m2W P.m2S
      hInvMp hInvMl rfl
      (by
        change decodeCpiCallerSlots sPreInv.mem sPreInv.callerSlotOrigDataLens = _
        rw [hOrigPre])
      rfl hInvInfos hInvMetas hEqEE hEqMM hEqAA hNeEM_b hNeEA_b hNeMA_b hNeAE_b hNeAM_b hSignedAuth
  -- Resolve `defaultCpiHandler sPreInv.mem inv` (SPL Token v1 `Burn`, op 8)
  have hEscDataN := hDataPtrN iEsc
  have hMintDataN := hDataPtrN iMint
  let escAmt := (S.slots.acct iEsc).splAmount
  let mintSup := splMintSupply (S.slots.acct iMint).data
  let propMem : UInt64 → UInt8 :=
    memWriteU64 (memWriteU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64) (escAmt - amt))
      (dataPtr (S.slots.slotPtr iMint.val) + 36) (mintSup - amt)
  have hEsc64N : (dataPtr (S.slots.slotPtr iEsc.val) + 64).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have hMint36N : (dataPtr (S.slots.slotPtr iMint.val) + 36).toNat = (dataPtr (S.slots.slotPtr iMint.val)).toNat + 36 :=
    u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  have hEscRead64 : memReadU64 sPreInv.mem (infoEsc.dataPtr + 64) = escAmt := by
    change memReadU64 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 64) = escAmt
    rw [memReadU64_eq_readU64, hAbv64 (by omega) (by omega)]
    exact hF_Esc.readU64 64 (by
      rw [hEscSz]
      decide)
  have hMintRead36 : memReadU64 sPreInv.mem (infoMint.dataPtr + 36) = mintSup := by
    change memReadU64 sPreInv.mem (dataPtr (S.slots.slotPtr iMint.val) + 36) = mintSup
    rw [memReadU64_eq_readU64, hAbv64 (by omega) (by omega)]
    exact hF_Mint.readU64 36 (by
      rw [hMintSz]
      decide)
  have hTokWords :
      memReadU64 sPreInv.mem inv.progKeyPtr = 0x93a165d7e1f6dd06 ∧
      memReadU64 sPreInv.mem (inv.progKeyPtr + 8) = 0xac79ebce46e1cbd9 ∧
      memReadU64 sPreInv.mem (inv.progKeyPtr + 16) = 0x91375b5fed85b41c ∧
      memReadU64 sPreInv.mem (inv.progKeyPtr + 24) = 0xa900ff7e85f58c3a := by
    have hPk : readPubkey sPreInv inv.progKeyPtr = splTokenProgId := by
      rw [hInvProg]
      exact (hKeyRead iTok).trans hTokKey
    unfold readPubkey at hPk
    simp only [memReadU64_eq_readU64]
    exact ⟨congrArg Pubkey.w0 hPk, congrArg Pubkey.w1 hPk, congrArg Pubkey.w2 hPk, congrArg Pubkey.w3 hPk⟩
  have hEscOwnEq : memEq32 sPreInv.mem infoEsc.ownerPtr inv.progKeyPtr = true := by
    rw [hInvProg]
    exact hMemEq32_t (by rw [hOwnRead iEsc, hKeyRead iTok, hEscOwn, hTokKey])
  have hMintOwnEq : memEq32 sPreInv.mem infoMint.ownerPtr inv.progKeyPtr = true := by
    rw [hInvProg]
    exact hMemEq32_t (by rw [hOwnRead iMint, hKeyRead iTok, hMintOwn, hTokKey])
  have hEscMintEq : memEq32 sPreInv.mem infoEsc.dataPtr infoMint.keyPtr = true := by
    change memEq32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val)) (keyPtr (S.slots.slotPtr iMint.val)) = true
    have hZ := hF_Esc.readPubkey 0 (by
      rw [hEscSz]
      decide)
    rw [UInt64.add_zero] at hZ
    exact hMemEq32_t (by
      rw [hAbv32 (by omega) (by omega), hKeyRead iMint]
      exact hZ.trans hEscMint)
  have hEscOwnerEq : memEq32 sPreInv.mem (infoEsc.dataPtr + 32) infoAuth.keyPtr = true := by
    change memEq32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 32) (keyPtr (S.slots.slotPtr iAuth.val)) = true
    have h32 : (dataPtr (S.slots.slotPtr iEsc.val) + 32).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 32 :=
      u64_add_ofNat_toNat_noWrap (k := 32) (by omega)
    exact hMemEq32_t (by
      rw [hAbv32 (by omega) (by omega), hKeyRead iAuth]
      exact (hF_Esc.readPubkey 32 (by
        rw [hEscSz]
        decide)).trans hEscAuth)
  have hNoDel : (memReadU32 sPreInv.mem (infoEsc.dataPtr + 72) == 1 &&
      memEq32 sPreInv.mem (infoEsc.dataPtr + 76) infoAuth.keyPtr) = false := by
    rcases hEscNoDel with hOpt | hDel
    · have h72 : (dataPtr (S.slots.slotPtr iEsc.val) + 72).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hRead72 : memReadU32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 72) =
          (S.slots.acct iEsc).splDelegateOpt := by
        rw [memReadU32_eq_readU32, hAbv32u (by omega) (by omega)]
        exact hF_Esc.readU32 72 (by
          rw [hEscSz]
          decide)
      change (memReadU32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 72) == 1 && _) = false
      rw [hRead72, beq_false_of_ne hOpt]
      rfl
    · have h76 : (dataPtr (S.slots.slotPtr iEsc.val) + 76).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 76 :=
        u64_add_ofNat_toNat_noWrap (k := 76) (by omega)
      have hNeDel : memEq32 sPreInv.mem (infoEsc.dataPtr + 76) infoAuth.keyPtr = false := by
        change memEq32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 76)
          (keyPtr (S.slots.slotPtr iAuth.val)) = false
        exact hMemEq32_f (by
          rw [hAbv32 (by omega) (by omega), hKeyRead iAuth, hF_Esc.readPubkey 76 (by
            rw [hEscSz]
            decide)]
          exact hDel)
      rw [hNeDel, Bool.and_false]
  have hMintInitB : sPreInv.mem (infoMint.dataPtr + 45) = 1 := by
    change sPreInv.mem (dataPtr (S.slots.slotPtr iMint.val) + 45) = 1
    have h45 : (dataPtr (S.slots.slotPtr iMint.val) + 45).toNat = (dataPtr (S.slots.slotPtr iMint.val)).toNat + 45 :=
      u64_add_ofNat_toNat_noWrap (k := 45) (by omega)
    rw [hAbovePre _ (by omega)]
    exact (hF_Mint.readU8 45 (by
      rw [hMintSz]
      decide)).trans hMintInit
  have hEscStateB : sPreInv.mem (infoEsc.dataPtr + 108) = 1 := by
    change sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 108) = 1
    have h108 : (dataPtr (S.slots.slotPtr iEsc.val) + 108).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 108 :=
      u64_add_ofNat_toNat_noWrap (k := 108) (by omega)
    rw [hAbovePre _ (by omega)]
    exact (hF_Esc.readU8 108 (by
      rw [hEscSz]
      decide)).trans hEscState
  have hEscNatB : memReadU32 sPreInv.mem (infoEsc.dataPtr + 109) = 0 := by
    change memReadU32 sPreInv.mem (dataPtr (S.slots.slotPtr iEsc.val) + 109) = 0
    have h109 : (dataPtr (S.slots.slotPtr iEsc.val) + 109).toNat = (dataPtr (S.slots.slotPtr iEsc.val)).toNat + 109 :=
      u64_add_ofNat_toNat_noWrap (k := 109) (by omega)
    rw [memReadU32_eq_readU32, hAbv32u (by omega) (by omega)]
    exact (hF_Esc.readU32 109 (by
      rw [hEscSz]
      decide)).trans hEscNat
  have hCall : sPreInv.cpiHandler sPreInv.mem inv = (0, propMem) := by
    rw [hHand]
    exact burn_defaultCpiHandler_ok sPreInv.mem inv infoEsc infoMint infoAuth amt escAmt mintSup
      hRes hTokWords.1 hTokWords.2.1 hTokWords.2.2.1 hTokWords.2.2.2 hInvDl
      (by
        rw [hInvDp]
        exact P.d0)
      (by
        rw [hInvDp, memReadU64_eq_readU64]
        exact P.d1)
      rfl rfl hCalleeWr0 hCalleeWr1 hCalleeSig2 hEscOwnEq hMintOwnEq
      hMintInitB hEscStateB hEscNatB hEscMintEq hEscOwnerEq hNoDel
      hEscRead64 hMintRead36 hEscAmt hMintSup
  obtain ⟨t, hK, hEscPost, hMintPost, hFrame, hKept, hSpT, hSlotT⟩ :=
    burn_writeback_ok S (iEsc := iEsc) (iMint := iMint) (iAuth := iAuth) hNeEM hEscSz hMintSz
      hBufPos hBufHi hAbovePre hPrivPre hOrigPre hBaseNone hLinkedNil hTxAlloc
      rfl hInvInfos hInvInfos ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      hPrivValid hInfosValid hActEsc hActMint hEscWrAllows hMintWrAllows hAuthNotWr
      hEscOwnEq hMintOwnEq hCall
  refine ⟨t, P.run (fun _ => .ok () t) hK.symm, hEscPost, hMintPost, hFrame, hKept, ?_, hSlotT.trans hSlotPre⟩
  rw [hSpT, P.sp, hBufN]

end Percolator.Reward.Proofs
