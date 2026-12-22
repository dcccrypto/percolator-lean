import Percolator.Insurance.CrossAudit
import Percolator.Insurance.Proofs.InsuranceOp1Rec
import Percolator.Insurance.Proofs.InsuranceOp2Frame
import Percolator.Insurance.Proofs.RealCorePidSlot
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.RealCoreLinkedBridge

Core `.committed` → `.direct` CPI transfer lemmas for REAL compiled `Percolator.Core.dispatch`:
1. `sysInvokeSignedC_linked_to_direct`: stripping `linkedCalleeProgs` to `[]` preserves `sysInvokeSignedC` success.
2. `sysInvokeSignedC_nonCore`: non-`core` CPIs select `.direct` identically to `linkedCalleeProgs = []`.
3. `sysInvokeSignedC_realCore_sysProg`: System Program CPIs under `realCoreCpi pid core` + `[core]`
   agree identically with `defaultCpiHandler` + `[]`.
4. `linked_cpi_preserves_insOwnedTyped`: for any passing 9-byte Core liquidity CPI (`Ops 8/9/24/25`)
   under `realCoreCpi pid core` + `[pubkeyToBytes core]`, `InsOwnedTyped` transfers from the paired
   `.direct`-mode commit (`tD`) to the `.committed`-mode commit (`tL`).
5. `cpiDeposit_linked_typed` and `cpiWithdraw_linked_typed`: wrapper lemmas for `cpiDepositInsurance`
   and `cpiWithdrawInsurance`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit

private theorem memReadPubkey_eq_of_32bytes' {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (h : ∀ k : Nat, k < 32 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadPubkey m1 p = memReadPubkey m2 p := by
  have hw (off : UInt64) (ho : off.toNat ≤ 24) : memReadU64 m1 (p + off) = memReadU64 m2 (p + off) := by
    have h1 : memReadU64 m1 (p + off) = { SvmState.empty with mem := m1 }.readU64 (p + off) :=
      (memReadU64_eq_readU64 { SvmState.empty with mem := m1 } (p + off)).symm
    have h2 : memReadU64 m2 (p + off) = { SvmState.empty with mem := m2 }.readU64 (p + off) :=
      (memReadU64_eq_readU64 { SvmState.empty with mem := m2 } (p + off)).symm
    rw [h1, h2]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAdd : p + off + UInt64.ofNat k = p + UInt64.ofNat (off.toNat + k) := by
      rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [hAdd]
    exact h (off.toNat + k) (by omega)
  unfold memReadPubkey
  congr 1
  · simpa only [UInt64.add_zero] using hw 0 (by decide)
  · exact hw 8 (by decide)
  · exact hw 16 (by decide)
  · exact hw 24 (by decide)

/-! ### Part 1: `sysInvokeSignedC` Linked/Direct Stepping Lemmas -/

/-- Unfold `sysInvokeSignedC` into its explicit `if`-chain on `{ s with ... }` without re-elaborating `let`. -/
private theorem sysInvokeSignedC_unfold (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s : SvmState) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s =
      if ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255 then .err 1 s
      else
        let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
          s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
          s.callerSlotOrigDataLens
        if !cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv then .err 1 s
        else if s.cpiBaselineMem.isSome &&
            !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
              s.cpiBaselineSlots then .err 1 s
        else
          let (rc, proposedMem) := s.cpiHandler s.mem inv
          if rc != 0 then .err rc s
          else if cpiModeOf s inv == CpiWritebackMode.committed &&
              !cpiCommittedWritebackOk s.mem proposedMem inv then .err 1 s
          else
            let active := cpiActiveInfos s.mem inv
            let growth := cpiTotalDataIncrease s.mem proposedMem inv active
            let newTxAlloc := s.txDataAllocated + growth
            if !cpiDataLensValid s.mem proposedMem inv active then .err 1 s
            else if newTxAlloc < s.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC then .err 1 s
            else
              let windows := active.filterMap (cpiWriteWindowOf s.mem proposedMem inv · (cpiModeOf s inv))
              let (nextRetData, nextRetProgId) :=
                match s.cpiReturnDataHandler s.mem inv with
                | none => ([], [])
                | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)
              let newMem := fun a => if windows.any (·.contains a) then proposedMem a else s.mem a
              .ok 0 { s with
                mem := newMem,
                txDataAllocated := newTxAlloc,
                returnData := nextRetData,
                returnDataProgramId := nextRetProgId,
                cpiBaselineMem := if s.cpiBaselineMem.isSome then some newMem else s.cpiBaselineMem,
                cpiTrace := s.cpiTrace ++ [inv] } :=
  rfl

/-- Stripping `linkedCalleeProgs` to `[]` preserves `sysInvokeSignedC` success and exposes the
    exact `inv`, `proposedMem`, and `newMem` formulas of both `tL` and `tD`. -/
theorem sysInvokeSignedC_linked_to_direct {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {sD tL : SvmState} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (hCpiD : sD.cpiHandler = cpi) (hDirD : sD.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen (swapCpi cpi linked sD) = .ok 0 tL) :
    let inv := decodeCpiInvocation sD.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      sD.callerProgramId sD.txDataAllocated sD.callerSlotPrivileges
      sD.slot sD.epochStartTimestamp sD.epoch sD.leaderScheduleEpoch sD.unixTimestamp sD.rent
      sD.callerSlotOrigDataLens
    let active := cpiActiveInfos sD.mem inv
    let prop := (cpi sD.mem inv).2
    cpiPrivilegesValid sD.mem inv = true ∧
    cpiAccountInfosValid sD.mem inv = true ∧
    (cpi sD.mem inv).1 = 0 ∧
    ∃ tD, sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen sD = .ok 0 tD ∧
      (∀ a, tL.mem a = if (active.filterMap (cpiWriteWindowOf sD.mem prop inv ·
          (cpiModeOf (swapCpi cpi linked sD) inv))).any (·.contains a) then prop a else sD.mem a) ∧
      (∀ a, tD.mem a = if (active.filterMap (cpiWriteWindowOf sD.mem prop inv ·
          CpiWritebackMode.direct)).any (·.contains a) then prop a else sD.mem a) := by
  let inv := decodeCpiInvocation sD.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    sD.callerProgramId sD.txDataAllocated sD.callerSlotPrivileges
    sD.slot sD.epochStartTimestamp sD.epoch sD.leaderScheduleEpoch sD.unixTimestamp sD.rent
    sD.callerSlotOrigDataLens
  rw [sysInvokeSignedC_unfold] at hRun
  have hDirMode : cpiModeOf sD inv = CpiWritebackMode.direct := by
    unfold cpiModeOf
    simp [hDirD]
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp only [hBad, ↓reduceIte] at hRun
    cases hRun
  · have hBadF : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = false :=
      Bool.eq_false_iff.mpr hBad
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hRun
    dsimp only [swapCpi] at hRun
    by_cases hV1 : (!cpiPrivilegesValid sD.mem inv || !cpiAccountInfosValid sD.mem inv) = true
    · simp only [inv, hV1, ↓reduceIte] at hRun
      cases hRun
    · have hV1F : (!cpiPrivilegesValid sD.mem inv || !cpiAccountInfosValid sD.mem inv) = false :=
        Bool.eq_false_iff.mpr hV1
      have hPriv : cpiPrivilegesValid sD.mem inv = true := by
        cases hP : cpiPrivilegesValid sD.mem inv
        · simp [hP] at hV1F
        · rfl
      have hAccV : cpiAccountInfosValid sD.mem inv = true := by
        cases hA : cpiAccountInfosValid sD.mem inv
        · simp [hA] at hV1F
        · rfl
      simp only [inv, hV1] at hRun
      by_cases hV2 : (sD.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (sD.cpiBaselineMem.getD sD.mem) sD.mem sD.callerProgramId
            sD.cpiBaselineSlots) = true
      · simp only [hV2, ↓reduceIte] at hRun
        cases hRun
      · simp only [hV2] at hRun
        cases hC : cpi sD.mem inv with
        | mk rc prop =>
          have hC1 : (cpi sD.mem inv).1 = rc := congrArg Prod.fst hC
          have hC2 : (cpi sD.mem inv).2 = prop := congrArg Prod.snd hC
          simp only [inv, hC] at hRun
          by_cases hRc : (rc != 0) = true
          · simp only [hRc, ↓reduceIte] at hRun
            cases hRun
          · have hRc0 : rc = 0 := by
              have hF : (rc != 0) = false := Bool.eq_false_iff.mpr hRc
              simpa [bne] using hF
            simp only [hRc] at hRun
            by_cases hCm : (cpiModeOf ({ sD with cpiHandler := cpi, linkedCalleeProgs := linked }) inv ==
                CpiWritebackMode.committed && !cpiCommittedWritebackOk sD.mem prop inv) = true
            · simp only [inv, hCm, ↓reduceIte] at hRun
              cases hRun
            · simp only [inv, hCm] at hRun
              by_cases hDL : (!cpiDataLensValid sD.mem prop inv (cpiActiveInfos sD.mem inv)) = true
              · simp only [inv, hDL, ↓reduceIte] at hRun
                cases hRun
              · simp only [inv, hDL] at hRun
                by_cases hAl : (sD.txDataAllocated + cpiTotalDataIncrease sD.mem prop inv
                      (cpiActiveInfos sD.mem inv) < sD.txDataAllocated ||
                    sD.txDataAllocated + cpiTotalDataIncrease sD.mem prop inv
                      (cpiActiveInfos sD.mem inv) > MAX_TX_DATA_ALLOC) = true
                · simp only [inv, hAl, ↓reduceIte] at hRun
                  cases hRun
                · simp only [inv, hAl] at hRun
                  obtain ⟨_, hTL⟩ := SvmStep.ok.inj hRun
                  have hBeqDC : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
                  let active := cpiActiveInfos sD.mem inv
                  let growth := cpiTotalDataIncrease sD.mem prop inv active
                  let newTxAlloc := sD.txDataAllocated + growth
                  let windowsD := active.filterMap (cpiWriteWindowOf sD.mem prop inv · CpiWritebackMode.direct)
                  let retD := match sD.cpiReturnDataHandler sD.mem inv with
                    | none => ([], [])
                    | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)
                  let newMemD := fun a => if windowsD.any (·.contains a) then prop a else sD.mem a
                  let tD : SvmState := { sD with
                    mem := newMemD,
                    txDataAllocated := newTxAlloc,
                    returnData := retD.1,
                    returnDataProgramId := retD.2,
                    cpiBaselineMem := if sD.cpiBaselineMem.isSome then some newMemD else sD.cpiBaselineMem,
                    cpiTrace := sD.cpiTrace ++ [inv] }
                  refine ⟨hPriv, hAccV, hC1.trans hRc0, tD, ?_, ?_, ?_⟩
                  · rw [sysInvokeSignedC_unfold]
                    simp only [hBadF, Bool.false_eq_true, ↓reduceIte, inv, hV1, hV2, hCpiD, hC, hRc,
                      hDirMode, hBeqDC, Bool.false_and, hDL, hAl, tD, newMemD, windowsD, active,
                      newTxAlloc, growth, retD]
                  · intro a
                    rw [← hTL]
                    change (if ((cpiActiveInfos sD.mem inv).filterMap (cpiWriteWindowOf sD.mem prop inv ·
                        (cpiModeOf (swapCpi cpi linked sD) inv))).any (·.contains a)
                        then prop a else sD.mem a) = _
                    rw [hC2]
                  · intro a
                    change (if ((cpiActiveInfos sD.mem inv).filterMap (cpiWriteWindowOf sD.mem prop inv ·
                        CpiWritebackMode.direct)).any (·.contains a) then prop a else sD.mem a) = _
                    rw [hC2]

/-- Helper: when two states have identical `cpiHandler` and both select `.direct`, `sysInvokeSignedC`
    commutes with `swapCpi`. -/
private theorem sysInvokeSignedC_swap_of_direct {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s : SvmState}
    (hCpiEq : cpi s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) =
      s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens))
    (hModeL : cpiModeOf (swapCpi cpi linked s)
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
          s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
          s.callerSlotOrigDataLens) = CpiWritebackMode.direct)
    (hMode0 : cpiModeOf s
        (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
          s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
          s.callerSlotOrigDataLens) = CpiWritebackMode.direct) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen (swapCpi cpi linked s) =
    match sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s with
    | .ok rc s' => .ok rc (swapCpi cpi linked s')
    | .err e s' => .err e (swapCpi cpi linked s') := by
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlotOrigDataLens
  rw [sysInvokeSignedC_unfold, sysInvokeSignedC_unfold]
  by_cases hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = true
  · simp only [hBad, ↓reduceIte]
  · simp only [hBad]
    dsimp only [swapCpi]
    have hML : cpiModeOf { s with cpiHandler := cpi, linkedCalleeProgs := linked } inv =
        CpiWritebackMode.direct := hModeL
    by_cases hV1 : (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true
    · simp only [inv, hV1, ↓reduceIte]
      rfl
    · simp only [inv, hV1]
      by_cases hV2 : (s.cpiBaselineMem.isSome &&
          !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
            s.cpiBaselineSlots) = true
      · simp only [hV2, ↓reduceIte]
        rfl
      · simp only [hV2]
        have hCpiEq' : cpi s.mem inv = s.cpiHandler s.mem inv := hCpiEq
        cases hC : s.cpiHandler s.mem inv with
        | mk rc prop =>
          have hCL : cpi s.mem inv = (rc, prop) := hCpiEq'.trans hC
          simp only [inv, hCL, hC]
          by_cases hRc : (rc != 0) = true
          · simp only [hRc, ↓reduceIte]
            rfl
          · have hBeqDC : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
            simp only [hRc, inv, hML, hMode0, hBeqDC, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases hDL : (!cpiDataLensValid s.mem prop inv (cpiActiveInfos s.mem inv)) = true
            · simp only [inv, hDL, ↓reduceIte]
            · simp only [inv, hDL]
              by_cases hAl : (s.txDataAllocated + cpiTotalDataIncrease s.mem prop inv
                    (cpiActiveInfos s.mem inv) < s.txDataAllocated ||
                  s.txDataAllocated + cpiTotalDataIncrease s.mem prop inv
                    (cpiActiveInfos s.mem inv) > MAX_TX_DATA_ALLOC) = true
              · simp only [inv, hAl, ↓reduceIte]
                rfl
              · simp only [inv, hAl]
                rfl

/-- When the CPI target is NOT `core`, `linkedCalleeProgs := [pubkeyToBytes core]` selects
    `.direct` mode identically to `linkedCalleeProgs := []`! -/
theorem sysInvokeSignedC_nonCore {core : Pubkey}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s : SvmState} {cpi : VerifyCpiHandler}
    (hCpiS : s.cpiHandler = cpi) (hDirS : s.linkedCalleeProgs = [])
    (hNeCore : memReadPubkey s.mem (memReadU64 s.mem ixPtr) ≠ core) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      (swapCpi cpi [pubkeyToBytes core] s) =
    match sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s with
    | .ok rc s' => .ok rc (swapCpi cpi [pubkeyToBytes core] s')
    | .err e s' => .err e (swapCpi cpi [pubkeyToBytes core] s') := by
  refine sysInvokeSignedC_swap_of_direct (by rw [hCpiS]) ?_ ?_
  · unfold cpiModeOf swapCpi
    have hB : memReadBytes s.mem (memReadU64 s.mem ixPtr) 32 =
        pubkeyToBytes (memReadPubkey s.mem (memReadU64 s.mem ixPtr)) :=
      memReadBytes_32_eq_pubkeyToBytes_mem s.mem (memReadU64 s.mem ixPtr)
    have hNe : pubkeyToBytes (memReadPubkey s.mem (memReadU64 s.mem ixPtr)) ≠ pubkeyToBytes core :=
      fun h => hNeCore (pubkeyToBytes_injective h)
    change (if ([pubkeyToBytes core] : List (List UInt8)).contains
      (memReadBytes s.mem (memReadU64 s.mem ixPtr) 32) then CpiWritebackMode.committed
      else CpiWritebackMode.direct) = CpiWritebackMode.direct
    rw [hB]
    simp [hNe]
  · unfold cpiModeOf
    simp [hDirS]

/-- On System Program CPIs (`core ≠ systemProgId`, `pid ≠ systemProgId`), `realCoreCpi pid core`
    with `linked = [pubkeyToBytes core]` produces the EXACT same `sysInvokeSignedC` step as
    `defaultCpiHandler` with `linked = []`! -/
theorem sysInvokeSignedC_realCore_sysProg {pid core : Pubkey}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s : SvmState}
    (hDefCpi : s.cpiHandler = defaultCpiHandler) (hDefLink : s.linkedCalleeProgs = [])
    (hSysKey : memReadPubkey s.mem (memReadU64 s.mem ixPtr) = systemProgId) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s) =
    match sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s with
    | .ok rc s' => .ok rc (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s')
    | .err e s' => .err e (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s') := by
  refine sysInvokeSignedC_swap_of_direct ?_ ?_ ?_
  · rw [hDefCpi]
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    change realCoreCpi pid core s.mem inv = defaultCpiHandler s.mem inv
    unfold realCoreCpi depthCpiHandler depthCpiFullHandler
    have hProg : memReadPubkey s.mem inv.progKeyPtr = systemProgId := hSysKey
    have hNoRe : isIndirectReentrancy inv [pid] (memReadPubkey s.mem inv.progKeyPtr) = false := by
      rw [hProg]
      simp [isIndirectReentrancy, hPidSys.symm]
    have hNone : realCoreRegistry core (memReadPubkey s.mem inv.progKeyPtr) = none := by
      rw [hProg]
      simp [realCoreRegistry, hCoreSys.symm]
    simp [hNoRe, hNone]
  · unfold cpiModeOf swapCpi
    have hB : memReadBytes s.mem (memReadU64 s.mem ixPtr) 32 = pubkeyToBytes systemProgId :=
      (memReadBytes_32_eq_pubkeyToBytes_mem s.mem (memReadU64 s.mem ixPtr)).trans
        (congrArg pubkeyToBytes hSysKey)
    have hNe : pubkeyToBytes systemProgId ≠ pubkeyToBytes core :=
      fun h => hCoreSys (pubkeyToBytes_injective h).symm
    change (if ([pubkeyToBytes core] : List (List UInt8)).contains
      (memReadBytes s.mem (memReadU64 s.mem ixPtr) 32) then CpiWritebackMode.committed
      else CpiWritebackMode.direct) = CpiWritebackMode.direct
    rw [hB]
    simp [hNe]
  · unfold cpiModeOf
    simp [hDefLink]

/-! ### Part 2: Master Linked-vs-Direct `InsOwnedTyped` Transfer Theorem -/

private theorem readChainAcctFromSlot_eq_of_slot_mem {s1 s2 : SvmState} {k : Pubkey} {sp : Ptr}
    {isEx : Bool} {origLen : Nat}
    (hLen1 : s1.readU64 (sp + ABI.accDataLenOffset) = UInt64.ofNat origLen)
    (hNW : sp.toNat + 88 + origLen < 2 ^ 64)
    (hMem : ∀ x : Ptr, sp.toNat ≤ x.toNat → x.toNat < sp.toNat + 88 + origLen → s1.mem x = s2.mem x) :
    readChainAcctFromSlot s1 k sp isEx = readChainAcctFromSlot s2 k sp isEx := by
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hOwnNW : (sp + ABI.accOwnerOffset).toNat = sp.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hLamNW : (sp + ABI.accLamportsOffset).toNat = sp.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hLenNW : (sp + ABI.accDataLenOffset).toNat = sp.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hDatNW : (AccountView.dataPtr sp).toNat = sp.toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hOwnEq : readPubkey s1 (AccountView.ownerPtr sp) = readPubkey s2 (AccountView.ownerPtr sp) := by
    rw [← memReadPubkey_eq_readPubkey, ← memReadPubkey_eq_readPubkey]
    refine memReadPubkey_eq_of_32bytes' fun j hj => ?_
    have hA : (AccountView.ownerPtr sp + UInt64.ofNat j).toNat = sp.toNat + 40 + j := by
      change (sp + ABI.accOwnerOffset + UInt64.ofNat j).toNat = sp.toNat + 40 + j
      rw [u64_add_ofNat_toNat_noWrap (by omega), hOwnNW]
    exact hMem _ (by omega) (by omega)
  have hLamEq : s1.readU64 (sp + ABI.accLamportsOffset) = s2.readU64 (sp + ABI.accLamportsOffset) :=
    readU64_eq_of_mem_eq fun j hj => by
      have hA : (sp + ABI.accLamportsOffset + UInt64.ofNat j).toNat = sp.toNat + 72 + j := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hLamNW]
      exact hMem _ (by omega) (by omega)
  have hLenEq : s1.readU64 (sp + ABI.accDataLenOffset) = s2.readU64 (sp + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_eq fun j hj => by
      have hA : (sp + ABI.accDataLenOffset + UInt64.ofNat j).toNat = sp.toNat + 80 + j := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hLenNW]
      exact hMem _ (by omega) (by omega)
  have hLenNat : (s1.readU64 (sp + ABI.accDataLenOffset)).toNat = origLen := by
    rw [hLen1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDatEq : readByteArray s1 (AccountView.dataPtr sp) (s1.readU64 (sp + ABI.accDataLenOffset)).toNat =
      readByteArray s2 (AccountView.dataPtr sp) (s2.readU64 (sp + ABI.accDataLenOffset)).toNat := by
    rw [← hLenEq, hLenNat]
    unfold readByteArray
    congr 1
    apply Array.ext
    · simp
    · intro j hj1 _
      simp only [Array.size_ofFn] at hj1
      simp only [Array.getElem_ofFn]
      have hA : (AccountView.dataPtr sp + UInt64.ofNat j).toNat = sp.toNat + 88 + j := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hDatNW]
      exact hMem _ (by omega) (by omega)
  unfold readChainAcctFromSlot
  dsimp only
  rw [hOwnEq, hLamEq, hDatEq]

private theorem window_disjoint_other_slot_owner {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {origMem propMem : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    {mode : CpiWritebackMode} {w : CpiWriteWindow}
    (hWin : cpiWriteWindowOf origMem propMem inv info mode = some w)
    (hCl : CpiSlotLayout origMem info)
    {j i : Fin ms.length} (hNe : i ≠ j)
    (hInfoJ : info.keyPtr = S.slots.slotPtr j.val + 8 ∧ info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
      info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧ info.dataPtr = S.slots.slotPtr j.val + 88 ∧
      info.dataLen = UInt64.ofNat (S.slots.acct j).data.size)
    {k : Nat} (hk : k < 32) :
    w.contains (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat k) = false := by
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInfI := S.slots.slot_info (S.nonDup i)
  have hInfJ := S.slots.slot_info (S.nonDup j)
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hOwnNW : (S.slots.slotPtr i.val + ABI.accOwnerOffset).toNat = (S.slots.slotPtr i.val).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  let x := S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat k
  have hXNat : x.toNat = (S.slots.slotPtr i.val).toNat + 40 + k := by
    dsimp only [x]
    rw [u64_add_ofNat_toNat_noWrap (by omega), hOwnNW]
  have hVal := S.bounds.valid_input pid
  have hILt : i.val < (txAccSpecs c ms sg).length := by
    rw [txAccSpecs_length]
    exact i.isLt
  have hJLt : j.val < (txAccSpecs c ms sg).length := by
    rw [txAccSpecs_length]
    exact j.isLt
  have hSep := hVal.slots_disjoint hILt hJLt (fun h => hNe (Fin.ext h))
  unfold spansDisjoint at hSep
  have hStrI := (CpiSlotEffect.slot_bounds hVal hILt (S.slots.hNonDup i (S.nonDup i))).2
  have hStrJ := CpiSlotEffect.slot_bounds hVal hJLt (S.slots.hNonDup j (S.nonDup j))
  have hJShape := hVal.slotsValid j.val hJLt
  simp only [ValidAccSlot, S.slots.hNonDup j (S.nonDup j), Bool.false_eq_true, ↓reduceIte] at hJShape
  have hFitsI := (S.facts i.val i.isLt).fits
  have hFitsJ := (S.facts j.val j.isLt).fits
  have hJLenEq : ((txAccSpecs c ms sg)[j.val]'hJLt).dataLen.toNat = (S.slots.acct j).data.size := by
    have h1 := (S.facts j.val j.isLt).dataLen
    have h2 : S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        ((txAccSpecs c ms sg)[j.val]'hJLt).dataLen := hJShape.2.2.2.2.2.2.2.1
    have h3 : (S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        ((txAccSpecs c ms sg)[j.val]'hJLt).dataLen.toNat := congrArg UInt64.toNat h2
    rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h3
    exact h3.symm
  have hJStrHi : 88 + (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      ((txAccSpecs c ms sg)[j.val]'hJLt).stride.toNat := by
    have hBnd := accStride_bounds _ hJShape.2.2.2.2.2.2.2.2
    have hStrDef : ((txAccSpecs c ms sg)[j.val]'hJLt).stride =
        (((txAccSpecs c ms sg)[j.val]'hJLt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, S.slots.hNonDup j (S.nonDup j)]
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [hStrDef, h10k]
    omega
  have hILenNat : (S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset)).toNat =
      (S.slots.acct i).data.size := by
    rw [(S.facts i.val i.isLt).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hIStrLo : 88 + (S.slots.acct i).data.size ≤ ((txAccSpecs c ms sg)[i.val]'hILt).stride.toNat := by
    have h1 : 88 + (S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
        ((txAccSpecs c ms sg)[i.val]'hILt).stride.toNat := hStrI
    omega
  have hJHi : (S.slots.slotPtr j.val).toNat + ((txAccSpecs c ms sg)[j.val]'hJLt).stride.toNat < 2 ^ 64 := by
    have hPJ : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) j.val :=
      hVal.accPtr_toNat (Nat.le_of_lt hJLt)
    have hPJ1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j.val + 1)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) (j.val + 1) :=
      hVal.accPtr_toNat (Nat.succ_le_of_lt hJLt)
    have hStep := accOffsetNat_succ hJLt
    have hLt64 := (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j.val + 1)).toNat_lt
    have hPtrJ : S.slots.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val := rfl
    rw [hPtrJ, hPJ]
    omega
  unfold cpiWriteWindowOf at hWin
  split at hWin
  · cases hWin
  · cases hWin
    unfold CpiWriteWindow.contains
    have hSubOut (p len : UInt64) (hPLo : (S.slots.slotPtr j.val).toNat ≤ p.toNat)
        (hPHi : p.toNat + len.toNat ≤ (S.slots.slotPtr j.val).toNat +
          ((txAccSpecs c ms sg)[j.val]'hJLt).stride.toNat) :
        decide (x - p < len) = false := by
      apply decide_eq_false
      rw [UInt64.lt_iff_toNat_lt]
      have hNotIn : ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + len.toNat) := by
        have hPtrI : S.slots.slotPtr i.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val := rfl
        have hPtrJ : S.slots.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val := rfl
        rw [hPtrI] at hXNat
        rw [hPtrJ] at hPLo hPHi
        omega
      by_cases hLe : p.toNat ≤ x.toNat
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)]
        omega
      · rw [UInt64.toNat_sub]
        have hSubEq : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hSubEq]
        omega
    have hLamOut : decide (x - info.lamportsPtr < 8) = false := by
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have hL : info.lamportsPtr.toNat = (S.slots.slotPtr j.val).toNat + 72 := by
        rw [hInfoJ.2.2.1, u64_add_toNat_noWrap (by omega), h72]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact hSubOut info.lamportsPtr 8 (by omega) (by omega)
    have hOwnOut : decide (x - info.ownerPtr < 32) = false := by
      have h40' : (40 : UInt64).toNat = 40 := rfl
      have hO : info.ownerPtr.toNat = (S.slots.slotPtr j.val).toNat + 40 := by
        rw [hInfoJ.2.1, u64_add_toNat_noWrap (by omega), h40']
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact hSubOut info.ownerPtr 32 (by omega) (by omega)
    have hLenOut : decide (x - (info.lamportsPtr + 8) < 8) = false := by
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL : info.lamportsPtr.toNat = (S.slots.slotPtr j.val).toNat + 72 := by
        rw [hInfoJ.2.2.1, u64_add_toNat_noWrap (by omega), h72]
      have hL8 : (info.lamportsPtr + 8).toNat = (S.slots.slotPtr j.val).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega)]
        omega
      exact hSubOut (info.lamportsPtr + 8) 8 (by omega) (by omega)
    have hInfOut : decide (x - (info.infoPtr + 16) < 8) = false := by
      have li := hCl
      unfold CpiSlotLayout at li
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hI16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
      apply decide_eq_false
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
    have hDatOut : decide (x - info.dataPtr <
        if (mode == CpiWritebackMode.committed || memEq32 origMem info.ownerPtr inv.progKeyPtr) = true
        then cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16)) else 0) = false := by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : info.dataPtr.toNat = (S.slots.slotPtr j.val).toNat + 88 := by
        rw [hInfoJ.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hMaxLe : (if (mode == CpiWritebackMode.committed ||
            memEq32 origMem info.ownerPtr inv.progKeyPtr) = true
          then cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))
          else 0).toNat ≤ (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
        split
        · have hDlN : info.dataLen.toNat = (S.slots.acct j).data.size := by
            rw [hInfoJ.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have h10k' : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
          have hAdd : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat =
              (S.slots.acct j).data.size + 10240 := by
            rw [u64_add_toNat_noWrap (by omega), hDlN, h10k']
          have hLe := cpiWritebackDataLen_le (origLen := info.dataLen)
            (newLen := memReadU64 propMem (info.infoPtr + 16))
            (UInt64.le_iff_toNat_le.mpr (by omega))
          have hLeN := UInt64.le_iff_toNat_le.mp hLe
          omega
        · have hZero : (0 : UInt64).toNat = 0 := rfl
          omega
      exact hSubOut info.dataPtr _ (by omega) (by omega)
    dsimp only [x] at hLamOut hOwnOut hInfOut hLenOut hDatOut
    simp only [hLamOut, hOwnOut, hInfOut, hLenOut, hDatOut, Bool.and_false, Bool.or_self]

private theorem committed_owner_ne_pid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {uD tL : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    (hMemL : ∀ a, tL.mem a = if ((cpiActiveInfos uD.mem inv).filterMap
        (cpiWriteWindowOf uD.mem prop inv · CpiWritebackMode.committed)).any (·.contains a)
        then prop a else uD.mem a)
    (hCl : CpiInfosClean uD.mem inv.infos)
    (hInfosInSlots : ∀ info ∈ inv.infos,
      ∃ j : Fin ms.length,
        info.keyPtr = S.slots.slotPtr j.val + 8 ∧ info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
        info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧ info.dataPtr = S.slots.slotPtr j.val + 88 ∧
        info.dataLen = UInt64.ofNat (S.slots.acct j).data.size)
    (hNoForge : ∀ info ∈ cpiActiveInfos uD.mem inv,
      memReadPubkey uD.mem info.ownerPtr ≠ pid → memReadPubkey prop info.ownerPtr ≠ pid)
    {i : Fin ms.length}
    (hPreNe : memReadPubkey uD.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid) :
    memReadPubkey tL.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid := by
  by_cases hHit : ∃ info ∈ cpiActiveInfos uD.mem inv,
      info.ownerPtr = S.slots.slotPtr i.val + ABI.accOwnerOffset ∧
      cpiMetaAllowsWrite uD.mem inv info = true
  · obtain ⟨info, hAct, hOEq, hAllow⟩ := hHit
    have hEqProp : memReadPubkey tL.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) =
        memReadPubkey prop info.ownerPtr := by
      rw [← hOEq]
      refine memReadPubkey_eq_of_32bytes' fun m hm => ?_
      rw [hMemL]
      have hAny : ((cpiActiveInfos uD.mem inv).filterMap
          (cpiWriteWindowOf uD.mem prop inv · CpiWritebackMode.committed)).any
          (·.contains (info.ownerPtr + UInt64.ofNat m)) = true := by
        rw [List.any_eq_true]
        obtain ⟨w, hW⟩ : ∃ w, cpiWriteWindowOf uD.mem prop inv info CpiWritebackMode.committed = some w := by
          unfold cpiWriteWindowOf
          simp [hAllow]
        refine ⟨w, List.mem_filterMap.mpr ⟨info, hAct, hW⟩, ?_⟩
        unfold cpiWriteWindowOf at hW
        simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hW
        rw [← hW]
        unfold CpiWriteWindow.contains
        have hSub : info.ownerPtr + UInt64.ofNat m - info.ownerPtr = UInt64.ofNat m := by
          apply UInt64.toNat_inj.mp
          have hOLt := info.ownerPtr.toNat_lt
          have hMNat : (UInt64.ofNat m).toNat = m := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_sub, UInt64.toNat_add, hMNat]
          omega
        have hLt32 : decide (UInt64.ofNat m < 32) = true := by
          apply decide_eq_true
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hm
        have hBeqC : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
        simp only [hBeqC, hSub, hLt32, Bool.or_true, Bool.true_or, Bool.true_and]
      simp only [hAny, ↓reduceIte]
    rw [hEqProp]
    exact hNoForge info hAct (hOEq ▸ hPreNe)
  · have hEqPre : memReadPubkey tL.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) =
        memReadPubkey uD.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) := by
      refine memReadPubkey_eq_of_32bytes' fun m hm => ?_
      rw [hMemL]
      have hAnyF : ((cpiActiveInfos uD.mem inv).filterMap
          (cpiWriteWindowOf uD.mem prop inv · CpiWritebackMode.committed)).any
          (·.contains (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat m)) = false := by
        rw [List.any_eq_false]
        intro w hWMem
        obtain ⟨info, hAct, hWin⟩ := List.mem_filterMap.mp hWMem
        have hAllow : cpiMetaAllowsWrite uD.mem inv info = true := by
          unfold cpiWriteWindowOf at hWin
          cases hA : cpiMetaAllowsWrite uD.mem inv info
          · simp [hA] at hWin
          · rfl
        have hInInfo : info ∈ inv.infos := cpiActiveInfos_mem hAct
        obtain ⟨j, hKJ, hOJ, hLamJ, hDatJ, hLenJ⟩ := hInfosInSlots info hInInfo
        have hNeIJ : i ≠ j := by
          intro hEq
          subst hEq
          exact hHit ⟨info, hAct, hOJ, hAllow⟩
        rw [window_disjoint_other_slot_owner S hWin (hCl.1 info hInInfo) hNeIJ
          ⟨hKJ, hOJ, hLamJ, hDatJ, hLenJ⟩ hm]
        simp
      rw [hAnyF]
      rfl
    rw [hEqPre]
    exact hPreNe

/-- Master linked-vs-direct `InsOwnedTyped` transfer theorem:
    for any passing 9-byte Core liquidity CPI (`Ops 8/9/24/25`) under `realCoreCpi pid core` +
    `[pubkeyToBytes core]`, `InsOwnedTyped` on `commitTx c ms sg tD` implies `InsOwnedTyped` on
    `commitTx c ms sg tL`! -/
theorem linked_cpi_preserves_insOwnedTyped {c : Chain} {pid core : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hTyped : InsOwnedTyped c pid)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {uD tL tD : SvmState}
    {inv : CpiInvocation}
    (hInv : inv = decodeCpiInvocation uD.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      uD.callerProgramId uD.txDataAllocated uD.callerSlotPrivileges
      uD.slot uD.epochStartTimestamp uD.epoch uD.leaderScheduleEpoch uD.unixTimestamp uD.rent
      uD.callerSlotOrigDataLens)
    (hCpiD : uD.cpiHandler = realCoreCpi pid core) (hDirD : uD.linkedCalleeProgs = [])
    (hRunL : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] uD) = .ok 0 tL)
    (hRunD : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen uD = .ok 0 tD)
    (hHdrEq : ∀ (i : Fin ms.length) (x : Ptr), (S.slots.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr i.val).toNat + 88 → uD.mem x = S.slots.sPre.mem x)
    (hCl : CpiInfosClean uD.mem inv.infos)
    (hInfosInSlots : ∀ info ∈ inv.infos,
      ∃ j : Fin ms.length,
        info.keyPtr = S.slots.slotPtr j.val + 8 ∧ info.ownerPtr = S.slots.slotPtr j.val + 40 ∧
        info.lamportsPtr = S.slots.slotPtr j.val + 72 ∧ info.dataPtr = S.slots.slotPtr j.val + 88 ∧
        info.dataLen = UInt64.ofNat (S.slots.acct j).data.size)
    (hLen9 : inv.dataLen = 9)
    (hOpLiq : uD.mem inv.dataPtr = IxOp.depositInsurance ∨ uD.mem inv.dataPtr = IxOp.withdrawInsurance ∨
      uD.mem inv.dataPtr = IxOp.depositBuffer ∨ uD.mem inv.dataPtr = IxOp.withdrawBuffer)
    (hTypedD : InsOwnedTyped (commitTx c ms sg tD) pid) :
    InsOwnedTyped (commitTx c ms sg tL) pid := by
  subst hInv
  let inv := decodeCpiInvocation uD.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    uD.callerProgramId uD.txDataAllocated uD.callerSlotPrivileges
    uD.slot uD.epochStartTimestamp uD.epoch uD.leaderScheduleEpoch uD.unixTimestamp uD.rent
    uD.callerSlotOrigDataLens
  by_cases hIsCore : memReadPubkey uD.mem inv.progKeyPtr = core
  · obtain ⟨hPriv, _, hRc0, tD', hRunD', hMemL, hMemD⟩ :=
      sysInvokeSignedC_linked_to_direct hCpiD hDirD hRunL
    have hTD' : tD' = tD := (SvmStep.ok.inj (hRunD'.symm.trans hRunD)).2
    rw [hTD'] at hMemD
    let prop := (realCoreCpi pid core uD.mem inv).2
    have hMemL' : ∀ a, tL.mem a = if ((cpiActiveInfos uD.mem inv).filterMap
        (cpiWriteWindowOf uD.mem prop inv · CpiWritebackMode.committed)).any (·.contains a)
        then prop a else uD.mem a := by
      intro a
      have h1 := hMemL a
      have hModeC : cpiModeOf (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] uD) inv =
          CpiWritebackMode.committed := by
        unfold cpiModeOf swapCpi
        have hB : memReadBytes uD.mem inv.progKeyPtr 32 = pubkeyToBytes core :=
          (memReadBytes_32_eq_pubkeyToBytes_mem uD.mem inv.progKeyPtr).trans (congrArg pubkeyToBytes hIsCore)
        change (if ([pubkeyToBytes core] : List (List UInt8)).contains
          (memReadBytes uD.mem inv.progKeyPtr 32) then CpiWritebackMode.committed
          else CpiWritebackMode.direct) = CpiWritebackMode.committed
        rw [hB]
        simp
      rw [hModeC] at h1
      exact h1
    have hMemD' : ∀ a, tD.mem a = if ((cpiActiveInfos uD.mem inv).filterMap
        (cpiWriteWindowOf uD.mem prop inv · CpiWritebackMode.direct)).any (·.contains a)
        then prop a else uD.mem a := hMemD
    have hOwnHdr (i : Fin ms.length) :
        memReadPubkey uD.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) = (S.slots.acct i).owner := by
      have hFits := (S.facts i.val i.isLt).fits
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hOwnNW : (S.slots.slotPtr i.val + ABI.accOwnerOffset).toNat = (S.slots.slotPtr i.val).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      have hEq : memReadPubkey uD.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) =
          memReadPubkey S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) :=
        memReadPubkey_eq_of_32bytes' fun k hk => by
          have hA : (S.slots.slotPtr i.val + ABI.accOwnerOffset + UInt64.ofNat k).toNat =
              (S.slots.slotPtr i.val).toNat + 40 + k := by
            rw [u64_add_ofNat_toNat_noWrap (by omega), hOwnNW]
          exact hHdrEq i _ (by omega) (by omega)
      rw [hEq]
      exact (S.facts i.val i.isLt).owner
    have hLenHdr (i : Fin ms.length) :
        uD.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
          UInt64.ofNat (S.slots.acct i).data.size := by
      have hFits := (S.facts i.val i.isLt).fits
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hLenNW : (S.slots.slotPtr i.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr i.val).toNat + 80 :=
        u64_add_toNat_noWrap (by omega)
      have hEq : uD.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) :=
        readU64_eq_of_mem_eq fun k hk => by
          have hA : (S.slots.slotPtr i.val + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
              (S.slots.slotPtr i.val).toNat + 80 + k := by
            rw [u64_add_ofNat_toNat_noWrap (by omega), hLenNW]
          exact hHdrEq i _ (by omega) (by omega)
      rw [hEq]
      exact (S.facts i.val i.isLt).dataLen
    have hSelfLen : ∀ info ∈ inv.infos, memReadU64 uD.mem (info.lamportsPtr + 8) = info.dataLen := by
      intro info hIn
      obtain ⟨j, _, _, hLamJ, _, hLenJ⟩ := hInfosInSlots info hIn
      have hFits := (S.facts j.val j.isLt).fits
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hPtrEq : info.lamportsPtr + 8 = S.slots.slotPtr j.val + ABI.accDataLenOffset := by
        apply UInt64.toNat_inj.mp
        rw [hLamJ, u64_add_toNat_noWrap (by
          rw [u64_add_toNat_noWrap (by omega), h72]
          omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), h72, h8, h80]
      rw [hPtrEq, memReadU64_eq_readU64, hLenHdr j, hLenJ]
    intro k aL hLkL hOwnL
    by_cases hWr : metaIsWritable ms k = true
    · have hMemK : k ∈ ms.map TxAccMeta.key := by
        unfold metaIsWritable at hWr
        rw [List.any_eq_true] at hWr
        obtain ⟨m, hMIn, hMEq⟩ := hWr
        have hK : m.key = k := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hMEq).1
        exact List.mem_map.mpr ⟨m, hMIn, hK⟩
      obtain ⟨iNat, hiLt, hiK⟩ := List.mem_iff_getElem.mp hMemK
      simp only [List.length_map] at hiLt
      simp only [List.getElem_map] at hiK
      let i : Fin ms.length := ⟨iNat, hiLt⟩
      have hILtSp : i.val < (txAccSpecs c ms sg).length := by
        rw [txAccSpecs_length]
        exact i.isLt
      have hNdI : ((txAccSpecs c ms sg)[i.val]'hILtSp).isDup = false :=
        S.slots.hNonDup i (S.nonDup i)
      by_cases hOwnPre : (S.slots.acct i).owner = pid
      · have hSlotPropEq : ∀ x : Ptr, (S.slots.slotPtr i.val).toNat ≤ x.toNat →
            x.toNat < (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size →
            (realCoreCpi pid core uD.mem inv).2 x = uD.mem x := by
          intro x hx1 hx2
          have hInfI := S.slots.slot_info (S.nonDup i)
          have hFitsI := (S.facts i.val i.isLt).fits
          refine real_core_preserves_pid_acc_mem hCorePid hCoreSpl hCore22 hCoreSys hPidSpl hPidSys
            hIsCore hOpLiq hCl hPriv hRc0 hSelfLen (Nat.le_trans hInfI.1 hx1) ?_
          intro info hInInfo hOwnInfoNe hInSpan
          obtain ⟨j, hKJ, hOJ, _, _, hLJ⟩ := hInfosInSlots info hInInfo
          have hFitsJ := (S.facts j.val j.isLt).fits
          have hNeIJ : i ≠ j := by
            intro hEq
            subst hEq
            have hOJ' : info.ownerPtr = S.slots.slotPtr i.val + ABI.accOwnerOffset := hOJ
            rw [hOJ', hOwnHdr i] at hOwnInfoNe
            exact hOwnInfoNe hOwnPre
          have hVal := S.bounds.valid_input pid
          have hJLt : j.val < (txAccSpecs c ms sg).length := by
            rw [txAccSpecs_length]
            exact j.isLt
          have hSep := hVal.slots_disjoint hILtSp hJLt (fun h => hNeIJ (Fin.ext h))
          unfold spansDisjoint at hSep
          have hFitsI' : (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hFitsI
          have hFitsJ' : (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hFitsJ
          have hStrI' : 88 + (S.slots.acct i).data.size ≤ ((txAccSpecs c ms sg)[i.val]'hILtSp).stride.toNat := by
            have h1 : 88 + (S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
                ((txAccSpecs c ms sg)[i.val]'hILtSp).stride.toNat :=
              (CpiSlotEffect.slot_bounds hVal hILtSp hNdI).2
            have h2 : S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
                UInt64.ofNat (S.slots.acct i).data.size := (S.facts i.val i.isLt).dataLen
            rw [h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
          have hStrJ' : 88 + (S.slots.acct j).data.size ≤ ((txAccSpecs c ms sg)[j.val]'hJLt).stride.toNat := by
            have h1 : 88 + (S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat ≤
                ((txAccSpecs c ms sg)[j.val]'hJLt).stride.toNat :=
              (CpiSlotEffect.slot_bounds hVal hJLt (S.slots.hNonDup j (S.nonDup j))).2
            have h2 : S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
                UInt64.ofNat (S.slots.acct j).data.size := (S.facts j.val j.isLt).dataLen
            rw [h2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
          have hSub8 : (info.keyPtr - 8).toNat = (S.slots.slotPtr j.val).toNat := by
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have hKJN : info.keyPtr.toNat = (S.slots.slotPtr j.val).toNat + 8 := by
              rw [hKJ, u64_add_toNat_noWrap (by omega), h8]
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hKJN, h8]
            omega
          have hLenN : info.dataLen.toNat = (S.slots.acct j).data.size := by
            rw [hLJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          unfold inSpanNat at hInSpan
          have hPtrI : S.slots.slotPtr i.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val := rfl
          have hPtrJ : S.slots.slotPtr j.val = accPtr ACC_MEM_LO (txAccSpecs c ms sg) j.val := rfl
          rw [hPtrI] at hx1 hx2
          rw [hPtrJ] at hSub8
          omega
        have hSlotMemL : ∀ x : Ptr, (S.slots.slotPtr i.val).toNat ≤ x.toNat →
            x.toNat < (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size →
            tL.mem x = uD.mem x := fun x hx1 hx2 => by
          rw [hMemL' x, show prop x = uD.mem x from hSlotPropEq x hx1 hx2]
          simp only [ite_self]
        have hSlotMemD : ∀ x : Ptr, (S.slots.slotPtr i.val).toNat ≤ x.toNat →
            x.toNat < (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size →
            tD.mem x = uD.mem x := fun x hx1 hx2 => by
          rw [hMemD' x, show prop x = uD.mem x from hSlotPropEq x hx1 hx2]
          simp only [ite_self]
        have hSlotMemEq : ∀ x : Ptr, (S.slots.slotPtr i.val).toNat ≤ x.toNat →
            x.toNat < (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size →
            tL.mem x = tD.mem x := fun x hx1 hx2 =>
          (hSlotMemL x hx1 hx2).trans (hSlotMemD x hx1 hx2).symm
        have hFitsI := (S.facts i.val i.isLt).fits
        have hLenTL : tL.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset) =
            UInt64.ofNat (S.slots.acct i).data.size := by
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hLenNW : (S.slots.slotPtr i.val + ABI.accDataLenOffset).toNat =
              (S.slots.slotPtr i.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
          rw [← hLenHdr i]
          exact readU64_eq_of_mem_eq fun m hm => by
            have hA : (S.slots.slotPtr i.val + ABI.accDataLenOffset + UInt64.ofNat m).toNat =
                (S.slots.slotPtr i.val).toNat + 80 + m := by
              rw [u64_add_ofNat_toNat_noWrap (by omega), hLenNW]
            exact hSlotMemL _ (by omega) (by omega)
        have hLamEq : tL.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) =
            tD.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) := by
          have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
          have hLamNW : (S.slots.slotPtr i.val + ABI.accLamportsOffset).toNat =
              (S.slots.slotPtr i.val).toNat + 72 := u64_add_toNat_noWrap (by omega)
          exact readU64_eq_of_mem_eq fun m hm => by
            have hA : (S.slots.slotPtr i.val + ABI.accLamportsOffset + UInt64.ofNat m).toNat =
                (S.slots.slotPtr i.val).toNat + 72 + m := by
              rw [u64_add_ofNat_toNat_noWrap (by omega), hLamNW]
            exact hSlotMemEq _ (by omega) (by omega)
        have hLamNzL : tL.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
          intro hZ
          have hNone := commitTx_slot_reaped c ms sg tL hWr i.isLt hiK hNdI hZ
          rw [hNone] at hLkL
          cases hLkL
        have hLamNzD : tD.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 :=
          hLamEq ▸ hLamNzL
        have hLiveL := commitTx_slot_live c ms sg tL hWr i.isLt hiK hNdI hLamNzL
        have hLiveD := commitTx_slot_live c ms sg tD hWr i.isLt hiK hNdI hLamNzD
        have hFitsI' : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val).toNat + 88 + (S.slots.acct i).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hFitsI
        have hReadEq := readChainAcctFromSlot_eq_of_slot_mem
          (k := k) (sp := accPtr ACC_MEM_LO (txAccSpecs c ms sg) i.val) (isEx := (c.acctOrEmpty k).executable)
          hLenTL (by omega) hSlotMemEq
        have hLkD : (commitTx c ms sg tD).accts k = some aL := by
          rw [hLiveD, ← hReadEq, ← hLiveL]
          exact hLkL
        exact hTypedD k aL hLkD hOwnL
      · exfalso
        have hOwnPostEq : aL.owner = memReadPubkey tL.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) := by
          have h1 := commitTx_slot_owner c ms sg tL i.isLt hiK hNdI hWr hLkL
          rw [← memReadPubkey_eq_readPubkey] at h1
          exact h1
        have hOwnNeTL : memReadPubkey tL.mem (S.slots.slotPtr i.val + ABI.accOwnerOffset) ≠ pid :=
          committed_owner_ne_pid S hMemL' hCl hInfosInSlots
            (fun info hAct hNot => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys
              uD.mem inv info (hIsCore.symm ▸ hCorePid) hLen9 hOpLiq hCl hPriv hRc0 hAct hNot)
            (by
              rw [hOwnHdr i]
              exact hOwnPre)
        exact hOwnNeTL (hOwnPostEq.symm.trans hOwnL)
    · have hPres := commitTx_not_writable_eq c ms sg tL (Bool.eq_false_iff.mpr hWr)
      rw [hPres] at hLkL
      exact hTyped k aL hLkL hOwnL
  · have hEqStep := sysInvokeSignedC_nonCore (ixPtr := ixPtr) (infosPtr := infosPtr)
      (infosLen := infosLen) (seedsPtr := seedsPtr) (seedsLen := seedsLen) hCpiD hDirD hIsCore
    rw [hRunL, hRunD] at hEqStep
    obtain ⟨_, hSwEq⟩ := SvmStep.ok.inj hEqStep
    have hMemEq : tL.mem = tD.mem := by
      rw [hSwEq]
      rfl
    have hComEq := commitTx_eq_of_mem_eq c ms sg (s1 := tL) (s2 := tD) hMemEq
    rw [hComEq]
    exact hTypedD

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."

end Percolator.Insurance.Proofs
