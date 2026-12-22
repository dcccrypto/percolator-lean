import Percolator.Core.Proofs.TradeAndLiqHelpers
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.ConstructiveCpiFwd
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher

/-!
# Percolator.Core.Proofs.TradeMatcherCpiNV

Concrete witness fixture and CPI invocation step proofs for Op 23
(`IxOp.tradeWithMatcher`) non-vacuity.
-/
namespace Percolator.Core.Proofs.TradeMatcherWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open LeanSVM.Verify.ChainLiveness (inSlotOwnerDataLen_disj_data_write)
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot mulDiv64CeilSat_foot TradeW SolventW
   prep_mkt ctx_cells cell_toNat wspan_range)
open Percolator.Verify.PromiseCoreMatcherFootprints
  (prep_slots matcherCpi_three_stack matcherCpi_single_stack)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
  (quad CallW LoopW callW_spans tail_rel fullB offered)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk witPolicy)

/-! ### 4b. Op 23 (`TradeWithMatcher`): Concrete Forward Witness & Non-Vacuity -/

def twmLpPfl : ChainAcct :=
  ⟨wk 14, wk 1, 1, Percolator.Verify.PromiseCoreWindDownCranksFwd.wb 976
    [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (24, 10), (56, 15),
     (88, 5), (112, 21), (144, 1), (145, 2), (152, 7), (160, 11), (192, 1)], false⟩

def twmProgAcct : ChainAcct := ⟨wk 20, Pubkey.zero, 1, ByteArray.empty, true⟩

def twmCtxAcct : ChainAcct :=
  ⟨wk 21, wk 20, 1, Percolator.Verify.PromiseCoreWindDownCranksFwd.wb 32 [(31, 1)], false⟩

def twmChain : Chain :=
  WitnessAuto.mkChain 1
    [Percolator.Verify.PromiseCoreKernelFwd.wDex,
     Percolator.Verify.PromiseCoreKernelFwd.wMkt,
     Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2,
     twmLpPfl, twmProgAcct, twmCtxAcct]

def twmMetas : List TxAccMeta :=
  tradeWithMatcherMetas (wk 10) (wk 12) (wk 13) (wk 14) (wk 20) (wk 21) [wk 11]

def twmIx : ByteArray := tradeWithMatcherSingleIx 1 1 1 200

def twmRetBytes : ByteArray :=
  Percolator.Verify.PromiseCoreWindDownCranksFwd.wb 32
    [(0, 0x4D), (1, 0x52), (2, 0x45), (3, 0x54), (8, 1), (16, 200), (24, 1)]

def twmStub : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr == splTokenProgId ||
      memReadPubkey mem inv.progKeyPtr == Pubkey.zero then
    defaultCpiHandler mem inv
  else if memReadPubkey mem inv.progKeyPtr == wk 20 then
    match inv.infos with
    | [info] =>
      if cpiMetaAllowsWrite mem inv info && memEq32 mem info.ownerPtr inv.progKeyPtr &&
          decide (32 ≤ info.dataLen.toNat) &&
          decide (info.ownerPtr.toNat + 32 ≤ info.dataPtr.toNat ∨
            info.dataPtr.toNat + 32 ≤ info.ownerPtr.toNat) then
        let p := info.dataPtr
        (0, fun a =>
          if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 32 then
            byteArrayRead twmRetBytes (a.toNat - p.toNat)
          else mem a)
      else (1, mem)
    | _ => (1, mem)
  else (1, mem)

theorem twmSetup : LocalTxSetup twmChain twmMetas [wk 13] twmIx (wk 1) :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem validInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s1.mem = s2.mem) (hv : ValidSerializedInput s1 input accs ixLen) :
    ValidSerializedInput s2 input accs ixLen := by
  have hU8 : ∀ p, s2.readU8 p = s1.readU8 p := fun p => congrFun hMem.symm p
  have hU64 : ∀ p, s2.readU64 p = s1.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32
    simp only [hMem]
  have hPk : ∀ p, readPubkey s2 p = readPubkey s1 p := fun p => by
    unfold readPubkey
    simp only [hU64]
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, (hU64 _).trans hv.numAccsEq,
    fun k hk => ?_, (hU64 _).trans hv.ixLenEq⟩
  have hS := hv.slotsValid k hk
  unfold ValidAccSlot at hS ⊢
  by_cases hd : (accs[k]'hk).isDup = true
  · simp only [hd, ite_true] at hS ⊢
    simpa only [hU8] using hS
  · simp only [hd] at hS ⊢
    simpa only [hU8, hU64, hPk] using hS

theorem validInput_with_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hCpi : VerifyCpiHandler) :
    ValidSerializedInput (serializeTxWithCpi c ms sg ix pid hCpi) ACC_MEM_LO
      S.slots.specs (UInt64.ofNat ix.size) :=
  validInput_of_mem_eq (s1 := S.slots.sPre) (s2 := serializeTxWithCpi c ms sg ix pid hCpi)
    rfl S.slots.validInput

theorem twm_specs_len : twmSetup.slots.specs.length = 7 :=
  txAccSpecs_length twmChain twmMetas [wk 13]

theorem twmIx_size : twmIx.size = 20 := by
  decide +kernel

theorem twm_all_nonDup : ∀ i : Fin 7, twmSetup.slots.nonDup i = true := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨0, by decide⟩ = true)
  | 1 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨1, by decide⟩ = true)
  | 2 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨2, by decide⟩ = true)
  | 3 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨3, by decide⟩ = true)
  | 4 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨4, by decide⟩ = true)
  | 5 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨5, by decide⟩ = true)
  | 6 => exact (by decide +kernel : twmSetup.slots.nonDup ⟨6, by decide⟩ = true)

theorem twm_readU64_writeU8 {u : SvmState} {p q : UInt64} {v : UInt8}
    (h : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    (u.writeU8 q v).readU64 p = u.readU64 p :=
  readU64_eq_of_memEqRange hp fun x hx => by
    have hNe : x ≠ q := fun e => by
      subst e
      have h1 := hx.1
      have h2 := hx.2
      have h8N : (8 : UInt64).toNat = 8 := rfl
      omega
    simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]

theorem twm_spec4_info :
    (twmSetup.slots.specs[4]'(twm_specs_len ▸ (by decide : 4 < 7))).isDup = false ∧
    (twmSetup.slots.specs[4]'(twm_specs_len ▸ (by decide : 4 < 7))).isExecutable ≠ 0 := by
  decide +kernel

theorem twm_spec5_info :
    (twmSetup.slots.specs[5]'(twm_specs_len ▸ (by decide : 5 < 7))).isDup = false ∧
    (twmSetup.slots.specs[5]'(twm_specs_len ▸ (by decide : 5 < 7))).isSigner = 0 ∧
    (twmSetup.slots.specs[5]'(twm_specs_len ▸ (by decide : 5 < 7))).isWritable = 1 ∧
    (twmSetup.slots.specs[5]'(twm_specs_len ▸ (by decide : 5 < 7))).isExecutable = 0 := by
  decide +kernel

theorem twm_priv5 :
    twmSetup.slots.sPre.callerSlotPrivileges (twmSetup.slots.slotPtr 5 + ABI.accLamportsOffset) =
      some (false, true) := by
  decide +kernel

theorem twm_unpack_ok :
    TxForward.TxExecState (fun _ => False) (TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO)
      (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub)
      (twmSetup.slots.slotPtr 0, twmSetup.slots.slotPtr 1, twmSetup.slots.slotPtr 2,
       twmSetup.slots.slotPtr 3, twmSetup.slots.slotPtr 4, twmSetup.slots.slotPtr 5,
       TxBuilderAuto.ixSlice twmSetup.slots, twmSetup.slots.progIdPtr)
      (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) := by
  apply TxForward.fwd_of_eq
  unfold TradeWithMatcherPrefixAccs.unpack LeanSVM.Verify.unpack6 Input.parseStrict6
  have hv := validInput_with_cpi twmSetup twmStub
  have hP6 : Input.parse6 ACC_MEM_LO (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) =
      .ok (twmSetup.slots.slotPtr 0, twmSetup.slots.slotPtr 1, twmSetup.slots.slotPtr 2,
        twmSetup.slots.slotPtr 3, twmSetup.slots.slotPtr 4, twmSetup.slots.slotPtr 5,
        TxBuilderAuto.ixSlice twmSetup.slots, twmSetup.slots.progIdPtr)
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) :=
    hv.parse6_valid (twm_specs_len ▸ (by decide : 6 ≤ 7))
  have hMem0 : (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub).mem =
      twmSetup.slots.sPre.mem := rfl
  have hNonDup (k : Nat) (hk : k < 6) :
      AccountView.requireNonDup (twmSetup.slots.slotPtr k) PErr.aliasedAccounts
        (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) =
        .ok () (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub) :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨by
      change (serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub).mem _ = _
      rw [hMem0]
      exact (twmSetup.facts k (Nat.lt_trans hk (by decide))).marker, rfl⟩
  simp only [Bind.bind, SolanaM.bind, pure, SolanaM.pure, hP6, hNonDup, Nat.reduceLT]

private theorem twm_cpi_sys {sP sCall : SvmState}
    (hAccAgree : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → sP.mem a = twmSetup.slots.sPre.mem a)
    (hDlen5 : sP.readU64 (twmSetup.slots.slotPtr 5 + ABI.accDataLenOffset) = 32)
    (hCallSp : sCall.stackSp = STACK_MEM_HI - 688)
    (hCallSlot : sCall.slot = 1)
    (hCallHdl : sCall.cpiHandler = twmStub)
    (hCallBase : sCall.cpiBaselineMem = none)
    (hCallLink : sCall.linkedCalleeProgs = [])
    (hCallAlloc : sCall.txDataAllocated = 0)
    (hCallOrig : sCall.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens)
    (hCallOutside : ∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → sCall.mem a = sP.mem a)
    (hDecInv : decodeCpiInvocation sCall.mem (STACK_MEM_HI - 688) (STACK_MEM_HI - 688 + 56) 1 0 0
      sCall.callerProgramId sCall.txDataAllocated sCall.callerSlotPrivileges
      sCall.slot sCall.epochStartTimestamp sCall.epoch sCall.leaderScheduleEpoch
      sCall.unixTimestamp sCall.rent sCall.callerSlotOrigDataLens =
      { progKeyPtr := AccountView.keyPtr (twmSetup.slots.slotPtr 4),
        metasPtr := STACK_MEM_HI - 688 + 40, metasLen := 1,
        dataPtr := STACK_MEM_HI - 480, dataLen := 80,
        infos := [⟨STACK_MEM_HI - 688 + 56, AccountView.keyPtr (twmSetup.slots.slotPtr 5),
          twmSetup.slots.slotPtr 5 + ABI.accLamportsOffset, 32,
          AccountView.dataPtr (twmSetup.slots.slotPtr 5),
          AccountView.ownerPtr (twmSetup.slots.slotPtr 5), false, true⟩],
        seedsPtr := 0, seedsLen := 0,
        callerProgramId := sCall.callerProgramId, txDataAllocated := 0,
        callerSlotPrivileges := twmSetup.slots.sPre.callerSlotPrivileges,
        callerSlots := decodeCpiCallerSlots sCall.mem sCall.callerSlotOrigDataLens,
        slot := 1, epochStartTimestamp := sCall.epochStartTimestamp,
        epoch := sCall.epoch, leaderScheduleEpoch := sCall.leaderScheduleEpoch,
        unixTimestamp := sCall.unixTimestamp, rent := sCall.rent })
    (hMetaK : memReadU64 sCall.mem (STACK_MEM_HI - 688 + 40) = AccountView.keyPtr (twmSetup.slots.slotPtr 5))
    (hMetaW : sCall.mem (STACK_MEM_HI - 688 + 40 + 8) = 1)
    (hMetaS : sCall.mem (STACK_MEM_HI - 688 + 40 + 9) = 0)
    (hInfoLen : memReadU64 sCall.mem (STACK_MEM_HI - 688 + 56 + 16) = 32) :
    ∃ sC,
      (do
        let rc ← sysInvokeSignedC (STACK_MEM_HI - 688) (STACK_MEM_HI - 688 + 56) 1 0 0
        SolanaM.require (rc == 0) rc) sCall = .ok () sC ∧
      sC.stackSp = STACK_MEM_HI - 688 ∧
      sC.slot = 1 ∧
      (∀ a : Ptr, (twmSetup.slots.dataPtr 5).toNat ≤ a.toNat → a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32 →
        sC.mem a = byteArrayRead twmRetBytes (a.toNat - (twmSetup.slots.dataPtr 5).toNat)) ∧
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat →
        ¬ ((twmSetup.slots.dataPtr 5).toNat ≤ a.toNat ∧ a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32) →
        sC.mem a = twmSetup.slots.sPre.mem a) ∧
      (∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < STACK_MEM_HI.toNat →
        sC.mem a = sP.mem a) := by
  let S := twmSetup
  let p4 := S.slots.slotPtr 4
  let p5 := S.slots.slotPtr 5
  let d5 := S.slots.dataPtr 5
  let buf : UInt64 := STACK_MEM_HI - 688
  let info5 : CpiAccountInfo :=
    ⟨buf + 56, AccountView.keyPtr p5, p5 + ABI.accLamportsOffset, 32,
     AccountView.dataPtr p5, AccountView.ownerPtr p5, false, true⟩
  change memReadU64 sCall.mem (buf + 40) = AccountView.keyPtr p5 at hMetaK
  change sCall.mem (buf + 40 + 8) = 1 at hMetaW
  change sCall.mem (buf + 40 + 9) = 0 at hMetaS
  change memReadU64 sCall.mem (buf + 56 + 16) = 32 at hInfoLen
  change decodeCpiInvocation sCall.mem buf (buf + 56) 1 0 0
      sCall.callerProgramId sCall.txDataAllocated sCall.callerSlotPrivileges
      sCall.slot sCall.epochStartTimestamp sCall.epoch sCall.leaderScheduleEpoch
      sCall.unixTimestamp sCall.rent sCall.callerSlotOrigDataLens =
      { progKeyPtr := AccountView.keyPtr p4, metasPtr := buf + 40, metasLen := 1,
        dataPtr := STACK_MEM_HI - 480, dataLen := 80, infos := [info5],
        seedsPtr := 0, seedsLen := 0,
        callerProgramId := sCall.callerProgramId, txDataAllocated := 0,
        callerSlotPrivileges := S.slots.sPre.callerSlotPrivileges,
        callerSlots := decodeCpiCallerSlots sCall.mem sCall.callerSlotOrigDataLens,
        slot := 1, epochStartTimestamp := sCall.epochStartTimestamp,
        epoch := sCall.epoch, leaderScheduleEpoch := sCall.leaderScheduleEpoch,
        unixTimestamp := sCall.unixTimestamp, rent := sCall.rent } at hDecInv
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h576 : (STACK_MEM_HI - 576).toNat ≤ STACK_MEM_HI.toNat := by decide
  have hInfo4 := S.slots.slot_info (i := ⟨4, by decide⟩) (twm_all_nonDup ⟨4, by decide⟩)
  have hInfo5 := S.slots.slot_info (i := ⟨5, by decide⟩) (twm_all_nonDup ⟨5, by decide⟩)
  have hp4Lo : ACC_MEM_LO.toNat ≤ p4.toNat := hInfo4.1
  have hp4Hi : p4.toNat + 88 < 2 ^ 64 := by
    have h4B : p4.toNat + 88 + (S.slots.acct ⟨4, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo4.2.1
    omega
  have hp5Lo : ACC_MEM_LO.toNat ≤ p5.toNat := hInfo5.1
  have hp5Hi : p5.toNat + 120 < 2 ^ 64 := by
    have h5B : p5.toNat + 88 + (S.slots.acct ⟨5, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
    have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 32 := rfl
    omega
  have hd5Eq : d5.toNat = p5.toNat + 88 := by
    change (p5 + 88).toNat = p5.toNat + 88
    exact u64_add_toNat_noWrap (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      omega)
  have hP5Add (c : UInt64) (hc : c.toNat ≤ 88) : (p5 + c).toNat = p5.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hP4Add (c : UInt64) (hc : c.toNat ≤ 88) : (p4 + c).toNat = p4.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  generalize hInv : decodeCpiInvocation sCall.mem buf (buf + 56) 1 0 0
    sCall.callerProgramId sCall.txDataAllocated sCall.callerSlotPrivileges
    sCall.slot sCall.epochStartTimestamp sCall.epoch sCall.leaderScheduleEpoch
    sCall.unixTimestamp sCall.rent sCall.callerSlotOrigDataLens = inv
  rw [hInv] at hDecInv
  have hMetas : decodeCpiMetas sCall.mem (buf + 40) 1 = [⟨AccountView.keyPtr p5, true, false⟩] := by
    unfold decodeCpiMetas
    simp only [hMetaK, hMetaW, hMetaS, bne_self_eq_false,
      show ((1 : UInt8) != 0) = true from rfl]
    rfl
  have hPriv5 : S.slots.sPre.callerSlotPrivileges (p5 + ABI.accLamportsOffset) = some (false, true) :=
    twm_priv5
  have hMemEqSelf (p : Ptr) : memEq32 sCall.mem p p = true := by
    unfold memEq32
    simp only [beq_self_eq_true, Bool.and_self]
  have hOwnEq : memEq32 sCall.mem (AccountView.ownerPtr p5) (AccountView.keyPtr p4) = true := by
    have hPreEq : readPubkey S.slots.sPre (AccountView.ownerPtr p5) =
        readPubkey S.slots.sPre (AccountView.keyPtr p4) := by
      have h1 : readPubkey S.slots.sPre (AccountView.ownerPtr p5) = wk 20 :=
        (S.facts 5 (by decide)).owner.trans rfl
      have h2 : readPubkey S.slots.sPre (AccountView.keyPtr p4) = wk 20 :=
        (S.facts 4 (by decide)).key
      exact h1.trans h2.symm
    have hA1 : readPubkey sCall (AccountView.ownerPtr p5) = readPubkey S.slots.sPre (AccountView.ownerPtr p5) := by
      have h40 := hP5Add 40 (by decide)
      have hNw : (AccountView.ownerPtr p5).toNat + 32 ≤ 2 ^ 64 := by
        change (p5 + 40).toNat + 32 ≤ 2 ^ 64
        have : (40 : UInt64).toNat = 40 := rfl
        omega
      refine readPubkey_eq_of_memEqRange hNw fun x hx => ?_
      have h1 : (p5 + 40).toNat ≤ x.toNat := hx.1
      exact (hCallOutside x (by omega)).trans (hAccAgree x (by omega))
    have hA2 : readPubkey sCall (AccountView.keyPtr p4) = readPubkey S.slots.sPre (AccountView.keyPtr p4) := by
      have h8 := hP4Add 8 (by decide)
      have hNw : (AccountView.keyPtr p4).toNat + 32 ≤ 2 ^ 64 := by
        change (p4 + 8).toNat + 32 ≤ 2 ^ 64
        have : (8 : UInt64).toNat = 8 := rfl
        omega
      refine readPubkey_eq_of_memEqRange hNw fun x hx => ?_
      have h1 : (p4 + 8).toNat ≤ x.toNat := hx.1
      exact (hCallOutside x (by omega)).trans (hAccAgree x (by omega))
    exact (memEq32_iff_readPubkey sCall _ _).mpr ((hA1.trans hPreEq).trans hA2.symm)
  have hAgreeCall (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
      sCall.mem x = S.slots.sPre.mem x :=
    (hCallOutside x (by omega)).trans (hAccAgree x hx)
  have hCsc5 : AgaveAuto.CallerSlotConsistent S.slots.sPre p5 true :=
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots ⟨5, by decide⟩
      (twm_all_nonDup ⟨5, by decide⟩) (mustBeNonExec := true) rfl
  have hPrivOk : cpiPrivilegesValid sCall.mem inv = true := by
    have hSeeds : cpiSignerSeedsValid sCall.mem inv = true := by
      unfold cpiSignerSeedsValid
      rw [show inv.seedsLen = 0 from congrArg CpiInvocation.seedsLen hDecInv]
      rfl
    have hFlags : cpiMetaFlagsValid sCall.mem (buf + 40) 1 = true := by
      unfold cpiMetaFlagsValid
      simp only [hMetaW, hMetaS, show cpiMetaFlagsValid sCall.mem (buf + 40 + 16) 0 = true from rfl]
      decide
    have hAll : (decodeCpiMetas sCall.mem (buf + 40) 1).all (fun m =>
        if inv.callerSlots.isEmpty then
          match inv.infos.find? (fun info => memEq32 sCall.mem info.keyPtr m.pubkeyPtr) with
          | none => false
          | some info =>
            let (origSigner, origWritable) :=
              cpiCallerPrivileges inv.callerSlotPrivileges sCall.mem info
            (!m.isWritable || origWritable) &&
            (!m.isSigner || origSigner ||
              cpiSignedBySeeds sCall.mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)
        else
          match cpiCallerSlotLookup sCall.mem inv m.pubkeyPtr with
          | none => false
          | some cs =>
            let hasInfo := cs.isExecutable ||
              (inv.infos.find? (fun info => memEq32 sCall.mem info.keyPtr m.pubkeyPtr)).isSome
            let (origSigner, origWritable) :=
              cpiCallerPrivileges inv.callerSlotPrivileges sCall.mem cs.info
            hasInfo &&
            (!m.isWritable || (origWritable && !cs.isExecutable)) &&
            (!m.isSigner || origSigner ||
              cpiSignedBySeeds sCall.mem inv.callerProgramId cs.info.keyPtr inv.seedsPtr inv.seedsLen)) =
        true := by
      rw [hMetas]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hInvSlots : inv.callerSlots = decodeCpiCallerSlots sCall.mem S.slots.sPre.callerSlotOrigDataLens :=
        (congrArg CpiInvocation.callerSlots hDecInv).trans (by rw [hCallOrig])
      have hInvInfos : inv.infos = [info5] := congrArg CpiInvocation.infos hDecInv
      have hInvPrivs : inv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges :=
        congrArg CpiInvocation.callerSlotPrivileges hDecInv
      rcases hCsc5 with ⟨_, hEmp⟩ | ⟨cs, _, hCsEx, _, hCsLam, hCsFind⟩
      · have hE : inv.callerSlots = [] := hInvSlots.trans (hEmp sCall.mem hAgreeCall)
        simp only [hE, List.isEmpty_nil, ↓reduceIte, hInvInfos, List.find?_cons, info5, hMemEqSelf,
          cpiCallerPrivileges, hInvPrivs, hPriv5, Bool.not_true, Bool.not_false, Bool.false_or,
          Bool.true_or, Bool.and_true]
      · have hF : cpiCallerSlotLookup sCall.mem inv (AccountView.keyPtr p5) = some cs := by
          unfold cpiCallerSlotLookup
          rw [hInvSlots]
          exact hCsFind sCall.mem hAgreeCall
        have hCsExF : cs.isExecutable = false := by simpa using hCsEx
        split
        · simp only [hInvInfos, List.find?_cons, info5, hMemEqSelf,
            cpiCallerPrivileges, hInvPrivs, hPriv5, Bool.not_true, Bool.not_false, Bool.false_or,
            Bool.true_or, Bool.and_true]
        · simp only [hF, hCsExF, hInvInfos, List.find?_cons, info5, hMemEqSelf,
            Option.isSome_some, cpiCallerPrivileges, hInvPrivs, hCsLam, hPriv5,
            Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.and_true]
    unfold cpiPrivilegesValid
    rw [hSeeds, show inv.metasLen = 1 from congrArg CpiInvocation.metasLen hDecInv,
      show inv.metasPtr = buf + 40 from congrArg CpiInvocation.metasPtr hDecInv]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show decide ((1 : UInt64) > 255) = false from by decide,
      show ((1 : UInt64) != 0) = true from rfl,
      show (buf + 40 == 0) = false from by decide,
      show ((1 : UInt64) == 0) = false from rfl,
      show (1 : UInt64).toNat = 1 from rfl, hFlags,
      Bool.true_and, Bool.or_self]
    exact hAll
  have hAccsOk : cpiAccountInfosValid sCall.mem inv = true := by
    refine cpiAccountInfosValid_of_all sCall.mem inv ?_ ?_
    · simp only [hDecInv, List.all_cons, List.all_nil, Bool.and_true, info5, cpiAccountInfoPinned,
        AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr,
        show ABI.accKeyOffset = 8 from rfl, show ABI.accOwnerOffset = 40 from rfl,
        show ABI.accLamportsOffset = 72 from rfl, show ABI.accDataOffset = 88 from rfl,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      have hK := hP5Add 8 (by decide)
      have hO := hP5Add 40 (by decide)
      have hL := hP5Add 72 (by decide)
      have hD := hP5Add 88 (by decide)
      have h8N : (8 : UInt64).toNat = 8 := rfl
      have h16N : (16 : UInt64).toNat = 16 := rfl
      have h32N : (32 : UInt64).toNat = 32 := rfl
      have h40N : (40 : UInt64).toNat = 40 := rfl
      have h64N : (64 : UInt64).toNat = 64 := rfl
      have h72N : (72 : UInt64).toNat = 72 := rfl
      have h88N : (88 : UInt64).toNat = 88 := rfl
      refine ⟨⟨⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩, ?_⟩, ?_⟩
      · apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap (by omega)]
        omega
      · apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap (by omega)]
        omega
      · apply UInt64.toNat_inj.mp
        rw [hD, u64_add_toNat_noWrap (a := p5 + 72) (b := 16) (by omega), hL]
        omega
    · simp only [hDecInv, List.all_cons, List.all_nil, Bool.and_true, info5, hPriv5,
        Option.isSome_some, Bool.or_true]
  let propMem : Ptr → UInt8 := fun a =>
    if d5.toNat ≤ a.toNat ∧ a.toNat < d5.toNat + 32 then
      byteArrayRead twmRetBytes (a.toNat - d5.toNat)
    else sCall.mem a
  have hProgKey20 : memReadPubkey sCall.mem inv.progKeyPtr = wk 20 := by
    rw [congrArg CpiInvocation.progKeyPtr hDecInv]
    have hK8 : (AccountView.keyPtr p4).toNat = p4.toNat + 8 := hP4Add 8 (by decide)
    have hEqPre : readPubkey sCall (AccountView.keyPtr p4) = readPubkey S.slots.sPre (AccountView.keyPtr p4) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hAgreeCall x (Nat.le_trans hTop (Nat.le_trans hp4Lo (by
          have := hx.1
          omega)))
    exact hEqPre.trans (S.facts 4 (by decide)).key
  have hInfo5Allow : cpiMetaAllowsWrite sCall.mem inv info5 = true := by
    unfold cpiMetaAllowsWrite
    have hML : inv.metasLen = 1 := congrArg CpiInvocation.metasLen hDecInv
    have hMP : inv.metasPtr = buf + 40 := congrArg CpiInvocation.metasPtr hDecInv
    have hCP : inv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges :=
      congrArg CpiInvocation.callerSlotPrivileges hDecInv
    rw [hML, hMP, hCP]
    have hPriv : cpiCallerPrivileges S.slots.sPre.callerSlotPrivileges sCall.mem info5 = (false, true) := by
      unfold cpiCallerPrivileges
      simp only [info5, hPriv5]
    rw [hPriv]
    have h1Nat : (1 : UInt64).toNat = 1 := rfl
    have hB40 : (buf + 40 == 0) = false := by decide
    rw [h1Nat, hMetas]
    simp only [Bool.not_true, show ((1 : UInt64) == 0) = false from rfl, hB40,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
      Bool.or_false, info5, hMemEqSelf, Bool.and_self]
  have hInfo5Own : memEq32 sCall.mem info5.ownerPtr inv.progKeyPtr = true := by
    rw [congrArg CpiInvocation.progKeyPtr hDecInv]
    exact hOwnEq
  have hInfo5Disj : info5.ownerPtr.toNat + 32 ≤ info5.dataPtr.toNat ∨
      info5.dataPtr.toNat + 32 ≤ info5.ownerPtr.toNat := by
    left
    have hOwn40 : (AccountView.ownerPtr p5).toNat = p5.toNat + 40 := hP5Add 40 (by decide)
    have hDat88 : (AccountView.dataPtr p5).toNat = p5.toNat + 88 := hP5Add 88 (by decide)
    change (AccountView.ownerPtr p5).toNat + 32 ≤ (AccountView.dataPtr p5).toNat
    omega
  have hCallStub : sCall.cpiHandler sCall.mem inv = (0, propMem) := by
    rw [hCallHdl]
    unfold twmStub
    rw [hProgKey20, congrArg CpiInvocation.infos hDecInv]
    simp only [show (wk 20 == splTokenProgId) = false from by decide,
      show (wk 20 == Pubkey.zero) = false from by decide,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hInfo5Allow, hInfo5Own, Bool.true_and,
      show (32 : Nat) ≤ info5.dataLen.toNat from by
        change 32 ≤ (32 : UInt64).toNat
        decide,
      decide_true, hInfo5Disj]
    rfl
  have hExec5F : cpiIsExecutableKey sCall.mem inv (AccountView.keyPtr p5) = false := by
    unfold cpiIsExecutableKey cpiCallerSlotLookup
    have hInvSlots : inv.callerSlots = decodeCpiCallerSlots sCall.mem S.slots.sPre.callerSlotOrigDataLens :=
      (congrArg CpiInvocation.callerSlots hDecInv).trans (by rw [hCallOrig])
    rw [hInvSlots]
    rcases hCsc5 with ⟨_, hEmp⟩ | ⟨cs, _, hCsEx, _, _, hCsFind⟩
    · rw [hEmp sCall.mem hAgreeCall]
      rfl
    · rw [hCsFind sCall.mem hAgreeCall]
      simpa using hCsEx
  have hActive : cpiActiveInfos sCall.mem inv = [info5] := by
    have hNE : cpiNonExecMetas sCall.mem inv = [⟨AccountView.keyPtr p5, true, false⟩] := by
      unfold cpiNonExecMetas
      rw [show inv.metasLen = 1 from congrArg CpiInvocation.metasLen hDecInv,
        show inv.metasPtr = buf + 40 from congrArg CpiInvocation.metasPtr hDecInv]
      simp only [show ((1 : UInt64) == 0) = false from rfl,
        show (buf + 40 == 0) = false from by decide,
        show decide ((1 : UInt64) > 255) = false from by decide,
        show (1 : UInt64).toNat = 1 from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hMetas, List.filter_cons, List.filter_nil, hExec5F, Bool.not_false]
    unfold cpiActiveInfos
    rw [hNE, show inv.infos = [info5] from congrArg CpiInvocation.infos hDecInv]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil,
      List.any_cons, List.any_nil, List.findIdx?_cons, info5, hMemEqSelf,
      beq_self_eq_true, Bool.or_false, ↓reduceIte]
  have hAllowsW : cpiMetaAllowsWrite sCall.mem inv info5 = true := by
    unfold cpiMetaAllowsWrite cpiCallerPrivileges
    rw [show inv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges from
          congrArg CpiInvocation.callerSlotPrivileges hDecInv,
        show inv.metasLen = 1 from congrArg CpiInvocation.metasLen hDecInv,
        show inv.metasPtr = buf + 40 from congrArg CpiInvocation.metasPtr hDecInv]
    simp only [info5, hPriv5, show (1 : UInt64).toNat = 1 from rfl,
      show ((1 : UInt64) == 0) = false from rfl, show (buf + 40 == 0) = false from by decide,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hMetas,
      List.any_cons, List.any_nil, Bool.true_and, Bool.or_false, hMemEqSelf]
  have hMemRead64Eq {m1 m2 : Ptr → UInt8} {p : Ptr} (hp : p.toNat + 8 ≤ 2 ^ 64)
      (h : ∀ x : Ptr, inSpan p 8 x → m1 x = m2 x) : memReadU64 m1 p = memReadU64 m2 p :=
    readU64_eq_of_memEqRange (s1 := { sCall with mem := m1 }) (s2 := { sCall with mem := m2 }) hp h
  have hPropInfoLen : memReadU64 propMem (info5.infoPtr + 16) = 32 := by
    have hEq : memReadU64 propMem (buf + 56 + 16) = memReadU64 sCall.mem (buf + 56 + 16) := by
      refine hMemRead64Eq (by decide) fun x hx => ?_
      simp only [propMem]
      have hHi : (buf + 56 + 16).toNat + 8 < STACK_MEM_HI.toNat := by decide
      have hXHi := hx.2
      have h8N : (8 : UInt64).toNat = 8 := rfl
      have hNot : ¬ (d5.toNat ≤ x.toNat ∧ x.toNat < d5.toNat + 32) := by omega
      simp only [hNot, ↓reduceIte]
    rw [show info5.infoPtr = buf + 56 from rfl, hEq]
    exact hInfoLen
  have hLam8Eq : info5.lamportsPtr + 8 = p5 + ABI.accDataLenOffset := by
    simp only [info5, show ABI.accLamportsOffset = 72 from rfl, show ABI.accDataLenOffset = 80 from rfl]
    apply UInt64.toNat_inj.mp
    have h72 := hP5Add 72 (by decide)
    have h80 := hP5Add 80 (by decide)
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h72N : (72 : UInt64).toNat = 72 := rfl
    have h80N : (80 : UInt64).toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hOrigSlotLen : memReadU64 sCall.mem (info5.lamportsPtr + 8) = 32 := by
    rw [hLam8Eq]
    have h80 := hP5Add ABI.accDataLenOffset (by decide)
    have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => hCallOutside x ?_).trans hDlen5
    have := hx.1
    omega
  have hPropSlotLen : memReadU64 propMem (info5.lamportsPtr + 8) = 32 := by
    have hEq : memReadU64 propMem (info5.lamportsPtr + 8) = memReadU64 sCall.mem (info5.lamportsPtr + 8) := by
      rw [hLam8Eq]
      have h80 := hP5Add ABI.accDataLenOffset (by decide)
      have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8N : (8 : UInt64).toNat = 8 := rfl
      refine hMemRead64Eq (by omega) fun x hx => ?_
      simp only [propMem]
      have hXHi := hx.2
      have hNot : ¬ (d5.toNat ≤ x.toNat ∧ x.toNat < d5.toNat + 32) := by omega
      simp only [hNot, ↓reduceIte]
    exact hEq.trans hOrigSlotLen
  have hOwnEqInv : memEq32 sCall.mem info5.ownerPtr inv.progKeyPtr = true := by
    have hK : inv.progKeyPtr = AccountView.keyPtr p4 := by
      simp only [hDecInv]
    rw [show info5.ownerPtr = AccountView.ownerPtr p5 from rfl, hK]
    exact hOwnEq
  have hLensOk : cpiDataLensValid sCall.mem propMem inv (cpiActiveInfos sCall.mem inv) = true := by
    rw [hActive]
    unfold cpiDataLensValid
    simp only [List.all_cons, List.all_nil, Bool.and_true, hAllowsW, hOwnEqInv, hPropInfoLen,
      hPropSlotLen, hOrigSlotLen, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [show info5.dataLen = 32 from rfl]
    decide
  have hGrowth : cpiTotalDataIncrease sCall.mem propMem inv (cpiActiveInfos sCall.mem inv) = 0 := by
    rw [hActive]
    unfold cpiTotalDataIncrease
    simp only [hAllowsW, hOwnEqInv, hPropInfoLen, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, show cpiTotalDataIncrease sCall.mem propMem inv [] = 0 from rfl]
    rw [show info5.dataLen = 32 from rfl]
    decide
  have hMode : cpiModeOf sCall inv = .direct := by
    unfold cpiModeOf
    rw [hCallLink]
    rfl
  have hSys := ConstructiveCpiFwd.sysInvokeSignedC_succeeds buf (buf + 56) 1 0 0 sCall inv propMem
    (by decide) (.inr (by decide)) (by decide) hInv.symm hPrivOk hAccsOk
    (by simp [hCallBase]) hCallStub (by simp [hMode]) hLensOk
    (by
      rw [hCallAlloc, hGrowth]
      decide)
    (by
      rw [hCallAlloc, hGrowth]
      decide)
  simp only [Bind.bind, SolanaM.bind]
  rw [hSys]
  dsimp only
  simp only [require_succeeds _ _ _ (by decide : ((0 : UInt64) == 0) = true)]
  let win5 : CpiWriteWindow :=
    { lamportsPtr := info5.lamportsPtr, lamportsAllowed := true, ownerPtr := info5.ownerPtr,
      infoPtr := info5.infoPtr, dataPtr := d5, maxLen := 32, isOwned := true }
  have hWin : cpiWriteWindowOf sCall.mem propMem inv info5 (cpiModeOf sCall inv) = some win5 := by
    unfold cpiWriteWindowOf
    rw [hAllowsW, hOwnEqInv, hMode, hPropInfoLen]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
      cpiWritebackDataLen, cpiCappedDataLen, info5, win5, d5]
    rfl
  refine ⟨_, rfl, hCallSp, hCallSlot, ?_, ?_, ?_⟩
  · intro a haLo haHi
    have hInWin : win5.contains a = true := by
      unfold CpiWriteWindow.contains
      simp only [win5, Bool.true_and, Bool.or_eq_true]
      right
      right
      rw [decide_eq_true_eq]
      have hSub := u64_sub_toNat_noWrap haLo
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [hSub]
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
    simp only [hActive, List.filterMap_cons, List.filterMap_nil, hWin, List.any_cons,
      List.any_nil, Bool.or_false, hInWin, ↓reduceIte, propMem]
    have hIn : d5.toNat ≤ a.toNat ∧ a.toNat < d5.toNat + 32 := ⟨haLo, haHi⟩
    simp only [hIn, and_self, ↓reduceIte]
    rfl
  · intro a haLo haNot
    simp only [hActive, List.filterMap_cons, List.filterMap_nil, hWin, List.any_cons,
      List.any_nil, Bool.or_false]
    split
    · have hNot : ¬ (d5.toNat ≤ a.toNat ∧ a.toNat < d5.toNat + 32) := haNot
      simp only [propMem, hNot, ↓reduceIte]
      exact (hCallOutside a (by omega)).trans (hAccAgree a haLo)
    · exact (hCallOutside a (by omega)).trans (hAccAgree a haLo)
  · intro a haLo haHi
    simp only [hActive, List.filterMap_cons, List.filterMap_nil, hWin, List.any_cons,
      List.any_nil, Bool.or_false]
    split
    · have hNot : ¬ (d5.toNat ≤ a.toNat ∧ a.toNat < d5.toNat + 32) := by omega
      simp only [propMem, hNot, ↓reduceIte]
      exact hCallOutside a haLo
    · exact hCallOutside a haLo

private def twmCpiInfo (s0 : SvmState) (p5 : Ptr) : SvmState :=
  ((((((((s0.writeU64 (STACK_MEM_HI - 688 + 56) (AccountView.keyPtr p5)).writeU64
    (STACK_MEM_HI - 688 + 56 + 8) (p5 + ABI.accLamportsOffset)).writeU64
    (STACK_MEM_HI - 688 + 56 + 16) 32).writeU64
    (STACK_MEM_HI - 688 + 56 + 24) (AccountView.dataPtr p5)).writeU64
    (STACK_MEM_HI - 688 + 56 + 32) (AccountView.ownerPtr p5)).writeU64
    (STACK_MEM_HI - 688 + 56 + 40) 0).writeU8 (STACK_MEM_HI - 688 + 56 + 48) 0).writeU8
    (STACK_MEM_HI - 688 + 56 + 49) 1).writeU8 (STACK_MEM_HI - 688 + 56 + 50) 0

private def twmCpiM (sInfo : SvmState) (p5 : Ptr) : SvmState :=
  ((sInfo.writeU64 (STACK_MEM_HI - 688 + 40) (AccountView.keyPtr p5)).writeU8
    (STACK_MEM_HI - 688 + 40 + 8) 1).writeU8 (STACK_MEM_HI - 688 + 40 + 9) 0

private def twmCpiCall (sM : SvmState) (p4 dataPtr : Ptr) : SvmState :=
  ((((sM.writeU64 (STACK_MEM_HI - 688) (AccountView.keyPtr p4)).writeU64
    (STACK_MEM_HI - 688 + 8) (STACK_MEM_HI - 688 + 40)).writeU64
    (STACK_MEM_HI - 688 + 16) 1).writeU64
    (STACK_MEM_HI - 688 + 24) dataPtr).writeU64 (STACK_MEM_HI - 688 + 32) 80

private theorem twm_cpi_readbacks {s0 : SvmState} {p4 p5 : Ptr}
    {privs : UInt64 → Option (Bool × Bool)}
    (hSlot : s0.slot = 1) (hAlloc : s0.txDataAllocated = 0)
    (hPrivs : s0.callerSlotPrivileges = privs) :
    let sCall := twmCpiCall (twmCpiM (twmCpiInfo s0 p5) p5) p4 (STACK_MEM_HI - 480)
    (∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → sCall.mem a = s0.mem a) ∧
    (decodeCpiInvocation sCall.mem (STACK_MEM_HI - 688) (STACK_MEM_HI - 688 + 56) 1 0 0
      sCall.callerProgramId sCall.txDataAllocated sCall.callerSlotPrivileges
      sCall.slot sCall.epochStartTimestamp sCall.epoch sCall.leaderScheduleEpoch
      sCall.unixTimestamp sCall.rent sCall.callerSlotOrigDataLens =
      { progKeyPtr := AccountView.keyPtr p4,
        metasPtr := STACK_MEM_HI - 688 + 40, metasLen := 1,
        dataPtr := STACK_MEM_HI - 480, dataLen := 80,
        infos := [⟨STACK_MEM_HI - 688 + 56, AccountView.keyPtr p5,
          p5 + ABI.accLamportsOffset, 32,
          AccountView.dataPtr p5, AccountView.ownerPtr p5, false, true⟩],
        seedsPtr := 0, seedsLen := 0,
        callerProgramId := sCall.callerProgramId, txDataAllocated := 0,
        callerSlotPrivileges := privs,
        callerSlots := decodeCpiCallerSlots sCall.mem sCall.callerSlotOrigDataLens,
        slot := 1, epochStartTimestamp := sCall.epochStartTimestamp,
        epoch := sCall.epoch, leaderScheduleEpoch := sCall.leaderScheduleEpoch,
        unixTimestamp := sCall.unixTimestamp, rent := sCall.rent }) ∧
    memReadU64 sCall.mem (STACK_MEM_HI - 688 + 40) = AccountView.keyPtr p5 ∧
    sCall.mem (STACK_MEM_HI - 688 + 40 + 8) = 1 ∧
    sCall.mem (STACK_MEM_HI - 688 + 40 + 9) = 0 ∧
    memReadU64 sCall.mem (STACK_MEM_HI - 688 + 56 + 16) = 32 := by
  let sInfo := twmCpiInfo s0 p5
  let sCall := twmCpiCall (twmCpiM sInfo p5) p4 (STACK_MEM_HI - 480)
  have hsInfo : ((((((((s0.writeU64 (STACK_MEM_HI - 688 + 56)
      (AccountView.keyPtr p5)).writeU64 (STACK_MEM_HI - 688 + 56 + 8)
      (p5 + ABI.accLamportsOffset)).writeU64 (STACK_MEM_HI - 688 + 56 + 16) 32).writeU64
      (STACK_MEM_HI - 688 + 56 + 24) (AccountView.dataPtr p5)).writeU64
      (STACK_MEM_HI - 688 + 56 + 32) (AccountView.ownerPtr p5)).writeU64
      (STACK_MEM_HI - 688 + 56 + 40) 0).writeU8 (STACK_MEM_HI - 688 + 56 + 48) 0).writeU8
      (STACK_MEM_HI - 688 + 56 + 49) 1).writeU8 (STACK_MEM_HI - 688 + 56 + 50) 0 = sInfo := rfl
  have hsCall : (((((((sInfo.writeU64 (STACK_MEM_HI - 688 + 40) (AccountView.keyPtr p5)).writeU8
      (STACK_MEM_HI - 688 + 40 + 8) 1).writeU8 (STACK_MEM_HI - 688 + 40 + 9) 0).writeU64
      (STACK_MEM_HI - 688) (AccountView.keyPtr p4)).writeU64
      (STACK_MEM_HI - 688 + 8) (STACK_MEM_HI - 688 + 40)).writeU64
      (STACK_MEM_HI - 688 + 16) 1).writeU64
      (STACK_MEM_HI - 688 + 24) (STACK_MEM_HI - 480)).writeU64
      (STACK_MEM_HI - 688 + 32) 80 = sCall := rfl
  let buf : UInt64 := STACK_MEM_HI - 688
  let info5 : CpiAccountInfo :=
    ⟨buf + 56, AccountView.keyPtr p5, p5 + ABI.accLamportsOffset, 32,
     AccountView.dataPtr p5, AccountView.ownerPtr p5, false, true⟩
  have hCallSlot : sCall.slot = 1 := by
    rw [← hsCall, ← hsInfo]
    exact hSlot
  have hCallAlloc : sCall.txDataAllocated = 0 := by
    rw [← hsCall, ← hsInfo]
    exact hAlloc
  have hCallPrivs : sCall.callerSlotPrivileges = privs := by
    rw [← hsCall, ← hsInfo]
    exact hPrivs
  have hInfo_acc (a : Ptr) (ha : (STACK_MEM_HI - 576).toNat ≤ a.toNat) : sInfo.mem a = s0.mem a := by
    have hLt (p : Ptr) (hp : p.toNat + 8 ≤ (STACK_MEM_HI - 576).toNat) :
        ∀ (u : SvmState) (v : UInt64), (u.writeU64 p v).mem a = u.mem a := fun u v =>
      LeanSVM.CPI.mem_writeU64_outside_nat u p a v (by
        have : (STACK_MEM_HI - 576).toNat < 2 ^ 64 := by decide
        omega) (Or.inr (by omega))
    have hLt8 (p : Ptr) (hp : p.toNat < (STACK_MEM_HI - 576).toNat) :
        ∀ (u : SvmState) (v : UInt8), (u.writeU8 p v).mem a = u.mem a := fun u v => by
      have hNe : a ≠ p := fun e => by
        subst e
        omega
      simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]
    rw [← hsInfo]
    rw [hLt8 _ (by decide), hLt8 _ (by decide), hLt8 _ (by decide),
      hLt _ (by decide), hLt _ (by decide), hLt _ (by decide),
      hLt _ (by decide), hLt _ (by decide), hLt _ (by decide)]
  have hCallOutside (a : Ptr) (ha : (STACK_MEM_HI - 576).toNat ≤ a.toNat) : sCall.mem a = s0.mem a := by
    rw [← hsCall]
    have hLt (p : Ptr) (hp : p.toNat + 8 ≤ (STACK_MEM_HI - 576).toNat) :
        ∀ (u : SvmState) (v : UInt64), (u.writeU64 p v).mem a = u.mem a := fun u v =>
      LeanSVM.CPI.mem_writeU64_outside_nat u p a v (by
        have : (STACK_MEM_HI - 576).toNat < 2 ^ 64 := by decide
        omega) (Or.inr (by omega))
    have hLt8 (p : Ptr) (hp : p.toNat < (STACK_MEM_HI - 576).toNat) :
        ∀ (u : SvmState) (v : UInt8), (u.writeU8 p v).mem a = u.mem a := fun u v => by
      have hNe : a ≠ p := fun e => by
        subst e
        omega
      simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]
    rw [hLt _ (by decide), hLt _ (by decide), hLt _ (by decide), hLt _ (by decide),
      hLt _ (by decide), hLt8 _ (by decide), hLt8 _ (by decide), hLt _ (by decide)]
    exact hInfo_acc a ha
  have hU64 {u : SvmState} {p q v : UInt64} (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU64 q v).readU64 p = u.readU64 p :=
    readU64_writeU64_disjoint_span u q p v hq hp (Or.elim h Or.inr Or.inl)
  have hU64_8 {u : SvmState} {p q : UInt64} {v : UInt8}
      (h : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) (hp : p.toNat + 8 ≤ 2 ^ 64) :
      (u.writeU8 q v).readU64 p = u.readU64 p :=
    twm_readU64_writeU8 h hp
  have hU8_64 {u : SvmState} {p q v : UInt64}
      (h : p.toNat < q.toNat ∨ q.toNat + 8 ≤ p.toNat) (hq : q.toNat + 8 < 2 ^ 64) :
      (u.writeU64 q v).readU8 p = u.readU8 p :=
    LeanSVM.CPI.mem_writeU64_outside_nat u q p v hq h
  have hI16 : memReadU64 sCall.mem (buf + 56 + 16) = 32 := by
    change sCall.readU64 (buf + 56 + 16) = _
    rw [← hsCall]
    iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
    iterate 2 rw [hU64_8 (by decide) (by decide)]
    rw [hU64 (by decide) (by decide) (by decide), ← hsInfo]
    iterate 3 rw [hU64_8 (by decide) (by decide)]
    iterate 3 rw [hU64 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hDecInv : decodeCpiInvocation sCall.mem buf (buf + 56) 1 0 0
      sCall.callerProgramId sCall.txDataAllocated sCall.callerSlotPrivileges
      sCall.slot sCall.epochStartTimestamp sCall.epoch sCall.leaderScheduleEpoch
      sCall.unixTimestamp sCall.rent sCall.callerSlotOrigDataLens =
      { progKeyPtr := AccountView.keyPtr p4, metasPtr := buf + 40, metasLen := 1,
        dataPtr := STACK_MEM_HI - 480, dataLen := 80, infos := [info5],
        seedsPtr := 0, seedsLen := 0,
        callerProgramId := sCall.callerProgramId, txDataAllocated := 0,
        callerSlotPrivileges := privs,
        callerSlots := decodeCpiCallerSlots sCall.mem sCall.callerSlotOrigDataLens,
        slot := 1, epochStartTimestamp := sCall.epochStartTimestamp,
        epoch := sCall.epoch, leaderScheduleEpoch := sCall.leaderScheduleEpoch,
        unixTimestamp := sCall.unixTimestamp, rent := sCall.rent } := by
    have hR0 : memReadU64 sCall.mem buf = AccountView.keyPtr p4 := by
      change sCall.readU64 buf = _
      rw [← hsCall]
      iterate 4 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hR8 : memReadU64 sCall.mem (buf + 8) = buf + 40 := by
      change sCall.readU64 (buf + 8) = _
      rw [← hsCall]
      iterate 3 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hR16 : memReadU64 sCall.mem (buf + 16) = 1 := by
      change sCall.readU64 (buf + 16) = _
      rw [← hsCall]
      iterate 2 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hR24 : memReadU64 sCall.mem (buf + 24) = STACK_MEM_HI - 480 := by
      change sCall.readU64 (buf + 24) = _
      rw [← hsCall]
      rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hR32 : memReadU64 sCall.mem (buf + 32) = 80 := by
      change sCall.readU64 (buf + 32) = _
      rw [← hsCall]
      exact SvmState.readU64_writeU64_same _ _ _
    have hI0 : memReadU64 sCall.mem (buf + 56) = AccountView.keyPtr p5 := by
      change sCall.readU64 (buf + 56) = _
      rw [← hsCall]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      iterate 2 rw [hU64_8 (by decide) (by decide)]
      rw [hU64 (by decide) (by decide) (by decide), ← hsInfo]
      iterate 3 rw [hU64_8 (by decide) (by decide)]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hI8 : memReadU64 sCall.mem (buf + 56 + 8) = p5 + ABI.accLamportsOffset := by
      change sCall.readU64 (buf + 56 + 8) = _
      rw [← hsCall]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      iterate 2 rw [hU64_8 (by decide) (by decide)]
      rw [hU64 (by decide) (by decide) (by decide), ← hsInfo]
      iterate 3 rw [hU64_8 (by decide) (by decide)]
      iterate 4 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hI24 : memReadU64 sCall.mem (buf + 56 + 24) = AccountView.dataPtr p5 := by
      change sCall.readU64 (buf + 56 + 24) = _
      rw [← hsCall]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      iterate 2 rw [hU64_8 (by decide) (by decide)]
      rw [hU64 (by decide) (by decide) (by decide), ← hsInfo]
      iterate 3 rw [hU64_8 (by decide) (by decide)]
      iterate 2 rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hI32 : memReadU64 sCall.mem (buf + 56 + 32) = AccountView.ownerPtr p5 := by
      change sCall.readU64 (buf + 56 + 32) = _
      rw [← hsCall]
      iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
      iterate 2 rw [hU64_8 (by decide) (by decide)]
      rw [hU64 (by decide) (by decide) (by decide), ← hsInfo]
      iterate 3 rw [hU64_8 (by decide) (by decide)]
      rw [hU64 (by decide) (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _
    have hI48 : sCall.mem (buf + 56 + 48) = 0 := by
      change sCall.readU8 (buf + 56 + 48) = _
      rw [← hsCall]
      iterate 5 rw [hU8_64 (by decide) (by decide)]
      iterate 2 rw [readU8_writeU8_ne _ _ _ _ (by decide)]
      rw [hU8_64 (by decide) (by decide), ← hsInfo]
      rw [readU8_writeU8_ne _ _ _ _ (by decide), readU8_writeU8_ne _ _ _ _ (by decide)]
      exact readU8_writeU8_same _ _ _
    have hI49 : sCall.mem (buf + 56 + 49) = 1 := by
      change sCall.readU8 (buf + 56 + 49) = _
      rw [← hsCall]
      iterate 5 rw [hU8_64 (by decide) (by decide)]
      iterate 2 rw [readU8_writeU8_ne _ _ _ _ (by decide)]
      rw [hU8_64 (by decide) (by decide), ← hsInfo]
      rw [readU8_writeU8_ne _ _ _ _ (by decide)]
      exact readU8_writeU8_same _ _ _
    unfold decodeCpiInvocation decodeCpiInfos
    simp only [hR0, hR8, hR16, hR24, hR32, hI0, hI8, hI16, hI24, hI32, hI48, hI49,
      hCallAlloc, hCallPrivs, hCallSlot, info5, bne_self_eq_false,
      show ((1 : UInt8) != 0) = true from rfl, show (1 : UInt64).toNat = 1 from rfl,
      show decodeCpiInfos sCall.mem (buf + 56 + 56) 0 = [] from rfl]
  have hMetaK : memReadU64 sCall.mem (buf + 40) = AccountView.keyPtr p5 := by
    change sCall.readU64 (buf + 40) = _
    rw [← hsCall]
    iterate 5 rw [hU64 (by decide) (by decide) (by decide)]
    iterate 2 rw [hU64_8 (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hMetaW : sCall.mem (buf + 40 + 8) = 1 := by
    change sCall.readU8 (buf + 40 + 8) = _
    rw [← hsCall]
    iterate 5 rw [hU8_64 (by decide) (by decide)]
    rw [readU8_writeU8_ne _ _ _ _ (by decide)]
    exact readU8_writeU8_same _ _ _
  have hMetaS : sCall.mem (buf + 40 + 9) = 0 := by
    change sCall.readU8 (buf + 40 + 9) = _
    rw [← hsCall]
    iterate 5 rw [hU8_64 (by decide) (by decide)]
    exact readU8_writeU8_same _ _ _
  exact ⟨hCallOutside, hDecInv, hMetaK, hMetaW, hMetaS, hI16⟩

private theorem cpiWriteInfo_step {s0 : SvmState} {p5 : Ptr}
    (hDlen : s0.readU64 (p5 + ABI.accDataLenOffset) = 32)
    (hSig : s0.readU8 (p5 + ABI.accIsSignerOffset) = 0)
    (hWrt : s0.readU8 (p5 + ABI.accIsWritableOffset) = 1)
    (hExe : s0.readU8 (p5 + ABI.accIsExecutableOffset) = 0) :
    CPI.writeAccountInfo (STACK_MEM_HI - 688 + 56) p5 s0 = .ok () (twmCpiInfo s0 p5) := by
  unfold CPI.writeAccountInfo twmCpiInfo
  simp only [Bind.bind, SolanaM.bind, AccountView.dataLen, rawLoadU64, rawLoadU8,
    hDlen, hSig, hWrt, hExe, storeU64, storeU8, rawStoreU64, rawStoreU8, u64_add_0]

private theorem cpiWriteMeta_step (sInfo : SvmState) (p5 : Ptr) :
    CPI.writeMeta (STACK_MEM_HI - 688 + 40) p5 1 0 sInfo = .ok () (twmCpiM sInfo p5) := by
  unfold CPI.writeMeta twmCpiM
  simp only [Bind.bind, SolanaM.bind, storeU64, storeU8, rawStoreU64, rawStoreU8, u64_add_0]

private theorem cpiWriteInstr_step (sM : SvmState) (p4 dataPtr : Ptr) :
    CPI.writeInstruction (STACK_MEM_HI - 688) (AccountView.keyPtr p4)
      (STACK_MEM_HI - 688 + 40) 1 dataPtr 80 sM = .ok () (twmCpiCall sM p4 dataPtr) := by
  unfold CPI.writeInstruction twmCpiCall
  simp only [Bind.bind, SolanaM.bind, storeU64, rawStoreU64, u64_add_0]

private theorem invokeMatcher1Dsl_step1 {sP s0 : SvmState} {p4 p5 dataPtr : Ptr}
    (hAllocOk : stackAlloc 112 sP = .ok (STACK_MEM_HI - 688) s0)
    (hDlen5 : s0.readU64 (p5 + ABI.accDataLenOffset) = 32)
    (hSig5 : s0.readU8 (p5 + ABI.accIsSignerOffset) = 0)
    (hWrt5 : s0.readU8 (p5 + ABI.accIsWritableOffset) = 1)
    (hExe5 : s0.readU8 (p5 + ABI.accIsExecutableOffset) = 0) :
    Impl.invokeMatcher1Dsl p4 p5 dataPtr 80 sP =
      (do
        let rc ← sysInvokeSignedC (STACK_MEM_HI - 688) (STACK_MEM_HI - 688 + 56) 1 0 0
        SolanaM.require (rc == 0) rc)
        (twmCpiCall (twmCpiM (twmCpiInfo s0 p5) p5) p4 dataPtr) := by
  have hInfoOk := cpiWriteInfo_step (s0 := s0) hDlen5 hSig5 hWrt5 hExe5
  have hMetaOk := cpiWriteMeta_step (twmCpiInfo s0 p5) p5
  have hInstrOk := cpiWriteInstr_step (twmCpiM (twmCpiInfo s0 p5) p5) p4 dataPtr
  have hBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {u u' : SvmState} {a : α}
      (h : m u = .ok a u') : SolanaM.bind m f u = f a u' := by
    unfold SolanaM.bind
    rw [h]
  unfold Impl.invokeMatcher1Dsl
  dsimp only [Bind.bind, pure, SolanaM.pure]
  rw [hBind hAllocOk]
  have h1 : (CPI.writeAccountInfo (STACK_MEM_HI - 688 + 56) p5).bind (fun _ => SolanaM.pure ()) s0 =
      .ok () (twmCpiInfo s0 p5) := hBind hInfoOk
  have h2 : (CPI.writeMeta (STACK_MEM_HI - 688 + 40) p5 1 0).bind (fun _ => SolanaM.pure ()) (twmCpiInfo s0 p5) =
      .ok () (twmCpiM (twmCpiInfo s0 p5) p5) := hBind hMetaOk
  have h3 : (((CPI.writeAccountInfo (STACK_MEM_HI - 688 + 56) p5).bind (fun _ => SolanaM.pure ())).bind fun _ =>
      ((CPI.writeMeta (STACK_MEM_HI - 688 + 40) p5 1 0).bind (fun _ => SolanaM.pure ())).bind fun _ =>
      CPI.writeInstruction (STACK_MEM_HI - 688) (AccountView.keyPtr p4) (STACK_MEM_HI - 688 + 40) 1 dataPtr 80) s0 =
      .ok () (twmCpiCall (twmCpiM (twmCpiInfo s0 p5) p5) p4 dataPtr) := by
    rw [hBind h1, hBind h2, hInstrOk]
  exact hBind h3

private theorem twmCpiInfo_meta (s0 : SvmState) (p5 : Ptr) :
    let u := twmCpiInfo s0 p5
    u.stackSp = s0.stackSp ∧ u.slot = s0.slot ∧ u.cpiHandler = s0.cpiHandler ∧
    u.cpiBaselineMem = s0.cpiBaselineMem ∧ u.linkedCalleeProgs = s0.linkedCalleeProgs ∧
    u.txDataAllocated = s0.txDataAllocated ∧ u.callerSlotOrigDataLens = s0.callerSlotOrigDataLens :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem twmCpiM_meta (s0 : SvmState) (p5 : Ptr) :
    let u := twmCpiM s0 p5
    u.stackSp = s0.stackSp ∧ u.slot = s0.slot ∧ u.cpiHandler = s0.cpiHandler ∧
    u.cpiBaselineMem = s0.cpiBaselineMem ∧ u.linkedCalleeProgs = s0.linkedCalleeProgs ∧
    u.txDataAllocated = s0.txDataAllocated ∧ u.callerSlotOrigDataLens = s0.callerSlotOrigDataLens :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem twmCpiCall_meta (s0 : SvmState) (p4 dataPtr : Ptr) :
    let u := twmCpiCall s0 p4 dataPtr
    u.stackSp = s0.stackSp ∧ u.slot = s0.slot ∧ u.cpiHandler = s0.cpiHandler ∧
    u.cpiBaselineMem = s0.cpiBaselineMem ∧ u.linkedCalleeProgs = s0.linkedCalleeProgs ∧
    u.txDataAllocated = s0.txDataAllocated ∧ u.callerSlotOrigDataLens = s0.callerSlotOrigDataLens :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem alloc_112_ex {sP : SvmState} (hSp : sP.stackSp = STACK_MEM_HI - 576) :
    ∃ s0 : SvmState,
      stackAlloc 112 sP = .ok (STACK_MEM_HI - 688) s0 ∧
      s0.stackSp = STACK_MEM_HI - 688 ∧ s0.mem = sP.mem ∧
      s0.slot = sP.slot ∧ s0.cpiHandler = sP.cpiHandler ∧
      s0.cpiBaselineMem = sP.cpiBaselineMem ∧ s0.linkedCalleeProgs = sP.linkedCalleeProgs ∧
      s0.txDataAllocated = sP.txDataAllocated ∧
      s0.callerSlotPrivileges = sP.callerSlotPrivileges ∧
      s0.callerSlotOrigDataLens = sP.callerSlotOrigDataLens :=
  ⟨{ sP with stackSp := STACK_MEM_HI - 688 },
    Percolator.Verify.PromiseCoreKernelFwd.allocAt (STACK_MEM_HI - 688) 112 112 sP (by decide) (by
      rw [hSp]
      decide),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem twm_cpi_step_fin {sP s0 : SvmState}
    (hAllocOk : stackAlloc 112 sP = .ok (STACK_MEM_HI - 688) s0)
    (hS0Sp : s0.stackSp = STACK_MEM_HI - 688)
    (hS0Mem : s0.mem = sP.mem)
    (hS0Slot : s0.slot = 1)
    (hS0Hdl : s0.cpiHandler = twmStub)
    (hS0Base : s0.cpiBaselineMem = none)
    (hS0Link : s0.linkedCalleeProgs = [])
    (hS0Alloc : s0.txDataAllocated = 0)
    (hS0Privs : s0.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges)
    (hS0Orig : s0.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens)
    (hAccAgree : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → sP.mem a = twmSetup.slots.sPre.mem a)
    (hDlen5 : sP.readU64 (twmSetup.slots.slotPtr 5 + ABI.accDataLenOffset) = 32)
    (hD0 : s0.readU64 (twmSetup.slots.slotPtr 5 + ABI.accDataLenOffset) = 32)
    (hSig5 : s0.readU8 (twmSetup.slots.slotPtr 5 + ABI.accIsSignerOffset) = 0)
    (hWrt5 : s0.readU8 (twmSetup.slots.slotPtr 5 + ABI.accIsWritableOffset) = 1)
    (hExe5 : s0.readU8 (twmSetup.slots.slotPtr 5 + ABI.accIsExecutableOffset) = 0) :
    ∃ sC,
      Impl.invokeMatcher1Dsl (twmSetup.slots.slotPtr 4) (twmSetup.slots.slotPtr 5)
        (STACK_MEM_HI - 480) (32 + 1 * 48) sP = .ok () sC ∧
      sC.stackSp = STACK_MEM_HI - 688 ∧
      sC.slot = 1 ∧
      (∀ a : Ptr, (twmSetup.slots.dataPtr 5).toNat ≤ a.toNat → a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32 →
        sC.mem a = byteArrayRead twmRetBytes (a.toNat - (twmSetup.slots.dataPtr 5).toNat)) ∧
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat →
        ¬ ((twmSetup.slots.dataPtr 5).toNat ≤ a.toNat ∧ a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32) →
        sC.mem a = twmSetup.slots.sPre.mem a) ∧
      (∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < STACK_MEM_HI.toNat →
        sC.mem a = sP.mem a) := by
  have hStep := invokeMatcher1Dsl_step1 (p4 := twmSetup.slots.slotPtr 4) (p5 := twmSetup.slots.slotPtr 5)
    (dataPtr := STACK_MEM_HI - 480) hAllocOk hD0 hSig5 hWrt5 hExe5
  have m1 := twmCpiInfo_meta s0 (twmSetup.slots.slotPtr 5)
  have m2 := twmCpiM_meta (twmCpiInfo s0 (twmSetup.slots.slotPtr 5)) (twmSetup.slots.slotPtr 5)
  have m3 := twmCpiCall_meta
    (twmCpiM (twmCpiInfo s0 (twmSetup.slots.slotPtr 5)) (twmSetup.slots.slotPtr 5))
    (twmSetup.slots.slotPtr 4) (STACK_MEM_HI - 480)
  obtain ⟨hCallOutside, hDecInv, hMetaK, hMetaW, hMetaS, hInfoLen⟩ :=
    twm_cpi_readbacks (s0 := s0) (p4 := twmSetup.slots.slotPtr 4) (p5 := twmSetup.slots.slotPtr 5)
      hS0Slot hS0Alloc hS0Privs
  obtain ⟨sC, hSys, hRest⟩ := twm_cpi_sys hAccAgree hDlen5
    ((m3.1.trans (m2.1.trans m1.1)).trans hS0Sp)
    ((m3.2.1.trans (m2.2.1.trans m1.2.1)).trans hS0Slot)
    ((m3.2.2.1.trans (m2.2.2.1.trans m1.2.2.1)).trans hS0Hdl)
    ((m3.2.2.2.1.trans (m2.2.2.2.1.trans m1.2.2.2.1)).trans hS0Base)
    ((m3.2.2.2.2.1.trans (m2.2.2.2.2.1.trans m1.2.2.2.2.1)).trans hS0Link)
    ((m3.2.2.2.2.2.1.trans (m2.2.2.2.2.2.1.trans m1.2.2.2.2.2.1)).trans hS0Alloc)
    ((m3.2.2.2.2.2.2.trans (m2.2.2.2.2.2.2.trans m1.2.2.2.2.2.2)).trans hS0Orig)
    (fun a ha => (hCallOutside a ha).trans (congrFun hS0Mem a))
    hDecInv hMetaK hMetaW hMetaS hInfoLen
  refine ⟨sC, ?_, hRest⟩
  rw [show (32 + 1 * 48 : UInt64) = 80 from rfl, hStep]
  exact hSys

theorem twm_cpi_step {sP : SvmState}
    (hSp : sP.stackSp = STACK_MEM_HI - 576)
    (hHdl : sP.cpiHandler = twmStub)
    (hBase : sP.cpiBaselineMem = none)
    (hLink : sP.linkedCalleeProgs = [])
    (hAlloc : sP.txDataAllocated = 0)
    (hPrivs : sP.callerSlotPrivileges = twmSetup.slots.sPre.callerSlotPrivileges)
    (hOrig : sP.callerSlotOrigDataLens = twmSetup.slots.sPre.callerSlotOrigDataLens)
    (hSlot : sP.slot = 1)
    (hMem : MemStackOr twmSetup.slots.sPre sP (fun _ => False)) :
    ∃ sC,
      Impl.invokeMatcher1Dsl (twmSetup.slots.slotPtr 4) (twmSetup.slots.slotPtr 5)
        (STACK_MEM_HI - 480) (32 + 1 * 48) sP = .ok () sC ∧
      sC.stackSp = STACK_MEM_HI - 688 ∧
      sC.slot = 1 ∧
      (∀ a : Ptr, (twmSetup.slots.dataPtr 5).toNat ≤ a.toNat → a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32 →
        sC.mem a = byteArrayRead twmRetBytes (a.toNat - (twmSetup.slots.dataPtr 5).toNat)) ∧
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat →
        ¬ ((twmSetup.slots.dataPtr 5).toNat ≤ a.toNat ∧ a.toNat < (twmSetup.slots.dataPtr 5).toNat + 32) →
        sC.mem a = twmSetup.slots.sPre.mem a) ∧
      (∀ a : Ptr, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < STACK_MEM_HI.toNat →
        sC.mem a = sP.mem a) := by
  let S := twmSetup
  let p5 := S.slots.slotPtr 5
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h576 : (STACK_MEM_HI - 576).toNat ≤ STACK_MEM_HI.toNat := by decide
  have hv0 := S.slots.validInput
  have hInfo5 := S.slots.slot_info (i := ⟨5, by decide⟩) (twm_all_nonDup ⟨5, by decide⟩)
  have hp5Lo : ACC_MEM_LO.toNat ≤ p5.toNat := hInfo5.1
  have hp5Hi : p5.toNat + 120 < 2 ^ 64 := by
    have h5B : p5.toNat + 88 + (S.slots.acct ⟨5, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo5.2.1
    have hSz5 : (S.slots.acct ⟨5, by decide⟩).data.size = 32 := rfl
    omega
  have hAccAgree (a : Ptr) (ha : STACK_MEM_HI.toNat ≤ a.toNat) : sP.mem a = S.slots.sPre.mem a :=
    hMem a fun h => h.elim (fun lt => absurd lt (Nat.not_lt.mpr ha)) id
  have hP5Add (c : UInt64) (hc : c.toNat ≤ 88) : (p5 + c).toNat = p5.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hValid5 := hv0.slotsValid 5 (twm_specs_len ▸ (by decide : 5 < 7))
  have hDup5 := twm_spec5_info.1
  unfold ValidAccSlot at hValid5
  simp only [hDup5, Bool.false_eq_true, ↓reduceIte] at hValid5
  have hDlen5 : sP.readU64 (p5 + ABI.accDataLenOffset) = 32 := by
    have hPre : S.slots.sPre.readU64 (p5 + ABI.accDataLenOffset) = 32 :=
      ((S.facts 5 (by decide)).dataLen).trans (congrArg UInt64.ofNat
        (show (S.slots.acct ⟨5, by decide⟩).data.size = 32 from rfl))
    have h80 := hP5Add ABI.accDataLenOffset (by decide)
    have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => hAccAgree x ?_).trans hPre
    have := hx.1
    omega
  have hSig5 : sP.readU8 (p5 + ABI.accIsSignerOffset) = 0 := by
    have hPre : S.slots.sPre.readU8 (p5 + ABI.accIsSignerOffset) = 0 :=
      hValid5.2.1.trans twm_spec5_info.2.1
    have h1 := hP5Add ABI.accIsSignerOffset (by decide)
    have h1N : ABI.accIsSignerOffset.toNat = 1 := rfl
    exact (hAccAgree _ (by omega)).trans hPre
  have hWrt5 : sP.readU8 (p5 + ABI.accIsWritableOffset) = 1 := by
    have hPre : S.slots.sPre.readU8 (p5 + ABI.accIsWritableOffset) = 1 :=
      hValid5.2.2.1.trans twm_spec5_info.2.2.1
    have h2 := hP5Add ABI.accIsWritableOffset (by decide)
    have h2N : ABI.accIsWritableOffset.toNat = 2 := rfl
    exact (hAccAgree _ (by omega)).trans hPre
  have hExe5 : sP.readU8 (p5 + ABI.accIsExecutableOffset) = 0 := by
    have hPre : S.slots.sPre.readU8 (p5 + ABI.accIsExecutableOffset) = 0 :=
      hValid5.2.2.2.1.trans twm_spec5_info.2.2.2
    have h3 := hP5Add ABI.accIsExecutableOffset (by decide)
    have h3N : ABI.accIsExecutableOffset.toNat = 3 := rfl
    exact (hAccAgree _ (by omega)).trans hPre
  obtain ⟨s0, hAllocOk, hS0Sp, hS0Mem, hS0Slot, hS0Hdl, hS0Base, hS0Link, hS0Alloc, hS0Privs, hS0Orig⟩ :=
    alloc_112_ex hSp
  have hD0 : s0.readU64 (twmSetup.slots.slotPtr 5 + ABI.accDataLenOffset) = 32 :=
    (readU64_eq_of_memEqRange (s1 := s0) (s2 := sP)
      (by
        have h80 := hP5Add ABI.accDataLenOffset (by decide)
        have h80N : ABI.accDataLenOffset.toNat = 80 := rfl
        change (p5 + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64
        omega) (fun x _ => congrFun hS0Mem x)).trans hDlen5
  exact twm_cpi_step_fin hAllocOk hS0Sp hS0Mem
    (hS0Slot.trans hSlot) (hS0Hdl.trans hHdl) (hS0Base.trans hBase) (hS0Link.trans hLink)
    (hS0Alloc.trans hAlloc) (hS0Privs.trans hPrivs) (hS0Orig.trans hOrig)
    hAccAgree hDlen5 hD0
    ((congrFun hS0Mem _).trans hSig5) ((congrFun hS0Mem _).trans hWrt5) ((congrFun hS0Mem _).trans hExe5)


end Percolator.Core.Proofs.TradeMatcherWitness
