import Percolator.Verify.CoreGenesisTraceExtraFix
import Percolator.Verify.CoreGenesisTraceWitness
import Percolator.Core.Proofs.TradeMatcherNV

/-!
# Non-Vacuous Op 23 (`TradeWithMatcher`) Witness on `CorePostGenesisTrace` (`percolator-lean#229`, `#247`)

Split out of `CoreGenesisTraceExtraWitness` so every Verify witness leaf stays under 650 LOC:
proves `CpiPolicyAgave (wk 1) twmStub`, `Token2022NoOwnerEscalation (wk 1) twmStub`, and
`MatcherCtxZeroAtExit (wk 1) twmStub`, then executes live Op 23 (`TradeWithMatcher`) under
`twmStub` and instantiates `CorePostGenesisTrace.safety`. The step genuinely exercises the
**first disjunct** (`Or.inl hPreNz`: nonzero pre-state byte `31` on `twmCtxAcct`, a
`CpiPolicyAgave` model-level rule). It does not exercise `MatcherCtxZeroAtExit` by owner mutation.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceOp23Witness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Abi
open Percolator.Core.Proofs.TradeMatcherWitness
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher (MatcherCtxZeroAtExit)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace
open Percolator.Verify.CoreGenesisTraceExtraFix

private theorem postGenesis_safety_proj {w : TypedWorld} {c1 cN : Chain} {log : List StepRec}
    (hist : CorePostGenesisTrace w c1 log cN) (funded1 : LedgerFunds c1) (inv1 : w.Inv c1) :
    LedgerFunds cN ∧ coreChainLedgerInv cN w.progId w.dexKey w.vaultKey ∧
    dexBucketVaultSolvent cN w.progId w.dexKey w.vaultKey :=
  let h := hist.safety funded1 inv1
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## 3. Non-Vacuous Op 23 (`TradeWithMatcher`) Witness on `CorePostGenesisTrace` -/

private theorem u64_or_eq_zero {a b : UInt64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hBit := congrArg (fun x => x.toBitVec[i]'hi) h
    simp only [UInt64.toBitVec_or, BitVec.getElem_or, UInt64.toBitVec_zero, BitVec.getElem_zero,
      Bool.or_eq_false_iff] at hBit ⊢
    exact hBit.1
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hBit := congrArg (fun x => x.toBitVec[i]'hi) h
    simp only [UInt64.toBitVec_or, BitVec.getElem_or, UInt64.toBitVec_zero, BitVec.getElem_zero,
      Bool.or_eq_false_iff] at hBit ⊢
    exact hBit.2

private theorem pk_eq_of_fields {p q : Pubkey} (h0 : p.w0 = q.w0) (h1 : p.w1 = q.w1)
    (h2 : p.w2 = q.w2) (h3 : p.w3 = q.w3) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

theorem twmStub_policy_and_zeroExit :
    CpiPolicyAgave (wk 1) twmStub ∧
    Token2022NoOwnerEscalation (wk 1) twmStub ∧
    MatcherCtxZeroAtExit (wk 1) twmStub := by
  have hNotSplSys : ∀ mem inv, ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv →
      (memReadPubkey mem inv.progKeyPtr == splTokenProgId ||
        memReadPubkey mem inv.progKeyPtr == Pubkey.zero) = false := by
    intro mem inv hNS hNZ
    cases h1 : (memReadPubkey mem inv.progKeyPtr == splTokenProgId)
    · cases h2 : (memReadPubkey mem inv.progKeyPtr == Pubkey.zero)
      · rfl
      · exfalso
        have hEq : memReadPubkey mem inv.progKeyPtr = Pubkey.zero := beq_iff_eq.mp h2
        apply hNZ
        unfold isSystemProgInv memIsZero32
        have hW : memReadU64 mem inv.progKeyPtr = 0 ∧ memReadU64 mem (inv.progKeyPtr + 8) = 0 ∧
            memReadU64 mem (inv.progKeyPtr + 16) = 0 ∧ memReadU64 mem (inv.progKeyPtr + 24) = 0 := by
          unfold memReadPubkey Pubkey.zero at hEq
          injection hEq
          exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
        simp [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
    · exfalso
      have hEq : memReadPubkey mem inv.progKeyPtr = splTokenProgId := beq_iff_eq.mp h1
      apply hNS
      change memReadU64 mem inv.progKeyPtr = splTokenProgId.w0 ∧
        memReadU64 mem (inv.progKeyPtr + 8) = splTokenProgId.w1 ∧
        memReadU64 mem (inv.progKeyPtr + 16) = splTokenProgId.w2 ∧
        memReadU64 mem (inv.progKeyPtr + 24) = splTokenProgId.w3
      unfold memReadPubkey at hEq
      injection hEq
      exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  have hUnpack : ∀ mem mem' inv,
      ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv →
      twmStub mem inv = (0, mem') →
      ∃ info,
        inv.infos = [info] ∧
        memReadPubkey mem inv.progKeyPtr = wk 20 ∧
        cpiMetaAllowsWrite mem inv info = true ∧
        memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
        32 ≤ info.dataLen.toNat ∧
        (info.ownerPtr.toNat + 32 ≤ info.dataPtr.toNat ∨
          info.dataPtr.toNat + 32 ≤ info.ownerPtr.toNat) ∧
        mem' = fun a =>
          if info.dataPtr.toNat ≤ a.toNat ∧ a.toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes (a.toNat - info.dataPtr.toNat)
          else mem a := by
    intro mem mem' inv hNS hNZ hOk
    unfold twmStub at hOk
    rw [hNotSplSys mem inv hNS hNZ] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    split at hOk
    · rename_i h20
      cases hInf : inv.infos with
      | nil =>
        rw [hInf] at hOk
        cases hOk
      | cons info rest =>
        cases rest with
        | cons _ _ =>
          rw [hInf] at hOk
          cases hOk
        | nil =>
          rw [hInf] at hOk
          dsimp only at hOk
          split at hOk
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            injection hOk with _ hMemEq
            exact ⟨info, rfl, beq_iff_eq.mp h20, hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2, hMemEq.symm⟩
          · injection hOk with hC
            cases hC
    · injection hOk with hC
      cases hC
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro mem inv hOr
    have hT : (memReadPubkey mem inv.progKeyPtr == splTokenProgId ||
        memReadPubkey mem inv.progKeyPtr == Pubkey.zero) = true := by
      rcases hOr with hSpl | hSys
      · have hEq : memReadPubkey mem inv.progKeyPtr = splTokenProgId :=
          pk_eq_of_fields hSpl.1 hSpl.2.1 hSpl.2.2.1 hSpl.2.2.2
        simp [hEq]
      · have hEq : memReadPubkey mem inv.progKeyPtr = Pubkey.zero := by
          unfold isSystemProgInv memIsZero32 at hSys
          have h0 := beq_iff_eq.mp hSys
          obtain ⟨h012, h3⟩ := u64_or_eq_zero h0
          obtain ⟨h01, h2⟩ := u64_or_eq_zero h012
          obtain ⟨h0', h1⟩ := u64_or_eq_zero h01
          exact pk_eq_of_fields h0' h1 h2 h3
        simp [hEq]
    unfold twmStub
    simp [hT]
  · intro mem mem' inv hNS hNZ _ hOk
    obtain ⟨info, hInf, _, hAllow, hOwn, hLen32, _, rfl⟩ := hUnpack mem mem' inv hNS hNZ hOk
    refine ⟨?_, ?_, ?_⟩
    · intro x hND _ _ _
      have hOut := hND info (hInf ▸ List.mem_cons_self ..) hAllow hOwn
      have hNotIn : ¬ (info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + 32) := by
        intro hIn
        apply hOut
        unfold inSpanNat
        omega
      dsimp only
      rw [ite_eq_right (fun h => absurd h hNotIn)]
    · intro info0 hMem0 hAllow0 hNotOwn0 hDisjLam _ _
      have hEqBytes : ∀ k : Nat, k < 8 →
          (if info.dataPtr.toNat ≤ (info0.lamportsPtr + UInt64.ofNat k).toNat ∧
              (info0.lamportsPtr + UInt64.ofNat k).toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes ((info0.lamportsPtr + UInt64.ofNat k).toNat - info.dataPtr.toNat)
          else mem (info0.lamportsPtr + UInt64.ofNat k)) = mem (info0.lamportsPtr + UInt64.ofNat k) := by
        intro k hk
        have hOut := (hDisjLam info (hInf ▸ List.mem_cons_self ..) hAllow hOwn k hk).1
        have hNotIn : ¬ (info.dataPtr.toNat ≤ (info0.lamportsPtr + UInt64.ofNat k).toNat ∧
            (info0.lamportsPtr + UInt64.ofNat k).toNat < info.dataPtr.toNat + 32) := by
          intro hIn
          apply hOut
          unfold inSpanNat
          omega
        rw [ite_eq_right (fun h => absurd h hNotIn)]
      have hRdEq : memReadU64
          (fun a => if info.dataPtr.toNat ≤ a.toNat ∧ a.toNat < info.dataPtr.toNat + 32 then
            byteArrayRead twmRetBytes (a.toNat - info.dataPtr.toNat) else mem a)
          info0.lamportsPtr = memReadU64 mem info0.lamportsPtr := by
        unfold memReadU64 memReadU32
        have h0 := hEqBytes 0 (by decide)
        have h1 := hEqBytes 1 (by decide)
        have h2 := hEqBytes 2 (by decide)
        have h3 := hEqBytes 3 (by decide)
        have h4 := hEqBytes 4 (by decide)
        have h5 := hEqBytes 5 (by decide)
        have h6 := hEqBytes 6 (by decide)
        have h7 := hEqBytes 7 (by decide)
        simp only [show (UInt64.ofNat 0) = 0 from rfl, UInt64.add_zero] at h0
        simp only [show (UInt64.ofNat 1) = 1 from rfl, show (UInt64.ofNat 2) = 2 from rfl,
          show (UInt64.ofNat 3) = 3 from rfl, show (UInt64.ofNat 4) = 4 from rfl] at h1 h2 h3 h4
        have h41 : info0.lamportsPtr + 4 + 1 = info0.lamportsPtr + UInt64.ofNat 5 := by
          rw [UInt64.add_assoc]
          rfl
        have h42 : info0.lamportsPtr + 4 + 2 = info0.lamportsPtr + UInt64.ofNat 6 := by
          rw [UInt64.add_assoc]
          rfl
        have h43 : info0.lamportsPtr + 4 + 3 = info0.lamportsPtr + UInt64.ofNat 7 := by
          rw [UInt64.add_assoc]
          rfl
        dsimp only
        rw [h41, h42, h43, h0, h1, h2, h3, h4, h5, h6, h7]
      rw [hRdEq]
      exact Nat.le_refl _
    · intro hAllLo x hxLo _
      have hLo := (hAllLo info (hInf ▸ List.mem_cons_self ..)).2.1
      have hNotIn : ¬ (info.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + 32) := by omega
      dsimp only
      rw [ite_eq_right (fun h => absurd h hNotIn)]
  · intro mem mem' inv h22 hOk
    have hEq22 : memReadPubkey mem inv.progKeyPtr = splToken2022ProgId :=
      pk_eq_of_fields h22.1 h22.2.1 h22.2.2.1 h22.2.2.2
    unfold twmStub at hOk
    rw [hEq22] at hOk
    simp only [show (splToken2022ProgId == splTokenProgId) = false from by decide,
      show (splToken2022ProgId == Pubkey.zero) = false from by decide,
      show (splToken2022ProgId == wk 20) = false from by decide,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
  · intro mem mem' inv hNS hNZ _ hOk info0 hMem0 _ _ ⟨x, hxOwn, hxNe⟩
    obtain ⟨info, hInf, _, _, _, _, hDisj, rfl⟩ := hUnpack mem mem' inv hNS hNZ hOk
    have hEqInfo : info0 = info := List.mem_singleton.mp (hInf ▸ hMem0)
    subst hEqInfo
    have hIn : info0.dataPtr.toNat ≤ x.toNat ∧ x.toNat < info0.dataPtr.toNat + 32 :=
      Classical.byContradiction fun hNot => hxNe (ite_eq_right (fun h => absurd h hNot))
    have hOwn1 := hxOwn.1
    have hOwn2 := hxOwn.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega

private def twmTrackedDexAcct : ChainAcct :=
  ⟨twmTrackedDexKey, wk 1, 1,
    ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 254, 6, 0] ++
      pubkeyToBytes abiWMintKey ++ pubkeyToBytes twmTrackedVaultKey ++
      List.replicate 64 0⟩⟩, false⟩

private def twmTrackedVaultAcct : ChainAcct :=
  Core.Abi.mkTokAcct twmTrackedVaultKey twmTrackedVaultKey 0

private def twmTraceAccts : List ChainAcct :=
  [Percolator.Verify.PromiseCoreKernelFwd.wDex,
   Percolator.Verify.PromiseCoreKernelFwd.wMkt,
   Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2,
   twmLpPfl, twmProgAcct, twmCtxAcct, twmTrackedDexAcct, twmTrackedVaultAcct]

private def twmTraceChain : Chain := WitnessAuto.mkChain 1 twmTraceAccts

private theorem twmTrace_ser_eq :
    serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub =
      serializeTxWithCpi twmChain twmMetas [wk 13] twmIx (wk 1) twmStub := by
  refine serializeTxWithCpi_congr rfl rfl rfl rfl rfl rfl fun m hm => ?_
  simp only [twmMetas, tradeWithMatcherMetas, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem twmTrace_ledgerFunds : LedgerFunds twmTraceChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd hNat.1 (by decide +kernel)
    · exact absurd (by decide +kernel : twmTrackedVaultAcct.splIsNative = 0) hNat.2.2

private theorem twmTrace_inv : twmTrackedWorld.Inv twmTraceChain := by
  unfold TypedWorld.Inv TypedChainGlobalInvAt
  rw [← coreChainLedgerInv_iff_custodyInv]
  have hAll :
      (twmTrackedDexAcct.owner = wk 1 ∧ twmTrackedDexAcct.data.size = Dex.size.toNat ∧
        (Dex.readBytes twmTrackedDexAcct.data).magic = MAGIC_DEX ∧
        (Dex.readBytes twmTrackedDexAcct.data).vaultPda = twmTrackedVaultKey ∧
        dexBucketSum (Dex.readBytes twmTrackedDexAcct.data) =
          (Dex.readBytes twmTrackedDexAcct.data).vaultBalance.toNat ∧
        twmTrackedVaultAcct.owner = splTokenProgId ∧ twmTrackedVaultAcct.data.size = 165 ∧
        twmTrackedVaultAcct.splState = 1 ∧
        twmTrackedVaultAcct.splMint = (Dex.readBytes twmTrackedDexAcct.data).quoteMint ∧
        twmTrackedVaultAcct.splOwner = twmTrackedVaultKey ∧ twmTrackedVaultAcct.splDelegateOpt = 0 ∧
        twmTrackedVaultAcct.splCloseAuthOpt = 0 ∧
        (Dex.readBytes twmTrackedDexAcct.data).vaultBalance.toNat ≤ twmTrackedVaultAcct.splAmount.toNat ∧
        dexBucketSum (Dex.readBytes twmTrackedDexAcct.data) ≤ twmTrackedVaultAcct.splAmount.toNat) ∧
      (Percolator.Verify.PromiseCoreKernelFwd.wDex.data.size ≠ Market.size.toNat ∧
        (Market.readBytes Percolator.Verify.PromiseCoreKernelFwd.wMkt.data).dex ≠ twmTrackedDexKey ∧
        (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data.size ≠ Market.size.toNat ∧
        twmLpPfl.data.size ≠ Market.size.toNat ∧ twmProgAcct.data.size ≠ Market.size.toNat ∧
        twmCtxAcct.data.size ≠ Market.size.toNat ∧ twmTrackedDexAcct.data.size ≠ Market.size.toNat ∧
        twmTrackedVaultAcct.data.size ≠ Market.size.toNat) ∧
      (Percolator.Verify.PromiseCoreKernelFwd.wDex.data.size ≠ PflOff.size.toNat ∧
        Percolator.Verify.PromiseCoreKernelFwd.wMkt.data.size ≠ PflOff.size.toNat ∧
        (PortfolioHeader.readBytes (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2).data).dex ≠
          twmTrackedDexKey ∧
        (PortfolioHeader.readBytes twmLpPfl.data).dex ≠ twmTrackedDexKey ∧
        twmProgAcct.data.size ≠ PflOff.size.toNat ∧ twmCtxAcct.data.size ≠ PflOff.size.toNat ∧
        twmTrackedDexAcct.data.size ≠ PflOff.size.toNat ∧
        twmTrackedVaultAcct.data.size ≠ PflOff.size.toNat) := by
    decide +kernel
  refine ⟨⟨twmTrackedDexAcct, twmTrackedVaultAcct, rfl, hAll.1.1, hAll.1.2.1, hAll.1.2.2.1,
      hAll.1.2.2.2.1, hAll.1.2.2.2.2.1, rfl, hAll.1.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.1,
      hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hAll.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_, ?_⟩
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.1.1
    · exact absurd hDx hAll.2.1.2.1
    · exact absurd hSz hAll.2.1.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.1.2.2.2.2.2.2.2
  · intro k a ha _ hSz _ hDx
    have hm := List.mem_of_find?_eq_some ha
    simp only [twmTraceAccts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hSz hAll.2.2.1
    · exact absurd hSz hAll.2.2.2.1
    · exact absurd hDx hAll.2.2.2.2.1
    · exact absurd hDx hAll.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.1
    · exact absurd hSz hAll.2.2.2.2.2.2.2.2.2

/-- **Non-Vacuous Op 23 (`TradeWithMatcher`) Trace Witness (`percolator-lean#229`):**
    Executes live Op 23 (`TradeWithMatcher`) on REAL `Percolator.Core.dispatch` under the
    non-vacuous `CpiPolicyAgave`-compliant matcher handler `twmStub`, entering the model-level
    first disjunct (pre-state nonzero byte `31 = 1` on `twmCtxAcct`, ZERO `MatcherCtxZeroAtExit`
    assumption needed in the trace step) and instantiating `CorePostGenesisTrace.safety`. -/
theorem corePostGenesisTrace_op23_matcher_witness :
    ∃ c1 : Chain,
      let log : List StepRec := [⟨.live .tradeWithMatcher, twmTraceChain, c1⟩]
      CpiPolicyAgave (wk 1) twmStub ∧
      Token2022NoOwnerEscalation (wk 1) twmStub ∧
      MatcherCtxZeroAtExit (wk 1) twmStub ∧
      byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data 31 = 1 ∧
      coreOkWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub = true ∧
      c1 = runCoreWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub ∧
      CorePostGenesisTrace twmTrackedWorld twmTraceChain log c1 ∧
      LedgerFunds c1 ∧
      coreChainLedgerInv c1 twmTrackedWorld.progId twmTrackedWorld.dexKey
        twmTrackedWorld.vaultKey := by
  obtain ⟨t, hRun0, _, _⟩ := twm_witness
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t := by
    rw [twmTrace_ser_eq]
    exact hRun0
  have hB : AgaveTxBounds twmTraceChain twmMetas [wk 13] twmIx :=
    agaveTxBounds_congr twmSetup.bounds fun m hm => by
      simp only [twmMetas, tradeWithMatcherMetas, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
  have hHand : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) = .ok () t := by
    obtain ⟨o, hCode, hH⟩ := routeOK hB hDisp
    have hCode23 : byteArrayRead twmIx 0 = IxOp.tradeWithMatcher := by decide +kernel
    have hEq : o = .tradeWithMatcher := by
      have hC : o.code = IxOp.tradeWithMatcher := hCode.symm.trans hCode23
      cases o
      all_goals first | rfl | exact absurd hC (by decide)
    subst hEq
    exact hH
  have hByte31 : byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data 31 = 1 := by
    decide +kernel
  have hPreNz : ∃ j, j < (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data.size ∧
      byteArrayRead (twmTraceChain.acctOrEmpty (slotKey twmMetas 5)).data j ≠ 0 :=
    ⟨31, by decide +kernel, hByte31 ▸ by decide⟩
  have hSg : ExtendedSignerOk twmTrackedWorld.isOffCurve twmTrackedWorld.allowedSigners
      twmTrackedWorld.allowedInboundPdas [wk 13] := by
    intro k hk
    rw [List.mem_singleton.mp hk]
    have hNe : wk 13 ≠ twmTrackedVaultKey := by decide
    by_cases hOff : ConcreteIsOffCurvePda (wk 13)
    · exact Or.inr ⟨hNe, hOff⟩
    · exact Or.inl ⟨hNe, hOff⟩
  have hPol := twmStub_policy_and_zeroExit.1
  have h22 := twmStub_policy_and_zeroExit.2.1
  have hZe := twmStub_policy_and_zeroExit.2.2
  have hTr : CorePostGenesisTrace twmTrackedWorld twmTraceChain
      ([] ++ [⟨.live .tradeWithMatcher, twmTraceChain, commitTx twmTraceChain twmMetas [wk 13] t⟩])
      (commitTx twmTraceChain twmMetas [wk 13] t) :=
    CorePostGenesisTrace.core .tradeWithMatcher .start hB hPol h22 hSg hHand
      (fun h => by cases h)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hPreNz⟩))))
  have hSafe := postGenesis_safety_proj hTr twmTrace_ledgerFunds twmTrace_inv
  have hOk : coreOkWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub = true := by
    unfold coreOkWithCpi Contract.succeeded
    rw [hDisp]
  have hRc : runCoreWithCpi twmTraceChain (wk 1) twmMetas [wk 13] twmIx twmStub =
      commitTx twmTraceChain twmMetas [wk 13] t := by
    unfold runCoreWithCpi executeChainTxnWithCpi
    change (match Percolator.Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi twmTraceChain twmMetas [wk 13] twmIx (wk 1) twmStub) with
      | .ok () sPost => commitTx twmTraceChain twmMetas [wk 13] sPost
      | .err _ _ => twmTraceChain) = _
    rw [hDisp]
  exact ⟨commitTx twmTraceChain twmMetas [wk 13] t, hPol, h22, hZe, hByte31, hOk, hRc.symm, hTr,
    hSafe.1, hSafe.2.1⟩


end Percolator.Verify.CoreGenesisTraceOp23Witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceOp23Witness."
