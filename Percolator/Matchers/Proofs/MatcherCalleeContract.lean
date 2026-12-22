import Percolator.Matchers.Audit.Common
import Percolator.Matchers.Proofs.Matcher
import Percolator.Matchers.Proofs.LimitMatcherSvm
import Percolator.Matchers.Proofs.OracleAmmMatcherQuoteSvm

/-!
# Percolator.Matchers.Proofs.MatcherCalleeContract

Unified Op 23 (`TradeWithMatcher`) callee contract proofs:
1. Chain-level `MatcherReturnOk` corollaries for ALL 3 companion matchers
   (`matcher_returns_ok`, `limitMatcher_returns_ok`, `oracleAmm_returns_ok`).
2. Generic `cpi_of_dispatch` bridge lifting ANY `MatcherDispatchSvmSpec`-certified
   matcher `dispatch` to `MatcherCpiReturnOk` over `calleeLinkedProgramCpiHandler`
   so Core Op 23 can consume `MatcherCpiReturnOk` directly with zero assumed CPI laws.
3. Concrete `cpi_of_dispatch` instantiations for all 3 companion matchers
   (`matcher_cpi_returns_ok`, `limitMatcher_cpi_returns_ok`, `oracleAmm_cpi_returns_ok`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Chain-Level Unified `MatcherReturnOk` Corollaries (M3, L3, A2) -/

/-- PropAMM (M3) implies the unified Op 23 `MatcherReturnOk` contract whenever
    `ix[24..32) = preSeq + 1` and buying legs have Ask headroom (`PropAskHeadroom ix`). -/
theorem matcher_returns_ok
    (hM3 : MatcherQuoteBoundsReturnAndFrame)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {preSeq : UInt64}
    (hB : AgaveTxBounds c ms sg ix) (hLive : Live c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : matcherOk c pid ms sg ix = true)
    (hSeq : byteArrayReadU64 ix 24 = preSeq + 1)
    (hHead : PropAskHeadroom ix) :
    ∃ ctx rest, ms = ctx :: rest ∧
      MatcherReturnOk c (runMatcher c pid ms sg ix) ctx.key ix preSeq := by
  obtain ⟨ctx, rest, ctx', hMs, _, _, _, _, hK1, hK8, hFits, _, _, hLook, _, hRet, hLegs,
    _, _, _, _, _, _, _, hFrame⟩ := hM3 c pid ms sg ix hB hLive hPos hOp hOk
  refine ⟨ctx, rest, hMs, ctx', hLook, hK1, hK8, hFits, ?_, ?_, hFrame⟩
  · rw [← hSeq]
    exact hRet
  · intro j hj
    have hL := hLegs j hj
    unfold PropQuoteLegBound at hL
    obtain ⟨_, _, _, _, _, hExecPos, _, _, hFLe, _, _, hExecLe⟩ := hL
    refine ⟨hExecPos, hExecLe ?_, hFLe⟩
    cases hSide : Matcher.offerIsBuying (byteArrayRead ix (32 + j * 48))
        (byteArrayRead ix (32 + j * 48 + 1)) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hHead j hj hSide)

/-- LimitMatcher (L3) unconditionally implies the unified Op 23 `MatcherReturnOk` contract
    whenever `ix[24..32) = preSeq + 1`. -/
theorem limitMatcher_returns_ok
    (hL3 : LimitFillCallerAuthReturnAndFrame)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {preSeq : UInt64}
    (hB : AgaveTxBounds c ms sg ix) (hLive : Live c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : limitMatcherOk c pid ms sg ix = true)
    (hSeq : byteArrayReadU64 ix 24 = preSeq + 1) :
    ∃ ctx sysvarIx lpPfl rest, ms = ctx :: sysvarIx :: lpPfl :: rest ∧
      MatcherReturnOk c (runLimitMatcher c pid ms sg ix) ctx.key ix preSeq := by
  obtain ⟨ctx, sysvarIx, lpPfl, rest, ctx', _, hMs, _, _, _, _, _, _, _, _, _, _, _, _,
    hK1, hK8, hFits, hLook, _, hRet, hLegs, _, _, _, _, _, hFrame⟩ :=
    hL3 c pid ms sg ix hB hLive hPos hOp hOk
  refine ⟨ctx, sysvarIx, lpPfl, rest, hMs, ctx', hLook, hK1, hK8, hFits, ?_, ?_, hFrame⟩
  · rw [← hSeq]
    exact hRet
  · intro j hj
    have hL := hLegs j hj
    unfold LimitFillLegBound at hL
    obtain ⟨_, _, _, hExecPos, hExecLe, _, hFLe, _, _⟩ := hL
    exact ⟨hExecPos, hExecLe, hFLe⟩

/-- OracleAmmMatcher (A2) unconditionally implies the unified Op 23 `MatcherReturnOk` contract
    whenever `ix[24..32) = preSeq + 1`. -/
theorem oracleAmm_returns_ok
    (hA2 : OracleAmmQuoteAuthRiskReturnAndFrame)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {preSeq : UInt64}
    (hB : AgaveTxBounds c ms sg ix) (hLive : Live c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : oracleAmmOk c pid ms sg ix = true)
    (hSeq : byteArrayReadU64 ix 24 = preSeq + 1) :
    ∃ ctx feedAcc lpPfl rest, ms = ctx :: feedAcc :: lpPfl :: rest ∧
      MatcherReturnOk c (runOracleAmm c pid ms sg ix) ctx.key ix preSeq := by
  obtain ⟨ctx, feedAcc, lpPfl, rest, ctx', _, hMs, _, _, _, h80, hK1Eq, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hLook, _, hRet, hExecPos, hExecLe, hFLe, _, _, _, _, _, _, _, _, _, _, _,
    _, hFrame⟩ := hA2 c pid ms sg ix hB hLive hPos hOp hOk
  have hK1 : (byteArrayRead ix 1).toNat = 1 := by
    rw [hK1Eq]
    rfl
  refine ⟨ctx, feedAcc, lpPfl, rest, hMs, ctx', hLook, by omega, by
    have : MAX_LEGS.toNat = 8 := rfl
    omega, by omega, ?_, ?_, hFrame⟩
  · rw [← hSeq]
    exact hRet
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨hExecPos, hExecLe, hFLe⟩

/-! ### 2. Generic `cpi_of_dispatch` Bridge (`calleeLinkedProgramCpiHandler` -> `MatcherCpiReturnOk`) -/

private theorem memReadU32_eq_of_4bytes {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 4 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU32 m1 p1 = memReadU32 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  unfold memReadU32
  rw [h0, h1, h2, h3]

private theorem afterAccsPtr_toNat {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen) :
    (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
  hv.accPtr_toNat (Nat.le_refl _)

private theorem accPtr_le_afterAccs {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k ≤ accs.length) :
    (accPtr input accs k).toNat ≤ (afterAccsPtr input accs).toNat := by
  rw [hv.accPtr_toNat hk, afterAccsPtr_toNat hv]
  exact Nat.add_le_add_left (accOffsetNat_le_total hk) _

private theorem accPtr_nondup_step {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k < accs.length) (hNd : (accs[k]'hk).isDup = false) :
    (accPtr input accs k).toNat + 88 + (accs[k]'hk).dataLen.toNat ≤
      (accPtr input accs (k + 1)).toNat := by
  have hSlot := hv.slotsValid k hk
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hB := (accStride_bounds (accs[k]'hk).dataLen hSlot.2.2.2.2.2.2.2.2).1
  have hStr : (accs[k]'hk).stride = ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNd]
  rw [hv.accPtr_toNat (Nat.le_of_lt hk), hv.accPtr_toNat (Nat.succ_le_of_lt hk), accOffsetNat_succ hk, hStr]
  omega

private theorem marshal_ix_readU64 {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hNW : inv.dataPtr.toNat + inv.dataLen.toNat ≤ 2 ^ 64)
    {off : Nat} (hoff : off + 8 ≤ inv.dataLen.toNat) :
    cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off) =
      memReadU64 mem (inv.dataPtr + UInt64.ofNat off) := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hAfter := afterAccsPtr_toNat hv
  have hNoWrap := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
  rw [← memReadU64_eq_readU64]
  have hB : ∀ k : Nat, k < 8 →
      cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
      mem (inv.dataPtr + UInt64.ofNat off + UInt64.ofNat k) := by
    intro k hk
    have hL : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega), u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hR : inv.dataPtr + UInt64.ofNat off + UInt64.ofNat k = inv.dataPtr + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega), u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hL, hR]
    exact marshalCpiCalleeState_ix_byte hM (by omega)
  have h0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off) =
      mem (inv.dataPtr + UInt64.ofNat off) := by
    simpa [u64_add_0] using hB 0 (by decide)
  have h1 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 1) =
      mem (inv.dataPtr + UInt64.ofNat off + 1) := hB 1 (by decide)
  have h2 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 2) =
      mem (inv.dataPtr + UInt64.ofNat off + 2) := hB 2 (by decide)
  have h3 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 3) =
      mem (inv.dataPtr + UInt64.ofNat off + 3) := hB 3 (by decide)
  have h4 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 4) =
      mem (inv.dataPtr + UInt64.ofNat off + 4) := hB 4 (by decide)
  have h5 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 4 + 1) =
      mem (inv.dataPtr + UInt64.ofNat off + 4 + 1) := by
    rw [u64_add_assoc _ 4 1, u64_add_assoc _ 4 1]
    exact hB 5 (by decide)
  have h6 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 4 + 2) =
      mem (inv.dataPtr + UInt64.ofNat off + 4 + 2) := by
    rw [u64_add_assoc _ 4 2, u64_add_assoc _ 4 2]
    exact hB 6 (by decide)
  have h7 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off + 4 + 3) =
      mem (inv.dataPtr + UInt64.ofNat off + 4 + 3) := by
    rw [u64_add_assoc _ 4 3, u64_add_assoc _ 4 3]
    exact hB 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Generic `cpi_of_dispatch` Bridge Theorem:**
    Any matcher `calleeProg : SvmProgram` satisfying `MatcherDispatchSvmSpec calleeProg ExtraPre`
    automatically satisfies the unified Op 23 CPI caller-memory contract `MatcherCpiReturnOk`
    when invoked via `calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback`! -/
theorem cpi_of_dispatch
    {calleeProgId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {ExtraPre : (UInt64 → UInt8) → CpiInvocation → Prop}
    (hSpec : MatcherDispatchSvmSpec calleeProg ExtraPre)
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {ctxInfo : CpiAccountInfo} {preSeq : UInt64}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : MatcherCpiCallPre mem inv ctxInfo preSeq)
    (hExtra : ExtraPre mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv =
      (0, proposedMem)) :
    MatcherCpiReturnOk mem proposedMem inv ctxInfo preSeq := by
  obtain ⟨cs, cs', hM, hv, hRun, rfl⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok calleeProgId calleeProg fallback mem proposedMem inv hProg hOk
  obtain ⟨hK1, hK8, hKFits, hCtxRoom, hMag, hSt, hSeq, hLegs, _⟩ :=
    hSpec calleeProgId mem inv cs cs' hProg hExtra hM hv hRun
  obtain ⟨resolved, hRes, hHead, hW0, hOwn0, hPoolRO, hOtherRO, hSelfLam,
    hCtxNW, hInvNW, _, _, hInv32, hReqSeq⟩ := hPre
  cases resolved with
  | nil => simp at hHead
  | cons r0 rRest =>
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst hHead
    have hLen : (cpiCalleeAccSpecs mem inv).length = (r0 :: rRest).length :=
      cpiCalleeAccSpecs_length hRes
    have h0Lt : 0 < (r0 :: rRest).length := Nat.zero_lt_succ _
    have hSpecsEq : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv (r0 :: rRest) := by
      simp [cpiCalleeAccSpecs, hRes]
    have hNd0 : ((cpiCalleeAccSpecs mem inv)[0]'(by omega)).isDup = false := by
      simp only [hSpecsEq, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux]
      rfl
    have hSpec0Len : ((cpiCalleeAccSpecs mem inv)[0]?.map (·.dataLen.toNat) |>.getD 0) =
        r0.dataLen.toNat := by
      simp only [hSpecsEq, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux]
      rfl
    rw [hSpec0Len] at hCtxRoom
    have hSlot0 := hv.slotsValid 0 (by omega)
    unfold ValidAccSlot at hSlot0
    simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
    have hSlot0Len : ((cpiCalleeAccSpecs mem inv)[0]'(by omega)).dataLen = r0.dataLen := by
      simp only [hSpecsEq, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux]
      rfl
    have hD0NW : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat +
        r0.dataLen.toNat ≤ 2 ^ 64 := by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hNW := hv.noWrap
      have hA0 := hv.accPtr_toNat (k := 0) (by omega)
      have hStep0 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 +
          ((cpiCalleeAccSpecs mem inv)[0]'(by omega)).dataLen.toNat ≤
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat :=
        accPtr_nondup_step hv (k := 0) (by omega) hNd0
      have hLe1 := accPtr_le_afterAccs hv (k := 1) (by omega)
      have hAfter := afterAccsPtr_toNat hv
      rw [hSlot0Len] at hStep0
      have hD0 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat =
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 := by
        change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + 88).toNat = _
        rw [u64_add_toNat_noWrap (by
          rw [h88]
          omega), h88]
      omega
    have hIx1 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) =
        mem (inv.dataPtr + 1) := by
      have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
      rw [h1]
      exact marshalCpiCalleeState_ix_byte hM (by omega)
    rw [hIx1] at hK1 hK8 hKFits hCtxRoom hLegs
    have hIx24 : cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 24) =
        memReadU64 mem (inv.dataPtr + 24) := by
      have h24 : (24 : UInt64) = UInt64.ofNat 24 := rfl
      rw [h24]
      exact marshal_ix_readU64 hM hInvNW (by omega)
    rw [hIx24, hReqSeq] at hSeq
    have hLater : ∀ (j : Nat) (hj : j < (r0 :: rRest).length), 0 < j →
        ((cpiCalleeAccSpecs mem inv)[j]'(by omega)).isDup = false →
        cpiMetaAllowsWrite mem inv ((r0 :: rRest)[j]'hj) = true → False := by
      intro j hj hPos _ hW
      exact absurd hW (by simp [hOtherRO j hj hPos])
    have hByte : ∀ off : Nat, off < r0.dataLen.toNat →
        commitCpiCalleeWritable mem inv cs' (r0.dataPtr + UInt64.ofNat off) =
        cs'.mem (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat off) := by
      intro off hoff
      exact commitCpiCalleeWritable_data_byte mem inv cs' hRes h0Lt off hNd0 hW0 hOwn0 hCtxNW hoff
        (hSelfLam off hoff) (fun j hj hPos hnd hW => False.elim (hLater j hj hPos hnd hW))
    have hU64 : ∀ off : Nat, off + 8 ≤ r0.dataLen.toNat →
        memReadU64 (commitCpiCalleeWritable mem inv cs') (r0.dataPtr + UInt64.ofNat off) =
        cs'.readU64 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat off) := by
      intro off hoff
      exact commitCpiCalleeWritable_data_u64 mem inv cs' hRes h0Lt off hNd0 hW0 hOwn0 hCtxNW
        (by omega) hoff (fun k hk => hSelfLam (off + k) (by omega))
        (fun j hj hPos hnd hW => False.elim (hLater j hj hPos hnd hW))
    have hU32 : ∀ off : Nat, off + 4 ≤ r0.dataLen.toNat →
        memReadU32 (commitCpiCalleeWritable mem inv cs') (r0.dataPtr + UInt64.ofNat off) =
        cs'.readU32 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat off) := by
      intro off hoff
      rw [← memReadU32_eq_readU32]
      apply memReadU32_eq_of_4bytes
      intro k hk
      have hL : r0.dataPtr + UInt64.ofNat off + UInt64.ofNat k = r0.dataPtr + UInt64.ofNat (off + k) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega), u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      have hR : dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat off + UInt64.ofNat k =
          dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat (off + k) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega), u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      rw [hL, hR]
      exact hByte (off + k) (by omega)
    unfold MatcherCpiReturnOk
    dsimp only
    refine ⟨hK1, hK8, hKFits, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := hU32 0 (by omega)
      have h0' : memReadU32 (commitCpiCalleeWritable mem inv cs') r0.dataPtr =
          cs'.readU32 (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) := by
        simpa [u64_add_0] using h0
      exact h0'.trans hMag
    · have h4 := hU32 4 (by omega)
      exact h4.trans hSt
    · have h8 := hU64 8 (by omega)
      exact h8.trans hSeq
    · intro j hj
      have ⟨hPxPos, hPxLe, hFqLe⟩ := hLegs j hj
      have hOff16 : 16 + j * 16 + 8 ≤ r0.dataLen.toNat := by
        have h1 := Nat.mul_le_mul_right 16 (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at h1
        omega
      have hOff24 : 16 + j * 16 + 8 + 8 ≤ r0.dataLen.toNat := by
        have h1 := Nat.mul_le_mul_right 16 (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at h1
        omega
      have hOffIx : 32 + j * 48 + 16 + 8 ≤ inv.dataLen.toNat := by
        have h1 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at h1
        omega
      rw [hU64 (16 + j * 16) hOff16, hU64 (16 + j * 16 + 8) hOff24,
          ← marshal_ix_readU64 hM hInvNW hOffIx]
      exact ⟨hPxPos, hPxLe, hFqLe⟩
    · intro x hD hO hL1 hL2 hLm
      refine commitCpiCalleeWritable_preserves_outside mem inv cs' x
        (fun info hIn hW => ?_) (fun info hIn hW => ?_) (fun info hIn hW => ?_)
        (fun info hIn hW => ?_) (fun info hIn hW => ?_)
      all_goals
        have hEq : info = r0 := Classical.byContradiction fun hNe => by
          have := hPoolRO info hIn hNe
          rw [this] at hW
          cases hW
        subst hEq
        assumption

/-! ### 3. Concrete `MatcherDispatchSvmSpec` & `cpi_of_dispatch` Instantiations (All 3 Matchers) -/

/-- `Percolator.Matcher.dispatch` satisfies `MatcherDispatchSvmSpec` under `PropCpiAskHeadroom`
    (with `0 < inv.dataLen ∧ mem inv.dataPtr = 2 ∧ inv.dataPtr + inv.dataLen ≤ 2^64`). -/
theorem matcher_dispatch_svm_spec :
    MatcherDispatchSvmSpec Percolator.Matcher.dispatch
      (fun mem inv =>
        0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 2 ∧
        inv.dataPtr.toNat + inv.dataLen.toNat ≤ 2 ^ 64 ∧
        PropCpiAskHeadroom mem inv) := by
  intro calleeProgId mem inv cs cs' _ ⟨hPos, hOp, hInvNW, hHead⟩ hM hv hRun
  have hP := hv.parseIxOnly_valid
  have hB0 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = 2 := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) hPos
    simpa [u64_add_0, SvmState.readU8, hOp] using h
  have hSp : cs.stackSp = STACK_MEM_HI := (marshalCpiCalleeState_fields hM).2.2.1
  have hDisp : Percolator.Matcher.handlePropAmmQuote ACC_MEM_LO cs = .ok () cs' := by
    unfold Percolator.Matcher.dispatch at hRun
    obtain ⟨r, s1, hp, hRun⟩ := step_bind hRun
    cases hP.symm.trans hp
    obtain ⟨_, s2, hReq, hRun⟩ := step_bind hRun
    rw [ReadOnly.require _ _ hReq] at hRun
    obtain ⟨op, s3, hL, hRun⟩ := step_bind hRun
    cases hL
    have hZ : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 := UInt64.add_zero _
    rw [hZ, hB0] at hRun
    simpa using hRun
  have hNPos : 0 < (cpiCalleeAccSpecs mem inv).length := by
    unfold Percolator.Matcher.handlePropAmmQuote at hDisp
    obtain ⟨r, _, hp, hDisp⟩ := step_bind hDisp
    cases hP.symm.trans hp
    obtain ⟨_, _, hReq, _⟩ := step_bind hDisp
    unfold SolanaM.require at hReq
    split at hReq
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have h1 := UInt64.le_iff_toNat_le.mp hb.1
      have hLt : (cpiCalleeAccSpecs mem inv).length < 2 ^ 64 := by
        have := (marshalCpiCalleeState_fields hM).1
        unfold CpiCalleeMarshalBounds at this
        cases hRes : resolveCpiInfos mem inv with
        | none => simp [hRes] at this
        | some res =>
          rw [cpiCalleeAccSpecs_length hRes]
          rw [hRes] at this
          omega
      rw [u64_ofNat_small_toNat hLt] at h1
      exact h1
    · cases hReq
  have hNd0 : ((cpiCalleeAccSpecs mem inv)[0]'hNPos).isDup = false := by
    have hB := (marshalCpiCalleeState_fields hM).1
    unfold CpiCalleeMarshalBounds at hB
    cases hRes : resolveCpiInfos mem inv with
    | none => simp [hRes] at hB
    | some res =>
      cases res with
      | nil =>
        rw [cpiCalleeAccSpecs_length hRes] at hNPos
        simp at hNPos
      | cons r0 rRest =>
        have hEq : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv (r0 :: rRest) := by
          simp [cpiCalleeAccSpecs, hRes]
        simp only [hEq, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux]
        rfl
  have hSlot0 := hv.slotsValid 0 hNPos
  unfold ValidAccSlot at hSlot0
  simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hNoWrap := hv.noWrap
  have hA0 := hv.accPtr_toNat (k := 0) (by omega)
  have hA1 := hv.accPtr_toNat (k := 1) (by omega)
  have hAfter := afterAccsPtr_toNat hv
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIxPtr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
  have hCtxSz : ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen = Matcher.PropOff.size := by
    unfold Percolator.Matcher.handlePropAmmQuote at hDisp
    svm_symexec hDisp
    cases hP.symm.trans hparse
    exact hSlot0.2.2.2.2.2.2.2.1.symm.trans hreq_3
  have hCtxOff : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 + 272 ≤
      (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat := by
    have hStep0 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 +
        ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen.toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat :=
      accPtr_nondup_step hv (k := 0) hNPos hNd0
    have hLe := accPtr_le_afterAccs hv (k := 1) (by omega)
    rw [hCtxSz] at hStep0
    have : Matcher.PropOff.size.toNat = 272 := rfl
    omega
  have hD088 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + 88).toNat = _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, _, _, _, _, _, h80, hK1, hK8, hKFits, _, _, hMag, hSt, hSeq, hLegs,
    _, _, _, _, _, _, _, hFrame⟩ :=
    quotePropAmm_svm hP hDisp (by omega) (by omega) (by
      dsimp only
      omega) (by
      dsimp only
      omega) (by
      dsimp only
      omega)
      (by
        rw [hSp]
        show 128 ≤ STACK_MEM_HI.toNat
        decide) (by
        rw [hSp]
        exact Nat.le_refl _)
  dsimp only at h80 hK1 hK8 hKFits hMag hSt hSeq hLegs hFrame
  have hKeq : (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toUInt64.toNat =
      (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat := rfl
  have hSz0Opt : ((cpiCalleeAccSpecs mem inv)[0]?.map (·.dataLen.toNat) |>.getD 0) = 272 := by
    rw [List.getElem?_eq_getElem hNPos]
    simp [hCtxSz, Matcher.PropOff.size]
  rw [hKeq] at hK1 hK8 hKFits
  refine ⟨hK1, hK8, hKFits, by
    rw [hSz0Opt]
    omega, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matcher.PropOff.magic, u64_add_0] using hMag
  · exact hSt
  · exact hSeq
  · intro j hj
    have hLeg := hLegs (UInt64.ofNat j) (UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small_toNat (by omega), hKeq]
      exact hj))
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hB16 : Matcher.PropOff.quotesBase.toNat = 16 := rfl
    have hQ1 : Matcher.PropOff.quotesBase + UInt64.ofNat j * 16 = UInt64.ofNat (16 + j * 16) := by
      apply UInt64.toNat_inj.mp
      have hM : (UInt64.ofNat j * 16).toNat = j * 16 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h16]
          omega), u64_ofNat_small_toNat (by omega), h16]
      rw [u64_add_toNat_noWrap (by omega), hB16, hM, u64_ofNat_small_toNat (by omega)]
    have hQ2 : Matcher.PropOff.quotesBase + UInt64.ofNat j * 16 + 8 = UInt64.ofNat (16 + j * 16 + 8) := by
      apply UInt64.toNat_inj.mp
      rw [hQ1, u64_add_toNat_noWrap (by
        rw [u64_ofNat_small_toNat (by omega), h8n]
        omega), u64_ofNat_small_toNat (by omega), h8n, u64_ofNat_small_toNat (by omega)]
    have hO : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32 + UInt64.ofNat j * 48 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48) := by
      apply UInt64.toNat_inj.mp
      have hM : (UInt64.ofNat j * 48).toNat = j * 48 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h48]
          omega), u64_ofNat_small_toNat (by omega), h48]
      have hA32 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32).toNat =
          (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat + 32 :=
        u64_add_toNat_noWrap (by
          rw [h32]
          omega)
      have hFitsJ : (j + 1) * 48 ≤
          (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat * 48 :=
        Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
      rw [u64_add_toNat_noWrap (by omega), hA32, hM, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hIxStep : ∀ (off : UInt64), off.toNat ≤ 40 →
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48) + off =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48 + off.toNat) := by
      intro off hoff
      have hFitsJ : (j + 1) * 48 ≤
          (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat * 48 :=
        Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
      apply UInt64.toNat_inj.mp
      have hBase := u64_add_ofNat_toNat_noWrap
        (a := afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) (k := 32 + j * 48) (by omega)
      rw [u64_add_toNat_noWrap (by omega), hBase, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    dsimp only at hLeg ⊢
    rw [hQ2, hQ1, hO, hIxStep 1 (by decide), hIxStep 16 (by decide),
        hIxStep 32 (by decide), hIxStep 40 (by decide)] at hLeg
    dsimp only [UInt64.reduceToNat] at hLeg
    obtain ⟨_, _, _, _, hMarkLe, hExecPos, _, _, hFLe, _, hDir⟩ := hLeg
    refine ⟨hExecPos, ?_, hFLe⟩
    apply UInt64.le_iff_toNat_le.mpr
    have hMLe := UInt64.le_iff_toNat_le.mp hMarkLe
    cases hSide : Matcher.offerIsBuying
        (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48)))
        (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48 + 1))) with
    | false =>
      simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hDir
      omega
    | true =>
      simp only [hSide, ↓reduceIte] at hDir
      have hFitsJ : (j + 1) * 48 ≤
          (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat * 48 :=
        Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
      have hIx1Eq : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1) =
          mem (inv.dataPtr + 1) := by
        have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
        rw [h1]
        exact marshalCpiCalleeState_ix_byte hM (by omega)
      have hM0 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48)) =
          mem (inv.dataPtr + UInt64.ofNat (32 + j * 48)) := marshalCpiCalleeState_ix_byte hM (by omega)
      have hM1 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48 + 1)) =
          mem (inv.dataPtr + UInt64.ofNat (32 + j * 48) + 1) := by
        have hEq1 : inv.dataPtr + UInt64.ofNat (32 + j * 48) + 1 =
            inv.dataPtr + UInt64.ofNat (32 + j * 48 + 1) := by
          apply UInt64.toNat_inj.mp
          have h1n : (1 : UInt64).toNat = 1 := rfl
          have hB' := u64_add_ofNat_toNat_noWrap (a := inv.dataPtr) (k := 32 + j * 48) (by omega)
          rw [u64_add_toNat_noWrap (by omega), hB', h1n, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hEq1]
        exact marshalCpiCalleeState_ix_byte hM (by omega)
      have hM32 : cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 +
          UInt64.ofNat (32 + j * 48 + 32)) =
          memReadU64 mem (inv.dataPtr + UInt64.ofNat (32 + j * 48) + 32) := by
        have hEq32 : inv.dataPtr + UInt64.ofNat (32 + j * 48) + 32 =
            inv.dataPtr + UInt64.ofNat (32 + j * 48 + 32) := by
          apply UInt64.toNat_inj.mp
          have h32n : (32 : UInt64).toNat = 32 := rfl
          have hB' := u64_add_ofNat_toNat_noWrap (a := inv.dataPtr) (k := 32 + j * 48) (by omega)
          rw [u64_add_toNat_noWrap (by omega), hB', h32n, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hEq32]
        exact marshal_ix_readU64 hM hInvNW (by omega)
      have hM40 : cs.readU64 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 +
          UInt64.ofNat (32 + j * 48 + 40)) =
          memReadU64 mem (inv.dataPtr + UInt64.ofNat (32 + j * 48) + 40) := by
        have hEq40 : inv.dataPtr + UInt64.ofNat (32 + j * 48) + 40 =
            inv.dataPtr + UInt64.ofNat (32 + j * 48 + 40) := by
          apply UInt64.toNat_inj.mp
          have h40n : (40 : UInt64).toNat = 40 := rfl
          have hB' := u64_add_ofNat_toNat_noWrap (a := inv.dataPtr) (k := 32 + j * 48) (by omega)
          rw [u64_add_toNat_noWrap (by omega), hB', h40n, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hEq40]
        exact marshal_ix_readU64 hM hInvNW (by omega)
      rw [hM0, hM1] at hSide
      have hCap := hHead j (hIx1Eq ▸ hj) hSide
      rw [hM32, hM40] at hDir
      omega
  · rw [hSz0Opt]
    exact hFrame

/-- PropAMM (`Percolator.Matcher.dispatch`) satisfies `MatcherCpiReturnOk` via `cpi_of_dispatch`. -/
theorem matcher_cpi_returns_ok
    {calleeProgId : Pubkey} {fallback : VerifyCpiHandler}
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {ctxInfo : CpiAccountInfo} {preSeq : UInt64}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : MatcherCpiCallPre mem inv ctxInfo preSeq)
    (hHead : PropCpiAskHeadroom mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId Percolator.Matcher.dispatch fallback mem inv =
      (0, proposedMem)) :
    MatcherCpiReturnOk mem proposedMem inv ctxInfo preSeq := by
  have ⟨_, _, _, _, _, _, _, _, _, hInvNW, hPos, hOp, _, _⟩ := hPre
  exact cpi_of_dispatch matcher_dispatch_svm_spec hProg hPre ⟨hPos, hOp, hInvNW, hHead⟩ hOk

/-- `Percolator.LimitMatcher.dispatch` unconditionally satisfies `MatcherDispatchSvmSpec` on Op 2. -/
theorem limitMatcher_dispatch_svm_spec :
    MatcherDispatchSvmSpec Percolator.LimitMatcher.dispatch
      (fun mem inv => 0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 2) := by
  intro calleeProgId mem inv cs cs' _ ⟨hPos, hOp⟩ hM hv hRun
  have hP := hv.parseIxOnly_valid
  have hB0 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = 2 := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) hPos
    simpa [u64_add_0, SvmState.readU8, hOp] using h
  have hSp : cs.stackSp = STACK_MEM_HI := (marshalCpiCalleeState_fields hM).2.2.1
  have hDisp : Percolator.LimitMatcher.handleFillOrders ACC_MEM_LO cs = .ok () cs' := by
    unfold Percolator.LimitMatcher.dispatch at hRun
    obtain ⟨r, s1, hp, hRun⟩ := step_bind hRun
    cases hP.symm.trans hp
    obtain ⟨_, s2, hReq, hRun⟩ := step_bind hRun
    rw [ReadOnly.require _ _ hReq] at hRun
    obtain ⟨op, s3, hL, hRun⟩ := step_bind hRun
    cases hL
    have hZ : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 := UInt64.add_zero _
    rw [hZ, hB0] at hRun
    simpa using hRun
  have hParse3 : ∃ ctx sys lp ix progId,
      Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs = .ok (ctx, sys, lp, ix, progId) cs := by
    unfold Percolator.LimitMatcher.handleFillOrders at hDisp
    obtain ⟨⟨ctx, sys, lp, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, sys, lp, ix, progId, by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, sysV, lpV, ixS, progV, hParse3⟩ := hParse3
  obtain ⟨_, hLen3, hA0, _, _, hIxEq, _, hNd0, _, _⟩ := hv.parseStrict3_ok hParse3
  have hNPos : 0 < (cpiCalleeAccSpecs mem inv).length := by omega
  have hSlot0 := hv.slotsValid 0 hNPos
  unfold ValidAccSlot at hSlot0
  simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hNoWrap := hv.noWrap
  have hAcc0 := hv.accPtr_toNat (k := 0) (by omega)
  have hAcc1 := hv.accPtr_toNat (k := 1) (by omega)
  have hAfter := afterAccsPtr_toNat hv
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIxPtr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
  have hCtxSz : ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen = LimitMatcher.BookOff.size := by
    unfold Percolator.LimitMatcher.handleFillOrders at hDisp
    svm_symexec hDisp
    cases hParse3.symm.trans hparse
    rw [hA0] at hreq_3
    exact hSlot0.2.2.2.2.2.2.2.1.symm.trans hreq_3
  have hCtxOff : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 + 896 ≤
      (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat := by
    have hStep0 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 +
        ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen.toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat :=
      accPtr_nondup_step hv (k := 0) hNPos hNd0
    have hLe := accPtr_le_afterAccs hv (k := 1) (by omega)
    rw [hCtxSz] at hStep0
    have : LimitMatcher.BookOff.size.toNat = 896 := rfl
    omega
  have hD088 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + 88).toNat = _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hK1, hK8, hKFits, hMag, hSt, hSeq, hLegs, _, hFrame⟩ :=
    fillOrders_svm hParse3 hDisp (by
      rw [hA0]
      omega) (by
      rw [hA0]
      omega) (by
      rw [hIxEq]
      dsimp only
      omega) (by
      rw [hIxEq]
      dsimp only
      omega) (by
      rw [hA0, hIxEq]
      dsimp only
      omega) (by
      rw [hSp]
      show 1536 ≤ STACK_MEM_HI.toNat
      decide) (by
      rw [hSp]
      exact Nat.le_refl _)
  simp only [hA0, hIxEq] at hK1 hK8 hKFits hMag hSt hSeq hLegs hFrame
  have hKeq : (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toUInt64.toNat =
      (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat := rfl
  have hSz0Opt : ((cpiCalleeAccSpecs mem inv)[0]?.map (·.dataLen.toNat) |>.getD 0) = 896 := by
    rw [List.getElem?_eq_getElem hNPos]
    simp [hCtxSz, LimitMatcher.BookOff.size]
  rw [hKeq] at hK1 hK8 hKFits
  refine ⟨hK1, hK8, hKFits, by
    rw [hSz0Opt]
    omega, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [LimitMatcher.BookOff.magic, u64_add_0] using hMag
  · exact hSt
  · exact hSeq
  · intro j hj
    have hLeg := hLegs (UInt64.ofNat j) (UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_small_toNat (by omega), hKeq]
      exact hj))
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hB16 : LimitMatcher.BookOff.quotesBase.toNat = 16 := rfl
    have hQ1 : LimitMatcher.BookOff.quotesBase + UInt64.ofNat j * 16 = UInt64.ofNat (16 + j * 16) := by
      apply UInt64.toNat_inj.mp
      have hM : (UInt64.ofNat j * 16).toNat = j * 16 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h16]
          omega), u64_ofNat_small_toNat (by omega), h16]
      rw [u64_add_toNat_noWrap (by omega), hB16, hM, u64_ofNat_small_toNat (by omega)]
    have hQ2 : LimitMatcher.BookOff.quotesBase + UInt64.ofNat j * 16 + 8 = UInt64.ofNat (16 + j * 16 + 8) := by
      apply UInt64.toNat_inj.mp
      rw [hQ1, u64_add_toNat_noWrap (by
        rw [u64_ofNat_small_toNat (by omega), h8n]
        omega), u64_ofNat_small_toNat (by omega), h8n, u64_ofNat_small_toNat (by omega)]
    have hO16 : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32 + UInt64.ofNat j * 48 + 16 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat (32 + j * 48 + 16) := by
      have hFitsJ : (j + 1) * 48 ≤
          (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat * 48 :=
        Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hj)
      apply UInt64.toNat_inj.mp
      have hM : (UInt64.ofNat j * 48).toNat = j * 48 := by
        rw [MathAuto.toNat_mul_eq (by
          rw [u64_ofNat_small_toNat (by omega), h48]
          omega), u64_ofNat_small_toNat (by omega), h48]
      have hA32 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32).toNat =
          (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat + 32 :=
        u64_add_toNat_noWrap (by
          rw [h32]
          omega)
      have hA48 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32 + UInt64.ofNat j * 48).toNat =
          (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat + 32 + j * 48 := by
        rw [u64_add_toNat_noWrap (by omega), hA32, hM]
      rw [u64_add_toNat_noWrap (by omega), hA48, h16, u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    dsimp only at hLeg ⊢
    rw [hQ2, hQ1, hO16] at hLeg
    exact ⟨hLeg.2.2.2.1, hLeg.2.2.2.2.1, hLeg.2.2.2.2.2.2.1⟩
  · rw [hSz0Opt]
    exact hFrame

/-- LimitMatcher (`Percolator.LimitMatcher.dispatch`) unconditionally satisfies
    `MatcherCpiReturnOk` via `cpi_of_dispatch`. -/
theorem limitMatcher_cpi_returns_ok
    {calleeProgId : Pubkey} {fallback : VerifyCpiHandler}
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {ctxInfo : CpiAccountInfo} {preSeq : UInt64}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : MatcherCpiCallPre mem inv ctxInfo preSeq)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId Percolator.LimitMatcher.dispatch fallback mem inv =
      (0, proposedMem)) :
    MatcherCpiReturnOk mem proposedMem inv ctxInfo preSeq := by
  have ⟨_, _, _, _, _, _, _, _, _, _, hPos, hOp, _, _⟩ := hPre
  exact cpi_of_dispatch limitMatcher_dispatch_svm_spec hProg hPre ⟨hPos, hOp⟩ hOk

/-- `Percolator.OracleAmmMatcher.dispatch` unconditionally satisfies `MatcherDispatchSvmSpec` on Op 2. -/
theorem oracleAmm_dispatch_svm_spec :
    MatcherDispatchSvmSpec Percolator.OracleAmmMatcher.dispatch
      (fun mem inv => 0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 2) := by
  intro calleeProgId mem inv cs cs' _ ⟨hPos, hOp⟩ hM hv hRun
  have hP := hv.parseIxOnly_valid
  have hB0 : cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8) = 2 := by
    have h := marshalCpiCalleeState_ix_byte hM (off := 0) hPos
    simpa [u64_add_0, SvmState.readU8, hOp] using h
  have hSp : cs.stackSp = STACK_MEM_HI := (marshalCpiCalleeState_fields hM).2.2.1
  have hDisp : Percolator.OracleAmmMatcher.handleOracleAmmQuote ACC_MEM_LO cs = .ok () cs' := by
    unfold Percolator.OracleAmmMatcher.dispatch at hRun
    obtain ⟨r, s1, hp, hRun⟩ := step_bind hRun
    cases hP.symm.trans hp
    obtain ⟨_, s2, hReq, hRun⟩ := step_bind hRun
    rw [ReadOnly.require _ _ hReq] at hRun
    obtain ⟨op, s3, hL, hRun⟩ := step_bind hRun
    cases hL
    have hZ : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 0 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 := UInt64.add_zero _
    rw [hZ, hB0] at hRun
    simpa using hRun
  have hParse3 : ∃ ctx feed lp ix progId,
      Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs = .ok (ctx, feed, lp, ix, progId) cs := by
    unfold Percolator.OracleAmmMatcher.handleOracleAmmQuote at hDisp
    obtain ⟨⟨ctx, feed, lp, ix, progId⟩, s1, hp, _⟩ := step_bind hDisp
    exact ⟨ctx, feed, lp, ix, progId, by rwa [(Input.parseStrict3_sound _ _ _ _ _ _ _ _ _ hp).1] at hp⟩
  obtain ⟨ctxV, feedV, lpV, ixS, progV, hParse3⟩ := hParse3
  obtain ⟨_, hLen3, hA0, hA1, _, hIxEq, _, hNd0, hNd1, _⟩ := hv.parseStrict3_ok hParse3
  have hNPos : 0 < (cpiCalleeAccSpecs mem inv).length := by omega
  have hN1 : 1 < (cpiCalleeAccSpecs mem inv).length := by omega
  have hSlot0 := hv.slotsValid 0 hNPos
  unfold ValidAccSlot at hSlot0
  simp only [hNd0, Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hNoWrap := hv.noWrap
  have hAcc0 := hv.accPtr_toNat (k := 0) (by omega)
  have hAcc1 := hv.accPtr_toNat (k := 1) (by omega)
  have hAcc2 := hv.accPtr_toNat (k := 2) (by omega)
  have hAfter := afterAccsPtr_toNat hv
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hCtxSz : ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen = OracleAmmMatcher.AmmOff.size := by
    unfold Percolator.OracleAmmMatcher.handleOracleAmmQuote at hDisp
    svm_symexec hDisp
    cases hParse3.symm.trans hparse
    rw [hA0] at hreq_3
    exact hSlot0.2.2.2.2.2.2.2.1.symm.trans hreq_3
  have hFeedRoom : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 ≤
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat := by
    have hStep1 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 88 +
        ((cpiCalleeAccSpecs mem inv)[1]'hN1).dataLen.toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 2).toNat :=
      accPtr_nondup_step hv (k := 1) hN1 hNd1
    omega
  have hLe2 := accPtr_le_afterAccs hv (k := 2) (by omega)
  have hFeedK : (keyPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 8 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hFeedO : (ownerPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat + 40 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1 + 40).toNat = _
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), h40]
  have hCtxRoom : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 + 1856 ≤
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat := by
    have hStep0 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 +
        ((cpiCalleeAccSpecs mem inv)[0]'hNPos).dataLen.toNat ≤
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1).toNat :=
      accPtr_nondup_step hv (k := 0) hNPos hNd0
    rw [hCtxSz] at hStep0
    have : OracleAmmMatcher.AmmOff.size.toNat = 1856 := rfl
    omega
  have hD088 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0).toNat + 88 := by
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 + 88).toNat = _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hLe1 := accPtr_le_afterAccs hv (k := 1) (by omega)
  have hTot1 := accOffsetNat_le_total (accs := cpiCalleeAccSpecs mem inv) (k := 1) (by omega)
  have hTot2 := accOffsetNat_le_total (accs := cpiCalleeAccSpecs mem inv) (k := 2) (by omega)
  obtain ⟨mSlot, h80, _, _, _, _, hK1Eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hMag, hSt, hSeq, hExecPos, hExecLe, hFLe, _, _, hFrame, _⟩ :=
    quoteOracleAmm_svm hParse3 hDisp (by
      rw [hA0]
      omega) (by
      rw [hA0]
      omega) (by
      rw [hA1, hFeedK]
      omega) (by
      rw [hA1, hFeedK]
      omega) (by
      rw [hA1, hFeedO]
      omega) (by
      rw [hA1, hFeedO]
      omega) (by
      rw [hSp]
      show 384 ≤ STACK_MEM_HI.toNat
      decide) (by
      rw [hSp]
      exact Nat.le_refl _)
  simp only [hA0, hIxEq] at h80 hK1Eq hMag hSt hSeq hExecPos hExecLe hFLe hFrame
  have hK1 : (cs.readU8 (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 1)).toNat = 1 := by
    rw [hK1Eq]
    rfl
  have hSz0Opt : ((cpiCalleeAccSpecs mem inv)[0]?.map (·.dataLen.toNat) |>.getD 0) = 1856 := by
    rw [List.getElem?_eq_getElem hNPos]
    simp [hCtxSz, OracleAmmMatcher.AmmOff.size]
  refine ⟨by omega, by
    have : MAX_LEGS.toNat = 8 := rfl
    omega, by omega, by
    rw [hSz0Opt]
    omega, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [OracleAmmMatcher.AmmOff.magic, u64_add_0] using hMag
  · exact hSt
  · exact hSeq
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hIxPtr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAfter, h8]
        omega), hAfter, h8]
    have hO48 : afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32 + 16 =
        afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat 48 := by
      apply UInt64.toNat_inj.mp
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hA32 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 32).toNat =
          (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat + 32 :=
        u64_add_toNat_noWrap (by omega)
      rw [u64_add_toNat_noWrap (by omega), hA32, h16, u64_add_ofNat_toNat_noWrap (by omega)]
    have hD16 : dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) +
        OracleAmmMatcher.AmmOff.quotesBase =
        dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat 16 := rfl
    have hD24 : dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) +
        (OracleAmmMatcher.AmmOff.quotesBase + 8) =
        dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) + UInt64.ofNat 24 := rfl
    dsimp only at hExecPos hExecLe hFLe ⊢
    rw [hD16] at hExecPos hExecLe
    rw [hD24, hO48] at hFLe
    exact ⟨hExecPos, hExecLe, hFLe⟩
  · rw [hSz0Opt]
    exact hFrame

/-- OracleAmmMatcher (`Percolator.OracleAmmMatcher.dispatch`) unconditionally satisfies
    `MatcherCpiReturnOk` via `cpi_of_dispatch`. -/
theorem oracleAmm_cpi_returns_ok
    {calleeProgId : Pubkey} {fallback : VerifyCpiHandler}
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {ctxInfo : CpiAccountInfo} {preSeq : UInt64}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : MatcherCpiCallPre mem inv ctxInfo preSeq)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId Percolator.OracleAmmMatcher.dispatch fallback mem inv =
      (0, proposedMem)) :
    MatcherCpiReturnOk mem proposedMem inv ctxInfo preSeq := by
  have ⟨_, _, _, _, _, _, _, _, _, _, hPos, hOp, _, _⟩ := hPre
  exact cpi_of_dispatch oracleAmm_dispatch_svm_spec hProg hPre ⟨hPos, hOp⟩ hOk

end Percolator.Matchers.Proofs
