import Percolator.Verify.InitDexDslSpec

/-!
# Percolator.Verify.CreateMarketDslSpec

Compact (`< 450L`), kernel-pure verification leaf for the `#128` declarative
`VerifiedHandlerEv` specifications of Op 2 (`IxOp.createMarket`):
- `handleCreateMarket_eq`: `rfl` unfolding without `VerifiedHandler.run` whnf blowup
- `createMarketValidate_spec`: validates `dex`, fresh `mkt`, `quoteMint`, risk params
  (including `maxFrontBps ≤ BPS_DEN`), and overflow-checked `dex.nextMarketId + 1`
- `createMarketInit_spec`: 58-word genesis `Market` initialization (`magic`, `status`,
  `maxFrontBps`, `adlLong`, `adlShort`, `kLong`, `insFronted`) + `MemStackOr` footprint
-/
namespace Percolator.Verify.CreateMarketDslSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.SimpleOps Percolator.TypedAccounts
open Percolator.Verify.InitDexDslSpec

/-! ### 1. Word-0 packed field lemmas for `Market` -/

private theorem mkt_w0_magic (mf : UInt64) :
    let w0 := MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (mf <<< 48)
    (w0 >>> 0).toUInt8.toUInt32 ||| ((w0 >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w0 >>> 16).toUInt8.toUInt32 <<< 16) ||| ((w0 >>> 24).toUInt8.toUInt32 <<< 24) = MAGIC_MARKET := by
  dsimp only [MAGIC_MARKET, STATUS_ACTIVE]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk32 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hk32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    simp

private theorem mkt_w0_status (mf : UInt64) :
    let w0 := MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (mf <<< 48)
    (w0 >>> 32).toUInt8 = STATUS_ACTIVE := by
  dsimp only [MAGIC_MARKET, STATUS_ACTIVE]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth]
    simp

private theorem mkt_w0_maxFront (mf : UInt64) :
    let w0 := MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (mf <<< 48)
    (w0 >>> 48).toUInt8.toUInt16 ||| ((w0 >>> 56).toUInt8.toUInt16 <<< 8) = mf.toUInt16 := by
  dsimp only [MAGIC_MARKET, STATUS_ACTIVE]
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
      UInt64.toBitVec_toUInt16, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    simp

private theorem mask16_toUInt16_toNat (x : UInt64) :
    (x &&& 0xFFFF).toUInt16.toNat = (x &&& 0xFFFF).toNat := by
  have hLt : (x &&& 0xFFFF).toNat < 2 ^ 16 := by
    have hLe := UInt64.le_iff_toNat_le.mp (show (x &&& 0xFFFF) ≤ 0xFFFF by
      rw [UInt64.le_iff_toNat_le]
      exact Nat.and_le_right)
    have hVal : (0xFFFF : UInt64).toNat = 65535 := rfl
    omega
  rw [UInt64.toNat_toUInt16, Nat.mod_eq_of_lt hLt]

/-! ### 2. `handleCreateMarket` exact unfolding -/

theorem handleCreateMarket_eq (input : Ptr) :
    handleCreateMarket input =
      (do
        let (dex, mkt, mint, oracleAuth, ix, progId) ← Lifecycle.CreateMarketAccs.unpack input
        createMarketValidateHandler.run (SolanaM.pure 0)
          ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩
        createMarketInitHandler.run Kernels.getClockSlot
          ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩
        let mData := AccountView.dataPtr mkt
        if ix.len >= 113 then Market.copy_rewardRecipient mData (ix.ptr + 81)
        if ix.len >= 155 then Market.copy_insuranceAuth mData (ix.ptr + 123)
        if ix.len >= 187 then Market.copy_bufferAuth mData (ix.ptr + 155)) := rfl

/-! ### 3. Pure query / spec helpers -/

private theorem dexSpec_check_ok {ι : Type} {l : Nat} (i : ι)
    (cur : Query.Cursor ι) (s t : SvmState)
    (h : ((adminDexSpec (ι := ι)).check (l := l) i).run cur s = .ok () t) :
    t = s ∧
    s.readU8 (cur.slot i + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid ∧
    Dex.size ≤ s.readU64 (cur.slot i + ABI.accDataLenOffset) ∧
    s.readU32 (AccountView.dataPtr (cur.slot i) + 0) = MAGIC_DEX := by
  have hUnf : ((adminDexSpec (ι := ι)).check (l := l) i).run cur s =
      (do
        let _ ← SolanaM.require (s.readU8 (cur.slot i + ABI.accIsWritableOffset) != 0) Err.invalidAccountData
        let _ ← SolanaM.pure ()
        let _ ← (do
          let bO ← pubkeyEq (cur.slot i).ownerPtr cur.pid
          SolanaM.require bO Err.illegalOwner)
        let szR ← AccountView.dataLen (cur.slot i)
        let _ ← SolanaM.require (szR >= Dex.size) Err.invalidAccountData
        let _ ← SolanaM.pure ()
        let tg ← loadU32 (cur.slot i).dataPtr 0
        SolanaM.require (tg == MAGIC_DEX) PErr.invalidMagic) s := by
    unfold AccountSpec.check adminDexSpec
    simp only [show Dex.size > 0 by decide, ↓reduceIte, Bool.false_eq_true, Bind.bind, Query.bind,
      Query.check, Query.writable, Query.same, Query.Key.ptr, Query.size, Query.tag, Query.pure,
      Pure.pure, AccountView.isWritable, AccountView.dataLen, rawLoadU8, rawLoadU64, loadU32,
      rawLoadU32, SolanaM.bind, SolanaM.pure]
  rw [hUnf] at h
  obtain ⟨hWOk, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  rw [(SvmStep.ok.inj h2).2.symm] at h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨bO, s3a, hO, h3⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨hBO, hS3a⟩ := (pubkeyEq_ok_iff ..).mp hO
  rw [hBO, hS3a] at h3
  obtain ⟨hOOk, hS3⟩ := scalar_req_last_ok h3
  rw [hS3] at h
  obtain ⟨szR, s4a, hSz, h⟩ := (bind_ok_iff ..).mp h
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSz
  rw [← hSz.1, ← hSz.2] at h
  obtain ⟨hSzOk, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  rw [(SvmStep.ok.inj h5).2.symm] at h
  obtain ⟨tg, s6, hTg, h⟩ := (bind_ok_iff ..).mp h
  simp only [loadU32, rawLoadU32, SvmStep.ok.injEq] at hTg
  rw [← hTg.1, ← hTg.2] at h
  obtain ⟨hTgOk, hT⟩ := scalar_req_last_ok h
  exact ⟨hT, by simpa [bne_iff_ne] using hWOk, of_decide_eq_true hOOk,
    of_decide_eq_true hSzOk, beq_iff_eq.mp hTgOk⟩

private theorem optArgU64_run_ok {ι : Type} {l : Nat} (off : UInt64) (cur : Query.Cursor ι)
    (s : SvmState) (v : UInt64) (t : SvmState)
    (h : (optArgU64 (l := l) off).run cur s = .ok v t) :
    t = s ∧ v = (if cur.ix.len >= off + 8 then s.readU64 (cur.ix.ptr + off) else 0) := by
  unfold optArgU64 at h
  dsimp only at h
  by_cases hc : cur.ix.len ≥ off + 8
  · simp only [hc, ↓reduceIte, loadU64, rawLoadU64, SvmStep.ok.injEq] at h ⊢
    exact ⟨h.2.symm, h.1.symm⟩
  · simp only [hc, ↓reduceIte, Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h ⊢
    exact ⟨h.2.symm, h.1.symm⟩

private theorem optArgPubkeyOr_run_ok {ι : Type} {l : Nat} (off : UInt64) (cur : Query.Cursor ι)
    (s : SvmState) (v : UInt64) (t : SvmState)
    (h : (optArgPubkeyOr (l := l) off).run cur s = .ok v t) :
    t = s := by
  unfold optArgPubkeyOr at h
  dsimp only at h
  split at h
  · simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      SvmStep.ok.injEq] at h
    exact h.2.symm
  · simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq] at h
    exact h.2.symm

private theorem checkedAddScalar_ok (a b err v : UInt64) (s t : SvmState)
    (h : (checkedAddScalar a b err).run s = .ok v t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ v = a + b ∧ t = s := by
  unfold checkedAddScalar at h
  simp only [Bind.bind, Scalar.bind, Scalar.require, Pure.pure, Scalar.pure] at h
  obtain ⟨hGe, hEnd⟩ := SvmPeel.bind_require_ok h
  have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
  rw [UInt64.toNat_add] at hLe
  have hNoOv : a.toNat + b.toNat < 2 ^ 64 := by
    have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
    by_cases hOv : a.toNat + b.toNat < 2 ^ 64
    · exact hOv
    · have hMod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  obtain ⟨hV, hT⟩ := SvmStep.ok.inj hEnd
  exact ⟨hNoOv, hV.symm, hT.symm⟩

/-! ### 4. Stage 1: `createMarketValidate_spec` -/

/-- Pure `maxFrontBps` decoded from instruction buffer `ix` in state `s`. -/
def decodedMaxFrontBps (ix : LeanSVM.ByteSlice) (s : SvmState) : UInt64 :=
  ((if ix.len >= 115 + 8 then s.readU64 (ix.ptr + 115) else 0) >>> 48) &&& 0xFFFF

/-- Backward spec for Op 2 stage 1 (`createMarketValidateHandler`): validates `dex`, fresh
    `mkt`, `quoteMint`, risk params (`maxFrontBps ≤ BPS_DEN`), and increments `dex.nextMarketId`. -/
theorem createMarketValidate_spec (dex mkt mint oracleAuth : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s s1 : SvmState)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : createMarketValidateHandler.run (SolanaM.pure 0)
      ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩ s = .ok () s1) :
    (81 : UInt64) ≤ ix.len ∧
    s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU32 (AccountView.dataPtr dex + 0) = MAGIC_DEX ∧
    s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    s.readU32 (AccountView.dataPtr mkt + 0) = 0 ∧
    decodedMaxFrontBps ix s ≤ BPS_DEN ∧
    (Dex.read s (AccountView.dataPtr dex)).nextMarketId.toNat + 1 < 2 ^ 64 ∧
    (SpanValid (AccountView.dataPtr dex) Dex.size →
      Dex.read s1 (AccountView.dataPtr dex) =
        { Dex.read s (AccountView.dataPtr dex) with
          nextMarketId := (Dex.read s (AccountView.dataPtr dex)).nextMarketId + 1 } ∧
      MemStackOr s s1 (inSpan (AccountView.dataPtr dex) Dex.size)) ∧
    s.stackSp.toNat - 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
  let cur : Query.Cursor (Fin 4) := ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩
  have hUnf : createMarketValidateHandler.run (SolanaM.pure 0) cur s =
      (do
        SolanaM.require (ix.len ≥ 81) Err.invalidInstructionData
        let a ← (guardedRead createMarketValidateHandler.specs createMarketValidateHandler.errAlias
          createMarketValidateHandler.distinct createMarketValidateHandler.read).run cur
        let sl ← SolanaM.pure (0 : UInt64)
        let b ← (createMarketValidateHandler.compute a sl).run
        (createMarketValidateHandler.fields a sl b).emit (cur.slot 0).dataPtr DeclEvent.silent.emit) s := rfl
  rw [hUnf] at h
  obtain ⟨hLen, h⟩ := SvmPeel.bind_require_ok h
  have hLen' : (81 : UInt64) ≤ ix.len := by
    simpa [UInt64.le_iff_toNat_le] using of_decide_eq_true hLen
  obtain ⟨a, sRd, hGRd, hComp⟩ := (bind_ok_iff ..).mp h
  unfold guardedRead at hGRd
  obtain ⟨_, sSp, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, sDist, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  have hSpUnf : (checkSpecs (l := 81) createMarketValidateHandler.specs).run cur s =
      (do
        let _ ← (adminDexSpec.check (l := 81) 0).run cur
        let _ ← ((freshAccountSpec (ι := Fin 4) Market.size).check (l := 81) 1).run cur
        SolanaM.pure ()) s := rfl
  rw [hSpUnf] at hSp
  obtain ⟨_, s0, hSp0, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS0, hDexWrt, hDexOwn, _, hDexMag⟩ := dexSpec_check_ok 0 cur s s0 hSp0
  rw [hS0] at hSp
  obtain ⟨_, s0b, hSp1, hSp⟩ := (bind_ok_iff ..).mp hSp
  obtain ⟨hS0b, hMktWrt, hMktOwn, _, hMktMag⟩ := freshSpec_check_ok 1 Market.size (by decide) cur s s0b hSp1
  rw [hS0b] at hSp
  rw [(SvmStep.ok.inj hSp).2.symm] at hDist
  rw [(SvmStep.ok.inj hDist).2.symm] at hRd
  -- Peel read phase
  have hRdUnf : createMarketValidateHandler.read.run cur s =
      (do
        let sz0 ← AccountView.dataLen dex
        let _ ← SolanaM.require (sz0 == Dex.size) Err.invalidAccountData
        let sz1 ← AccountView.dataLen mkt
        let _ ← SolanaM.require (sz1 == Market.size) Err.invalidAccountData
        let eqM ← pubkeyEq (dex.dataPtr + Dex.quoteMintOff) mint.keyPtr
        let _ ← SolanaM.require eqM PErr.mintMismatch
        let p1 ← (do
          let x1 ← loadU64 ix.ptr 1
          let x2 ← loadU64 ix.ptr 9
          let x3 ← loadU64 ix.ptr 17
          let x4 ← loadU64 ix.ptr 25
          let x5 ← loadU64 ix.ptr 33
          SolanaM.pure (x1, x2, x3, x4, x5))
        let p2 ← (do
          let y1 ← loadU64 ix.ptr 41
          let y2 ← loadU64 ix.ptr 49
          let y3 ← loadU64 ix.ptr 65
          let y4 ← loadU64 ix.ptr 73
          SolanaM.pure (y1, y2, y3, y4))
        let fundingCfg ← (optArgU64 (l := 81) 113).run cur
        let mfWord ← (optArgU64 (l := 81) 115).run cur
        let mid ← loadU64 dex.dataPtr Dex.nextMarketIdOff
        let rewKeyOr ← (optArgPubkeyOr (l := 81) 81).run cur
        SolanaM.pure (p1, p2, (fundingCfg, (mfWord >>> 48) &&& 0xFFFF, mid, rewKeyOr))) s := rfl
  rw [hRdUnf] at hRd
  obtain ⟨sz0, sA, hSz0, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSz0
  rw [← hSz0.1, ← hSz0.2] at hRd
  obtain ⟨hDexSz, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨sz1, sB, hSz1, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq] at hSz1
  rw [← hSz1.1, ← hSz1.2] at hRd
  obtain ⟨hMktSz, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨eqM, sC, hEqM, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hEqMB, hSC⟩ := (pubkeyEq_ok_iff ..).mp hEqM
  rw [hEqMB, hSC] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨p1, sD, hP1, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq] at hP1
  rw [← hP1.2] at hRd
  obtain ⟨p2, sE, hP2, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq] at hP2
  rw [← hP2.2] at hRd
  obtain ⟨fCfg, sF, hFCfg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSF, _⟩ := optArgU64_run_ok 113 cur s fCfg sF hFCfg
  rw [hSF] at hRd
  obtain ⟨mfW, sG, hMfW, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSG, hMfEq⟩ := optArgU64_run_ok 115 cur s mfW sG hMfW
  rw [hSG, hMfEq] at hRd
  obtain ⟨mid, sH, hMid, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hMid
  rw [← hMid.1, ← hMid.2] at hRd
  obtain ⟨rewOr, sI, hRew, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [optArgPubkeyOr_run_ok 81 cur s rewOr sI hRew] at hRd
  obtain ⟨hAEq, hSRd⟩ := SvmStep.ok.inj hRd
  rw [← hAEq, ← hSRd] at hComp
  -- Compute phase
  obtain ⟨sl, sSl, hSl, hComp⟩ := (bind_ok_iff ..).mp hComp
  simp only [SolanaM.pure, SvmStep.ok.injEq] at hSl
  rw [← hSl.1, ← hSl.2] at hComp
  obtain ⟨nextMid, sComp, hC, hEmit⟩ := (bind_ok_iff ..).mp hComp
  dsimp only [createMarketValidateHandler, createMarketValidateCompute] at hC
  rcases p1 with ⟨initPrice, imBps, mmBps, liqFeeBps, tradeFeeBps⟩
  rcases p2 with ⟨maxMoveBps, maxOi, maxStaleness, minMm⟩
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨hMfBnd, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨sumK5, sC1, hAdd1, hC⟩ := (bind_ok_iff ..).mp hC
  obtain ⟨_, _, hSC1⟩ := checkedAddScalar_ok _ _ _ _ _ _ hAdd1
  rw [hSC1] at hC
  obtain ⟨sumMm, sC2, hAdd2, hC⟩ := (bind_ok_iff ..).mp hC
  obtain ⟨_, _, hSC2⟩ := checkedAddScalar_ok _ _ _ _ _ _ hAdd2
  rw [hSC2] at hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨initNot, sC3, hMul, hC⟩ := (bind_ok_iff ..).mp hC
  have hMulStep := Core.Kernels.Specs.mulDiv64Ceil_step ⟨hLo, hHi⟩ hMul
  obtain ⟨_, hC⟩ := scalar_req_ok hC
  obtain ⟨hNoOv, hMidEq, hSComp⟩ := checkedAddScalar_ok _ _ _ _ _ _ hC
  rw [hSComp, hMidEq] at hEmit
  dsimp only [createMarketValidateHandler, cur, slot4] at hEmit
  rw [LeanSVM.Writes.valid, wordStores_silent_eq] at hEmit
  obtain ⟨_, hS1Eq⟩ := SvmStep.ok.inj hEmit
  have hSet : Dex.set_nextMarketId (AccountView.dataPtr dex)
      (s.readU64 (dex.dataPtr + Dex.nextMarketIdOff) + 1) sC3 = .ok () s1 := by
    rw [← hS1Eq]
    rfl
  have hMidR : s.readU64 (dex.dataPtr + Dex.nextMarketIdOff) =
      (Dex.read s (AccountView.dataPtr dex)).nextMarketId := rfl
  rw [hMidR] at hNoOv hSet
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ hSet
  exact ⟨hLen', hDexWrt, hDexOwn, of_decide_eq_true hDexSz, hDexMag,
    hMktWrt, hMktOwn, of_decide_eq_true hMktSz, hMktMag,
    of_decide_eq_true hMfBnd, hNoOv,
    fun vd =>
      have hReadSt : Dex.read sC3 (AccountView.dataPtr dex) = Dex.read s (AccountView.dataPtr dex) :=
        Dex.read_eq_of_memStackOr vd hMulStep.2.2.2.1 (fun _ _ hF => hF.elim)
      ⟨(Dex.set_nextMarketId_read _ _ vd hSet).trans
        (congrArg (fun d => { d with nextMarketId :=
          (Dex.read s (AccountView.dataPtr dex)).nextMarketId + 1 }) hReadSt),
       hMulStep.2.2.2.1.stack_then (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd hSet)⟩,
    hSp ▸ hMulStep.2.2.1.1, hSp ▸ hMulStep.2.2.1.2⟩

/-! ### 5. Stage 2: `createMarketInit_spec` (58-word genesis `Market` record) -/

private theorem mkt_writeWords_spec (base : Ptr) (mf : UInt64) (vals : List (UInt64 × UInt64))
    (s : SvmState) (hv : SpanValid base Market.size)
    (hWs : vals =
      [((0 : UInt64), MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (mf <<< 48))] ++ vals.tail)
    (hOffs : vals.map Prod.fst =
      [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120,
       128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232,
       240, 248, 256, 264, 272, 280, 288, 296, 304, 312, 320, 328, 336, 344,
       352, 360, 368, 376, 384, 392, 400, 408, 416, 424, 432, 440, 448, 456])
    (hAdlL : lookupW Market.adlLongOff vals = some ADL_ONE)
    (hAdlS : lookupW Market.adlShortOff vals = some ADL_ONE)
    (hKL : lookupW Market.kLongOff vals = some K_ZERO)
    (hFront : lookupW Market.insFrontedOff vals = some 0) :
    let m := Market.read (Contract.writeWords base s vals) base
    m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧ m.maxFrontBps = mf.toUInt16 ∧
    m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.insFronted = 0 ∧
    MemStackOr s (Contract.writeWords base s vals) (inSpan base Market.size) := by
  have hFitAll : ∀ o ∈ vals.map Prod.fst, o.toNat + 8 ≤ Market.size.toNat := by
    rw [hOffs]
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hFit : ∀ p ∈ vals, p.1.toNat + 8 ≤ Market.size.toNat := fun p hp =>
    hFitAll p.1 (List.mem_map_of_mem hp)
  have hPair : pairwiseDisjOff (vals.map Prod.fst) = true := by
    rw [hOffs]
    decide
  have hTailOffs : vals.tail.map Prod.fst =
      [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120,
       128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232,
       240, 248, 256, 264, 272, 280, 288, 296, 304, 312, 320, 328, 336, 344,
       352, 360, 368, 376, 384, 392, 400, 408, 416, 424, 432, 440, 448, 456] := by
    have := congrArg List.tail hOffs
    simpa [List.map_tail] using this
  have hDisj0 : allDisjOff 0 (vals.tail.map Prod.fst) = true := by
    rw [hTailOffs]
    decide
  have hFitTail : ∀ p ∈ vals.tail, p.1.toNat + 8 ≤ Market.size.toNat := fun p hp =>
    hFit p (List.mem_of_mem_tail hp)
  let w0 := MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (mf <<< 48)
  have hp : base.toNat + 8 ≤ 2 ^ 64 := by
    simpa [UInt64.add_zero] using (hv.field_noWrap (by decide : (0 : UInt64).toNat + 8 ≤ Market.size.toNat)).2.1
  have hMem0 : ∀ j : Nat, j < 8 →
      (Contract.writeWords base s vals).mem (base + UInt64.ofNat j) =
      (w0 >>> UInt64.ofNat (j * 8)).toUInt8 := fun j hj => by
    rw [hWs, List.singleton_append, Contract.writeWords]
    exact (writeWords_mem_disj hv vals.tail hFitTail j hj hDisj0 (s.writeU64 (base + 0) w0)).trans
      (by simpa [UInt64.add_zero] using writeU64_mem_byte s base w0 j hj hp)
  refine ⟨?_, ?_, ?_,
    writeWords_read_lookup hv vals hFit hPair (by decide) hAdlL s,
    writeWords_read_lookup hv vals hFit hPair (by decide) hAdlS s,
    writeWords_read_lookup hv vals hFit hPair (by decide) hKL s,
    writeWords_read_lookup hv vals hFit hPair (by decide) hFront s,
    writeWords_memStackOr hv vals hFit s⟩
  · unfold Market.read SvmState.readU32
    simp only [Market.magicOff, UInt64.add_zero]
    have m0 := hMem0 0 (by decide)
    have m1 := hMem0 1 (by decide)
    have m2 := hMem0 2 (by decide)
    have m3 := hMem0 3 (by decide)
    simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
      show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, UInt64.add_zero] at m0 m1 m2 m3
    rw [m0, m1, m2, m3]
    exact mkt_w0_magic mf
  · unfold Market.read SvmState.readU8
    simpa [Market.statusOff] using (hMem0 4 (by decide)).trans (mkt_w0_status mf)
  · unfold Market.read SvmState.readU16
    simp only [Market.maxFrontBpsOff, UInt64.add_assoc, show (6 : UInt64) + 1 = 7 by decide]
    have m6 := hMem0 6 (by decide)
    have m7 := hMem0 7 (by decide)
    simp only [show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl] at m6 m7
    rw [m6, m7]
    exact mkt_w0_maxFront mf

/-- Backward spec for Op 2 stage 2 (`createMarketInitHandler`): runs `getClockSlot`, writes
    all 58 genesis `Market` words, and guarantees `magic`, `status`, `maxFrontBps`, `adlLong`,
    `adlShort`, `kLong`, `insFronted`, and `MemStackOr` within `mkt.dataPtr`. -/
theorem createMarketInit_spec (dex mkt mint oracleAuth : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 t : SvmState)
    (vm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (hLo : 41 ≤ s1.stackSp.toNat) (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : createMarketInitHandler.run Kernels.getClockSlot
      ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩ s1 = .ok () t) :
    (Market.read t (AccountView.dataPtr mkt)).magic = MAGIC_MARKET ∧
    (Market.read t (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
    (Market.read t (AccountView.dataPtr mkt)).maxFrontBps = (decodedMaxFrontBps ix s1).toUInt16 ∧
    (Market.read t (AccountView.dataPtr mkt)).maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
    (Market.read t (AccountView.dataPtr mkt)).adlLong = ADL_ONE ∧
    (Market.read t (AccountView.dataPtr mkt)).adlShort = ADL_ONE ∧
    (Market.read t (AccountView.dataPtr mkt)).kLong = K_ZERO ∧
    (Market.read t (AccountView.dataPtr mkt)).insFronted = 0 ∧
    MemStackOr s1 t (inSpan (AccountView.dataPtr mkt) Market.size) := by
  let cur : Query.Cursor (Fin 4) := ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩
  have hUnf : createMarketInitHandler.run Kernels.getClockSlot cur s1 =
      (do
        SolanaM.require (ix.len ≥ 81) Err.invalidInstructionData
        let a ← (guardedRead createMarketInitHandler.specs createMarketInitHandler.errAlias
          createMarketInitHandler.distinct createMarketInitHandler.read).run cur
        let sl ← Kernels.getClockSlot
        let b ← (createMarketInitHandler.compute a sl).run
        (createMarketInitHandler.fields a sl b).emit (cur.slot 1).dataPtr DeclEvent.silent.emit) s1 := rfl
  rw [hUnf] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨a, sRd, hGRd, hComp⟩ := (bind_ok_iff ..).mp h
  unfold guardedRead at hGRd
  obtain ⟨_, sSp, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, sDist, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  rw [(SvmStep.ok.inj hSp).2.symm] at hDist
  rw [(SvmStep.ok.inj hDist).2.symm] at hRd
  have hRdUnf : createMarketInitHandler.read.run cur s1 =
      (do
        let p1 ← (do
          let x1 ← loadU64 ix.ptr 1
          let x2 ← loadU64 ix.ptr 9
          let x3 ← loadU64 ix.ptr 17
          let x4 ← loadU64 ix.ptr 25
          let x5 ← loadU64 ix.ptr 33
          SolanaM.pure (x1, x2, x3, x4, x5))
        let p2 ← (do
          let y1 ← loadU64 ix.ptr 41
          let y2 ← loadU64 ix.ptr 49
          let y3 ← loadU64 ix.ptr 65
          let y4 ← loadU64 ix.ptr 73
          SolanaM.pure (y1, y2, y3, y4))
        let fundingCfg ← (optArgU64 (l := 81) 113).run cur
        let mfWord ← (optArgU64 (l := 81) 115).run cur
        let nextMid ← loadU64 dex.dataPtr Dex.nextMarketIdOff
        let dexKey ← (readKey (l := 81) 0).run cur
        let oracleKey ← (readKey (l := 81) 3).run cur
        SolanaM.pure (p1, p2, (fundingCfg, (mfWord >>> 48) &&& 0xFFFF, nextMid - 1),
          (dexKey, oracleKey))) s1 := rfl
  rw [hRdUnf] at hRd
  obtain ⟨p1, sA, hP1, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq] at hP1
  rw [← hP1.2] at hRd
  obtain ⟨p2, sB, hP2, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.pure, SvmStep.ok.injEq] at hP2
  rw [← hP2.2] at hRd
  obtain ⟨fCfg, sC, hFCfg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSC, _⟩ := optArgU64_run_ok 113 cur s1 fCfg sC hFCfg
  rw [hSC] at hRd
  obtain ⟨mfW, sD, hMfW, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSD, hMfEq⟩ := optArgU64_run_ok 115 cur s1 mfW sD hMfW
  rw [hSD, hMfEq] at hRd
  obtain ⟨nextMid, sE, hMid, hRd⟩ := (bind_ok_iff ..).mp hRd
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hMid
  rw [← hMid.2] at hRd
  obtain ⟨dexKey, sF, hDK, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSF, _⟩ := readKey_run_ok _ _ _ _ _ hDK
  rw [hSF] at hRd
  obtain ⟨oracleKey, sG, hOK, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSG, _⟩ := readKey_run_ok _ _ _ _ _ hOK
  rw [hSG] at hRd
  obtain ⟨hAEq, hSRd⟩ := SvmStep.ok.inj hRd
  rw [← hAEq, ← hSRd] at hComp
  -- Clock syscall
  obtain ⟨sl, sClk, hClk, hComp⟩ := (bind_ok_iff ..).mp hComp
  have hClk' : LeanSVM.getClockSlot s1 = .ok sl sClk := by
    unfold Percolator.Core.Kernels.getClockSlot at hClk
    unfold LeanSVM.getClockSlot LeanSVM.getClock loadU64 at *
    simpa only [bind_ok_iff, require_ok_iff, u64_add_0] using hClk
  have ⟨_, _, _, hOut, _⟩ := DoStep.do_getSlot_ok hLo hHi hClk'
  have hClkFrame : MemStackOr s1 sClk (fun _ => False) := fun x hx => hOut x (fun hS => hx (Or.inl hS))
  obtain ⟨_, sC2, hC2, hEmit⟩ := (bind_ok_iff ..).mp hComp
  dsimp only [createMarketInitHandler] at hC2
  obtain ⟨hMfLe, hSC2⟩ := scalar_req_last_ok hC2
  rw [hSC2] at hEmit
  dsimp only [cur, slot4] at hEmit
  rw [LeanSVM.Writes.valid, wordStores_silent_eq] at hEmit
  obtain ⟨_, hTEq⟩ := SvmStep.ok.inj hEmit
  rw [← hTEq]
  rcases p1 with ⟨initPrice, imBps, mmBps, liqFeeBps, tradeFeeBps⟩
  rcases p2 with ⟨maxMoveBps, maxOi, maxStaleness, minMm⟩
  have hRes := mkt_writeWords_spec (AccountView.dataPtr mkt) (decodedMaxFrontBps ix s1)
    (createMarketInitHandler.fields
      ((initPrice, imBps, mmBps, liqFeeBps, tradeFeeBps),
       (maxMoveBps, maxOi, maxStaleness, minMm),
       (fCfg, decodedMaxFrontBps ix s1, nextMid - 1),
       (dexKey, oracleKey)) sl ()).words sClk vm
    rfl rfl rfl rfl rfl rfl
  have hMfBnd : (decodedMaxFrontBps ix s1).toUInt16.toNat ≤ BPS_DEN.toNat := by
    have hLe : decodedMaxFrontBps ix s1 ≤ BPS_DEN := of_decide_eq_true hMfLe
    unfold decodedMaxFrontBps at hLe ⊢
    rw [mask16_toUInt16_toNat]
    exact UInt64.le_iff_toNat_le.mp hLe
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.1.symm ▸ hMfBnd, hRes.2.2.2.1, hRes.2.2.2.2.1,
    hRes.2.2.2.2.2.1, hRes.2.2.2.2.2.2.1, hClkFrame.stack_then hRes.2.2.2.2.2.2.2⟩

theorem decodedMaxFrontBps_toUInt16_le {ix : LeanSVM.ByteSlice} {s : SvmState}
    (h : decodedMaxFrontBps ix s ≤ BPS_DEN) :
    (decodedMaxFrontBps ix s).toUInt16.toNat ≤ BPS_DEN.toNat := by
  unfold decodedMaxFrontBps at h ⊢
  rw [mask16_toUInt16_toNat]
  exact UInt64.le_iff_toNat_le.mp h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CreateMarketDslSpec."

end Percolator.Verify.CreateMarketDslSpec
