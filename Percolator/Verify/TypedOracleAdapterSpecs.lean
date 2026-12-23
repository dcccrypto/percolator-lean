import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.InitDexDslSpec
import Percolator.Core.SimpleOps
import Percolator.OracleAdapter
import Percolator.Verify.AbstractKernelSpecs
import LeanSVM.Verify.SymExec

-- Keep `readU8` opaque to `simp`; the SDK tags `readU8 = mem` as `@[simp]`.
attribute [-simp] LeanSVM.Verify.MemBytes.readU8_mem_byte
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open Percolator Percolator.Core Percolator.Core.SimpleOps Percolator.TypedAccounts Percolator.OracleAdapter
namespace Percolator.Verify.TypedOracleAdapterSpecs
private abbrev MktPost (pre post : Market) (np cs : UInt64) : Prop :=
  post.markPrice = np ∧ post.lastOracleSlot = cs ∧ post.realizedPool = pre.realizedPool ∧
    post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧ post.buffer = pre.buffer ∧
    post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧ post.oracleAuth = pre.oracleAuth ∧
    post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧ post.bufferAuth = pre.bufferAuth ∧
    post.rewardRecipient = pre.rewardRecipient
private theorem post_of_frame {m a np cs kL kS prem : UInt64} {s s1 s2 s3 s4 s5 s6 : SvmState}
    (hs2 : s2 = s1.writeU64 (m + Market.lastOracleSlotOff) cs)
    (hs3 : s3 = s2.writeU64 (m + Market.markPriceOff) np)
    (hs4 : s4 = s3.writeU64 (m + Market.premiumEwmaOff) prem)
    (hs5 : s5 = s4.writeU64 (m + Market.kShortOff) kS)
    (hs6 : s6 = s5.writeU64 (m + Market.kLongOff) kL)
    (h1 : SymFrame (fun x => WSpan a 40 x) s s1)
    (hv : SpanValid m Market.size) (ha : a.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MktPost (Market.read s m) (Market.read s6 m) np cs := by
  have f2 : SymFrame (fun x => WSpan a 40 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) s s2 :=
    h1.trans (SymFrame.of_eq_writeU64 hs2)
  have f3 : SymFrame (fun x => (WSpan a 40 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) s s3 :=
    f2.trans (SymFrame.of_eq_writeU64 hs3)
  have f4 : SymFrame (fun x => ((WSpan a 40 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) ∨ WSpan (m + Market.premiumEwmaOff) 8 x) s s4 :=
    f3.trans (SymFrame.of_eq_writeU64 hs4)
  have f5 : SymFrame (fun x => (((WSpan a 40 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) ∨ WSpan (m + Market.premiumEwmaOff) 8 x) ∨
      WSpan (m + Market.kShortOff) 8 x) s s5 :=
    f4.trans (SymFrame.of_eq_writeU64 hs5)
  have f6 : SymFrame (fun x => ((((WSpan a 40 x ∨ WSpan (m + Market.lastOracleSlotOff) 8 x) ∨
      WSpan (m + Market.markPriceOff) 8 x) ∨ WSpan (m + Market.premiumEwmaOff) 8 x) ∨
      WSpan (m + Market.kShortOff) 8 x) ∨ WSpan (m + Market.kLongOff) 8 x) s s6 :=
    f5.trans (SymFrame.of_eq_writeU64 hs6)
  have f36 : SymFrame (fun x => (WSpan (m + Market.premiumEwmaOff) 8 x ∨
      WSpan (m + Market.kShortOff) 8 x) ∨ WSpan (m + Market.kLongOff) 8 x) s3 s6 :=
    ((SymFrame.of_eq_writeU64 hs4).trans (SymFrame.of_eq_writeU64 hs5)).trans (SymFrame.of_eq_writeU64 hs6)
  have f26 : SymFrame (fun x => ((WSpan (m + Market.markPriceOff) 8 x ∨
      WSpan (m + Market.premiumEwmaOff) 8 x) ∨ WSpan (m + Market.kShortOff) 8 x) ∨
      WSpan (m + Market.kLongOff) 8 x) s2 s6 :=
    (((SymFrame.of_eq_writeU64 hs3).trans (SymFrame.of_eq_writeU64 hs4)).trans
      (SymFrame.of_eq_writeU64 hs5)).trans (SymFrame.of_eq_writeU64 hs6)
  dsimp only [MktPost, Market.read]
  and_intros
  · have hm : s6.readU64 (m + Market.markPriceOff) = s3.readU64 (m + Market.markPriceOff) := by svm_frame_close
    rw [hm, hs3]
    exact SvmState.readU64_writeU64_same s2 _ _
  · have hl : s6.readU64 (m + Market.lastOracleSlotOff) = s2.readU64 (m + Market.lastOracleSlotOff) := by
      svm_frame_close
    rw [hl, hs2]
    exact SvmState.readU64_writeU64_same s1 _ _
  all_goals svm_frame_close
private theorem scalar_bind_ok {α β : Type} {a : Scalar α} {f : α → Scalar β} {r : β}
    (h : (a >>= f).eval = .ok r) : ∃ v, a.eval = .ok v ∧ (f v).eval = .ok r := by
  rw [Scalar.eval_bind] at h
  cases ha : a.eval with
  | error e =>
    rw [ha] at h
    cases h
  | ok v =>
    rw [ha] at h
    exact ⟨v, rfl, h⟩
private theorem scalar_req_ok {p : Bool} {e : UInt64} {u : Unit}
    (h : (Scalar.require p e).eval = .ok u) : p = true := by
  change (if p = true then Except.ok () else Except.error e) = Except.ok u at h
  cases hp : p with
  | false => simp [hp] at h
  | true => rfl
private theorem scalar_mulDiv_ok {a b d v : UInt64}
    (h : (Scalar.mulDiv a b d).eval = .ok v) :
    d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ v = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) else Except.error Err.arithmeticOverflow) = Except.ok v at h
  split at h
  · rename_i hok
    exact ⟨hok.1, hok.2, (Except.ok.inj h).symm⟩
  · cases h
private theorem cond_eval_ok {α : Type} {b : Bool} {a c : Scalar α} {v : α}
    (h : (DslBranch.condScalar b a c).eval = .ok v) :
    (b = true ∧ a.eval = .ok v) ∨ (b = false ∧ c.eval = .ok v) := by
  cases hb : b with
  | true =>
    simp [DslBranch.condScalar, hb] at h
    exact Or.inl ⟨rfl, h⟩
  | false =>
    simp [DslBranch.condScalar, hb] at h
    exact Or.inr ⟨rfl, h⟩
private theorem getClockSlot_ok (s s1 : SvmState) (curS : UInt64)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (hClk : Kernels.getClockSlot s = .ok curS s1) :
    curS = s.slot ∧ SymFrame (fun x => WSpan (s.stackSp - 40) 40 x) s s1 := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le (a := s.stackSp) (b := 40) (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
  unfold Kernels.getClockSlot at hClk
  obtain ⟨buf, sA, hAlloc, hClk⟩ := (bind_ok_iff ..).mp hClk
  unfold stackAlloc rawStackAlloc at hAlloc
  simp only [show (40 + 7 &&& 18446744073709551608 : UInt64) = 40 by decide, SvmStep.ok.injEq] at hAlloc
  obtain ⟨hBuf, hSA⟩ := hAlloc
  subst hBuf
  subst hSA
  obtain ⟨rc, sB, hSys, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨hRc0, hClk⟩ := SvmPeel.bind_require_ok hClk
  have hRcZero : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcZero
  obtain ⟨hVal, hEnd⟩ := SvmStep.ok.inj (by
    simpa [SolanaM.require, SolanaM.pure, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, UInt64.add_zero] using hClk)
  subst hVal
  subst hEnd
  unfold sysGetClock at hSys
  simp only [show (s.stackSp - 40 == 0) = false from beq_false_of_ne hNe,
    Bool.false_eq_true, ↓reduceIte] at hSys
  split at hSys
  · cases hSys
  · obtain ⟨_, hSB⟩ := SvmStep.ok.inj hSys
    subst hSB
    have hMax : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hAdd : ∀ d : UInt64, d.toNat ≤ 32 →
        (s.stackSp - 40 + d).toNat = (s.stackSp - 40).toNat + d.toNat := fun d hd => by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hA8 := hAdd 8 (by omega)
    have hA16 := hAdd 16 (by omega)
    have hA24 := hAdd 24 (by omega)
    have hA32 := hAdd 32 (by omega)
    let s0 : SvmState := { s with stackSp := s.stackSp - 40 }
    have hWsFr : SymFrame (fun _ => False) s s0 := ⟨fun _ _ => rfl, hSub40 ▸ Nat.sub_le _ _, rfl⟩
    have hFr4 : SymFrame (fun x => (((WSpan (s.stackSp - 40 + 8) 8 x ∨ WSpan (s.stackSp - 40 + 16) 8 x) ∨
        WSpan (s.stackSp - 40 + 24) 8 x) ∨ WSpan (s.stackSp - 40 + 32) 8 x))
        (s0.writeU64 (s.stackSp - 40) s.slot)
        (((((s0.writeU64 (s.stackSp - 40) s.slot).writeU64 (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
          (s.stackSp - 40 + 16) s.epoch).writeU64 (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
          (s.stackSp - 40 + 32) s.unixTimestamp) :=
      (((SymFrame.of_writeU64 ..).trans (SymFrame.of_writeU64 ..)).trans
        (SymFrame.of_writeU64 ..)).trans (SymFrame.of_writeU64 ..)
    have hRd0 : (s0.writeU64 (s.stackSp - 40) s.slot).readU64 (s.stackSp - 40) = s.slot :=
      SvmState.readU64_writeU64_same s0 _ _
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ hRd0
      have hB : ∀ off : UInt64, off.toNat < 8 →
          (((((s0.writeU64 (s.stackSp - 40) s.slot).writeU64 (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
            (s.stackSp - 40 + 16) s.epoch).writeU64 (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
            (s.stackSp - 40 + 32) s.unixTimestamp).mem ((s.stackSp - 40) + off) =
          (s0.writeU64 (s.stackSp - 40) s.slot).mem ((s.stackSp - 40) + off) := fun off hoff => by
        have hK : ((s.stackSp - 40) + off).toNat = (s.stackSp - 40).toNat + off.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        exact hFr4.mem ((s.stackSp - 40) + off) (fun hBad => by
          rcases hBad with hLt | hOr
          · have hSp : (s0.writeU64 (s.stackSp - 40) s.slot).stackSp = s.stackSp - 40 := rfl
            rw [hSp] at hLt
            omega
          · simp only [WSpan] at hOr
            rcases hOr with (((h1 | h2) | h3) | h4)
            all_goals omega)
      have hB0 : (((((s0.writeU64 (s.stackSp - 40) s.slot).writeU64 (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
            (s.stackSp - 40 + 16) s.epoch).writeU64 (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
            (s.stackSp - 40 + 32) s.unixTimestamp).mem (s.stackSp - 40) =
          (s0.writeU64 (s.stackSp - 40) s.slot).mem (s.stackSp - 40) := by
        simpa [UInt64.add_zero] using hB 0 (by decide)
      change (((((s0.writeU64 (s.stackSp - 40) s.slot).writeU64 (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
          (s.stackSp - 40 + 16) s.epoch).writeU64 (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64
          (s.stackSp - 40 + 32) s.unixTimestamp).readU64 (s.stackSp - 40) =
        (s0.writeU64 (s.stackSp - 40) s.slot).readU64 (s.stackSp - 40)
      unfold SvmState.readU64 SvmState.readU32
      simp only [UInt64.add_assoc, show (4 : UInt64) + 1 = 5 by decide, show (4 : UInt64) + 2 = 6 by decide,
        show (4 : UInt64) + 3 = 7 by decide, hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
        hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]
    · have f0 := (SymFrame.of_writeU64 s0 (s.stackSp - 40) s.slot).trans hFr4
      exact (hWsFr.trans f0).weaken fun x hx => by
        rcases hx with hF | hW
        · exact hF.elim
        · simp only [WSpan] at hW ⊢
          rcases hW with h0 | (((h1 | h2) | h3) | h4)
          all_goals omega
private theorem oracleCompute_ok {newP fK lastS oldP rawMax fCfg oiL oiS rL rS kL kS prem curS : UInt64}
    {fSign : UInt8} {out : UInt64 × UInt64 × UInt64}
    (hEv : (Impl.oracleCompute ((newP, fSign, fK), (lastS, oldP, rawMax, fCfg),
      (oiL, oiS, rL, rS), (kL, kS, prem)) curS).eval = .ok out) :
    lastS < curS ∧ 0 < newP ∧ newP ≤ MAX_PRICE ∧
    ((oiL = 0 ∧ oiS = 0 ∧ rL = 0 ∧ rS = 0) ∨
      let eff := if curS == lastS + 1 ∧ rawMax > 1 then rawMax >>> 1 else rawMax
      let diff := if newP ≥ oldP then newP - oldP else oldP - newP
      diff.toNat ≤ oldP.toNat * eff.toNat / BPS_DEN.toNat) := by
  unfold Impl.oracleCompute at hEv
  obtain ⟨_, hGt, hEv⟩ := scalar_bind_ok hEv
  obtain ⟨_, hRange, hEv⟩ := scalar_bind_ok hEv
  obtain ⟨_, _, hEv⟩ := scalar_bind_ok hEv
  obtain ⟨_, hClamp, _⟩ := scalar_bind_ok hEv
  have hGt' : lastS < curS := of_decide_eq_true (scalar_req_ok hGt)
  have hRange' := (Bool.and_eq_true _ _).mp (scalar_req_ok hRange)
  refine ⟨hGt', of_decide_eq_true hRange'.1, of_decide_eq_true hRange'.2, ?_⟩
  rcases cond_eval_ok hClamp with ⟨hE, _⟩ | ⟨_, hNE⟩
  · left
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    exact ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩
  · right
    obtain ⟨maxA, hMd, hNE⟩ := scalar_bind_ok hNE
    obtain ⟨_, hDiff, _⟩ := scalar_bind_ok hNE
    obtain ⟨_, hLt, hMaxEq⟩ := scalar_mulDiv_ok hMd
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (scalar_req_ok hDiff))
    rw [hMaxEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hLe
    simpa [Bool.and_eq_true, beq_iff_eq] using hLe
private theorem handleUpdateOracle_eq (input : Ptr) :
    handleUpdateOracle input = (do
      let (mkt, oracleAuth, ix, pid) ← LeanSVM.Verify.unpack2 input PErr.aliasedAccounts
      Impl.updateOracleHandler.run Kernels.getClockSlot
          (LeanSVM.Verify.Query.Cursor.fixed (slot2 mkt oracleAuth) ix pid)) := rfl
theorem core_op4_oracle_auth_and_clamp (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') : ∃ mkt oracleAuth ix progId,
    Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
    s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧ (Market.read s (dataPtr mkt)).oracleAuth =
    readPubkey s (keyPtr oracleAuth) ∧ (SpanValid (dataPtr mkt) Market.size →
        let mData := dataPtr mkt
        let pre := Market.read s mData
        let post := Market.read s' mData
        ∃ newPrice eff, post.lastOracleSlot = s.slot ∧ pre.lastOracleSlot < s.slot ∧ post.markPrice = newPrice ∧
          0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧ eff ≤ pre.maxMoveBps ∧
          eff = (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1
                 then pre.maxMoveBps >>> 1 else pre.maxMoveBps) ∧
          ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) ∨
            (let diff := if newPrice ≥ pre.markPrice then newPrice - pre.markPrice
                         else pre.markPrice - newPrice
             diff.toNat ≤ (pre.markPrice.toNat * eff.toNat) / BPS_DEN.toNat)) ∧
          post.realizedPool = pre.realizedPool ∧ post.insurance = pre.insurance ∧ post.totalPosPnl = pre.totalPosPnl ∧
          post.buffer = pre.buffer ∧ post.rewardAccrued = pre.rewardAccrued ∧ post.insFronted = pre.insFronted ∧
          post.oracleAuth = pre.oracleAuth ∧ post.dex = pre.dex ∧ post.insuranceAuth = pre.insuranceAuth ∧
          post.bufferAuth = pre.bufferAuth ∧ post.rewardRecipient = pre.rewardRecipient) := by
  rw [handleUpdateOracle_eq] at h
  rcases bind_pureM_ok (PeelFrameAuto.instUnpack2 input PErr.aliasedAccounts).pureM h with
    ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, hRun⟩
  have hUnL : Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s := by
    simp [Lifecycle.UpdateOracleAccs.unpack, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hUn]
  unfold VerifiedHandlerEv.run at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨r, s0, hGRd, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold VerifiedHandlerEv.toUpdateEv VerifiedHandler.guardedRead at hGRd
  dsimp only at hGRd
  obtain ⟨_, s0a, hSp, hGRd⟩ := (bind_ok_iff ..).mp hGRd
  obtain ⟨_, s0b, hDist, hRd⟩ := (bind_ok_iff ..).mp hGRd
  have hS0a : s0a = s ∧ s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 := by
    simp only [Impl.updateOracleHandler, VerifiedHandler.checkSpecs, Impl.marketSpec, Impl.signerSpec,
      Query.pure] at hSp
    obtain ⟨_, sM, hM, hSp⟩ := (bind_ok_iff ..).mp hSp
    obtain ⟨_, sS, hS, hEnd⟩ := (bind_ok_iff ..).mp hSp
    have hSM : sM = s := by
      unfold AccountSpec.check at hM
      simp only [show Market.size > 0 by decide, ↓reduceIte, Bool.false_eq_true, Bind.bind, Query.bind,
        Query.requireLamports, Query.lamports, AccountView.lamports,
        Query.check, Query.writable, Query.same, Query.Key.ptr, Query.size, Query.tag, Query.pure,
        Pure.pure, AccountView.isWritable, AccountView.dataLen, rawLoadU8, rawLoadU64, loadU32,
        rawLoadU32, SolanaM.bind, SolanaM.pure] at hM
      obtain ⟨_, hM⟩ := SvmPeel.bind_require_ok hM
      cases hO : pubkeyEq (slot2 mkt oracleAuth 0).ownerPtr progId s with
      | err _ _ => simp [hO] at hM
      | ok bO s3a =>
        rw [hO] at hM
        obtain ⟨_, hS3a⟩ := (pubkeyEq_ok_iff ..).mp hO
        rw [hS3a] at hM
        dsimp only at hM
        cases hReqO : SolanaM.require bO Err.illegalOwner s with
        | err _ _ => simp [hReqO] at hM
        | ok _ s3 =>
          rw [hReqO] at hM
          obtain ⟨_, hS3⟩ := InitDexDslSpec.scalar_req_last_ok hReqO
          rw [hS3] at hM
          obtain ⟨_, hM⟩ := SvmPeel.bind_require_ok hM
          obtain ⟨_, hM⟩ := SvmPeel.bind_require_ok hM
          obtain ⟨_, hM⟩ := SvmPeel.bind_require_ok hM
          exact (SvmStep.ok.inj hM).2.symm
    rw [hSM] at hS
    have hSS : sS = s ∧ s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 := by
      unfold AccountSpec.check at hS
      simp only [show ¬((0 : UInt64) > 0) by decide, ↓reduceIte, Bool.false_eq_true, Bind.bind, Query.bind,
        Query.check, Query.signer, Query.pure, Pure.pure, AccountView.isSigner, rawLoadU8,
        SolanaM.bind, SolanaM.pure, slot2] at hS
      obtain ⟨hSig, hS⟩ := SvmPeel.bind_require_ok hS
      exact ⟨(SvmStep.ok.inj hS).2.symm, by simpa [bne_iff_ne] using hSig⟩
    rw [hSS.1] at hEnd
    exact ⟨(SvmStep.ok.inj hEnd).2.symm, hSS.2⟩
  rw [hS0a.1] at hDist
  have hS0b : s0b = s := by
    simp only [Impl.updateOracleHandler, VerifiedHandler.checkDistinct, Query.pure] at hDist
    exact (SvmStep.ok.inj hDist).2.symm
  rw [hS0b] at hRd
  dsimp only [Impl.updateOracleHandler, Query.check, Query.size, Query.byte, Query.same, Query.arg, Query.word,
    Query.pure, Bind.bind, Query.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    AccountView.dataLen, AccountView.dataPtr, AccountView.keyPtr, slot2, Key.ptr,
    loadU64, rawLoadU64, loadU8, rawLoadU8] at hRd
  simp only [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  cases hAuth : pubkeyEq (mkt + ABI.accDataOffset + Market.oracleAuthOff) (oracleAuth + ABI.accKeyOffset) s with
  | err _ _ => simp [hAuth] at hRd
  | ok bA sA =>
    rw [hAuth] at hRd
    obtain ⟨hBA, hSA⟩ := (pubkeyEq_ok_iff ..).mp hAuth
    rw [hSA] at hRd
    obtain ⟨hAuthOk, hRd⟩ := SvmPeel.bind_require_ok hRd
    have hAuthEq : (Market.read s (dataPtr mkt)).oracleAuth = readPubkey s (keyPtr oracleAuth) := by
      rw [hBA] at hAuthOk
      simpa [Market.read, AccountView.dataPtr, AccountView.keyPtr] using of_decide_eq_true hAuthOk
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hRd
    refine ⟨mkt, oracleAuth, ix, progId, hUnL, hS0a.2, hAuthEq, fun hv => ?_⟩
    obtain ⟨curS, s1, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨⟨kL', kS', prem'⟩, s2, hComp, hEmit⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨hCurS, hFr1⟩ := getClockSlot_ok s s1 curS hLo hHi hNe hClk
    subst hCurS
    dsimp only [VerifiedHandlerEv.toUpdateEv, Impl.updateOracleHandler, slot2] at hComp hEmit
    rw [Scalar.valid] at hComp
    cases hEv : (Impl.oracleCompute _ s.slot).eval with
    | error e =>
      rw [hEv] at hComp
      cases hComp
    | ok out =>
      rw [hEv] at hComp
      obtain ⟨hOutEq, hS2Eq⟩ := SvmStep.ok.inj hComp
      subst hOutEq
      subst hS2Eq
      rw [LeanSVM.Writes.valid] at hEmit
      simp only [show (0 : Fin 2).val = 0 from rfl] at hEmit
      change wordStores mkt.dataPtr _ (DeclEvent.emit DeclEvent.silent) s1 = .ok () s' at hEmit
      rw [InitDexDslSpec.wordStores_silent_eq] at hEmit
      obtain ⟨_, hS'Eq⟩ := SvmStep.ok.inj hEmit
      have hWs : s' = (((((s1.writeU64 (dataPtr mkt + Market.lastOracleSlotOff) s.slot).writeU64
          (dataPtr mkt + Market.markPriceOff) (s.readU64 (ix.ptr + 1))).writeU64
          (dataPtr mkt + Market.premiumEwmaOff) prem').writeU64
          (dataPtr mkt + Market.kShortOff) kS').writeU64
          (dataPtr mkt + Market.kLongOff) kL') := by
        rw [← hS'Eq]
        simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, HandlerContract.Contract.writeWords]
      have haHi : (s.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
        have h40 : (40 : UInt64).toNat = 40 := rfl
        have : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
          rw [UInt64.toNat_sub_of_le (a := s.stackSp) (b := 40) (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
        omega
      have g : MktPost (Market.read s (dataPtr mkt)) (Market.read s' (dataPtr mkt))
          (s.readU64 (ix.ptr + 1)) s.slot :=
        post_of_frame rfl rfl rfl rfl hWs hFr1 hv haHi hHi
      obtain ⟨hGt', hPos, hMax, hClamp⟩ := oracleCompute_ok hEv
      refine ⟨s.readU64 (ix.ptr + 1), _, g.2.1, hGt', g.1, hPos, hMax, ?_, rfl, hClamp, g.2.2⟩
      split
      · exact UInt64.le_iff_toNat_le.mpr ((UInt64ArithAuto.toNat_shiftRight ..).symm ▸ Nat.div_le_self ..)
      · exact UInt64.le_refl _
theorem oracleAdapter_crank_respects_pin_and_auth (input : Ptr) (s s' : SvmState)
    (h : handleCrank input s = .ok () s') :
    ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok mkt s ∧ nextCursor mkt s =
    .ok feed s ∧ nextCursor feed s = .ok orac s ∧ nextCursor orac s = .ok perc s ∧ aData = dataPtr adp ∧
    readPubkey s (keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧ readPubkey s (keyPtr mkt) =
    readPubkey s (aData + AdpOff.market) ∧ getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧ feedType =
    s1.readU8 (aData + AdpOff.feedType) ∧ flags = s1.readU8 (aData + AdpOff.flags) ∧ (feedType = FEED_PYTH_V2 →
    (flags &&& FLAG_PIN_FID) ≠ 0 → readPubkey s1 (dataPtr feed + PythOff.feedId) =
    readPubkey s1 (aData + AdpOff.feedId)) := by
  rw [handleCrank_eq_stages] at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  unfold crankBody at h
  flatten_guards at h
  svm_symexec h
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, h⟩ := step_bind h
  svm_symexec h
  obtain ⟨pr, _, hP, _⟩ := step_bind h
  refine ⟨n, adp, ix, progId, mkt, feed, oracAuthPda, percProg, dataPtr adp, curSlot, curTs, s1, _, _,
    hParse, hcursor, hcursor_1, hcursor_2, hcursor_3, rfl, by assumption, by assumption, hClk, rfl, rfl,
    fun hty hnz => ?_⟩
  rw [hty, (bne_iff_ne).mpr hnz] at hP
  unfold parseOracleFeed at hP
  svm_symexec +split hP
  all_goals first | assumption | exact absurd hc (by decide)
private theorem or_pin_stable (f o : UInt8) (ho : (o &&& FLAG_PIN_FID) = 0) :
    ((f ||| o) &&& FLAG_PIN_FID) = (f &&& FLAG_PIN_FID) := by
  apply UInt8.toBitVec_inj.mp
  have hb := by simpa [UInt8.toBitVec_and] using congrArg UInt8.toBitVec ho
  simp [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.and_or_distrib_right, hb]
private abbrev Out (aData pK mK : Ptr) (ft fl : UInt8) (s s' : SvmState) : Prop :=
  s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = ft ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s pK ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s mK ∧ (s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID) ∧
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId)
private theorem Out.pre {aData pK mK : Ptr} {ft fl fl' : UInt8} {s s1 s' : SvmState} (o : Out aData pK mK ft fl' s1 s')
    (hp : readPubkey s1 pK = readPubkey s pK) (hm : readPubkey s1 mK = readPubkey s mK)
    (hf : readPubkey s1 (aData + AdpOff.feedId) = readPubkey s (aData + AdpOff.feedId))
    (hfl : (fl' &&& FLAG_PIN_FID) = (fl &&& FLAG_PIN_FID)) : Out aData pK mK ft fl s s' :=
  ⟨o.1, o.2.1, o.2.2.1.trans hp, o.2.2.2.1.trans hm, o.2.2.2.2.1.trans hfl, o.2.2.2.2.2.trans hf⟩
private theorem commit_ok {fl pdaBump feedType qFeedType : UInt8} {aData : Ptr} {percProg mkt feed : AccountView}
  {maxFeedAge maxConfBps fundBpsStep : UInt64} {s s' : SvmState} (hv : SpanValid aData AdpOff.hybridSize)
  (hDP : spansDisjoint aData AdpOff.hybridSize (keyPtr percProg) 32)
  (hDM : spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32)
  (hNP : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64) (hNM : (keyPtr mkt).toNat + 32 ≤ 2 ^ 64)
    (h : (do
      storeU32 aData AdpOff.magic MAGIC_ADAPTER
      storeU8  aData AdpOff.pdaBump pdaBump
      storeU8  aData AdpOff.feedType feedType
      storeU8  aData AdpOff.quoteFeedType qFeedType
      storeU8  aData AdpOff.flags fl
      pubkeyCopy (aData + AdpOff.percProg)    (keyPtr percProg)
      pubkeyCopy (aData + AdpOff.market)      (keyPtr mkt)
      pubkeyCopy (aData + AdpOff.feedAccount) (keyPtr feed)
      pubkeyCopy (aData + AdpOff.feedOwner)   (ownerPtr feed)
      storeU64 aData AdpOff.maxFeedAge        maxFeedAge
      storeU64 aData AdpOff.maxConfBps        maxConfBps
      storeU64 aData AdpOff.fundingBpsPerStep fundBpsStep) s = .ok () s') :
    Out aData (keyPtr percProg) (keyPtr mkt) feedType fl s s' := by
  svm_symexec h
  refine ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, by svm_frame_close⟩
  rw [show s'.readU8 (aData + AdpOff.flags) = fl by svm_frame_close]
private theorem pin_after_zero {k : Unit → UInt8 → SolanaM Unit} {d prog market src n : Ptr}
    {ty : UInt8} {s t : SvmState} {c : Prop} [Decidable c]
    (hv : SpanValid d AdpOff.hybridSize) (dp : spansDisjoint d AdpOff.hybridSize prog 32)
    (dm : spansDisjoint d AdpOff.hybridSize market 32) (df : spansDisjoint d AdpOff.hybridSize src 32)
    (np : prog.toNat + 32 ≤ 2 ^ 64) (nm : market.toNat + 32 ≤ 2 ^ 64) (nf : src.toNat + 32 ≤ 2 ^ 64)
    (words : n.toNat * 8 ≤ AdpOff.hybridSize.toNat)
    (quoted : ∀ {fl u}, k () fl u = .ok () t → Out d prog market ty fl u t)
    (h : (CPI.zeroWords d 0 n >>= fun _ => if c then
      pubkeyCopy (d + AdpOff.feedId) src >>= fun u => k u (0 ||| FLAG_PIN_FID) else k () 0) s = .ok () t) :
    t.readU32 (d + AdpOff.magic) = MAGIC_ADAPTER ∧ t.readU8 (d + AdpOff.feedType) = ty ∧
    readPubkey t (d + AdpOff.percProg) = readPubkey s prog ∧ readPubkey t (d + AdpOff.market) = readPubkey s market ∧
    ((t.readU8 (d + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 → readPubkey t (d + AdpOff.feedId) = readPubkey s src) := by
  svm_symexec +split h
  all_goals
    obtain ⟨magic, kind, progKey, marketKey, flags, feedId⟩ := quoted h
    refine ⟨magic, kind, progKey.trans (by svm_frame_close), marketKey.trans (by svm_frame_close), fun pin => ?_⟩
    first | exact feedId.trans (by svm_frame_close) | exact absurd (flags ▸ pin) (by decide)
private theorem adapterWords_le (len : UInt64) (h : validAdapterSize len = true) :
    (len >>> 3).toNat * 8 ≤ AdpOff.hybridSize.toNat := by
  simp only [validAdapterSize, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide
theorem oracleAdapter_init_pins_feed_and_market (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok admin s ∧ nextCursor admin s =
    .ok perc s ∧ nextCursor perc s = .ok mkt s ∧ aData = dataPtr adp ∧ feedType = s.readU8 (ix.ptr + 2) ∧
    (SpanValid aData AdpOff.hybridSize → spansDisjoint aData AdpOff.hybridSize (keyPtr perc) 32 →
    spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32 → spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
    (keyPtr perc).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (keyPtr perc) ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s (keyPtr mkt) ∧ ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  rw [handleInitAdapter_eq_stages] at h
  obtain ⟨⟨n, adp, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  unfold initBody at h
  flatten_guards at h
  svm_symexec h
  refine ⟨n, adp, ix, progId, admin, percProg, mkt, _, _, hp, hcursor, hcursor_1, hcursor_2,
    rfl, rfl, fun hv dp dm df np nm nf => ?_⟩
  extract_lets data idle stamp ewma quote pinned at h
  let good (k : Unit → UInt8 → SolanaM Unit) := ∀ {fl u}, k () fl u = .ok () s' →
    Out adp.dataPtr (keyPtr percProg) (keyPtr mkt) (s.readU8 (ix.ptr + 2)) fl u s'
  have extend : (good stamp → good ewma) ∧ (good ewma → good quote) := by
    constructor <;> intro previous fl u run
    case' left =>
      dsimp only [ewma, data] at run
    case' right =>
      dsimp only [quote, data] at run
    all_goals
      svm_symexec +split run
      all_goals
        apply (previous run).pre (s := u) (by svm_frame_close) (by svm_frame_close) (by svm_frame_close)
        first | rfl | exact or_pin_stable _ _ (by decide)
              | exact (or_pin_stable _ _ (by decide)).trans (or_pin_stable _ _ (by decide))
  have quoted : good quote := extend.2 (extend.1 (fun {_ _} run => commit_ok hv dp dm np nm run))
  split at h
  all_goals try svm_peel_ext_all h
  all_goals exact pin_after_zero (c := ix.len ≥ 60) hv dp dm df np nm nf (adapterWords_le _ ‹_›) quoted h
theorem oracleAdapter_init_pythV2_rejects_zero_feedId (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s = .ok () s') :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseIxOnly input s =
    .ok (n, adp, ix, progId) s ∧ (ix.len ≥ 60 → s.readU8 (ix.ptr + 2) = FEED_PYTH_V2 → (s.readU64 (ix.ptr + 28) |||
    s.readU64 (ix.ptr + 36) ||| s.readU64 (ix.ptr + 44) ||| s.readU64 (ix.ptr + 52)) ≠ 0) := by
  rw [handleInitAdapter_eq_stages] at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  unfold initBody at h
  flatten_guards at h
  svm_symexec h
  refine ⟨n, adp, ix, progId, hParse, fun hLen hPyth => ?_⟩
  rw [ite_eq_left (by simp [hLen, hPyth])] at h
  svm_peel_ext_all h
  assumption
theorem oracleAdapter_init_maxFeedAge_capped (input : Ptr) (s s' : SvmState)
    (h : handleInitAdapter input s =
    .ok () s') : ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr), Input.parseIxOnly input s =
    .ok (n, adp, ix, progId) s ∧ 1 ≤ s.readU64 (ix.ptr + 4) ∧ s.readU64 (ix.ptr + 4) ≤ MAX_ORACLE_STALENESS := by
  rw [handleInitAdapter_eq_stages] at h
  obtain ⟨⟨n, adp, ix, progId⟩, hParse, h⟩ := step_parseIxOnly h
  unfold initBody at h
  flatten_guards at h
  svm_symexec h
  exact ⟨n, adp, ix, progId, hParse, (show (_ ∧ _) ∧ _ from ‹_›).1.1⟩
end Percolator.Verify.TypedOracleAdapterSpecs
