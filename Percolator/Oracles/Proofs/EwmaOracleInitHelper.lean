import Percolator.Oracles.Proofs.EwmaOracleInitPda

/-!
# Percolator.Oracles.Proofs.EwmaOracleInit

Kernel-pure proofs of `EwmaOracle` Promises 1 and 2 directly over REAL
`Percolator.EwmaOracle.dispatch` (Op 0 `handleInitEwmaOracle`, non-CPI):
- `ewmaInitAuthAndBudget_proved`: `cfg` signer/writable/owner/freshness,
  executable `percProg ≠ pid`, non-signer `ewoPda`, active market with
  `oracleAuth = ewoPda`, age/band/mode/horizon caps, EV<=0 fee budget
  (`evBudgetOkU64`), committed config fields, and exact non-`cfg` frame.
- `ewmaInitRejectsBadAuthOrBudget_proved`: rejects with zero account change
  on unsigned `cfg`, already-init `magic ≠ 0`, `maxFeedAge > 9000`, bad mode,
  or failing `evBudgetOkU64`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-! ### `WritesInSpan` & `ReachFin` for `handleInitEwmaOracle` -/

private def EwoWritesInSpan (base : Ptr) (len : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok a u →
    u.stackSp = s.stackSp ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x

private theorem EwoWritesInSpan.pure {base : Ptr} {len : Nat} {α : Type} (a : α) :
    EwoWritesInSpan base len (Pure.pure a : SolanaM α) := by
  intro _ _ _ _ h
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem EwoWritesInSpan.bind {base : Ptr} {len : Nat} {α β : Type}
    {m : SolanaM α} {k : α → SolanaM β}
    (hm : EwoWritesInSpan base len m) (hk : ∀ a, EwoWritesInSpan base len (k a)) :
    EwoWritesInSpan base len (m >>= k) := by
  intro s b u hSp h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨hSp1, hFr1⟩ := hm s a s1 hSp h1
  obtain ⟨hSp2, hFr2⟩ := hk a s1 b u (hSp1 ▸ hSp) h2
  exact ⟨hSp2.trans hSp1, fun x hAcc hx => (hFr2 x hAcc hx).trans (hFr1 x hAcc hx)⟩

private theorem EwoWritesInSpan.ite {base : Ptr} {len : Nat} {α : Type}
    {p : Prop} [Decidable p] {t f : SolanaM α}
    (ht : EwoWritesInSpan base len t) (hf : EwoWritesInSpan base len f) :
    EwoWritesInSpan base len (if p then t else f) := by
  split
  · exact ht
  · exact hf

private theorem EwoWritesInSpan.loadU64 {base : Ptr} {len : Nat} (p o : Ptr) :
    EwoWritesInSpan base len (loadU64 p o) := by
  intro _ _ _ _ h
  cases h
  exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem ewo_wspan_to_inSpanNat {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off w : Nat} {x : UInt64}
    (hFit : off + w ≤ len) (hW : WSpan (base + UInt64.ofNat off) w x) :
    inSpanNat base len x := by
  unfold WSpan at hW
  unfold inSpanNat
  have hOff : (base + UInt64.ofNat off).toNat = base.toNat + off := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
  rw [hOff] at hW
  omega

private theorem EwoWritesInSpan.storeU8 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt8) (hFit : off.toNat + 1 ≤ len) :
    EwoWritesInSpan base len (storeU8 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU16 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt16) (hFit : off.toNat + 2 ≤ len) :
    EwoWritesInSpan base len (storeU16 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU32 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt32) (hFit : off.toNat + 4 ≤ len) :
    EwoWritesInSpan base len (storeU32 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.storeU64 {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (v : UInt64) (hFit : off.toNat + 8 ≤ len) :
    EwoWritesInSpan base len (storeU64 base off v) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.pubkeyCopy {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {off : UInt64} (src : Ptr) (hFit : off.toNat + 32 ≤ len) :
    EwoWritesInSpan base len (LeanSVM.pubkeyCopy (base + off) src) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW hFit (by simpa using hW))

private theorem EwoWritesInSpan.zeroWords {base : Ptr} {len : Nat}
    (hNW : base.toNat + len ≤ 2 ^ 64) {words : UInt64} (hFit : words.toNat * 8 ≤ len) :
    EwoWritesInSpan base len (CPI.zeroWords base 0 words) := by
  intro s _ u hSp h
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  rcases hW with hLt | hW
  · omega
  · exact hx (ewo_wspan_to_inSpanNat hNW (off := 0) (w := words.toNat * 8) (by omega)
      (by simpa [UInt64.add_zero] using hW))

private def EwoReachFin (base : Ptr) (len : Nat) (fin : UInt8 → SolanaM Unit)
    (m : SolanaM Unit) : Prop :=
  ∀ s s', s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok () s' →
    ∃ fl u, u.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat base len x → u.mem x = s.mem x) ∧
      fin fl u = .ok () s'

private theorem EwoReachFin.fin {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} (fl : UInt8) :
    EwoReachFin base len fin (fin fl) :=
  fun s _ hSp h => ⟨fl, s, hSp, fun _ _ _ => rfl, h⟩

private theorem EwoReachFin.bind {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit} {α : Type}
    {m : SolanaM α} {k : α → SolanaM Unit}
    (hm : EwoWritesInSpan base len m) (hk : ∀ a, EwoReachFin base len fin (k a)) :
    EwoReachFin base len fin (m >>= k) := by
  intro s s' hSp h
  obtain ⟨a, u, h1, h2⟩ := step_bind h
  obtain ⟨hSpU, hFr1⟩ := hm s a u hSp h1
  obtain ⟨fl, v, hSpV, hFr2, hFin⟩ := hk a u s' (hSpU ▸ hSp) h2
  exact ⟨fl, v, hSpV, fun x hAcc hx => (hFr2 x hAcc hx).trans (hFr1 x hAcc hx), hFin⟩

private theorem EwoReachFin.ite {base : Ptr} {len : Nat} {fin : UInt8 → SolanaM Unit}
    {p : Prop} [Decidable p] {t f : SolanaM Unit}
    (ht : EwoReachFin base len fin t) (hf : EwoReachFin base len fin f) :
    EwoReachFin base len fin (if p then t else f) := by
  split
  · exact ht
  · exact hf

private theorem readU16_eq_of_inSpanNat {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (hEq : ∀ x : UInt64, inSpanNat p 2 x → s1.mem x = s2.mem x) :
    s1.readU16 p = s2.readU16 p := by
  have h0 : s1.mem p = s2.mem p := hEq p (by
    unfold inSpanNat
    omega)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := hEq (p + 1) (by
    unfold inSpanNat
    have hp1 : (p + 1).toNat = p.toNat + 1 := by
      have hOne : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, hOne, Nat.mod_eq_of_lt (by omega)]
    omega)
  unfold SvmState.readU16
  rw [h0, h1]

/-! ### Op 0 Tail Writes & Readback (Modular Chunks) -/

private theorem ewo_finA1_reads {d : Ptr} {pdaBump feedKind settleFeedKind fl mode : UInt8}
    {ahBandBps : UInt16} {u v0 : SvmState}
    (hValidD : SpanValid d EwoOff.size)
    (hFinA1 : (do
      storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
      storeU8  d EwoOff.state            STATE_LIVE
      storeU8  d EwoOff.pdaBump          pdaBump
      storeU8  d EwoOff.feedKind         feedKind
      storeU8  d EwoOff.settleFeedKind   settleFeedKind
      storeU8  d EwoOff.flags            fl
      storeU8  d EwoOff.mode             mode
      storeU16 d EwoOff.ahBandBps        ahBandBps) u = .ok () v0) :
    v0.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
    v0.readU8 (d + EwoOff.state) = STATE_LIVE ∧
    v0.readU8 (d + EwoOff.pdaBump) = pdaBump ∧
    v0.readU8 (d + EwoOff.mode) = mode ∧
    v0.readU8 (d + EwoOff.feedKind) = feedKind ∧
    v0.readU8 (d + EwoOff.settleFeedKind) = settleFeedKind ∧
    v0.readU8 (d + EwoOff.flags) = fl ∧
    v0.readU16 (d + EwoOff.ahBandBps) = ahBandBps := by
  svm_symexec hFinA1
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

private theorem ewo_pubkeyCopy_step {d off : Ptr} {src : Ptr} {s u : SvmState}
    (hSp : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAccD : ACC_MEM_LO.toNat ≤ d.toNat)
    (hNW : d.toNat + EwoOff.size.toNat < 2 ^ 64)
    (hFit : off.toNat + 32 ≤ EwoOff.size.toNat)
    (hSrcAcc : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 32 < 2 ^ 64)
    (hDisj : spansDisjoint d EwoOff.size src 32)
    (h : LeanSVM.pubkeyCopy (d + off) src s = .ok () u) :
    u.stackSp = s.stackSp ∧
    readPubkey u (d + off) = readPubkey s src ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (d + off) 32 x → u.mem x = s.mem x := by
  have hDOff : (d + off).toNat = d.toNat + off.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hDisjOff : spansDisjoint (d + off) 32 src 32 := by
    unfold spansDisjoint at hDisj ⊢
    rw [hDOff]
    rcases hDisj with h1 | h2
    · left
      omega
    · right
      omega
  have hOffNW : (d + off).toNat + 32 ≤ 2 ^ 64 := by omega
  have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hVOff : SpanValid (d + off) 32 := ⟨by omega, by omega⟩
  have hVSrc : SpanValid src 32 := ⟨by omega, by omega⟩
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
      have := hstack.1
      have := hstack.2
      omega), by svm_frame_close, fun x hAcc hx => hframe.1 x fun hW => ?_⟩
  · rcases hW with h1 | hW
    · omega
    · exact hx (by
        unfold WSpan at hW
        unfold inSpanNat
        have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
        omega)

private theorem ewo_finA2_reads {d : Ptr} {percProg mkt liveFeed settleFeed : AccountView}
    {v0 v : SvmState}
    (hSp : v0.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAccD : ACC_MEM_LO.toNat ≤ d.toNat)
    (hValidD : SpanValid d EwoOff.size)
    (hDP : spansDisjoint d EwoOff.size (keyPtr percProg) 32)
    (hDM : spansDisjoint d EwoOff.size (keyPtr mkt) 32)
    (hDL : spansDisjoint d EwoOff.size (keyPtr liveFeed) 32)
    (hDLO : spansDisjoint d EwoOff.size (ownerPtr liveFeed) 32)
    (hDS : spansDisjoint d EwoOff.size (keyPtr settleFeed) 32)
    (hDSO : spansDisjoint d EwoOff.size (ownerPtr settleFeed) 32)
    (hKP : ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat ∧ (keyPtr percProg).toNat + 32 < 2 ^ 64)
    (hKM : ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat ∧ (keyPtr mkt).toNat + 32 < 2 ^ 64)
    (hKL : ACC_MEM_LO.toNat ≤ (keyPtr liveFeed).toNat ∧ (keyPtr liveFeed).toNat + 32 < 2 ^ 64)
    (hKLO : ACC_MEM_LO.toNat ≤ (ownerPtr liveFeed).toNat ∧ (ownerPtr liveFeed).toNat + 32 < 2 ^ 64)
    (hKS : ACC_MEM_LO.toNat ≤ (keyPtr settleFeed).toNat ∧ (keyPtr settleFeed).toNat + 32 < 2 ^ 64)
    (hKSO : ACC_MEM_LO.toNat ≤ (ownerPtr settleFeed).toNat ∧ (ownerPtr settleFeed).toNat + 32 < 2 ^ 64)
    (hFinA2 : (do
      pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
      pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
      pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
      pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
      pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
      pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)) v0 = .ok () v) :
    readPubkey v (d + EwoOff.percProg) = readPubkey v0 (keyPtr percProg) ∧
    readPubkey v (d + EwoOff.market) = readPubkey v0 (keyPtr mkt) ∧
    readPubkey v (d + EwoOff.liveFeed) = readPubkey v0 (keyPtr liveFeed) ∧
    readPubkey v (d + EwoOff.liveFeedOwner) = readPubkey v0 (ownerPtr liveFeed) ∧
    readPubkey v (d + EwoOff.settleFeed) = readPubkey v0 (keyPtr settleFeed) ∧
    readPubkey v (d + EwoOff.settleFeedOwner) = readPubkey v0 (ownerPtr settleFeed) ∧
    readPubkey v (d + EwoOff.liveFeedId) = readPubkey v0 (d + EwoOff.liveFeedId) ∧
    readPubkey v (d + EwoOff.settleFeedId) = readPubkey v0 (d + EwoOff.settleFeedId) := by
  have hNW : d.toNat + EwoOff.size.toNat < 2 ^ 64 := hValidD.2
  have h376 : EwoOff.size.toNat = 376 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨_, s1, h1, hFinA2⟩ := step_bind hFinA2
  obtain ⟨_, s2, h2, hFinA2⟩ := step_bind hFinA2
  obtain ⟨_, s3, h3, hFinA2⟩ := step_bind hFinA2
  obtain ⟨_, s4, h4, hFinA2⟩ := step_bind hFinA2
  obtain ⟨_, s5, h5, h6⟩ := step_bind hFinA2
  obtain ⟨hSp1, hR1, hF1⟩ := ewo_pubkeyCopy_step hSp hAccD hNW (by decide) hKP hDP h1
  obtain ⟨hSp2, hR2, hF2⟩ := ewo_pubkeyCopy_step (hSp1 ▸ hSp) hAccD hNW (by decide) hKM hDM h2
  obtain ⟨hSp3, hR3, hF3⟩ := ewo_pubkeyCopy_step (hSp2 ▸ hSp1 ▸ hSp) hAccD hNW (by decide) hKL hDL h3
  obtain ⟨hSp4, hR4, hF4⟩ := ewo_pubkeyCopy_step (hSp3 ▸ hSp2 ▸ hSp1 ▸ hSp) hAccD hNW (by decide) hKLO hDLO h4
  obtain ⟨hSp5, hR5, hF5⟩ := ewo_pubkeyCopy_step (hSp4 ▸ hSp3 ▸ hSp2 ▸ hSp1 ▸ hSp) hAccD hNW (by decide) hKS hDS h5
  obtain ⟨_, hR6, hF6⟩ := ewo_pubkeyCopy_step (hSp5 ▸ hSp4 ▸ hSp3 ▸ hSp2 ▸ hSp1 ▸ hSp)
    hAccD hNW (by decide) hKSO hDSO h6
  have hPkDisj : ∀ {sa sb : SvmState} {off1 off2 : UInt64},
      off1.toNat + 32 ≤ 376 → off2.toNat + 32 ≤ 376 →
      (off1.toNat + 32 ≤ off2.toNat ∨ off2.toNat + 32 ≤ off1.toNat) →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (d + off2) 32 x → sb.mem x = sa.mem x) →
      readPubkey sb (d + off1) = readPubkey sa (d + off1) := by
    intro sa sb off1 off2 ho1 ho2 hSep hFr
    have hO1 : (d + off1).toNat = d.toNat + off1.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hO2 : (d + off2).toNat = d.toNat + off2.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact readPubkey_eq_of_inSpanNat (by omega) fun x hx =>
      hFr x (by unfold inSpanNat at hx
                omega) fun hi => by
        unfold inSpanNat at hx hi
        omega
  have hSrcPres : ∀ {sa sb : SvmState} {src : Ptr} {off2 : UInt64},
      off2.toNat + 32 ≤ 376 →
      (ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 32 < 2 ^ 64) →
      spansDisjoint d EwoOff.size src 32 →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (d + off2) 32 x → sb.mem x = sa.mem x) →
      readPubkey sb src = readPubkey sa src := by
    intro sa sb src off2 ho2 hSA hDj hFr
    have hO2 : (d + off2).toNat = d.toNat + off2.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact readPubkey_eq_of_inSpanNat (Nat.le_of_lt hSA.2) fun x hx =>
      hFr x (by unfold inSpanNat at hx
                omega) fun hi => by
        unfold spansDisjoint at hDj
        unfold inSpanNat at hx hi
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF4).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF3).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF2).trans hR1))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF4).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF3).trans
      (hR2.trans (hSrcPres (by decide) hKM hDM hF1)))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF4).trans
      (hR3.trans ((hSrcPres (by decide) hKL hDL hF2).trans (hSrcPres (by decide) hKL hDL hF1)))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      (hR4.trans ((hSrcPres (by decide) hKLO hDLO hF3).trans
      ((hSrcPres (by decide) hKLO hDLO hF2).trans (hSrcPres (by decide) hKLO hDLO hF1)))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      (hR5.trans ((hSrcPres (by decide) hKS hDS hF4).trans
      ((hSrcPres (by decide) hKS hDS hF3).trans
      ((hSrcPres (by decide) hKS hDS hF2).trans (hSrcPres (by decide) hKS hDS hF1)))))
  · exact hR6.trans ((hSrcPres (by decide) hKSO hDSO hF5).trans
      ((hSrcPres (by decide) hKSO hDSO hF4).trans
      ((hSrcPres (by decide) hKSO hDSO hF3).trans
      ((hSrcPres (by decide) hKSO hDSO hF2).trans (hSrcPres (by decide) hKSO hDSO hF1)))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF4).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF3).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF2).trans
      (hPkDisj (by decide) (by decide) (by decide) hF1)))))
  · exact (hPkDisj (by decide) (by decide) (by decide) hF6).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF5).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF4).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF3).trans
      ((hPkDisj (by decide) (by decide) (by decide) hF2).trans
      (hPkDisj (by decide) (by decide) (by decide) hF1)))))

private theorem ewo_finB1a_reads {d maxFeedAge maxConfBps markHorizonSlots expirySlot : UInt64}
    {v w1 : SvmState} (hValidD : SpanValid d EwoOff.size)
    (hB1a : (do
      storeU64 d EwoOff.maxFeedAge       maxFeedAge
      storeU64 d EwoOff.maxConfBps       maxConfBps
      storeU64 d EwoOff.markHorizonSlots markHorizonSlots
      storeU64 d EwoOff.expirySlot       expirySlot) v = .ok () w1) :
    w1.readU64 (d + EwoOff.maxFeedAge) = maxFeedAge ∧
    w1.readU64 (d + EwoOff.maxConfBps) = maxConfBps ∧
    w1.readU64 (d + EwoOff.markHorizonSlots) = markHorizonSlots ∧
    w1.readU64 (d + EwoOff.expirySlot) = expirySlot := by
  svm_symexec hB1a
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

private theorem ewo_finB1b_reads {d minSettlePrice maxSettlePrice settleMaxAge settleMaxConfBps : UInt64}
    {w1 w : SvmState} (hValidD : SpanValid d EwoOff.size)
    (hB1b : (do
      storeU64 d EwoOff.minSettlePrice   minSettlePrice
      storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
      storeU64 d EwoOff.settleMaxAge     settleMaxAge
      storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps) w1 = .ok () w) :
    w.readU64 (d + EwoOff.minSettlePrice) = minSettlePrice ∧
    w.readU64 (d + EwoOff.maxSettlePrice) = maxSettlePrice ∧
    w.readU64 (d + EwoOff.settleMaxAge) = settleMaxAge ∧
    w.readU64 (d + EwoOff.settleMaxConfBps) = settleMaxConfBps := by
  svm_symexec hB1b
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

private theorem ewo_finB2_reads {d initMark curSlot decaySlots : UInt64} {w s' : SvmState}
    (hValidD : SpanValid d EwoOff.size)
    (hFinB2 : (do
      storeU64 d EwoOff.ewmaPrice        initMark
      storeU64 d EwoOff.settledPrice     0
      storeU64 d EwoOff.lastCrankSlot    curSlot
      storeU64 d EwoOff.decaySlots       decaySlots
      storeU64 d EwoOff.lastLivePrice    initMark) w = .ok () s') :
    s'.readU64 (d + EwoOff.settledPrice) = 0 ∧
    s'.readU64 (d + EwoOff.ewmaPrice) = initMark ∧
    s'.readU64 (d + EwoOff.lastLivePrice) = initMark ∧
    s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
    s'.readU64 (d + EwoOff.decaySlots) = decaySlots := by
  svm_symexec hFinB2
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close⟩

private theorem u64_or_eq_zero_iff (a b : UInt64) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hv : a.toBitVec ||| b.toBitVec = 0 := congrArg UInt64.toBitVec h
    have ha : a.toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hi : (a.toBitVec.getLsbD i || b.toBitVec.getLsbD i) = false := by
        simpa [BitVec.getLsbD_or, BitVec.getLsbD_zero] using congrArg (fun v => v.getLsbD i) hv
      simpa [BitVec.getLsbD_zero] using (Bool.or_eq_false_iff.mp hi).1
    have hb : b.toBitVec = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      have hi : (a.toBitVec.getLsbD i || b.toBitVec.getLsbD i) = false := by
        simpa [BitVec.getLsbD_or, BitVec.getLsbD_zero] using congrArg (fun v => v.getLsbD i) hv
      simpa [BitVec.getLsbD_zero] using (Bool.or_eq_false_iff.mp hi).2
    exact ⟨UInt64.toBitVec_inj.mp ha, UInt64.toBitVec_inj.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem readPubkey_or_ne_zero (s : SvmState) (p : Ptr) :
    ((s.readU64 p ||| s.readU64 (p + 8) ||| s.readU64 (p + 16) ||| s.readU64 (p + 24)) != 0) =
    (readPubkey s p != Pubkey.zero) := by
  by_cases hEq : readPubkey s p = Pubkey.zero
  · have h0 : s.readU64 p = 0 := congrArg Pubkey.w0 hEq
    have h1 : s.readU64 (p + 8) = 0 := congrArg Pubkey.w1 hEq
    have h2 : s.readU64 (p + 16) = 0 := congrArg Pubkey.w2 hEq
    have h3 : s.readU64 (p + 24) = 0 := congrArg Pubkey.w3 hEq
    simp [hEq, h0, h1, h2, h3]
  · have hNe : (s.readU64 p ||| s.readU64 (p + 8) ||| s.readU64 (p + 16) |||
        s.readU64 (p + 24)) ≠ 0 := by
      intro hZ
      have ⟨h012, h3⟩ := (u64_or_eq_zero_iff _ _).mp hZ
      have ⟨h01, h2⟩ := (u64_or_eq_zero_iff _ _).mp h012
      have ⟨h0, h1⟩ := (u64_or_eq_zero_iff _ _).mp h01
      apply hEq
      unfold readPubkey Pubkey.zero
      rw [h0, h1, h2, h3]
    rw [bne_iff_ne.mpr hNe, bne_iff_ne.mpr hEq]

private theorem readU64_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hZ : ∀ x : UInt64, inSpanNat p 8 x → s.mem x = 0) :
    s.readU64 p = 0 := by
  have hb : ∀ k : Nat, k < 8 → s.mem (p + UInt64.ofNat k) = 0 := by
    intro k hk
    apply hZ
    unfold inSpanNat
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 : s.mem p = 0 := by simpa [UInt64.add_zero] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = 0 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = 0 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = 0 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = 0 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = 0 := by
    rw [show p + 4 + 1 = p + 5 from by rw [UInt64.add_assoc]
                                       rfl]
    exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = 0 := by
    rw [show p + 4 + 2 = p + 6 from by rw [UInt64.add_assoc]
                                       rfl]
    exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = 0 := by
    rw [show p + 4 + 3 = p + 7 from by rw [UInt64.add_assoc]
                                       rfl]
    exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  decide

private theorem readPubkey_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hZ : ∀ x : UInt64, inSpanNat p 32 x → s.mem x = 0) :
    readPubkey s p = Pubkey.zero := by
  have hW : ∀ off : Nat, off + 8 ≤ 32 → s.readU64 (p + UInt64.ofNat off) = 0 := by
    intro off hOff
    have hPOff : (p + UInt64.ofNat off).toNat = p.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact readU64_zero_of_mem_zero (by omega) fun x hx => hZ x (by
      unfold inSpanNat at hx ⊢
      omega)
  unfold readPubkey Pubkey.zero
  have h0 : s.readU64 p = 0 := by simpa [UInt64.add_zero] using hW 0 (by decide)
  have h8 : s.readU64 (p + 8) = 0 := hW 8 (by decide)
  have h16 : s.readU64 (p + 16) = 0 := hW 16 (by decide)
  have h24 : s.readU64 (p + 24) = 0 := hW 24 (by decide)
  rw [h0, h8, h16, h24]

theorem initEwma_writes_and_post
    {d : Ptr} {pdaBump mode feedKind settleFeedKind : UInt8} {ahBandBps : UInt16}
    {percProg mkt liveFeed settleFeed : AccountView} {ix : LeanSVM.ByteSlice}
    {maxFeedAge maxConfBps markHorizonSlots expirySlot minSettlePrice maxSettlePrice
      settleMaxAge settleMaxConfBps initMark curSlot decaySlots : UInt64} {s s' : SvmState}
    (hSp : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAccD : ACC_MEM_LO.toNat ≤ d.toNat)
    (hValidD : SpanValid d EwoOff.size)
    (hDP : spansDisjoint d EwoOff.size (keyPtr percProg) 32)
    (hDM : spansDisjoint d EwoOff.size (keyPtr mkt) 32)
    (hDL : spansDisjoint d EwoOff.size (keyPtr liveFeed) 32)
    (hDLO : spansDisjoint d EwoOff.size (ownerPtr liveFeed) 32)
    (hDS : spansDisjoint d EwoOff.size (keyPtr settleFeed) 32)
    (hDSO : spansDisjoint d EwoOff.size (ownerPtr settleFeed) 32)
    (hKPAcc : ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat ∧ (keyPtr percProg).toNat + 32 < 2 ^ 64)
    (hKMAcc : ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat ∧ (keyPtr mkt).toNat + 32 < 2 ^ 64)
    (hKLAcc : ACC_MEM_LO.toNat ≤ (keyPtr liveFeed).toNat ∧ (keyPtr liveFeed).toNat + 32 < 2 ^ 64)
    (hKLOAcc : ACC_MEM_LO.toNat ≤ (ownerPtr liveFeed).toNat ∧ (ownerPtr liveFeed).toNat + 32 < 2 ^ 64)
    (hKSAcc : ACC_MEM_LO.toNat ≤ (keyPtr settleFeed).toNat ∧ (keyPtr settleFeed).toNat + 32 < 2 ^ 64)
    (hKSOAcc : ACC_MEM_LO.toNat ≤ (ownerPtr settleFeed).toNat ∧ (ownerPtr settleFeed).toNat + 32 < 2 ^ 64)
    (hIxLive : 104 ≤ ix.len.toNat →
      spansDisjoint d EwoOff.size (ix.ptr + 72) 32 ∧
      ACC_MEM_LO.toNat ≤ (ix.ptr + 72).toNat ∧ (ix.ptr + 72).toNat + 32 < 2 ^ 64)
    (hIxSettle : 136 ≤ ix.len.toNat →
      spansDisjoint d EwoOff.size (ix.ptr + 104) 32 ∧
      ACC_MEM_LO.toNat ≤ (ix.ptr + 104).toNat ∧ (ix.ptr + 104).toNat + 32 < 2 ^ 64)
    (h : (do
      CPI.zeroWords d 0 (EwoOff.size >>> 3)
      let mut flags : UInt8 := 0
      if ix.len >= 104 then
        let f0 ← loadU64 ix.ptr 72
        let f1 ← loadU64 ix.ptr 80
        let f2 ← loadU64 ix.ptr 88
        let f3 ← loadU64 ix.ptr 96
        if (f0 ||| f1 ||| f2 ||| f3) != 0 then
          pubkeyCopy (d + EwoOff.liveFeedId) (ix.ptr + 72)
          flags := flags ||| FLAG_PIN_LIVE_FID
      if ix.len >= 136 then
        let s0 ← loadU64 ix.ptr 104
        let s1 ← loadU64 ix.ptr 112
        let s2 ← loadU64 ix.ptr 120
        let s3 ← loadU64 ix.ptr 128
        if (s0 ||| s1 ||| s2 ||| s3) != 0 then
          pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104)
          flags := flags ||| FLAG_PIN_SETTLE_FID
      storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
      storeU8  d EwoOff.state            STATE_LIVE
      storeU8  d EwoOff.pdaBump          pdaBump
      storeU8  d EwoOff.feedKind         feedKind
      storeU8  d EwoOff.settleFeedKind   settleFeedKind
      storeU8  d EwoOff.flags            flags
      storeU8  d EwoOff.mode             mode
      storeU16 d EwoOff.ahBandBps        ahBandBps
      pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
      pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
      pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
      pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
      pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
      pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
      storeU64 d EwoOff.maxFeedAge       maxFeedAge
      storeU64 d EwoOff.maxConfBps       maxConfBps
      storeU64 d EwoOff.markHorizonSlots markHorizonSlots
      storeU64 d EwoOff.expirySlot       expirySlot
      storeU64 d EwoOff.minSettlePrice   minSettlePrice
      storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
      storeU64 d EwoOff.settleMaxAge     settleMaxAge
      storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
      storeU64 d EwoOff.ewmaPrice        initMark
      storeU64 d EwoOff.settledPrice     0
      storeU64 d EwoOff.lastCrankSlot    curSlot
      storeU64 d EwoOff.decaySlots       decaySlots
      storeU64 d EwoOff.lastLivePrice    initMark) s = .ok () s') :
    let pinLive : Bool := decide (104 ≤ ix.len.toNat) && (readPubkey s (ix.ptr + 72) != Pubkey.zero)
    let pinSettle : Bool := decide (136 ≤ ix.len.toNat) && (readPubkey s (ix.ptr + 104) != Pubkey.zero)
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat d EwoOff.size.toNat x → s'.mem x = s.mem x) ∧
    (s'.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
     s'.readU8 (d + EwoOff.state) = STATE_LIVE ∧
     s'.readU8 (d + EwoOff.pdaBump) = pdaBump ∧
     s'.readU8 (d + EwoOff.mode) = mode ∧
     s'.readU8 (d + EwoOff.feedKind) = feedKind ∧
     s'.readU8 (d + EwoOff.settleFeedKind) = settleFeedKind ∧
     s'.readU8 (d + EwoOff.flags) = ((if pinLive then FLAG_PIN_LIVE_FID else 0) |||
       (if pinSettle then FLAG_PIN_SETTLE_FID else 0)) ∧
     s'.readU16 (d + EwoOff.ahBandBps) = ahBandBps) ∧
    (readPubkey s' (d + EwoOff.percProg) = readPubkey s (keyPtr percProg) ∧
     readPubkey s' (d + EwoOff.market) = readPubkey s (keyPtr mkt) ∧
     readPubkey s' (d + EwoOff.liveFeed) = readPubkey s (keyPtr liveFeed) ∧
     readPubkey s' (d + EwoOff.liveFeedOwner) = readPubkey s (ownerPtr liveFeed) ∧
     readPubkey s' (d + EwoOff.liveFeedId) =
       (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) ∧
     readPubkey s' (d + EwoOff.settleFeed) = readPubkey s (keyPtr settleFeed) ∧
     readPubkey s' (d + EwoOff.settleFeedOwner) = readPubkey s (ownerPtr settleFeed) ∧
     readPubkey s' (d + EwoOff.settleFeedId) =
       (if pinSettle then readPubkey s (ix.ptr + 104) else Pubkey.zero)) ∧
    (s'.readU64 (d + EwoOff.maxFeedAge) = maxFeedAge ∧
     s'.readU64 (d + EwoOff.maxConfBps) = maxConfBps ∧
     s'.readU64 (d + EwoOff.markHorizonSlots) = markHorizonSlots ∧
     s'.readU64 (d + EwoOff.expirySlot) = expirySlot ∧
     s'.readU64 (d + EwoOff.minSettlePrice) = minSettlePrice ∧
     s'.readU64 (d + EwoOff.maxSettlePrice) = maxSettlePrice ∧
     s'.readU64 (d + EwoOff.settleMaxAge) = settleMaxAge ∧
     s'.readU64 (d + EwoOff.settleMaxConfBps) = settleMaxConfBps) ∧
    (s'.readU64 (d + EwoOff.settledPrice) = 0 ∧
     s'.readU64 (d + EwoOff.ewmaPrice) = initMark ∧
     s'.readU64 (d + EwoOff.lastLivePrice) = initMark ∧
     s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
     s'.readU64 (d + EwoOff.decaySlots) = decaySlots) := by
  dsimp only
  have hNW : d.toNat + EwoOff.size.toNat ≤ 2 ^ 64 := Nat.le_of_lt hValidD.2
  have h376 : EwoOff.size.toNat = 376 := rfl
  let fin (fl : UInt8) : SolanaM Unit := do
    storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
    storeU8  d EwoOff.state            STATE_LIVE
    storeU8  d EwoOff.pdaBump          pdaBump
    storeU8  d EwoOff.feedKind         feedKind
    storeU8  d EwoOff.settleFeedKind   settleFeedKind
    storeU8  d EwoOff.flags            fl
    storeU8  d EwoOff.mode             mode
    storeU16 d EwoOff.ahBandBps        ahBandBps
    pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
    pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
    pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
    pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
    pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
    pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
    storeU64 d EwoOff.maxFeedAge       maxFeedAge
    storeU64 d EwoOff.maxConfBps       maxConfBps
    storeU64 d EwoOff.markHorizonSlots markHorizonSlots
    storeU64 d EwoOff.expirySlot       expirySlot
    storeU64 d EwoOff.minSettlePrice   minSettlePrice
    storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
    storeU64 d EwoOff.settleMaxAge     settleMaxAge
    storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
    storeU64 d EwoOff.ewmaPrice        initMark
    storeU64 d EwoOff.settledPrice     0
    storeU64 d EwoOff.lastCrankSlot    curSlot
    storeU64 d EwoOff.decaySlots       decaySlots
    storeU64 d EwoOff.lastLivePrice    initMark
  let pinLive : Bool := decide (104 ≤ ix.len.toNat) && (readPubkey s (ix.ptr + 72) != Pubkey.zero)
  let pinSettle : Bool := decide (136 ≤ ix.len.toNat) && (readPubkey s (ix.ptr + 104) != Pubkey.zero)
  let flLive : UInt8 := if pinLive then FLAG_PIN_LIVE_FID else 0
  let flFinal : UInt8 := flLive ||| (if pinSettle then FLAG_PIN_SETTLE_FID else 0)
  have hFinW : ∀ fl, EwoWritesInSpan d EwoOff.size.toNat (fin fl) := by
    intro fl
    dsimp only [fin]
    refine EwoWritesInSpan.bind (EwoWritesInSpan.storeU32 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU16 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.pubkeyCopy hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.bind (EwoWritesInSpan.storeU64 hNW _ (by decide)) fun _ =>
      EwoWritesInSpan.storeU64 hNW _ (by decide)
  -- Step 1: `CPI.zeroWords d 0 (EwoOff.size >>> 3)`
  obtain ⟨_, u0, hZero, hAfterZero⟩ := step_bind h
  have hZeroExact := CPI.zeroWords_exact d 0 (EwoOff.size >>> 3) s u0 (by
    have h47 : (EwoOff.size >>> 3).toNat = 47 := by decide
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    have := hValidD.2
    omega) hZero
  have hU0Sp : u0.stackSp.toNat < ACC_MEM_LO.toNat := hZeroExact.1 ▸ hSp
  have hU0Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat d EwoOff.size.toNat x → u0.mem x = s.mem x := by
    intro x _ hx
    apply hZeroExact.2.2
    unfold inSpanNat at hx
    have h47 : (EwoOff.size >>> 3).toNat = 47 := by decide
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hU0ZeroPk : ∀ (off : UInt64), off.toNat + 32 ≤ 376 → readPubkey u0 (d + off) = Pubkey.zero := by
    intro off hOff
    have hDOff : (d + off).toNat = d.toNat + off.toNat := by
      have hV := hValidD.2
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact readPubkey_zero_of_mem_zero (by
        have hV := hValidD.2
        omega) fun x hx => by
      apply hZeroExact.2.1
      · unfold inSpanNat at hx
        have hZ0 : (0 : UInt64).toNat = 0 := rfl
        omega
      · unfold inSpanNat at hx
        have h47 : (EwoOff.size >>> 3).toNat = 47 := by decide
        have hZ0 : (0 : UInt64).toNat = 0 := rfl
        omega
  have hU0Live0 : readPubkey u0 (d + EwoOff.liveFeedId) = Pubkey.zero := hU0ZeroPk _ (by decide)
  have hU0Settle0 : readPubkey u0 (d + EwoOff.settleFeedId) = Pubkey.zero := hU0ZeroPk _ (by decide)
  -- Step 2: optional `liveFeedId` pin (`ix.len >= 104`)
  let jp1 (fl : UInt8) : SolanaM Unit :=
    if ix.len ≥ 136 then
      loadU64 ix.ptr 104 >>= fun s0 =>
      loadU64 ix.ptr 112 >>= fun s1 =>
      loadU64 ix.ptr 120 >>= fun s2 =>
      loadU64 ix.ptr 128 >>= fun s3 =>
      if ((s0 ||| s1 ||| s2 ||| s3) != 0) = true then
        pubkeyCopy (d + EwoOff.settleFeedId) (ix.ptr + 104) >>= fun _ =>
        fin (fl ||| FLAG_PIN_SETTLE_FID)
      else fin fl
    else fin fl
  have hStepLive : ∃ u1, u1.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat d EwoOff.size.toNat x →
        u1.mem x = s.mem x) ∧
      readPubkey u1 (d + EwoOff.liveFeedId) =
        (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) ∧
      readPubkey u1 (d + EwoOff.settleFeedId) = Pubkey.zero ∧
      jp1 flLive u1 = .ok () s' := by
    by_cases hGe104 : ix.len ≥ 104
    · have hGe104Nat : 104 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp hGe104
      obtain ⟨hDisjL, hAccL, hNWL⟩ := hIxLive hGe104Nat
      have hU0PkL : readPubkey u0 (ix.ptr + 72) = readPubkey s (ix.ptr + 72) :=
        readPubkey_eq_of_inSpanNat (Nat.le_of_lt hNWL) fun x hx =>
          hU0Frame x (by unfold inSpanNat at hx
                         omega) fun hi => by
            unfold spansDisjoint at hDisjL
            unfold inSpanNat at hi hx
            have h32 : (32 : UInt64).toNat = 32 := rfl
            omega
      simp only [hGe104, ↓reduceIte] at hAfterZero
      obtain ⟨f0, sL1, hL0, hAfterZero⟩ := step_bind hAfterZero
      obtain ⟨f1, sL2, hL1, hAfterZero⟩ := step_bind hAfterZero
      obtain ⟨f2, sL3, hL2, hAfterZero⟩ := step_bind hAfterZero
      obtain ⟨f3, sL4, hL3, hAfterZero⟩ := step_bind hAfterZero
      cases hL0
      cases hL1
      cases hL2
      cases hL3
      have hA8 : ix.ptr + 80 = ix.ptr + 72 + 8 := by
        rw [UInt64.add_assoc]
        rfl
      have hA16 : ix.ptr + 88 = ix.ptr + 72 + 16 := by
        rw [UInt64.add_assoc]
        rfl
      have hA24 : ix.ptr + 96 = ix.ptr + 72 + 24 := by
        rw [UInt64.add_assoc]
        rfl
      have hOrEq : ((u0.readU64 (ix.ptr + 72) ||| u0.readU64 (ix.ptr + 80) |||
          u0.readU64 (ix.ptr + 88) ||| u0.readU64 (ix.ptr + 96)) != 0) =
          (readPubkey s (ix.ptr + 72) != Pubkey.zero) := by
        rw [hA8, hA16, hA24, readPubkey_or_ne_zero, hU0PkL]
      have hPinEq : pinLive = (readPubkey s (ix.ptr + 72) != Pubkey.zero) := by
        simp [pinLive, hGe104Nat]
      by_cases hNz : (readPubkey s (ix.ptr + 72) != Pubkey.zero) = true
      · have hCond : ((u0.readU64 (ix.ptr + 72) ||| u0.readU64 (ix.ptr + 80) |||
            u0.readU64 (ix.ptr + 88) ||| u0.readU64 (ix.ptr + 96)) != 0) = true := hOrEq.trans hNz
        simp only [hCond, ↓reduceIte] at hAfterZero
        obtain ⟨_, u1, hCopy, hJp1⟩ := step_bind hAfterZero
        obtain ⟨hSp1, hR1, hF1⟩ := ewo_pubkeyCopy_step hU0Sp hAccD hValidD.2 (by decide)
          ⟨hAccL, hNWL⟩ hDisjL hCopy
        have hPinT : pinLive = true := hPinEq.trans hNz
        have hFlT : flLive = (0 ||| FLAG_PIN_LIVE_FID) := by
          simp [flLive, hPinT]
        have hU1Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ inSpanNat d EwoOff.size.toNat x → u1.mem x = s.mem x := by
          intro x hAcc hx
          have hNotL : ¬ inSpanNat (d + EwoOff.liveFeedId) 32 x := fun hIn => hx (by
            have hD144 : (d + EwoOff.liveFeedId).toNat = d.toNat + 144 := by
              have h144 : EwoOff.liveFeedId.toNat = 144 := rfl
              have hV := hValidD.2
              rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
            unfold inSpanNat at hIn ⊢
            omega)
          exact (hF1 x hAcc hNotL).trans (hU0Frame x hAcc hx)
        have hU1Settle : readPubkey u1 (d + EwoOff.settleFeedId) = Pubkey.zero := by
          have hD144 : (d + EwoOff.liveFeedId).toNat = d.toNat + 144 := by
            have h144 : EwoOff.liveFeedId.toNat = 144 := rfl
            have hV := hValidD.2
            rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
          have hD240 : (d + EwoOff.settleFeedId).toNat = d.toNat + 240 := by
            have h240 : EwoOff.settleFeedId.toNat = 240 := rfl
            have hV := hValidD.2
            rw [UInt64.toNat_add, h240, Nat.mod_eq_of_lt (by omega)]
          have hEq := readPubkey_eq_of_inSpanNat (p := d + EwoOff.settleFeedId) (by
              have hV := hValidD.2
              omega) fun x hx =>
            hF1 x (by unfold inSpanNat at hx
                      omega) fun hi => by
              unfold inSpanNat at hx hi
              omega
          exact hEq.trans hU0Settle0
        exact ⟨u1, hSp1 ▸ hU0Sp, hU1Frame,
          by simp [hPinT, hR1, hU0PkL], hU1Settle, by simpa [hFlT, jp1] using hJp1⟩
      · have hCond : ((u0.readU64 (ix.ptr + 72) ||| u0.readU64 (ix.ptr + 80) |||
            u0.readU64 (ix.ptr + 88) ||| u0.readU64 (ix.ptr + 96)) != 0) = false :=
          hOrEq.trans (Bool.eq_false_iff.mpr hNz)
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hAfterZero
        have hPinF : pinLive = false := hPinEq.trans (Bool.eq_false_iff.mpr hNz)
        have hFlF : flLive = 0 := by simp [flLive, hPinF]
        exact ⟨u0, hU0Sp, hU0Frame, by simp [hPinF, hU0Live0], hU0Settle0,
          by simpa [hFlF, jp1] using hAfterZero⟩
    · have hLt104 : ¬ (104 ≤ ix.len.toNat) := fun hLe => hGe104 (UInt64.le_iff_toNat_le.mpr hLe)
      have hPinF : pinLive = false := by simp [pinLive, hLt104]
      have hFlF : flLive = 0 := by simp [flLive, hPinF]
      simp only [hGe104, ↓reduceIte] at hAfterZero
      exact ⟨u0, hU0Sp, hU0Frame, by simp [hPinF, hU0Live0], hU0Settle0,
        by simpa [hFlF, jp1] using hAfterZero⟩
  obtain ⟨u1, hU1Sp, hU1Frame, hU1Live, hU1Settle0, hJp1⟩ := hStepLive
  -- Step 3: optional `settleFeedId` pin (`ix.len >= 136`)
  have hStepSettle : ∃ u, u.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat d EwoOff.size.toNat x →
        u.mem x = s.mem x) ∧
      readPubkey u (d + EwoOff.liveFeedId) =
        (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) ∧
      readPubkey u (d + EwoOff.settleFeedId) =
        (if pinSettle then readPubkey s (ix.ptr + 104) else Pubkey.zero) ∧
      fin flFinal u = .ok () s' := by
    dsimp only [jp1] at hJp1
    by_cases hGe136 : ix.len ≥ 136
    · have hGe136Nat : 136 ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp hGe136
      obtain ⟨hDisjS, hAccS, hNWS⟩ := hIxSettle hGe136Nat
      have hU1PkS : readPubkey u1 (ix.ptr + 104) = readPubkey s (ix.ptr + 104) :=
        readPubkey_eq_of_inSpanNat (Nat.le_of_lt hNWS) fun x hx =>
          hU1Frame x (by unfold inSpanNat at hx
                         omega) fun hi => by
            unfold spansDisjoint at hDisjS
            unfold inSpanNat at hi hx
            have h32 : (32 : UInt64).toNat = 32 := rfl
            omega
      simp only [hGe136, ↓reduceIte] at hJp1
      obtain ⟨s0, sS1, hS0, hJp1⟩ := step_bind hJp1
      obtain ⟨s1, sS2, hS1, hJp1⟩ := step_bind hJp1
      obtain ⟨s2, sS3, hS2, hJp1⟩ := step_bind hJp1
      obtain ⟨s3, sS4, hS3, hJp1⟩ := step_bind hJp1
      cases hS0
      cases hS1
      cases hS2
      cases hS3
      have hA8 : ix.ptr + 112 = ix.ptr + 104 + 8 := by
        rw [UInt64.add_assoc]
        rfl
      have hA16 : ix.ptr + 120 = ix.ptr + 104 + 16 := by
        rw [UInt64.add_assoc]
        rfl
      have hA24 : ix.ptr + 128 = ix.ptr + 104 + 24 := by
        rw [UInt64.add_assoc]
        rfl
      have hOrEq : ((u1.readU64 (ix.ptr + 104) ||| u1.readU64 (ix.ptr + 112) |||
          u1.readU64 (ix.ptr + 120) ||| u1.readU64 (ix.ptr + 128)) != 0) =
          (readPubkey s (ix.ptr + 104) != Pubkey.zero) := by
        rw [hA8, hA16, hA24, readPubkey_or_ne_zero, hU1PkS]
      have hPinEq : pinSettle = (readPubkey s (ix.ptr + 104) != Pubkey.zero) := by
        simp [pinSettle, hGe136Nat]
      by_cases hNz : (readPubkey s (ix.ptr + 104) != Pubkey.zero) = true
      · have hCond : ((u1.readU64 (ix.ptr + 104) ||| u1.readU64 (ix.ptr + 112) |||
            u1.readU64 (ix.ptr + 120) ||| u1.readU64 (ix.ptr + 128)) != 0) = true := hOrEq.trans hNz
        simp only [hCond, ↓reduceIte] at hJp1
        obtain ⟨_, u, hCopy, hFin⟩ := step_bind hJp1
        obtain ⟨hSp2, hR2, hF2⟩ := ewo_pubkeyCopy_step hU1Sp hAccD hValidD.2 (by decide)
          ⟨hAccS, hNWS⟩ hDisjS hCopy
        have hPinT : pinSettle = true := hPinEq.trans hNz
        have hFlT : flFinal = (flLive ||| FLAG_PIN_SETTLE_FID) := by simp [flFinal, hPinT]
        have hUFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ inSpanNat d EwoOff.size.toNat x → u.mem x = s.mem x := by
          intro x hAcc hx
          have hNotS : ¬ inSpanNat (d + EwoOff.settleFeedId) 32 x := fun hIn => hx (by
            have hD240 : (d + EwoOff.settleFeedId).toNat = d.toNat + 240 := by
              have h240 : EwoOff.settleFeedId.toNat = 240 := rfl
              have hV := hValidD.2
              rw [UInt64.toNat_add, h240, Nat.mod_eq_of_lt (by omega)]
            unfold inSpanNat at hIn ⊢
            omega)
          exact (hF2 x hAcc hNotS).trans (hU1Frame x hAcc hx)
        have hULive : readPubkey u (d + EwoOff.liveFeedId) =
            (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) := by
          have hD144 : (d + EwoOff.liveFeedId).toNat = d.toNat + 144 := by
            have h144 : EwoOff.liveFeedId.toNat = 144 := rfl
            have hV := hValidD.2
            rw [UInt64.toNat_add, h144, Nat.mod_eq_of_lt (by omega)]
          have hD240 : (d + EwoOff.settleFeedId).toNat = d.toNat + 240 := by
            have h240 : EwoOff.settleFeedId.toNat = 240 := rfl
            have hV := hValidD.2
            rw [UInt64.toNat_add, h240, Nat.mod_eq_of_lt (by omega)]
          have hEq := readPubkey_eq_of_inSpanNat (p := d + EwoOff.liveFeedId) (by
              have hV := hValidD.2
              omega) fun x hx =>
            hF2 x (by unfold inSpanNat at hx
                      omega) fun hi => by
              unfold inSpanNat at hx hi
              omega
          exact hEq.trans hU1Live
        exact ⟨u, hSp2 ▸ hU1Sp, hUFrame, hULive, by simp [hPinT, hR2, hU1PkS],
          by simpa [hFlT] using hFin⟩
      · have hCond : ((u1.readU64 (ix.ptr + 104) ||| u1.readU64 (ix.ptr + 112) |||
            u1.readU64 (ix.ptr + 120) ||| u1.readU64 (ix.ptr + 128)) != 0) = false :=
          hOrEq.trans (Bool.eq_false_iff.mpr hNz)
        simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hJp1
        have hPinF : pinSettle = false := hPinEq.trans (Bool.eq_false_iff.mpr hNz)
        have hFlF : flFinal = flLive := by
          simp only [flFinal, hPinF, Bool.false_eq_true, ↓reduceIte]
          by_cases hp : pinLive = true
          · simp [flLive, hp]
          · simp [flLive, hp]
        exact ⟨u1, hU1Sp, hU1Frame, hU1Live, by simp [hPinF, hU1Settle0],
          by simpa [hFlF] using hJp1⟩
    · have hLt136 : ¬ (136 ≤ ix.len.toNat) := fun hLe => hGe136 (UInt64.le_iff_toNat_le.mpr hLe)
      have hPinF : pinSettle = false := by simp [pinSettle, hLt136]
      have hFlF : flFinal = flLive := by
        simp only [flFinal, hPinF, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : pinLive = true
        · simp [flLive, hp]
        · simp [flLive, hp]
      simp only [hGe136, ↓reduceIte] at hJp1
      exact ⟨u1, hU1Sp, hU1Frame, hU1Live, by simp [hPinF, hU1Settle0],
        by simpa [hFlF] using hJp1⟩
  obtain ⟨u, hSpU, hFramePre, hULiveFid, hUSettleFid, hFin⟩ := hStepSettle
  let fl : UInt8 := flFinal
  obtain ⟨_, hFrameFin⟩ := hFinW fl u () s' hSpU hFin
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPkPre : ∀ (p : Ptr), spansDisjoint d EwoOff.size p 32 →
      ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 32 < 2 ^ 64 →
      readPubkey u p = readPubkey s p := fun p hDj hP =>
    readPubkey_eq_of_inSpanNat (Nat.le_of_lt hP.2) fun x hx =>
      hFramePre x (by unfold inSpanNat at hx
                      omega) fun hi => by
        unfold spansDisjoint at hDj
        unfold inSpanNat at hi hx
        omega
  have hOut1 := hPkPre (keyPtr percProg) hDP hKPAcc
  have hOut2 := hPkPre (keyPtr mkt) hDM hKMAcc
  have hOut3 := hPkPre (keyPtr liveFeed) hDL hKLAcc
  have hOut4 := hPkPre (ownerPtr liveFeed) hDLO hKLOAcc
  have hOut5 := hPkPre (keyPtr settleFeed) hDS hKSAcc
  have hOut6 := hPkPre (ownerPtr settleFeed) hDSO hKSOAcc
  -- Split `fin fl` into four small chunks (`finA1` header, `finA2` pubkeys, `finB1` 8 cfg u64s, `finB2` 5 state u64s)
  let finA1 : SolanaM Unit := do
    storeU32 d EwoOff.magic            MAGIC_EWMA_ORACLE
    storeU8  d EwoOff.state            STATE_LIVE
    storeU8  d EwoOff.pdaBump          pdaBump
    storeU8  d EwoOff.feedKind         feedKind
    storeU8  d EwoOff.settleFeedKind   settleFeedKind
    storeU8  d EwoOff.flags            fl
    storeU8  d EwoOff.mode             mode
    storeU16 d EwoOff.ahBandBps        ahBandBps
  let finA2 : SolanaM Unit := do
    pubkeyCopy (d + EwoOff.percProg)        (AccountView.keyPtr percProg)
    pubkeyCopy (d + EwoOff.market)          (AccountView.keyPtr mkt)
    pubkeyCopy (d + EwoOff.liveFeed)        (AccountView.keyPtr liveFeed)
    pubkeyCopy (d + EwoOff.liveFeedOwner)   (AccountView.ownerPtr liveFeed)
    pubkeyCopy (d + EwoOff.settleFeed)      (AccountView.keyPtr settleFeed)
    pubkeyCopy (d + EwoOff.settleFeedOwner) (AccountView.ownerPtr settleFeed)
  let finB1 : SolanaM Unit := do
    storeU64 d EwoOff.maxFeedAge       maxFeedAge
    storeU64 d EwoOff.maxConfBps       maxConfBps
    storeU64 d EwoOff.markHorizonSlots markHorizonSlots
    storeU64 d EwoOff.expirySlot       expirySlot
    storeU64 d EwoOff.minSettlePrice   minSettlePrice
    storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
    storeU64 d EwoOff.settleMaxAge     settleMaxAge
    storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
  let finB2 : SolanaM Unit := do
    storeU64 d EwoOff.ewmaPrice        initMark
    storeU64 d EwoOff.settledPrice     0
    storeU64 d EwoOff.lastCrankSlot    curSlot
    storeU64 d EwoOff.decaySlots       decaySlots
    storeU64 d EwoOff.lastLivePrice    initMark
  have hFinSplit : (((finA1 >>= fun _ => finA2) >>= fun _ => finB1) >>= fun _ => finB2) u = .ok () s' := by
    have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
        ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
      intro _ _ _ m f g
      funext st
      cases hM : m st with
      | ok a s1 => simp [Bind.bind, SolanaM.bind, hM]
      | err e s1 => simp [Bind.bind, SolanaM.bind, hM]
    have hEq : (((finA1 >>= fun _ => finA2) >>= fun _ => finB1) >>= fun _ => finB2) = fin fl := by
      dsimp only [finA1, finA2, finB1, finB2, fin]
      simp only [hAssoc]
    rw [hEq]
    exact hFin
  obtain ⟨_, w, hFinAB1, hFinB2⟩ := step_bind hFinSplit
  obtain ⟨_, v, hFinA, hFinB1⟩ := step_bind hFinAB1
  obtain ⟨_, v0, hFinA1, hFinA2⟩ := step_bind hFinA
  have h376 : EwoOff.size.toNat = 376 := rfl
  have hMidA1 : v0.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (v0.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
       v0.readU8 (d + EwoOff.state) = STATE_LIVE ∧
       v0.readU8 (d + EwoOff.pdaBump) = pdaBump ∧
       v0.readU8 (d + EwoOff.mode) = mode ∧
       v0.readU8 (d + EwoOff.feedKind) = feedKind ∧
       v0.readU8 (d + EwoOff.settleFeedKind) = settleFeedKind ∧
       v0.readU8 (d + EwoOff.flags) = fl ∧
       v0.readU16 (d + EwoOff.ahBandBps) = ahBandBps) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat d 16 x → v0.mem x = u.mem x) := by
    have hA1Span : EwoWritesInSpan d 16 finA1 := by
      have hNW16 : d.toNat + 16 ≤ 2 ^ 64 := by omega
      dsimp only [finA1]
      exact EwoWritesInSpan.bind (EwoWritesInSpan.storeU32 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.bind (EwoWritesInSpan.storeU8 hNW16 _ (by decide)) fun _ =>
        EwoWritesInSpan.storeU16 hNW16 _ (by decide)
    obtain ⟨hSpV0, hFrV0⟩ := hA1Span u () v0 hSpU hFinA1
    exact ⟨hSpV0 ▸ hSpU, ewo_finA1_reads hValidD hFinA1, hFrV0⟩
  have hPkV0 : ∀ (p : Ptr), spansDisjoint d EwoOff.size p 32 →
      ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 32 < 2 ^ 64 →
      readPubkey v0 p = readPubkey u p := fun p hDj hP =>
    readPubkey_eq_of_inSpanNat (Nat.le_of_lt hP.2) fun x hx =>
      hMidA1.2.2 x (by unfold inSpanNat at hx
                       omega) fun hi => by
        unfold spansDisjoint at hDj
        unfold inSpanNat at hi hx
        omega
  have hA2Span : EwoWritesInSpan (d + 16) 224 finA2 := by
    have hD16 : (d + 16).toNat = d.toNat + 16 := by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      rw [UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
    have hNW224 : (d + 16).toNat + 224 ≤ 2 ^ 64 := by omega
    have hMkPk : ∀ (off : UInt64) (src : Ptr), 16 ≤ off.toNat → off.toNat + 32 ≤ 240 →
        EwoWritesInSpan (d + 16) 224 (LeanSVM.pubkeyCopy (d + off) src) := by
      intro off src hLo hHi
      have hOffEq : d + off = (d + 16) + UInt64.ofNat (off.toNat - 16) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_add, hD16, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      intro st _ st' hSp0 hSt
      svm_symexec hSt
      refine ⟨UInt64.toNat_inj.mp (by
        have := hstack.1
        have := hstack.2
        omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
      rcases hW with hLt | hW
      · omega
      · rw [hOffEq] at hW
        exact hx (ewo_wspan_to_inSpanNat hNW224 (off := off.toNat - 16) (w := 32) (by omega) hW)
    dsimp only [finA2]
    exact EwoWritesInSpan.bind (hMkPk _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkPk _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkPk _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkPk _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkPk _ _ (by decide) (by decide)) fun _ =>
      hMkPk _ _ (by decide) (by decide)
  obtain ⟨hSpV, hFrA2⟩ := hA2Span v0 () v hMidA1.1 hFinA2
  have hD16 : (d + 16).toNat = d.toNat + 16 := by
    have h16 : (16 : UInt64).toNat = 16 := rfl
    rw [UInt64.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]
  have hA2Pres : ∀ (off wlen : Nat), off + wlen ≤ 16 →
      ∀ x : UInt64, inSpanNat (d + UInt64.ofNat off) wlen x → v.mem x = v0.mem x := by
    intro off wlen hFit x hx
    have hDOff : (d + UInt64.ofNat off).toNat = d.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    rw [hDOff] at hx
    exact hFrA2 x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hD16] at hIn
      omega
  have hMidA2 :
      readPubkey v (d + EwoOff.percProg) = readPubkey s (keyPtr percProg) ∧
      readPubkey v (d + EwoOff.market) = readPubkey s (keyPtr mkt) ∧
      readPubkey v (d + EwoOff.liveFeed) = readPubkey s (keyPtr liveFeed) ∧
      readPubkey v (d + EwoOff.liveFeedOwner) = readPubkey s (ownerPtr liveFeed) ∧
      readPubkey v (d + EwoOff.liveFeedId) =
        (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) ∧
      readPubkey v (d + EwoOff.settleFeed) = readPubkey s (keyPtr settleFeed) ∧
      readPubkey v (d + EwoOff.settleFeedOwner) = readPubkey s (ownerPtr settleFeed) ∧
      readPubkey v (d + EwoOff.settleFeedId) =
        (if pinSettle then readPubkey s (ix.ptr + 104) else Pubkey.zero) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ewo_finA2_reads hMidA1.1 hAccD hValidD hDP hDM hDL hDLO hDS hDSO
        hKPAcc hKMAcc hKLAcc hKLOAcc hKSAcc hKSOAcc hFinA2
    have hV0Fid : ∀ (off : UInt64), 16 ≤ off.toNat → off.toNat + 32 ≤ 376 →
        readPubkey v0 (d + off) = readPubkey u (d + off) := by
      intro off hLo hHi
      have hDOff : (d + off).toNat = d.toNat + off.toNat := by
        have hV := hValidD.2
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact readPubkey_eq_of_inSpanNat (by
          have hV := hValidD.2
          omega) fun x hx =>
        hMidA1.2.2 x (by unfold inSpanNat at hx
                         omega) fun hi => by
          unfold inSpanNat at hi hx
          omega
    exact ⟨(h1.trans (hPkV0 _ hDP hKPAcc)).trans hOut1,
      (h2.trans (hPkV0 _ hDM hKMAcc)).trans hOut2,
      (h3.trans (hPkV0 _ hDL hKLAcc)).trans hOut3,
      (h4.trans (hPkV0 _ hDLO hKLOAcc)).trans hOut4,
      (h7.trans (hV0Fid _ (by decide) (by decide))).trans hULiveFid,
      (h5.trans (hPkV0 _ hDS hKSAcc)).trans hOut5,
      (h6.trans (hPkV0 _ hDSO hKSOAcc)).trans hOut6,
      (h8.trans (hV0Fid _ (by decide) (by decide))).trans hUSettleFid⟩
  have hMid : v.stackSp.toNat < ACC_MEM_LO.toNat ∧
      (v.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
       v.readU8 (d + EwoOff.state) = STATE_LIVE ∧
       v.readU8 (d + EwoOff.pdaBump) = pdaBump ∧
       v.readU8 (d + EwoOff.mode) = mode ∧
       v.readU8 (d + EwoOff.feedKind) = feedKind ∧
       v.readU8 (d + EwoOff.settleFeedKind) = settleFeedKind ∧
       v.readU8 (d + EwoOff.flags) = fl ∧
       v.readU16 (d + EwoOff.ahBandBps) = ahBandBps) ∧
      (readPubkey v (d + EwoOff.percProg) = readPubkey s (keyPtr percProg) ∧
       readPubkey v (d + EwoOff.market) = readPubkey s (keyPtr mkt) ∧
       readPubkey v (d + EwoOff.liveFeed) = readPubkey s (keyPtr liveFeed) ∧
       readPubkey v (d + EwoOff.liveFeedOwner) = readPubkey s (ownerPtr liveFeed) ∧
       readPubkey v (d + EwoOff.liveFeedId) =
         (if pinLive then readPubkey s (ix.ptr + 72) else Pubkey.zero) ∧
       readPubkey v (d + EwoOff.settleFeed) = readPubkey s (keyPtr settleFeed) ∧
       readPubkey v (d + EwoOff.settleFeedOwner) = readPubkey s (ownerPtr settleFeed) ∧
       readPubkey v (d + EwoOff.settleFeedId) =
         (if pinSettle then readPubkey s (ix.ptr + 104) else Pubkey.zero)) := by
    have hD16N : ∀ (off : Nat), off + 4 ≤ 16 → (d + UInt64.ofNat off).toNat = d.toNat + off := by
      intro off hOff
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hV8 : ∀ (off : Nat), off + 1 ≤ 16 → v.readU8 (d + UInt64.ofNat off) = v0.readU8 (d + UInt64.ofNat off) :=
      fun off hOff => hA2Pres off 1 hOff (d + UInt64.ofNat off) (by
        unfold inSpanNat
        omega)
    exact ⟨hSpV ▸ hMidA1.1,
      ⟨(readU32_eq_of_inSpanNat (by
          rw [hD16N 0 (by decide)]
          omega) (hA2Pres 0 4 (by decide))).trans hMidA1.2.1.1,
       (hV8 4 (by decide)).trans hMidA1.2.1.2.1,
       (hV8 5 (by decide)).trans hMidA1.2.1.2.2.1,
       (hV8 9 (by decide)).trans hMidA1.2.1.2.2.2.1,
       (hV8 6 (by decide)).trans hMidA1.2.1.2.2.2.2.1,
       (hV8 7 (by decide)).trans hMidA1.2.1.2.2.2.2.2.1,
       (hV8 8 (by decide)).trans hMidA1.2.1.2.2.2.2.2.2.1,
       (readU16_eq_of_inSpanNat (by
          rw [hD16N 10 (by decide)]
          omega) (hA2Pres 10 2 (by decide))).trans
         hMidA1.2.1.2.2.2.2.2.2.2⟩, hMidA2⟩
  have hMkS64 : ∀ (baseOff spanLen : Nat), baseOff + spanLen ≤ 376 →
      ∀ (off val : UInt64), baseOff ≤ off.toNat → off.toNat + 8 ≤ baseOff + spanLen →
      EwoWritesInSpan (d + UInt64.ofNat baseOff) spanLen (storeU64 d off val) := by
    intro baseOff spanLen hFit off val hLo hHi
    have hDB : (d + UInt64.ofNat baseOff).toNat = d.toNat + baseOff := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hNWB : (d + UInt64.ofNat baseOff).toNat + spanLen ≤ 2 ^ 64 := by omega
    have hOffEq : d + off = (d + UInt64.ofNat baseOff) + UInt64.ofNat (off.toNat - baseOff) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, hDB, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    intro st _ st' hSp0 hSt
    svm_symexec hSt
    refine ⟨UInt64.toNat_inj.mp (by
      have := hstack.1
      have := hstack.2
      omega), fun x hAcc hx => hframe.1 x fun hW => ?_⟩
    rcases hW with hLt | hW
    · omega
    · rw [hOffEq] at hW
      exact hx (ewo_wspan_to_inSpanNat hNWB (off := off.toNat - baseOff) (w := 8) (by omega) hW)
  have hB1Span : EwoWritesInSpan (d + 272) 64 finB1 := by
    dsimp only [finB1]
    exact EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 272 64 (by decide) _ _ (by decide) (by decide)) fun _ =>
      hMkS64 272 64 (by decide) _ _ (by decide) (by decide)
  have hB2Span : EwoWritesInSpan (d + 336) 40 finB2 := by
    dsimp only [finB2]
    exact EwoWritesInSpan.bind (hMkS64 336 40 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 336 40 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 336 40 (by decide) _ _ (by decide) (by decide)) fun _ =>
      EwoWritesInSpan.bind (hMkS64 336 40 (by decide) _ _ (by decide) (by decide)) fun _ =>
      hMkS64 336 40 (by decide) _ _ (by decide) (by decide)
  obtain ⟨hSpW, hB1Fr⟩ := hB1Span v () w hMid.1 hFinB1
  obtain ⟨_, hB2Fr⟩ := hB2Span w () s' (hSpW ▸ hMid.1) hFinB2
  have hD272 : (d + 272).toNat = d.toNat + 272 := by
    have h272 : (272 : UInt64).toNat = 272 := rfl
    rw [UInt64.toNat_add, h272, Nat.mod_eq_of_lt (by omega)]
  have hD336 : (d + 336).toNat = d.toNat + 336 := by
    have h336 : (336 : UInt64).toNat = 336 := rfl
    rw [UInt64.toNat_add, h336, Nat.mod_eq_of_lt (by omega)]
  have hFinB2Pres : ∀ (off wlen : Nat), off + wlen ≤ 336 →
      ∀ x : UInt64, inSpanNat (d + UInt64.ofNat off) wlen x → s'.mem x = w.mem x := by
    intro off wlen hFit x hx
    have hDOff : (d + UInt64.ofNat off).toNat = d.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    rw [hDOff] at hx
    exact hB2Fr x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hD336] at hIn
      omega
  have hFinBPres : ∀ (off wlen : Nat), off + wlen ≤ 272 →
      ∀ x : UInt64, inSpanNat (d + UInt64.ofNat off) wlen x → s'.mem x = v.mem x := by
    intro off wlen hFit x hx
    have hDOff : (d + UInt64.ofNat off).toNat = d.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 := hFinB2Pres off wlen (by omega) x hx
    unfold inSpanNat at hx
    rw [hDOff] at hx
    exact h1.trans (hB1Fr x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hD272] at hIn
      omega)
  have hMidB1 :
      w.readU64 (d + EwoOff.maxFeedAge) = maxFeedAge ∧
      w.readU64 (d + EwoOff.maxConfBps) = maxConfBps ∧
      w.readU64 (d + EwoOff.markHorizonSlots) = markHorizonSlots ∧
      w.readU64 (d + EwoOff.expirySlot) = expirySlot ∧
      w.readU64 (d + EwoOff.minSettlePrice) = minSettlePrice ∧
      w.readU64 (d + EwoOff.maxSettlePrice) = maxSettlePrice ∧
      w.readU64 (d + EwoOff.settleMaxAge) = settleMaxAge ∧
      w.readU64 (d + EwoOff.settleMaxConfBps) = settleMaxConfBps := by
    let finB1a : SolanaM Unit := do
      storeU64 d EwoOff.maxFeedAge       maxFeedAge
      storeU64 d EwoOff.maxConfBps       maxConfBps
      storeU64 d EwoOff.markHorizonSlots markHorizonSlots
      storeU64 d EwoOff.expirySlot       expirySlot
    let finB1b : SolanaM Unit := do
      storeU64 d EwoOff.minSettlePrice   minSettlePrice
      storeU64 d EwoOff.maxSettlePrice   maxSettlePrice
      storeU64 d EwoOff.settleMaxAge     settleMaxAge
      storeU64 d EwoOff.settleMaxConfBps settleMaxConfBps
    have hSplitB1 : (finB1a >>= fun _ => finB1b) v = .ok () w := by
      have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
          ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
        intro _ _ _ m f g
        funext st
        cases hM : m st with
        | ok a s1 => simp [Bind.bind, SolanaM.bind, hM]
        | err e s1 => simp [Bind.bind, SolanaM.bind, hM]
      have hEq : (finB1a >>= fun _ => finB1b) = finB1 := by
        dsimp only [finB1a, finB1b, finB1]
        simp only [hAssoc]
      rw [hEq]
      exact hFinB1
    obtain ⟨_, w1, hB1a, hB1b⟩ := step_bind hSplitB1
    have hB1aSpan : EwoWritesInSpan (d + 272) 32 finB1a := by
      dsimp only [finB1a]
      exact EwoWritesInSpan.bind (hMkS64 272 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hMkS64 272 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hMkS64 272 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        hMkS64 272 32 (by decide) _ _ (by decide) (by decide)
    have hB1bSpan : EwoWritesInSpan (d + 304) 32 finB1b := by
      dsimp only [finB1b]
      exact EwoWritesInSpan.bind (hMkS64 304 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hMkS64 304 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        EwoWritesInSpan.bind (hMkS64 304 32 (by decide) _ _ (by decide) (by decide)) fun _ =>
        hMkS64 304 32 (by decide) _ _ (by decide) (by decide)
    obtain ⟨hSpW1, _⟩ := hB1aSpan v () w1 hMid.1 hB1a
    obtain ⟨_, hFrB1b⟩ := hB1bSpan w1 () w (hSpW1 ▸ hMid.1) hB1b
    have hD304 : (d + 304).toNat = d.toNat + 304 := by
      have h304 : (304 : UInt64).toNat = 304 := rfl
      rw [UInt64.toNat_add, h304, Nat.mod_eq_of_lt (by omega)]
    have hPresA : ∀ (off : Nat), off + 8 ≤ 304 →
        w.readU64 (d + UInt64.ofNat off) = w1.readU64 (d + UInt64.ofNat off) := by
      intro off hOff
      have hDOff : (d + UInt64.ofNat off).toNat = d.toNat + off := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hDOff] at hx
        exact hFrB1b x (by omega) fun hIn => by
          unfold inSpanNat at hIn
          rw [hD304] at hIn
          omega
    have hRA := ewo_finB1a_reads hValidD hB1a
    have hRB := ewo_finB1b_reads hValidD hB1b
    exact ⟨(hPresA 272 (by decide)).trans hRA.1,
      (hPresA 280 (by decide)).trans hRA.2.1,
      (hPresA 288 (by decide)).trans hRA.2.2.1,
      (hPresA 296 (by decide)).trans hRA.2.2.2,
      hRB.1, hRB.2.1, hRB.2.2.1, hRB.2.2.2⟩
  have hPostB2 := ewo_finB2_reads hValidD hFinB2
  have hDOffN : ∀ (off : Nat), off + 32 ≤ 368 → (d + UInt64.ofNat off).toNat = d.toNat + off := by
    intro off hOff
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR8 : ∀ (off : Nat), off + 1 ≤ 272 → s'.readU8 (d + UInt64.ofNat off) = v.readU8 (d + UInt64.ofNat off) :=
    fun off hOff => hFinBPres off 1 hOff (d + UInt64.ofNat off) (by
      unfold inSpanNat
      omega)
  have hR16 : ∀ (off : Nat), off + 2 ≤ 272 → s'.readU16 (d + UInt64.ofNat off) = v.readU16 (d + UInt64.ofNat off) :=
    fun off hOff => readU16_eq_of_inSpanNat (by
      rw [hDOffN off (by omega)]
      omega) (hFinBPres off 2 hOff)
  have hRPk : ∀ (off : Nat), off + 32 ≤ 272 →
      readPubkey s' (d + UInt64.ofNat off) = readPubkey v (d + UInt64.ofNat off) :=
    fun off hOff => readPubkey_eq_of_inSpanNat (by
      rw [hDOffN off (by omega)]
      omega) (hFinBPres off 32 hOff)
  have hRB1 : ∀ (off : Nat), off + 8 ≤ 336 → s'.readU64 (d + UInt64.ofNat off) = w.readU64 (d + UInt64.ofNat off) :=
    fun off hOff => readU64_eq_of_inSpanNat (by
      rw [hDOffN off (by omega)]
      omega) (hFinB2Pres off 8 hOff)
  exact ⟨fun x hAcc hx => (hFrameFin x hAcc hx).trans (hFramePre x hAcc hx),
    ⟨(readU32_eq_of_inSpanNat (by
        rw [hDOffN 0 (by decide)]
        omega) (hFinBPres 0 4 (by decide))).trans hMid.2.1.1,
     (hR8 4 (by decide)).trans hMid.2.1.2.1,
     (hR8 5 (by decide)).trans hMid.2.1.2.2.1,
     (hR8 9 (by decide)).trans hMid.2.1.2.2.2.1,
     (hR8 6 (by decide)).trans hMid.2.1.2.2.2.2.1,
     (hR8 7 (by decide)).trans hMid.2.1.2.2.2.2.2.1,
     (hR8 8 (by decide)).trans hMid.2.1.2.2.2.2.2.2.1,
     (hR16 10 (by decide)).trans hMid.2.1.2.2.2.2.2.2.2⟩,
    ⟨(hRPk 16 (by decide)).trans hMid.2.2.1,
     (hRPk 48 (by decide)).trans hMid.2.2.2.1,
     (hRPk 80 (by decide)).trans hMid.2.2.2.2.1,
     (hRPk 112 (by decide)).trans hMid.2.2.2.2.2.1,
     (hRPk 144 (by decide)).trans hMid.2.2.2.2.2.2.1,
     (hRPk 176 (by decide)).trans hMid.2.2.2.2.2.2.2.1,
     (hRPk 208 (by decide)).trans hMid.2.2.2.2.2.2.2.2.1,
     (hRPk 240 (by decide)).trans hMid.2.2.2.2.2.2.2.2.2⟩,
    ⟨(hRB1 272 (by decide)).trans hMidB1.1,
     (hRB1 280 (by decide)).trans hMidB1.2.1,
     (hRB1 288 (by decide)).trans hMidB1.2.2.1,
     (hRB1 296 (by decide)).trans hMidB1.2.2.2.1,
     (hRB1 304 (by decide)).trans hMidB1.2.2.2.2.1,
     (hRB1 312 (by decide)).trans hMidB1.2.2.2.2.2.1,
     (hRB1 320 (by decide)).trans hMidB1.2.2.2.2.2.2.1,
     (hRB1 328 (by decide)).trans hMidB1.2.2.2.2.2.2.2⟩,
    hPostB2⟩

/-! ### Op 0 (`handleInitEwmaOracle`) Extraction & Promises 1–2 -/

end Percolator.Oracles.Proofs
