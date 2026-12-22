import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.OracleAdapterCommon

/-!
# Percolator.Oracles.Proofs.OraclesCpiHelper

Shared, fast, disjoint-chunk CPI payload extraction helpers for both
`Percolator.OracleAdapter.invokeOracleUpdate` and `Percolator.EwmaOracle.cpiUpdateOracle`
over ANY `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

/-- Computation `m` only modifies bytes inside `[lo, hi)`,
    leaves `cpiTrace` unchanged, and preserves all bytes outside `[lo, hi)`. -/
def WritesStackSpan (lo hi : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, m s = .ok a u →
    u.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, (x.toNat < lo ∨ hi ≤ x.toNat) → u.mem x = s.mem x

theorem WritesStackSpan.pure {lo hi : Nat} {α : Type} (a : α) :
    WritesStackSpan lo hi (Pure.pure a : SolanaM α) :=
  fun _ _ _ h => by
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩

theorem WritesStackSpan.bind {lo hi : Nat} {α β : Type}
    {m : SolanaM α} {k : α → SolanaM β}
    (hm : WritesStackSpan lo hi m) (hk : ∀ a, WritesStackSpan lo hi (k a)) :
    WritesStackSpan lo hi (m >>= k) := by
  intro s b u h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨ht1, hm1⟩ := hm s a s1 h1
  obtain ⟨ht2, hm2⟩ := hk a s1 b u h2
  exact ⟨ht2.trans ht1, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩

theorem WritesStackSpan.of_pure {lo hi : Nat} {α : Type} {m : SolanaM α}
    (h : ∀ s, ∃ a, m s = .ok a s) : WritesStackSpan lo hi m := by
  intro s a u hOk
  obtain ⟨a0, h0⟩ := h s
  rw [h0] at hOk
  cases hOk
  exact ⟨rfl, fun _ _ => rfl⟩

theorem WritesStackSpan.st8 {lo hi : Nat} {p o : Ptr} (v : UInt8)
    (hP : lo ≤ p.toNat) (hFit : p.toNat + o.toNat + 1 ≤ hi) (hHi : hi ≤ 2 ^ 64) :
    WritesStackSpan lo hi (LeanSVM.storeU8 p o v) := by
  intro s _ u h
  unfold LeanSVM.storeU8 rawStoreU8 at h
  cases h
  have hPO : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨rfl, fun x hx => ?_⟩
  unfold SvmState.writeU8
  have hNe : (x == p + o) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    subst heq
    omega
  simp [hNe]

theorem WritesStackSpan.st32 {lo hi : Nat} {p o : Ptr} (v : UInt32)
    (hP : lo ≤ p.toNat) (hFit : p.toNat + o.toNat + 4 ≤ hi) (hHi : hi ≤ 2 ^ 64) :
    WritesStackSpan lo hi (LeanSVM.storeU32 p o v) := by
  intro s _ u h
  unfold LeanSVM.storeU32 rawStoreU32 at h
  cases h
  have hPO : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have hW8 : ∀ (st : SvmState) (q : Ptr) (b : UInt8) (x : UInt64),
      lo ≤ q.toNat → q.toNat < hi → (x.toNat < lo ∨ hi ≤ x.toNat) →
      (st.writeU8 q b).mem x = st.mem x := by
    intro st q b x h1 h2 hx
    unfold SvmState.writeU8
    have hNe : (x == q) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      subst heq
      omega
    simp [hNe]
  have hW16 : ∀ (st : SvmState) (q : Ptr) (w : UInt16) (x : UInt64),
      lo ≤ q.toNat → q.toNat + 2 ≤ hi → (x.toNat < lo ∨ hi ≤ x.toNat) →
      (st.writeU16 q w).mem x = st.mem x := by
    intro st q w x h1 h2 hx
    unfold SvmState.writeU16
    have hQ1 : (q + 1).toNat = q.toNat + 1 :=
      u64_add_toNat_noWrap (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
    exact (hW8 _ _ _ x (by omega) (by omega) hx).trans (hW8 _ _ _ x h1 (by omega) hx)
  refine ⟨rfl, fun x hx => ?_⟩
  unfold SvmState.writeU32
  have hP2 : ((p + o) + 2).toNat = (p + o).toNat + 2 :=
    u64_add_toNat_noWrap (by
      have : (2 : UInt64).toNat = 2 := rfl
      omega)
  exact (hW16 _ _ _ x (by omega) (by omega) hx).trans (hW16 _ _ _ x (by omega) (by omega) hx)

theorem WritesStackSpan.st64 {lo hi : Nat} {p o : Ptr} (v : UInt64)
    (hP : lo ≤ p.toNat) (hFit : p.toNat + o.toNat + 8 ≤ hi) (hHi : hi ≤ 2 ^ 64) :
    WritesStackSpan lo hi (LeanSVM.storeU64 p o v) := by
  intro s _ u h
  unfold LeanSVM.storeU64 rawStoreU64 at h
  cases h
  have hPO : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have hW32 : ∀ (st : SvmState) (q : Ptr) (w : UInt32) (x : UInt64),
      lo ≤ q.toNat → q.toNat + 4 ≤ hi → (x.toNat < lo ∨ hi ≤ x.toNat) →
      (st.writeU32 q w).mem x = st.mem x := fun st q w x h1 h2 hx =>
    (WritesStackSpan.st32 (p := q) (o := 0) w h1 (by
      have : (0 : UInt64).toNat = 0 := rfl
      omega) hHi st () (st.writeU32 q w) (by
      simp [LeanSVM.storeU32, rawStoreU32, UInt64.add_zero])).2 x hx
  refine ⟨rfl, fun x hx => ?_⟩
  unfold SvmState.writeU64
  have hP4 : ((p + o) + 4).toNat = (p + o).toNat + 4 :=
    u64_add_toNat_noWrap (by
      have : (4 : UInt64).toNat = 4 := rfl
      omega)
  exact (hW32 _ _ _ x (by omega) (by omega) hx).trans (hW32 _ _ _ x (by omega) (by omega) hx)

theorem writeMeta_ok_and_span {p : Ptr} {acc : AccountView} {w sg : UInt8}
    {s u : SvmState} (hP : p.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (hOk : CPI.writeMeta p acc w sg s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, (x.toNat < p.toNat ∨ p.toNat + 16 ≤ x.toNat) → u.mem x = s.mem x) ∧
    u.readU64 p = keyPtr acc ∧ u.readU8 (p + 8) = w ∧ u.readU8 (p + 9) = sg := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSpan : WritesStackSpan p.toNat (p.toNat + 16) (CPI.writeMeta p acc w sg) := by
    unfold CPI.writeMeta
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.st8 _ (by omega) (by omega) (by omega)
  obtain ⟨hTr, hFr⟩ := hSpan s () u hOk
  unfold CPI.writeMeta at hOk
  svm_symexec hOk
  exact ⟨hTr, hFr, by simpa [UInt64.add_zero] using (by svm_frame_close : u.readU64 (p + 0) = keyPtr acc),
    by svm_frame_close, by svm_frame_close⟩

theorem writeMeta_writes_span {p : Ptr} {acc : AccountView} {w sg : UInt8}
    {lo hi : Nat} (hLo : lo ≤ p.toNat) (hHi : p.toNat + 16 ≤ hi) (hHi2 : hi ≤ 2 ^ 64) :
    WritesStackSpan lo hi (CPI.writeMeta p acc w sg) := by
  unfold CPI.writeMeta
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  exact WritesStackSpan.bind (WritesStackSpan.st64 _ hLo (by omega) hHi2) fun _ =>
    WritesStackSpan.bind (WritesStackSpan.st8 _ hLo (by omega) hHi2) fun _ =>
    WritesStackSpan.st8 _ hLo (by omega) hHi2

theorem writeAccountInfo_keyPtr {p : Ptr} {acc : AccountView} {s u : SvmState}
    (hPAcc : p.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hOk : CPI.writeAccountInfo p acc s = .ok () u) :
    u.readU64 p = keyPtr acc := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  unfold CPI.writeAccountInfo at hOk
  svm_symexec hOk
  simpa [UInt64.add_zero] using (by svm_frame_close : u.readU64 (p + 0) = keyPtr acc)

theorem writeAccountInfo_ok_and_span {p : Ptr} {acc : AccountView} {s u : SvmState}
    (hPAcc : p.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hOk : CPI.writeAccountInfo p acc s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, (x.toNat < p.toNat ∨ p.toNat + 56 ≤ x.toNat) → u.mem x = s.mem x) ∧
    u.readU64 (p + 8) = acc + ABI.accLamportsOffset ∧
    u.readU64 (p + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
    u.readU64 (p + 24) = dataPtr acc ∧
    u.readU64 (p + 32) = ownerPtr acc := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSpan : WritesStackSpan p.toNat (p.toNat + 56) (CPI.writeAccountInfo p acc) := by
    unfold CPI.writeAccountInfo
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h49 : (49 : UInt64).toNat = 49 := rfl
    have h50 : (50 : UInt64).toNat = 50 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.st8 _ (by omega) (by omega) (by omega)
  obtain ⟨hTr, hFr⟩ := hSpan s () u hOk
  unfold CPI.writeAccountInfo at hOk
  svm_symexec hOk
  exact ⟨hTr, hFr, by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

theorem writeInstruction_key_and_metas {buf key metas data : Ptr} {mLen dLen : UInt64}
    {s u : SvmState} (hBuf : buf.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hOk : CPI.writeInstruction buf key metas mLen data dLen s = .ok () u) :
    u.readU64 buf = key ∧ u.readU64 (buf + 8) = metas := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  unfold CPI.writeInstruction at hOk
  svm_symexec hOk
  exact ⟨by simpa [UInt64.add_zero] using (by svm_frame_close : u.readU64 (buf + 0) = key),
    by svm_frame_close⟩

theorem writeInstruction_ok_and_span {buf key metas data : Ptr} {mLen dLen : UInt64}
    {s u : SvmState} (hBuf : buf.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hOk : CPI.writeInstruction buf key metas mLen data dLen s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 40 ≤ x.toNat) → u.mem x = s.mem x) ∧
    u.readU64 (buf + 16) = mLen ∧
    u.readU64 (buf + 24) = data ∧
    u.readU64 (buf + 32) = dLen := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSpan : WritesStackSpan buf.toNat (buf.toNat + 40)
      (CPI.writeInstruction buf key metas mLen data dLen) := by
    unfold CPI.writeInstruction
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.st64 _ (by omega) (by omega) (by omega)
  obtain ⟨hTr, hFr⟩ := hSpan s () u hOk
  unfold CPI.writeInstruction at hOk
  svm_symexec hOk
  exact ⟨hTr, hFr, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

theorem payload4_ok_and_span {data : Ptr} {op fundSign : UInt8} {newP fundE6 : UInt64}
    {s u : SvmState} (hData : data.toNat + 18 ≤ ACC_MEM_LO.toNat)
    (hOk : (do
      storeU8 data 0 op
      storeU64 data 1 newP
      storeU8 data 9 fundSign
      storeU64 data 10 fundE6) s = .ok () u) :
    u.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 18 ≤ x.toNat) → u.mem x = s.mem x) ∧
    u.readU8 data = op ∧
    u.readU64 (data + 1) = newP ∧
    u.readU8 (data + 9) = fundSign ∧
    u.readU64 (data + 10) = fundE6 := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have hSpan : WritesStackSpan data.toNat (data.toNat + 18) (do
      storeU8 data 0 op
      storeU64 data 1 newP
      storeU8 data 9 fundSign
      storeU64 data 10 fundE6) :=
    WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
    WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
    WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
    WritesStackSpan.st64 _ (by omega) (by omega) (by omega)
  obtain ⟨hTr, hFr⟩ := hSpan s () u hOk
  svm_symexec hOk
  exact ⟨hTr, hFr, by simpa [UInt64.add_zero] using (by svm_frame_close : u.readU8 (data + 0) = op),
    by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

/-- Generic 2-account `UpdateOracle(mkt[W], pda[S])` CPI payload extractor shared by BOTH
    `OracleAdapter.invokeOracleUpdate` and `EwmaOracle.cpiUpdateOracle`! -/
theorem updateOracleCpi_generic_ok_payload
    {mkt pda percProg : AccountView} {newP fundE6 : UInt64} {fundSign : UInt8}
    {seedsFn : Ptr → SolanaM Ptr} {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ pda.toNat)
    (hPdaNW : pda.toNat + 88 + (s.readU64 (pda + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hSeedsSpan : WritesStackSpan ((s.stackSp - 280).toNat + 208) ((s.stackSp - 280).toNat + 280)
      (seedsFn ((s.stackSp - 280) + 208)))
    (hOk : (do
      let buf ← stackAlloc 280
      let metas := buf + 40
      let infos := buf + 72
      let data := buf + 184
      let sbuf := buf + 208
      storeU8 data 0 IxOp.updateOracle
      storeU64 data 1 newP
      storeU8 data 9 fundSign
      storeU64 data 10 fundE6
      CPI.writeMeta metas mkt 1 0
      CPI.writeMeta (metas + 16) pda 0 1
      CPI.writeAccountInfo infos mkt
      CPI.writeAccountInfo (infos + 56) pda
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
      let signersArr ← seedsFn sbuf
      let rc ← sysInvokeSignedC buf infos 2 signersArr 1
      SolanaM.require (rc == 0) rc) s = .ok () u) :
    ∃ inv,
      u.cpiTrace = [inv] ∧
      inv.metasLen = 2 ∧
      inv.dataLen = 18 ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      u.readU8 inv.dataPtr = IxOp.updateOracle ∧
      u.readU64 (inv.dataPtr + 1) = newP ∧
      u.readU8 (inv.dataPtr + 9) = fundSign ∧
      u.readU64 (inv.dataPtr + 10) = fundE6 := by
  let buf := s.stackSp - 280
  have hBufN : buf.toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufHi : buf.toNat + 280 ≤ ACC_MEM_LO.toNat := by omega
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hBOff : ∀ (k : UInt64), k.toNat ≤ 280 → (buf + k).toNat = buf.toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by omega)
  obtain ⟨b, s0, hAlloc, hOk⟩ := step_bind hOk
  have hBEq : b = buf ∧ s0 = withStackSp s buf := by
    unfold stackAlloc rawStackAlloc at hAlloc
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hBEq
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  have hGrouped : ((do
      storeU8 (buf + 184) 0 IxOp.updateOracle
      storeU64 (buf + 184) 1 newP
      storeU8 (buf + 184) 9 fundSign
      storeU64 (buf + 184) 10 fundE6) >>= fun _ =>
    CPI.writeMeta (buf + 40) mkt 1 0 >>= fun _ =>
    CPI.writeMeta ((buf + 40) + 16) pda 0 1 >>= fun _ =>
    CPI.writeAccountInfo (buf + 72) mkt >>= fun _ =>
    CPI.writeAccountInfo ((buf + 72) + 56) pda >>= fun _ =>
    CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 2 (buf + 184) 18 >>= fun _ =>
    seedsFn (buf + 208) >>= fun signersArr =>
    sysInvokeSignedC buf (buf + 72) 2 signersArr 1 >>= fun rc =>
    SolanaM.require (rc == 0) rc) (withStackSp s buf) = .ok () u := by
    simpa only [hAssoc] using hOk
  obtain ⟨_, s1, hPay, hGrouped⟩ := step_bind hGrouped
  obtain ⟨_, s2, hM1, hGrouped⟩ := step_bind hGrouped
  obtain ⟨_, s3, hM2, hGrouped⟩ := step_bind hGrouped
  obtain ⟨_, s4, hI1, hGrouped⟩ := step_bind hGrouped
  obtain ⟨_, s5, hI2, hGrouped⟩ := step_bind hGrouped
  obtain ⟨_, s6, hIx, hGrouped⟩ := step_bind hGrouped
  obtain ⟨signersArr, s7, hSd, hGrouped⟩ := step_bind hGrouped
  obtain ⟨rc, s8, hCall, hReqRc⟩ := step_bind hGrouped
  have hRc0 : rc = 0 ∧ s8 = u := by
    unfold SolanaM.require at hReqRc
    split at hReqRc
    · rename_i h
      cases hReqRc
      exact ⟨beq_iff_eq.mp h, rfl⟩
    · cases hReqRc
  obtain ⟨rfl, rfl⟩ := hRc0
  have hB184 : (buf + 184).toNat = buf.toNat + 184 := hBOff 184 (by decide)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hBOff 40 (by decide)
  have hB56 : (buf + 56).toNat = buf.toNat + 56 := hBOff 56 (by decide)
  have hB72 : (buf + 72).toNat = buf.toNat + 72 := hBOff 72 (by decide)
  have hB128 : (buf + 128).toNat = buf.toNat + 128 := hBOff 128 (by decide)
  have hB128Eq : (buf + 72) + 56 = buf + 128 := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl
                                 omega), hB72, hB128]
    rfl
  have hB56Eq : (buf + 40) + 16 = buf + 56 := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl
                                 omega), hB40, hB56]
    rfl
  obtain ⟨hT1, hF1, hOp1, hNP1, hFS1, hFE1⟩ := payload4_ok_and_span (by omega) hPay
  obtain ⟨hT2, hF2⟩ := writeMeta_writes_span (p := buf + 40) (lo := buf.toNat + 40)
    (hi := buf.toNat + 56) (by omega) (by omega) (by omega) s1 () s2 hM1
  rw [hB56Eq] at hM2
  obtain ⟨hT3, hF3⟩ := writeMeta_writes_span (p := buf + 56) (lo := buf.toNat + 56)
    (hi := buf.toNat + 72) (by omega) (by omega) (by omega) s2 () s3 hM2
  obtain ⟨hT4, hF4, hL0, hD0, hP0, hO0⟩ := writeAccountInfo_ok_and_span (by omega) hI1
  rw [hB128Eq] at hI2
  obtain ⟨hT5, hF5, hL1, hD1, hP1, hO1⟩ := writeAccountInfo_ok_and_span (by omega) hI2
  obtain ⟨hT6, hF6, hMl6, hDp6, hDl6⟩ := writeInstruction_ok_and_span (by omega) hIx
  obtain ⟨hT7, hF7⟩ := hSeedsSpan s6 signersArr s7 hSd
  have hTr7 : s7.cpiTrace = [] := by
    rw [hT7, hT6, hT5, hT4, hT3, hT2, hT1]
    exact hTr0
  have hEq76 : ∀ x : UInt64, x.toNat < buf.toNat + 208 → s7.mem x = s6.mem x := fun x hx =>
    hF7 x (Or.inl hx)
  have hEq65 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → s6.mem x = s5.mem x := fun x hx =>
    hF6 x (Or.inr hx)
  have hEq54 : ∀ x : UInt64, (x.toNat < buf.toNat + 128 ∨ buf.toNat + 184 ≤ x.toNat) →
      s5.mem x = s4.mem x := fun x hx => hF5 x (by omega)
  have hEq41 : ∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → s4.mem x = s1.mem x := fun x hx =>
    (hF4 x (Or.inr (by omega))).trans ((hF3 x (Or.inr (by omega))).trans (hF2 x (Or.inr (by omega))))
  have hEq40 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s4.mem x = s.mem x := fun x hx =>
    (hEq41 x (by omega)).trans (hF1 x (Or.inr (by omega)))
  have hEq30 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx =>
    (hF3 x (Or.inr (by omega))).trans ((hF2 x (Or.inr (by omega))).trans (hF1 x (Or.inr (by omega))))
  have h7U64 : ∀ (off : Nat), off + 8 ≤ 40 → s7.readU64 (buf + UInt64.ofNat off) =
      s6.readU64 (buf + UInt64.ofNat off) := fun off ho =>
    readU64_eq_of_inSpanNat (by rw [hBOff (UInt64.ofNat off) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                                                 omega)]
                                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                omega) fun x hx => by
      unfold inSpanNat at hx
      rw [hBOff (UInt64.ofNat off) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                                       omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hx
      exact hEq76 x (by omega)
  have h7Pay : ∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → x.toNat < buf.toNat + 202 →
      s7.mem x = s1.mem x := fun x h1 h2 =>
    (hEq76 x (by omega)).trans ((hEq65 x (by omega)).trans
      ((hEq54 x (Or.inr h1)).trans (hEq41 x h1)))
  have h7Info0 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 →
      s7.readU64 (buf + 72 + off) = s4.readU64 (buf + 72 + off) := fun off ho => by
    have hPO : (buf + 72 + off).toNat = buf.toNat + 72 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hB72]
    exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact (hEq76 x (by omega)).trans ((hEq65 x (by omega)).trans (hEq54 x (Or.inl (by omega))))
  have h7Info1 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 →
      s7.readU64 (buf + 128 + off) = s5.readU64 (buf + 128 + off) := fun off ho => by
    have hPO : (buf + 128 + off).toNat = buf.toNat + 128 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hB128]
    exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact (hEq76 x (by omega)).trans (hEq65 x (by omega))
  have hMktDL : s7.readU64 (buf + 72 + 16) = s.readU64 (mkt + ABI.accDataLenOffset) := by
    rw [h7Info0 16 (by decide), hD0]
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hM80 : (mkt + ABI.accDataLenOffset).toNat = mkt.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hEq30 x (by omega)
  have hPdaDL : s7.readU64 (buf + 128 + 16) = s.readU64 (pda + ABI.accDataLenOffset) := by
    rw [h7Info1 16 (by decide), hD1]
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (pda + ABI.accDataLenOffset).toNat = pda.toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hEq40 x (by omega)
  have hPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hAccL : (mkt + ABI.accLamportsOffset).toNat = mkt.toNat + 72 :=
    u64_add_toNat_noWrap (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  have hAccD := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have hAccO := ownerPtr_toNat_of_lt (a := mkt) (by omega)
  have hPdaL : (pda + ABI.accLamportsOffset).toNat = pda.toNat + 72 :=
    u64_add_toNat_noWrap (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  have hPdaD := dataPtr_toNat_of_lt (a := pda) (by omega)
  have hPdaO := ownerPtr_toNat_of_lt (a := pda) (by omega)
  have hB185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
    rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl
                                 omega), hB184]
    rfl
  have hB193 : (buf + 184 + 9).toNat = buf.toNat + 193 := by
    rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl
                                 omega), hB184]
    rfl
  have hB194 : (buf + 184 + 10).toNat = buf.toNat + 194 := by
    rw [u64_add_toNat_noWrap (by have : (10 : UInt64).toNat = 10 := rfl
                                 omega), hB184]
    rfl
  obtain ⟨inv, hTr, hMl, hDl, hDp, hOp, hNP, hFS, hFE, _⟩ :=
    sysInvokeSignedC_updateOracle_ok hBufHi rfl hTr7
      ((h7U64 16 (by decide)).trans hMl6)
      ((h7U64 24 (by decide)).trans hDp6)
      ((h7U64 32 (by decide)).trans hDl6)
      ((h7Pay (buf + 184) (by omega) (by omega)).trans hOp1)
      ((readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact h7Pay x (by omega) (by omega)).trans hNP1)
      ((h7Pay (buf + 184 + 9) (by omega) (by omega)).trans hFS1)
      ((readU64_eq_of_inSpanNat (by omega) fun x hx => by
        unfold inSpanNat at hx
        exact h7Pay x (by omega) (by omega)).trans hFE1)
      ⟨by rw [h7Info0 8 (by decide), hL0]
          omega,
       by rw [h7Info0 8 (by decide), hL0]
          omega,
       by rw [h7Info0 32 (by decide), hO0]
          omega,
       by rw [h7Info0 32 (by decide), hO0]
          omega,
       by rw [h7Info0 24 (by decide), hP0]
          omega,
       by rw [hMktDL]
          omega,
       by rw [h7Info0 24 (by decide), hP0, hMktDL]
          omega⟩
      ⟨by rw [h7Info1 8 (by decide), hL1]
          omega,
       by rw [h7Info1 8 (by decide), hL1]
          omega,
       by rw [h7Info1 32 (by decide), hO1]
          omega,
       by rw [h7Info1 32 (by decide), hO1]
          omega,
       by rw [h7Info1 24 (by decide), hP1]
          omega,
       by rw [hPdaDL]
          omega,
       by rw [h7Info1 24 (by decide), hP1, hPdaDL]
          omega⟩
      hCall rfl
  exact ⟨inv, hTr, hMl, hDl, hDp, hBufHi, hOp, hNP, hFS, hFE⟩

theorem ewo_cpiUpdateOracle_ok_payload
    {cfg mkt ewoPda percProg : AccountView} {nextMark : UInt64} {bump : UInt8}
    {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ ewoPda.toNat)
    (hPdaNW : ewoPda.toNat + 88 + (s.readU64 (ewoPda + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hOk : cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump s = .ok () u) :
    ∃ inv,
      u.cpiTrace = [inv] ∧ inv.metasLen = 2 ∧ inv.dataLen = 18 ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      u.readU8 inv.dataPtr = IxOp.updateOracle ∧
      u.readU64 (inv.dataPtr + 1) = nextMark ∧
      u.readU8 (inv.dataPtr + 9) = 0 ∧
      u.readU64 (inv.dataPtr + 10) = 0 := by
  have hBufN : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSbuf : ((s.stackSp - 280) + 208).toNat = (s.stackSp - 280).toNat + 208 :=
    u64_add_toNat_noWrap (by have : (208 : UInt64).toNat = 208 := rfl
                             omega)
  have hA : (((s.stackSp - 280) + 208) + 8).toNat = (s.stackSp - 280).toNat + 216 := by
    rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl
                                 omega), hSbuf]
    rfl
  have hB : (((s.stackSp - 280) + 208) + 56).toNat = (s.stackSp - 280).toNat + 264 := by
    rw [u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl
                                 omega), hSbuf]
    rfl
  have hSeeds : WritesStackSpan ((s.stackSp - 280).toNat + 208) ((s.stackSp - 280).toNat + 280)
      (writeEwoPdaSeeds ((s.stackSp - 280) + 208) (keyPtr cfg) bump) := by
    unfold writeEwoPdaSeeds
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.pure _
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  unfold cpiUpdateOracle at hOk
  exact updateOracleCpi_generic_ok_payload
    (seedsFn := fun sbuf => writeEwoPdaSeeds sbuf (keyPtr cfg) bump)
    hSpLo hSpHi hTr0 hMktAcc hMktNW hPdaAcc hPdaNW hSeeds (by simpa only [hAssoc] using hOk)

theorem oa_invokeOracleUpdate_ok_payload
    {adp mkt oracPda percProg : AccountView} {newP fundE6 : UInt64} {fundSign : UInt8}
    {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ oracPda.toNat)
    (hPdaNW : oracPda.toNat + 88 + (s.readU64 (oracPda + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hOk : invokeOracleUpdate adp mkt oracPda percProg newP fundSign fundE6 s = .ok () u) :
    ∃ inv,
      u.cpiTrace = [inv] ∧ inv.metasLen = 2 ∧ inv.dataLen = 18 ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      u.readU8 inv.dataPtr = IxOp.updateOracle ∧
      u.readU64 (inv.dataPtr + 1) = newP ∧
      u.readU8 (inv.dataPtr + 9) = fundSign ∧
      u.readU64 (inv.dataPtr + 10) = fundE6 := by
  have hBufN : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSbuf : ((s.stackSp - 280) + 208).toNat = (s.stackSp - 280).toNat + 208 :=
    u64_add_toNat_noWrap (by have : (208 : UInt64).toNat = 208 := rfl
                             omega)
  have hA : (((s.stackSp - 280) + 208) + 8).toNat = (s.stackSp - 280).toNat + 216 := by
    rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl
                                 omega), hSbuf]
    rfl
  have hB : (((s.stackSp - 280) + 208) + 56).toNat = (s.stackSp - 280).toNat + 264 := by
    rw [u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl
                                 omega), hSbuf]
    rfl
  have hSeeds : WritesStackSpan ((s.stackSp - 280).toNat + 208) ((s.stackSp - 280).toNat + 280)
      (do
        let bump ← loadU8 (dataPtr adp) AdpOff.pdaBump
        writeOracPdaSeeds ((s.stackSp - 280) + 208) (keyPtr adp) bump) := by
    refine WritesStackSpan.bind (WritesStackSpan.of_pure fun _ => ⟨_, rfl⟩) fun bump => ?_
    unfold writeOracPdaSeeds
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st32 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.pure _
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  unfold invokeOracleUpdate at hOk
  exact updateOracleCpi_generic_ok_payload
    (seedsFn := fun sbuf => do
      let bump ← loadU8 (dataPtr adp) AdpOff.pdaBump
      writeOracPdaSeeds sbuf (keyPtr adp) bump)
    hSpLo hSpHi hTr0 hMktAcc hMktNW hPdaAcc hPdaNW hSeeds (by simpa only [hAssoc] using hOk)

/-! ### Shared State-Preservation Helpers (`StateEq`, `parseOracleFeed_state_eq`) -/

@[irreducible] def StateEq {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, m s = .ok a u → u = s

theorem StateEq.pure {α : Type} (a : α) : StateEq (Pure.pure a : SolanaM α) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.fail {α : Type} (e : UInt64) : StateEq (SolanaM.fail e : SolanaM α) := by
  unfold StateEq
  intro _ _ _ h
  cases h

theorem StateEq.require (c : Bool) (e : UInt64) : StateEq (SolanaM.require c e) := by
  unfold StateEq
  intro _ _ _ h
  cases c
  · cases h
  · cases h
    rfl

theorem StateEq.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hm : StateEq m) (hk : ∀ a, StateEq (k a)) : StateEq (m >>= k) := by
  unfold StateEq at hm hk ⊢
  intro s b u h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  exact (hk a s1 b u h2).trans (hm s a s1 h1)

theorem StateEq.ite {α : Type} {p : Prop} [Decidable p] {t f : SolanaM α}
    (ht : StateEq t) (hf : StateEq f) : StateEq (if p then t else f) := by
  split
  · exact ht
  · exact hf

theorem StateEq.loadU8 (p o : Ptr) : StateEq (loadU8 p o) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.loadU16 (p o : Ptr) : StateEq (loadU16 p o) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.loadU32 (p o : Ptr) : StateEq (loadU32 p o) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.loadU64 (p o : Ptr) : StateEq (loadU64 p o) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.dataLen (v : AccountView) : StateEq (AccountView.dataLen v) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.rawLoadU64 (p : Ptr) : StateEq (rawLoadU64 p) := by
  unfold StateEq
  intro _ _ _ h
  cases h
  rfl

theorem StateEq.elim {α : Type} {m : SolanaM α} (hm : StateEq m)
    {s u : SvmState} {a : α} (h : m s = .ok a u) : u = s := by
  unfold StateEq at hm
  exact hm s a u h

theorem StateEq.pubkeyEq (a b : Ptr) : StateEq (pubkeyEq a b) := by
  unfold LeanSVM.pubkeyEq
  refine StateEq.bind (StateEq.rawLoadU64 _) fun _ => StateEq.bind (StateEq.rawLoadU64 _) fun _ =>
    StateEq.ite (StateEq.pure _)
      (StateEq.bind (StateEq.rawLoadU64 _) fun _ => StateEq.bind (StateEq.rawLoadU64 _) fun _ =>
        StateEq.ite (StateEq.pure _)
          (StateEq.bind (StateEq.rawLoadU64 _) fun _ => StateEq.bind (StateEq.rawLoadU64 _) fun _ =>
            StateEq.ite (StateEq.pure _)
              (StateEq.bind (StateEq.rawLoadU64 _) fun _ => StateEq.bind (StateEq.rawLoadU64 _) fun _ =>
                StateEq.pure _)))

theorem StateEq.mulDiv64 (a b d : UInt64) : StateEq (LeanSVM.Math.mulDiv64 a b d) := by
  unfold StateEq
  intro s r u h
  exact ((LeanSVM.Math.mulDiv64_ok_iff ..).mp h).2.2

private theorem stateEq_divU128By64 (hi lo d : UInt64) :
    StateEq (OracleAdapter.divU128By64 hi lo d) := by
  unfold OracleAdapter.divU128By64
  refine StateEq.bind (StateEq.require _ _) fun _ => StateEq.ite (StateEq.pure _) ?_
  exact StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _

private theorem stateEq_divU128By64Ceil (hi lo d : UInt64) :
    StateEq (OracleAdapter.divU128By64Ceil hi lo d) := by
  unfold OracleAdapter.divU128By64Ceil
  refine StateEq.bind (stateEq_divU128By64 _ _ _) fun _ => StateEq.ite (StateEq.pure _) ?_
  exact StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _

private theorem stateEq_scaleU64ToE6 (val negExp : UInt64) :
    StateEq (OracleAdapter.scaleU64ToE6 val negExp) := by
  unfold OracleAdapter.scaleU64ToE6
  refine StateEq.bind (StateEq.require _ _) fun _ => StateEq.ite (StateEq.pure _) ?_
  refine StateEq.ite (StateEq.pure _) ?_
  exact StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _

private theorem stateEq_scaleU64ToE6Ceil (val negExp : UInt64) :
    StateEq (OracleAdapter.scaleU64ToE6Ceil val negExp) := by
  unfold OracleAdapter.scaleU64ToE6Ceil
  refine StateEq.bind (StateEq.require _ _) fun _ => StateEq.ite (StateEq.pure _) ?_
  exact stateEq_scaleU64ToE6 _ _

private theorem stateEq_scaleU128ToE6 (hi lo dec : UInt64) :
    StateEq (OracleAdapter.scaleU128ToE6 hi lo dec) := by
  unfold OracleAdapter.scaleU128ToE6
  refine StateEq.bind (StateEq.require _ _) fun _ => StateEq.ite ?_ ?_
  · refine StateEq.ite ?_ (stateEq_divU128By64 _ _ _)
    exact StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _
  · exact StateEq.bind (StateEq.require _ _) fun _ => stateEq_scaleU64ToE6 _ _

theorem parseOracleFeed_state_eq
    (feed : AccountView) (kP oP fP : Ptr) (ft : UInt8) (pin allowStale : Bool)
    (maxAge curSlot curTs : UInt64) :
    StateEq (OracleAdapter.parseOracleFeed feed kP oP fP ft pin allowStale maxAge curSlot curTs) := by
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  refine StateEq.bind (StateEq.pubkeyEq _ _) fun _ =>
    StateEq.bind (StateEq.require _ _) fun _ =>
    StateEq.bind (StateEq.pubkeyEq _ _) fun _ =>
    StateEq.bind (StateEq.require _ _) fun _ =>
    StateEq.bind (StateEq.dataLen _) fun _ => ?_
  split
  · refine StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.loadU32 _ _) fun _ =>
      StateEq.bind (StateEq.require _ _) fun _ =>
      StateEq.bind (StateEq.loadU64 _ _) fun _ =>
      StateEq.bind (StateEq.loadU64 _ _) fun _ =>
      StateEq.bind (StateEq.loadU64 _ _) fun _ =>
      StateEq.ite (StateEq.ite (StateEq.pure _) (StateEq.fail _))
        (StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _)
  · split
    · refine StateEq.bind (StateEq.require _ _) fun _ =>
        StateEq.bind (StateEq.loadU64 _ _) fun _ =>
        StateEq.bind (StateEq.require _ _) fun _ =>
        StateEq.bind (StateEq.loadU8 _ _) fun _ =>
        StateEq.bind (StateEq.require _ _) fun _ => ?_
      have hRest : StateEq (do
          let rawPrice ← loadU64 (dataPtr feed) PythOff.price
          let rawConf  ← loadU64 (dataPtr feed) PythOff.conf
          let rawExpo  ← loadU32 (dataPtr feed) PythOff.expo
          let pubTime  ← loadU64 (dataPtr feed) PythOff.publishTime
          let postSlot ← loadU64 (dataPtr feed) PythOff.postedSlot
          SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OErr.badFeedFormat
          let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
                       ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
                        (pubTime > curTs && (pubTime - curTs) <= 30)) &&
                       postSlot <= curSlot
          if !fresh then
            if allowStale then return (0, 0)
            else SolanaM.fail OErr.feedStale
          if (rawExpo &&& 0x80000000) != 0 then
            let negExp := (0 - rawExpo).toUInt64
            let pE6 ← scaleU64ToE6 rawPrice negExp
            let cE6 ← scaleU64ToE6Ceil rawConf negExp
            SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            return (pE6, cE6)
          else
            let posExp := rawExpo.toUInt64
            SolanaM.require (posExp <= 6) OErr.badFeedFormat
            let mult := pow10Loop 1 (posExp + 6)
            let pE6 := rawPrice * mult
            let cE6 := rawConf  * mult
            SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
            SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
            return (pE6, cE6)) :=
        StateEq.bind (StateEq.loadU64 _ _) fun _ =>
        StateEq.bind (StateEq.loadU64 _ _) fun _ =>
        StateEq.bind (StateEq.loadU32 _ _) fun _ =>
        StateEq.bind (StateEq.loadU64 _ _) fun _ =>
        StateEq.bind (StateEq.loadU64 _ _) fun _ =>
        StateEq.bind (StateEq.require _ _) fun _ =>
        StateEq.ite
          (StateEq.ite (StateEq.pure _) (StateEq.fail _))
          (StateEq.ite
            (StateEq.bind (stateEq_scaleU64ToE6 _ _) fun _ =>
              StateEq.bind (stateEq_scaleU64ToE6Ceil _ _) fun _ =>
              StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _)
            (StateEq.bind (StateEq.require _ _) fun _ =>
              StateEq.bind (StateEq.require _ _) fun _ =>
              StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _))
      split
      · exact StateEq.bind (StateEq.pubkeyEq _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ => hRest
      · exact hRest
    · split
      · refine StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.bind (StateEq.loadU64 _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.bind (StateEq.loadU8 _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.bind (StateEq.loadU8 _ _) fun _ =>
          StateEq.bind (StateEq.loadU32 _ _) fun _ =>
          StateEq.bind (StateEq.loadU32 _ _) fun _ =>
          StateEq.bind (StateEq.loadU32 _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.bind (StateEq.loadU64 _ _) fun _ =>
          StateEq.bind (StateEq.loadU64 _ _) fun _ =>
          StateEq.bind (StateEq.loadU64 _ _) fun _ =>
          StateEq.bind (StateEq.require _ _) fun _ =>
          StateEq.ite (StateEq.ite (StateEq.pure _) (StateEq.fail _))
            (StateEq.bind (stateEq_scaleU128ToE6 _ _ _) fun _ =>
              StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _)
      · split
        · refine StateEq.bind (StateEq.require _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.require _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.loadU8 _ _) fun _ =>
            StateEq.bind (StateEq.loadU64 _ _) fun _ =>
            StateEq.bind (StateEq.require _ _) fun _ =>
            StateEq.bind (StateEq.require _ _) fun _ =>
            StateEq.bind (StateEq.require _ _) fun _ =>
            StateEq.ite (StateEq.ite (StateEq.pure _) (StateEq.fail _))
              (StateEq.bind (stateEq_divU128By64 _ _ _) fun _ =>
                StateEq.bind (stateEq_divU128By64Ceil _ _ _) fun _ =>
                StateEq.bind (StateEq.require _ _) fun _ => StateEq.pure _)
        · exact StateEq.fail _

end Percolator.Oracles.Proofs
