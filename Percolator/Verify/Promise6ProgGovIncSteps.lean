/-
  Percolator.Verify.Promise6ProgGovIncSteps — Compiled `GovernanceModule` & `IncentivesModule` pure
  footprints and direct `CoreRely` discharge (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgCompanionKit
import LeanSVM.Verify.Footprint
import Percolator.GovernanceModule
import Percolator.IncentivesModule

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgGovIncSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit

/-! ## 1. Shared `ActFrame` helpers for `GovernanceModule` and `IncentivesModule` -/

theorem govClock_act {W : Ptr → Prop} : ActFrame W 40 LeanSVM.getClockSlot := by
  intro s r t hr e
  unfold LeanSVM.getClockSlot at e
  exact (ActFrame.clockWrap (W := W) (fun buf rc =>
    PureM.bind (SvmPeel.PureOp.pureM (m := SolanaM.require (rc == 0) Err.unsupportedSysvar)) fun _ =>
      SvmPeel.PureOp.pureM (m := rawLoadU64 buf))) s r t hr (by simpa only [bind_assoc, getClock] using e)

private theorem tryFindPda_cfg {sPtr sLen pid addr bump : Ptr} {s t : SvmState} {rc : UInt64}
    (hRun : LeanSVM.tryFindProgramAddress sPtr sLen pid addr bump s = .ok rc t) : CfgEq s t := by
  unfold LeanSVM.tryFindProgramAddress sysTryFindProgramAddress at hRun
  by_cases hBad : (pid == 0 || sLen > MAX_PDA_SEEDS || (sLen != 0 && (sPtr == 0 || sPtr.toNat % 8 != 0))) = true
  · rw [hBad] at hRun
    cases hRun
  · rw [Bool.eq_false_iff.mpr hBad] at hRun
    simp only [Bool.false_eq_true, ↓reduceIte] at hRun
    cases hDec : decodeSignerSeedGroup s.mem sPtr sLen.toNat with
    | none =>
      rw [hDec] at hRun
      cases hRun
    | some seedBytes =>
      rw [hDec] at hRun
      by_cases hMax : (sLen == MAX_PDA_SEEDS) = true
      · simp only [hMax, ↓reduceIte] at hRun
        cases hRun
        exact CfgEq.refl _
      · simp only [Bool.eq_false_iff.mpr hMax, Bool.false_eq_true, ↓reduceIte] at hRun
        unfold tryFindPdaDecoded at hRun
        dsimp only at hRun
        cases hF : tryFindPda seedBytes (s.readBytes pid 32) with
        | none =>
          rw [hF] at hRun
          unfold applyPdaResult at hRun
          cases hRun
          exact CfgEq.refl _
        | some p =>
          cases p with
          | mk digest b =>
            rw [hF] at hRun
            unfold applyPdaResult at hRun
            by_cases hOv : (addr == 0 || bump == 0 ||
                (decide (addr.toNat ≤ bump.toNat) && decide (bump.toNat < addr.toNat + 32))) = true
            · simp only [hOv, ↓reduceIte] at hRun
              cases hRun
            · simp only [Bool.eq_false_iff.mpr hOv, Bool.false_eq_true, ↓reduceIte] at hRun
              cases hRun
              exact (CfgEq.refl _).trans (CfgEq.writeBytes (s.writeU8 bump b) addr digest)

private theorem derivePda_act {W : Ptr → Prop} {tag : UInt32} {k1 k2 k2Len pid : Ptr} :
    ActFrame W 104 (Percolator.GovernanceModule.derivePda tag k1 k2 k2Len pid) := by
  intro s r t hr h
  unfold Percolator.GovernanceModule.derivePda at h
  obtain ⟨buf, s1, hAlloc, h1⟩ := (bind_ok_iff ..).mp h
  have hAl : ((104 + 7 : UInt64) &&& 0xfffffffffffffff8) = 104 := by decide
  have hBuf : buf = s.stackSp - 104 ∧ s1 = { s with stackSp := s.stackSp - 104 } := by
    unfold stackAlloc rawStackAlloc at hAlloc
    rw [hAl] at hAlloc
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hBuf
  have hSpLt := s.stackSp.toNat_lt
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hSub : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 := MathAuto.toNat_sub_eq (by omega)
  obtain ⟨_, s2, hW0, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hW1, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, s4, hW2, h4⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨_, s5, hW3, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨_, s6, hW4, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨_, s7, hW5, h7⟩ := (bind_ok_iff ..).mp h6
  obtain ⟨_, s8, hW6, h8⟩ := (bind_ok_iff ..).mp h7
  obtain ⟨_, s9, hW7, h9⟩ := (bind_ok_iff ..).mp h8
  obtain ⟨_, s10, hW8, h10⟩ := (bind_ok_iff ..).mp h9
  obtain ⟨rc, s11, hTry, h11⟩ := (bind_ok_iff ..).mp h10
  obtain ⟨_, s12, hReq, h12⟩ := (bind_ok_iff ..).mp h11
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h12
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq
  have hAdd : ∀ c : UInt64, c.toNat ≤ 72 → (s.stackSp - 104 + c).toNat = s.stackSp.toNat - 104 + c.toNat :=
    fun c hc => (u64_add_toNat_noWrap (by omega)).trans (by rw [hSub])
  have hStep64 : ∀ {u v : SvmState} {c val : UInt64}, c.toNat ≤ 64 →
      storeU64 (s.stackSp - 104) c val u = .ok () v →
      (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → v.mem x = u.mem x) ∧
      v.stackSp = u.stackSp ∧ v.slot = u.slot ∧ CfgEq u v := fun {u v c val} hc hW => by
    unfold storeU64 at hW
    cases hW
    have hAc := hAdd c (by omega)
    refine ⟨fun x hx => mem_writeU64_outside_span u (s.stackSp - 104 + c) x val (by omega) (fun hin => by
      unfold inSpan at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega), writeU64_stackSp .., writeU64_slot .., CfgEq.refl _⟩
  have hStep32 : ∀ {u v : SvmState} {val : UInt32},
      storeU32 (s.stackSp - 104) 0 val u = .ok () v →
      (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → v.mem x = u.mem x) ∧
      v.stackSp = u.stackSp ∧ v.slot = u.slot ∧ CfgEq u v := fun {u v val} hW => by
    unfold storeU32 at hW
    cases hW
    have hA0 := hAdd 0 (by decide)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    refine ⟨fun x hx => mem_writeU32_outside u (s.stackSp - 104 + 0) x val (by omega) (fun hin => by
      unfold inSpan at hin
      have : (4 : UInt64).toNat = 4 := rfl
      omega), writeU32_stackSp .., writeU32_slot .., CfgEq.refl _⟩
  have p0 := hStep32 hW0
  have p1 := hStep64 (by decide) hW1
  have p2 := hStep64 (by decide) hW2
  have p3 := hStep64 (by decide) hW3
  have p4 := hStep64 (by decide) hW4
  have p5 := hStep64 (by decide) hW5
  have p6 := hStep64 (by decide) hW6
  have p7 := hStep64 (by decide) hW7
  have p8 := hStep64 (by decide) hW8
  have hSp10 : s10.stackSp = s.stackSp - 104 :=
    p8.2.1.trans (p7.2.1.trans (p6.2.1.trans (p5.2.1.trans (p4.2.1.trans
      (p3.2.1.trans (p2.2.1.trans (p1.2.1.trans p0.2.1)))))))
  have hSl10 : s10.slot = s.slot :=
    p8.2.2.1.trans (p7.2.2.1.trans (p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans
      (p3.2.2.1.trans (p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1)))))))
  have hCfg10 : CfgEq s s10 :=
    (CfgEq.refl _).trans (p0.2.2.2.trans (p1.2.2.2.trans (p2.2.2.2.trans (p3.2.2.2.trans
      (p4.2.2.2.trans (p5.2.2.2.trans (p6.2.2.2.trans (p7.2.2.2.trans p8.2.2.2))))))))
  have hMem10 : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → s10.mem x = s.mem x := fun x hx =>
    (p8.1 x hx).trans ((p7.1 x hx).trans ((p6.1 x hx).trans ((p5.1 x hx).trans
      ((p4.1 x hx).trans ((p3.1 x hx).trans ((p2.1 x hx).trans ((p1.1 x hx).trans (p0.1 x hx))))))))
  have hTrySp : t.stackSp = s10.stackSp :=
    tryFindProgramAddress_preservesStackSp (s.stackSp - 104 + 8) 3 pid (s.stackSp - 104 + 72) (s.stackSp - 104 + 4)
      s10 rc t hTry
  have hTrySl : t.slot = s10.slot :=
    (tryFindProgramAddress_preservesMeta (s.stackSp - 104 + 8) 3 pid (s.stackSp - 104 + 72) (s.stackSp - 104 + 4)
      s10 rc t hTry).1
  have hTryW := WritesWithin.tryFindProgramAddress (s.stackSp - 104 + 8) 3 pid (s.stackSp - 104 + 72)
    (s.stackSp - 104 + 4) (by
      have := hAdd 72 (by decide)
      have : (72 : UInt64).toNat = 72 := rfl
      omega) s10 rc t hTry
  have hTsp : t.stackSp = s.stackSp - 104 := hTrySp.trans hSp10
  refine ⟨⟨fun x hx => ?_, ⟨by
    rw [hTsp]
    omega, by
    rw [hTsp]
    omega⟩, hTrySl.trans hSl10⟩, hCfg10.trans (tryFindPda_cfg hTry)⟩
  have hGe : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (.inl hlt)
  rw [hTryW x (by
    rintro (h72 | h4)
    · unfold inSpan at h72
      have := hAdd 72 (by decide)
      have : (72 : UInt64).toNat = 72 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      omega
    · unfold inSpan at h4
      have := hAdd 4 (by decide)
      have : (4 : UInt64).toNat = 4 := rfl
      have : (1 : UInt64).toNat = 1 := rfl
      omega)]
  exact hMem10 x hGe

theorem checkPdaKey_act {W : Ptr → Prop} {acc : AccountView} {pid : Ptr}
    {tag : UInt32} {k1 k2 k2Len : Ptr} :
    ActFrame W 104 (Percolator.GovernanceModule.checkPdaKey acc pid tag k1 k2 k2Len) := by
  intro s r t hr h
  unfold Percolator.GovernanceModule.checkPdaKey at h
  obtain ⟨buf, s1, hDer, h1⟩ := (bind_ok_iff ..).mp h
  have pDer := derivePda_act (W := W) s buf s1 hr hDer
  obtain ⟨eq, s2, hEq, h2⟩ := (bind_ok_iff ..).mp h1
  rw [PureM.pubkeyEq _ _ s1 eq s2 hEq] at h2
  rw [PureM.require _ _ s1 r t h2]
  exact pDer

theorem checkRec_props {acc : AccountView} {pid sz : Ptr} {mag : UInt32} {s t : SvmState}
    (h : Percolator.GovernanceModule.checkRec acc pid sz mag s = .ok () t) :
    t = s ∧ s.readU8 acc = ABI.nonDupMarker ∧
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz := by
  unfold Percolator.GovernanceModule.checkRec AccountView.requireNonDup at h
  svm_symexec h
  exact ⟨hpost, by assumption, by assumption, by assumption⟩

theorem checkSized_props {acc : AccountView} {pid sz : Ptr} {s t : SvmState}
    (h : Percolator.GovernanceModule.checkSized acc pid sz s = .ok () t) :
    t = s ∧ s.readU8 acc = ABI.nonDupMarker ∧
      readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz := by
  unfold Percolator.GovernanceModule.checkSized AccountView.requireNonDup at h
  svm_symexec h
  exact ⟨hpost, by assumption, by assumption, by assumption⟩

private theorem checkTokenProg_act {W : Ptr → Prop} {tok : AccountView} :
    ActFrame W 0 (LeanSVM.CPI.checkTokenProg tok) := by
  intro s r t _ h
  unfold LeanSVM.CPI.checkTokenProg at h
  svm_symexec h
  subst hpost
  exact ActPost.refl W 0 t

private theorem checkSplMint_act {W : Ptr → Prop} {mint tok : AccountView} :
    ActFrame W 0 (Percolator.GovernanceModule.checkSplMint mint tok) := by
  intro s r t _ h
  unfold Percolator.GovernanceModule.checkSplMint AccountView.requireNonDup at h
  svm_symexec h
  subst hpost
  exact ActPost.refl W 0 t

private theorem checkSplAccount_act {W : Ptr → Prop} {acc tok mint owner : Ptr} :
    ActFrame W 0 (Percolator.GovernanceModule.checkSplAccount acc tok mint owner) := by
  intro s r t _ h
  unfold Percolator.GovernanceModule.checkSplAccount Percolator.GovernanceModule.checkUserSplAccount
    AccountView.requireNonDup at h
  svm_symexec h
  subst hpost
  exact ActPost.refl W 0 t

private theorem own_of_act_c {k : Nat} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {m : SolanaM Unit} {s t : SvmState} {i : Nat} {sz : UInt64}
    (hi : i < accs.length) (nd : (accs[i]'hi).isDup = false)
    (hOwn : readPubkey s (AccountView.ownerPtr (accPtr input accs i)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSz : s.readU64 (accPtr input accs i + ABI.accDataLenOffset) = sz)
    (hr : k ≤ s.stackSp.toNat) (hRun : m s = .ok () t)
    (hAct : ActFrame (Rec (AccountView.dataPtr (accPtr input accs i)) sz.toNat) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr hRun).toSymFrame.weaken fun _ hx => ⟨i, hi, nd, hOwn, hSz.symm ▸ Rec.iff_sub.mp hx⟩

private theorem own2_of_act_c {k : Nat} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {m : SolanaM Unit} {s t : SvmState} {i j : Nat} {szi szj : UInt64}
    (hi : i < accs.length) (ndi : (accs[i]'hi).isDup = false)
    (hOi : readPubkey s (AccountView.ownerPtr (accPtr input accs i)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSi : s.readU64 (accPtr input accs i + ABI.accDataLenOffset) = szi)
    (hj : j < accs.length) (ndj : (accs[j]'hj).isDup = false)
    (hOj : readPubkey s (AccountView.ownerPtr (accPtr input accs j)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSj : s.readU64 (accPtr input accs j + ABI.accDataLenOffset) = szj)
    (hr : k ≤ s.stackSp.toNat) (hRun : m s = .ok () t)
    (hAct : ActFrame (fun x => Rec (AccountView.dataPtr (accPtr input accs i)) szi.toNat x ∨
        Rec (AccountView.dataPtr (accPtr input accs j)) szj.toNat x) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr hRun).toSymFrame.weaken fun _ hx => hx.elim
    (fun h => ⟨i, hi, ndi, hOi, hSi.symm ▸ Rec.iff_sub.mp h⟩)
    (fun h => ⟨j, hj, ndj, hOj, hSj.symm ▸ Rec.iff_sub.mp h⟩)

private theorem own3_of_act_c {k : Nat} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {m : SolanaM Unit} {s t : SvmState} {i j l : Nat} {szi szj szl : UInt64}
    (hi : i < accs.length) (ndi : (accs[i]'hi).isDup = false)
    (hOi : readPubkey s (AccountView.ownerPtr (accPtr input accs i)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSi : s.readU64 (accPtr input accs i + ABI.accDataLenOffset) = szi)
    (hj : j < accs.length) (ndj : (accs[j]'hj).isDup = false)
    (hOj : readPubkey s (AccountView.ownerPtr (accPtr input accs j)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSj : s.readU64 (accPtr input accs j + ABI.accDataLenOffset) = szj)
    (hl : l < accs.length) (ndl : (accs[l]'hl).isDup = false)
    (hOl : readPubkey s (AccountView.ownerPtr (accPtr input accs l)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSl : s.readU64 (accPtr input accs l + ABI.accDataLenOffset) = szl)
    (hr : k ≤ s.stackSp.toNat) (hRun : m s = .ok () t)
    (hAct : ActFrame (fun x => Rec (AccountView.dataPtr (accPtr input accs i)) szi.toNat x ∨
        Rec (AccountView.dataPtr (accPtr input accs j)) szj.toNat x ∨
        Rec (AccountView.dataPtr (accPtr input accs l)) szl.toNat x) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr hRun).toSymFrame.weaken fun _ hx => hx.elim
    (fun h => ⟨i, hi, ndi, hOi, hSi.symm ▸ Rec.iff_sub.mp h⟩)
    (fun h => h.elim
      (fun h => ⟨j, hj, ndj, hOj, hSj.symm ▸ Rec.iff_sub.mp h⟩)
      (fun h => ⟨l, hl, ndl, hOl, hSl.symm ▸ Rec.iff_sub.mp h⟩))

theorem slot0_of_ge {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    {n : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {k : Nat}
    (hv : ValidSerializedInput s input accs ixLen)
    (hp : LeanSVM.Input.parseIxOnly input s = .ok (n, a0, ix, pid) s) (hn : k ≤ n.toNat)
    (hnd : s.readU8 a0 = ABI.nonDupMarker) :
    k ≤ accs.length ∧ a0 = accPtr input accs 0 ∧ pid = afterAccsPtr input accs + 8 + ixLen ∧
    ∀ h0 : 0 < accs.length, (accs[0]'h0).isDup = false := by
  rw [hv.parseIxOnly_valid] at hp
  cases hp
  have hle : k ≤ accs.length := by
    have := hv.lenLt64
    have hNat : (UInt64.ofNat accs.length).toNat = accs.length := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
    omega
  exact ⟨hle, rfl, rfl, fun h0 => nonDup_of_marker_on_validInput hv h0 hnd⟩

theorem slot_next_of {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState}
    (i j : Nat) (hij : i + 1 = j) {aNext : AccountView}
    (hv : ValidSerializedInput s input accs ixLen) (hi : i < accs.length)
    (hNx : AccountView.nextCursor (accPtr input accs i) s = .ok aNext s) :
    aNext = accPtr input accs j := by
  subst hij
  rw [hv.nextCursor_at (k := i) hi] at hNx
  cases hNx
  rfl

private theorem act2_s64_1 {p1 p2 : Ptr} {n1 n2 : Nat} {o v : UInt64} (hle : o.toNat + 8 ≤ n1) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x) 0 (storeU64 p1 o v) :=
  ActFrame.storeU64 p1 o v fun _ h => Or.inl (off_rec hle h)
private theorem act2_s64_2 {p1 p2 : Ptr} {n1 n2 : Nat} {o v : UInt64} (hle : o.toNat + 8 ≤ n2) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x) 0 (storeU64 p2 o v) :=
  ActFrame.storeU64 p2 o v fun _ h => Or.inr (off_rec hle h)
private theorem act2_s32_2 {p1 p2 : Ptr} {n1 n2 : Nat} {o : UInt64} {v : UInt32} (hle : o.toNat + 4 ≤ n2) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x) 0 (storeU32 p2 o v) :=
  ActFrame.storeU32 p2 o v fun _ h => Or.inr (off_rec hle h)
private theorem act2_s8_2 {p1 p2 : Ptr} {n1 n2 : Nat} {o : UInt64} {v : UInt8} (hle : o.toNat + 1 ≤ n2) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x) 0 (storeU8 p2 o v) :=
  ActFrame.storeU8 p2 o v fun _ h => Or.inr (off_rec hle h)
private theorem act2_cp_2 {p1 p2 : Ptr} {n1 n2 : Nat} {o src : UInt64} (hle : o.toNat + 32 ≤ n2) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x) 0 (LeanSVM.pubkeyCopy (p2 + o) src) :=
  ActFrame.pubkeyCopy (p2 + o) src fun _ h => Or.inr (off_rec hle h)
private theorem act3_s64_1 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o v : UInt64} (hle : o.toNat + 8 ≤ n1) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (storeU64 p1 o v) :=
  ActFrame.storeU64 p1 o v fun _ h => Or.inl (off_rec hle h)
private theorem act3_s64_2 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o v : UInt64} (hle : o.toNat + 8 ≤ n2) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (storeU64 p2 o v) :=
  ActFrame.storeU64 p2 o v fun _ h => Or.inr (Or.inl (off_rec hle h))
private theorem act3_s64_3 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o v : UInt64} (hle : o.toNat + 8 ≤ n3) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (storeU64 p3 o v) :=
  ActFrame.storeU64 p3 o v fun _ h => Or.inr (Or.inr (off_rec hle h))
private theorem act3_s32_3 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o : UInt64} {v : UInt32} (hle : o.toNat + 4 ≤ n3) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (storeU32 p3 o v) :=
  ActFrame.storeU32 p3 o v fun _ h => Or.inr (Or.inr (off_rec hle h))
private theorem act3_s8_3 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o : UInt64} {v : UInt8} (hle : o.toNat + 1 ≤ n3) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (storeU8 p3 o v) :=
  ActFrame.storeU8 p3 o v fun _ h => Or.inr (Or.inr (off_rec hle h))
private theorem act3_cp_3 {p1 p2 p3 : Ptr} {n1 n2 n3 : Nat} {o src : UInt64} (hle : o.toNat + 32 ≤ n3) :
    ActFrame (fun x => Rec p1 n1 x ∨ Rec p2 n2 x ∨ Rec p3 n3 x) 0 (LeanSVM.pubkeyCopy (p3 + o) src) :=
  ActFrame.pubkeyCopy (p3 + o) src fun _ h => Or.inr (Or.inr (off_rec hle h))

/-! ## 2. `GovernanceModule` pure op footprints & `CoreRely` (Ops 0, 3, 4) -/

theorem gov_op0_foot : HandlerFoot 128 Percolator.GovernanceModule.handleInitGovRealm := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.GovernanceModule.handleInitGovRealm at h
  obtain ⟨⟨n, realm, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  subst hS1
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe4 : 4 ≤ n.toNat := by
    have h4 := (Bool.and_eq_true ..).mp hReqB |>.1
    have : (4 : UInt64).toNat = 4 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using h4)
    omega
  obtain ⟨mint, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  rw [PureM.nextCursor _ _ _ _ hNx1] at h3
  obtain ⟨vault, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  rw [PureM.nextCursor _ _ _ _ hNx2] at h4
  obtain ⟨tok, s5, hNx3, h5⟩ := (bind_ok_iff ..).mp h4
  rw [PureM.nextCursor _ _ _ _ hNx3] at h5
  obtain ⟨_, s6, hRec, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨hS6, hNd0, hOwn0, hSz0⟩ := checkRec_props hRec
  rw [hS6] at h6
  obtain ⟨hlen, e0, ep, nd0⟩ := slot0_of_ge hv hp hGe4 hNd0
  subst e0 ep
  refine own_of_act_c (k := 128) (by omega) (nd0 (by omega)) hOwn0 hSz0 (by omega) h6 ?_
  unfold Percolator.GovernanceModule.GovRealm.set_magic Percolator.GovernanceModule.GovRealm.set_version
    Percolator.GovernanceModule.GovRealm.set_escAuthBump Percolator.GovernanceModule.GovRealm.copy_mint
    Percolator.GovernanceModule.GovRealm.set_votingPeriodSlots
    Percolator.GovernanceModule.GovRealm.set_nextProposalId
    Percolator.GovernanceModule.GovRealm.copy_escrowVault
  apply ActFrame.start
  case h => foot_go [derivePda_act, checkTokenProg_act, checkSplMint_act, checkSplAccount_act]
  case hk => decide

theorem gov_op0_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleInitGovRealm ms sg ix hCpi) :=
  coreRely_of_foot gov_op0_foot (by decide) hNe hSys hSpl hB live

theorem gov_op3_foot : HandlerFoot 128 Percolator.GovernanceModule.handleCreateProposal := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.GovernanceModule.handleCreateProposal at h
  obtain ⟨⟨n, realm, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  subst hS1
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe3 : 3 ≤ n.toNat := by
    have h3 := (Bool.and_eq_true ..).mp hReqB |>.1
    have : (3 : UInt64).toNat = 3 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using h3)
    omega
  obtain ⟨prop, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 := PureM.nextCursor _ _ _ _ hNx1
  rw [hS3] at h3 hNx1
  obtain ⟨mint, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  rw [PureM.nextCursor _ _ _ _ hNx2] at h4
  obtain ⟨_, s5, hRec0, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨hS5, hNd0, hOwn0, hSz0⟩ := checkRec_props hRec0
  rw [hS5] at h5
  obtain ⟨_, s6, hRec1, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨hS6, hNd1, hOwn1, hSz1⟩ := checkSized_props hRec1
  rw [hS6] at h6
  obtain ⟨hlen, e0, ep, nd0⟩ := slot0_of_ge hv hp hGe3 hNd0
  subst e0 ep
  have e1 := slot_next_of 0 1 rfl hv (by omega) hNx1
  subst e1
  have nd1 : (accs[1]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hNd1
  refine own2_of_act_c (k := 128) (by omega) (nd0 (by omega)) hOwn0 hSz0 (by omega) nd1 hOwn1 hSz1 (by omega) h6 ?_
  unfold Percolator.GovernanceModule.GovRealm.require_mint Percolator.GovernanceModule.GovRealm.get_nextProposalId
    Percolator.GovernanceModule.GovRealm.get_votingPeriodSlots
    Percolator.GovernanceModule.GovRealm.set_nextProposalId
    Percolator.GovernanceModule.GovProposal.get_magic Percolator.GovernanceModule.GovProposal.set_magic
    Percolator.GovernanceModule.GovProposal.set_passed Percolator.GovernanceModule.GovProposal.set_actionKind
    Percolator.GovernanceModule.GovProposal.set_targetKind Percolator.GovernanceModule.GovProposal.copy_realm
    Percolator.GovernanceModule.GovProposal.set_proposalId Percolator.GovernanceModule.GovProposal.copy_targetKey
    Percolator.GovernanceModule.GovProposal.copy_receiptProgram Percolator.GovernanceModule.GovProposal.set_newValue
    Percolator.GovernanceModule.GovProposal.set_votingEndSlot
    Percolator.GovernanceModule.GovProposal.set_snapshotSupply
    Percolator.GovernanceModule.GovProposal.set_yesVotes
  apply ActFrame.start
  case h =>
    foot_go [govClock_act, act2_s64_1 (by decide), act2_s64_2 (by decide),
      act2_s32_2 (by decide), act2_s8_2 (by decide), act2_cp_2 (by decide)]
  case hk => decide

theorem gov_op3_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleCreateProposal ms sg ix hCpi) :=
  coreRely_of_foot gov_op3_foot (by decide) hNe hSys hSpl hB live

theorem gov_op4_foot : HandlerFoot 200 Percolator.GovernanceModule.handleCastVote := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.GovernanceModule.handleCastVote at h
  obtain ⟨⟨n, prop, _, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  subst hS1
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe4 : 4 ≤ n.toNat := by
    have : (4 : UInt64).toNat = 4 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using hReqB)
    omega
  obtain ⟨escrow, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 := PureM.nextCursor _ _ _ _ hNx1
  rw [hS3] at h3 hNx1
  obtain ⟨voteRec, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  have hS4 := PureM.nextCursor _ _ _ _ hNx2
  rw [hS4] at h4 hNx2
  obtain ⟨voter, s5, hNx3, h5⟩ := (bind_ok_iff ..).mp h4
  rw [PureM.nextCursor _ _ _ _ hNx3] at h5
  obtain ⟨_, s6, hRec0, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨hS6, hNd0, hOwn0, hSz0⟩ := checkRec_props hRec0
  rw [hS6] at h6
  obtain ⟨_, s7, hRec1, h7⟩ := (bind_ok_iff ..).mp h6
  obtain ⟨hS7, hNd1, hOwn1, hSz1⟩ := checkRec_props hRec1
  rw [hS7] at h7
  obtain ⟨_, s8, hV1, h8⟩ := (bind_ok_iff ..).mp h7
  have e8 : s8 = s1 := by
    unfold AccountView.requireNonDup at hV1
    svm_symexec hV1
    exact hpost
  rw [e8] at h8
  obtain ⟨b2, s9a, hB2, h9a⟩ := (bind_ok_iff ..).mp h8
  rw [PureM.isSigner _ _ _ _ hB2] at h9a
  obtain ⟨_, s9, hR2, h9⟩ := (bind_ok_iff ..).mp h9a
  rw [PureM.require _ _ _ _ _ hR2] at h9
  obtain ⟨b3, s10a, hB3, h10a⟩ := (bind_ok_iff ..).mp h9
  rw [PureM.isWritable _ _ _ _ hB3] at h10a
  obtain ⟨_, s10, hR3, h10⟩ := (bind_ok_iff ..).mp h10a
  rw [PureM.require _ _ _ _ _ hR3] at h10
  obtain ⟨b4, s11a, hB4, h11a⟩ := (bind_ok_iff ..).mp h10
  rw [PureM.isWritable _ _ _ _ hB4] at h11a
  obtain ⟨_, s11, hR4, h11⟩ := (bind_ok_iff ..).mp h11a
  rw [PureM.require _ _ _ _ _ hR4] at h11
  obtain ⟨_, s12, hRec2, h12⟩ := (bind_ok_iff ..).mp h11
  obtain ⟨hS12, hNd2, hOwn2, hSz2⟩ := checkSized_props hRec2
  rw [hS12] at h12
  obtain ⟨hlen, e0, ep, nd0⟩ := slot0_of_ge hv hp hGe4 hNd0
  subst e0 ep
  have e1 := slot_next_of 0 1 rfl hv (by omega) hNx1
  subst e1
  have e2 := slot_next_of 1 2 rfl hv (by omega) hNx2
  subst e2
  have nd1 : (accs[1]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hNd1
  have nd2 : (accs[2]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hNd2
  refine own3_of_act_c (k := 200) (by omega) (nd0 (by omega)) hOwn0 hSz0 (by omega) nd1 hOwn1 hSz1 (by omega)
    nd2 hOwn2 hSz2 (by omega) h12 ?_
  unfold Percolator.GovernanceModule.VoteEscrow.require_owner Percolator.GovernanceModule.VoteEscrow.get_amount
    Percolator.GovernanceModule.VoteEscrow.get_unlockSlot Percolator.GovernanceModule.VoteEscrow.set_unlockSlot
    Percolator.GovernanceModule.GovProposal.get_votingEndSlot
    Percolator.GovernanceModule.GovProposal.get_proposalId Percolator.GovernanceModule.GovProposal.get_yesVotes
    Percolator.GovernanceModule.GovProposal.set_yesVotes
    Percolator.GovernanceModule.VoteRecord.get_magic Percolator.GovernanceModule.VoteRecord.get_proposalId
    Percolator.GovernanceModule.VoteRecord.get_voted Percolator.GovernanceModule.VoteRecord.set_magic
    Percolator.GovernanceModule.VoteRecord.set_voted Percolator.GovernanceModule.VoteRecord.copy_realm
    Percolator.GovernanceModule.VoteRecord.set_proposalId Percolator.GovernanceModule.VoteRecord.copy_voter
  apply ActFrame.start
  case h =>
    foot_go [govClock_act, checkPdaKey_act, act3_s64_1 (by decide), act3_s64_2 (by decide),
      act3_s64_3 (by decide), act3_s32_3 (by decide), act3_s8_3 (by decide), act3_cp_3 (by decide)]
  case hk => decide

theorem gov_op4_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleCastVote ms sg ix hCpi) :=
  coreRely_of_foot gov_op4_foot (by decide) hNe hSys hSpl hB live

/-! ## 3. `IncentivesModule` pure op footprint & `CoreRely` (Op 1) -/

theorem inc_op1_foot : HandlerFoot 200 Percolator.IncentivesModule.handleInitEpochPool := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.IncentivesModule.handleInitEpochPool at h
  obtain ⟨⟨n, cfg, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  subst hS1
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe3 : 3 ≤ n.toNat := by
    have h3 := (Bool.and_eq_true ..).mp hReqB |>.1
    have : (3 : UInt64).toNat = 3 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using h3)
    omega
  obtain ⟨target, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 := PureM.nextCursor _ _ _ _ hNx1
  rw [hS3] at h3 hNx1
  obtain ⟨pool, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  have hS4 := PureM.nextCursor _ _ _ _ hNx2
  rw [hS4] at h4 hNx2
  obtain ⟨_, s5, hRec0, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨hS5, hNd0, _, _⟩ := checkRec_props hRec0
  rw [hS5] at h5
  obtain ⟨_, s6, hRec1, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨hS6, _, _, _⟩ := checkRec_props hRec1
  rw [hS6] at h6
  obtain ⟨_, s7, hRec2, h7⟩ := (bind_ok_iff ..).mp h6
  obtain ⟨hS7, hNd2, hOwn2, hSz2⟩ := checkSized_props hRec2
  rw [hS7] at h7
  obtain ⟨hlen, e0, ep, _⟩ := slot0_of_ge hv hp hGe3 hNd0
  subst e0 ep
  have e1 := slot_next_of 0 1 rfl hv (by omega) hNx1
  subst e1
  have e2 := slot_next_of 1 2 rfl hv (by omega) hNx2
  subst e2
  have nd2 : (accs[2]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) hNd2
  refine own_of_act_c (k := 200) (by omega) nd2 hOwn2 hSz2 (by omega) h7 ?_
  unfold Percolator.IncentivesModule.IncentiveTarget.require_cfg
    Percolator.IncentivesModule.IncentiveTarget.get_activeWeight
    Percolator.IncentivesModule.IncentiveTarget.get_pendingWeight
    Percolator.IncentivesModule.IncentiveTarget.get_pendingActivateEpoch
    Percolator.IncentivesModule.IncentiveConfig.get_initEpochMint
    Percolator.IncentivesModule.IncentiveConfig.get_rampStep
    Percolator.IncentivesModule.IncentiveConfig.get_terminalEpochMint
    Percolator.IncentivesModule.IncentiveConfig.get_epochLenSlots
    Percolator.IncentivesModule.IncentiveConfig.get_genesisSlot
    Percolator.IncentivesModule.IncentiveConfig.get_activeMintBps
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintBps
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintActivateEpoch
    Percolator.IncentivesModule.EpochPool.get_magic Percolator.IncentivesModule.EpochPool.set_magic
    Percolator.IncentivesModule.EpochPool.copy_cfg Percolator.IncentivesModule.EpochPool.set_epoch
    Percolator.IncentivesModule.EpochPool.set_epochMintCap Percolator.IncentivesModule.EpochPool.set_totalScore
    Percolator.IncentivesModule.EpochPool.set_totalMinted Percolator.IncentivesModule.EpochPool.copy_target
  apply ActFrame.start
  case h => foot_go [govClock_act, checkPdaKey_act]
  case hk => decide

theorem inc_op1_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.IncentivesModule.handleInitEpochPool ms sg ix hCpi) :=
  coreRely_of_foot inc_op1_foot (by decide) hNe hSys hSpl hB live

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgGovIncSteps.")

end Percolator.Verify.Promise6ProgGovIncSteps
