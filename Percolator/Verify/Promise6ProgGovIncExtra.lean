/-
  Percolator.Verify.Promise6ProgGovIncExtra — Compiled CPI-free footprints & direct `CoreRely`
  discharge for `GovernanceModule` Op 5 (`FinalizeProposal`), `GovernanceModule` Op 10
  (`VetoProposal`), and `IncentivesModule` Op 8 (`VetoPendingActivation`)
  (ZERO `CoreRely` premise, #220 Stage 2 / #176 M10).
-/
import Percolator.Verify.Promise6ProgGovIncSteps
import Percolator.Governance.Proofs.Helpers

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgGovIncExtra

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit
open Percolator.Verify.Promise6ProgGovIncSteps
open Percolator.GovernanceModule Percolator.IncentivesModule

/-! ## 1. `parsePrefixStrict` extraction for `n`-slot DSL handlers -/

private theorem parseSlotsStrict_ok {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {s : SvmState} (hv : ValidSerializedInput s input accs ixLen) (err : UInt64) :
    ∀ (k j : Nat) {t : SvmState} {slots : Fin k → AccountView} {after : Ptr}
      (hLe : j + k ≤ accs.length),
      parseSlotsStrict k (accPtr input accs j) err s = .ok (slots, after) t →
      t = s ∧ after = accPtr input accs (j + k) ∧
      (∀ i : Fin k, slots i = accPtr input accs (j + i.val)) ∧
      (∀ i : Fin k, (accs[j + i.val]'(by
        have := i.isLt
        omega)).isDup = false)
  | 0, j, _, _, _, _, h => by
    simp only [parseSlotsStrict, Pure.pure, SolanaM.pure] at h
    cases h
    exact ⟨rfl, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, j, t, slots, after, hLe, h => by
    unfold parseSlotsStrict at h
    obtain ⟨_, s1, hNd, h1⟩ := (bind_ok_iff ..).mp h
    have hS1 := PureM.requireNonDup _ _ _ _ _ hNd
    have hNdByte : s.readU8 (accPtr input accs j) = ABI.nonDupMarker := by
      unfold AccountView.requireNonDup at hNd
      obtain ⟨b, sA, hL, hR⟩ := (bind_ok_iff ..).mp hNd
      have hSA := PureM.loadU8 _ _ _ _ _ hL
      subst hSA
      obtain ⟨hB, _⟩ := (require_ok_iff ..).mp hR
      unfold rawLoadU8 at hL
      cases hL
      simpa only [beq_iff_eq] using hB
    rw [hS1] at h1
    obtain ⟨nxt, s2, hNx, h2⟩ := (bind_ok_iff ..).mp h1
    have hS2 := PureM.nextCursor _ _ _ _ hNx
    rw [hS2] at h2 hNx
    have hNxtEq : nxt = accPtr input accs (j + 1) := slot_next_of j (j + 1) rfl hv (by omega) hNx
    subst hNxtEq
    obtain ⟨⟨rest, aft⟩, s3, hRec, h3⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨hS3, hAft, hRest, hNdRest⟩ := parseSlotsStrict_ok hv err k (j + 1) (by omega) hRec
    rw [hS3] at h3
    cases h3
    have hNdJ : (accs[j]'(by omega)).isDup = false :=
      nonDup_of_marker_on_validInput hv (by omega) hNdByte
    refine ⟨rfl, by
      rw [hAft, show j + 1 + k = j + (k + 1) by omega], fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i' => ?_) i
      · simp
      · simpa [Nat.add_assoc, Nat.add_comm 1 i'.val] using hRest i'
    · refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hNdJ
      · simpa [Nat.add_assoc, Nat.add_comm 1 i'.val] using hNdRest i'

private theorem parsePrefixStrict_ok {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {s t : SvmState} {n : Nat} {cur : Query.Cursor (Fin n)} {err : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (hn : n < 2 ^ 64)
    (h : parsePrefixStrict n input err s = .ok cur t) :
    ∃ hGe : n ≤ accs.length,
      t = s ∧
      cur.pid = afterAccsPtr input accs + 8 + ixLen ∧
      (∀ i : Fin n, cur.slot i = accPtr input accs i.val) ∧
      (∀ i : Fin n, (accs[i.val]'(by
        have := i.isLt
        omega)).isDup = false) := by
  unfold parsePrefixStrict at h
  obtain ⟨num, s1, hNum, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.numAccounts _ _ _ _ hNum
  rw [hS1] at h1 hNum
  have hNumEq : num = UInt64.ofNat accs.length := by
    unfold Input.numAccounts rawLoadU64 at hNum
    cases hNum
    exact hv.numAccsEq
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe : n ≤ accs.length := by
    have hLt := hv.lenLt64
    have hLe := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using hReqB)
    rw [hNumEq, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt,
      Nat.mod_eq_of_lt hn] at hLe
    exact hLe
  obtain ⟨⟨slots, aft⟩, s3, hSl, h3⟩ := (bind_ok_iff ..).mp h2
  have hFirst : Input.firstAccount input = accPtr input accs 0 := by
    simp only [Input.firstAccount, accPtr]
    have h0 : accOffsetNat accs 0 = 0 := by
      cases accs with
      | nil => rfl
      | cons _ _ => rfl
    rw [h0]
    exact (u64_add_0 _).symm
  rw [hFirst] at hSl
  obtain ⟨hS3, hAft, hSlots, hNds⟩ := parseSlotsStrict_ok hv err n 0 (by omega) hSl
  rw [hS3] at h3
  obtain ⟨after, s4, hSk, h4⟩ := (bind_ok_iff ..).mp h3
  have hS4 := PureM.skipAccounts _ _ _ _ _ hSk
  rw [hS4] at h4 hSk
  obtain ⟨iLen, s5, hIL, h5⟩ := (bind_ok_iff ..).mp h4
  have hS5 := PureM.rawLoadU64 _ _ _ _ hIL
  rw [hS5] at h5 hIL
  cases h5
  have hAfter : after = afterAccsPtr input accs := by
    have hSub : UInt64.ofNat accs.length - UInt64.ofNat n = UInt64.ofNat (accs.length - n) := by
      have hLt := hv.lenLt64
      have hAn : (UInt64.ofNat accs.length).toNat = accs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      have hNn : (UInt64.ofNat n).toNat = n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
      have hDn : (UInt64.ofNat (accs.length - n)).toNat = accs.length - n := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      apply UInt64.toNat_inj.mp
      rw [MathAuto.toNat_sub_eq (by omega), hAn, hNn, hDn]
    rw [hAft, Nat.zero_add, hNumEq, hSub, hv.skipAccounts_valid n hGe] at hSk
    cases hSk
    rfl
  have hLenEq : iLen = ixLen := by
    have hL : s.readU64 after = ixLen := hAfter ▸ hv.ixLenEq
    unfold rawLoadU64 at hIL
    cases hIL
    exact hL
  refine ⟨hGe, rfl, by rw [hAfter, hLenEq], fun i => by simpa using hSlots i,
    fun i => by simpa using hNds i⟩

private theorem q_run_bind {ι α β : Type} {n : Nat} (v : LeanSVM.Verify.Query ι n α)
    (f : α → LeanSVM.Verify.Query ι n β) (p : LeanSVM.Verify.Query.Cursor ι) :
    (v >>= f).run p = (v.run p >>= fun a => (f a).run p) := rfl

private theorem q_run_pure {ι α : Type} {n : Nat} (a : α) (p : LeanSVM.Verify.Query.Cursor ι) :
    (Pure.pure a : LeanSVM.Verify.Query ι n α).run p = Pure.pure a := rfl

private theorem scalar_act {W : Ptr → Prop} {α : Type} (sc : Query.Scalar α) :
    ActFrame W 0 sc.run := fun s r t _ h => by
  rw [sc.valid s] at h
  cases hE : sc.eval with
  | error e =>
    rw [hE] at h
    cases h
  | ok a =>
    rw [hE] at h
    cases h
    exact ActPost.refl W 0 s

private theorem declEvent_silent_act {W : Ptr → Prop} : ActFrame W 0 DeclEvent.silent.emit := by
  intro s r t _ h
  change (Pure.pure () : SolanaM Unit) s = .ok r t at h
  cases h
  exact ActPost.refl W 0 s

private theorem pure_query_check {ι : Type} {l : Nat} {b : Bool} {err : UInt64} {cur : Query.Cursor ι} :
    PureM ((Query.check (l := l) b err).run cur) := fun _ _ _ h => PureM.require _ _ _ _ _ h
private theorem pure_query_bind {ι α β : Type} {l : Nat} {v : Query ι l α} {f : α → Query ι l β}
    {cur : Query.Cursor ι} (hv : PureM (v.run cur)) (hf : ∀ a, PureM ((f a).run cur)) :
    PureM ((v >>= f).run cur) := PureM.bind hv hf
private theorem pure_query_pure {ι α : Type} {l : Nat} {a : α} {cur : Query.Cursor ι} :
    PureM ((Pure.pure a : Query ι l α).run cur) := PureM.pure a
private theorem pure_query_size {ι : Type} {l : Nat} {i : ι} {cur : Query.Cursor ι} :
    PureM ((Query.size (l := l) i).run cur) := fun _ _ _ h => PureM.dataLen _ _ _ _ h
private theorem pure_query_same {ι : Type} {l : Nat} {a b : Query.Key ι} {cur : Query.Cursor ι} :
    PureM ((Query.same (l := l) a b).run cur) := fun _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h
private theorem pure_query_word {ι : Type} {l : Nat} {i : ι} {o : UInt64} {cur : Query.Cursor ι} :
    PureM ((Query.word (l := l) i o).run cur) := fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h
private theorem pure_query_tag {ι : Type} {l : Nat} {i : ι} {o : UInt64} {cur : Query.Cursor ι} :
    PureM ((Query.tag (l := l) i o).run cur) := fun _ _ _ h => PureM.loadU32 _ _ _ _ _ h
private theorem pure_isWritable {acc : AccountView} : PureM (AccountView.isWritable acc) :=
  PureM.bind (fun _ _ _ h => PureM.rawLoadU8 _ _ _ _ h) fun b => PureM.pure (b != 0)
private theorem pure_isSigner {acc : AccountView} : PureM (AccountView.isSigner acc) :=
  PureM.bind (fun _ _ _ h => PureM.rawLoadU8 _ _ _ _ h) fun b => PureM.pure (b != 0)
private theorem pure_query_writable {ι : Type} {l : Nat} {i : ι} {cur : Query.Cursor ι} :
    PureM ((Query.writable (l := l) i).run cur) := pure_isWritable
private theorem pure_query_signer {ι : Type} {l : Nat} {i : ι} {cur : Query.Cursor ι} :
    PureM ((Query.signer (l := l) i).run cur) := pure_isSigner

private theorem pure_spec_check {ι : Type} {n : Nat} {spec : AccountSpec ι} {i : ι}
    {cur : Query.Cursor ι} : PureM ((spec.check (l := n) i).run cur) := by
  unfold AccountSpec.check
  refine pure_query_bind ?_ fun _ => pure_query_bind ?_ fun _ => pure_query_bind ?_ fun _ =>
    pure_query_bind ?_ fun _ => pure_query_bind ?_ fun _ => ?_
  · cases spec.writable
    · exact pure_query_pure
    · exact pure_query_bind pure_query_writable fun _ => pure_query_check
  · cases spec.signer
    · exact pure_query_pure
    · exact pure_query_bind pure_query_signer fun _ => pure_query_check
  · cases spec.owner
    · exact pure_query_pure
    · exact pure_query_bind pure_query_same fun _ => pure_query_check
    · exact pure_query_bind pure_query_same fun _ => pure_query_check
    · exact pure_query_bind pure_query_same fun _ => pure_query_check
  · split
    · exact pure_query_bind pure_query_size fun _ => pure_query_check
    · exact pure_query_pure
  · cases spec.magic
    · exact pure_query_pure
    · exact pure_query_bind pure_query_word fun _ => pure_query_check
  · cases spec.tag
    · exact pure_query_pure
    · exact pure_query_bind pure_query_tag fun _ => pure_query_check

private theorem pure_checkSpecs {ι : Type} {n : Nat} {specs : List (ι × AccountSpec ι)}
    {cur : Query.Cursor ι} : PureM ((checkSpecs (l := n) specs).run cur) := by
  induction specs with
  | nil => exact pure_query_pure
  | cons p rest ih => exact pure_query_bind pure_spec_check fun _ => ih

private theorem pure_checkDistinct {ι : Type} {n : Nat} {err : UInt64} {ds : List (ι × ι)}
    {cur : Query.Cursor ι} : PureM ((checkDistinct (l := n) err ds).run cur) := by
  induction ds with
  | nil => exact pure_query_pure
  | cons p rest ih =>
    exact pure_query_bind pure_query_same fun _ => pure_query_bind pure_query_check fun _ => ih

private theorem propWritableSpec_ok {ι : Type} {n : Nat} {i : ι} {cur : Query.Cursor ι}
    {s t : SvmState}
    (h : ((Percolator.Governance.Impl.propWritableSpec : AccountSpec ι).check (l := n) i).run cur s =
      .ok () t) :
    t = s ∧
    readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid ∧
    GovProposal.size.toNat ≤ (s.readU64 (cur.slot i + ABI.accDataLenOffset)).toNat := by
  have hT : t = s := pure_spec_check s () t h
  unfold AccountSpec.check Percolator.Governance.Impl.propWritableSpec at h
  dsimp only [q_run_bind, q_run_pure, Query.check, Query.writable, Query.same, Query.size,
    Query.Key.ptr] at h
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have hS1 : s1 = s := PureM.bind pure_isWritable (fun _ => SvmPeel.PureOp.pureM) _ _ _ h1
  rw [hS1] at h2
  obtain ⟨_, s2, h2a, h3⟩ := (bind_ok_iff ..).mp h2
  cases h2a
  obtain ⟨_, s3, h3a, h4⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨eqB, s3a, hEq, hReqO⟩ := (bind_ok_iff ..).mp h3a
  rw [PureM.pubkeyEq _ _ _ _ _ hEq] at hReqO
  obtain ⟨hEqTrue, hS3⟩ := (require_ok_iff ..).mp hReqO
  rw [hS3] at h4
  have hOwn : readPubkey s (AccountView.ownerPtr (cur.slot i)) = readPubkey s cur.pid := by
    have hPe := (pubkeyEq_ok_iff (AccountView.ownerPtr (cur.slot i)) cur.pid eqB s s3a).mp hEq
    exact of_decide_eq_true (hPe.1.symm.trans hEqTrue)
  obtain ⟨_, s4, h4a, _⟩ := (bind_ok_iff ..).mp h4
  have hPos : GovProposal.size > 0 := by decide
  simp only [hPos, ↓reduceIte] at h4a
  obtain ⟨sz, s4a, hSzL, hReqS⟩ := (bind_ok_iff ..).mp h4a
  rw [PureM.dataLen _ _ _ _ hSzL] at hReqS
  obtain ⟨hSzB, _⟩ := (require_ok_iff ..).mp hReqS
  have hSzEq : sz = s.readU64 (cur.slot i + ABI.accDataLenOffset) := by
    unfold AccountView.dataLen rawLoadU64 at hSzL
    cases hSzL
    rfl
  have hSzLe : GovProposal.size.toNat ≤ (s.readU64 (cur.slot i + ABI.accDataLenOffset)).toNat := by
    rw [← hSzEq]
    exact UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using hSzB)
  exact ⟨hT, hOwn, hSzLe⟩

private theorem own_of_act_le {k : Nat} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {m : SolanaM Unit} {s t : SvmState} {j : Nat} {sz : Nat}
    (hj : j < accs.length) (nd : (accs[j]'hj).isDup = false)
    (hOwn : readPubkey s (AccountView.ownerPtr (accPtr input accs j)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hSz : sz ≤ (s.readU64 (accPtr input accs j + ABI.accDataLenOffset)).toNat)
    (hr : k ≤ s.stackSp.toNat) (hRun : m s = .ok () t)
    (hAct : ActFrame (Rec (AccountView.dataPtr (accPtr input accs j)) sz) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr hRun).toSymFrame.weaken fun _ hx =>
    ⟨j, hj, nd, hOwn, Nat.lt_of_lt_of_le (Rec.iff_sub.mp hx) hSz⟩

private theorem own2_of_act_le {k : Nat} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {m : SolanaM Unit} {s t : SvmState} {j1 j2 : Nat} {sz1 sz2 : Nat}
    (hj1 : j1 < accs.length) (nd1 : (accs[j1]'hj1).isDup = false)
    (hO1 : readPubkey s (AccountView.ownerPtr (accPtr input accs j1)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hS1 : sz1 ≤ (s.readU64 (accPtr input accs j1 + ABI.accDataLenOffset)).toNat)
    (hj2 : j2 < accs.length) (nd2 : (accs[j2]'hj2).isDup = false)
    (hO2 : readPubkey s (AccountView.ownerPtr (accPtr input accs j2)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hS2 : sz2 ≤ (s.readU64 (accPtr input accs j2 + ABI.accDataLenOffset)).toNat)
    (hr : k ≤ s.stackSp.toNat) (hRun : m s = .ok () t)
    (hAct : ActFrame (fun x => Rec (AccountView.dataPtr (accPtr input accs j1)) sz1 x ∨
        Rec (AccountView.dataPtr (accPtr input accs j2)) sz2 x) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr hRun).toSymFrame.weaken fun _ hx => hx.elim
    (fun h => ⟨j1, hj1, nd1, hO1, Nat.lt_of_lt_of_le (Rec.iff_sub.mp h) hS1⟩)
    (fun h => ⟨j2, hj2, nd2, hO2, Nat.lt_of_lt_of_le (Rec.iff_sub.mp h) hS2⟩)

/-! ## 2. `GovernanceModule` Op 5 (`FinalizeProposal`) & Op 10 (`VetoProposal`) -/

theorem gov_op5_foot : HandlerFoot 64 Percolator.GovernanceModule.handleFinalizeProposal := by
  intro input accs ixLen s t hv hr h
  rw [Percolator.Governance.Proofs.handleFinalizeProposal_eq] at h
  unfold VerifiedHandlerEv.entry VerifiedHandlerEv.run VerifiedHandlerEv.toUpdateEv
    DslEvent.UpdateEv.run at h
  obtain ⟨cur, s1, hParse, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hGe3, hS1, ePid, eSlots, hNds⟩ := parsePrefixStrict_ok hv (by decide) hParse
  rw [hS1] at h1
  have e0 : cur.slot 0 = accPtr input accs 0 := eSlots 0
  have nd0 : (accs[0]'(by omega)).isDup = false := hNds 0
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  rw [PureM.require _ _ s _ s2 hLen] at h2
  obtain ⟨a, s3, hRead, h3⟩ := (bind_ok_iff ..).mp h2
  have hReadPure : PureM (Percolator.Governance.Impl.finalizeProposalHandler.read.run cur) := by
    dsimp only [Percolator.Governance.Impl.finalizeProposalHandler, Query.run_bind, Query.run_pure,
      q_run_bind, q_run_pure, Query.check, Query.size, Query.same, Query.word, Query.byte, Query.Key.ptr]
    exact PureM.bind (fun _ _ _ h => PureM.dataLen _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.dataLen _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU8 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU8 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
      PureM.bind (fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ => PureM.pure _
  dsimp only [Percolator.Governance.Impl.finalizeProposalHandler, guardedRead] at hRead
  obtain ⟨_, sA, hSpecs, hRest⟩ := (bind_ok_iff ..).mp hRead
  obtain ⟨_, sB, hSp0, hSpTail⟩ := (bind_ok_iff ..).mp hSpecs
  obtain ⟨hSB, hOwn0, hSz0⟩ := propWritableSpec_ok hSp0
  rw [hSB] at hSpTail
  have hSA : sA = s := pure_checkSpecs s () sA hSpTail
  rw [hSA] at hRest
  have hS3 : s3 = s := (pure_query_bind pure_checkDistinct fun _ => hReadPure) s a s3 hRest
  rw [hS3] at h3
  rw [e0, ePid] at hOwn0
  rw [e0] at hSz0
  refine own_of_act_le (j := 0) (k := 40) (sz := GovProposal.size.toNat)
    (by omega) nd0 hOwn0 hSz0 (by omega) h3 ?_
  refine (ActFrame.bind (k₁ := 40) (k₂ := 0) govClock_act fun slot =>
    ActFrame.bind (k₁ := 0) (k₂ := 0) (scalar_act _) fun b => ?_).start (k₂ := 40) (by decide)
  change ActFrame _ 0 (storeU64 (AccountView.dataPtr (cur.slot 0)) 0 b >>= fun _ => DeclEvent.silent.emit)
  rw [e0]
  exact ActFrame.bind (k₁ := 0) (k₂ := 0)
    (ActFrame.storeU64 _ 0 b fun _ hx => off_rec (by decide) hx) fun _ => declEvent_silent_act

theorem gov_op5_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleFinalizeProposal ms sg ix hCpi) :=
  coreRely_of_foot gov_op5_foot (by decide) hNe hSys hSpl hB live

theorem gov_op10_foot : HandlerFoot 64 Percolator.GovernanceModule.handleVetoProposal := by
  intro input accs ixLen s t hv hr h
  rw [Percolator.Governance.Proofs.handleVetoProposal_eq] at h
  unfold VerifiedHandlerNEv.entry VerifiedHandlerNEv.run VerifiedHandlerNEv.toUpdateNEv
    DslMultiWrite.UpdateNEv.run at h
  obtain ⟨cur, s1, hParse, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hGe4, hS1, ePid, eSlots, hNds⟩ := parsePrefixStrict_ok hv (by decide) hParse
  rw [hS1] at h1
  have e0 : cur.slot 0 = accPtr input accs 0 := eSlots 0
  have e1 : cur.slot 1 = accPtr input accs 1 := eSlots 1
  have nd0 : (accs[0]'(by omega)).isDup = false := hNds 0
  have nd1 : (accs[1]'(by omega)).isDup = false := hNds 1
  obtain ⟨_, s2, hLen, h2⟩ := (bind_ok_iff ..).mp h1
  rw [PureM.require _ _ s _ s2 hLen] at h2
  obtain ⟨a, s3, hRead, h3⟩ := (bind_ok_iff ..).mp h2
  have hReadPure : PureM (Percolator.Governance.Impl.vetoProposalHandler.read.run cur) := by
    dsimp only [Percolator.Governance.Impl.vetoProposalHandler, Query.run_bind, Query.run_pure,
      q_run_bind, q_run_pure, Query.check, Query.size, Query.same, Query.word, Query.byte, Query.Key.ptr]
    have hL : ∀ p o, PureM (loadU64 p o) := fun _ _ _ _ _ h => PureM.loadU64 _ _ _ _ _ h
    have hB : ∀ p o, PureM (loadU8 p o) := fun _ _ _ _ _ h => PureM.loadU8 _ _ _ _ _ h
    have hR : ∀ b e, PureM (SolanaM.require b e) := fun _ _ _ _ _ h => PureM.require _ _ _ _ _ h
    have hD : ∀ a, PureM (AccountView.dataLen a) := fun _ _ _ _ h => PureM.dataLen _ _ _ _ h
    have hP : ∀ a b, PureM (pubkeyEq a b) := fun _ _ _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h
    exact PureM.bind (hD _) fun _ => PureM.bind (hR _ _) fun _ => PureM.bind (hD _) fun _ =>
      PureM.bind (hR _ _) fun _ => PureM.bind (hD _) fun _ => PureM.bind (hR _ _) fun _ =>
      PureM.bind (hP _ _) fun _ => PureM.bind (hR _ _) fun _ => PureM.bind (hP _ _) fun _ =>
      PureM.bind (hR _ _) fun _ => PureM.bind (hP _ _) fun _ => PureM.bind (hR _ _) fun _ =>
      PureM.bind (hP _ _) fun _ => PureM.bind (hR _ _) fun _ => PureM.bind (hL _ _) fun _ =>
      PureM.bind (hL _ _) fun _ => PureM.bind (hB _ _) fun _ => PureM.bind (hB _ _) fun _ =>
      PureM.bind (hB _ _) fun _ => PureM.bind (hB _ _) fun _ => PureM.bind (hL _ _) fun _ =>
      PureM.bind (hL _ _) fun _ => PureM.bind (hL _ _) fun _ => PureM.bind (hL _ _) fun _ =>
      PureM.bind (hL _ _) fun _ => PureM.bind (hL _ _) fun _ => PureM.pure _
  dsimp only [Percolator.Governance.Impl.vetoProposalHandler, guardedRead] at hRead
  obtain ⟨_, sA, hSpecs, hRest⟩ := (bind_ok_iff ..).mp hRead
  obtain ⟨_, sB, hSp0, hSpTail1⟩ := (bind_ok_iff ..).mp hSpecs
  obtain ⟨hSB, hOwn0, hSz0⟩ := propWritableSpec_ok hSp0
  rw [hSB] at hSpTail1
  obtain ⟨_, sC, hSp1, hSpTail2⟩ := (bind_ok_iff ..).mp hSpTail1
  obtain ⟨hSC, hOwn1, hSz1⟩ := propWritableSpec_ok hSp1
  rw [hSC] at hSpTail2
  have hSA : sA = s := pure_checkSpecs s () sA hSpTail2
  rw [hSA] at hRest
  have hS3 : s3 = s := (pure_query_bind pure_checkDistinct fun _ => hReadPure) s a s3 hRest
  rw [hS3] at h3
  rw [e0, ePid] at hOwn0
  rw [e1, ePid] at hOwn1
  rw [e0] at hSz0
  rw [e1] at hSz1
  refine own2_of_act_le (j1 := 0) (j2 := 1) (k := 40)
    (sz1 := GovProposal.size.toNat) (sz2 := GovProposal.size.toNat)
    (by omega) nd0 hOwn0 hSz0
    (by omega) nd1 hOwn1 hSz1 (by omega) h3 ?_
  refine (ActFrame.bind (k₁ := 40) (k₂ := 0) govClock_act fun slot =>
    ActFrame.bind (k₁ := 0) (k₂ := 0) (scalar_act _) fun b => ?_).start (k₂ := 40) (by decide)
  change ActFrame _ 0 (storeU64 (AccountView.dataPtr (cur.slot 0)) 0 b.1 >>= fun _ =>
    storeU64 (AccountView.dataPtr (cur.slot 1)) 0 b.2 >>= fun _ => DeclEvent.silent.emit)
  rw [e0, e1]
  exact ActFrame.bind (k₁ := 0) (k₂ := 0)
    (ActFrame.storeU64 _ 0 b.1 fun _ hx => Or.inl (off_rec (by decide) hx)) fun _ =>
    ActFrame.bind (k₁ := 0) (k₂ := 0)
      (ActFrame.storeU64 _ 0 b.2 fun _ hx => Or.inr (off_rec (by decide) hx))
      fun _ => declEvent_silent_act

theorem gov_op10_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.GovernanceModule.handleVetoProposal ms sg ix hCpi) :=
  coreRely_of_foot gov_op10_foot (by decide) hNe hSys hSpl hB live

/-! ## 3. `IncentivesModule` Op 8 (`handleVetoPendingActivation`) -/

private theorem mem_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t) (hGe : s.stackSp.toNat ≤ p.toNat) :
    t.mem p = s.mem p :=
  hFr.mem p fun h => h.elim (fun hlt => by omega) False.elim

private theorem readU64_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t)
    (hGe : ∀ i < 8, s.stackSp.toNat ≤ (p + UInt64.ofNat i).toNat) :
    t.readU64 p = s.readU64 p := by
  have h0 : t.mem p = s.mem p := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      mem_unchanged_above_sp hFr (hGe 0 (by decide))
  have h1 : t.mem (p + 1) = s.mem (p + 1) := mem_unchanged_above_sp hFr (hGe 1 (by decide))
  have h2 : t.mem (p + 2) = s.mem (p + 2) := mem_unchanged_above_sp hFr (hGe 2 (by decide))
  have h3 : t.mem (p + 3) = s.mem (p + 3) := mem_unchanged_above_sp hFr (hGe 3 (by decide))
  have h4 : t.mem (p + 4) = s.mem (p + 4) := mem_unchanged_above_sp hFr (hGe 4 (by decide))
  have h5 : t.mem (p + 4 + 1) = s.mem (p + 4 + 1) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 5 (by decide))
  have h6 : t.mem (p + 4 + 2) = s.mem (p + 4 + 2) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 6 (by decide))
  have h7 : t.mem (p + 4 + 3) = s.mem (p + 4 + 3) := by
    rw [u64_add_assoc]
    exact mem_unchanged_above_sp hFr (hGe 7 (by decide))
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readPubkey_unchanged_above_sp {s t : SvmState} {p : Ptr}
    (hFr : SymFrame (fun _ => False) s t)
    (hGe : ∀ i < 32, s.stackSp.toNat ≤ (p + UInt64.ofNat i).toNat) :
    readPubkey t p = readPubkey s p := by
  have h0 := readU64_unchanged_above_sp hFr (p := p) (fun i hi => hGe i (by omega))
  have h1 := readU64_unchanged_above_sp hFr (p := p + 8) (fun i hi => by
    have := hGe (8 + i) (by omega)
    simpa [u64_add_assoc] using this)
  have h2 := readU64_unchanged_above_sp hFr (p := p + 16) (fun i hi => by
    have := hGe (16 + i) (by omega)
    simpa [u64_add_assoc] using this)
  have h3 := readU64_unchanged_above_sp hFr (p := p + 24) (fun i hi => by
    have := hGe (24 + i) (by omega)
    simpa [u64_add_assoc] using this)
  unfold readPubkey
  rw [h0, h1, h2, h3]

private theorem footLam_of_ownFrame {s t : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : SymFrame (OwnData s input accs ixLen) s t) :
    SymFrame (OwnOrLam s input accs ixLen) s t ∧
    ∀ k (hk : k < accs.length), (accs[k]'hk).isDup = false →
      readPubkey s (AccountView.ownerPtr (accPtr input accs k)) ≠
        readPubkey s (afterAccsPtr input accs + 8 + ixLen) →
      (s.readU64 (accPtr input accs k + 72)).toNat ≤ (t.readU64 (accPtr input accs k + 72)).toNat := by
  refine ⟨hFr.weaken fun _ hx => Or.inl hx, fun k hk nd _ => ?_⟩
  have hStr := slot_nonDup_stride hv hk nd
  have hNextLt : (accPtr input accs (k + 1)).toNat < 2 ^ 64 := (accPtr input accs (k + 1)).toNat_lt
  have hLo : ACC_MEM_LO.toNat ≤ (accPtr input accs k).toNat := by
    rw [hv.accPtr_toNat (Nat.le_of_lt hk)]
    have := hv.aboveAccLo
    omega
  have hStackLo : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  have h72 : (accPtr input accs k + 72).toNat = (accPtr input accs k).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by
      have : (72 : UInt64).toNat = 72 := rfl
      omega)]
    rfl
  have hByte : ∀ i < 8, t.mem (accPtr input accs k + 72 + UInt64.ofNat i) =
      s.mem (accPtr input accs k + 72 + UInt64.ofNat i) := fun i hi => by
    have hX : (accPtr input accs k + 72 + UInt64.ofNat i).toNat = (accPtr input accs k).toNat + 72 + i := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), h72]
    refine hFr.mem _ fun hBad => ?_
    rcases hBad with hLt | ⟨j, hj, ndj, _, hIn⟩
    · omega
    · have hSv := hv.slotsValid j hj
      unfold ValidAccSlot at hSv
      simp only [ndj, Bool.false_eq_true, ↓reduceIte] at hSv
      have hDL : s.readU64 (accPtr input accs j + ABI.accDataLenOffset) = (accs[j]'hj).dataLen :=
        hSv.2.2.2.2.2.2.2.1
      have hStrJ := slot_nonDup_stride hv hj ndj
      have hNextJ : (accPtr input accs (j + 1)).toNat < 2 ^ 64 := (accPtr input accs (j + 1)).toNat_lt
      have hDp : (AccountView.dataPtr (accPtr input accs j)).toNat = (accPtr input accs j).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [u64_add_toNat_noWrap (by
          have : ABI.accDataOffset.toNat = 88 := rfl
          omega)]
        rfl
      rw [hDL, UInt64.toNat_sub] at hIn
      have hXlt := (accPtr input accs k + 72 + UInt64.ofNat i).toNat_lt
      by_cases hEq : j = k
      · subst hEq
        omega
      · rcases slot_nonDup_disj hv hj hk hEq ndj nd with hDisj | hDisj
        · omega
        · omega
  have hRead : t.readU64 (accPtr input accs k + 72) = s.readU64 (accPtr input accs k + 72) := by
    have b0 : t.mem (accPtr input accs k + 72) = s.mem (accPtr input accs k + 72) := by
      simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hByte 0 (by decide)
    have b1 : t.mem (accPtr input accs k + 72 + 1) = s.mem (accPtr input accs k + 72 + 1) := hByte 1 (by decide)
    have b2 : t.mem (accPtr input accs k + 72 + 2) = s.mem (accPtr input accs k + 72 + 2) := hByte 2 (by decide)
    have b3 : t.mem (accPtr input accs k + 72 + 3) = s.mem (accPtr input accs k + 72 + 3) := hByte 3 (by decide)
    have b4 : t.mem (accPtr input accs k + 72 + 4) = s.mem (accPtr input accs k + 72 + 4) := hByte 4 (by decide)
    have b5 : t.mem (accPtr input accs k + 72 + 4 + 1) = s.mem (accPtr input accs k + 72 + 4 + 1) := by
      rw [u64_add_assoc]
      exact hByte 5 (by decide)
    have b6 : t.mem (accPtr input accs k + 72 + 4 + 2) = s.mem (accPtr input accs k + 72 + 4 + 2) := by
      rw [u64_add_assoc]
      exact hByte 6 (by decide)
    have b7 : t.mem (accPtr input accs k + 72 + 4 + 3) = s.mem (accPtr input accs k + 72 + 4 + 3) := by
      rw [u64_add_assoc]
      exact hByte 7 (by decide)
    unfold SvmState.readU64 SvmState.readU32
    rw [b0, b1, b2, b3, b4, b5, b6, b7]
  rw [hRead]
  exact Nat.le_refl _

theorem inc_op8_footLam : HandlerFootLam 200 Percolator.IncentivesModule.handleVetoPendingActivation := by
  intro input accs ixLen s t hv hr hSpHi h
  refine footLam_of_ownFrame hv hSpHi ?_
  unfold Percolator.IncentivesModule.handleVetoPendingActivation at h
  obtain ⟨⟨n, cfg, ix, pid⟩, s1, hp, h1⟩ := (bind_ok_iff ..).mp h
  have hS1 := PureM.parseIxOnly _ _ _ _ hp
  rw [hS1] at h1 hp
  obtain ⟨_, s2, hReq, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨hReqB, hS2⟩ := (require_ok_iff ..).mp hReq
  rw [hS2] at h2
  have hGe3 : 3 ≤ n.toNat := by
    have : (3 : UInt64).toNat = 3 := rfl
    have := UInt64.le_iff_toNat_le.mp (by simpa only [ge_iff_le, decide_eq_true_eq] using hReqB)
    omega
  obtain ⟨origProp, s3, hNx1, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 := PureM.nextCursor _ _ _ _ hNx1
  rw [hS3] at h3 hNx1
  obtain ⟨target, s4, hNx2, h4⟩ := (bind_ok_iff ..).mp h3
  have hS4 := PureM.nextCursor _ _ _ _ hNx2
  rw [hS4] at h4 hNx2
  obtain ⟨_, s5, hRec0, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨hS5, hNd0, hOwn0, hSz0⟩ := checkRec_props hRec0
  rw [hS5] at h5
  obtain ⟨hlen, e0, ep, nd0⟩ := slot0_of_ge hv hp hGe3 hNd0
  subst e0 ep
  have e1 := slot_next_of 0 1 rfl hv (by omega) hNx1
  subst e1
  have e2 := slot_next_of 1 2 rfl hv (by omega) hNx2
  subst e2
  unfold Percolator.IncentivesModule.IncentiveConfig.get_epochLenSlots
    Percolator.IncentivesModule.IncentiveConfig.get_genesisSlot
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintActivateEpoch
    Percolator.IncentivesModule.IncentiveConfig.get_pendingMintPropId
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintBps
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintActivateEpoch
    Percolator.IncentivesModule.IncentiveConfig.set_pendingMintPropId
    Percolator.IncentivesModule.IncentiveConfig.get_weightReserve
    Percolator.IncentivesModule.IncentiveConfig.set_weightReserve
    Percolator.IncentivesModule.IncentiveConfig.get_targetCount
    Percolator.IncentivesModule.IncentiveConfig.set_targetCount
    Percolator.IncentivesModule.IncentiveTarget.require_cfg
    Percolator.IncentivesModule.IncentiveTarget.get_pendingActivateEpoch
    Percolator.IncentivesModule.IncentiveTarget.get_pendingPropId
    Percolator.IncentivesModule.IncentiveTarget.get_activeWeight
    Percolator.IncentivesModule.IncentiveTarget.get_pendingWeight
    Percolator.IncentivesModule.IncentiveTarget.set_magic
    Percolator.IncentivesModule.IncentiveTarget.set_pendingWeight
    Percolator.IncentivesModule.IncentiveTarget.set_pendingActivateEpoch
    Percolator.IncentivesModule.IncentiveTarget.set_pendingPropId
    Percolator.GovernanceModule.GovProposal.get_magic
    Percolator.GovernanceModule.GovProposal.get_passed
    Percolator.GovernanceModule.GovProposal.get_actionKind
    Percolator.GovernanceModule.GovProposal.get_proposalId at h5
  obtain ⟨_, s6a, hWr0, h6a⟩ := (bind_ok_iff ..).mp h5
  rw [pure_isWritable _ _ _ hWr0] at h6a
  obtain ⟨_, s6, hW0r, h6⟩ := (bind_ok_iff ..).mp h6a
  rw [PureM.require _ _ _ _ _ hW0r] at h6
  obtain ⟨_, s7, hNd1, h7⟩ := (bind_ok_iff ..).mp h6
  rw [PureM.requireNonDup _ _ _ _ _ hNd1] at h7
  obtain ⟨_, s8a, hO1a, h8a⟩ := (bind_ok_iff ..).mp h7
  rw [PureM.pubkeyEq _ _ _ _ _ hO1a] at h8a
  obtain ⟨_, s8, hO1b, h8⟩ := (bind_ok_iff ..).mp h8a
  rw [PureM.require _ _ _ _ _ hO1b] at h8
  obtain ⟨_, s9a, hL1a, h9a⟩ := (bind_ok_iff ..).mp h8
  rw [PureM.dataLen _ _ _ _ hL1a] at h9a
  obtain ⟨_, s9, hL1b, h9⟩ := (bind_ok_iff ..).mp h9a
  rw [PureM.require _ _ _ _ _ hL1b] at h9
  obtain ⟨_, s10a, hM1a, h10a⟩ := (bind_ok_iff ..).mp h9
  rw [PureM.loadU32 _ _ _ _ _ hM1a] at h10a
  obtain ⟨_, s10, hM1b, h10⟩ := (bind_ok_iff ..).mp h10a
  rw [PureM.require _ _ _ _ _ hM1b] at h10
  obtain ⟨_, s11a, hR1a, h11a⟩ := (bind_ok_iff ..).mp h10
  rw [PureM.pubkeyEq _ _ _ _ _ hR1a] at h11a
  obtain ⟨_, s11, hR1b, h11⟩ := (bind_ok_iff ..).mp h11a
  rw [PureM.require _ _ _ _ _ hR1b] at h11
  obtain ⟨_, s12a, hP1a, h12a⟩ := (bind_ok_iff ..).mp h11
  rw [PureM.loadU8 _ _ _ _ _ hP1a] at h12a
  obtain ⟨_, s12, hP1b, h12⟩ := (bind_ok_iff ..).mp h12a
  rw [PureM.require _ _ _ _ _ hP1b] at h12
  obtain ⟨ak, s13, hAk, h13⟩ := (bind_ok_iff ..).mp h12
  rw [PureM.loadU8 _ _ _ _ _ hAk] at h13
  obtain ⟨pid0, s14, hPid0, h14⟩ := (bind_ok_iff ..).mp h13
  rw [PureM.loadU64 _ _ _ _ _ hPid0] at h14
  obtain ⟨el, s15, hEl, h15⟩ := (bind_ok_iff ..).mp h14
  rw [PureM.loadU64 _ _ _ _ _ hEl] at h15
  obtain ⟨gen, s16, hGen, h16⟩ := (bind_ok_iff ..).mp h15
  rw [PureM.loadU64 _ _ _ _ _ hGen] at h16
  obtain ⟨nowS, sPre, hClk, h17⟩ := (bind_ok_iff ..).mp h16
  have hClkF := govClock_act (W := fun _ => False) s nowS sPre (by omega) hClk
  have hFrPre : SymFrame (fun _ => False) s sPre := hClkF.toSymFrame
  have hSpPre : 160 ≤ sPre.stackSp.toNat := by
    have := hClkF.stack.1
    omega
  obtain ⟨_, s18, hEp, hTail⟩ := (bind_ok_iff ..).mp h17
  rw [PureM.require _ _ _ _ _ hEp] at hTail
  by_cases hAk2 : (ak == 2) = true
  · simp only [hAk2, ↓reduceIte] at hTail
    have hFr2 : SymFrame (Rec (AccountView.dataPtr (accPtr input accs 0)) IncentiveConfig.size.toNat) sPre t := by
      refine ((?_ : ActFrame _ 0 _) sPre () t (Nat.zero_le _) hTail).toSymFrame
      exact ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.loadU64 _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0) (ActFrame.of_pureM fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0)
          (ActFrame.storeU64 _ IncentiveConfig.pendingMintBpsOff 0 fun _ hx => off_rec (by decide) hx) fun _ =>
        ActFrame.bind (k₁ := 0) (k₂ := 0)
          (ActFrame.storeU64 _ IncentiveConfig.pendingMintActivateEpochOff 0 fun _ hx =>
            off_rec (by decide) hx) fun _ =>
        ActFrame.storeU64 _ IncentiveConfig.pendingMintPropIdOff 0 fun _ hx => off_rec (by decide) hx
    exact (hFrPre.trans hFr2).weaken fun _ hx => hx.elim False.elim fun h =>
      ⟨0, by omega, nd0 (by omega), hOwn0, hSz0.symm ▸ Rec.iff_sub.mp h⟩
  · simp only [Bool.eq_false_iff.mpr hAk2, Bool.false_eq_true, ↓reduceIte] at hTail
    by_cases hAk01 : (ak == 0 || ak == 1) = true
    · simp only [hAk01, ↓reduceIte] at hTail
      obtain ⟨_, sT1, hRec2, hT1⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨hST1, hNd2, hOwn2Pre, hSz2Pre⟩ := checkRec_props hRec2
      rw [hST1] at hT1
      have hSpLo : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      have hAcc2Ge : ACC_MEM_LO.toNat ≤ (accPtr input accs 2).toNat := by
        rw [hv.accPtr_toNat (by omega)]
        have := hv.aboveAccLo
        omega
      have hM2 : sPre.mem (accPtr input accs 2) = s.mem (accPtr input accs 2) :=
        mem_unchanged_above_sp hFrPre (by omega)
      have nd2 : (accs[2]'(by omega)).isDup = false :=
        nonDup_of_marker_on_validInput hv (by omega) (hM2 ▸ hNd2)
      have hStr2 := slot_nonDup_stride hv (by omega) nd2
      have hNext2 : (accPtr input accs 3).toNat < 2 ^ 64 := (accPtr input accs 3).toNat_lt
      have hAcc2NoWr : (accPtr input accs 2).toNat + 88 < 2 ^ 64 := by omega
      have hOwn2 : readPubkey s (AccountView.ownerPtr (accPtr input accs 2)) =
          readPubkey s (afterAccsPtr input accs + 8 + ixLen) := by
        have hEqO : readPubkey sPre (AccountView.ownerPtr (accPtr input accs 2)) =
            readPubkey s (AccountView.ownerPtr (accPtr input accs 2)) :=
          readPubkey_unchanged_above_sp hFrPre (fun i hi => by
            unfold AccountView.ownerPtr
            have h40 : (accPtr input accs 2 + ABI.accOwnerOffset).toNat = (accPtr input accs 2).toNat + 40 := by
              rw [u64_add_toNat_noWrap (by
                have : ABI.accOwnerOffset.toNat = 40 := rfl
                omega)]
              rfl
            rw [u64_add_ofNat_toNat_noWrap (by omega), h40]
            omega)
        have hEqP : readPubkey sPre (afterAccsPtr input accs + 8 + ixLen) =
            readPubkey s (afterAccsPtr input accs + 8 + ixLen) :=
          readPubkey_unchanged_above_sp hFrPre (fun i hi => by
            have hAft : (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
              hv.accPtr_toNat (k := accs.length) (Nat.le_refl _)
            have hNo := hv.noWrap
            have hLo := hv.aboveAccLo
            have hA8 : (afterAccsPtr input accs + 8).toNat = (afterAccsPtr input accs).toNat + 8 := by
              rw [u64_add_toNat_noWrap (by
                have : (8 : UInt64).toNat = 8 := rfl
                omega)]
              rfl
            have hPI : (afterAccsPtr input accs + 8 + ixLen).toNat =
                (afterAccsPtr input accs).toNat + 8 + ixLen.toNat := by
              rw [u64_add_toNat_noWrap (by omega), hA8]
            rw [u64_add_ofNat_toNat_noWrap (by omega), hPI]
            omega)
        exact hEqO.symm.trans (hOwn2Pre.trans hEqP)
      have hSz2 : s.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) = IncentiveTarget.size := by
        have hEqS : sPre.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) =
            s.readU64 (accPtr input accs 2 + ABI.accDataLenOffset) :=
          readU64_unchanged_above_sp hFrPre (fun i hi => by
            have h80 : (accPtr input accs 2 + ABI.accDataLenOffset).toNat = (accPtr input accs 2).toNat + 80 := by
              rw [u64_add_toNat_noWrap (by
                have : ABI.accDataLenOffset.toNat = 80 := rfl
                omega)]
              rfl
            rw [u64_add_ofNat_toNat_noWrap (by omega), h80]
            omega)
        exact hEqS.symm.trans hSz2Pre
      unfold requireKeyEq at hT1
      have hSubPure : ∀ (a b e : UInt64), PureM (checkedSub64 a b e) := fun a b e =>
        PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ => PureM.pure (a - b)
      have hAddPure : ∀ (a b : UInt64), PureM (checkedAdd64 a b) := fun a b =>
        PureM.bind (fun _ _ _ h => PureM.require _ _ _ _ _ h) fun _ => PureM.pure (a + b)
      let W2 : Ptr → Prop := fun x =>
        Rec (AccountView.dataPtr (accPtr input accs 0)) IncentiveConfig.size.toNat x ∨
        Rec (AccountView.dataPtr (accPtr input accs 2)) IncentiveTarget.size.toNat x
      have pB : ∀ {α : Type} {k : Nat} {m : SolanaM α} {f : α → SolanaM Unit},
          PureM m → (∀ a, ActFrame W2 k (f a)) → ActFrame W2 k (m >>= f) := fun hm hf =>
        (ActFrame.bind (k₁ := 0) (k₂ := _) (ActFrame.of_pureM hm) hf).start (by omega)
      have s64_0 : ∀ (o v : UInt64), o.toNat + 8 ≤ IncentiveConfig.size.toNat →
          ActFrame W2 0 (storeU64 (AccountView.dataPtr (accPtr input accs 0)) o v) := fun o v ho =>
        ActFrame.storeU64 _ o v fun _ hx => Or.inl (off_rec ho hx)
      have s64_2 : ∀ (o v : UInt64), o.toNat + 8 ≤ IncentiveTarget.size.toNat →
          ActFrame W2 0 (storeU64 (AccountView.dataPtr (accPtr input accs 2)) o v) := fun o v ho =>
        ActFrame.storeU64 _ o v fun _ hx => Or.inr (off_rec ho hx)
      have s32_2 : ∀ (o : UInt64) (v : UInt32), o.toNat + 4 ≤ IncentiveTarget.size.toNat →
          ActFrame W2 0 (storeU32 (AccountView.dataPtr (accPtr input accs 2)) o v) := fun o v ho =>
        ActFrame.storeU32 _ o v fun _ hx => Or.inr (off_rec ho hx)
      have hFr2 : SymFrame W2 sPre t := by
        have hL : ∀ p o, PureM (loadU64 p o) := fun _ _ _ _ _ h => PureM.loadU64 _ _ _ _ _ h
        have hR : ∀ b e, PureM (SolanaM.require b e) := fun _ _ _ _ _ h => PureM.require _ _ _ _ _ h
        have hP : ∀ a b, PureM (pubkeyEq a b) := fun _ _ _ _ _ h => PureM.pubkeyEq _ _ _ _ _ h
        by_cases hAk0 : (ak == 0) = true
        · simp only [hAk0, ↓reduceIte] at hT1
          refine ((?_ : ActFrame W2 104 _) sPre () t (by omega) hT1).toSymFrame
          exact pB pure_isWritable fun _ => pB (hR _ _) fun _ =>
            pB (PureM.bind (hP _ _) fun _ => hR _ _) fun _ =>
            ActFrame.bind (k₁ := 104) (k₂ := 0) checkPdaKey_act fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hSubPure _ _ _) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s32_2 IncentiveTarget.magicOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingWeightOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingActivateEpochOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingPropIdOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_0 IncentiveConfig.targetCountOff _ (by decide)) fun _ =>
            pB (hSubPure _ _ _) fun _ => pB (hAddPure _ _) fun _ =>
            s64_0 IncentiveConfig.weightReserveOff _ (by decide)
        · simp only [Bool.eq_false_iff.mpr hAk0, Bool.false_eq_true, ↓reduceIte] at hT1
          refine ((?_ : ActFrame W2 0 _) sPre () t (Nat.zero_le _) hT1).toSymFrame
          exact pB pure_isWritable fun _ => pB (hR _ _) fun _ =>
            pB (PureM.bind (hP _ _) fun _ => hR _ _) fun _ =>
            pB (hP _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hR _ _) fun _ => pB (hR _ _) fun _ =>
            pB (hL _ _) fun _ => pB (hL _ _) fun _ => pB (hL _ _) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingWeightOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingActivateEpochOff 0 (by decide)) fun _ =>
            ActFrame.bind (k₁ := 0) (k₂ := 0) (s64_2 IncentiveTarget.pendingPropIdOff 0 (by decide)) fun _ =>
            pB (hSubPure _ _ _) fun _ => pB (hAddPure _ _) fun _ =>
            s64_0 IncentiveConfig.weightReserveOff _ (by decide)
      exact (hFrPre.trans hFr2).weaken fun _ hx => hx.elim False.elim fun h => h.elim
        (fun h0 => ⟨0, by omega, nd0 (by omega), hOwn0, hSz0.symm ▸ Rec.iff_sub.mp h0⟩)
        (fun h2 => ⟨2, by omega, nd2, hOwn2, hSz2.symm ▸ Rec.iff_sub.mp h2⟩)
    · simp only [Bool.eq_false_iff.mpr hAk01, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hTail
      cases hTail

theorem inc_op8_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.IncentivesModule.handleVetoPendingActivation ms sg ix hCpi) :=
  coreRely_of_footLam inc_op8_footLam (by decide) hNe hSpl hB live

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "Percolator.Verify.Promise6ProgGovIncExtra.")

end Percolator.Verify.Promise6ProgGovIncExtra
