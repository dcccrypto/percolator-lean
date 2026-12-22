import Percolator.Matchers.Proofs.CertBytes.LowerCert
import Percolator.Matchers.Proofs.CertBytes.FactsReplay
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.LowerReachEndToEnd

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerProgramReplay LeanSVM.Compiler.LowerNarrowMask

abbrev lctx : LowerCtx := ⟨monoProg, monoRodata, rawProg, lowerCert⟩

private def filterByMask {α : Type} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, b :: bs => if b then x :: filterByMask xs bs else filterByMask xs bs

private theorem filter_eq_filterByMask {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (ms : List Bool), xs.map p = ms → xs.filter p = filterByMask xs ms
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hb, htl⟩
    subst hb
    simp only [List.filter_cons, filterByMask, filter_eq_filterByMask p xs bs htl]

private def badBodyMask : List Bool :=
  [false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false,
   false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
   false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
   false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
   true, true, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
   false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
   false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true]

def badBodyNodesLit : List LowerNode :=
  filterByMask lowerCertNodesList badBodyMask

def lTablesLit : ABITables :=
  { modes :=
      [("fn_0_", some none), ("fn_1_", some none), ("fn_2_", some (some ⟨1, 0, true, false, false, false⟩)),
      ("fn_3_", some none), ("fn_4_", some (some ⟨4, 4, true, true, false, false⟩)), ("fn_5_", some (some ⟨4, 0,
      true, true, false, false⟩)), ("fn_6_", some (some ⟨3, 0, false, false, false, false⟩)), ("fn_7_",
      some (some ⟨3, 0, false, false, false, false⟩)), ("fn_8_", some (some ⟨1, 0, true, false, false, false⟩)),
      ("fn_9_", some (some ⟨1, 0, true, true, false, false⟩)), ("fn_10_", some none), ("fn_11_", some (some ⟨4,
      0, true, true, false, false⟩))],
    scalarOk := [some "fn_10_", some "fn_1_", some "fn_0_"],
    scalarOkBool := [],
    scalarOkErased := [],
    scalarOkUnit := [some "fn_10_"],
    scalarOkUnitAny := [],
    suspended :=
      ["fn_0_", "fn_1_", "fn_2_", "fn_3_", "fn_5_", "fn_6_", "fn_7_", "fn_8_", "fn_9_", "fn_4_", "fn_10_",
      "fn_11_"],
    badBodyNodes := badBodyNodesLit }

private theorem hT_modes : (buildABITables lctx).modes = lTablesLit.modes := by decide +kernel
private theorem hT_ok : (buildABITables lctx).scalarOk = lTablesLit.scalarOk := by decide +kernel
private theorem hT_okB : (buildABITables lctx).scalarOkBool = lTablesLit.scalarOkBool := by decide +kernel
private theorem hT_okE : (buildABITables lctx).scalarOkErased = lTablesLit.scalarOkErased := by decide +kernel
private theorem hT_okU : (buildABITables lctx).scalarOkUnit = lTablesLit.scalarOkUnit := by decide +kernel
private theorem hT_okUA : (buildABITables lctx).scalarOkUnitAny = lTablesLit.scalarOkUnitAny := by
  decide +kernel
private theorem hT_susp : (buildABITables lctx).suspended = lTablesLit.suspended := by decide +kernel

private theorem hBadMask :
    lowerCertNodesList.map (fun t =>
      decide (t.kont ≠ .direct none) || lTablesLit.scalarOk.contains t.irLoc.helperLabel?) =
      badBodyMask := by
  decide +kernel

private theorem badBodyNodes_eq_filter (ctx : LowerCtx) :
    (buildABITables ctx).badBodyNodes =
      ctx.cert.nodes.toList.filter (fun t =>
        decide (t.kont ≠ .direct none) ||
          (buildABITables ctx).scalarOk.contains t.irLoc.helperLabel?) :=
  rfl

private theorem hT_bad : (buildABITables lctx).badBodyNodes = lTablesLit.badBodyNodes := by
  rw [badBodyNodes_eq_filter, hT_ok]
  exact filter_eq_filterByMask _ lowerCertNodesList badBodyMask hBadMask

theorem hTablesEq : buildABITables lctx = lTablesLit := by
  cases h1 : buildABITables lctx
  cases h2 : lTablesLit
  have hm := hT_modes
  have ho := hT_ok
  have hb := hT_okB
  have he := hT_okE
  have hu := hT_okU
  have hua := hT_okUA
  have hs := hT_susp
  have hbn := hT_bad
  rw [h1, h2] at hm ho hb he hu hua hs hbn
  dsimp only at hm ho hb he hu hua hs hbn
  subst hm ho hb he hu hua hs hbn
  rfl

theorem hOutsEq : helperOutSummaries rawProg narrowFactsCert = [] := by decide +kernel

abbrev lPredLit : LowerNode → Bool :=
  replayNodePred .cursorScratch lTablesLit [] regFactsCert narrowFactsCert lctx

theorem lPred_eq : replayNodePred .cursorScratch (buildABITables lctx)
    (helperOutSummaries rawProg narrowFactsCert) regFactsCert narrowFactsCert lctx = lPredLit := by
  rw [hTablesEq, hOutsEq]

end Percolator.Matchers.Proofs.CertBytes
