import Percolator.Matchers.Proofs.CertBytes.LowerTables
import LeanSVM.Compiler.LowerReachEndToEnd

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM.Compiler.LowerReachAlloc LeanSVM.Compiler.LowerReachClock
open LeanSVM.Compiler.LowerReachSafety LeanSVM.Compiler.LowerStackAlloc
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.LowerRegFacts

def cursorBundle : CursorReplayBundle :=
  { frame :=
      { maxDepth := 4, maxFrameBytes := 4096, entryRank := 4,
        helperRanks :=
          [("fn_1_", 0), ("fn_0_", 1), ("fn_3_", 0), ("fn_5_", 0), ("fn_7_", 0), ("fn_6_", 1),
           ("fn_4_", 2), ("fn_2_", 3), ("fn_8_", 2), ("fn_10_", 0), ("fn_11_", 0), ("fn_9_", 2)] },
    alloc :=
      { nodes := (lowerCertNodesList.map fun n => ⟨0, n.irLoc.helperLabel?.map fun _ => 0⟩).toArray,
        constU64 := [] },
    clock := { buf1Off := -56, buf2Off := -96, maxSrcBump := 0, minSpillBase := 4096 },
    loads :=
      { allowedLoadNodes :=
          [3, 13, 24, 40, 49, 66, 76, 87, 103, 115, 125, 136, 138, 146, 149, 158, 161, 169,
           172, 182, 192, 202, 209, 231, 244, 248, 258, 278, 282, 286, 289, 545, 549, 553,
           557, 563, 566, 572, 625, 650, 928, 945, 947, 955, 969, 975, 985, 987, 995, 998,
           1007, 1010, 1018, 1021, 1032, 1042, 1055, 1057, 1065, 1068, 1077, 1080, 1088, 1091,
           1101, 1105, 1109, 1113, 1152, 1169, 1171, 1179, 1193, 1199, 1204, 1214, 1216, 1224,
           1227, 1236, 1239, 1247, 1250, 1261, 1271, 1280, 1283, 1287, 1291, 1295, 1353, 1359,
           1366, 1373, 1413],
        allowedShaNodes := [], extraSyscallSyms := [],
        allowedStackLoadNodes := [], allowedStackShaNodes := [] } }

private theorem hCB_frame : checkFrameLayout cursorBundle.frame lctx.target = true := by
  decide +kernel
private theorem hCB_depths : checkCertCallDepths cursorBundle.frame lctx = true := by
  decide +kernel
private theorem hCB_alloc :
    checkAllocFrontierWith regFactsCert cursorBundle.frame cursorBundle.alloc lctx = true := by
  decide +kernel
private theorem hCB_clock : checkClockLayout cursorBundle.frame cursorBundle.clock lctx = true := by
  decide +kernel
private theorem hCB_loads : checkBoundaryLoads cursorBundle.frame cursorBundle.loads lctx = true := by
  decide +kernel

private theorem hCB_noSites :
    lctx.cert.nodes.toList.all (fun n =>
      (nodeSiteWithFacts? (atLoc lctx.target regFactsCert n.irLoc) lctx n).isNone) = true := by
  decide +kernel

private theorem hCB_noAlias : checkNoCodeAliasWith regFactsCert lctx = true := by
  unfold checkNoCodeAliasWith
  rw [List.all_eq_true]
  intro n1 hn1
  rw [List.all_eq_true]
  intro n2 _
  have hNone : nodeSiteWithFacts? (atLoc lctx.target regFactsCert n1.irLoc) lctx n1 = none :=
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hCB_noSites n1 hn1)
  simp [hNone]

private theorem hCB_siteCons : checkSiteNodeConsistencyWith regFactsCert lctx = true := by
  unfold checkSiteNodeConsistencyWith
  rw [List.all_eq_true]
  intro n1 _
  rw [List.all_eq_true]
  intro n2 hn2
  have hNone : nodeSiteWithFacts? (atLoc lctx.target regFactsCert n2.irLoc) lctx n2 = none :=
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hCB_noSites n2 hn2)
  simp [hNone]

theorem hCursorBundle :
    checkCursorReplayBundleWith regFactsCert cursorBundle lctx = true := by
  unfold checkCursorReplayBundleWith
  rw [hCB_frame, hCB_depths, hCB_alloc, hCB_noAlias, hCB_siteCons, hCB_clock, hCB_loads]
  rfl

end Percolator.Matchers.Proofs.CertBytes
