import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_6B : List EncOptStep :=
  [
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16,
      .load (.b8) 8 4 24], term := .jmp 1 #[7] }, {
      id := 1, params := #[15], stmts := #[.cmp (.ult) 17 15 8], term := .brCmp (.uge) 15 8 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 32 0, .constImm 19 0], term := .ret 19 }, {
      id := 3, params := #[], stmts := #[.binImm (.add64) 21 1 32, .binImm (.mul64) 23 15 48,
      .binOp (.add64) 24 21 23, .load (.b1) 25 24 0, .constImm 26 1, .load (.b1) 28 24 1, .load (.b1) 31 24 2,
      .load (.b8) 34 24 8, .constImm 35 16, .load (.b8) 39 24 16, .load (.b8) 41 24 32, .load (.b8) 47 24 40,
      .constImm 51 1, .binImm (.and64) 52 31 1, .constImm 53 0], term := .brCmpImm (.ne) 52 0 9 #[] 10 #[] }, {
      id := 4, params := #[37], stmts := #[.binImm (.lsh64) 104 15 4, .binOp (.add64) 105 104 35,
      .binOp (.add64) 106 0 105, .store (.b8) 106 0 37, .binImm (.add64) 107 105 8, .binOp (.add64) 108 0 107,
      .store (.b8) 108 0 54, .binImm (.add64) 109 15 1], term := .jmp 1 #[109] }, {
      id := 5, params := #[44], stmts := #[.constImm 91 10000, .stackAddr 92 (-16),
      .call (some 93) "fn_6_" #[41, 44, 91, 92]], term := .brCmpImm (.eq) 93 0 40 #[] 41 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 4 40 103, .constImm 90 1], term := .ret 90 }, {
      id := 7, params := #[49, 50], stmts := #[.load (.b8) 77 0 184, .constImm 78 1000000, .stackAddr 79 (-16),
      .call (some 80) "fn_6_" #[54, 77, 78, 79]], term := .brCmpImm (.eq) 80 0 34 #[] 35 #[] }, {
      id := 9, params := #[], stmts := #[.storeImm (.b8) 4 40 106, .constImm 57 1], term := .ret 57 }, {
      id := 10, params := #[], stmts := #[.constImm 58 0], term := .brCmpImm (.ne) 25 0 12 #[] 13 #[] }, {
      id := 11, params := #[], stmts := #[], term := .brCmpImm (.ule) 39 0 18 #[] 19 #[] }, {
      id := 12, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 1 14 #[] 15 #[] }, {
      id := 14, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 4 16 #[] 17 #[] }, {
      id := 19, params := #[], stmts := #[], term := .brCmpImm (.ule) 41 0 20 #[] 21 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 65 1000000000000],
      term := .brCmp (.ugt) 41 65 22 #[] 23 #[] }, {
      id := 24, params := #[], stmts := #[], term := .brCmp (.uge) 39 5 26 #[] 27 #[] }, {
      id := 28, params := #[], stmts := #[], term := .brCmpImm (.ne) 28 0 30 #[] 31 #[] }, {
      id := 30, params := #[], stmts := #[], term := .jmp 7 #[17, 2] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 7 #[72, 3] }, {
      id := 32, params := #[], stmts := #[], term := .jmp 7 #[74, 3] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 7 #[74, 2] }, {
      id := 34, params := #[], stmts := #[.loadStack (.b8) 83 (-16), .binOp (.add64) 84 50 83],
      term := .brCmp (.ugt) 50 84 36 #[] 37 #[] }, {
      id := 37, params := #[], stmts := #[], term := .brCmp (.uge) 47 84 38 #[] 39 #[] }, {
      id := 38, params := #[], stmts := #[], term := .jmp 5 #[84] }, {
      id := 39, params := #[], stmts := #[], term := .jmp 5 #[47] }, {
      id := 42, params := #[], stmts := #[], term := .brCmp (.uge) 96 41 44 #[] 45 #[] }, {
      id := 43, params := #[], stmts := #[.binOp (.add64) 99 41 96],
      term := .brCmp (.ugt) 41 99 46 #[] 47 #[] }, {
      id := 44, params := #[], stmts := #[], term := .jmp 4 #[26] }, {
      id := 45, params := #[], stmts := #[.binOp (.sub64) 98 41 96], term := .jmp 4 #[98] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 4 #[99] }], 110, .dce [0, 1, 2, 3, 4, 5, 6, 7, 8, 15,
      17, 19, 21, 23, 24, 25, 26, 28, 31, 34, 35, 37, 39, 41, 44, 47, 49, 50, 51, 52, 53, 54, 57, 58, 65, 67,
      68, 69, 70, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102,
      104, 105, 106, 107, 108, 109]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
      id := 10, params := #[], stmts := #[.constImm 58 0], term := .brCmpImm (.ne) 25 0 12 #[] 11 #[] }, {
      id := 11, params := #[], stmts := #[], term := .brCmpImm (.ule) 39 0 6 #[] 19 #[] }, {
      id := 12, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 1 14 #[] 11 #[] }, {
      id := 14, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 4 6 #[] 11 #[] }, {
      id := 19, params := #[], stmts := #[], term := .brCmpImm (.ule) 41 0 6 #[] 21 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 65 1000000000000],
      term := .brCmp (.ugt) 41 65 6 #[] 23 #[] }], 110, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
    33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
      id := 4, params := #[37], stmts := #[.binImm (.lsh64) 104 15 4, .binImm (.add64) 105 104 16,
      .binOp (.add64) 106 0 105, .store (.b8) 106 0 37, .binImm (.add64) 107 104 24, .binOp (.add64) 108 0 107,
      .store (.b8) 108 0 54, .binImm (.add64) 109 15 1], term := .jmp 1 #[109] }], 110, .forwardOpt [(0, []),
      (1, []), (2, []), (3, [.isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (9, []), (10, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (12, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (11, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (14, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (6, []), (19, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (21, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (23, [.isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 58 0, .inRange 58 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (24, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (25, []), (26, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (27, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (8, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (28, [.isCmp 72 (.eq) 25 51, .inRange 72 {
      lo := 0, hi := 1 }, .isCmp 72 (.eq) 25 51, .inRange 72 {
      lo := 0, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (29, [.isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (30, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }, .isCmp 17 (.ult) 15 8, .inRange 17 {
      lo := 0, hi := 1 }]), (31, [.isCmp 72 (.eq) 25 51, .inRange 72 {
      lo := 0, hi := 1 }, .isCmp 72 (.eq) 25 51, .inRange 72 {
      lo := 0, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 51 1, .inRange 51 {
      lo := 1, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 25 {
      lo := 0, hi := 255 }, .inRange 25 {
      lo := 0, hi := 255 }]), (32, [.isCmp 74 (.eq) 28 53, .inRange 74 {
      lo := 0, hi := 1 }, .isCmp 74 (.eq) 28 53, .inRange 74 {
      lo := 0, hi := 1 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (33, [.isCmp 74 (.eq) 28 53, .inRange 74 {
      lo := 0, hi := 1 }, .isCmp 74 (.eq) 28 53, .inRange 74 {
      lo := 0, hi := 1 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 53 0, .inRange 53 {
      lo := 0, hi := 0 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .inRange 28 {
      lo := 0, hi := 255 }, .inRange 28 {
      lo := 0, hi := 255 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (7, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (34, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (35, []), (36, []), (37, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (38, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (39, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (5, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (40, [.inRange 49 {
      lo := 0, hi := 1 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (41, []), (42, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (43, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }]), (44, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (45, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }]), (46, []), (47, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }]), (4, [.isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }, .isConst 35 16, .inRange 35 {
      lo := 16, hi := 16 }])] [0, 1, 2, 3, 9, 10, 12, 11, 14, 6, 19, 21, 23, 24, 25, 26, 27, 8, 28, 29, 30, 31,
      32, 33, 7, 34, 35, 36, 37, 38, 39, 5, 40, 41, 42, 43, 44, 45, 46, 47, 4]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
      id := 3, params := #[], stmts := #[.binImm (.add64) 21 1 32, .binImm (.mul64) 23 15 48,
      .binOp (.add64) 24 21 23, .load (.b1) 25 24 0, .constImm 26 1, .load (.b1) 28 24 1, .load (.b1) 31 24 2,
      .load (.b8) 34 24 8, .load (.b8) 39 24 16, .load (.b8) 41 24 32, .load (.b8) 47 24 40, .constImm 51 1,
      .binImm (.and64) 52 31 1, .constImm 53 0], term := .brCmpImm (.ne) 52 0 9 #[] 10 #[] }], 110, .dce [0, 1,
      2, 3, 4, 5, 6, 7, 8, 15, 17, 19, 21, 23, 24, 25, 26, 28, 31, 34, 37, 39, 41, 44, 47, 49, 50, 51, 52, 53,
      54, 57, 58, 65, 67, 68, 69, 70, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 94, 95,
      96, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
