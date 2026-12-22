import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_8 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .constImm 3 2, .cmp (.ule) 4 3 2],
      term := .brCmpImm (.ult) 2 2 1 #[] 2 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 7 8, .binImm (.add64) 8 0 8, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binImm (.add64) 11 2 (-2), .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 0 8, .constImm 15 109, .constImm 16 255, .cmp (.eq) 17 14 16],
      term := .brCmpImm (.ne) 14 255 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 18 1], term := .ret 18 }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0, .cmp (.eq) 20 19 16],
      term := .brCmpImm (.ne) 19 255 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 21 1], term := .ret 21 }, {
      id := 6, params := #[], stmts := #[.constImm 22 28, .cmp (.ule) 23 22 13],
      term := .brCmpImm (.ult) 13 28 7 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[.constImm 26 1, .binImm (.add64) 27 9 1, .load (.b1) 28 9 1,
      .constImm 29 0, .cmp (.eq) 30 28 29], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.binImm (.add64) 31 0 10, .load (.b1) 32 0 10, .cmp (.eq) 33 32 29],
      term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[.binImm (.add64) 34 12 8, .binOp (.add64) 35 34 13, .constImm 36 40,
      .binImm (.add64) 37 0 48, .load (.b8) 40 0 48, .load (.b8) 41 35 0, .cmp (.eq) 42 40 41],
      term := .brCmp (.ne) 40 41 14 #[] 15 #[] }, {
      id := 15, params := #[], stmts := #[.constImm 44 8, .binImm (.add64) 45 0 56, .load (.b8) 46 0 56,
      .binImm (.add64) 47 35 8, .load (.b8) 48 35 8, .constImm 49 0, .cmp (.eq) 50 46 48],
      term := .brCmp (.ne) 46 48 16 #[] 17 #[] }, {
      id := 17, params := #[], stmts := #[.constImm 52 16, .binImm (.add64) 53 0 64, .load (.b8) 54 0 64,
      .binImm (.add64) 55 35 16, .load (.b8) 56 35 16, .cmp (.eq) 57 54 56],
      term := .brCmp (.ne) 54 56 18 #[] 19 #[] }, {
      id := 19, params := #[], stmts := #[.constImm 59 24, .binImm (.add64) 60 0 72, .load (.b8) 61 0 72,
      .binImm (.add64) 62 35 24, .load (.b8) 63 35 24, .cmp (.eq) 64 61 63, .constImm 65 0],
      term := .jmp 13 #[65, 64] }, {
      id := 23, params := #[], stmts := #[.constImm 68 80, .binImm (.add64) 69 0 88, .load (.b8) 70 0 88,
      .constImm 71 272, .cmp (.eq) 72 70 71], term := .brCmpImm (.ne) 70 272 24 #[] 25 #[] }, {
      id := 25, params := #[], stmts := #[.constImm 75 88, .binImm (.add64) 76 0 96, .load (.b4) 77 0 96,
      .constImm 78 1413829197, .cmp (.eq) 79 77 78], term := .brCmpImm (.ne) 77 1413829197 26 #[] 27 #[] }, {
      id := 26, params := #[], stmts := #[.constImm 80 100, .storeImm (.b8) 1 8 100, .constImm 81 1],
      term := .ret 81 }, {
      id := 27, params := #[], stmts := #[.binImm (.add64) 82 9 8, .constImm 83 144, .binImm (.add64) 84 0 240,
      .load (.b8) 87 9 8, .load (.b8) 88 0 240, .cmp (.eq) 89 87 88],
      term := .brCmp (.ne) 87 88 29 #[] 30 #[] }, {
      id := 30, params := #[], stmts := #[.constImm 91 8, .binImm (.add64) 92 9 16, .load (.b8) 93 9 16,
      .binImm (.add64) 94 0 248, .load (.b8) 95 0 248, .constImm 96 0, .cmp (.eq) 97 93 95],
      term := .brCmp (.ne) 93 95 31 #[] 32 #[] }, {
      id := 32, params := #[], stmts := #[.constImm 99 16, .binImm (.add64) 100 9 24, .load (.b8) 101 9 24,
      .binImm (.add64) 102 0 256, .load (.b8) 103 0 256, .cmp (.eq) 104 101 103],
      term := .brCmp (.ne) 101 103 33 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.constImm 106 24, .binImm (.add64) 107 9 32, .load (.b8) 108 9 32,
      .binImm (.add64) 109 0 264, .load (.b8) 110 0 264, .cmp (.eq) 111 108 110, .constImm 112 0],
      term := .jmp 28 #[112, 111] }, {
      id := 37, params := #[], stmts := #[.constImm 113 111, .storeImm (.b8) 1 8 111, .constImm 114 1],
      term := .ret 114 }, {
      id := 38, params := #[], stmts := #[.binImm (.add64) 115 12 9, .load (.b1) 116 12 9, .constImm 117 4,
      .binImm (.add64) 118 12 12, .load (.b8) 119 12 12, .constImm 120 12, .binImm (.add64) 121 12 20,
      .load (.b8) 122 12 20, .constImm 123 20, .binImm (.add64) 124 12 28, .load (.b8) 125 12 28,
      .constImm 126 10000, .cmp (.ule) 127 119 126], term := .brCmpImm (.ugt) 119 10000 40 #[] 41 #[] }, {
      id := 39, params := #[], stmts := #[.constImm 140 103, .storeImm (.b8) 1 8 103, .constImm 141 1],
      term := .ret 141 }, {
      id := 41, params := #[], stmts := #[.constImm 128 0, .cmp (.ult) 129 128 125],
      term := .brCmpImm (.ule) 125 0 42 #[] 43 #[] }, {
      id := 43, params := #[], stmts := #[.constImm 130 200, .binImm (.add64) 131 0 296, .store (.b1) 0 296 116,
      .constImm 132 176, .binImm (.add64) 133 0 272, .store (.b8) 0 272 119, .constImm 134 184,
      .binImm (.add64) 135 0 280, .store (.b8) 0 280 122, .constImm 136 192, .binImm (.add64) 137 0 288,
      .store (.b8) 0 288 125, .constImm 138 0, .storeImm (.b8) 1 0 0, .constImm 139 0], term := .ret 139 }],
      148, .forwardOpt [(0, []), (1, []), (2, [.isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .inRange 2 {
      lo := 0, hi := 18446744073709551615 }, .inRange 2 {
      lo := 0, hi := 18446744073709551615 }]), (3, [.isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }, .isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }]), (4, [.isConst 16 255, .inRange 16 {
      lo := 255, hi := 255 }, .isConst 16 255, .inRange 16 {
      lo := 255, hi := 255 }, .isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }, .isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (5, [.isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }, .isConst 15 109, .inRange 15 {
      lo := 109, hi := 109 }]), (6, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (7, []), (8, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (9, [.isConst 29 0, .inRange 29 {
      lo := 0, hi := 0 }, .isConst 29 0, .inRange 29 {
      lo := 0, hi := 0 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (10, []), (11, [.isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (12, []), (14, [.isCmp 42 (.eq) 40 41, .inRange 42 {
      lo := 0, hi := 1 }, .isCmp 42 (.eq) 40 41, .inRange 42 {
      lo := 0, hi := 1 }, .inRange 41 {
      lo := 0, hi := 18446744073709551615 }, .inRange 41 {
      lo := 0, hi := 18446744073709551615 }, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (15, [.isAddOff 37 0 48, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (13, [.inRange 39 {
      lo := 0, hi := 1 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (16, [.isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (17, [.isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isAddOff 37 0 48, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (20, [.inRange 39 {
      lo := 0, hi := 1 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (18, [.isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isConst 49 0, .inRange 49 {
      lo := 0, hi := 0 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (19, [.isAddOff 37 0 48, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .inRange 35 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .inRange 34 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (22, []), (23, [.isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (24, []), (25, [.isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (26, []), (27, [.isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (29, [.isCmp 89 (.eq) 87 88, .inRange 89 {
      lo := 0, hi := 1 }, .isCmp 89 (.eq) 87 88, .inRange 89 {
      lo := 0, hi := 1 }, .inRange 88 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 18446744073709551615 }, .inRange 87 {
      lo := 0, hi := 18446744073709551615 }, .inRange 87 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (30, [.isAddOff 84 0 240, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 82 9 8, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (28, [.inRange 86 {
      lo := 0, hi := 1 }, .isAddOff 76 0 96, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (31, [.isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (32, [.isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isAddOff 84 0 240, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 82 9 8, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (35, [.inRange 86 {
      lo := 0, hi := 1 }, .isAddOff 76 0 96, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (33, [.isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isConst 96 0, .inRange 96 {
      lo := 0, hi := 0 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (34, [.isAddOff 84 0 240, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .inRange 84 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 82 9 8, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .inRange 82 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 76 0 96, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .inRange 76 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (37, []), (38, [.isAddOff 76 0 96, .isAddOff 34 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }]), (40, []), (41, [.inRange 125 {
      lo := 0, hi := 18446744073709551615 }, .inRange 125 {
      lo := 0, hi := 18446744073709551615 }, .inRange 122 {
      lo := 0, hi := 18446744073709551615 }, .inRange 122 {
      lo := 0, hi := 18446744073709551615 }, .inRange 119 {
      lo := 0, hi := 18446744073709551615 }, .inRange 119 {
      lo := 0, hi := 18446744073709551615 }, .inRange 116 {
      lo := 0, hi := 255 }, .inRange 116 {
      lo := 0, hi := 255 }, .isAddOff 76 0 96]), (39, []), (42, []), (43, [.inRange 125 {
      lo := 0, hi := 18446744073709551615 }, .inRange 125 {
      lo := 0, hi := 18446744073709551615 }, .inRange 122 {
      lo := 0, hi := 18446744073709551615 }, .inRange 122 {
      lo := 0, hi := 18446744073709551615 }, .inRange 119 {
      lo := 0, hi := 18446744073709551615 }, .inRange 119 {
      lo := 0, hi := 18446744073709551615 }, .inRange 116 {
      lo := 0, hi := 255 }, .inRange 116 {
      lo := 0, hi := 255 }, .isAddOff 76 0 96])] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 13, 16, 17,
      20, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 28, 31, 32, 35, 33, 34, 37, 38, 40, 41, 39, 42, 43]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], [{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0], term := .brCmpImm (.ult) 2 2 1 #[] 2 #[] }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 8 0 8, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binImm (.add64) 11 2 (-2), .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 0 8], term := .brCmpImm (.ne) 14 255 3 #[] 4 #[] }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0], term := .brCmpImm (.ne) 19 255 5 #[] 6 #[] }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ult) 13 28 7 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[.load (.b1) 28 9 1], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.load (.b1) 32 0 10], term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[.binImm (.add64) 34 12 8, .binOp (.add64) 35 34 13,
      .load (.b8) 40 0 48, .load (.b8) 41 35 0, .cmp (.eq) 42 40 41],
      term := .brCmp (.ne) 40 41 14 #[] 15 #[] }, {
      id := 13, params := #[39], stmts := #[], term := .jmp 20 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 43 0], term := .jmp 13 #[42] }, {
      id := 15, params := #[], stmts := #[.load (.b8) 46 0 56, .load (.b8) 48 35 8, .constImm 49 0],
      term := .brCmp (.ne) 46 48 16 #[] 17 #[] }, {
      id := 16, params := #[], stmts := #[.constImm 51 0], term := .jmp 13 #[49] }, {
      id := 17, params := #[], stmts := #[.load (.b8) 54 0 64, .load (.b8) 56 35 16],
      term := .brCmp (.ne) 54 56 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 58 0], term := .jmp 13 #[49] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 61 0 72, .load (.b8) 63 35 24, .cmp (.eq) 64 61 63,
      .constImm 65 0], term := .jmp 13 #[64] }, {
      id := 23, params := #[], stmts := #[.load (.b8) 70 0 88], term := .brCmpImm (.ne) 70 272 24 #[] 25 #[] },
      {
      id := 25, params := #[], stmts := #[.load (.b4) 77 0 96],
      term := .brCmpImm (.ne) 77 1413829197 26 #[] 27 #[] }, {
      id := 26, params := #[], stmts := #[.storeImm (.b8) 1 8 100, .constImm 81 1], term := .ret 81 }, {
      id := 27, params := #[], stmts := #[.load (.b8) 87 9 8, .load (.b8) 88 0 240, .cmp (.eq) 89 87 88],
      term := .brCmp (.ne) 87 88 29 #[] 30 #[] }, {
      id := 28, params := #[86], stmts := #[], term := .jmp 35 #[] }, {
      id := 29, params := #[], stmts := #[.constImm 90 0], term := .jmp 28 #[89] }, {
      id := 30, params := #[], stmts := #[.load (.b8) 93 9 16, .load (.b8) 95 0 248, .constImm 96 0],
      term := .brCmp (.ne) 93 95 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[.constImm 98 0], term := .jmp 28 #[96] }, {
      id := 32, params := #[], stmts := #[.load (.b8) 101 9 24, .load (.b8) 103 0 256],
      term := .brCmp (.ne) 101 103 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[.constImm 105 0], term := .jmp 28 #[96] }, {
      id := 34, params := #[], stmts := #[.load (.b8) 108 9 32, .load (.b8) 110 0 264, .cmp (.eq) 111 108 110,
      .constImm 112 0], term := .jmp 28 #[111] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 111, .constImm 114 1], term := .ret 114 }, {
      id := 38, params := #[], stmts := #[.load (.b1) 116 12 9, .load (.b8) 119 12 12, .load (.b8) 122 12 20,
      .load (.b8) 125 12 28], term := .brCmpImm (.ugt) 119 10000 40 #[] 41 #[] }, {
      id := 39, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 141 1], term := .ret 141 }, {
      id := 41, params := #[], stmts := #[], term := .brCmpImm (.ule) 125 0 42 #[] 43 #[] }, {
      id := 43, params := #[], stmts := #[.store (.b1) 0 296 116, .store (.b8) 0 272 119,
      .store (.b8) 0 280 122, .store (.b8) 0 288 125, .storeImm (.b8) 1 0 0, .constImm 139 0],
      term := .ret 139 }], 148, .dce [0, 1, 2, 5, 6, 8, 9, 10, 139, 11, 12, 141, 13, 142, 14, 143, 144, 145,
      146, 18, 147, 19, 21, 24, 25, 28, 32, 34, 35, 39, 40, 41, 42, 43, 46, 48, 49, 51, 54, 56, 58, 61, 63, 64,
      65, 66, 67, 70, 73, 74, 77, 81, 86, 87, 88, 89, 90, 93, 95, 96, 98, 101, 103, 105, 108, 110, 111, 112,
      114, 116, 119, 122, 125]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 43], [{
      id := 38, params := #[], stmts := #[.load (.b1) 116 12 9, .load (.b8) 119 12 12, .load (.b8) 122 12 20,
      .load (.b8) 125 12 28], term := .brCmpImm (.ugt) 119 10000 39 #[] 41 #[] }, {
      id := 41, params := #[], stmts := #[], term := .brCmpImm (.ule) 125 0 39 #[] 43 #[] }], 148,
      .cfgCleanup []⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 43], [{
      id := 14, params := #[], stmts := #[], term := .jmp 13 #[42] }, {
      id := 16, params := #[], stmts := #[], term := .jmp 13 #[49] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 13 #[49] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 61 0 72, .load (.b8) 63 35 24, .cmp (.eq) 64 61 63],
      term := .jmp 13 #[64] }, {
      id := 29, params := #[], stmts := #[], term := .jmp 28 #[89] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 28 #[96] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 28 #[96] }, {
      id := 34, params := #[], stmts := #[.load (.b8) 108 9 32, .load (.b8) 110 0 264, .cmp (.eq) 111 108 110],
      term := .jmp 28 #[111] }], 148, .dce [0, 1, 2, 5, 6, 8, 9, 10, 139, 11, 12, 141, 13, 14, 144, 145, 146,
      18, 147, 19, 21, 24, 25, 28, 32, 34, 35, 39, 40, 41, 42, 46, 48, 49, 54, 56, 61, 63, 64, 66, 67, 70, 73,
      74, 77, 81, 86, 87, 88, 89, 93, 95, 96, 101, 103, 108, 110, 111, 114, 116, 119, 122, 125]⟩
  ]

def encOptHelper_9 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3], [{
      id := 1, params := #[3, 4, 5], stmts := #[.constImm 6 0, .cmp (.eq) 7 5 6],
      term := .brCmpImm (.ne) 5 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.binOp (.add64) 8 0 4, .storeImm (.b8) 8 0 0, .constImm 9 8,
      .binImm (.add64) 10 4 8, .constImm 11 1, .binImm (.add64) 12 5 (-1)], term := .jmp 1 #[0, 10, 12] }], 14,
      .forwardOpt [(0, []), (1, [.isAlias 3 0]), (2, [.isConst 6 0, .inRange 6 {
      lo := 0, hi := 0 }, .isConst 6 0, .inRange 6 {
      lo := 0, hi := 0 }, .isAlias 3 0]), (3, [])] [0, 1, 2, 3]⟩,
    ⟨.dce, [0, 1, 2, 3], [{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[1, 2] }, {
      id := 1, params := #[4, 5], stmts := #[], term := .brCmpImm (.ne) 5 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.binOp (.add64) 8 0 4, .storeImm (.b8) 8 0 0, .binImm (.add64) 10 4 8,
      .binImm (.add64) 12 5 (-1)], term := .jmp 1 #[10, 12] }], 14, .dce [0, 1, 2, 4, 5, 8, 10, 12, 13]⟩
  ]

def encOptHelper_10 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5], [{
      id := 1, params := #[5, 6, 7, 8], stmts := #[.cmp (.ult) 9 7 3], term := .brCmp (.uge) 7 3 2 #[] 3 #[] },
      {
      id := 2, params := #[], stmts := #[.constImm 10 0, .storeImm (.b8) 4 0 0, .constImm 11 0],
      term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.constImm 12 3, .binImm (.lsh64) 13 7 3, .binOp (.add64) 14 1 13,
      .load (.b8) 15 14 0, .constImm 16 0, .cmp (.ult) 17 16 15], term := .brCmpImm (.ule) 15 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 18 103, .storeImm (.b8) 4 8 103, .constImm 19 1],
      term := .ret 19 }, {
      id := 5, params := #[], stmts := #[.binOp (.add64) 20 0 13, .store (.b8) 20 0 15, .constImm 21 1,
      .binImm (.add64) 22 7 1], term := .jmp 1 #[0, 1, 22, 3] }], 23, .forwardOpt [(0, []), (1, [.isAlias 5 0,
      .isAlias 6 1, .isAlias 8 3]), (2, []), (3, [.isAlias 5 0, .isAlias 6 1, .isAlias 8 3]), (4, []), (5,
      [.isAlias 5 0, .isAlias 6 1, .isAlias 8 3])] [0, 1, 2, 3, 4, 5]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5], [{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 11 0], term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 13 7 3, .binOp (.add64) 14 1 13, .load (.b8) 15 14 0],
      term := .brCmpImm (.ule) 15 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 4 8 103, .constImm 19 1], term := .ret 19 }, {
      id := 5, params := #[], stmts := #[.binOp (.add64) 20 0 13, .store (.b8) 20 0 15,
      .binImm (.add64) 22 7 1], term := .jmp 1 #[22] }], 23, .dce [0, 1, 2, 3, 4, 7, 11, 13, 14, 15, 19, 20,
      22]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
