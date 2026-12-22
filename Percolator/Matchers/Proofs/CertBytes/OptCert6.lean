import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_11 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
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
      id := 6, params := #[], stmts := #[.constImm 22 36, .cmp (.ule) 23 22 13],
      term := .brCmpImm (.ult) 13 36 7 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[.constImm 26 1, .binImm (.add64) 27 0 9, .load (.b1) 28 0 9,
      .constImm 29 0, .cmp (.eq) 30 28 29], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.binImm (.add64) 31 9 1, .load (.b1) 32 9 1, .cmp (.eq) 33 32 29],
      term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[.binImm (.add64) 34 0 10, .load (.b1) 35 0 10, .cmp (.eq) 36 35 29],
      term := .brCmpImm (.ne) 35 0 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[.binImm (.add64) 37 12 8, .binOp (.add64) 38 37 13, .constImm 39 40,
      .binImm (.add64) 40 0 48, .load (.b8) 43 0 48, .load (.b8) 44 38 0, .cmp (.eq) 45 43 44],
      term := .brCmp (.ne) 43 44 16 #[] 17 #[] }, {
      id := 17, params := #[], stmts := #[.constImm 47 8, .binImm (.add64) 48 0 56, .load (.b8) 49 0 56,
      .binImm (.add64) 50 38 8, .load (.b8) 51 38 8, .constImm 52 0, .cmp (.eq) 53 49 51],
      term := .brCmp (.ne) 49 51 18 #[] 19 #[] }, {
      id := 19, params := #[], stmts := #[.constImm 55 16, .binImm (.add64) 56 0 64, .load (.b8) 57 0 64,
      .binImm (.add64) 58 38 16, .load (.b8) 59 38 16, .cmp (.eq) 60 57 59],
      term := .brCmp (.ne) 57 59 20 #[] 21 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 62 24, .binImm (.add64) 63 0 72, .load (.b8) 64 0 72,
      .binImm (.add64) 65 38 24, .load (.b8) 66 38 24, .cmp (.eq) 67 64 66, .constImm 68 0],
      term := .jmp 15 #[68, 67] }, {
      id := 25, params := #[], stmts := #[.constImm 71 80, .binImm (.add64) 72 0 88, .load (.b8) 73 0 88,
      .constImm 74 272, .cmp (.eq) 75 73 74], term := .brCmpImm (.ne) 73 272 26 #[] 27 #[] }, {
      id := 27, params := #[], stmts := #[.constImm 78 88, .binImm (.add64) 79 0 96, .load (.b4) 80 0 96,
      .constImm 81 0, .cmp (.eq) 82 80 81], term := .brCmpImm (.ne) 80 0 28 #[] 29 #[] }, {
      id := 29, params := #[], stmts := #[.binImm (.add64) 85 12 9, .load (.b1) 86 12 9,
      .binImm (.add64) 87 12 10, .load (.b1) 88 12 10, .constImm 89 4, .binImm (.add64) 90 12 12,
      .load (.b8) 91 12 12, .constImm 92 12, .binImm (.add64) 93 12 20, .load (.b8) 94 12 20, .constImm 95 20,
      .binImm (.add64) 96 12 28, .load (.b8) 97 12 28, .cmp (.ule) 98 26 88],
      term := .brCmpImm (.ult) 88 1 31 #[] 32 #[] }, {
      id := 30, params := #[], stmts := #[.constImm 156 103, .storeImm (.b8) 1 8 103, .constImm 157 1],
      term := .ret 157 }, {
      id := 32, params := #[], stmts := #[.cmp (.ule) 99 88 7], term := .brCmpImm (.ugt) 88 8 33 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.constImm 100 28, .constImm 101 3, .binImm (.lsh64) 102 88 3,
      .binOp (.add64) 103 102 100, .cmp (.ule) 104 103 13], term := .brCmp (.ugt) 103 13 35 #[] 36 #[] }, {
      id := 36, params := #[], stmts := #[.constImm 105 103, .constImm 106 10000, .cmp (.ule) 107 91 106],
      term := .brCmpImm (.ugt) 91 10000 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 108 1], term := .ret 108 }, {
      id := 38, params := #[], stmts := #[.constImm 109 0, .cmp (.ult) 110 109 97],
      term := .brCmpImm (.ule) 97 0 39 #[] 40 #[] }, {
      id := 39, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 111 1], term := .ret 111 }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .constImm 113 1413829197, .storeImm (.b4) 0 96 1413829197, .binImm (.add64) 114 0 100,
      .storeImm (.b4) 0 100 0, .constImm 115 144, .binImm (.add64) 116 0 240, .binImm (.add64) 117 9 8,
      .load (.b8) 120 9 8, .store (.b8) 0 240 120, .constImm 121 8, .binImm (.add64) 122 9 16,
      .load (.b8) 123 9 16, .binImm (.add64) 124 0 248, .store (.b8) 0 248 123, .constImm 125 16,
      .binImm (.add64) 126 9 24, .load (.b8) 127 9 24, .binImm (.add64) 128 0 256, .store (.b8) 0 256 127,
      .constImm 129 24, .binImm (.add64) 130 9 32, .load (.b8) 131 9 32, .binImm (.add64) 132 0 264,
      .store (.b8) 0 264 131, .constImm 133 0, .constImm 134 0], term := .jmp 41 #[134, 133] }, {
      id := 42, params := #[], stmts := #[.constImm 135 176, .binImm (.add64) 136 0 272, .store (.b8) 0 272 91,
      .constImm 137 184, .binImm (.add64) 138 0 280, .store (.b8) 0 280 94, .constImm 139 192,
      .binImm (.add64) 140 0 288, .store (.b8) 0 288 97, .constImm 141 200, .binImm (.add64) 142 0 296,
      .store (.b1) 0 296 86, .constImm 143 201, .binImm (.add64) 144 0 297, .store (.b1) 0 297 88,
      .constImm 145 208, .binImm (.add64) 146 0 304, .binImm (.add64) 147 12 36, .stackAddr 148 (-16),
      .call (some 149) "fn_11_" #[146, 147, 109, 88, 148]], term := .brCmpImm (.eq) 149 0 44 #[] 45 #[] }, {
      id := 44, params := #[], stmts := #[.constImm 152 0, .storeImm (.b8) 1 0 0, .constImm 153 0],
      term := .ret 153 }, {
      id := 46, params := #[], stmts := #[.storeImm (.b8) 1 0 0, .constImm 154 0], term := .ret 154 }, {
      id := 47, params := #[], stmts := #[.storeImm (.b8) 1 8 0, .constImm 155 1], term := .ret 155 }], 165,
      .forwardOpt [(0, []), (1, []), (2, [.isConst 3 2, .inRange 3 {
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
      lo := 2, hi := 2 }]), (10, []), (11, [.isConst 29 0, .inRange 29 {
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
      lo := 2, hi := 2 }]), (12, []), (13, [.isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (14, []), (16, [.isCmp 45 (.eq) 43 44, .inRange 45 {
      lo := 0, hi := 1 }, .isCmp 45 (.eq) 43 44, .inRange 45 {
      lo := 0, hi := 1 }, .inRange 44 {
      lo := 0, hi := 18446744073709551615 }, .inRange 44 {
      lo := 0, hi := 18446744073709551615 }, .inRange 43 {
      lo := 0, hi := 18446744073709551615 }, .inRange 43 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (17, [.isAddOff 40 0 48, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (15, [.inRange 42 {
      lo := 0, hi := 1 }, .isAddOff 37 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (18, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (19, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isAddOff 40 0 48, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (22, [.inRange 42 {
      lo := 0, hi := 1 }, .isAddOff 37 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (20, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (21, [.isAddOff 40 0 48, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 40 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .inRange 37 {
      lo := 0, hi := 18446744073709551615 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 8 0 8, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .inRange 8 {
      lo := 0, hi := 18446744073709551615 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (24, []), (25, [.isAddOff 37 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (26, []), (27, [.isAddOff 37 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isAddOff 8 0 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (28, []), (29, [.isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 26 1, .inRange 26 {
      lo := 1, hi := 1 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }, .isConst 3 2, .inRange 3 {
      lo := 2, hi := 2 }]), (31, []), (32, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (30, []), (33, []), (34, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (35, []), (36, [.isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (37, [.isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }, .isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }]), (38, [.isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }, .isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (39, [.isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }, .isConst 105 103, .inRange 105 {
      lo := 103, hi := 103 }]), (40, [.isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .isConst 89 4, .inRange 89 {
      lo := 4, hi := 4 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isConst 81 0, .inRange 81 {
      lo := 0, hi := 0 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }, .isConst 7 8, .inRange 7 {
      lo := 8, hi := 8 }]), (41, [.isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8]), (42, [.isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .isConst 100 28, .inRange 100 {
      lo := 28, hi := 28 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 37 12 8]), (44, []), (45, [])] [0, 1, 2, 3, 4, 5, 6, 7,
      8, 9, 10, 11, 12, 13, 14, 16, 17, 15, 18, 19, 22, 20, 21, 24, 25, 26, 27, 28, 29, 31, 32, 30, 33, 34, 35,
      36, 37, 38, 39, 40, 41, 42, 44, 45]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0], term := .brCmpImm (.ult) 2 2 1 #[] 2 #[] }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 8 0 8, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binImm (.add64) 11 2 (-2), .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 0 8], term := .brCmpImm (.ne) 14 255 3 #[] 4 #[] }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0], term := .brCmpImm (.ne) 19 255 5 #[] 6 #[] }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ult) 13 36 7 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[.load (.b1) 28 0 9], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.load (.b1) 32 9 1], term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[.load (.b1) 35 0 10], term := .brCmpImm (.ne) 35 0 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[.binImm (.add64) 37 12 8, .binOp (.add64) 38 37 13,
      .load (.b8) 43 0 48, .load (.b8) 44 38 0, .cmp (.eq) 45 43 44],
      term := .brCmp (.ne) 43 44 16 #[] 17 #[] }, {
      id := 15, params := #[42], stmts := #[], term := .jmp 22 #[] }, {
      id := 16, params := #[], stmts := #[.constImm 46 0], term := .jmp 15 #[45] }, {
      id := 17, params := #[], stmts := #[.load (.b8) 49 0 56, .load (.b8) 51 38 8, .constImm 52 0],
      term := .brCmp (.ne) 49 51 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 54 0], term := .jmp 15 #[52] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 57 0 64, .load (.b8) 59 38 16],
      term := .brCmp (.ne) 57 59 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[.constImm 61 0], term := .jmp 15 #[52] }, {
      id := 21, params := #[], stmts := #[.load (.b8) 64 0 72, .load (.b8) 66 38 24, .cmp (.eq) 67 64 66,
      .constImm 68 0], term := .jmp 15 #[67] }, {
      id := 25, params := #[], stmts := #[.load (.b8) 73 0 88], term := .brCmpImm (.ne) 73 272 26 #[] 27 #[] },
      {
      id := 27, params := #[], stmts := #[.binImm (.add64) 79 0 96, .load (.b4) 80 0 96],
      term := .brCmpImm (.ne) 80 0 28 #[] 29 #[] }, {
      id := 29, params := #[], stmts := #[.load (.b1) 86 12 9, .load (.b1) 88 12 10, .load (.b8) 91 12 12,
      .load (.b8) 94 12 20, .load (.b8) 97 12 28], term := .brCmpImm (.ult) 88 1 31 #[] 32 #[] }, {
      id := 30, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 157 1], term := .ret 157 }, {
      id := 32, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 33 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.constImm 100 28, .binImm (.lsh64) 102 88 3,
      .binOp (.add64) 103 102 100], term := .brCmp (.ugt) 103 13 35 #[] 36 #[] }, {
      id := 36, params := #[], stmts := #[], term := .brCmpImm (.ugt) 91 10000 37 #[] 38 #[] }, {
      id := 38, params := #[], stmts := #[.constImm 109 0], term := .brCmpImm (.ule) 97 0 39 #[] 40 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0, .load (.b8) 120 9 8, .store (.b8) 0 240 120,
      .load (.b8) 123 9 16, .store (.b8) 0 248 123, .load (.b8) 127 9 24, .store (.b8) 0 256 127,
      .load (.b8) 131 9 32, .store (.b8) 0 264 131, .constImm 133 0, .constImm 134 0], term := .jmp 41 #[] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 42 #[] }, {
      id := 42, params := #[], stmts := #[.store (.b8) 0 272 91, .store (.b8) 0 280 94, .store (.b8) 0 288 97,
      .store (.b1) 0 296 86, .store (.b1) 0 297 88, .binImm (.add64) 146 0 304, .binImm (.add64) 147 12 36,
      .stackAddr 148 (-16), .call (some 149) "fn_11_" #[146, 147, 109, 88, 148]],
      term := .brCmpImm (.eq) 149 0 44 #[] 45 #[] }, {
      id := 44, params := #[], stmts := #[.storeImm (.b8) 1 0 0, .constImm 153 0], term := .ret 153 }], 165,
      .dce [0, 1, 2, 131, 133, 5, 134, 6, 8, 9, 10, 11, 12, 13, 14, 146, 18, 147, 19, 148, 149, 21, 150, 151,
      24, 153, 25, 154, 155, 28, 157, 158, 159, 32, 160, 161, 162, 35, 163, 164, 37, 38, 42, 43, 44, 45, 46, 49,
      51, 52, 54, 57, 59, 61, 64, 66, 67, 68, 69, 70, 73, 76, 77, 79, 80, 83, 84, 86, 88, 91, 94, 97, 100, 102,
      103, 108, 109, 111, 112, 120, 123, 127]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26,
    27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 42, 44, 45], [{
      id := 29, params := #[], stmts := #[.load (.b1) 86 12 9, .load (.b1) 88 12 10, .load (.b8) 91 12 12,
      .load (.b8) 94 12 20, .load (.b8) 97 12 28], term := .brCmpImm (.ult) 88 1 30 #[] 32 #[] }, {
      id := 32, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 30 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.constImm 100 28, .binImm (.lsh64) 102 88 3,
      .binOp (.add64) 103 102 100], term := .brCmp (.ugt) 103 13 30 #[] 36 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0, .load (.b8) 120 9 8, .store (.b8) 0 240 120,
      .load (.b8) 123 9 16, .store (.b8) 0 248 123, .load (.b8) 127 9 24, .store (.b8) 0 256 127,
      .load (.b8) 131 9 32, .store (.b8) 0 264 131, .constImm 133 0, .constImm 134 0], term := .jmp 42 #[] }],
      165, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26,
    27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 42, 44, 45], [{
      id := 34, params := #[], stmts := #[.constImm 100 28, .binImm (.lsh64) 102 88 3,
      .binImm (.add64) 103 102 28], term := .brCmp (.ugt) 103 13 30 #[] 36 #[] }], 165, .forwardOpt [(0, []),
      (1, []), (2, [.inRange 2 {
      lo := 0, hi := 18446744073709551615 }, .inRange 2 {
      lo := 0, hi := 18446744073709551615 }]), (3, []), (4, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (5, []), (6, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (7, []), (8, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (9, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (10, []), (11, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (12, []), (13, [.inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (14, []), (16, [.isCmp 45 (.eq) 43 44, .inRange 45 {
      lo := 0, hi := 1 }, .isCmp 45 (.eq) 43 44, .inRange 45 {
      lo := 0, hi := 1 }, .inRange 44 {
      lo := 0, hi := 18446744073709551615 }, .inRange 44 {
      lo := 0, hi := 18446744073709551615 }, .inRange 43 {
      lo := 0, hi := 18446744073709551615 }, .inRange 43 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (17, [.inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (15, [.inRange 42 {
      lo := 0, hi := 1 }]), (18, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (19, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (22, [.inRange 42 {
      lo := 0, hi := 1 }]), (20, [.isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .isConst 52 0, .inRange 52 {
      lo := 0, hi := 0 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (21, [.inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 38 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }, .inRange 13 {
      lo := 0, hi := 18446744073709551615 }]), (24, []), (25, []), (26, []), (27, []), (28, []), (29,
      [.isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (30, []), (32, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (34, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (36, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (37, []), (38, [.inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (39, []), (40, [.isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 79 0 96, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }]), (42, [.isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .isConst 109 0, .inRange 109 {
      lo := 0, hi := 0 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 97 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 94 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 91 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }, .inRange 86 {
      lo := 0, hi := 255 }]), (44, []), (45, [])] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 15,
      18, 19, 22, 20, 21, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 42, 44, 45]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27,
    28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 42, 44, 45], [{
      id := 16, params := #[], stmts := #[], term := .jmp 15 #[45] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 21, params := #[], stmts := #[.load (.b8) 64 0 72, .load (.b8) 66 38 24, .cmp (.eq) 67 64 66],
      term := .jmp 15 #[67] }, {
      id := 34, params := #[], stmts := #[.binImm (.lsh64) 102 88 3, .binImm (.add64) 103 102 28],
      term := .brCmp (.ugt) 103 13 30 #[] 36 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0, .load (.b8) 120 9 8, .store (.b8) 0 240 120,
      .load (.b8) 123 9 16, .store (.b8) 0 248 123, .load (.b8) 127 9 24, .store (.b8) 0 256 127,
      .load (.b8) 131 9 32, .store (.b8) 0 264 131], term := .jmp 42 #[] }], 165, .dce [0, 1, 2, 131, 5, 6, 8,
      9, 10, 11, 12, 13, 14, 146, 18, 147, 19, 148, 149, 21, 150, 151, 24, 153, 25, 28, 157, 159, 32, 160, 161,
      162, 35, 163, 164, 37, 38, 42, 43, 44, 45, 49, 51, 52, 57, 59, 64, 66, 67, 69, 70, 73, 76, 77, 79, 80, 83,
      84, 86, 88, 91, 94, 97, 102, 103, 108, 109, 111, 112, 120, 123, 127]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
