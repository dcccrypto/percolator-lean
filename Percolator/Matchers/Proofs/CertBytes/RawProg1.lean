import LeanSVM.Compiler.IR

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF

def rawHelper_9 : Func :=
  {
    name := "LeanSVM.CPI.zeroWords", labelPrefix := "fn_10_", isEntry := false, params := #[0, 1, 2],
    blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1, 2] }, {
      id := 1, params := #[3, 4, 5], stmts := #[.constImm 6 0, .cmp (.eq) 7 5 6],
      term := .brCmpImm (.eq) 7 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.binOp (.add64) 8 3 4, .store (.b8) 8 0 6, .constImm 9 8,
      .binOp (.add64) 10 4 9, .constImm 11 1, .binOp (.sub64) 12 5 11], term := .jmp 1 #[3, 10, 12] }, {
      id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }], stackAllocBytes := 0,
      nextVReg := 14 }

def rawHelper_10 : Func :=
  {
    name := "Percolator.Matcher.copyAllowedMarketsLoop", labelPrefix := "fn_11_", isEntry := false,
    params := #[0, 1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1, 2, 3] }, {
      id := 1, params := #[5, 6, 7, 8], stmts := #[.cmp (.ult) 9 7 8],
      term := .brCmpImm (.eq) 9 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 10 0, .store (.b8) 4 0 10, .constImm 11 0],
      term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.constImm 12 3, .binOp (.lsh64) 13 7 12, .binOp (.add64) 14 6 13,
      .load (.b8) 15 14 0, .constImm 16 0, .cmp (.ult) 17 16 15], term := .brCmpImm (.eq) 17 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 18 103, .store (.b8) 4 8 18, .constImm 19 1],
      term := .ret 19 }, {
      id := 5, params := #[], stmts := #[.binOp (.add64) 20 5 13, .store (.b8) 20 0 15, .constImm 21 1,
      .binOp (.add64) 22 7 21], term := .jmp 1 #[5, 6, 22, 8] }], stackAllocBytes := 0, nextVReg := 23 }

def rawHelper_11 : Func :=
  {
    name := "Percolator.Matcher.handleInitPropAmm", labelPrefix := "fn_9_", isEntry := false, params := #[0, 1],
    blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .constImm 3 2, .cmp (.ule) 4 3 2],
      term := .brCmpImm (.eq) 4 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 5 47244640256, .store (.b8) 1 8 5, .constImm 6 1],
      term := .ret 6 }, {
      id := 2, params := #[], stmts := #[.constImm 7 8, .binOp (.add64) 8 0 7, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binOp (.sub64) 11 2 3, .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 8 0, .constImm 15 109, .constImm 16 255, .cmp (.eq) 17 14 16],
      term := .brCmpImm (.eq) 17 0 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.store (.b8) 1 8 15, .constImm 18 1], term := .ret 18 }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0, .cmp (.eq) 20 19 16],
      term := .brCmpImm (.eq) 20 0 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.store (.b8) 1 8 15, .constImm 21 1], term := .ret 21 }, {
      id := 6, params := #[], stmts := #[.constImm 22 36, .cmp (.ule) 23 22 13],
      term := .brCmpImm (.eq) 23 0 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.constImm 24 12884901888, .store (.b8) 1 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 8, params := #[], stmts := #[.constImm 26 1, .binOp (.add64) 27 8 26, .load (.b1) 28 27 0,
      .constImm 29 0, .cmp (.eq) 30 28 29], term := .brCmpImm (.eq) 30 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.binOp (.add64) 31 9 26, .load (.b1) 32 31 0, .cmp (.eq) 33 32 29],
      term := .brCmpImm (.eq) 33 0 11 #[] 12 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 163 34359738368, .store (.b8) 1 8 163, .constImm 164 1],
      term := .ret 164 }, {
      id := 11, params := #[], stmts := #[.binOp (.add64) 34 8 3, .load (.b1) 35 34 0, .cmp (.eq) 36 35 29],
      term := .brCmpImm (.eq) 36 0 13 #[] 14 #[] }, {
      id := 12, params := #[], stmts := #[.constImm 161 34359738368, .store (.b8) 1 8 161, .constImm 162 1],
      term := .ret 162 }, {
      id := 13, params := #[], stmts := #[.binOp (.add64) 37 12 7, .binOp (.add64) 38 37 13, .constImm 39 40,
      .binOp (.add64) 40 8 39, .load (.b8) 43 40 0, .load (.b8) 44 38 0, .cmp (.eq) 45 43 44],
      term := .brCmpImm (.eq) 45 0 16 #[] 17 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 159 17179869184, .store (.b8) 1 8 159, .constImm 160 1],
      term := .ret 160 }, {
      id := 15, params := #[41, 42], stmts := #[], term := .jmp 22 #[] }, {
      id := 16, params := #[], stmts := #[.constImm 46 0], term := .jmp 15 #[46, 45] }, {
      id := 17, params := #[], stmts := #[.constImm 47 8, .binOp (.add64) 48 40 47, .load (.b8) 49 48 0,
      .binOp (.add64) 50 38 47, .load (.b8) 51 50 0, .constImm 52 0, .cmp (.eq) 53 49 51],
      term := .brCmpImm (.eq) 53 0 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 54 0], term := .jmp 15 #[54, 52] }, {
      id := 19, params := #[], stmts := #[.constImm 55 16, .binOp (.add64) 56 40 55, .load (.b8) 57 56 0,
      .binOp (.add64) 58 38 55, .load (.b8) 59 58 0, .cmp (.eq) 60 57 59],
      term := .brCmpImm (.eq) 60 0 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[.constImm 61 0], term := .jmp 15 #[61, 52] }, {
      id := 21, params := #[], stmts := #[.constImm 62 24, .binOp (.add64) 63 40 62, .load (.b8) 64 63 0,
      .binOp (.add64) 65 38 62, .load (.b8) 66 65 0, .cmp (.eq) 67 64 66, .constImm 68 0], term := .jmp 15 #[68,
      67] }, {
      id := 22, params := #[], stmts := #[], term := .brCmpImm (.eq) 42 0 24 #[] 25 #[] }, {
      id := 23, params := #[], stmts := #[.store (.b8) 1 8 42, .constImm 158 1], term := .ret 158 }, {
      id := 24, params := #[], stmts := #[.constImm 69 77309411328, .store (.b8) 1 8 69, .constImm 70 1],
      term := .ret 70 }, {
      id := 25, params := #[], stmts := #[.constImm 71 80, .binOp (.add64) 72 8 71, .load (.b8) 73 72 0,
      .constImm 74 272, .cmp (.eq) 75 73 74], term := .brCmpImm (.eq) 75 0 26 #[] 27 #[] }, {
      id := 26, params := #[], stmts := #[.constImm 76 17179869184, .store (.b8) 1 8 76, .constImm 77 1],
      term := .ret 77 }, {
      id := 27, params := #[], stmts := #[.constImm 78 88, .binOp (.add64) 79 8 78, .load (.b4) 80 79 0,
      .constImm 81 0, .cmp (.eq) 82 80 81], term := .brCmpImm (.eq) 82 0 28 #[] 29 #[] }, {
      id := 28, params := #[], stmts := #[.constImm 83 38654705664, .store (.b8) 1 8 83, .constImm 84 1],
      term := .ret 84 }, {
      id := 29, params := #[], stmts := #[.binOp (.add64) 85 37 26, .load (.b1) 86 85 0,
      .binOp (.add64) 87 37 3, .load (.b1) 88 87 0, .constImm 89 4, .binOp (.add64) 90 37 89,
      .load (.b8) 91 90 0, .constImm 92 12, .binOp (.add64) 93 37 92, .load (.b8) 94 93 0, .constImm 95 20,
      .binOp (.add64) 96 37 95, .load (.b8) 97 96 0, .cmp (.ule) 98 26 88],
      term := .brCmpImm (.eq) 98 0 31 #[] 32 #[] }, {
      id := 30, params := #[], stmts := #[.constImm 156 103, .store (.b8) 1 8 156, .constImm 157 1],
      term := .ret 157 }, {
      id := 31, params := #[], stmts := #[], term := .jmp 30 #[] }, {
      id := 32, params := #[], stmts := #[.cmp (.ule) 99 88 7], term := .brCmpImm (.eq) 99 0 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 30 #[] }, {
      id := 34, params := #[], stmts := #[.constImm 100 28, .constImm 101 3, .binOp (.lsh64) 102 88 101,
      .binOp (.add64) 103 100 102, .cmp (.ule) 104 103 13], term := .brCmpImm (.eq) 104 0 35 #[] 36 #[] }, {
      id := 35, params := #[], stmts := #[], term := .jmp 30 #[] }, {
      id := 36, params := #[], stmts := #[.constImm 105 103, .constImm 106 10000, .cmp (.ule) 107 91 106],
      term := .brCmpImm (.eq) 107 0 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.store (.b8) 1 8 105, .constImm 108 1], term := .ret 108 }, {
      id := 38, params := #[], stmts := #[.constImm 109 0, .cmp (.ult) 110 109 97],
      term := .brCmpImm (.eq) 110 0 39 #[] 40 #[] }, {
      id := 39, params := #[], stmts := #[.store (.b8) 1 8 105, .constImm 111 1], term := .ret 111 }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .constImm 113 1413829197, .store (.b4) 79 0 113, .binOp (.add64) 114 79 89, .store (.b4) 114 0 81,
      .constImm 115 144, .binOp (.add64) 116 79 115, .binOp (.add64) 117 9 7, .load (.b8) 120 117 0,
      .store (.b8) 116 0 120, .constImm 121 8, .binOp (.add64) 122 117 121, .load (.b8) 123 122 0,
      .binOp (.add64) 124 116 121, .store (.b8) 124 0 123, .constImm 125 16, .binOp (.add64) 126 117 125,
      .load (.b8) 127 126 0, .binOp (.add64) 128 116 125, .store (.b8) 128 0 127, .constImm 129 24,
      .binOp (.add64) 130 117 129, .load (.b8) 131 130 0, .binOp (.add64) 132 116 129, .store (.b8) 132 0 131,
      .constImm 133 0, .constImm 134 0], term := .jmp 41 #[134, 133] }, {
      id := 41, params := #[118, 119], stmts := #[], term := .jmp 42 #[] }, {
      id := 42, params := #[], stmts := #[.constImm 135 176, .binOp (.add64) 136 79 135, .store (.b8) 136 0 91,
      .constImm 137 184, .binOp (.add64) 138 79 137, .store (.b8) 138 0 94, .constImm 139 192,
      .binOp (.add64) 140 79 139, .store (.b8) 140 0 97, .constImm 141 200, .binOp (.add64) 142 79 141,
      .store (.b1) 142 0 86, .constImm 143 201, .binOp (.add64) 144 79 143, .store (.b1) 144 0 88,
      .constImm 145 208, .binOp (.add64) 146 79 145, .binOp (.add64) 147 37 100, .stackAddr 148 (-16),
      .call (some 149) "fn_11_" #[146, 147, 109, 88, 148]], term := .brCmpImm (.eq) 149 0 44 #[] 45 #[] }, {
      id := 43, params := #[], stmts := #[], term := .jmp 47 #[] }, {
      id := 44, params := #[], stmts := #[.constImm 152 0, .store (.b8) 1 0 152, .constImm 153 0],
      term := .ret 153 }, {
      id := 45, params := #[], stmts := #[.loadStack (.b8) 150 (-8), .store (.b8) 1 8 150, .constImm 151 1],
      term := .ret 151 }, {
      id := 46, params := #[], stmts := #[.store (.b8) 1 0 119, .constImm 154 0], term := .ret 154 }, {
      id := 47, params := #[], stmts := #[.store (.b8) 1 8 119, .constImm 155 1], term := .ret 155 }],
      stackAllocBytes := 16, nextVReg := 165 }

end Percolator.Matchers.Proofs.CertBytes
