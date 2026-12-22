import LeanSVM.Compiler.IR

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF

def optEntry : Func :=
  {
    name := "Percolator.Matcher.entrypoint", labelPrefix := "", isEntry := true, params := #[0], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 3 0 0, .binImm (.add64) 5 0 8, .call (some 6) "fn_0_" #[5,
      3], .load (.b8) 7 6 0], term := .brCmpImm (.ult) 7 1 2 #[] 3 #[] }, {
      id := 1, params := #[1, 2], stmts := #[], term := .brCmpImm (.eq) 1 0 16 #[] 17 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 10 12884901888, .constImm 11 1], term := .jmp 1 #[11, 10] },
      {
      id := 3, params := #[], stmts := #[.load (.b1) 13 6 8], term := .brCmpImm (.ne) 13 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 1 6 #[] 7 #[] }, {
      id := 5, params := #[], stmts := #[.stackAddr 34 (-16), .call (some 35) "fn_9_" #[0, 34]],
      term := .brCmpImm (.eq) 35 0 14 #[] 15 #[] }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 2 8 #[] 9 #[] }, {
      id := 7, params := #[], stmts := #[.stackAddr 28 (-16), .call (some 29) "fn_8_" #[0, 28]],
      term := .brCmpImm (.eq) 29 0 12 #[] 13 #[] }, {
      id := 8, params := #[], stmts := #[.constImm 20 123, .constImm 21 1], term := .jmp 1 #[21, 20] }, {
      id := 9, params := #[], stmts := #[.stackAddr 22 (-16), .call (some 23) "fn_2_" #[0, 22]],
      term := .brCmpImm (.eq) 23 0 10 #[] 11 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 26 0, .constImm 27 0], term := .jmp 1 #[27, 26] }, {
      id := 11, params := #[], stmts := #[.loadStack (.b8) 24 (-8), .constImm 25 1], term := .jmp 1 #[25, 24] },
      {
      id := 12, params := #[], stmts := #[.constImm 32 0, .constImm 33 0], term := .jmp 1 #[33, 32] }, {
      id := 13, params := #[], stmts := #[.loadStack (.b8) 30 (-8), .constImm 31 1], term := .jmp 1 #[31, 30] },
      {
      id := 14, params := #[], stmts := #[.constImm 38 0, .constImm 39 0], term := .jmp 1 #[39, 38] }, {
      id := 15, params := #[], stmts := #[.loadStack (.b8) 36 (-8), .constImm 37 1], term := .jmp 1 #[37, 36] },
      {
      id := 16, params := #[], stmts := #[.constImm 40 0], term := .ret 40 }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 31 #[2] 19 #[] }, {
      id := 19, params := #[], stmts := #[.constImm 43 4294967296], term := .ret 43 }, {
      id := 31, params := #[55], stmts := #[], term := .ret 55 }], stackAllocBytes := 16, nextVReg := 56 }

def optHelper_0 : Func :=
  {
    name := "LeanSVM.AccountView.nextCursor", labelPrefix := "fn_1_", isEntry := false, params := #[0],
    blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b1) 1 0 0], term := .brCmpImm (.ne) 1 255 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.binImm (.add64) 5 0 8], term := .ret 5 }, {
      id := 2, params := #[], stmts := #[.load (.b8) 8 0 80, .binImm (.add64) 10 8 10343,
      .binImm (.and64) 12 10 (-8), .binOp (.add64) 13 0 12], term := .ret 13 }], stackAllocBytes := 0,
      nextVReg := 14 }

def optHelper_1 : Func :=
  {
    name := "LeanSVM.Input.skipAccounts", labelPrefix := "fn_0_", isEntry := false, params := #[0, 1],
    blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1] }, {
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 15 #[2] }, {
      id := 2, params := #[], stmts := #[.call (some 6) "fn_1_" #[2], .binImm (.add64) 8 3 (-1)],
      term := .jmp 1 #[6, 8] }, {
      id := 15, params := #[20], stmts := #[], term := .ret 20 }], stackAllocBytes := 0, nextVReg := 21 }

def optHelper_2 : Func :=
  {
    name := "Percolator.Matcher.searchDiscount", labelPrefix := "fn_3_", isEntry := false, params := #[0, 1, 2,
    3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16],
      term := .jmp 1 #[6, 7] }, {
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 24 #[13] 4 #[] }, {
      id := 2, params := #[15], stmts := #[.binImm (.rsh64) 48 14 1], term := .jmp 1 #[15, 48] }, {
      id := 4, params := #[], stmts := #[.binOp (.add64) 18 13 14], term := .brCmp (.ugt) 18 5 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 6, params := #[], stmts := #[.binOp (.mul64) 20 0 18, .constImm 21 4294967295,
      .binOp (.and64) 22 1 21, .binImm (.rsh64) 24 1 32, .binOp (.and64) 25 18 21, .binImm (.rsh64) 26 18 32,
      .binOp (.mul64) 27 22 25, .binOp (.mul64) 28 22 26, .binOp (.mul64) 29 24 25, .binImm (.rsh64) 30 27 32,
      .binOp (.and64) 31 28 21, .binOp (.and64) 32 29 21, .binImm (.rsh64) 33 28 32, .binImm (.rsh64) 34 29 32,
      .binOp (.mul64) 35 24 26, .binOp (.add64) 36 30 31, .binOp (.add64) 37 36 32, .binOp (.add64) 38 35 33,
      .binOp (.add64) 39 38 34, .binImm (.rsh64) 40 37 32, .binOp (.add64) 41 39 40, .binOp (.add64) 42 20 41],
      term := .brCmp (.uge) 42 2 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[], term := .brCmp (.ne) 42 2 9 #[] 10 #[] }, {
      id := 8, params := #[], stmts := #[], term := .jmp 2 #[18] }, {
      id := 9, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 10, params := #[], stmts := #[.binOp (.mul64) 45 1 18], term := .brCmp (.ugt) 45 3 11 #[] 12 #[] },
      {
      id := 11, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 12, params := #[], stmts := #[], term := .jmp 2 #[18] }, {
      id := 24, params := #[60], stmts := #[], term := .ret 60 }], stackAllocBytes := 0, nextVReg := 61 }

def optHelper_3 : Func :=
  {
    name := "Percolator.Matcher.checkMarketAllowedLoop", labelPrefix := "fn_5_", isEntry := false,
    params := #[0, 1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 8 201, .constImm 11 1], term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 14 7 3, .binImm (.add64) 15 14 208,
      .binOp (.add64) 16 0 15, .load (.b8) 17 16 0], term := .brCmp (.ne) 17 1 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 20 7 1], term := .jmp 1 #[20] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 22 0], term := .ret 22 }],
      stackAllocBytes := 0, nextVReg := 23 }

def optHelper_4 : Func :=
  {
    name := "_private.LeanSVM.Math.0.LeanSVM.Math.mulDiv128Slow", labelPrefix := "fn_7_", isEntry := false,
    params := #[0, 1, 2, 3], blocks := #[{
      id := 0, params := #[], stmts := #[.constImm 4 4294967295, .binOp (.and64) 5 0 4, .constImm 6 32,
      .binImm (.rsh64) 56 0 32, .binOp (.and64) 57 1 4, .binImm (.rsh64) 58 1 32, .binOp (.mul64) 59 5 57,
      .binOp (.mul64) 60 5 58, .binOp (.mul64) 61 56 57, .binOp (.mul64) 62 56 58, .binImm (.rsh64) 63 59 32,
      .binOp (.and64) 64 60 4, .binOp (.add64) 65 63 64, .binOp (.and64) 66 61 4, .binOp (.add64) 67 65 66,
      .binOp (.and64) 68 59 4, .binImm (.lsh64) 69 67 32, .binOp (.or64) 70 68 69, .binImm (.rsh64) 74 60 32,
      .binOp (.add64) 75 62 74, .binImm (.rsh64) 76 61 32, .binOp (.add64) 77 75 76, .binImm (.rsh64) 78 67 32,
      .binOp (.add64) 79 77 78, .constImm 80 0], term := .brCmpImm (.ne) 79 0 16 #[] 17 #[] }, {
      id := 1, params := #[8], stmts := #[.binImm (.lsh64) 188 30 32, .binOp (.or64) 189 188 8,
      .store (.b8) 3 0 189, .constImm 190 0], term := .ret 190 }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 187 15 (-1)], term := .jmp 1 #[187] }, {
      id := 3, params := #[15, 16], stmts := #[], term := .brCmp (.uge) 16 166 63 #[] 64 #[] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 178 167 (-1), .binOp (.add64) 179 170 136],
      term := .jmp 3 #[178, 179] }, {
      id := 5, params := #[30], stmts := #[.binImm (.lsh64) 162 73 32, .binOp (.add64) 163 162 138,
      .binOp (.mul64) 164 30 82, .binOp (.sub64) 165 163 164, .constImm 166 4294967296],
      term := .brCmpImm (.ne) 136 0 53 #[] 54 #[] }, {
      id := 6, params := #[], stmts := #[.binImm (.add64) 161 45 (-1)], term := .jmp 5 #[161] }, {
      id := 7, params := #[45, 46], stmts := #[], term := .brCmp (.uge) 46 140 47 #[] 48 #[] }, {
      id := 8, params := #[], stmts := #[.binImm (.add64) 152 141 (-1), .binOp (.add64) 153 144 136],
      term := .jmp 7 #[152, 153] }, {
      id := 9, params := #[73], stmts := #[.binOp (.lsh64) 135 70 81, .binImm (.rsh64) 136 82 32,
      .binOp (.and64) 137 82 4, .binImm (.rsh64) 138 135 32, .binOp (.and64) 139 135 4,
      .constImm 140 4294967296], term := .brCmpImm (.ne) 136 0 37 #[] 38 #[] }, {
      id := 10, params := #[81, 82], stmts := #[], term := .brCmpImm (.ne) 81 0 35 #[] 36 #[] }, {
      id := 11, params := #[83, 84], stmts := #[.constImm 124 9223372036854775808],
      term := .brCmp (.uge) 84 124 33 #[] 34 #[] }, {
      id := 12, params := #[85, 86], stmts := #[.constImm 119 4611686018427387904],
      term := .brCmp (.uge) 86 119 31 #[] 32 #[] }, {
      id := 13, params := #[87, 88], stmts := #[.constImm 114 1152921504606846976],
      term := .brCmp (.uge) 88 114 29 #[] 30 #[] }, {
      id := 14, params := #[89, 90], stmts := #[.constImm 109 72057594037927936],
      term := .brCmp (.uge) 90 109 27 #[] 28 #[] }, {
      id := 15, params := #[91, 92], stmts := #[.constImm 104 281474976710656],
      term := .brCmp (.uge) 92 104 25 #[] 26 #[] }, {
      id := 16, params := #[], stmts := #[], term := .brCmp (.uge) 79 2 18 #[] 19 #[] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 22 #[] 23 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 95 103079215104, .store (.b8) 3 8 95, .constImm 96 1],
      term := .ret 96 }, {
      id := 19, params := #[], stmts := #[.constImm 97 4294967296], term := .brCmp (.uge) 2 97 20 #[] 21 #[] },
      {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[80, 2] }, {
      id := 21, params := #[], stmts := #[.binImm (.lsh64) 99 2 32], term := .jmp 15 #[6, 99] }, {
      id := 22, params := #[], stmts := #[.binOp (.div64) 101 70 2], term := .jmp 24 #[101] }, {
      id := 23, params := #[], stmts := #[.constImm 102 0], term := .jmp 24 #[102] }, {
      id := 24, params := #[100], stmts := #[.store (.b8) 3 0 100, .constImm 103 0], term := .ret 103 }, {
      id := 25, params := #[], stmts := #[], term := .jmp 14 #[91, 92] }, {
      id := 26, params := #[], stmts := #[.binImm (.add64) 107 91 16, .binImm (.lsh64) 108 92 16],
      term := .jmp 14 #[107, 108] }, {
      id := 27, params := #[], stmts := #[], term := .jmp 13 #[89, 90] }, {
      id := 28, params := #[], stmts := #[.binImm (.add64) 112 89 8, .binImm (.lsh64) 113 90 8],
      term := .jmp 13 #[112, 113] }, {
      id := 29, params := #[], stmts := #[], term := .jmp 12 #[87, 88] }, {
      id := 30, params := #[], stmts := #[.binImm (.add64) 117 87 4, .binImm (.lsh64) 118 88 4],
      term := .jmp 12 #[117, 118] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 11 #[85, 86] }, {
      id := 32, params := #[], stmts := #[.binImm (.add64) 122 85 2, .binImm (.lsh64) 123 86 2],
      term := .jmp 11 #[122, 123] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 10 #[83, 84] }, {
      id := 34, params := #[], stmts := #[.binImm (.add64) 127 83 1, .binImm (.lsh64) 128 84 1],
      term := .jmp 10 #[127, 128] }, {
      id := 35, params := #[], stmts := #[.binOp (.lsh64) 130 79 81, .constImm 131 64,
      .binOp (.sub64) 132 131 81, .binOp (.rsh64) 133 70 132, .binOp (.or64) 134 130 133],
      term := .jmp 9 #[134] }, {
      id := 36, params := #[], stmts := #[], term := .jmp 9 #[79] }, {
      id := 37, params := #[], stmts := #[.binOp (.div64) 142 73 136], term := .jmp 39 #[142] }, {
      id := 38, params := #[], stmts := #[.constImm 143 0], term := .jmp 39 #[143] }, {
      id := 39, params := #[141], stmts := #[], term := .brCmpImm (.ne) 136 0 40 #[] 41 #[] }, {
      id := 40, params := #[], stmts := #[.binOp (.mod64) 145 73 136], term := .jmp 42 #[145] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 42 #[73] }, {
      id := 42, params := #[144], stmts := #[], term := .brCmp (.ugt) 140 141 43 #[] 8 #[] }, {
      id := 43, params := #[], stmts := #[.binImm (.lsh64) 147 144 32, .binOp (.add64) 148 147 138,
      .binOp (.mul64) 149 141 137], term := .brCmp (.uge) 148 149 45 #[] 8 #[] }, {
      id := 45, params := #[], stmts := #[], term := .jmp 7 #[141, 144] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 48, params := #[], stmts := #[], term := .brCmp (.ugt) 140 45 49 #[] 6 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.lsh64) 156 46 32, .binOp (.add64) 157 156 138,
      .binOp (.mul64) 158 45 137], term := .brCmp (.uge) 157 158 51 #[] 6 #[] }, {
      id := 51, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 53, params := #[], stmts := #[.binOp (.div64) 168 165 136], term := .jmp 55 #[168] }, {
      id := 54, params := #[], stmts := #[.constImm 169 0], term := .jmp 55 #[169] }, {
      id := 55, params := #[167], stmts := #[], term := .brCmpImm (.ne) 136 0 56 #[] 57 #[] }, {
      id := 56, params := #[], stmts := #[.binOp (.mod64) 171 165 136], term := .jmp 58 #[171] }, {
      id := 57, params := #[], stmts := #[], term := .jmp 58 #[165] }, {
      id := 58, params := #[170], stmts := #[], term := .brCmp (.ugt) 166 167 59 #[] 4 #[] }, {
      id := 59, params := #[], stmts := #[.binImm (.lsh64) 173 170 32, .binOp (.add64) 174 173 139,
      .binOp (.mul64) 175 167 137], term := .brCmp (.uge) 174 175 61 #[] 4 #[] }, {
      id := 61, params := #[], stmts := #[], term := .jmp 3 #[167, 170] }, {
      id := 63, params := #[], stmts := #[], term := .jmp 1 #[15] }, {
      id := 64, params := #[], stmts := #[], term := .brCmp (.ugt) 166 15 65 #[] 2 #[] }, {
      id := 65, params := #[], stmts := #[.binImm (.lsh64) 182 16 32, .binOp (.add64) 183 182 139,
      .binOp (.mul64) 184 15 137], term := .brCmp (.uge) 183 184 67 #[] 2 #[] }, {
      id := 67, params := #[], stmts := #[], term := .jmp 1 #[15] }], stackAllocBytes := 0, nextVReg := 191 }

def optHelper_5 : Func :=
  {
    name := "LeanSVM.Math.mulDiv64", labelPrefix := "fn_6_", isEntry := false, params := #[0, 1, 2, 3],
    blocks := #[{
      id := 0, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[], term := .brCmpImm (.ne) 0 0 3 #[] 4 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 24 103079215104, .store (.b8) 3 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ne) 1 0 5 #[] 6 #[] }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 23 0], term := .ret 23 }, {
      id := 5, params := #[], stmts := #[.binOp (.or64) 8 0 1, .constImm 9 4294967295],
      term := .brCmp (.ugt) 8 9 7 #[] 8 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 22 0], term := .ret 22 }, {
      id := 7, params := #[], stmts := #[.stackAddr 11 (-16), .call (some 12) "fn_7_" #[0, 1, 2, 11]],
      term := .brCmpImm (.eq) 12 0 9 #[] 10 #[] }, {
      id := 8, params := #[], stmts := #[.binOp (.mul64) 17 0 1], term := .brCmpImm (.ne) 2 0 11 #[] 12 #[] }, {
      id := 9, params := #[], stmts := #[.loadStack (.b8) 15 (-16), .store (.b8) 3 0 15, .constImm 16 0],
      term := .ret 16 }, {
      id := 10, params := #[], stmts := #[.loadStack (.b8) 13 (-8), .store (.b8) 3 8 13, .constImm 14 1],
      term := .ret 14 }, {
      id := 11, params := #[], stmts := #[.binOp (.div64) 19 17 2], term := .jmp 13 #[19] }, {
      id := 12, params := #[], stmts := #[.constImm 20 0], term := .jmp 13 #[20] }, {
      id := 13, params := #[18], stmts := #[.store (.b8) 3 0 18, .constImm 21 0], term := .ret 21 }],
      stackAllocBytes := 16, nextVReg := 26 }

def optHelper_6 : Func :=
  {
    name := "Percolator.Matcher.quoteBatchOffersLoop", labelPrefix := "fn_4_", isEntry := false, params := #[0,
    1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16,
      .load (.b8) 8 4 24], term := .jmp 1 #[7] }, {
      id := 1, params := #[15], stmts := #[.cmp (.ult) 17 15 8], term := .brCmp (.uge) 15 8 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 32 0, .constImm 19 0], term := .ret 19 }, {
      id := 3, params := #[], stmts := #[.binImm (.add64) 21 1 32, .binImm (.mul64) 23 15 48,
      .binOp (.add64) 24 21 23, .load (.b1) 25 24 0, .constImm 26 1, .load (.b1) 28 24 1, .load (.b1) 31 24 2,
      .load (.b8) 34 24 8, .load (.b8) 39 24 16, .load (.b8) 41 24 32, .load (.b8) 47 24 40, .constImm 51 1,
      .binImm (.and64) 52 31 1, .constImm 53 0], term := .brCmpImm (.ne) 52 0 9 #[] 10 #[] }, {
      id := 4, params := #[37], stmts := #[.binImm (.lsh64) 104 15 4, .binImm (.add64) 105 104 16,
      .binOp (.add64) 106 0 105, .store (.b8) 106 0 37, .binImm (.add64) 107 104 24, .binOp (.add64) 108 0 107,
      .store (.b8) 108 0 54, .binImm (.add64) 109 15 1], term := .jmp 1 #[109] }, {
      id := 5, params := #[44], stmts := #[.constImm 91 10000, .stackAddr 92 (-16),
      .call (some 93) "fn_6_" #[41, 44, 91, 92]], term := .brCmpImm (.eq) 93 0 40 #[] 41 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 4 40 103, .constImm 90 1], term := .ret 90 }, {
      id := 7, params := #[49, 50], stmts := #[.load (.b8) 77 0 184, .constImm 78 1000000, .stackAddr 79 (-16),
      .call (some 80) "fn_6_" #[54, 77, 78, 79]], term := .brCmpImm (.eq) 80 0 34 #[] 35 #[] }, {
      id := 8, params := #[54], stmts := #[.cmp (.eq) 72 25 51], term := .brCmpImm (.ne) 25 1 28 #[] 29 #[] }, {
      id := 9, params := #[], stmts := #[.storeImm (.b8) 4 40 106, .constImm 57 1], term := .ret 57 }, {
      id := 10, params := #[], stmts := #[.constImm 58 0], term := .brCmpImm (.ne) 25 0 12 #[] 11 #[] }, {
      id := 11, params := #[], stmts := #[], term := .brCmpImm (.ule) 39 0 6 #[] 19 #[] }, {
      id := 12, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 1 14 #[] 11 #[] }, {
      id := 14, params := #[], stmts := #[], term := .brCmpImm (.ne) 25 4 6 #[] 11 #[] }, {
      id := 19, params := #[], stmts := #[], term := .brCmpImm (.ule) 41 0 6 #[] 21 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 65 1000000000000],
      term := .brCmp (.ugt) 41 65 6 #[] 23 #[] }, {
      id := 23, params := #[], stmts := #[.stackAddr 67 (-16), .call (some 68) "fn_5_" #[0, 34, 58, 6, 67]],
      term := .brCmpImm (.eq) 68 0 24 #[] 25 #[] }, {
      id := 24, params := #[], stmts := #[], term := .brCmp (.uge) 39 5 26 #[] 27 #[] }, {
      id := 25, params := #[], stmts := #[.loadStack (.b8) 69 (-8), .store (.b8) 4 40 69, .constImm 70 1],
      term := .ret 70 }, {
      id := 26, params := #[], stmts := #[], term := .jmp 8 #[5] }, {
      id := 27, params := #[], stmts := #[], term := .jmp 8 #[39] }, {
      id := 28, params := #[], stmts := #[], term := .brCmpImm (.ne) 28 0 30 #[] 31 #[] }, {
      id := 29, params := #[], stmts := #[.cmp (.eq) 74 28 53], term := .brCmpImm (.ne) 28 0 32 #[] 33 #[] }, {
      id := 30, params := #[], stmts := #[], term := .jmp 7 #[17, 2] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 7 #[72, 3] }, {
      id := 32, params := #[], stmts := #[], term := .jmp 7 #[74, 3] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 7 #[74, 2] }, {
      id := 34, params := #[], stmts := #[.loadStack (.b8) 83 (-16), .binOp (.add64) 84 50 83],
      term := .brCmp (.ugt) 50 84 36 #[] 37 #[] }, {
      id := 35, params := #[], stmts := #[.loadStack (.b8) 81 (-8), .store (.b8) 4 40 81, .constImm 82 1],
      term := .ret 82 }, {
      id := 36, params := #[], stmts := #[.constImm 86 103079215104, .store (.b8) 4 40 86, .constImm 87 1],
      term := .ret 87 }, {
      id := 37, params := #[], stmts := #[], term := .brCmp (.uge) 47 84 38 #[] 39 #[] }, {
      id := 38, params := #[], stmts := #[], term := .jmp 5 #[84] }, {
      id := 39, params := #[], stmts := #[], term := .jmp 5 #[47] }, {
      id := 40, params := #[], stmts := #[.loadStack (.b8) 96 (-16)],
      term := .brCmpImm (.eq) 49 0 42 #[] 43 #[] }, {
      id := 41, params := #[], stmts := #[.loadStack (.b8) 94 (-8), .store (.b8) 4 40 94, .constImm 95 1],
      term := .ret 95 }, {
      id := 42, params := #[], stmts := #[], term := .brCmp (.uge) 96 41 44 #[] 45 #[] }, {
      id := 43, params := #[], stmts := #[.binOp (.add64) 99 41 96],
      term := .brCmp (.ugt) 41 99 46 #[] 47 #[] }, {
      id := 44, params := #[], stmts := #[], term := .jmp 4 #[26] }, {
      id := 45, params := #[], stmts := #[.binOp (.sub64) 98 41 96], term := .jmp 4 #[98] }, {
      id := 46, params := #[], stmts := #[.constImm 101 103079215104, .store (.b8) 4 40 101, .constImm 102 1],
      term := .ret 102 }, {
      id := 47, params := #[], stmts := #[], term := .jmp 4 #[99] }], stackAllocBytes := 16, nextVReg := 110 }

def optHelper_7 : Func :=
  {
    name := "Percolator.Matcher.handlePropAmmQuote", labelPrefix := "fn_2_", isEntry := false, params := #[0,
    1], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .binImm (.add64) 4 0 8, .call (some 5) "fn_0_" #[4,
      2], .load (.b8) 6 5 0], term := .brCmpImm (.ult) 2 1 1 #[] 3 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 301 12884901888, .store (.b8) 1 8 301, .constImm 302 1],
      term := .ret 302 }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ult) 6 80 1 #[] 5 #[] }, {
      id := 5, params := #[], stmts := #[.load (.b1) 11 0 8], term := .brCmpImm (.ne) 11 255 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 15 1], term := .ret 15 }, {
      id := 7, params := #[], stmts := #[.load (.b1) 18 0 10], term := .brCmpImm (.ne) 18 0 8 #[] 9 #[] }, {
      id := 8, params := #[], stmts := #[.binImm (.add64) 21 5 8, .binOp (.add64) 22 21 6, .load (.b8) 27 0 48,
      .load (.b8) 28 22 0, .cmp (.eq) 29 27 28], term := .brCmp (.ne) 27 28 11 #[] 12 #[] }, {
      id := 9, params := #[], stmts := #[.constImm 299 17179869184, .store (.b8) 1 8 299, .constImm 300 1],
      term := .ret 300 }, {
      id := 10, params := #[26], stmts := #[], term := .jmp 17 #[] }, {
      id := 11, params := #[], stmts := #[], term := .jmp 10 #[29] }, {
      id := 12, params := #[], stmts := #[.load (.b8) 33 0 56, .load (.b8) 35 22 8, .constImm 36 0],
      term := .brCmp (.ne) 33 35 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[], term := .jmp 10 #[36] }, {
      id := 14, params := #[], stmts := #[.load (.b8) 41 0 64, .load (.b8) 43 22 16],
      term := .brCmp (.ne) 41 43 15 #[] 16 #[] }, {
      id := 15, params := #[], stmts := #[], term := .jmp 10 #[36] }, {
      id := 16, params := #[], stmts := #[.load (.b8) 48 0 72, .load (.b8) 50 22 24, .cmp (.eq) 51 48 50],
      term := .jmp 10 #[51] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.eq) 26 0 19 #[] 20 #[] }, {
      id := 19, params := #[], stmts := #[.constImm 53 77309411328, .store (.b8) 1 8 53, .constImm 54 1],
      term := .ret 54 }, {
      id := 20, params := #[], stmts := #[.load (.b8) 56 0 88], term := .brCmpImm (.ne) 56 272 21 #[] 22 #[] },
      {
      id := 21, params := #[], stmts := #[.constImm 59 17179869184, .store (.b8) 1 8 59, .constImm 60 1],
      term := .ret 60 }, {
      id := 22, params := #[], stmts := #[.binImm (.add64) 62 0 96, .load (.b4) 63 0 96],
      term := .brCmpImm (.ne) 63 1413829197 23 #[] 24 #[] }, {
      id := 23, params := #[], stmts := #[.storeImm (.b8) 1 8 100, .constImm 67 1], term := .ret 67 }, {
      id := 24, params := #[], stmts := #[.load (.b1) 70 0 296], term := .brCmpImm (.ne) 70 0 25 #[] 26 #[] }, {
      id := 25, params := #[], stmts := #[.storeImm (.b8) 1 8 200, .constImm 72 1], term := .ret 72 }, {
      id := 26, params := #[], stmts := #[.load (.b1) 74 5 9, .constImm 75 12884901888],
      term := .brCmpImm (.ult) 74 1 27 #[] 28 #[] }, {
      id := 27, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 77 1], term := .ret 77 }, {
      id := 28, params := #[], stmts := #[], term := .brCmpImm (.ugt) 74 8 29 #[] 30 #[] }, {
      id := 29, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 79 1], term := .ret 79 }, {
      id := 30, params := #[], stmts := #[.binImm (.mul64) 82 74 48, .binImm (.add64) 83 82 32],
      term := .brCmp (.ugt) 83 6 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 85 1], term := .ret 85 }, {
      id := 32, params := #[], stmts := #[.load (.b1) 88 0 297], term := .brCmpImm (.ult) 88 1 33 #[] 34 #[] },
      {
      id := 33, params := #[], stmts := #[.storeImm (.b8) 1 8 201, .constImm 90 1], term := .ret 90 }, {
      id := 34, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 35 #[] 36 #[] }, {
      id := 35, params := #[], stmts := #[.storeImm (.b8) 1 8 201, .constImm 92 1], term := .ret 92 }, {
      id := 36, params := #[], stmts := #[.load (.b8) 95 5 32, .load (.b8) 98 0 272],
      term := .brCmpImm (.ugt) 98 10000 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 102 1], term := .ret 102 }, {
      id := 38, params := #[], stmts := #[.load (.b8) 105 0 288], term := .brCmpImm (.ne) 74 1 40 #[] 41 #[] },
      {
      id := 39, params := #[106, 107], stmts := #[.stackAddr 288 (-48), .storeStack (.b8) (-48) 105,
      .storeStack (.b8) (-40) 88, .storeStackImm (.b8) (-32) 0, .storeStack (.b8) (-24) 74,
      .call (some 289) "fn_4_" #[62, 21, 106, 107, 288]], term := .brCmpImm (.eq) 289 0 79 #[] 80 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 109 0], term := .jmp 42 #[109, 109, 109, 109, 109] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 42, params := #[111, 114, 115, 116, 117], stmts := #[],
      term := .brCmp (.uge) 111 74 44 #[] 45 #[] }, {
      id := 43, params := #[118, 119, 120, 121, 122], stmts := #[],
      term := .brCmpImm (.eq) 118 0 65 #[] 66 #[] }, {
      id := 44, params := #[], stmts := #[.constImm 124 0], term := .jmp 43 #[124, 114, 115, 116, 117] }, {
      id := 45, params := #[], stmts := #[.binImm (.add64) 126 5 40, .binImm (.mul64) 128 111 48,
      .binOp (.add64) 129 126 128, .load (.b1) 130 129 0, .constImm 131 1, .load (.b1) 133 129 1,
      .load (.b8) 136 129 16, .load (.b8) 138 129 32, .constImm 150 1000000000000],
      term := .brCmp (.ugt) 138 150 51 #[] 52 #[] }, {
      id := 46, params := #[142], stmts := #[.binOp (.add64) 217 213 142], term := .jmp 42 #[190, 217, 192, 116,
      117] }, {
      id := 47, params := #[146], stmts := #[.binOp (.add64) 216 187 146], term := .jmp 42 #[164, 114, 115, 216,
      166] }, {
      id := 48, params := #[], stmts := #[.binImm (.add64) 190 111 1, .binOp (.mul64) 191 149 138,
      .binOp (.add64) 192 115 191, .constImm 193 4294967295, .binOp (.and64) 194 149 193,
      .binImm (.rsh64) 195 149 32, .binOp (.and64) 196 138 193, .binImm (.rsh64) 197 138 32,
      .binOp (.mul64) 198 194 196, .binOp (.mul64) 199 194 197, .binOp (.mul64) 200 195 196,
      .binOp (.mul64) 201 195 197, .binImm (.rsh64) 202 198 32, .binOp (.and64) 203 199 193,
      .binOp (.add64) 204 202 203, .binOp (.and64) 205 200 193, .binOp (.add64) 206 204 205,
      .binImm (.rsh64) 207 199 32, .binOp (.add64) 208 201 207, .binImm (.rsh64) 209 200 32,
      .binOp (.add64) 210 208 209, .binImm (.rsh64) 211 206 32, .binOp (.add64) 212 210 211,
      .binOp (.add64) 213 114 212], term := .brCmp (.uge) 192 115 63 #[] 64 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.add64) 164 111 1, .binOp (.mul64) 165 149 138,
      .binOp (.add64) 166 117 165, .constImm 167 4294967295, .binOp (.and64) 168 149 167,
      .binImm (.rsh64) 169 149 32, .binOp (.and64) 170 138 167, .binImm (.rsh64) 171 138 32,
      .binOp (.mul64) 172 168 170, .binOp (.mul64) 173 168 171, .binOp (.mul64) 174 169 170,
      .binOp (.mul64) 175 169 171, .binImm (.rsh64) 176 172 32, .binOp (.and64) 177 173 167,
      .binOp (.add64) 178 176 177, .binOp (.and64) 179 174 167, .binOp (.add64) 180 178 179,
      .binImm (.rsh64) 181 173 32, .binOp (.add64) 182 175 181, .binImm (.rsh64) 183 174 32,
      .binOp (.add64) 184 182 183, .binImm (.rsh64) 185 180 32, .binOp (.add64) 186 184 185,
      .binOp (.add64) 187 116 186], term := .brCmp (.uge) 166 117 61 #[] 62 #[] }, {
      id := 50, params := #[149], stmts := #[], term := .brCmpImm (.ne) 130 1 55 #[] 56 #[] }, {
      id := 51, params := #[], stmts := #[.constImm 152 103, .constImm 153 0, .constImm 154 0, .constImm 155 0,
      .constImm 156 1], term := .jmp 43 #[156, 152, 153, 154, 155] }, {
      id := 52, params := #[], stmts := #[], term := .brCmp (.uge) 136 105 53 #[] 54 #[] }, {
      id := 53, params := #[], stmts := #[], term := .jmp 50 #[105] }, {
      id := 54, params := #[], stmts := #[], term := .jmp 50 #[136] }, {
      id := 55, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 48 #[] 49 #[] }, {
      id := 56, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 49 #[] 48 #[] }, {
      id := 61, params := #[], stmts := #[.constImm 189 0], term := .jmp 47 #[189] }, {
      id := 62, params := #[], stmts := #[], term := .jmp 47 #[131] }, {
      id := 63, params := #[], stmts := #[.constImm 215 0], term := .jmp 46 #[215] }, {
      id := 64, params := #[], stmts := #[], term := .jmp 46 #[131] }, {
      id := 65, params := #[], stmts := #[.binOp (.or64) 218 119 120],
      term := .brCmpImm (.ne) 218 0 67 #[] 68 #[] }, {
      id := 66, params := #[], stmts := #[.store (.b8) 1 8 119, .constImm 286 1], term := .ret 286 }, {
      id := 67, params := #[], stmts := #[.binOp (.or64) 221 121 122],
      term := .brCmpImm (.ne) 221 0 69 #[] 70 #[] }, {
      id := 68, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 69, params := #[], stmts := #[.binImm (.rsh64) 224 98 1],
      term := .brCmp (.uge) 119 121 73 #[] 72 #[] }, {
      id := 70, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 71, params := #[], stmts := #[.binOp (.mul64) 257 121 224, .constImm 258 4294967295,
      .binOp (.and64) 259 122 258, .binImm (.rsh64) 261 122 32, .binOp (.and64) 262 224 258,
      .binImm (.rsh64) 263 224 32, .binOp (.mul64) 264 259 262, .binOp (.mul64) 265 259 263,
      .binOp (.mul64) 266 261 262, .binOp (.mul64) 267 261 263, .binImm (.rsh64) 268 264 32,
      .binOp (.and64) 269 265 258, .binOp (.add64) 270 268 269, .binOp (.and64) 271 266 258,
      .binOp (.add64) 272 270 271, .binImm (.rsh64) 273 265 32, .binOp (.add64) 274 267 273,
      .binImm (.rsh64) 275 266 32, .binOp (.add64) 276 274 275, .binImm (.rsh64) 277 272 32,
      .binOp (.add64) 278 276 277, .binOp (.add64) 279 257 278, .binOp (.mul64) 280 122 224,
      .stackAddr 282 (-24), .storeStack (.b8) (-24) 224, .storeStackImm (.b8) (-16) 0,
      .storeStackImm (.b8) (-8) 4096, .call (some 283) "fn_3_" #[119, 120, 279, 280, 282],
      .binOp (.sub64) 284 98 283, .binOp (.sub64) 285 98 224], term := .jmp 39 #[284, 285] }, {
      id := 72, params := #[], stmts := #[.binOp (.sub64) 228 98 224, .binOp (.mul64) 229 119 224,
      .constImm 230 4294967295, .binOp (.and64) 231 120 230, .binImm (.rsh64) 233 120 32,
      .binOp (.and64) 234 224 230, .binImm (.rsh64) 235 224 32, .binOp (.mul64) 236 231 234,
      .binOp (.mul64) 237 231 235, .binOp (.mul64) 238 233 234, .binOp (.mul64) 239 233 235,
      .binImm (.rsh64) 240 236 32, .binOp (.and64) 241 237 230, .binOp (.add64) 242 240 241,
      .binOp (.and64) 243 238 230, .binOp (.add64) 244 242 243, .binImm (.rsh64) 245 237 32,
      .binOp (.add64) 246 239 245, .binImm (.rsh64) 247 238 32, .binOp (.add64) 248 246 247,
      .binImm (.rsh64) 249 244 32, .binOp (.add64) 250 248 249, .binOp (.add64) 251 229 250,
      .binOp (.mul64) 252 120 224, .stackAddr 254 (-24), .storeStack (.b8) (-24) 224,
      .storeStackImm (.b8) (-16) 0, .storeStackImm (.b8) (-8) 4096, .call (some 255) "fn_3_" #[121, 122, 251,
      252, 254], .binOp (.sub64) 256 98 255], term := .jmp 39 #[228, 256] }, {
      id := 73, params := #[], stmts := #[], term := .brCmp (.ne) 119 121 71 #[] 76 #[] }, {
      id := 76, params := #[], stmts := #[], term := .brCmp (.ugt) 120 122 71 #[] 72 #[] }, {
      id := 79, params := #[], stmts := #[.storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0,
      .store (.b8) 0 104 95, .storeImm (.b8) 1 0 0, .constImm 297 0], term := .ret 297 }, {
      id := 80, params := #[], stmts := #[.loadStack (.b8) 290 (-8), .store (.b8) 1 8 290, .constImm 291 1],
      term := .ret 291 }], stackAllocBytes := 48, nextVReg := 303 }

def optHelper_8 : Func :=
  {
    name := "Percolator.Matcher.handleUpdatePropAmm", labelPrefix := "fn_8_", isEntry := false, params := #[0,
    1], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0], term := .brCmpImm (.ult) 2 2 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 5 47244640256, .store (.b8) 1 8 5, .constImm 6 1],
      term := .ret 6 }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 8 0 8, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binImm (.add64) 11 2 (-2), .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 0 8], term := .brCmpImm (.ne) 14 255 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 18 1], term := .ret 18 }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0], term := .brCmpImm (.ne) 19 255 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 21 1], term := .ret 21 }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ult) 13 28 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.constImm 24 12884901888, .store (.b8) 1 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 8, params := #[], stmts := #[.load (.b1) 28 9 1], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.load (.b1) 32 0 10], term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 146 34359738368, .store (.b8) 1 8 146, .constImm 147 1],
      term := .ret 147 }, {
      id := 11, params := #[], stmts := #[.binImm (.add64) 34 12 8, .binOp (.add64) 35 34 13,
      .load (.b8) 40 0 48, .load (.b8) 41 35 0, .cmp (.eq) 42 40 41],
      term := .brCmp (.ne) 40 41 14 #[] 15 #[] }, {
      id := 12, params := #[], stmts := #[.constImm 144 17179869184, .store (.b8) 1 8 144, .constImm 145 1],
      term := .ret 145 }, {
      id := 13, params := #[39], stmts := #[], term := .jmp 20 #[] }, {
      id := 14, params := #[], stmts := #[], term := .jmp 13 #[42] }, {
      id := 15, params := #[], stmts := #[.load (.b8) 46 0 56, .load (.b8) 48 35 8, .constImm 49 0],
      term := .brCmp (.ne) 46 48 16 #[] 17 #[] }, {
      id := 16, params := #[], stmts := #[], term := .jmp 13 #[49] }, {
      id := 17, params := #[], stmts := #[.load (.b8) 54 0 64, .load (.b8) 56 35 16],
      term := .brCmp (.ne) 54 56 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 13 #[49] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 61 0 72, .load (.b8) 63 35 24, .cmp (.eq) 64 61 63],
      term := .jmp 13 #[64] }, {
      id := 20, params := #[], stmts := #[], term := .brCmpImm (.eq) 39 0 22 #[] 23 #[] }, {
      id := 22, params := #[], stmts := #[.constImm 66 77309411328, .store (.b8) 1 8 66, .constImm 67 1],
      term := .ret 67 }, {
      id := 23, params := #[], stmts := #[.load (.b8) 70 0 88], term := .brCmpImm (.ne) 70 272 24 #[] 25 #[] },
      {
      id := 24, params := #[], stmts := #[.constImm 73 17179869184, .store (.b8) 1 8 73, .constImm 74 1],
      term := .ret 74 }, {
      id := 25, params := #[], stmts := #[.load (.b4) 77 0 96],
      term := .brCmpImm (.ne) 77 1413829197 26 #[] 27 #[] }, {
      id := 26, params := #[], stmts := #[.storeImm (.b8) 1 8 100, .constImm 81 1], term := .ret 81 }, {
      id := 27, params := #[], stmts := #[.load (.b8) 87 9 8, .load (.b8) 88 0 240, .cmp (.eq) 89 87 88],
      term := .brCmp (.ne) 87 88 29 #[] 30 #[] }, {
      id := 28, params := #[86], stmts := #[], term := .jmp 35 #[] }, {
      id := 29, params := #[], stmts := #[], term := .jmp 28 #[89] }, {
      id := 30, params := #[], stmts := #[.load (.b8) 93 9 16, .load (.b8) 95 0 248, .constImm 96 0],
      term := .brCmp (.ne) 93 95 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 28 #[96] }, {
      id := 32, params := #[], stmts := #[.load (.b8) 101 9 24, .load (.b8) 103 0 256],
      term := .brCmp (.ne) 101 103 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 28 #[96] }, {
      id := 34, params := #[], stmts := #[.load (.b8) 108 9 32, .load (.b8) 110 0 264, .cmp (.eq) 111 108 110],
      term := .jmp 28 #[111] }, {
      id := 35, params := #[], stmts := #[], term := .brCmpImm (.eq) 86 0 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 111, .constImm 114 1], term := .ret 114 }, {
      id := 38, params := #[], stmts := #[.load (.b1) 116 12 9, .load (.b8) 119 12 12, .load (.b8) 122 12 20,
      .load (.b8) 125 12 28], term := .brCmpImm (.ugt) 119 10000 39 #[] 41 #[] }, {
      id := 39, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 141 1], term := .ret 141 }, {
      id := 41, params := #[], stmts := #[], term := .brCmpImm (.ule) 125 0 39 #[] 43 #[] }, {
      id := 43, params := #[], stmts := #[.store (.b1) 0 296 116, .store (.b8) 0 272 119,
      .store (.b8) 0 280 122, .store (.b8) 0 288 125, .storeImm (.b8) 1 0 0, .constImm 139 0],
      term := .ret 139 }], stackAllocBytes := 0, nextVReg := 148 }

def optHelper_9 : Func :=
  {
    name := "LeanSVM.CPI.zeroWords", labelPrefix := "fn_10_", isEntry := false, params := #[0, 1, 2],
    blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[1, 2] }, {
      id := 1, params := #[4, 5], stmts := #[], term := .brCmpImm (.ne) 5 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.binOp (.add64) 8 0 4, .storeImm (.b8) 8 0 0, .binImm (.add64) 10 4 8,
      .binImm (.add64) 12 5 (-1)], term := .jmp 1 #[10, 12] }, {
      id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }], stackAllocBytes := 0,
      nextVReg := 14 }

def optHelper_10 : Func :=
  {
    name := "Percolator.Matcher.copyAllowedMarketsLoop", labelPrefix := "fn_11_", isEntry := false,
    params := #[0, 1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 11 0], term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 13 7 3, .binOp (.add64) 14 1 13, .load (.b8) 15 14 0],
      term := .brCmpImm (.ule) 15 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 4 8 103, .constImm 19 1], term := .ret 19 }, {
      id := 5, params := #[], stmts := #[.binOp (.add64) 20 0 13, .store (.b8) 20 0 15,
      .binImm (.add64) 22 7 1], term := .jmp 1 #[22] }], stackAllocBytes := 0, nextVReg := 23 }

def optHelper_11 : Func :=
  {
    name := "Percolator.Matcher.handleInitPropAmm", labelPrefix := "fn_9_", isEntry := false, params := #[0, 1],
    blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0], term := .brCmpImm (.ult) 2 2 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 5 47244640256, .store (.b8) 1 8 5, .constImm 6 1],
      term := .ret 6 }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 8 0 8, .call (some 9) "fn_1_" #[8],
      .call (some 10) "fn_1_" #[9], .binImm (.add64) 11 2 (-2), .call (some 12) "fn_0_" #[10, 11],
      .load (.b8) 13 12 0, .load (.b1) 14 0 8], term := .brCmpImm (.ne) 14 255 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 18 1], term := .ret 18 }, {
      id := 4, params := #[], stmts := #[.load (.b1) 19 9 0], term := .brCmpImm (.ne) 19 255 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 21 1], term := .ret 21 }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ult) 13 36 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.constImm 24 12884901888, .store (.b8) 1 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 8, params := #[], stmts := #[.load (.b1) 28 0 9], term := .brCmpImm (.ne) 28 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.load (.b1) 32 9 1], term := .brCmpImm (.ne) 32 0 11 #[] 12 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 163 34359738368, .store (.b8) 1 8 163, .constImm 164 1],
      term := .ret 164 }, {
      id := 11, params := #[], stmts := #[.load (.b1) 35 0 10], term := .brCmpImm (.ne) 35 0 13 #[] 14 #[] }, {
      id := 12, params := #[], stmts := #[.constImm 161 34359738368, .store (.b8) 1 8 161, .constImm 162 1],
      term := .ret 162 }, {
      id := 13, params := #[], stmts := #[.binImm (.add64) 37 12 8, .binOp (.add64) 38 37 13,
      .load (.b8) 43 0 48, .load (.b8) 44 38 0, .cmp (.eq) 45 43 44],
      term := .brCmp (.ne) 43 44 16 #[] 17 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 159 17179869184, .store (.b8) 1 8 159, .constImm 160 1],
      term := .ret 160 }, {
      id := 15, params := #[42], stmts := #[], term := .jmp 22 #[] }, {
      id := 16, params := #[], stmts := #[], term := .jmp 15 #[45] }, {
      id := 17, params := #[], stmts := #[.load (.b8) 49 0 56, .load (.b8) 51 38 8, .constImm 52 0],
      term := .brCmp (.ne) 49 51 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 57 0 64, .load (.b8) 59 38 16],
      term := .brCmp (.ne) 57 59 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 21, params := #[], stmts := #[.load (.b8) 64 0 72, .load (.b8) 66 38 24, .cmp (.eq) 67 64 66],
      term := .jmp 15 #[67] }, {
      id := 22, params := #[], stmts := #[], term := .brCmpImm (.eq) 42 0 24 #[] 25 #[] }, {
      id := 24, params := #[], stmts := #[.constImm 69 77309411328, .store (.b8) 1 8 69, .constImm 70 1],
      term := .ret 70 }, {
      id := 25, params := #[], stmts := #[.load (.b8) 73 0 88], term := .brCmpImm (.ne) 73 272 26 #[] 27 #[] },
      {
      id := 26, params := #[], stmts := #[.constImm 76 17179869184, .store (.b8) 1 8 76, .constImm 77 1],
      term := .ret 77 }, {
      id := 27, params := #[], stmts := #[.binImm (.add64) 79 0 96, .load (.b4) 80 0 96],
      term := .brCmpImm (.ne) 80 0 28 #[] 29 #[] }, {
      id := 28, params := #[], stmts := #[.constImm 83 38654705664, .store (.b8) 1 8 83, .constImm 84 1],
      term := .ret 84 }, {
      id := 29, params := #[], stmts := #[.load (.b1) 86 12 9, .load (.b1) 88 12 10, .load (.b8) 91 12 12,
      .load (.b8) 94 12 20, .load (.b8) 97 12 28], term := .brCmpImm (.ult) 88 1 30 #[] 32 #[] }, {
      id := 30, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 157 1], term := .ret 157 }, {
      id := 32, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 30 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.binImm (.lsh64) 102 88 3, .binImm (.add64) 103 102 28],
      term := .brCmp (.ugt) 103 13 30 #[] 36 #[] }, {
      id := 36, params := #[], stmts := #[], term := .brCmpImm (.ugt) 91 10000 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 108 1], term := .ret 108 }, {
      id := 38, params := #[], stmts := #[.constImm 109 0], term := .brCmpImm (.ule) 97 0 39 #[] 40 #[] }, {
      id := 39, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 111 1], term := .ret 111 }, {
      id := 40, params := #[], stmts := #[.constImm 112 34, .call none "fn_10_" #[79, 109, 112],
      .storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0, .load (.b8) 120 9 8, .store (.b8) 0 240 120,
      .load (.b8) 123 9 16, .store (.b8) 0 248 123, .load (.b8) 127 9 24, .store (.b8) 0 256 127,
      .load (.b8) 131 9 32, .store (.b8) 0 264 131], term := .jmp 42 #[] }, {
      id := 42, params := #[], stmts := #[.store (.b8) 0 272 91, .store (.b8) 0 280 94, .store (.b8) 0 288 97,
      .store (.b1) 0 296 86, .store (.b1) 0 297 88, .binImm (.add64) 146 0 304, .binImm (.add64) 147 12 36,
      .stackAddr 148 (-16), .call (some 149) "fn_11_" #[146, 147, 109, 88, 148]],
      term := .brCmpImm (.eq) 149 0 44 #[] 45 #[] }, {
      id := 44, params := #[], stmts := #[.storeImm (.b8) 1 0 0, .constImm 153 0], term := .ret 153 }, {
      id := 45, params := #[], stmts := #[.loadStack (.b8) 150 (-8), .store (.b8) 1 8 150, .constImm 151 1],
      term := .ret 151 }], stackAllocBytes := 16, nextVReg := 165 }

end Percolator.Matchers.Proofs.CertBytes
