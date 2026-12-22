import LeanSVM.Compiler.IR

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF

def rawEntry : Func :=
  {
    name := "Percolator.Matcher.entrypoint", labelPrefix := "", isEntry := true, params := #[0], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 3 0 0, .constImm 4 8, .binOp (.add64) 5 0 4,
      .call (some 6) "fn_0_" #[5, 3], .load (.b8) 7 6 0, .constImm 8 1, .cmp (.ule) 9 8 7],
      term := .brCmpImm (.eq) 9 0 2 #[] 3 #[] }, {
      id := 1, params := #[1, 2], stmts := #[], term := .brCmpImm (.eq) 1 0 16 #[] 17 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 10 12884901888, .constImm 11 1], term := .jmp 1 #[11, 10] },
      {
      id := 3, params := #[], stmts := #[.binOp (.add64) 12 6 4, .load (.b1) 13 12 0, .constImm 14 0,
      .cmp (.eq) 15 13 14], term := .brCmpImm (.eq) 15 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 16 1, .cmp (.eq) 17 13 16],
      term := .brCmpImm (.eq) 17 0 6 #[] 7 #[] }, {
      id := 5, params := #[], stmts := #[.stackAddr 34 (-16), .call (some 35) "fn_9_" #[0, 34]],
      term := .brCmpImm (.eq) 35 0 14 #[] 15 #[] }, {
      id := 6, params := #[], stmts := #[.constImm 18 2, .cmp (.eq) 19 13 18],
      term := .brCmpImm (.eq) 19 0 8 #[] 9 #[] }, {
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
      id := 17, params := #[], stmts := #[.constImm 41 0, .cmp (.eq) 42 2 41],
      term := .brCmpImm (.eq) 42 0 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[], term := .ret 2 }, {
      id := 19, params := #[], stmts := #[.constImm 43 4294967296], term := .ret 43 }], stackAllocBytes := 16,
      nextVReg := 44 }

def rawHelper_0 : Func :=
  {
    name := "LeanSVM.AccountView.nextCursor", labelPrefix := "fn_1_", isEntry := false, params := #[0],
    blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b1) 1 0 0, .constImm 2 255, .cmp (.eq) 3 1 2],
      term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 4 8, .binOp (.add64) 5 0 4], term := .ret 5 }, {
      id := 2, params := #[], stmts := #[.constImm 6 80, .binOp (.add64) 7 0 6, .load (.b8) 8 7 0,
      .constImm 9 10343, .binOp (.add64) 10 8 9, .constImm 11 18446744073709551608, .binOp (.and64) 12 10 11,
      .binOp (.add64) 13 0 12], term := .ret 13 }], stackAllocBytes := 0, nextVReg := 14 }

def rawHelper_1 : Func :=
  {
    name := "LeanSVM.Input.skipAccounts", labelPrefix := "fn_0_", isEntry := false, params := #[0, 1],
    blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1] }, {
      id := 1, params := #[2, 3], stmts := #[.constImm 4 0, .cmp (.eq) 5 3 4],
      term := .brCmpImm (.eq) 5 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.call (some 6) "fn_1_" #[2], .constImm 7 1, .binOp (.sub64) 8 3 7],
      term := .jmp 1 #[6, 8] }, {
      id := 3, params := #[], stmts := #[], term := .ret 2 }], stackAllocBytes := 0, nextVReg := 9 }

def rawHelper_2 : Func :=
  {
    name := "Percolator.Matcher.searchDiscount", labelPrefix := "fn_3_", isEntry := false, params := #[0, 1, 2,
    3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16],
      term := .jmp 1 #[0, 1, 2, 3, 5, 6, 7] }, {
      id := 1, params := #[8, 9, 10, 11, 12, 13, 14], stmts := #[.constImm 16 0, .cmp (.ult) 17 16 14],
      term := .brCmpImm (.eq) 17 0 3 #[] 4 #[] }, {
      id := 2, params := #[15], stmts := #[.constImm 47 1, .binOp (.rsh64) 48 14 47], term := .jmp 1 #[8, 9, 10,
      11, 12, 15, 48] }, {
      id := 3, params := #[], stmts := #[], term := .ret 13 }, {
      id := 4, params := #[], stmts := #[.binOp (.add64) 18 13 14, .cmp (.ule) 19 18 12],
      term := .brCmpImm (.eq) 19 0 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 6, params := #[], stmts := #[.binOp (.mul64) 20 8 18, .constImm 21 4294967295,
      .binOp (.and64) 22 9 21, .constImm 23 32, .binOp (.rsh64) 24 9 23, .binOp (.and64) 25 18 21,
      .binOp (.rsh64) 26 18 23, .binOp (.mul64) 27 22 25, .binOp (.mul64) 28 22 26, .binOp (.mul64) 29 24 25,
      .binOp (.rsh64) 30 27 23, .binOp (.and64) 31 28 21, .binOp (.and64) 32 29 21, .binOp (.rsh64) 33 28 23,
      .binOp (.rsh64) 34 29 23, .binOp (.mul64) 35 24 26, .binOp (.add64) 36 30 31, .binOp (.add64) 37 36 32,
      .binOp (.add64) 38 35 33, .binOp (.add64) 39 38 34, .binOp (.rsh64) 40 37 23, .binOp (.add64) 41 39 40,
      .binOp (.add64) 42 20 41, .cmp (.ult) 43 42 10], term := .brCmpImm (.eq) 43 0 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.cmp (.eq) 44 42 10], term := .brCmpImm (.eq) 44 0 9 #[] 10 #[] }, {
      id := 8, params := #[], stmts := #[], term := .jmp 2 #[18] }, {
      id := 9, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 10, params := #[], stmts := #[.binOp (.mul64) 45 9 18, .cmp (.ule) 46 45 11],
      term := .brCmpImm (.eq) 46 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 12, params := #[], stmts := #[], term := .jmp 2 #[18] }], stackAllocBytes := 0, nextVReg := 49 }

def rawHelper_3 : Func :=
  {
    name := "Percolator.Matcher.checkMarketAllowedLoop", labelPrefix := "fn_5_", isEntry := false,
    params := #[0, 1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1, 2, 3] }, {
      id := 1, params := #[5, 6, 7, 8], stmts := #[.cmp (.ult) 9 7 8],
      term := .brCmpImm (.eq) 9 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 10 201, .store (.b8) 4 8 10, .constImm 11 1],
      term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.constImm 12 208, .constImm 13 3, .binOp (.lsh64) 14 7 13,
      .binOp (.add64) 15 12 14, .binOp (.add64) 16 5 15, .load (.b8) 17 16 0, .cmp (.eq) 18 17 6],
      term := .brCmpImm (.eq) 18 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 19 1, .binOp (.add64) 20 7 19], term := .jmp 1 #[5, 6, 20,
      8] }, {
      id := 5, params := #[], stmts := #[.constImm 21 0, .store (.b8) 4 0 21, .constImm 22 0],
      term := .ret 22 }], stackAllocBytes := 0, nextVReg := 23 }

def rawHelper_4 : Func :=
  {
    name := "_private.LeanSVM.Math.0.LeanSVM.Math.mulDiv128Slow", labelPrefix := "fn_7_", isEntry := false,
    params := #[0, 1, 2, 3], blocks := #[{
      id := 0, params := #[], stmts := #[.constImm 4 4294967295, .binOp (.and64) 5 0 4, .constImm 6 32,
      .binOp (.rsh64) 56 0 6, .binOp (.and64) 57 1 4, .binOp (.rsh64) 58 1 6, .binOp (.mul64) 59 5 57,
      .binOp (.mul64) 60 5 58, .binOp (.mul64) 61 56 57, .binOp (.mul64) 62 56 58, .binOp (.rsh64) 63 59 6,
      .binOp (.and64) 64 60 4, .binOp (.add64) 65 63 64, .binOp (.and64) 66 61 4, .binOp (.add64) 67 65 66,
      .binOp (.and64) 68 59 4, .binOp (.lsh64) 69 67 6, .binOp (.or64) 70 68 69, .binOp (.rsh64) 74 60 6,
      .binOp (.add64) 75 62 74, .binOp (.rsh64) 76 61 6, .binOp (.add64) 77 75 76, .binOp (.rsh64) 78 67 6,
      .binOp (.add64) 79 77 78, .constImm 80 0, .cmp (.eq) 93 79 80],
      term := .brCmpImm (.eq) 93 0 16 #[] 17 #[] }, {
      id := 1, params := #[7, 8], stmts := #[.binOp (.lsh64) 188 7 6, .binOp (.or64) 189 188 8,
      .store (.b8) 3 0 189, .constImm 190 0], term := .ret 190 }, {
      id := 2, params := #[9, 10], stmts := #[.constImm 186 1, .binOp (.sub64) 187 9 186], term := .jmp 1 #[10,
      187] }, {
      id := 3, params := #[11, 12, 13, 14, 15, 16], stmts := #[.cmp (.ult) 180 16 13],
      term := .brCmpImm (.eq) 180 0 63 #[] 64 #[] }, {
      id := 4, params := #[17, 18, 19, 20, 21, 22, 23], stmts := #[.constImm 177 1, .binOp (.sub64) 178 18 177,
      .binOp (.add64) 179 23 17], term := .jmp 3 #[19, 20, 21, 22, 178, 179] }, {
      id := 5, params := #[24, 25, 26, 27, 28, 29, 30], stmts := #[.binOp (.lsh64) 162 28 6,
      .binOp (.add64) 163 162 29, .binOp (.mul64) 164 30 25, .binOp (.sub64) 165 163 164,
      .constImm 166 4294967296], term := .brCmpImm (.ne) 24 0 53 #[] 54 #[] }, {
      id := 6, params := #[31, 32, 33, 34, 35, 36, 37], stmts := #[.constImm 160 1, .binOp (.sub64) 161 33 160],
      term := .jmp 5 #[32, 31, 34, 35, 36, 37, 161] }, {
      id := 7, params := #[38, 39, 40, 41, 42, 43, 44, 45, 46], stmts := #[.cmp (.ult) 154 46 40],
      term := .brCmpImm (.eq) 154 0 47 #[] 48 #[] }, {
      id := 8, params := #[47, 48, 49, 50, 51, 52, 53, 54, 55], stmts := #[.constImm 151 1,
      .binOp (.sub64) 152 47 151, .binOp (.add64) 153 55 49], term := .jmp 7 #[49, 48, 50, 51, 52, 53, 54, 152,
      153] }, {
      id := 9, params := #[71, 72, 73], stmts := #[.binOp (.lsh64) 135 70 72, .binOp (.rsh64) 136 71 6,
      .binOp (.and64) 137 71 4, .binOp (.rsh64) 138 135 6, .binOp (.and64) 139 135 4, .constImm 140 4294967296],
      term := .brCmpImm (.ne) 136 0 37 #[] 38 #[] }, {
      id := 10, params := #[81, 82], stmts := #[.cmp (.eq) 129 81 80],
      term := .brCmpImm (.eq) 129 0 35 #[] 36 #[] }, {
      id := 11, params := #[83, 84], stmts := #[.constImm 124 9223372036854775808, .cmp (.ult) 125 84 124],
      term := .brCmpImm (.eq) 125 0 33 #[] 34 #[] }, {
      id := 12, params := #[85, 86], stmts := #[.constImm 119 4611686018427387904, .cmp (.ult) 120 86 119],
      term := .brCmpImm (.eq) 120 0 31 #[] 32 #[] }, {
      id := 13, params := #[87, 88], stmts := #[.constImm 114 1152921504606846976, .cmp (.ult) 115 88 114],
      term := .brCmpImm (.eq) 115 0 29 #[] 30 #[] }, {
      id := 14, params := #[89, 90], stmts := #[.constImm 109 72057594037927936, .cmp (.ult) 110 90 109],
      term := .brCmpImm (.eq) 110 0 27 #[] 28 #[] }, {
      id := 15, params := #[91, 92], stmts := #[.constImm 104 281474976710656, .cmp (.ult) 105 92 104],
      term := .brCmpImm (.eq) 105 0 25 #[] 26 #[] }, {
      id := 16, params := #[], stmts := #[.cmp (.ult) 94 79 2], term := .brCmpImm (.eq) 94 0 18 #[] 19 #[] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 22 #[] 23 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 95 103079215104, .store (.b8) 3 8 95, .constImm 96 1],
      term := .ret 96 }, {
      id := 19, params := #[], stmts := #[.constImm 97 4294967296, .cmp (.ult) 98 2 97],
      term := .brCmpImm (.eq) 98 0 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[80, 2] }, {
      id := 21, params := #[], stmts := #[.binOp (.lsh64) 99 2 6], term := .jmp 15 #[6, 99] }, {
      id := 22, params := #[], stmts := #[.binOp (.div64) 101 70 2], term := .jmp 24 #[101] }, {
      id := 23, params := #[], stmts := #[.constImm 102 0], term := .jmp 24 #[102] }, {
      id := 24, params := #[100], stmts := #[.store (.b8) 3 0 100, .constImm 103 0], term := .ret 103 }, {
      id := 25, params := #[], stmts := #[], term := .jmp 14 #[91, 92] }, {
      id := 26, params := #[], stmts := #[.constImm 106 16, .binOp (.add64) 107 91 106,
      .binOp (.lsh64) 108 92 106], term := .jmp 14 #[107, 108] }, {
      id := 27, params := #[], stmts := #[], term := .jmp 13 #[89, 90] }, {
      id := 28, params := #[], stmts := #[.constImm 111 8, .binOp (.add64) 112 89 111,
      .binOp (.lsh64) 113 90 111], term := .jmp 13 #[112, 113] }, {
      id := 29, params := #[], stmts := #[], term := .jmp 12 #[87, 88] }, {
      id := 30, params := #[], stmts := #[.constImm 116 4, .binOp (.add64) 117 87 116,
      .binOp (.lsh64) 118 88 116], term := .jmp 12 #[117, 118] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 11 #[85, 86] }, {
      id := 32, params := #[], stmts := #[.constImm 121 2, .binOp (.add64) 122 85 121,
      .binOp (.lsh64) 123 86 121], term := .jmp 11 #[122, 123] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 10 #[83, 84] }, {
      id := 34, params := #[], stmts := #[.constImm 126 1, .binOp (.add64) 127 83 126,
      .binOp (.lsh64) 128 84 126], term := .jmp 10 #[127, 128] }, {
      id := 35, params := #[], stmts := #[.binOp (.lsh64) 130 79 81, .constImm 131 64,
      .binOp (.sub64) 132 131 81, .binOp (.rsh64) 133 70 132, .binOp (.or64) 134 130 133], term := .jmp 9 #[82,
      81, 134] }, {
      id := 36, params := #[], stmts := #[], term := .jmp 9 #[82, 81, 79] }, {
      id := 37, params := #[], stmts := #[.binOp (.div64) 142 73 136], term := .jmp 39 #[142] }, {
      id := 38, params := #[], stmts := #[.constImm 143 0], term := .jmp 39 #[143] }, {
      id := 39, params := #[141], stmts := #[], term := .brCmpImm (.ne) 136 0 40 #[] 41 #[] }, {
      id := 40, params := #[], stmts := #[.binOp (.mod64) 145 73 136], term := .jmp 42 #[145] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 42 #[73] }, {
      id := 42, params := #[144], stmts := #[.cmp (.ule) 146 140 141],
      term := .brCmpImm (.eq) 146 0 43 #[] 44 #[] }, {
      id := 43, params := #[], stmts := #[.binOp (.lsh64) 147 144 6, .binOp (.add64) 148 147 138,
      .binOp (.mul64) 149 141 137, .cmp (.ult) 150 148 149], term := .brCmpImm (.eq) 150 0 45 #[] 46 #[] }, {
      id := 44, params := #[], stmts := #[], term := .jmp 8 #[141, 71, 136, 140, 137, 139, 73, 138, 144] }, {
      id := 45, params := #[], stmts := #[], term := .jmp 7 #[136, 71, 140, 137, 139, 73, 138, 141, 144] }, {
      id := 46, params := #[], stmts := #[], term := .jmp 8 #[141, 71, 136, 140, 137, 139, 73, 138, 144] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 5 #[38, 39, 41, 42, 43, 44, 45] }, {
      id := 48, params := #[], stmts := #[.cmp (.ule) 155 40 45], term := .brCmpImm (.eq) 155 0 49 #[] 50 #[] },
      {
      id := 49, params := #[], stmts := #[.binOp (.lsh64) 156 46 6, .binOp (.add64) 157 156 44,
      .binOp (.mul64) 158 45 41, .cmp (.ult) 159 157 158], term := .brCmpImm (.eq) 159 0 51 #[] 52 #[] }, {
      id := 50, params := #[], stmts := #[], term := .jmp 6 #[39, 38, 45, 41, 42, 43, 44] }, {
      id := 51, params := #[], stmts := #[], term := .jmp 5 #[38, 39, 41, 42, 43, 44, 45] }, {
      id := 52, params := #[], stmts := #[], term := .jmp 6 #[39, 38, 45, 41, 42, 43, 44] }, {
      id := 53, params := #[], stmts := #[.binOp (.div64) 168 165 24], term := .jmp 55 #[168] }, {
      id := 54, params := #[], stmts := #[.constImm 169 0], term := .jmp 55 #[169] }, {
      id := 55, params := #[167], stmts := #[], term := .brCmpImm (.ne) 24 0 56 #[] 57 #[] }, {
      id := 56, params := #[], stmts := #[.binOp (.mod64) 171 165 24], term := .jmp 58 #[171] }, {
      id := 57, params := #[], stmts := #[], term := .jmp 58 #[165] }, {
      id := 58, params := #[170], stmts := #[.cmp (.ule) 172 166 167],
      term := .brCmpImm (.eq) 172 0 59 #[] 60 #[] }, {
      id := 59, params := #[], stmts := #[.binOp (.lsh64) 173 170 6, .binOp (.add64) 174 173 27,
      .binOp (.mul64) 175 167 26, .cmp (.ult) 176 174 175], term := .brCmpImm (.eq) 176 0 61 #[] 62 #[] }, {
      id := 60, params := #[], stmts := #[], term := .jmp 4 #[24, 167, 26, 27, 166, 30, 170] }, {
      id := 61, params := #[], stmts := #[], term := .jmp 3 #[26, 27, 166, 30, 167, 170] }, {
      id := 62, params := #[], stmts := #[], term := .jmp 4 #[24, 167, 26, 27, 166, 30, 170] }, {
      id := 63, params := #[], stmts := #[], term := .jmp 1 #[14, 15] }, {
      id := 64, params := #[], stmts := #[.cmp (.ule) 181 13 15], term := .brCmpImm (.eq) 181 0 65 #[] 66 #[] },
      {
      id := 65, params := #[], stmts := #[.binOp (.lsh64) 182 16 6, .binOp (.add64) 183 182 12,
      .binOp (.mul64) 184 15 11, .cmp (.ult) 185 183 184], term := .brCmpImm (.eq) 185 0 67 #[] 68 #[] }, {
      id := 66, params := #[], stmts := #[], term := .jmp 2 #[15, 14] }, {
      id := 67, params := #[], stmts := #[], term := .jmp 1 #[14, 15] }, {
      id := 68, params := #[], stmts := #[], term := .jmp 2 #[15, 14] }], stackAllocBytes := 0,
      nextVReg := 191 }

def rawHelper_5 : Func :=
  {
    name := "LeanSVM.Math.mulDiv64", labelPrefix := "fn_6_", isEntry := false, params := #[0, 1, 2, 3],
    blocks := #[{
      id := 0, params := #[], stmts := #[.constImm 4 0, .cmp (.eq) 5 2 4],
      term := .brCmpImm (.eq) 5 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.cmp (.eq) 6 0 4], term := .brCmpImm (.eq) 6 0 3 #[] 4 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 24 103079215104, .store (.b8) 3 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 3, params := #[], stmts := #[.cmp (.eq) 7 1 4], term := .brCmpImm (.eq) 7 0 5 #[] 6 #[] }, {
      id := 4, params := #[], stmts := #[.store (.b8) 3 0 4, .constImm 23 0], term := .ret 23 }, {
      id := 5, params := #[], stmts := #[.binOp (.or64) 8 0 1, .constImm 9 4294967295, .cmp (.ule) 10 8 9],
      term := .brCmpImm (.eq) 10 0 7 #[] 8 #[] }, {
      id := 6, params := #[], stmts := #[.store (.b8) 3 0 4, .constImm 22 0], term := .ret 22 }, {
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

def rawHelper_6 : Func :=
  {
    name := "Percolator.Matcher.quoteBatchOffersLoop", labelPrefix := "fn_4_", isEntry := false, params := #[0,
    1, 2, 3, 4], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16,
      .load (.b8) 8 4 24], term := .jmp 1 #[0, 1, 2, 3, 5, 6, 7, 8] }, {
      id := 1, params := #[9, 10, 11, 12, 13, 14, 15, 16], stmts := #[.cmp (.ult) 17 15 16],
      term := .brCmpImm (.eq) 17 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 18 0, .store (.b8) 4 32 18, .constImm 19 0],
      term := .ret 19 }, {
      id := 3, params := #[], stmts := #[.constImm 20 32, .binOp (.add64) 21 10 20, .constImm 22 48,
      .binOp (.mul64) 23 15 22, .binOp (.add64) 24 21 23, .load (.b1) 25 24 0, .constImm 26 1,
      .binOp (.add64) 27 24 26, .load (.b1) 28 27 0, .constImm 29 2, .binOp (.add64) 30 24 29,
      .load (.b1) 31 30 0, .constImm 32 8, .binOp (.add64) 33 24 32, .load (.b8) 34 33 0, .constImm 35 16,
      .binOp (.add64) 38 24 35, .load (.b8) 39 38 0, .binOp (.add64) 40 24 20, .load (.b8) 41 40 0,
      .constImm 45 40, .binOp (.add64) 46 24 45, .load (.b8) 47 46 0, .constImm 51 1, .binOp (.and64) 52 31 51,
      .constImm 53 0, .cmp (.eq) 55 52 53], term := .brCmpImm (.eq) 55 0 9 #[] 10 #[] }, {
      id := 4, params := #[36, 37], stmts := #[.constImm 103 4, .binOp (.lsh64) 104 15 103,
      .binOp (.add64) 105 35 104, .binOp (.add64) 106 9 105, .store (.b8) 106 0 37, .binOp (.add64) 107 105 32,
      .binOp (.add64) 108 9 107, .store (.b8) 108 0 36, .binOp (.add64) 109 15 26], term := .jmp 1 #[9, 10, 11,
      12, 13, 14, 109, 16] }, {
      id := 5, params := #[42, 43, 44], stmts := #[.constImm 91 10000, .stackAddr 92 (-16),
      .call (some 93) "fn_6_" #[41, 44, 91, 92]], term := .brCmpImm (.eq) 93 0 40 #[] 41 #[] }, {
      id := 6, params := #[], stmts := #[.constImm 89 103, .store (.b8) 4 40 89, .constImm 90 1],
      term := .ret 90 }, {
      id := 7, params := #[48, 49, 50], stmts := #[.constImm 75 184, .binOp (.add64) 76 9 75,
      .load (.b8) 77 76 0, .constImm 78 1000000, .stackAddr 79 (-16), .call (some 80) "fn_6_" #[48, 77, 78,
      79]], term := .brCmpImm (.eq) 80 0 34 #[] 35 #[] }, {
      id := 8, params := #[54], stmts := #[.cmp (.eq) 72 25 51], term := .brCmpImm (.eq) 72 0 28 #[] 29 #[] }, {
      id := 9, params := #[], stmts := #[.constImm 56 106, .store (.b8) 4 40 56, .constImm 57 1],
      term := .ret 57 }, {
      id := 10, params := #[], stmts := #[.constImm 58 0, .cmp (.eq) 59 25 53],
      term := .brCmpImm (.eq) 59 0 12 #[] 13 #[] }, {
      id := 11, params := #[], stmts := #[.cmp (.ult) 63 58 39], term := .brCmpImm (.eq) 63 0 18 #[] 19 #[] }, {
      id := 12, params := #[], stmts := #[.cmp (.eq) 60 25 51], term := .brCmpImm (.eq) 60 0 14 #[] 15 #[] }, {
      id := 13, params := #[], stmts := #[], term := .jmp 11 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 61 4, .cmp (.eq) 62 25 61],
      term := .brCmpImm (.eq) 62 0 16 #[] 17 #[] }, {
      id := 15, params := #[], stmts := #[], term := .jmp 11 #[] }, {
      id := 16, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 17, params := #[], stmts := #[], term := .jmp 11 #[] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 19, params := #[], stmts := #[.cmp (.ult) 64 58 41], term := .brCmpImm (.eq) 64 0 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 65 1000000000000, .cmp (.ule) 66 41 65],
      term := .brCmpImm (.eq) 66 0 22 #[] 23 #[] }, {
      id := 22, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 23, params := #[], stmts := #[.stackAddr 67 (-16), .call (some 68) "fn_5_" #[9, 34, 58, 14, 67]],
      term := .brCmpImm (.eq) 68 0 24 #[] 25 #[] }, {
      id := 24, params := #[], stmts := #[.cmp (.ult) 71 39 13], term := .brCmpImm (.eq) 71 0 26 #[] 27 #[] }, {
      id := 25, params := #[], stmts := #[.loadStack (.b8) 69 (-8), .store (.b8) 4 40 69, .constImm 70 1],
      term := .ret 70 }, {
      id := 26, params := #[], stmts := #[], term := .jmp 8 #[13] }, {
      id := 27, params := #[], stmts := #[], term := .jmp 8 #[39] }, {
      id := 28, params := #[], stmts := #[.cmp (.eq) 73 28 53], term := .brCmpImm (.eq) 73 0 30 #[] 31 #[] }, {
      id := 29, params := #[], stmts := #[.cmp (.eq) 74 28 53], term := .brCmpImm (.eq) 74 0 32 #[] 33 #[] }, {
      id := 30, params := #[], stmts := #[], term := .jmp 7 #[54, 17, 11] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 7 #[54, 72, 12] }, {
      id := 32, params := #[], stmts := #[], term := .jmp 7 #[54, 74, 12] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 7 #[54, 74, 11] }, {
      id := 34, params := #[], stmts := #[.loadStack (.b8) 83 (-16), .binOp (.add64) 84 50 83,
      .cmp (.ule) 85 50 84], term := .brCmpImm (.eq) 85 0 36 #[] 37 #[] }, {
      id := 35, params := #[], stmts := #[.loadStack (.b8) 81 (-8), .store (.b8) 4 40 81, .constImm 82 1],
      term := .ret 82 }, {
      id := 36, params := #[], stmts := #[.constImm 86 103079215104, .store (.b8) 4 40 86, .constImm 87 1],
      term := .ret 87 }, {
      id := 37, params := #[], stmts := #[.cmp (.ult) 88 47 84], term := .brCmpImm (.eq) 88 0 38 #[] 39 #[] }, {
      id := 38, params := #[], stmts := #[], term := .jmp 5 #[48, 49, 84] }, {
      id := 39, params := #[], stmts := #[], term := .jmp 5 #[48, 49, 47] }, {
      id := 40, params := #[], stmts := #[.loadStack (.b8) 96 (-16)],
      term := .brCmpImm (.eq) 43 0 42 #[] 43 #[] }, {
      id := 41, params := #[], stmts := #[.loadStack (.b8) 94 (-8), .store (.b8) 4 40 94, .constImm 95 1],
      term := .ret 95 }, {
      id := 42, params := #[], stmts := #[.cmp (.ult) 97 96 41], term := .brCmpImm (.eq) 97 0 44 #[] 45 #[] }, {
      id := 43, params := #[], stmts := #[.binOp (.add64) 99 41 96, .cmp (.ule) 100 41 99],
      term := .brCmpImm (.eq) 100 0 46 #[] 47 #[] }, {
      id := 44, params := #[], stmts := #[], term := .jmp 4 #[42, 26] }, {
      id := 45, params := #[], stmts := #[.binOp (.sub64) 98 41 96], term := .jmp 4 #[42, 98] }, {
      id := 46, params := #[], stmts := #[.constImm 101 103079215104, .store (.b8) 4 40 101, .constImm 102 1],
      term := .ret 102 }, {
      id := 47, params := #[], stmts := #[], term := .jmp 4 #[42, 99] }], stackAllocBytes := 16,
      nextVReg := 110 }

def rawHelper_7 : Func :=
  {
    name := "Percolator.Matcher.handlePropAmmQuote", labelPrefix := "fn_2_", isEntry := false, params := #[0,
    1], blocks := #[{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .constImm 3 8, .binOp (.add64) 4 0 3,
      .call (some 5) "fn_0_" #[4, 2], .load (.b8) 6 5 0, .constImm 7 1, .cmp (.ule) 8 7 2],
      term := .brCmpImm (.eq) 8 0 2 #[] 3 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 301 12884901888, .store (.b8) 1 8 301, .constImm 302 1],
      term := .ret 302 }, {
      id := 2, params := #[], stmts := #[], term := .jmp 1 #[] }, {
      id := 3, params := #[], stmts := #[.constImm 9 80, .cmp (.ule) 10 9 6],
      term := .brCmpImm (.eq) 10 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[], term := .jmp 1 #[] }, {
      id := 5, params := #[], stmts := #[.load (.b1) 11 4 0, .constImm 12 255, .cmp (.eq) 13 11 12],
      term := .brCmpImm (.eq) 13 0 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[.constImm 14 109, .store (.b8) 1 8 14, .constImm 15 1],
      term := .ret 15 }, {
      id := 7, params := #[], stmts := #[.constImm 16 2, .binOp (.add64) 17 4 16, .load (.b1) 18 17 0,
      .constImm 19 0, .cmp (.eq) 20 18 19], term := .brCmpImm (.eq) 20 0 8 #[] 9 #[] }, {
      id := 8, params := #[], stmts := #[.binOp (.add64) 21 5 3, .binOp (.add64) 22 21 6, .constImm 23 40,
      .binOp (.add64) 24 4 23, .load (.b8) 27 24 0, .load (.b8) 28 22 0, .cmp (.eq) 29 27 28],
      term := .brCmpImm (.eq) 29 0 11 #[] 12 #[] }, {
      id := 9, params := #[], stmts := #[.constImm 299 17179869184, .store (.b8) 1 8 299, .constImm 300 1],
      term := .ret 300 }, {
      id := 10, params := #[25, 26], stmts := #[], term := .jmp 17 #[] }, {
      id := 11, params := #[], stmts := #[.constImm 30 0], term := .jmp 10 #[30, 29] }, {
      id := 12, params := #[], stmts := #[.constImm 31 8, .binOp (.add64) 32 24 31, .load (.b8) 33 32 0,
      .binOp (.add64) 34 22 31, .load (.b8) 35 34 0, .constImm 36 0, .cmp (.eq) 37 33 35],
      term := .brCmpImm (.eq) 37 0 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[.constImm 38 0], term := .jmp 10 #[38, 36] }, {
      id := 14, params := #[], stmts := #[.constImm 39 16, .binOp (.add64) 40 24 39, .load (.b8) 41 40 0,
      .binOp (.add64) 42 22 39, .load (.b8) 43 42 0, .cmp (.eq) 44 41 43],
      term := .brCmpImm (.eq) 44 0 15 #[] 16 #[] }, {
      id := 15, params := #[], stmts := #[.constImm 45 0], term := .jmp 10 #[45, 36] }, {
      id := 16, params := #[], stmts := #[.constImm 46 24, .binOp (.add64) 47 24 46, .load (.b8) 48 47 0,
      .binOp (.add64) 49 22 46, .load (.b8) 50 49 0, .cmp (.eq) 51 48 50, .constImm 52 0], term := .jmp 10 #[52,
      51] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.eq) 26 0 19 #[] 20 #[] }, {
      id := 18, params := #[], stmts := #[.store (.b8) 1 8 26, .constImm 298 1], term := .ret 298 }, {
      id := 19, params := #[], stmts := #[.constImm 53 77309411328, .store (.b8) 1 8 53, .constImm 54 1],
      term := .ret 54 }, {
      id := 20, params := #[], stmts := #[.binOp (.add64) 55 4 9, .load (.b8) 56 55 0, .constImm 57 272,
      .cmp (.eq) 58 56 57], term := .brCmpImm (.eq) 58 0 21 #[] 22 #[] }, {
      id := 21, params := #[], stmts := #[.constImm 59 17179869184, .store (.b8) 1 8 59, .constImm 60 1],
      term := .ret 60 }, {
      id := 22, params := #[], stmts := #[.constImm 61 88, .binOp (.add64) 62 4 61, .load (.b4) 63 62 0,
      .constImm 64 1413829197, .cmp (.eq) 65 63 64], term := .brCmpImm (.eq) 65 0 23 #[] 24 #[] }, {
      id := 23, params := #[], stmts := #[.constImm 66 100, .store (.b8) 1 8 66, .constImm 67 1],
      term := .ret 67 }, {
      id := 24, params := #[], stmts := #[.constImm 68 200, .binOp (.add64) 69 62 68, .load (.b1) 70 69 0,
      .cmp (.eq) 71 70 19], term := .brCmpImm (.eq) 71 0 25 #[] 26 #[] }, {
      id := 25, params := #[], stmts := #[.store (.b8) 1 8 68, .constImm 72 1], term := .ret 72 }, {
      id := 26, params := #[], stmts := #[.binOp (.add64) 73 21 7, .load (.b1) 74 73 0,
      .constImm 75 12884901888, .cmp (.ule) 76 7 74], term := .brCmpImm (.eq) 76 0 27 #[] 28 #[] }, {
      id := 27, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 77 1], term := .ret 77 }, {
      id := 28, params := #[], stmts := #[.cmp (.ule) 78 74 3], term := .brCmpImm (.eq) 78 0 29 #[] 30 #[] }, {
      id := 29, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 79 1], term := .ret 79 }, {
      id := 30, params := #[], stmts := #[.constImm 80 32, .constImm 81 48, .binOp (.mul64) 82 74 81,
      .binOp (.add64) 83 80 82, .cmp (.ule) 84 83 6], term := .brCmpImm (.eq) 84 0 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[.store (.b8) 1 8 75, .constImm 85 1], term := .ret 85 }, {
      id := 32, params := #[], stmts := #[.constImm 86 201, .binOp (.add64) 87 62 86, .load (.b1) 88 87 0,
      .cmp (.ule) 89 7 88], term := .brCmpImm (.eq) 89 0 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[.store (.b8) 1 8 86, .constImm 90 1], term := .ret 90 }, {
      id := 34, params := #[], stmts := #[.cmp (.ule) 91 88 3], term := .brCmpImm (.eq) 91 0 35 #[] 36 #[] }, {
      id := 35, params := #[], stmts := #[.store (.b8) 1 8 86, .constImm 92 1], term := .ret 92 }, {
      id := 36, params := #[], stmts := #[.constImm 93 24, .binOp (.add64) 94 21 93, .load (.b8) 95 94 0,
      .constImm 96 176, .binOp (.add64) 97 62 96, .load (.b8) 98 97 0, .constImm 99 10000,
      .cmp (.ule) 100 98 99], term := .brCmpImm (.eq) 100 0 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.constImm 101 103, .store (.b8) 1 8 101, .constImm 102 1],
      term := .ret 102 }, {
      id := 38, params := #[], stmts := #[.constImm 103 192, .binOp (.add64) 104 62 103, .load (.b8) 105 104 0,
      .cmp (.eq) 108 74 7], term := .brCmpImm (.eq) 108 0 40 #[] 41 #[] }, {
      id := 39, params := #[106, 107], stmts := #[.constImm 287 0, .stackAddr 288 (-48),
      .storeStack (.b8) (-48) 105, .storeStack (.b8) (-40) 88, .storeStack (.b8) (-32) 287,
      .storeStack (.b8) (-24) 74, .call (some 289) "fn_4_" #[62, 21, 106, 107, 288]],
      term := .brCmpImm (.eq) 289 0 79 #[] 80 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 109 0], term := .jmp 42 #[21, 109, 74, 105, 109, 109, 109,
      109] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 42, params := #[110, 111, 112, 113, 114, 115, 116, 117], stmts := #[.cmp (.ult) 123 111 112],
      term := .brCmpImm (.eq) 123 0 44 #[] 45 #[] }, {
      id := 43, params := #[118, 119, 120, 121, 122], stmts := #[],
      term := .brCmpImm (.eq) 118 0 65 #[] 66 #[] }, {
      id := 44, params := #[], stmts := #[.constImm 124 0], term := .jmp 43 #[124, 114, 115, 116, 117] }, {
      id := 45, params := #[], stmts := #[.constImm 125 32, .binOp (.add64) 126 110 125, .constImm 127 48,
      .binOp (.mul64) 128 111 127, .binOp (.add64) 129 126 128, .load (.b1) 130 129 0, .constImm 131 1,
      .binOp (.add64) 132 129 131, .load (.b1) 133 132 0, .constImm 134 16, .binOp (.add64) 135 129 134,
      .load (.b8) 136 135 0, .binOp (.add64) 137 129 125, .load (.b8) 138 137 0, .constImm 150 1000000000000,
      .cmp (.ule) 151 138 150], term := .brCmpImm (.eq) 151 0 51 #[] 52 #[] }, {
      id := 46, params := #[139, 140, 141, 142], stmts := #[.binOp (.add64) 217 141 142], term := .jmp 42 #[110,
      140, 112, 113, 217, 139, 116, 117] }, {
      id := 47, params := #[143, 144, 145, 146], stmts := #[.binOp (.add64) 216 144 146], term := .jmp 42 #[110,
      145, 112, 113, 114, 115, 216, 143] }, {
      id := 48, params := #[147], stmts := #[.binOp (.add64) 190 111 131, .binOp (.mul64) 191 147 138,
      .binOp (.add64) 192 115 191, .constImm 193 4294967295, .binOp (.and64) 194 147 193,
      .binOp (.rsh64) 195 147 125, .binOp (.and64) 196 138 193, .binOp (.rsh64) 197 138 125,
      .binOp (.mul64) 198 194 196, .binOp (.mul64) 199 194 197, .binOp (.mul64) 200 195 196,
      .binOp (.mul64) 201 195 197, .binOp (.rsh64) 202 198 125, .binOp (.and64) 203 199 193,
      .binOp (.add64) 204 202 203, .binOp (.and64) 205 200 193, .binOp (.add64) 206 204 205,
      .binOp (.rsh64) 207 199 125, .binOp (.add64) 208 201 207, .binOp (.rsh64) 209 200 125,
      .binOp (.add64) 210 208 209, .binOp (.rsh64) 211 206 125, .binOp (.add64) 212 210 211,
      .binOp (.add64) 213 114 212, .cmp (.ult) 214 192 115], term := .brCmpImm (.eq) 214 0 63 #[] 64 #[] }, {
      id := 49, params := #[148], stmts := #[.binOp (.add64) 164 111 131, .binOp (.mul64) 165 148 138,
      .binOp (.add64) 166 117 165, .constImm 167 4294967295, .binOp (.and64) 168 148 167,
      .binOp (.rsh64) 169 148 125, .binOp (.and64) 170 138 167, .binOp (.rsh64) 171 138 125,
      .binOp (.mul64) 172 168 170, .binOp (.mul64) 173 168 171, .binOp (.mul64) 174 169 170,
      .binOp (.mul64) 175 169 171, .binOp (.rsh64) 176 172 125, .binOp (.and64) 177 173 167,
      .binOp (.add64) 178 176 177, .binOp (.and64) 179 174 167, .binOp (.add64) 180 178 179,
      .binOp (.rsh64) 181 173 125, .binOp (.add64) 182 175 181, .binOp (.rsh64) 183 174 125,
      .binOp (.add64) 184 182 183, .binOp (.rsh64) 185 180 125, .binOp (.add64) 186 184 185,
      .binOp (.add64) 187 116 186, .cmp (.ult) 188 166 117], term := .brCmpImm (.eq) 188 0 61 #[] 62 #[] }, {
      id := 50, params := #[149], stmts := #[.constImm 158 1, .cmp (.eq) 159 130 158],
      term := .brCmpImm (.eq) 159 0 55 #[] 56 #[] }, {
      id := 51, params := #[], stmts := #[.constImm 152 103, .constImm 153 0, .constImm 154 0, .constImm 155 0,
      .constImm 156 1], term := .jmp 43 #[156, 152, 153, 154, 155] }, {
      id := 52, params := #[], stmts := #[.cmp (.ult) 157 136 113],
      term := .brCmpImm (.eq) 157 0 53 #[] 54 #[] }, {
      id := 53, params := #[], stmts := #[], term := .jmp 50 #[113] }, {
      id := 54, params := #[], stmts := #[], term := .jmp 50 #[136] }, {
      id := 55, params := #[], stmts := #[.constImm 160 0, .cmp (.eq) 161 133 160],
      term := .brCmpImm (.eq) 161 0 57 #[] 58 #[] }, {
      id := 56, params := #[], stmts := #[.constImm 162 0, .cmp (.eq) 163 133 162],
      term := .brCmpImm (.eq) 163 0 59 #[] 60 #[] }, {
      id := 57, params := #[], stmts := #[], term := .jmp 48 #[149] }, {
      id := 58, params := #[], stmts := #[], term := .jmp 49 #[149] }, {
      id := 59, params := #[], stmts := #[], term := .jmp 49 #[149] }, {
      id := 60, params := #[], stmts := #[], term := .jmp 48 #[149] }, {
      id := 61, params := #[], stmts := #[.constImm 189 0], term := .jmp 47 #[166, 187, 164, 189] }, {
      id := 62, params := #[], stmts := #[], term := .jmp 47 #[166, 187, 164, 131] }, {
      id := 63, params := #[], stmts := #[.constImm 215 0], term := .jmp 46 #[192, 190, 213, 215] }, {
      id := 64, params := #[], stmts := #[], term := .jmp 46 #[192, 190, 213, 131] }, {
      id := 65, params := #[], stmts := #[.binOp (.or64) 218 119 120, .constImm 219 0, .cmp (.eq) 220 218 219],
      term := .brCmpImm (.eq) 220 0 67 #[] 68 #[] }, {
      id := 66, params := #[], stmts := #[.store (.b8) 1 8 119, .constImm 286 1], term := .ret 286 }, {
      id := 67, params := #[], stmts := #[.binOp (.or64) 221 121 122, .cmp (.eq) 222 221 219],
      term := .brCmpImm (.eq) 222 0 69 #[] 70 #[] }, {
      id := 68, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 69, params := #[], stmts := #[.constImm 223 1, .binOp (.rsh64) 224 98 223, .cmp (.ult) 225 119 121],
      term := .brCmpImm (.eq) 225 0 73 #[] 74 #[] }, {
      id := 70, params := #[], stmts := #[], term := .jmp 39 #[98, 98] }, {
      id := 71, params := #[], stmts := #[.binOp (.mul64) 257 121 224, .constImm 258 4294967295,
      .binOp (.and64) 259 122 258, .constImm 260 32, .binOp (.rsh64) 261 122 260, .binOp (.and64) 262 224 258,
      .binOp (.rsh64) 263 224 260, .binOp (.mul64) 264 259 262, .binOp (.mul64) 265 259 263,
      .binOp (.mul64) 266 261 262, .binOp (.mul64) 267 261 263, .binOp (.rsh64) 268 264 260,
      .binOp (.and64) 269 265 258, .binOp (.add64) 270 268 269, .binOp (.and64) 271 266 258,
      .binOp (.add64) 272 270 271, .binOp (.rsh64) 273 265 260, .binOp (.add64) 274 267 273,
      .binOp (.rsh64) 275 266 260, .binOp (.add64) 276 274 275, .binOp (.rsh64) 277 272 260,
      .binOp (.add64) 278 276 277, .binOp (.add64) 279 257 278, .binOp (.mul64) 280 122 224, .constImm 281 4096,
      .stackAddr 282 (-24), .storeStack (.b8) (-24) 224, .storeStack (.b8) (-16) 219,
      .storeStack (.b8) (-8) 281, .call (some 283) "fn_3_" #[119, 120, 279, 280, 282],
      .binOp (.sub64) 284 98 283, .binOp (.sub64) 285 98 224], term := .jmp 39 #[284, 285] }, {
      id := 72, params := #[], stmts := #[.binOp (.sub64) 228 98 224, .binOp (.mul64) 229 119 224,
      .constImm 230 4294967295, .binOp (.and64) 231 120 230, .constImm 232 32, .binOp (.rsh64) 233 120 232,
      .binOp (.and64) 234 224 230, .binOp (.rsh64) 235 224 232, .binOp (.mul64) 236 231 234,
      .binOp (.mul64) 237 231 235, .binOp (.mul64) 238 233 234, .binOp (.mul64) 239 233 235,
      .binOp (.rsh64) 240 236 232, .binOp (.and64) 241 237 230, .binOp (.add64) 242 240 241,
      .binOp (.and64) 243 238 230, .binOp (.add64) 244 242 243, .binOp (.rsh64) 245 237 232,
      .binOp (.add64) 246 239 245, .binOp (.rsh64) 247 238 232, .binOp (.add64) 248 246 247,
      .binOp (.rsh64) 249 244 232, .binOp (.add64) 250 248 249, .binOp (.add64) 251 229 250,
      .binOp (.mul64) 252 120 224, .constImm 253 4096, .stackAddr 254 (-24), .storeStack (.b8) (-24) 224,
      .storeStack (.b8) (-16) 219, .storeStack (.b8) (-8) 253, .call (some 255) "fn_3_" #[121, 122, 251, 252,
      254], .binOp (.sub64) 256 98 255], term := .jmp 39 #[228, 256] }, {
      id := 73, params := #[], stmts := #[.cmp (.eq) 226 119 121],
      term := .brCmpImm (.eq) 226 0 75 #[] 76 #[] }, {
      id := 74, params := #[], stmts := #[], term := .jmp 72 #[] }, {
      id := 75, params := #[], stmts := #[], term := .jmp 71 #[] }, {
      id := 76, params := #[], stmts := #[.cmp (.ule) 227 120 122],
      term := .brCmpImm (.eq) 227 0 77 #[] 78 #[] }, {
      id := 77, params := #[], stmts := #[], term := .jmp 71 #[] }, {
      id := 78, params := #[], stmts := #[], term := .jmp 72 #[] }, {
      id := 79, params := #[], stmts := #[.store (.b4) 62 0 64, .constImm 292 4, .constImm 293 0,
      .binOp (.add64) 294 62 292, .store (.b4) 294 0 293, .binOp (.add64) 295 62 3, .store (.b8) 295 0 95,
      .constImm 296 0, .store (.b8) 1 0 296, .constImm 297 0], term := .ret 297 }, {
      id := 80, params := #[], stmts := #[.loadStack (.b8) 290 (-8), .store (.b8) 1 8 290, .constImm 291 1],
      term := .ret 291 }], stackAllocBytes := 48, nextVReg := 303 }

def rawHelper_8 : Func :=
  {
    name := "Percolator.Matcher.handleUpdatePropAmm", labelPrefix := "fn_8_", isEntry := false, params := #[0,
    1], blocks := #[{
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
      id := 6, params := #[], stmts := #[.constImm 22 28, .cmp (.ule) 23 22 13],
      term := .brCmpImm (.eq) 23 0 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.constImm 24 12884901888, .store (.b8) 1 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 8, params := #[], stmts := #[.constImm 26 1, .binOp (.add64) 27 9 26, .load (.b1) 28 27 0,
      .constImm 29 0, .cmp (.eq) 30 28 29], term := .brCmpImm (.eq) 30 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.binOp (.add64) 31 8 3, .load (.b1) 32 31 0, .cmp (.eq) 33 32 29],
      term := .brCmpImm (.eq) 33 0 11 #[] 12 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 146 34359738368, .store (.b8) 1 8 146, .constImm 147 1],
      term := .ret 147 }, {
      id := 11, params := #[], stmts := #[.binOp (.add64) 34 12 7, .binOp (.add64) 35 34 13, .constImm 36 40,
      .binOp (.add64) 37 8 36, .load (.b8) 40 37 0, .load (.b8) 41 35 0, .cmp (.eq) 42 40 41],
      term := .brCmpImm (.eq) 42 0 14 #[] 15 #[] }, {
      id := 12, params := #[], stmts := #[.constImm 144 17179869184, .store (.b8) 1 8 144, .constImm 145 1],
      term := .ret 145 }, {
      id := 13, params := #[38, 39], stmts := #[], term := .jmp 20 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 43 0], term := .jmp 13 #[43, 42] }, {
      id := 15, params := #[], stmts := #[.constImm 44 8, .binOp (.add64) 45 37 44, .load (.b8) 46 45 0,
      .binOp (.add64) 47 35 44, .load (.b8) 48 47 0, .constImm 49 0, .cmp (.eq) 50 46 48],
      term := .brCmpImm (.eq) 50 0 16 #[] 17 #[] }, {
      id := 16, params := #[], stmts := #[.constImm 51 0], term := .jmp 13 #[51, 49] }, {
      id := 17, params := #[], stmts := #[.constImm 52 16, .binOp (.add64) 53 37 52, .load (.b8) 54 53 0,
      .binOp (.add64) 55 35 52, .load (.b8) 56 55 0, .cmp (.eq) 57 54 56],
      term := .brCmpImm (.eq) 57 0 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[.constImm 58 0], term := .jmp 13 #[58, 49] }, {
      id := 19, params := #[], stmts := #[.constImm 59 24, .binOp (.add64) 60 37 59, .load (.b8) 61 60 0,
      .binOp (.add64) 62 35 59, .load (.b8) 63 62 0, .cmp (.eq) 64 61 63, .constImm 65 0], term := .jmp 13 #[65,
      64] }, {
      id := 20, params := #[], stmts := #[], term := .brCmpImm (.eq) 39 0 22 #[] 23 #[] }, {
      id := 21, params := #[], stmts := #[.store (.b8) 1 8 39, .constImm 143 1], term := .ret 143 }, {
      id := 22, params := #[], stmts := #[.constImm 66 77309411328, .store (.b8) 1 8 66, .constImm 67 1],
      term := .ret 67 }, {
      id := 23, params := #[], stmts := #[.constImm 68 80, .binOp (.add64) 69 8 68, .load (.b8) 70 69 0,
      .constImm 71 272, .cmp (.eq) 72 70 71], term := .brCmpImm (.eq) 72 0 24 #[] 25 #[] }, {
      id := 24, params := #[], stmts := #[.constImm 73 17179869184, .store (.b8) 1 8 73, .constImm 74 1],
      term := .ret 74 }, {
      id := 25, params := #[], stmts := #[.constImm 75 88, .binOp (.add64) 76 8 75, .load (.b4) 77 76 0,
      .constImm 78 1413829197, .cmp (.eq) 79 77 78], term := .brCmpImm (.eq) 79 0 26 #[] 27 #[] }, {
      id := 26, params := #[], stmts := #[.constImm 80 100, .store (.b8) 1 8 80, .constImm 81 1],
      term := .ret 81 }, {
      id := 27, params := #[], stmts := #[.binOp (.add64) 82 9 7, .constImm 83 144, .binOp (.add64) 84 76 83,
      .load (.b8) 87 82 0, .load (.b8) 88 84 0, .cmp (.eq) 89 87 88],
      term := .brCmpImm (.eq) 89 0 29 #[] 30 #[] }, {
      id := 28, params := #[85, 86], stmts := #[], term := .jmp 35 #[] }, {
      id := 29, params := #[], stmts := #[.constImm 90 0], term := .jmp 28 #[90, 89] }, {
      id := 30, params := #[], stmts := #[.constImm 91 8, .binOp (.add64) 92 82 91, .load (.b8) 93 92 0,
      .binOp (.add64) 94 84 91, .load (.b8) 95 94 0, .constImm 96 0, .cmp (.eq) 97 93 95],
      term := .brCmpImm (.eq) 97 0 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[.constImm 98 0], term := .jmp 28 #[98, 96] }, {
      id := 32, params := #[], stmts := #[.constImm 99 16, .binOp (.add64) 100 82 99, .load (.b8) 101 100 0,
      .binOp (.add64) 102 84 99, .load (.b8) 103 102 0, .cmp (.eq) 104 101 103],
      term := .brCmpImm (.eq) 104 0 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[.constImm 105 0], term := .jmp 28 #[105, 96] }, {
      id := 34, params := #[], stmts := #[.constImm 106 24, .binOp (.add64) 107 82 106, .load (.b8) 108 107 0,
      .binOp (.add64) 109 84 106, .load (.b8) 110 109 0, .cmp (.eq) 111 108 110, .constImm 112 0],
      term := .jmp 28 #[112, 111] }, {
      id := 35, params := #[], stmts := #[], term := .brCmpImm (.eq) 86 0 37 #[] 38 #[] }, {
      id := 36, params := #[], stmts := #[.store (.b8) 1 8 86, .constImm 142 1], term := .ret 142 }, {
      id := 37, params := #[], stmts := #[.constImm 113 111, .store (.b8) 1 8 113, .constImm 114 1],
      term := .ret 114 }, {
      id := 38, params := #[], stmts := #[.binOp (.add64) 115 34 26, .load (.b1) 116 115 0, .constImm 117 4,
      .binOp (.add64) 118 34 117, .load (.b8) 119 118 0, .constImm 120 12, .binOp (.add64) 121 34 120,
      .load (.b8) 122 121 0, .constImm 123 20, .binOp (.add64) 124 34 123, .load (.b8) 125 124 0,
      .constImm 126 10000, .cmp (.ule) 127 119 126], term := .brCmpImm (.eq) 127 0 40 #[] 41 #[] }, {
      id := 39, params := #[], stmts := #[.constImm 140 103, .store (.b8) 1 8 140, .constImm 141 1],
      term := .ret 141 }, {
      id := 40, params := #[], stmts := #[], term := .jmp 39 #[] }, {
      id := 41, params := #[], stmts := #[.constImm 128 0, .cmp (.ult) 129 128 125],
      term := .brCmpImm (.eq) 129 0 42 #[] 43 #[] }, {
      id := 42, params := #[], stmts := #[], term := .jmp 39 #[] }, {
      id := 43, params := #[], stmts := #[.constImm 130 200, .binOp (.add64) 131 76 130, .store (.b1) 131 0 116,
      .constImm 132 176, .binOp (.add64) 133 76 132, .store (.b8) 133 0 119, .constImm 134 184,
      .binOp (.add64) 135 76 134, .store (.b8) 135 0 122, .constImm 136 192, .binOp (.add64) 137 76 136,
      .store (.b8) 137 0 125, .constImm 138 0, .store (.b8) 1 0 138, .constImm 139 0], term := .ret 139 }],
      stackAllocBytes := 0, nextVReg := 148 }

end Percolator.Matchers.Proofs.CertBytes
