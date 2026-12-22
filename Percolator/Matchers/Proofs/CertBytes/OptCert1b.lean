import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_4B : List EncOptStep :=
  [
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68], [{
      id := 0, params := #[], stmts := #[.constImm 4 4294967295, .binOp (.and64) 5 0 4, .constImm 6 32,
      .binImm (.rsh64) 56 0 32, .binOp (.and64) 57 1 4, .binImm (.rsh64) 58 1 32, .binOp (.mul64) 59 5 57,
      .binOp (.mul64) 60 5 58, .binOp (.mul64) 61 56 57, .binOp (.mul64) 62 56 58, .binImm (.rsh64) 63 59 32,
      .binOp (.and64) 64 60 4, .binOp (.add64) 65 63 64, .binOp (.and64) 66 61 4, .binOp (.add64) 67 65 66,
      .binOp (.and64) 68 59 4, .binImm (.lsh64) 69 67 32, .binOp (.or64) 70 68 69, .binImm (.rsh64) 74 60 32,
      .binOp (.add64) 75 62 74, .binImm (.rsh64) 76 61 32, .binOp (.add64) 77 75 76, .binImm (.rsh64) 78 67 32,
      .binOp (.add64) 79 77 78, .constImm 80 0], term := .brCmpImm (.ne) 79 0 16 #[] 17 #[] }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 187 15 (-1)], term := .jmp 1 #[14, 187] }, {
      id := 3, params := #[11, 12, 13, 14, 15, 16], stmts := #[], term := .brCmp (.uge) 16 13 63 #[] 64 #[] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 178 167 (-1), .binOp (.add64) 179 170 24],
      term := .jmp 3 #[26, 27, 166, 30, 178, 179] }, {
      id := 6, params := #[], stmts := #[.binImm (.add64) 161 45 (-1)], term := .jmp 5 #[38, 39, 41, 42, 43, 44,
      161] }, {
      id := 7, params := #[38, 39, 40, 41, 42, 43, 44, 45, 46], stmts := #[],
      term := .brCmp (.uge) 46 40 47 #[] 48 #[] }, {
      id := 8, params := #[], stmts := #[.binImm (.add64) 152 141 (-1), .binOp (.add64) 153 144 136],
      term := .jmp 7 #[136, 82, 140, 137, 139, 73, 138, 152, 153] }, {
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
      id := 19, params := #[], stmts := #[.constImm 97 4294967296], term := .brCmp (.uge) 2 97 20 #[] 21 #[] },
      {
      id := 26, params := #[], stmts := #[.binImm (.add64) 107 91 16, .binImm (.lsh64) 108 92 16],
      term := .jmp 14 #[107, 108] }, {
      id := 28, params := #[], stmts := #[.binImm (.add64) 112 89 8, .binImm (.lsh64) 113 90 8],
      term := .jmp 13 #[112, 113] }, {
      id := 30, params := #[], stmts := #[.binImm (.add64) 117 87 4, .binImm (.lsh64) 118 88 4],
      term := .jmp 12 #[117, 118] }, {
      id := 32, params := #[], stmts := #[.binImm (.add64) 122 85 2, .binImm (.lsh64) 123 86 2],
      term := .jmp 11 #[122, 123] }, {
      id := 34, params := #[], stmts := #[.binImm (.add64) 127 83 1, .binImm (.lsh64) 128 84 1],
      term := .jmp 10 #[127, 128] }, {
      id := 35, params := #[], stmts := #[.binOp (.lsh64) 130 79 81, .constImm 131 64,
      .binOp (.sub64) 132 131 81, .binOp (.rsh64) 133 70 132, .binOp (.or64) 134 130 133],
      term := .jmp 9 #[134] }, {
      id := 36, params := #[], stmts := #[], term := .jmp 9 #[79] }, {
      id := 42, params := #[144], stmts := #[], term := .brCmp (.ugt) 140 141 43 #[] 44 #[] }, {
      id := 43, params := #[], stmts := #[.binImm (.lsh64) 147 144 32, .binOp (.add64) 148 147 138,
      .binOp (.mul64) 149 141 137], term := .brCmp (.uge) 148 149 45 #[] 46 #[] }, {
      id := 44, params := #[], stmts := #[], term := .jmp 8 #[] }, {
      id := 46, params := #[], stmts := #[], term := .jmp 8 #[] }, {
      id := 48, params := #[], stmts := #[], term := .brCmp (.ugt) 40 45 49 #[] 50 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.lsh64) 156 46 32, .binOp (.add64) 157 156 44,
      .binOp (.mul64) 158 45 41], term := .brCmp (.uge) 157 158 51 #[] 52 #[] }, {
      id := 50, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 52, params := #[], stmts := #[], term := .jmp 6 #[] }, {
      id := 58, params := #[170], stmts := #[], term := .brCmp (.ugt) 166 167 59 #[] 60 #[] }, {
      id := 59, params := #[], stmts := #[.binImm (.lsh64) 173 170 32, .binOp (.add64) 174 173 27,
      .binOp (.mul64) 175 167 26], term := .brCmp (.uge) 174 175 61 #[] 62 #[] }, {
      id := 60, params := #[], stmts := #[], term := .jmp 4 #[] }, {
      id := 62, params := #[], stmts := #[], term := .jmp 4 #[] }, {
      id := 64, params := #[], stmts := #[], term := .brCmp (.ugt) 13 15 65 #[] 66 #[] }, {
      id := 65, params := #[], stmts := #[.binImm (.lsh64) 182 16 32, .binOp (.add64) 183 182 12,
      .binOp (.mul64) 184 15 11], term := .brCmp (.uge) 183 184 67 #[] 68 #[] }, {
      id := 66, params := #[], stmts := #[], term := .jmp 2 #[] }, {
      id := 68, params := #[], stmts := #[], term := .jmp 2 #[] }], 191, .dce [0, 1, 2, 3, 4, 5, 6, 7, 8, 11,
      12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 29, 30, 38, 39, 40, 41, 42, 43, 44, 45, 46, 56, 57, 58, 59, 60,
      61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
      89, 90, 91, 92, 95, 96, 97, 99, 100, 101, 102, 103, 104, 107, 108, 109, 112, 113, 114, 117, 118, 119, 122,
      123, 124, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147,
      148, 149, 152, 153, 156, 157, 158, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175,
      178, 179, 182, 183, 184, 187, 188, 189, 190]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 51, 53, 54, 55, 56,
    57, 58, 59, 61, 63, 64, 65, 67], [{
      id := 42, params := #[144], stmts := #[], term := .brCmp (.ugt) 140 141 43 #[] 8 #[] }, {
      id := 43, params := #[], stmts := #[.binImm (.lsh64) 147 144 32, .binOp (.add64) 148 147 138,
      .binOp (.mul64) 149 141 137], term := .brCmp (.uge) 148 149 45 #[] 8 #[] }, {
      id := 48, params := #[], stmts := #[], term := .brCmp (.ugt) 40 45 49 #[] 6 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.lsh64) 156 46 32, .binOp (.add64) 157 156 44,
      .binOp (.mul64) 158 45 41], term := .brCmp (.uge) 157 158 51 #[] 6 #[] }, {
      id := 58, params := #[170], stmts := #[], term := .brCmp (.ugt) 166 167 59 #[] 4 #[] }, {
      id := 59, params := #[], stmts := #[.binImm (.lsh64) 173 170 32, .binOp (.add64) 174 173 27,
      .binOp (.mul64) 175 167 26], term := .brCmp (.uge) 174 175 61 #[] 4 #[] }, {
      id := 64, params := #[], stmts := #[], term := .brCmp (.ugt) 13 15 65 #[] 2 #[] }, {
      id := 65, params := #[], stmts := #[.binImm (.lsh64) 182 16 32, .binOp (.add64) 183 182 12,
      .binOp (.mul64) 184 15 11], term := .brCmp (.uge) 183 184 67 #[] 2 #[] }], 191, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 51, 53, 54, 55, 56,
    57, 58, 59, 61, 63, 64, 65, 67], [{
      id := 1, params := #[7, 8], stmts := #[.binImm (.lsh64) 188 30 32, .binOp (.or64) 189 188 8,
      .store (.b8) 3 0 189, .constImm 190 0], term := .ret 190 }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 187 15 (-1)], term := .jmp 1 #[30, 187] }, {
      id := 3, params := #[11, 12, 13, 14, 15, 16], stmts := #[], term := .brCmp (.uge) 16 166 63 #[] 64 #[] },
      {
      id := 4, params := #[], stmts := #[.binImm (.add64) 178 167 (-1), .binOp (.add64) 179 170 136],
      term := .jmp 3 #[137, 139, 166, 30, 178, 179] }, {
      id := 5, params := #[24, 25, 26, 27, 28, 29, 30], stmts := #[.binImm (.lsh64) 162 73 32,
      .binOp (.add64) 163 162 138, .binOp (.mul64) 164 30 82, .binOp (.sub64) 165 163 164,
      .constImm 166 4294967296], term := .brCmpImm (.ne) 136 0 53 #[] 54 #[] }, {
      id := 6, params := #[], stmts := #[.binImm (.add64) 161 45 (-1)], term := .jmp 5 #[136, 82, 137, 139, 73,
      138, 161] }, {
      id := 7, params := #[38, 39, 40, 41, 42, 43, 44, 45, 46], stmts := #[],
      term := .brCmp (.uge) 46 140 47 #[] 48 #[] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 5 #[136, 82, 137, 139, 73, 138, 45] }, {
      id := 48, params := #[], stmts := #[], term := .brCmp (.ugt) 140 45 49 #[] 6 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.lsh64) 156 46 32, .binOp (.add64) 157 156 138,
      .binOp (.mul64) 158 45 137], term := .brCmp (.uge) 157 158 51 #[] 6 #[] }, {
      id := 51, params := #[], stmts := #[], term := .jmp 5 #[136, 82, 137, 139, 73, 138, 45] }, {
      id := 53, params := #[], stmts := #[.binOp (.div64) 168 165 136], term := .jmp 55 #[168] }, {
      id := 55, params := #[167], stmts := #[], term := .brCmpImm (.ne) 136 0 56 #[] 57 #[] }, {
      id := 56, params := #[], stmts := #[.binOp (.mod64) 171 165 136], term := .jmp 58 #[171] }, {
      id := 59, params := #[], stmts := #[.binImm (.lsh64) 173 170 32, .binOp (.add64) 174 173 139,
      .binOp (.mul64) 175 167 137], term := .brCmp (.uge) 174 175 61 #[] 4 #[] }, {
      id := 61, params := #[], stmts := #[], term := .jmp 3 #[137, 139, 166, 30, 167, 170] }, {
      id := 63, params := #[], stmts := #[], term := .jmp 1 #[30, 15] }, {
      id := 64, params := #[], stmts := #[], term := .brCmp (.ugt) 166 15 65 #[] 2 #[] }, {
      id := 65, params := #[], stmts := #[.binImm (.lsh64) 182 16 32, .binOp (.add64) 183 182 139,
      .binOp (.mul64) 184 15 137], term := .brCmp (.uge) 183 184 67 #[] 2 #[] }, {
      id := 67, params := #[], stmts := #[], term := .jmp 1 #[30, 15] }], 191, .forwardOpt [(0, []), (16,
      [.isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (17, [.inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }]), (18, []), (19, [.isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (22, [.inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }]), (23, []), (20, [.isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .isConst 80 0, .inRange 80 {
      lo := 0, hi := 0 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (21, [.inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 79 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .inRange 70 {
      lo := 0, hi := 18446744073709551615 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 6 32, .inRange 6 {
      lo := 32, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (24, []), (15, [.inRange 91 {
      lo := 0, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (25, [.inRange 91 {
      lo := 0, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (26, [.inRange 91 {
      lo := 0, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (14, [.inRange 89 {
      lo := 0, hi := 48 }, .inRange 91 {
      lo := 0, hi := 32 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (27, [.inRange 89 {
      lo := 0, hi := 48 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (28, [.inRange 89 {
      lo := 0, hi := 48 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (13, [.inRange 87 {
      lo := 0, hi := 56 }, .inRange 89 {
      lo := 0, hi := 48 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (29, [.inRange 87 {
      lo := 0, hi := 56 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (30, [.inRange 87 {
      lo := 0, hi := 56 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (12, [.inRange 85 {
      lo := 0, hi := 60 }, .inRange 87 {
      lo := 0, hi := 56 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (31, [.inRange 85 {
      lo := 0, hi := 60 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (32, [.inRange 85 {
      lo := 0, hi := 60 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (11, [.inRange 83 {
      lo := 0, hi := 62 }, .inRange 85 {
      lo := 0, hi := 60 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (33, [.inRange 83 {
      lo := 0, hi := 62 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (34, [.inRange 83 {
      lo := 0, hi := 62 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (10, [.inRange 81 {
      lo := 0, hi := 63 }, .inRange 83 {
      lo := 0, hi := 62 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (35, [.inRange 81 {
      lo := 0, hi := 63 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (36, [.inRange 81 {
      lo := 0, hi := 63 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (9, [.inRange 81 {
      lo := 0, hi := 63 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }, .isConst 4 4294967295, .inRange 4 {
      lo := 4294967295, hi := 4294967295 }]), (37, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (38, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (39, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (40, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (41, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (42, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (43, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (8, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (45, [.isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (7, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 40 140, .inRange 40 {
      lo := 4294967296, hi := 4294967296 }, .isConst 40 4294967296, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (47, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (48, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 40 140, .inRange 40 {
      lo := 4294967296, hi := 4294967296 }, .isConst 40 4294967296, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .isConst 140 4294967296, .inRange 140 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (5, [.isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 25 82, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .isAlias 28 73, .isAlias 29 138, .inRange 29 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (49, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (6, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (53, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .inRange 165 {
      lo := 0, hi := 18446744073709551615 }, .inRange 165 {
      lo := 0, hi := 18446744073709551615 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (54, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .inRange 165 {
      lo := 0, hi := 18446744073709551615 }, .inRange 165 {
      lo := 0, hi := 18446744073709551615 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (51, [.isAlias 38 136, .inRange 38 {
      lo := 0, hi := 4294967295 }, .isAlias 39 82, .isAlias 41 137, .inRange 41 {
      lo := 0, hi := 4294967295 }, .isAlias 42 139, .inRange 42 {
      lo := 0, hi := 4294967295 }, .isAlias 43 73, .isAlias 44 138, .inRange 44 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 138 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (55, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (56, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (57, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (58, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (59, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (4, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 24 136, .inRange 24 {
      lo := 0, hi := 4294967295 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }, .inRange 136 {
      lo := 0, hi := 4294967295 }]), (61, [.isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isAlias 26 137, .inRange 26 {
      lo := 0, hi := 4294967295 }, .isAlias 27 139, .inRange 27 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }]), (3, [.isAlias 11 137, .inRange 11 {
      lo := 0, hi := 4294967295 }, .isAlias 12 139, .inRange 12 {
      lo := 0, hi := 4294967295 }, .isAlias 13 166, .inRange 13 {
      lo := 4294967296, hi := 4294967296 }, .isConst 13 4294967296, .isAlias 14 30, .isConst 166 4294967296,
      .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }]), (63, [.isAlias 14 30]), (64, [.isAlias 11 137, .inRange 11 {
      lo := 0, hi := 4294967295 }, .isAlias 12 139, .inRange 12 {
      lo := 0, hi := 4294967295 }, .isAlias 13 166, .inRange 13 {
      lo := 4294967296, hi := 4294967296 }, .isConst 13 4294967296, .isAlias 14 30, .isConst 166 4294967296,
      .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .isConst 166 4294967296, .inRange 166 {
      lo := 4294967296, hi := 4294967296 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }]), (1, [.isAlias 7 30]), (65, [.isAlias 11 137, .inRange 11 {
      lo := 0, hi := 4294967295 }, .isAlias 12 139, .inRange 12 {
      lo := 0, hi := 4294967295 }, .isAlias 14 30, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 139 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }, .inRange 137 {
      lo := 0, hi := 4294967295 }]), (2, [.isAlias 14 30]), (67, [.isAlias 14 30])] [0, 16, 17, 18, 19, 22, 23,
      20, 21, 24, 15, 25, 26, 14, 27, 28, 13, 29, 30, 12, 31, 32, 11, 33, 34, 10, 35, 36, 9, 37, 38, 39, 40, 41,
      42, 43, 8, 45, 7, 47, 48, 5, 49, 6, 53, 54, 51, 55, 56, 57, 58, 59, 4, 61, 3, 63, 64, 1, 65, 2, 67]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49, 51, 53, 54, 55, 56, 57,
    58, 59, 61, 63, 64, 65, 67], [{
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
      id := 45, params := #[], stmts := #[], term := .jmp 7 #[141, 144] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 51, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 61, params := #[], stmts := #[], term := .jmp 3 #[167, 170] }, {
      id := 63, params := #[], stmts := #[], term := .jmp 1 #[15] }, {
      id := 67, params := #[], stmts := #[], term := .jmp 1 #[15] }], 191, .dce [0, 1, 2, 3, 4, 5, 6, 8, 15, 16,
      30, 45, 46, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80,
      81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 99, 100, 101, 102, 103, 104, 107, 108, 109,
      112, 113, 114, 117, 118, 119, 122, 123, 124, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139,
      140, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 156, 157, 158, 161, 162, 163, 164, 165, 166, 167,
      168, 169, 170, 171, 173, 174, 175, 178, 179, 182, 183, 184, 187, 188, 189, 190]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
