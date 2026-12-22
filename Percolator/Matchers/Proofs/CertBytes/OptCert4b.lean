import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_7B : List EncOptStep :=
  [
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
    54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80],
    [{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .binImm (.add64) 4 0 8, .call (some 5) "fn_0_" #[4,
      2], .load (.b8) 6 5 0], term := .brCmpImm (.ult) 2 1 2 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ult) 6 80 4 #[] 5 #[] }, {
      id := 5, params := #[], stmts := #[.load (.b1) 11 0 8], term := .brCmpImm (.ne) 11 255 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 15 1], term := .ret 15 }, {
      id := 7, params := #[], stmts := #[.load (.b1) 18 0 10], term := .brCmpImm (.ne) 18 0 8 #[] 9 #[] }, {
      id := 8, params := #[], stmts := #[.binImm (.add64) 21 5 8, .binOp (.add64) 22 21 6, .load (.b8) 27 0 48,
      .load (.b8) 28 22 0, .cmp (.eq) 29 27 28], term := .brCmp (.ne) 27 28 11 #[] 12 #[] }, {
      id := 10, params := #[26], stmts := #[], term := .jmp 17 #[] }, {
      id := 11, params := #[], stmts := #[.constImm 30 0], term := .jmp 10 #[29] }, {
      id := 12, params := #[], stmts := #[.load (.b8) 33 0 56, .load (.b8) 35 22 8, .constImm 36 0],
      term := .brCmp (.ne) 33 35 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[.constImm 38 0], term := .jmp 10 #[36] }, {
      id := 14, params := #[], stmts := #[.load (.b8) 41 0 64, .load (.b8) 43 22 16],
      term := .brCmp (.ne) 41 43 15 #[] 16 #[] }, {
      id := 15, params := #[], stmts := #[.constImm 45 0], term := .jmp 10 #[36] }, {
      id := 16, params := #[], stmts := #[.load (.b8) 48 0 72, .load (.b8) 50 22 24, .cmp (.eq) 51 48 50,
      .constImm 52 0], term := .jmp 10 #[51] }, {
      id := 20, params := #[], stmts := #[.load (.b8) 56 0 88], term := .brCmpImm (.ne) 56 272 21 #[] 22 #[] },
      {
      id := 22, params := #[], stmts := #[.binImm (.add64) 62 0 96, .load (.b4) 63 0 96],
      term := .brCmpImm (.ne) 63 1413829197 23 #[] 24 #[] }, {
      id := 23, params := #[], stmts := #[.storeImm (.b8) 1 8 100, .constImm 67 1], term := .ret 67 }, {
      id := 24, params := #[], stmts := #[.load (.b1) 70 0 296], term := .brCmpImm (.ne) 70 0 25 #[] 26 #[] }, {
      id := 26, params := #[], stmts := #[.load (.b1) 74 5 9, .constImm 75 12884901888],
      term := .brCmpImm (.ult) 74 1 27 #[] 28 #[] }, {
      id := 28, params := #[], stmts := #[], term := .brCmpImm (.ugt) 74 8 29 #[] 30 #[] }, {
      id := 30, params := #[], stmts := #[.constImm 80 32, .binImm (.mul64) 82 74 48, .binOp (.add64) 83 82 80],
      term := .brCmp (.ugt) 83 6 31 #[] 32 #[] }, {
      id := 32, params := #[], stmts := #[.load (.b1) 88 0 297], term := .brCmpImm (.ult) 88 1 33 #[] 34 #[] },
      {
      id := 34, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 35 #[] 36 #[] }, {
      id := 36, params := #[], stmts := #[.load (.b8) 95 5 32, .load (.b8) 98 0 272],
      term := .brCmpImm (.ugt) 98 10000 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 102 1], term := .ret 102 }, {
      id := 38, params := #[], stmts := #[.load (.b8) 105 0 288], term := .brCmpImm (.ne) 74 1 40 #[] 41 #[] },
      {
      id := 39, params := #[106, 107], stmts := #[.stackAddr 288 (-48), .storeStack (.b8) (-48) 105,
      .storeStack (.b8) (-40) 88, .storeStackImm (.b8) (-32) 0, .storeStack (.b8) (-24) 74,
      .call (some 289) "fn_4_" #[62, 21, 106, 107, 288]], term := .brCmpImm (.eq) 289 0 79 #[] 80 #[] }, {
      id := 40, params := #[], stmts := #[.constImm 109 0], term := .jmp 42 #[109, 109, 109, 109, 109] }, {
      id := 42, params := #[111, 114, 115, 116, 117], stmts := #[],
      term := .brCmp (.uge) 111 74 44 #[] 45 #[] }, {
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
      id := 52, params := #[], stmts := #[], term := .brCmp (.uge) 136 105 53 #[] 54 #[] }, {
      id := 55, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 57 #[] 58 #[] }, {
      id := 56, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 59 #[] 60 #[] }, {
      id := 57, params := #[], stmts := #[], term := .jmp 48 #[] }, {
      id := 58, params := #[], stmts := #[], term := .jmp 49 #[] }, {
      id := 59, params := #[], stmts := #[], term := .jmp 49 #[] }, {
      id := 60, params := #[], stmts := #[], term := .jmp 48 #[] }, {
      id := 61, params := #[], stmts := #[.constImm 189 0], term := .jmp 47 #[189] }, {
      id := 62, params := #[], stmts := #[], term := .jmp 47 #[131] }, {
      id := 63, params := #[], stmts := #[.constImm 215 0], term := .jmp 46 #[215] }, {
      id := 64, params := #[], stmts := #[], term := .jmp 46 #[131] }, {
      id := 65, params := #[], stmts := #[.binOp (.or64) 218 119 120],
      term := .brCmpImm (.ne) 218 0 67 #[] 68 #[] }, {
      id := 67, params := #[], stmts := #[.binOp (.or64) 221 121 122],
      term := .brCmpImm (.ne) 221 0 69 #[] 70 #[] }, {
      id := 69, params := #[], stmts := #[.binImm (.rsh64) 224 98 1],
      term := .brCmp (.uge) 119 121 73 #[] 74 #[] }, {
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
      id := 73, params := #[], stmts := #[], term := .brCmp (.ne) 119 121 75 #[] 76 #[] }, {
      id := 76, params := #[], stmts := #[], term := .brCmp (.ugt) 120 122 77 #[] 78 #[] }, {
      id := 79, params := #[], stmts := #[.storeImm (.b4) 0 96 1413829197, .storeImm (.b4) 0 100 0,
      .store (.b8) 0 104 95, .storeImm (.b8) 1 0 0, .constImm 297 0], term := .ret 297 }], 303, .dce [0, 1, 2,
      4, 5, 6, 11, 15, 18, 21, 22, 26, 27, 28, 29, 30, 33, 35, 36, 38, 41, 43, 45, 48, 50, 51, 52, 53, 54, 56,
      59, 60, 62, 63, 67, 70, 72, 74, 75, 77, 79, 80, 82, 83, 85, 88, 90, 92, 95, 98, 102, 105, 106, 107, 109,
      111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 128, 129, 130, 131, 133, 136, 138, 142, 146,
      149, 150, 152, 153, 154, 155, 156, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177,
      178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199,
      200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 221, 224, 228,
      229, 230, 231, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250,
      251, 252, 254, 255, 256, 257, 258, 259, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273,
      274, 275, 276, 277, 278, 279, 280, 282, 283, 284, 285, 286, 288, 289, 290, 291, 297, 298, 299, 300, 301,
      302]⟩,
    ⟨.cfgCleanup, [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 79, 80], [{
      id := 0, params := #[], stmts := #[.load (.b8) 2 0 0, .binImm (.add64) 4 0 8, .call (some 5) "fn_0_" #[4,
      2], .load (.b8) 6 5 0], term := .brCmpImm (.ult) 2 1 1 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ult) 6 80 1 #[] 5 #[] }, {
      id := 55, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 48 #[] 49 #[] }, {
      id := 56, params := #[], stmts := #[], term := .brCmpImm (.ne) 133 0 49 #[] 48 #[] }, {
      id := 69, params := #[], stmts := #[.binImm (.rsh64) 224 98 1],
      term := .brCmp (.uge) 119 121 73 #[] 72 #[] }, {
      id := 73, params := #[], stmts := #[], term := .brCmp (.ne) 119 121 71 #[] 76 #[] }, {
      id := 76, params := #[], stmts := #[], term := .brCmp (.ugt) 120 122 71 #[] 72 #[] }], 303,
      .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
    55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 79, 80], [{
      id := 30, params := #[], stmts := #[.constImm 80 32, .binImm (.mul64) 82 74 48,
      .binImm (.add64) 83 82 32], term := .brCmp (.ugt) 83 6 31 #[] 32 #[] }], 303, .forwardOpt [(0, []), (1,
      []), (3, [.inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (5, [.inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (6, []), (7, [.inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (8, [.inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (9, []), (11, [.isCmp 29 (.eq) 27 28, .inRange 29 {
      lo := 0, hi := 1 }, .isCmp 29 (.eq) 27 28, .inRange 29 {
      lo := 0, hi := 1 }, .inRange 28 {
      lo := 0, hi := 18446744073709551615 }, .inRange 28 {
      lo := 0, hi := 18446744073709551615 }, .inRange 27 {
      lo := 0, hi := 18446744073709551615 }, .inRange 27 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (12, [.inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (10, [.inRange 26 {
      lo := 0, hi := 1 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (13, [.isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (14, [.isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (17, [.inRange 26 {
      lo := 0, hi := 1 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (15, [.isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .isConst 36 0, .inRange 36 {
      lo := 0, hi := 0 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (16, [.inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .inRange 22 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .inRange 21 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }, .inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (19, []), (20, [.isAddOff 21 5 8, .isAddOff 21 5 8]), (21, []),
      (22, [.isAddOff 21 5 8, .isAddOff 21 5 8]), (23, []), (24, [.isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (25, []), (26,
      [.isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (27,
      [.isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }]), (28, [.isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (29,
      [.isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }]), (30, [.isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (31,
      [.isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }, .isConst 75 12884901888, .inRange 75 {
      lo := 12884901888, hi := 12884901888 }]), (32, [.inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (33, []), (34, [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (35, []), (36, [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (37, []), (38, [.inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (40, [.inRange 105 {
      lo := 0, hi := 18446744073709551615 }, .inRange 105 {
      lo := 0, hi := 18446744073709551615 }, .inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (41, [.inRange 105 {
      lo := 0, hi := 18446744073709551615 }, .inRange 105 {
      lo := 0, hi := 18446744073709551615 }, .inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 98 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 95 {
      lo := 0, hi := 18446744073709551615 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 62 0 96, .inRange 62 {
      lo := 0, hi := 18446744073709551615 }, .isAddOff 21 5 8, .isAddOff 21 5 8]), (42, [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (39,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (44,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (45,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (79,
      []), (80, []), (43, [.inRange 118 {
      lo := 0, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (51,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (52,
      [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (65,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (66,
      []), (53, [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (54,
      [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (67,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (68,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (50,
      [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 130 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (69,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (70,
      [.inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (55,
      [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (56,
      [.inRange 133 {
      lo := 0, hi := 255 }, .inRange 133 {
      lo := 0, hi := 255 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (73,
      [.inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (72,
      [.inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (48,
      [.isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (49,
      [.isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (71,
      [.inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (76,
      [.inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 224 {
      lo := 0, hi := 9223372036854775807 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (63,
      [.isAddOff 190 111 1, .isAddOff 190 111 1, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (64,
      [.isAddOff 190 111 1, .isAddOff 190 111 1, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (61,
      [.isAddOff 164 111 1, .isAddOff 164 111 1, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (62,
      [.isAddOff 164 111 1, .isAddOff 164 111 1, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .isConst 131 1, .inRange 131 {
      lo := 1, hi := 1 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (46,
      [.inRange 142 {
      lo := 0, hi := 1 }, .isAddOff 190 111 1, .isAddOff 190 111 1, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8]), (47,
      [.inRange 146 {
      lo := 0, hi := 1 }, .isAddOff 164 111 1, .isAddOff 164 111 1, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 88 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .inRange 74 {
      lo := 0, hi := 255 }, .isAddOff 62 0 96, .isAddOff 62 0 96, .isAddOff 21 5 8, .isAddOff 21 5 8])] [0, 1,
      3, 5, 6, 7, 8, 9, 11, 12, 10, 13, 14, 17, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
      33, 34, 35, 36, 37, 38, 40, 41, 42, 39, 44, 45, 79, 80, 43, 51, 52, 65, 66, 53, 54, 67, 68, 50, 69, 70,
      55, 56, 73, 72, 48, 49, 71, 76, 63, 64, 61, 62, 46, 47]⟩,
    ⟨.dce, [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
    61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 79, 80], [{
      id := 11, params := #[], stmts := #[], term := .jmp 10 #[29] }, {
      id := 13, params := #[], stmts := #[], term := .jmp 10 #[36] }, {
      id := 15, params := #[], stmts := #[], term := .jmp 10 #[36] }, {
      id := 16, params := #[], stmts := #[.load (.b8) 48 0 72, .load (.b8) 50 22 24, .cmp (.eq) 51 48 50],
      term := .jmp 10 #[51] }, {
      id := 30, params := #[], stmts := #[.binImm (.mul64) 82 74 48, .binImm (.add64) 83 82 32],
      term := .brCmp (.ugt) 83 6 31 #[] 32 #[] }], 303, .dce [0, 1, 2, 4, 5, 6, 11, 15, 18, 21, 22, 26, 27, 28,
      29, 33, 35, 36, 41, 43, 48, 50, 51, 53, 54, 56, 59, 60, 62, 63, 67, 70, 72, 74, 75, 77, 79, 82, 83, 85,
      88, 90, 92, 95, 98, 102, 105, 106, 107, 109, 111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126,
      128, 129, 130, 131, 133, 136, 138, 142, 146, 149, 150, 152, 153, 154, 155, 156, 164, 165, 166, 167, 168,
      169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 189, 190,
      191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211,
      212, 213, 215, 216, 217, 218, 221, 224, 228, 229, 230, 231, 233, 234, 235, 236, 237, 238, 239, 240, 241,
      242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 254, 255, 256, 257, 258, 259, 261, 262, 263, 264,
      265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 283, 284, 285, 286,
      288, 289, 290, 291, 297, 299, 300, 301, 302]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
