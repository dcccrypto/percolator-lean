import Percolator.Matchers.Proofs.CertBytes.OptProg
import LeanSVM.Compiler.MachineReplayFast

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.MachineReplayFast

def helperCertSpec_9 : FuncCertSpec :=
{
  func := optProg.helpers[9]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (2, .reg {
      idx := 3 }), (4, .reg {
      idx := 2 }), (5, .reg {
      idx := 3 }), (8, .reg {
      idx := 4 }), (10, .reg {
      idx := 2 }), (12, .reg {
      idx := 3 }), (13, .imm 0)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[1, 2] }, {
      id := 1, params := #[4, 5], stmts := #[], term := .brCmpImm (.ne) 5 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.binOp (.add64) 8 0 4, .storeImm (.b8) 8 0 0, .binImm (.add64) 10 4 8,
      .binImm (.add64) 12 5 (-1)], term := .jmp 1 #[10, 12] }, {
      id := 3, params := #[], stmts := #[.constImm 13 0], term := .ret 13 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0]), (2, [0, 4, 5]), (3, [])],
  outCert :=
    [(0, [0, 1, 2]), (1, [0, 4, 5]), (2, [0, 10, 12]), (3, [])]
}

def helperCertSpec_10 : FuncCertSpec :=
{
  func := optProg.helpers[10]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (2, .reg {
      idx := 3 }), (3, .reg {
      idx := 4 }), (4, .reg {
      idx := 5 }), (7, .reg {
      idx := 3 }), (11, .imm 0), (13, .reg {
      idx := 6 }), (14, .reg {
      idx := 7 }), (15, .reg {
      idx := 7 }), (19, .imm 1), (20, .reg {
      idx := 6 }), (22, .reg {
      idx := 3 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 13 7 3, .binOp (.add64) 14 1 13, .load (.b8) 15 14 0],
      term := .brCmpImm (.ule) 15 0 4 #[] 5 #[] }, {
      id := 5, params := #[], stmts := #[.binOp (.add64) 20 0 13, .store (.b8) 20 0 15,
      .binImm (.add64) 22 7 1], term := .jmp 1 #[22] }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 4 8 103, .constImm 19 1], term := .ret 19 }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 11 0], term := .ret 11 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0, 1, 3, 4]), (3, [0, 1, 3, 4, 7]), (5, [0, 1, 3, 4, 7, 13, 15]), (4, [4]), (2, [4])],
  outCert :=
    [(0, [0, 1, 2, 3, 4]), (1, [0, 1, 3, 4, 7]), (3, [0, 1, 3, 4, 7, 13, 15]), (5, [0, 1, 3, 4, 22]), (4, []),
    (2, [])]
}

def helperCertSpec_11 : FuncCertSpec :=
{
  func := optProg.helpers[11]!,
  locs :=
    [(0, .reg {
      idx := 6 }), (1, .reg {
      idx := 7 }), (2, .reg {
      idx := 8 }), (131, .reg {
      idx := 1 }), (5, .imm 47244640256), (6, .imm 1), (8, .reg {
      idx := 1 }), (9, .reg {
      idx := 9 }), (10, .reg {
      idx := 1 }), (11, .reg {
      idx := 2 }), (12, .reg {
      idx := 8 }), (13, .reg {
      idx := 1 }), (14, .reg {
      idx := 2 }), (18, .imm 1), (146, .reg {
      idx := 1 }), (19, .reg {
      idx := 2 }), (147, .reg {
      idx := 2 }), (148, .reg {
      idx := 5 }), (21, .imm 1), (149, .reg {
      idx := 1 }), (150, .reg {
      idx := 1 }), (151, .imm 1), (24, .imm 12884901888), (153, .imm 0), (25, .imm 1), (28, .reg {
      idx := 2 }), (157, .imm 1), (159, .imm 17179869184), (160, .imm 1), (32, .reg {
      idx := 2 }), (161, .imm 34359738368), (162, .imm 1), (163, .imm 34359738368), (35, .reg {
      idx := 2 }), (164, .imm 1), (37, .reg {
      idx := 2 }), (38, .reg {
      idx := 2 }), (42, .reg {
      idx := 5 }), (43, .reg {
      idx := 3 }), (44, .reg {
      idx := 4 }), (45, .reg {
      idx := 5 }), (49, .reg {
      idx := 3 }), (51, .reg {
      idx := 4 }), (52, .imm 0), (57, .reg {
      idx := 3 }), (59, .reg {
      idx := 4 }), (64, .reg {
      idx := 3 }), (66, .reg {
      idx := 2 }), (67, .reg {
      idx := 2 }), (69, .imm 77309411328), (70, .imm 1), (73, .reg {
      idx := 2 }), (76, .imm 17179869184), (77, .imm 1), (79, .reg {
      idx := 2 }), (80, .reg {
      idx := 3 }), (83, .imm 38654705664), (84, .imm 1), (86, .stack (-24)), (88, .stack (-32)), (91,
      .stack (-40)), (94, .stack (-48)), (97, .stack (-56)), (102, .reg {
      idx := 3 }), (103, .reg {
      idx := 3 }), (108, .imm 1), (109, .imm 0), (111, .imm 1), (112, .imm 34), (120, .reg {
      idx := 1 }), (123, .reg {
      idx := 1 }), (127, .reg {
      idx := 1 })],
  orderedBlocks :=
    #[{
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
      id := 16, params := #[], stmts := #[], term := .jmp 15 #[45] }, {
      id := 17, params := #[], stmts := #[.load (.b8) 49 0 56, .load (.b8) 51 38 8, .constImm 52 0],
      term := .brCmp (.ne) 49 51 18 #[] 19 #[] }, {
      id := 18, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 19, params := #[], stmts := #[.load (.b8) 57 0 64, .load (.b8) 59 38 16],
      term := .brCmp (.ne) 57 59 20 #[] 21 #[] }, {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[52] }, {
      id := 21, params := #[], stmts := #[.load (.b8) 64 0 72, .load (.b8) 66 38 24, .cmp (.eq) 67 64 66],
      term := .jmp 15 #[67] }, {
      id := 15, params := #[42], stmts := #[], term := .jmp 22 #[] }, {
      id := 22, params := #[], stmts := #[], term := .brCmpImm (.eq) 42 0 24 #[] 25 #[] }, {
      id := 25, params := #[], stmts := #[.load (.b8) 73 0 88], term := .brCmpImm (.ne) 73 272 26 #[] 27 #[] },
      {
      id := 27, params := #[], stmts := #[.binImm (.add64) 79 0 96, .load (.b4) 80 0 96],
      term := .brCmpImm (.ne) 80 0 28 #[] 29 #[] }, {
      id := 29, params := #[], stmts := #[.load (.b1) 86 12 9, .load (.b1) 88 12 10, .load (.b8) 91 12 12,
      .load (.b8) 94 12 20, .load (.b8) 97 12 28], term := .brCmpImm (.ult) 88 1 30 #[] 32 #[] }, {
      id := 32, params := #[], stmts := #[], term := .brCmpImm (.ugt) 88 8 30 #[] 34 #[] }, {
      id := 34, params := #[], stmts := #[.binImm (.lsh64) 102 88 3, .binImm (.add64) 103 102 28],
      term := .brCmp (.ugt) 103 13 30 #[] 36 #[] }, {
      id := 36, params := #[], stmts := #[], term := .brCmpImm (.ugt) 91 10000 37 #[] 38 #[] }, {
      id := 38, params := #[], stmts := #[.constImm 109 0], term := .brCmpImm (.ule) 97 0 39 #[] 40 #[] }, {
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
      term := .ret 151 }, {
      id := 39, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 111 1], term := .ret 111 }, {
      id := 37, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 108 1], term := .ret 108 }, {
      id := 30, params := #[], stmts := #[.storeImm (.b8) 1 8 103, .constImm 157 1], term := .ret 157 }, {
      id := 28, params := #[], stmts := #[.constImm 83 38654705664, .store (.b8) 1 8 83, .constImm 84 1],
      term := .ret 84 }, {
      id := 26, params := #[], stmts := #[.constImm 76 17179869184, .store (.b8) 1 8 76, .constImm 77 1],
      term := .ret 77 }, {
      id := 24, params := #[], stmts := #[.constImm 69 77309411328, .store (.b8) 1 8 69, .constImm 70 1],
      term := .ret 70 }, {
      id := 14, params := #[], stmts := #[.constImm 159 17179869184, .store (.b8) 1 8 159, .constImm 160 1],
      term := .ret 160 }, {
      id := 12, params := #[], stmts := #[.constImm 161 34359738368, .store (.b8) 1 8 161, .constImm 162 1],
      term := .ret 162 }, {
      id := 10, params := #[], stmts := #[.constImm 163 34359738368, .store (.b8) 1 8 163, .constImm 164 1],
      term := .ret 164 }, {
      id := 7, params := #[], stmts := #[.constImm 24 12884901888, .store (.b8) 1 8 24, .constImm 25 1],
      term := .ret 25 }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 21 1], term := .ret 21 }, {
      id := 3, params := #[], stmts := #[.storeImm (.b8) 1 8 109, .constImm 18 1], term := .ret 18 }, {
      id := 1, params := #[], stmts := #[.constImm 5 47244640256, .store (.b8) 1 8 5, .constImm 6 1],
      term := .ret 6 }],
  totalStackBytes := 56,
  spillCount := 5,
  usesScratch := true,
  inCert :=
    [(0, []), (2, [0, 1, 2]), (4, [0, 1, 9, 12, 13]), (6, [0, 1, 9, 12, 13]), (8, [0, 1, 9, 12, 13]), (9, [0, 1,
    9, 12, 13]), (11, [0, 1, 9, 12, 13]), (13, [0, 1, 9, 12, 13]), (16, [0, 1, 9, 12, 13, 45]), (17, [0, 1, 38,
    9, 12, 13]), (18, [0, 1, 52, 9, 12, 13]), (19, [0, 1, 52, 38, 9, 12, 13]), (20, [0, 1, 52, 9, 12, 13]), (21,
    [0, 1, 38, 9, 12, 13]), (15, [0, 1, 9, 12, 13]), (22, [0, 1, 9, 42, 12, 13]), (25, [0, 1, 9, 12, 13]), (27,
    [0, 1, 9, 12, 13]), (29, [0, 1, 9, 12, 13, 79]), (32, [0, 1, 97, 86, 88, 9, 91, 12, 13, 94, 79]), (34, [0,
    1, 97, 86, 88, 9, 91, 12, 13, 94, 79]), (36, [0, 1, 97, 86, 88, 9, 91, 12, 94, 79]), (38, [0, 1, 97, 86, 88,
    9, 91, 12, 94, 79]), (40, [0, 1, 97, 86, 88, 9, 91, 12, 109, 94, 79]), (42, [0, 1, 97, 86, 88, 91, 12, 109,
    94]), (44, [1]), (45, [1]), (39, [1]), (37, [1]), (30, [1]), (28, [1]), (26, [1]), (24, [1]), (14, [1]),
    (12, [1]), (10, [1]), (7, [1]), (5, [1]), (3, [1]), (1, [1])],
  outCert :=
    [(0, [0, 1, 2]), (2, [0, 1, 9, 12, 13]), (4, [0, 1, 9, 12, 13]), (6, [0, 1, 9, 12, 13]), (8, [0, 1, 9, 12,
    13]), (9, [0, 1, 9, 12, 13]), (11, [0, 1, 9, 12, 13]), (13, [0, 1, 38, 9, 12, 45, 13]), (16, [0, 1, 9, 12,
    13, 45]), (17, [0, 1, 52, 38, 9, 12, 13]), (18, [0, 1, 52, 9, 12, 13]), (19, [0, 1, 52, 38, 9, 12, 13]),
    (20, [0, 1, 52, 9, 12, 13]), (21, [0, 1, 67, 9, 12, 13]), (15, [0, 1, 9, 42, 12, 13]), (22, [0, 1, 9, 12,
    13]), (25, [0, 1, 9, 12, 13]), (27, [0, 1, 9, 12, 13, 79]), (29, [0, 97, 1, 86, 88, 9, 91, 12, 13, 94, 79]),
    (32, [0, 97, 1, 86, 88, 9, 91, 12, 13, 94, 79]), (34, [0, 97, 1, 86, 88, 9, 91, 12, 94, 79]), (36, [0, 97,
    1, 86, 88, 9, 91, 12, 94, 79]), (38, [0, 97, 1, 86, 88, 9, 91, 12, 109, 94, 79]), (40, [0, 97, 1, 86, 88,
    91, 12, 109, 94]), (42, [1]), (44, []), (45, []), (39, []), (37, []), (30, []), (28, []), (26, []), (24,
    []), (14, []), (12, []), (10, []), (7, []), (5, []), (3, []), (1, [])]
}

end Percolator.Matchers.Proofs.CertBytes
