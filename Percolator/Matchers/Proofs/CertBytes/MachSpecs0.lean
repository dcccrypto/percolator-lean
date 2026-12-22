import Percolator.Matchers.Proofs.CertBytes.OptProg
import LeanSVM.Compiler.MachineReplayFast

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.MachineReplayFast

def entryCertSpec : FuncCertSpec :=
{
  func := optProg.entry,
  locs :=
    [(0, .reg {
      idx := 6 }), (1, .reg {
      idx := 1 }), (2, .reg {
      idx := 2 }), (3, .reg {
      idx := 2 }), (5, .reg {
      idx := 1 }), (6, .reg {
      idx := 1 }), (7, .reg {
      idx := 2 }), (10, .imm 12884901888), (11, .imm 1), (13, .reg {
      idx := 1 }), (20, .imm 123), (21, .imm 1), (22, .reg {
      idx := 2 }), (23, .reg {
      idx := 1 }), (24, .reg {
      idx := 1 }), (25, .imm 1), (26, .imm 0), (27, .imm 0), (28, .reg {
      idx := 2 }), (29, .reg {
      idx := 1 }), (30, .reg {
      idx := 1 }), (31, .imm 1), (32, .imm 0), (33, .imm 0), (34, .reg {
      idx := 2 }), (35, .reg {
      idx := 1 }), (36, .reg {
      idx := 1 }), (37, .imm 1), (38, .imm 0), (39, .imm 0), (40, .imm 0), (43, .imm 4294967296), (55, .reg {
      idx := 1 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b8) 3 0 0, .binImm (.add64) 5 0 8, .call (some 6) "fn_0_" #[5,
      3], .load (.b8) 7 6 0], term := .brCmpImm (.ult) 7 1 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.constImm 10 12884901888, .constImm 11 1], term := .jmp 1 #[11, 10] },
      {
      id := 3, params := #[], stmts := #[.load (.b1) 13 6 8], term := .brCmpImm (.ne) 13 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 1 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 2 8 #[] 9 #[] }, {
      id := 8, params := #[], stmts := #[.constImm 20 123, .constImm 21 1], term := .jmp 1 #[21, 20] }, {
      id := 9, params := #[], stmts := #[.stackAddr 22 (-16), .call (some 23) "fn_2_" #[0, 22]],
      term := .brCmpImm (.eq) 23 0 10 #[] 11 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 26 0, .constImm 27 0], term := .jmp 1 #[27, 26] }, {
      id := 11, params := #[], stmts := #[.loadStack (.b8) 24 (-8), .constImm 25 1], term := .jmp 1 #[25, 24] },
      {
      id := 7, params := #[], stmts := #[.stackAddr 28 (-16), .call (some 29) "fn_8_" #[0, 28]],
      term := .brCmpImm (.eq) 29 0 12 #[] 13 #[] }, {
      id := 12, params := #[], stmts := #[.constImm 32 0, .constImm 33 0], term := .jmp 1 #[33, 32] }, {
      id := 13, params := #[], stmts := #[.loadStack (.b8) 30 (-8), .constImm 31 1], term := .jmp 1 #[31, 30] },
      {
      id := 5, params := #[], stmts := #[.stackAddr 34 (-16), .call (some 35) "fn_9_" #[0, 34]],
      term := .brCmpImm (.eq) 35 0 14 #[] 15 #[] }, {
      id := 14, params := #[], stmts := #[.constImm 38 0, .constImm 39 0], term := .jmp 1 #[39, 38] }, {
      id := 15, params := #[], stmts := #[.loadStack (.b8) 36 (-8), .constImm 37 1], term := .jmp 1 #[37, 36] },
      {
      id := 1, params := #[1, 2], stmts := #[], term := .brCmpImm (.eq) 1 0 16 #[] 17 #[] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 31 #[2] 19 #[] }, {
      id := 31, params := #[55], stmts := #[], term := .ret 55 }, {
      id := 19, params := #[], stmts := #[.constImm 43 4294967296], term := .ret 43 }, {
      id := 16, params := #[], stmts := #[.constImm 40 0], term := .ret 40 }],
  totalStackBytes := 16,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (2, []), (3, [0, 6]), (4, [0, 13]), (6, [0, 13]), (8, []), (9, [0]), (10, []), (11, []), (7, [0]),
    (12, []), (13, []), (5, [0]), (14, []), (15, []), (1, []), (17, [2]), (31, []), (19, []), (16, [])],
  outCert :=
    [(0, [0, 6]), (2, [10, 11]), (3, [0, 13]), (4, [0, 13]), (6, [0]), (8, [20, 21]), (9, []), (10, [26, 27]),
    (11, [24, 25]), (7, []), (12, [32, 33]), (13, [30, 31]), (5, []), (14, [38, 39]), (15, [36, 37]), (1, [2]),
    (17, [2]), (31, []), (19, []), (16, [])]
}

def helperCertSpec_0 : FuncCertSpec :=
{
  func := optProg.helpers[0]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (5, .reg {
      idx := 2 }), (8, .reg {
      idx := 2 }), (10, .reg {
      idx := 2 }), (12, .reg {
      idx := 2 }), (13, .reg {
      idx := 1 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b1) 1 0 0], term := .brCmpImm (.ne) 1 255 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.binImm (.add64) 5 0 8], term := .ret 5 }, {
      id := 2, params := #[], stmts := #[.load (.b8) 8 0 80, .binImm (.add64) 10 8 10343,
      .binImm (.and64) 12 10 (-8), .binOp (.add64) 13 0 12], term := .ret 13 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0]), (2, [0])],
  outCert :=
    [(0, [0]), (1, []), (2, [])]
}

def helperCertSpec_1 : FuncCertSpec :=
{
  func := optProg.helpers[1]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (2, .reg {
      idx := 1 }), (3, .reg {
      idx := 6 }), (20, .reg {
      idx := 1 }), (6, .reg {
      idx := 1 }), (8, .reg {
      idx := 6 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[0, 1] }, {
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 15 #[2] }, {
      id := 2, params := #[], stmts := #[.call (some 6) "fn_1_" #[2], .binImm (.add64) 8 3 (-1)],
      term := .jmp 1 #[6, 8] }, {
      id := 15, params := #[20], stmts := #[], term := .ret 20 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, []), (2, [2, 3]), (15, [])],
  outCert :=
    [(0, [0, 1]), (1, [2, 3]), (2, [6, 8]), (15, [])]
}

def helperCertSpec_2 : FuncCertSpec :=
{
  func := optProg.helpers[2]!,
  locs :=
    [(0, .stack (-8)), (1, .reg {
      idx := 2 }), (2, .stack (-40)), (3, .stack (-16)), (4, .reg {
      idx := 5 }), (5, .stack (-24)), (6, .reg {
      idx := 7 }), (7, .reg {
      idx := 5 }), (13, .reg {
      idx := 7 }), (14, .reg {
      idx := 8 }), (15, .reg {
      idx := 7 }), (18, .reg {
      idx := 9 }), (20, .stack (-32)), (21, .imm 4294967295), (22, .reg {
      idx := 4 }), (24, .reg {
      idx := 6 }), (25, .reg {
      idx := 1 }), (26, .reg {
      idx := 3 }), (27, .reg {
      idx := 5 }), (28, .reg {
      idx := 4 }), (29, .reg {
      idx := 1 }), (30, .stack (-48)), (31, .stack (-56)), (32, .stack (-64)), (33, .reg {
      idx := 4 }), (34, .reg {
      idx := 1 }), (35, .reg {
      idx := 6 }), (36, .reg {
      idx := 3 }), (37, .reg {
      idx := 3 }), (38, .reg {
      idx := 6 }), (39, .reg {
      idx := 6 }), (40, .reg {
      idx := 3 }), (41, .reg {
      idx := 6 }), (42, .reg {
      idx := 1 }), (45, .reg {
      idx := 1 }), (48, .reg {
      idx := 8 }), (60, .reg {
      idx := 1 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16],
      term := .jmp 1 #[6, 7] }, {
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 24 #[13] 4 #[] }, {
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
      id := 9, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 10, params := #[], stmts := #[.binOp (.mul64) 45 1 18], term := .brCmp (.ugt) 45 3 11 #[] 12 #[] },
      {
      id := 11, params := #[], stmts := #[], term := .jmp 2 #[13] }, {
      id := 12, params := #[], stmts := #[], term := .jmp 2 #[18] }, {
      id := 8, params := #[], stmts := #[], term := .jmp 2 #[18] }, {
      id := 2, params := #[15], stmts := #[.binImm (.rsh64) 48 14 1], term := .jmp 1 #[15, 48] }, {
      id := 24, params := #[60], stmts := #[], term := .ret 60 }],
  totalStackBytes := 64,
  spillCount := 8,
  usesScratch := true,
  inCert :=
    [(0, []), (1, [0, 1, 2, 3, 5]), (4, [0, 1, 2, 3, 5, 13, 14]), (5, [0, 1, 2, 3, 5, 13, 14]), (6, [0, 1, 2,
    18, 3, 5, 13, 14]), (7, [0, 1, 18, 2, 3, 5, 42, 13, 14]), (9, [0, 1, 2, 3, 5, 13, 14]), (10, [0, 1, 2, 18,
    3, 5, 13, 14]), (11, [0, 1, 2, 3, 5, 13, 14]), (12, [0, 1, 2, 18, 3, 5, 14]), (8, [0, 1, 2, 18, 3, 5, 14]),
    (2, [0, 1, 2, 3, 5, 14]), (24, [])],
  outCert :=
    [(0, [0, 1, 2, 3, 5, 6, 7]), (1, [0, 1, 2, 3, 5, 13, 14]), (4, [0, 1, 18, 2, 3, 5, 13, 14]), (5, [0, 1, 2,
    3, 5, 13, 14]), (6, [0, 1, 2, 18, 3, 5, 42, 13, 14]), (7, [0, 1, 2, 18, 3, 5, 13, 14]), (9, [0, 1, 2, 3, 5,
    13, 14]), (10, [0, 1, 2, 18, 3, 5, 13, 14]), (11, [0, 1, 2, 3, 5, 13, 14]), (12, [0, 1, 2, 18, 3, 5, 14]),
    (8, [0, 1, 2, 18, 3, 5, 14]), (2, [0, 48, 1, 2, 3, 5, 15]), (24, [])]
}

def helperCertSpec_3 : FuncCertSpec :=
{
  func := optProg.helpers[3]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (2, .reg {
      idx := 3 }), (3, .reg {
      idx := 4 }), (4, .reg {
      idx := 5 }), (7, .reg {
      idx := 3 }), (11, .imm 1), (14, .reg {
      idx := 6 }), (15, .reg {
      idx := 6 }), (16, .reg {
      idx := 6 }), (17, .reg {
      idx := 6 }), (20, .reg {
      idx := 3 }), (22, .imm 0)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 14 7 3, .binImm (.add64) 15 14 208,
      .binOp (.add64) 16 0 15, .load (.b8) 17 16 0], term := .brCmp (.ne) 17 1 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 20 7 1], term := .jmp 1 #[20] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 22 0], term := .ret 22 }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 8 201, .constImm 11 1], term := .ret 11 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0, 1, 3, 4]), (3, [0, 1, 3, 4, 7]), (4, [0, 1, 3, 4, 7]), (5, [4]), (2, [4])],
  outCert :=
    [(0, [0, 1, 2, 3, 4]), (1, [0, 1, 3, 4, 7]), (3, [0, 1, 3, 4, 7]), (4, [0, 1, 3, 4, 20]), (5, []), (2, [])]
}

def helperCertSpec_4 : FuncCertSpec :=
{
  func := optProg.helpers[4]!,
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (2, .reg {
      idx := 3 }), (3, .stack (-16)), (4, .imm 4294967295), (5, .reg {
      idx := 6 }), (6, .imm 32), (8, .reg {
      idx := 2 }), (15, .reg {
      idx := 2 }), (16, .reg {
      idx := 1 }), (30, .reg {
      idx := 4 }), (45, .reg {
      idx := 4 }), (46, .reg {
      idx := 8 }), (56, .reg {
      idx := 1 }), (57, .reg {
      idx := 7 }), (58, .reg {
      idx := 2 }), (59, .reg {
      idx := 8 }), (60, .reg {
      idx := 6 }), (61, .reg {
      idx := 7 }), (62, .reg {
      idx := 1 }), (63, .reg {
      idx := 2 }), (64, .reg {
      idx := 9 }), (65, .reg {
      idx := 2 }), (66, .reg {
      idx := 9 }), (67, .reg {
      idx := 2 }), (68, .reg {
      idx := 8 }), (69, .reg {
      idx := 5 }), (70, .stack (-24)), (73, .reg {
      idx := 1 }), (74, .reg {
      idx := 6 }), (75, .reg {
      idx := 1 }), (76, .reg {
      idx := 7 }), (77, .reg {
      idx := 1 }), (78, .reg {
      idx := 2 }), (79, .reg {
      idx := 1 }), (80, .imm 0), (81, .reg {
      idx := 2 }), (82, .reg {
      idx := 6 }), (83, .reg {
      idx := 2 }), (84, .reg {
      idx := 6 }), (85, .reg {
      idx := 2 }), (86, .reg {
      idx := 6 }), (87, .reg {
      idx := 2 }), (88, .reg {
      idx := 6 }), (89, .reg {
      idx := 2 }), (90, .reg {
      idx := 6 }), (91, .reg {
      idx := 2 }), (92, .reg {
      idx := 6 }), (95, .imm 103079215104), (96, .imm 1), (97, .imm 4294967296), (99, .reg {
      idx := 2 }), (100, .reg {
      idx := 1 }), (101, .reg {
      idx := 1 }), (102, .imm 0), (103, .imm 0), (104, .imm 281474976710656), (107, .reg {
      idx := 2 }), (108, .reg {
      idx := 6 }), (109, .imm 72057594037927936), (112, .reg {
      idx := 2 }), (113, .reg {
      idx := 6 }), (114, .imm 1152921504606846976), (117, .reg {
      idx := 2 }), (118, .reg {
      idx := 6 }), (119, .imm 4611686018427387904), (122, .reg {
      idx := 2 }), (123, .reg {
      idx := 6 }), (124, .imm 9223372036854775808), (127, .reg {
      idx := 2 }), (128, .reg {
      idx := 6 }), (130, .reg {
      idx := 5 }), (131, .imm 64), (132, .reg {
      idx := 7 }), (133, .reg {
      idx := 7 }), (134, .reg {
      idx := 5 }), (135, .stack (-8)), (136, .reg {
      idx := 7 }), (137, .reg {
      idx := 9 }), (138, .reg {
      idx := 2 }), (139, .stack (-8)), (140, .imm 4294967296), (141, .reg {
      idx := 4 }), (142, .reg {
      idx := 5 }), (143, .imm 0), (144, .reg {
      idx := 8 }), (145, .reg {
      idx := 5 }), (147, .reg {
      idx := 5 }), (148, .stack (-32)), (149, .reg {
      idx := 5 }), (152, .reg {
      idx := 4 }), (153, .reg {
      idx := 8 }), (156, .reg {
      idx := 8 }), (157, .reg {
      idx := 8 }), (158, .reg {
      idx := 5 }), (161, .reg {
      idx := 4 }), (162, .reg {
      idx := 1 }), (163, .reg {
      idx := 1 }), (164, .reg {
      idx := 2 }), (165, .reg {
      idx := 1 }), (166, .imm 4294967296), (167, .reg {
      idx := 2 }), (168, .reg {
      idx := 2 }), (169, .imm 0), (170, .reg {
      idx := 1 }), (171, .reg {
      idx := 5 }), (173, .reg {
      idx := 6 }), (174, .reg {
      idx := 6 }), (175, .reg {
      idx := 5 }), (178, .reg {
      idx := 2 }), (179, .reg {
      idx := 1 }), (182, .reg {
      idx := 1 }), (183, .reg {
      idx := 1 }), (184, .reg {
      idx := 5 }), (187, .reg {
      idx := 2 }), (188, .reg {
      idx := 4 }), (189, .reg {
      idx := 4 }), (190, .imm 0)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.constImm 4 4294967295, .binOp (.and64) 5 0 4, .constImm 6 32,
      .binImm (.rsh64) 56 0 32, .binOp (.and64) 57 1 4, .binImm (.rsh64) 58 1 32, .binOp (.mul64) 59 5 57,
      .binOp (.mul64) 60 5 58, .binOp (.mul64) 61 56 57, .binOp (.mul64) 62 56 58, .binImm (.rsh64) 63 59 32,
      .binOp (.and64) 64 60 4, .binOp (.add64) 65 63 64, .binOp (.and64) 66 61 4, .binOp (.add64) 67 65 66,
      .binOp (.and64) 68 59 4, .binImm (.lsh64) 69 67 32, .binOp (.or64) 70 68 69, .binImm (.rsh64) 74 60 32,
      .binOp (.add64) 75 62 74, .binImm (.rsh64) 76 61 32, .binOp (.add64) 77 75 76, .binImm (.rsh64) 78 67 32,
      .binOp (.add64) 79 77 78, .constImm 80 0], term := .brCmpImm (.ne) 79 0 16 #[] 17 #[] }, {
      id := 16, params := #[], stmts := #[], term := .brCmp (.uge) 79 2 18 #[] 19 #[] }, {
      id := 19, params := #[], stmts := #[.constImm 97 4294967296], term := .brCmp (.uge) 2 97 20 #[] 21 #[] },
      {
      id := 20, params := #[], stmts := #[], term := .jmp 15 #[80, 2] }, {
      id := 21, params := #[], stmts := #[.binImm (.lsh64) 99 2 32], term := .jmp 15 #[6, 99] }, {
      id := 15, params := #[91, 92], stmts := #[.constImm 104 281474976710656],
      term := .brCmp (.uge) 92 104 25 #[] 26 #[] }, {
      id := 25, params := #[], stmts := #[], term := .jmp 14 #[91, 92] }, {
      id := 26, params := #[], stmts := #[.binImm (.add64) 107 91 16, .binImm (.lsh64) 108 92 16],
      term := .jmp 14 #[107, 108] }, {
      id := 14, params := #[89, 90], stmts := #[.constImm 109 72057594037927936],
      term := .brCmp (.uge) 90 109 27 #[] 28 #[] }, {
      id := 27, params := #[], stmts := #[], term := .jmp 13 #[89, 90] }, {
      id := 28, params := #[], stmts := #[.binImm (.add64) 112 89 8, .binImm (.lsh64) 113 90 8],
      term := .jmp 13 #[112, 113] }, {
      id := 13, params := #[87, 88], stmts := #[.constImm 114 1152921504606846976],
      term := .brCmp (.uge) 88 114 29 #[] 30 #[] }, {
      id := 29, params := #[], stmts := #[], term := .jmp 12 #[87, 88] }, {
      id := 30, params := #[], stmts := #[.binImm (.add64) 117 87 4, .binImm (.lsh64) 118 88 4],
      term := .jmp 12 #[117, 118] }, {
      id := 12, params := #[85, 86], stmts := #[.constImm 119 4611686018427387904],
      term := .brCmp (.uge) 86 119 31 #[] 32 #[] }, {
      id := 31, params := #[], stmts := #[], term := .jmp 11 #[85, 86] }, {
      id := 32, params := #[], stmts := #[.binImm (.add64) 122 85 2, .binImm (.lsh64) 123 86 2],
      term := .jmp 11 #[122, 123] }, {
      id := 11, params := #[83, 84], stmts := #[.constImm 124 9223372036854775808],
      term := .brCmp (.uge) 84 124 33 #[] 34 #[] }, {
      id := 33, params := #[], stmts := #[], term := .jmp 10 #[83, 84] }, {
      id := 34, params := #[], stmts := #[.binImm (.add64) 127 83 1, .binImm (.lsh64) 128 84 1],
      term := .jmp 10 #[127, 128] }, {
      id := 10, params := #[81, 82], stmts := #[], term := .brCmpImm (.ne) 81 0 35 #[] 36 #[] }, {
      id := 35, params := #[], stmts := #[.binOp (.lsh64) 130 79 81, .constImm 131 64,
      .binOp (.sub64) 132 131 81, .binOp (.rsh64) 133 70 132, .binOp (.or64) 134 130 133],
      term := .jmp 9 #[134] }, {
      id := 36, params := #[], stmts := #[], term := .jmp 9 #[79] }, {
      id := 9, params := #[73], stmts := #[.binOp (.lsh64) 135 70 81, .binImm (.rsh64) 136 82 32,
      .binOp (.and64) 137 82 4, .binImm (.rsh64) 138 135 32, .binOp (.and64) 139 135 4,
      .constImm 140 4294967296], term := .brCmpImm (.ne) 136 0 37 #[] 38 #[] }, {
      id := 37, params := #[], stmts := #[.binOp (.div64) 142 73 136], term := .jmp 39 #[142] }, {
      id := 38, params := #[], stmts := #[.constImm 143 0], term := .jmp 39 #[143] }, {
      id := 39, params := #[141], stmts := #[], term := .brCmpImm (.ne) 136 0 40 #[] 41 #[] }, {
      id := 40, params := #[], stmts := #[.binOp (.mod64) 145 73 136], term := .jmp 42 #[145] }, {
      id := 41, params := #[], stmts := #[], term := .jmp 42 #[73] }, {
      id := 42, params := #[144], stmts := #[], term := .brCmp (.ugt) 140 141 43 #[] 8 #[] }, {
      id := 43, params := #[], stmts := #[.binImm (.lsh64) 147 144 32, .binOp (.add64) 148 147 138,
      .binOp (.mul64) 149 141 137], term := .brCmp (.uge) 148 149 45 #[] 8 #[] }, {
      id := 45, params := #[], stmts := #[], term := .jmp 7 #[141, 144] }, {
      id := 8, params := #[], stmts := #[.binImm (.add64) 152 141 (-1), .binOp (.add64) 153 144 136],
      term := .jmp 7 #[152, 153] }, {
      id := 7, params := #[45, 46], stmts := #[], term := .brCmp (.uge) 46 140 47 #[] 48 #[] }, {
      id := 47, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 48, params := #[], stmts := #[], term := .brCmp (.ugt) 140 45 49 #[] 6 #[] }, {
      id := 49, params := #[], stmts := #[.binImm (.lsh64) 156 46 32, .binOp (.add64) 157 156 138,
      .binOp (.mul64) 158 45 137], term := .brCmp (.uge) 157 158 51 #[] 6 #[] }, {
      id := 51, params := #[], stmts := #[], term := .jmp 5 #[45] }, {
      id := 6, params := #[], stmts := #[.binImm (.add64) 161 45 (-1)], term := .jmp 5 #[161] }, {
      id := 5, params := #[30], stmts := #[.binImm (.lsh64) 162 73 32, .binOp (.add64) 163 162 138,
      .binOp (.mul64) 164 30 82, .binOp (.sub64) 165 163 164, .constImm 166 4294967296],
      term := .brCmpImm (.ne) 136 0 53 #[] 54 #[] }, {
      id := 53, params := #[], stmts := #[.binOp (.div64) 168 165 136], term := .jmp 55 #[168] }, {
      id := 54, params := #[], stmts := #[.constImm 169 0], term := .jmp 55 #[169] }, {
      id := 55, params := #[167], stmts := #[], term := .brCmpImm (.ne) 136 0 56 #[] 57 #[] }, {
      id := 56, params := #[], stmts := #[.binOp (.mod64) 171 165 136], term := .jmp 58 #[171] }, {
      id := 57, params := #[], stmts := #[], term := .jmp 58 #[165] }, {
      id := 58, params := #[170], stmts := #[], term := .brCmp (.ugt) 166 167 59 #[] 4 #[] }, {
      id := 59, params := #[], stmts := #[.binImm (.lsh64) 173 170 32, .binOp (.add64) 174 173 139,
      .binOp (.mul64) 175 167 137], term := .brCmp (.uge) 174 175 61 #[] 4 #[] }, {
      id := 61, params := #[], stmts := #[], term := .jmp 3 #[167, 170] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 178 167 (-1), .binOp (.add64) 179 170 136],
      term := .jmp 3 #[178, 179] }, {
      id := 3, params := #[15, 16], stmts := #[], term := .brCmp (.uge) 16 166 63 #[] 64 #[] }, {
      id := 63, params := #[], stmts := #[], term := .jmp 1 #[15] }, {
      id := 64, params := #[], stmts := #[], term := .brCmp (.ugt) 166 15 65 #[] 2 #[] }, {
      id := 65, params := #[], stmts := #[.binImm (.lsh64) 182 16 32, .binOp (.add64) 183 182 139,
      .binOp (.mul64) 184 15 137], term := .brCmp (.uge) 183 184 67 #[] 2 #[] }, {
      id := 67, params := #[], stmts := #[], term := .jmp 1 #[15] }, {
      id := 2, params := #[], stmts := #[.binImm (.add64) 187 15 (-1)], term := .jmp 1 #[187] }, {
      id := 1, params := #[8], stmts := #[.binImm (.lsh64) 188 30 32, .binOp (.or64) 189 188 8,
      .store (.b8) 3 0 189, .constImm 190 0], term := .ret 190 }, {
      id := 18, params := #[], stmts := #[.constImm 95 103079215104, .store (.b8) 3 8 95, .constImm 96 1],
      term := .ret 96 }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 22 #[] 23 #[] }, {
      id := 22, params := #[], stmts := #[.binOp (.div64) 101 70 2], term := .jmp 24 #[101] }, {
      id := 23, params := #[], stmts := #[.constImm 102 0], term := .jmp 24 #[102] }, {
      id := 24, params := #[100], stmts := #[.store (.b8) 3 0 100, .constImm 103 0], term := .ret 103 }],
  totalStackBytes := 32,
  spillCount := 5,
  usesScratch := true,
  inCert :=
    [(0, []), (16, [80, 2, 3, 4, 70, 6, 79]), (19, [80, 2, 3, 4, 70, 6, 79]), (20, [80, 2, 3, 4, 70, 79]), (21,
    [2, 3, 4, 70, 6, 79]), (15, [3, 4, 70, 79]), (25, [3, 4, 70, 91, 92, 79]), (26, [3, 4, 70, 91, 92, 79]),
    (14, [3, 4, 70, 79]), (27, [3, 4, 70, 89, 90, 79]), (28, [3, 4, 70, 89, 90, 79]), (13, [3, 4, 70, 79]), (29,
    [3, 4, 70, 87, 88, 79]), (30, [3, 4, 70, 87, 88, 79]), (12, [3, 4, 70, 79]), (31, [3, 4, 85, 70, 86, 79]),
    (32, [3, 4, 85, 70, 86, 79]), (11, [3, 4, 70, 79]), (33, [3, 83, 4, 84, 70, 79]), (34, [3, 83, 4, 84, 70,
    79]), (10, [3, 4, 70, 79]), (35, [81, 82, 3, 4, 70, 79]), (36, [81, 82, 3, 4, 70, 79]), (9, [81, 82, 3, 4,
    70]), (37, [82, 3, 136, 137, 73, 138, 139, 140]), (38, [82, 3, 136, 137, 73, 138, 139, 140]), (39, [82, 3,
    136, 137, 73, 138, 139, 140]), (40, [82, 3, 136, 137, 73, 138, 139, 140, 141]), (41, [82, 3, 136, 137, 73,
    138, 139, 140, 141]), (42, [82, 3, 136, 73, 137, 138, 139, 140, 141]), (43, [144, 82, 3, 136, 73, 137, 138,
    139, 140, 141]), (45, [144, 82, 3, 136, 137, 73, 138, 139, 140, 141]), (8, [144, 82, 3, 136, 137, 73, 138,
    139, 140, 141]), (7, [82, 3, 136, 137, 73, 138, 139, 140]), (47, [82, 3, 136, 137, 73, 138, 139, 45]), (48,
    [82, 3, 136, 73, 137, 138, 139, 140, 45, 46]), (49, [82, 3, 136, 73, 137, 138, 139, 45, 46]), (51, [82, 3,
    136, 137, 73, 138, 139, 45]), (6, [82, 3, 136, 137, 73, 138, 139, 45]), (5, [82, 3, 136, 137, 73, 138,
    139]), (53, [3, 165, 166, 136, 137, 139, 30]), (54, [3, 165, 166, 136, 137, 139, 30]), (55, [3, 165, 166,
    136, 137, 139, 30]), (56, [3, 165, 166, 167, 136, 137, 139, 30]), (57, [3, 165, 166, 167, 136, 137, 139,
    30]), (58, [3, 166, 167, 136, 137, 139, 30]), (59, [3, 166, 167, 136, 137, 170, 139, 30]), (61, [3, 166,
    167, 137, 170, 139, 30]), (4, [3, 166, 167, 136, 137, 170, 139, 30]), (3, [3, 166, 137, 139, 30]), (63, [3,
    30, 15]), (64, [16, 3, 166, 137, 139, 30, 15]), (65, [16, 3, 137, 139, 30, 15]), (67, [3, 30, 15]), (2, [3,
    30, 15]), (1, [3, 30]), (18, [3]), (17, [2, 3, 70]), (22, [2, 3, 70]), (23, [3]), (24, [3])],
  outCert :=
    [(0, [80, 2, 3, 4, 6, 70, 79]), (16, [80, 2, 3, 4, 6, 70, 79]), (19, [80, 2, 3, 4, 6, 70, 79]), (20, [80, 2,
    3, 4, 70, 79]), (21, [3, 99, 4, 70, 6, 79]), (15, [3, 4, 70, 91, 92, 79]), (25, [3, 4, 70, 91, 92, 79]),
    (26, [3, 4, 70, 107, 108, 79]), (14, [3, 4, 70, 89, 90, 79]), (27, [3, 4, 70, 89, 90, 79]), (28, [112, 113,
    3, 4, 70, 79]), (13, [3, 4, 70, 87, 88, 79]), (29, [3, 4, 70, 87, 88, 79]), (30, [3, 4, 117, 70, 118, 79]),
    (12, [3, 4, 85, 86, 70, 79]), (31, [3, 4, 85, 70, 86, 79]), (32, [3, 4, 70, 122, 123, 79]), (11, [83, 3, 84,
    4, 70, 79]), (33, [3, 83, 4, 84, 70, 79]), (34, [128, 3, 4, 70, 79, 127]), (10, [81, 82, 3, 4, 70, 79]),
    (35, [81, 82, 3, 4, 70, 134]), (36, [81, 82, 3, 4, 70, 79]), (9, [82, 3, 136, 73, 137, 138, 139, 140]), (37,
    [82, 3, 136, 73, 137, 138, 139, 140, 142]), (38, [82, 3, 136, 73, 137, 138, 139, 140, 143]), (39, [82, 3,
    136, 73, 137, 138, 139, 140, 141]), (40, [145, 82, 3, 136, 137, 73, 138, 139, 140, 141]), (41, [82, 3, 136,
    137, 73, 138, 139, 140, 141]), (42, [144, 82, 3, 136, 137, 73, 138, 139, 140, 141]), (43, [144, 82, 3, 136,
    73, 137, 138, 139, 140, 141]), (45, [144, 82, 3, 136, 73, 137, 138, 139, 140, 141]), (8, [82, 3, 136, 152,
    73, 137, 153, 138, 139, 140]), (7, [82, 3, 136, 73, 137, 138, 139, 140, 45, 46]), (47, [82, 3, 136, 73, 137,
    138, 139, 45]), (48, [82, 3, 136, 137, 73, 138, 139, 45, 46]), (49, [82, 3, 136, 73, 137, 138, 139, 45]),
    (51, [82, 3, 136, 73, 137, 138, 139, 45]), (6, [161, 82, 3, 136, 73, 137, 138, 139]), (5, [3, 165, 166, 136,
    137, 139, 30]), (53, [3, 165, 166, 136, 168, 137, 139, 30]), (54, [3, 165, 166, 136, 137, 169, 139, 30]),
    (55, [3, 165, 166, 167, 136, 137, 139, 30]), (56, [3, 166, 167, 136, 137, 139, 171, 30]), (57, [3, 165, 166,
    167, 136, 137, 139, 30]), (58, [3, 166, 167, 136, 137, 170, 139, 30]), (59, [3, 166, 167, 136, 137, 170,
    139, 30]), (61, [3, 166, 167, 137, 170, 139, 30]), (4, [178, 3, 179, 166, 137, 139, 30]), (3, [16, 3, 166,
    137, 139, 30, 15]), (63, [3, 30, 15]), (64, [16, 3, 137, 139, 30, 15]), (65, [3, 30, 15]), (67, [3, 30,
    15]), (2, [3, 187, 30]), (1, []), (18, []), (17, [2, 3, 70]), (22, [3, 101]), (23, [3, 102]), (24, [])]
}

def helperCertSpec_5 : FuncCertSpec :=
{
  func := optProg.helpers[5]!,
  locs :=
    [(0, .reg {
      idx := 6 }), (1, .reg {
      idx := 7 }), (2, .reg {
      idx := 8 }), (3, .reg {
      idx := 9 }), (8, .reg {
      idx := 1 }), (9, .imm 4294967295), (11, .reg {
      idx := 4 }), (12, .reg {
      idx := 1 }), (13, .reg {
      idx := 1 }), (14, .imm 1), (15, .reg {
      idx := 1 }), (16, .imm 0), (17, .reg {
      idx := 6 }), (18, .reg {
      idx := 6 }), (19, .reg {
      idx := 6 }), (20, .imm 0), (21, .imm 0), (22, .imm 0), (23, .imm 0), (24, .imm 103079215104), (25,
      .imm 1)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[], term := .brCmpImm (.ne) 0 0 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ne) 1 0 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.binOp (.or64) 8 0 1, .constImm 9 4294967295],
      term := .brCmp (.ugt) 8 9 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.stackAddr 11 (-16), .call (some 12) "fn_7_" #[0, 1, 2, 11]],
      term := .brCmpImm (.eq) 12 0 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[.loadStack (.b8) 15 (-16), .store (.b8) 3 0 15, .constImm 16 0],
      term := .ret 16 }, {
      id := 10, params := #[], stmts := #[.loadStack (.b8) 13 (-8), .store (.b8) 3 8 13, .constImm 14 1],
      term := .ret 14 }, {
      id := 8, params := #[], stmts := #[.binOp (.mul64) 17 0 1], term := .brCmpImm (.ne) 2 0 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[.binOp (.div64) 19 17 2], term := .jmp 13 #[19] }, {
      id := 12, params := #[], stmts := #[.constImm 20 0], term := .jmp 13 #[20] }, {
      id := 13, params := #[18], stmts := #[.store (.b8) 3 0 18, .constImm 21 0], term := .ret 21 }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 22 0], term := .ret 22 }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 23 0], term := .ret 23 }, {
      id := 2, params := #[], stmts := #[.constImm 24 103079215104, .store (.b8) 3 8 24, .constImm 25 1],
      term := .ret 25 }],
  totalStackBytes := 16,
  spillCount := 0,
  usesScratch := true,
  inCert :=
    [(0, []), (1, [0, 1, 2, 3]), (3, [0, 1, 2, 3]), (5, [0, 1, 2, 3]), (7, [0, 1, 2, 3]), (9, [3]), (10, [3]),
    (8, [0, 1, 2, 3]), (11, [17, 2, 3]), (12, [3]), (13, [3]), (6, [3]), (4, [3]), (2, [3])],
  outCert :=
    [(0, [0, 1, 2, 3]), (1, [0, 1, 2, 3]), (3, [0, 1, 2, 3]), (5, [0, 1, 2, 3]), (7, [3]), (9, []), (10, []),
    (8, [17, 2, 3]), (11, [3, 19]), (12, [3, 20]), (13, []), (6, []), (4, []), (2, [])]
}

end Percolator.Matchers.Proofs.CertBytes
