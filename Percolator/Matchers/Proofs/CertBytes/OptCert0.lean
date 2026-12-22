import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptEntry : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [{
      id := 0, params := #[], stmts := #[.load (.b8) 3 0 0, .constImm 4 8, .binImm (.add64) 5 0 8,
      .call (some 6) "fn_0_" #[5, 3], .load (.b8) 7 6 0, .constImm 8 1, .cmp (.ule) 9 8 7],
      term := .brCmpImm (.ult) 7 1 2 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[.binImm (.add64) 12 6 8, .load (.b1) 13 6 8, .constImm 14 0,
      .cmp (.eq) 15 13 14], term := .brCmpImm (.ne) 13 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 16 1, .cmp (.eq) 17 13 16],
      term := .brCmpImm (.ne) 13 1 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[.constImm 18 2, .cmp (.eq) 19 13 18],
      term := .brCmpImm (.ne) 13 2 8 #[] 9 #[] }, {
      id := 17, params := #[], stmts := #[.constImm 41 0, .cmp (.eq) 42 2 41],
      term := .brCmpImm (.ne) 2 0 18 #[] 19 #[] }], 44, .forwardOpt [(0, []), (2, []), (3, [.isConst 4 8,
      .inRange 4 {
      lo := 8, hi := 8 }, .isConst 4 8, .inRange 4 {
      lo := 8, hi := 8 }]), (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (18, []), (19, []), (8, []), (9, []), (12, []), (13,
      []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 18, 19, 8, 9, 12, 13, 10, 11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [{
      id := 0, params := #[], stmts := #[.load (.b8) 3 0 0, .binImm (.add64) 5 0 8, .call (some 6) "fn_0_" #[5,
      3], .load (.b8) 7 6 0], term := .brCmpImm (.ult) 7 1 2 #[] 3 #[] }, {
      id := 3, params := #[], stmts := #[.load (.b1) 13 6 8], term := .brCmpImm (.ne) 13 0 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 1 6 #[] 7 #[] }, {
      id := 6, params := #[], stmts := #[], term := .brCmpImm (.ne) 13 2 8 #[] 9 #[] }, {
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 18 #[] 19 #[] }], 44, .dce [0, 1, 2, 3,
      5, 6, 7, 10, 11, 13, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
      43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 20 #[2] 19 #[] }, {
      id := 20, params := #[44], stmts := #[], term := .ret 44 }], 45, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [{
      id := 20, params := #[44], stmts := #[], term := .ret 2 }], 45, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (20, [.isAlias 44 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 20, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 20 #[] 19 #[] }, {
      id := 20, params := #[], stmts := #[], term := .ret 2 }], 45, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 21 #[2] 19 #[] }, {
      id := 21, params := #[45], stmts := #[], term := .ret 45 }], 46, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21], [{
      id := 21, params := #[45], stmts := #[], term := .ret 2 }], 46, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (21, [.isAlias 45 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 21, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 21 #[] 19 #[] }, {
      id := 21, params := #[], stmts := #[], term := .ret 2 }], 46, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 22 #[2] 19 #[] }, {
      id := 22, params := #[46], stmts := #[], term := .ret 46 }], 47, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22], [{
      id := 22, params := #[46], stmts := #[], term := .ret 2 }], 47, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (22, [.isAlias 46 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 22, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 22 #[] 19 #[] }, {
      id := 22, params := #[], stmts := #[], term := .ret 2 }], 47, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 23 #[2] 19 #[] }, {
      id := 23, params := #[47], stmts := #[], term := .ret 47 }], 48, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23], [{
      id := 23, params := #[47], stmts := #[], term := .ret 2 }], 48, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (23, [.isAlias 47 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 23, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 23 #[] 19 #[] }, {
      id := 23, params := #[], stmts := #[], term := .ret 2 }], 48, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 24 #[2] 19 #[] }, {
      id := 24, params := #[48], stmts := #[], term := .ret 48 }], 49, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24], [{
      id := 24, params := #[48], stmts := #[], term := .ret 2 }], 49, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (24, [.isAlias 48 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 24, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 24 #[] 19 #[] }, {
      id := 24, params := #[], stmts := #[], term := .ret 2 }], 49, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 25 #[2] 19 #[] }, {
      id := 25, params := #[49], stmts := #[], term := .ret 49 }], 50, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25], [{
      id := 25, params := #[49], stmts := #[], term := .ret 2 }], 50, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (25, [.isAlias 49 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 25, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 25], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 25 #[] 19 #[] }, {
      id := 25, params := #[], stmts := #[], term := .ret 2 }], 50, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 26], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 26 #[2] 19 #[] }, {
      id := 26, params := #[50], stmts := #[], term := .ret 50 }], 51, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 26], [{
      id := 26, params := #[50], stmts := #[], term := .ret 2 }], 51, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (26, [.isAlias 50 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 26, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 26], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 26 #[] 19 #[] }, {
      id := 26, params := #[], stmts := #[], term := .ret 2 }], 51, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 27], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 27 #[2] 19 #[] }, {
      id := 27, params := #[51], stmts := #[], term := .ret 51 }], 52, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 27], [{
      id := 27, params := #[51], stmts := #[], term := .ret 2 }], 52, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (27, [.isAlias 51 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 27, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 27], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 27 #[] 19 #[] }, {
      id := 27, params := #[], stmts := #[], term := .ret 2 }], 52, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 28], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 28 #[2] 19 #[] }, {
      id := 28, params := #[52], stmts := #[], term := .ret 52 }], 53, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 28], [{
      id := 28, params := #[52], stmts := #[], term := .ret 2 }], 53, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (28, [.isAlias 52 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 28, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 28], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 28 #[] 19 #[] }, {
      id := 28, params := #[], stmts := #[], term := .ret 2 }], 53, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 29], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 29 #[2] 19 #[] }, {
      id := 29, params := #[53], stmts := #[], term := .ret 53 }], 54, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 29], [{
      id := 29, params := #[53], stmts := #[], term := .ret 2 }], 54, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (29, [.isAlias 53 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 29, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 29], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 29 #[] 19 #[] }, {
      id := 29, params := #[], stmts := #[], term := .ret 2 }], 54, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 30], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 30 #[2] 19 #[] }, {
      id := 30, params := #[54], stmts := #[], term := .ret 54 }], 55, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 30], [{
      id := 30, params := #[54], stmts := #[], term := .ret 2 }], 55, .forwardOpt [(0, []), (2, []), (3, []),
      (1, [.inRange 1 {
      lo := 0, hi := 1 }]), (4, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (5, []), (16, []), (17, []), (6, [.inRange 13 {
      lo := 0, hi := 255 }, .inRange 13 {
      lo := 0, hi := 255 }]), (7, []), (14, []), (15, []), (30, [.isAlias 54 2]), (19, []), (8, []), (9, []),
      (12, []), (13, []), (10, []), (11, [])] [0, 2, 3, 1, 4, 5, 16, 17, 6, 7, 14, 15, 30, 19, 8, 9, 12, 13, 10,
      11]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 30], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 30 #[] 19 #[] }, {
      id := 30, params := #[], stmts := #[], term := .ret 2 }], 55, .dce [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 20,
      21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 31], [{
      id := 17, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 31 #[2] 19 #[] }, {
      id := 31, params := #[55], stmts := #[], term := .ret 55 }], 56, .cfgCleanup []⟩
  ]

def encOptHelper_0 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2], [{
      id := 0, params := #[], stmts := #[.load (.b1) 1 0 0, .constImm 2 255, .cmp (.eq) 3 1 2],
      term := .brCmpImm (.ne) 1 255 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.constImm 4 8, .binImm (.add64) 5 0 8], term := .ret 5 }, {
      id := 2, params := #[], stmts := #[.constImm 6 80, .binImm (.add64) 7 0 80, .load (.b8) 8 0 80,
      .constImm 9 10343, .binImm (.add64) 10 8 10343, .constImm 11 18446744073709551608,
      .binImm (.and64) 12 10 (-8), .binOp (.add64) 13 0 12], term := .ret 13 }], 14, .forwardOpt [(0, []), (1,
      []), (2, [])] [0, 1, 2]⟩,
    ⟨.dce, [0, 1, 2], [{
      id := 0, params := #[], stmts := #[.load (.b1) 1 0 0], term := .brCmpImm (.ne) 1 255 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.binImm (.add64) 5 0 8], term := .ret 5 }, {
      id := 2, params := #[], stmts := #[.load (.b8) 8 0 80, .binImm (.add64) 10 8 10343,
      .binImm (.and64) 12 10 (-8), .binOp (.add64) 13 0 12], term := .ret 13 }], 14, .dce [0, 1, 5, 8, 10, 12,
      13]⟩
  ]

def encOptHelper_1 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3], [{
      id := 1, params := #[2, 3], stmts := #[.constImm 4 0, .cmp (.eq) 5 3 4],
      term := .brCmpImm (.ne) 3 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.call (some 6) "fn_1_" #[2], .constImm 7 1, .binImm (.add64) 8 3 (-1)],
      term := .jmp 1 #[6, 8] }], 9, .forwardOpt [(0, []), (1, []), (2, []), (3, [])] [0, 1, 2, 3]⟩,
    ⟨.dce, [0, 1, 2, 3], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.call (some 6) "fn_1_" #[2], .binImm (.add64) 8 3 (-1)],
      term := .jmp 1 #[6, 8] }], 9, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 4 #[2] }, {
      id := 4, params := #[9], stmts := #[], term := .ret 9 }], 10, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4], [{
      id := 4, params := #[9], stmts := #[], term := .ret 2 }], 10, .forwardOpt [(0, []), (1, []), (2, []), (4,
      [.isAlias 9 2])] [0, 1, 2, 4]⟩,
    ⟨.dce, [0, 1, 2, 4], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 4 #[] }, {
      id := 4, params := #[], stmts := #[], term := .ret 2 }], 10, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 5], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 5 #[2] }, {
      id := 5, params := #[10], stmts := #[], term := .ret 10 }], 11, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 5], [{
      id := 5, params := #[10], stmts := #[], term := .ret 2 }], 11, .forwardOpt [(0, []), (1, []), (2, []), (5,
      [.isAlias 10 2])] [0, 1, 2, 5]⟩,
    ⟨.dce, [0, 1, 2, 5], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 5 #[] }, {
      id := 5, params := #[], stmts := #[], term := .ret 2 }], 11, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 6], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 6 #[2] }, {
      id := 6, params := #[11], stmts := #[], term := .ret 11 }], 12, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 6], [{
      id := 6, params := #[11], stmts := #[], term := .ret 2 }], 12, .forwardOpt [(0, []), (1, []), (2, []), (6,
      [.isAlias 11 2])] [0, 1, 2, 6]⟩,
    ⟨.dce, [0, 1, 2, 6], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 6 #[] }, {
      id := 6, params := #[], stmts := #[], term := .ret 2 }], 12, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 7], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 7 #[2] }, {
      id := 7, params := #[12], stmts := #[], term := .ret 12 }], 13, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 7], [{
      id := 7, params := #[12], stmts := #[], term := .ret 2 }], 13, .forwardOpt [(0, []), (1, []), (2, []), (7,
      [.isAlias 12 2])] [0, 1, 2, 7]⟩,
    ⟨.dce, [0, 1, 2, 7], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 7 #[] }, {
      id := 7, params := #[], stmts := #[], term := .ret 2 }], 13, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 8], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 8 #[2] }, {
      id := 8, params := #[13], stmts := #[], term := .ret 13 }], 14, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 8], [{
      id := 8, params := #[13], stmts := #[], term := .ret 2 }], 14, .forwardOpt [(0, []), (1, []), (2, []), (8,
      [.isAlias 13 2])] [0, 1, 2, 8]⟩,
    ⟨.dce, [0, 1, 2, 8], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[], term := .ret 2 }], 14, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 9], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 9 #[2] }, {
      id := 9, params := #[14], stmts := #[], term := .ret 14 }], 15, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 9], [{
      id := 9, params := #[14], stmts := #[], term := .ret 2 }], 15, .forwardOpt [(0, []), (1, []), (2, []), (9,
      [.isAlias 14 2])] [0, 1, 2, 9]⟩,
    ⟨.dce, [0, 1, 2, 9], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 9 #[] }, {
      id := 9, params := #[], stmts := #[], term := .ret 2 }], 15, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 10], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 10 #[2] }, {
      id := 10, params := #[15], stmts := #[], term := .ret 15 }], 16, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 10], [{
      id := 10, params := #[15], stmts := #[], term := .ret 2 }], 16, .forwardOpt [(0, []), (1, []), (2, []),
      (10, [.isAlias 15 2])] [0, 1, 2, 10]⟩,
    ⟨.dce, [0, 1, 2, 10], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 10 #[] }, {
      id := 10, params := #[], stmts := #[], term := .ret 2 }], 16, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 11], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 11 #[2] }, {
      id := 11, params := #[16], stmts := #[], term := .ret 16 }], 17, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 11], [{
      id := 11, params := #[16], stmts := #[], term := .ret 2 }], 17, .forwardOpt [(0, []), (1, []), (2, []),
      (11, [.isAlias 16 2])] [0, 1, 2, 11]⟩,
    ⟨.dce, [0, 1, 2, 11], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 11 #[] }, {
      id := 11, params := #[], stmts := #[], term := .ret 2 }], 17, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 12], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 12 #[2] }, {
      id := 12, params := #[17], stmts := #[], term := .ret 17 }], 18, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 12], [{
      id := 12, params := #[17], stmts := #[], term := .ret 2 }], 18, .forwardOpt [(0, []), (1, []), (2, []),
      (12, [.isAlias 17 2])] [0, 1, 2, 12]⟩,
    ⟨.dce, [0, 1, 2, 12], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 12 #[] }, {
      id := 12, params := #[], stmts := #[], term := .ret 2 }], 18, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 13], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 13 #[2] }, {
      id := 13, params := #[18], stmts := #[], term := .ret 18 }], 19, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 13], [{
      id := 13, params := #[18], stmts := #[], term := .ret 2 }], 19, .forwardOpt [(0, []), (1, []), (2, []),
      (13, [.isAlias 18 2])] [0, 1, 2, 13]⟩,
    ⟨.dce, [0, 1, 2, 13], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 13 #[] }, {
      id := 13, params := #[], stmts := #[], term := .ret 2 }], 19, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 14], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 14 #[2] }, {
      id := 14, params := #[19], stmts := #[], term := .ret 19 }], 20, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 14], [{
      id := 14, params := #[19], stmts := #[], term := .ret 2 }], 20, .forwardOpt [(0, []), (1, []), (2, []),
      (14, [.isAlias 19 2])] [0, 1, 2, 14]⟩,
    ⟨.dce, [0, 1, 2, 14], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 14 #[] }, {
      id := 14, params := #[], stmts := #[], term := .ret 2 }], 20, .dce [0, 1, 2, 3, 6, 8]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 15], [{
      id := 1, params := #[2, 3], stmts := #[], term := .brCmpImm (.ne) 3 0 2 #[] 15 #[2] }, {
      id := 15, params := #[20], stmts := #[], term := .ret 20 }], 21, .cfgCleanup []⟩
  ]

def encOptHelper_2 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [{
      id := 1, params := #[8, 9, 10, 11, 12, 13, 14], stmts := #[.constImm 16 0, .cmp (.ult) 17 16 14],
      term := .brCmpImm (.ule) 14 0 3 #[] 4 #[] }, {
      id := 2, params := #[15], stmts := #[.constImm 47 1, .binImm (.rsh64) 48 14 1], term := .jmp 1 #[0, 1, 2,
      3, 5, 15, 48] }, {
      id := 4, params := #[], stmts := #[.binOp (.add64) 18 13 14, .cmp (.ule) 19 18 5],
      term := .brCmp (.ugt) 18 5 5 #[] 6 #[] }, {
      id := 6, params := #[], stmts := #[.binOp (.mul64) 20 0 18, .constImm 21 4294967295,
      .binOp (.and64) 22 1 21, .constImm 23 32, .binImm (.rsh64) 24 1 32, .binOp (.and64) 25 18 21,
      .binImm (.rsh64) 26 18 32, .binOp (.mul64) 27 22 25, .binOp (.mul64) 28 22 26, .binOp (.mul64) 29 24 25,
      .binImm (.rsh64) 30 27 32, .binOp (.and64) 31 28 21, .binOp (.and64) 32 29 21, .binImm (.rsh64) 33 28 32,
      .binImm (.rsh64) 34 29 32, .binOp (.mul64) 35 24 26, .binOp (.add64) 36 30 31, .binOp (.add64) 37 36 32,
      .binOp (.add64) 38 35 33, .binOp (.add64) 39 38 34, .binImm (.rsh64) 40 37 32, .binOp (.add64) 41 39 40,
      .binOp (.add64) 42 20 41, .cmp (.ult) 43 42 2], term := .brCmp (.uge) 42 2 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[.cmp (.eq) 44 42 2], term := .brCmp (.ne) 42 2 9 #[] 10 #[] }, {
      id := 10, params := #[], stmts := #[.binOp (.mul64) 45 1 18, .cmp (.ule) 46 45 3],
      term := .brCmp (.ugt) 45 3 11 #[] 12 #[] }], 49, .forwardOpt [(0, []), (1, [.isAlias 8 0, .isAlias 9 1,
      .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (3, []), (4, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2,
      .isAlias 11 3, .isAlias 12 5]), (5, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3,
      .isAlias 12 5]), (6, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (2,
      [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (7, [.isAlias 8 0,
      .isAlias 9 1, .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (8, [.isAlias 8 0, .isAlias 9 1,
      .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (9, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2,
      .isAlias 11 3, .isAlias 12 5]), (10, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3,
      .isAlias 12 5]), (11, [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3, .isAlias 12 5]), (12,
      [.isAlias 8 0, .isAlias 9 1, .isAlias 10 2, .isAlias 11 3, .isAlias 12 5])] [0, 1, 3, 4, 5, 6, 2, 7, 8, 9,
      10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [{
      id := 0, params := #[], stmts := #[.load (.b8) 5 4 0, .load (.b8) 6 4 8, .load (.b8) 7 4 16],
      term := .jmp 1 #[6, 7] }, {
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 3 #[] 4 #[] }, {
      id := 2, params := #[15], stmts := #[.binImm (.rsh64) 48 14 1], term := .jmp 1 #[15, 48] }, {
      id := 4, params := #[], stmts := #[.binOp (.add64) 18 13 14], term := .brCmp (.ugt) 18 5 5 #[] 6 #[] }, {
      id := 6, params := #[], stmts := #[.binOp (.mul64) 20 0 18, .constImm 21 4294967295,
      .binOp (.and64) 22 1 21, .binImm (.rsh64) 24 1 32, .binOp (.and64) 25 18 21, .binImm (.rsh64) 26 18 32,
      .binOp (.mul64) 27 22 25, .binOp (.mul64) 28 22 26, .binOp (.mul64) 29 24 25, .binImm (.rsh64) 30 27 32,
      .binOp (.and64) 31 28 21, .binOp (.and64) 32 29 21, .binImm (.rsh64) 33 28 32, .binImm (.rsh64) 34 29 32,
      .binOp (.mul64) 35 24 26, .binOp (.add64) 36 30 31, .binOp (.add64) 37 36 32, .binOp (.add64) 38 35 33,
      .binOp (.add64) 39 38 34, .binImm (.rsh64) 40 37 32, .binOp (.add64) 41 39 40, .binOp (.add64) 42 20 41],
      term := .brCmp (.uge) 42 2 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[], term := .brCmp (.ne) 42 2 9 #[] 10 #[] }, {
      id := 10, params := #[], stmts := #[.binOp (.mul64) 45 1 18], term := .brCmp (.ugt) 45 3 11 #[] 12 #[] }],
      49, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
      35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 13 #[13] 4 #[] }, {
      id := 13, params := #[49], stmts := #[], term := .ret 49 }], 50, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [{
      id := 13, params := #[49], stmts := #[], term := .ret 13 }], 50, .forwardOpt [(0, []), (1, []), (13,
      [.isAlias 49 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 13, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 13 #[] 4 #[] }, {
      id := 13, params := #[], stmts := #[], term := .ret 13 }], 50, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 14 #[13] 4 #[] }, {
      id := 14, params := #[50], stmts := #[], term := .ret 50 }], 51, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [{
      id := 14, params := #[50], stmts := #[], term := .ret 13 }], 51, .forwardOpt [(0, []), (1, []), (14,
      [.isAlias 50 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 14, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 14 #[] 4 #[] }, {
      id := 14, params := #[], stmts := #[], term := .ret 13 }], 51, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 15 #[13] 4 #[] }, {
      id := 15, params := #[51], stmts := #[], term := .ret 51 }], 52, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15], [{
      id := 15, params := #[51], stmts := #[], term := .ret 13 }], 52, .forwardOpt [(0, []), (1, []), (15,
      [.isAlias 51 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 15, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 15 #[] 4 #[] }, {
      id := 15, params := #[], stmts := #[], term := .ret 13 }], 52, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 16 #[13] 4 #[] }, {
      id := 16, params := #[52], stmts := #[], term := .ret 52 }], 53, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16], [{
      id := 16, params := #[52], stmts := #[], term := .ret 13 }], 53, .forwardOpt [(0, []), (1, []), (16,
      [.isAlias 52 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 16, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 16 #[] 4 #[] }, {
      id := 16, params := #[], stmts := #[], term := .ret 13 }], 53, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 17 #[13] 4 #[] }, {
      id := 17, params := #[53], stmts := #[], term := .ret 53 }], 54, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17], [{
      id := 17, params := #[53], stmts := #[], term := .ret 13 }], 54, .forwardOpt [(0, []), (1, []), (17,
      [.isAlias 53 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 17, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 17 #[] 4 #[] }, {
      id := 17, params := #[], stmts := #[], term := .ret 13 }], 54, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 18 #[13] 4 #[] }, {
      id := 18, params := #[54], stmts := #[], term := .ret 54 }], 55, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18], [{
      id := 18, params := #[54], stmts := #[], term := .ret 13 }], 55, .forwardOpt [(0, []), (1, []), (18,
      [.isAlias 54 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 18, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 18 #[] 4 #[] }, {
      id := 18, params := #[], stmts := #[], term := .ret 13 }], 55, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 19 #[13] 4 #[] }, {
      id := 19, params := #[55], stmts := #[], term := .ret 55 }], 56, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19], [{
      id := 19, params := #[55], stmts := #[], term := .ret 13 }], 56, .forwardOpt [(0, []), (1, []), (19,
      [.isAlias 55 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 19, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 19 #[] 4 #[] }, {
      id := 19, params := #[], stmts := #[], term := .ret 13 }], 56, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 20 #[13] 4 #[] }, {
      id := 20, params := #[56], stmts := #[], term := .ret 56 }], 57, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20], [{
      id := 20, params := #[56], stmts := #[], term := .ret 13 }], 57, .forwardOpt [(0, []), (1, []), (20,
      [.isAlias 56 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 20, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 20 #[] 4 #[] }, {
      id := 20, params := #[], stmts := #[], term := .ret 13 }], 57, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 21 #[13] 4 #[] }, {
      id := 21, params := #[57], stmts := #[], term := .ret 57 }], 58, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21], [{
      id := 21, params := #[57], stmts := #[], term := .ret 13 }], 58, .forwardOpt [(0, []), (1, []), (21,
      [.isAlias 57 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 21, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 21 #[] 4 #[] }, {
      id := 21, params := #[], stmts := #[], term := .ret 13 }], 58, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 22 #[13] 4 #[] }, {
      id := 22, params := #[58], stmts := #[], term := .ret 58 }], 59, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22], [{
      id := 22, params := #[58], stmts := #[], term := .ret 13 }], 59, .forwardOpt [(0, []), (1, []), (22,
      [.isAlias 58 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 22, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 22 #[] 4 #[] }, {
      id := 22, params := #[], stmts := #[], term := .ret 13 }], 59, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 23 #[13] 4 #[] }, {
      id := 23, params := #[59], stmts := #[], term := .ret 59 }], 60, .cfgCleanup []⟩,
    ⟨.forwardOpt, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23], [{
      id := 23, params := #[59], stmts := #[], term := .ret 13 }], 60, .forwardOpt [(0, []), (1, []), (23,
      [.isAlias 59 13]), (4, []), (5, []), (6, []), (2, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12,
      [])] [0, 1, 23, 4, 5, 6, 2, 7, 8, 9, 10, 11, 12]⟩,
    ⟨.dce, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 23 #[] 4 #[] }, {
      id := 23, params := #[], stmts := #[], term := .ret 13 }], 60, .dce [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15,
      18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48]⟩,
    ⟨.cfgCleanup, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24], [{
      id := 1, params := #[13, 14], stmts := #[], term := .brCmpImm (.ule) 14 0 24 #[13] 4 #[] }, {
      id := 24, params := #[60], stmts := #[], term := .ret 60 }], 61, .cfgCleanup []⟩
  ]

def encOptHelper_3 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5], [{
      id := 1, params := #[5, 6, 7, 8], stmts := #[.cmp (.ult) 9 7 3], term := .brCmp (.uge) 7 3 2 #[] 3 #[] },
      {
      id := 2, params := #[], stmts := #[.constImm 10 201, .storeImm (.b8) 4 8 201, .constImm 11 1],
      term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.constImm 12 208, .constImm 13 3, .binImm (.lsh64) 14 7 3,
      .binOp (.add64) 15 14 12, .binOp (.add64) 16 0 15, .load (.b8) 17 16 0, .cmp (.eq) 18 17 1],
      term := .brCmp (.ne) 17 1 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.constImm 19 1, .binImm (.add64) 20 7 1], term := .jmp 1 #[0, 1, 20,
      3] }, {
      id := 5, params := #[], stmts := #[.constImm 21 0, .storeImm (.b8) 4 0 0, .constImm 22 0],
      term := .ret 22 }], 23, .forwardOpt [(0, []), (1, [.isAlias 5 0, .isAlias 6 1, .isAlias 8 3]), (2, []),
      (3, [.isAlias 5 0, .isAlias 6 1, .isAlias 8 3]), (4, [.isAlias 5 0, .isAlias 6 1, .isAlias 8 3]), (5,
      [])] [0, 1, 2, 3, 4, 5]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5], [{
      id := 0, params := #[], stmts := #[], term := .jmp 1 #[2] }, {
      id := 1, params := #[7], stmts := #[], term := .brCmp (.uge) 7 3 2 #[] 3 #[] }, {
      id := 2, params := #[], stmts := #[.storeImm (.b8) 4 8 201, .constImm 11 1], term := .ret 11 }, {
      id := 3, params := #[], stmts := #[.constImm 12 208, .binImm (.lsh64) 14 7 3, .binOp (.add64) 15 14 12,
      .binOp (.add64) 16 0 15, .load (.b8) 17 16 0], term := .brCmp (.ne) 17 1 4 #[] 5 #[] }, {
      id := 4, params := #[], stmts := #[.binImm (.add64) 20 7 1], term := .jmp 1 #[20] }, {
      id := 5, params := #[], stmts := #[.storeImm (.b8) 4 0 0, .constImm 22 0], term := .ret 22 }], 23,
      .dce [0, 1, 2, 3, 4, 7, 11, 12, 14, 15, 16, 17, 20, 22]⟩,
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5], [{
      id := 3, params := #[], stmts := #[.constImm 12 208, .binImm (.lsh64) 14 7 3, .binImm (.add64) 15 14 208,
      .binOp (.add64) 16 0 15, .load (.b8) 17 16 0], term := .brCmp (.ne) 17 1 4 #[] 5 #[] }], 23,
      .forwardOpt [(0, []), (1, []), (2, []), (3, []), (4, []), (5, [])] [0, 1, 2, 3, 4, 5]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5], [{
      id := 3, params := #[], stmts := #[.binImm (.lsh64) 14 7 3, .binImm (.add64) 15 14 208,
      .binOp (.add64) 16 0 15, .load (.b8) 17 16 0], term := .brCmp (.ne) 17 1 4 #[] 5 #[] }], 23, .dce [0, 1,
      2, 3, 4, 7, 11, 14, 15, 16, 17, 20, 22]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
