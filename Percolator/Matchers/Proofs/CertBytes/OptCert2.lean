import Percolator.Matchers.Proofs.CertBytes.OptCertBase

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.SBPF LeanSVM.Compiler.OptimizeProofs

def encOptHelper_5 : List EncOptStep :=
  [
    ⟨.forwardOpt, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [{
      id := 0, params := #[], stmts := #[.constImm 4 0, .cmp (.eq) 5 2 4],
      term := .brCmpImm (.ne) 2 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.cmp (.eq) 6 0 4], term := .brCmpImm (.ne) 0 0 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.cmp (.eq) 7 1 4], term := .brCmpImm (.ne) 1 0 5 #[] 6 #[] }, {
      id := 4, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 23 0], term := .ret 23 }, {
      id := 5, params := #[], stmts := #[.binOp (.or64) 8 0 1, .constImm 9 4294967295, .cmp (.ule) 10 8 9],
      term := .brCmp (.ugt) 8 9 7 #[] 8 #[] }, {
      id := 6, params := #[], stmts := #[.storeImm (.b8) 3 0 0, .constImm 22 0], term := .ret 22 }], 26,
      .forwardOpt [(0, []), (1, [.isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }, .isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }]), (2, []), (3, [.isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }, .isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }]), (4, [.isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }, .isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }]), (5, []), (6, [.isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }, .isConst 4 0, .inRange 4 {
      lo := 0, hi := 0 }]), (7, []), (8, []), (9, []), (10, []), (11, [.inRange 17 {
      lo := 0, hi := 18446744073709551615 }, .inRange 17 {
      lo := 0, hi := 18446744073709551615 }]), (12, []), (13, [])] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
      13]⟩,
    ⟨.dce, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [{
      id := 0, params := #[], stmts := #[], term := .brCmpImm (.ne) 2 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[], term := .brCmpImm (.ne) 0 0 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[], term := .brCmpImm (.ne) 1 0 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[.binOp (.or64) 8 0 1, .constImm 9 4294967295],
      term := .brCmp (.ugt) 8 9 7 #[] 8 #[] }], 26, .dce [0, 1, 2, 3, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      20, 21, 22, 23, 24, 25]⟩
  ]

end Percolator.Matchers.Proofs.CertBytes
