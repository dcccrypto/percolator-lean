import LeanSVM.Compiler.SpillReachability

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability

def spillEntry : SpillFuncCert :=
  {
    blocks := [(0, {
      entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (1, {
      entries := [(1, .range 0 1), (7, .accIxLen), (6, .accWalk false (.atEnd)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (2, {
      entries := [(7, .accIxLen), (6, .accWalk false (.atEnd)), (5, .inputPtr 8 8), (3, .accCount), (0,
      .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (3, {
      entries := [(7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0,
      .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (4, {
      entries := [(13, .range 1 255), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (5, {
      entries := [(13, .const 0), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (6, {
      entries := [(13, .range 1 255), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (7, {
      entries := [(13, .const 1), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (8, {
      entries := [(13, .range 1 255), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (9, {
      entries := [(13, .const 2), (7, .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (10, {
      entries := [(23, .acc0 (.state true)), (22, .stackPtr (-16) 0 (-16) (-16)), (13, .const 2), (7,
      .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)],
      affRels := [], stackSlots := [], boxSlots := [] }), (11, {
      entries := [(23, .range 1 1), (22, .stackPtr (-16) 0 (-16) (-16)), (13, .const 2), (7, .accIxLen), (6,
      .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)], affRels := [],
      stackSlots := [], boxSlots := [] }), (12, {
      entries := [(29, .acc0 (.state true)), (28, .stackPtr (-16) 0 (-16) (-16)), (13, .const 1), (7,
      .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)],
      affRels := [], stackSlots := [], boxSlots := [] }), (13, {
      entries := [(29, .range 1 1), (28, .stackPtr (-16) 0 (-16) (-16)), (13, .const 1), (7, .accIxLen), (6,
      .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)], affRels := [],
      stackSlots := [], boxSlots := [] }), (14, {
      entries := [(35, .acc0 (.state true)), (34, .stackPtr (-16) 0 (-16) (-16)), (13, .const 0), (7,
      .accIxLen), (6, .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)],
      affRels := [], stackSlots := [], boxSlots := [] }), (15, {
      entries := [(35, .range 1 1), (34, .stackPtr (-16) 0 (-16) (-16)), (13, .const 0), (7, .accIxLen), (6,
      .accWalk false (.atEndIx 1)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)], affRels := [],
      stackSlots := [], boxSlots := [] }), (16, {
      entries := [(1, .const 0), (7, .accIxLen), (6, .accWalk false (.atEnd)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (17, {
      entries := [(1, .range 1 1), (7, .accIxLen), (6, .accWalk false (.atEnd)), (5, .inputPtr 8 8), (3,
      .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (19, {
      entries := [(2, .const 0), (1, .range 1 1), (7, .accIxLen), (6, .accWalk false (.atEnd)), (5,
      .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }),
      (31, {
      entries := [(55, .range 1 18446744073709551615), (2, .range 1 18446744073709551615), (1, .range 1 1), (7,
      .accIxLen), (6, .accWalk false (.atEnd)), (5, .inputPtr 8 8), (3, .accCount), (0, .inputPtr 0 0)],
      affRels := [], stackSlots := [], boxSlots := [] })], summary := {
      calleeParams := #[0], calleeEntry := {
        entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] },
        calleeRetVal := .range 0 18446744073709551615, calleeInit := [], calleeWrites := [],
        entryClean := false, preservesAccClean := false }, writtenBlocks := [(10, [(-16, -8)]), (11, [(-8, 0)]),
        (12, [(-16, -8)]), (13, [(-8, 0)]), (14, [(-16, -8)]), (15, [(-8, 0)])], calleeWritesEq0 := [],
        calleeWritesNe0 := [], nonDupParamsEq0 := [], acc0NonDupEq0 := false, boxWrittenBlocks := [],
        calleeBoxWrites := [], calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] }

end Percolator.Matchers.Proofs.CertBytes
