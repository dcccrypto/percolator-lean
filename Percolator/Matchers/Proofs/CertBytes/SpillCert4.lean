import LeanSVM.Compiler.SpillReachability

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability

def spillHelper_9 : String × SpillFuncCert :=
  ("fn_5_",
    {
      blocks := [(0, {
        entries := [(4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (3, .range 1 8), (2, .const 0), (0,
        .callerBox true 10248 (.hdrSafe))], affRels := [], stackSlots := [], boxSlots := [] }), (1, {
        entries := [(7, .range 0 8), (4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (3, .range 1 8), (2,
        .const 0), (0, .callerBox true 10248 (.hdrSafe))], affRels := [], stackSlots := [], boxSlots := [] }),
        (2, {
        entries := [(3, .range 1 8), (7, .range 1 8), (4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2,
        .const 0), (0, .callerBox true 10248 (.hdrSafe))], affRels := [.leReg 3 7], stackSlots := [],
        boxSlots := [] }), (3, {
        entries := [(3, .range 1 8), (7, .range 0 7), (4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2,
        .const 0), (0, .callerBox true 10248 (.hdrSafe))], affRels := [.leReg 7 3], stackSlots := [],
        boxSlots := [] }), (4, {
        entries := [(1, .range 0 18446744073709551615), (17, .range 0 18446744073709551615), (16,
        .callerBox true 9984 (.hdrSafe)), (15, .range 208 264), (14, .range 0 56), (3, .range 1 8), (7,
        .range 0 7), (4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2, .const 0), (0,
        .callerBox true 10248 (.hdrSafe))], affRels := [.addEq 16 0 15, .lin 15 7 8 208, .lin 15 14 1 208,
        .lin 14 7 8 0, .leReg 7 3], stackSlots := [], boxSlots := [] }), (5, {
        entries := [(1, .range 0 18446744073709551615), (17, .range 0 18446744073709551615), (16,
        .callerBox true 9984 (.hdrSafe)), (15, .range 208 264), (14, .range 0 56), (3, .range 1 8), (7,
        .range 0 7), (4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2, .const 0), (0,
        .callerBox true 10248 (.hdrSafe))], affRels := [.addEq 16 0 15, .lin 15 7 8 208, .lin 15 14 1 208,
        .lin 14 7 8 0, .leReg 7 3], stackSlots := [], boxSlots := [] })], summary := {
        calleeParams := #[0, 1, 2, 3, 4], calleeEntry := {
          entries := [(4, .stackPtr (-4112) (-4096) (-4112) (-4112)), (3, .range 1 8), (2, .const 0), (0,
          .callerBox true 10248 (.hdrSafe))], affRels := [], stackSlots := [], boxSlots := [] },
          calleeRetVal := .range 0 1, calleeInit := [(-8240, -8208)], calleeWrites := [(-8240, -8208)],
          entryClean := true, preservesAccClean := true }, writtenBlocks := [(1, [(-8240, -8208)]), (2, [(-8240,
          -8208)]), (3, [(-8240, -8208)]), (4, [(-8240, -8208)]), (5, [(-8240, -8208)])],
          calleeWritesEq0 := [(-8240, -8208), (-4112, -4104)], calleeWritesNe0 := [(-8240, -8208), (-4104,
          -4096)], nonDupParamsEq0 := [], acc0NonDupEq0 := false, boxWrittenBlocks := [], calleeBoxWrites := [],
          calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] })

def spillHelper_10 : String × SpillFuncCert :=
  ("fn_6_",
    {
      blocks := [(0, {
        entries := [(3, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2, .range 10000 1000000), (0,
        .range 0 18446744073709551615)], affRels := [], stackSlots := [], boxSlots := [] }), (1, {
        entries := [(2, .range 10000 1000000), (3, .stackPtr (-4112) (-4096) (-4112) (-4112)), (0,
        .range 0 18446744073709551615)], affRels := [], stackSlots := [], boxSlots := [] }), (2, {
        entries := [(2, .bot), (3, .stackPtr (-4112) (-4096) (-4112) (-4112)), (0,
        .range 0 18446744073709551615)], affRels := [], stackSlots := [], boxSlots := [] }), (3, {
        entries := [(0, .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [], stackSlots := [], boxSlots := [] }), (4, {
        entries := [(0, .const 0), (2, .range 10000 1000000), (3, .stackPtr (-4112) (-4096) (-4112) (-4112))],
        affRels := [], stackSlots := [], boxSlots := [] }), (5, {
        entries := [(1, .range 1 18446744073709551615), (0, .range 1 18446744073709551615), (2,
        .range 10000 1000000), (3, .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [], stackSlots := [],
        boxSlots := [] }), (6, {
        entries := [(1, .const 0), (0, .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [], stackSlots := [], boxSlots := [] }), (7, {
        entries := [(9, .const 4294967295), (8, .range 4294967296 18446744073709551615), (1,
        .range 1 18446744073709551615), (0, .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 9 8], stackSlots := [],
        boxSlots := [] }), (8, {
        entries := [(9, .const 4294967295), (8, .range 0 4294967295), (1, .range 1 18446744073709551615), (0,
        .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 8 9], stackSlots := [],
        boxSlots := [] }), (9, {
        entries := [(12, .const 0), (11, .stackPtr (-16) 0 (-16) (-16)), (9, .const 4294967295), (8,
        .range 4294967296 18446744073709551615), (1, .range 1 18446744073709551615), (0,
        .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 9 8], stackSlots := [],
        boxSlots := [] }), (10, {
        entries := [(12, .range 1 1), (11, .stackPtr (-16) 0 (-16) (-16)), (9, .const 4294967295), (8,
        .range 4294967296 18446744073709551615), (1, .range 1 18446744073709551615), (0,
        .range 1 18446744073709551615), (2, .range 10000 1000000), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 9 8], stackSlots := [],
        boxSlots := [] }), (11, {
        entries := [(2, .range 10000 1000000), (9, .const 4294967295), (8, .range 0 4294967295), (1,
        .range 1 18446744073709551615), (0, .range 1 18446744073709551615), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 8 9], stackSlots := [],
        boxSlots := [] }), (12, {
        entries := [(2, .bot), (9, .const 4294967295), (8, .range 0 4294967295), (1,
        .range 1 18446744073709551615), (0, .range 1 18446744073709551615), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 8 9], stackSlots := [],
        boxSlots := [] }), (13, {
        entries := [(2, .range 10000 1000000), (9, .const 4294967295), (8, .range 0 4294967295), (1,
        .range 1 18446744073709551615), (0, .range 1 18446744073709551615), (3,
        .stackPtr (-4112) (-4096) (-4112) (-4112))], affRels := [.leReg 8 9], stackSlots := [],
        boxSlots := [] })], summary := {
        calleeParams := #[0, 1, 2, 3], calleeEntry := {
          entries := [(3, .stackPtr (-4112) (-4096) (-4112) (-4112)), (2, .range 10000 1000000), (0,
          .range 0 18446744073709551615)], affRels := [], stackSlots := [], boxSlots := [] },
          calleeRetVal := .range 0 1, calleeInit := [(-8240, -8208), (-4112, -4104)], calleeWrites := [(-8240,
          -8208), (-4112, -4104)], entryClean := true, preservesAccClean := true }, writtenBlocks := [(1,
          [(-8240, -8208), (-4112, -4104)]), (2, [(-8240, -8208), (-4112, -4104)]), (3, [(-8240, -8208), (-4112,
          -4104)]), (4, [(-8240, -8208), (-4112, -4104)]), (5, [(-8240, -8208), (-4112, -4104)]), (6, [(-8240,
          -8208), (-4112, -4104)]), (7, [(-8240, -8208), (-4112, -4104)]), (8, [(-8240, -8208), (-4112,
          -4104)]), (9, [(-8240, -8208), (-4112, -4104), (-16, -8)]), (10, [(-8240, -8208), (-4112, -4104), (-8,
          0)]), (11, [(-8240, -8208), (-4112, -4104)]), (12, [(-8240, -8208), (-4112, -4104)]), (13, [(-8240,
          -8208), (-4112, -4104)])], calleeWritesEq0 := [(-8240, -8208), (-4112, -4104)],
          calleeWritesNe0 := [(-8240, -8208), (-4112, -4096)], nonDupParamsEq0 := [], acc0NonDupEq0 := false,
          boxWrittenBlocks := [], calleeBoxWrites := [], calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] })

end Percolator.Matchers.Proofs.CertBytes
