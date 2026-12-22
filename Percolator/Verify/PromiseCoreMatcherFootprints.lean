/-
  Percolator.Verify.PromiseCoreMatcherFootprints
  Op 23 (`TradeWithMatcher`): caller-stack stability of the matcher CPI and post-prep slot facts.
  PROVED here:
  * `matcherCpi_single_stack` / `matcherCpi_three_stack`: a successful matcher CPI (one account, or context +
    extra account + LP portfolio) leaves every byte from the caller's stack pointer up to `ACC_MEM_LO`
    unchanged, for an ARBITRARY CPI handler, via `CpiInvokeAuto.typedExternal_spec` and `TxCpiWallAuto.cpi_wall`.
  * `prep_slots`: post-prep slot-bundle frame, room bounds and 88-byte header preservation used by
    `PromiseCoreWaveHandlersTradeMatcher.twm_mid`.
  ASSUMED: 256 bytes of stack room, and for each passed account that its cursor lies in account memory and its
  header, data and growth room do not wrap.
  NOT proved here: anything about account memory updates, the values the trade writes or the matcher's quotes.
  The handler-level statement is `tradeWithMatcher_both` in `PromiseCoreWaveHandlersTradeMatcher`.
-/
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.TxCpiWallAuto

namespace Percolator.Verify.PromiseCoreMatcherFootprints

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCpiWallAuto
open Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.PromiseCoreKernelFootprints

/-! ### The matcher CPI cannot touch the caller's stack above its 256-byte buffer -/

private theorem inWindow_contra {u : SvmState} {inv : CpiInvocation} {info : CpiAccountInfo}
    {s0 : SvmState} {a x : Ptr} {sp : Nat}
    (hSp : info.infoPtr.toNat + 56 ≤ sp) (hLo : sp ≤ x.toNat) (hHi : x.toNat < ACC_MEM_LO.toNat)
    (hA : ACC_MEM_LO.toNat ≤ a.toNat) (hNW : a.toNat + 88 + (s0.readU64 (a + 80)).toNat + 10240 < 2 ^ 64)
    (hL : info.lamportsPtr = a + 72) (hO : info.ownerPtr = a + 40) (hD : info.dataPtr = a + 88)
    (hDL : info.dataLen = s0.readU64 (a + 80)) (hW : InWindow u inv info x) : False := by
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have : (8 : UInt64).toNat = 8 := rfl
  have : (16 : UInt64).toNat = 16 := rfl
  have : (32 : UInt64).toNat = 32 := rfl
  have : (40 : UInt64).toNat = 40 := rfl
  have : (72 : UInt64).toNat = 72 := rfl
  have : (88 : UInt64).toNat = 88 := rfl
  have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have := x.toNat_lt
  have ha40 := u64_add_toNat_noWrap (a := a) (b := 40) (by omega)
  have ha72 := u64_add_toNat_noWrap (a := a) (b := 72) (by omega)
  have ha88 := u64_add_toNat_noWrap (a := a) (b := 88) (by omega)
  have ha80 := u64_add_toNat_noWrap (a := a + 72) (b := 8) (by omega)
  have hi16 := u64_add_toNat_noWrap (a := info.infoPtr) (b := 16) (by omega)
  have hdl := u64_add_toNat_noWrap (a := s0.readU64 (a + 80)) (b := MAX_PERMITTED_DATA_INCREASE) (by omega)
  have hC := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le
    (origLen := s0.readU64 (a + 80)) (UInt64.le_iff_toNat_le.mpr (by omega))
    (newLen := memReadU64 (u.cpiHandler u.mem inv).2 (info.infoPtr + 16)))
  rcases hW with hLam | ⟨-, hOwn | hSz | hDl | hDat⟩
  all_goals simp only [hL, hO, hD, hDL, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at *
  all_goals omega

private theorem callExternalSigned_stack {prog : AccountView} {ix : LeanSVM.ByteSlice} {n : UInt64}
    {a0 a1 a2 : AccountView} {w0 w1 w2 : UInt8} {s t : SvmState}
    (hn : n = 1 ∨ n = 3) (hr : 256 ≤ s.stackSp.toNat) (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 + (s.readU64 (a0 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h12 : n = 3 →
      (ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 + (s.readU64 (a1 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64) ∧
      (ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 + (s.readU64 (a2 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64))
    (run : callExternalSigned prog ix n a0 w0 a1 w1 a2 w2 s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x := by
  have l80 : ABI.accDataLenOffset = 80 := rfl
  have : (256 : UInt64).toNat = 256 := rfl
  have : (88 : UInt64).toNat = 88 := rfl
  have : (56 : UInt64).toNat = 56 := rfl
  have hHdr : ∀ e ∈ typedEntries n a0 a1 a2 w0 w1 w2, AccountHeader e.1 := by
    rcases hn with rfl | rfl
    · intro e he
      rw [typedEntries, show ((1 : UInt64) == 2 || (1 : UInt64) == 3) = false by decide,
        show ((1 : UInt64) == 3) = false by decide] at he
      simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.mem_singleton] at he
      subst he
      dsimp only
      exact ⟨h0.1, by omega⟩
    · obtain ⟨ha1, ha2⟩ := h12 rfl
      intro e he
      rw [typedEntries, show ((3 : UInt64) == 2 || (3 : UInt64) == 3) = true by decide,
        show ((3 : UInt64) == 3) = true by decide] at he
      simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · dsimp only
        exact ⟨h0.1, by omega⟩
      · dsimp only
        exact ⟨ha1.1, by omega⟩
      · dsimp only
        exact ⟨ha2.1, by omega⟩
  obtain ⟨u, _, invoked, wire, _⟩ := typedExternal_spec ⟨hr, hs⟩ hHdr run
  by_cases hx : t.mem x = s.mem x
  · exact hx
  · exfalso
    have hBuf := u64_sub_toNat_noWrap (a := s.stackSp) (b := 256) (by omega)
    have hNe : t.mem x ≠ u.mem x := (wire.above x (by omega)).symm ▸ hx
    obtain ⟨info, hMem, -, -, hW⟩ := cpi_wall invoked.run hNe
    have hIn := cpiActiveInfos_mem hMem
    rw [wire.infos] at hIn
    have h88 := u64_add_toNat_noWrap (a := s.stackSp - 256) (b := 88) (by omega)
    have h144 := u64_add_toNat_noWrap (a := s.stackSp - 256 + 88) (b := 56) (by omega)
    have h200 := u64_add_toNat_noWrap (a := s.stackSp - 256 + 88 + 56) (b := 56) (by omega)
    rcases hn with rfl | rfl
    · rw [typedEntries, show ((1 : UInt64) == 2 || (1 : UInt64) == 3) = false by decide,
        show ((1 : UInt64) == 3) = false by decide] at hIn
      simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.map_cons, List.map_nil,
        expectedCpiInfosList, expectedCpiInfo, List.mem_singleton] at hIn
      subst hIn
      exact inWindow_contra (sp := s.stackSp.toNat) (by dsimp only
                                                        omega) lo hi h0.1 (l80 ▸ h0.2)
        rfl rfl rfl rfl hW
    · obtain ⟨ha1, ha2⟩ := h12 rfl
      rw [typedEntries, show ((3 : UInt64) == 2 || (3 : UInt64) == 3) = true by decide,
        show ((3 : UInt64) == 3) = true by decide] at hIn
      simp only [↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        expectedCpiInfosList, expectedCpiInfo, List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with rfl | rfl | rfl
      · exact inWindow_contra (sp := s.stackSp.toNat) (by dsimp only
                                                          omega) lo hi h0.1 (l80 ▸ h0.2)
          rfl rfl rfl rfl hW
      · exact inWindow_contra (sp := s.stackSp.toNat) (by dsimp only
                                                          omega) lo hi ha1.1 (l80 ▸ ha1.2)
          rfl rfl rfl rfl hW
      · exact inWindow_contra (sp := s.stackSp.toNat) (by dsimp only
                                                          omega) lo hi ha2.1 (l80 ▸ ha2.2)
          rfl rfl rfl rfl hW

/-- **Caller stack across the one-account matcher CPI.** Whatever the callee does, no byte between the
    caller's stack pointer and the account region changes. -/
theorem matcherCpi_single_stack {prog ctx req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x :=
  callExternalSigned_stack (.inl rfl) hr hs ⟨h0, n0⟩ (fun h => by cases h) (matcherCpi_single ▸ run) x lo hi

/-- **Caller stack across the three-account matcher CPI** (context, extra account, LP portfolio). -/
theorem matcherCpi_three_stack {prog ctx extra lp req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h1 : ACC_MEM_LO.toNat ≤ extra.toNat)
    (n1 : extra.toNat + 88 + (s.readU64 (extra + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h2 : ACC_MEM_LO.toNat ≤ lp.toNat)
    (n2 : lp.toNat + 88 + (s.readU64 (lp + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x :=
  callExternalSigned_stack (.inr rfl) hr hs ⟨h0, n0⟩ (fun _ => ⟨⟨h1, n1⟩, ⟨h2, n2⟩⟩)
    (matcherCpi_three ▸ run) x lo hi

/-! ### Post-prep slot facts -/

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- **Slot facts after the Op 23 prep loop.** A state that agrees with the serialized input above the stack top
    is a frame of the slot bundle with no dirty slot, and every non-duplicate slot keeps its 88 header bytes and
    has room for its header, data and growth. -/
theorem prep_slots {m : Nat} (b : TxSlotBundle c metas sg ix pid m) {s sP : SvmState} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) ixLen) (bm : ∀ x : Ptr, b.sPre.mem x = s.mem x)
    (agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = s.mem x) :
    MemStackOr b.sPre sP (b.inDirtySlots []) ∧
    (∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n).toNat + 88 +
        (sP.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) n + ABI.accDataLenOffset)).toNat + 10240 + 8 <
          2 ^ 64) ∧
    ∀ {n : Nat} (hn : n < (txAccSpecs c metas sg).length), ((txAccSpecs c metas sg)[n]).isDup = false →
      AccMemUnchanged b.sPre sP (b.slotPtr n) 88 := by
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨fun x hx => (agP x (Nat.le_of_not_lt fun lt => hx (.inl lt))).trans (bm x).symm, fun {n} hn nd => ?_,
    fun hn nd x hx => (bm x).trans (agP x (Nat.le_trans (Nat.le_trans top (slot_room hv hn nd).1) hx.1)).symm⟩
  have r := slot_room hv hn nd
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) n) (b := ABI.accDataLenOffset)
    (by omega)
  rw [readU64_eq_of_memEqRange (s1 := sP) (s2 := s) (by omega) fun x hx => agP x (by
    have := hx.1
    omega)]
  exact r

end Percolator.Verify.PromiseCoreMatcherFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMatcherFootprints."
