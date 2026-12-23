import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.ExitViewAuto
import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Core.SimpleOps
import Percolator.Verify.PromiseWindDown
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedToken2022Guard
import Percolator.Verify.CreateMarketDslSpec
import Percolator.Verify.ClosedAccount
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
def Conserved (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty
elab "simplePrivate% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.SimpleOps (`Percolator.Core.SimpleOps ++ id.getId)))
section
variable {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k : Nat}
theorem clock {s t : SvmState} {slot : UInt64} (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Core.Kernels.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp - 40 :=
  have ⟨rfl, _, hSp, hOut, _⟩ := DoStep.do_getSlot_ok hLo hHi ((AbstractVaultSpecs.kernel_getClock_iff ..).mp h)
  ⟨rfl, fun x hx => hOut x (fun h => hx (Or.inl h)), hSp⟩
theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β} {P : α → SvmState → Prop}
    (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) : ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
theorem accountEq (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
theorem acctFit (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (accountEq b ha).symm ▸ hs ▸ Nat.le_refl _
theorem slotDirty (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64}
    {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x :=
  ⟨i, hi, nd, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hs (Nat.le_add_right _ _)) _)⟩
private theorem frameCommit1 (funded : ExistingFunded c m) (b : TxSlotBundle c m sg ix p k)
    (i : Fin k) (nd : b.nonDup i = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧ ∀ key, key ≠ b.key i → (c.accts key = none →
      metaIsWritable m key = false) → (commitTx c m sg t).accts key = c.accts key :=
  let frame := fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  ⟨frame, fun key hne hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun _ _ he hm => hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm))))) hnew (funded key)⟩
theorem fieldWithin {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size)
    (fit : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) := MemStackOr.weaken (fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv
  fun _ member => List.mem_singleton.mp member ▸ fit) h
private theorem keyAfter (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (ni : b.nonDup i = true)
    (nj : b.nonDup j = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) : readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) =
    b.key j := (b.slot_hdr_info_of_unchanged nj (b.hdr_unchanged_of_inDirtyDataSlots (fr.weaken fun _ hx =>
  slotDirty b ni (List.mem_singleton_self _) hsz hx) nj)).1
theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (hne : j ≠ i)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := FrameAuto.slots_disjoint
  (FrameAuto.slot_data_span ni (Nat.le_trans fit (Nat.le_add_right _ _))) (FrameAuto.slot_subspan nj
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])) (Ne.symm hne) ni nj
theorem wSpan_inSpan {m sz o : UInt64} {n : Nat} (hv : SpanValid m sz) (h : o.toNat + n ≤ sz.toNat) {x : Ptr}
    (hx : WSpan (m + o) n x) : inSpan m sz x :=
  let hnw := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : o.toNat ≤ sz.toNat) _) hv.2)
  let hle := hnw.symm ▸ (Nat.add_assoc _ o.toNat n).symm ▸ Nat.add_le_add_left h _
  let h2 := (WSpan.iff_inSpanNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hv.2))).mp hx
  ⟨Nat.le_trans (Nat.le_add_right _ _) (hnw ▸ h2.1), Nat.lt_of_lt_of_le h2.2 hle⟩
end
private theorem u32_bytes_roundtrip (a b c d : UInt8) :
    let v : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)
    v.toUInt16.toUInt8 = a ∧ (v.toUInt16 >>> 8).toUInt8 = b ∧
    (v >>> 16).toUInt16.toUInt8 = c ∧ ((v >>> 16).toUInt16 >>> 8).toUInt8 = d := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [v]

private theorem writeU32_readU32_mem (s : SvmState) (p : Ptr) :
    (s.writeU32 p (s.readU32 p)).mem = s.mem := by
  have h0123 := u32_bytes_roundtrip (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  have hb0 : (s.readU32 p).toUInt16.toUInt8 = s.mem p := h0123.1
  have hb1 : ((s.readU32 p).toUInt16 >>> 8).toUInt8 = s.mem (p + 1) := h0123.2.1
  have hb2 : ((s.readU32 p) >>> 16).toUInt16.toUInt8 = s.mem (p + 2) := h0123.2.2.1
  have hb3 : (((s.readU32 p) >>> 16).toUInt16 >>> 8).toUInt8 = s.mem (p + 3) := h0123.2.2.2
  funext x
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc,
    show (2 : UInt64) + 1 = 3 by decide, hb0, hb1, hb2, hb3]
  by_cases h3 : x = p + 3
  · subst h3
    simp
  · simp only [beq_iff_eq, h3, ↓reduceIte]
    by_cases h2 : x = p + 2
    · subst h2
      simp
    · simp only [h2, ↓reduceIte]
      by_cases h1 : x = p + 1
      · subst h1
        simp
      · simp only [h1, ↓reduceIte]
        by_cases h0 : x = p
        · subst h0
          simp
        · simp [h0]

private theorem writeU32_mask_byte0_eq_writeU8 (s : SvmState) (p : Ptr) (b : UInt8)
    (hNw : p.toNat + 4 ≤ 2 ^ 64) :
    (s.writeU32 p ((s.readU32 p &&& (0xFFFFFF00 : UInt32)) ||| b.toUInt32)).mem = (s.writeU8 p b).mem := by
  have hEqV : ((s.readU32 p &&& (0xFFFFFF00 : UInt32)) ||| b.toUInt32) =
      b.toUInt32 ||| ((s.mem (p + 1)).toUInt32 <<< 8) |||
      ((s.mem (p + 2)).toUInt32 <<< 16) ||| ((s.mem (p + 3)).toUInt32 <<< 24) := by
    simp only [SvmState.readU32]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  rw [hEqV]
  have h0123 := u32_bytes_roundtrip b (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  funext x
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc,
    show (2 : UInt64) + 1 = 3 by decide, h0123.1, h0123.2.1, h0123.2.2.1, h0123.2.2.2]
  have hNe (k : UInt64) (hk : 0 < k.toNat) (hk4 : k.toNat < 4) : p ≠ p + k := by
    intro h
    have h1 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at h1
    omega
  by_cases h0 : x = p
  · subst h0
    simp [beq_iff_eq, hNe 3 (by decide) (by decide), hNe 2 (by decide) (by decide), hNe 1 (by decide) (by decide)]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h3 : x = p + 3
    · subst h3
      simp
    · simp only [h3, ↓reduceIte]
      by_cases h2 : x = p + 2
      · subst h2
        simp
      · simp only [h2, ↓reduceIte]
        by_cases h1 : x = p + 1
        · subst h1
          simp
        · simp [h1]

private theorem writeU64_mask_byte4_eq_writeU8 (s : SvmState) (p : Ptr) (hNw : p.toNat + 8 ≤ 2 ^ 64) :
    let w0 := s.readU64 p
    let w0' := (w0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))
    (s.writeU64 p w0').mem = (s.writeU8 (p + Market.statusOff) STATUS_WINDDOWN).mem := by
  intro w0 w0'
  have hMask : ~~~((0xFF : UInt64) <<< (Market.statusOff * 8)) = 0xFFFFFF00FFFFFFFF := by decide
  have hSet : STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8) = 0x0000000100000000 := by decide
  have hW' : w0' = (((s.readU32 p).toUInt64 ||| ((s.readU32 (p + 4)).toUInt64 <<< 32)) &&&
      0xFFFFFF00FFFFFFFF) ||| 0x0000000100000000 := by
    simp only [w0', w0, SvmState.readU64, hMask, hSet]
  have hLo : w0'.toUInt32 = s.readU32 p := by
    rw [hW']
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  have hHi : (w0' >>> 32).toUInt32 = ((s.readU32 (p + 4)) &&& 0xFFFFFF00) ||| STATUS_WINDDOWN.toUInt32 := by
    rw [hW']
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [STATUS_WINDDOWN]
  simp only [SvmState.writeU64, hLo, hHi]
  have hS1 : (s.writeU32 p (s.readU32 p)).mem = s.mem := writeU32_readU32_mem s p
  have hWrite32Congr : ∀ (s1 s2 : SvmState), s1.mem = s2.mem → ∀ (q : Ptr) (v : UInt32),
      (s1.writeU32 q v).mem = (s2.writeU32 q v).mem := by
    intro s1 s2 h q v
    funext x
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, h]
  rw [hWrite32Congr _ _ hS1]
  have hNw4 : (p + 4).toNat + 4 ≤ 2 ^ 64 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact writeU32_mask_byte0_eq_writeU8 s (p + 4) STATUS_WINDDOWN hNw4

/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem startWindDown_checked {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ Market.read t b.mktData = {pre with status := STATUS_WINDDOWN} ∧
      MemStackOr b.tx.sPre t (inSpan b.mktData Market.size) := by
  have hBody : handleStartWindDown ACC_MEM_LO =
      Core.Impl.startWindDownHandler.entry Core.Kernels.getClockSlot PErr.aliasedAccounts ACC_MEM_LO :=
    LeanSVM.Verify.DslEvent.verifiedBody_eq _ _
  rw [hBody] at run
  unfold LeanSVM.Verify.DslEvent.VerifiedHandlerEv.entry at run
  obtain ⟨cur, s1, hPref, run⟩ := (bind_ok_iff ..).mp run
  have hPref' := hPref
  unfold VerifiedHandler.parsePrefixStrict VerifiedHandler.parseSlotsStrict at hPref'
  obtain ⟨num, _, ⟨hNumEq, rfl⟩, hPref'⟩ := via hPref' (rawLoadU64_ok_iff ..).mp
  obtain ⟨hGe1, hPref'⟩ := LeanSVM.Verify.bind_require_ok hPref'
  have hHv := serializeTx_valid_input_of_bounds c metas signers ix p bounds
  have hNumNat : num.toNat = metas.length := by
    rw [hNumEq, hHv.numAccsEq, txAccSpecs_length,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hLen1 : 1 ≤ metas.length := by
    rw [← hNumNat]
    exact UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hGe1)
  let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
  have hNd0 : tx.nonDup ⟨0, hLen1⟩ = true := by
    cases metas with
    | nil => simp at hLen1
    | cons _ _ => rfl
  let idx : Fin 1 → Fin metas.length := VerifiedHandler.prefixIndex 1 hLen1
  have hNdIdx : ∀ j : Fin 1, tx.nonDup (idx j) = true := fun j => by
    have hj : idx j = ⟨0, hLen1⟩ := Fin.ext (by
      change j.val = 0
      omega)
    rw [hj]
    exact hNd0
  have hPrefVal := VerifiedHandler.parsePrefixStrict_valid_mem (s := tx.sPre) 1 PErr.aliasedAccounts tx hLen1
    hNdIdx rfl
  have hEqPair := hPref.symm.trans hPrefVal
  injection hEqPair with hCurEq hs1Eq
  subst hCurEq hs1Eq
  have hUnp : LeanSVM.Verify.unpack1 ACC_MEM_LO PErr.aliasedAccounts (serializeTx c metas signers ix p) =
      .ok (tx.slotPtr 0, tx.ixSlice, tx.progIdPtr) tx.sPre :=
    (TxForward.fwd_unpack1 tx PErr.aliasedAccounts hLen1 (fun i hi => by
      have hi0 : i = ⟨0, hLen1⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      rw [hi0]
      exact hNd0)).run
  let x := Query.inputs c metas signers ix p idx
  have hRoom : MathSpecs.StackRoom tx.sPre 41 := by
    change 41 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
    exact ⟨by decide, Nat.le_refl _⟩
  have hClkFwd := (fwd_clock_of Core.Kernels.getClockSlot) tx.sPre hRoom
    (by decide : STACK_MEM_HI.toNat % 8 = 0)
  let wClk := SvmStep.state (Core.Kernels.getClockSlot tx.sPre)
  have hPost := Core.Impl.startWindDownHandler.backward_ok Percolator.Verify.WindDown.bounded
    (x := x) (cur := Query.slotCursor tx idx)
    (s := tx.sPre) (w := wClk) (post := t) (slot := tx.sPre.slot)
    tx.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots tx idx hNdIdx (MemStackOr.refl _ _) hIx)
    hClkFwd.1.run run
  obtain ⟨hIx1, hSat, hDist, hRest⟩ := hPost
  have hM := hSat (0, Core.Impl.marketSpec) (by simp [Core.Impl.startWindDownHandler])
  cases hRd : Core.Impl.startWindDownHandler.read.eval x with
  | error _ => simp [hRd] at hRest
  | ok a =>
    cases hCp : (Core.Impl.startWindDownHandler.compute a tx.sPre.slot).eval with
    | error _ => simp [hRd, hCp] at hRest
    | ok w0' =>
      simp only [hRd, hCp] at hRest
      have hEv : Core.Impl.startWindDownHandler.toUpdateEv.eval x tx.sPre.slot =
          .ok ([(Market.magicOff, w0')], LeanSVM.Verify.DslEvent.DeclEvent.silent) := by
        rw [LeanSVM.Verify.DslEvent.UpdateEv.eval_ok_iff]
        exact ⟨hIx1, a, (VerifiedHandler.guardedRead_eval_ok_iff ..).mpr ⟨hSat, hDist, hRd⟩,
          w0', hCp, rfl, rfl⟩
      obtain ⟨_, hWr, hOwn, _, hSz, hMag, hAct, hStale, hFsEq, _⟩ :=
        (Percolator.Verify.WindDown.allowed x tx.sPre.slot _ _).mp hEv
      have hW0'Eq := (Prod.mk.inj (List.cons.inj hFsEq).1).2
      have hDec := Query.decodeSlots tx idx hNdIdx (MemStackOr.refl _ _) hIx1
      have hStartUnp : StartWindDownAccs.unpack ACC_MEM_LO tx.sPre =
          .ok (tx.slotPtr 0, tx.ixSlice, tx.progIdPtr) tx.sPre := by
        unfold StartWindDownAccs.unpack
        change (LeanSVM.Verify.unpack1 ACC_MEM_LO PErr.aliasedAccounts >>= _) (serializeTx c metas signers ix p) = _
        rw [bind_ok hUnp]
        dsimp only
        have hW : AccountView.isWritable (tx.slotPtr 0) tx.sPre = .ok true tx.sPre := by
          have h := hDec.writable 0
          change AccountView.isWritable (tx.slotPtr 0) tx.sPre = .ok (x.writable 0) tx.sPre at h
          rw [h, hWr]
        have hWrOk : (checkWritable (tx.slotPtr 0)) tx.sPre = .ok () tx.sPre := by
          unfold checkWritable AccountView.requireWritable
          rw [bind_ok hW]
          rfl
        have hOwnEq : readPubkey tx.sPre (AccountView.ownerPtr (tx.slotPtr 0)) =
            readPubkey tx.sPre tx.progIdPtr := by
          have h1 : readPubkey tx.sPre (AccountView.ownerPtr (tx.slotPtr 0)) = (x.acct 0).owner :=
            hDec.key (.owner 0) trivial
          have h2 : readPubkey tx.sPre tx.progIdPtr = p := hDec.key .program trivial
          rw [h1, h2, hOwn]
          rfl
        have hDL : AccountView.dataLen (tx.slotPtr 0) tx.sPre = .ok Market.size tx.sPre := by
          have h := hDec.size 0
          change AccountView.dataLen (tx.slotPtr 0) tx.sPre = .ok (UInt64.ofNat (x.acct 0).data.size) tx.sPre at h
          rw [h, hSz]
        have hFit4 : Query.Fits x 0 0 4 := hM.fits (by decide) (by decide)
        have hMagR : loadU32 (AccountView.dataPtr (tx.slotPtr 0)) 0 tx.sPre =
            .ok MAGIC_MARKET tx.sPre := by
          have h := hDec.tag 0 0 hFit4
          change loadU32 (AccountView.dataPtr (tx.slotPtr 0)) 0 tx.sPre =
            .ok (Market.readBytes (x.acct 0).data).magic tx.sPre at h
          rw [h, hMag]
        have hOmOk : checkOwnedMagic (tx.slotPtr 0) tx.progIdPtr MktOff.size MAGIC_MARKET PErr.invalidMagic
            tx.sPre = .ok () tx.sPre := by
          unfold checkOwnedMagic checkOwned checkMagic AccountView.readDataU32
          rw [bind_assoc, bind_ok ((requireKeyEq_ok_iff ..).mpr ⟨hOwnEq, rfl⟩),
            bind_assoc, bind_ok hDL]
          simp only [SolanaM.require, beq_self_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure]
          have hMagR' : rawLoadU32 (tx.slotPtr 0 + (ABI.accDataOffset + 0)) tx.sPre =
              .ok MAGIC_MARKET tx.sPre := by
            simpa [loadU32, AccountView.dataPtr, UInt64.add_assoc] using hMagR
          rw [hMagR']
          simp only [beq_self_eq_true, ↓reduceIte]
          rfl
        change (checkWritable (tx.slotPtr 0) >>= _) tx.sPre = _
        rw [bind_ok hWrOk, bind_ok hOmOk]
        rfl
      obtain ⟨_, b, _, _, _⟩ := StartWindDownAccs.unpack_sound bounds hStartUnp
      have hClock := hClkFwd.1.mem
      have hDataPtrEq : b.mktData = tx.dataPtr 0 := rfl
      have hOldEq : b.mktAcct = x.acct 0 := (accountEq b.tx b.mkt_some).symm
      have hPreRead : Market.readBytes b.mktAcct.data = Market.read b.tx.sPre b.mktData :=
        accountEq b.tx b.mkt_some ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
          (acctFit b.tx b.mkt_some b.mkt_size)
      have hClockRead : Market.read wClk b.mktData = Market.read b.tx.sPre b.mktData :=
        Market.read_eq_of_memStackOr b.mkt_spanValid hClock (fun _ _ h => h.elim)
      have hNw8 : b.mktData.toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 ≤ Market.size.toNat) _) b.mkt_spanValid.2)
      have hW0Eq : byteArrayReadU64 (x.acct 0).data 0 = wClk.readU64 b.mktData := by
        have hFit8 : Query.Fits x 0 0 8 := hM.fits (by decide) (by decide)
        have hW := hDec.word 0 0 hFit8
        have hPreW : tx.sPre.readU64 (tx.dataPtr 0) = byteArrayReadU64 (x.acct 0).data 0 := by
          have := (loadU64_ok_iff (tx.dataPtr 0) 0 _ tx.sPre tx.sPre).mp hW
          simpa [u64_add_0] using this.1.symm
        rw [← hPreW, hDataPtrEq]
        refine (readU64_eq_of_memEqRange hNw8 fun y hy => ?_).symm
        have hNotStk : ¬ (y.toNat < STACK_MEM_HI.toNat ∨ False) := by
          intro hOr
          rcases hOr with hLt | hF
          · have hLo : STACK_MEM_HI.toNat ≤ b.mktData.toNat := b.mkt_spanValid.1
            have hyLo : b.mktData.toNat ≤ y.toNat := hy.1
            omega
          · exact hF
        exact hClock y hNotStk
      have hMemEq : t.mem = (wClk.writeU8 (b.mktData + Market.statusOff) STATUS_WINDDOWN).mem := by
        rw [hRest.1, hW0'Eq]
        simp only [Core.Impl.startWindDownHandler, LeanSVM.Writes.put,
          LeanSVM.Writes.nil, Contract.writeWords, Market.magicOff, u64_add_0]
        rw [hW0Eq]
        exact writeU64_mask_byte4_eq_writeU8 wClk b.mktData hNw8
      have hSetOk : ∀ s : SvmState, Market.set_status b.mktData STATUS_WINDDOWN s =
          .ok () (s.writeU8 (b.mktData + Market.statusOff) STATUS_WINDDOWN) := fun _ => rfl
      obtain ⟨hAfter, hWrites⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid (hSetOk wClk)
      have hAfter' : Market.read (wClk.writeU8 (b.mktData + Market.statusOff) STATUS_WINDDOWN) b.mktData =
          { Market.read wClk b.mktData with status := STATUS_WINDDOWN } := hAfter
      have hReadT : Market.read t b.mktData = { Market.readBytes b.mktAcct.data with status := STATUS_WINDDOWN } := by
        have hMSO : MemStackOr (wClk.writeU8 (b.mktData + Market.statusOff) STATUS_WINDDOWN) t (fun _ => False) :=
          fun y _ => (congrFun hMemEq y)
        have hEqRead : Market.read t b.mktData =
            Market.read (wClk.writeU8 (b.mktData + Market.statusOff) STATUS_WINDDOWN) b.mktData :=
          Market.read_eq_of_memStackOr b.mkt_spanValid hMSO (fun _ _ h => h.elim)
        rw [hEqRead, hAfter', hClockRead, ← hPreRead]
      have hTouched : MemStackOr b.tx.sPre t (inSpan b.mktData Market.size) := by
        have hStep : MemStackOr wClk t (inSpan b.mktData Market.size) := by
          intro y hy
          rw [congrFun hMemEq y]
          exact fieldWithin b.mkt_spanValid (by decide) hWrites y hy
        exact hClock.stack_then hStep
      have hStale' : (if b.tx.sPre.slot ≥ (Market.readBytes b.mktAcct.data).lastOracleSlot then
          b.tx.sPre.slot - (Market.readBytes b.mktAcct.data).lastOracleSlot else 0) >
          (Market.readBytes b.mktAcct.data).maxStaleness := by
        have hSlotEq : b.tx.sPre.slot = tx.sPre.slot := rfl
        rw [hOldEq, hSlotEq]
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
        split
        · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
          omega
        · have h := mt UInt64.le_iff_toNat_le.mpr (show ¬(Market.readBytes (x.acct 0).data).lastOracleSlot ≤
            tx.sPre.slot from ‹_›)
          omega
      exact ⟨b, hOldEq ▸ hAct, hStale', hReadT, hTouched⟩

theorem startWindDown_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : StartWindDownAccs.Bundle c metas signers ix p, MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨b, active, stale, after, touched⟩ := startWindDown_checked bounds run
  have fit := acctFit b.tx b.mkt_some b.mkt_size
  obtain ⟨frame, hUnt⟩ := frameCommit1 funded b.tx ⟨0, by decide⟩ (b.allNonDup 0) fit touched
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ :=
    Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
      (funded _ b.mkt_writable _ b.mkt_some)
  exact ⟨⟨b, active, stale, ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans
    (b.mkt_size.trans (congrArg UInt64.toNat market_offsets_rfl.1.symm)), readPost.trans after⟩, hUnt⟩,
    fun _ => touched⟩
theorem handleStartWindDown_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((startWindDown_effect bounds funded run).1) := (startWindDown_effect bounds funded run).1
private theorem initPortfolio_bounded : Core.Impl.initPortfolioHandler.toUpdateEv.Bounded :=
  Core.Impl.initPortfolioHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩)

private theorem writeWords_zeroWordList_eq_zeroWords {base : Ptr} {n : Nat} {s s0 : SvmState}
    (hn : n < UInt64.size) (hZ : CPI.zeroWords base 0 (UInt64.ofNat n) s = .ok () s0) :
    s0.mem = (Contract.writeWords base s (Core.Impl.zeroWordList n 0)).mem := by
  have hBind : (CPI.zeroWords base 0 (UInt64.ofNat n) >>= fun _ => Pure.pure ()) s = .ok () s0 := by
    simp only [Bind.bind, SolanaM.bind, hZ, Pure.pure, SolanaM.pure]
  rw [Core.Impl.zeroWords_bind_eq base (Pure.pure ()) n 0 hn] at hBind
  have hTail := VerifiedHandler.wordStores_ok_tail hBind
  simp only [Pure.pure, SolanaM.pure, SvmStep.ok.injEq, true_and] at hTail
  rw [hTail]

private theorem writeU8_eq_self {s : SvmState} {a : Ptr} {b : UInt8} (h : s.mem a = b) :
    (s.writeU8 a b).mem = s.mem := by
  funext x
  simp only [SvmState.writeU8]
  by_cases hEq : x = a
  · simp [hEq, h]
  · simp [hEq]

private theorem writeU64_magic_zero_eq_u32 (base : Ptr) (s0 : SvmState)
    (hZero4 : s0.mem (base + 4) = 0 ∧ s0.mem (base + 5) = 0 ∧ s0.mem (base + 6) = 0 ∧ s0.mem (base + 7) = 0)
    (hNw : base.toNat + 8 < 2 ^ 64) :
    (s0.writeU64 (base + 0) MAGIC_PORTFOLIO.toUInt64).mem = (s0.writeU32 base MAGIC_PORTFOLIO).mem := by
  rw [u64_add_0]
  have hLo : MAGIC_PORTFOLIO.toUInt64.toUInt32 = MAGIC_PORTFOLIO := by decide
  have hHi : (MAGIC_PORTFOLIO.toUInt64 >>> 32).toUInt32 = 0 := by decide
  change ((s0.writeU32 base MAGIC_PORTFOLIO.toUInt64.toUInt32).writeU32 (base + 4)
    (MAGIC_PORTFOLIO.toUInt64 >>> 32).toUInt32).mem = (s0.writeU32 base MAGIC_PORTFOLIO).mem
  rw [hLo, hHi]
  let s1 := s0.writeU32 base MAGIC_PORTFOLIO
  have hOut : ∀ k : UInt64, 4 ≤ k.toNat → k.toNat < 8 → s1.mem (base + k) = s0.mem (base + k) := by
    intro k hk1 hk2
    have hAdd : (base + k).toNat = base.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNe : ∀ j : UInt64, j.toNat < 4 → base + k ≠ base + j := fun j hj h => by
      have hn := congrArg UInt64.toNat h
      rw [hAdd, u64_add_toNat_noWrap (by omega)] at hn
      omega
    have hNe0 : base + k ≠ base := by simpa [u64_add_0] using hNe 0 (by decide)
    have hNe1 : base + k ≠ base + 1 := hNe 1 (by decide)
    have hNe2 : base + k ≠ base + 2 := hNe 2 (by decide)
    have hNe3 : base + k ≠ base + 2 + 1 := by
      rw [UInt64.add_assoc]
      exact hNe 3 (by decide)
    simp only [s1, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, hNe3, hNe2, hNe1, hNe0,
      ↓reduceIte, beq_iff_eq]
  have h1 : s1.mem (base + 4) = 0 := (hOut 4 (by decide) (by decide)).trans hZero4.1
  have h2 : s1.mem (base + 4 + 1) = 0 := by
    rw [UInt64.add_assoc]
    exact (hOut 5 (by decide) (by decide)).trans hZero4.2.1
  have h3 : s1.mem (base + 4 + 2) = 0 := by
    rw [UInt64.add_assoc]
    exact (hOut 6 (by decide) (by decide)).trans hZero4.2.2.1
  have h4 : s1.mem (base + 4 + 2 + 1) = 0 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact (hOut 7 (by decide) (by decide)).trans hZero4.2.2.2
  change (((((s1.writeU8 (base + 4) 0).writeU8 (base + 4 + 1) 0).writeU8 (base + 4 + 2) 0).writeU8
    (base + 4 + 2 + 1) 0)).mem = s1.mem
  have e1 : (s1.writeU8 (base + 4) 0).mem = s1.mem := writeU8_eq_self h1
  have e2 : ((s1.writeU8 (base + 4) 0).writeU8 (base + 4 + 1) 0).mem = s1.mem :=
    (writeU8_eq_self (congrFun e1 _ |>.trans h2)).trans e1
  have e3 : (((s1.writeU8 (base + 4) 0).writeU8 (base + 4 + 1) 0).writeU8 (base + 4 + 2) 0).mem = s1.mem :=
    (writeU8_eq_self (congrFun e2 _ |>.trans h3)).trans e2
  exact (writeU8_eq_self (congrFun e3 _ |>.trans h4)).trans e3

private theorem writePubkey_structMemWrites (base off : Ptr) (k : Pubkey) (s t : SvmState)
    (hNw : (base + off).toNat + 32 ≤ 2 ^ 64) (hMem : t.mem = (writePubkey s (base + off) k).mem) :
    StructMemWrites base [⟨off, 32⟩] s t ∧ readPubkey t (base + off) = k := by
  have hRd : readPubkey t (base + off) = k := by
    have hEq : readPubkey t (base + off) = readPubkey (writePubkey s (base + off) k) (base + off) := by
      simp only [readPubkey, SvmState.readU64, SvmState.readU32, hMem]
    rw [hEq]
    exact readPubkey_writePubkey_same s (base + off) k hNw
  refine ⟨?_, hRd⟩
  intro x hx
  rw [congrFun hMem x]
  have hOut : ∀ (o : UInt64), o.toNat + 8 ≤ 32 → ¬ inSpan (base + off + o) 8 x := by
    intro o ho hIn
    apply hx
    refine Or.inr ⟨⟨off, 32⟩, List.mem_singleton.mpr rfl, ?_⟩
    have hNwO : (base + off).toNat + o.toNat < 2 ^ 64 := by omega
    have h8' : (8 : UInt64).toNat = 8 := rfl
    have h32' : (32 : UInt64).toNat = 32 := rfl
    simp only [inFieldSpan, inSpan] at hIn ⊢
    rw [u64_add_toNat_noWrap hNwO] at hIn
    omega
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  simp only [writePubkey]
  rw [mem_writeU64_outside_span _ _ x k.w3 (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega) (hOut 24 (by decide)),
      mem_writeU64_outside_span _ _ x k.w2 (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega) (hOut 16 (by decide)),
      mem_writeU64_outside_span _ _ x k.w1 (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega) (hOut 8 (by decide)),
      mem_writeU64_outside_span _ _ x k.w0 (by omega) (by simpa [u64_add_0] using hOut 0 (by decide))]

/-- As `initPortfolio_effect`, where the portfolio needs only its own lamports and the premise on the other accounts
    is only for the frame. -/
theorem initPortfolio_record {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (target : ∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, metaIsWritable metas b.pflKey = true →
      ∀ a, c.accts b.pflKey = some a → a.lamports ≠ 0)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      (ExistingFunded c metas → ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key)) ∧
    (∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  have hDef : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) =
      (do
        let (dex, pfl, owner, ixSlice, pid) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.initPortfolioHandler.run (Pure.pure 0)
            (Query.Cursor.fixed (DslEvent.slot3 dex pfl owner) ixSlice pid))
        (serializeTx c metas signers ix p) := rfl
  rw [hDef] at run
  obtain ⟨⟨dex, pfl, owner, ixSlice, pid⟩, s1, hUnp, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b3, hNd3, rfl, rfl, rfl, rfl, rfl⟩ := unpack3_bundle bounds hUnp
  let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
  have hNd (j : Fin 3) : tx.nonDup ⟨j.val, Nat.lt_of_lt_of_le j.isLt b3.hLen⟩ = true :=
    congrArg (!·) (b3.hNonDup j (hNd3 j))
  let idx : Fin 3 → Fin metas.length := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt b3.hLen⟩
  let x := Query.inputs c metas signers ix p idx
  have hCurEq : (
      (Query.Cursor.fixed (DslEvent.slot3 (b3.slotPtr 0) (b3.slotPtr 1) (b3.slotPtr 2))
        ({ ptr := afterAccsPtr ACC_MEM_LO b3.specs + 8, len := UInt64.ofNat ix.size }) b3.progIdPtr) :
      Query.Cursor (Fin 3)) = Query.slotCursor tx idx := by
    congr 1
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  dsimp only at run
  rw [hCurEq] at run
  obtain ⟨_, hSat, _, hRest⟩ := Core.Impl.initPortfolioHandler.backward_ok initPortfolio_bounded
    (x := x) (cur := Query.slotCursor tx idx) (s := tx.sPre) (w := tx.sPre) (post := t) (slot := 0)
    tx.ixSlice_len_toNat (fun hIx => Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx) rfl run
  have hS1 := hSat (1, Core.Impl.freshPflSpec) (by simp [Core.Impl.initPortfolioHandler])
  have hS2 := hSat (2, Core.Impl.signerSpec) (by simp [Core.Impl.initPortfolioHandler])
  have hSig : b3.key 2 ∈ signers := by
    have h := hS2.signer rfl
    change decide (b3.key 2 ∈ signers) = true at h
    exact decide_eq_true_eq.mp h
  let b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p := ⟨b3, hNd3, hSig⟩
  have hLt1 : (tx.acct (idx 1)).data.size < UInt64.size := by
    have hi := (tx.slot_info (hNd 1)).2.1
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
  have hRdRes : ∃ rv, Core.Impl.initPortfolioHandler.read.eval x = .ok rv ∧
      rv = (b.dexKey, b.ownerKey) ∧ (tx.acct (idx 1)).data.size = PflOff.size.toNat := by
    cases hRd : Core.Impl.initPortfolioHandler.read.eval x with
    | error _ => simp [hRd] at hRest
    | ok rv =>
      have hRd' := hRd
      unfold Core.Impl.initPortfolioHandler at hRd'
      dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Core.Impl.readKey,
        Pure.pure, Query.pure, Except.bind] at hRd'
      by_cases h0 : (UInt64.ofNat (x.acct 0).data.size == Dex.size) = true
      · simp only [h0, ↓reduceIte] at hRd'
        by_cases h1 : (UInt64.ofNat (x.acct 1).data.size == PflOff.size) = true
        · simp only [h1, ↓reduceIte] at hRd'
          cases hRd'
          have hN := congrArg UInt64.toNat (beq_iff_eq.mp h1)
          change (UInt64.ofNat (tx.acct (idx 1)).data.size).toNat = PflOff.size.toNat at hN
          rw [UInt64.toNat_ofNat_of_lt' hLt1] at hN
          exact ⟨(x.key 0, x.key 2), rfl, rfl, hN⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hRd'
          cases hRd'
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hRd'
        cases hRd'
  obtain ⟨rv, hRd, rfl, hPflSz⟩ := hRdRes
  have hMem : t.mem = (Contract.writeWords (b.tx.dataPtr 1) b.tx.sPre
      (Core.Impl.zeroWordList (PflOff.size.toNat / 8) 0 ++
        [(PortfolioHeader.magicOff, MAGIC_PORTFOLIO.toUInt64),
         (PortfolioHeader.dexOff, b.dexKey.w0), (PortfolioHeader.dexOff + 8, b.dexKey.w1),
         (PortfolioHeader.dexOff + 16, b.dexKey.w2), (PortfolioHeader.dexOff + 24, b.dexKey.w3),
         (PortfolioHeader.ownerOff, b.ownerKey.w0), (PortfolioHeader.ownerOff + 8, b.ownerKey.w1),
         (PortfolioHeader.ownerOff + 16, b.ownerKey.w2), (PortfolioHeader.ownerOff + 24, b.ownerKey.w3)])).mem := by
    rw [hRd] at hRest
    dsimp only [Core.Impl.initPortfolioHandler, Core.Impl.zeroWrites, DslPubkeyQuery.putPubkey,
      LeanSVM.Writes.put, LeanSVM.Writes.nil, Pure.pure, Query.Scalar.pure] at hRest
    exact hRest.1
  have hOld : c.accts b.pflKey = some (tx.acct (idx 1)) :=
    AbstractVaultSpecs.present_of_data_size_pos (by
      change 0 < (tx.acct (idx 1)).data.size
      rw [hPflSz]
      decide)
  dsimp only [Core.Impl.freshPflSpec] at hS1
  have hProg : (tx.acct (idx 1)).owner = p := hS1.owner
  have writable : metaIsWritable metas b.pflKey = true := hS1.writable rfl
  have hMagic : byteArrayReadU32 (tx.acct (idx 1)).data 0 = 0 := hS1.tag 0 0 rfl
  have hSzEq : b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = PflOff.size := by
    have hL := (b.tx.slot_info (hNd3 1)).2.2.2.2.2.2.1
    exact hL.trans (UInt64.toNat_inj.mp (by
      change (UInt64.ofNat (tx.acct (idx 1)).data.size).toNat = PflOff.size.toNat
      rw [UInt64.toNat_ofNat_of_lt' hLt1, hPflSz]))
  have hv : SpanValid (b.tx.dataPtr 1) PflOff.size := b.tx.slot_dataSpanValid_of_eq (hNd3 1) hSzEq
  have hs := acctFit b.tx hOld hPflSz
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  obtain ⟨⟨⟩, s0, zeroCert, _⟩ := TxForward.fwd_zeroWords (b.tx.dataPtr 1) 0 (PflOff.size >>> 3) b.tx.sPre hv.2
  have zero : zeroWordsRun (b.tx.dataPtr 1) (PflOff.size >>> 3) b.tx.sPre = .ok () s0 := zeroCert.run
  have hs0Mem : s0.mem = (Contract.writeWords (b.tx.dataPtr 1) b.tx.sPre
      (Core.Impl.zeroWordList (PflOff.size.toNat / 8) 0)).mem :=
    writeWords_zeroWordList_eq_zeroWords (by decide) zero
  obtain ⟨z1, _, _, _, z8, _, z32, z64, zKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) zero
  have hzHdr : PortfolioHeader.read s0 (b.tx.dataPtr 1) = zeroHeader := by
    unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
    simp (discharger := decide) only [z8, z32, z64, zKey]
    rfl
  have hZero4 : s0.mem (b.tx.dataPtr 1 + 4) = 0 ∧ s0.mem (b.tx.dataPtr 1 + 5) = 0 ∧
      s0.mem (b.tx.dataPtr 1 + 6) = 0 ∧ s0.mem (b.tx.dataPtr 1 + 7) = 0 :=
    ⟨z8 4 (by decide), z8 5 (by decide), z8 6 (by decide), z8 7 (by decide)⟩
  let s1 := s0.writeU32 (b.tx.dataPtr 1) MAGIC_PORTFOLIO
  let s2 := writePubkey s1 (b.tx.dataPtr 1 + PortfolioHeader.dexOff) b.dexKey
  let s3 := writePubkey s2 (b.tx.dataPtr 1 + PortfolioHeader.ownerOff) b.ownerKey
  have hS1Mem : (s0.writeU64 (b.tx.dataPtr 1 + 0) MAGIC_PORTFOLIO.toUInt64).mem = s1.mem :=
    writeU64_magic_zero_eq_u32 (b.tx.dataPtr 1) s0 hZero4 (by
      have hV := hv.2
      have h976 : PflOff.size.toNat = 976 := rfl
      omega)
  have htMem : t.mem = s3.mem := by
    have hCongr : ∀ (fs : Contract.Words) (u₁ u₂ : SvmState), u₁.mem = u₂.mem →
        (Contract.writeWords (b.tx.dataPtr 1) u₁ fs).mem = (Contract.writeWords (b.tx.dataPtr 1) u₂ fs).mem := by
      intro fs u₁ u₂ hu
      funext addr
      exact DslMultiWrite.writeWords_mem_congr (congrFun hu addr)
    have hStep1 : t.mem = (Contract.writeWords (b.tx.dataPtr 1) s0
        [(PortfolioHeader.magicOff, MAGIC_PORTFOLIO.toUInt64),
         (PortfolioHeader.dexOff, b.dexKey.w0), (PortfolioHeader.dexOff + 8, b.dexKey.w1),
         (PortfolioHeader.dexOff + 16, b.dexKey.w2), (PortfolioHeader.dexOff + 24, b.dexKey.w3),
         (PortfolioHeader.ownerOff, b.ownerKey.w0), (PortfolioHeader.ownerOff + 8, b.ownerKey.w1),
         (PortfolioHeader.ownerOff + 16, b.ownerKey.w2), (PortfolioHeader.ownerOff + 24, b.ownerKey.w3)]).mem := by
      generalize Core.Impl.zeroWordList (PflOff.size.toNat / 8) 0 = zws at hMem hs0Mem
      rw [hMem, DslBranch.writeWords_append]
      exact hCongr _ _ s0 hs0Mem.symm
    rw [hStep1]
    have hStep2 : (Contract.writeWords (b.tx.dataPtr 1)
        (s0.writeU64 (b.tx.dataPtr 1 + PortfolioHeader.magicOff) MAGIC_PORTFOLIO.toUInt64)
        [(PortfolioHeader.dexOff, b.dexKey.w0), (PortfolioHeader.dexOff + 8, b.dexKey.w1),
         (PortfolioHeader.dexOff + 16, b.dexKey.w2), (PortfolioHeader.dexOff + 24, b.dexKey.w3),
         (PortfolioHeader.ownerOff, b.ownerKey.w0), (PortfolioHeader.ownerOff + 8, b.ownerKey.w1),
         (PortfolioHeader.ownerOff + 16, b.ownerKey.w2), (PortfolioHeader.ownerOff + 24, b.ownerKey.w3)]).mem =
      (Contract.writeWords (b.tx.dataPtr 1) s1
        [(PortfolioHeader.dexOff, b.dexKey.w0), (PortfolioHeader.dexOff + 8, b.dexKey.w1),
         (PortfolioHeader.dexOff + 16, b.dexKey.w2), (PortfolioHeader.dexOff + 24, b.dexKey.w3),
         (PortfolioHeader.ownerOff, b.ownerKey.w0), (PortfolioHeader.ownerOff + 8, b.ownerKey.w1),
         (PortfolioHeader.ownerOff + 16, b.ownerKey.w2), (PortfolioHeader.ownerOff + 24, b.ownerKey.w3)]).mem :=
      hCongr _ _ s1 hS1Mem
    dsimp only [Contract.writeWords] at hStep2 ⊢
    exact hStep2.trans (by simp only [s3, s2, writePubkey, UInt64.add_assoc])
  have hS1Ok : PortfolioHeader.set_magic (b.tx.dataPtr 1) MAGIC_PORTFOLIO s0 = .ok () s1 := by
    have hG := hh.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)
    have hRun1 := (TxForward.fwd_storeU32 (b.tx.dataPtr 1) PortfolioHeader.magicOff MAGIC_PORTFOLIO s0 hG.2.1).run
    have hM0 : PortfolioHeader.magicOff = 0 := rfl
    rw [hM0, u64_add_0] at hRun1
    exact hRun1
  obtain ⟨m1, _⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh hS1Ok
  have hNwDex : (b.tx.dataPtr 1 + PortfolioHeader.dexOff).toNat + 32 ≤ 2 ^ 64 := by
    have hG := hh.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)
    omega
  have hNwOwn : (b.tx.dataPtr 1 + PortfolioHeader.ownerOff).toNat + 32 ≤ 2 ^ 64 := by
    have hG := hh.field_noWrap (off := PortfolioHeader.ownerOff) (w := 32) (by decide)
    omega
  obtain ⟨w2, rd2⟩ := writePubkey_structMemWrites (b.tx.dataPtr 1) PortfolioHeader.dexOff b.dexKey s1 s2 hNwDex rfl
  obtain ⟨w3, rd3⟩ := writePubkey_structMemWrites (b.tx.dataPtr 1) PortfolioHeader.ownerOff b.ownerKey s2 s3 hNwOwn rfl
  have m2 : PortfolioHeader.read s2 (b.tx.dataPtr 1) =
      { PortfolioHeader.read s1 (b.tx.dataPtr 1) with dex := b.dexKey } := by
    svm_struct_congr using [w2, rd2, hh]
  have m3 : PortfolioHeader.read s3 (b.tx.dataPtr 1) =
      { PortfolioHeader.read s2 (b.tx.dataPtr 1) with owner := b.ownerKey } := by
    svm_struct_congr using [w3, rd3, hh]
  rw [m2, m1, hzHdr] at m3
  have hTRead : PortfolioHeader.read t (b.tx.dataPtr 1) = PortfolioHeader.read s3 (b.tx.dataPtr 1) :=
    PortfolioHeader.read_eq_of_memStackOr hh
      (show MemStackOr s3 t (fun _ => False) from fun y _ => congrFun htMem y) (fun _ _ h => nomatch h)
  have hWriteSpan : ∀ (base sz : Ptr) (hv' : SpanValid base sz) (st : SvmState) (ws : Contract.Words),
      Contract.Fits sz.toNat ws → MemStackOr st (Contract.writeWords base st ws) (inSpan base sz) := by
    intro base sz hv' st ws hFits
    induction ws generalizing st with
    | nil => exact MemStackOr.refl _ _
    | cons f rest ih =>
      have hf := hFits f (List.mem_cons_self ..)
      have hNw := hv'.field_noWrap (off := f.1) (w := 8) hf
      have hStep : MemStackOr st (st.writeU64 (base + f.1) f.2) (inSpan base sz) :=
        (memStackOr_writeU64 f.2 hNw.2.1).weaken fun y hy => by
          unfold inSpan at hy ⊢
          have hAdd : (base + f.1).toNat = base.toNat + f.1.toNat := hNw.1
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
      exact hStep.trans_same (ih _ fun g hg => hFits g (List.mem_cons_of_mem _ hg))
  have fHdr : MemStackOr s0 t (inSpan (b.tx.dataPtr 1) PortfolioHeader.size) := by
    let hdrWs : Contract.Words :=
      [(PortfolioHeader.magicOff, MAGIC_PORTFOLIO.toUInt64),
       (PortfolioHeader.dexOff, b.dexKey.w0), (PortfolioHeader.dexOff + 8, b.dexKey.w1),
       (PortfolioHeader.dexOff + 16, b.dexKey.w2), (PortfolioHeader.dexOff + 24, b.dexKey.w3),
       (PortfolioHeader.ownerOff, b.ownerKey.w0), (PortfolioHeader.ownerOff + 8, b.ownerKey.w1),
       (PortfolioHeader.ownerOff + 16, b.ownerKey.w2), (PortfolioHeader.ownerOff + 24, b.ownerKey.w3)]
    have hMemS0 : t.mem = (Contract.writeWords (b.tx.dataPtr 1) s0 hdrWs).mem := by
      have hCongr : ∀ (fs : Contract.Words) (u₁ u₂ : SvmState), u₁.mem = u₂.mem →
          (Contract.writeWords (b.tx.dataPtr 1) u₁ fs).mem = (Contract.writeWords (b.tx.dataPtr 1) u₂ fs).mem := by
        intro fs u₁ u₂ hu
        funext addr
        exact DslMultiWrite.writeWords_mem_congr (congrFun hu addr)
      generalize Core.Impl.zeroWordList (PflOff.size.toNat / 8) 0 = zws at hMem hs0Mem
      rw [hMem, DslBranch.writeWords_append]
      exact hCongr _ _ s0 hs0Mem.symm
    have hFrW := hWriteSpan (b.tx.dataPtr 1) PortfolioHeader.size hh s0 hdrWs (fun f hf => by
      simp only [hdrWs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        decide)
    intro y hy
    rw [congrFun hMemS0 y]
    exact hFrW y hy
  have fH : MemStackOr b.tx.sPre t (inSpan (b.tx.dataPtr 1) PflOff.size) :=
    (zeroWords_memStackOr_span hv (by decide) zero).trans_same
      (fHdr.weaken fun _ hx => by
        simp only [inSpan] at hx ⊢
        have h144 : PortfolioHeader.size.toNat = 144 := rfl
        have h976 : PflOff.size.toNat = 976 := rfl
        omega)
  have frame := fH.weaken fun _ hx => slotDirty b.tx (b.allNonDup 1) (List.mem_singleton_self _) hs hx
  obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame
    (b.allNonDup 1) hOld (Nat.le_of_eq (hPflSz.trans (by decide)).symm) writable (target b writable _ hOld)
  refine ⟨⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hProg, hSz.trans (hPflSz.trans (congrArg UInt64.toNat
    portfolioLayout_totalSize.symm)), hdr.trans (hTRead.trans m3), fun j hj => ?_⟩,
      fun funded => (frameCommit1 funded b.tx 1 (b.allNonDup 1) hs fH).2⟩,
    fun b' => ⟨tx.acct (idx 1), hOld, hPflSz, hMagic, fH⟩⟩
  have hm := (by decide : ∀ k < 8, (UInt64.ofNat k * 104).toNat = k * 104) j hj
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have fit (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ 104) : (144 + (UInt64.ofNat j * 104 + o)).toNat + w ≤ 976 := by
    have ha := u64_add_toNat_noWrap (a := UInt64.ofNat j * 104) (b := o) (hm ▸ (by omega : j * 104 + o.toNat < 2 ^ 64))
    rw [u64_add_toNat_noWrap (h144 ▸ ha ▸ hm ▸ (by omega : 144 + (j * 104 + o.toNat) < 2 ^ 64)), ha, hm, h144]
    omega
  have hjLt : (UInt64.ofNat j).toNat < 8 := by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine (slots j hj).trans ((Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr hjLt) fHdr
    (fun _ hS hH => not_inSpan_of_spansDisjoint (portfolioLayout.hdr_disj_slot arr hjLt) hS hH)).trans ?_)
  change Leg.read s0 (b.tx.dataPtr 1 + 144 + UInt64.ofNat j * 104) = zeroLeg
  unfold Leg.read zeroLeg Leg.readBytes
  simp (discharger := decide) only [UInt64.add_assoc, fun o hf => z8 (144 + (UInt64.ofNat j * 104 + o)) (fit o 1 hf),
    fun o hf => z64 (144 + (UInt64.ofNat j * 104 + o)) (fit o 8 hf), fun o hf =>
      zKey (144 + (UInt64.ofNat j * 104 + o)) (fit o 32 hf)]
  rfl
/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records. -/
theorem initPortfolio_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) :=
  have ⟨⟨b, sig, record, frame⟩, old⟩ := initPortfolio_record bounds (fun _ writable => funded _ writable) run
  ⟨⟨b, sig, record, frame funded⟩, old⟩
theorem handleInitPortfolio_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((initPortfolio_effect bounds funded run).1) := (initPortfolio_effect bounds funded run).1
private theorem clearMatcher_bounded : Core.Impl.clearMatcherHandler.toUpdateEv.Bounded :=
  Core.Impl.clearMatcherHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.clearMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hP := hSat (0, Core.Impl.portfolioSpec) (by simp [Core.Impl.clearMatcherHandler])
      simp only [Core.Impl.clearMatcherHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hP.fits (by decide) (by decide), trivial⟩, fun _ _ => trivial⟩⟩⟩)

private theorem bindMatcher_bounded : Core.Impl.bindMatcherHandler.toUpdateEv.Bounded :=
  Core.Impl.bindMatcherHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.bindMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hP := hSat (0, Core.Impl.portfolioSpec) (by simp [Core.Impl.bindMatcherHandler])
      simp only [Core.Impl.bindMatcherHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hP.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

private theorem writeWords_pubkey_mem (base off : Ptr) (k : Pubkey) (s : SvmState) :
    (Contract.writeWords base s
      [(off, k.w0), (off + 8, k.w1), (off + 16, k.w2), (off + 24, k.w3)]).mem =
    (writePubkey s (base + off) k).mem := by
  simp only [Contract.writeWords, writePubkey, UInt64.add_assoc]

open LeanSVM.Verify.Query in
/-- Op 22 preserves every other header field and every leg. -/
theorem setPortfolioMatcher_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  have hDef : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) =
      (do
        if (← Input.numAccounts ACC_MEM_LO) >= 3 then
          let (pfl, owner, matcherCtx, ixSlice, pid) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
          Core.Impl.bindMatcherHandler.run (pure 0)
            (Query.Cursor.fixed (fun i => match i.val with | 0 => pfl | 1 => owner | _ => matcherCtx) ixSlice pid)
        else
          let (pfl, owner, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
          Core.Impl.clearMatcherHandler.run (pure 0)
            (Query.Cursor.fixed (fun i => match i.val with | 0 => pfl | _ => owner) ixSlice pid))
        (serializeTx c metas signers ix p) := rfl
  rw [hDef] at run
  obtain ⟨count, _, ⟨hc, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  have hHv := serializeTx_valid_input_of_bounds c metas signers ix p bounds
  have countLen : count.toNat = metas.length := by
    rw [hc, hHv.numAccsEq, txAccSpecs_length,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hCore : ∃ (b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p) (old : ChainAcct),
      c.accts b.pflKey = some old ∧ old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ metaIsWritable metas b.pflKey = true ∧
      (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
      SpanValid (b.tx.dataPtr 0) PflOff.size ∧
      t.mem = (writePubkey b.tx.sPre (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff)
        ((metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero)).mem := by
    split at run
    · rename_i hGe3
      have h3 : 3 ≤ metas.length := countLen ▸ UInt64.le_iff_toNat_le.mp hGe3
      obtain ⟨⟨pfl, owner, matcherCtx, ixSlice, pid⟩, s1, hUnp, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨rfl, b3, hNd3, hPfl, hOwnP, hMtch, hIxEq, hPidEq⟩ := unpack3_bundle bounds hUnp
      let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
      have hNd (j : Fin 3) : tx.nonDup ⟨j.val, Nat.lt_of_lt_of_le j.isLt b3.hLen⟩ = true :=
        congrArg (!·) (b3.hNonDup j (hNd3 j))
      subst hPfl hOwnP hMtch hIxEq hPidEq
      let idx : Fin 3 → Fin metas.length := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt b3.hLen⟩
      let x := Query.inputs c metas signers ix p idx
      have hCurEq : (
          (Query.Cursor.fixed
            (fun i => match i.val with | 0 => b3.slotPtr 0 | 1 => b3.slotPtr 1 | _ => b3.slotPtr 2) ({
              ptr := afterAccsPtr ACC_MEM_LO b3.specs + 8, len := UInt64.ofNat ix.size }) b3.progIdPtr) :
          Query.Cursor (Fin 3)) = Query.slotCursor tx idx := by
        congr 1
        funext i
        rcases i with ⟨iv, hiv⟩
        have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        all_goals rfl
      dsimp only at run
      rw [hCurEq] at run
      have hPost := Core.Impl.bindMatcherHandler.backward_ok bindMatcher_bounded
        (x := x) (cur := Query.slotCursor tx idx) (s := tx.sPre) (w := tx.sPre) (post := t) (slot := 0)
        tx.ixSlice_len_toNat (fun hIx => Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx) rfl run
      obtain ⟨hIx1, hSat, _, hRest⟩ := hPost
      have hP := hSat (0, Core.Impl.portfolioSpec) (by simp [Core.Impl.bindMatcherHandler])
      have hS := hSat (1, Core.Impl.signerSpec) (by simp [Core.Impl.bindMatcherHandler])
      cases hRd : Core.Impl.bindMatcherHandler.read.eval x with
      | error _ => simp [hRd] at hRest
      | ok k =>
        rw [hRd] at hRest
        dsimp only [Core.Impl.bindMatcherHandler, Pure.pure, Query.Scalar.pure] at hRest
        svm_query_ok [Core.Impl.bindMatcherHandler, Core.Impl.readKey, PortfolioHeader.ownerOff] at hRd
        obtain ⟨hSz, hOwnEq, hKeq⟩ := hRd
        subst hKeq
        have hSig : (metas[1]'(by omega)).key ∈ signers := by
          have h := hS.signer rfl
          exact decide_eq_true_eq.mp h
        have hUnp2 : Lifecycle.SetPortfolioMatcherBaseAccs.unpack ACC_MEM_LO tx.sPre =
            .ok (tx.slotPtr 0, tx.slotPtr 1, tx.ixSlice, tx.progIdPtr) tx.sPre := by
          unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack
          have hp := TxForward.fwd_unpack2 tx PErr.aliasedAccounts (by omega)
            (fun i hi => by
              have h := hNd ⟨i.val, by omega⟩
              simpa using h)
          rw [bind_ok hp.run]
          dsimp only
          have hDec := Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx1
          have hIs : AccountView.isSigner (tx.slotPtr 1) tx.sPre = .ok true tx.sPre := by
            have h := hDec.signer 1
            change AccountView.isSigner (tx.slotPtr 1) tx.sPre = .ok (x.signer 1) tx.sPre at h
            rw [h, hS.signer rfl]
          have hSg : (checkSigner (tx.slotPtr 1)) tx.sPre = .ok () tx.sPre := by
            unfold checkSigner AccountView.requireSigner
            rw [bind_ok hIs]
            rfl
          change (checkSigner (tx.slotPtr 1) >>= _) tx.sPre = _
          rw [bind_ok hSg]
          rfl
        obtain ⟨_, b, _, _, _, _⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds hUnp2
        have hSzNat : (tx.acct ⟨0, by omega⟩).data.size = PflOff.size.toNat := by
          have hLt : (tx.acct ⟨0, by omega⟩).data.size < 2 ^ 64 := by
            have h := bounds.2.1 (metas[0]'(by omega)) (List.getElem_mem _)
            change (tx.acct ⟨0, by omega⟩).data.size + _ < 2 ^ 64 at h
            omega
          have hEq := congrArg UInt64.toNat hSz
          rw [UInt64.toNat_ofNat'] at hEq
          exact (Nat.mod_eq_of_lt hLt).symm.trans hEq
        have hOld : c.accts b.pflKey = some (tx.acct ⟨0, by omega⟩) :=
          AbstractVaultSpecs.present_of_data_size_pos (by
            change 0 < (tx.acct ⟨0, by omega⟩).data.size
            rw [hSzNat]
            decide)
        have hSpan : SpanValid (b.tx.dataPtr 0) PflOff.size := by
          have hSv := (b.tx.slot_spanValid (b.allNonDup 0)).1
          have hSzEq : UInt64.ofNat (b.tx.acct 0).data.size = PflOff.size := hSz
          simpa [hSzEq] using hSv
        have hK2 : x.key 2 = (metas[2]?.map TxAccMeta.key).getD Pubkey.zero := by
          simp [x, Query.inputs, idx, List.getElem?_eq_getElem (show 2 < metas.length by omega)]
        refine ⟨b, tx.acct ⟨0, by omega⟩, hOld, hP.owner, hSzNat, hP.tag 0 MAGIC_PORTFOLIO rfl,
          hP.writable rfl, decide_eq_true_eq.mp hOwnEq, hSig, hSpan, ?_⟩
        rw [hRest.1, ← hK2]
        exact writeWords_pubkey_mem (b.tx.dataPtr 0) PortfolioHeader.matcherCtxOff (x.key 2) b.tx.sPre
    · rename_i hLt3
      have h2Le : metas.length ≤ 2 :=
        countLen ▸ Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hLt3))
      obtain ⟨⟨pfl, owner, ixSlice, pid⟩, s1, hUnp, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨rfl, b2, hNd2, hPfl, hOwnP, hIxEq, hPidEq⟩ := unpack2_bundle bounds hUnp
      have hLen2 : 2 ≤ metas.length := b2.hLen
      let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
      have hNd (j : Fin 2) : tx.nonDup ⟨j.val, Nat.lt_of_lt_of_le j.isLt b2.hLen⟩ = true :=
        congrArg (!·) (b2.hNonDup j (hNd2 j))
      subst hPfl hOwnP hIxEq hPidEq
      let idx : Fin 2 → Fin metas.length := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt b2.hLen⟩
      let x := Query.inputs c metas signers ix p idx
      have hCurEq : (
          (Query.Cursor.fixed (fun i => match i.val with | 0 => b2.slotPtr 0 | _ => b2.slotPtr 1)
            ({ ptr := afterAccsPtr ACC_MEM_LO b2.specs + 8, len := UInt64.ofNat ix.size }) b2.progIdPtr) :
          Query.Cursor (Fin 2)) = Query.slotCursor tx idx := by
        congr 1
        funext i
        rcases i with ⟨iv, hiv⟩
        have hcases : iv = 0 ∨ iv = 1 := by omega
        rcases hcases with rfl | rfl
        all_goals rfl
      dsimp only at run
      rw [hCurEq] at run
      have hPost := Core.Impl.clearMatcherHandler.backward_ok clearMatcher_bounded
        (x := x) (cur := Query.slotCursor tx idx) (s := tx.sPre) (w := tx.sPre) (post := t) (slot := 0)
        tx.ixSlice_len_toNat (fun hIx => Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx) rfl run
      obtain ⟨hIx1, hSat, _, hRest⟩ := hPost
      have hP := hSat (0, Core.Impl.portfolioSpec) (by simp [Core.Impl.clearMatcherHandler])
      have hS := hSat (1, Core.Impl.signerSpec) (by simp [Core.Impl.clearMatcherHandler])
      cases hRd : Core.Impl.clearMatcherHandler.read.eval x with
      | error _ => simp [hRd] at hRest
      | ok u =>
        rw [hRd] at hRest
        dsimp only [Core.Impl.clearMatcherHandler, Pure.pure, Query.Scalar.pure] at hRest
        svm_query_ok [Core.Impl.clearMatcherHandler, PortfolioHeader.ownerOff] at hRd
        obtain ⟨hSz, hOwnEq⟩ := hRd
        have hSig : (metas[1]'(by omega)).key ∈ signers := decide_eq_true_eq.mp (hS.signer rfl)
        have hUnp2 : Lifecycle.SetPortfolioMatcherBaseAccs.unpack ACC_MEM_LO tx.sPre =
            .ok (tx.slotPtr 0, tx.slotPtr 1, tx.ixSlice, tx.progIdPtr) tx.sPre := by
          unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack
          change (LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts >>= _) (serializeTx c metas signers ix p) = _
          rw [bind_ok hUnp]
          dsimp only
          have hDec := Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx1
          have hIs : AccountView.isSigner (tx.slotPtr 1) tx.sPre = .ok true tx.sPre := by
            have h := hDec.signer 1
            change AccountView.isSigner (tx.slotPtr 1) tx.sPre = .ok (x.signer 1) tx.sPre at h
            rw [h, hS.signer rfl]
          have hSg : (checkSigner (tx.slotPtr 1)) tx.sPre = .ok () tx.sPre := by
            unfold checkSigner AccountView.requireSigner
            rw [bind_ok hIs]
            rfl
          change (checkSigner (tx.slotPtr 1) >>= _) tx.sPre = _
          rw [bind_ok hSg]
          rfl
        obtain ⟨_, b, _, _, _, _⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds hUnp2
        have hSzNat : (tx.acct ⟨0, by omega⟩).data.size = PflOff.size.toNat := by
          have hLt : (tx.acct ⟨0, by omega⟩).data.size < 2 ^ 64 := by
            have h := bounds.2.1 (metas[0]'(by omega)) (List.getElem_mem _)
            change (tx.acct ⟨0, by omega⟩).data.size + _ < 2 ^ 64 at h
            omega
          have hEq := congrArg UInt64.toNat hSz
          rw [UInt64.toNat_ofNat'] at hEq
          exact (Nat.mod_eq_of_lt hLt).symm.trans hEq
        have hOld : c.accts b.pflKey = some (tx.acct ⟨0, by omega⟩) :=
          AbstractVaultSpecs.present_of_data_size_pos (by
            change 0 < (tx.acct ⟨0, by omega⟩).data.size
            rw [hSzNat]
            decide)
        have hSpan : SpanValid (b.tx.dataPtr 0) PflOff.size := by
          have hSv := (b.tx.slot_spanValid (b.allNonDup 0)).1
          have hSzEq : UInt64.ofNat (b.tx.acct 0).data.size = PflOff.size := hSz
          simpa [hSzEq] using hSv
        have hKNone : (metas[2]?.map TxAccMeta.key).getD Pubkey.zero = Pubkey.zero := by
          rw [List.getElem?_eq_none (by omega)]
          rfl
        refine ⟨b, tx.acct ⟨0, by omega⟩, hOld, hP.owner, hSzNat, hP.tag 0 MAGIC_PORTFOLIO rfl,
          hP.writable rfl, decide_eq_true_eq.mp hOwnEq, hSig, hSpan, ?_⟩
        rw [hRest.1, hKNone]
        exact writeWords_pubkey_mem (b.tx.dataPtr 0) PortfolioHeader.matcherCtxOff Pubkey.zero b.tx.sPre
  obtain ⟨b, old, hold, hProg, size, hMagic, writable, hAuth, hSig, hv, hMemEq⟩ := hCore
  have nd0 := b.allNonDup 0
  have sz := acctFit b.tx hold size
  have readPre : PortfolioHeader.readBytes old.data = PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hold ▸ PortfolioHeader.readBytes_eq_read_pre b.tx nd0 (Nat.le_trans (by decide) sz)
  have hh : SpanValid (b.tx.dataPtr 0) PortfolioHeader.size :=
    portfolioLayout.hdr_spanValid (portfolioLayout.frame_of_spanValid hv)
  have hNw32 : (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff).toNat + 32 ≤ 2 ^ 64 :=
    (hh.subspan (off := PortfolioHeader.matcherCtxOff) (subSz := 32) (by decide)).2 |> Nat.le_of_lt
  obtain ⟨writes, hRdK⟩ := writePubkey_structMemWrites (b.tx.dataPtr 0) PortfolioHeader.matcherCtxOff _
    b.tx.sPre t hNw32 hMemEq
  have hHdrPost : PortfolioHeader.read t (b.tx.dataPtr 0) =
      { PortfolioHeader.readBytes old.data with
        matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero } := by
    rw [readPre]
    svm_struct_congr using [writes, hRdK, hh]
  obtain ⟨frame, hUnt⟩ := frameCommit1 funded b.tx ⟨0, by decide⟩ nd0 sz (fieldWithin hv (by decide) writes)
  obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame nd0 hold
    (Nat.le_of_eq (size.trans (by decide)).symm) writable (funded _ writable _ hold)
  refine ⟨⟨b, old, hold, hAuth, hSig, a, ha, hOwn.trans hProg,
    hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)),
    ar.trans hHdrPost,
    legs.trans ((accountEq b.tx hold ▸ (portfolioLayout.readBytes_pre b.tx nd0 sz).2.2) ▸
      portfolioLayout.slotList_after_header_write (portfolioLayout.frame_of_spanValid hv)
      (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) writes), hUnt⟩,
    fun b' => ?_⟩
  have hSameKey : b'.pflKey = b.pflKey := rfl
  have hSameData : b'.pflData = b.pflData := rfl
  exact ⟨old, hSameKey ▸ hold, hProg, size, hMagic, hSameData ▸ fieldWithin hv (by decide) writes⟩
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((setPortfolioMatcher_effect bounds funded run).1) := (setPortfolioMatcher_effect bounds funded run).1
private theorem writeWords_mem_congr' (base : Ptr) (fs : Contract.Words) {u₁ u₂ : SvmState}
    (hu : u₁.mem = u₂.mem) :
    (Contract.writeWords base u₁ fs).mem = (Contract.writeWords base u₂ fs).mem := by
  funext addr
  exact DslMultiWrite.writeWords_mem_congr (congrFun hu addr)

/-- Pure 3-stage terminal dust & orphan sweep for Op 16 (`ResolveMarket`) when `totalPosPnl = 0`. -/
def resolveDustSweepPure (d : Dex) (m : Market) : Dex × Market :=
  let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
  let (d1, m1) :=
    if m.realizedPool > 0 then
      let rp := m.realizedPool
      if hasIns then
        ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
         { m with realizedPool := 0, insurance := m.insurance + rp })
      else if hasRew then
        ({ d with totalResidual := d.totalResidual - rp, totalRewards := d.totalRewards + rp },
         { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + rp })
      else
        ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
         { m with realizedPool := 0, insurance := m.insurance + rp })
    else (d, m)
  let (d2, m2) :=
    if !hasIns && hasRew then
      if m1.insurance > 0 then
        ({ d1 with totalInsurance := d1.totalInsurance - m1.insurance, totalRewards := d1.totalRewards + m1.insurance },
         { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance })
      else (d1, { m1 with insFronted := 0 })
    else (d1, { m1 with insFronted := 0 })
  if !hasBuf && m2.buffer > 0 then
    if hasRew then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalRewards := d2.totalRewards + m2.buffer },
       { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer })
    else if hasIns then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalInsurance := d2.totalInsurance + m2.buffer },
       { m2 with buffer := 0, insurance := m2.insurance + m2.buffer })
    else (d2, m2)
  else (d2, m2)

/-- Overflow/underflow bounds for the 3-stage Op 16 terminal sweep when `totalPosPnl = 0`. -/
def ResolveSweepBounds (d0 : Dex) (m0 : Market) : Prop :=
  let hasIns := decide (m0.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m0.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m0.rewardRecipient ≠ Pubkey.zero)
  let rp := m0.realizedPool
  let toIns1 := if (hasIns || !hasRew) = true then rp else 0
  let toRew1 := if (!hasIns && hasRew) = true then rp else 0
  let ins1 := m0.insurance + toIns1
  let tIns1 := d0.totalInsurance + toIns1
  let tRew1 := d0.totalRewards + toRew1
  let oIns := if (!hasIns && hasRew) = true then ins1 else 0
  let tIns2 := tIns1 - oIns
  let tRew2 := tRew1 + oIns
  let oBuf := if (!hasBuf && (hasRew || hasIns)) = true then m0.buffer else 0
  let bufRew := if hasRew = true then oBuf else 0
  let bufIns := if (!hasRew && hasIns) = true then oBuf else 0
  rp ≤ d0.totalResidual ∧
  d0.totalInsurance.toNat + toIns1.toNat < 2 ^ 64 ∧
  d0.totalRewards.toNat + toRew1.toNat < 2 ^ 64 ∧
  oIns ≤ tIns1 ∧
  tRew1.toNat + oIns.toNat < 2 ^ 64 ∧
  oBuf ≤ d0.totalBuffer ∧
  tRew2.toNat + bufRew.toNat < 2 ^ 64 ∧
  tIns2.toNat + bufIns.toNat < 2 ^ 64

/-- Exact post-state relation for Op 16 (`ResolveMarket`): deterministic dust sweep + 5-bucket conservation. -/
abbrev ResolveMarketPost (d0 : Dex) (m0 : Market) (d1 : Dex) (m1 : Market) : Prop :=
  let mMid : Market := { m0 with
    status := STATUS_RESOLVED, insFronted := 0,
    resolvedNum := min m0.realizedPool m0.totalPosPnl, resolvedDen := m0.totalPosPnl }
  (d1, m1) = (if m0.totalPosPnl == 0 then resolveDustSweepPure d0 mMid else (d0, mMid)) ∧
  d1.totalCapital.toNat + d1.totalInsurance.toNat + d1.totalResidual.toNat +
    d1.totalRewards.toNat + d1.totalBuffer.toNat =
  d0.totalCapital.toNat + d0.totalInsurance.toNat + d0.totalResidual.toNat +
    d0.totalRewards.toNat + d0.totalBuffer.toNat ∧
  (m0.insuranceAuth ≠ Pubkey.zero → m0.insurance.toNat ≤ m1.insurance.toNat) ∧
  m1.buffer.toNat ≤ m0.buffer.toNat ∧
  (m0.totalPosPnl = 0 → ResolveSweepBounds d0 m0)

theorem resolveMarket_bounded : Core.Impl.resolveMarketHandler.toUpdateNEv.Bounded :=
  Core.Impl.resolveMarketHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hD := hSat (0, Core.Impl.simpleDexSpec true)
        (by simp [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2])
      have hM := hSat (1, Core.Impl.marketSpec)
        (by simp [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2])
      have hKey : ∀ off : UInt64,
          Query.Fits x 1 off 8 → Query.Fits x 1 (off + 8) 8 →
          Query.Fits x 1 (off + 16) 8 → Query.Fits x 1 (off + 24) 8 →
          (Core.Impl.readFieldKey (l := 1) 1 off).bounded x :=
        fun _ h0 h1 h2 h3 => ⟨h0, fun _ _ => ⟨h1, fun _ _ => ⟨h2, fun _ _ => ⟨h3, fun _ _ => trivial⟩⟩⟩⟩
      simp only [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨⟨hM.fits (by decide) (by decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨hD.fits (by decide) (by decide), fun _ _ => ⟨hD.fits (by decide) (by decide), fun _ _ =>
        ⟨hKey _ (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨hKey _ (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
        ⟨hKey _ (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide))
            (hM.fits (by decide) (by decide)) (hM.fits (by decide) (by decide)), fun _ _ =>
          trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

private theorem pubkeyEq4_zero_iff (k : Pubkey) :
    DslArith.pubkeyEq4 k Pubkey.zero = decide (k = Pubkey.zero) := by
  rcases k with ⟨w0, w1, w2, w3⟩
  unfold DslArith.pubkeyEq4 Pubkey.zero
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem u64_sub_toNat_of_le' {a b : UInt64} (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b h

private theorem scalar_sub_bind_ok {α : Type} {a b : UInt64} {k : UInt64 → Query.Scalar α} {r : α}
    (h : (Query.Scalar.sub a b >>= k).eval = .ok r) :
    b ≤ a ∧ (a - b).toNat = a.toNat - b.toNat ∧ (k (a - b)).eval = .ok r := by
  simp only [Bind.bind, Query.Scalar.bind, Query.Scalar.sub, Except.bind] at h
  by_cases hGe : a ≥ b
  · rw [ite_eq_left hGe] at h
    exact ⟨hGe, UInt64.toNat_sub_of_le a b hGe, h⟩
  · rw [ite_eq_right hGe] at h
    cases h

private theorem scalar_add_bind_ok {α : Type} {a b : UInt64} {k : UInt64 → Query.Scalar α} {r : α}
    (h : (Query.Scalar.add a b >>= k).eval = .ok r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat ∧ (k (a + b)).eval = .ok r := by
  simp only [Bind.bind, Query.Scalar.bind, Query.Scalar.add, Except.bind] at h
  by_cases hLt : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left hLt] at h
    exact ⟨hLt, u64_add_toNat_noWrap hLt, h⟩
  · rw [ite_eq_right hLt] at h
    cases h

private theorem except_bind_ite_ok {β : Type} {c : Bool} {e : UInt64} {k : Unit → Except UInt64 β} {r : β}
    (h : Except.bind (if c = true then Except.ok () else Except.error e) k = .ok r) :
    c = true ∧ k () = .ok r := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

private theorem resolveDustSweep_stage1 (hi hr : Bool) (d : Dex) (m : Market) :
    (if m.realizedPool > 0 then
      let rp := m.realizedPool
      if hi then ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
        { m with realizedPool := 0, insurance := m.insurance + rp })
      else if hr then ({ d with totalResidual := d.totalResidual - rp, totalRewards := d.totalRewards + rp },
        { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + rp })
      else ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
        { m with realizedPool := 0, insurance := m.insurance + rp })
    else (d, m)) =
    let toIns := if (hi || !hr) = true then m.realizedPool else 0
    let toRew := if (!hi && hr) = true then m.realizedPool else 0
    ({ d with totalResidual := d.totalResidual - m.realizedPool,
              totalInsurance := d.totalInsurance + toIns, totalRewards := d.totalRewards + toRew },
     { m with realizedPool := 0, insurance := m.insurance + toIns, rewardAccrued := m.rewardAccrued + toRew }) := by
  have hPos : ∀ u : UInt64, u ≠ 0 → u > 0 := fun u h =>
    UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
  have h0Gt : ¬ ((0 : UInt64) > 0) := by decide
  by_cases hRp : m.realizedPool = 0
  · have hM0 : { m with realizedPool := 0 } = m := by
      cases m
      simp at hRp
      simp [hRp]
    cases hi
    all_goals cases hr
    all_goals simp [hRp, h0Gt, hM0]
  · cases hi
    all_goals cases hr
    all_goals simp [hPos _ hRp]

private theorem resolveDustSweep_stage2 (hi hr : Bool) (d : Dex) (m : Market) :
    (if !hi && hr then
      if m.insurance > 0 then
        ({ d with totalInsurance := d.totalInsurance - m.insurance, totalRewards := d.totalRewards + m.insurance },
         { m with insFronted := 0, insurance := 0, rewardAccrued := m.rewardAccrued + m.insurance })
      else (d, { m with insFronted := 0 })
    else (d, { m with insFronted := 0 })) =
    let oIns := if (!hi && hr) = true then m.insurance else 0
    ({ d with totalInsurance := d.totalInsurance - oIns, totalRewards := d.totalRewards + oIns },
     { m with insFronted := 0, insurance := if oIns > 0 then 0 else m.insurance,
              rewardAccrued := m.rewardAccrued + oIns }) := by
  have hPos : ∀ u : UInt64, u ≠ 0 → u > 0 := fun u h =>
    UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
  have h0Gt : ¬ ((0 : UInt64) > 0) := by decide
  by_cases hI : m.insurance = 0
  · cases hi
    all_goals cases hr
    all_goals simp [hI, h0Gt]
  · cases hi
    all_goals cases hr
    all_goals simp [hPos _ hI, h0Gt]

private theorem resolveDustSweep_stage3 (hi hr hb : Bool) (d : Dex) (m : Market) :
    (if !hb && m.buffer > 0 then
      if hr then ({ d with totalBuffer := d.totalBuffer - m.buffer, totalRewards := d.totalRewards + m.buffer },
        { m with buffer := 0, rewardAccrued := m.rewardAccrued + m.buffer })
      else if hi then
        ({ d with totalBuffer := d.totalBuffer - m.buffer, totalInsurance := d.totalInsurance + m.buffer },
        { m with buffer := 0, insurance := m.insurance + m.buffer })
      else (d, m)
    else (d, m)) =
    let oBuf := if (!hb && (hr || hi)) = true then m.buffer else 0
    let bufRew := if hr = true then oBuf else 0
    let bufIns := if (!hr && hi) = true then oBuf else 0
    ({ d with totalBuffer := d.totalBuffer - oBuf, totalInsurance := d.totalInsurance + bufIns,
              totalRewards := d.totalRewards + bufRew },
     { m with buffer := if oBuf > 0 then 0 else m.buffer, insurance := m.insurance + bufIns,
              rewardAccrued := m.rewardAccrued + bufRew }) := by
  have hPos : ∀ u : UInt64, u ≠ 0 → u > 0 := fun u h =>
    UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
  have h0Gt : ¬ ((0 : UInt64) > 0) := by decide
  by_cases hB : m.buffer = 0
  · have hM0 : { m with buffer := 0 } = m := by
      cases m
      simp at hB
      simp [hB]
    cases hi
    all_goals cases hr
    all_goals cases hb
    all_goals simp [hB, h0Gt, hM0]
  · cases hi
    all_goals cases hr
    all_goals cases hb
    all_goals simp [hPos _ hB, h0Gt]

private theorem dex_upd3 (d : Dex) (r i1 w1 i2 w2 b3 i3 w3 : UInt64) :
    { d with totalResidual := r, totalInsurance := i3, totalBuffer := b3, totalRewards := w3 } =
    ({ ({ ({ d with totalResidual := r, totalInsurance := i1, totalRewards := w1 } : Dex) with
        totalInsurance := i2, totalRewards := w2 } : Dex) with
      totalBuffer := b3, totalInsurance := i3, totalRewards := w3 } : Dex) := rfl

private theorem mkt_upd3 (m : Market) (st : UInt8) (rn rd i1 w1 i2 w2 b3 i3 w3 : UInt64) :
    let mMid : Market := { m with status := st, insFronted := 0, resolvedNum := rn, resolvedDen := rd }
    { mMid with realizedPool := 0, insurance := i3, buffer := b3, rewardAccrued := w3 } =
    ({ ({ ({ mMid with realizedPool := 0, insurance := i1, rewardAccrued := w1 } : Market) with
        insFronted := 0, insurance := i2, rewardAccrued := w2 } : Market) with
      buffer := b3, insurance := i3, rewardAccrued := w3 } : Market) := rfl

private theorem sweep_compose {α β γ : Type} {f1 a1 : α} (h1 : f1 = a1)
    {g2 : α → β} {b2 : β} (h2 : g2 a1 = b2) {g3 : β → γ} {c3 : γ} (h3 : g3 b2 = c3) :
    g3 (g2 f1) = c3 := by
  rw [h1, h2, h3]

private theorem resolveDustSweepPure_eq_3stage (d0 : Dex) (m0 : Market) :
    let hi := decide (m0.insuranceAuth ≠ Pubkey.zero)
    let hr := decide (m0.rewardRecipient ≠ Pubkey.zero)
    let hb := decide (m0.bufferAuth ≠ Pubkey.zero)
    let toIns1 := if (hi || !hr) = true then m0.realizedPool else 0
    let toRew1 := if (!hi && hr) = true then m0.realizedPool else 0
    let d1 : Dex :=
      { d0 with totalResidual := d0.totalResidual - m0.realizedPool
                totalInsurance := d0.totalInsurance + toIns1
                totalRewards := d0.totalRewards + toRew1 }
    let m1 : Market :=
      { m0 with realizedPool := 0
                insurance := m0.insurance + toIns1
                rewardAccrued := m0.rewardAccrued + toRew1 }
    let oIns := if (!hi && hr) = true then m1.insurance else 0
    let d2 : Dex :=
      { d1 with totalInsurance := d1.totalInsurance - oIns
                totalRewards := d1.totalRewards + oIns }
    let m2 : Market :=
      { m1 with insFronted := 0
                insurance := if oIns > 0 then 0 else m1.insurance
                rewardAccrued := m1.rewardAccrued + oIns }
    let oBuf := if (!hb && (hr || hi)) = true then m2.buffer else 0
    let bufRew := if hr = true then oBuf else 0
    let bufIns := if (!hr && hi) = true then oBuf else 0
    resolveDustSweepPure d0 m0 =
      ({ d2 with totalBuffer := d2.totalBuffer - oBuf, totalInsurance := d2.totalInsurance + bufIns,
                 totalRewards := d2.totalRewards + bufRew },
       { m2 with buffer := if oBuf > 0 then 0 else m2.buffer, insurance := m2.insurance + bufIns,
                 rewardAccrued := m2.rewardAccrued + bufRew }) :=
  let hi := decide (m0.insuranceAuth ≠ Pubkey.zero)
  let hr := decide (m0.rewardRecipient ≠ Pubkey.zero)
  let hb := decide (m0.bufferAuth ≠ Pubkey.zero)
  sweep_compose
    (g2 := fun p1 : Dex × Market =>
      let (d1, m1) := p1
      if !hi && hr then
        if m1.insurance > 0 then
          ({ d1 with totalInsurance := d1.totalInsurance - m1.insurance
                     totalRewards := d1.totalRewards + m1.insurance },
           { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance })
        else (d1, { m1 with insFronted := 0 })
      else (d1, { m1 with insFronted := 0 }))
    (g3 := fun p2 : Dex × Market =>
      let (d2, m2) := p2
      if !hb && m2.buffer > 0 then
        if hr then
          ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalRewards := d2.totalRewards + m2.buffer },
           { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer })
        else if hi then
          ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalInsurance := d2.totalInsurance + m2.buffer },
           { m2 with buffer := 0, insurance := m2.insurance + m2.buffer })
        else (d2, m2)
      else (d2, m2))
    (resolveDustSweep_stage1 hi hr d0 m0)
    (resolveDustSweep_stage2 hi hr _ _)
    (resolveDustSweep_stage3 hi hr hb _ _)

private theorem resolveDustSweep_scalar_eq (d0 : Dex) (m0 : Market) :
    let hi := decide (m0.insuranceAuth ≠ Pubkey.zero)
    let hr := decide (m0.rewardRecipient ≠ Pubkey.zero)
    let hb := decide (m0.bufferAuth ≠ Pubkey.zero)
    let mMid : Market := { m0 with
      status := STATUS_RESOLVED, insFronted := 0,
      resolvedNum := min m0.realizedPool 0, resolvedDen := 0 }
    let dust := m0.realizedPool
    let toIns1 := if (hi || !hr) = true then dust else 0
    let toRew1 := if (!hi && hr) = true then dust else 0
    let ins1 := m0.insurance + toIns1
    let tIns1 := d0.totalInsurance + toIns1
    let rew1 := m0.rewardAccrued + toRew1
    let tRew1 := d0.totalRewards + toRew1
    let tRes1 := d0.totalResidual - dust
    let oIns := if (!hi && hr) = true then ins1 else 0
    let ins2 := if oIns > 0 then 0 else ins1
    let tIns2 := tIns1 - oIns
    let rew2 := rew1 + oIns
    let tRew2 := tRew1 + oIns
    let oBuf := if (!hb && (hr || hi)) = true then m0.buffer else 0
    let buf3 := if oBuf > 0 then 0 else m0.buffer
    let tBuf3 := d0.totalBuffer - oBuf
    let bufRew := if hr = true then oBuf else 0
    let bufIns := if (!hr && hi) = true then oBuf else 0
    ({ d0 with
        totalResidual := tRes1
        totalInsurance := tIns2 + bufIns
        totalBuffer := tBuf3
        totalRewards := tRew2 + bufRew },
     { mMid with
        realizedPool := 0
        insurance := ins2 + bufIns
        buffer := buf3
        rewardAccrued := rew2 + bufRew }) =
    resolveDustSweepPure d0 mMid := by
  intro hi hr hb mMid
  rw [resolveDustSweepPure_eq_3stage d0 mMid]

private theorem u32_write_self (base : Ptr) (s : SvmState) (_hNw : base.toNat + 4 < 2 ^ 64) :
    (s.writeU32 base (s.readU32 base)).mem = s.mem := by
  have hBytes : ∀ b0 b1 b2 b3 : UInt8,
      let u : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      u.toUInt16.toUInt8 = b0 ∧ (u.toUInt16 >>> 8).toUInt8 = b1 ∧
      (u >>> 16).toUInt16.toUInt8 = b2 ∧ ((u >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
    intro b0 b1 b2 b3 u
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [u]
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  have hB := hBytes (s.mem base) (s.mem (base + 1)) (s.mem (base + 2)) (s.mem (base + 3))
  have hRd : s.readU32 base = (s.mem base).toUInt32 ||| ((s.mem (base + 1)).toUInt32 <<< 8) |||
      ((s.mem (base + 2)).toUInt32 <<< 16) ||| ((s.mem (base + 3)).toUInt32 <<< 24) := by
    simp [SvmState.readU32]
  rw [hRd]
  simp only [SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  have e0 : (s.writeU8 base (s.mem base)).mem = s.mem := writeU8_eq_self rfl
  have e1 : ((s.writeU8 base (s.mem base)).writeU8 (base + 1) (s.mem (base + 1))).mem = s.mem :=
    (writeU8_eq_self (congrFun e0 _)).trans e0
  have e2 : (((s.writeU8 base (s.mem base)).writeU8 (base + 1) (s.mem (base + 1))).writeU8
      (base + 2) (s.mem (base + 2))).mem = s.mem := (writeU8_eq_self (congrFun e1 _)).trans e1
  exact (writeU8_eq_self (congrFun e2 _)).trans e2

private theorem writeU64_patch_byte4 (base : Ptr) (s : SvmState) (b : UInt8) (hNw : base.toNat + 8 < 2 ^ 64) :
    (s.writeU64 (base + Market.magicOff)
      ((s.readU64 (base + Market.magicOff) &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
        (b.toUInt64 <<< (Market.statusOff * 8)))).mem =
    (s.writeU8 (base + Market.statusOff) b).mem := by
  have hM0 : Market.magicOff = 0 := rfl
  have hS4 : Market.statusOff = 4 := rfl
  rw [hM0, hS4, u64_add_0]
  have hLoHi : ∀ (lo hi : UInt32),
      let w : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
      let w' : UInt64 := (w &&& ~~~((0xFF : UInt64) <<< (4 * 8))) ||| (b.toUInt64 <<< (4 * 8))
      w'.toUInt32 = lo ∧ (w' >>> 32).toUInt32 = (hi &&& 0xFFFFFF00) ||| b.toUInt32 := by
    intro lo hi w w'
    constructor
    all_goals
      dsimp only [w', w]
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
          j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
          j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
          j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
      rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  have hHiBytes : ∀ (b0 b1 b2 b3 : UInt8),
      let hi : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      let hi' : UInt32 := (hi &&& 0xFFFFFF00) ||| b.toUInt32
      hi'.toUInt16.toUInt8 = b ∧ (hi'.toUInt16 >>> 8).toUInt8 = b1 ∧
      (hi' >>> 16).toUInt16.toUInt8 = b2 ∧ ((hi' >>> 16).toUInt16 >>> 8).toUInt8 = b3 := by
    intro b0 b1 b2 b3 hi hi'
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [hi', hi]
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  have ⟨hLo, hHi⟩ := hLoHi (s.readU32 base) (s.readU32 (base + 4))
  change ((s.writeU32 base _).writeU32 (base + 4) _).mem = (s.writeU8 (base + 4) b).mem
  have hRd64 : s.readU64 base = (s.readU32 base).toUInt64 ||| ((s.readU32 (base + 4)).toUInt64 <<< 32) := rfl
  rw [hRd64, hLo, hHi]
  have hS1Mem : (s.writeU32 base (s.readU32 base)).mem = s.mem := u32_write_self base s (by omega)
  have hCongr32 : ∀ (u₁ u₂ : SvmState) (a : Ptr) (v : UInt32), u₁.mem = u₂.mem →
      (u₁.writeU32 a v).mem = (u₂.writeU32 a v).mem := by
    intro u₁ u₂ a v hu
    funext x
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, congrFun hu x]
  rw [hCongr32 _ s (base + 4) _ hS1Mem]
  have hRdHi : s.readU32 (base + 4) = (s.mem (base + 4)).toUInt32 ||| ((s.mem (base + 5)).toUInt32 <<< 8) |||
      ((s.mem (base + 6)).toUInt32 <<< 16) ||| ((s.mem (base + 7)).toUInt32 <<< 24) := by
    simp [SvmState.readU32, UInt64.add_assoc]
  have hHB := hHiBytes (s.mem (base + 4)) (s.mem (base + 5)) (s.mem (base + 6)) (s.mem (base + 7))
  rw [hRdHi]
  simp only [SvmState.writeU32, SvmState.writeU16, UInt64.add_assoc, hHB.1, hHB.2.1, hHB.2.2.1, hHB.2.2.2]
  let s' := s.writeU8 (base + 4) b
  have hNe : ∀ k : UInt64, 5 ≤ k.toNat → k.toNat < 8 → base + k ≠ base + 4 := fun k hk1 hk2 h => by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hN := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hN
    omega
  have e5 : s'.mem (base + 5) = s.mem (base + 5) := by
    simp [s', SvmState.writeU8, hNe 5 (by decide) (by decide)]
  have e6 : s'.mem (base + 6) = s.mem (base + 6) := by
    simp [s', SvmState.writeU8, hNe 6 (by decide) (by decide)]
  have e7 : s'.mem (base + 7) = s.mem (base + 7) := by
    simp [s', SvmState.writeU8, hNe 7 (by decide) (by decide)]
  have m5 : (s'.writeU8 (base + 5) (s.mem (base + 5))).mem = s'.mem := writeU8_eq_self e5
  have m6 : ((s'.writeU8 (base + 5) (s.mem (base + 5))).writeU8 (base + 6) (s.mem (base + 6))).mem = s'.mem :=
    (writeU8_eq_self ((congrFun m5 _).trans e6)).trans m5
  exact (writeU8_eq_self ((congrFun m6 _).trans e7)).trans m6

private theorem resolveMarket_compute_spec {d0 : Dex} {m0 : Market} {w0 : UInt64}
    {out : Core.Impl.ResolveOut}
    (hEval : (Core.Impl.resolveMarketHandler.compute
      (w0, m0.realizedPool, m0.totalPosPnl,
        (m0.realizedPool, m0.insurance, m0.buffer, m0.rewardAccrued),
        (d0.totalResidual, d0.totalInsurance, d0.totalBuffer, d0.totalRewards),
        !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero,
        !DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero,
        !DslArith.pubkeyEq4 m0.bufferAuth Pubkey.zero) 0).eval = .ok out) :
    let mMid : Market := { m0 with
      status := STATUS_RESOLVED, insFronted := 0,
      resolvedNum := min m0.realizedPool m0.totalPosPnl, resolvedDen := m0.totalPosPnl }
    let d1 : Dex := { d0 with
      totalResidual := out.2.2.2.1, totalInsurance := out.2.2.2.2.1,
      totalBuffer := out.2.2.2.2.2.1, totalRewards := out.2.2.2.2.2.2 }
    let m1 : Market := { mMid with
      realizedPool := out.2.2.1.1, insurance := out.2.2.1.2.1,
      buffer := out.2.2.1.2.2.1, rewardAccrued := out.2.2.1.2.2.2 }
    out.1 = (w0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_RESOLVED.toUInt64 <<< (Market.statusOff * 8)) ∧
    out.2.1 = min m0.realizedPool m0.totalPosPnl ∧
    ResolveMarketPost d0 m0 d1 m1 := by
  have minEq : (if m0.realizedPool < m0.totalPosPnl then m0.realizedPool else m0.totalPosPnl) =
      min m0.realizedPool m0.totalPosPnl :=
    UInt64.toNat_inj.mp ((Core.Kernels.Specs.minU_toNat _ _).trans (UInt64ArithAuto.toNat_min _ _).symm)
  unfold Core.Impl.resolveMarketHandler DslMultiWrite.VerifiedHandlerNEv.mk2 at hEval
  dsimp only at hEval
  obtain ⟨h1, s1, hEval⟩ := scalar_sub_bind_ok hEval
  obtain ⟨_, a2, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h3, a3, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨_, a4, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h5, a5, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h6, s6, hEval⟩ := scalar_sub_bind_ok hEval
  obtain ⟨_, a7, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h8, a8, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h9, s9, hEval⟩ := scalar_sub_bind_ok hEval
  obtain ⟨_, a10, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h11, a11, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨_, a12, hEval⟩ := scalar_add_bind_ok hEval
  obtain ⟨h13, a13, hEval⟩ := scalar_add_bind_ok hEval
  cases hEval
  have h1n := UInt64.le_iff_toNat_le.mp h1
  have h6n := UInt64.le_iff_toNat_le.mp h6
  have h9n := UInt64.le_iff_toNat_le.mp h9
  have hNegDec : ∀ (k : Pubkey), (!DslArith.pubkeyEq4 k Pubkey.zero) = decide (k ≠ Pubkey.zero) := fun k => by
    rw [pubkeyEq4_zero_iff]
    by_cases hk : k = Pubkey.zero
    · simp [hk]
    · simp [hk]
  refine ⟨rfl, minEq, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hP : m0.totalPosPnl = 0
    · simpa only [hP, BEq.rfl, Bool.true_and, ↓reduceIte, hNegDec] using resolveDustSweep_scalar_eq d0 m0
    · simp [beq_false_of_ne hP]
  · dsimp only at *
    rw [a13, s6, a3, s1, s9, a11, a8, a5]
    have hB1 : (if (!DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero ||
        !!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero) = true
        then (if (m0.totalPosPnl == 0) = true then m0.realizedPool else 0) else 0).toNat +
      (if (!!DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero &&
        !DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero) = true
        then (if (m0.totalPosPnl == 0) = true then m0.realizedPool else 0) else 0).toNat =
      (if (m0.totalPosPnl == 0) = true then m0.realizedPool else 0).toNat := by
      cases (!DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)
      all_goals cases (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero)
      all_goals simp
    have hB3 : (if (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero) = true
        then (if ((m0.totalPosPnl == 0) && !!DslArith.pubkeyEq4 m0.bufferAuth Pubkey.zero &&
          (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero ||
            !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)) = true
          then m0.buffer else 0) else 0).toNat +
      (if (!!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero &&
          !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero) = true
        then (if ((m0.totalPosPnl == 0) && !!DslArith.pubkeyEq4 m0.bufferAuth Pubkey.zero &&
          (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero ||
            !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)) = true
          then m0.buffer else 0) else 0).toNat =
      (if ((m0.totalPosPnl == 0) && !!DslArith.pubkeyEq4 m0.bufferAuth Pubkey.zero &&
        (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero ||
          !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)) = true
        then m0.buffer else 0).toNat := by
      cases (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero)
      all_goals cases (!DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)
      all_goals simp
    rw [a3] at h6n
    omega
  · intro hInsNe
    have hHasIns : (!DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero) = true := by
      rw [pubkeyEq4_zero_iff]
      simp [hInsNe]
    dsimp only at *
    rw [a12]
    have h0 : ¬ ((0 : UInt64) > 0) := by decide
    simp only [hHasIns, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0] at a2 ⊢
    rw [a2]
    omega
  · dsimp only
    by_cases hGt : (if ((m0.totalPosPnl == 0) && !!DslArith.pubkeyEq4 m0.bufferAuth Pubkey.zero &&
        (!DslArith.pubkeyEq4 m0.rewardRecipient Pubkey.zero || !DslArith.pubkeyEq4 m0.insuranceAuth Pubkey.zero)) = true
        then m0.buffer else 0) > 0
    · rw [ite_eq_left hGt]
      exact Nat.zero_le _
    · rw [ite_eq_right hGt]
      exact Nat.le_refl _
  · intro hP
    dsimp only [ResolveSweepBounds]
    simp only [hP, BEq.rfl, Bool.true_and, ↓reduceIte, hNegDec] at h1 h3 h5 h6 h8 h9 h11 h13
    exact ⟨h1, h3, h5, h6, h8, h9, h11, h13⟩

private theorem mkt_read_of_mem_eq {p : Ptr} {s₁ s₂ : SvmState} (vm : SpanValid p Market.size)
    (h : s₁.mem = s₂.mem) : Market.read s₁ p = Market.read s₂ p :=
  Market.read_eq_of_memStackOr vm
    (show MemStackOr s₂ s₁ (fun _ => False) from fun y _ => congrFun h y)
    (fun _ _ hF => nomatch hF)

private theorem writeWords_cons_eq (p : Ptr) (s : SvmState) (f : Ptr × UInt64) (fs : Contract.Words) :
    Contract.writeWords p s (f :: fs) = Contract.writeWords p (s.writeU64 (p + f.1) f.2) fs := rfl

private theorem resolveMarket_mktRead_helper {p : Ptr} {sD : SvmState} {m0 : Market}
    (vm : SpanValid p Market.size) (hPreM : Market.read sD p = m0)
    (rNum rDen rP ins buf rew : UInt64) :
    Market.read (Contract.writeWords p sD
      [(Market.magicOff, (sD.readU64 (p + Market.magicOff) &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_RESOLVED.toUInt64 <<< (Market.statusOff * 8))),
       (Market.resolvedNumOff, rNum), (Market.resolvedDenOff, rDen), (Market.insFrontedOff, 0),
       (Market.realizedPoolOff, rP), (Market.insuranceOff, ins),
       (Market.bufferOff, buf), (Market.rewardAccruedOff, rew)]) p =
    { m0 with
      status := STATUS_RESOLVED, insFronted := 0, resolvedNum := rNum, resolvedDen := rDen,
      realizedPool := rP, insurance := ins, buffer := buf, rewardAccrued := rew } := by
  have hWord0 : (sD.writeU64 (p + Market.magicOff)
      ((sD.readU64 (p + Market.magicOff) &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
        (STATUS_RESOLVED.toUInt64 <<< (Market.statusOff * 8)))).mem =
      (sD.writeU8 (p + Market.statusOff) STATUS_RESOLVED).mem :=
    writeU64_patch_byte4 p sD STATUS_RESOLVED (by
      have hV := vm.2
      have h464 : Market.size.toNat = 464 := rfl
      omega)
  let tailWs : Contract.Words :=
    [(Market.resolvedNumOff, rNum), (Market.resolvedDenOff, rDen), (Market.insFrontedOff, 0),
     (Market.realizedPoolOff, rP), (Market.insuranceOff, ins),
     (Market.bufferOff, buf), (Market.rewardAccruedOff, rew)]
  have hCongrM : (Contract.writeWords p
      (sD.writeU64 (p + Market.magicOff)
        ((sD.readU64 (p + Market.magicOff) &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_RESOLVED.toUInt64 <<< (Market.statusOff * 8)))) tailWs).mem =
      (Contract.writeWords p (sD.writeU8 (p + Market.statusOff) STATUS_RESOLVED) tailWs).mem :=
    writeWords_mem_congr' p tailWs hWord0
  rw [writeWords_cons_eq]
  refine (mkt_read_of_mem_eq vm hCongrM).trans ?_
  let sM1 := (((sD.writeU8 (p + Market.statusOff) STATUS_RESOLVED).writeU64
    (p + Market.resolvedNumOff) rNum).writeU64
    (p + Market.resolvedDenOff) rDen).writeU64 (p + Market.insFrontedOff) 0
  have hMid : Market.read sM1 p = { m0 with
      status := STATUS_RESOLVED, insFronted := 0, resolvedNum := rNum, resolvedDen := rDen } := by
    rw [← hPreM]
    dsimp only [sM1]
    svm_struct_update
  change Market.read ((((sM1.writeU64 (p + Market.realizedPoolOff) rP).writeU64
    (p + Market.insuranceOff) ins).writeU64
    (p + Market.bufferOff) buf).writeU64 (p + Market.rewardAccruedOff) rew) p =
    { { m0 with status := STATUS_RESOLVED, insFronted := 0, resolvedNum := rNum, resolvedDen := rDen } with
      realizedPool := rP, insurance := ins, buffer := buf, rewardAccrued := rew }
  generalize sM1 = s1 at hMid ⊢
  rw [← hMid]
  svm_struct_update

open TypedChainComposition (IsDexAcct IsMktAcct mktOf dexOf)
theorem resolveMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        let before := Market.readBytes m.data
        before.dex = b.dexKey ∧ before.status = STATUS_WINDDOWN ∧
        before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧
        before.rawBasisShort = 0 ∧ before.activeLegs = 0 ∧ (before.totalPosPnl ≠ 0 →
          ∃ d' m', (commitTx c metas signers t).accts b.dexKey = some d' ∧
            (commitTx c metas signers t).accts b.mktKey = some m' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
            Market.readBytes m'.data = { before with
              status := STATUS_RESOLVED
              resolvedNum := min before.realizedPool before.totalPosPnl
              resolvedDen := before.totalPosPnl
              insFronted := 0 })) ∧
    (∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p) (d m : ChainAcct),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧ IsMktAcct p m ∧
      ((mktOf m).dex = b.dexKey ∧ (mktOf m).status = STATUS_WINDDOWN) ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      ResolveMarketPost (dexOf d) (mktOf m) (Dex.read t b.dexData) (Market.read t b.mktData)) := by
  have hDef : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) =
      (do
        let (dex, mkt, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.resolveMarketHandler.run (Pure.pure 0)
            (Query.Cursor.fixed (DslEvent.slot2 dex mkt) ixSlice pid))
        (serializeTx c metas signers ix p) := rfl
  rw [hDef] at run
  obtain ⟨⟨dex, mkt, ixSlice, pid⟩, s1, hUnp, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b2, hNd2, rfl, rfl, rfl, rfl⟩ := unpack2_bundle bounds hUnp
  let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
  have hNd (j : Fin 2) : tx.nonDup ⟨j.val, Nat.lt_of_lt_of_le j.isLt b2.hLen⟩ = true :=
    congrArg (!·) (b2.hNonDup j (hNd2 j))
  let idx : Fin 2 → Fin metas.length := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt b2.hLen⟩
  let x := Query.inputs c metas signers ix p idx
  have hCurEq : (
      (Query.Cursor.fixed (DslEvent.slot2 (b2.slotPtr 0) (b2.slotPtr 1))
        ({ ptr := afterAccsPtr ACC_MEM_LO b2.specs + 8, len := UInt64.ofNat ix.size }) b2.progIdPtr) :
      Query.Cursor (Fin 2)) = Query.slotCursor tx idx := by
    congr 1
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  dsimp only at run
  rw [hCurEq] at run
  obtain ⟨hIx1, hSat, _, hRest⟩ := Core.Impl.resolveMarketHandler.backward_ok resolveMarket_bounded
    (x := x) (cur := Query.slotCursor tx idx) (s := tx.sPre) (w := tx.sPre) (post := t) (slot := 0)
    tx.ixSlice_len_toNat (fun hIx => Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx) rfl run
  have hS0 := hSat (0, Core.Impl.simpleDexSpec true)
    (by simp [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2])
  have hS1 := hSat (1, Core.Impl.marketSpec)
    (by simp [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2])
  dsimp only [Core.Impl.simpleDexSpec, Core.Impl.marketSpec] at hS0 hS1
  have hWr0 : metaIsWritable metas (b2.key 0) = true := hS0.writable rfl
  have hWr1 : metaIsWritable metas (b2.key 1) = true := hS1.writable rfl
  let b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p := ⟨b2, hNd2, hWr0, hWr1⟩
  cases hRd : Core.Impl.resolveMarketHandler.read.eval x with
  | error _ => simp [hRd] at hRest
  | ok rv =>
    rw [hRd] at hRest
    dsimp only at hRest
    cases hComp : (Core.Impl.resolveMarketHandler.compute rv 0).eval with
    | error _ => simp [hComp] at hRest
    | ok out =>
      rw [hComp] at hRest
      dsimp only at hRest
      -- Extract read facts: exact sizes, dex link, status = WINDDOWN, flat OI/legs
      have hReadFacts : (tx.acct (idx 0)).data.size = Dex.size.toNat ∧
          (tx.acct (idx 1)).data.size = Market.size.toNat ∧
          (Market.readBytes (tx.acct (idx 1)).data).dex = b.dexKey ∧
          (Market.readBytes (tx.acct (idx 1)).data).status = STATUS_WINDDOWN ∧
          (Market.readBytes (tx.acct (idx 1)).data).oiLong = 0 ∧
          (Market.readBytes (tx.acct (idx 1)).data).oiShort = 0 ∧
          (Market.readBytes (tx.acct (idx 1)).data).rawBasisLong = 0 ∧
          (Market.readBytes (tx.acct (idx 1)).data).rawBasisShort = 0 ∧
          (Market.readBytes (tx.acct (idx 1)).data).activeLegs = 0 ∧
          rv = (byteArrayReadU64 (tx.acct (idx 1)).data Market.magicOff.toNat,
            (Market.readBytes (tx.acct (idx 1)).data).realizedPool,
            (Market.readBytes (tx.acct (idx 1)).data).totalPosPnl,
            ((Market.readBytes (tx.acct (idx 1)).data).realizedPool,
              (Market.readBytes (tx.acct (idx 1)).data).insurance,
              (Market.readBytes (tx.acct (idx 1)).data).buffer,
              (Market.readBytes (tx.acct (idx 1)).data).rewardAccrued),
            ((Dex.readBytes (tx.acct (idx 0)).data).totalResidual,
              (Dex.readBytes (tx.acct (idx 0)).data).totalInsurance,
              (Dex.readBytes (tx.acct (idx 0)).data).totalBuffer,
              (Dex.readBytes (tx.acct (idx 0)).data).totalRewards),
            !DslArith.pubkeyEq4 (Market.readBytes (tx.acct (idx 1)).data).insuranceAuth Pubkey.zero,
            !DslArith.pubkeyEq4 (Market.readBytes (tx.acct (idx 1)).data).rewardRecipient Pubkey.zero,
            !DslArith.pubkeyEq4 (Market.readBytes (tx.acct (idx 1)).data).bufferAuth Pubkey.zero) := by
        have hLt0 : (x.acct 0).data.size < UInt64.size := by
          have hi := (tx.slot_info (hNd 0)).2.1
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
        have hLt1 : (x.acct 1).data.size < UInt64.size := by
          have hi := (tx.slot_info (hNd 1)).2.1
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
        unfold Core.Impl.resolveMarketHandler DslMultiWrite.VerifiedHandlerNEv.mk2 at hRd
        dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.same, Query.byte,
          Query.word, Core.Impl.readFieldKey, Query.Key.get, Pure.pure, Query.pure] at hRd
        obtain ⟨hSz0, hRd⟩ := except_bind_ite_ok hRd
        obtain ⟨hSz1, hRd⟩ := except_bind_ite_ok hRd
        dsimp only [Except.bind] at hRd
        obtain ⟨hDexEq, hRd⟩ := except_bind_ite_ok hRd
        obtain ⟨hStEq, hRd⟩ := except_bind_ite_ok hRd
        obtain ⟨hZero, hRd⟩ := except_bind_ite_ok hRd
        cases hRd
        have hDsz : (tx.acct (idx 0)).data.size = Dex.size.toNat := by
          have hN := congrArg UInt64.toNat (beq_iff_eq.mp hSz0)
          rwa [UInt64.toNat_ofNat_of_lt' hLt0] at hN
        have hMsz : (tx.acct (idx 1)).data.size = Market.size.toNat := by
          have hN := congrArg UInt64.toNat (beq_iff_eq.mp hSz1)
          rwa [UInt64.toNat_ofNat_of_lt' hLt1] at hN
        simp only [Bool.and_eq_true, beq_iff_eq] at hZero
        refine ⟨hDsz, hMsz, decide_eq_true_eq.mp hDexEq, beq_iff_eq.mp hStEq,
          hZero.1.1.1.1, hZero.1.1.1.2, hZero.1.1.2, hZero.1.2, hZero.2, rfl⟩
      obtain ⟨hDsz, hMsz, hDexLink, hWd, hOiL, hOiS, hRawL, hRawS, hAct, rfl⟩ := hReadFacts
      have hd : c.accts b.dexKey = some (tx.acct (idx 0)) :=
        AbstractVaultSpecs.present_of_data_size_pos (by
          change 0 < (tx.acct (idx 0)).data.size
          rw [hDsz]
          decide)
      have hm : c.accts b.mktKey = some (tx.acct (idx 1)) :=
        AbstractVaultSpecs.present_of_data_size_pos (by
          change 0 < (tx.acct (idx 1)).data.size
          rw [hMsz]
          decide)
      have od : (tx.acct (idx 0)).owner = p := hS0.owner
      have om : (tx.acct (idx 1)).owner = p := hS1.owner
      have md : byteArrayReadU32 (tx.acct (idx 0)).data 0 = MAGIC_DEX := hS0.tag 0 MAGIC_DEX rfl
      have mm : byteArrayReadU32 (tx.acct (idx 1)).data 0 = MAGIC_MARKET := hS1.tag 0 MAGIC_MARKET rfl
      have hLt0' : (tx.acct (idx 0)).data.size < UInt64.size := by
        have hi := (tx.slot_info (hNd 0)).2.1
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
      have hLt1' : (tx.acct (idx 1)).data.size < UInt64.size := by
        have hi := (tx.slot_info (hNd 1)).2.1
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
      have hDszEq : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Dex.size :=
        (b.tx.slot_info (b.allNonDup 0)).2.2.2.2.2.2.1.trans (UInt64.toNat_inj.mp (by
          change (UInt64.ofNat (tx.acct (idx 0)).data.size).toNat = Dex.size.toNat
          rw [UInt64.toNat_ofNat_of_lt' hLt0', hDsz]))
      have hMszEq : b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = Market.size :=
        (b.tx.slot_info (b.allNonDup 1)).2.2.2.2.2.2.1.trans (UInt64.toNat_inj.mp (by
          change (UInt64.ofNat (tx.acct (idx 1)).data.size).toNat = Market.size.toNat
          rw [UInt64.toNat_ofNat_of_lt' hLt1', hMsz]))
      have vd : SpanValid b.dexData Dex.size := b.tx.slot_dataSpanValid_of_eq (b.allNonDup 0) hDszEq
      have vm : SpanValid b.mktData Market.size := b.tx.slot_dataSpanValid_of_eq (b.allNonDup 1) hMszEq
      have hW0Eq : byteArrayReadU64 (tx.acct (idx 1)).data Market.magicOff.toNat =
          b.tx.sPre.readU64 (b.mktData + Market.magicOff) := by
        have hDec1 := Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIx1
        have hW := hDec1.word 1 Market.magicOff (by
          change Market.magicOff.toNat + 8 ≤ (UInt64.ofNat (tx.acct (idx 1)).data.size).toNat
          rw [UInt64.toNat_ofNat_of_lt' hLt1', hMsz]
          decide)
        have hL := (TxForward.fwd_loadU64 b.mktData Market.magicOff tx.sPre).run
        exact (SvmStep.ok.inj (hW.symm.trans hL)).1
      obtain ⟨hW0', hResNum, hPost⟩ := resolveMarket_compute_spec hComp
      have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) (b.allNonDup 0) (b.allNonDup 1)
        (acctFit b.tx hd hDsz) (acctFit b.tx hm hMsz)
      have dp : Dex.readBytes (tx.acct (idx 0)).data = Dex.read b.tx.sPre b.dexData :=
        accountEq b.tx (i := ⟨0, by decide⟩) hd ▸ Dex.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hd hDsz)
      have mp : Market.readBytes (tx.acct (idx 1)).data = Market.read b.tx.sPre b.mktData :=
        accountEq b.tx (i := ⟨1, by decide⟩) hm ▸
          Market.readBytes_eq_read_pre b.tx (b.allNonDup 1) (acctFit b.tx hm hMsz)
      have hMemEq : t.mem = (Contract.writeWords b.mktData
          (Contract.writeWords b.dexData b.tx.sPre
            [(Dex.totalResidualOff, out.2.2.2.1), (Dex.totalInsuranceOff, out.2.2.2.2.1),
             (Dex.totalBufferOff, out.2.2.2.2.2.1), (Dex.totalRewardsOff, out.2.2.2.2.2.2)])
          [(Market.magicOff, out.1), (Market.resolvedNumOff, out.2.1),
           (Market.resolvedDenOff, (mktOf (tx.acct (idx 1))).totalPosPnl), (Market.insFrontedOff, 0),
           (Market.realizedPoolOff, out.2.2.1.1), (Market.insuranceOff, out.2.2.1.2.1),
           (Market.bufferOff, out.2.2.1.2.2.1), (Market.rewardAccruedOff, out.2.2.1.2.2.2)]).mem := by
        dsimp only [Core.Impl.resolveMarketHandler, DslMultiWrite.VerifiedHandlerNEv.mk2,
          DslMultiWrite.writeWordsN, LeanSVM.Writes.put, LeanSVM.Writes.nil] at hRest
        exact hRest.1
      let sDex := Contract.writeWords b.dexData b.tx.sPre
        [(Dex.totalResidualOff, out.2.2.2.1), (Dex.totalInsuranceOff, out.2.2.2.2.1),
         (Dex.totalBufferOff, out.2.2.2.2.2.1), (Dex.totalRewardsOff, out.2.2.2.2.2.2)]
      let sMkt := Contract.writeWords b.mktData sDex
        [(Market.magicOff, out.1), (Market.resolvedNumOff, out.2.1),
         (Market.resolvedDenOff, (mktOf (tx.acct (idx 1))).totalPosPnl), (Market.insFrontedOff, 0),
         (Market.realizedPoolOff, out.2.2.1.1), (Market.insuranceOff, out.2.2.1.2.1),
         (Market.bufferOff, out.2.2.1.2.2.1), (Market.rewardAccruedOff, out.2.2.1.2.2.2)]
      have hWriteSpan : ∀ (base sz : Ptr) (hv' : SpanValid base sz) (st : SvmState) (ws : Contract.Words),
          Contract.Fits sz.toNat ws → MemStackOr st (Contract.writeWords base st ws) (inSpan base sz) := by
        intro base sz hv' st ws hFits
        induction ws generalizing st with
        | nil => exact MemStackOr.refl _ _
        | cons f rest ih =>
          have hf := hFits f (List.mem_cons_self ..)
          have hNw := hv'.field_noWrap (off := f.1) (w := 8) hf
          have hStep : MemStackOr st (st.writeU64 (base + f.1) f.2) (inSpan base sz) :=
            (memStackOr_writeU64 f.2 hNw.2.1).weaken fun y hy => by
              unfold inSpan at hy ⊢
              have hAdd : (base + f.1).toNat = base.toNat + f.1.toNat := hNw.1
              have h8 : (8 : UInt64).toNat = 8 := rfl
              omega
          exact hStep.trans_same (ih _ fun g hg => hFits g (List.mem_cons_of_mem _ hg))
      have hFrDex : MemStackOr b.tx.sPre sDex (inSpan b.dexData Dex.size) :=
        hWriteSpan b.dexData Dex.size vd b.tx.sPre _ (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl
          all_goals
            dsimp only
            decide)
      have hFrMkt : MemStackOr sDex sMkt (inSpan b.mktData Market.size) :=
        hWriteSpan b.mktData Market.size vm sDex _ (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals
            dsimp only
            decide)
      have hMemFrame : MemStackOr b.tx.sPre t (fun y => inSpan b.dexData Dex.size y ∨ inSpan b.mktData Market.size y) :=
        fun y hy => by
          rw [congrFun hMemEq y]
          exact ((hFrDex.weaken fun _ => Or.inl).trans_same (hFrMkt.weaken fun _ => Or.inr)) y hy
      have hDexRead : Dex.read t b.dexData = { dexOf (tx.acct (idx 0)) with
          totalResidual := out.2.2.2.1, totalInsurance := out.2.2.2.2.1,
          totalBuffer := out.2.2.2.2.2.1, totalRewards := out.2.2.2.2.2.2 } := by
        have hEqT : Dex.read t b.dexData = Dex.read sMkt b.dexData :=
          Dex.read_eq_of_memStackOr vd
            (show MemStackOr sMkt t (fun _ => False) from fun y _ => congrFun hMemEq y) (fun _ _ h => nomatch h)
        rw [hEqT, Dex.read_eq_of_memStackOr vd hFrMkt (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)]
        change Dex.read sDex b.dexData = { Dex.readBytes (tx.acct (idx 0)).data with
          totalResidual := out.2.2.2.1, totalInsurance := out.2.2.2.2.1,
          totalBuffer := out.2.2.2.2.2.1, totalRewards := out.2.2.2.2.2.2 }
        rw [dp]
        dsimp only [sDex, Contract.writeWords]
        svm_struct_update
      have hMktRead : Market.read t b.mktData = { mktOf (tx.acct (idx 1)) with
          status := STATUS_RESOLVED, insFronted := 0,
          resolvedNum := min (mktOf (tx.acct (idx 1))).realizedPool (mktOf (tx.acct (idx 1))).totalPosPnl,
          resolvedDen := (mktOf (tx.acct (idx 1))).totalPosPnl,
          realizedPool := out.2.2.1.1, insurance := out.2.2.1.2.1,
          buffer := out.2.2.1.2.2.1, rewardAccrued := out.2.2.1.2.2.2 } := by
        have hEqT : Market.read t b.mktData = Market.read sMkt b.mktData :=
          Market.read_eq_of_memStackOr vm
            (show MemStackOr sMkt t (fun _ => False) from fun y _ => congrFun hMemEq y) (fun _ _ h => nomatch h)
        have hPreM : Market.read sDex b.mktData = mktOf (tx.acct (idx 1)) :=
          (Market.read_eq_of_memStackOr vm hFrDex (fun _ hx hy => not_inSpan_of_spansDisjoint disj hx hy)).trans mp.symm
        have hW0Dex : sDex.readU64 (b.mktData + Market.magicOff) =
            b.tx.sPre.readU64 (b.mktData + Market.magicOff) := by
          have hByte : ∀ k : UInt64, k.toNat < 8 → sDex.mem (b.mktData + k) = b.tx.sPre.mem (b.mktData + k) := by
            intro k hk
            have hInM : inSpan b.mktData Market.size (b.mktData + k) := by
              have hNw := vm.field_noWrap (off := k) (w := 1) (by
                have h464 : Market.size.toNat = 464 := rfl
                omega)
              unfold inSpan
              have h464 : Market.size.toNat = 464 := rfl
              omega
            have hNotD : ¬ inSpan b.dexData Dex.size (b.mktData + k) := fun hD' =>
              not_inSpan_of_spansDisjoint disj hInM hD'
            have hNotSt : ¬ (b.mktData + k).toNat < STACK_MEM_HI.toNat := by
              have hLo := vm.1
              have hNw := vm.field_noWrap (off := k) (w := 1) (by
                have h464 : Market.size.toNat = 464 := rfl
                omega)
              omega
            exact hFrDex (b.mktData + k) fun h => h.elim hNotSt hNotD
          have hM0 : Market.magicOff = 0 := rfl
          rw [hM0, u64_add_0]
          have hB0 : sDex.mem b.mktData = b.tx.sPre.mem b.mktData := by
            simpa [u64_add_0] using hByte 0 (by decide)
          have h41 : (4 : UInt64) + 1 = 5 := rfl
          have h42 : (4 : UInt64) + 2 = 6 := rfl
          have h43 : (4 : UInt64) + 3 = 7 := rfl
          simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc, h41, h42, h43,
            hB0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
            hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]
        rw [hEqT]
        dsimp only [sMkt]
        rw [hW0', hW0Eq, ← hW0Dex, hResNum]
        exact resolveMarket_mktRead_helper vm hPreM _ _ _ _ _ _
      refine ⟨⟨b, tx.acct (idx 0), tx.acct (idx 1), hd, hm, hDexLink, hWd, hOiL, hOiS, hRawL, hRawS, hAct,
        fun hPnl => ?_⟩, b, tx.acct (idx 0), tx.acct (idx 1), hd, hm, ⟨od, hDsz, md⟩, ⟨om, hMsz, mm⟩,
        ⟨hDexLink, hWd⟩, hMemFrame, hDexRead ▸ hMktRead ▸ hPost⟩
      have hDirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0, 1]) :=
        hMemFrame.weaken fun y hy => by
          rcases hy with hyD | hyM
          · exact slotDirty b.tx (b.allNonDup 0) (by simp) (acctFit b.tx hd hDsz) hyD
          · exact slotDirty b.tx (b.allNonDup 1) (by simp) (acctFit b.tx hm hMsz) hyM
      obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 0) hd
        (hDsz ▸ Nat.le_refl _) b.dex_writable (funded _ b.dex_writable _ hd)
      obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 1) hm
        (hMsz ▸ Nat.le_refl _) b.mkt_writable (funded _ b.mkt_writable _ hm)
      have hPair := hPost.1
      simp only [beq_false_of_ne hPnl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hPair
      exact ⟨d', m', hd', hm', dRead.trans (hDexRead.trans hPair.1), mRead.trans (hMktRead.trans hPair.2)⟩
/-- Op 16 requires a wind-down market with no OI, raw basis or active legs. -/
theorem handleResolveMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (funded : ExistingFunded c metas)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((resolveMarket_effect bounds funded run).1) := (resolveMarket_effect bounds funded run).1
theorem clock_foot {r : UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : Core.Kernels.getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 40 := by
  unfold Core.Kernels.getClockSlot at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega
theorem wspan_field {m off : UInt64} {n : Nat} {x : Ptr} (hv : SpanValid m Market.size)
    (hn : (UInt64.ofNat n).toNat = n) (hf : off.toNat + n ≤ Market.size.toNat) (h : WSpan (m + off) n x) :
    inFieldSpan m ⟨off, UInt64.ofNat n⟩ x :=
  (WSpan.iff_inSpan (len := UInt64.ofNat n) (hn.symm ▸ (hv.field_noWrap hf).2.1)).mp (hn.symm ▸ h)
/-- The market bytes `handleUpdateOracle` may write: mark, oracle slot, both `k` accumulators, premium EWMA. -/
abbrev oracleSpans : List FieldSpan := [⟨Market.markPriceOff, 8⟩, ⟨Market.lastOracleSlotOff, 8⟩,
  ⟨Market.kLongOff, 8⟩, ⟨Market.kShortOff, 8⟩, ⟨Market.premiumEwmaOff, 8⟩]

theorem updateOracle_safe : Core.Impl.updateOracleHandler.toUpdateEv.Safe :=
  Core.Impl.updateOracleHandler.safe (specT := Core.Impl.marketSpec) (by simp [Core.Impl.updateOracleHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [Core.Impl.updateOracleHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only [Core.Impl.marketSpec]
        decide)

theorem updateOracle_bounded : Core.Impl.updateOracleHandler.toUpdateEv.Bounded :=
  Core.Impl.updateOracleHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.updateOracleHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hM := hSat (0, Core.Impl.marketSpec) (by simp [Core.Impl.updateOracleHandler])
      simp only [Core.Impl.updateOracleHandler]
      refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨trivial, fun _ _ => ⟨⟨hM.fits (by decide) (by decide), trivial⟩, fun _ _ =>
        ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
        ⟨trivial, fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨trivial, fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨hM.fits (by decide) (by decide), fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ =>
        ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

theorem byteArrayReadU64_and_ff (bs : ByteArray) (off : Nat) :
    ((byteArrayReadU64 bs off &&& 0xFF).toUInt8) = byteArrayRead bs off := by
  unfold byteArrayReadU64 byteArrayReadU32
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_or]
  have hMod : ∀ (a b : Nat), ((a ||| b) &&& 255) = (a &&& 255) ||| (b &&& 255) := fun a b =>
    Nat.and_or_distrib_right a b 255
  have hSh64 : ∀ (u : UInt64), ((u <<< 32).toNat &&& 255) = 0 := fun u => by
    rw [UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftLeft_eq]
    have h1 : 256 ∣ u.toNat * 2 ^ 32 := Nat.dvd_mul_left_of_dvd (by decide) _
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (by decide : 256 ∣ 2 ^ 64)).mpr h1)
  have hSh32 : ∀ (b : UInt8) (k : UInt32), 8 ≤ k.toNat → k.toNat < 32 →
      ((b.toUInt32 <<< k).toNat &&& 255) = 0 := fun b k hk1 hk2 => by
    rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk2, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftLeft_eq]
    obtain ⟨m, hm⟩ : ∃ m, k.toNat = 8 + m := ⟨k.toNat - 8, by omega⟩
    have hPow : 256 ∣ 2 ^ k.toNat := by
      rw [hm, Nat.pow_add]
      exact Nat.dvd_mul_right 256 (2 ^ m)
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (by decide : 256 ∣ 2 ^ 32)).mpr (Nat.dvd_mul_left_of_dvd hPow _))
  rw [show (0xFF : UInt64).toNat = 255 from rfl, hMod, hSh64, Nat.or_zero, UInt32.toNat_toUInt64]
  simp only [UInt32.toNat_or, hMod, hSh32 _ 8 (by decide) (by decide), hSh32 _ 16 (by decide) (by decide),
    hSh32 _ 24 (by decide) (by decide), Nat.or_zero, Nat.and_two_pow_sub_one_eq_mod _ 8, UInt8.toNat_toUInt32]
  rw [Nat.mod_eq_of_lt (byteArrayRead bs off).toNat_lt, Nat.mod_eq_of_lt (byteArrayRead bs off).toNat_lt]

private theorem writeWords_mem_outside (base : Ptr) (w : SvmState) (fs : Contract.Words) (addr : Ptr)
    (hOut : ∀ f ∈ fs, (base + f.1).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (base + f.1) 8 addr) :
    (Contract.writeWords base w fs).mem addr = w.mem addr := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih =>
    simp only [Contract.writeWords]
    rw [ih (w.writeU64 (base + f.1) f.2) (fun g hg => hOut g (.tail f hg))]
    exact mem_writeU64_outside_span w (base + f.1) addr f.2 (hOut f (.head rest)).1 (hOut f (.head rest)).2

/-- Unpack + `VerifiedHandlerEv.backward_ok` extraction for compiled `handleUpdateOracle`. -/
theorem updateOracle_backward {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ (b : TxSlotBundle c metas signers ix p 2) (_ : ∀ j : Fin 2, b.nonDup j = true) (w : SvmState),
      Core.Kernels.getClockSlot b.sPre = .ok c.slot w ∧
      MemStackOr b.sPre w (fun _ => False) ∧
      let x := Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b.hLen)
      Core.Impl.updateOracleHandler.PostSpec x c.slot w t (b.dataPtr 0) ∧
      t.mem = (Contract.writeWords (b.dataPtr 0) w
        (match Core.Impl.updateOracleHandler.toUpdateEv.evalWords x c.slot with
         | .ok fs => fs | .error _ => [])).mem := by
  have hDef : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) =
      (do
        let (mkt, oracleAuth, ixSlice, pid) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.updateOracleHandler.run Core.Kernels.getClockSlot
          (Query.Cursor.fixed (DslEvent.slot2 mkt oracleAuth) ixSlice pid))
        (serializeTx c metas signers ix p) := rfl
  rw [hDef] at run
  obtain ⟨⟨mkt, oa, ixSlice, pid⟩, s1, hUnp, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, hNd, hMkt, hOa, hIxEq, hPidEq⟩ := unpack2_bundle bounds hUnp
  subst hMkt hOa hIxEq hPidEq
  let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
  have hNdTx (j : Fin 2) : tx.nonDup ⟨j.val, Nat.lt_of_lt_of_le j.isLt b.hLen⟩ = true :=
    congrArg (!·) (b.hNonDup j (hNd j))
  let idx : Fin 2 → Fin metas.length := VerifiedHandler.prefixIndex 2 b.hLen
  let x := Query.inputs c metas signers ix p idx
  have hClk := ((fwd_clock_of Core.Kernels.getClockSlot) tx.sPre
    (by simp [MathSpecs.StackRoom, TxSlotBundle.sPre, serializeTx]
        decide) (by change STACK_MEM_HI.toNat % 8 = 0
                    decide)).1
  let w := SvmStep.state (Core.Kernels.getClockSlot tx.sPre)
  have hClkEq : Core.Kernels.getClockSlot tx.sPre = .ok c.slot w := hClk.run
  have hFr : MemStackOr tx.sPre w (fun _ => False) := hClk.mem
  have hCurEq : (
      (Query.Cursor.fixed (DslEvent.slot2 (b.slotPtr 0) (b.slotPtr 1))
        ({ ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size }) b.progIdPtr) :
      Query.Cursor (Fin 2)) = Query.slotCursor tx idx := by
    congr 1
    funext i
    rcases i with ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 := by omega
    rcases hcases with rfl | rfl
    all_goals rfl
  dsimp only at run
  rw [hCurEq] at run
  have hPkt : (Query.slotCursor tx idx).ix.len.toNat = x.ix.size := tx.ixSlice_len_toNat
  have hDec : (18 : UInt64).toNat ≤ x.ix.size → Query.Decodes (18 : UInt64).toNat x (Query.slotCursor tx idx) tx.sPre :=
    fun hLen => Query.decodeSlots tx idx hNdTx (MemStackOr.refl _ _) hLen
  have hPost := Core.Impl.updateOracleHandler.backward_ok updateOracle_bounded hPkt hDec hClkEq run
  have hPerf := Core.Impl.updateOracleHandler.toUpdateEv.performs updateOracle_bounded hPkt hDec hClkEq
  change Core.Impl.updateOracleHandler.toUpdateEv.run Core.Kernels.getClockSlot
    (Query.slotCursor tx idx) tx.sPre = .ok () t at run
  rw [run] at hPerf
  cases hEv : Core.Impl.updateOracleHandler.toUpdateEv.eval x c.slot with
  | error _ =>
    simp only [hEv, DslEvent.UpdateEv.Performs] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    cases hErr
  | ok pEv =>
    rcases pEv with ⟨fs, ev⟩
    simp only [hEv, DslEvent.UpdateEv.Performs] at hPerf
    have hEvW : Core.Impl.updateOracleHandler.toUpdateEv.evalWords x c.slot = .ok fs := by
      simp [DslEvent.UpdateEv.evalWords, hEv]
    have hMem : t.mem = (Contract.writeWords (b.dataPtr 0) w fs).mem :=
      (DslEvent.DeclEvent.emit_ok_mem_logs (VerifiedHandler.wordStores_ok_tail hPerf.symm)).1
    exact ⟨b, hNd, w, hClkEq, hFr, hPost, by rw [hEvW]
                                             exact hMem⟩

theorem oracle_writes {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (hv : SpanValid b.mktData Market.size) :
    StructMemWrites b.mktData oracleSpans b.tx.sPre t := by
  obtain ⟨b', hNd', w, _, hFr, _, hMem⟩ := updateOracle_backward bounds run
  have hDP : b'.dataPtr 0 = b.mktData := rfl
  intro addr hOut
  have h1 : t.mem addr = w.mem addr := by
    let x := Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)
    rw [hMem, hDP]
    cases hEv : Core.Impl.updateOracleHandler.toUpdateEv.evalWords x c.slot with
    | error _ => rfl
    | ok fs =>
      obtain ⟨ev, hEvFull⟩ : ∃ ev, Core.Impl.updateOracleHandler.toUpdateEv.eval x c.slot = .ok (fs, ev) := by
        unfold DslEvent.UpdateEv.evalWords at hEv
        cases hF : Core.Impl.updateOracleHandler.toUpdateEv.eval x c.slot with
        | error _ => simp [hF] at hEv
        | ok pF =>
          simp only [hF] at hEv
          exact ⟨pF.2, by cases hEv
                          rfl⟩
      obtain ⟨_, a, _, bRes, _, hFsEq, _⟩ := (Core.Impl.updateOracleHandler.toUpdateEv.eval_ok_iff ..).mp hEvFull
      dsimp only
      rw [← hFsEq]
      refine writeWords_mem_outside b.mktData w _ addr fun f hf => ?_
      have hField : ∀ off : UInt64, off ∈ [Market.kLongOff, Market.kShortOff, Market.premiumEwmaOff,
          Market.markPriceOff, Market.lastOracleSlotOff] →
          (b.mktData + off).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (b.mktData + off) 8 addr := by
        intro off hMemOff
        have hLe : off.toNat + 8 ≤ Market.size.toNat := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemOff
          rcases hMemOff with rfl | rfl | rfl | rfl | rfl
          all_goals decide
        have hFnw := hv.field_noWrap hLe
        exact ⟨hFnw.2.1, fun hIn => hOut (Or.inr ⟨⟨off, 8⟩, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemOff
          rcases hMemOff with rfl | rfl | rfl | rfl | rfl
          all_goals simp [oracleSpans],
          wspan_field hv (by decide) hLe ((WSpan.iff_inSpan (len := 8) hFnw.2.1).mpr hIn)⟩)⟩
      simp only [Core.Impl.updateOracleHandler, DslEvent.VerifiedHandlerEv.toUpdateEv,
        LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      all_goals exact hField _ (by simp)
  rw [h1]
  exact hFr addr fun h => h.elim (fun h1 => hOut (Or.inl h1)) False.elim

/-- Eight-hour rate in the market's packed configuration, prorated over at most ten windows, in
K units (`K_SCALE = 10_000` per price atom). -/
def fundingLimit (price cfg elapsed : UInt64) : Nat :=
  price.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min elapsed.toNat (SLOTS_PER_8H.toNat * 10)) /
    FUND_DEN_K.toNat

private theorem fundingScale (cfg dt : UInt64) :
    ((((cfg >>> 32) &&& 0xFFFF) * 100) * (if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10)).toNat ≤
      ((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min dt.toNat (SLOTS_PER_8H.toNat * 10) := by
  rw [UInt64.toNat_mul, UInt64.toNat_mul]
  apply Nat.le_trans (Nat.mod_le _ _)
  apply Nat.mul_le_mul (Nat.mod_le _ _)
  rw [show SLOTS_PER_8H.toNat * 10 = (SLOTS_PER_8H * 10).toNat from rfl]
  simp only [UInt64.lt_iff_toNat_lt]
  split
  all_goals omega

private theorem scalar_checkedMul_ok {a b e v : UInt64}
    (h : (DslArith.checkedMul a b e).eval = .ok v) : v.toNat = a.toNat * b.toNat := by
  change (if a.toNat * b.toNat < 2 ^ 64 then Except.ok (a * b) else Except.error e) = Except.ok v at h
  split at h
  · rename_i hok
    rw [← Except.ok.inj h, UInt64.toNat_mul, Nat.mod_eq_of_lt hok]
  · cases h

/-- `q` and `diff` in price atoms, `qK` and `diffK` the same in K units. -/
private theorem withinBudget {q diff qK diffK fund delta : UInt64} {bound : Nat}
    (dist : diff ≤ q) (hq : qK.toNat = q.toNat * K_SCALE.toNat) (hd : diffK.toNat = diff.toNat * K_SCALE.toNat)
    (cap : fund ≤ (if delta < qK - diffK then delta else qK - diffK))
    (limit : delta.toNat ≤ bound) :
    diff.toNat * K_SCALE.toNat + fund.toNat ≤ q.toNat * K_SCALE.toNat ∧ fund.toNat ≤ bound := by
  rw [← hq, ← hd]
  replace dist : diffK ≤ qK := UInt64.le_iff_toNat_le.mpr (by
    rw [hq, hd]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp dist))
  have sub := UInt64.toNat_sub_of_le _ _ dist
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at cap dist
  split at cap
  all_goals omega

/-- A flat market may reset its price with zero funding. Otherwise the two charges
share one movement budget and the funding magnitude also obeys the elapsed-time cap. Funding is in K units. -/
def OracleBudget (before : Market) (slot : UInt64) (ix : ByteArray) : Prop :=
  let price := byteArrayReadU64 ix 1
  let oldPrice := before.markPrice
  let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
  let limit := if slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
    then before.maxMoveBps >>> 1 else before.maxMoveBps
  let sign := byteArrayRead ix 9
  let fund := byteArrayReadU64 ix 10
  ((before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) ∧
    sign = 0 ∧ fund = 0 ∨
   sign ≤ 1 ∧ distance.toNat * K_SCALE.toNat + fund.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat * K_SCALE.toNat ∧
   fund.toNat ≤ fundingLimit oldPrice before.fundingCfg (slot - before.lastOracleSlot))

private theorem scalar_bind_ok {α β : Type} {a : Query.Scalar α} {f : α → Query.Scalar β} {r : β}
    (h : (a >>= f).eval = .ok r) : ∃ v, a.eval = .ok v ∧ (f v).eval = .ok r := by
  rw [Query.Scalar.eval_bind] at h
  cases ha : a.eval with
  | error e =>
    rw [ha] at h
    cases h
  | ok v =>
    rw [ha] at h
    exact ⟨v, rfl, h⟩

private theorem scalar_req_ok {p : Bool} {e : UInt64} {u : Unit}
    (h : (Query.Scalar.require p e).eval = .ok u) : p = true := by
  change (if p = true then Except.ok () else Except.error e) = Except.ok u at h
  cases hp : p with
  | false => simp [hp] at h
  | true => rfl

private theorem scalar_mulDiv_ok {a b d v : UInt64}
    (h : (Query.Scalar.mulDiv a b d).eval = .ok v) :
    d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ v = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) else Except.error Err.arithmeticOverflow) = Except.ok v at h
  split at h
  · rename_i hok
    exact ⟨hok.1, hok.2, (Except.ok.inj h).symm⟩
  · cases h

private theorem cond_eval_ok {α : Type} {b : Bool} {a c : Query.Scalar α} {v : α}
    (h : (DslBranch.condScalar b a c).eval = .ok v) :
    (b = true ∧ a.eval = .ok v) ∨ (b = false ∧ c.eval = .ok v) := by
  cases hb : b with
  | true =>
    simp [DslBranch.condScalar, hb] at h
    exact Or.inl ⟨rfl, h⟩
  | false =>
    simp [DslBranch.condScalar, hb] at h
    exact Or.inr ⟨rfl, h⟩

open LeanSVM.Verify.Query in
theorem oracle_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          0 < price ∧ price ≤ MAX_PRICE ∧ price = byteArrayReadU64 ix 1 ∧
          OracleBudget before c.slot ix) ∧
    (∀ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∀ old, c.accts b.mktKey = some old →
      old.owner = p ∧ old.data.size = Market.size.toNat ∧ byteArrayReadU32 old.data 0 = MAGIC_MARKET ∧
      metaIsWritable metas b.mktKey = true ∧ SpanValid b.mktData Market.size ∧
      StructMemWrites b.mktData oracleSpans b.tx.sPre t) := by
  have frame := oracle_writes bounds run
  obtain ⟨b', hNd', w, _, hFr, hPost, _⟩ := updateOracle_backward bounds run
  obtain ⟨hIx18, hSat, _, hRest⟩ := hPost
  have hIx18' : 18 ≤ ix.size := hIx18
  have hM := hSat (0, Core.Impl.marketSpec) (by simp [Core.Impl.updateOracleHandler])
  have hS := hSat (1, Core.Impl.signerSpec) (by simp [Core.Impl.updateOracleHandler])
  have hMktWr : metaIsWritable metas (b'.key 0) = true := hM.writable rfl
  have hSig : b'.key 1 ∈ signers := by
    have hs := hS.signer rfl
    change decide (b'.key 1 ∈ signers) = true at hs
    exact of_decide_eq_true hs
  cases hRd : Core.Impl.updateOracleHandler.read.eval
      (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)) with
  | error _ => simp [hRd] at hRest
  | ok r =>
    rw [hRd] at hRest
    dsimp only at hRest
    cases hCmp : (Core.Impl.oracleCompute r c.slot).eval with
    | error e =>
      have hCmp' : (Core.Impl.updateOracleHandler.compute r c.slot).eval = .error e := hCmp
      rw [hCmp'] at hRest
      exact hRest.elim
    | ok out =>
      have hOldSome : ∃ old, c.accts (b'.key 0) = some old := by
        cases hLk : c.accts (b'.key 0) with
        | none =>
          have h0 := hM.minSize (by decide)
          change Market.size ≤ UInt64.ofNat (c.acctOrEmpty (b'.key 0)).data.size at h0
          simp [Chain.acctOrEmpty, hLk] at h0
          exact absurd h0 (by decide)
        | some old => exact ⟨old, rfl⟩
      obtain ⟨old, hOld⟩ := hOldSome
      have hAcctEq : (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).acct 0 = old := by
        change c.acctOrEmpty (b'.key 0) = old
        simp [Chain.acctOrEmpty, hOld]
      have hOwn : old.owner = p := by
        have ho := hM.owner
        change ((Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).acct 0).owner = p at ho
        rwa [hAcctEq] at ho
      have hMag : byteArrayReadU32 old.data 0 = MAGIC_MARKET := by
        have ht := hM.tag Market.magicOff MAGIC_MARKET rfl
        change byteArrayReadU32
          ((Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).acct 0).data
          0 = MAGIC_MARKET at ht
        rwa [hAcctEq] at ht
      svm_query_ok [Core.Impl.updateOracleHandler, Query.pure] at hRd
      obtain ⟨hSzEq, hActEq, hAuthEq, hRDef⟩ := hRd
      have hSz : old.data.size = Market.size.toNat := by
        have h1 := congrArg UInt64.toNat hSzEq
        have hLenLt : old.data.size < 2 ^ 64 := by
          have h := bounds.2.1 (metas[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 2) b'.hLen)) (List.getElem_mem _)
          have h0 : c.acctOrEmpty (metas[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 2) b'.hLen)).key = old := by
            change c.acctOrEmpty (b'.key 0) = old
            simp [Chain.acctOrEmpty, hOld]
          change (c.acctOrEmpty _).data.size + _ < 2 ^ 64 at h
          rw [h0] at h
          omega
        rw [hAcctEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt] at h1
        exact h1
      have hAct : (Market.readBytes old.data).status = STATUS_ACTIVE := by
        simpa [hAcctEq, Market.readBytes] using hActEq
      have hAuth : (Market.readBytes old.data).oracleAuth = b'.key 1 := by
        have hA := of_decide_eq_true hAuthEq
        rw [hAcctEq] at hA
        exact hA
      subst hRDef
      have b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p := ⟨b', hNd'⟩
      have hv : SpanValid b.mktData Market.size := by
        have hSv := (b'.slot_spanValid (hNd' 0)).1
        have hSzU : UInt64.ofNat (b'.acct 0).data.size = Market.size := by
          have hAcc0 : b'.acct 0 = old := accountEq b' hOld
          rw [hAcc0, hSz]
          rfl
        have hSv' : SpanValid (b'.dataPtr 0) Market.size := by simpa [hSzU] using hSv
        exact hSv'
      have agree := hFr.accMemUnchanged b'.ixSpanValid (fun _ _ h => h)
      have hPriceEq := serializeTx_ix_readU64 bounds agree (off := 1) (by omega)
      unfold Core.Impl.oracleCompute at hCmp
      obtain ⟨_, hS1, hCmp⟩ := scalar_bind_ok hCmp
      obtain ⟨_, hS2, hCmp⟩ := scalar_bind_ok hCmp
      obtain ⟨diffK, hDK, hCmp⟩ := scalar_bind_ok hCmp
      have hDK := scalar_checkedMul_ok hDK
      obtain ⟨_, hS3, _⟩ := scalar_bind_ok hCmp
      have hSlotLt' : (Market.readBytes old.data).lastOracleSlot < c.slot := by
        simpa [hAcctEq, Market.readBytes] using of_decide_eq_true (scalar_req_ok hS1)
      have hPBounds := scalar_req_ok hS2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPBounds
      have hBudget : OracleBudget (Market.readBytes old.data) c.slot ix := by
        unfold OracleBudget
        dsimp only
        have hFSign : ((byteArrayReadU64 ix 9 &&& 0xFF).toUInt8) = byteArrayRead ix 9 :=
          byteArrayReadU64_and_ff ix 9
        have hIxEq : (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).ix = ix := rfl
        rw [hAcctEq, hIxEq] at hS3 hDK
        change (DslBranch.condScalar _ _ _).eval = .ok _ at hS3
        simp only [show (1 : UInt64).toNat = 1 from rfl, show (9 : UInt64).toNat = 9 from rfl,
          show (10 : UInt64).toNat = 10 from rfl, hFSign] at hS3
        rcases cond_eval_ok hS3 with ⟨hEmp, hS3⟩ | ⟨_, hS3⟩
        · have hZF := scalar_req_ok hS3
          simp only [Bool.and_eq_true, beq_iff_eq] at hEmp hZF
          exact Or.inl ⟨⟨hEmp.1.1.1, hEmp.1.1.2, hEmp.1.2, hEmp.2⟩, hZF.1, hZF.2⟩
        · obtain ⟨maxA, hMd, hS3⟩ := scalar_bind_ok hS3
          obtain ⟨_, hLt, hMaxA⟩ := scalar_mulDiv_ok hMd
          obtain ⟨_, hDistReq, hS3⟩ := scalar_bind_ok hS3
          have hDist' := of_decide_eq_true (scalar_req_ok hDistReq)
          have hVal : maxA.toNat =
              (Market.readBytes old.data).markPrice.toNat *
              (if c.slot == (Market.readBytes old.data).lastOracleSlot + 1 &&
                  (Market.readBytes old.data).maxMoveBps > 1
                then (Market.readBytes old.data).maxMoveBps >>> 1
                else (Market.readBytes old.data).maxMoveBps).toNat / BPS_DEN.toNat := by
            rw [hMaxA, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
            rfl
          rcases cond_eval_ok hS3 with ⟨_, hS3⟩ | ⟨_, hS3⟩
          · have hZF := scalar_req_ok hS3
            simp only [Bool.and_eq_true, beq_iff_eq] at hZF
            refine Or.inr ⟨?_, ?_, ?_⟩
            · rw [hZF.1]
              decide
            · rw [hZF.2, UInt64.toNat_zero, Nat.add_zero]
              exact Nat.mul_le_mul_right _ (Nat.le_trans (UInt64.le_iff_toNat_le.mp hDist') (Nat.le_of_eq hVal))
            · rw [hZF.2]
              exact Nat.zero_le _
          · obtain ⟨maxK, hMK, hS3⟩ := scalar_bind_ok hS3
            have hMK := scalar_checkedMul_ok hMK
            obtain ⟨maxFD, hFD, hFCReq⟩ := scalar_bind_ok hS3
            have hFC := scalar_req_ok hFCReq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hFC
            rcases cond_eval_ok hFD with ⟨_, h0⟩ | ⟨_, hMd2⟩
            · have hFD0 : maxFD = 0 := (Except.ok.inj h0).symm
              subst hFD0
              obtain ⟨hMove, hRate⟩ := withinBudget hDist' hMK hDK hFC.2 (Nat.zero_le 0)
              exact Or.inr ⟨hFC.1, Nat.le_trans hMove (Nat.le_of_eq (congrArg (· * K_SCALE.toNat) hVal)),
                Nat.le_trans hRate (Nat.zero_le _)⟩
            · obtain ⟨_, hLt2, hFDVal⟩ := scalar_mulDiv_ok hMd2
              have hBnd : maxFD.toNat ≤
                  fundingLimit (Market.readBytes old.data).markPrice
                    (Market.readBytes old.data).fundingCfg
                    (c.slot - (Market.readBytes old.data).lastOracleSlot) := by
                rw [hFDVal, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt2]
                exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (fundingScale _ _))
              obtain ⟨hMove, hRate⟩ := withinBudget hDist' hMK hDK hFC.2 hBnd
              exact Or.inr ⟨hFC.1, Nat.le_trans hMove (Nat.le_of_eq (congrArg (· * K_SCALE.toNat) hVal)), hRate⟩
      refine ⟨⟨b, old, hOld, hAuth, hSig, hAct, hSlotLt', w, hFr,
          hPriceEq ▸ hPBounds.1, hPriceEq ▸ hPBounds.2, hPriceEq, hBudget⟩,
        fun b2 old2 hOld2 =>
          Option.some.inj (hOld.symm.trans hOld2) ▸ ⟨hOwn, hSz, hMag, hMktWr, hv, frame b2 hv⟩⟩

/-- Op 4 accepts updates only from the market's stored oracle signer. -/
theorem handleUpdateOracle_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((oracle_effect bounds run).1) := (oracle_effect bounds run).1
/-- The part of a close that writes: the whole balance of account `i` goes to account `j`, and `i` is given up. -/
def closeProgram (b : TxSlotBundle c metas sg ix p n) (i j : Fin n) : SolanaM Unit := do
  let funds ← AccountView.lamports (b.slotPtr i.val)
  let destFunds ← AccountView.lamports (b.slotPtr j.val)
  let total ← checkedAdd64 destFunds funds
  Query.Close.release (b.slotPtr i.val) (b.slotPtr j.val) total

/-- Closing deletes the source and credits its full balance, including a zero refund. -/
abbrev CloseCommit (c next : Chain) (src dst : Pubkey) : Prop :=
  next.accts src = none ∧ (next.acctOrEmpty dst).lamports.toNat =
    (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat

/-- A positive refund balance gives an actual destination account, including a newly funded one. -/
theorem CloseCommit.dest {c next src dst} (h : CloseCommit c next src dst)
    (positive : 0 < (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat) :
    ∃ a, next.accts dst = some a ∧
      a.lamports.toNat = (c.acctOrEmpty src).lamports.toNat + (c.acctOrEmpty dst).lamports.toNat := by
  have total := h.2
  cases found : next.accts dst with
  | none =>
    rw [← total] at positive
    simp [Chain.acctOrEmpty, found] at positive
  | some a => exact ⟨a, rfl, by simpa [Chain.acctOrEmpty, found] using total⟩

theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j) (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j b.sPre = .ok () t) :
    CloseCommit c (commitTx c metas sg t) (b.key i) destKey ∧
    MemStackOr b.sPre t (fun x => b.inDirtySlots [i.val] x ∨ inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x) := by
  have span (n : Fin k) := FrameAuto.slot_base_span (b := b) (i := n) (w := 88)
    (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])
  have hi := (b.slot_info ni).2.1
  have hj := (b.slot_info nj).2.1
  have apart := FrameAuto.slots_disjoint (span i) (span j) hne ni nj
  unfold spansDisjoint at apart
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have boundI : (b.slotPtr i.val).toNat + 88 ≤ 2 ^ 64 := by omega
  have boundJ : (b.slotPtr j.val).toNat + 88 ≤ 2 ^ 64 := by omega
  have readLam {n : Fin k} (nd : b.nonDup n = true) :
      b.sPre.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) = (b.acct n).lamports :=
    (b.slot_info nd).2.2.2.2.2.1
  unfold closeProgram at run
  obtain ⟨funds, _, ⟨hF, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨destFunds, _, ⟨hD, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨total, _, ⟨_, hSum, hSumNat, rfl⟩, run⟩ := via run (checkedAdd64_ok_iff ..).mp
  rw [Query.Close.release_run] at run
  cases run
  subst hkj
  refine ⟨⟨commitTx_slot_reaped c metas sg _ wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i ni)
    (ClosedAccount.closed_empty boundI).lamports, ?_⟩,
    (ClosedAccount.closed_frame boundI boundJ).weaken fun x hx => hx.imp_left fun hit => ?_⟩
  · rw [commitTx_acctOrEmpty_writable_lamports c metas sg _ wj
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nj)]
    refine (congrArg UInt64.toNat (ClosedAccount.closed_paid boundI boundJ (by omega))).trans ?_
    rw [hSumNat, hD, hF, readLam ni, readLam nj, Nat.add_comm]
    rfl
  · refine ⟨i, List.mem_singleton_self _, ni, ?_⟩
    have own : (b.slotPtr i.val + ABI.accOwnerOffset).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by
        change _ + 40 < _
        omega)
    have h48 : (48 : UInt64).toNat = 48 := rfl
    unfold inSpan at hit
    unfold inSlotFull inSpanNat
    omega

theorem closeAccount_bounded_aux : Core.Impl.closeAccountHandler.Bounded :=
  Core.Impl.closeAccountHandler.bounded
    (fun p hp => by
      simp only [Core.Impl.closeAccountHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 := hSat (0, { writable := true, owner := .program, minSize := Market.size })
        (by simp [Core.Impl.closeAccountHandler])
      have hLegs : ∀ (hSz : PflOff.size.toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat) (n : Nat),
          n ≤ 8 → (Core.Impl.checkLegsFlatQuery (l := 1) 0 n).bounded x := by
        intro hSz n
        induction n with
        | zero => exact fun _ => trivial
        | succ n ih =>
          intro hn
          have hU : UInt64.size = 2 ^ 64 := rfl
          have hFits : ∀ off : UInt64, off.toNat + 1 ≤ 104 →
              Query.Fits x 0 (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off) 1 := by
            intro off ho
            have hMul : (UInt64.ofNat n * Leg.size).toNat = n * 104 := by
              have h104 : Leg.size.toNat = 104 := rfl
              rw [UInt64.toNat_mul, h104, UInt64.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
            have hBase : (PortfolioHeader.size + UInt64.ofNat n * Leg.size).toNat = 144 + n * 104 := by
              have h144 : PortfolioHeader.size.toNat = 144 := rfl
              rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by omega)]
            have hAdd : (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat = 144 + n * 104 + off.toNat := by
              rw [UInt64.toNat_add, hBase, Nat.mod_eq_of_lt (by omega)]
            have hPfl : PflOff.size.toNat = 976 := rfl
            change (PortfolioHeader.size + UInt64.ofNat n * Leg.size + off).toNat + 1 ≤
              (UInt64.ofNat (x.acct 0).data.size).toNat
            rw [hAdd]
            omega
          exact ⟨hFits Leg.activeOff (by decide), fun _ _ => ⟨hFits Leg.sideOff (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => ih (by omega)⟩⟩⟩
      simp only [Core.Impl.closeAccountHandler]
      refine ⟨trivial, fun dlen hdlen => ⟨trivial, fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun magic _ => ?_⟩⟩⟩
      dsimp only [Core.Impl.condQuery]
      by_cases hP : (magic == MAGIC_PORTFOLIO) = true
      · simp only [hP, ↓reduceIte]
        refine ⟨trivial, fun _ hSzEq => ?_⟩
        have hPflSz : PflOff.size.toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat := by
          have hd : dlen = UInt64.ofNat (x.acct 0).data.size := by simpa [Query.size] using hdlen.symm
          have heq : (dlen == PflOff.size) = true := by
            simp only [Query.check] at hSzEq
            split at hSzEq
            · assumption
            · cases hSzEq
          rw [hd] at heq
          exact Nat.le_of_eq (congrArg UInt64.toNat (beq_iff_eq.mp heq)).symm
        have hFitP : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ PflOff.size.toNat → Query.Fits x 0 off w :=
          fun _ _ h => Nat.le_trans h hPflSz
        refine ⟨⟨hFitP PortfolioHeader.ownerOff 32 (by decide), trivial⟩, fun _ _ =>
          ⟨trivial, fun _ _ => ⟨hFitP PortfolioHeader.capitalOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalLockedMmOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalMmOff 8 (by decide), fun _ _ =>
          ⟨hFitP PortfolioHeader.totalImOff 8 (by decide), fun _ _ =>
          ⟨trivial, fun _ _ => ⟨hLegs hPflSz Core.Impl.maxLegsNat (by decide),
            fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        by_cases hM : (magic == MAGIC_MARKET) = true
        · simp only [hM, ↓reduceIte]
          refine ⟨trivial, fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
            ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · simp only [hM, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, fun _ _ => trivial⟩)

/-- Op 19 requires a signing authority and a distinct writable destination. -/
theorem closeAccount_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧ (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧ size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon b.tx.sPre = .ok () t := by
  have hDef : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) =
      (do
        let (acc, authority, dest, ixSlice, pid) ← Core.SimpleOps.CloseAccountAccs.unpack ACC_MEM_LO
        Core.Impl.closeAccountHandler.run (Pure.pure 0)
            (Query.Cursor.fixed (DslEvent.slot3 acc authority dest) ixSlice pid))
        (serializeTx c metas signers ix p) := rfl
  rw [hDef] at run
  obtain ⟨⟨_, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds)
  dsimp only at run
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  let tx := mkCanonBundle (progId := p) bounds (Nat.le_refl metas.length)
  let slot3Idx : Fin 3 → Fin 3 := fun j => match j.val with | 0 => 0 | 1 => 1 | _ => b.destCanon
  let idx : Fin 3 → Fin metas.length := fun j => ⟨(slot3Idx j).val, Nat.lt_of_lt_of_le (slot3Idx j).isLt b.tx.hLen⟩
  have hNd : ∀ j : Fin 3, tx.nonDup (idx j) = true := fun j => by
    match j with
    | ⟨0, _⟩ => exact congrArg (!·) (b.tx.hNonDup 0 ni)
    | ⟨1, _⟩ => exact congrArg (!·) (b.tx.hNonDup 1 na)
    | ⟨2, _⟩ => exact congrArg (!·) (b.tx.hNonDup b.destCanon nj)
  let cur : Query.Cursor (Fin 3) := Query.slotCursor tx idx
  let x := Query.inputs c metas signers ix p idx
  have hCurEq : (
      (Query.Cursor.fixed (DslEvent.slot3 (b.tx.slotPtr 0) (b.tx.slotPtr 1) (b.tx.slotPtr b.destCanon.val))
        ({ ptr := afterAccsPtr ACC_MEM_LO b.tx.specs + 8, len := UInt64.ofNat ix.size }) b.tx.progIdPtr) :
      Query.Cursor (Fin 3)) = cur := by
    congr 1
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hRunClose : Core.Impl.closeAccountHandler.run (Pure.pure 0) cur tx.sPre = .ok () t := by
    rw [← hCurEq]
    exact run
  unfold DslCloseSilent.VerifiedCloseHandlerSilent.run at hRunClose
  obtain ⟨hIx, hRunClose⟩ := Verify.bind_require_ok hRunClose
  have hIxLe : 1 ≤ ix.size := by
    have := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hIx)
    change UInt64.toNat 1 ≤ tx.ixSlice.len.toNat at this
    rwa [tx.ixSlice_len_toNat] at this
  have hDec : Query.Decodes 1 x cur tx.sPre := Query.decodeSlots tx idx hNd (MemStackOr.refl _ _) hIxLe
  have hBnd : Core.Impl.closeAccountHandler.toCloseModel.read.bounded x :=
    closeAccount_bounded_aux x hIxLe
  obtain ⟨isPfl, s1, hRdRun, hRunClose⟩ := (bind_ok_iff ..).mp hRunClose
  change Core.Impl.closeAccountHandler.toCloseModel.read.run cur tx.sPre = .ok isPfl s1 at hRdRun
  rw [Core.Impl.closeAccountHandler.toCloseModel.read.valid hDec hBnd] at hRdRun
  cases hRdEv : Core.Impl.closeAccountHandler.toCloseModel.read.eval x with
  | error _ =>
    rw [hRdEv] at hRdRun
    cases hRdRun
  | ok rv =>
    rw [hRdEv] at hRdRun
    simp only [Query.result] at hRdRun
    cases hRdRun
    obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x isPfl).mp hRdEv
    have hS0 := hSatAll (0, { writable := true, owner := .program, minSize := Market.size })
      (by simp [Core.Impl.closeAccountHandler])
    have hS1 := hSatAll (1, Core.Impl.signerSpec)
      (by simp [Core.Impl.closeAccountHandler])
    have hS2 := hSatAll (2, { writable := true })
      (by simp [Core.Impl.closeAccountHandler])
    have hNe02 : b.accKey ≠ b.destKey := by
      have h := hDistAll (0, 2)
        (by simp [Core.Impl.closeAccountHandler])
      change b.accKey ≠ b.tx.key b.destCanon at h
      rwa [b.dest_canon_key] at h
    have hSig : b.authorityKey ∈ signers := by
      have h := hS1.signer rfl
      change decide (b.authorityKey ∈ signers) = true at h
      exact decide_eq_true_eq.mp h
    have hWr0 : metaIsWritable metas b.accKey = true := hS0.writable rfl
    have hWr2 : metaIsWritable metas (b.tx.key b.destCanon) = true := hS2.writable rfl
    have hOwn0 : (b.tx.acct 0).owner = p := hS0.owner
    have hLen0 : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.tx.acct 0).data.size :=
      (b.tx.slot_info ni).2.2.2.2.2.2.1
    have hLt0 : (b.tx.acct 0).data.size < UInt64.size := by
      have hi := (b.tx.slot_info ni).2.1
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hi
    have hBranch : (isPfl = true ∧ (b.tx.acct 0).data.size = PflOff.size.toNat ∧
        (PortfolioHeader.readBytes (c.acctOrEmpty b.accKey).data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes (c.acctOrEmpty b.accKey).data).owner = b.authorityKey) ∨
      (isPfl = false ∧ (b.tx.acct 0).data.size = Market.size.toNat ∧
        (Market.readBytes (c.acctOrEmpty b.accKey).data).magic = MAGIC_MARKET ∧
        (Market.readBytes (c.acctOrEmpty b.accKey).data).status = STATUS_RESOLVED) := by
      unfold Core.Impl.closeAccountHandler at hReadOk
      dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.tag, Core.Impl.condQuery,
        Query.same, Core.Impl.readFieldKey, Query.Key.get, Query.byte, Query.word, Pure.pure, Query.pure] at hReadOk
      obtain ⟨_, hReadOk⟩ := except_bind_ite_ok hReadOk
      dsimp only [Except.bind] at hReadOk
      by_cases hP : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_PORTFOLIO) = true
      · rw [ite_eq_left hP] at hReadOk
        obtain ⟨hEqP, hReadOk⟩ := except_bind_ite_ok hReadOk
        obtain ⟨hOwnEq, hReadOk⟩ := except_bind_ite_ok hReadOk
        obtain ⟨_, hReadOk⟩ := except_bind_ite_ok hReadOk
        cases hLg : (Core.Impl.checkLegsFlatQuery 0 Core.Impl.maxLegsNat).eval x with
        | error _ =>
          rw [hLg] at hReadOk
          cases hReadOk
        | ok _ =>
          rw [hLg] at hReadOk
          cases hReadOk
          have hSzN : (b.tx.acct 0).data.size = PflOff.size.toNat := by
            have hN := congrArg UInt64.toNat (beq_iff_eq.mp hEqP)
            change (UInt64.ofNat (b.tx.acct 0).data.size).toNat = PflOff.size.toNat at hN
            rwa [UInt64.toNat_ofNat_of_lt' hLt0] at hN
          exact Or.inl ⟨rfl, hSzN, beq_iff_eq.mp hP, decide_eq_true_eq.mp hOwnEq⟩
      · rw [ite_eq_right hP] at hReadOk
        by_cases hM : (byteArrayReadU32 (x.acct 0).data PortfolioHeader.magicOff.toNat == MAGIC_MARKET) = true
        · rw [ite_eq_left hM] at hReadOk
          obtain ⟨hEqM, hReadOk⟩ := except_bind_ite_ok hReadOk
          obtain ⟨hSt, hReadOk⟩ := except_bind_ite_ok hReadOk
          obtain ⟨_, hReadOk⟩ := except_bind_ite_ok hReadOk
          cases hReadOk
          have hSzN : (b.tx.acct 0).data.size = Market.size.toNat := by
            have hN := congrArg UInt64.toNat (beq_iff_eq.mp hEqM)
            change (UInt64.ofNat (b.tx.acct 0).data.size).toNat = Market.size.toNat at hN
            rwa [UInt64.toNat_ofNat_of_lt' hLt0] at hN
          exact Or.inr ⟨rfl, hSzN, beq_iff_eq.mp hM, beq_iff_eq.mp hSt⟩
        · rw [ite_eq_right hM] at hReadOk
          cases hReadOk
    rcases hBranch with ⟨rfl, hSzN, hMag, hOwn⟩ | ⟨rfl, hSzN, hMag, hSt⟩
    · refine ⟨b, hSig, hNe02, Or.inl ⟨hMag, hOwn⟩, hWr0, hWr2, hOwn0, PflOff.size, Or.inl rfl,
        hLen0.trans (UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat_of_lt' hLt0, hSzN])),
        Nat.le_of_eq hSzN.symm, ?_⟩
      unfold closeProgram
      dsimp only [Core.Impl.closeAccountHandler, Pure.pure, Query.Scalar.pure, Bind.bind, SolanaM.bind, SolanaM.pure,
        cur, Query.slotCursor, idx, slot3Idx, tx, storeU64] at hRunClose ⊢
      exact hRunClose
    · refine ⟨b, hSig, hNe02, Or.inr ⟨hMag, hSt⟩, hWr0, hWr2, hOwn0, Market.size, Or.inr rfl,
        hLen0.trans (UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat_of_lt' hLt0, hSzN])),
        Nat.le_of_eq hSzN.symm, ?_⟩
      unfold closeProgram
      dsimp only [Core.Impl.closeAccountHandler, Pure.pure, Query.Scalar.pure, Bind.bind, SolanaM.bind, SolanaM.pure,
        cur, Query.slotCursor, idx, slot3Idx, tx, storeU64] at hRunClose ⊢
      exact hRunClose
theorem handleCloseAccount_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      metaIsWritable metas b.accKey = true ∧ CloseCommit c (commitTx c metas signers t) b.accKey b.destKey ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) :=
  let ⟨b, sig, ne, guards, wi, wj, _, _, _, _, _, tail⟩ := closeAccount_effect bounds run
  ⟨b, sig, ne, wi, (closeTail b.tx b.acc_nonDup b.dest_canon_nonDup (fun eq => ne ((congrArg b.tx.key eq).trans
    b.dest_canon_key)) wi wj b.dest_canon_key tail).1, guards⟩
private theorem initVaultCpis (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation p hCpi)
    {sTop sAlloc sAssign sGen : SvmState} {bump : UInt8} {rent cur : UInt64}
    (hTokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (hSysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) (b.tx.sPreCpi hCpi) = .ok () sTop)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump sTop = .ok () sAlloc)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump sAlloc = .ok () sAssign)
    (hInit3 : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) sAssign = .ok () sGen) :
    (b.tx.acct 3).data.size = 0 ∧ sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.tx.sPre sGen (fun x => (b.tx.acct 1).data.size = 0 ∧
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧ AccMemUnchanged b.tx.sPre sGen (b.tx.slotPtr 0) 88 ∧
      readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6))) = b.tx.key 2 ∧
      readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6))) = b.tx.key 3 := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have ⟨i0, i1, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨b.tx.slot_info (nd ⟨0, by decide⟩),
    b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩),
    b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i3 i4 i5
  have ⟨n8, n80, n165, n200, n224⟩ : (8 : UInt64).toNat = 8 ∧ (80 : UInt64).toNat = 80 ∧
    (165 : UInt64).toNat = 165 ∧ (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega),
    ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  have keyOf {i : Fin 6} {v} (h : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h)
  obtain ⟨topWrites, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre sTop (fun x =>
      (b.tx.acct 1).data.size = 0 ∧ inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      sTop.cpiHandler = hCpi ∧ 1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hK13 : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 1) ≠ accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (((serializeTxWithCpi_accKey ..).symm.trans (he.trans
            (serializeTxWithCpi_accKey ..))).trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, _, _, _, mem, zero⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by svm_frame_arith) hSysId i1.1
        (by svm_frame_arith) i3.1 (by svm_frame_arith) (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3))
        hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      have empty := congrArg UInt64.toNat (zero.symm.trans i1.2.2.2.2.2.2.1)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by svm_frame_arith)] at empty
      exact ⟨mem.weaken fun _ => Or.imp_left (fun hit => ⟨empty.symm, hit⟩), h, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have topFr := topWrites.weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) fun _ => Or.imp_left And.right
  let W (x : Ptr) := (b.tx.acct 1).data.size = 0 ∧ inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have W1 : MemStackOr b.tx.sPre sTop W := topWrites.weaken fun _ => Or.imp_right fun hx => by
    unfold inSpan at hx ⊢
    svm_frame_arith
  have sysKey : b.tx.key 5 = systemProgId := keyOf hSysId
  have hVault :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (slot_spanValid (head i) (nd i)) (Avoids.or (fun x hx hit =>
      Avoids.span (slots_disjoint (head i) (fits 1)
      (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)) x hx hit.2) (Avoids.span (slots_disjoint (head i) hVault
      (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have W2 : MemStackOr b.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  obtain ⟨lenLe, W4⟩ := tokenInitializeAccount3_initVault_step b.tx nd policy hGuard (h3.trans (h2.trans hH1))
    (by omega) (by omega) (hTokId.imp keyOf keyOf) W3 (keyAt W3) (keyAt W2) s2Len s3Own assignFr hInit3
  have vaultKey := (W4.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
    (fun hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm (slots_disjoint (slot_subspan (off := ABI.accKeyOffset)
      (w := 32) (nd 3) (by simp [slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1))) hK hit.2)
    fun hv => by
      change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
      simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
      omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  let lenSpan := slot_subspan (b := b.tx) (i := 3) (off := ABI.accDataLenOffset) (w := 8) (nd 3)
    (by simp [slotSize, ABI.accDataLenOffset, pad])
  have empty := congrArg UInt64.toNat (preLen.symm.trans ((topFr.readU64_disjoint (FrameAuto.slot_spanValid lenSpan
    (nd 3)) (Avoids.or (Avoids.span (slots_disjoint lenSpan (fits 1) (by decide) (nd 3) (nd 1))) (Avoids.span
      (fields_disjoint (slot_spanValid (head 3) (nd 3)) (by decide) (by decide) (by decide))))).trans
    i3.2.2.2.2.2.2.1))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by svm_frame_arith)] at empty
  exact ⟨empty.symm, lenLe, W4, hdr W4 0 (by decide), keyAt W4 2 (by decide), vaultKey⟩
private theorem peelInitDex_ok {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      ∃ old, c.accts b.dexKey = some old ∧ old.owner = p ∧ old.data.size = Dex.size.toNat ∧
        byteArrayReadU32 old.data 0 = 0 ∧ SpanValid b.dexData Dex.size ∧
        metaIsWritable metas b.dexKey = true ∧
        (b.tx.sPreCpi hCpi).readU8 (b.tx.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0 ∧
        (b.tx.sPreCpi hCpi).readU8 (b.tx.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0 ∧
        (accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
          accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId) ∧
        accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId ∧
        (2_039_280 : UInt64) ≤ (b.tx.sPreCpi hCpi).readU64 (b.tx.ixSlice.ptr + 4) ∧
        (let s0 := b.tx.sPreCpi hCpi
         let vb := s0.readU8 (b.tx.ixSlice.ptr + 1)
         let dec := s0.readU8 (b.tx.ixSlice.ptr + 2)
         let frz := s0.readU8 (b.tx.ixSlice.ptr + 3)
         let rent := s0.readU64 (b.tx.ixSlice.ptr + 4)
         (do
           LeanSVM.Token2022.requireCollateralMint b.mintPtr b.tokProgPtr dec (frz == 1)
             Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
           let curLam ← AccountView.lamports b.vaultPdaPtr
           if curLam < rent then
             CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr (rent - curLam)
           CPI.systemAllocateSigned b.sysProgPtr b.vaultPdaPtr 165 TAG_DEX_VAULT
             (AccountView.keyPtr b.dexPtr) vb
           CPI.systemAssignSigned b.sysProgPtr b.vaultPdaPtr (AccountView.keyPtr b.tokProgPtr)
             TAG_DEX_VAULT (AccountView.keyPtr b.dexPtr) vb
           CPI.tokenInitializeAccount3 b.tokProgPtr b.vaultPdaPtr b.mintPtr
             (AccountView.keyPtr b.vaultPdaPtr)
           Core.Impl.initDexWriteHandler.run (SolanaM.pure 0)
             (Query.Cursor.fixed
               (Core.Impl.slot6 b.dexPtr b.adminPtr b.mintPtr b.vaultPdaPtr b.tokProgPtr b.sysProgPtr)
                  b.tx.ixSlice b.tx.progIdPtr)) s0 = .ok () t) := by
  rw [InitDexDslSpec.handleInitDex_eq] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  obtain ⟨⟨⟩, sChk, hChk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hSChk, _, hDexWrt, hDexOwn, hDexSz, hDexMag, signed, writable, _, hTokId, hSysId, _, rentMin⟩ :=
    InitDexDslSpec.initDexCheck_spec _ _ _ _ _ _ _ _ _ _ hChk
  rw [hSChk] at run
  have dexWrt := (ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) (nd 0)).writable.mp hDexWrt
  rw [u64_add_0] at hDexMag
  obtain ⟨old, hOld, hOldOwn, size, magic, hv⟩ := b.tx.unpack_owned_magic_slot_of_agree
    (s := b.tx.sPreCpi hCpi) (nd 0) (by decide) (fun _ _ => rfl) (hDexOwn.trans b.tx.lift_progId) hDexSz hDexMag
  obtain ⟨vb, s1, hVb, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hVb
  rw [← hVb.1, ← hVb.2] at run
  obtain ⟨dec, s2, hDec, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hDec
  rw [← hDec.1, ← hDec.2] at run
  obtain ⟨frz, s3, hFrz, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hFrz
  rw [← hFrz.1, ← hFrz.2] at run
  obtain ⟨rent, s4, hRent, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hRent
  rw [← hRent.1, ← hRent.2] at run
  exact ⟨b, old, hOld, hOldOwn, size, magic, hv, dexWrt, signed, writable, hTokId, hSysId, rentMin, run⟩
/-- Initialization effect for legacy SPL Token (`defaultCpiHandler`) and Token-2022 under
    `Token2022NoOwnerEscalation`: mint acceptance, vault CPI isolation (`dataLen ≤ 165`), genesis `Dex` record. -/
theorem initDex_effect {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation p hCpi)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
        CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent (b.tx.sPreCpi hCpi) = .ok () sTop) ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := readPubkey b.tx.sPre (AccountView.keyPtr b.mintPtr)
        vaultPda := readPubkey b.tx.sPre (AccountView.keyPtr b.vaultPdaPtr) }) ∧
      ∃ old s4, c.accts b.dexKey = some old ∧ old.data.size = Dex.size.toNat ∧ byteArrayReadU32 old.data 0 = 0 ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
        (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
        MemStackOr b.tx.sPre s4 (fun x => (b.tx.acct 1).data.size = 0 ∧
          inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧
        AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧ MemStackOr s4 t (inSpan b.dexData Dex.size) := by
  obtain ⟨b, old, hOld, _, size, magic, hv, dexWrt, signed, writable, hTokId, hSysId, rentMin, run⟩ :=
    peelInitDex_ok bounds unpackAt run
  have nd := b.allNonDup
  obtain ⟨⟨⟩, sf, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨beforeLamports, _, ⟨lamEq, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, len, mem, header, mint, vault⟩ :=
    initVaultCpis b policy hGuard hTokId hSysId topup hAlloc hAssign hInit3
  obtain ⟨readback, tail⟩ := InitDexDslSpec.initDexWrite_spec _ _ _ _ _ _ _ _ _ _ hv run
  dsimp only [Lifecycle.InitDexAccs.Bundle.mintPtr, Lifecycle.InitDexAccs.Bundle.vaultPdaPtr] at readback
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 2)) = _ at mint
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 3)) = _ at vault
  rw [show Dex.zero = zeroDex by decide, mint.trans (b.tx.lift_read_keyPtr (i := 2) (nd 2)).symm,
    vault.trans (b.tx.lift_read_keyPtr (i := 3) (nd 3)).symm] at readback
  refine ⟨b, (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (nd 1)).signer.mp signed, fun hz => ⟨_, sTop,
    rentMin, ?_⟩, ⟨_, _, _, readback⟩, old, sGen, hOld, size, magic, dexWrt, (ConstructiveChainAuto.slotFacts b.tx
    (k := 3) (by decide) (nd 3)).writable.mp writable, vsz, len, mem, header, tail⟩
  rw [lamEq.trans ((b.tx.slot_info (nd 3)).2.2.2.2.2.1.trans hz)] at topup
  simpa only [UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin, ↓reduceIte, UInt64.sub_zero]
    using topup
/-- A successful initialization installs the full genesis record after the vault CPIs. -/
theorem handleInitDex_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ (start : {s : SvmState // s = b.tx.sPre}) (bump decimals freeze : UInt8), Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey start.val (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start.val (AccountView.keyPtr b.vaultPdaPtr) } ∧ Conserved (Dex.read t b.dexData) :=
  let ⟨b, sig, rent, ⟨bump, dec, freeze, record⟩, _⟩ := initDex_effect bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave p) (Or.inl rfl) (fun {_} h => h) run
  ⟨b, sig, rent, ⟨b.tx.sPre, rfl⟩, bump, dec, freeze, record, (congrArg Conserved record).mpr (rfl : (0 : Nat) = 0)⟩
def mktFields (m : Market) := (m.magic, m.status, m.adlLong, m.kLong)
private theorem mktOptCopy {mkt : AccountView} {ixOff off : UInt64} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {c : Prop} [Decidable c] {s₀ s t : SvmState}
    (vm : SpanValid mkt.dataPtr Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (prev : MemStackOr s₀ s (inSpan mkt.dataPtr Market.size) ∧
      mktFields (Market.read s mkt.dataPtr) = (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO))
    (h : (if c then (Percolator.Core.Impl.createMarketCopyAuthHandler ixOff off).run (SolanaM.pure 0)
      (Query.Cursor.fixed (fun _ => mkt) ix progId) else pure ()) s = .ok () t) :
    MemStackOr s₀ t (inSpan mkt.dataPtr Market.size) ∧ mktFields (Market.read t mkt.dataPtr) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  split at h
  · have hFrame := CreateMarketDslSpec.createMarketCopyAuth_memStackOr (by have := vm.2; omega) h
    refine ⟨prev.1.trans_same (hFrame.weaken fun _ => vm.inSpan_sub fit), Eq.trans ?_ prev.2⟩
    have hTail : StructMemWrites mkt.dataPtr [⟨off, 32⟩] s t :=
      hFrame.weaken fun x hx => ⟨⟨off, 32⟩, List.Mem.head _, hx⟩
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [mktFields,
        show (Market.read t mkt.dataPtr).magic = (Market.read s mkt.dataPtr).magic from
          StructMemWrites.readU32_of_disj hTail vm (by decide) (by decide) (by decide),
        show (Market.read t mkt.dataPtr).status = (Market.read s mkt.dataPtr).status from
          StructMemWrites.readU8_of_disj hTail vm (by decide) (by decide) (by decide),
        show (Market.read t mkt.dataPtr).adlLong = (Market.read s mkt.dataPtr).adlLong from
          StructMemWrites.readU64_of_disj hTail vm (by decide) (by decide) (by decide),
        show (Market.read t mkt.dataPtr).kLong = (Market.read s mkt.dataPtr).kLong from
          StructMemWrites.readU64_of_disj hTail vm (by decide) (by decide) (by decide)]
  · exact ((pure_ok_iff ..).mp h).2 ▸ prev
theorem createMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧
      m.data.size = Market.size.toNat ∧ byteArrayReadU32 m.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      Dex.read t b.dexData = {dexOf d with nextMarketId := (dexOf d).nextMarketId + 1} ∧
      (Dex.read t b.dexData).nextMarketId.toNat = (dexOf d).nextMarketId.toNat + 1 ∧ SpanValid b.mktData Market.size ∧
      mktFields (Market.read t b.mktData) = (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  rw [CreateMarketDslSpec.handleCreateMarket_eq] at run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩, run⟩ := via run
    (Lifecycle.CreateMarketAccs.unpack_sound bounds)
  dsimp only at run
  have nd := b.allNonDup
  obtain ⟨⟨⟩, u, hVal, run⟩ := (bind_ok_iff ..).mp run
  have hSpPre : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨_, hDexWrt, hDexOwn, hDexSz, hDexMag, hMktWrt, hMktOwn, hMktSz, hMktMag, _, hNoOv,
    hDexPost, hSpLoVal, hSpHiVal⟩ :=
    CreateMarketDslSpec.createMarketValidate_spec (b.tx.slotPtr 0) (b.tx.slotPtr 1)
      (b.tx.slotPtr 2) (b.tx.slotPtr 3) b.tx.ixSlice b.tx.progIdPtr b.tx.sPre u
      (hSpPre.symm ▸ by decide : 8 ≤ b.tx.sPre.stackSp.toNat)
      (hSpPre.symm ▸ Nat.le_refl _ : b.tx.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) hVal
  rw [hSpPre] at hSpLoVal hSpHiVal
  have wd := (ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) (nd 0)).writable.mp hDexWrt
  have wm := (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (nd 1)).writable.mp hMktWrt
  rw [u64_add_0] at hDexMag hMktMag
  obtain ⟨oldD, hD, owner, szD, magic, vd⟩ := b.tx.unpack_owned_magic_slot_of_agree
    (s := b.tx.sPre) (nd 0) (by decide) (fun _ _ => rfl) (hDexOwn.trans b.tx.lift_progId) hDexSz hDexMag
  obtain ⟨aM, hM, _, szM, uninit, vm⟩ := b.tx.unpack_owned_magic_slot_of_agree
    (s := b.tx.sPre) (nd 1) (by decide) (fun _ _ => rfl) (hMktOwn.trans b.tx.lift_progId) hMktSz hMktMag
  obtain ⟨hDexU, hDexFrame⟩ := hDexPost vd
  have dFit := acctFit b.tx hD szD
  have readPre : Dex.read b.tx.sPre b.dexData = Dex.readBytes oldD.data :=
    (accountEq b.tx (i := ⟨0, by decide⟩) hD ▸ Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  have updated : Dex.read u b.dexData = { Dex.readBytes oldD.data with
      nextMarketId := (Dex.readBytes oldD.data).nextMarketId + 1 } :=
    hDexU.trans (congrArg (fun d => { d with nextMarketId := d.nextMarketId + 1 }) readPre)
  have inc : ((Dex.readBytes oldD.data).nextMarketId + 1).toNat = (Dex.readBytes oldD.data).nextMarketId.toNat + 1 := by
    change (Dex.read b.tx.sPre b.dexData).nextMarketId.toNat + 1 < 2 ^ 64 at hNoOv
    rw [readPre] at hNoOv
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hNoOv]
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, sInit, hInit, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hMagM, hStM, _, _, hAdlL, _, hKL, _, hInitFrame⟩ :=
    CreateMarketDslSpec.createMarketInit_spec (b.tx.slotPtr 0) (b.tx.slotPtr 1)
      (b.tx.slotPtr 2) (b.tx.slotPtr 3) b.tx.ixSlice b.tx.progIdPtr u sInit vm1
      (Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hSpLoVal) hSpHiVal hInit
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := mktOptCopy vm1 (by decide) (Or.inl rfl) ⟨hInitFrame, by
    simp only [mktFields, hMagM, hStM, hAdlL, hKL]⟩ h1
  obtain ⟨u2, h2, run⟩ := KernelSpecs.do_if_jp_ok run
  have p2 := mktOptCopy vm1 (by decide) (Or.inr (Or.inl rfl)) p1 h2
  obtain ⟨marketFrame, initOk⟩ := mktOptCopy vm1 (by decide) (Or.inr (Or.inr rfl)) p2 run
  have dex := (Dex.read_eq_of_memStackOr vd marketFrame fun _ hx hy => not_inSpan_of_spansDisjoint
    (b.tx.lift_disj_data (by decide : (0 : Fin 4) ≠ 1) (nd 0) (nd 1) dFit (acctFit b.tx hM szM)) hy hx).trans updated
  exact ⟨b, oldD, aM, hD, hM, ⟨owner, szD, magic⟩, szM, uninit, wd, wm,
    hDexFrame.trans_union marketFrame, dex, dex ▸ inc, vm, initOk⟩
/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market. -/
theorem handleCreateMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ old, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read t b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read t b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read t b.dexData) ↔ Conserved d) ∧
        (Market.read t b.mktData).magic = MAGIC_MARKET ∧ (Market.read t b.mktData).status = STATUS_ACTIVE ∧
        (Market.read t b.mktData).adlLong = ADL_ONE ∧ (Market.read t b.mktData).kLong = K_ZERO :=
  let ⟨b, d, _, hd, _, _, _, _, _, _, _, dex, inc, _, initOk⟩ := createMarket_effect bounds run
  ⟨b, d, hd, dex, inc, dex ▸ Iff.rfl, by simpa only [mktFields, Prod.mk.injEq] using initOk⟩
/-- `handleInitDex` rejects any extended mint (`dataLen ≠ 82`) carrying one of the 11
    accounting- or ABI-breaking Token-2022 extensions under both `allowFreeze = 0` and
    `allowFreeze = 1`. -/
theorem handleInitDex_rejects_accounting_extensions
    {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (hBadMint : ∀ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) ≠ Token2022.BASE_MINT_SIZE ∧
      ∃ ty ∈ [Token2022.ExtensionType.TransferFeeConfig, Token2022.ExtensionType.TransferHook,
        Token2022.ExtensionType.Pausable, Token2022.ExtensionType.ScaledUiAmount,
        Token2022.ExtensionType.InterestBearingConfig, Token2022.ExtensionType.NonTransferable,
        Token2022.ExtensionType.ConfidentialTransferMint,
        Token2022.ExtensionType.ConfidentialTransferFeeConfig,
        Token2022.ExtensionType.ConfidentialMintBurn, Token2022.ExtensionType.MintCloseAuthority,
        Token2022.ExtensionType.PermissionedBurn],
      ∃ payload, Token2022Specs.ExtensionAt (b.tx.sPreCpi hCpi) (AccountView.dataPtr (b.tx.slotPtr 2)) ty
        ((b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) - Token2022.TLV_START_OFF)
        Token2022.TLV_START_OFF payload) :
    handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) ≠ .ok () t := by
  intro run
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ := peelInitDex_ok bounds unpackAt run
  obtain ⟨hLong, ty, hTy, payload, hExt⟩ := hBadMint b
  obtain ⟨_, _, ⟨⟩, _⟩ := via run (Token2022Specs.requireCollateralMint_rejects_accounting_extensions hLong hTy hExt)
/-- `handleInitDex` unconditionally rejects any extended mint (`dataLen ≠ 82`) carrying
    `PermanentDelegate` (`ty = 12`) under BOTH `allowFreeze = 0` and `allowFreeze = 1` (`#250`). -/
theorem handleInitDex_rejects_permanentDelegate
    {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (hBadMint : ∀ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) ≠ Token2022.BASE_MINT_SIZE ∧
      ∃ payload, Token2022Specs.ExtensionAt (b.tx.sPreCpi hCpi) (AccountView.dataPtr (b.tx.slotPtr 2))
        Token2022.ExtensionType.PermanentDelegate
        ((b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) - Token2022.TLV_START_OFF)
        Token2022.TLV_START_OFF payload) :
    handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) ≠ .ok () t := by
  intro run
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ := peelInitDex_ok bounds unpackAt run
  obtain ⟨hLong, payload, hExt⟩ := hBadMint b
  obtain ⟨_, _, ⟨⟩, _⟩ := via run (Token2022Specs.requireCollateralMint_rejects_permanentDelegate hLong hExt)
/-- With `allowFreeze = 1`, `requireCollateralMint` accepts a Token-2022 mint carrying one KYC/metadata extension
    (excluding `PermanentDelegate`, which is unconditionally rejected), and every succeeding `handleInitDex` under
    `Token2022NoOwnerEscalation` writes `quoteMint`, `vaultPda` and a 165-byte-bounded vault account. -/
theorem handleInitDex_accepts_kyc_extension
    {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {decimals : UInt8} {ty size : UInt16}
    (hOwner : accOwner (b.tx.sPreCpi hCpi) b.mintPtr = accKey (b.tx.sPreCpi hCpi) b.tokProgPtr)
    (hTok22 : accKey (b.tx.sPreCpi hCpi) b.tokProgPtr = splToken2022ProgId)
    (hLen : (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset) =
      Token2022.TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr b.mintPtr ≤
      AccountView.dataPtr b.mintPtr + (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset))
    (hAcctTy : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + Token2022.ACCOUNT_TYPE_OFF) =
      Token2022.ACCT_TYPE_MINT)
    (hInit : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 45) = 1)
    (hDec : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 44) = decimals)
    (hTy : ty ∈ [Token2022.ExtensionType.DefaultAccountState,
      Token2022.ExtensionType.MetadataPointer, Token2022.ExtensionType.TokenMetadata])
    (hTag : (b.tx.sPreCpi hCpi).readU16 (AccountView.dataPtr b.mintPtr + Token2022.TLV_START_OFF) = ty)
    (hTlvLen : (b.tx.sPreCpi hCpi).readU16
      (AccountView.dataPtr b.mintPtr + (Token2022.TLV_START_OFF + 2)) = size) :
    Token2022.requireCollateralMint b.mintPtr b.tokProgPtr decimals ((1 : UInt8) == 1)
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
      (b.tx.sPreCpi hCpi) = .ok () (b.tx.sPreCpi hCpi) ∧
    (∀ t, CpiPolicyAgave p hCpi → Token2022NoOwnerEscalation p hCpi →
      (∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
        .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
        Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
          .ok v (serializeTx c metas signers ix p)) →
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t →
      ∃ b' : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
        (∃ bump dec' freeze, Dex.read t b'.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := dec', allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey b'.tx.sPre (AccountView.keyPtr b'.mintPtr)
          vaultPda := readPubkey b'.tx.sPre (AccountView.keyPtr b'.vaultPdaPtr) }) ∧
        ∃ s4 : SvmState, s4.readU64 (b'.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165) := by
  refine ⟨Token2022Specs.requireCollateralMint_accepts_kyc_extension
    hOwner hTok22 hLen hNe355 hPtr hAcctTy hInit hDec hTy hTag hTlvLen, fun t pol h22 unpackAt run =>
    let ⟨b', _, _, rec, _, s4, _, _, _, _, _, _, hLen165, _⟩ := initDex_effect bounds pol (Or.inr h22) unpackAt run
    ⟨b', rec, s4, hLen165⟩⟩
/-- The serialized safe test-92 KYC mint: base mint, mint discriminator, `DefaultAccountState(Frozen)` and
    `MetadataPointer` (239 bytes, NO `PermanentDelegate`). -/
def test92KycMint : ByteArray := Token2022InitFixture.mintBytes
/-- Check the complete concrete payload of the safe KYC mint (without `PermanentDelegate`). -/
theorem test92KycMint_layout : test92KycMint.size = 239 ∧ byteArrayRead test92KycMint 45 = 1 ∧
    byteArrayRead test92KycMint 165 = Token2022.ACCT_TYPE_MINT ∧
    byteArrayReadU16 test92KycMint 166 = Token2022.ExtensionType.DefaultAccountState ∧
    byteArrayReadU16 test92KycMint 168 = 1 ∧ byteArrayRead test92KycMint 170 = 2 ∧
    byteArrayReadU16 test92KycMint 171 = Token2022.ExtensionType.MetadataPointer ∧
    byteArrayReadU16 test92KycMint 173 = 64 := by decide +kernel
/-- The 275-byte `PermanentDelegate` fixture mint is REJECTED by `requireCollateralMint` even with `allowKyc = true`. -/
theorem test92PermDelMint_rejected :
    (match Token2022.requireCollateralMint ((Token2022Cpi.fixtureInfo 1).lamportsPtr - 72)
      (256 - 8) 6 true 1 1 1 1 { mem := Token2022Cpi.fixtureMem true } with | .ok _ _ => false | .err _ _ => true) =
    true := by decide +kernel
/-- Memory with slot 1 carrying the safe 239-byte KYC mint (no `PermanentDelegate`). -/
def test92SafeFixtureMem (init : Bool) : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  let base1 := (ACC_MEM_LO + 4096).toNat
  if base1 + 80 ≤ x && x < base1 + 88 then Token2022Cpi.wordByte 239 (x - (base1 + 80))
  else if base1 + 88 ≤ x && x < base1 + 88 + 239 then Token2022InitFixture.safeKycMintByte (x - (base1 + 88))
  else (Token2022Cpi.fixtureMem init) p
/-- The safe two-extension KYC image passes the actual collateral mint guard. -/
theorem test92KycMint_accepted :
    (match Token2022.requireCollateralMint ((Token2022Cpi.fixtureInfo 1 239).lamportsPtr - 72)
      (256 - 8) 6 true 1 1 1 1 { mem := test92SafeFixtureMem true } with | .ok _ _ => true | .err _ _ => false) =
    true := by decide +kernel
/-- Real SolInstruction and SolAccountInfo descriptors for the frozen-default safe KYC fixture. -/
def test92InitMemory : UInt64 → UInt8 := fun p => let x := p.toNat
  if 2048 ≤ x && x < 2088 then Token2022Cpi.wordByte ([256, 512, 2, 768, 33].getD ((x - 2048) / 8) 0) ((x - 2048) % 8)
  else if 1024 ≤ x && x < 1136 then let (n, k, info) := ((x - 1024) / 56, (x - 1024) % 56,
    Token2022Cpi.fixtureInfo ((x - 1024) / 56) 239)
    if k < 40 then Token2022Cpi.wordByte ([info.keyPtr, info.lamportsPtr, info.dataLen, info.dataPtr,
      info.ownerPtr].getD (k / 8) 0) (k % 8) else if k = 49 && n = 0 then 1 else 0
  else (test92SafeFixtureMem true) p
def test92InitState : SvmState := { mem := test92InitMemory, cpiHandler := token2022CpiHandler }
def test92InitInvocation : CpiInvocation := decodeCpiInvocation test92InitState.mem 2048 1024 2 0 0
  test92InitState.callerProgramId test92InitState.txDataAllocated test92InitState.callerSlotPrivileges
  test92InitState.slot test92InitState.epochStartTimestamp test92InitState.epoch test92InitState.leaderScheduleEpoch
  test92InitState.unixTimestamp test92InitState.rent test92InitState.callerSlotOrigDataLens
def test92InitPre : Init22Pre test92InitState.mem test92InitInvocation := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel,
  Token2022Cpi.fixtureInfo 0 239, Token2022Cpi.fixtureInfo 1 239, 2, rfl, by decide +kernel, by decide +kernel,
  by decide +kernel⟩
/-- Construct the successful syscall on the concrete mint, without an assumed callee execution. -/
theorem test92_initializeAccount3_syscall_exists : ∃ t, sysInvokeSignedC 2048 1024 2 0 0 test92InitState = .ok 0 t := by
  apply TypedToken2022Guard.initializeAccount3_token2022_syscall_exists rfl test92InitPre
  rintro propMem ⟨acc, mint, state, infos, _, _, defaultState, rfl, _⟩
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [test92InitPre.infos, List.cons.injEq, and_true] using infos
  cases Option.some.inj (test92InitPre.defaultState.symm.trans defaultState)
  refine ⟨by decide, Or.inr (by decide), by decide, rfl, ?_, ?_, nofun, nofun, ?_, ?_, ?_⟩
  all_goals decide +kernel
private theorem initVaultCpis_default (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {sTop sAlloc sAssign sGen : SvmState} {bump : UInt8} {rent cur : UInt64}
    (hRent : 2_039_280 ≤ rent.toNat)
    (hCur : cur = b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset))
    (hTokId : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey b.tx.sPre (b.tx.slotPtr 4) = splToken2022ProgId)
    (hSysId : accKey b.tx.sPre (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) b.tx.sPre = .ok () sTop)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump sTop = .ok () sAlloc)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump sAlloc = .ok () sAssign)
    (hInit3 : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) sAssign = .ok () sGen) :
    accOwner sGen (b.tx.slotPtr 3) = splTokenProgId ∧
    sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
    2_039_280 ≤ (sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat ∧
    splMint sGen (b.tx.slotPtr 3) = b.tx.key 2 ∧
    splOwner sGen (b.tx.slotPtr 3) = b.tx.key 3 ∧
    (b.tx.key 2 ≠ nativeMintPubkey → splBalance sGen (b.tx.slotPtr 3) = 0) ∧
    splState sGen (b.tx.slotPtr 3) = 1 ∧
    sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) = 0 ∧
    sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 := by
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave p
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have i0 := b.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b.tx.slot_info (nd ⟨1, by decide⟩)
  have i2 := b.tx.slot_info (nd ⟨2, by decide⟩)
  have i3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i2 i3 i4 i5
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have k0 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have keyOf {i : Fin 6} {v} (h : accKey b.tx.sPre (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans h
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  obtain ⟨W1, hH1, hLow, hHigh, hLamTop⟩ : MemStackOr b.tx.sPre sTop W ∧
      sTop.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      2_039_280 ≤ (sTop.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat := by
    split at topup
    · rename_i hLt
      have hK13 : accKey b.tx.sPre (b.tx.slotPtr 1) ≠ accKey b.tx.sPre (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, hOv, _, hToEq, mem, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by svm_frame_arith) hSysId i1.1
        (by svm_frame_arith) i3.1 (by svm_frame_arith) (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3))
        hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      refine ⟨mem.weaken fun _ => Or.imp_right fun hx => by
          unfold inSpan at hx ⊢
          svm_frame_arith, h, hTop ▸ by decide, hTop ▸ by decide, ?_⟩
      rw [hToEq, ← hCur]
      rw [← hCur] at hOv
      have hLtN : cur.toNat < rent.toNat := UInt64.lt_iff_toNat_lt.mp hLt
      rw [u64_add_toNat_noWrap hOv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hLtN))]
      omega
    · rename_i hNotLt
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      refine ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, ?_⟩
      rw [← hCur]
      have hGe : rent.toNat ≤ cur.toNat := Nat.le_of_not_lt fun hLt => hNotLt (UInt64.lt_iff_toNat_lt.mpr hLt)
      omega
  have sysKey : b.tx.key 5 = systemProgId := keyOf hSysId
  have hVault :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (slot_spanValid (head i) (nd i)) (Avoids.or
      (Avoids.span (slots_disjoint (head i) (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
      (Avoids.span (slots_disjoint (head i) hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have h72 : (b.tx.slotPtr 3 + 72).toNat = (b.tx.slotPtr 3).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hHigh i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have hH3Def : sAssign.cpiHandler = defaultCpiHandler := h3.trans (h2.trans hH1)
  have hTokSpl : b.tx.key 4 = splTokenProgId := by
    have hk4 : accKey sAssign (b.tx.slotPtr 4) = b.tx.key 4 := keyAt W3 ⟨4, by decide⟩ (by decide)
    rcases hTokId with h1 | h22
    · exact keyOf (i := ⟨4, by decide⟩) h1
    · exact absurd (hk4.trans (keyOf (i := ⟨4, by decide⟩) h22))
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, hOwn, hLen165, _, hMint, hSplOwn, hBal, hSt, hDel, _, initFr⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl
      i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have hBal0 : b.tx.key 2 ≠ nativeMintPubkey → splBalance sGen (b.tx.slotPtr 3) = 0 := by
    intro hNeNat
    have hNotNat : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2)) = false := by
      cases hB : isNativeMintKey sAssign.mem (AccountView.keyPtr (b.tx.slotPtr 2))
      · rfl
      · have hEq : accKey sAssign (b.tx.slotPtr 2) = nativeMintPubkey :=
          (isNativeMintKey_iff_readPubkey sAssign _).mp hB
        exact absurd ((keyAt W3 2 (by decide)).symm.trans hEq) hNeNat
    rw [hBal, hNotNat]
    rfl
  have hClose0 : sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 :=
    tokenInitializeAccount3_closeAuthOpt_zero hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl
      i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have hKey3Sub := slot_subspan (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, pad])
  have vaultKey3 : readPubkey sAssign (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6))) = b.tx.key 3 :=
    (W3.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK h => h.elim
      (fun hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm
        (slots_disjoint hKey3Sub (fits 1) (by decide) (nd 3) (nd 1))) hK hit)
      fun hv => by
        change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
        simp only [inSpan, k3, own3, UInt64.reduceToNat] at hK hv
        omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  have hLamSpan : SpanValid (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 :=
    FrameAuto.slot_spanValid (fits 3) (nd 3)
  have hLamAlloc : sAlloc.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sTop.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    allocFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpanNat (b.tx.slotPtr 3 + 80) 8 x ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 x at hin
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, h80, data3, UInt64.reduceToNat] at hx hin
      omega
  have hLamAssign : sAssign.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAlloc.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    assignFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, own3, UInt64.reduceToNat] at hx hin
      omega
  have hLamGen : sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAssign.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    initFr.readU64_disjoint hLamSpan fun x hx hin => by
      change inSpan (b.tx.slotPtr 3 + 72) 8 x at hx
      simp only [inSpan, inSpanNat, h72, data3, UInt64.reduceToNat] at hx hin
      omega
  exact ⟨hOwn, hLen165, (hLamGen.trans (hLamAssign.trans hLamAlloc)) ▸ hLamTop,
    hMint.trans (keyAt W3 2 (by decide)), hSplOwn.trans vaultKey3, hBal0, hSt, hDel, hClose0⟩
/-- Genesis initialization effect under `defaultCpiHandler`: exports both the genesis `Dex` record
    and the initialized classic-SPL vault state (`owner = splTokenProgId`, `dataLen = 165`,
    `lamports ≥ 2_039_280`, `splMint = mintKey`, `splOwner = vaultPdaKey`,
    `mintKey ≠ nativeMintPubkey → splBalance = 0`, `splState = 1`,
    `splDelegateOpt = 0`, `splCloseAuthOpt = 0`), plus full write footprint. -/
theorem initDex_genesis_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, ∃ old,
      c.accts b.dexKey = some old ∧ old.owner = p ∧ old.data.size = Dex.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
      (b.tx.acct 3).data.size = 0 ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := b.mintKey, vaultPda := b.vaultPdaKey }) ∧
      accOwner t (b.tx.slotPtr 3) = splTokenProgId ∧
      t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
      2_039_280 ≤ (t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat ∧
      splMint t (b.tx.slotPtr 3) = b.mintKey ∧
      splOwner t (b.tx.slotPtr 3) = b.vaultPdaKey ∧
      (b.mintKey ≠ nativeMintPubkey → splBalance t (b.tx.slotPtr 3) = 0) ∧
      splState t (b.tx.slotPtr 3) = 1 ∧
      t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) = 0 ∧
      t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) = 0 ∧
      MemStackOr b.tx.sPre t (fun x => ((b.tx.acct 1).data.size = 0 ∧
        inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∨
        inSpan b.dexData Dex.size x) ∧
      AccMemUnchanged b.tx.sPre t (b.tx.slotPtr 0) 88 := by
  obtain ⟨b, old, hOld, hOldOwn, size, magic, hv, dexWrt, _, writable, hTokId, hSysId, rentMin, run⟩ :=
    peelInitDex_ok bounds (fun {_} h => h) run
  have nd := b.allNonDup
  obtain ⟨⟨⟩, sf, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨beforeLamports, _, ⟨lamEq, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, _, mem, header, mint, vault⟩ := initVaultCpis b (defaultCpiHandler_satisfies_cpiPolicyAgave p)
    (Or.inl rfl) hTokId hSysId topup hAlloc hAssign hInit3
  obtain ⟨hVOwn, hVLen, hVLam, hVMint, hVSplOwn, hVBal0, hVSt, hVDel, hVClose⟩ :=
    initVaultCpis_default b (UInt64.le_iff_toNat_le.mp rentMin) lamEq hTokId hSysId topup hAlloc hAssign hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := InitDexDslSpec.initDexWrite_spec _ _ _ _ _ _ _ _ _ _ hv run
  dsimp only [Lifecycle.InitDexAccs.Bundle.mintPtr, Lifecycle.InitDexAccs.Bundle.vaultPdaPtr] at readback
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 2)) = _ at mint
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr 3)) = _ at vault
  rw [show Dex.zero = zeroDex by decide, mint, vault] at readback
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDexSp := slot_data_span (b := b.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVSp := slot_subspan (b := b.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
    (by simp [slotSize, ABI.accOwnerOffset, pad])
  have hVDisj := slots_disjoint hVSp hDexSp (by decide) (nd 3) (nd 0)
  have hVUnch : AccMemUnchanged sGen t (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    tail.accMemUnchanged (slot_spanValid hVSp (nd 3)) (Avoids.span hVDisj)
  have hVInfo := b.tx.slot_info (nd ⟨3, by decide⟩)
  dsimp only at hVInfo
  have own3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have d3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n108 : (108 : UInt64).toNat = 108 := rfl
  have n129 : (129 : UInt64).toNat = 129 := rfl
  have n213 : (213 : UInt64).toNat = 213 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have hSub (p : Ptr) (w : UInt64) (hLo : (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat ≤ p.toNat)
      (hHi : p.toNat + w.toNat ≤ (AccountView.ownerPtr (b.tx.slotPtr 3)).toNat + 213) :
      memEqRange t.mem sGen.mem p w := fun x hx => by
    unfold inSpan at hx
    exact (hVUnch x (by
      unfold inSpan
      omega)).symm
  have hOwnEq : accOwner t (b.tx.slotPtr 3) = accOwner sGen (b.tx.slotPtr 3) :=
    readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hLenEq : t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sGen.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) := by
    have h80 : (b.tx.slotPtr 3 + ABI.accDataLenOffset).toNat = (b.tx.slotPtr 3).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hLamEq : t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sGen.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) := by
    have h72 : (b.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 3).toNat + 72 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hMintEq : splMint t (b.tx.slotPtr 3) = splMint sGen (b.tx.slotPtr 3) := by
    unfold splMint SPL_TOKEN_MINT_OFF
    rw [u64_add_0]
    exact readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hSplOwnEq : splOwner t (b.tx.slotPtr 3) = splOwner sGen (b.tx.slotPtr 3) := by
    unfold splOwner SPL_TOKEN_OWNER_OFF
    have h32 : (AccountView.dataPtr (b.tx.slotPtr 3) + 32).toNat = (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 32 :=
      u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) (hSub _ 32 (by omega) (by omega))
  have hBalEq : splBalance t (b.tx.slotPtr 3) = splBalance sGen (b.tx.slotPtr 3) := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF
    have n64 : (64 : UInt64).toNat = 64 := rfl
    have h64 : (AccountView.dataPtr (b.tx.slotPtr 3) + 64).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hStEq : splState t (b.tx.slotPtr 3) = splState sGen (b.tx.slotPtr 3) := by
    unfold splState SPL_TOKEN_STATE_OFF
    have h108 : (AccountView.dataPtr (b.tx.slotPtr 3) + 108).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 108 := u64_add_toNat_noWrap (by omega)
    exact (hVUnch (AccountView.dataPtr (b.tx.slotPtr 3) + 108) (by
      unfold inSpan
      omega)).symm
  have hDelEq : t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) =
      sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 72) := by
    have h72d : (AccountView.dataPtr (b.tx.slotPtr 3) + 72).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 72 := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) (hSub _ 4 (by omega) (by omega))
  have hCloseEq : t.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) =
      sGen.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 129) := by
    have h129 : (AccountView.dataPtr (b.tx.slotPtr 3) + 129).toNat =
        (AccountView.dataPtr (b.tx.slotPtr 3)).toNat + 129 := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) (hSub _ 4 (by omega) (by omega))
  have hHdr0 : AccMemUnchanged b.tx.sPre t (b.tx.slotPtr 0) 88 := by
    have h0Info := b.tx.slot_info (nd ⟨0, by decide⟩)
    dsimp only at h0Info
    have d0 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
    have n88 : (88 : UInt64).toNat = 88 := rfl
    have hHdrTail : AccMemUnchanged sGen t (b.tx.slotPtr 0) 88 :=
      tail.accMemUnchanged (slot_spanValid (slot_base_span (i := 0) (b := b.tx) (w := 88)
        (by simp [slotSize, pad])) (nd 0)) fun x hx hd => by
        change inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size x at hd
        unfold inSpan at hx hd
        omega
    exact fun x hx => (header x hx).trans (hHdrTail x hx)
  exact ⟨b, old, hOld, hOldOwn, size, magic, dexWrt,
    (ConstructiveChainAuto.slotFacts b.tx (k := 3) (by decide) (nd 3)).writable.mp writable, vsz,
    ⟨_, _, _, readback⟩, hOwnEq.trans hVOwn, hLenEq.trans hVLen, hLamEq ▸ hVLam,
    hMintEq.trans hVMint, hSplOwnEq.trans hVSplOwn, fun hNe => hBalEq.trans (hVBal0 hNe),
    hStEq.trans hVSt, hDelEq.trans hVDel, hCloseEq.trans hVClose, mem.trans_union tail, hHdr0⟩
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
