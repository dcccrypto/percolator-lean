import Percolator.Verify.LedgerTraceNonNative
import Percolator.Verify.LedgerTraceInitDexAccounting

/-!
# Native accounting for Op 12 (`Liquidate`), Op 23 (`TradeWithMatcher`), and Token-2022 vault ops

Discharges `NativeAccounting c (commitTx c ms sg post)` for the remaining Core op classes
(`percolator-lean#229`) with **zero** post-commit owner or native-accounting premises and **zero**
chain-wide `NonNativeSplLedger` premise on Token-2022 paths:
* `liquidate_accounting`: Op 12 (`Liquidate`) under any `CpiPolicyAgave` and
  `Token2022NoOwnerEscalation` covering ALL modes and token programs (mode 0, mode 1 zero-fee,
  mode 1 classic SPL via `ReserveKept.readback`, and mode 1 Token-2022 via `ForeignLamLe` +
  `keep_of_mem_lam` with zero `NonNativeSplLedger` premise).
* `tradeWithMatcher_accounting`: Op 23 (`TradeWithMatcher`) under any `CpiPolicyAgave` whenever
  EITHER pre-state `matcherCtx` (slot 5) has at least one nonzero byte (`CpiPolicyAgave` model rule)
  OR `MatcherCtxZeroAtExit` holds (deriving `a'.owner = mc.owner ≠ splTokenProgId` from the
  post-CPI `MAGIC_MRET` check).
* `postGen_tok22_accounting` & `token2022_vaultOps_accounting`: unified unconditional Token-2022
  vault op discharge across all 7 `TokenOp`s under `CpiPolicyAgave` and `Token2022NoOwnerEscalation`
  via `PostGen.tok22OwnerEq` and `PostGen.tok22KeepLam` (zero `NonNativeSplLedger` premise).
* `ledgerTrace_handler_extended`: appends any of the 21 Core `LiveOp`s onto `LedgerTrace` with
  zero post-state `NativeAccounting` or post-commit owner premise.
-/

set_option autoImplicit false

namespace Percolator.Verify.LedgerTraceOpAccounting

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts
open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey slotKey_eq TokenOp DirectOp)
open Percolator.Verify.PromiseCoreWaveHandlersLiq (liq_body liq_takeover core_wave_handlers)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee (xfer_frame clean_region)
open Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
  (twm_mid tail_rel fullB offered MatcherCtxZeroAtExit matcherCtxZeroAtExit_default)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.LedgerTraceInitDexAccounting

/-! ## 1. Op 12 (`Liquidate`) native accounting (all modes, classic SPL and Token-2022) -/

/-- **Op 12 (`Liquidate`) native accounting** under any `CpiPolicyAgave` and
    `Token2022NoOwnerEscalation`, covering mode 0, mode 1 zero-fee takeover, mode 1 classic-SPL
    fee transfer, and mode 1 Token-2022 fee transfer (zero `NonNativeSplLedger` premise). -/
theorem liquidate_accounting (w : TypedWorld) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hScope : w.StepScope .liquidate c ms)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () sPost) :
    NativeAccounting c (commitTx c ms sg sPost) := by
  obtain ⟨b, nd, En, out⟩ := liq_body hB hInv hScope.funds.existing run
  obtain ⟨d, hd, isD⟩ := En.dex
  obtain ⟨m, hm, isM⟩ := En.mkt
  obtain ⟨p, hp, isP⟩ := En.pfl
  have E := En.dmp
  have dirty {i x : UInt64} (hi : i.toNat < 8) (hx : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) i) x ∨ inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    let ⟨j, hj, _, hm⟩ := E.dirty hi hx
    ⟨⟨j.val, by omega⟩, hj, nd _, hm⟩
  have still {t : SvmState} (fr : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2])) (x : UInt64)
      (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ b.inDirtySlots [0, 1, 2, 5, 3] x) : t.mem x = b.sPre.mem x :=
    PromiseCoreWaveHandlersLiqFee.slots_of_data fr x hx
      fun ⟨j, hj, a, e⟩ => hn ⟨j, List.mem_append_left [5, 3] hj, a, e⟩
  have sel (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 7]) : j.val < 7 ∨ j = 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact (Nat.lt_or_ge j.val 7).imp_right fun h => Fin.ext (by omega)
  have wr9 {b9 : TxSlotBundle c ms sg ix w.progId 9} (h7 : metaIsWritable ms (b9.key 7) = true)
      (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : metaIsWritable ms (b9.key j) = true :=
    hj.elim (fun h => En.writable ⟨j.val, by omega⟩ h) (· ▸ h7)
  have coreNotNative {n : Nat} {bn : TxSlotBundle c ms sg ix w.progId n} {i : Fin n} {a : ChainAcct}
      (ndi : bn.nonDup i = true) (wri : metaIsWritable ms (bn.key i) = true)
      (hPre : c.accts (bn.key i) = some a) (hSzNe : a.data.size ≠ 165)
      (hFr : MemStackOr bn.sPre sPost (bn.inDirtyDataSlots [0, 1, 2]) ∨
        MemStackOr bn.sPre sPost (bn.inDirtyDataSlots [0, 1, 2, 7])) :
      ∀ z, (commitTx c ms sg sPost).accts (bn.key i) = some z → ¬ NativeAccount z := by
    have hHdr : AccMemUnchanged bn.sPre sPost (bn.slotPtr i.val) 88 :=
      hFr.elim (fun f => bn.hdr_unchanged_of_inDirtyDataSlots f ndi)
        (fun f => bn.hdr_unchanged_of_inDirtyDataSlots f ndi)
    have rb := (TxCommitFrame.readback_of_header ⟨ndi, wri⟩ (hScope.funds.existing.slot wri hPre) hHdr).1
    have hSz : ((commitTx c ms sg sPost).acctOrEmpty (bn.key i)).data.size = a.data.size :=
      rb.data_size_eq.trans (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hPre))
    exact NativeAccount.exclude rb.lookup (hSz ▸ hSzNe)
  rcases out with ⟨i, sM, D, M, H, L, R⟩ | ⟨i, fee, dec, bump, sF, sC, D, M, H, L, R⟩
  · rcases R.tail with ⟨_, sK, M', H', L', cK, _, _, _, _, hFree⟩ | ⟨_, _, _, _, _, _, _, tk⟩
    · obtain ⟨fw, -, -, -, -⟩ := PromiseCoreWaveHandlersTrade.free_tail E.frame R.leg hFree
      have hFr : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) :=
        (cK.w.weaken fun _ hx => dirty R.leg (.inl hx)).trans_same (fw.weaken fun _ hx => dirty R.leg (.inr hx))
      let Dk : Pubkey → Prop := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 2
      refine (hScope.funds.existing.dataCreditFrame (D := Dk) hFr fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h0 | h1 | h2
        · exact Or.inl (congrArg b.key (Fin.ext h0))
        · exact Or.inr (Or.inl (congrArg b.key (Fin.ext h1)))
        · exact Or.inr (Or.inr (congrArg b.key (Fin.ext h2)))).accounting ?_
      rintro k (rfl | rfl | rfl)
      · exact coreNotNative (nd 0) (En.writable 0 (by decide)) hd (isD.2.1 ▸ by decide) (Or.inl hFr)
      · exact coreNotNative (nd 1) (En.writable 1 (by decide)) hm (isM.2.1 ▸ by decide) (Or.inl hFr)
      · exact coreNotNative (nd 2) (En.writable 2 (by decide)) hp (isP.2.1 ▸ by decide) (Or.inl hFr)
    · have pre : MemStackOr b.sPre sM (b.inDirtyDataSlots [0, 1, 2]) :=
        R.ctx.w.weaken fun _ hx => dirty R.leg (.inl hx)
      obtain ⟨b9, l, T⟩ := liq_takeover hB b nd En R.leg (still pre) (R.ctx.rl ▸ R.active)
        (R.room.mono (by decide)) tk
      have hFr : MemStackOr b9.sPre sPost (b9.inDirtyDataSlots [0, 1, 2, 7]) :=
        (pre.weaken fun x ⟨j, hj, _, hit⟩ =>
          ⟨Fin.castLE (by decide : 7 ≤ 9) j, List.mem_append_left [7] hj, T.nd _ (Or.inl j.isLt), hit⟩).trans_same
          T.frame
      let Dk : Pubkey → Prop := fun k => k = b9.key 0 ∨ k = b9.key 1 ∨ k = b9.key 2 ∨ k = b9.key 7
      refine (hScope.funds.existing.dataCreditFrame (D := Dk) hFr fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h0 | h1 | h2 | h7
        · exact Or.inl (congrArg b9.key (Fin.ext h0))
        · exact Or.inr (Or.inl (congrArg b9.key (Fin.ext h1)))
        · exact Or.inr (Or.inr (Or.inl (congrArg b9.key (Fin.ext h2))))
        · exact Or.inr (Or.inr (Or.inr (congrArg b9.key (Fin.ext h7))))).accounting ?_
      rintro k (rfl | rfl | rfl | rfl)
      · exact coreNotNative (T.nd 0 (Or.inl (by decide))) (wr9 T.writable 0 (Or.inl (by decide))) hd
          (isD.2.1 ▸ by decide) (Or.inr hFr)
      · exact coreNotNative (T.nd 1 (Or.inl (by decide))) (wr9 T.writable 1 (Or.inl (by decide))) hm
          (isM.2.1 ▸ by decide) (Or.inr hFr)
      · exact coreNotNative (T.nd 2 (Or.inl (by decide))) (wr9 T.writable 2 (Or.inl (by decide))) hp
          (isP.2.1 ▸ by decide) (Or.inr hFr)
      · exact coreNotNative (T.nd 7 (Or.inr rfl)) (wr9 T.writable 7 (Or.inr rfl)) T.acct
          (T.isPfl.2.1 ▸ by decide) (Or.inr hFr)
  · have hi := R.leg
    have pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]) := R.ctx.w.weaken fun _ hx => dirty hi (.inl hx)
    have signer : VaultSigner hCpi w.progId b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF :=
      ⟨hPol, R.rt.1, R.rt.2.1.trans (serializeTx_resets_runtime c ms sg ix w.progId).2.2.2.2, R.rt.2.2.1,
        R.rt.2.2.2, R.room.mono (by decide)⟩
    obtain ⟨hFr, spC⟩ := xfer_frame b (Nat.le_refl 7) (fun j _ => nd j) En.tokProg pre signer R.xfer
    have roomC : StackRoom sC 608 := by
      have ⟨_, _⟩ := R.room
      have h448 : (448 : UInt64).toNat = 448 := rfl
      have le : (448 : UInt64).toNat ≤ sF.stackSp.toNat := by omega
      have e : sC.stackSp.toNat = sF.stackSp.toNat - 448 := by rw [spC, u64_sub_toNat le, h448]
      exact ⟨by omega, by omega⟩
    have agr (j : Fin 7) (clean : j.val ∉ [5, 3]) {sz : UInt64} {a : ChainAcct}
        (ha : c.accts (b.key j) = some a) (es : a.data.size = sz.toNat) : AccMemUnchanged sF sC (b.dataPtr j.val) sz :=
      PromiseCoreWaveHandlersLiqFee.clean_of_slots hFr
        (FrameAuto.slot_data_span (nd j) (Nat.le_add_right_of_le (acctFit b ha es))) (nd j) clean
    have lC : Leg.read sC (legPtrAt (b.dataPtr 2) i) = Leg.read sF (legPtrAt (b.dataPtr 2) i) :=
      Leg.read_eq_of_mem_agree (E.frame.leg hi).vl fun x hx => agr 2 (by decide) hp isP.2.1 x
        (Specs.legLayout.elemSpan_sub_totalSpan E.frame.vp hi ((legLayout_ptr _ _).symm ▸ hx))
    have actC : (Leg.read sC (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := lC ▸ R.ctx.rl ▸ R.active
    have mC : Market.read sC (b.dataPtr 1) = Market.read sF (b.dataPtr 1) :=
      Market.read_eq_of_mem_agree E.frame.vm (agr 1 (by decide) hm isM.2.1)
    have hStC : (Market.read sC (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read sC (b.dataPtr 1)).status = STATUS_WINDDOWN :=
      mC ▸ R.ctx.rm ▸ (R.dm.bufRel (R.preActive ▸ by decide)).mono.elim
        (Or.imp (·.trans R.preActive) (·.2)) fun ⟨_, hr⟩ => absurd hr R.live
    rcases R.tail (roomC.mono (by decide)) actC hStC with ⟨hNo, -⟩ | ⟨_, _, _, _, _, _, _, tk⟩
    · exact absurd R.isMode1 (by
        rw [hNo]
        decide)
    · obtain ⟨b9, l, T⟩ := liq_takeover hB b nd En hi (fun x hx hn => (hFr x hx fun ⟨j, hj, a, e⟩ =>
        hn ⟨j, List.mem_append_right [0, 1, 2] hj, a, e⟩).trans (still pre x hx hn)) actC roomC tk
      have upData {x : Ptr} (hx : b.inDirtyDataSlots [0, 1, 2] x) : b9.inDirtyDataSlots [0, 1, 2] x :=
        let ⟨j, hj, _, hit⟩ := hx
        ⟨Fin.castLE (by decide : 7 ≤ 9) j, hj, T.nd _ (Or.inl j.isLt), hit⟩
      have tokClean (j : Fin 7) (hj : j = 5 ∨ j = 3) : j.val ∉ [0, 1, 2, 7] := by
        have : j.val = 5 ∨ j.val = 3 := hj.imp (congrArg Fin.val) (congrArg Fin.val)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hAccFr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ b9.inDirtySlots [0, 1, 2, 7, 5, 3] x → sPost.mem x = b9.sPre.mem x := by
        intro x hLo hNot
        have hNotStack : ¬ x.toNat < STACK_MEM_HI.toNat :=
          Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hLo)
        have h1 : sF.mem x = b9.sPre.mem x :=
          pre x (not_or.mpr ⟨hNotStack, fun hx => by
            obtain ⟨k, hk, nk, hf⟩ := b9.inDirtyDataSlots_sub_inDirtySlots (upData hx)
            exact hNot ⟨k, List.mem_append_left [7, 5, 3] hk, nk, hf⟩⟩)
        have h2 : sC.mem x = sF.mem x :=
          hFr x hLo fun ⟨j, hj, _, hf⟩ =>
            hNot ⟨Fin.castLE (by decide : 7 ≤ 9) j, List.mem_append_right [0, 1, 2, 7] hj,
              T.nd _ (Or.inl j.isLt), hf⟩
        have h3 : sPost.mem x = sC.mem x :=
          T.frame x (not_or.mpr ⟨hNotStack, fun hx => by
            obtain ⟨k, hk, nk, hf⟩ := b9.inDirtyDataSlots_sub_inDirtySlots hx
            exact hNot ⟨k, List.mem_append_left [5, 3] hk, nk, hf⟩⟩)
        exact h3.trans (h2.trans h1)
      have hCoreHdr (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 7]) :
          AccMemUnchanged b9.sPre sPost (b9.slotPtr j.val) 88 := by
        have nj : b9.nonDup j = true := T.nd j (sel j hj)
        have jNe53 : j.val ∉ [5, 3] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
          omega
        have hA : AccMemUnchanged b9.sPre sF (b9.slotPtr j.val) 88 :=
          b9.hdr_unchanged_of_inDirtyDataSlots (pre.weaken fun _ => upData) nj
        have hB' : AccMemUnchanged sF sC (b9.slotPtr j.val) 88 := by
          intro x hx
          refine (hFr x (Nat.le_trans (b9.slot_info nj).1 hx.1) fun ⟨k, hk, _, hf⟩ => ?_).symm
          have hNe : j ≠ Fin.castLE (by decide : 7 ≤ 9) k := by
            intro eq
            have hv : j.val = k.val := congrArg Fin.val eq
            exact jNe53 (hv ▸ hk)
          have hDisj := TxCommitFrame.slotDisjoint (b := b9) hNe nj (T.nd _ (Or.inl k.isLt))
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          unfold inSpan at hx
          unfold inSlotFull inSpanNat at hf
          change (b9.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b9.slotPtr j.val).toNat + 88 at hx
          change (b9.slotPtr (Fin.castLE (by decide : 7 ≤ 9) k).val).toNat ≤ x.toNat ∧
            x.toNat < (b9.slotPtr (Fin.castLE (by decide : 7 ≤ 9) k).val).toNat +
              (88 + (b9.acct (Fin.castLE (by decide : 7 ≤ 9) k)).data.size +
                ABI.maxPermittedDataIncrease.toNat) at hf
          rcases hDisj with hL | hR
          · omega
          · omega
        have hC : AccMemUnchanged sC sPost (b9.slotPtr j.val) 88 := by
          intro x hx
          exact (T.frame x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
            (Nat.le_trans (b9.slot_info nj).1 hx.1)),
            AccountHeaderTactic.bundle_hdr_not_inDirtyDataSlots b9 nj x hx⟩)).symm
        exact fun x hx => (hA x hx).trans ((hB' x hx).trans (hC x hx))
      have hNotCore (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 7]) {a : ChainAcct}
          (hPre : c.accts (b9.key j) = some a) (hSzNe : a.data.size ≠ 165) :
          ∀ z, (commitTx c ms sg sPost).accts (b9.key j) = some z → ¬ NativeAccount z := by
        have nj := T.nd j (sel j hj)
        have wj := wr9 T.writable j ((sel j hj).imp_left fun _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          omega)
        have rb := (TxCommitFrame.readback_of_header ⟨nj, wj⟩ (hScope.funds.existing.slot wj hPre)
          (hCoreHdr j hj)).1
        have hSz : ((commitTx c ms sg sPost).acctOrEmpty (b9.key j)).data.size = a.data.size :=
          rb.data_size_eq.trans (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hPre))
        exact NativeAccount.exclude rb.lookup (hSz ▸ hSzNe)
      have hOther : ∀ k z, (commitTx c ms sg sPost).accts k = some z → NativeAccount z →
          k ≠ b.key 5 → k ≠ b.key 3 → c.accts k = some z := by
        intro k z hz native hs ht
        have hNotDirty : ∀ j : Fin 9, j.val ∈ [0, 1, 2, 7, 5, 3] → k ≠ b9.key j := by
          intro j hj eq
          subst eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with e0 | e1 | e2 | e7 | e5 | e3
          · exact hNotCore 0 (by decide) hd (isD.2.1 ▸ by decide) z ((Fin.ext e0 : j = 0) ▸ hz) native
          · exact hNotCore 1 (by decide) hm (isM.2.1 ▸ by decide) z ((Fin.ext e1 : j = 1) ▸ hz) native
          · exact hNotCore 2 (by decide) hp (isP.2.1 ▸ by decide) z ((Fin.ext e2 : j = 2) ▸ hz) native
          · exact hNotCore 7 (by decide) T.acct (T.isPfl.2.1 ▸ by decide) z ((Fin.ext e7 : j = 7) ▸ hz) native
          · exact hs (congrArg b9.key (Fin.ext e5 : j = 5))
          · exact ht (congrArg b9.key (Fin.ext e3 : j = 3))
        let D9 : Pubkey → Prop := fun p => ∃ j : Fin 9, j.val ∈ [0, 1, 2, 7, 5, 3] ∧ p = b9.key j
        have hNotD9 : ¬ D9 k := fun ⟨j, hj, he⟩ => hNotDirty j hj he
        have hAvoid9 := SlotsAvoid.of_dirtySlots (b := b9) (dirty := D9) (slots := [0, 1, 2, 7, 5, 3])
          (fun i hi => ⟨i, hi, rfl⟩)
        cases old : c.accts k with
        | none =>
          have hEmpty := commitTx_preserves_universal_acct_pred
            (fun p a => c.accts p = none → ¬ D9 p → a.owner = Pubkey.zero ∧ a.data.size = 0)
            (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩) c ms sg ix w.progId defaultCpiHandler sPost
            (b9.inDirtySlots [0, 1, 2, 7, 5, 3]) hB
            (fun _ _ h e => nomatch h.symm.trans e) hAccFr
            (fun _ j hj hk ndj _ ⟨x, hx, hw⟩ _ hND => (hAvoid9 j hj ndj (hk ▸ hND) x (hk ▸ hx) hw).elim)
            k z hz old hNotD9
          exact absurd (hEmpty.2.symm.trans native.2.1) (by decide)
        | some a =>
          have hSame := commitTx_untouched_of_not_in_dirtySlots_full c ms sg ix w.progId sPost
            [0, 1, 2, 7, 5, 3] hB
            (fun x hlo h => hAccFr x hlo fun ⟨i, hi, hn, hx⟩ =>
              h _ (Nat.lt_of_lt_of_le i.isLt b9.hLen) (b9.hNonDup i hn) hi hx)
            (fun j hj _ hk hm => hNotDirty ⟨j, by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              omega⟩ hm hk.symm)
            (fun no => nomatch old.symm.trans no) (hScope.funds.existing k)
          obtain rfl := Option.some.inj (hz.symm.trans (hSame.trans old))
          rfl
      rcases En.tokProg with hTok1 | hTok22
      · obtain ⟨eff, _⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5)
          (dirty := [0, 1, 2]) (by decide) hTok1 pre (by decide) (by decide) signer R.xfer
        have same (j : Fin 7) (hj : j = 5 ∨ j = 3) : AccMemUnchanged sPost sC (b.slotPtr j.val) 253 := fun x hx =>
          (PromiseCoreWaveHandlersLiqFee.clean_of_slots (PromiseCoreWaveHandlersLiqFee.slots_of_data T.frame)
            (SlotFrameAuto.slotPrefix (i := Fin.castLE (by decide : 7 ≤ 9) j)
              (T.nd _ (Or.inl j.isLt)) (by decide)) (T.nd _ (Or.inl j.isLt)) (tokClean j hj) x hx).symm
        obtain ⟨srcLive, dstLive⟩ := eff.funding hScope.funds
        obtain ⟨s', hsc, _, _, _, _, _, _, _, hsa, _, ns, ls⟩ :=
          tok_commit b (nd 5) eff.srcSize eff.srcWritable srcLive eff.spl.srcLen
            (eff.spl.srcOwner.trans eff.srcOwner.symm) (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
            (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead))
            eff.spl.srcState (same 5 (.inl rfl))
        obtain ⟨d2, hdc, _, _, _, _, _, _, _, hda, _, nt, lt⟩ :=
          tok_commit b (nd 3) eff.dstSize eff.dstWritable dstLive eff.spl.dstLen
            (eff.spl.dstOwner.trans eff.dstOwner.symm) (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
            (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead))
            eff.spl.dstState (same 3 (.inr rfl))
        apply NativeAccounting.of_transfers
        intro k z hz native
        obtain ⟨srcFlow, dstFlow⟩ := eff.spl.reserves eff.distinct
        by_cases hs : k = b.key 5
        · subst hs
          obtain rfl := Option.some.inj (hz.symm.trans hsc)
          exact ⟨_, token_slot_present eff.srcSize, srcFlow.readback eff.srcOwner eff.srcSize
            (congrArg VaultTokenFields.nativeOpt eff.srcRead) (congrArg VaultTokenFields.amount eff.srcRead)
            eff.srcLam ns hsa ls native⟩
        · by_cases ht : k = b.key 3
          · subst ht
            obtain rfl := Option.some.inj (hz.symm.trans hdc)
            exact ⟨_, token_slot_present eff.dstSize, dstFlow.readback eff.dstOwner eff.dstSize
              (congrArg VaultTokenFields.nativeOpt eff.dstRead) (congrArg VaultTokenFields.amount eff.dstRead)
              eff.dstLam nt hda lt native⟩
          · exact ⟨z, hOther k z hz native hs ht, native, rfl⟩
      · obtain ⟨pol, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := signer
        have hdrF (j : Fin 7) := b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))
        have info0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧
            (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
          ⟨(b.slot_info (nd 0)).1, (b.slot_info (nd 0)).2.1⟩
        have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
        obtain ⟨_, _, _, _, hKeep, foreign, hGuard, _⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := 5)
          (dst := 3) (mint := 4) (auth := 5) (dirty := [0, 1, 2]) pol w.hProgNe2022 pre hCpiS hCalS hPrivS hLensS
          hSpLo hSpHi (by omega) (by omega) ((hdrF 6).1.trans hTok22) R.xfer
        have tok22Slot (j : Fin 7) (hj : j = 5 ∨ j = 3) (z : ChainAcct)
            (hz : (commitTx c ms sg sPost).accts (b.key j) = some z) (native : NativeAccount z) :
            ∃ a, c.accts (b.key j) = some a ∧ NativeAccount a ∧
              z.splAmount.toNat + a.lamports.toNat ≤ a.splAmount.toNat + z.lamports.toNat := by
          have ndj9 : b9.nonDup (Fin.castLE (by decide : 7 ≤ 9) j) = true := T.nd _ (Or.inl j.isLt)
          by_cases hOwn22 : (b.acct j).owner = splToken2022ProgId
          · have hOwnEq : z.owner = splToken2022ProgId := by
              rcases hw : metaIsWritable ms (b.key j) with _ | _
              · rw [commitTx_readOnly_eq c ms sg sPost hw] at hz
                exact (acctOrEmpty_eq_of_lookup hz).symm ▸ hOwn22
              · have hInfo : ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧
                    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
                      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
                  ⟨(b.slot_info (nd j)).1, (b.slot_info (nd j)).2.1⟩
                have ho := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
                have ho9 : (AccountView.ownerPtr (b9.slotPtr (Fin.castLE (by decide : 7 ≤ 9) j).val)).toNat + 32 ≤
                    2 ^ 64 := by
                  change (AccountView.ownerPtr (b.slotPtr j.val)).toNat + 32 ≤ 2 ^ 64
                  omega
                rw [(commitTx_writable_at_slot_some c ms sg sPost hw
                  (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j (nd j)) hz).2, readChainAcctFromSlot_owner]
                exact (readPubkey_eq_of_memEqRange ho9 fun x hx =>
                  clean_region ndj9 T.frame (tokClean j hj) x (Or.inl hx)).trans
                    (hGuard h22 j hj ((hdrF j).2.1.trans hOwn22))
            exact absurd (native.1.symm.trans hOwnEq) (by decide)
          · have hMemEq : ∀ x, inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
                inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x →
                sPost.mem x = b.sPre.mem x := fun x hx =>
              (clean_region ndj9 T.frame (tokClean j hj) x hx).trans
                ((hKeep j ((hdrF j).2.1 ▸ hOwn22) x hx).trans
                  (clean_region (nd j) pre (hj.elim (· ▸ by decide) (· ▸ by decide)) x hx))
            have hNone := (keep_of_mem (nd j)
              (foreign.live hScope.funds.existing j hOwn22 T.frame ndj9) hMemEq).2
            have hSome := keep_of_mem_lam (nd j) hScope.funds.existing
              (foreign.le j hOwn22 T.frame ndj9) hMemEq
            cases hPre : c.accts (b.key j) with
            | none => exact absurd ((hNone hPre z hz).2.symm.trans native.2.1) (by decide)
            | some a =>
              obtain ⟨z', hz', hOwn, hData, hLam⟩ := hSome a hPre
              cases Option.some.inj (hz'.symm.trans hz)
              have hAmt : z.splAmount = a.splAmount := by
                unfold ChainAcct.splAmount
                rw [hData]
              exact ⟨a, rfl, ⟨hOwn ▸ native.1, hData ▸ native.2.1, by
                unfold NativeAccount ChainAcct.splIsNative at native
                unfold ChainAcct.splIsNative
                rw [← hData]
                exact native.2.2⟩, hAmt ▸ Nat.add_le_add_left hLam a.splAmount.toNat⟩
        intro k z hz native
        by_cases hs : k = b.key 5
        · subst hs
          exact Or.inl (tok22Slot 5 (.inl rfl) z hz native)
        · by_cases ht : k = b.key 3
          · subst ht
            exact Or.inl (tok22Slot 3 (.inr rfl) z hz native)
          · exact Or.inl ⟨z, hOther k z hz native hs ht, native, Nat.le_refl _⟩

/-! ## 2. Op 23 (`TradeWithMatcher`) native accounting -/

private theorem mem_ne_zero_of_readU32_eq_mret {s : SvmState} {p : Ptr}
    (h : s.readU32 p = MAGIC_MRET) : s.mem p ≠ 0 := by
  intro hz
  have hBit : (s.readU32 p).toBitVec.getLsbD 0 = MAGIC_MRET.toBitVec.getLsbD 0 :=
    congrArg (fun v : UInt32 => v.toBitVec.getLsbD 0) h
  unfold SvmState.readU32 at hBit
  rw [hz] at hBit
  simp [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, MAGIC_MRET] at hBit

/-- **Op 23 (`TradeWithMatcher`) native accounting** under any `CpiPolicyAgave` whenever EITHER
    (a) pre-state `matcherCtx` (slot 5) has a nonzero data byte, OR (b) `MatcherCtxZeroAtExit`
    holds (post-CPI `MAGIC_MRET` `0x5445524d` gives `a'.owner = mc.owner ≠ splTokenProgId`). Model
    note: (a) rests on pinned `CpiPolicyAgave` (`ChainExt.lean:684`, `memAllZero` on CPI-entry
    memory). Real Agave checks zeroed data at `assign` time, so (a) is a model-level guarantee, not
    an unconditional real-Agave runtime rule. Other touched sizes `≠ 165`. -/
theorem tradeWithMatcher_accounting (w : TypedWorld) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (hCtxKeep :
      (∃ j, j < (c.acctOrEmpty (slotKey ms 5)).data.size ∧
        byteArrayRead (c.acctOrEmpty (slotKey ms 5)).data j ≠ 0) ∨
      MatcherCtxZeroAtExit w.progId hCpi)
    (funded : ExistingFunded c ms)
    (run : Percolator.Core.Impl.tradeWithMatcherEntry ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () post) :
    NativeAccounting c (commitTx c ms sg post) := by
  obtain ⟨k, mktArr, ctxBuf, sP, sC, M⟩ := twm_mid w hB hInv hPol run
  obtain ⟨seq, pidPtr, ixPtr, after, trail, tail⟩ := M.run
  obtain ⟨g0, g1, g2, g3, _⟩ := M.geo
  have l6 := M.l6
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  let b : TxSlotBundle c ms sg ix w.progId ms.length := fullB hB w.progId
  have qf (m : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) :
      PromiseCoreWaveHandlersTradeCore.QF (PromiseCoreWaveHandlersTradeMatcher.quad (b.dataPtr 0)
        (b.dataPtr 1) (b.dataPtr 3) m) := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨_, o, -⟩ := M.mkt j hj
    have q := PromiseCoreWaveHandlersTradeMatcher.Owned.quad M.dex M.tk M.lp o
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 3 by decide))
      (Fin.ne_of_val_ne (show 0 ≠ 6 + j.toNat by omega))
      (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 1 by omega))
      (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 3 by omega))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 3 by decide))
    exact q
  have sep (m m' : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat))
      (hm' : ∃ j : UInt64, j < k ∧ m' = b.dataPtr (6 + j.toNat)) (ne : m ≠ m') :
      spansDisjoint m Market.size m' Market.size := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨j', hj', rfl⟩ := hm'
    obtain ⟨_, o, -⟩ := M.mkt j hj
    obtain ⟨_, o', -⟩ := M.mkt j' hj'
    have d := o.disj o' fun e => ne (by rw [show 6 + j.toNat = 6 + j'.toNat from congrArg Fin.val e])
    exact d
  obtain ⟨_, _, fr, magic⟩ := tail_rel qf sep g0 g1 g2 g3 M.hk (fun j hj => by
    obtain ⟨_, -, cell⟩ := M.mkt j hj
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hStkLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hMul : (j * 8).toNat = j.toNat * 8 := by
      rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    have ja : (mktArr + j * 8).toNat = mktArr.toNat + j.toNat * 8 := by
      rw [UInt64.toNat_add, hMul, Nat.mod_eq_of_lt (by omega)]
    exact ⟨j, hj, by
      rw [readU64_eq_of_memEqRange (s1 := sC) (s2 := sP) (by omega) fun _ hx =>
        M.stk _ (Nat.le_trans (by omega) hx.1) (Nat.lt_of_lt_of_le hx.2 (by omega)), cell]
      rfl⟩) tail
  have loop {x : Ptr} (lw : PromiseCoreWaveHandlersTradeMatcher.LoopW (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) (fun m => ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) x) :
      ∃ (i : Fin ms.length) (sz : UInt64) (mg : UInt32),
        PromiseCoreWaveHandlersTradeMatcher.Owned b i sz mg ∧ i.val ∈ offered k ∧ i.val ≠ 5 ∧
        inSpan (b.dataPtr i.val) sz x := by
    obtain ⟨m, ⟨j, hj, rfl⟩, cw⟩ := lw
    obtain ⟨_, o, -⟩ := M.mkt j hj
    have jk := UInt64.lt_iff_toNat_lt.mp hj
    rcases PromiseCoreWaveHandlersTradeMatcher.callW_spans (qf _ ⟨j, hj, rfl⟩) cw with h | h | h | h
    · exact ⟨_, _, _, o, by simp [offered, jk], show 6 + j.toNat ≠ 5 by omega, h⟩
    · exact ⟨_, _, _, M.dex, by simp [offered], show (0 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.tk, by simp [offered], show (1 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.lp, by simp [offered], show (3 : Nat) ≠ 5 by decide, h⟩
  have mem : MemStackOr b.sPre post fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x :=
    fun x hx =>
      have hi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun lt => hx (.inl lt)
      (fr x hi fun lw => let ⟨i, _, _, o, hi', _, h⟩ := loop lw
        hx (.inr (.inr ⟨i, hi', o.nd, o.is.2.1.symm ▸ ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
          (Nat.le_add_right _ _) _)⟩⟩))).trans ((M.acc x fun h => hx (h.imp_right .inl)).trans (M.agP x hi))
  have hData (i : Fin ms.length) (hi : i.val ∈ offered k) : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨
      i = ⟨3, by omega⟩ ∨ ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat := by
    simp only [offered, List.mem_cons, List.mem_map, List.mem_range] at hi
    rcases hi with h | h | h | ⟨n, hn, h⟩
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · have := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hn (Nat.le_trans k8 (by decide)))
      exact .inr (.inr (.inr ⟨UInt64.ofNat n, UInt64.lt_iff_toNat_lt.mpr (by omega), by omega⟩))
  obtain ⟨mc, hMc, notPid⟩ := M.mc
  have rb {i : Fin ms.length} {sz : UInt64} {mg : UInt32}
      (x : PromiseCoreWaveHandlersTradeMatcher.Owned b i sz mg) :
      TxCommitFrame.SlotReadback b post i := by
    have hNe5 : i ≠ ⟨5, by omega⟩ := fun e => notPid
      ((congrArg ChainAcct.owner (Option.some.inj (hMc.symm.trans (e ▸ x.old)))).trans x.is.1)
    have hHdr : AccMemUnchanged b.sPre post (b.slotPtr i.val) 88 := by
      intro p hp
      refine (mem p (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (Nat.le_trans (b.slot_info x.nd).1 hp.1)), not_or.mpr ⟨?_,
          AccountHeaderTactic.bundle_hdr_not_inDirtyDataSlots b x.nd p hp⟩⟩)).symm
      rintro ⟨j, hj, ndj, hf⟩
      have hJ5 : j = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hj)
      have hDisj := TxCommitFrame.slotDisjoint (b := b) (hJ5 ▸ hNe5) x.nd ndj
      have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold inSpan at hp
      unfold inSlotFull inSpanNat at hf
      simp only [UInt64.reduceToNat] at hp
      rcases hDisj with hL | hR
      · omega
      · omega
    exact (TxCommitFrame.readback_of_header ⟨x.nd, x.wr⟩ (funded.slot x.wr x.old) hHdr).1
  let Dk : Pubkey → Prop := fun p => p = b.key ⟨5, by omega⟩ ∨ p = b.key ⟨0, by omega⟩ ∨
    p = b.key ⟨1, by omega⟩ ∨ p = b.key ⟨3, by omega⟩ ∨
    ∃ (j : UInt64) (h : 6 + j.toNat < ms.length), j < k ∧ p = b.key ⟨6 + j.toNat, h⟩
  refine (funded.mixedCreditFrame (D := Dk) mem
    (fun i hi => Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (fun i hi => by
      rcases hData i hi with rfl | rfl | rfl | ⟨j, hj, he⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, he ▸ i.isLt, hj, congrArg b.key (Fin.ext he)⟩))))).accounting ?_
  have notNatOwned {i : Fin ms.length} {sz : UInt64} {mg : UInt32}
      (x : PromiseCoreWaveHandlersTradeMatcher.Owned b i sz mg) (hNe : sz.toNat ≠ 165) :
      ∀ z, (commitTx c ms sg post).accts (b.key i) = some z → ¬ NativeAccount z := by
    have hSz : ((commitTx c ms sg post).acctOrEmpty (b.key i)).data.size = sz.toNat :=
      (rb x).data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup x.old)).trans x.is.2.1)
    exact NativeAccount.exclude (rb x).lookup (hSz ▸ hNe)
  rintro p (rfl | rfl | rfl | rfl | ⟨j, hLt, hj, rfl⟩)
  · intro z hz hNat
    have hKey5 : slotKey ms 5 = b.key ⟨5, by omega⟩ := slotKey_eq b (i := ⟨5, by omega⟩)
    have hOwnEqC := M.ctxOwnerEq (hCtxKeep.elim
      (fun ⟨j, hj, hNz⟩ => Or.inl ⟨j, hKey5 ▸ hj, hKey5 ▸ hNz⟩)
      (fun hZeroExit => Or.inr ⟨hZeroExit, 0, Nat.lt_of_lt_of_le (by decide) M.sz5,
        mem_ne_zero_of_readU32_eq_mret magic⟩))
    have hSlot5 := b.slot_info (i := ⟨5, by omega⟩) M.nd5
    dsimp only at hSlot5
    have hOwn40 : (AccountView.ownerPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hOwnPost : z.owner = mc.owner := by
      rw [(commitTx_writable_at_slot_some c ms sg post M.wr5 (by omega) rfl
        (b.hNonDup ⟨5, by omega⟩ M.nd5) hz).2, readChainAcctFromSlot_owner]
      have hReadEq : readPubkey post (AccountView.ownerPtr (b.slotPtr 5)) =
          readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 5)) := by
        refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
        have hxHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans
          (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (Nat.le_trans hSlot5.1 (by
            have := hx.1
            omega))
        have hFrX : post.mem x = sC.mem x := fr x hxHi fun lw => by
          obtain ⟨i, sz, _, o, _, hNe5, hIn⟩ := loop lw
          have hDisj := TxCommitFrame.slotDisjoint (b := b) (Fin.ne_of_val_ne hNe5) o.nd M.nd5
          unfold TxCommitFrame.SlotDisjoint at hDisj
          have hEq5 : b.slotPtr (⟨5, by omega⟩ : Fin ms.length).val = b.slotPtr 5 := rfl
          rw [hEq5] at hDisj
          have hSi := b.slot_info o.nd
          have hDat88 : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hSzEq : sz.toNat = (b.acct i).data.size := o.is.2.1.symm
          have hx1 := hx.1
          have hx2 := hx.2
          have hi1 := hIn.1
          have hi2 := hIn.2
          rcases hDisj with hL | hR
          · omega
          · omega
        exact hFrX.trans (hOwnEqC x hx).symm
      change readPubkey post (AccountView.ownerPtr (b.slotPtr 5)) = mc.owner
      rw [hReadEq, hSlot5.2.2.2.2.1]
      exact congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup hMc)
    exact M.ctxOwnerNeSpl mc hMc (hOwnPost.symm.trans hNat.1)
  · exact notNatOwned M.dex (by decide)
  · exact notNatOwned M.tk (by decide)
  · exact notNatOwned M.lp (by decide)
  · obtain ⟨_, o, -⟩ := M.mkt j hj
    exact notNatOwned o (by decide)

/-! ## 3. Token-2022 vault ops native accounting (all 7 `TokenOp`s, zero `NonNativeSplLedger`) -/

/-- Unified unconditional `NativeAccounting` discharge for any Token-2022 vault op (`PostGen` with
    `b.key 6 = splToken2022ProgId`) under `Token2022NoOwnerEscalation`: derives
    `a'.owner = splToken2022ProgId ≠ splTokenProgId` via `PostGen.tok22OwnerEq` on Token-2022
    accounts and preserves owner, data, and non-decreasing lamports via `PostGen.tok22KeepLam` on
    all non-Token-2022 accounts (including any native wSOL account on the chain) with **zero**
    post-commit owner assumption and **zero** chain-wide `NonNativeSplLedger` premise. -/
theorem postGen_tok22_accounting {α : Type} {codec : TypedStructCodec α}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {b : Slots c ms sg ix pid}
    {stSz : UInt64} {stMagic : UInt32} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {au : α → α}
    (funded : ExistingFunded c ms)
    (hTok22 : b.key 6 = splToken2022ProgId) (h22 : Token2022NoOwnerEscalation pid hCpi)
    (hStSz : stSz.toNat ≠ 165)
    (pre : PreGen codec b stSz stMagic) (pg : PostGen codec b src dst mint amount du au hCpi post) :
    NativeAccounting c (commitTx c ms sg post) := by
  intro k z hz hNat
  by_cases h0 : k = b.key 0
  · subst h0
    obtain ⟨d', hd', _, hSz, _⟩ := pg.dexCommit
    cases Option.some.inj (hd'.symm.trans hz)
    exact absurd ((hSz.trans pre.dexSize).symm.trans hNat.2.1) (by decide)
  · by_cases h1 : k = b.key 1
    · subst h1
      obtain ⟨s', hs', _, hSz, _⟩ := pg.stateCommit
      cases Option.some.inj (hs'.symm.trans hz)
      exact absurd ((hSz.trans pre.stSize).symm.trans hNat.2.1) hStSz
    · by_cases hs : k = b.key src
      · subst hs
        by_cases hOwn22 : (b.acct src).owner = splToken2022ProgId
        · exact absurd (hNat.1.symm.trans (pg.tok22OwnerEq hTok22 h22 src (Or.inl rfl) hOwn22 z hz))
            (by decide)
        · have hNone := (pg.tok22Keep hTok22 src (Or.inl rfl) hOwn22).2
          have hSome := pg.tok22KeepLam hTok22 src (Or.inl rfl) hOwn22
          cases hPre : c.accts (b.key src) with
          | none => exact absurd ((hNone hPre z hz).2.symm.trans hNat.2.1) (by decide)
          | some a =>
            obtain ⟨z', hz', hOwn, hData, hLam⟩ := hSome a hPre
            cases Option.some.inj (hz'.symm.trans hz)
            have hAmt : z.splAmount = a.splAmount := by
              unfold ChainAcct.splAmount
              rw [hData]
            exact Or.inl ⟨a, rfl, ⟨hOwn ▸ hNat.1, hData ▸ hNat.2.1, by
              unfold NativeAccount ChainAcct.splIsNative at hNat
              unfold ChainAcct.splIsNative
              rw [← hData]
              exact hNat.2.2⟩, hAmt ▸ Nat.add_le_add_left hLam a.splAmount.toNat⟩
      · by_cases ht : k = b.key dst
        · subst ht
          by_cases hOwn22 : (b.acct dst).owner = splToken2022ProgId
          · exact absurd (hNat.1.symm.trans (pg.tok22OwnerEq hTok22 h22 dst (Or.inr rfl) hOwn22 z hz))
              (by decide)
          · have hNone := (pg.tok22Keep hTok22 dst (Or.inr rfl) hOwn22).2
            have hSome := pg.tok22KeepLam hTok22 dst (Or.inr rfl) hOwn22
            cases hPre : c.accts (b.key dst) with
            | none => exact absurd ((hNone hPre z hz).2.symm.trans hNat.2.1) (by decide)
            | some a =>
              obtain ⟨z', hz', hOwn, hData, hLam⟩ := hSome a hPre
              cases Option.some.inj (hz'.symm.trans hz)
              have hAmt : z.splAmount = a.splAmount := by
                unfold ChainAcct.splAmount
                rw [hData]
              exact Or.inl ⟨a, rfl, ⟨hOwn ▸ hNat.1, hData ▸ hNat.2.1, by
                unfold NativeAccount ChainAcct.splIsNative at hNat
                unfold ChainAcct.splIsNative
                rw [← hData]
                exact hNat.2.2⟩, hAmt ▸ Nat.add_le_add_left hLam a.splAmount.toNat⟩
        · have hOth := other_slots b funded pg.frameSlots h0 h1 hs ht
          cases hPre : c.accts k with
          | none => exact absurd ((hOth.2 hPre z hz).2.symm.trans hNat.2.1) (by decide)
          | some a =>
            cases Option.some.inj ((hOth.1 a hPre).symm.trans hz)
            exact Or.inl ⟨z, rfl, hNat, Nat.le_refl _⟩

/-- All 7 Token-2022 `TokenOp` vault handlers unconditionally discharge `NativeAccounting` under
    `CpiPolicyAgave` and `Token2022NoOwnerEscalation w.progId hCpi` with **zero** post-commit
    owner assumption and **zero** chain-wide `NonNativeSplLedger` premise (preserving
    non-interference on a classic-SPL tracked DEX). -/
theorem token2022_vaultOps_accounting (w : TypedWorld) {o : LiveOp}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hTok : TokenOp o) (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (funds : TransferFunds c ms)
    (hTok22 : slotKey ms 6 = splToken2022ProgId)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () post) :
    NativeAccounting c (commitTx c ms sg post) := by
  unfold TokenOp at hTok
  cases o
  all_goals first
    | exact absurd hTok (by decide)
    | skip
  case depositCollateral =>
    obtain ⟨b, -, -, -, -, Pre, ⟨Post, _⟩, -⟩ :=
      handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case withdrawCollateral =>
    obtain ⟨b, -, -, -, -, -, Pre, ⟨Post, _⟩, -⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 funds .empty hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case depositInsurance =>
    obtain ⟨b, -, -, -, -, -, Pre, Post, -⟩ :=
      handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case withdrawInsurance =>
    obtain ⟨b, -, -, -, -, -, -, -, -, Pre, Post⟩ :=
      handleWithdrawInsurance_gen hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case claimReward =>
    obtain ⟨b, -, -, -, -, -, -, -, -, Pre, ⟨Post, _⟩⟩ :=
      handleClaimReward_complete hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case depositBuffer =>
    obtain ⟨b, -, -, -, -, -, Pre, Post, -⟩ :=
      handleDepositBuffer_gen_noWrap hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post
  case withdrawBuffer =>
    obtain ⟨b, -, -, -, -, -, -, -, -, Pre, Post⟩ :=
      handleWithdrawBuffer_gen hB hPol w.hProgNe2022 funds hRun
    exact postGen_tok22_accounting funds.existing
      ((slotKey_eq b (i := 6)).symm.trans hTok22) h22 (by decide) Pre Post

/-- Every passing `TokenOp` vault handler validates that slot 6 is either classic SPL Token v1 or
    Token-2022 (`PostGen.tokProg`). -/
theorem tokenOp_slot6_valid (w : TypedWorld) {o : LiveOp}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hTok : TokenOp o) (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (funds : TransferFunds c ms)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () post) :
    slotKey ms 6 = splTokenProgId ∨ slotKey ms 6 = splToken2022ProgId := by
  unfold TokenOp at hTok
  cases o
  all_goals first
    | exact absurd hTok (by decide)
    | skip
  case depositCollateral =>
    obtain ⟨b, -, -, -, -, _, ⟨Post, _⟩, -⟩ :=
      handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case withdrawCollateral =>
    obtain ⟨b, -, -, -, -, -, _, ⟨Post, _⟩, -⟩ :=
      handleWithdrawCollateral_complete hB hPol w.hProgNe2022 funds .empty hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case depositInsurance =>
    obtain ⟨b, -, -, -, -, -, _, Post, -⟩ :=
      handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case withdrawInsurance =>
    obtain ⟨b, -, -, -, -, -, -, -, -, _, Post⟩ :=
      handleWithdrawInsurance_gen hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case claimReward =>
    obtain ⟨b, -, -, -, -, -, -, -, -, _, ⟨Post, _⟩⟩ :=
      handleClaimReward_complete hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case depositBuffer =>
    obtain ⟨b, -, -, -, -, -, _, Post, -⟩ :=
      handleDepositBuffer_gen_noWrap hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg
  case withdrawBuffer =>
    obtain ⟨b, -, -, -, -, -, -, -, -, _, Post⟩ :=
      handleWithdrawBuffer_gen hB hPol w.hProgNe2022 funds hRun
    exact (slotKey_eq b (i := 6)) ▸ Post.tokProg

/-- Unified single-step `NativeAccounting` discharge across ALL 21 live Core opcodes. -/
theorem coreLiveOp_nativeAccounting (w : TypedWorld) {o : LiveOp}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hInv : w.Inv c) (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSg : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hScope : w.StepScope o c ms)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () post)
    (hInit : o = .initDex → hCpi = defaultCpiHandler ∧
      (slotKey ms 2 ≠ nativeMintPubkey ∨
        (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64)))
    (hTwm : o = .tradeWithMatcher →
      (∃ j, j < (c.acctOrEmpty (slotKey ms 5)).data.size ∧
        byteArrayRead (c.acctOrEmpty (slotKey ms 5)).data j ≠ 0) ∨
      MatcherCtxZeroAtExit w.progId hCpi) :
    NativeAccounting c (commitTx c ms sg post) := by
  by_cases hDir : DirectOp o
  · exact (Percolator.Verify.PromiseCoreWaveHandlersLiq.nonVault_handlerBoth w o hDir.1).accounting
      hDir c ms sg ix hCpi post hB hInv hPol h22 hSg hRun hScope
  · by_cases hTok : TokenOp o
    · rcases tokenOp_slot6_valid w hTok hB hPol hScope.funds hRun with hV1 | hV22
      · exact PromiseCoreWaveHandlersVault.vaultOps_accounting w o hTok c ms sg ix hCpi post
          hB hInv hPol h22 hSg hRun hScope hV1
      · exact token2022_vaultOps_accounting w hTok hB hPol h22 hScope.funds hV22 hRun
    · cases o
      case initDex =>
        obtain ⟨rfl, hMR⟩ := hInit rfl
        exact initDex_accounting_default hB hScope.funds.existing hRun hMR
      case liquidate =>
        exact liquidate_accounting w hB hInv hPol h22 hScope hRun
      case tradeWithMatcher =>
        exact tradeWithMatcher_accounting w hB hInv hPol (hTwm rfl) hScope.funds.existing hRun
      all_goals
        first
        | exact absurd (by
            unfold DirectOp
            decide) hDir
        | exact absurd (by
            unfold TokenOp
            decide) hTok

/-! ## 4. Unified 21-opcode classic-SPL / direct / liquidation / InitDex / matcher / Token-2022 builder -/

/-- Append any of the 21 Core `LiveOp`s onto `LedgerTrace` with **zero** post-state
    `NativeAccounting` premise, **zero** post-commit owner premise, **zero** chain-wide
    `NonNativeSplLedger` premise, and **zero** pre-state nonzero-byte requirement on Op 23
    `matcherCtx`:
    * 11 `DirectOp`s: unconditional (`nonVault_handlerBoth`).
    * 7 classic-SPL `TokenOp`s (`slotKey ms 6 = splTokenProgId`): unconditional (`vaultOps_accounting`).
    * 7 Token-2022 `TokenOp`s (`slotKey ms 6 = splToken2022ProgId`): unconditional under
      `guard : Token2022NoOwnerEscalation` (`token2022_vaultOps_accounting`).
    * Op 0 (`InitDex`) under `defaultCpiHandler`: non-native mint (`slotKey ms 2 ≠ nativeMintPubkey`)
      or positive rent-exempt minimum (`initDex_accounting_default`).
    * Op 12 (`Liquidate`): unconditional across all modes and both classic SPL and Token-2022
      (`liquidate_accounting`).
    * Op 23 (`TradeWithMatcher`): disjunction matching `invokeMatcher_owner_kept` — EITHER pre-state
      `matcherCtx` (slot 5) has a nonzero byte (`CpiPolicyAgave` model rule) OR `MatcherCtxZeroAtExit`
      holds (`tradeWithMatcher_accounting`). -/
theorem ledgerTrace_handler_extended {w : TypedWorld} {log start c ms sg ix h post} {o : LiveOp}
    (tr : LedgerTrace w start log c) (initial : LedgerFunds start) (inv : w.Inv start)
    (bounds : AgaveTxBounds c ms sg ix) (policy : CpiPolicyAgave w.progId h)
    (guard : Token2022NoOwnerEscalation w.progId h)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId h) = .ok () post)
    (seed : w.VaultSeedScope o ms)
    (hOp :
      DirectOp o ∨
      (TokenOp o ∧ (slotKey ms 6 = splTokenProgId ∨ slotKey ms 6 = splToken2022ProgId)) ∨
      (o = .initDex ∧ h = defaultCpiHandler ∧
        (slotKey ms 2 ≠ nativeMintPubkey ∨
          (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64))) ∨
      o = .liquidate ∨
      (o = .tradeWithMatcher ∧
        ((∃ j, j < (c.acctOrEmpty (slotKey ms 5)).data.size ∧
            byteArrayRead (c.acctOrEmpty (slotKey ms 5)).data j ≠ 0) ∨
          MatcherCtxZeroAtExit w.progId h))) :
    LedgerTrace w start (log ++ [⟨.live o, c, commitTx c ms sg post⟩]) (commitTx c ms sg post) := by
  obtain ⟨funded, prefixTrace⟩ := tr.typed initial
  have current := (typedChainTrace_preserves_globalInv (core_wave_handlers w) prefixTrace inv).1
  have scope : w.StepScope o c ms := ⟨funded.transfer ms, seed⟩
  rcases hOp with direct | ⟨vault, tok | tok22⟩ | ⟨rfl, rfl, hMintOrRent⟩ | rfl | ⟨rfl, hCtxKeep⟩
  · exact tr.handler initial inv (Or.inl direct) bounds policy guard signed run seed
  · exact tr.handler initial inv (Or.inr ⟨vault, tok⟩) bounds policy guard signed run seed
  · exact LedgerTrace.core o tr bounds policy guard signed run seed
      (token2022_vaultOps_accounting w vault bounds policy guard (funded.transfer ms) tok22 run)
  · exact LedgerTrace.core .initDex tr bounds policy guard signed run seed
      (initDex_accounting_default bounds (funded.transfer ms).existing run hMintOrRent)
  · exact LedgerTrace.core .liquidate tr bounds policy guard signed run seed
      (liquidate_accounting w bounds current policy guard scope run)
  · exact LedgerTrace.core .tradeWithMatcher tr bounds policy guard signed run seed
      (tradeWithMatcher_accounting w bounds current policy hCtxKeep (funded.transfer ms).existing run)

end Percolator.Verify.LedgerTraceOpAccounting

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.LedgerTraceOpAccounting."
