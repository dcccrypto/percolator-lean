import Percolator.Core.Proofs.TradeAndLiqHelpers
import Percolator.Core.Proofs.TradeOpenGuards
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore

/-!
# Percolator.Core.Proofs.TradeOps

Kernel-pure universal proofs and concrete non-vacuity witnesses for:
- Op 10 (`IxOp.refreshLeg`, `TradeAndLiqOps.handleRefreshLeg`),
- Op 11 (`IxOp.trade`, `TradeAndLiqOps.handleTrade`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx DexOp DexTrace DexStep bucketSum legLayout legLayout_ptr
   findLegLoop_spec Wall FirstRes inFieldSpans_inSpan)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedRefreshDslBridge (handleRefreshLegDsl_ok_imp_old)
open Percolator.Verify.TypedTradeDslBridge (handleTradeDsl_ok_imp_old)
open Percolator.Verify.AbstractSimpleSpecs (slotDirty)
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Core.Proofs.TradeOpenGuards
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot mulDiv64CeilSat_foot TradeW SolventW
   prep_mkt ctx_cells cell_toNat wspan_range)
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreCranksFwd (crankMetas op10_refreshLeg_constructive wLive wLive_wire wLive_fit)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk witPolicy)

local elab "ta_priv% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.Proofs.LegacyTrade
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

/-! ### 2. Op 10 (`RefreshLeg`): Backward Safety, Margin Sync, Frame & Rejection -/

private theorem refreshLeg_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hH : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost) :
    ∃ (b : TxSlotBundle c ms sg ix pid 3) (d m p : ChainAcct),
      (∀ i, b.nonDup i = true) ∧
      (∀ i, metaIsWritable ms (b.key i) = true) ∧
      SpanValid (b.dataPtr 2) PflOff.size ∧
      c.accts (b.key 0) = some d ∧ d.data.size = Dex.size.toNat ∧
      c.accts (b.key 1) = some m ∧ m.data.size = Market.size.toNat ∧
      c.accts (b.key 2) = some p ∧ p.data.size = PflOff.size.toNat ∧
      (Market.readBytes m.data).dex = b.key 0 ∧
      (PortfolioHeader.readBytes p.data).dex = b.key 0 ∧
      ((Market.readBytes m.data).status = STATUS_ACTIVE ∨
        (Market.readBytes m.data).status = STATUS_WINDDOWN) ∧
      (2 ≤ ix.size → byteArrayRead ix 1 = 0 ∨ byteArrayRead ix 1 = 2) ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      DM (fun k => k = .pnl ∨ k = .loser) true true
        (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
        (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) ∧
      ((PortfolioHeader.read sPost (b.dataPtr 2)).magic,
        (PortfolioHeader.read sPost (b.dataPtr 2)).dex) =
        ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic,
          (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex) ∧
      (PflExact (PortfolioHeader.read b.sPre (b.dataPtr 2))
          (fun j => Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) →
        PflExact (PortfolioHeader.read sPost (b.dataPtr 2))
          (fun j => Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)))) ∧
      (2 ≤ ix.size → byteArrayRead ix 1 = 2 →
        MemStackOr b.sPre sPost (b.inDirtyDataSlots [2]) ∧
        ∃ j, j < MAX_LEGS.toNat ∧
          (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).bankruptMark = 1 ∧
          (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).lastRefreshSlot = c.slot) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid defaultCpiHandler hB
  unfold handleRefreshLeg at hH
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at hH
  obtain ⟨⟨_, _, _, _, _⟩, s1, hParse, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, m0, m1, m2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle c ms sg ix pid 3 := mkStrictBundle hB (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | k, hk⟩
    all_goals first | assumption | omega
  have nd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  have still0 : MemStackOr b.sPre (b.sPreCpi defaultCpiHandler) fun _ => False :=
    fun x _ => congrFun (b.sPreCpi_mem defaultCpiHandler) x
  svm_symexec hH using [ta_priv% checkDexMarketPortfolio]
  have hOwnP : readPubkey (b.sPreCpi defaultCpiHandler) b.progIdPtr = pid :=
    (b.sPreCpi_readPubkey defaultCpiHandler _).trans b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi defaultCpiHandler) (b.slotPtr i.val) =
        readPubkey (b.sPreCpi defaultCpiHandler) b.progIdPtr)
      (hLn : (b.sPreCpi defaultCpiHandler).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi defaultCpiHandler).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi defaultCpiHandler) (nd i) h4 (fun _ _ => rfl)
      (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 howned_4 howned_1_2 howned_2_2
  have wr : ∀ i : Fin 3, metaIsWritable ms (b.key i) = true := fun i =>
    (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      rcases i with ⟨_ | _ | _ | k, hk⟩
      all_goals first | exact hrequireWritable | exact hrequireWritable_1 | exact hrequireWritable_2 | omega)
  have dj (i j : Fin 3) (ne : i ≠ j) {x y : ChainAcct} {sx sy : UInt64}
      (fx : c.accts (b.key i) = some x) (fy : c.accts (b.key j) = some y)
      (ex : x.data.size = sx.toNat) (ey : y.data.size = sy.toNat) :=
    b.lift_disj_data ne (nd i) (nd j) (slotFit b fx ex) (slotFit b fy ey)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨vd, vm, vp, dj 0 1 (by decide) hd hm sd sm, dj 0 2 (by decide) hd hp sd sp,
      dj 1 2 (by decide) hm hp sm sp⟩
  have hMktPre : Market.read (b.sPreCpi defaultCpiHandler) (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm still0 fun _ _ h => h
  have hPflPre : PortfolioHeader.read (b.sPreCpi defaultCpiHandler) (b.dataPtr 2) =
      PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    PortfolioHeader.read_eq_of_memStackOr (legLayout.hdrSpan_valid pf.vp) still0 fun _ _ h => h
  have hMktR : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hm ▸ Market.readBytes_eq_read_pre b (nd 1) (slotFit b hm sm)
  have hPflR : PortfolioHeader.readBytes p.data = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hp ▸ PortfolioHeader.readBytes_eq_read_pre b (nd 2) (slotFitPfl b hp sp)
  have hKey0Pre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
    b.lift_read_keyPtr (i := 0) (nd 0)
  have hKey0 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
    (b.sPreCpi_readPubkey defaultCpiHandler (AccountView.keyPtr (b.slotPtr 0))).trans hKey0Pre
  have hMktDex : (Market.readBytes m.data).dex = b.key 0 := by
    rw [hMktR, ← hMktPre]
    exact hkey.trans hKey0
  have hPflDex : (PortfolioHeader.readBytes p.data).dex = b.key 0 := by
    rw [hPflR, ← hPflPre]
    exact hkey_1.trans hKey0
  have hStatus : (Market.readBytes m.data).status = STATUS_ACTIVE ∨
      (Market.readBytes m.data).status = STATUS_WINDDOWN := by
    rw [hMktR, ← hMktPre]
    exact hreq
  peel hH with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock : MemStackOr b.sPre clockPost fun _ => False :=
    still0.trans_same (cf.to_memStackOr (Nat.le_refl _))
  svm_symexec hH using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have c0 := (Ctx.init (s := b.sPre) (d := b.dataPtr 0) (m := b.dataPtr 1) (p := b.dataPtr 2)
    (lp := legPtrAt (b.dataPtr 2) slotIdx)).stackOnly (pf.leg hi) clock
  have dirtyWall {x : UInt64} (hx : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) slotIdx) x ∨ inSpan (legPtrAt (b.dataPtr 2) slotIdx) Leg.size x) :
      b.inDirtyDataSlots [0, 1, 2] x := by
    rcases hx with (hD | hM | hH' | hL) | hL
    · exact slotDirty b (nd 0) (by decide) (slotFit b hd sd) (inFieldSpans_inSpan vd (by decide) hD)
    · exact slotDirty b (nd 1) (by decide) (slotFit b hm sm) (inFieldSpans_inSpan vm (by decide) hM)
    · exact slotDirty b (nd 2) (by decide) (slotFit b hp sp) (inFieldSpans_inSpan vp (by decide) hH')
    · exact slotDirty b (nd 2) (by decide) (slotFit b hp sp)
        (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ _).symm ▸
          inFieldSpans_inSpan (pf.leg hi).vl (by decide) hL))
    · exact slotDirty b (nd 2) (by decide) (slotFit b hp sp)
        (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ _).symm ▸ hL))
  have room : 56 ≤ clockPost.stackSp.toNat := Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1
  have hIxByte1 : ∀ h2 : 2 ≤ ix.size,
      clockPost.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 := by
    intro h2
    have hPreB : (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 :=
      serializeTx_ix_byte c ms sg ix pid hB.2.2 (show (1 : Nat) < ix.size by omega)
    have hB2 := hB.2.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hAfterEq : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hP8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat + 8 := by
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by
        rw [hAfterEq]
        change _ < 2 ^ 64
        omega)]
    have hP9 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1).toNat =
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat + 9 := by
      rw [UInt64.toNat_add, hP8, h1, Nat.mod_eq_of_lt (by
        rw [hAfterEq]
        change _ < 2 ^ 64
        omega)]
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hClkEq : clockPost.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) =
        (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) :=
      cf.to_memStackOr (Nat.le_refl _) _ fun h => h.elim (by omega) False.elim
    exact (hClkEq.trans (congrFun (b.sPreCpi_mem defaultCpiHandler) _)).trans hPreB
  svm_symexec +split hH 2
  case' isTrue => rcases ifRun hH with ⟨hFlag2, hH⟩ | ⟨hNot2, hH⟩
  case isTrue.inr | isFalse =>
    obtain ⟨hFlag0, hRest⟩ := SvmPeel.bind_require_ok hH
    obtain ⟨sf, settled, hSettle, hFree⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨D1, M1, H1, L1, c1, dm, hp1, -, lock⟩ := settle_dm (ok := fun k => k = .pnl ∨ k = .loser) pf hi c0
      (c0.rl ▸ (FirstRes.active hfindLegLoop_1 hreq_1 :
        (Leg.read clockPost (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)) ⟨room, cs.2⟩ hSettle
      (fun _ => rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) nofun
    obtain ⟨hFrF, hKeepD, hKeepM, hKeepH, hExF⟩ := free_tail pf hi hFree
    have hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) :=
      (c1.w.weaken fun _ hx => dirtyWall (.inl hx)).trans_same (hFrF.weaken fun _ hx => dirtyWall (.inr hx))
    have hDmPost : DM (fun k => k = .pnl ∨ k = .loser) true true
        (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
        (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) := by
      rw [hKeepD, c1.rd, hKeepM, c1.rm]
      exact dm
    have hIdPost : ((PortfolioHeader.read sPost (b.dataPtr 2)).magic,
        (PortfolioHeader.read sPost (b.dataPtr 2)).dex) =
        ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic,
          (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex) := by
      rw [hKeepH, c1.rh]
      exact hp1
    have hPflEx : PflExact (PortfolioHeader.read b.sPre (b.dataPtr 2))
          (fun j => Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) →
        PflExact (PortfolioHeader.read sPost (b.dataPtr 2))
          (fun j => Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) := by
      intro hEx0
      apply hExF
      have hStep := pflExact_move (H := PortfolioHeader.read b.sPre (b.dataPtr 2))
        (H' := PortfolioHeader.read settled (b.dataPtr 2)) hi
        (fun j hj hne => Ctx.other_leg pf hi (Percolator.Core.Kernels.Specs.ofNat_lt8 hj)
          (Percolator.Core.Kernels.Specs.ofNat_ne hj hne).symm c1)
        (by
          rw [UInt64.ofNat_toNat, c1.rh, c1.rl]
          exact lock) hEx0
      simpa only [UInt64.ofNat_toNat] using hStep
    have hFlagCheck : 2 ≤ ix.size → byteArrayRead ix 1 = 0 ∨ byteArrayRead ix 1 = 2 := by
      intro h2
      first
      | exact .inl ((hIxByte1 h2).symm.trans (beq_iff_eq.mp hFlag0))
      | (exfalso
         have hLe : (2 : UInt64) ≤ UInt64.ofNat ix.size := by
           apply UInt64.le_iff_toNat_le.mpr
           rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
             have := hB.2.2
             change ix.size < 2 ^ 64
             omega)]
           exact h2
         exact hc hLe)
    have hNoProbe : 2 ≤ ix.size → byteArrayRead ix 1 = 2 →
        MemStackOr b.sPre sPost (b.inDirtyDataSlots [2]) ∧
        ∃ j, j < MAX_LEGS.toNat ∧
          (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).bankruptMark = 1 ∧
          (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).lastRefreshSlot = c.slot := by
      intro h2 hEq2
      exfalso
      first
      | exact absurd (((hIxByte1 h2).symm.trans (beq_iff_eq.mp hFlag0)).symm.trans hEq2) (by decide)
      | (have hLe : (2 : UInt64) ≤ UInt64.ofNat ix.size := by
           apply UInt64.le_iff_toNat_le.mpr
           rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
             have := hB.2.2
             change ix.size < 2 ^ 64
             omega)]
           exact h2
         exact hc hLe)
    exact ⟨b, d, m, p, nd, wr, vp, hd, sd, hm, sm, hp, sp, hMktDex, hPflDex, hStatus, hFlagCheck,
      hFrame, hDmPost, hIdPost, hPflEx, hNoProbe⟩
  all_goals
    svm_symexec +split hH 14 using [mulDiv64CeilSat_foot]
  all_goals first
    | omega
    | (obtain ⟨_, marked, hMark, hStamp⟩ := (bind_ok_iff ..).mp hH
       have cP := c0.stackOnly (pf.leg hi) (hframe.to_memStackOr cs.2)
       obtain ⟨legEq, hdrEq, dexEq, othersEq⟩ := bankruptProbe_readback pf.vp pf.vd pf.dp hi hMark hStamp
       have writes := (Leg.set_bankruptMark_memStackOr_struct _ _ _ _ (pf.leg hi).vl hMark).trans_same
         (Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ (pf.leg hi).vl hStamp)
       have dexEq' : Dex.read sPost (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := dexEq.trans cP.rd
       have mktEq' : Market.read sPost (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) :=
         (Market.read_eq_of_memStackOr pf.vm writes fun _ hx hw =>
           not_inSpan_of_spansDisjoint (pf.leg hi).ml hw hx).trans cP.rm
       have hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) :=
         (cP.w.weaken fun _ hx => dirtyWall (.inl hx)).trans_same (writes.weaken fun _ hx => dirtyWall (.inr hx))
       have hFlagCheck : 2 ≤ ix.size → byteArrayRead ix 1 = 0 ∨ byteArrayRead ix 1 = 2 := by
         intro h2
         exact .inr ((hIxByte1 h2).symm.trans (beq_iff_eq.mp hFlag2))
       have hSlotEq : slot = c.slot := (getClockSlot_slot_res hClock).1
       have hProbeFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [2]) :=
         ((clock.weaken fun _ => False.elim).trans_same
           ((hframe.to_memStackOr cs.2).weaken fun _ => False.elim)).trans_same
           (writes.weaken fun _ hx =>
             slotDirty b (nd 2) (by decide) (slotFit b hp sp)
               (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ _).symm ▸ hx)))
       have hProbeOut : 2 ≤ ix.size → byteArrayRead ix 1 = 2 →
           MemStackOr b.sPre sPost (b.inDirtyDataSlots [2]) ∧
           ∃ j, j < MAX_LEGS.toNat ∧
             (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).bankruptMark = 1 ∧
             (Leg.read sPost (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))).lastRefreshSlot = c.slot := by
         intro _ _
         refine ⟨hProbeFrame, slotIdx.toNat, hi, ?_, ?_⟩
         · rw [UInt64.ofNat_toNat]
           change (Percolator.Verify.AbstractTradeAndLiqSpecs.legAt sPost (b.dataPtr 2) slotIdx).bankruptMark = 1
           rw [legEq]
         · rw [UInt64.ofNat_toNat]
           change (Percolator.Verify.AbstractTradeAndLiqSpecs.legAt
             sPost (b.dataPtr 2) slotIdx).lastRefreshSlot = c.slot
           rw [legEq, hSlotEq]
       refine ⟨b, d, m, p, nd, wr, vp, hd, sd, hm, sm, hp, sp, hMktDex, hPflDex, hStatus, hFlagCheck,
         hFrame, dexEq' ▸ mktEq' ▸ .refl, by rw [hdrEq.trans cP.rh], ?_, hProbeOut⟩
       rw [hdrEq.trans cP.rh]
       exact pflExact_move hi (fun j hj hne =>
         (othersEq _ (Percolator.Core.Kernels.Specs.ofNat_lt8 hj)
           (Percolator.Core.Kernels.Specs.ofNat_ne hj hne)).trans
           (Ctx.other_leg pf hi (Percolator.Core.Kernels.Specs.ofNat_lt8 hj)
             (Percolator.Core.Kernels.Specs.ofNat_ne hj hne).symm cP))
         (by
           rw [UInt64.ofNat_toNat]
           exact legMove_of_fields rfl
             ((congrArg (fun l => (l.active, l.side, l.lockedMm, l.cachedMm, l.cachedIm)) legEq).trans
               (congrArg (fun l => (l.active, l.side, l.lockedMm, l.cachedMm, l.cachedIm)) cP.rl))))

theorem refreshLegSafetyAndFrame_proved : RefreshLegSafetyAndFrame := by
  intro c pid ms sg ix hB hLive hPos hOp hOk
  obtain ⟨sPost, hRun⟩ := coreOk_true_iff.mp hOk
  have hH : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) hB hPos
    rw [hOp] at hR
    exact handleRefreshLegDsl_ok_imp_old hB rfl rfl (hR.symm.trans hRun)
  obtain ⟨b, d, m, p, nd, wr, vp, hd, sd, hm, sm, hp, sp, hMktDex, hPflDex, hStatus, hFlagCheck,
    hFrame, hDm, hPflId, hPflEx, hProbe⟩ := refreshLeg_extract hB hH
  have hLen : 3 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨pfl, rest⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: pfl :: rest) sg ix =
      commitTx c (dex :: mkt :: pfl :: rest) sg sPost := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun]
  have hFunded : ExitViewAuto.ExistingFunded c (dex :: mkt :: pfl :: rest) := hLive
  have rb (i : Fin 3) {a : ChainAcct} (ha : c.accts (b.key i) = some a) :
      TxCommitFrame.SlotReadback b sPost i :=
    (TxCommitFrame.readback_of_header ⟨nd i, wr i⟩ (hFunded.slot (wr i) ha) (hdr_clean hFrame (nd i))).1
  have rb0 := rb 0 hd
  have rb1 := rb 1 hm
  have rb2 := rb 2 hp
  let d' := (commitTx c (dex :: mkt :: pfl :: rest) sg sPost).acctOrEmpty dex.key
  let m' := (commitTx c (dex :: mkt :: pfl :: rest) sg sPost).acctOrEmpty mkt.key
  let p' := (commitTx c (dex :: mkt :: pfl :: rest) sg sPost).acctOrEmpty pfl.key
  have hDexPre : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hd ▸ Dex.readBytes_eq_read_pre b (nd 0) (slotFit b hd sd)
  have hMktPre : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hm ▸ Market.readBytes_eq_read_pre b (nd 1) (slotFit b hm sm)
  have hPflPre : PortfolioHeader.readBytes p.data = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hp ▸ PortfolioHeader.readBytes_eq_read_pre b (nd 2) (slotFitPfl b hp sp)
  have hDexPost : Dex.readBytes d'.data = Dex.read sPost (b.dataPtr 0) :=
    rb0.readStruct (svm_codec Dex) (slotFit b hd sd)
  have hMktPost : Market.readBytes m'.data = Market.read sPost (b.dataPtr 1) :=
    rb1.readStruct (svm_codec Market) (slotFit b hm sm)
  have hPflPost : PortfolioHeader.readBytes p'.data = PortfolioHeader.read sPost (b.dataPtr 2) :=
    rb2.readStruct (svm_codec PortfolioHeader) (slotFitPfl b hp sp)
  have hDmBytes : DM (fun k => k = .pnl ∨ k = .loser) true true
      (Dex.readBytes d.data) (Dex.readBytes d'.data)
      (Market.readBytes m.data) (Market.readBytes m'.data) := by
    rw [hDexPre, hDexPost, hMktPre, hMktPost]
    exact hDm
  have hSol := dm_to_dexSolvent hDmBytes (fun _ hk => hk.elim .inl (fun e => .inr (.inl e)))
  have hD0 : c.acctOrEmpty dex.key = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hM0 : c.acctOrEmpty mkt.key = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  have hP0 : c.acctOrEmpty pfl.key = p := AgaveAuto.acctOrEmpty_eq_of_lookup hp
  have hPflId1 : (PortfolioHeader.readBytes p'.data).magic = (PortfolioHeader.readBytes p.data).magic := by
    rw [hPflPost, hPflPre]
    exact congrArg Prod.fst hPflId
  have hPflId2 : (PortfolioHeader.readBytes p'.data).dex = (PortfolioHeader.readBytes p.data).dex := by
    rw [hPflPost, hPflPre]
    exact congrArg Prod.snd hPflId
  have hPflSync : pflTotalsExact (c.acctOrEmpty pfl.key).data → pflTotalsExact p'.data := by
    intro hEx
    rw [hP0, pflTotalsExact_iff_pflExact] at hEx
    rw [pflTotalsExact_iff_pflExact]
    have hPreEx : PflExact (PortfolioHeader.read b.sPre (b.dataPtr 2))
        (fun j => Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j))) := by
      rw [← hPflPre]
      exact pflExact_congr (fun j hj => (readLegBytes_eq_read_pre b (nd 2) vp hp sp j hj).symm) hEx
    have hPostEx := hPflEx hPreEx
    rw [hPflPost]
    exact pflExact_congr (fun j hj => readLegBytes_eq_read_post b rb2 hp sp j hj) hPostEx
  have hProbePost : 2 ≤ ix.size → byteArrayRead ix 1 = 2 →
      d'.data = (c.acctOrEmpty dex.key).data ∧ m'.data = (c.acctOrEmpty mkt.key).data ∧
      ∃ j, j < MAX_LEGS.toNat ∧
        (legAt p'.data j).bankruptMark = 1 ∧ (legAt p'.data j).lastRefreshSlot = c.slot := by
    intro h2 hEq2
    obtain ⟨hProbeFrame, j, hj, hBm, hLr⟩ := hProbe h2 hEq2
    have hNe02 : dex.key ≠ pfl.key := fun hEq => by
      have hdK : c.accts dex.key = some d := hd
      have hpK : c.accts pfl.key = some p := hp
      have hDp : d = p := Option.some.inj (hdK.symm.trans (hEq ▸ hpK))
      have hSz := hDp ▸ sd
      rw [sp] at hSz
      exact absurd hSz (by decide)
    have hNe12 : mkt.key ≠ pfl.key := fun hEq => by
      have hmK : c.accts mkt.key = some m := hm
      have hpK : c.accts pfl.key = some p := hp
      have hMp : m = p := Option.some.inj (hmK.symm.trans (hEq ▸ hpK))
      have hSz := hMp ▸ sm
      rw [sp] at hSz
      exact absurd hSz (by decide)
    have hDPostEq : d' = d := Option.some.inj (rb0.lookup.symm.trans
      ((commitTx_eq_of_inDirtyDataSlots b hLive hProbeFrame (key := dex.key) fun i _ hki => by
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · simp
        · simp
        · exact absurd hki.symm hNe02
        · omega).trans hd))
    have hMPostEq : m' = m := Option.some.inj (rb1.lookup.symm.trans
      ((commitTx_eq_of_inDirtyDataSlots b hLive hProbeFrame (key := mkt.key) fun i _ hki => by
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · simp
        · simp
        · exact absurd hki.symm hNe12
        · omega).trans hm))
    have hKey2 : b.key 2 = pfl.key := rfl
    refine ⟨by rw [hD0, hDPostEq], by rw [hM0, hMPostEq], j, hj, ?_, ?_⟩
    · dsimp only [p']
      rw [← hKey2, readLegBytes_eq_read_post b rb2 hp sp j hj]
      exact hBm
    · dsimp only [p']
      rw [← hKey2, readLegBytes_eq_read_post b rb2 hp sp j hj]
      exact hLr
  exact ⟨dex, mkt, pfl, rest, d', m', p', rfl,
    wr 0, wr 1, wr 2,
    hM0 ▸ hMktDex, hP0 ▸ hPflDex, hM0 ▸ hStatus, hFlagCheck,
    hExec ▸ rb0.lookup, hExec ▸ rb1.lookup, hExec ▸ rb2.lookup,
    ⟨hD0 ▸ dm_to_dexIdentFrozen hDmBytes, hD0 ▸ hSol.1, hD0 ▸ hSol.2, hM0 ▸ dm_to_mktRulesFrozen hDmBytes⟩,
    ⟨hP0 ▸ hPflId1, hP0 ▸ hPflId2, hPflSync⟩,
    hProbePost,
    fun k h0 h1 h2 => hExec ▸ commitTx_eq_of_inDirtyDataSlots b hLive hFrame fun i _ hki => by
      rcases i with ⟨_ | _ | _ | j, hj⟩
      · exact absurd hki.symm h0
      · exact absurd hki.symm h1
      · exact absurd hki.symm h2
      · omega⟩

theorem refreshLegRejectsResolved_proved : RefreshLegRejectsResolved := by
  intro c pid dex mkt pfl rest sg ix ms hB hPos hOp hBad
  refine coreFail_of_no_ok fun sPost hRun => ?_
  have hH : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) hB hPos
    rw [hOp] at hR
    exact handleRefreshLegDsl_ok_imp_old hB rfl rfl (hR.symm.trans hRun)
  obtain ⟨b, _, m, _, _, _, _, _, _, hm, _, _, _, _, _, hSt, hFl, _, _, _, _, _⟩ :=
    refreshLeg_extract hB hH
  have hM0 : c.acctOrEmpty mkt.key = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  rcases hBad with hRes | ⟨h2, hNe0, hNe2⟩
  · rw [hM0] at hRes
    rcases hSt with hA | hW
    · exact absurd (hRes.symm.trans hA) (by decide)
    · exact absurd (hRes.symm.trans hW) (by decide)
  · rcases hFl h2 with h0 | h2'
    · exact hNe0 h0
    · exact hNe2 h2'

/-! ### 3. Op 11 (`Trade`): Backward Auth, Solvency, Frozen Rules, Frame & Rejection -/

private theorem trade_short_owner_auth {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {ownerS : AccountView}
    (hB : AgaveTxBounds c ms sg ix) (h6 : 6 ≤ ms.length)
    (b : TxSlotBundle c ms sg ix pid 6) (hbEq : b = mkCanonBundle (progId := pid) hB h6)
    (n4 : b.nonDup 4 = true)
    {pS : ChainAcct} (hpS : c.accts (b.key 4) = some pS) (spS : pS.data.size = PflOff.size.toNat)
    (hRes : AccountView.resolveDup (b.slotPtr 5) 3 (b.slotPtr 3) PErr.aliasedAccounts
      (b.sPreCpi defaultCpiHandler) = .ok ownerS (b.sPreCpi defaultCpiHandler))
    (hSigS : (b.sPreCpi defaultCpiHandler).readU8 (ownerS + ABI.accIsSignerOffset) ≠ 0)
    (hOwnS : readPubkey (b.sPreCpi defaultCpiHandler) (b.dataPtr 4 + PortfolioHeader.ownerOff) =
      readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr ownerS)) :
    (PortfolioHeader.readBytes pS.data).owner = b.key 5 ∧ b.key 5 ∈ sg := by
  have hMem : ∀ y, (b.sPreCpi defaultCpiHandler).mem y = b.sPre.mem y :=
    congrFun (b.sPreCpi_mem defaultCpiHandler)
  have hResPre : AccountView.resolveDup (b.slotPtr 5) 3 (b.slotPtr 3) PErr.aliasedAccounts b.sPre =
      .ok ownerS b.sPre := by
    unfold AccountView.resolveDup at hRes ⊢
    obtain ⟨v, t1, h1, h2⟩ := (bind_ok_iff ..).mp hRes
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp h1
    rw [show (b.sPreCpi defaultCpiHandler).readU8 (b.slotPtr 5) = b.sPre.readU8 (b.slotPtr 5) from hMem _] at h2
    refine (bind_ok_iff ..).mpr ⟨b.sPre.readU8 (b.slotPtr 5), b.sPre, (rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
    by_cases hc : (b.sPre.readU8 (b.slotPtr 5) == ABI.nonDupMarker) = true
    · rw [ite_eq_left hc] at h2 ⊢
      exact (pure_ok_iff ..).mpr ⟨((pure_ok_iff ..).mp h2).1, rfl⟩
    · rw [ite_eq_right hc] at h2 ⊢
      obtain ⟨_, _, hr, hp⟩ := (bind_ok_iff ..).mp h2
      exact (bind_ok_iff ..).mpr ⟨(), b.sPre, (require_ok_iff ..).mpr ⟨((require_ok_iff ..).mp hr).1, rfl⟩,
        (pure_ok_iff ..).mpr ⟨((pure_ok_iff ..).mp hp).1, rfl⟩⟩
  obtain ⟨_, idxS, -, hEqS, ndS, kEqS⟩ :=
    LeanSVM.Verify.lift_resolveDup_canon hB (k := 6) h6 ⟨5, by decide⟩ ⟨3, by decide⟩ (hbEq ▸ hResPre)
  rw [← hbEq] at hEqS ndS kEqS
  rw [hEqS] at hSigS hOwnS
  have hPSR : (PortfolioHeader.readBytes pS.data).owner = (PortfolioHeader.read b.sPre (b.dataPtr 4)).owner :=
    congrArg PortfolioHeader.owner
      (AgaveAuto.acctOrEmpty_eq_of_lookup hpS ▸ PortfolioHeader.readBytes_eq_read_pre b n4 (slotFitPfl b hpS spS))
  have hOwnPre : readPubkey b.sPre (b.dataPtr 4 + PortfolioHeader.ownerOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr idxS.val)) :=
    (b.sPreCpi_readPubkey defaultCpiHandler _).symm.trans
      (hOwnS.trans (b.sPreCpi_readPubkey defaultCpiHandler _))
  exact ⟨hPSR.trans (hOwnPre.trans ((b.lift_read_keyPtr ndS).trans kEqS)),
    kEqS ▸ (b.slot_info ndS).2.2.2.2.2.2.2.1.mp (by simpa only [SvmState.readU8, hMem] using hSigS)⟩

private theorem trade_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hH : handleTrade ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost) :
    ∃ (b : TxSlotBundle c ms sg ix pid 6) (d m pL pS : ChainAcct),
      10 ≤ ix.size ∧ b.key 2 ≠ b.key 4 ∧
      (∀ i : Fin 6, i.val ∈ [0, 1, 2, 4] → b.nonDup i = true) ∧
      (∀ i : Fin 6, i.val ∈ [0, 1, 2, 4] → metaIsWritable ms (b.key i) = true) ∧
      SpanValid (b.dataPtr 2) PflOff.size ∧ SpanValid (b.dataPtr 4) PflOff.size ∧
      c.accts (b.key 0) = some d ∧ d.data.size = Dex.size.toNat ∧
      c.accts (b.key 1) = some m ∧ m.data.size = Market.size.toNat ∧
      c.accts (b.key 2) = some pL ∧ pL.data.size = PflOff.size.toNat ∧
      c.accts (b.key 4) = some pS ∧ pS.data.size = PflOff.size.toNat ∧
      (Market.readBytes m.data).dex = b.key 0 ∧
      (PortfolioHeader.readBytes pL.data).dex = b.key 0 ∧
      (PortfolioHeader.readBytes pS.data).dex = b.key 0 ∧
      (PortfolioHeader.readBytes pL.data).owner = b.key 3 ∧ b.key 3 ∈ sg ∧
      (PortfolioHeader.readBytes pS.data).owner = b.key 5 ∧ b.key 5 ∈ sg ∧
      byteArrayRead ix 1 ≤ 4 ∧ 0 < byteArrayReadU64 ix 2 ∧
      (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0) ≤ MAX_PRICE ∧
      (byteArrayRead ix 1 = 0 →
        tradeOpenGuards c.slot (Market.readBytes m.data)
          (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0)
          (PortfolioHeader.read sPost (b.dataPtr 2)) (PortfolioHeader.read sPost (b.dataPtr 4))) ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) ∧
      TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ b.sPre sPost := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid defaultCpiHandler hB
  unfold handleTrade at hH
  simp only [TradePrefixAccs.unpack, bind_assoc, pure_bind] at hH
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s1, hParse, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hParse
  dsimp only at hH
  let b : TxSlotBundle c ms sg ix pid 6 := mkCanonBundle (progId := pid) hB (txAccSpecs_length .. ▸ h6)
  svm_symexec hH
  have hIx10 : 10 ≤ ix.size := by
    have h10 := UInt64.le_iff_toNat_le.mp hreq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hB.2.2
      change ix.size < 2 ^ 64
      omega)] at h10
    exact h10
  have ndOf {k : Nat} (hk : k < 6) {u : SvmState}
      (mk : requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) PErr.aliasedAccounts
        (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () u) : b.nonDup ⟨k, hk⟩ = true := by
    have e := nonDup_of_marker_on_validInput hv (k := k) (by omega) ((AccountView.requireNonDup_ok_iff ..).mp mk).1
    exact (congrArg (!·) e).trans rfl
  have nd : ∀ i : Fin 6, i.val ≠ 3 → i.val ≠ 5 → b.nonDup i = true := fun i h3 h5 => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    all_goals first
      | exact ndOf _ hrequireNonDup | exact ndOf _ hrequireNonDup_1
      | exact ndOf _ hrequireNonDup_2 | exact ndOf _ hrequireNonDup_4
      | exact absurd rfl h3 | exact absurd rfl h5 | omega
  have n0 := nd 0 (by decide) (by decide)
  have n1 := nd 1 (by decide) (by decide)
  have n2 := nd 2 (by decide) (by decide)
  have n3 := ndOf (k := 3) (by decide) hrequireNonDup_3
  have n4 := nd 4 (by decide) (by decide)
  have hOwnP : readPubkey (b.sPreCpi defaultCpiHandler) b.progIdPtr = pid :=
    (b.sPreCpi_readPubkey defaultCpiHandler _).trans b.lift_progId
  have acct (i : Fin 6) (h3 : i.val ≠ 3) (h5 : i.val ≠ 5) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi defaultCpiHandler) (b.slotPtr i.val) =
        readPubkey (b.sPreCpi defaultCpiHandler) b.progIdPtr)
      (hLn : (b.sPreCpi defaultCpiHandler).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi defaultCpiHandler).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi defaultCpiHandler) (nd i h3 h5) h4 (fun _ _ => rfl)
      (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 (by decide) (by decide) howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 (by decide) (by decide) howned_3 howned_1_1 howned_2_1
  obtain ⟨pL, hpL, opL, spL, mpL, vpL⟩ := acct 2 (by decide) (by decide) howned_4 howned_1_2 howned_2_2
  obtain ⟨pS, hpS, opS, spS, mpS, vpS⟩ := acct 4 (by decide) (by decide) howned_5 howned_1_3 howned_2_3
  have wr : ∀ i : Fin 6, i.val ≠ 3 → i.val ≠ 5 → metaIsWritable ms (b.key i) = true := fun i h3 h5 =>
    (b.slot_info (nd i h3 h5)).2.2.2.2.2.2.2.2.1.mp (by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
      all_goals first
        | exact hrequireWritable | exact hrequireWritable_1
        | exact hrequireWritable_2 | exact hrequireWritable_3
        | exact absurd rfl h3 | exact absurd rfl h5 | omega)
  have dj (i j : Fin 6) (ne : i ≠ j) (hi : b.nonDup i = true) (hj : b.nonDup j = true) {x y : ChainAcct}
      {sx sy : UInt64} (fx : c.accts (b.key i) = some x) (fy : c.accts (b.key j) = some y)
      (ex : x.data.size = sx.toNat) (ey : y.data.size = sy.toNat) :=
    b.lift_disj_data ne hi hj (slotFit b fx ex) (slotFit b fy ey)
  have qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ :=
    ⟨fun | false => ⟨vd, vm, vpS, dj 0 1 (by decide) n0 n1 hd hm sd sm, dj 0 4 (by decide) n0 n4 hd hpS sd spS,
            dj 1 4 (by decide) n1 n4 hm hpS sm spS⟩
         | true => ⟨vd, vm, vpL, dj 0 1 (by decide) n0 n1 hd hm sd sm, dj 0 2 (by decide) n0 n2 hd hpL sd spL,
            dj 1 2 (by decide) n1 n2 hm hpL sm spL⟩,
     fun | false => dj 4 2 (by decide) n4 n2 hpS hpL spS spL | true => dj 2 4 (by decide) n2 n4 hpL hpS spL spS⟩
  have hNe24 : b.key 2 ≠ b.key 4 := fun hEq => by
    have k2Pre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 :=
      b.lift_read_keyPtr (i := 2) n2
    have k4Pre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 :=
      b.lift_read_keyPtr (i := 4) n4
    have k2 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 :=
      (b.sPreCpi_readPubkey defaultCpiHandler (AccountView.keyPtr (b.slotPtr 2))).trans k2Pre
    have k4 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 :=
      (b.sPreCpi_readPubkey defaultCpiHandler (AccountView.keyPtr (b.slotPtr 4))).trans k4Pre
    exact hkeyNe ((k2.trans hEq).trans k4.symm)
  have hKey0Pre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
    b.lift_read_keyPtr (i := 0) n0
  have hKey3Pre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = b.key 3 :=
    b.lift_read_keyPtr (i := 3) n3
  have hKey0 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
    (b.sPreCpi_readPubkey defaultCpiHandler (AccountView.keyPtr (b.slotPtr 0))).trans hKey0Pre
  have hKey3 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 3)) = b.key 3 :=
    (b.sPreCpi_readPubkey defaultCpiHandler (AccountView.keyPtr (b.slotPtr 3))).trans hKey3Pre
  have hMktDex : (Market.readBytes m.data).dex = b.key 0 := by
    have hAc : b.acct 1 = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
    have h1 := congrArg Market.dex (hAc ▸ Market.readBytes_eq_read_pre b n1 (slotFit b hm sm))
    have h2 : readPubkey b.sPre (b.dataPtr 1 + Market.dexOff) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).symm.trans (hkey.trans hKey0)
    exact h1.trans h2
  have hPLDex : (PortfolioHeader.readBytes pL.data).dex = b.key 0 := by
    have hAc : b.acct 2 = pL := AgaveAuto.acctOrEmpty_eq_of_lookup hpL
    have h1 := congrArg PortfolioHeader.dex (hAc ▸ PortfolioHeader.readBytes_eq_read_pre b n2 (slotFitPfl b hpL spL))
    have h2 : readPubkey b.sPre (b.dataPtr 2 + PortfolioHeader.dexOff) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).symm.trans (hkey_1.trans hKey0)
    exact h1.trans h2
  have hPSDex : (PortfolioHeader.readBytes pS.data).dex = b.key 0 := by
    have hAc : b.acct 4 = pS := AgaveAuto.acctOrEmpty_eq_of_lookup hpS
    have h1 := congrArg PortfolioHeader.dex (hAc ▸ PortfolioHeader.readBytes_eq_read_pre b n4 (slotFitPfl b hpS spS))
    have h2 : readPubkey b.sPre (b.dataPtr 4 + PortfolioHeader.dexOff) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).symm.trans (hkey_2.trans hKey0)
    exact h1.trans h2
  have hPLOwn : (PortfolioHeader.readBytes pL.data).owner = b.key 3 := by
    have hAc : b.acct 2 = pL := AgaveAuto.acctOrEmpty_eq_of_lookup hpL
    have h1 := congrArg PortfolioHeader.owner (hAc ▸ PortfolioHeader.readBytes_eq_read_pre b n2 (slotFitPfl b hpL spL))
    have h2 : readPubkey b.sPre (b.dataPtr 2 + PortfolioHeader.ownerOff) = b.key 3 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).symm.trans (hkey_3.trans hKey3)
    exact h1.trans h2
  have hSigL : b.key 3 ∈ sg := (b.slot_info n3).2.2.2.2.2.2.2.1.mp hrequireSigner
  have hPSAuth := trade_short_owner_auth hB (txAccSpecs_length .. ▸ h6) b rfl n4 hpS spS
    hresolveDup hrequireSigner_1 hkey_4
  have sel (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) : i.val ≠ 3 ∧ i.val ≠ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have hModeEq : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_byte c ms sg ix pid hB.2.2 (show (1 : Nat) < ix.size by omega)
  have hQtyEq : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) = byteArrayReadU64 ix 2 :=
    serializeTx_ix_u64 c ms sg ix pid hB (show (2 : Nat) + 8 ≤ ix.size by omega)
  have hMktPreEq : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hm ▸ Market.readBytes_eq_read_pre b n1 (slotFit b hm sm)
  have h18Iff : (18 : UInt64) ≤ UInt64.ofNat ix.size ↔ 18 ≤ ix.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hB.2.2
      change ix.size < 2 ^ 64
      omega)]
    rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  generalize hS : serializeTxWithCpi c ms sg ix pid defaultCpiHandler = st0 at hH
  have sp0 : st0.stackSp.toNat = STACK_MEM_HI.toNat := hS ▸ rfl
  have slot0 : st0.slot = c.slot := hS ▸ rfl
  have fin {sK : SvmState} {args : Ptr} (pre : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sK.mem x = st0.mem x)
      (le : sK.stackSp.toNat ≤ st0.stackSp.toNat) (room : 6400 ≤ sK.stackSp.toNat)
      (slEq : sK.slot = c.slot)
      (aMode : sK.readU8 (args + TradeArgs.modeOff) = byteArrayRead ix 1)
      (aQty : sK.readU64 (args + TradeArgs.qtyOff) = byteArrayReadU64 ix 2)
      (aEp : sK.readU64 (args + TradeArgs.execPriceOff) =
        if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0)
      (run : tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sK = .ok () sPost ∨
        (byteArrayRead ix 1 = 4 ∧
          tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sK = .ok () sPost)) :
      byteArrayRead ix 1 ≤ 4 ∧ 0 < byteArrayReadU64 ix 2 ∧
      (byteArrayRead ix 1 = 0 →
        tradeOpenGuards c.slot (Market.readBytes m.data)
          (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0)
          (PortfolioHeader.read sPost (b.dataPtr 2)) (PortfolioHeader.read sPost (b.dataPtr 4))) ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) ∧
        TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ b.sPre sPost := by
    have still : MemStackOr b.sPre sK fun _ => False := fun x hx =>
      (pre x (Nat.le_of_not_lt fun lt => hx (.inl lt))).trans (hS ▸ congrFun (b.sPreCpi_mem defaultCpiHandler) x)
    have hMktK : Market.read sK (b.dataPtr 1) = Market.readBytes m.data :=
      (Market.read_eq_of_memStackOr vm still fun _ _ h => h).trans hMktPreEq.symm
    obtain ⟨hMdLe, hQtyP, hGuards, core, ft⟩ :
        byteArrayRead ix 1 ≤ 4 ∧ 0 < byteArrayReadU64 ix 2 ∧
        (byteArrayRead ix 1 = 0 →
          tradeOpenGuards c.slot (Market.readBytes m.data)
            (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0)
            (PortfolioHeader.read sPost (b.dataPtr 2)) (PortfolioHeader.read sPost (b.dataPtr 4))) ∧
        TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ sK sPost ∧
        SymFrame (TradeW SolventW (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)) sK sPost :=
      run.elim
        (fun r => by
          obtain ⟨hm4, hqP, hOg⟩ := tradeCore_mode_qty_openGuards qf (by omega) (by omega) r
          rw [aMode] at hm4 hOg
          rw [aQty] at hqP
          rw [slEq, hMktK, aEp] at hOg
          exact ⟨hm4, hqP, hOg, tradeCore_pres qf true (by omega) (by omega) r, (tradeCore_foot (by omega) r).1⟩)
        (fun ⟨hm4, r⟩ => by
          have hqP := tradeNettedCore_qty_pos r
          rw [aQty] at hqP
          exact ⟨by
            rw [hm4]
            decide, hqP, fun h0 => absurd (hm4.symm.trans h0) (by decide),
            tradeNettedCore_pres qf (by omega) (by omega) r, (tradeNettedCore_foot (by omega) r).1⟩)
    refine ⟨hMdLe, hQtyP, hGuards, fun x hx =>
      (ft.mem x fun h => hx (h.elim (fun lt => .inl (by omega)) fun h => .inr (by
      simp only [TradeW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
      rcases h with h | h | h | h
      · exact slotDirty b n0 (by decide) (slotFit b hd sd) (rec_span vd (by decide) h)
      · exact slotDirty b n1 (by decide) (slotFit b hm sm) (rec_span vm (by decide) h.2.1)
      · exact slotDirty b n2 (by decide) (slotFit b hpL spL) (rec_span vpL (by decide) h)
      · exact slotDirty b n4 (by decide) (slotFit b hpS spS) (rec_span vpS (by decide) h)))).trans
      (still x fun h => hx (h.imp_right False.elim)),
      (TA.ofMso qf still (Nat.le_trans le (Nat.le_of_eq sp0))).toTR.trans core⟩
  have e (i : Nat) : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) = b.dataPtr i := rfl
  simp only [e] at hH
  svm_symexec +split hH
  all_goals
    have a2 : freshCtx.toNat + 40 ≤ st0.stackSp.toNat := by svm_frame_arith
    have a3 : args.toNat + 40 ≤ st0.stackSp.toNat := by svm_frame_arith
    simp only [StackStep] at hstack
    have hModeSt : st0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) = byteArrayRead ix 1 :=
      hS ▸ hModeEq
    have hQtySt : st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) = byteArrayReadU64 ix 2 :=
      hS ▸ hQtyEq
    have hArgsNoWrap : args.toNat + 40 ≤ 2 ^ 64 := by
      have := st0.stackSp.toNat_lt
      omega
    have hSlot9 : st0₉.slot = c.slot := by
      rw [hst0₉, hst0₈, hst0₇, hst0₆, hst0₅, hst0₄, hst0₃, hst0₂, hst0₁]
      exact slot0
    have hRb : st0₁₅.readU8 (args + TradeArgs.modeOff) =
          st0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) ∧
        st0₁₅.readU64 (args + TradeArgs.qtyOff) =
          st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2) ∧
        st0₁₅.readU64 (args + TradeArgs.execPriceOff) =
          (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0) ∧
        st0₁₅.slot = c.slot := by
      rw [hst0₁₅, hst0₁₄, hst0₁₃, hst0₁₂, hst0₁₁, hst0₁₀]
      first
      | (have h18 : 18 ≤ ix.size := h18Iff.mp hc
         have hEpEq : st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10) =
             byteArrayReadU64 ix 10 := hS ▸ serializeTx_ix_u64 c ms sg ix pid hB (by omega)
         have hA := args_block_readback st0₉ args
           (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) freshCtx
           (st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2))
           (st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10))
           (st0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) hArgsNoWrap
         simp only [h18, ↓reduceIte]
         exact ⟨hA.1, hA.2.1, hA.2.2.1.trans hEpEq, hA.2.2.2.trans hSlot9⟩)
      | (have hN18 : ¬ 18 ≤ ix.size := fun h => hc (h18Iff.mpr h)
         have hA := args_block_readback st0₉ args
           (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) freshCtx
           (st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 2))
           0 (st0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) hArgsNoWrap
         simp only [hN18, ↓reduceIte]
         exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.trans hSlot9⟩)
    have hEpLe : (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0) ≤ MAX_PRICE := by
      first
      | (have h18 : 18 ≤ ix.size := h18Iff.mp hc
         have hEpEq : st0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 10) =
             byteArrayReadU64 ix 10 := hS ▸ serializeTx_ix_u64 c ms sg ix pid hB (by omega)
         simp only [h18, ↓reduceIte]
         exact hEpEq ▸ hreq_1)
      | (have hN18 : ¬ 18 ≤ ix.size := fun h => hc (h18Iff.mpr h)
         simp only [hN18, ↓reduceIte]
         decide)
    obtain ⟨hMdLe, hQtyP, hGuards, hFr, hTr⟩ :=
      fin (fun x hx => hframe.mem x fun h => absurd (h.elim (fun lt => by omega) (by
      intro h2
      revert x
      foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ args]))
      (Nat.not_lt.mpr hx)) hstack.2 (by omega) hRb.2.2.2
      (hRb.1.trans hModeSt)
      (hRb.2.1.trans hQtySt)
      hRb.2.2.1
      (by
        with_reducible first
        | exact .inl hH
        | exact .inr ⟨hModeSt ▸ hc_2, hH⟩
        | exact .inr ⟨hModeSt ▸ hc_1, hH⟩)
    exact ⟨b, d, m, pL, pS, hIx10, hNe24,
      fun i hi => nd i (sel i hi).1 (sel i hi).2,
      fun i hi => wr i (sel i hi).1 (sel i hi).2,
      vpL, vpS, hd, sd, hm, sm, hpL, spL, hpS, spS,
      hMktDex, hPLDex, hPSDex, hPLOwn, hSigL, hPSAuth.1, hPSAuth.2,
      hMdLe, hQtyP, hEpLe, hGuards, hFr, hTr⟩

theorem tradeAuthSolvencyAndFrame_proved : TradeAuthSolvencyAndFrame := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨sPost, hRun⟩ := coreOk_true_iff.mp hOk
  have hH : handleTrade ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) S hPos
    rw [hOp] at hR
    exact handleTradeDsl_ok_imp_old S rfl (hR.symm.trans hRun)
  obtain ⟨b, d, m, pL, pS, hIx10, hNe24, nd, wr, vpL, vpS, hd, sd, hm, sm, hpL, spL, hpS, spS,
    hMDex, hPLDex, hPSDex, hPLOwn, hSigL, hPSOwn, hSigS, hMdLe, hQtyP, hEpLe, hGuards, hFrame, hTr⟩ :=
    trade_extract S hH
  have hLen : 6 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨pflL, _ | ⟨ownerL, _ | ⟨pflS, _ | ⟨ownerS, rest⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg ix =
      commitTx c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg sPost := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun]
  have hFunded : ExitViewAuto.ExistingFunded c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) := hLive
  have rb (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) {a : ChainAcct} (ha : c.accts (b.key i) = some a) :
      TxCommitFrame.SlotReadback b sPost i :=
    (TxCommitFrame.readback_of_header ⟨nd i hi, wr i hi⟩ (hFunded.slot (wr i hi) ha)
      (hdr_clean hFrame (nd i hi))).1
  have rb0 := rb 0 (by decide) hd
  have rb1 := rb 1 (by decide) hm
  have rb2 := rb 2 (by decide) hpL
  have rb4 := rb 4 (by decide) hpS
  let d' := (commitTx c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg sPost).acctOrEmpty dex.key
  let m' := (commitTx c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg sPost).acctOrEmpty mkt.key
  let pL' := (commitTx c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg sPost).acctOrEmpty pflL.key
  let pS' := (commitTx c (dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest) sg sPost).acctOrEmpty pflS.key
  have hDexPre : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hd ▸ Dex.readBytes_eq_read_pre b (nd 0 (by decide)) (slotFit b hd sd)
  have hMktPre : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hm ▸ Market.readBytes_eq_read_pre b (nd 1 (by decide)) (slotFit b hm sm)
  have hPLPre : PortfolioHeader.readBytes pL.data = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hpL ▸
      PortfolioHeader.readBytes_eq_read_pre b (nd 2 (by decide)) (slotFitPfl b hpL spL)
  have hPSPre : PortfolioHeader.readBytes pS.data = PortfolioHeader.read b.sPre (b.dataPtr 4) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hpS ▸
      PortfolioHeader.readBytes_eq_read_pre b (nd 4 (by decide)) (slotFitPfl b hpS spS)
  have hDexPost : Dex.readBytes d'.data = Dex.read sPost (b.dataPtr 0) :=
    rb0.readStruct (svm_codec Dex) (slotFit b hd sd)
  have hMktPost : Market.readBytes m'.data = Market.read sPost (b.dataPtr 1) :=
    rb1.readStruct (svm_codec Market) (slotFit b hm sm)
  have hPLPost : PortfolioHeader.readBytes pL'.data = PortfolioHeader.read sPost (b.dataPtr 2) :=
    rb2.readStruct (svm_codec PortfolioHeader) (slotFitPfl b hpL spL)
  have hPSPost : PortfolioHeader.readBytes pS'.data = PortfolioHeader.read sPost (b.dataPtr 4) :=
    rb4.readStruct (svm_codec PortfolioHeader) (slotFitPfl b hpS spS)
  have hDmBytes : DM trOk true true
      (Dex.readBytes d.data) (Dex.readBytes d'.data)
      (Market.readBytes m.data) (Market.readBytes m'.data) := by
    rw [hDexPre, hDexPost, hMktPre, hMktPost]
    exact hTr.dm
  have hSol := dm_to_dexSolvent hDmBytes (fun _ hk => hk)
  have hD0 : c.acctOrEmpty dex.key = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hM0 : c.acctOrEmpty mkt.key = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  have hPL0 : c.acctOrEmpty pflL.key = pL := AgaveAuto.acctOrEmpty_eq_of_lookup hpL
  have hPS0 : c.acctOrEmpty pflS.key = pS := AgaveAuto.acctOrEmpty_eq_of_lookup hpS
  have hPpL := hTr.pp true
  have hPpS := hTr.pp false
  have hPLId1 : (PortfolioHeader.readBytes pL'.data).magic = (PortfolioHeader.readBytes pL.data).magic := by
    rw [hPLPost, hPLPre]
    exact congrArg Prod.fst hPpL.id
  have hPLId2 : (PortfolioHeader.readBytes pL'.data).dex = (PortfolioHeader.readBytes pL.data).dex := by
    rw [hPLPost, hPLPre]
    exact congrArg Prod.snd hPpL.id
  have hPSId1 : (PortfolioHeader.readBytes pS'.data).magic = (PortfolioHeader.readBytes pS.data).magic := by
    rw [hPSPost, hPSPre]
    exact congrArg Prod.fst hPpS.id
  have hPSId2 : (PortfolioHeader.readBytes pS'.data).dex = (PortfolioHeader.readBytes pS.data).dex := by
    rw [hPSPost, hPSPre]
    exact congrArg Prod.snd hPpS.id
  have hPLSync : pflTotalsExact (c.acctOrEmpty pflL.key).data → pflTotalsExact pL'.data := by
    intro hEx
    rw [hPL0, pflTotalsExact_iff_pflExact] at hEx
    rw [pflTotalsExact_iff_pflExact, hPLPost]
    have hPreEx : PflExact (PortfolioHeader.read b.sPre (b.dataPtr 2))
        (legs b.sPre (b.dataPtr 2)) := by
      rw [← hPLPre]
      exact pflExact_congr (fun j hj => (readLegBytes_eq_read_pre b (nd 2 (by decide)) vpL hpL spL j hj).symm) hEx
    exact pflExact_congr (fun j hj => readLegBytes_eq_read_post b rb2 hpL spL j hj) (hPpL.locks hPreEx)
  have hPSSync : pflTotalsExact (c.acctOrEmpty pflS.key).data → pflTotalsExact pS'.data := by
    intro hEx
    rw [hPS0, pflTotalsExact_iff_pflExact] at hEx
    rw [pflTotalsExact_iff_pflExact, hPSPost]
    have hPreEx : PflExact (PortfolioHeader.read b.sPre (b.dataPtr 4))
        (legs b.sPre (b.dataPtr 4)) := by
      rw [← hPSPre]
      exact pflExact_congr (fun j hj => (readLegBytes_eq_read_pre b (nd 4 (by decide)) vpS hpS spS j hj).symm) hEx
    exact pflExact_congr (fun j hj => readLegBytes_eq_read_post b rb4 hpS spS j hj) (hPpS.locks hPreEx)
  have hGuardsPost : byteArrayRead ix 1 = 0 →
      tradeOpenGuards c.slot (Market.readBytes (c.acctOrEmpty mkt.key).data)
        (if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0)
        (PortfolioHeader.readBytes pL'.data) (PortfolioHeader.readBytes pS'.data) := by
    intro hm0
    rw [hM0, hPLPost, hPSPost]
    exact hGuards hm0
  exact ⟨dex, mkt, pflL, ownerL, pflS, ownerS, rest, d', m', pL', pS', rfl,
    hIx10, hNe24, hM0 ▸ hMDex, hPL0 ▸ hPLDex, hPS0 ▸ hPSDex,
    hPL0 ▸ hPLOwn, hSigL, hPS0 ▸ hPSOwn, hSigS,
    hMdLe, hQtyP, hEpLe,
    hExec ▸ rb0.lookup, hExec ▸ rb1.lookup, hExec ▸ rb2.lookup, hExec ▸ rb4.lookup,
    ⟨hD0 ▸ dm_to_dexIdentFrozen hDmBytes, hD0 ▸ hSol.1, hD0 ▸ hSol.2, hM0 ▸ dm_to_mktRulesFrozen hDmBytes⟩,
    ⟨hPL0 ▸ hPLId1, hPL0 ▸ hPLId2, hPLSync⟩,
    ⟨hPS0 ▸ hPSId1, hPS0 ▸ hPSId2, hPSSync⟩,
    hGuardsPost,
    fun k h0 h1 h2 h4 => hExec ▸ commitTx_eq_of_inDirtyDataSlots b hLive hFrame fun i _ hki => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | j, hj⟩
      · exact absurd hki.symm h0
      · exact absurd hki.symm h1
      · exact absurd hki.symm h2
      · simp
      · exact absurd hki.symm h4
      · simp
      · omega⟩

theorem tradeRejectsUnsignedOrAliased_proved : TradeRejectsUnsignedOrAliased := by
  intro c pid dex mkt pflL ownerL pflS ownerS rest sg ix ms S hPos hOp hBad
  refine coreFail_of_no_ok fun sPost hRun => ?_
  have hH : handleTrade ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) S hPos
    rw [hOp] at hR
    exact handleTradeDsl_ok_imp_old S rfl (hR.symm.trans hRun)
  rcases hBad with hNoL | hNoS | hEq | ⟨h18, hGt⟩
  · obtain ⟨_, hSigL, _, _, _⟩ := handleTrade_spec S hH
    exact hNoL hSigL
  · obtain ⟨_, _, hSigS, _, _⟩ := handleTrade_spec S hH
    exact hNoS hSigS
  · obtain ⟨_, _, _, _, hNe⟩ := handleTrade_spec S hH
    exact hNe hEq
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEpLe, _, _, _⟩ :=
      trade_extract S hH
    simp only [h18, ↓reduceIte] at hEpLe
    have h1 := UInt64.le_iff_toNat_le.mp hEpLe
    have h2 := UInt64.lt_iff_toNat_lt.mp hGt
    omega


/-! ### 4. Concrete Outer-Existential Non-Vacuity Witnesses (Ops 10 & 11) -/

private def wDexSolvent : ChainAcct :=
  ⟨wk 10, wk 1, 1, Percolator.Verify.PromiseCoreWindDownCranksFwd.wb 136
    [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58), (88, 10), (112, 10)], false⟩

private def wLiveSolvent : Chain :=
  WitnessAuto.mkChain 1
    [wDexSolvent, Percolator.Verify.PromiseCoreCranksFwd.wMkt 0,
     Percolator.Verify.PromiseCoreCranksFwd.wPfl 1 1 0]

private theorem wLiveSolvent_wire :
    Percolator.Verify.PromiseCoreCranksFwd.CrankWire wLiveSolvent (wk 1) (wk 10) (wk 11) (wk 12) 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

private theorem wLiveSolvent_fit :
    Percolator.Verify.PromiseCoreKernelFwd.SyncFits
      (Percolator.Verify.PromiseCoreCranksFwd.legOf wLiveSolvent (wk 12) 0)
      (Percolator.Verify.PromiseCoreCranksFwd.mktOf wLiveSolvent (wk 11))
      (Percolator.Verify.PromiseCoreCranksFwd.hdrOf wLiveSolvent (wk 12)) := by
  refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  rcases hb with rfl | rfl
  all_goals decide +kernel

private theorem wLiveSolvent_dexSolvent : dexSolvent (Dex.readBytes wDexSolvent.data) := by
  unfold dexSolvent
  decide +kernel

private theorem wLiveSolvent_pflTotalsExact :
    pflTotalsExact (Percolator.Verify.PromiseCoreCranksFwd.wPfl 1 1 0).data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun j hj hFlat => ?_⟩
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact absurd hFlat (by decide +kernel)
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact absurd hj (by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      omega)

theorem refreshLegSafetyAndFrameNV_proved : RefreshLegSafetyAndFrameNV := by
  let dex : Pubkey := wk 10
  let mkt : Pubkey := wk 11
  let pfl : Pubkey := wk 12
  let pid : Pubkey := wk 1
  have hS : LocalTxSetup wLiveSolvent (refreshLegMetas dex mkt pfl) [] refreshLegIx pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hFunded : ExitViewAuto.Funded wLiveSolvent (crankMetas dex mkt pfl) := by
    unfold ExitViewAuto.Funded
    decide +kernel
  have hLive : Live wLiveSolvent (refreshLegMetas dex mkt pfl) := hFunded.existing
  obtain ⟨t, _, _, hExit, _, _, hLand⟩ :=
    op10_refreshLeg_constructive (P := witPolicy)
      (ch := wLiveSolvent) (ix := refreshLegIx) hS hFunded (fun _ _ => ⟨trivial, id⟩)
      ⟨rfl, rfl⟩ wLiveSolvent_wire (.inl (by decide +kernel)) wLiveSolvent_fit
      ⟨by decide +kernel, fun _ _ => by decide +kernel⟩
  have hRun : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx wLiveSolvent (refreshLegMetas dex mkt pfl) [] refreshLegIx pid) = .ok () t := hExit.run
  have hOk : coreOk wLiveSolvent pid (refreshLegMetas dex mkt pfl) [] refreshLegIx = true :=
    coreOk_true_iff.mpr ⟨t, hRun⟩
  have hExec : runCore wLiveSolvent pid (refreshLegMetas dex mkt pfl) [] refreshLegIx =
      commitTx wLiveSolvent (refreshLegMetas dex mkt pfl) [] t := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun]
  obtain ⟨_, _, _, _, d', m', p', hMs, _, _, _, _, _, _, _, hd', hm', hp', hBook, hPflBook, _, _⟩ :=
    refreshLegSafetyAndFrame_proved wLiveSolvent pid (refreshLegMetas dex mkt pfl) [] refreshLegIx
      hS.bounds hLive (by decide) rfl hOk
  simp only [refreshLegMetas, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl⟩
  have hD0 : wLiveSolvent.accts dex = some wDexSolvent := rfl
  have hM0 : wLiveSolvent.accts mkt = some (Percolator.Verify.PromiseCoreCranksFwd.wMkt 0) := rfl
  have hP0 : wLiveSolvent.accts pfl = some (Percolator.Verify.PromiseCoreCranksFwd.wPfl 1 1 0) := rfl
  have hSlot' : (Impl.legAt p'.data 0).lastRefreshSlot = wLiveSolvent.slot := by
    have hPFound : (commitTx wLiveSolvent (crankMetas dex mkt pfl) [] t).accts pfl = some p' := hExec ▸ hp'
    have hEqL : Impl.legAt p'.data 0 = Percolator.Verify.PromiseCoreCranksFwd.legOf
        (commitTx wLiveSolvent (crankMetas dex mkt pfl) [] t) pfl 0 := by
      unfold Percolator.Verify.PromiseCoreCranksFwd.legOf
      rw [Chain.acctOrEmpty, hPFound]
      rfl
    have hLegEq : Percolator.Verify.PromiseCoreCranksFwd.legOf
        (commitTx wLiveSolvent (crankMetas dex mkt pfl) [] t) pfl 0 = _ := hLand.2.2.2
    rw [hEqL, hLegEq]
    have hRel (H : PortfolioHeader) (L : Leg) (M : Market) (slot nM nI : UInt64) (hs : L.side ≠ SIDE_FLAT) :
        (Percolator.Verify.PromiseCoreCranksFwd.released
          (Percolator.Verify.PromiseCoreKernelFwd.syncLeg H L M slot nM nI)).lastRefreshSlot = slot := by
      unfold Percolator.Verify.PromiseCoreCranksFwd.released
        Percolator.Verify.PromiseCoreKernelFwd.syncLeg Percolator.Core.Kernels.Specs.releasable
      rw [ite_eq_right (fun h => hs h.2.1)]
    have hSideNe : (Percolator.Verify.PromiseCoreCranksFwd.legOf wLiveSolvent pfl 0).side ≠ SIDE_FLAT := by
      decide +kernel
    exact hRel _ _ _ _ _ _ hSideNe
  have hD0Empty : wLiveSolvent.acctOrEmpty dex = wDexSolvent := rfl
  have hM0Empty : wLiveSolvent.acctOrEmpty mkt = Percolator.Verify.PromiseCoreCranksFwd.wMkt 0 := rfl
  have hP0Empty : wLiveSolvent.acctOrEmpty pfl = Percolator.Verify.PromiseCoreCranksFwd.wPfl 1 1 0 := rfl
  rw [hD0Empty, hM0Empty] at hBook
  rw [hP0Empty] at hPflBook
  exact ⟨wLiveSolvent, pid, dex, mkt, pfl,
    wDexSolvent,
    Percolator.Verify.PromiseCoreCranksFwd.wMkt 0,
    Percolator.Verify.PromiseCoreCranksFwd.wPfl 1 1 0,
    d', m', p', hS.bounds, hLive, by decide, rfl, hD0, hM0, hP0,
    wLiveSolvent_dexSolvent, wLiveSolvent_pflTotalsExact, by decide +kernel,
    hOk, hd', hm', hp', hSlot', hBook, hPflBook.2.2 wLiveSolvent_pflTotalsExact⟩

theorem refreshLegRejectsResolvedNV_proved : RefreshLegRejectsResolvedNV := by
  let dex : Pubkey := wk 10
  let mkt : Pubkey := wk 11
  let pfl : Pubkey := wk 12
  let pid : Pubkey := wk 1
  have hSBad : LocalTxSetup wLiveSolvent (refreshLegMetas dex mkt pfl) [] (refreshLegFlagIx 1) pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hRej := refreshLegRejectsResolved_proved wLiveSolvent pid
    ⟨dex, true⟩ ⟨mkt, true⟩ ⟨pfl, true⟩ [] [] (refreshLegFlagIx 1)
    hSBad.bounds (by decide) rfl (.inr ⟨by decide, by decide, by decide⟩)
  have hSGood : LocalTxSetup wLiveSolvent (refreshLegMetas dex mkt pfl) [] refreshLegIx pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hFunded : ExitViewAuto.Funded wLiveSolvent (crankMetas dex mkt pfl) := by
    unfold ExitViewAuto.Funded
    decide +kernel
  obtain ⟨t, _, _, hExit, _⟩ :=
    op10_refreshLeg_constructive (P := witPolicy)
      (ch := wLiveSolvent) (ix := refreshLegIx) hSGood hFunded (fun _ _ => ⟨trivial, id⟩)
      ⟨rfl, rfl⟩ wLiveSolvent_wire (.inl (by decide +kernel)) wLiveSolvent_fit
      ⟨by decide +kernel, fun _ _ => by decide +kernel⟩
  have hGood : coreOk wLiveSolvent pid (refreshLegMetas dex mkt pfl) [] refreshLegIx = true :=
    coreOk_true_iff.mpr ⟨t, hExit.run⟩
  exact ⟨wLiveSolvent, pid, dex, mkt, pfl, wDexSolvent, Percolator.Verify.PromiseCoreCranksFwd.wMkt 0,
    hSBad.bounds, by decide, rfl, rfl, wLiveSolvent_dexSolvent, rfl, by decide +kernel, hRej.1, hRej.2, hGood⟩

theorem tradeAuthSolvencyAndFrameNV_proved : TradeAuthSolvencyAndFrameNV := by
  let dex : Pubkey := wk 10
  let mkt : Pubkey := wk 11
  let pflL : Pubkey := wk 12
  let ownerL : Pubkey := wk 13
  let pflS : Pubkey := wk 14
  let ownerS : Pubkey := wk 15
  let pid : Pubkey := wk 1
  let c := Percolator.Verify.PromiseCoreKernelFwd.wChain
  let ix := Percolator.Verify.PromiseCoreKernelFwd.wIx
  have hS : LocalTxSetup c (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hFunded : ExitViewAuto.Funded c (tradeMetas dex mkt pflL ownerL pflS ownerS) := by
    unfold ExitViewAuto.Funded
    decide +kernel
  have hLive : Live c (tradeMetas dex mkt pflL ownerL pflS ownerS) := hFunded.existing
  obtain ⟨t, mk', hRun0, hMkFound, hOi', hLegs'⟩ := Percolator.Verify.PromiseCoreKernelFwd.partial_witness
  have hRun : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix pid) = .ok () t := hRun0
  have hOk : coreOk c pid (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix = true :=
    coreOk_true_iff.mpr ⟨t, hRun⟩
  have hExec : runCore c pid (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix =
      commitTx c (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] t := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun]
  obtain ⟨_, _, _, _, _, _, _, d', m', pL', pS', hMs, _, _, _, _, _, _, _, _, _, _, _, _,
    hd', hm', hpL', hpS', hBook, _, _, _, _⟩ :=
    tradeAuthSolvencyAndFrame_proved c pid (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix
      hS.bounds hLive (by decide) rfl hOk
  simp only [tradeMetas, List.cons.injEq] at hMs
  rcases hMs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmEq : m' = mk' := Option.some.inj ((hExec ▸ hm').symm.trans hMkFound)
  have hD0 : c.accts dex = some Percolator.Verify.PromiseCoreKernelFwd.wDex := rfl
  have hM0 : c.accts mkt = some Percolator.Verify.PromiseCoreKernelFwd.wMkt := rfl
  have hPL0 : c.accts pflL = some (Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2) := rfl
  have hPS0 : c.accts pflS = some (Percolator.Verify.PromiseCoreKernelFwd.wPfl 14 15 2 1) := rfl
  have hD0Empty : c.acctOrEmpty dex = Percolator.Verify.PromiseCoreKernelFwd.wDex := rfl
  have hM0Empty : c.acctOrEmpty mkt = Percolator.Verify.PromiseCoreKernelFwd.wMkt := rfl
  rw [hD0Empty, hM0Empty] at hBook
  exact ⟨c, pid, dex, mkt, pflL, ownerL, pflS, ownerS, ix,
    Percolator.Verify.PromiseCoreKernelFwd.wDex,
    Percolator.Verify.PromiseCoreKernelFwd.wMkt,
    Percolator.Verify.PromiseCoreKernelFwd.wPfl 12 13 1 2,
    Percolator.Verify.PromiseCoreKernelFwd.wPfl 14 15 2 1,
    d', m', pL', pS',
    hS.bounds, hLive, by decide, rfl, hD0, hM0, hPL0, hPS0,
    by decide +kernel, by decide +kernel,
    hOk, hd', hm', hpL', hpS', hmEq ▸ hOi', hmEq ▸ hLegs', hBook⟩

theorem tradeRejectsUnsignedOrAliasedNV_proved : TradeRejectsUnsignedOrAliasedNV := by
  let dex : Pubkey := wk 10
  let mkt : Pubkey := wk 11
  let pflL : Pubkey := wk 12
  let ownerL : Pubkey := wk 13
  let pflS : Pubkey := wk 14
  let ownerS : Pubkey := wk 15
  let pid : Pubkey := wk 1
  let c := Percolator.Verify.PromiseCoreKernelFwd.wChain
  let ix := Percolator.Verify.PromiseCoreKernelFwd.wIx
  have hSBad : LocalTxSetup c (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL] ix pid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hNotMem : ownerS ∉ [ownerL] := by decide
  have hRej := tradeRejectsUnsignedOrAliased_proved c pid
    ⟨dex, true⟩ ⟨mkt, true⟩ ⟨pflL, true⟩
    ⟨ownerL, false⟩ ⟨pflS, true⟩ ⟨ownerS, false⟩ [] [ownerL] ix
    hSBad.bounds (by decide) rfl (.inr (.inl hNotMem))
  obtain ⟨t, _, hRun, _, _, _⟩ := Percolator.Verify.PromiseCoreKernelFwd.partial_witness
  have hGood : coreOk c pid (tradeMetas dex mkt pflL ownerL pflS ownerS) [ownerL, ownerS] ix = true :=
    coreOk_true_iff.mpr ⟨t, hRun⟩
  exact ⟨c, pid, dex, mkt, pflL, ownerL, pflS, ownerS, ix,
    hSBad.bounds, by decide, rfl, hNotMem, hRej.1, hRej.2, hGood⟩


end Percolator.Core.Proofs
