import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.WithdrawNV

Concrete outer-existential non-vacuity witnesses (`*NV`) for Core Op 7 (`IxOp.withdrawCollateral`,
flat + active 1-leg portfolio at `mmBps = 2800` + unsigned rejection).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedChainComposition

private theorem u64_ofNat_small (n : Nat) (hn : n ≤ 255) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    change n < 2 ^ 64
    omega)]

/-! ### 5. Concrete Outer-Existential Non-Vacuity Witnesses (Op 7: Flat + Active 1-Leg + Unsigned) -/

private abbrev witPid7 : Pubkey := Core.Abi.abiVaultPid
private abbrev witDex7 : Pubkey := Core.Abi.abiDexKey
private abbrev witVault7 : Pubkey := Core.Abi.abiVaultKey
private abbrev witPfl7 : Pubkey := Core.Abi.abiWPflKey
private abbrev witOwner7 : Pubkey := Core.Abi.abiWOwnerKey
private abbrev witDest7 : Pubkey := Core.Abi.abiWDestKey
private abbrev witMint7 : Pubkey := Core.Abi.abiWMintKey
private abbrev witMkt7 : Pubkey := Core.Abi.abiWMktKey

private abbrev openDexAcct : ChainAcct := Core.Abi.openDexAcct
private abbrev openPflAcct : ChainAcct := Core.Abi.openPflAcct
private abbrev openMktAcct : ChainAcct := Core.Abi.mkOpenMktAcct
private abbrev openVaultAcct : ChainAcct := Core.Abi.openVaultAcct
private abbrev openDestAcct : ChainAcct := Core.Abi.openDestAcct
private abbrev openMintAcct : ChainAcct := Core.Abi.abiMintAcct

private def openChain : Chain := WitnessAuto.mkChain 1 Core.Abi.openWithdrawAccts

private def openMetas : List TxAccMeta :=
  Impl.withdrawMetas witDex7 witPfl7 witOwner7 witDest7 witMint7 witVault7 splTokenProgId [witMkt7]

private theorem open_lookups :
    openChain.accts witDex7 = some openDexAcct ∧
    openChain.accts witPfl7 = some openPflAcct ∧
    openChain.accts witMkt7 = some openMktAcct ∧
    openChain.accts witVault7 = some openVaultAcct ∧
    openChain.accts witDest7 = some openDestAcct ∧
    openChain.accts witMint7 = some openMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem open_localSetup :
    LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7 :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem open_vaultLive : VaultLive openChain openMetas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : openVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : openDestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

private theorem open_data_props :
    openDexAcct.data.size = Dex.size.toNat ∧
    openPflAcct.data.size = PflOff.size.toNat ∧
    openMktAcct.data.size = Market.size.toNat ∧
    (Dex.readBytes openDexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes openDexAcct.data).quoteMint = witMint7 ∧
    (Dex.readBytes openDexAcct.data).vaultPda = witVault7 ∧
    (Dex.readBytes openDexAcct.data).decimals = 6 ∧
    (Dex.readBytes openDexAcct.data).vaultBump = 255 ∧
    (Dex.readBytes openDexAcct.data).totalCapital = 1_000_000 ∧
    (Dex.readBytes openDexAcct.data).vaultBalance = 1_000_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes openPflAcct.data).dex = witDex7 ∧
    (PortfolioHeader.readBytes openPflAcct.data).owner = witOwner7 ∧
    (PortfolioHeader.readBytes openPflAcct.data).capital = 300_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalLockedMm = 280_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 ∧
    (Market.readBytes openMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes openMktAcct.data).markPrice = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes openMktAcct.data).imBps = 5000 ∧
    (Market.readBytes openMktAcct.data).mmBps = 2800 ∧
    (Market.readBytes openMktAcct.data).oiLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).rawBasisLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).kLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).minMm = 100 ∧
    isOpenLeg (legAt openPflAcct.data 0) = true ∧
    (legAt openPflAcct.data 0).market = witMkt7 ∧
    (legAt openPflAcct.data 0).active = 1 ∧
    (legAt openPflAcct.data 0).side = SIDE_LONG ∧
    (legAt openPflAcct.data 0).bankruptMark = 0 ∧
    (legAt openPflAcct.data 0).postOracle = 1 ∧
    (legAt openPflAcct.data 0).rawBasis = 1_000_000 ∧
    (legAt openPflAcct.data 0).entryK = 1_000_000 ∧
    (legAt openPflAcct.data 0).cachedMm = 280_000 ∧
    (legAt openPflAcct.data 0).cachedIm = 500_000 ∧
    (legAt openPflAcct.data 0).lastRefreshSlot = 1 ∧
    (legAt openPflAcct.data 0).lockedMm = 280_000 ∧
    (∀ j : Fin 7, (legAt openPflAcct.data (j.val + 1)).active = 0) := by
  decide +kernel

private theorem open_im_props :
    sumOpenCachedIm openPflAcct.data = 500_000 ∧
    sumOpenExpIm openChain openPflAcct.data = 500_000 := by
  decide +kernel

private theorem open_mulDivCeil_small (a b d q : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNz : a ≠ 0 ∧ b ≠ 0) (hSmall : a ||| b ≤ 4294967295)
    (hMul : a.toNat * b.toNat = q.toNat * d.toNat) (hRem : a * b % d = 0) :
    LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s := by
  unfold LeanSVM.Math.mulDiv64Ceil
  have hdB : (d != 0) = true := bne_iff_ne.mpr hd
  rw [bind_ok (require_succeeds _ _ _ hdB)]
  have hZ : (a == 0 || b == 0) = false := by
    simp [beq_false_of_ne hNz.1, beq_false_of_ne hNz.2]
  rw [ite_eq_right (by simp [hZ])]
  have hDiv : a.toNat * b.toNat / d.toNat = q.toNat := by
    rw [hMul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz))]
  have hMd : LeanSVM.Math.mulDiv64 a b d s = .ok q s :=
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz), hDiv.symm, rfl⟩
  rw [bind_ok hMd, ite_eq_left hSmall, ite_eq_left (beq_iff_eq.mpr hRem)]
  rfl

private theorem open_checkFresh_ok
    (S : LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) :
    ∀ st : SvmState, MemStackOr S.slots.sPre st (fun _ => False) →
      st.readU64 (st.stackSp + FreshCtx.progIdOff) = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9 →
      st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
        (if UInt64.ofNat (S.slots.specs.length - 7) > 0 then S.slots.slotPtr 7 else 0) →
      st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (S.slots.specs.length - 7) →
      checkAllLegsFreshLoop (AccountView.dataPtr (S.slots.slotPtr 1)) st.stackSp S.slots.sPre.slot 0 true st =
        .ok () st := by
  intro st hMem hPid hArr hNArr hTrSt hTrCnt
  have hF1 := S.facts 1 (by decide)
  have hF7 := S.facts 7 (by decide)
  have hP := open_data_props
  have hA1 : S.slots.acct ⟨1, by decide⟩ = openPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup open_lookups.2.1
  have hA7 : S.slots.acct ⟨7, by decide⟩ = openMktAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup open_lookups.2.2.1
  have hFit1 : PflOff.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size :=
    hA1 ▸ Nat.le_of_eq hP.2.1.symm
  have hFit7 : Market.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size :=
    hA7 ▸ Nat.le_of_eq hP.2.2.1.symm
  have hSlot : S.slots.sPre.slot = 1 := rfl
  have hLen7 : S.slots.specs.length - 7 = 1 := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hLegRd (j : Nat) (hj : j < MAX_LEGS.toNat) :
      Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) = legAt openPflAcct.data j := by
    have hPre := (portfolioLayout.readBytes_pre S.slots (i := ⟨1, by decide⟩) (S.nonDup ⟨1, by decide⟩) hFit1).2.1 j hj
    have hSp := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid (hF1.spanValid hFit1))
      (idx := UInt64.ofNat j) (by
        have hM : MAX_LEGS.toNat = 8 := rfl
        rw [u64_ofNat_small j (by omega)]
        exact hj)
    have hEqSt : Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) =
        Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) :=
      Leg.read_eq_of_mem_agree hSp fun x hx =>
        (hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSp.1 hx.1), id⟩)).symm
    exact hEqSt.trans (hA1 ▸ hPre.symm)
  have hMktRd : Market.read st (S.slots.dataPtr 7) = Market.readBytes openMktAcct.data := by
    have hSp := hF7.spanValid hFit7
    have hEqSt : Market.read st (S.slots.dataPtr 7) = Market.read S.slots.sPre (S.slots.dataPtr 7) :=
      Market.read_eq_of_mem_agree hSp fun x hx =>
        (hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSp.1 hx.1), id⟩)).symm
    exact hEqSt.trans (hA7 ▸ hF7.readStruct (svm_codec Market) hFit7)
  have hIdleTail : ∀ j : UInt64, 1 ≤ j →
      checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp 1 j true st = .ok () st := by
    intro j hj
    have hGen : ∀ k : Nat, k ≤ 7 →
        checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp 1 (UInt64.ofNat (8 - k)) true st = .ok () st := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [checkAllLegsFreshLoop, dite_eq_left (by decide)]
        rfl
      | succ k' ih =>
        intro hk
        have hLt8 : 8 - (k' + 1) < 8 := by omega
        have hGe1 : 1 ≤ 8 - (k' + 1) := by omega
        have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
          intro h
          have := UInt64.le_iff_toNat_le.mp h
          rw [u64_ofNat_small _ (by omega)] at this
          have : MAX_LEGS.toNat = 8 := rfl
          omega
        rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
        have hAct0 : (Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1))))).active = 0 := by
          rw [hLegRd _ hLt8]
          have hIdx : 8 - (k' + 1) = (7 - k' - 1) + 1 := by omega
          rw [hIdx]
          exact hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨7 - k' - 1, by omega⟩
        have hGetAct : Leg.get_active (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1)))) st = .ok 0 st := by
          change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1))))).active st = _
          rw [hAct0]
        rw [bind_ok hGetAct, ite_eq_right (by decide)]
        have hNextIdx : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_toNat_noWrap (by
            rw [u64_ofNat_small _ (by omega)]
            change _ + 1 < 2 ^ 64
            omega)]
          rw [u64_ofNat_small _ (by omega), u64_ofNat_small _ (by omega)]
          change 8 - (k' + 1) + 1 = 8 - k'
          omega
        rw [hNextIdx]
        exact ih (by omega)
    by_cases hGe8 : j ≥ MAX_LEGS
    · rw [checkAllLegsFreshLoop, dite_eq_left hGe8]
      rfl
    · have hjLt : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGe8)
      have hjGe : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj
      have hEqJ : UInt64.ofNat (8 - (8 - j.toNat)) = j := by
        apply UInt64.toNat_inj.mp
        rw [u64_ofNat_small _ (by omega)]
        omega
      rw [← hEqJ]
      exact hGen (8 - j.toNat) (by omega)
  change checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp S.slots.sPre.slot 0 true st = .ok () st
  rw [hSlot, checkAllLegsFreshLoop, dite_eq_right (by decide)]
  have hLeg0 : Leg.read st (legPtrAt (S.slots.dataPtr 1) 0) = legAt openPflAcct.data 0 := hLegRd 0 (by decide)
  have hGetAct0 : Leg.get_active (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).active st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetSide0 : Leg.get_side (legPtrAt (S.slots.dataPtr 1) 0) st = .ok SIDE_LONG st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).side st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetSlot0 : Leg.get_lastRefreshSlot (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).lastRefreshSlot st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetBk0 : Leg.get_bankruptMark (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 0 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).bankruptMark st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetLm0 : Leg.get_lockedMm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 280_000 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).lockedMm st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetCm0 : Leg.get_cachedMm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 280_000 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).cachedMm st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [bind_ok hGetAct0, ite_eq_left (by decide), bind_ok hGetSide0, ite_eq_left (by decide),
    bind_ok hGetSlot0, bind_ok (require_succeeds _ _ _ (by decide)), ite_eq_left rfl,
    bind_ok hGetBk0, bind_ok hGetLm0, bind_ok hGetCm0,
    bind_ok (require_succeeds _ _ _ (by decide))]
  by_cases hSpZ : (st.stackSp != 0) = true
  · rw [ite_eq_left hSpZ]
    have hVmf : verifyLegMktFresh (S.slots.dataPtr 1) (legPtrAt (S.slots.dataPtr 1) 0) st.stackSp 1 true st =
        .ok () st := by
      unfold verifyLegMktFresh
      have hG0 : FreshCtx.get_progId st.stackSp st = .ok (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.progIdOff)) st = _
        rw [hPid]
      have hG1 : FreshCtx.get_mktArr st.stackSp st = .ok 0 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.mktArrOff)) st = _
        rw [hArr]
      have hG2 : FreshCtx.get_nArr st.stackSp st = .ok 0 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.nArrOff)) st = _
        rw [hNArr]
      have hG3 : FreshCtx.get_trailStart st.stackSp st = .ok (S.slots.slotPtr 7) st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.trailStartOff)) st = _
        rw [hTrSt, hLen7]
        rfl
      have hG4 : FreshCtx.get_trailCnt st.stackSp st = .ok 1 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.trailCntOff)) st = _
        rw [hTrCnt, hLen7]
        rfl
      rw [bind_ok hG0, bind_ok hG1, bind_ok hG2, bind_ok hG3, bind_ok hG4,
        ite_eq_right (by decide), pure_bind]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hInf7 := S.slots.slot_info (i := ⟨7, by decide⟩) (S.nonDup ⟨7, by decide⟩)
      dsimp only at hInf7
      have hSt7Mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = S.slots.sPre.mem x := fun x hx =>
        hMem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)
      have hMark7 : st.readU8 (S.slots.slotPtr 7) = ABI.nonDupMarker := by
        have hLo : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 7).toNat :=
          Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hInf7.1
        change st.mem (S.slots.slotPtr 7) = _
        rw [hSt7Mem _ hLo]
        exact hF7.marker
      have hKey7 : accKey st (S.slots.slotPtr 7) = witMkt7 := by
        have hEqK : accKey st (S.slots.slotPtr 7) = accKey S.slots.sPre (S.slots.slotPtr 7) := by
          unfold accKey
          have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd8 : (AccountView.keyPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 8 :=
            u64_add_toNat_noWrap (by omega)
          have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        exact hEqK.trans hF7.key
      have hLegMkt : readPubkey st (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) = witMkt7 := by
        change (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).market = witMkt7
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hFind7 : findMktInTrailLoop (S.slots.slotPtr 7) (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) 1 st =
          .ok (S.slots.slotPtr 7) st := by
        rw [findMktInTrailLoop, dite_eq_left (by decide)]
        have hLd : rawLoadU8 (S.slots.slotPtr 7) st = .ok ABI.nonDupMarker st := by
          change SvmStep.ok (st.readU8 (S.slots.slotPtr 7)) st = _
          rw [hMark7]
        have hPeq : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 7))
            (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) st = .ok true st :=
          (pubkeyEq_ok_iff ..).mpr ⟨by
            have hK : readPubkey st (AccountView.keyPtr (S.slots.slotPtr 7)) = witMkt7 := hKey7
            rw [hK, hLegMkt]
            rfl, rfl⟩
        rw [bind_ok hLd, ite_eq_left (by decide), bind_ok hPeq, ite_eq_left rfl]
        rfl
      have hSlot7Ne0 : S.slots.slotPtr 7 ≠ 0 := by
        intro hz
        have h0 := hInf7.1
        rw [hz] at h0
        exact (by decide : ¬ ACC_MEM_LO.toNat ≤ (0 : UInt64).toNat) h0
      rw [bind_ok hFind7, bind_ok (require_succeeds _ _ _ (bne_iff_ne.mpr hSlot7Ne0))]
      unfold verifyLegFreshAgainstMkt
      have hOwn7 : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 7)) =
          readPubkey st (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) := by
        have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
        have hAdd40 : (AccountView.ownerPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 40 :=
          u64_add_toNat_noWrap (by omega)
        have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hEqO : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 7)) =
            readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 7)) := by
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        have hEqP : readPubkey st (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) =
            readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) := by
          have hProgNW := S.slots.validInput.noWrap
          have hAft : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs :=
            S.slots.validInput.accPtr_toNat (Nat.le_refl S.slots.specs.length)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have h9 : (9 : UInt64).toNat = 9 := rfl
          have hIx9 : (UInt64.ofNat (withdrawIx 40_000).size).toNat = 9 := by decide
          have hAdd1 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat =
              (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hAdd2 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9).toNat =
              (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + 9 :=
            (u64_add_toNat_noWrap (by omega)).trans (by omega)
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        have hPidEq : readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = witPid7 :=
          S.slots.lift_progId
        exact (hEqO.trans (hF7.owner.trans (by
          rw [hA7]
          rfl))).trans (hPidEq.symm.trans hEqP.symm)
      have hDl7 : st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) = Market.size := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hAdd80 : (S.slots.slotPtr 7 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 7).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hEqD : st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) := by
          refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        exact hEqD.trans (hF7.dataLen.trans (by
          rw [hA7, hP.2.2.1]
          rfl))
      have hMag7 : Market.get_magic (S.slots.dataPtr 7) st = .ok MAGIC_MARKET st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).magic st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hKLong7 : loadU64 (S.slots.dataPtr 7) Market.kLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).kLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hEntK0 : Leg.get_entryK (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1_000_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).entryK st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hLastOrac7 : Market.get_lastOracleSlot (S.slots.dataPtr 7) st = .ok 1 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).lastOracleSlot st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hPostOrac0 : Leg.get_postOracle (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).postOracle st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hRawB0 : Leg.get_rawBasis (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1_000_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).rawBasis st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hOiL7 : loadU64 (S.slots.dataPtr 7) Market.oiLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).oiLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hRawL7 : loadU64 (S.slots.dataPtr 7) Market.rawBasisLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).rawBasisLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMarkP7 : Market.get_markPrice (S.slots.dataPtr 7) st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).markPrice st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMmBps7 : Market.get_mmBps (S.slots.dataPtr 7) st = .ok 2800 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).mmBps st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMinMm7 : Market.get_minMm (S.slots.dataPtr 7) st = .ok 100 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).minMm st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hImBps7 : Market.get_imBps (S.slots.dataPtr 7) st = .ok 5000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).imBps st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hGetCi0 : Leg.get_cachedIm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 500_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).cachedIm st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hEff0 : effQtyCeil 1_000_000 1_000_000 1_000_000 st = .ok 1_000_000 st := by
        unfold effQtyCeil
        rfl
      have hMdNot : LeanSVM.Math.mulDiv64Ceil 1_000_000 1_000_000 POS_SCALE st = .ok 1_000_000 st :=
        open_mulDivCeil_small 1_000_000 1_000_000 POS_SCALE 1_000_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hMdMm : LeanSVM.Math.mulDiv64Ceil 1_000_000 2800 BPS_DEN st = .ok 280_000 st :=
        open_mulDivCeil_small 1_000_000 2800 BPS_DEN 280_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hMdIm : LeanSVM.Math.mulDiv64Ceil 1_000_000 5000 BPS_DEN st = .ok 500_000 st :=
        open_mulDivCeil_small 1_000_000 5000 BPS_DEN 500_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hCompMm : computeMarginWithAdlFloor 1_000_000 1_000_000 1_000_000 1_000_000 2800 100 st =
          .ok 280_000 st := by
        have hReq : computeMarginReq 1_000_000 1_000_000 2800 st = .ok 280_000 st := by
          unfold computeMarginReq
          rw [ite_eq_right (by decide), bind_ok hMdNot]
          exact hMdMm
        unfold computeMarginWithAdlFloor adlDustMargin
        rw [ite_eq_right (by decide), bind_ok hReq, ite_eq_left (by decide),
          bind_ok (checkedAdd64_succeeds _ _ st (by decide)), ite_eq_right (by decide)]
        rfl
      have hCompIm : computeMarginWithAdlFloor 1_000_000 1_000_000 1_000_000 1_000_000 5000 100 st =
          .ok 500_000 st := by
        have hReq : computeMarginReq 1_000_000 1_000_000 5000 st = .ok 500_000 st := by
          unfold computeMarginReq
          rw [ite_eq_right (by decide), bind_ok hMdNot]
          exact hMdIm
        unfold computeMarginWithAdlFloor adlDustMargin
        rw [ite_eq_right (by decide), bind_ok hReq, ite_eq_left (by decide),
          bind_ok (checkedAdd64_succeeds _ _ st (by decide)), ite_eq_right (by decide)]
        rfl
      have hData7 : AccountView.dataPtr (S.slots.slotPtr 7) = S.slots.dataPtr 7 := rfl
      rw [hData7, bind_ok (fwd_requireKeyEq _ _ _ _ hOwn7).run,
        bind_ok (show AccountView.dataLen (S.slots.slotPtr 7) st = .ok Market.size st from by
          change SvmStep.ok (st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset)) st = _
          rw [hDl7]),
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hMag7, bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hGetSide0, ite_eq_left (by decide), bind_ok hKLong7, bind_ok hEntK0,
        bind_ok hGetBk0, ite_eq_left (by decide), bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hLastOrac7, bind_ok hPostOrac0,
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hRawB0, ite_eq_left (by decide), bind_ok hOiL7, ite_eq_left (by decide), bind_ok hRawL7,
        bind_ok hMarkP7, bind_ok hMmBps7, bind_ok hMinMm7, bind_ok hImBps7,
        bind_ok hEff0, bind_ok hCompMm, bind_ok hGetCm0,
        bind_ok (require_succeeds _ _ _ (by decide)),
        ite_eq_left rfl, bind_ok hCompIm, bind_ok hGetCi0,
        require_succeeds _ _ _ (by decide)]
    dsimp only
    rw [bind_ok hVmf]
    exact hIdleTail 1 (by decide)
  · rw [ite_eq_right hSpZ]
    exact hIdleTail 1 (by decide)

private theorem open_dispatch_ok_of
    (S : LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := by
  have hP := open_data_props
  have hL := open_lookups
  have hA0 : S.slots.acct ⟨0, by decide⟩ = openDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = openPflAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openDestAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = openMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hF0 := S.facts 0 (by decide)
  have hF1 := S.facts 1 (by decide)
  have hF2 := S.facts 2 (by decide)
  have hF3 := S.facts 3 (by decide)
  have hF4 := S.facts 4 (by decide)
  have hF5 := S.facts 5 (by decide)
  have hF6 := S.facts 6 (by decide)
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes openDexAcct.data :=
    hA0 ▸ hF0.readStruct (svm_codec Dex) (hA0 ▸ Nat.le_of_eq hP.1.symm)
  have hRdP : PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1) = PortfolioHeader.readBytes openPflAcct.data :=
    hA1 ▸ hF1.readStruct (svm_codec PortfolioHeader) (hA1 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hP.2.1.symm))
  have hIxLen : (withdrawIx 40_000).size = 9 := rfl
  have hIxWord : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  have hIxTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) = IxOp.withdrawCollateral := by
    have hR := S.ixByte 0 (by decide)
    rw [u64_add_0] at hR
    exact hR.trans (by decide)
  have hChecks : Percolator.Verify.PromiseCoreDebitFwd.CollatChecks S.slots.sPre S.slots.specs :=
    { valid := by
        have hV := S.slots.validInput
        rw [hIxLen] at hV
        exact hV
      len := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        decide
      nd := fun j hj => by
        have hLen8 : openMetas.length = 8 := rfl
        exact S.slots.hNonDup ⟨j, by omega⟩ (S.nonDup ⟨j, by omega⟩)
      signer := hF2.signer_ne (List.mem_singleton_self _)
      writable := fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hF0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl)
        · exact hF1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl)
      owned := fun j hj => by
        have hPid : readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = witPid7 :=
          S.slots.lift_progId
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact (hF0.owner.trans (by
            rw [hA0]
            rfl)).trans hPid.symm
        · exact (hF1.owner.trans (by
            rw [hA1]
            rfl)).trans hPid.symm
      dexSize := hF0.dataLen.trans (by
        rw [hA0, hP.1]
        rfl)
      dexMagic := (congrArg Dex.magic hRdD).trans hP.2.2.2.1
      pflSize := hF1.dataLen.trans (by
        rw [hA1, hP.2.1]
        rfl)
      pflMagic := (congrArg _ (u64_add_0 _)).symm.trans
        ((congrArg PortfolioHeader.magic hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.1)
      dex := hF0.key.trans ((congrArg PortfolioHeader.dex hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.1).symm
      owner := hF2.key.trans ((congrArg PortfolioHeader.owner hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.1).symm
      token := hF6.key
      mint := hF4.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.2.2.2.2.1).symm
      vault := hF5.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.2.2.2.2.2.1).symm
      mintOwner := hF4.owner.trans (by
        rw [hA4]
        rfl)
      vaultOwner := hF5.owner.trans (by
        rw [hA5]
        rfl)
      distinct := fun hEq => (by decide +kernel : witDest7 ≠ witVault7) ((hF3.key.symm.trans hEq).trans hF5.key)
      positive := by
        rw [hIxWord]
        decide
      capital := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      totCapFit := by
        change ((PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital -
          S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1)).toNat +
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalLockedMm.toNat < 2 ^ 64
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      margin := by
        change (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalIm ≤
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital -
            S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) +
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalLockedMm
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      totalCap := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (Dex.read S.slots.sPre (S.slots.dataPtr 0)).totalCapital
        rw [hIxWord, hRdD, hP.2.2.2.2.2.2.2.2.1]
        decide
      balance := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (Dex.read S.slots.sPre (S.slots.dataPtr 0)).vaultBalance
        rw [hIxWord, hRdD, hP.2.2.2.2.2.2.2.2.2.1]
        decide
      fresh := open_checkFresh_ok S }
  have hDisp := Percolator.Verify.PromiseCoreDebitFwd.dispatch_collat hChecks.valid hIxTag
  have hSp0 : S.slots.sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime ..).1
  obtain ⟨base, hBaseStack, hBasePlain, hBaseRoom, hReach⟩ :=
    Percolator.Verify.PromiseCoreDebitFwd.collat_reaches_transfer hChecks hSp0
  have hSplR : SplTransferFacts openVaultAcct openMintAcct openDestAcct witMint7 witVault7 40_000 6 := by
    constructor
    all_goals decide +kernel
  have hI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
      rw [hA5, hA4, hA3]
      exact hSplR)
  have hStagedFrame : MemStackOr S.slots.sPre
      (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
    have hW1 : MemStackOr S.slots.sPre base (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
      hBaseStack.weaken fun _ h => False.elim h
    have own (k : Nat) (hk : k < openMetas.length)
        (hd : (⟨k, hk⟩ : Fin openMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
        (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨k, hk⟩).data.size) (v : UInt64) {u : SvmState}
        (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
        MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) v)
          (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
      hu.trans_same ((memStackOr_writeU64 v ((S.facts k hk).field fit).2.1).weaken
        (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨k, hk⟩) hd rfl (off := off) (w := 8)
          (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
    unfold Percolator.Verify.PromiseCoreDebitFwd.collatStaged
    exact own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
      rw [hA0, hP.1]
      decide) _
      (own 0 (by decide) (by simp) Dex.totalCapitalOff (by
        rw [hA0, hP.1]
        decide) _
        (own 1 (by decide) (by simp) PortfolioHeader.capitalOff (by
          rw [hA1, hP.2.1]
          decide) _ hW1))
  have hStagedEq : Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs =
      { S.slots.sPre with
        mem := (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs).mem,
        stackSp := base.stackSp } := by
    unfold Percolator.Verify.PromiseCoreDebitFwd.collatStaged
    rw [hBasePlain]
    rfl
  have hJ := transferInputs_after S hI
    (by
      rw [hA5]
      rfl)
    (by
      rw [hA3]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (AccountView.keyPtr (S.slots.slotPtr 0)) = witDex7 :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans hF0.key
  have hAuth : accKey (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (S.slots.slotPtr 5) = witVault7 :=
    key_after S hStagedFrame (i := ⟨5, by decide⟩) (by simp)
  have hCaller : (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs).callerProgramId =
      pubkeyToBytes witPid7 := congrArg SvmState.callerProgramId hStagedEq
  have hRoomStaged : MathSpecs.StackRoom (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs) 449 :=
    hBaseRoom
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ hRoomStaged (inAccMem_iff_spanValid.mpr hF0.keySpan)
    (hCaller ▸ (rfl : (pubkeyToBytes witPid7).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hDec : S.slots.sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.decimalsOff) = 6 := by
    have h1 := hF0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.1]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hBump :
      S.slots.sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultBumpOff) = 255 := by
    have h1 := hF0.readU8 Dex.vaultBumpOff (by
      rw [hA0, hP.1]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  refine ⟨u, ?_⟩
  rw [hDisp, hReach, hIxWord, hDec, hBump]
  exact hCpiRun.run

private theorem open_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) = .ok () t :=
  open_dispatch_ok_of open_localSetup

private theorem mk_im_nv {c : Chain} {pid dex pfl owner destTok mint vault mkt : Pubkey}
    {d0 p0 m0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt])
      [owner] (withdrawIx amt) pid)
    (hLive : VaultLive c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]))
    (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < (withdrawIx amt).size)
    (hOp : byteArrayRead (withdrawIx amt) 0 = IxOp.withdrawCollateral)
    (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLp : c.accts pfl = some p0) (hLm : c.accts mkt = some m0)
    (hMmGe : 2800 ≤ (Market.readBytes m0.data).mmBps.toNat)
    (hOpen0 : isOpenLeg (legAt p0.data 0) = true)
    (hMkt0 : (legAt p0.data 0).market = mkt)
    (hSumPos : 0 < sumOpenExpIm c p0.data)
    (hExact : pflTotalsExact p0.data)
    (hFinalPre : sumOpenExpIm c p0.data ≤
      ((PortfolioHeader.readBytes p0.data).capital - amt).toNat +
      (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat)
    (hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt])
        [owner] (withdrawIx amt) pid) = .ok () t) :
    WithdrawCollateralIMAtCurrentMarksNV := by
  let ms := Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
  let ix := withdrawIx amt
  obtain ⟨t, hEq⟩ := hDisp
  have hOk : coreOk c pid ms [owner] ix = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  obtain ⟨dex', pfl', owner', destTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, _, _, _, hpFound, ⟨hpRead, _⟩, _⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms [owner] ix hS hLive hNe22 hPos hOp hOk
  have hMsEq : ms = ⟨dex, true⟩ :: ⟨pfl, true⟩ :: ⟨owner, false⟩ :: ⟨destTok, true⟩ ::
      ⟨mint, false⟩ :: ⟨vault, true⟩ :: ⟨splTokenProgId, false⟩ :: [⟨mkt, false⟩] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hPflEq : c.acctOrEmpty pfl = p0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLp
  have hFinal : sumOpenExpIm c p0.data ≤
      (PortfolioHeader.readBytes p'.data).capital.toNat +
      (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat := by
    dsimp only at hpRead
    rw [hpRead, hPflEq, hAmtRead]
    exact hFinalPre
  exact ⟨c, pid, dex, pfl, owner, destTok, mint, vault, mkt, d0, p0, m0, p', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLp, hLm, hMmGe, hOpen0, hMkt0,
    hSumPos, hExact, hOk, hpFound, hFinal⟩

private theorem openPflAcct_pflTotalsExact : pflTotalsExact openPflAcct.data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_⟩
  dsimp only
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hf
    exact absurd hf (by decide +kernel)
  all_goals
    intro _
    decide +kernel

theorem withdrawCollateralIMAtCurrentMarksNV_proved : WithdrawCollateralIMAtCurrentMarksNV :=
  mk_im_nv open_localSetup open_vaultLive (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) open_lookups.1 open_lookups.2.1 open_lookups.2.2.1
    (by
      rw [open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by
      rw [open_im_props.2]
      decide)
    openPflAcct_pflTotalsExact
    (by
      rw [open_im_props.2, open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    open_dispatch_ok

theorem withdrawCollateralRejectsUnsignedNV_proved : WithdrawCollateralRejectsUnsignedNV := by
  let ms := openMetas
  have hS : LocalTxSetup openChain ms [] (withdrawIx 40_000) witPid7 :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hPos : 0 < (withdrawIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawIx 40_000) 0 = IxOp.withdrawCollateral := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawCollateralRejectsUnsigned_proved openChain witPid7
    ⟨witDex7, true⟩ ⟨witPfl7, true⟩ ⟨witOwner7, false⟩ ⟨witDest7, true⟩
    ⟨witMint7, false⟩ ⟨witVault7, true⟩ ⟨splTokenProgId, false⟩ [⟨witMkt7, false⟩] [] (withdrawIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk openChain witPid7 ms [witOwner7] (withdrawIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := open_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨openChain, witPid7, witDex7, witPfl7, witOwner7, witDest7, witMint7, witVault7, witMkt7,
    openPflAcct, 40_000, hS, hPos, hOp, open_lookups.2.1, open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFail, hKeep, hSignedOk⟩

private theorem mk_books_nv {c : Chain} {pid dex pfl owner destTok mint vault : Pubkey}
    {d0 p0 v0 dst0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (Impl.withdrawMetas dex pfl owner destTok mint vault) [owner] (withdrawIx amt) pid)
    (hLive : VaultLive c (Impl.withdrawMetas dex pfl owner destTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < (withdrawIx amt).size)
    (hOp : byteArrayRead (withdrawIx amt) 0 = IxOp.withdrawCollateral)
    (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLp : c.accts pfl = some p0)
    (hLv : c.accts vault = some v0) (hLdst : c.accts destTok = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (Impl.withdrawMetas dex pfl owner destTok mint vault) [owner] (withdrawIx amt) pid) =
      .ok () t) :
    WithdrawCollateralBooksAndOwnerNV := by
  let ms := Impl.withdrawMetas dex pfl owner destTok mint vault
  let ix := withdrawIx amt
  obtain ⟨t, hEq⟩ := hDisp
  have hOk : coreOk c pid ms [owner] ix = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  obtain ⟨dex', pfl', owner', destTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hpFound, ⟨hpRead, _⟩, _, hSpl⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms [owner] ix hS hLive hNe22 hPos hOp hOk
  have hMsEq : ms = ⟨dex, true⟩ :: ⟨pfl, true⟩ :: ⟨owner, false⟩ :: ⟨destTok, true⟩ ::
      ⟨mint, false⟩ :: ⟨vault, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨_, ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst', hdstFound, _, hdstAmt⟩⟩, _⟩ := hSpl rfl
  have hDexEq : c.acctOrEmpty dex = d0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hPflEq : c.acctOrEmpty pfl = p0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLp
  have hVaultEq : c.acctOrEmpty vault = v0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq : c.acctOrEmpty destTok = dst0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  refine ⟨c, pid, dex, pfl, owner, destTok, mint, vault, d0, p0, v0, dst0, d', p', v', dst', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLp, hLv, hLdst, hSol0, hOk,
    hdFound, hpFound, hvFound, hdstFound,
    by simp only [Bool.false_eq_true, ↓reduceIte] at hdRead ⊢
       rw [hdRead, hAmtRead, hDexEq],
    by simp only [Bool.false_eq_true, ↓reduceIte] at hdRead ⊢
       rw [hdRead, hAmtRead, hDexEq],
    by simp only [Bool.false_eq_true, ↓reduceIte] at hpRead ⊢
       rw [hpRead, hAmtRead, hPflEq],
    by simp only [Bool.false_eq_true, ↓reduceIte] at hvAmt ⊢
       rw [hvAmt, hAmtRead, hVaultEq],
    by simp only [Bool.false_eq_true, ↓reduceIte] at hdstAmt ⊢
       rw [hdstAmt, hAmtRead, hDestEq],
    hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem withdrawCollateralBooksAndOwnerNV_proved : WithdrawCollateralBooksAndOwnerNV := by
  let wC := Percolator.Verify.PromiseCoreFlatWithdrawFwd.wChain
  let ms := Impl.withdrawMetas witDex7 witPfl7 witOwner7 witDest7 witMint7 witVault7
  let ix := withdrawIx 40
  have hS : LocalTxSetup wC ms [witOwner7] ix witPid7 :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hLive : VaultLive wC ms := by
    refine ⟨?_, ?_⟩
    · intro k _ a ha
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    · intro k _ a ha hOwn hSz hNat
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide +kernel)
      · exact absurd hOwn (by decide +kernel)
      · exact absurd (by decide +kernel) hNat
      · exact absurd (by decide +kernel) hNat
      · exact absurd hSz (by decide +kernel)
  obtain ⟨d0, hDexSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witDex7).isSome = true)
  obtain ⟨p0, hPflSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witPfl7).isSome = true)
  obtain ⟨v0, hVaultSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witVault7).isSome = true)
  obtain ⟨dst0, hDestSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witDest7).isSome = true)
  have hDexEq : wC.acctOrEmpty witDex7 = d0 := AgaveAuto.acctOrEmpty_eq_of_lookup hDexSome
  have hSol0 : dexSolvent (Dex.readBytes d0.data) := by
    rw [← hDexEq]
    unfold dexSolvent
    decide +kernel
  have hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx wC ms [witOwner7] ix witPid7) = .ok () t := by
    obtain ⟨t, hRun, _⟩ := Percolator.Verify.PromiseCoreFlatWithdrawFwd.op7_flat_withdraw_witness
    exact ⟨t, hRun⟩
  exact mk_books_nv hS hLive (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    hDexSome hPflSome hVaultSome hDestSome hSol0 hDisp



/-- Concrete `concreteTypedWorld.Inv openChain` witness for the active 1-leg Op 7 chain fixture. -/
private theorem openChain_inv : concreteTypedWorld.Inv openChain := by
  have hPflFz : PflFlatZero openPflAcct := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      have : MAX_LEGS.toNat = 8 := rfl
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hOr
      exact hOr.elim (fun h => absurd h (by decide +kernel)) (fun h => absurd h (by decide +kernel))
    all_goals exact fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hPflEx : PflMmExact openPflAcct ∧ PflMarginExact openPflAcct := by
    refine ⟨?_, ?_, ?_, hPflFz⟩
    · unfold PflMmExact legSum
      decide +kernel
    · unfold legSum
      decide +kernel
    · unfold legSum
      decide +kernel
  refine ⟨openDexAcct, openVaultAcct, open_lookups.1, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, open_lookups.2.2.2.1,
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · unfold DexBucketsConserved
    decide +kernel
  · intro k a ha hMkt hDexEq
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hDexEq (by decide +kernel)
  · intro k a ha hPfl _
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact hPflEx
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)

/-- **Concrete consumer of `core_compiled_trace_withdraw_im_at_current_marks` (`#245` / `#247`).**
    Instantiates the trace-level unconditional Op 7 Withdraw IM theorem directly on
    `concreteTypedWorld.Inv openChain`, `TypedChainTrace.refl`, and `open_dispatch_ok`
    (with an active 1-leg portfolio at `cachedIm = totalIm = 500_000` and `amt = 40_000`). -/
theorem core_compiled_trace_withdraw_im_concrete_witness :
    ∃ (w : TypedWorld) (log : List StepRec) (c0 cN : Chain)
      (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (dex pfl owner destTok mint vault tok : TxAccMeta) (rest : List TxAccMeta) (pAcct : ChainAcct),
      TypedChainTrace w log c0 cN ∧
      w.Inv c0 ∧
      LocalTxSetup cN ms sg ix w.progId ∧
      VaultLive cN ms ∧
      0 < ix.size ∧
      byteArrayRead ix 0 = IxOp.withdrawCollateral ∧
      coreOk cN w.progId ms sg ix = true ∧
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      cN.accts pfl.key = some pAcct ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      0 < amt ∧
      p0.totalIm.toNat = legSum Leg.cachedIm pAcct ∧
      p0.totalMm.toNat = legSum Leg.cachedMm pAcct ∧
      p0.totalLockedMm.toNat = legSum Leg.lockedMm pAcct ∧
      PflFlatZero pAcct ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j) (Market.readBytes (cN.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat := by
  have hOk : coreOk openChain concreteTypedWorld.progId openMetas [witOwner7] (withdrawIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := open_dispatch_ok
    change coreOk openChain witPid7 openMetas [witOwner7] (withdrawIx 40_000) = true
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hDex : ∀ dex rest, openMetas = dex :: rest → dex.key = concreteTypedWorld.dexKey := by
    intro dex rest h
    cases h
    rfl
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, hMs, hLk,
    hIm, hMm, hLkMm, hFz, hEach, hBound⟩ :=
    core_compiled_trace_withdraw_im_at_current_marks (TypedChainTrace.refl (w := concreteTypedWorld) openChain)
      openChain_inv open_localSetup open_vaultLive (by decide) (by decide) hOk hDex
  exact ⟨concreteTypedWorld, [], openChain, openChain, openMetas, [witOwner7], withdrawIx 40_000,
    dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct,
    TypedChainTrace.refl (w := concreteTypedWorld) openChain, openChain_inv, open_localSetup, open_vaultLive,
    by decide, by decide, hOk, hMs, hLk, by decide +kernel, hIm, hMm, hLkMm, hFz, hEach, hBound⟩

/-- Public concrete active-1-leg Op 7 witness bundle reused by C14 `PflMarginHeaderLedgerNV`. -/
theorem openWithdraw_ledger_facts :
    let c := WitnessAuto.mkChain 1 Core.Abi.openWithdrawAccts
    let ms := Impl.withdrawMetas witDex7 witPfl7 witOwner7 witDest7 witMint7 witVault7 splTokenProgId [witMkt7]
    let ix := withdrawIx 40_000
    concreteTypedWorld.Inv c ∧
    LocalTxSetup c ms [witOwner7] ix witPid7 ∧
    VaultLive c ms ∧
    coreOk c witPid7 ms [witOwner7] ix = true ∧
    c.accts witPfl7 = some Core.Abi.openPflAcct := by
  refine ⟨openChain_inv, open_localSetup, open_vaultLive, ?_, open_lookups.2.1⟩
  obtain ⟨t, hEq⟩ := open_dispatch_ok
  change coreOk openChain witPid7 openMetas [witOwner7] (withdrawIx 40_000) = true
  unfold coreOk Contract.succeeded
  rw [hEq]

end Percolator.Core.Proofs
