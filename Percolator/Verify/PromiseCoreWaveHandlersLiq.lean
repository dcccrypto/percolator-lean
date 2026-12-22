/-
  Percolator.Verify.PromiseCoreWaveHandlersLiq — opcode 12 (`Liquidate`) of `WaveHandlers.trade`,
  assembly of `core_wave_handlers` (all 21 Core opcodes), and the 21-opcode
  market-field frame headlines (#139 oracle fields, #178 / #182 bad-debt & buffer provenance).
  Defines `LiqEntry`, `takeover`, `LiqZero`, `LiqFeeRun`, `LiqOut`, `Taken`, `LiqMode1Auth`.
  Proves `liquidate_both`, `liq_mode1_auth_spec`, `core_wave_handlers`, `core_handler_kept`,
  `core_dispatch_market_fields_kept`, `core_dispatch_oracle_field_frame_21`,
  `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`, `core_dispatch_nonbankrupt_preserves_buffer_21`.
-/
import Percolator.Verify.PromiseCoreWaveHandlersLiqFee
import Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
import Percolator.Verify.PromiseCoreWaveHandlersSimple
namespace Percolator.Verify.PromiseCoreWaveHandlersLiq
open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractSimpleSpecs (acctFit slotDirty)
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
open Percolator.Verify.AbstractToken2022VaultCpi (VaultSigner)
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
/-- **`debitLegRaw`** is a `DM` step that keeps header identity and leg activity and moves the leg's margins together
    with the header's aggregate totals (and zeroes margins when flat). -/
theorem debit_dm {d m p i sub cur : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s s' : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (act : L.active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p i sub cur s = .ok () s') {ok : DexOp → Prop} {bad buf : Bool} :
    ∃ M' H' L', Ctx s0 s' d m p (legPtrAt p i) D M' H' L' ∧ DM ok bad buf D D M M' ∧
      (H'.magic, H'.dex) = (H.magic, H.dex) ∧
      L'.active = L.active ∧ LegMove H H' L L' := by
  have f := pf.leg hi
  unfold debitLegRaw at h
  iterate 2 ctx_peel_step h
  have e1 := storeU64_sp hk
  split at h
  case' isTrue =>
    ctx_peel_step h
    have e1 := (storeU8_sp hk).trans e1
    ctx_peel_step h
    have e1 := (kSubU64At_sp hk).trans e1
  all_goals
    obtain ⟨newMm, newIm, hNm, hNi, c2, lf, hMt, hIt, -⟩ :=
      syncLegMargins_spec pf hi cur _ _ c.rd c.rm c.rh c.rl (hSp.of_sp_eq e1) h
    exact ⟨_, _, _, c.trans c2, ⟨rfl, id, id, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩, rfl, rfl,
      legMove_of_sync act hNm hNi lf.2 hMt hIt⟩
private theorem tailK_ret {d m p slot cur pp r0 r : UInt64} {s s' : SvmState}
    (h : tailK d m p slot cur pp r0 s = .ok r s') : r = r0 := by
  unfold tailK at h
  iterate 3 obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  exact ((pure_ok_iff ..).mp h).1
private theorem finK_ret {d m p slot cur kSide pp r0 r : UInt64} {s s' : SvmState}
    (h : finK d m p slot cur kSide pp r0 s = .ok r s') : r = r0 := by
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  exact tailK_ret h
private theorem zRb {x t : UInt64} : (lockRebal 0 x 0 t).2.1 = 0 ∧ (lockRebal 0 x 0 t).1 = 0 := by
  unfold lockRebal minU
  simp [UInt64.not_lt.mpr UInt64.zero_le]
private theorem finK_zero_cap {d m p i cur kSide sf r : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s s' : SvmState} (hSp : StackRoom s 40) (h : finK d m p i cur kSide 0 sf s = .ok r s')
    (hCap : (PortfolioHeader.read s p).capital = 0) (hLk : (Leg.read s (legPtrAt p i)).lockedMm = 0) :
    (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  unfold finK tailK at h
  ctx_peel_step h
  have sp1 := storeU64_sp (show storeU64 _ _ _ _ = .ok () _ from hk)
  unfold realizeWinnerPnl at h
  simp only [beq_self_eq_true, ↓reduceIte, pure_bind] at h
  ctx_peel_step h
  have sp2 := storeU64_sp (show storeU64 _ _ _ _ = .ok () _ from hk)
  obtain ⟨_, s2, hSync, hRet⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hRet
  obtain ⟨newMm, newIm, -, -, c2, -⟩ := syncLegMargins_spec pf hi cur _ _ c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq (StackRoom.of_sp_eq hSp sp1) sp2) hSync
  have hrb : (lockRebal (Leg.read s (legPtrAt p i)).lockedMm newMm (PortfolioHeader.read s p).capital
      (PortfolioHeader.read s p).totalLockedMm).2.1 = 0 ∧
      (lockRebal (Leg.read s (legPtrAt p i)).lockedMm newMm (PortfolioHeader.read s p).capital
        (PortfolioHeader.read s p).totalLockedMm).1 = 0 := by
    rw [hLk, hCap]
    exact zRb
  exact ⟨(congrArg PortfolioHeader.capital c2.rh).trans hrb.1, (congrArg Leg.lockedMm c2.rl).trans hrb.2⟩
private theorem settle_shortfall_zero_cap {d m p i cur sf : UInt64} {ab : Bool} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s s' : SvmState} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf s') (hsf : sf ≠ 0) :
    (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  unfold settleAndRefreshLeg at h
  iterate 3 ctx_peel_step h
  split at h
  · iterate 2 ctx_peel_step h
    generalize s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then Market.kLongOff
      else Market.kShortOff) = kS at h
    split at h
    · iterate 2 obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
      exact absurd (finK_ret h) hsf
    · split at h
      · obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff ..).mp h
        have hspA := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by decide)) hk1).2
        have cA := c.stackOnly f hspA.2.1
        obtain ⟨⟨pp', sf'⟩, sB, hk2, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨rx1, rx2, -, -, D1, M1, H1, L1, cB, hH1, hL1, -, -, -, -, -, -, -, hZero⟩ :=
          settleFirewallLoss_spec f _ loss ab _ sB (pp', sf') cA.rd cA.rm cA.rh cA.rl hk2
        have spB : StackRoom sB 48 := match hSp, hspA.1, (settleFirewallLoss_foot hk2).2 with
          | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩ => ⟨by omega, by omega⟩
        have finCase {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p i) D1 Mx H1 L1)
            (spC : StackRoom sC 48) (hF : finK d m p i cur kS pp' sf' sC = .ok sf s') :
            (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
          have hnz : sf' ≠ 0 := (finK_ret hF) ▸ hsf
          have hx1 : pp' = 0 := by
            dsimp only at rx1 rx2
            by_cases hlt : loss < (Leg.read s (legPtrAt p i)).posPnl
            · simp only [minU, hlt, ↓reduceIte, UInt64.sub_self] at rx2
              exact absurd (rx2.trans (by grind)) hnz
            · simpa only [minU, hlt, ↓reduceIte, UInt64.sub_self] using rx1
          exact finK_zero_cap pf hi (spC.mono (by decide)) (hx1 ▸ hF) (cC.rh ▸ hH1 ▸ (hZero hnz).1)
            (cC.rl ▸ hL1 ▸ (hZero hnz).2)
        have c1 := cA.trans cB
        by_cases hPosSf : sf' > 0
        · simp only [hPosSf, ↓reduceIte] at h
          have c := c1
          iterate 2 ctx_peel_step h
          split at h
          · ctx_peel_step h
            exact finCase c (StackRoom.of_sp_eq spB (storeU8_sp (by assumption))) h
          · exact finCase c spB h
        · simp only [hPosSf, ↓reduceIte] at h
          exact finCase c1 spB h
      · exact absurd (finK_ret h) hsf
  · exact absurd (tailK_ret h) hsf

/-- Stack room left after a `StepOK` step of at most `k` bytes. -/
theorem stepRoom {s t : SvmState} {k N : Nat} (h : StepOK s t k) (r : StackRoom s N) (n : Nat)
    (le : k + n ≤ N := by decide) : StackRoom t n := by
  have ⟨_, _⟩ := h.1
  have ⟨_, _⟩ := r
  exact ⟨by omega, by omega⟩
/-- A typed run on one leg carries `PflExact` from the base state to the current state. -/
theorem ctx_locks {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (ctx : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (move : LegMove (PortfolioHeader.read s0 p) H (Leg.read s0 (legPtrAt p i)) L)
    (h0 : PflExact (PortfolioHeader.read s0 p) fun j => Leg.read s0 (legPtrAt p (.ofNat j))) :
    PflExact H fun j => Leg.read s (legPtrAt p (.ofNat j)) :=
  pflExact_move hi (L' := fun j => Leg.read s (legPtrAt p (.ofNat j))) (fun j hj hne =>
    Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne).symm ctx) (by
      rw [UInt64.ofNat_toNat]
      exact ctx.rl ▸ move) h0
/-- Compose two one-leg `LegMove` steps. -/
theorem legMove_trans {H0 H1 H2 : PortfolioHeader} {L0 L1 L2 : Leg}
    (a : LegMove H0 H1 L0 L1) (b : LegMove H1 H2 L1 L2) : LegMove H0 H2 L0 L2 := by
  have a1 := a.1
  have b1 := b.1
  have a2 := a.2.1
  have b2 := b.2.1
  have a3 := a.2.2.1
  have b3 := b.2.2.1
  exact ⟨by omega, by omega, by omega, b.2.2.2 ∘ a.2.2.2⟩
/-- The part of the capped liquidation fee taken from the leg's lock is at most that lock. -/
theorem feeLock_le {maxFee freeCap lockV fee : UInt64} (hadd : freeCap.toNat + lockV.toNat < 2 ^ 64)
    (hfee : (if maxFee < freeCap + lockV then maxFee else freeCap + lockV) = fee) :
    (fee - if fee < freeCap then fee else freeCap).toNat ≤ lockV.toNat := by
  have fle : fee.toNat ≤ freeCap.toNat + lockV.toNat := by
    rw [← hfee, ← u64_add_toNat hadd]
    split
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
    · exact Nat.le_refl _
  split
  · rw [UInt64.sub_self]
    exact Nat.zero_le _
  · rw [u64_sub_toNat (Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr ‹_›))]
    omega
/-- What the mode-0 close (market block and `debitLegRaw`) establishes from a typed context at its start: a
    `DM` step with the dex untouched, header identity, leg activity, the lock balance, and the final
    `freeLegIfEmpty` run. -/
abbrev TailOut (d m p i : UInt64) (s0 : SvmState) (D : Dex) (M0 : Market) (Hc : PortfolioHeader) (Lc : Leg)
    (sPost : SvmState) : Prop :=
  ∃ sK M H L, Ctx s0 sK d m p (legPtrAt p i) D M H L ∧
    DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M ∧
    (H.magic, H.dex) = (Hc.magic, Hc.dex) ∧
    L.active = Lc.active ∧ LegMove Hc H Lc L ∧
    freeLegIfEmpty p i sK = .ok () sPost
section Entry
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}
/-- The three-slot view (dex, market, portfolio) of the seven-slot liquidation bundle. -/
abbrev view3 (hB : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix w.progId 7)
    (nd : ∀ i, b.nonDup i = true) : TxSlotBundle c metas signers ix w.progId 3 :=
  mkStrictBundle hB (Nat.le_trans (by decide) b.hLen) fun i => b.hNonDup ⟨i.val, by omega⟩ (nd _)
/-- What the account checks of `handleLiquidate` establish about slots 0 to 6. -/
structure LiqEntry (w : TypedWorld) (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (nd : ∀ i, b.nonDup i = true) (hCpi : VerifyCpiHandler) :
    Prop where
  dmp : DmpEntry w (view3 hB b nd) hCpi
  dex : ∃ d, c.accts (b.key 0) = some d ∧ IsDexAcct w.progId d
  mkt : ∃ m, c.accts (b.key 1) = some m ∧ IsMktAcct w.progId m
  pfl : ∃ p, c.accts (b.key 2) = some p ∧ IsPflAcct w.progId p
  writable : ∀ i : Fin 7, i.val ≤ 2 → metaIsWritable metas (b.key i) = true
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  vault : b.key 5 = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  vaultOwner : (b.acct 5).owner = b.key 6
/-- The takeover (mode 1) remainder of `handleLiquidate` after its fee block, as in the source: the checks on the
    liquidator portfolio (slot 7) and its owner (slot 8), the liquidator's leg lookup, settlement, credit and
    initial-margin check, then the victim's debit and leg release. -/
def takeover (b : TxSlotBundle c metas signers ix w.progId 7) (shortfall mid cur raw fc i : UInt64) (side : UInt8) :
    SolanaM Unit := do
  SolanaM.require (shortfall == 0) PErr.insufficientMargin
  SolanaM.require (UInt64.ofNat metas.length ≥ 9) Err.notEnoughAccountKeys
  let liqPfl ← AccountView.nextCursor (b.slotPtr 6)
  let liqOwner ← AccountView.nextCursor liqPfl
  requireNonDup liqPfl PErr.aliasedAccounts
  requireNonDup liqOwner PErr.aliasedAccounts
  requireSigner liqOwner
  requireWritable liqPfl
  requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
  checkOwnedMagic liqPfl b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  PortfolioHeader.require_dex (AccountView.dataPtr liqPfl) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch
  PortfolioHeader.require_owner (AccountView.dataPtr liqPfl) (AccountView.keyPtr liqOwner) PErr.ownerMismatch
  let oiSide ← if side == SIDE_LONG then Market.get_oiLong (b.dataPtr 1) else Market.get_oiShort (b.dataPtr 1)
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr liqPfl) (AccountView.keyPtr (b.slotPtr 1)) mid
  let liqSide ← Leg.get_side (legPtrAt (AccountView.dataPtr liqPfl) liqSlot)
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (AccountView.dataPtr liqPfl) liqSlot cur false
  creditLegRaw (b.dataPtr 1) (AccountView.dataPtr liqPfl) liqSlot side raw cur
  requirePortfolioIm (AccountView.dataPtr liqPfl) fc cur
  debitLegRaw (b.dataPtr 1) (b.dataPtr 2) i raw cur
  freeLegIfEmpty (b.dataPtr 2) i
/-- What the mode fork of `handleLiquidate` does from state `s`: the mode-0 close in typed form (`TailOut`, from
    a typed context with base `s0` at `s`), or a successful run of the mode-1 `takeover`. The flag `m1` (the mode
    byte is 1) records which of the two ran. -/
abbrev LiqTail (b : TxSlotBundle c metas signers ix w.progId 7) (m1 : Bool) (i : UInt64) (s0 s : SvmState) (D : Dex)
    (M0 : Market) (Hc : PortfolioHeader) (Lc : Leg) (sPost : SvmState) : Prop :=
  (m1 = false ∧ TailOut (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i s0 D M0 Hc Lc sPost) ∨
    (m1 = true ∧ ∃ shortfall mid cur raw fc side, takeover b shortfall mid cur raw fc i side s = .ok () sPost)
/-- The zero-fee path of a liquidation cut at the mode fork: the typed state `sM` there (dex and market in `DM`
    relation to the serialized state, portfolio header identity, the selected leg still active, the lock
    balance), 700 bytes of stack room, and the mode fork from `sM`. -/
structure LiqZero (b : TxSlotBundle c metas signers ix w.progId 7) (m1 : Bool) (sPost : SvmState) (i : UInt64)
    (sM : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  leg : i.toNat < 8
  ctx : Ctx b.sPre sM (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D M H L
  dm : DM (fun k => k = .pnl ∨ k = .loser ∨ (m1 = false ∧ k = .badDebt)) m1 m1 (Dex.read b.sPre (b.dataPtr 0)) D
    (Market.read b.sPre (b.dataPtr 1)) M
  pfl : (H.magic, H.dex) =
    ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex)
  active : L.active ≠ 0
  lock : LegMove (PortfolioHeader.read b.sPre (b.dataPtr 2)) H
      (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) L
  room : StackRoom sM 700
  livePre : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED
  tail : LiqTail b m1 i b.sPre sM D M H L sPost
/-- The positive-fee path of a liquidation cut at the fee transfer: the typed state `sF` before the CPI (fee
    debited from the dex capital and vault ledger), the unchanged runtime metadata and stack room at `sF`, the
    transfer run to `sC`, and the mode fork from `sC` given stack room there. -/
structure LiqFeeRun (b : TxSlotBundle c metas signers ix w.progId 7) (m1 : Bool) (hCpi : VerifyCpiHandler)
    (sPost : SvmState) (i fee : UInt64) (dec bump : UInt8) (sF sC : SvmState) (D : Dex) (M : Market)
    (H : PortfolioHeader) (L : Leg) : Prop where
  leg : i.toNat < 8
  feePos : 0 < fee.toNat
  isMode1 : m1 = true
  rt : RtMeta (b.sPreCpi hCpi) sF
  room : StackRoom sF 1100
  xfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5) fee
    dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC
  ctx : Ctx b.sPre sF (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i)
    {D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee} M H L
  dm : DM (fun k => k = .pnl ∨ k = .loser ∨ (m1 = false ∧ k = .badDebt)) m1 m1 (Dex.read b.sPre (b.dataPtr 0)) D
    (Market.read b.sPre (b.dataPtr 1)) M
  capital : fee.toNat ≤ D.totalCapital.toNat
  funded : fee.toNat ≤ D.vaultBalance.toNat
  pfl : (H.magic, H.dex) =
    ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex)
  active : L.active ≠ 0
  lock : LegMove (PortfolioHeader.read b.sPre (b.dataPtr 2)) H
      (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) L
  preActive : (Market.read b.sPre (b.dataPtr 1)).status = STATUS_ACTIVE
  live : M.status ≠ STATUS_RESOLVED
  tail : StackRoom sC 128 → (Leg.read sC (legPtrAt (b.dataPtr 2) i)).active ≠ 0 →
      ((Market.read sC (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (b.dataPtr 1)).status = STATUS_WINDDOWN) →
    LiqTail b m1 i sC sC (Dex.read sC (b.dataPtr 0)) (Market.read sC (b.dataPtr 1))
    (PortfolioHeader.read sC (b.dataPtr 2)) (Leg.read sC (legPtrAt (b.dataPtr 2) i)) sPost
/-- Outcome of the one symbolic execution of `handleLiquidate`: a `LiqZero` when the capped fee is zero, a
    `LiqFeeRun` otherwise. -/
abbrev LiqOut (b : TxSlotBundle c metas signers ix w.progId 7) (m1 : Bool) (hCpi : VerifyCpiHandler)
    (sPost : SvmState) : Prop :=
  (∃ i sM D M H L, LiqZero b m1 sPost i sM D M H L) ∨
    ∃ i fee dec bump sF sC D M H L, LiqFeeRun b m1 hCpi sPost i fee dec bump sF sC D M H L
/-- The optional mode byte `handleLiquidate` loads is `ix[1]`, which reads as 0 past the end of `ix`. -/
theorem mode_byte (hB : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) :
    (if UInt64.ofNat ix.size > 1 then (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) else 0) =
      byteArrayRead ix 1 := by
  have sz : (UInt64.ofNat ix.size).toNat = ix.size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hB.2.2)
  by_cases long : UInt64.ofNat ix.size > 1
  · rw [ite_eq_left long]
    exact ChainLiveness.serializeTx_ix_readU8 c metas signers ix w.progId hB 1
      (sz ▸ UInt64.lt_iff_toNat_lt.mp long)
  · have short : ¬ 1 < ix.size := fun fit =>
      long (UInt64.lt_iff_toNat_lt.mpr (show (1 : UInt64).toNat < (UInt64.ofNat ix.size).toNat from sz.symm ▸ fit))
    unfold byteArrayRead
    rw [ite_eq_right long, dite_eq_right short]
private theorem unpackLiq7Flat_to_unpack_wl {input : Ptr} {s parsed : SvmState}
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (h : Percolator.Core.Impl.unpackLiq7Flat input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed) :
    LiquidateBaseAccs.unpack input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed := by
  unfold Percolator.Core.Impl.unpackLiq7Flat LeanSVM.Verify.DslEvent.verifiedBody at h
  svm_symexec h
  subst_vars
  unfold LiquidateBaseAccs.unpack LeanSVM.Verify.unpack7 LeanSVM.Input.parseStrict7 LeanSVM.Input.parse7
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, LeanSVM.Input.numAccounts,
    LeanSVM.SolanaM.require, LeanSVM.rawLoadU64, hreq, decide_true, ↓reduceIte,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hskipAccounts,
    hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3, hrequireNonDup_4,
    hrequireNonDup_5, hrequireNonDup_6]
  exact congrArg (fun x => SvmStep.ok x parsed) hret.symm

private theorem checkLiqStateDsl_facts_wl {dex mkt pfl pid mid : UInt64} {s t : SvmState}
    (h : Percolator.Core.Impl.checkLiqStateDsl dex mkt pfl pid s = .ok mid t) :
    t = s ∧
    s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (pfl + ABI.accIsWritableOffset) ≠ 0 ∧
    accOwner s dex = readPubkey s pid ∧
    s.readU64 (dex + ABI.accDataLenOffset) = Dex.size ∧
    s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
    accOwner s mkt = readPubkey s pid ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
    s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
    accOwner s pfl = readPubkey s pid ∧
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
    s.readU8 (AccountView.dataPtr mkt + Market.statusOff) = STATUS_ACTIVE := by
  unfold Percolator.Core.Impl.checkLiqStateDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h
  svm_symexec h
  subst_vars
  have hZ : ∀ p : Ptr, p + (0 : UInt64) = p := UInt64.add_zero
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact by assumption
    | (simp only [AccountView.ownerPtr, AccountView.dataPtr, Dex.magicOff,
        Market.magicOff, PortfolioHeader.magicOff, hZ] at *
       assumption)

private theorem checkLiqCustodyDsl_facts_wl {dex liqTok mint vault tokProg : Ptr} {s t : SvmState}
    (h : Percolator.Core.Impl.checkLiqCustodyDsl dex liqTok mint vault tokProg s = .ok () t) :
    t = s ∧
    Percolator.Core.Kernels.checkTokenProg tokProg s = .ok () s ∧
    readPubkey s (AccountView.dataPtr dex + Dex.vaultPdaOff) =
      readPubkey s (AccountView.keyPtr vault) ∧
    readPubkey s (AccountView.ownerPtr vault) = readPubkey s (AccountView.keyPtr tokProg) := by
  unfold Percolator.Core.Impl.checkLiqCustodyDsl LeanSVM.Verify.DslEvent.verifiedBody at h
  have h3 : (3 : Fin 5).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3] at h
  obtain ⟨_, sTok, hTok, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _⟩ := (LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok
  svm_symexec hRest
  subst_vars
  exact ⟨rfl, hTok, by assumption, by assumption⟩

/-- **Shared entry of opcode 12 (both modes).** After the seven accounts are parsed, a successful run of the
    account checks yields `LiqEntry`, `Market.status = STATUS_ACTIVE`, and the run of the handler's remainder `k`
    on the account count `metas.length`, the mode byte, the requested quantity, and the market id. -/
theorem liq_entry {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (funded : ExitViewAuto.ExistingFunded c metas)
    (b : TxSlotBundle c metas signers ix w.progId 7) (nd : ∀ i, b.nonDup i = true)
    {k : UInt64 → UInt8 → UInt64 → UInt64 → SolanaM Unit}
    (run : (do
      let n ← Input.numAccounts ACC_MEM_LO
      let mode ← loadOptU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 1
      SolanaM.require (mode ≤ 1) PErr.invalidParams
      let reqQty ← loadOptU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 2
      let mid ← Percolator.Core.Impl.checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr
      Percolator.Core.Impl.checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      k n mode reqQty mid) (b.sPreCpi hCpi) = .ok () sPost) :
    LiqEntry w hB b nd hCpi ∧
      (b.sPreCpi hCpi).readU8 (b.dataPtr 1 + Market.statusOff) = STATUS_ACTIVE ∧
      ∃ reqQty mid, k (.ofNat metas.length) (byteArrayRead ix 1) reqQty mid (b.sPreCpi hCpi) = .ok () sPost := by
  iterate 2
    svm_symexec run
    replace run := conditionalRead (HandlerStepAuto.step_if_bind run) rfl rfl
  obtain ⟨mid, sSt, hSt, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hWr0, hWr1, hWr2, hOwn0, hLen0, hMag0, hOwn1, hLen1, hMag1, hOwn2, hLen2, hMag2, hStAct⟩ :=
    checkLiqStateDsl_facts_wl hSt
  obtain ⟨_, sCu, hCu, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, hTok, hVaultKey, hVaultOwn⟩ := checkLiqCustodyDsl_facts_wl hCu
  let b3 : TxSlotBundle c metas signers ix w.progId 3 := view3 hB b nd
  have nd3 : ∀ i, b3.nonDup i = true := fun _ => rfl
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b3.sPreCpi hCpi) (b3.slotPtr i.val) = readPubkey (b3.sPreCpi hCpi) b3.progIdPtr)
      (hLn : (b3.sPreCpi hCpi).readU64 (b3.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b3.sPreCpi hCpi).readU32 (b3.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b3.unpack_owned_magic_slot_of_agree (s := b3.sPreCpi hCpi) (nd3 i) h4 (fun _ _ => rfl)
      (hO.trans ((b3.sPreCpi_readPubkey hCpi _).trans b3.lift_progId)) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 hOwn0 hLen0 hMag0
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 hOwn1 hLen1 hMag1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 hOwn2 hLen2 hMag2
  have wr3 (i : Fin 3) : metaIsWritable metas (b3.key i) = true := (b3.slot_info (nd3 i)).2.2.2.2.2.2.2.2.1.mp (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    · exact hWr0
    · exact hWr1
    · exact hWr2
    · omega)
  have dj (i j : Fin 3) (ne : i ≠ j) {a1 a2 : ChainAcct} {s1 s2 : UInt64}
      (h1 : c.accts (b3.key i) = some a1) (h2 : c.accts (b3.key j) = some a2)
      (e1 : a1.data.size = s1.toNat) (e2 : a2.data.size = s2.toNat) :=
    b3.lift_disj_data ne (nd3 i) (nd3 j) (acctFit b3 h1 e1) (acctFit b3 h2 e2)
  have pf : PFrame (b3.dataPtr 0) (b3.dataPtr 1) (b3.dataPtr 2) :=
    ⟨vd, vm, vp, dj 0 1 (by decide) hd hm sd sm, dj 0 2 (by decide) hd hp sd sp, dj 1 2 (by decide) hm hp sm sp⟩
  have E : DmpEntry w b3 hCpi := by
    refine ⟨pf, fun x _ => congrFun (b3.sPreCpi_mem hCpi) x, fun {i x} hi hx => ?_,
      fun {R} hR => dmpStep hR hInv funded nd3 wr3 hd hm hp ⟨od, sd, md⟩ ⟨om, sm, mm⟩ ⟨op, sp, mp⟩⟩
    have sdOf (j : Fin 3) (hj : j.val ∈ [0, 1, 2]) {sz : UInt64} {a : ChainAcct} (ha : c.accts (b3.key j) = some a)
        (hs : a.data.size = sz.toNat) (h : inSpan (b3.dataPtr j.val) sz x) :=
      slotDirty b3 (nd3 j) hj (acctFit b3 ha hs) h
    have leg (h : inSpan (legPtrAt (b3.dataPtr 2) i) Leg.size x) :=
      sdOf 2 (by decide) hp sp (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ h))
    rcases hx with (h | h | h | h) | h
    · exact sdOf 0 (by decide) hd sd (inFieldSpans_inSpan vd (by decide) h)
    · exact sdOf 1 (by decide) hm sm (inFieldSpans_inSpan vm (by decide) h)
    · exact sdOf 2 (by decide) hp sp (inFieldSpans_inSpan vp (by decide) h)
    · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
    · exact leg h
  have hn : (b.sPreCpi hCpi).readU64 ACC_MEM_LO = .ofNat metas.length :=
    (b.validInputWithCpi hCpi).numAccsEq.trans (congrArg UInt64.ofNat (txAccSpecs_length ..))
  have ht := ((AbstractVaultSpecs.kernel_checkToken_iff ..).mp hTok).1
  have key (i : Fin 7) := AbstractToken2022VaultCpi.keyAt (hCpi := hCpi) b i (nd i)
  exact ⟨⟨E, ⟨d, hd, od, sd, md⟩, ⟨m, hm, om, sm, mm⟩, ⟨p, hp, op, sp, mp⟩, fun i hi => wr3 ⟨i.val, by omega⟩,
    ht.imp ((key 6).symm.trans ·) ((key 6).symm.trans ·),
    (key 5).symm.trans (hVaultKey.symm.trans (congrArg Dex.vaultPda (AbstractToken2022VaultCpi.readCpi (hCpi := hCpi)
      Dex.read b (b.dataPtr 0)))),
    ((b.sPreCpi_readPubkey hCpi _).trans (ConstructiveChainAuto.slotFacts b (by decide) (nd 5)).owner).symm.trans
      (hVaultOwn.trans (key 6))⟩, hStAct, _, _, by
      rw [← hn, ← mode_byte hB b hCpi]
      exact run⟩
end Entry
section Body
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
local macro "peel_step_rt " v:ident "," st:ident "," k:ident "," k0:ident "," rm:term "," rt:ident "," h:ident ","
    sp:term "," rtf:term : tactic => `(tactic| (
  obtain ⟨$v, $st, hk, $h⟩ := (bind_ok_iff ..).mp $h
  have $k := ($k0).trans ($sp (stepRoom $k0 $rm _) hk)
  have $rt := ($rt).trans ($rtf hk)))
private theorem ctx_step {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {m0 : SolanaM α}
    {k : α → SolanaM Unit} {s0 s sPost : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {N kN : Nat} {P : α → Prop} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s N) (hle : 8 ≤ N := by decide)
    (sp : ∀ {r s'}, StackRoom s 8 → m0 s = .ok r s' → P r ∧ StepOK s s' kN) (h : (m0 >>= k) s = .ok () sPost)
    (hk : kN ≤ 8 := by decide) :
    ∃ r s', P r ∧ Ctx s0 s' d m p lp D M H L ∧ StackRoom s' (N - 8) ∧ k r s' = .ok () sPost := by
  obtain ⟨r, s', hm, hf⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hp, st⟩ := sp (room.mono hle) hm
  exact ⟨r, s', hp, c.stackOnly f st.2.1, stepRoom st room (N - 8) (by omega), hf⟩
local macro "peel_sp " h:ident "," r:ident "," sp:term : tactic => do
  let hk := Lean.mkIdent `hk
  `(tactic| (ctx_peel_step $h
             have $r := StackRoom.of_sp_eq $r ($sp $hk)))
local macro "peel_sp_rt " h:ident "," r:ident "," rt:ident "," sp:term "," rtf:term : tactic => do
  let hk := Lean.mkIdent `hk
  `(tactic| (peel_sp $h, $r, $sp
             have $rt := ($rt).trans ($rtf $hk)))
private theorem bind_swap_head {α β : Type} {m1 m2 : SolanaM α} {k : α → SolanaM β}
    {s s' : SvmState} {r : β}
    (hSwap : ∀ a s1, m1 s = .ok a s1 → m2 s = .ok a s1)
    (h : (m1 >>= k) s = .ok r s') : (m2 >>= k) s = .ok r s' := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨a, s1, hSwap a s1 h1, h2⟩

private theorem resolveLegMkt_pure_liq {lp freshCtx m : UInt64} {s s' : SvmState}
    (h : resolveLegMkt lp freshCtx s = .ok m s') : s' = s := by
  unfold resolveLegMkt at h
  svm_symexec +split h using [findMktInArrLoop_pure, findMktInTrailLoop_readback]
  all_goals first | exact hpost | (subst_vars
                                   rfl)

private theorem creditedLegPnl_step_liq {mData posPnl curSlot res : UInt64} {s s' : SvmState}
    (_hSp : StackRoom s 8) (h : creditedLegPnl mData posPnl curSlot s = .ok res s') :
    StepOK s s' 8 ∧ RtMeta s s' := by
  unfold creditedLegPnl at h
  svm_symexec +split h
  all_goals
    subst_vars
    exact ⟨StepOK.refl _ 8, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem sumPortfolioEqLoop_step_liq (pflData freshCtx curSlot idx acc res : UInt64)
    (s s' : SvmState) (hSp : StackRoom s (8 * (8 - idx.toNat)))
    (h : sumPortfolioEqLoop pflData freshCtx curSlot idx acc s = .ok res s') :
    StepOK s s' (8 * (8 - idx.toNat)) ∧ RtMeta s s' := by
  unfold sumPortfolioEqLoop at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨_, hSt⟩ := (pure_ok_iff ..).mp h
    rw [hSt]
    exact ⟨StepOK.refl _ _, ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [dite_eq_right hGe] at h
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have hNext : (idx + 1).toNat = idx.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have hSp8 : StackRoom s 8 := hSp.mono (by omega)
    svm_symexec +split h
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_pure_liq h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst s2g
      obtain ⟨hOkF, hRtF⟩ := creditedLegPnl_step_liq hSp8 h2f
      have hSpNext : StackRoom s2f (8 * (8 - (idx + 1).toNat)) :=
        ⟨by have := hOkF.1.1
            have := hSp.1
            omega, Nat.le_trans hOkF.1.2 hSp.2⟩
      obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s2f s' hSpNext h
      exact ⟨(hOkF.trans hOkR).mono (by omega), hRtF.trans hRtR⟩
    · obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s s'
        (hSp.mono (by omega)) h
      exact ⟨hOkR.mono (by omega), hRtR⟩
    · obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s s'
        (hSp.mono (by omega)) h
      exact ⟨hOkR.mono (by omega), hRtR⟩
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_pure_liq h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst s2g
      obtain ⟨hOkF, hRtF⟩ := creditedLegPnl_step_liq hSp8 h2f
      have hSpNext : StackRoom s2f (8 * (8 - (idx + 1).toNat)) :=
        ⟨by have := hOkF.1.1
            have := hSp.1
            omega, Nat.le_trans hOkF.1.2 hSp.2⟩
      obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s2f s' hSpNext h
      exact ⟨(hOkF.trans hOkR).mono (by omega), hRtF.trans hRtR⟩
    · obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s s'
        (hSp.mono (by omega)) h
      exact ⟨hOkR.mono (by omega), hRtR⟩
    · obtain ⟨hOkR, hRtR⟩ := sumPortfolioEqLoop_step_liq pflData freshCtx curSlot (idx + 1) _ res s s'
        (hSp.mono (by omega)) h
      exact ⟨hOkR.mono (by omega), hRtR⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

/-- **Opcode 12: the one symbolic execution, both modes.** A successful `handleLiquidate` gives the seven-slot
    bundle, `LiqEntry` and `LiqOut`: the typed state at the mode fork when the capped fee is zero, or at the fee
    transfer otherwise, each with what the mode fork does afterwards (`LiqTail`). -/
theorem liq_body {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (funded : ExitViewAuto.ExistingFunded c metas)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix w.progId 7) (nd : ∀ i, b.nonDup i = true),
      LiqEntry w hB b nd hCpi ∧ LiqOut b (byteArrayRead ix 1 == 1) hCpi sPost := by
  unfold handleLiquidate Percolator.Core.Impl.handleLiquidateDsl at run
  replace run := bind_swap_head (m2 := LiquidateBaseAccs.unpack ACC_MEM_LO)
    (fun _ _ h => unpackLiq7Flat_to_unpack_wl h) run
  unfold LiquidateBaseAccs.unpack unpack7 at run
  rw [bind_assoc] at run
  obtain ⟨b, nd, run⟩ :=
    peel_vault_prefix (ctx := .empty) (hCpi := hCpi) (pid := w.progId) hB run
  simp -zeta only [pure_bind] at run
  obtain ⟨En, hStAct, reqQty, mid, run⟩ := liq_entry (hCpi := hCpi) hB hInv funded b nd run
  generalize byteArrayRead ix 1 = mode at run ⊢
  have stable : ((mode == 1) || (mode == 1)) = true → (mode == 0) = false :=
    fun h => beq_iff_eq.mp (Bool.or_self _ ▸ h) ▸ rfl
  refine ⟨b, nd, En, ?_⟩
  have E := En.dmp
  have pf := E.frame
  generalize hdP : AccountView.dataPtr (TxSlotBundle.slotPtr b 0) = dP at run
  generalize hmP : AccountView.dataPtr (TxSlotBundle.slotPtr b 1) = mP at run
  generalize hpP : AccountView.dataPtr (TxSlotBundle.slotPtr b 2) = pP at run
  have pf' : PFrame dP mP pP := hdP ▸ hmP ▸ hpP ▸ pf
  have hStAct' : (b.sPreCpi hCpi).readU8 (mP + Market.statusOff) = STATUS_ACTIVE := hmP ▸ hStAct
  peel run with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := E.still.trans_same (cf.to_memStackOr (Nat.le_refl _))
  have rt := getClockSlot_rt hClock
  svm_symexec run using [Percolator.Core.Kernels.checkOracleFresh, findLegLoop_spec]
  subst clockPost₁
  have hlt : slotIdx < MAX_LEGS := by assumption
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt
  generalize clockPost.readU8 (_ + Leg.sideOff) = side at run
  generalize clockPost.readU64 (_ + Leg.rawBasisOff) = rawB at run
  have f := pf'.leg hi
  have c0 := (Ctx.init (s := b.sPre) (d := dP) (m := mP) (p := pP) (lp := legPtrAt pP slotIdx)).stackOnly f clock
  generalize hH : PortfolioHeader.read b.sPre pP = H0 at c0
  generalize hL : Leg.read b.sPre (legPtrAt pP slotIdx) = L0 at c0
  have act : L0.active ≠ 0 := c0.rl ▸ FirstRes.active hfindLegLoop_1 hlt
  obtain ⟨shortfall, settled, hSettle, run⟩ := (bind_ok_iff ..).mp run
  have spRoom : StackRoom clockPost 96 := ⟨Nat.le_trans (show 96 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩
  have ⟨s1, s2⟩ := (settleAndRefreshLeg_foot hlt spRoom.1 hSettle).2
  have act0 : (Market.read b.sPre mP).status = STATUS_ACTIVE :=
    (congrArg Market.status ((Ctx.init (s := b.sPre) (d := dP) (m := mP) (p := pP)
      (lp := legPtrAt pP slotIdx)).stackOnly f E.still).rm).symm.trans ‹_ = STATUS_ACTIVE›
  obtain ⟨D1, M1, H1, L1, c1, dm, hp1, i3, bal⟩ := settle_dm
    (ok := fun k => k = .pnl ∨ k = .loser ∨ ((mode == 1) = false ∧ k = .badDebt)) pf' hi c0 act
    (spRoom.mono (by decide)) hSettle stable (.inl (fun e => absurd (act0.symm.trans e) (by decide)))
    (.inl rfl) (.inr (.inl rfl)) fun h0 => .inr (.inr ⟨beq_iff_eq.mp h0 ▸ by decide, rfl⟩)
  have hSfZero := settle_shortfall_zero_cap pf' hi (spRoom.mono (by decide)) hSettle
  have rt := rt.trans (settleAndRefreshLeg_rt hSettle)
  have live1 : M1.status ≠ STATUS_RESOLVED := fun e => absurd (act0.symm.trans (dm.ins.st.mp e)) (by decide)
  have hM1 : M1.status = STATUS_ACTIVE ∨ M1.status = STATUS_WINDDOWN :=
    (dm.bufRel (act0 ▸ by decide)).mono.elim (Or.imp (·.trans act0) (·.2)) fun ⟨_, hr⟩ => absurd hr live1
  have big : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have s0 : STACK_MEM_HI.toNat - 40 ≤ clockPost.stackSp.toNat := cs.1
  have s3 : clockPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := cs.2
  have up : settled.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec run 4
  generalize hfc : settled.readU64 (pP + PortfolioHeader.capitalOff) = freeCap at run
  generalize hll : settled.readU64 (legPtrAt pP slotIdx + Leg.lockedMmOff) = lockV at run
  generalize settled.readU64 (legPtrAt pP slotIdx + Leg.posPnlOff) = posPnl at run
  generalize (if (decide (shortfall > 0) || freeCap == 0 && lockV == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) =
    true then rawB else reqQty) = rawClose at run
  generalize hK : (fun __x : Ptr × UInt64 => (stackAlloc 40 >>= _ : SolanaM Unit)) = K at run
  svm_symexec run 1
  have hA (x : Ptr × UInt64) (run : K x settled₂ = .ok () sPost) : LiqOut b (mode == 1) hCpi sPost := by
    subst hK
    svm_symexec run
    have rt8 : RtMeta settled settled₈ := by
      rw [hsettled₈, hsettled₇, hsettled₆, hsettled₅, hsettled₄, hsettled₃, hsettled₂, hsettled₁]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have b2 : freshCtx.toNat + 40 ≤ settled.stackSp.toNat := by svm_frame_arith
    obtain ⟨_, sL, hLoop, run⟩ := (bind_ok_iff ..).mp run
    have ⟨t1, t2⟩ := hstack
    have ⟨lf, t3, t4⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by omega) hLoop
    have c2 := c1.stackOnly f (((hframe.weaken_below (V := fun _ => False) (by
      foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx])).to_memStackOr (by omega)).trans_same
      (lf.to_memStackOr (by omega)))
    have upL : sL.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have rt := (rt.trans rt8).trans (checkAllLegsFreshLoop_rt hLoop)
    have roomL : StackRoom sL 2000 := ⟨by omega, upL⟩
    clear hframe hstack
    obtain ⟨availCap, sAv, hAv, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨hadd, hAvEq, _, hAvS⟩ := (checkedAdd64_ok_iff ..).mp hAv
    subst sAv
    subst hAvEq
    have hPortStep : ∃ sH, StepOK sL sH 64 ∧ RtMeta sL sH ∧
        (do
          SolanaM.require (mode == 1 || decide (shortfall > 0)) PErr.invalidParams
          let markP ← Market.get_markPrice mP
          let closeEff ← sideEffQty mP side rawClose
          let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
          let maxFee ← Math.mulDiv64 notional (← Market.get_liqFeeBps mP) BPS_DEN
          let liqFee := if maxFee < freeCap + lockV then maxFee else freeCap + lockV
          if rawB - rawClose > 0 then
            let minMm ← Market.get_minMm mP
            let mmBps ← Market.get_mmBps mP
            let isLong := side == SIDE_LONG
            let oiSide ← loadU64 mP (if isLong then Market.oiLongOff else Market.oiShortOff)
            let rawSide ← loadU64 mP (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
            let remEff ← effQtyCeil (rawB - rawClose) oiSide rawSide
            let remCap ← legCloseCap (rawB - rawClose) oiSide rawSide
            let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
            let postAvail := (freeCap + lockV) - liqFee
            let postEq ← checkedAdd64 postAvail posPnl
            SolanaM.require (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
              PErr.invalidParams
          if liqFee > 0 then
            let feeFree := if liqFee < freeCap then liqFee else freeCap
            let feeLock := liqFee - feeFree
            if feeFree > 0 then PortfolioHeader.set_capital pP (freeCap - feeFree)
            if feeLock > 0 then
              Leg.set_lockedMm (legPtrAt pP slotIdx) (lockV - feeLock)
              let _ ← PortfolioHeader.sub_totalLockedMm pP feeLock
            let _ ← Dex.sub_totalCapital dP liqFee
            let _ ← Dex.sub_vaultBalance dP liqFee
            let dec ← Dex.get_decimals dP
            let bump ← Dex.get_vaultBump dP
            Percolator.Core.Impl.runLiqFeeCpi (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5)
              (b.slotPtr 6) dec bump liqFee
          if mode == 1 then
            SolanaM.require (shortfall == 0) PErr.insufficientMargin
            SolanaM.require (UInt64.ofNat metas.length >= 9) Err.notEnoughAccountKeys
            let liqPfl ← AccountView.nextCursor (b.slotPtr 6)
            let liqOwner ← AccountView.nextCursor liqPfl
            AccountView.requireNonDup liqPfl PErr.aliasedAccounts
            AccountView.requireNonDup liqOwner PErr.aliasedAccounts
            AccountView.requireSigner liqOwner
            AccountView.requireWritable liqPfl
            requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
            checkOwnedMagic liqPfl b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
            let lData := AccountView.dataPtr liqPfl
            PortfolioHeader.require_dex lData (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch
            PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
            let oiSide ← if side == SIDE_LONG then Market.get_oiLong mP else Market.get_oiShort mP
            SolanaM.require (oiSide > 0) PErr.adlHaircutActive
            let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr (b.slotPtr 1)) mid
            let liqSide ← Leg.get_side (legPtrAt lData liqSlot)
            SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
            let _ ← settleAndRefreshLeg dP mP lData liqSlot slot false
            creditLegRaw mP lData liqSlot side rawClose slot
            requirePortfolioIm lData freshCtx slot
          else
            if (← Market.get_status mP) == STATUS_WINDDOWN then
              if side == SIDE_LONG then
                closeSingleLegSide mP Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
              else
                closeSingleLegSide mP Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
            else
              let oiL ← Market.get_oiLong mP
              let oiS ← Market.get_oiShort mP
              let rL ← Market.get_rawBasisLong mP
              let rS ← Market.get_rawBasisShort mP
              let minOi := if oiL < oiS then oiL else oiS
              let oiSide := if side == SIDE_LONG then oiL else oiS
              let rawSide := if side == SIDE_LONG then rL else rS
              let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
              let eff := if effProp < minOi then effProp else minOi
              let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
              let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
              let remOi := minOi - eff
              let sameSideRem := if side == SIDE_LONG then rL' else rS'
              let belowFloor :=
                (eff == minOi && sameSideRem > 0) ||
                (eff < minOi &&
                 ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
                  (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
              if belowFloor then
                Market.set_status mP STATUS_WINDDOWN
                if side == SIDE_LONG then
                  closeSingleLegSide mP Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
                else
                  closeSingleLegSide mP Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
              else
                let oiL' := oiL - eff
                let oiS' := oiS - eff
                SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
                Market.set_oiLong mP oiL'
                Market.set_oiShort mP oiS'
                Market.set_rawBasisLong mP rL'
                Market.set_rawBasisShort mP rS'
                Market.set_adlLong mP (← deriveAdlU64 oiL' rL')
                Market.set_adlShort mP (← deriveAdlU64 oiS' rS')
          debitLegRaw mP pP slotIdx rawClose slot
          freeLegIfEmpty pP slotIdx) sH = .ok () sPost := by
      rcases ifRun run with ⟨_, run⟩ | ⟨_, run⟩
      · peel run with totMm sMm hMm
        have hSmm := sumPortfolioMmLoop_pure _ _ _ _ _ _ hMm
        subst sMm
        peel run with portEq sEq hEq
        obtain ⟨hOkEq, hRtEq⟩ := sumPortfolioEqLoop_step_liq pP freshCtx slot 0 freeCap portEq sL sEq
          (roomL.mono (by decide)) hEq
        obtain ⟨_, run⟩ := bind_require_ok run
        exact ⟨sEq, hOkEq, hRtEq, run⟩
      · exact ⟨sL, StepOK.refl _ 64, ⟨rfl, rfl, rfl, rfl⟩, run⟩
    obtain ⟨sH, k0, rt0, run⟩ := hPortStep
    have c2 := c2.stackOnly f k0.2.1
    have rt := rt.trans rt0
    have upL : sH.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans k0.1.2 upL
    have roomL : StackRoom sH 1936 := ⟨by have := k0.1.1
                                          have := roomL.1
                                          omega, upL⟩
    svm_symexec run 6 using [Percolator.Core.Kernels.sideEffQty]
    have hModeOrSf : mode = 1 ∨ shortfall > 0 := by assumption
    obtain ⟨closeEff, s1, hk, run⟩ := (bind_ok_iff ..).mp run
    have k1 := (effQtyCeil_spec ⟨by have := roomL.1
                                    omega, upL⟩ hk).2
    have rt := rt.trans (effQtyCeil_rt hk)
    peel_step_rt notional, s2, k2, k1, roomL, rt, run, (fun r h => (mulDiv64Ceil_step r h).2.2), mulDiv64Ceil_rt
    svm_symexec run 1
    peel_step_rt maxFee, s3, k3, k2, roomL, rt, run, (fun r h => (mulDiv64_step r h).2.2), mulDiv64_rt
    generalize hfee : (if maxFee < freeCap + lockV then maxFee else freeCap + lockV) = fee at run
    extract_lets isLong postAvail jpD jpM feeFree feeLock jpX jpL at run
    generalize hK : (fun __r : Unit => if fee > 0 then _ else jpM ()) = K at run
    have hTail {s0 sC : SvmState} {D : Dex} {M0 : Market} {Hc : PortfolioHeader} {Lc : Leg}
        (c : Ctx s0 sC dP mP pP (legPtrAt pP slotIdx) D M0 Hc Lc) (actC : Lc.active ≠ 0) (room : StackRoom sC 128)
        (hM0 : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN) (h : jpM () sC = .ok () sPost) :
        ((mode == 1) = false ∧ TailOut dP mP pP slotIdx s0 D M0 Hc Lc sPost) ∨
          ((mode == 1) = true ∧ ∃ shortfall mid cur raw fc side,
            takeover b shortfall mid cur raw fc slotIdx side sC = .ok () sPost) := by
      have live : M0.status ≠ STATUS_RESOLVED := hM0.elim (· ▸ by decide) (· ▸ by decide)
      have fin {s : SvmState} {M : Market} (c : Ctx s0 s dP mP pP (legPtrAt pP slotIdx) D M Hc Lc)
          (dm : DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M) (room : StackRoom s 40)
          (h : (debitLegRaw mP pP slotIdx rawClose slot >>= fun _ => freeLegIfEmpty pP slotIdx) s = .ok () sPost) :
          TailOut dP mP pP slotIdx s0 D M0 Hc Lc sPost := by
        obtain ⟨_, sK, hDebit, hFree⟩ := (bind_ok_iff ..).mp h
        obtain ⟨M', H', L', cD, dmD, hpD, actD, lkD⟩ := debit_dm pf' hi c actC room hDebit
        exact ⟨sK, M', H', L', cD, dm.trans dmD, hpD, actD, lkD, hFree⟩
      simp -zeta +zetaDelta only at h
      rcases ifRun h with ⟨m1, h⟩ | ⟨m0, h⟩
      · subst hdP hmP hpP
        exact .inr ⟨m1, _, _, _, _, _, _, h⟩
      refine .inl ⟨Bool.eq_false_iff.mpr m0, ?_⟩
      have dm0 : DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M0 := .refl
      ctx_peel_step h
      rcases ifRun h with ⟨-, h⟩ | ⟨hNW, h⟩
      case' inl => have room := room.mono (show 64 ≤ 128 by decide)
      case' inr =>
        have actM0 : M0.status = STATUS_ACTIVE := hM0.resolve_right fun hw => hNW (by simpa [c.rm] using hw)
        have adl {s : SvmState} {Mx : Market} {oi raw : UInt64} {N : Nat} {k : UInt64 → SolanaM Unit}
            (c : Ctx s0 s dP mP pP (legPtrAt pP slotIdx) D Mx Hc Lc) (rm : StackRoom s N) (hle : 8 ≤ N := by decide)
            (h : (deriveAdlU64 oi raw >>= k) s = .ok () sPost) :=
          ctx_step f c rm hle (fun r h => (deriveAdlU64_spec r h).2) h
        ctx_peel h
        obtain ⟨effProp, _, -, c, room, h⟩ := ctx_step f c room (by decide)
          (fun r h => ⟨trivial, (proportionalOiForRawU64_spec r h).2⟩) h
        ctx_peel h
        obtain ⟨_, _, -, c, room, h⟩ := adl c room (by decide) h
        obtain ⟨_, _, -, c, room, h⟩ := adl c room (by decide) h
        rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        case' inl =>
          peel_sp h, room, storeU8_sp
          have room := room.mono (show 64 ≤ 104 by decide)
          obtain ⟨M2, c, dm0⟩ : ∃ M2, Ctx s0 _ dP mP pP (legPtrAt pP slotIdx) D M2 Hc Lc ∧
              DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M2 :=
            ⟨_, c, rfl, id, fun ⟨a1, a2, a3, a4, a5, _⟩ => ⟨a1, a2, a3, a4, a5, fun e => absurd e
              (show STATUS_WINDDOWN ≠ STATUS_RESOLVED by decide)⟩, rfl, .setStatus live (by decide),
              fun _ => ⟨fun h => absurd h live, .inl (.inr ⟨actM0, rfl⟩), rfl,
                fun _ => ⟨Nat.le_refl _, ((congrArg (M0.cumBadDebtPaid + ·) (UInt64.sub_self M0.buffer)).trans
                  (UInt64.add_zero _)).symm⟩,
                fun e => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from e) (by decide)⟩, .refl _⟩
        case inr =>
          ctx_peel_step h
          iterate 4 peel_sp h, room, storeU64_sp
          obtain ⟨_, _, le1, c, room, h⟩ := adl c room (by decide) h
          peel_sp h, room, storeU64_sp
          obtain ⟨_, _, le2, c, room, h⟩ := adl c room (by decide) h
          peel_sp h, room, storeU64_sp
          exact fin c ⟨rfl, id, fun ⟨_, _, a3, a4, a5, a6⟩ => ⟨UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le1),
            UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le2), a3, a4, a5, a6⟩, rfl, .ofEq rfl, fun _ => .ofEq rfl,
            .refl _⟩ (room.mono (by decide)) h
      all_goals
        rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        all_goals
          obtain ⟨_, s5, hClose, h⟩ := (bind_ok_iff ..).mp h
          obtain ⟨-, r1, r2⟩ := closeSingleLegSide_foot (Nat.le_trans (by decide) room.1) hClose
          obtain ⟨M3, c, relC⟩ := close_rel f c (room.mono (by decide)) hClose
            (by first | exact .inl rfl | exact .inr rfl)
          have ⟨r3, r4⟩ := room
          exact fin c (dm0.trans (DM.ofRel relC rfl rfl (absurd · (by decide))
            fun _ hk => hk.imp_right (·.imp_right fun h => h.1))) ⟨by omega, by omega⟩ h
    have hFee {sM : SvmState} (kM : StepOK sH sM 64) (rt : RtMeta (b.sPreCpi hCpi) sM)
        (run : K () sM = .ok () sPost) : LiqOut b (mode == 1) hCpi sPost := by
      subst hK
      have c := c2.stackOnly f kM.2.1
      have act1 : L1.active ≠ 0 := fun e => act (i3 ▸ e)
      rcases ifRun run with ⟨hfPos, h⟩ | ⟨-, run⟩
      · have room := stepRoom kM roomL 1100
        have lockEq : L1.lockedMm = lockV := (congrArg Leg.lockedMm c1.rl).symm.trans hll
        have flLe : feeLock.toNat ≤ lockV.toNat := feeLock_le hadd hfee
        rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        case' inl => peel_sp_rt h, room, rt, storeU64_sp, set_capital_rt
        all_goals
          obtain ⟨H2, c, e2⟩ : ∃ H2, Ctx b.sPre _ dP mP pP (legPtrAt pP slotIdx) D1 M1 H2 L1 ∧
            (H2.magic, H2.dex, H2.totalLockedMm, H2.totalMm, H2.totalIm) =
              (H1.magic, H1.dex, H1.totalLockedMm, H1.totalMm, H1.totalIm) := ⟨_, c, rfl⟩
          simp -zeta +zetaDelta only at h
          rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
          case' inl =>
            peel_sp_rt h, room, rt, storeU64_sp, set_lockedMm_rt
            peel_sp_rt h, room, rt, kSubU64At_sp, sub_totalLockedMm_rt
          all_goals
            obtain ⟨H3, L3, c, e3, a3, l3⟩ : ∃ H3 L3, Ctx b.sPre _ dP mP pP (legPtrAt pP slotIdx) D1 M1 H3 L3 ∧
                (H3.magic, H3.dex) = (H1.magic, H1.dex) ∧ L3.active = L1.active ∧ LegMove H1 H3 L1 L3 := by
              obtain ⟨m2, d2, t2, mm2, im2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e2
              refine ⟨_, _, c, Prod.ext m2 d2, rfl, ?_, fun _ => by simp only [legVal, mm2],
                fun _ => by simp only [legVal, im2], ?_⟩
              · first
                  | exact fun _ => congrArg (· + legVal Leg.lockedMm L1) (congrArg UInt64.toNat t2)
                  | intro _
                    have ro' : feeLock.toNat ≤ H1.totalLockedMm.toNat := t2 ▸ ro
                    simp only [legVal, act1, ↓reduceIte]
                    show (H2.totalLockedMm - feeLock).toNat + L1.lockedMm.toNat =
                      H1.totalLockedMm.toNat + (lockV - feeLock).toNat
                    rw [t2, lockEq, u64_sub_toNat ro', u64_sub_toNat flLe]
                    omega
              · first
                  | exact id
                  | intro hf hOr
                    obtain ⟨z1, z2, z3⟩ := hf hOr
                    refine ⟨z1, z2, ?_⟩
                    have lv0 : lockV = 0 := lockEq.symm.trans z3
                    have fl0 : feeLock = 0 :=
                      UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero
                        (Nat.le_trans flLe (Nat.le_of_eq (congrArg UInt64.toNat lv0))))
                    show lockV - feeLock = 0
                    rw [lv0, fl0, UInt64.sub_zero]
            peel_sp_rt h, room, rt, kSubU64At_sp, sub_totalCapital_rt
            have capLe := ro
            peel_sp_rt h, room, rt, kSubU64At_sp, sub_vaultBalance_rt
            have vbLe := ro
            ctx_peel h
            unfold Percolator.Core.Impl.runLiqFeeCpi at h
            obtain ⟨_, sC, hX, h⟩ := (bind_ok_iff ..).mp h
            have hm1 : (mode == 1) = true := beq_iff_eq.mpr <| hModeOrSf.resolve_right fun hPos => by
              obtain ⟨z1, z2⟩ := hSfZero fun e => Nat.ne_of_gt (u64_pos_iff.mp hPos) (congrArg UInt64.toNat e)
              have f0 : fee = 0 := by rw [← hfee, hfc.symm.trans z1, hll.symm.trans z2, UInt64.add_zero,
                ite_eq_right (UInt64.not_lt.mpr UInt64.zero_le)]
              exact Nat.ne_of_gt (u64_pos_iff.mp hfPos) (congrArg UInt64.toNat f0)
            subst hH hL hdP hmP hpP
            exact .inr ⟨slotIdx, fee, _, _, _, sC, D1, M1, H3, L3, hi, u64_pos_iff.mp hfPos, hm1, rt, room, hX, c,
              dm, capLe, vbLe, e3.trans hp1, fun e => act1 (a3 ▸ e), legMove_trans bal l3, act0, live1,
              fun roomC actC hStC => hTail Ctx.init actC roomC hStC h⟩
      subst hH hL hdP hmP hpP
      exact .inl ⟨slotIdx, _, D1, M1, H1, L1, hi, c, dm, hp1, act1, bal, stepRoom kM roomL 700,
        act0 ▸ by decide, hTail c act1 (stepRoom kM roomL 128) hM1 run⟩
    rcases ifRun run with ⟨-, run⟩ | ⟨-, run⟩
    · svm_symexec run 4
      peel_step_rt remEff, s4, k4, k3, roomL, rt, run, (fun r h => (effQtyCeil_spec r h).2), effQtyCeil_rt
      peel_step_rt remCap, s5, k5, k4, roomL, rt, run, (fun r h => (legCloseCap_spec r h).2), legCloseCap_rt
      peel_step_rt remMm, s6, k6, k5, roomL, rt, run,
        (fun r h => (computeMarginWithAdlFloor_spec r h).2), computeMarginWithAdlFloor_rt
      svm_symexec run 2
      exact hFee (k6.mono (by decide)) rt run
    · exact hFee (k3.mono (by decide)) rt run
  svm_symexec +split run
  all_goals first
    | exact hA _ run
    | omega
end Body
section Takeover
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
/-- **Mode-1 takeover body of `handleLiquidate`.** With the victim's portfolio at `Q.p true` (leg `i`, active)
    and the liquidator's at `Q.p false`, a successful run of the handler's tail (open-interest guard, liquidator
    leg lookup or allocation, side check, settlement, credit of `raw`, initial-margin check, then the victim's
    debit of `raw` and leg release) keeps the trade relation: the dex magic, quote mint, vault key and vault
    balance, `DexBucketsConserved`, `MktGlobalInv`, the market magic, dex key and frozen fields, and for both
    portfolios the header magic and dex key and the equality of `totalLockedMm` with the sum of leg locks. -/
private theorem dex_eq_of_frame {d : Ptr} (vd : SpanValid d Dex.size) {W : Ptr → Prop} {s t : SvmState}
    (fr : SymFrame W s t) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (disj : ∀ x, W x → ¬ inSpan d Dex.size x) : Dex.read t d = Dex.read s d :=
  Dex.read_eq_of_memStackOr vd (fr.mem.to_memStackOr hH) fun x hx hw => disj x hw hx
private theorem notD_rec {Q : Quad} (qf : QF Q) (b : Bool) :
    ∀ x, Rec (Q.p b) 976 x → ¬ inSpan Q.d Dex.size x := fun x hx =>
  not_inSpan_of_spansDisjoint (qf.f b).dp (rec_span (qf.f b).vp (by decide)
    (TxCpiFrameAuto.Rec.iff_sub.mp hx))
private theorem notD_sol {Q : Quad} (qf : QF Q) :
    ∀ x, SolventW Q.m x → ¬ inSpan Q.d Dex.size x := fun x hx =>
  not_inSpan_of_spansDisjoint (qf.f true).dm (rec_span (qf.f true).vm (by decide : 456 ≤ Market.size.toNat) (by
    have := hx
    simp only [SolventW] at this
    exact this.2.1))
theorem liq_mode1_body_pres {Q : Quad} {s t : SvmState} {i key mid fc cur raw : UInt64} {side : UInt8} (qf : QF Q)
    (hi : i < MAX_LEGS) (act : (Leg.read s (legPtrAt (Q.p true) i)).active ≠ 0) (hr : 608 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let oiSide ← if side == SIDE_LONG then Market.get_oiLong Q.m else Market.get_oiShort Q.m
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← findOrAllocLegSlot (Q.p false) key mid
      let liqSide ← Leg.get_side (legPtrAt (Q.p false) liqSlot)
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg Q.d Q.m (Q.p false) liqSlot cur false
      creditLegRaw Q.m (Q.p false) liqSlot side raw cur
      requirePortfolioIm (Q.p false) fc cur
      debitLegRaw Q.m (Q.p true) i raw cur
      freeLegIfEmpty (Q.p true) i) s = .ok () t) :
    TR Q s t ∧ (Dex.read t Q.d).totalRewards = (Dex.read s Q.d).totalRewards ∧
      SymFrame (TradeW SolventW Q.d Q.m (Q.p true) (Q.p false)) s t ∧ StackStep s t 608 := by
  svm_symexec +split h using [alloc_rule, settle_rule, credit_rule, requirePortfolioIm_foot, debit_rule, free_rule]
  all_goals first
    | with_reducible exact TA.at (by assumption) (by ta_chain) (by assumption)
    | (refine ⟨.trans (TA.toTR (by ta_chain)) hfreeLegIfEmpty_1, ?_, by foot_done⟩
       have vd := (qf.f true).vd
       have sp2 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₂.spLe hfindOrAllocLegSlot_4
       have sp3 : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe sp2
       have sp4 : s₄.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₄.spLe sp3
       have notD (b : Bool) x (hx : SolventW Q.m x ∨ Rec (Q.p b) 976 x) :=
         hx.elim (notD_sol qf x) (notD_rec qf b x)
       have e0 := dex_eq_of_frame vd hF₁ hH (notD_rec qf false)
       have eC := dex_eq_of_frame vd hF₃ sp2 (notD false)
       have eI := dex_eq_of_frame vd hF₄ sp3 fun _ => False.elim
       have eD := dex_eq_of_frame vd hF₅ sp4 (notD true)
       have eF := dex_eq_of_frame vd hF₆ (Nat.le_trans hF₅.spLe sp4) (notD_rec qf true)
       exact (congrArg Dex.totalRewards (eF.trans (eD.trans (eI.trans eC)))).trans
         (hsettleAndRefreshLeg_2.trans (congrArg Dex.totalRewards e0)))
/-- A non-duplicate slot with its 88-byte header, data and realloc padding fits in its serialized stride. -/
theorem slot_stride (b : TxSlotBundle c metas signers ix w.progId n) {i : Fin n} (hnd : b.nonDup i = true)
    (hk : i.val < b.specs.length) :
    88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.specs[i.val]'hk).stride.toNat := by
  have hSlot := b.validInput.slotsValid i.val hk
  have info := b.slot_info hnd
  have hNd : (b.specs[i.val]'hk).isDup = false := b.hNonDup i hnd
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hlen : (b.specs[i.val]'hk).dataLen.toNat = (b.acct i).data.size := by
    rw [hSlot.2.2.2.2.2.2.2.1.symm.trans info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bound := accStride_bounds _ hSlot.2.2.2.2.2.2.2.2
  unfold SerializedAccSpec.stride
  simp only [hNd, Bool.false_eq_true, ↓reduceIte]
  dsimp only at bound
  omega
/-- The slots of a bundle lie between the start of the account region and the slot pointer of every later
    account: that pointer is in no dirty slot of the bundle. -/
theorem next_clean (b : TxSlotBundle c metas signers ix w.progId n) {k : Nat} (hn : n ≤ k) (hk : k < metas.length)
    (l : List Nat) : ACC_MEM_LO.toNat ≤ (b.slotPtr k).toNat ∧ ¬ b.inDirtySlots l (b.slotPtr k) := by
  have hl : b.specs.length = metas.length := txAccSpecs_length ..
  have pk := b.validInput.accPtr_toNat (k := k) (by omega)
  unfold TxSlotBundle.slotPtr at pk ⊢
  refine ⟨by omega, ?_⟩
  rintro ⟨i, -, hnd, hIn⟩
  have hi : i.val < b.specs.length := by omega
  have := slot_stride b hnd hi
  have := b.validInput.accPtr_toNat (Nat.le_of_lt hi)
  have mono := accOffsetNat_mono (accs := b.specs) (i := i.val + 1) (j := k) (by omega) (by omega)
  rw [accOffsetNat_succ hi] at mono
  unfold inSlotFull inSpanNat TxSlotBundle.slotPtr at hIn
  omega
/-- The dirty-slot predicates of the seven-slot bundle hold for any longer bundle of the same transaction whose
    first seven slots are non-duplicates. -/
theorem dirty_up (b : TxSlotBundle c metas signers ix w.progId 7) (b' : TxSlotBundle c metas signers ix w.progId n)
    (h7 : 7 ≤ n) (nd' : ∀ j : Fin n, j.val < 7 → b'.nonDup j = true) {l : List Nat} {x : UInt64} :
    (b.inDirtySlots l x → b'.inDirtySlots l x) ∧ (b.inDirtyDataSlots l x → b'.inDirtyDataSlots l x) :=
  ⟨fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩, fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩⟩
/-- What a successful `takeover` establishes: the nine-slot bundle `b9` whose slot 7 is the liquidator's
    portfolio (a non-duplicate, writable, program-owned portfolio account `l`), the layout `QF` of the four
    records, the trade relation over the run, and the frame of the run on the data of slots 0, 1, 2 and 7. -/
structure Taken (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (b9 : TxSlotBundle c metas signers ix w.progId 9) (l : ChainAcct) (s sPost : SvmState) : Prop where
  nd : ∀ j : Fin 9, j.val < 7 ∨ j = 7 → b9.nonDup j = true
  acct : c.accts (b9.key 7) = some l
  isPfl : IsPflAcct w.progId l
  writable : metaIsWritable metas (b9.key 7) = true
  owner8 : (pflOf l).owner = b9.key 8 ∧ b9.key 8 ∈ signers
  qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩
  tr : TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩ s sPost
  rewardsEq : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read s (b.dataPtr 0)).totalRewards
  frame : MemStackOr s sPost (b9.inDirtyDataSlots [0, 1, 2, 7])
private theorem next_slot_cursor {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {n k : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (hk1 : k + 1 < metas.length) (hk : k < n)
    {s : SvmState} {p : Ptr} (nd : b.nonDup ⟨k, hk⟩ = true)
    (keep : AccMemUnchanged b.sPre s (b.slotPtr k) 88)
    (hcur : AccountView.nextCursor (b.slotPtr k) s = .ok p s) : b.slotPtr (k + 1) = p := by
  have info := b.slot_info nd
  have hMem : s.mem (b.slotPtr k) = (b.sPreCpi hCpi).mem (b.slotPtr k) :=
    (keep _ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩).symm.trans (congrFun (b.sPreCpi_mem hCpi) _).symm
  have nc := LinkedCpiAuto.nextCursor_of_hdr_agree (s0 := b.sPreCpi hCpi) (s1 := s) (acc := b.slotPtr k)
    hMem (fun _ => (b.slot_hdr_info_of_unchanged nd keep).2.2.1.trans info.2.2.2.2.2.2.1.symm)
    ((b.validInputWithCpi hCpi).nextCursor_at (k := k) (txAccSpecs_length .. ▸ Nat.lt_of_succ_lt hk1))
  exact (SvmStep.ok.inj (nc.symm.trans hcur)).1
private theorem takeover_keep8 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {w : TypedWorld} {hCpi : VerifyCpiHandler} (b9 : TxSlotBundle c metas signers ix w.progId 9)
    {s : SvmState} {l : ChainAcct} {liqOwner : Ptr} (h8 : 8 < metas.length) (n7 : b9.nonDup 7 = true)
    (n8 : b9.nonDup 8 = true)
    (fr9 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ b9.inDirtySlots [0, 1, 2, 5, 3] y → s.mem y = b9.sPre.mem y)
    (hl : c.accts (b9.key 7) = some l) (sl : l.data.size = PflOff.size.toNat)
    (vl : SpanValid (b9.dataPtr 7) PflOff.size)
    (keep7 : AccMemUnchanged b9.sPre s (b9.slotPtr 7) 88)
    (hcur1 : AccountView.nextCursor (b9.slotPtr 7) s = .ok liqOwner s)
    (hsig : s.readU8 (liqOwner + ABI.accIsSignerOffset) ≠ 0)
    (hkey : readPubkey s (b9.dataPtr 7 + PortfolioHeader.ownerOff) = readPubkey s (AccountView.keyPtr liqOwner)) :
    (pflOf l).owner = b9.key 8 ∧ b9.key 8 ∈ signers := by
  obtain rfl := next_slot_cursor (hCpi := hCpi) b9 h8 (by decide) n7 keep7 hcur1
  have keep8 := clean_of_slots (b := b9) (i := 8) fr9 (SlotFrameAuto.slotPrefix (i := 8) (w := 88) n8 (by decide))
    n8 (by decide)
  have agree7 := clean_of_slots (b := b9) (i := 7) fr9 (FrameAuto.slot_data_span (i := 7) (w := PflOff.size) n7
    (Nat.le_add_right_of_le (acctFit b9 hl sl))) n7 (by decide)
  obtain ⟨-, hHi, -, -, -, -, -, hSigIff, -⟩ := b9.slot_info n8
  rw [show (8 : Fin 9).val = 8 from rfl] at hHi hSigIff keep8
  have ⟨hOff, h88⟩ : ABI.accIsSignerOffset.toNat = 1 ∧ (88 : UInt64).toNat = 88 := ⟨rfl, rfl⟩
  have hPt : (b9.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b9.slotPtr 8).toNat + 1 := by
    rw [u64_add_toNat_noWrap (a := b9.slotPtr 8) (b := ABI.accIsSignerOffset) (by omega), hOff]
  have sig8 : b9.key 8 ∈ signers := hSigIff.mp ((keep8 (b9.slotPtr 8 + ABI.accIsSignerOffset) ⟨by omega, by
    rw [h88, hPt]
    exact Nat.add_lt_add_left (by decide) _⟩).symm ▸ hsig)
  have hHdr7 : (PortfolioHeader.read s (b9.dataPtr 7)).owner = (PortfolioHeader.read b9.sPre (b9.dataPtr 7)).owner :=
    congrArg PortfolioHeader.owner (PortfolioHeader.read_eq_of_mem_agree (Specs.legLayout.hdrSpan_valid vl)
      fun x hx => agree7 x (Specs.legLayout.hdrSpan_sub_totalSpan hx))
  have hAc7 : b9.acct 7 = l := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, hl]
  have rL7 := hAc7 ▸ PortfolioHeader.readBytes_eq_read_pre b9 n7
    (hAc7 ▸ Nat.le_trans (by decide) (Nat.le_of_eq sl.symm))
  exact ⟨((congrArg PortfolioHeader.owner rL7).trans hHdr7.symm).trans
    (hkey.trans (b9.slot_hdr_info_of_unchanged n8 keep8).1), sig8⟩
/-- **Mode-1 takeover from a mid-run state.** If account memory outside slots 0, 1, 2, 5 and 3 is still as
    serialized at `s`, the victim's leg `i` is active there and 608 bytes of stack are left, a successful
    `takeover` yields `Taken`: slot 7 follows slot 6 by the cursor, its marker byte makes it a non-duplicate,
    the ownership, length, magic and writable checks identify the liquidator's portfolio account, and slot 8
    is its signing owner. -/
theorem liq_takeover {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix w.progId 7) (nd : ∀ i, b.nonDup i = true) (En : LiqEntry w hB b nd hCpi)
    {s sPost : SvmState} {shortfall mid cur raw fc i : UInt64} {side : UInt8} (hi : i.toNat < 8)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → s.mem x = b.sPre.mem x)
    (act : (Leg.read s (legPtrAt (b.dataPtr 2) i)).active ≠ 0) (room : StackRoom s 608)
    (run : takeover b shortfall mid cur raw fc i side s = .ok () sPost) :
    ∃ (b9 : TxSlotBundle c metas signers ix w.progId 9) (l : ChainAcct), Taken w b b9 l s sPost := by
  unfold takeover at run
  svm_symexec run 14
  have hl : b.specs.length = metas.length := txAccSpecs_length ..
  have h9 : 9 ≤ metas.length := by
    have le := UInt64.le_iff_toNat_le.mp hreq_1
    rw [UInt64.toNat_ofNat'] at le
    exact Nat.le_trans le (Nat.mod_le _ _)
  have h8 : 8 < metas.length := Nat.lt_of_lt_of_le (by decide) h9
  obtain rfl : b.slotPtr 7 = liqPfl := next_slot_cursor (hCpi := hCpi) b (by omega) (by decide) (nd 6)
    (clean_of_slots frame (SlotFrameAuto.slotPrefix (nd 6) (by decide)) (nd 6) (by decide)) hcursor
  have ndAt {k : Nat} (h7k : 7 ≤ k) (hk : k < metas.length) (hm : s.readU8 (b.slotPtr k) = 255) :
      (b.specs[k]'(hl ▸ hk)).isDup = false :=
    have cl := next_clean b (by omega) hk [0, 1, 2, 5, 3]
    nonDup_of_marker_on_validInput b.validInput (hl ▸ hk) ((frame _ cl.1 cl.2).symm.trans hm)
  have nd7 := ndAt (Nat.le_refl 7) (by omega) ((requireNonDup_ok_iff ..).mp hrequireNonDup).1
  let b9 : TxSlotBundle c metas signers ix w.progId 9 := ⟨hB, h9, fun j =>
    !((txAccSpecs c metas signers)[j.val]'(txAccSpecs_length c metas signers ▸
      Nat.lt_of_lt_of_le j.isLt h9)).isDup,
    fun j h => by simpa only [Bool.not_eq_true'] using h⟩
  have nd9 : ∀ j : Fin 9, j.val < 7 ∨ j = 7 → b9.nonDup j = true := fun j hj =>
    hj.elim (fun h => (congrArg (!·) (b.hNonDup ⟨j.val, h⟩ (nd _))).trans rfl)
      (fun e => e ▸ (congrArg (!·) nd7).trans rfl)
  have n7 := nd9 7 (.inr rfl)
  have up := @dirty_up _ _ _ _ _ _ b b9 (by decide) (fun j h => nd9 j (.inl h))
  have fr9 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ b9.inDirtySlots [0, 1, 2, 5, 3] y → s.mem y = b9.sPre.mem y :=
    fun y hy hn => frame y hy fun h => hn (up.1 h)
  have keep7_92 := clean_of_slots (b := b9) fr9 (SlotFrameAuto.slotPrefix (i := 7) (w := 92) n7 (by decide))
    n7 (by decide)
  have agree : ∀ x : UInt64, inSpanNat (b9.slotPtr 7) 92 x → s.mem x = b9.sPre.mem x := fun x hx =>
    (keep7_92 x hx).symm
  have info7 := b9.slot_info n7
  rw [show (7 : Fin 9).val = 7 from rfl] at info7
  have pid : readPubkey s b.progIdPtr = w.progId := by
    refine (LinkedCpiAuto.readPubkey_progId_of_outside_slots b.validInput fun x hx => frame x (by omega) ?_).trans
      b.lift_progId
    rintro ⟨j, -, hnd, hIn⟩
    have hj : j.val < b.specs.length := by omega
    have := slot_stride b hnd hj
    have := b.validInput.accPtr_toNat (Nat.le_of_lt hj)
    have := accOffsetNat_add_stride_le_total hj
    unfold inSlotFull inSpanNat TxSlotBundle.slotPtr at hIn
    omega
  obtain ⟨l, hl', ol, sl, ml, vl⟩ := b9.unpack_owned_magic_slot_of_agree (s := s) n7 (by decide) agree
    (howned.trans pid) howned_1 howned_2
  have wr7 : metaIsWritable metas (b9.key 7) = true := info7.2.2.2.2.2.2.2.2.1.mp (by
    have off : ABI.accIsWritableOffset.toNat = 2 := rfl
    have nw := u64_add_toNat_noWrap (a := b9.slotPtr 7) (b := ABI.accIsWritableOffset) (by omega)
    exact agree (b9.slotPtr 7 + ABI.accIsWritableOffset) ⟨by omega, by omega⟩ ▸ hrequireWritable)
  have keep7 : AccMemUnchanged b9.sPre s (b9.slotPtr 7) 88 := fun x hx => keep7_92 x ⟨hx.1, by
    rw [show (7 : Fin 9).val = 7 from rfl]
    exact Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : (88 : UInt64).toNat ≤ (92 : UInt64).toNat) _)⟩
  have hs8 := next_slot_cursor (hCpi := hCpi) b9 h8 (by decide) n7 keep7 hcursor_1
  have nd8 := ndAt (by decide) h8 ((requireNonDup_ok_iff ..).mp (hs8 ▸ hrequireNonDup_1)).1
  have owner8 := takeover_keep8 (hCpi := hCpi) b9 h8 n7 ((congrArg (!·) nd8).trans rfl) fr9 hl' sl vl keep7
    hcursor_1 hrequireSigner hkey_1
  obtain ⟨d, hd, isD⟩ := En.dex
  obtain ⟨m, hm, isM⟩ := En.mkt
  obtain ⟨p, hp, isP⟩ := En.pfl
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := En.dmp.frame
  have dj (j k : Fin 9) (ne : j ≠ k) (hj : j.val < 7 ∨ j = 7) (hk : k.val < 7 ∨ k = 7) {x y : ChainAcct}
      {sx sy : UInt64} (fx : c.accts (b9.key j) = some x) (fy : c.accts (b9.key k) = some y)
      (ex : x.data.size = sx.toNat) (ey : y.data.size = sy.toNat) :=
    b9.lift_disj_data ne (nd9 j hj) (nd9 k hk) (acctFit b9 fx ex) (acctFit b9 fy ey)
  have qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩ := ⟨fun x => by
    cases x
    · exact ⟨pf.vd, pf.vm, vl, pf.dm, dj 0 7 (by decide) (.inl (by decide)) (.inr rfl) hd hl' isD.2.1 sl,
        dj 1 7 (by decide) (.inl (by decide)) (.inr rfl) hm hl' isM.2.1 sl⟩
    · exact pf, fun x => by
    cases x
    · exact dj 7 2 (by decide) (.inr rfl) (.inl (by decide)) hl' hp sl isP.2.1
    · exact dj 2 7 (by decide) (.inl (by decide)) (.inr rfl) hp hl' isP.2.1 sl⟩
  obtain ⟨tr, rew, ft, -⟩ := liq_mode1_body_pres qf (UInt64.lt_iff_toNat_lt.mpr hi) act room.1 room.2 run
  refine ⟨b9, l, nd9, hl', ⟨ol, sl, ml⟩, wr7, owner8, qf, tr, rew, fun x hx => ft.mem x fun h => hx (h.elim
    (fun lt => .inl (Nat.lt_of_lt_of_le lt room.2)) fun h => .inr ?_)⟩
  simp only [TradeW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
  rcases h with h | h | h | h
  · exact slotDirty b9 (nd9 0 (.inl (by decide))) (by decide) (acctFit b9 hd isD.2.1) (rec_span pf.vd (by decide) h)
  · exact slotDirty b9 (nd9 1 (.inl (by decide))) (by decide) (acctFit b9 hm isM.2.1)
      (rec_span pf.vm (by decide) h.2.1)
  · exact slotDirty b9 (nd9 2 (.inl (by decide))) (by decide) (acctFit b9 hp isP.2.1) (rec_span pf.vp (by decide) h)
  · exact slotDirty b9 n7 (by decide) (acctFit b9 hl' sl) (rec_span vl (by decide) h)
end Takeover
/-- Mode-1 liquidation takeover authorization (`Op 12` when `ix[1] = 1`): liquidator portfolio and signing owner. -/
def LiqMode1Auth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) : Prop :=
  ∃ pL, c.accts (slotKey ms 7) = some pL ∧ IsPflAcct w.progId pL ∧ (pflOf pL).owner = slotKey ms 8 ∧
    slotKey ms 8 ∈ sg
/-- Exact Op 12 (`Liquidate`) allowed DEX ops by mode: mode 1 avoids `.badDebt`, mode 0 avoids `.liqFee`. -/
def liqDexOk (ix : ByteArray) (k : DexOp) : Prop :=
  k = .pnl ∨ k = .loser ∨ if byteArrayRead ix 1 = 1 then k = .liqFee else k = .badDebt
theorem liquidate_both_and_auth (w : TypedWorld) {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hScope : w.StepScope .liquidate c metas) :
    StepBoth (DexBucketsRel (liqDexOk ix)) InsRel w (opKept ix .liquidate) .liquidate c
      (commitTx c metas signers sPost) ∧
      ((byteArrayRead ix 1 == 1) = true → LiqMode1Auth w c metas signers) ∧
      DmpAuth w c metas (· ≠ STATUS_RESOLVED) := by
  obtain ⟨b, nd, En, out⟩ := liq_body hB hInv hScope.funds.existing run
  change StepBoth (DexBucketsRel (liqDexOk ix)) InsRel w
    (keptOf true (byteArrayRead ix 1 == 1) (byteArrayRead ix 1 == 1)) .liquidate _ _ ∧ _ ∧ _
  generalize hM1 : (byteArrayRead ix 1 == 1) = m1 at out ⊢
  have ok_of_dm {k : DexOp} (hk : k = .pnl ∨ k = .loser ∨ (m1 = false ∧ k = .badDebt)) : liqDexOk ix k :=
    hk.elim .inl (·.elim (fun e => .inr (.inl e)) fun ⟨hm, hb⟩ => .inr (.inr <|
      (ite_eq_right fun e => Bool.noConfusion (((congrArg (· == 1) e).symm.trans hM1).trans hm)).mpr hb))
  have m1_auth {b9 : TxSlotBundle c metas signers ix w.progId 9} {l : ChainAcct} {s s' : SvmState}
      (T : Taken w b b9 l s s') : LiqMode1Auth w c metas signers :=
    ⟨l, slotKey_eq b9 (i := 7) ▸ T.acct, T.isPfl,
      slotKey_eq b9 (i := 8) ▸ T.owner8.1, slotKey_eq b9 (i := 8) ▸ T.owner8.2⟩
  obtain ⟨d, hd, isD⟩ := En.dex
  obtain ⟨m, hm, isM⟩ := En.mkt
  obtain ⟨p, hp, isP⟩ := En.pfl
  have dmpOf (hL : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED) :
      DmpAuth w c metas (· ≠ STATUS_RESOLVED) :=
    have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) :=
      AbstractSimpleSpecs.accountEq b hm ▸ Market.readBytes_eq_read_pre b (nd 1) (acctFit b hm isM.2.1)
    ⟨⟨d, slotKey_eq b (i := 0) ▸ hd, isD⟩, ⟨m, slotKey_eq b (i := 1) ▸ hm, isM, mR ▸ hL⟩,
      ⟨p, slotKey_eq b (i := 2) ▸ hp, isP⟩⟩
  have E := En.dmp
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := E.frame
  have dirty {i x : UInt64} (hi : i.toNat < 8) (hx : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) i) x ∨ inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
    let ⟨j, hj, _, hm⟩ := E.dirty hi hx
    ⟨⟨j.val, by omega⟩, hj, nd _, hm⟩
  have still {t : SvmState} (fr : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2])) (x : UInt64)
      (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ b.inDirtySlots [0, 1, 2, 5, 3] x) : t.mem x = b.sPre.mem x :=
    slots_of_data fr x hx fun ⟨j, hj, a, e⟩ => hn ⟨j, List.mem_append_left [5, 3] hj, a, e⟩
  have sel (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 7]) : j.val < 7 ∨ j = 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact (Nat.lt_or_ge j.val 7).imp_right fun h => Fin.ext (by omega)
  have wr9 {b9 : TxSlotBundle c metas signers ix w.progId 9} (h7 : metaIsWritable metas (b9.key 7) = true)
      (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : metaIsWritable metas (b9.key j) = true :=
    hj.elim (fun h => En.writable ⟨j.val, by omega⟩ h) (· ▸ h7)
  rcases out with ⟨i, sM, D, M, H, L, R⟩ | ⟨i, fee, dec, bump, sF, sC, D, M, H, L, R⟩
  · have hDmp := dmpOf R.livePre
    rcases R.tail with ⟨rfl, sK, M', H', L', cK, dmK, hpK, actK, lkK, hFree⟩ | ⟨rfl, _, _, _, _, _, _, tk⟩
    · exact ⟨E.finish (fun _ => .refl) R.leg cK ((R.dm.trans (dmK.mono fun _ hk =>
          hk.elim .inl (·.elim (fun e => .inr (.inl e)) fun h => .inr (.inr ⟨rfl, h⟩)))).mono
        fun _ => ok_of_dm) (hpK.trans R.pfl) (legMove_trans R.lock lkK) hFree Ctx.init
        .refl id (.inl R.livePre), fun h => Bool.noConfusion h, hDmp⟩
    · have pre : MemStackOr b.sPre sM (b.inDirtyDataSlots [0, 1, 2]) :=
        R.ctx.w.weaken fun _ hx => dirty R.leg (.inl hx)
      obtain ⟨b9, l, T⟩ := liq_takeover hB b nd En R.leg (still pre) (R.ctx.rl ▸ R.active) (R.room.mono (by decide)) tk
      have up := @dirty_up _ _ _ _ _ _ b b9 (by decide) (fun j h => T.nd j (.inl h))
      have dmNoBd : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read b.sPre (b.dataPtr 0)) D
          (Market.read b.sPre (b.dataPtr 1)) M := R.dm.mono fun _ hk =>
        hk.elim .inl (·.elim (fun e => .inr e) fun ⟨hf, _⟩ => absurd hf (by decide))
      have rewEq : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read b.sPre (b.dataPtr 0)).totalRewards :=
        T.rewardsEq.trans (R.ctx.rd ▸ dexTrace_rewards_eq dmNoBd.dexStep)
      refine ⟨quadStep_of_slots hInv hScope.funds.existing (b := b9) (by decide) (iL := 2) (iS := 7)
        (fun j hj => T.nd j (sel j hj))
        (fun j hj => wr9 T.writable j ((sel j hj).imp_left fun _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          omega)) hd hm hp T.acct isD isM isP T.isPfl
        ((pre.weaken fun x hx => let ⟨j, hj, a, e⟩ := up.2 hx
          ⟨j, List.mem_append_left [7] hj, a, e⟩).trans_same T.frame)
        (fun _ hk => hk.elim .inl (·.elim (fun e => .inr (.inl e)) fun ⟨_, hne⟩ => absurd rewEq hne))
        ((TA.ofCtx T.qf (b := true) R.leg R.ctx (dmNoBd.mono fun _ => Or.imp_right .inl) R.pfl R.lock
          (fun _ => R.active) R.room.2).toTR.trans T.tr)
        R.livePre, fun _ => m1_auth T, hDmp⟩
  have hi := R.leg
  have hm1Eq : byteArrayRead ix 1 = 1 := beq_iff_eq.mp (hM1.trans R.isMode1)
  have hDmp := dmpOf (R.preActive ▸ by decide)
  have pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]) := R.ctx.w.weaken fun _ hx => dirty hi (.inl hx)
  have signer : VaultSigner hCpi w.progId b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF :=
    ⟨hPol, R.rt.1, R.rt.2.1.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2, R.rt.2.2.1,
      R.rt.2.2.2, R.room.mono (by decide)⟩
  obtain ⟨hFr, spC⟩ := xfer_frame b (Nat.le_refl 7) (fun j _ => nd j) En.tokProg pre signer R.xfer
  have roomC : StackRoom sC 608 := by
    have ⟨_, _⟩ := R.room
    have h448 : (448 : UInt64).toNat = 448 := rfl
    have le : (448 : UInt64).toNat ≤ sF.stackSp.toNat := by omega
    have e : sC.stackSp.toNat = sF.stackSp.toNat - 448 := by rw [spC, u64_sub_toNat le, h448]
    exact ⟨by omega, by omega⟩
  have post1 : FeePost (liqDexOk ix) m1 m1 fee (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sF (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sF (b.dataPtr 1)) := by
    rw [R.ctx.rd, R.ctx.rm]
    obtain ⟨e1, e2, e3, e4⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using R.dm.dex
    have cap := R.capital
    have fnd := R.funded
    refine ⟨by rw [e1, e2, e3], e4 ▸ fnd, congrArg (· - fee) e4, fun h => ?_, R.dm.mktInv, R.dm.mkt,
      R.dm.ins, R.dm.bufRel, (R.dm.dexStep.mono fun _ => ok_of_dm).trans (.single ⟨.liqFee,
        .inr (.inr (by simp [hm1Eq])),
        DexStep.liqFee fee R.feePos (UInt64.le_iff_toNat_le.mpr cap) (UInt64.le_iff_toNat_le.mpr fnd)⟩)⟩
    have h1 := R.dm.buckets h
    unfold DexBucketsConserved at h1 ⊢
    show (D.totalCapital - fee).toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat +
      D.totalBuffer.toNat = (D.vaultBalance - fee).toNat
    rw [u64_sub_toNat cap, u64_sub_toNat fnd]
    omega
  have pp1 : PP b.sPre sF (b.dataPtr 2) := ⟨R.ctx.rh ▸ R.pfl, fun h0 => R.ctx.rh ▸ ctx_locks pf hi R.ctx R.lock h0⟩
  have agr (j : Fin 7) (clean : j.val ∉ [5, 3]) {sz : UInt64} {a : ChainAcct}
      (ha : c.accts (b.key j) = some a) (es : a.data.size = sz.toNat) : AccMemUnchanged sF sC (b.dataPtr j.val) sz :=
    clean_of_slots hFr (FrameAuto.slot_data_span (nd j) (Nat.le_add_right_of_le (acctFit b ha es))) (nd j) clean
  have lC : Leg.read sC (legPtrAt (b.dataPtr 2) i) = Leg.read sF (legPtrAt (b.dataPtr 2) i) :=
    Leg.read_eq_of_mem_agree (pf.leg hi).vl fun x hx => agr 2 (by decide) hp isP.2.1 x
      (Specs.legLayout.elemSpan_sub_totalSpan pf.vp hi ((legLayout_ptr _ _).symm ▸ hx))
  have actC : (Leg.read sC (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := lC ▸ R.ctx.rl ▸ R.active
  have mC : Market.read sC (b.dataPtr 1) = Market.read sF (b.dataPtr 1) :=
    Market.read_eq_of_mem_agree pf.vm (agr 1 (by decide) hm isM.2.1)
  have hStC : (Market.read sC (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (b.dataPtr 1)).status = STATUS_WINDDOWN :=
    mC ▸ R.ctx.rm ▸ (R.dm.bufRel (R.preActive ▸ by decide)).mono.elim
      (Or.imp (·.trans R.preActive) (·.2)) fun ⟨_, hr⟩ => absurd hr R.live
  rcases R.tail (roomC.mono (by decide)) actC hStC with ⟨rfl, -⟩ | ⟨rfl, _, _, _, _, _, _, tk⟩
  · exact absurd R.isMode1 (by decide)
  · obtain ⟨b9, l, T⟩ := liq_takeover hB b nd En hi (fun x hx hn => (hFr x hx fun ⟨j, hj, a, e⟩ =>
      hn ⟨j, List.mem_append_right [0, 1, 2] hj, a, e⟩).trans (still pre x hx hn)) actC roomC tk
    have up := @dirty_up _ _ _ _ _ _ b b9 (by decide) (fun j h => T.nd j (.inl h))
    have dmP : DM (liqDexOk ix) true true (Dex.read sC (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
        (Market.read sC (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
      ⟨T.tr.dm.dex, T.tr.dm.buckets, T.tr.dm.mktInv, T.tr.dm.mkt, T.tr.dm.ins, T.tr.dm.bufRel,
        (dexTrace_noFee_of_rewardsEq T.tr.dm.dexStep T.rewardsEq).mono fun _ hk => hk.elim .inl fun e => .inr (.inl e)⟩
    exact ⟨liq_fee_commit hScope.funds hInv h22 hSig hScope.seed b9 (by decide) (q := 7) (.inr (Nat.le_refl 7))
      T.nd hd hm hp T.acct
      isD isM isP T.isPfl (wr9 T.writable) En.tokProg En.vault En.vaultOwner (pre.weaken fun _ => up.2) signer
      R.xfer T.frame post1 pp1 ⟨dmP, T.tr.pp true, T.tr.pp false⟩ (R.preActive ▸ by decide),
      fun _ => m1_auth T, hDmp⟩
/-- **Opcode 12.** The compiled `handleLiquidate` preserves the invariant, the frozen fields and the vault ledger
    inequalities in both modes (0: bankruptcy close with zero fee, 1: takeover by a liquidator portfolio with zero or
    positive fee), for SPL Token v1 and for Token-2022, and keeps `opKept`, `InsRel`, `BufRel` and `DexBucketsRel`
    across every market and DEX. -/
theorem liquidate_both (w : TypedWorld) : HandlerBoth InsRel w .liquidate :=
  fun _ _ _ ix _ _ hB hInv hPol h22 hSig run hScope =>
    let hb := (liquidate_both_and_auth w hB hInv hPol h22 hSig run hScope).1
    ⟨hb.1, hb.2.1, hb.2.2.1, fun d d' hd hd' id id' =>
      let ⟨Dm, eq, tr⟩ := hb.2.2.2.1 d d' hd hd' id id'
      ⟨Dm, eq, tr.mono fun _ hk => hk.elim (fun e => .inr (.inl e))
        (·.elim (fun e => .inr (.inr (.inl e))) fun h => by
          by_cases hm : byteArrayRead ix 1 = 1
          · exact .inl (by simpa [hm] using h)
          · exact .inr (.inr (.inr ⟨hm, by simpa [hm] using h⟩)))⟩, hb.2.2.2.2⟩
/-- Compiled `handleLiquidate` (`Op 12`) in mode 1 enforces `LiqMode1Auth` (slot 7 writable portfolio owned by
    signing slot 8). -/
theorem liq_mode1_auth_spec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.StepScope .liquidate c metas) (hM1 : byteArrayRead ix 1 = 1)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    LiqMode1Auth w c metas signers :=
  (liquidate_both_and_auth w hB hInv hPol h22 hSig run hScope).2.1 (beq_iff_eq.mpr hM1)

/-! ### Market-field frame of all 21 opcodes (#139, #178 / #182) -/
/-- Market relation proved by `HandlerBoth` for each non-vault opcode (`o.code ∉ tokenOpCodes`). -/
def opRel : LiveOp → Market → Market → Prop
  | .resolveMarket => PromiseCoreWaveHandlersSimple.ResolveRel
  | .claimResolved => ClaimRel
  | _ => InsRel
open PromiseCoreWaveHandlersSimple PromiseCoreWaveHandlersVault PromiseCoreWaveHandlersTradeMatcher in
/-- **Shared `HandlerBoth` witness across all 14 non-vault Core opcodes (`o.code ∉ tokenOpCodes`).** -/
theorem nonVault_handlerBoth (w : TypedWorld) (o : LiveOp) (ho : o.code ∉ tokenOpCodes) :
    HandlerBoth (opRel o) w o := match o with
  | .initDex => initDex_both w | .createMarket => createMarket_both w
  | .updateOracle => updateOracle_both w | .initPortfolio => initPortfolio_both w
  | .startWindDown => startWindDown_both w | .resolveMarket => resolveMarket_both w
  | .closeAccount => closeAccount_both w | .setPortfolioMatcher => setPortfolioMatcher_both w
  | .refreshLeg => refreshLeg_both w | .trade => trade_both w | .liquidate => liquidate_both w
  | .clearDeadLeg => clearDeadLeg_both w | .claimResolved => claimResolved_both w
  | .tradeWithMatcher => tradeWithMatcher_both w
  | .depositCollateral | .withdrawCollateral | .depositInsurance | .withdrawInsurance
  | .claimReward | .depositBuffer | .withdrawBuffer => absurd (by decide : _ ∈ tokenOpCodes) ho
/-- **Every compiled Core handler satisfies `HandlerKept`**: `StepFacts`, and each `Market` keeps the fields
    `opKept ix o` or (only on `.closeAccount`) is retired. All 21 opcodes, opcode 12 (`Liquidate`) in both modes. -/
theorem core_handler_kept (w : TypedWorld) (o : LiveOp) : HandlerKept w o :=
  if ho : o.code ∈ tokenOpCodes then PromiseCoreWaveHandlersVault.vaultOpsKept w o ho
  else (nonVault_handlerBoth w o ho).kept
/-- Every opcode already has the stronger field guarantee. Project its common custody proof. -/
theorem core_wave_handlers (w : TypedWorld) : WaveHandlers w :=
  ⟨fun o => (core_handler_kept w o).pres⟩
section Fields
variable {ix : ByteArray} {o : LiveOp} {m' m : Market} (e : opKept ix o m' = opKept ix o m)
include e
/-- Every opcode but 4 (`UpdateOracle`) keeps the four oracle fields. -/
theorem opKept_oracle (h4 : o.code ≠ 4) : oracleF m' = oracleF m := by
  cases o
  all_goals first | exact absurd rfl h4 | exact Option.some.inj (congrArg (·.1) e)
/-- Every opcode but 13 (`ClearDeadLeg`) and a mode-0 `Liquidate` keeps `cumBadDebtPaid`. -/
theorem opKept_bad (h13 : o.code ≠ 13) (h12 : o.code = 12 → byteArrayRead ix 1 = 1) :
    m'.cumBadDebtPaid = m.cumBadDebtPaid := by
  cases o
  case liquidate =>
    simp only [opKept, h12 rfl, beq_self_eq_true] at e
    exact Option.some.inj (congrArg (·.2.1) e)
  all_goals first | exact absurd rfl h13 | exact Option.some.inj (congrArg (·.2.1) e)
/-- Every opcode but 13, 16, 17, 24, 25 and a mode-0 `Liquidate` keeps `buffer`. -/
theorem opKept_buf (hop : o.code ∉ ([13, 16, 17, 24, 25] : List UInt8))
    (h12 : o.code = 12 → byteArrayRead ix 1 = 1) : m'.buffer = m.buffer := by
  cases o
  case liquidate =>
    simp only [opKept, h12 rfl, beq_self_eq_true] at e
    exact Option.some.inj (congrArg (·.2.2) e)
  all_goals first | exact absurd (by decide) hop | exact Option.some.inj (congrArg (·.2.2) e)
end Fields
section Headlines
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
  (hPol : CpiPolicyAgave w.progId hCpi) (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
  (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
  (hScope : w.TxVaultScope c metas signers ix hCpi)
  (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
include hB hInv hPol h22 hSig hScope run
/-- **Core dispatch market-field frame, all 21 opcodes.** A successful `Core.dispatch` from a state with `w.Inv`
    runs some opcode `o = ix[0]`, and every `w.progId`-owned `Market` of the pre-state (of any DEX) is afterwards
    still such a `Market` with the fields `opKept ix o` unchanged, or (only when `o = .closeAccount`) retired. -/
theorem core_dispatch_market_fields_kept :
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      MktKept w.progId (opKept ix o) (o == .closeAccount) c (commitTx c metas signers post) :=
  have ⟨o, code, handler⟩ := routeOK hB run
  ⟨o, code, (core_handler_kept w o c metas signers ix hCpi post hB hInv hPol h22 hSig handler
    (hScope o post code run)).2⟩
variable {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct w.progId a)
include hOld hMkt
private theorem frame_of_kept {P : Market → Market → Prop}
    (hP : ∀ {o : LiveOp} {m' m : Market}, byteArrayRead ix 0 = o.code → opKept ix o m' = opKept ix o m → P m' m) :
    (byteArrayRead ix 0 = 19 ∧ (commitTx c metas signers post).accts k = none) ∨
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ ((IsMktAcct w.progId a' ∧
      P (mktOf a') (mktOf a)) ∨ (byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a')) := by
  obtain ⟨o, code, kept⟩ := core_dispatch_market_fields_kept hB hInv hPol h22 hSig hScope run
  by_cases closed : o == .closeAccount ∧ (commitTx c metas signers post).accts k = none
  · exact .inl ⟨code.trans (beq_iff_eq.mp closed.1 ▸ rfl), closed.2⟩
  right
  obtain ⟨a', lookup, out⟩ := kept k (fun op gone => closed ⟨op, gone⟩) a hOld hMkt
  refine ⟨a', lookup, out.imp (fun ⟨isM, e⟩ => ⟨isM, hP code e⟩) fun ⟨cr, ret⟩ => ⟨?_, ret⟩⟩
  rw [code, beq_iff_eq.mp cr]
  rfl
/-- **#139 oracle-field frame, 21 of 21 opcodes.** If `Core.dispatch` succeeds on any opcode other than 4
    (`UpdateOracle`), opcode 12 (`Liquidate`) in both modes included, the `Market` at `k` remains an
    initialised `Market` with `markPrice`, `lastOracleSlot`, `kLong` and `kShort` unchanged (or is retired or deleted,
    only possible when `ix[0] = 19`, `CloseAccount`). -/
theorem core_dispatch_oracle_field_frame_21 (hop : byteArrayRead ix 0 ≠ 4) :
    (byteArrayRead ix 0 = 19 ∧ (commitTx c metas signers post).accts k = none) ∨
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ ((IsMktAcct w.progId a' ∧
      (mktOf a').markPrice = (mktOf a).markPrice ∧ (mktOf a').lastOracleSlot = (mktOf a).lastOracleSlot ∧
      (mktOf a').kLong = (mktOf a).kLong ∧ (mktOf a').kShort = (mktOf a).kShort) ∨
      (byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a')) :=
  frame_of_kept (P := fun m' m => m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧
    m'.kLong = m.kLong ∧ m'.kShort = m.kShort) hB hInv hPol h22 hSig hScope run hOld hMkt fun code e => by
    simpa only [oracleF, Prod.mk.injEq] using opKept_oracle e (code ▸ hop)
/-- **#178 / #182, part 1, 21 of 21 opcodes.** If `Core.dispatch` succeeds on any opcode other than 13
    (`ClearDeadLeg`) and other than a `Liquidate` whose mode byte `ix[1]` is not 1 (the mode-0 bankruptcy close),
    the `Market` at `k` remains an initialised `Market` with `cumBadDebtPaid` unchanged (or is retired or deleted, only
    possible when `ix[0] = 19`, `CloseAccount`). A mode-1 `Liquidate` (takeover) is covered. -/
theorem core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21 (hop : byteArrayRead ix 0 ≠ 13)
    (hMode : byteArrayRead ix 0 = 12 → byteArrayRead ix 1 = 1) :
    (byteArrayRead ix 0 = 19 ∧ (commitTx c metas signers post).accts k = none) ∨
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ ((IsMktAcct w.progId a' ∧
      (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid) ∨
      (byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a')) :=
  frame_of_kept hB hInv hPol h22 hSig hScope run hOld hMkt fun code e =>
    opKept_bad e (code ▸ hop) (code ▸ hMode)
/-- **#178 / #182, part 2, 21 of 21 opcodes.** If `Core.dispatch` succeeds on any opcode other than 13, 16, 17, 24,
    25 and other than a `Liquidate` whose mode byte `ix[1]` is not 1, the `Market` at `k` remains an initialised
    `Market` with `buffer` unchanged (or is retired or deleted, only for `ix[0] = 19`, `CloseAccount`). A mode-1
    `Liquidate` (takeover) is covered. -/
theorem core_dispatch_nonbankrupt_preserves_buffer_21
    (hop : byteArrayRead ix 0 ∉ ([13, 16, 17, 24, 25] : List UInt8))
    (hMode : byteArrayRead ix 0 = 12 → byteArrayRead ix 1 = 1) :
    (byteArrayRead ix 0 = 19 ∧ (commitTx c metas signers post).accts k = none) ∨
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ ((IsMktAcct w.progId a' ∧
      (mktOf a').buffer = (mktOf a).buffer) ∨ (byteArrayRead ix 0 = 19 ∧ IsRetiredAcct w.progId a')) :=
  frame_of_kept hB hInv hPol h22 hSig hScope run hOld hMkt fun code e =>
    opKept_buf e (code ▸ hop) (code ▸ hMode)
end Headlines
/-- `typedChainTrace_preserves_globalInv` with its `WaveHandlers` premise discharged. -/
theorem core_compiled_trace_preserves_globalInv {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.FrozenAlong StepRec.post log c0 cN :=
  typedChainTrace_preserves_globalInv (core_wave_handlers w) tr h0
/-- **#245 Chain-level portfolio margin-sum and flat-zero invariant (all 21 Core opcodes + foreign programs).**
    On every state `cN` reachable via `TypedChainTrace` from an invariant state `c0`, every portfolio
    account `a` of `w.dexKey` satisfies `totalIm = Σ cachedIm`, `totalMm = Σ cachedMm`,
    `totalLockedMm = Σ lockedMm`, and `PflFlatZero a`. -/
theorem core_compiled_trace_pfl_margin_exact {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ k a, cN.accts k = some a → IsPflAcct w.progId a → (pflOf a).dex = w.dexKey →
      (pflOf a).totalIm.toNat = legSum Leg.cachedIm a ∧
      (pflOf a).totalMm.toNat = legSum Leg.cachedMm a ∧
      (pflOf a).totalLockedMm.toNat = legSum Leg.lockedMm a ∧
      PflFlatZero a := fun k a ha hp hd =>
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := (core_compiled_trace_preserves_globalInv tr h0).1
  let ⟨hL, hM, hI, hF⟩ := hPf k a ha hp hd
  ⟨hI, hM, hL, hF⟩
/-- `typedChainTrace_no_unauthorized_outflow` with its `WaveHandlers` premise discharged. -/
theorem core_compiled_trace_no_unauthorized_outflow {w : TypedWorld} {log : List StepRec} {c0 cN : AccountDb}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0) :
    ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
      ∃ o : LiveOp, r.kind = .live o ∧ (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25) :=
  typedChainTrace_no_unauthorized_outflow (core_wave_handlers w) tr h0
end Percolator.Verify.PromiseCoreWaveHandlersLiq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersLiq."
