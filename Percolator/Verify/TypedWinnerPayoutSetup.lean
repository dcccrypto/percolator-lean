import Percolator.Verify.TypedDepositChain
import Percolator.Verify.TypedOracleChain
import Percolator.Verify.TypedTradeOpenChain
import Percolator.Verify.TypedTradeCloseChain
import Percolator.Verify.TypedLiveWinnerSeq
import LeanSVM.Verify.Hygiene

/-!
Account-key bundle, `ChainDataBounded` frame helpers, non-amount SPL readback helpers, and
pre-state obligations for the end-to-end 7-transaction compiled `Core.dispatch` winner payout
chain (`Op 6 Deposit → Op 11 Open → tick + Op 4 Oracle → Op 11 Close (deferred PnL) →
Op 10 Loser Refresh → Op 10 Winner Realize → Op 7 Withdraw`).
-/

namespace Percolator.Verify.TypedWinnerPayoutSetup

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedLiveWinnerRealize

/-- Preserves `ChainDataBounded` across a single-account update keeping data size fixed. -/
theorem cdb_update1 {c c' : Chain} {k0 : Pubkey} {a0 a0' : ChainAcct}
    (hc : ChainDataBounded c) (h0 : c.accts k0 = some a0) (h0' : c'.accts k0 = some a0')
    (s0 : a0'.data.size = a0.data.size) (hFr : ∀ k, k ≠ k0 → c'.accts k = c.accts k) :
    ChainDataBounded c' := by
  intro k a ha
  by_cases e0 : k = k0
  · subst e0
    rw [h0'] at ha
    cases ha
    rw [s0]
    exact hc k a0 h0
  · rw [hFr k e0] at ha
    exact hc k a ha

/-- Preserves `ChainDataBounded` across a 4-account update keeping all 4 data sizes fixed. -/
theorem cdb_update4 {c c' : Chain} {k0 k1 k2 k3 : Pubkey} {a0 a1 a2 a3 a0' a1' a2' a3' : ChainAcct}
    (hc : ChainDataBounded c)
    (h0 : c.accts k0 = some a0) (h1 : c.accts k1 = some a1)
    (h2 : c.accts k2 = some a2) (h3 : c.accts k3 = some a3)
    (h0' : c'.accts k0 = some a0') (h1' : c'.accts k1 = some a1')
    (h2' : c'.accts k2 = some a2') (h3' : c'.accts k3 = some a3')
    (s0 : a0'.data.size = a0.data.size) (s1 : a1'.data.size = a1.data.size)
    (s2 : a2'.data.size = a2.data.size) (s3 : a3'.data.size = a3.data.size)
    (hFr : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k2 → k ≠ k3 → c'.accts k = c.accts k) :
    ChainDataBounded c' := by
  intro k a ha
  by_cases e0 : k = k0
  · subst e0
    rw [h0'] at ha
    cases ha
    rw [s0]
    exact hc k a0 h0
  · by_cases e1 : k = k1
    · subst e1
      rw [h1'] at ha
      cases ha
      rw [s1]
      exact hc k a1 h1
    · by_cases e2 : k = k2
      · subst e2
        rw [h2'] at ha
        cases ha
        rw [s2]
        exact hc k a2 h2
      · by_cases e3 : k = k3
        · subst e3
          rw [h3'] at ha
          cases ha
          rw [s3]
          exact hc k a3 h3
        · rw [hFr k e0 e1 e2 e3] at ha
          exact hc k a ha

/-- Preserves `ChainDataBounded` across `Chain.tick` (advancing `slot` only). -/
theorem cdb_tick {c : Chain} {slot' : UInt64} (hc : ChainDataBounded c) :
    ChainDataBounded { c with slot := slot' } := hc

/-- `commitTx` never modifies `Chain.slot` (prevents `whnf` from unfolding `txAccSpecs` on concrete metas). -/
theorem commitTx_slot (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (t : SvmState) :
    (commitTx c metas sg t).slot = c.slot := rfl

/-- Distinct indices in a `Nodup` list give unequal elements (O(1) kernel check). -/
theorem nodup_getElem_ne {α : Type} {l : List α} (h : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp h) i j hi hj hlt
  · exact Ne.symm ((List.pairwise_iff_getElem.mp h) j i hj hi hgt)

/-- Selecting distinct index positions from a `Nodup` list preserves `Nodup` (O(1) kernel check). -/
theorem nodup_of_map {α : Type} {l : List α} (h : l.Nodup) {idxs : List (Fin l.length)}
    (hi : idxs.Nodup) : (idxs.map fun i => l[i]).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro a b ha hb hlt
  simp only [List.getElem_map]
  have hNe : idxs[a]'(List.length_map .. ▸ ha) ≠ idxs[b]'(List.length_map .. ▸ hb) :=
    (List.pairwise_iff_getElem.mp hi) a b (List.length_map .. ▸ ha) (List.length_map .. ▸ hb) hlt
  exact nodup_getElem_ne h (idxs[a]'(List.length_map .. ▸ ha)).isLt
    (idxs[b]'(List.length_map .. ▸ hb)).isLt (fun eq => hNe (Fin.ext eq))

/-- Preserves `byteArrayReadU32` when all 4 bytes at `[off, off + 4)` agree. -/
theorem byteArrayReadU32_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 4 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 : byteArrayRead a off = byteArrayRead b off := by simpa using h 0 (by decide)
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Preserves `byteArrayReadU64` when all 8 bytes at `[off, off + 8)` agree. -/
theorem byteArrayReadU64_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 8 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  have w0 := byteArrayReadU32_congr (a := a) (b := b) (off := off) fun j hj => h j (by omega)
  have w1 := byteArrayReadU32_congr (a := a) (b := b) (off := off + 4) fun j hj =>
    Nat.add_assoc off 4 j ▸ h (4 + j) (by omega)
  rw [w0, w1]

/-- Preserves `byteArrayReadPubkey` when all 32 bytes at `[off, off + 32)` agree. -/
theorem byteArrayReadPubkey_congr {a b : ByteArray} {off : Nat}
    (h : ∀ j, j < 32 → byteArrayRead a (off + j) = byteArrayRead b (off + j)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  have w0 := byteArrayReadU64_congr (a := a) (b := b) (off := off) fun j hj => h j (by omega)
  have w1 := byteArrayReadU64_congr (a := a) (b := b) (off := off + 8) fun j hj =>
    Nat.add_assoc off 8 j ▸ h (8 + j) (by omega)
  have w2 := byteArrayReadU64_congr (a := a) (b := b) (off := off + 16) fun j hj =>
    Nat.add_assoc off 16 j ▸ h (16 + j) (by omega)
  have w3 := byteArrayReadU64_congr (a := a) (b := b) (off := off + 24) fun j hj =>
    Nat.add_assoc off 24 j ▸ h (24 + j) (by omega)
  rw [w0, w1, w2, w3]

/-- All 14 public keys participating in the 7-transaction winner payout user story. -/
structure WinnerStoryKeys where
  pid : Pubkey
  dexKey : Pubkey
  mktKey : Pubkey
  oracleKey : Pubkey
  pflWKey : Pubkey
  ownerWKey : Pubkey
  pflSKey : Pubkey
  ownerSKey : Pubkey
  pflCKey : Pubkey
  ownerCKey : Pubkey
  tokWKey : Pubkey
  mintKey : Pubkey
  vaultKey : Pubkey
  tokProgKey : Pubkey

/-- Complete initial account & arithmetic obligations for the 7-transaction user story
(`Deposit principal → Open Long/Short at p0 → Oracle p0→p1 → Close Long (deferred PnL) →
Permissionless Loser Refresh → Permissionless Winner Realize → Withdraw exact payout`). -/
structure WinnerStoryPre (K : WinnerStoryKeys) (c0 : Chain)
    (d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct)
    (principal qty p1 : UInt64) : Prop where
  distinct : [K.dexKey, K.mktKey, K.oracleKey, K.pflWKey, K.ownerWKey, K.pflSKey, K.ownerSKey,
    K.pflCKey, K.ownerCKey, K.tokWKey, K.mintKey, K.vaultKey, K.tokProgKey].Nodup
  cdb0 : ChainDataBounded c0
  slotLt : c0.slot.toNat + 1 < 2 ^ 64
  hd : c0.accts K.dexKey = some d0
  hm : c0.accts K.mktKey = some m0
  hfW : c0.accts K.pflWKey = some fW0
  hfS : c0.accts K.pflSKey = some fS0
  hfC : c0.accts K.pflCKey = some fC0
  htokW : c0.accts K.tokWKey = some tokW0
  hmnt : c0.accts K.mintKey = some mnt0
  hvlt : c0.accts K.vaultKey = some vlt0
  owner : d0.owner = K.pid ∧ m0.owner = K.pid ∧ fW0.owner = K.pid ∧ fS0.owner = K.pid ∧ fC0.owner = K.pid
  size : d0.data.size = Dex.size.toNat ∧ m0.data.size = Market.size.toNat ∧
    fW0.data.size = portfolioLayout.totalSize.toNat ∧ fS0.data.size = portfolioLayout.totalSize.toNat ∧
    fC0.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d0.data).magic = MAGIC_DEX ∧ (Market.readBytes m0.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes fW0.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes fS0.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes fC0.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m0.data).dex = K.dexKey ∧ (Market.readBytes m0.data).oracleAuth = K.oracleKey ∧
    (PortfolioHeader.readBytes fW0.data).dex = K.dexKey ∧ (PortfolioHeader.readBytes fW0.data).owner = K.ownerWKey ∧
    (PortfolioHeader.readBytes fS0.data).dex = K.dexKey ∧ (PortfolioHeader.readBytes fS0.data).owner = K.ownerSKey ∧
    (PortfolioHeader.readBytes fC0.data).dex = K.dexKey ∧ (PortfolioHeader.readBytes fC0.data).owner = K.ownerCKey
  flatW : ∀ j, j < 8 → portfolioLayout.readSlotBytes fW0.data j = zeroLeg
  flatS : ∀ j, j < 8 → portfolioLayout.readSlotBytes fS0.data j = zeroLeg
  flatC : ∀ j, j < 8 → portfolioLayout.readSlotBytes fC0.data j = zeroLeg
  winStartCap0 : (PortfolioHeader.readBytes fW0.data).capital = 0
  mktUnfunded : (Market.readBytes m0.data).realizedPool = 0 ∧ (Market.readBytes m0.data).maxFrontBps = 0 ∧
    (Market.readBytes m0.data).totalPosPnl = 0 ∧ (Market.readBytes m0.data).insFronted = 0 ∧
    (Market.readBytes m0.data).lastOracleSlot = c0.slot
  pxBounds : (Market.readBytes m0.data).markPrice < p1 ∧ p1 ≤ MAX_PRICE
  depFits : (Dex.readBytes d0.data).vaultBalance.toNat + principal.toNat < 2 ^ 64 ∧
    (Dex.readBytes d0.data).totalCapital.toNat + principal.toNat < 2 ^ 64
  depSpl : DepositSplFacts K.dexKey K.mintKey K.vaultKey K.tokProgKey K.ownerWKey d0 tokW0 mnt0 vlt0 principal
  vltPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d0.data).vaultBump)
    (pubkeyToBytes K.pid) = pubkeyToBytes K.vaultKey ∧ ConcreteIsOffCurvePda K.vaultKey ∧
    byteArrayReadPubkey vlt0.data 32 = K.vaultKey ∧
    (byteArrayReadU32 vlt0.data 72 = 1 → byteArrayReadPubkey vlt0.data 76 ≠ K.vaultKey)
  openOk : let D1 := { Dex.readBytes d0.data with
      vaultBalance := (Dex.readBytes d0.data).vaultBalance + principal
      totalCapital := (Dex.readBytes d0.data).totalCapital + principal }
    OpenMode0Data D1 (Market.readBytes m0.data)
      { PortfolioHeader.readBytes fW0.data with capital := principal }
      (PortfolioHeader.readBytes fS0.data) qty c0.slot
  oracleClamp : let M := Market.readBytes m0.data
    let moveDen := if c0.slot + 1 == M.lastOracleSlot + 1 && M.maxMoveBps > 1
      then 2 * BPS_DEN else BPS_DEN
    M.markPrice.toNat * M.maxMoveBps.toNat / moveDen.toNat < 2 ^ 64 ∧
    (p1 - M.markPrice).toNat ≤ M.markPrice.toNat * M.maxMoveBps.toNat / moveDen.toNat ∧
    (qty.toNat * p1.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
  oracleK : let M := Market.readBytes m0.data
    let diff := p1 - M.markPrice
    diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧ M.kLong.toNat + diff.toNat * K_SCALE.toNat < 2 ^ 64 ∧
    diff.toNat * K_SCALE.toNat ≤ M.kShort.toNat ∧
    qty.toNat * (diff.toNat * K_SCALE.toNat) / qty.toNat < 2 ^ 64
  exactPnl : let M := Market.readBytes m0.data
    let deltaK := (p1 - M.markPrice) * K_SCALE
    let pnl := qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat
    0 < pnl ∧ pnl < 2 ^ 64 ∧
    (qty.toNat * deltaK.toNat + (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat = pnl
  closeBuyer : let M := Market.readBytes m0.data
    let D2 := openedDex { Dex.readBytes d0.data with
      vaultBalance := (Dex.readBytes d0.data).vaultBalance + principal
      totalCapital := (Dex.readBytes d0.data).totalCapital + principal }
      (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps))
    let M3 := { openedMkt M qty (UInt64.ofNat (tradeFeeNat qty M.markPrice M.tradeFeeBps)) with
      kLong := M.kLong + (p1 - M.markPrice) * K_SCALE
      kShort := M.kShort - (p1 - M.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := c0.slot + 1 }
    let HC := PortfolioHeader.readBytes fC0.data
    HC.totalMm = 0 ∧ HC.totalIm = 0 ∧ HC.totalLockedMm = 0 ∧
    tradeFeeNat qty p1 M.tradeFeeBps < 2 ^ 64 ∧
    tradeFeeNat qty p1 M.tradeFeeBps ≤ HC.capital.toNat ∧
    tradeFeeNat qty p1 M.tradeFeeBps ≤ D2.totalCapital.toNat ∧
    M3.rewardAccrued.toNat + tradeFeeNat qty p1 M.tradeFeeBps < 2 ^ 64 ∧
    D2.totalRewards.toNat + tradeFeeNat qty p1 M.tradeFeeBps < 2 ^ 64 ∧
    balMarginNat qty p1 M.mmBps M.minMm < 2 ^ 64 ∧
    balMarginNat qty p1 M.imBps M.minMm < 2 ^ 64 ∧
    balMarginNat qty p1 M.mmBps M.minMm ≤ HC.capital.toNat - tradeFeeNat qty p1 M.tradeFeeBps ∧
    balMarginNat qty p1 M.imBps M.minMm ≤ HC.capital.toNat - tradeFeeNat qty p1 M.tradeFeeBps
  loserSolvent : let M := Market.readBytes m0.data
    let HS := PortfolioHeader.readBytes fS0.data
    let openFee := tradeFeeNat qty M.markPrice M.tradeFeeBps
    let mm0 := balMarginNat qty M.markPrice M.mmBps M.minMm
    let pnl := qty.toNat * ((p1 - M.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat
    pnl ≤ HS.capital.toNat - openFee - mm0 ∧
    let D0 := Dex.readBytes d0.data
    let closeFee := tradeFeeNat qty p1 M.tradeFeeBps
    pnl ≤ D0.totalCapital.toNat + principal.toNat - 2 * openFee - closeFee ∧
    M.insurance.toNat + pnl < 2 ^ 64 ∧ D0.totalInsurance.toNat + pnl < 2 ^ 64 ∧
    D0.totalResidual.toNat + pnl < 2 ^ 64
  payoutFits : let M := Market.readBytes m0.data
    let openFee := tradeFeeNat qty M.markPrice M.tradeFeeBps
    let closeFee := tradeFeeNat qty p1 M.tradeFeeBps
    let pnl := qty.toNat * ((p1 - M.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat
    let payout := principal.toNat - openFee + pnl
    0 < payout ∧ payout < 2 ^ 64 ∧
    payout ≤ (Dex.readBytes d0.data).totalCapital.toNat + principal.toNat - 2 * openFee - closeFee ∧
    payout ≤ (Dex.readBytes d0.data).vaultBalance.toNat + principal.toNat ∧
    payout ≤ vlt0.splAmount.toNat + principal.toNat ∧
    (tokW0.splAmount.toNat - principal.toNat) + payout < 2 ^ 64

#print axioms cdb_update1
#print axioms cdb_update4
#print axioms byteArrayReadPubkey_congr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutSetup."

end Percolator.Verify.TypedWinnerPayoutSetup
