import LeanSVM.Verify.CalleeEntry
import Percolator.Verify.PromiseLinkedCoreCpi
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.HandlerCpiForwarded
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.ReadBytesInverse

/-!
Insurance and buffer withdrawals share one computation. The two definitional equalities below
check the offsets and operations against the production handlers. The three debit guards,
vault signer and classic SPL transfer checks use the Core input state. The SDK transports
these checks across the three ledger writes. Under these conditions `invoke` proves
the nested call succeeds and its writeback passes the runtime checks.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseCoreDebitFwd

open LeanSVM LeanSVM.Input LeanSVM.Verify MathSpecs TxForward ConstructiveAuto
open Percolator.Core.VaultOps Percolator.Core.Kernels
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.HandlerCpiWriteback
  (words_apply_other readByteArray_patch_one readByteArray_patch_two byteArrayReadU64_patch_disjoint)
open LeanSVM.Verify.HandlerCpiForwarded
  (transferBalanceWrites_disj_other transferBalanceWrites_disj_self dataPtr_add_ofNat_eq)

structure Bucket where
  authority : UInt64
  cash : UInt64
  total : UInt64
  cashFits : cash.toNat + 8 ≤ Market.size.toNat
  totalFits : total.toNat + 8 ≤ Dex.size.toNat
  afterVault : Dex.vaultBalanceOff.toNat + 8 ≤ total.toNat

def insurance : Bucket := ⟨Market.insuranceAuthOff, Market.insuranceOff, Dex.totalInsuranceOff,
  by decide, by decide, by decide⟩
def buffer : Bucket := ⟨Market.bufferAuthOff, Market.bufferOff, Dex.totalBufferOff,
  by decide, by decide, by decide⟩

def draw (b : Bucket) (i : Ptr) : SolanaM Unit :=
  runVault7 (Percolator.Core.Impl.payoutHandler b.authority b.cash b.total false) i

theorem insurance_draw : handleWithdrawInsurance = draw insurance := rfl
theorem buffer_draw : handleWithdrawBuffer = draw buffer := rfl

variable {s : SvmState} {specs : List SerializedAccSpec} {b : Bucket}
local notation "slot" => accPtr ACC_MEM_LO specs
local notation "dexData" => dataPtr (slot 0)
local notation "marketData" => dataPtr (slot 1)
local notation "packet" => (afterAccsPtr ACC_MEM_LO specs + 8)
local notation "amount" => s.readU64 (packet + 1)

def subtract (t : SvmState) (p y : UInt64) : SvmState := t.writeU64 p (t.readU64 p - y)
local notation "firstDebit" => subtract s (marketData + b.cash) amount
local notation "secondDebit" => subtract firstDebit (dexData + b.total) amount
local notation "staged" => subtract secondDebit (dexData + Dex.vaultBalanceOff) amount

variable (s specs b) in
structure Checks : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs 9
  len : 7 ≤ specs.length
  nd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  signer : s.readU8 (slot 2 + ABI.accIsSignerOffset) ≠ 0
  writable : ∀ j ∈ [0, 1, 3, 5], s.readU8 (slot j + ABI.accIsWritableOffset) ≠ 0
  owned : ∀ j < 2, readPubkey s (ownerPtr (slot j)) = readPubkey s (packet + 9)
  dexSize : s.readU64 (slot 0 + ABI.accDataLenOffset) = Dex.size
  dexMagic : s.readU32 dexData = MAGIC_DEX
  marketSize : s.readU64 (slot 1 + ABI.accDataLenOffset) = Market.size
  marketMagic : s.readU32 marketData = MAGIC_MARKET
  dex : accKey s (slot 0) = readPubkey s (Market.ptr_dex marketData)
  authorized : readPubkey s (marketData + b.authority) ≠ Pubkey.zero
  authority : accKey s (slot 2) = readPubkey s (marketData + b.authority)
  token : accKey s (slot 6) = splTokenProgId
  mint : accKey s (slot 4) = readPubkey s (Dex.ptr_quoteMint dexData)
  vault : accKey s (slot 5) = readPubkey s (Dex.ptr_vaultPda dexData)
  mintOwner : accOwner s (slot 4) = splTokenProgId
  vaultOwner : accOwner s (slot 5) = splTokenProgId
  distinct : accKey s (slot 3) ≠ accKey s (slot 5)
  positive : amount > 0
  cash : amount ≤ s.readU64 (marketData + b.cash)
  total : amount ≤ s.readU64 (dexData + b.total)
  balance : amount ≤ s.readU64 (dexData + Dex.vaultBalanceOff)

private theorem valid_marker (hVal : ValidSerializedInput s ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj hLen)).isDup = false)
    (j : Nat) (hj : j < 7) : s.mem (slot j) = ABI.nonDupMarker := by
  have shape := hVal.slotsValid j (Nat.lt_of_lt_of_le hj hLen)
  simp only [ValidAccSlot, hNd j hj, Bool.false_eq_true, ↓reduceIte] at shape
  exact shape.1

private theorem sub {p o y : UInt64} (h : y ≤ s.readU64 (p + o)) :
    subU64At p o y Err.arithmeticOverflow s = .ok (s.readU64 (p + o) - y) (subtract s (p + o) y) :=
  (subU64At_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h, rfl,
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h), rfl⟩

private theorem custody_ok
    (hMk : ∀ j, j < 7 → s.mem (slot j) = ABI.nonDupMarker)
    (hTok : accKey s (slot 6) = splTokenProgId)
    (hMint : accKey s (slot 4) = readPubkey s (Dex.ptr_quoteMint dexData))
    (hVault : accKey s (slot 5) = readPubkey s (Dex.ptr_vaultPda dexData))
    (hMintOwn : accOwner s (slot 4) = splTokenProgId)
    (hVaultOwn : accOwner s (slot 5) = splTokenProgId) :
    checkDexVaultAndMint dexData (slot 4) (slot 5) (slot 6) s = .ok () s := by
  unfold checkDexVaultAndMint
  iterate 3 refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hMk _ (by decide), rfl⟩)).trans ?_
  have tk : checkTokenProg (slot 6) s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl hTok⟩
  refine (bind_ok tk).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hMint).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ hVault).run).trans ?_
  refine (bind_ok (fwd_requireKeyEq _ _ _ _ (hMintOwn.trans hTok.symm)).run).trans ?_
  exact (fwd_requireKeyEq _ _ _ _ (hVaultOwn.trans hTok.symm)).run

private theorem Checks.marker (h : Checks s specs b) (j : Nat) (hj : j < 7) :
    s.mem (slot j) = ABI.nonDupMarker := valid_marker h.valid h.len h.nd j hj

private theorem Checks.custody (h : Checks s specs b) :
    checkDexVaultAndMint dexData (slot 4) (slot 5) (slot 6) s = .ok () s :=
  custody_ok h.marker h.token h.mint h.vault h.mintOwner h.vaultOwner

local notation "decimals" => s.readU8 (dexData + Dex.decimalsOff)
local notation "vaultBump" => s.readU8 (dexData + Dex.vaultBumpOff)

open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.WireAuto.CpiBufAuto
private theorem Checks.marketRegion (h : Checks s specs b) : Region ACC_MEM_LO specs 1 marketData Market.size :=
  record h.valid _ (h.nd 1 (by decide)) (UInt64.le_of_eq h.marketSize.symm)
private theorem Checks.dexRegion (h : Checks s specs b) : Region ACC_MEM_LO specs 0 dexData Dex.size :=
  record h.valid _ (h.nd 0 (by decide)) (UInt64.le_of_eq h.dexSize.symm)

private theorem wordFrame {p : UInt64} (t : SvmState) (y : UInt64) (fit : SpanValid p 8) :
    MemStackOr t (subtract t p y) (inSpan p 8) := memStackOr_writeU64 _ (Nat.le_of_lt fit.2)

private theorem Checks.guards (h : Checks s specs b) :
    amount ≤ (firstDebit).readU64 (dexData + b.total) ∧
    amount ≤ (secondDebit).readU64 (dexData + Dex.vaultBalanceOff) := by
  have cash := h.marketRegion.field (n := 8) b.cashFits
  have total := h.dexRegion.field (n := 8) b.totalFits
  have vault := h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)
  have one := wordFrame s amount cash.span
  have two := one.trans (wordFrame firstDebit amount total.span)
  rw [readU64_outside_writes one total.span (Avoids.span (total.disjoint cash h.valid (by decide))),
    readU64_outside_writes two vault.span (Avoids.spans₂ (vault.disjoint cash h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span (by decide) b.totalFits (.inl b.afterVault)))]
  exact ⟨h.total, h.balance⟩

private theorem Checks.ledger (h : Checks s specs b) :
    MemStackOr s staged (fun q => inSpan (marketData + b.cash) 8 q ∨
      inSpan (dexData + b.total) 8 q ∨ inSpan (dexData + Dex.vaultBalanceOff) 8 q) :=
  (wordFrame s amount (h.marketRegion.field b.cashFits).span).trans
    ((wordFrame firstDebit amount (h.dexRegion.field b.totalFits).span).trans
      (wordFrame secondDebit amount (h.dexRegion.field (by decide)).span))

private theorem Checks.ownedLedger (h : Checks s specs b)
    (program : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    MemStackOr s staged (OwnedData s specs [0, 1]) := by
  have own (j : Nat) (hj : j < 2) : pubkeyToBytes (accOwner s (slot j)) = s.callerProgramId :=
    (congrArg pubkeyToBytes (h.owned j hj)).trans program
  have dex {off : UInt64} (fit : off.toNat + 8 ≤ Dex.size.toNat) :=
    OwnedData.word h.valid _ (h.nd 0 (by decide)) (dirty := [0, 1]) (by decide) (h.writable _ (by decide))
      (own 0 (by decide)) (off := off) (by rwa [h.dexSize])
  have cash := OwnedData.word h.valid _ (h.nd 1 (by decide)) (dirty := [0, 1]) (by decide)
    (h.writable _ (by decide)) (own 1 (by decide)) (off := b.cash) (by
      rw [h.marketSize]
      exact b.cashFits)
  exact h.ledger.weaken fun q hit => hit.elim (cash q) fun d =>
    d.elim (dex (off := b.total) b.totalFits q) (dex (off := Dex.vaultBalanceOff) (by decide) q)

private theorem Checks.prefix (h : Checks s specs b) {off : UInt64}
    (early : off.toNat + 1 ≤ Dex.vaultBalanceOff.toNat) :
    SvmState.readU8 staged (dexData + off) = s.readU8 (dexData + off) := by
  have fit := Nat.le_trans early (by decide : Dex.vaultBalanceOff.toNat ≤ Dex.size.toNat)
  have byte := h.dexRegion.field (n := 1) fit
  exact readU8_outside_writes h.ledger byte.span (Avoids.spans₃
    (byte.disjoint (h.marketRegion.field b.cashFits) h.valid (by decide))
    (FrameAuto.fields_disjoint h.dexRegion.span fit b.totalFits
      (.inl (Nat.le_trans early (Nat.le_trans (Nat.le_add_right ..) b.afterVault))))
    (FrameAuto.fields_disjoint h.dexRegion.span fit (by decide) (.inl early)))

private theorem Checks.payout_read_ok (h : Checks s specs b) :
    let cur : LeanSVM.Verify.Query.Cursor Percolator.Core.Impl.VaultSlot :=
      ⟨fun i => match i with
        | .dex => slot 0 | .state => slot 1 | .auth => slot 2 | .tok => slot 3
        | .mint => slot 4 | .vault => slot 5 | .tokProg => slot 6,
       ⟨packet, 9⟩, packet + 9⟩
    (Percolator.Core.Impl.payoutHandler b.authority b.cash b.total false).read.run cur s =
      .ok ⟨amount, s.readU64 (marketData + b.cash), s.readU64 (dexData + b.total),
           s.readU64 (dexData + Dex.vaultBalanceOff), decimals, vaultBump⟩ s := by
  have hSg : AccountView.isSigner (slot 2) s = .ok true s := by
    unfold AccountView.isSigner
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.signer]
  have hWr (j : Nat) (hj : j ∈ [0, 1, 3, 5]) : AccountView.isWritable (slot j) s = .ok true s := by
    unfold AccountView.isWritable
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.writable j hj]
  have hEq (p q : Ptr) (heq : readPubkey s p = readPubkey s q) : pubkeyEq p q s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [heq], rfl⟩
  have hNe (p q : Ptr) (hne : readPubkey s p ≠ readPubkey s q) : pubkeyEq p q s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [hne], rfl⟩
  have hLenD : AccountView.dataLen (slot 0) s = .ok Dex.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.dexSize.symm, rfl⟩
  have hLenM : AccountView.dataLen (slot 1) s = .ok Market.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.marketSize.symm, rfl⟩
  have hMgD : loadU32 dexData 0 s = .ok MAGIC_DEX s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [u64_add_0] using h.dexMagic.symm, rfl⟩
  have hMgM : loadU32 marketData 0 s = .ok MAGIC_MARKET s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [u64_add_0] using h.marketMagic.symm, rfl⟩
  have hAuthKey : loadPubkeyAt (keyPtr (slot 2)) 0 s = .ok (accKey s (slot 2)) s :=
    (loadPubkeyAt_ok_iff ..).mpr ⟨by simp [accKey], rfl⟩
  have hAuthNz : (!DslArith.pubkeyEq4 (accKey s (slot 2)) Pubkey.zero) = true := by
    rw [Bool.not_eq_true']
    cases hZ : DslArith.pubkeyEq4 (accKey s (slot 2)) Pubkey.zero
    · rfl
    · exact absurd ((DslArith.pubkeyEq4_eq_true_iff ..).mp hZ) (h.authority.symm ▸ h.authorized)
  have hTokKey : loadPubkeyAt (keyPtr (slot 6)) 0 s = .ok splTokenProgId s :=
    (loadPubkeyAt_ok_iff ..).mpr ⟨by simp [← h.token, accKey], rfl⟩
  have hTokOk : (DslArith.pubkeyEq4 splTokenProgId splTokenProgId ||
      DslArith.pubkeyEq4 splTokenProgId splToken2022ProgId) = true := by decide
  have hQBind : ∀ {α β} (q : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.payoutHandler, Percolator.Core.Impl.checkOwnedMagicQuery,
    Percolator.Core.Impl.checkDexVaultAndMintQuery, Percolator.Core.Impl.readKey]
  simp only [hQBind, hQPure,
    LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.writable,
    LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.tag,
    LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.byte,
    LeanSVM.Verify.Query.Key.ptr, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine (bind_ok hSg).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 0 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 1 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 3 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 5 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 0 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hMgD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 1 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenM).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hMgM).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.dex.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hAuthKey).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hAuthNz)).trans ?_
  refine (bind_ok (hEq _ _ h.authority.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hTokKey).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hTokOk)).trans ?_
  refine (bind_ok (hEq _ _ h.mint.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.vault.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.mintOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.vaultOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hNe _ _ h.distinct)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.positive))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.cash))).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  rfl

theorem reaches_transfer (h : Checks s specs b) :
    draw b ACC_MEM_LO s = CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3)
      (slot 5) amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump staged := by
  have hSub1 : checkedSub64 (s.readU64 (marketData + b.cash)) amount Err.arithmeticOverflow s =
      .ok (s.readU64 (marketData + b.cash) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.cash, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.cash), rfl⟩
  have hSub2 : checkedSub64 (s.readU64 (dexData + b.total)) amount Err.arithmeticOverflow s =
      .ok (s.readU64 (dexData + b.total) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.total, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.total), rfl⟩
  have hSub3 : checkedSub64 (s.readU64 (dexData + Dex.vaultBalanceOff)) amount Err.arithmeticOverflow s =
      .ok (s.readU64 (dexData + Dex.vaultBalanceOff) - amount) s :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.balance, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.balance), rfl⟩
  have hC1 : (firstDebit).readU64 (dexData + b.total) = s.readU64 (dexData + b.total) := by
    have cash := h.marketRegion.field (n := 8) b.cashFits
    have total := h.dexRegion.field (n := 8) b.totalFits
    exact readU64_outside_writes (wordFrame s amount cash.span) total.span
      (Avoids.span (total.disjoint cash h.valid (by decide)))
  have hC2 : (secondDebit).readU64 (dexData + Dex.vaultBalanceOff) = s.readU64 (dexData + Dex.vaultBalanceOff) := by
    have cash := h.marketRegion.field (n := 8) b.cashFits
    have total := h.dexRegion.field (n := 8) b.totalFits
    have vault := h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)
    have two := (wordFrame s amount cash.span).trans (wordFrame firstDebit amount total.span)
    exact readU64_outside_writes two vault.span (Avoids.spans₂ (vault.disjoint cash h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span (by decide) b.totalFits (.inl b.afterVault)))
  have hStgEq :
      (((s.writeU64 (marketData + b.cash) (s.readU64 (marketData + b.cash) - amount)).writeU64
        (dexData + b.total) (s.readU64 (dexData + b.total) - amount)).writeU64
        (dexData + Dex.vaultBalanceOff) (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) = staged := by
    change (((subtract s (marketData + b.cash) amount).writeU64
        (dexData + b.total) (s.readU64 (dexData + b.total) - amount)).writeU64
        (dexData + Dex.vaultBalanceOff) (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) =
      subtract (subtract firstDebit (dexData + b.total) amount) (dexData + Dex.vaultBalanceOff) amount
    rw [← hC1]
    change ((secondDebit).writeU64 (dexData + Dex.vaultBalanceOff)
        (s.readU64 (dexData + Dex.vaultBalanceOff) - amount)) =
      subtract secondDebit (dexData + Dex.vaultBalanceOff) amount
    rw [← hC2]
    rfl
  have hSBind : ∀ {α β} (q : LeanSVM.Verify.Query.Scalar α) (f : α → LeanSVM.Verify.Query.Scalar β),
      (q >>= f).run = (q.run >>= fun a => (f a).run) := fun _ _ => rfl
  have hSPure : ∀ {α} (a : α),
      (Pure.pure a : LeanSVM.Verify.Query.Scalar α).run = Pure.pure a := fun _ => rfl
  unfold draw runVault7
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind]
  refine (bind_ok (strict7_of_valid h.valid PErr.aliasedAccounts h.len h.marker)).trans ?_
  unfold LeanSVM.Verify.Query.CpiUpdate2.run
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok h.payout_read_ok).trans ?_
  refine (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) s = .ok 0 s)).trans ?_
  dsimp only [Percolator.Core.Impl.payoutHandler, Percolator.Core.Impl.payoutSplCall,
    LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run,
    LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Writes.emit]
  simp only [hSBind, hSPure, LeanSVM.Verify.Query.Scalar.sub, bind_assoc, pure_bind]
  refine (bind_ok hSub1).trans ?_
  refine (bind_ok hSub2).trans ?_
  refine (bind_ok hSub3).trans ?_
  refine (bind_ok (rfl : storeU64 marketData b.cash _ s = .ok () _)).trans ?_
  refine (bind_ok (rfl : storeU64 dexData b.total _ _ = .ok () _)).trans ?_
  refine (bind_ok (rfl : storeU64 dexData Dex.vaultBalanceOff _ _ = .ok () _)).trans ?_
  rw [hStgEq]

open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.Verify.TypedChainComposition
open Percolator.InsuranceModule

def bucket (k : UInt8) := if k == 0 then insurance else buffer

theorem dispatch_draw {k : UInt8} (valid : ValidSerializedInput s ACC_MEM_LO specs 9)
    (tag : s.readU8 packet = poolWithdrawOp k) :
    Core.dispatch ACC_MEM_LO s = draw (bucket k) ACC_MEM_LO s := by
  rw [dispatch_eq_route valid.parseIxOnly_valid (show 1 ≤ (9 : UInt64).toNat by decide)]
  change route (s.readU8 packet) ACC_MEM_LO s = _
  rw [tag]
  unfold poolWithdrawOp bucket
  split
  · rfl
  · rfl

open LeanSVM.Verify.CpiCallerTransport
variable (s specs) in
/-- Vault signer and token transfer conditions at Core entry. -/
structure Payment : Prop where
  accounts : TransferInputsGeneral { s with cpiHandler := defaultCpiHandler }
    (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) amount decimals
  derived : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (keyPtr (slot 0))) vaultBump)
    s.callerProgramId = pubkeyToBytes (accKey s (slot 5))
  curve : ConcreteIsOffCurvePda (accKey s (slot 5))

/-- Shared Core payout transfer step for any Core withdrawal handler (Ops 7, 9, 25) that stages
    owned writes to slots `[0, 1]` and then invokes `CPI.tokenTransferCheckedSigned` from slot `5`
    (`dexVault`) to slot `3` (`destTok`) signed by the `TAG_DEX_VAULT` PDA. -/
theorem dispatch_paid_of_staged {pid : Pubkey} {stg : SvmState}
    (hValid : ValidSerializedInput s ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj hLen)).isDup = false)
    (layout : CalleeEntry s specs 9) (pay : Payment s specs)
    (room : StackRoom stg 449) (caller : s.callerProgramId.length = 32)
    (policy : CpiPolicyAgave pid s.cpiHandler)
    (hLedger : MemStackOr s stg (OwnedData s specs [0, 1]))
    (hPlain : stg = { s with mem := stg.mem, stackSp := stg.stackSp })
    (hReach : Core.dispatch ACC_MEM_LO s =
      CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3) (slot 5)
        amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump stg) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr stg t (transferBalanceWrites (slot 5) (slot 3)) ∧
      splBalance t (slot 5) = splBalance stg (slot 5) - amount ∧
      splBalance t (slot 3) = splBalance stg (slot 3) + amount ∧ t.cpiBaselineMem = some t.mem := by
  let stg0 : SvmState := { s with mem := stg.mem }
  have hLedger0 : MemStackOr s stg0 (OwnedData s specs [0, 1]) := hLedger
  have data := hLedger.weaken fun _ hit => hit.data hValid
  have src := layout.cert (k := 5) (Nat.lt_of_lt_of_le (by decide) hLen) pay.accounts.sourceSlotOk
  have mint := layout.cert (k := 4) (Nat.lt_of_lt_of_le (by decide) hLen) pay.accounts.mintSlotOk
  have dst := layout.cert (k := 3) (Nat.lt_of_lt_of_le (by decide) hLen) pay.accounts.destSlotOk
  have ready0 := owned_transfer hValid hLedger0 rfl layout.base layout.slots _ (hNd 6 (by decide))
    src mint dst { src with exec := rfl } (by simp) pay.accounts
  have ready : TransferInputsGeneral { stg with cpiHandler := defaultCpiHandler }
      (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) amount decimals := by
    have hEq : { stg with cpiHandler := defaultCpiHandler } =
        { { stg0 with cpiHandler := defaultCpiHandler } with stackSp := stg.stackSp } := by
      rw [hPlain]
    rw [hEq]
    cases ready0
    constructor
    all_goals assumption
  have key := (data_headers hValid data _ (hNd 0 (by decide))).key
  unfold accKey at key
  have vault := (data_headers hValid data _ (hNd 5 (by decide))).key
  have seed : inAccMem (keyPtr (slot 0)) 32 :=
    inAccMem_sub ((slot_bounds hValid _ (hNd 0 (by decide))).1.mono (Nat.le_add_right ..)) (by decide)
  have hHandlerEq : stg.cpiHandler = s.cpiHandler := by rw [hPlain]
  have hCallerEq : stg.callerProgramId = s.callerProgramId := by rw [hPlain]
  have hBaseEq : stg.cpiBaselineMem = s.cpiBaselineMem := by rw [hPlain]
  obtain ⟨⟨⟩, t, run, debit, credit, reset⟩ := tokenTransferCheckedSigned_succeeds_linked (s := stg)
    ready (fun m i tok => (hHandlerEq ▸ policy).1 m i (.inl tok)) room seed (hCallerEq ▸ caller)
    (by
      rw [key, vault, hCallerEq]
      exact pay.derived) (vault.symm ▸ pay.curve)
  rw [hReach]
  exact ⟨t, run.run, run.mem, debit, credit,
    reset (show stg.cpiBaselineMem.isSome = true by simp [hBaseEq, layout.base])⟩

private theorem subtract_plain {s t : SvmState} {m : Ptr → UInt8} (h : t = { s with mem := m }) (p y : UInt64) :
    ∃ m', subtract t p y = { s with mem := m' } := by
  subst h
  cases s
  exact ⟨_, rfl⟩

theorem dispatch_paid {k : UInt8} {pid : Pubkey}
    (which : b = bucket k) (h : Checks s specs b) (tag : s.readU8 packet = poolWithdrawOp k)
    (layout : CalleeEntry s specs 9)
    (pay : Payment s specs) (room : StackRoom s 449) (caller : s.callerProgramId.length = 32)
    (policy : CpiPolicyAgave pid s.cpiHandler)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3)) ∧
      splBalance t (slot 5) = splBalance staged (slot 5) - amount ∧
      splBalance t (slot 3) = splBalance staged (slot 3) + amount ∧ t.cpiBaselineMem = some t.mem := by
  obtain ⟨m1, h1⟩ := subtract_plain (s := s) (t := s) (m := s.mem) (by
      cases s
      rfl) (marketData + b.cash) amount
  obtain ⟨m2, h2⟩ := subtract_plain h1 (dexData + b.total) amount
  obtain ⟨m3, h3⟩ := subtract_plain h2 (dexData + Dex.vaultBalanceOff) amount
  have hPlain : staged = { s with mem := (staged).mem, stackSp := (staged).stackSp } := by
    rw [h3]
  exact dispatch_paid_of_staged h.valid h.len h.nd layout pay room caller policy (h.ownedLedger id) hPlain
    ((dispatch_draw h.valid tag).trans (which ▸ reaches_transfer h))

theorem data_only_of_owned {t stg : SvmState}
    (hValid : ValidSerializedInput s ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj hLen)).isDup = false)
    (pay : Payment s specs)
    (hLedger : MemStackOr s stg (OwnedData s specs [0, 1]))
    (transfer : MemStackOr stg t (transferBalanceWrites (slot 5) (slot 3))) :
    MemStackOr s t (DataByte ACC_MEM_LO specs) := by
  have token (j : Nat) (hj : j < 7) (len : s.readU64 (slot j + ABI.accDataLenOffset) = 165) :=
    record hValid _ (hNd j hj) (UInt64.le_of_eq len.symm)
  have ledger := hLedger.weaken fun _ hit => hit.data hValid
  refine ledger.trans_same (transfer.weaken fun x hw => ?_)
  exact hw.elim ((token 5 (by decide) pay.accounts.sourceSize).word (off := 64) (by decide) x)
    ((token 3 (by decide) pay.accounts.destSize).word (off := 64) (by decide) x)

theorem data_only {t : SvmState} (h : Checks s specs b) (pay : Payment s specs)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId)
    (transfer : MemStackOr staged t (transferBalanceWrites (slot 5) (slot 3))) :
    MemStackOr s t (DataByte ACC_MEM_LO specs) :=
  data_only_of_owned h.valid h.len h.nd pay (h.ownedLedger id) transfer

open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto
open Percolator.Verify.PromiseLinkedCoreCpi

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller pid : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : UInt8}

local notation "child" => nested reg (d + 1) fb (caller :: stack) linked pid inv
local notation "views" => cpiCalleeAccSpecs mem inv

/-- Generic pre-SPL state after Core's three ledger debits: one `u64` word at `off1` in slot 1,
    followed by two `u64` words at `off0a` and `off0b` in slot 0. Shared by Ops 7, 9, and 25. -/
abbrev threeDebitStaged (s : SvmState) (specs : List SerializedAccSpec)
    (off1 off0a off0b : UInt64) : SvmState :=
  let sl := accPtr ACC_MEM_LO specs
  let amt := s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let s1 := subtract s (dataPtr (sl 1) + off1) amt
  let s2 := subtract s1 (dataPtr (sl 0) + off0a) amt
  subtract s2 (dataPtr (sl 0) + off0b) amt

/-- Exact callee state after the three Core ledger debits (`mkt.cash`, `dex.total`, `dex.vaultBalance`),
    immediately before the signed SPL Token transfer CPI. -/
def debitStaged (s : SvmState) (specs : List SerializedAccSpec) (b : Bucket) : SvmState :=
  let sl := accPtr ACC_MEM_LO specs
  let amt := s.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let s1 := subtract s (dataPtr (sl 1) + b.cash) amt
  let s2 := subtract s1 (dataPtr (sl 0) + b.total) amt
  subtract s2 (dataPtr (sl 0) + Dex.vaultBalanceOff) amt

private theorem ptr_add_ofNat_toNat {p : Ptr} {len : UInt64} (hNW : p.toNat + len.toNat < 2 ^ 64)
    {off : Nat} (hoff : off < len.toNat) : (p + UInt64.ofNat off).toNat = p.toNat + off :=
  u64_add_ofNat_toNat_noWrap (by omega)

/-- `threeDebitStaged` leaves every data byte of any callee slot other than slots 0 and 1 unchanged. -/
theorem threeDebitStaged_mem_other {cs : SvmState} {vs : List SerializedAccSpec}
    {sz0 sz1 off1 off0a off0b : UInt64}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hLen0 : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = sz0)
    (hLen1 : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = sz1)
    (hFit1 : off1.toNat + 8 ≤ sz1.toNat) (hFit0a : off0a.toNat + 8 ≤ sz0.toNat)
    (hFit0b : off0b.toNat + 8 ≤ sz0.toNat)
    {j : Nat} (hj : j < 7) (hne0 : j ≠ 0) (hne1 : j ≠ 1) {len : UInt64}
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO vs j + ABI.accDataLenOffset) = len)
    {off : Nat} (hoff : off < len.toNat) :
    (threeDebitStaged cs vs off1 off0a off0b).mem (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) =
      cs.mem (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hLen0.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hLen1.symm)
  have rJ := record hValid (Nat.lt_of_lt_of_le hj hLen) (hNd j hj) (UInt64.le_of_eq hLenJ.symm)
  have hAdd := ptr_add_ofNat_toNat rJ.span.2 hoff
  have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO vs j)) len
      (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) := ⟨by omega, by omega⟩
  have hNot0 (o : UInt64) (fit : o.toNat + 8 ≤ sz0.toNat) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 0) + o) 8
        (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) := fun hw =>
    not_inSpan_of_spansDisjoint ((r0.field (off := o) (n := 8) fit).disjoint rJ hValid hne0.symm) hIn
      ((SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) (Nat.le_of_lt (r0.field (off := o) (n := 8) fit).span.2)).mp hw)
  have hNot1 : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) 8
      (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) := fun hw =>
    not_inSpan_of_spansDisjoint ((r1.field (off := off1) (n := 8) hFit1).disjoint rJ hValid hne1.symm) hIn
      ((SymExec.WSpan.iff_inSpan (len := (8 : UInt64))
        (Nat.le_of_lt (r1.field (off := off1) (n := 8) hFit1).span.2)).mp hw)
  unfold threeDebitStaged subtract
  rw [SymExec.mem_writeU64_of_not_wspan _ _ (hNot0 off0b hFit0b),
    SymExec.mem_writeU64_of_not_wspan _ _ (hNot0 off0a hFit0a),
    SymExec.mem_writeU64_of_not_wspan _ _ hNot1]

/-- `threeDebitStaged` debits `off1` in callee slot 1 by `amt` and leaves every other byte of slot 1 unchanged. -/
theorem threeDebitStaged_mem_slot1 {cs : SvmState} {vs : List SerializedAccSpec}
    {sz0 sz1 off1 off0a off0b : UInt64}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hLen0 : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = sz0)
    (hLen1 : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = sz1)
    (hFit1 : off1.toNat + 8 ≤ sz1.toNat) (hFit0a : off0a.toNat + 8 ≤ sz0.toNat)
    (hFit0b : off0b.toNat + 8 ≤ sz0.toNat) :
    let stg := threeDebitStaged cs vs off1 off0a off0b
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) - amt ∧
    ∀ off, off < sz1.toNat → off < off1.toNat ∨ off1.toNat + 8 ≤ off →
      stg.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hLen0.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hLen1.symm)
  have hDisj01 (o : UInt64) (fit : o.toNat + 8 ≤ sz0.toNat) (x : Ptr)
      (hx : inSpan (dataPtr (accPtr ACC_MEM_LO vs 1)) sz1 x) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 0) + o) 8 x := fun hw =>
    not_inSpan_of_spansDisjoint ((r0.field (off := o) (n := 8) fit).disjoint r1 hValid (by decide)) hx
      ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r0.field (off := o) (n := 8) fit).span.2)).mp hw)
  have h1Span := (r1.field (off := off1) (n := 8) hFit1).span
  have h1NW : (dataPtr (accPtr ACC_MEM_LO vs 1) + off1).toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt h1Span.2
  constructor
  · unfold threeDebitStaged subtract
    rw [← memReadU64_eq_readU64]
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    let s1 := cs.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1)
      (cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) - amt)
    let s2 := s1.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a)
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) - amt)
    let s3 := s2.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b)
      (s2.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) - amt)
    have hEq : memReadU64 s3.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) =
        memReadU64 s1.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) := by
      refine CpiCommitted.word_eq fun k hk => ?_
      have hAdd := ptr_add_ofNat_toNat (len := 8) h1Span.2 hk
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hIn1 : inSpan (dataPtr (accPtr ACC_MEM_LO vs 1)) sz1
          (dataPtr (accPtr ACC_MEM_LO vs 1) + off1 + UInt64.ofNat k) :=
        inSpan_sub_offset (off := off1) (subLen := (8 : UInt64))
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) hFit1) _) r1.span.2)
          hFit1 ⟨by omega, by omega⟩
      dsimp only [s3, s2]
      rw [SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 off0b hFit0b _ hIn1),
        SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 off0a hFit0a _ hIn1)]
    exact hEq.trans ((memReadU64_eq_readU64 ..).trans (SvmState.readU64_writeU64_same ..))
  · intro off hoff hOut
    have hAdd := ptr_add_ofNat_toNat r1.span.2 hoff
    have hIn1 : inSpan (dataPtr (accPtr ACC_MEM_LO vs 1)) sz1
        (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    have hNot1 : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) 8
        (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) := fun hw => by
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) h1NW).mp hw
      have hBase : (dataPtr (accPtr ACC_MEM_LO vs 1) + off1).toNat =
          (dataPtr (accPtr ACC_MEM_LO vs 1)).toNat + off1.toNat :=
        u64_add_toNat_noWrap (by
          have := r1.span.2
          omega)
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    unfold threeDebitStaged subtract
    rw [SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 off0b hFit0b _ hIn1),
      SymExec.mem_writeU64_of_not_wspan _ _ (hDisj01 off0a hFit0a _ hIn1),
      SymExec.mem_writeU64_of_not_wspan _ _ hNot1]

/-- `threeDebitStaged` debits `off0a` and `off0b` in callee slot 0 by `amt` and leaves every other byte unchanged. -/
theorem threeDebitStaged_mem_slot0 {cs : SvmState} {vs : List SerializedAccSpec}
    {sz0 sz1 off1 off0a off0b : UInt64}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hLen0 : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = sz0)
    (hLen1 : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = sz1)
    (hFit1 : off1.toNat + 8 ≤ sz1.toNat) (hFit0a : off0a.toNat + 8 ≤ sz0.toNat)
    (hFit0b : off0b.toNat + 8 ≤ sz0.toNat) (hDisj : off0b.toNat + 8 ≤ off0a.toNat) :
    let stg := threeDebitStaged cs vs off1 off0a off0b
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) - amt ∧
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) - amt ∧
    ∀ off, off < sz0.toNat →
      (off < off0a.toNat ∨ off0a.toNat + 8 ≤ off) →
      (off < off0b.toNat ∨ off0b.toNat + 8 ≤ off) →
      stg.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) := by
  have r0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hLen0.symm)
  have r1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hLen1.symm)
  have hDisj10 (x : Ptr) (hx : inSpan (dataPtr (accPtr ACC_MEM_LO vs 0)) sz0 x) :
      ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) 8 x := fun hw =>
    not_inSpan_of_spansDisjoint ((r1.field (off := off1) (n := 8) hFit1).disjoint r0 hValid (by decide)) hx
      ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt (r1.field (off := off1) (n := 8) hFit1).span.2)).mp hw)
  have hSpanA := (r0.field (off := off0a) (n := 8) hFit0a).span
  have hSpanB := (r0.field (off := off0b) (n := 8) hFit0b).span
  have hNWA : (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a).toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt hSpanA.2
  have hNWB : (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b).toNat + 8 ≤ 2 ^ 64 := Nat.le_of_lt hSpanB.2
  have hBaseA : (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a).toNat =
      (dataPtr (accPtr ACC_MEM_LO vs 0)).toNat + off0a.toNat :=
    u64_add_toNat_noWrap (by
      have := r0.span.2
      omega)
  have hBaseB : (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b).toNat =
      (dataPtr (accPtr ACC_MEM_LO vs 0)).toNat + off0b.toNat :=
    u64_add_toNat_noWrap (by
      have := r0.span.2
      omega)
  have hRead1 {o : UInt64} (fit : o.toNat + 8 ≤ sz0.toNat) :
      (cs.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1)
        (cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) -
          cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1))).readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + o) =
        cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + o) := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => ?_
    have hAdd := ptr_add_ofNat_toNat (len := 8) (r0.field (off := o) (n := 8) fit).span.2 hk
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIn0 : inSpan (dataPtr (accPtr ACC_MEM_LO vs 0)) sz0
        (dataPtr (accPtr ACC_MEM_LO vs 0) + o + UInt64.ofNat k) :=
      inSpan_sub_offset (off := o) (subLen := (8 : UInt64))
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 8) fit) _) r0.span.2) fit
        ⟨by omega, by omega⟩
    exact SymExec.mem_writeU64_of_not_wspan _ _ (hDisj10 _ hIn0)
  have hReadB2 (v : UInt64) :
      ((cs.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1)
        (cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) -
          cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1))).writeU64
        (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) v).readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) =
        cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) := by
    rw [← hRead1 hFit0b, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun k hk => SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
    have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNWA).mp hw
    have hAdd := ptr_add_ofNat_toNat (len := 8) hSpanB.2 hk
    unfold inSpan at hs
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold threeDebitStaged subtract
    rw [← memReadU64_eq_readU64]
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    let s1 := cs.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1)
      (cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + off1) - amt)
    let s2 := s1.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a)
      (s1.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) - amt)
    let s3 := s2.writeU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b)
      (s2.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) - amt)
    have hEq : memReadU64 s3.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) =
        memReadU64 s2.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) := by
      refine CpiCommitted.word_eq fun k hk => SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNWB).mp hw
      have hAdd := ptr_add_ofNat_toNat (len := 8) hSpanA.2 hk
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    exact hEq.trans ((memReadU64_eq_readU64 ..).trans
      ((SvmState.readU64_writeU64_same ..).trans (by rw [hRead1 hFit0a])))
  · unfold threeDebitStaged subtract
    rw [SvmState.readU64_writeU64_same, hReadB2]
  · intro off hoff hOutA hOutB
    have hAdd := ptr_add_ofNat_toNat r0.span.2 hoff
    have hIn0 : inSpan (dataPtr (accPtr ACC_MEM_LO vs 0)) sz0
        (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) := ⟨by omega, by omega⟩
    have hNotA : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 0) + off0a) 8
        (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) := fun hw => by
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNWA).mp hw
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    have hNotB : ¬ SymExec.WSpan (dataPtr (accPtr ACC_MEM_LO vs 0) + off0b) 8
        (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) := fun hw => by
      have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNWB).mp hw
      unfold inSpan at hs
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    unfold threeDebitStaged subtract
    rw [SymExec.mem_writeU64_of_not_wspan _ _ hNotB, SymExec.mem_writeU64_of_not_wspan _ _ hNotA,
      SymExec.mem_writeU64_of_not_wspan _ _ (hDisj10 _ hIn0)]

/-- Generic `Words2SplCallee` builder for any Core 3-word debit + SPL transfer (`Ops 7, 9, 25`).
    Replaces the duplicate staged-memory and word-debit proofs in both insurance and vault CPI writebacks. -/
theorem words2SplCallee_of_threeDebit {n m : Nat} (hm : 7 ≤ m) {c : Chain} {wm : List TxAccMeta}
    (hn : n ≤ wm.length) (route : Fin m → Fin n × UInt8 × UInt8)
    (a : HandlerContract.Contract) {cs tCal : SvmState} {cSpecs : List SerializedAccSpec}
    {sz0 sz1 off0a off0b off1 amt : UInt64}
    (hValid : ValidSerializedInput cs ACC_MEM_LO cSpecs 9)
    (hLen : 7 ≤ cSpecs.length) (hNd : ∀ r (hr : r < 7), (cSpecs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hLen0 : cs.readU64 (accPtr ACC_MEM_LO cSpecs 0 + ABI.accDataLenOffset) = sz0)
    (hLen1 : cs.readU64 (accPtr ACC_MEM_LO cSpecs 1 + ABI.accDataLenOffset) = sz1)
    (hWrOnly : ∀ j : Fin m, (route j).2.1 ≠ 0 →
      j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨5, by omega⟩ ∨ j = ⟨3, by omega⟩)
    (hSz0 : (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨0, by omega⟩)).data.size = sz0.toNat)
    (hSz1 : (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨1, by omega⟩)).data.size = sz1.toNat)
    (hSzSrc : (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨5, by omega⟩)).data.size = 165)
    (hSzDst : (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨3, by omega⟩)).data.size = 165)
    (hMax0 : sz0 ≤ MAX_ACCOUNT_DATA_LEN) (hMax1 : sz1 ≤ MAX_ACCOUNT_DATA_LEN)
    (hFit0a : off0a.toNat + 8 ≤ sz0.toNat) (hFit0b : off0b.toNat + 8 ≤ sz0.toNat)
    (hFit1 : off1.toNat + 8 ≤ sz1.toNat) (hDisj : off0b.toNat + 8 ≤ off0a.toNat)
    (hImg0 : AccountImage cs (accPtr ACC_MEM_LO cSpecs 0)
      (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨0, by omega⟩)))
    (hImg1 : AccountImage cs (accPtr ACC_MEM_LO cSpecs 1)
      (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨1, by omega⟩)))
    (hImgSrc : AccountImage cs (accPtr ACC_MEM_LO cSpecs 5)
      (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨5, by omega⟩)))
    (hImgDst : AccountImage cs (accPtr ACC_MEM_LO cSpecs 3)
      (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨3, by omega⟩)))
    (hAmtCs : cs.readU64 (afterAccsPtr ACC_MEM_LO cSpecs + 8 + 1) = amt)
    (hSplFrame : MemStackOr (threeDebitStaged cs cSpecs off1 off0a off0b) tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO cSpecs 5) (accPtr ACC_MEM_LO cSpecs 3)))
    (hDebit : splBalance tCal (accPtr ACC_MEM_LO cSpecs 5) =
      splBalance (threeDebitStaged cs cSpecs off1 off0a off0b) (accPtr ACC_MEM_LO cSpecs 5) - amt)
    (hCredit : splBalance tCal (accPtr ACC_MEM_LO cSpecs 3) =
      splBalance (threeDebitStaged cs cSpecs off1 off0a off0b) (accPtr ACC_MEM_LO cSpecs 3) + amt) :
    HandlerCpiForwarded.Words2SplCallee c hn route a cs (threeDebitStaged cs cSpecs off1 off0a off0b)
      tCal cSpecs ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩ sz0 sz1 165 165
      off0a (byteArrayReadU64 (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨0, by omega⟩)).data
        off0a.toNat - amt)
      off0b (byteArrayReadU64 (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨0, by omega⟩)).data
        off0b.toNat - amt)
      off1 (byteArrayReadU64 (a.apply c.acctOrEmpty (HandlerCpiForwarded.routeKey hn route ⟨1, by omega⟩)).data
        off1.toNat - amt)
      amt := by
  have hStg0 := threeDebitStaged_mem_slot0 hValid hLen hNd hLen0 hLen1 hFit1 hFit0a hFit0b hDisj
  have hStg1 := threeDebitStaged_mem_slot1 hValid hLen hNd hLen0 hLen1 hFit1 hFit0a hFit0b
  have hReg0 := record hValid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLen) (hNd 0 (by decide))
    (UInt64.le_of_eq hLen0.symm)
  have hReg1 := record hValid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq hLen1.symm)
  have hCs0a := (rb_u64_of_mem (fun r hr => hImg0.bytes r (hSz0.symm ▸ hr)) hReg0.span hFit0a).symm
  have hCs0b := (rb_u64_of_mem (fun r hr => hImg0.bytes r (hSz0.symm ▸ hr)) hReg0.span hFit0b).symm
  have hCs1 := (rb_u64_of_mem (fun r hr => hImg1.bytes r (hSz1.symm ▸ hr)) hReg1.span hFit1).symm
  refine
    { distinct := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      wrOnly := hWrOnly
      sizes := ⟨hSz0, hSz1, hSzSrc, hSzDst⟩
      bounds := ⟨hMax0, hMax1, by decide, by decide, by decide, by decide, hFit0a, hFit0b, hFit1⟩
      images := ⟨hImg0, hImg1, hImgSrc, hImgDst⟩
      splFrame := hSplFrame
      debit := hDebit
      credit := hCredit
      stg1 := ⟨hStg0.1.trans (by rw [hCs0a, hAmtCs]),
        hStg0.2.1.trans (by rw [hCs0b, hAmtCs]),
        fun off hoff hOut1 hOut2 => (hStg0.2.2 off hoff hOut1 hOut2).trans (hImg0.bytes off (hSz0.symm ▸ hoff)).symm⟩
      stg2 := ⟨hStg1.1.trans (by rw [hCs1, hAmtCs]),
        fun off hoff hOut => (hStg1.2 off hoff hOut).trans (hImg1.bytes off (hSz1.symm ▸ hoff)).symm⟩
      stgSrc := fun off hoff =>
        (threeDebitStaged_mem_other hValid hLen hNd hLen0 hLen1 hFit1 hFit0a hFit0b (j := 5) (by decide)
          (by decide) (by decide) (hImgSrc.length (n := 165) hSzSrc) hoff).trans
          (hImgSrc.bytes off (hSzSrc.symm ▸ hoff)).symm
      stgDst := fun off hoff =>
        (threeDebitStaged_mem_other hValid hLen hNd hLen0 hLen1 hFit1 hFit0a hFit0b (j := 3) (by decide)
          (by decide) (by decide) (hImgDst.length (n := 165) hSzDst) hoff).trans
          (hImgDst.bytes off (hSzDst.symm ▸ hoff)).symm }

/-- Shared nested-Core linked execution lemma: marshals, decodes the opcode/program-ID,
    runs the Core debit dispatch, commits writable writeback, and refreshes `ValidSerializedInput`.
    Unifies `linked_paid_exact` (Ops 9/25) and `collat_linked_paid_exact` (Op 7). -/
private theorem linked_core_debit_paid {resolved : List CpiAccountInfo} {opByte : UInt8} {stg : SvmState}
    (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = opByte)
    (valid : ValidSerializedInput s ACC_MEM_LO views 9)
    (runPaid : s.readU8 (calleeIx mem inv) = opByte → CalleeEntry s views 9 → s.stackSp = STACK_MEM_HI →
      s.callerProgramId.length = 32 → CpiPolicyAgave pid s.cpiHandler →
      pubkeyToBytes (readPubkey s (calleeIx mem inv + 9)) = s.callerProgramId →
      ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧ MemStackOr s t (DataByte ACC_MEM_LO views) ∧
        MemStackOr stg t (transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)) ∧
        splBalance t (accPtr ACC_MEM_LO views 5) =
          splBalance stg (accPtr ACC_MEM_LO views 5) - s.readU64 (calleeIx mem inv + 1) ∧
        splBalance t (accPtr ACC_MEM_LO views 3) =
          splBalance stg (accPtr ACC_MEM_LO views 3) + s.readU64 (calleeIx mem inv + 1) ∧
        t.cpiBaselineMem = some t.mem) :
    let amt := s.readU64 (calleeIx mem inv + 1)
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views) ∧
      MemStackOr stg t (transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)) ∧
      splBalance t (accPtr ACC_MEM_LO views 5) = splBalance stg (accPtr ACC_MEM_LO views 5) - amt ∧
      splBalance t (accPtr ACC_MEM_LO views 3) = splBalance stg (accPtr ACC_MEM_LO views 3) + amt := by
  obtain ⟨_, _, sp, program, _, handler⟩ := marshalCpiCalleeStateWith_elim marshal
  have layout := CalleeEntry.of_marshal marshal res unique
  rw [width] at layout
  have first := marshalCpiCalleeState_ix_byte marshal (off := 0)
    (by
      rw [width]
      decide)
  have op : s.readU8 (calleeIx mem inv) = opByte := by
    change s.mem _ = _
    simpa only [calleeIx, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      first.trans (by rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, tag])
  have id : pubkeyToBytes (readPubkey s (calleeIx mem inv + 9)) = s.callerProgramId := by
    have read := marshalCpiCalleeState_progId marshal
    rw [width] at read
    exact (congrArg pubkeyToBytes read).trans program.symm
  obtain ⟨t, run, data, frame, debit, credit, reset⟩ :=
    runPaid op layout sp (program ▸ rfl) (handler.symm ▸ policy) id
  refine ⟨t, depth_success key registered safe priv marshal run ?_, data, frame, debit, credit⟩
  rw [layout.slots]
  exact refreshed_valid valid data reset _

/-- Exact byte-level version of `linked_paid`, preserving both the three Core ledger debits in
    `debitStaged` and the exact SPL balance write footprint `(slot 5, slot 3)`. -/
theorem linked_paid_exact {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views) :
    let stg := debitStaged s views (bucket k)
    let amt := s.readU64 (calleeIx mem inv + 1)
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views) ∧
      MemStackOr stg t (transferBalanceWrites (accPtr ACC_MEM_LO views 5) (accPtr ACC_MEM_LO views 3)) ∧
      splBalance t (accPtr ACC_MEM_LO views 5) = splBalance stg (accPtr ACC_MEM_LO views 5) - amt ∧
      splBalance t (accPtr ACC_MEM_LO views 3) = splBalance stg (accPtr ACC_MEM_LO views 3) + amt :=
  linked_core_debit_paid res unique registered key safe priv marshal policy width tag checks.valid
    fun op layout sp plen hPol id =>
      have room : StackRoom s 449 := by
        unfold StackRoom
        rw [sp]
        decide
      let ⟨t, run, frame, debit, credit, reset⟩ := dispatch_paid rfl checks op layout pay room plen (pid := pid) hPol id
      ⟨t, run, data_only checks pay id frame, frame, debit, credit, reset⟩

private theorem marshal_some {resolved : List CpiAccountInfo}
    (width : inv.dataLen = 9) (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (count : resolved.length ≤ 255)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    ∃ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s := by
  have bounds := marshal_bounds res unique count (width ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (sizes i (infos.symm ▸ hi)).2)
  unfold marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr bounds, ite_eq_left rfl]
  exact ⟨_, rfl⟩

private theorem invoke_of_linked {resolved : List CpiAccountInfo} {vs : List AccountView}
    {s t : SvmState} (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (valid : ValidSerializedInput s ACC_MEM_LO views 9)
    (ok : linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, commitCpiCalleeWritable mem inv t))
    (frame : MemStackOr s t (DataByte ACC_MEM_LO views))
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  obtain ⟨lens, commit, growth⟩ := data_commit valid frame res infos unique geometry
    (fun i hi => sizes _ (infos.symm ▸ List.getElem_mem hi))
  have alloc := (marshalCpiCalleeStateWith_elim marshal).2.2.2.2.1
  exact ⟨_, lens, ok, commit, growth, alloc ▸ budget⟩

variable (reg d fb caller stack linked pid mem inv k) in
/-- Core and token checks on the input accounts, before the first debit. -/
def Inputs : Prop :=
  ∀ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s →
    Checks s views (bucket k) ∧ Payment s views

/-- Shared `isIndirectReentrancy = false` proof whenever `core ∉ stack` (even if `core = caller`). -/
theorem indirectReentrancy_false_of_not_mem (inv : CpiInvocation) {caller core : Pubkey} {stack : List Pubkey}
    (hNoRe : core ∉ stack) : isIndirectReentrancy inv (caller :: stack) core = false := by
  change ((caller :: stack).contains core && core != caller) = false
  simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
  by_cases eq : core = caller
  · exact .inr eq
  · exact .inl (by simp [eq, hNoRe])

/-- Shared `Admitted` bridge from any linked Core invoke result (`invoke` or `collat_invoke`). -/
theorem admitted_of_core_invoke {v u : SvmState} {call : CpiCallArgs}
    {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)}
    (hHandler : v.cpiHandler = linkedCore reg (d + 1) fb (caller :: stack) linked)
    (hAlloc : u.txDataAllocated = v.txDataAllocated)
    (hInv : cpiPrivilegesValid u.mem (call.inv u) = true →
      ∃ prop, cpiDataLensValid u.mem prop (call.inv u) (cpiActiveInfos u.mem (call.inv u)) = true ∧
        linkedCore reg (d + 1) fb (caller :: stack) linked u.mem (call.inv u) = (0, prop) ∧
        cpiCommittedWritebackOk u.mem prop (call.inv u) = true ∧
        cpiTotalDataIncrease u.mem prop (call.inv u) (cpiActiveInfos u.mem (call.inv u)) = 0 ∧
        (call.inv u).txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    CpiInvokeAuto.Admitted v u call := by
  unfold CpiInvokeAuto.Admitted
  intro inv priv
  obtain ⟨prop, lens, ok, commit, growth, budget⟩ := hInv priv
  refine ⟨prop, lens, hHandler ▸ ok, fun _ => commit, ?_⟩
  change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at budget
  rw [growth, u64_add_0, ← hAlloc]
  exact ⟨UInt64.le_refl _, budget⟩

private theorem invoke_core_debit {resolved : List CpiAccountInfo} {vs : List AccountView}
    (width : inv.dataLen = 9) (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (count : resolved.length ≤ 255)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (run : ∀ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
        linked (fun m i => (child m i).2) = some s →
      ∃ t, ValidSerializedInput s ACC_MEM_LO views 9 ∧ s.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
        linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
          (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO views)) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  obtain ⟨s, marshal⟩ := marshal_some (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := pid)
    (stack := stack) (linked := linked) width res infos unique count sizes
  obtain ⟨t, valid, budget, ok, frame⟩ := run s marshal
  exact invoke_of_linked (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := pid) (stack := stack)
    (linked := linked) res infos unique geometry sizes marshal valid ok frame budget

/-- Both withdrawal opcodes pass the linked handler, writeback and allocation checks. -/
theorem invoke {resolved : List CpiAccountInfo} {vs : List AccountView}
    (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (priv : cpiPrivilegesValid mem inv = true)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (count : resolved.length ≤ 255)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (inputs : Inputs reg d fb caller pid stack linked mem inv k) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC :=
  invoke_core_debit (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := pid)
    (stack := stack) (linked := linked) width res infos unique geometry count sizes fun s marshal =>
      let ⟨checks, pay⟩ := inputs s marshal
      let ⟨t, ok, frame, _, _, _⟩ := linked_paid_exact (d := d) (fb := fb) (linked := linked) res unique
        registered key safe priv marshal policy width tag checks pay
      ⟨t, checks.valid, pay.accounts.budget, ok, frame⟩

section CoreDebitContract

open LeanSVM.Verify.HandlerContract

/-- Nested classic SPL Token v1 CPI scope invoked by Core (`vault` signed via vault PDA). -/
def coreSplScope (vault mint dst : Pubkey) : Scope :=
  ⟨splTokenProgId, [⟨vault, true⟩, ⟨mint, false⟩, ⟨dst, true⟩, ⟨vault, false⟩], [vault]⟩

/-- Core PDA signing relation for Op 9 (`WithdrawInsurance`) and Op 25 (`WithdrawBuffer`). -/
def coreDebitPda (core vault : Pubkey) : Pubkey → Pubkey → Prop :=
  fun prog signer => prog = core ∧ signer = vault

/-- Canonical Core CPI scope for Op 9 (`WithdrawInsurance`) / Op 25 (`WithdrawBuffer`). -/
def coreDebitScope (core dex mkt auth dst mint vault tok : Pubkey) : Scope :=
  ⟨core, [⟨dex, true⟩, ⟨mkt, true⟩, ⟨auth, false⟩, ⟨dst, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨tok, false⟩], [auth]⟩

/-- Functional `#232` `Contract` for Core Op 9 (`WithdrawInsurance`, `k = 0`) and Op 25
    (`WithdrawBuffer`, `k = 1`): debits `mkt` cash, debits `dex` bucket total and `vaultBalance`,
    then invokes classic SPL `Contract.splTransfer` from `vault` to `dst` over `coreSplScope`. -/
def coreDebitContract (k : UInt8) (dex mkt mint vault dst : Pubkey) (db : HandlerContract.AccountDb)
    (amt : UInt64) : Contract :=
  let bkt := bucket k
  .seq (.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)])
    (.seq (.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)])
      (.invoke (coreSplScope vault mint dst) (Contract.splTransfer db vault dst amt)))

private theorem patch_u64_readback {ba : ByteArray} {off : Nat} {v : UInt64} (hFit : off + 8 ≤ ba.size) :
    byteArrayReadU64 (patch ba off (u64ToLeBytes v)) off = v :=
  Contract.byteArrayReadU64_patch_u64 hFit

private theorem splAmount_patch_readback {acct : ChainAcct} {v : UInt64} (hSz : acct.data.size = 165) :
    ({ acct with data := patch acct.data 64 (u64ToLeBytes v) } : ChainAcct).splAmount = v := by
  unfold ChainAcct.splAmount
  exact patch_u64_readback (by
    rw [hSz]
    decide)

private theorem u64_bytes_len (v : UInt64) : (u64ToLeBytes v).length = 8 := rfl

/-- `coreDebitContract` touches only Core-owned and SPL-Token-owned accounts. -/
theorem coreDebitContract_foreign {k : UInt8} {core dex mkt mint vault dst foreignOwner : Pubkey}
    {db : HandlerContract.AccountDb} {amt : UInt64}
    (hCore : core ≠ foreignOwner) (hTok : splTokenProgId ≠ foreignOwner) :
    (coreDebitContract k dex mkt mint vault dst db amt).Foreign foreignOwner core := by
  refine ⟨⟨hCore, hCore⟩, ⟨hCore, hCore, hCore⟩, ?_⟩
  simp only [coreSplScope, Contract.splTransfer, Contract.Foreign]
  exact ⟨hTok, hTok, hTok⟩

/-- Under Core + classic SPL Token v1 preconditions, `coreDebitContract` is enabled if and only if
    `CPI.splTokenTransferV1` succeeds (`Contract.splTokenTransferV1_ok_iff_splTransfer`). -/
theorem coreDebitContract_enabled_iff_splTransfer
    {k : UInt8} {core dex mkt mint vault dst : Pubkey} {sc : Scope} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hProg : sc.program = core)
    (hWrDex : metaIsWritable sc.metas dex = true) (hWrMkt : metaIsWritable sc.metas mkt = true)
    (hWrV : metaIsWritable sc.metas vault = true) (hWrDst : metaIsWritable sc.metas dst = true)
    (hOwnDex : (db dex).owner = core) (hOwnMkt : (db mkt).owner = core)
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzMkt : (db mkt).data.size = Market.size.toNat)
    (hDM : dex ≠ mkt) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ mkt)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ mkt)
    (hKeyV : (db vault).key = vault) (hKeyDst : (db dst).key = dst)
    (hInitV : (db vault).isInitSplTokenV1) (hInitDst : (db dst).isInitSplTokenV1)
    (hMint : (db vault).splMint = (db dst).splMint) (hAuth : vault = (db vault).splOwner) :
    (coreDebitContract k dex mkt mint vault dst db amt).Enabled (coreDebitPda core vault) sc db ↔
      ∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
        (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d') := by
  let bkt := bucket k
  have hMktFit : bkt.cash.toNat + 8 ≤ (db mkt).data.size := hSzMkt.symm ▸ bkt.cashFits
  have hDexFit1 : bkt.total.toNat + 8 ≤ (db dex).data.size := hSzDex.symm ▸ bkt.totalFits
  have hEnMkt : (Contract.words mkt
      [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).Enabled
      (coreDebitPda core vault) sc db := by
    simp only [Contract.words, Contract.Enabled, hWrMkt, hProg, hOwnMkt, u64_bytes_len, hMktFit, and_self]
  have hEnDex : (Contract.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)]).Enabled
      (coreDebitPda core vault) sc
      ((Contract.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).apply db) := by
    have hSz1 : (patch (db dex).data bkt.total.toNat
        (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt))).size = Dex.size.toNat := by
      rw [patch_size, hSzDex]
    simp only [Contract.words, Contract.Enabled, Contract.apply, hDM, ↓reduceIte,
      hWrDex, hProg, hOwnDex, u64_bytes_len, hDexFit1, hSz1,
      show Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat by decide, and_self]
  have hGrants : sc.grants (coreSplScope vault mint dst) (coreDebitPda core vault) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [coreSplScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, false_or] at hx
      rcases hx with rfl | rfl
      · exact hWrV
      · exact hWrDst
    · simp only [coreSplScope, List.mem_singleton] at hx
      exact Or.inr ⟨hProg, hx⟩
  let db2 := (Contract.words dex
      [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
       (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)]).apply
      ((Contract.words mkt [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)]).apply db)
  have hDb2V : db2 vault = db vault := by
    dsimp only [db2]
    rw [words_apply_other dex vault _ _ hV0, words_apply_other mkt vault _ _ hV1]
  have hDb2Dst : db2 dst = db dst := by
    dsimp only [db2]
    rw [words_apply_other dex dst _ _ hD0, words_apply_other mkt dst _ _ hD1]
  have hWrSplV : metaIsWritable (coreSplScope vault mint dst).metas vault = true := by
    simp [coreSplScope, metaIsWritable]
  have hWrSplDst : metaIsWritable (coreSplScope vault mint dst).metas dst = true := by
    simp [coreSplScope, metaIsWritable]
  have hFitV : 64 + 8 ≤ (db vault).data.size := by
    have := hInitV.2.1
    omega
  have hFitDst : 64 + 8 ≤ (db dst).data.size := by
    have := hInitDst.2.1
    omega
  rw [Contract.splTokenTransferV1_ok_iff_splTransfer hKeyV hKeyDst hVD hInitV hInitDst hMint hAuth]
  constructor
  · intro hEn
    have hReq : decide (vault ≠ dst ∧ amt ≤ (db vault).splAmount ∧
        (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) = true := hEn.2.2.2.1
    have hP := of_decide_eq_true hReq
    exact ⟨hP.2.1, hP.2.2⟩
  · rintro ⟨hBal, hNoWrap⟩
    refine ⟨hEnMkt, hEnDex, hGrants, ?_⟩
    have hVFit : 64 + (u64ToLeBytes ((db vault).splAmount - amt)).length ≤ (db2 vault).data.size := by
      rw [hDb2V, u64_bytes_len]
      exact hFitV
    have hDFit : 64 + (u64ToLeBytes ((db dst).splAmount + amt)).length ≤ (db2 dst).data.size := by
      rw [hDb2Dst, u64_bytes_len]
      exact hFitDst
    have hVOwn : (db2 vault).owner = splTokenProgId := by
      rw [hDb2V]
      exact hInitV.1
    have hDOwn : (db2 dst).owner = splTokenProgId := by
      rw [hDb2Dst]
      exact hInitDst.1
    have hReq : decide (vault ≠ dst ∧ amt ≤ (db vault).splAmount ∧
        (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) = true :=
      decide_eq_true ⟨hVD, hBal, hNoWrap⟩
    refine ⟨hReq, ⟨hWrSplV, hVOwn, hVFit⟩, ?_⟩
    have hDstApply :
        ((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst = db2 dst := by
      simp only [Contract.apply, show dst ≠ vault from hVD.symm, ↓reduceIte]
    change metaIsWritable (coreSplScope vault mint dst).metas dst = true ∧
      (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).owner = splTokenProgId ∧
      64 + (u64ToLeBytes ((db dst).splAmount + amt)).length ≤
        (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).data.size
    rw [hDstApply]
    exact ⟨hWrSplDst, hDOwn, hDFit⟩

private theorem words_apply_same_of_eq (k : Pubkey) (fs : HandlerContract.Contract.Words)
    {db₁ db₂ : HandlerContract.AccountDb} (h : db₁ k = db₂ k) :
    (HandlerContract.Contract.words k fs).apply db₁ k =
      (HandlerContract.Contract.words k fs).apply db₂ k := by
  induction fs generalizing db₁ db₂ with
  | nil => exact h
  | cons w rest ih =>
    simp only [HandlerContract.Contract.words, HandlerContract.Contract.apply]
    refine ih ?_
    simp only [h]

private theorem twoWordsSpl_apply {k1 k2 mint vault dst : Pubkey} {db : HandlerContract.AccountDb}
    {fs1 fs2 : HandlerContract.Contract.Words} {amt : UInt64}
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (h12 : k1 ≠ k2) (hVD : vault ≠ dst) (hV1 : vault ≠ k1) (hV2 : vault ≠ k2)
    (hD1 : dst ≠ k1) (hD2 : dst ≠ k2) :
    let ct : HandlerContract.Contract :=
      .seq (.words k1 fs1) (.seq (.words k2 fs2)
        (.invoke (coreSplScope vault mint dst) (HandlerContract.Contract.splTransfer db vault dst amt)))
    ct.apply db k1 = (HandlerContract.Contract.words k1 fs1).apply db k1 ∧
    ct.apply db k2 = (HandlerContract.Contract.words k2 fs2).apply db k2 ∧
    (ct.apply db vault).splAmount = (db vault).splAmount - amt ∧
    (ct.apply db dst).splAmount = (db dst).splAmount + amt ∧
    ∀ x, x ≠ k1 → x ≠ k2 → x ≠ vault → x ≠ dst → ct.apply db x = db x := by
  intro ct
  have h1 : ct.apply db k1 = (HandlerContract.Contract.words k1 fs1).apply db k1 := by
    simp only [ct, HandlerContract.Contract.splTransfer, HandlerContract.Contract.apply,
      show k1 ≠ dst from hD1.symm, show k1 ≠ vault from hV1.symm, ↓reduceIte]
    exact words_apply_other k2 k1 _ _ h12
  have h2 : ct.apply db k2 = (HandlerContract.Contract.words k2 fs2).apply db k2 := by
    simp only [ct, HandlerContract.Contract.splTransfer, HandlerContract.Contract.apply,
      show k2 ≠ dst from hD2.symm, show k2 ≠ vault from hV2.symm, ↓reduceIte]
    exact words_apply_same_of_eq k2 fs2 (words_apply_other k1 k2 _ _ h12.symm)
  have hV : ct.apply db vault =
      { db vault with data := patch (db vault).data 64 (u64ToLeBytes ((db vault).splAmount - amt)) } := by
    simp only [ct, HandlerContract.Contract.splTransfer, HandlerContract.Contract.apply,
      show vault ≠ dst from hVD, ↓reduceIte]
    rw [words_apply_other k2 vault _ _ hV2, words_apply_other k1 vault _ _ hV1]
  have hD : ct.apply db dst =
      { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amt)) } := by
    simp only [ct, HandlerContract.Contract.splTransfer, HandlerContract.Contract.apply,
      show dst ≠ vault from hVD.symm, ↓reduceIte]
    rw [words_apply_other k2 dst _ _ hD2, words_apply_other k1 dst _ _ hD1]
  refine ⟨h1, h2, hV ▸ splAmount_patch_readback hSzV, hD ▸ splAmount_patch_readback hSzDst, ?_⟩
  intro x hx1 hx2 hxv hxds
  simp only [ct, HandlerContract.Contract.splTransfer, HandlerContract.Contract.apply, hxv, hxds, ↓reduceIte]
  rw [words_apply_other k2 x _ _ hx2, words_apply_other k1 x _ _ hx1]

/-- Exact functional effects of `coreDebitContract.apply` on `mkt`, `dex`, `vault`, `dst`,
    and every untouched account. -/
theorem coreDebitContract_apply_effects
    {k : UInt8} {dex mkt mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzMkt : (db mkt).data.size = Market.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDM : dex ≠ mkt) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ mkt)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ mkt) :
    let ct := coreDebitContract k dex mkt mint vault dst db amt
    let bkt := bucket k
    byteArrayReadU64 (ct.apply db mkt).data bkt.cash.toNat =
      byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt ∧
    byteArrayReadU64 (ct.apply db dex).data bkt.total.toNat =
      byteArrayReadU64 (db dex).data bkt.total.toNat - amt ∧
    byteArrayReadU64 (ct.apply db dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt ∧
    (ct.apply db vault).splAmount = (db vault).splAmount - amt ∧
    (ct.apply db dst).splAmount = (db dst).splAmount + amt ∧
    ∀ x, x ≠ dex → x ≠ mkt → x ≠ vault → x ≠ dst → ct.apply db x = db x := by
  intro ct bkt
  obtain ⟨hMktEq, hDexEq, hVAmt, hDAmt, hOther⟩ :=
    twoWordsSpl_apply (mint := mint) (vault := vault) (dst := dst) (amt := amt)
      (fs1 := [(bkt.cash, byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)])
      (fs2 := [(bkt.total, byteArrayReadU64 (db dex).data bkt.total.toNat - amt),
        (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)])
      hSzV hSzDst hDM.symm hVD hV1 hV0 hD1 hD0
  dsimp only [ct, coreDebitContract]
  refine ⟨?_, ?_, ?_, hVAmt, hDAmt, fun x hxd hxm hxv hxds => hOther x hxm hxd hxv hxds⟩
  · rw [hMktEq]
    simpa only [Contract.words, Contract.apply, ↓reduceIte] using
      Contract.byteArrayReadU64_patch_u64 (ba := (db mkt).data) (hSzMkt.symm ▸ bkt.cashFits)
  · rw [hDexEq]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [byteArrayReadU64_patch_disjoint (by
      rw [patch_size, hSzDex]
      exact bkt.totalFits) (Or.inr bkt.afterVault)]
    exact Contract.byteArrayReadU64_patch_u64 (hSzDex.symm ▸ bkt.totalFits)
  · rw [hDexEq]
    simpa only [Contract.words, Contract.apply, ↓reduceIte] using
      patch_u64_readback (by
        rw [patch_size, hSzDex]
        decide)

private theorem slot_dataPtr_toNat {s : SvmState} {specs : List SerializedAccSpec}
    (valid : ValidSerializedInput s ACC_MEM_LO specs 9) {j : Nat}
    (hj : j < specs.length) (nd : (specs[j]'hj).isDup = false) :
    (dataPtr (accPtr ACC_MEM_LO specs j)).toNat = (accPtr ACC_MEM_LO specs j).toNat + 88 ∧
    (s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat = (specs[j]'hj).dataLen.toNat ∧
    (dataPtr (accPtr ACC_MEM_LO specs j)).toNat + (specs[j]'hj).dataLen.toNat < 2 ^ 64 := by
  have hSp := (slot_bounds valid hj nd).1
  have hSv := valid.slotsValid j hj
  simp only [ValidAccSlot, nd, Bool.false_eq_true, ↓reduceIte] at hSv
  have hL : (s.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat = (specs[j]'hj).dataLen.toNat :=
    congrArg UInt64.toNat hSv.2.2.2.2.2.2.2.1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (dataPtr (accPtr ACC_MEM_LO specs j)).toNat = (accPtr ACC_MEM_LO specs j).toNat + 88 :=
    u64_add_toNat_noWrap (by
      have := hSp.2
      omega)
  refine ⟨hD, hL, ?_⟩
  have := hSp.2
  omega

/-- **`#232` Core Op 9 (`WithdrawInsurance`) / Op 25 (`WithdrawBuffer`) Contract Realization:**
    Via `linked_paid_exact` and `Contract.splTokenTransferV1_ok_iff_splTransfer`, linked execution of
    `Core.dispatch` realizes `coreDebitContract` (over the actual callee mint slot 4 and canonical
    `coreDebitScope`) byte-for-byte on every writable callee account (`dex`, `mkt`, `vault`, `dst`),
    preserves every other callee slot (`auth`, `mint`, `tok`) and every non-writable account in `ct`,
    connects the nested SPL transfer directly to `CPI.splTokenTransferV1`, and protects every foreign
    owner outside `{pid, splTokenProgId}` with zero `CoreRely`. -/
theorem linked_core_debit_realizes_contract
    {resolved : List CpiAccountInfo} {dex mkt vault dst : Pubkey}
    {db : HandlerContract.AccountDb}
    (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (child m i).1)
      linked (fun m i => (child m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = poolWithdrawOp k)
    (checks : Checks s views (bucket k)) (pay : Payment s views)
    (hKey0 : accKey s (accPtr ACC_MEM_LO views 0) = dex)
    (hKey1 : accKey s (accPtr ACC_MEM_LO views 1) = mkt)
    (hKey3 : accKey s (accPtr ACC_MEM_LO views 3) = dst)
    (hKey5 : accKey s (accPtr ACC_MEM_LO views 5) = vault)
    (hEncDex : readChainAcctFromSlot s dex (accPtr ACC_MEM_LO views 0) (db dex).executable = db dex)
    (hEncMkt : readChainAcctFromSlot s mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable = db mkt)
    (hEncDst : readChainAcctFromSlot s dst (accPtr ACC_MEM_LO views 3) (db dst).executable = db dst)
    (hEncV : readChainAcctFromSlot s vault (accPtr ACC_MEM_LO views 5) (db vault).executable = db vault)
    (hInitV : (db vault).isInitSplTokenV1) (hInitDst : (db dst).isInitSplTokenV1)
    (hMintEq : (db vault).splMint = (db dst).splMint) (hAuthV : vault = (db vault).splOwner)
    (hBalV : s.readU64 (calleeIx mem inv + 1) ≤ (db vault).splAmount)
    (hNoOvDst : (db dst).splAmount.toNat + (s.readU64 (calleeIx mem inv + 1)).toNat < 2 ^ 64) :
    let amt := s.readU64 (calleeIx mem inv + 1)
    let auth := accKey s (accPtr ACC_MEM_LO views 2)
    let mint := accKey s (accPtr ACC_MEM_LO views 4)
    let tok := accKey s (accPtr ACC_MEM_LO views 6)
    let sc := coreDebitScope pid dex mkt auth dst mint vault tok
    let ct := coreDebitContract k dex mkt mint vault dst db amt
    ct.Enabled (coreDebitPda pid vault) sc db ∧
    (∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
      (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d')) ∧
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧
      readChainAcctFromSlot t dex (accPtr ACC_MEM_LO views 0) (db dex).executable = ct.apply db dex ∧
      readChainAcctFromSlot t mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable = ct.apply db mkt ∧
      readChainAcctFromSlot t vault (accPtr ACC_MEM_LO views 5) (db vault).executable = ct.apply db vault ∧
      readChainAcctFromSlot t dst (accPtr ACC_MEM_LO views 3) (db dst).executable = ct.apply db dst ∧
      (∀ j, j < 7 → j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 → ∀ kKey exe,
        readChainAcctFromSlot t kKey (accPtr ACC_MEM_LO views j) exe =
          readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) exe) ∧
      (∀ x, x ≠ dex → x ≠ mkt → x ≠ vault → x ≠ dst → ct.apply db x = db x) ∧
      (∀ foreignOwner, pid ≠ foreignOwner → splTokenProgId ≠ foreignOwner → ct.Foreign foreignOwner pid) := by
  intro amt auth mint tok sc ct
  obtain ⟨t, hLinked, hData, hSplFrame, hDebV, hCredDst⟩ :=
    linked_paid_exact res unique registered key safe priv marshal policy width tag checks pay
  have layout := CalleeEntry.of_marshal marshal res unique
  rw [width] at layout
  have hLt (j : Nat) (hj : j < 7) : j < (views).length := Nat.lt_of_lt_of_le hj checks.len
  have hNe (i j : Nat) (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
      accKey s (accPtr ACC_MEM_LO views i) ≠ accKey s (accPtr ACC_MEM_LO views j) :=
    layout.distinctKeys (hLt i hi) (hLt j hj) hne
  have hDM : dex ≠ mkt := hKey0 ▸ hKey1 ▸ hNe 0 1 (by decide) (by decide) (by decide)
  have hVD : vault ≠ dst := hKey5 ▸ hKey3 ▸ hNe 5 3 (by decide) (by decide) (by decide)
  have hV0 : vault ≠ dex := hKey5 ▸ hKey0 ▸ hNe 5 0 (by decide) (by decide) (by decide)
  have hV1 : vault ≠ mkt := hKey5 ▸ hKey1 ▸ hNe 5 1 (by decide) (by decide) (by decide)
  have hD0 : dst ≠ dex := hKey3 ▸ hKey0 ▸ hNe 3 0 (by decide) (by decide) (by decide)
  have hD1 : dst ≠ mkt := hKey3 ▸ hKey1 ▸ hNe 3 1 (by decide) (by decide) (by decide)
  have hProgId : readPubkey s (afterAccsPtr ACC_MEM_LO views + 8 + 9) = pid := by
    have hP := marshalCpiCalleeState_progId marshal
    rw [width] at hP
    exact hP
  have hOwnDex : (db dex).owner = pid := by
    rw [← hEncDex]
    simpa [readChainAcctFromSlot, hProgId] using checks.owned 0 (by decide)
  have hOwnMkt : (db mkt).owner = pid := by
    rw [← hEncMkt]
    simpa [readChainAcctFromSlot, hProgId] using checks.owned 1 (by decide)
  have hSzDex : (db dex).data.size = Dex.size.toNat := by
    rw [← hEncDex, readChainAcctFromSlot_size, checks.dexSize]
  have hSzMkt : (db mkt).data.size = Market.size.toNat := by
    rw [← hEncMkt, readChainAcctFromSlot_size, checks.marketSize]
  have hKeyDbV : (db vault).key = vault := by
    rw [← hEncV]
    rfl
  have hKeyDbDst : (db dst).key = dst := by
    rw [← hEncDst]
    rfl
  have hSplOk : ∃ s' d', CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (db vault))
      (Contract.toSplTokenAccountV1 (db dst)) (Contract.toPubkeyWords vault) true amt = .ok (s', d') :=
    (Contract.splTokenTransferV1_ok_iff_splTransfer hKeyDbV hKeyDbDst hVD hInitV hInitDst hMintEq hAuthV).mpr
      ⟨hBalV, hNoOvDst⟩
  have hWrDex : metaIsWritable sc.metas dex = true := by simp [sc, coreDebitScope, metaIsWritable]
  have hWrMkt : metaIsWritable sc.metas mkt = true := by simp [sc, coreDebitScope, metaIsWritable]
  have hWrV : metaIsWritable sc.metas vault = true := by simp [sc, coreDebitScope, metaIsWritable]
  have hWrDst : metaIsWritable sc.metas dst = true := by simp [sc, coreDebitScope, metaIsWritable]
  have hEn : ct.Enabled (coreDebitPda pid vault) sc db :=
    (coreDebitContract_enabled_iff_splTransfer rfl hWrDex hWrMkt hWrV hWrDst hOwnDex hOwnMkt
      hSzDex hSzMkt hDM hVD hV0 hV1 hD0 hD1 hKeyDbV hKeyDbDst hInitV hInitDst hMintEq hAuthV).mpr hSplOk
  let bkt := bucket k
  let stg := debitStaged s views bkt
  have hL0 : (s.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat = Dex.size.toNat :=
    congrArg UInt64.toNat checks.dexSize
  have hL1 : (s.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat = Market.size.toNat :=
    congrArg UInt64.toNat checks.marketSize
  have hVbFit : Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hSrc72 : 72 ≤ (s.readU64 (accPtr ACC_MEM_LO views 5 + ABI.accDataLenOffset)).toNat := by
    rw [← readChainAcctFromSlot_size s vault (accPtr ACC_MEM_LO views 5) (db vault).executable, hEncV, hInitV.2.1]
    decide
  have hDst72 : 72 ≤ (s.readU64 (accPtr ACC_MEM_LO views 3 + ABI.accDataLenOffset)).toNat := by
    rw [← readChainAcctFromSlot_size s dst (accPtr ACC_MEM_LO views 3) (db dst).executable, hEncDst, hInitDst.2.1]
    decide
  have hBaseSlot {j : Nat} {kKey : Pubkey}
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey) :
      ∀ i, i < (db kKey).data.size →
        s.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat i) = byteArrayRead (db kKey).data i := by
    intro i hi
    have hSz : (db kKey).data.size = (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
      rw [← hEnc, readChainAcctFromSlot_size]
    have hB := readChainAcctFromSlot_byte s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable i (hSz ▸ hi)
    rw [hEnc] at hB
    exact hB.symm
  have hNoWrapSlot {j : Nat} (hj : j < 7) :
      (dataPtr (accPtr ACC_MEM_LO views j)).toNat +
        (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 := by
    obtain ⟨_, hL, hHi⟩ := slot_dataPtr_toNat checks.valid (hLt j hj) (checks.nd j hj)
    omega
  have hReadU64Slot {j : Nat} {kKey : Pubkey} (hj : j < 7)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      {o : UInt64} (hFit : o.toNat + 8 ≤ (db kKey).data.size) :
      s.readU64 (dataPtr (accPtr ACC_MEM_LO views j) + o) = byteArrayReadU64 (db kKey).data o.toNat := by
    have hSz : (db kKey).data.size = (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
      rw [← hEnc, readChainAcctFromSlot_size]
    have hReg := record checks.valid (hLt j hj) (checks.nd j hj) (UInt64.le_refl _)
    exact (rb_u64_of_mem (fun i hi => (hBaseSlot hEnc i (hSz.symm ▸ hi)).symm) hReg.span (hSz ▸ hFit)).symm
  have hNW0 : (dataPtr (accPtr ACC_MEM_LO views 0)).toNat + Dex.size.toNat ≤ 2 ^ 64 := hL0 ▸ hNoWrapSlot (by decide)
  have hNW1 : (dataPtr (accPtr ACC_MEM_LO views 1)).toNat + Market.size.toNat ≤ 2 ^ 64 := hL1 ▸ hNoWrapSlot (by decide)
  have hSplAvoidOther {j : Nat} (hj : j < 7) (hne5 : j ≠ 5) (hne3 : j ≠ 3) {off : Nat}
      (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      t.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
        stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) :=
    transferBalanceWrites_disj_other checks.valid (hLt 5 (by decide)) (hLt 3 (by decide)) (hLt j hj)
      (checks.nd 5 (by decide)) (checks.nd 3 (by decide)) (checks.nd j hj) hSrc72 hDst72 hSplFrame
      hne5 hne3 rfl hoff
  have hStgAvoidOther {j : Nat} (hj : j < 7) (hne0 : j ≠ 0) (hne1 : j ≠ 1) {off : Nat}
      (hoff : off < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat) :
      stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
        s.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) :=
    threeDebitStaged_mem_other checks.valid checks.len checks.nd checks.dexSize checks.marketSize
      bkt.cashFits bkt.totalFits hVbFit hj hne0 hne1 rfl hoff
  have hStgMkt := threeDebitStaged_mem_slot1 checks.valid checks.len checks.nd checks.dexSize checks.marketSize
    bkt.cashFits bkt.totalFits hVbFit
  have hStgDex := threeDebitStaged_mem_slot0 checks.valid checks.len checks.nd checks.dexSize checks.marketSize
    bkt.cashFits bkt.totalFits hVbFit bkt.afterVault
  -- Slot 1 (`mkt`) matches `ct.apply db mkt`.
  have hPostMkt : readChainAcctFromSlot t mkt (accPtr ACC_MEM_LO views 1) (db mkt).executable =
      ct.apply db mkt := by
    have hHdr := data_headers checks.valid hData (hLt 1 (by decide)) (checks.nd 1 (by decide))
    have hCashFit := bkt.cashFits
    have hMktCt : ct.apply db mkt =
        { db mkt with data := (patch (db mkt).data bkt.cash.toNat
            (u64ToLeBytes (byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt))) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
        show mkt ≠ dst from hD1.symm, show mkt ≠ vault from hV1.symm, ↓reduceIte]
      rw [words_apply_other dex mkt _ _ hDM.symm]
      simp only [Contract.words, Contract.apply, ↓reduceIte]
      rfl
    have hWord : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) =
        byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt := by
      have hEq1 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) =
          stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 1) + bkt.cash) := by
        rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
        refine CpiCommitted.word_eq fun r hr => ?_
        have hLim : Market.size.toNat < 2 ^ 64 := by decide
        rw [dataPtr_add_ofNat_eq hr (by omega)]
        exact hSplAvoidOther (by decide) (by decide) (by decide) (by omega)
      exact hEq1.trans
        (hStgMkt.1.trans (congrArg (· - amt) (hReadU64Slot (by decide) hEncMkt (hSzMkt.symm ▸ bkt.cashFits))))
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views 1))
        (t.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat =
        patch (db mkt).data bkt.cash.toNat
          (u64ToLeBytes (byteArrayReadU64 (db mkt).data bkt.cash.toNat - amt)) := by
      have hSz : (s.readU64 (accPtr ACC_MEM_LO views 1 + ABI.accDataLenOffset)).toNat = (db mkt).data.size := by
        rw [← hEncMkt, readChainAcctFromSlot_size]
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_one (hSzMkt.symm ▸ hNW1) hWord fun i hi hOut => ?_
      rw [hSplAvoidOther (by decide) (by decide) (by decide) (hSz ▸ hi)]
      exact (hStgMkt.2 i (hSzMkt ▸ hi) hOut).trans (hBaseSlot hEncMkt i hi)
    rw [hMktCt]
    have hPre := hEncMkt
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views 1)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views 1)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Slot 0 (`dex`) matches `ct.apply db dex`.
  have hPostDex : readChainAcctFromSlot t dex (accPtr ACC_MEM_LO views 0) (db dex).executable =
      ct.apply db dex := by
    have hHdr := data_headers checks.valid hData (hLt 0 (by decide)) (checks.nd 0 (by decide))
    have hDexCt : ct.apply db dex =
        { db dex with data := (patch (patch (db dex).data bkt.total.toNat
            (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
            Dex.vaultBalanceOff.toNat
            (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt))) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.words, Contract.apply,
        show dex ≠ dst from hD0.symm, show dex ≠ vault from hV0.symm, hDM, ↓reduceIte]
      rfl
    have hEqWord (o : UInt64) (hFo : o.toNat + 8 ≤ Dex.size.toNat) :
        t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) =
          stg.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + o) := by
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      have hLim : Dex.size.toNat < 2 ^ 64 := by decide
      rw [dataPtr_add_ofNat_eq hr (by omega)]
      exact hSplAvoidOther (by decide) (by decide) (by decide) (by omega)
    have hW1 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + bkt.total) =
        byteArrayReadU64 (db dex).data bkt.total.toNat - amt :=
      (hEqWord bkt.total bkt.totalFits).trans
        (hStgDex.1.trans (congrArg (· - amt) (hReadU64Slot (by decide) hEncDex (hSzDex.symm ▸ bkt.totalFits))))
    have hW2 : t.readU64 (dataPtr (accPtr ACC_MEM_LO views 0) + Dex.vaultBalanceOff) =
        byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt :=
      (hEqWord Dex.vaultBalanceOff hVbFit).trans
        (hStgDex.2.1.trans (congrArg (· - amt) (hReadU64Slot (by decide) hEncDex (hSzDex.symm ▸ hVbFit))))
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views 0))
        (t.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat =
        patch (patch (db dex).data bkt.total.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data bkt.total.toNat - amt)))
          Dex.vaultBalanceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)) := by
      have hSz : (s.readU64 (accPtr ACC_MEM_LO views 0 + ABI.accDataLenOffset)).toNat = (db dex).data.size := by
        rw [← hEncDex, readChainAcctFromSlot_size]
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_two (hSzDex.symm ▸ hNW0) hW1 hW2 fun i hi hOut1 hOut2 => ?_
      rw [hSplAvoidOther (by decide) (by decide) (by decide) (hSz ▸ hi)]
      exact (hStgDex.2.2 i (hSzDex ▸ hi) hOut1 hOut2).trans (hBaseSlot hEncDex i hi)
    rw [hDexCt]
    have hPre := hEncDex
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views 0)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views 0)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Helper for SPL slots (`5 = vault`, `3 = dst`).
  have hPostSpl {j : Nat} {kKey : Pubkey} (hj : j < 7) (hPair : j = 5 ∨ j = 3)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      {newAmt : UInt64} (hNewBal : splBalance t (accPtr ACC_MEM_LO views j) = newAmt) :
      readChainAcctFromSlot t kKey (accPtr ACC_MEM_LO views j) (db kKey).executable =
        { db kKey with data := patch (db kKey).data 64 (u64ToLeBytes newAmt) } := by
    have hNE0 : j ≠ 0 := by omega
    have hNE1 : j ≠ 1 := by omega
    have hHdr := data_headers checks.valid hData (hLt j hj) (checks.nd j hj)
    have hSz : (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat = (db kKey).data.size := by
      rw [← hEnc, readChainAcctFromSlot_size]
    have hDataEq : readByteArray t (dataPtr (accPtr ACC_MEM_LO views j))
        (t.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat =
        patch (db kKey).data 64 (u64ToLeBytes newAmt) := by
      rw [hHdr.dataLen, hSz]
      refine readByteArray_patch_one (hSz ▸ hNoWrapSlot hj) hNewBal fun i hi hOut => ?_
      rw [transferBalanceWrites_disj_self checks.valid (hLt 5 (by decide)) (hLt 3 (by decide))
          (checks.nd 5 (by decide)) (checks.nd 3 (by decide)) hSrc72 hDst72 hSplFrame hPair rfl (hSz ▸ hi) hOut,
        hStgAvoidOther hj hNE0 hNE1 (hSz ▸ hi)]
      exact hBaseSlot hEnc i hi
    have hPre := hEnc
    simp only [readChainAcctFromSlot] at hPre ⊢
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views j)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views j)) := hHdr.owner
    rw [hHdr.lamports, hOwnEq, hDataEq, ← hPre]
  -- Slot 5 (`vault`) and Slot 3 (`dst`) match `ct.apply db`.
  have hStgBal {j : Nat} {kKey : Pubkey} (hj : j < 7) (hNE0 : j ≠ 0) (hNE1 : j ≠ 1)
      (hEnc : readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) (db kKey).executable = db kKey)
      (hSzK : (db kKey).data.size = 165) (hSzS : s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = 165) :
      splBalance stg (accPtr ACC_MEM_LO views j) = (db kKey).splAmount := by
    have hEqS : splBalance stg (accPtr ACC_MEM_LO views j) = splBalance s (accPtr ACC_MEM_LO views j) := by
      unfold splBalance
      rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
      refine CpiCommitted.word_eq fun r hr => ?_
      rw [dataPtr_add_ofNat_eq hr (by decide)]
      exact hStgAvoidOther hj hNE0 hNE1 (by
        have h165 : (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat = 165 :=
          congrArg UInt64.toNat hSzS
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        omega)
    rw [hEqS]
    exact hReadU64Slot hj hEnc (hSzK.symm ▸ (by decide : (64 : UInt64).toNat + 8 ≤ 165))
  have hPostV : readChainAcctFromSlot t vault (accPtr ACC_MEM_LO views 5) (db vault).executable =
      ct.apply db vault := by
    have hCtV : ct.apply db vault =
        { db vault with data := patch (db vault).data 64 (u64ToLeBytes ((db vault).splAmount - amt)) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply, hVD, ↓reduceIte]
      rw [words_apply_other dex vault _ _ hV0, words_apply_other mkt vault _ _ hV1]
    rw [hCtV]
    exact hPostSpl (by decide) (.inl rfl) hEncV
      (hDebV.trans (by rw [hStgBal (by decide) (by decide) (by decide) hEncV hInitV.2.1 pay.accounts.sourceSize]))
  have hPostDst : readChainAcctFromSlot t dst (accPtr ACC_MEM_LO views 3) (db dst).executable =
      ct.apply db dst := by
    have hCtD : ct.apply db dst =
        { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amt)) } := by
      simp only [ct, coreDebitContract, Contract.splTransfer, Contract.apply,
        show dst ≠ vault from hVD.symm, ↓reduceIte]
      rw [words_apply_other dex dst _ _ hD0, words_apply_other mkt dst _ _ hD1]
    rw [hCtD]
    exact hPostSpl (by decide) (.inr rfl) hEncDst
      (hCredDst.trans (by rw [hStgBal (by decide) (by decide) (by decide) hEncDst hInitDst.2.1 pay.accounts.destSize]))
  have hOtherSlot : ∀ j, j < 7 → j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 → ∀ kKey exe,
      readChainAcctFromSlot t kKey (accPtr ACC_MEM_LO views j) exe =
        readChainAcctFromSlot s kKey (accPtr ACC_MEM_LO views j) exe := by
    intro j hj h0 h1 h3 h5 kKey exe
    have hHdr := data_headers checks.valid hData (hLt j hj) (checks.nd j hj)
    have hDat : readByteArray t (dataPtr (accPtr ACC_MEM_LO views j))
          (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat =
        readByteArray s (dataPtr (accPtr ACC_MEM_LO views j))
          (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
      apply ByteArray.ext
      apply Array.ext
      · simp [readByteArray]
      · intro i hi1 _
        have hi : i < (s.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset)).toNat := by
          simpa [readByteArray, ByteArray.size] using hi1
        simp only [readByteArray, Array.getElem_ofFn]
        exact (hSplAvoidOther hj h5 h3 hi).trans (hStgAvoidOther hj h0 h1 hi)
    have hOwnEq : readPubkey t (ownerPtr (accPtr ACC_MEM_LO views j)) =
        readPubkey s (ownerPtr (accPtr ACC_MEM_LO views j)) := hHdr.owner
    simp only [readChainAcctFromSlot, hHdr.lamports, hHdr.dataLen, hOwnEq, hDat]
  have hOtherCt : ∀ x, x ≠ dex → x ≠ mkt → x ≠ vault → x ≠ dst → ct.apply db x = db x :=
    (coreDebitContract_apply_effects hSzDex hSzMkt hInitV.2.1 hInitDst.2.1
      hDM hVD hV0 hV1 hD0 hD1).2.2.2.2.2
  exact ⟨hEn, hSplOk, t, hLinked, hPostDex, hPostMkt, hPostV, hPostDst, hOtherSlot, hOtherCt,
    fun _ hC hT => coreDebitContract_foreign hC hT⟩

end CoreDebitContract

section CoreCollatFwd

open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto (getClockSlot_plain)
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.AbstractVaultSpecs (kernel_getClock_iff)

local notation "pflData" => dataPtr (slot 1)

/-- Exact Core Op 7 (`handleWithdrawCollateral`) callee state after the three ledger debits
    (`pfl.capital`, `dex.totalCapital`, `dex.vaultBalance`), immediately before the signed SPL
    Token transfer CPI. -/
def collatStaged (st : SvmState) (specs : List SerializedAccSpec) : SvmState :=
  let sl := accPtr ACC_MEM_LO specs
  let amt := st.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let s1 := subtract st (dataPtr (sl 1) + PortfolioHeader.capitalOff) amt
  let s2 := subtract s1 (dataPtr (sl 0) + Dex.totalCapitalOff) amt
  subtract s2 (dataPtr (sl 0) + Dex.vaultBalanceOff) amt

private theorem parseStrict7Trail_of_valid
    (hv : ValidSerializedInput s ACC_MEM_LO specs 9) (hLen : 7 ≤ specs.length)
    (hMark : ∀ j, j < 7 → s.mem (slot j) = ABI.nonDupMarker) :
    parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts s =
      .ok (slot 0, slot 1, slot 2, slot 3, slot 4, slot 5, slot 6, slot 7,
        UInt64.ofNat (specs.length - 7), { ptr := packet, len := 9 }, packet + 9) s := by
  have hLenNat : (UInt64.ofNat specs.length).toNat = specs.length :=
    (UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)
  have hGe : decide (UInt64.ofNat specs.length ≥ 7) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
    rw [hLenNat]
    exact hLen))
  have hLenLt : specs.length < 2 ^ 64 := hv.lenLt64
  have hSub : UInt64.ofNat specs.length - 7 = UInt64.ofNat (specs.length - 7) := by
    apply UInt64.toNat_inj.mp
    have h7 : (7 : UInt64).toNat = 7 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hLenNat, h7,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFirst : Input.firstAccount ACC_MEM_LO = slot 0 := by
    cases specs with
    | nil => rfl
    | cons _ _ => rfl
  have hNum : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat specs.length) s :=
    (rawLoadU64_ok_iff ..).mpr ⟨hv.numAccsEq.symm, rfl⟩
  have hIxLen : rawLoadU64 (afterAccsPtr ACC_MEM_LO specs) s = .ok 9 s :=
    (rawLoadU64_ok_iff ..).mpr ⟨hv.ixLenEq.symm, rfl⟩
  unfold parseStrict7Trail
  refine (bind_ok hNum).trans ?_
  refine (bind_ok (require_succeeds _ _ _ hGe)).trans ?_
  rw [hFirst]
  iterate 7 refine (bind_ok (hv.nextCursor_at (by omega))).trans ?_
  rw [hSub]
  refine (bind_ok (hv.skipAccounts_valid 7 hLen)).trans ?_
  refine (bind_ok hIxLen).trans ?_
  iterate 7 refine (bind_ok ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hMark _ (by decide), rfl⟩)).trans ?_
  rfl

variable (s specs) in
/-- Pre-call checks guaranteeing Core Op 7 (`handleWithdrawCollateral`) stages its 3 ledger debits
    and reaches the signed SPL Token transfer CPI. Handles both idle portfolios (all legs inactive)
    and open portfolios with fresh trailing markets via `fresh`. -/
structure CollatChecks : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs 9
  len : 7 ≤ specs.length
  nd : ∀ j (hj : j < 7), (specs[j]'(Nat.lt_of_lt_of_le hj len)).isDup = false
  signer : s.readU8 (slot 2 + ABI.accIsSignerOffset) ≠ 0
  writable : ∀ j ∈ [0, 1], s.readU8 (slot j + ABI.accIsWritableOffset) ≠ 0
  owned : ∀ j < 2, readPubkey s (ownerPtr (slot j)) = readPubkey s (packet + 9)
  dexSize : s.readU64 (slot 0 + ABI.accDataLenOffset) = Dex.size
  dexMagic : s.readU32 dexData = MAGIC_DEX
  pflSize : s.readU64 (slot 1 + ABI.accDataLenOffset) = PflOff.size
  pflMagic : s.readU32 pflData = MAGIC_PORTFOLIO
  dex : accKey s (slot 0) = readPubkey s (PortfolioHeader.ptr_dex pflData)
  owner : accKey s (slot 2) = readPubkey s (PortfolioHeader.ptr_owner pflData)
  token : accKey s (slot 6) = splTokenProgId
  mint : accKey s (slot 4) = readPubkey s (Dex.ptr_quoteMint dexData)
  vault : accKey s (slot 5) = readPubkey s (Dex.ptr_vaultPda dexData)
  mintOwner : accOwner s (slot 4) = splTokenProgId
  vaultOwner : accOwner s (slot 5) = splTokenProgId
  distinct : accKey s (slot 3) ≠ accKey s (slot 5)
  positive : amount > 0
  capital : amount ≤ s.readU64 (pflData + PortfolioHeader.capitalOff)
  totCapFit : (s.readU64 (pflData + PortfolioHeader.capitalOff) - amount).toNat +
    (s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)).toNat < 2 ^ 64
  margin : s.readU64 (pflData + PortfolioHeader.totalImOff) ≤
    s.readU64 (pflData + PortfolioHeader.capitalOff) - amount + s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)
  totalCap : amount ≤ s.readU64 (dexData + Dex.totalCapitalOff)
  balance : amount ≤ s.readU64 (dexData + Dex.vaultBalanceOff)
  fresh : ∀ (st : SvmState), MemStackOr s st (fun _ => False) →
    st.readU64 (st.stackSp + FreshCtx.progIdOff) = packet + 9 →
    st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0 →
    st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0 →
    st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
      (if UInt64.ofNat (specs.length - 7) > 0 then slot 7 else 0) →
    st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (specs.length - 7) →
    checkAllLegsFreshLoop pflData st.stackSp s.slot 0 true st = .ok () st

private theorem CollatChecks.marker (h : CollatChecks s specs) (j : Nat) (hj : j < 7) :
    s.mem (slot j) = ABI.nonDupMarker := valid_marker h.valid h.len h.nd j hj

private theorem CollatChecks.custody (h : CollatChecks s specs) :
    checkDexVaultAndMint dexData (slot 4) (slot 5) (slot 6) s = .ok () s :=
  custody_ok h.marker h.token h.mint h.vault h.mintOwner h.vaultOwner

private theorem CollatChecks.dexRegion (h : CollatChecks s specs) : Region ACC_MEM_LO specs 0 dexData Dex.size :=
  record h.valid _ (h.nd 0 (by decide)) (UInt64.le_of_eq h.dexSize.symm)

private theorem CollatChecks.pflRegion (h : CollatChecks s specs) : Region ACC_MEM_LO specs 1 pflData PflOff.size :=
  record h.valid _ (h.nd 1 (by decide)) (UInt64.le_of_eq h.pflSize.symm)

private theorem CollatChecks.ledger_from {base : SvmState} (h : CollatChecks s specs)
    (hStack : MemStackOr s base (fun _ => False)) :
    let stg := collatStaged base specs
    MemStackOr s stg (fun q => inSpan (pflData + PortfolioHeader.capitalOff) 8 q ∨
      inSpan (dexData + Dex.totalCapitalOff) 8 q ∨ inSpan (dexData + Dex.vaultBalanceOff) 8 q) := by
  have cSpan := (h.pflRegion.field (off := PortfolioHeader.capitalOff) (n := 8) (by decide)).span
  have tSpan := (h.dexRegion.field (off := Dex.totalCapitalOff) (n := 8) (by decide)).span
  have vSpan := (h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)).span
  have h1 := (wordFrame base (base.readU64 (packet + 1)) cSpan)
  have h2 := wordFrame (subtract base (pflData + PortfolioHeader.capitalOff) (base.readU64 (packet + 1)))
    (base.readU64 (packet + 1)) tSpan
  have h3 := wordFrame (subtract (subtract base (pflData + PortfolioHeader.capitalOff) (base.readU64 (packet + 1)))
    (dexData + Dex.totalCapitalOff) (base.readU64 (packet + 1))) (base.readU64 (packet + 1)) vSpan
  exact (hStack.weaken fun _ hf => False.elim hf).trans_same (h1.trans (h2.trans h3))

private theorem CollatChecks.ownedLedger_from {base : SvmState} (h : CollatChecks s specs)
    (hStack : MemStackOr s base (fun _ => False))
    (program : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    MemStackOr s (collatStaged base specs) (OwnedData s specs [0, 1]) := by
  have own (j : Nat) (hj : j < 2) : pubkeyToBytes (accOwner s (slot j)) = s.callerProgramId :=
    (congrArg pubkeyToBytes (h.owned j hj)).trans program
  have dex {off : UInt64} (fit : off.toNat + 8 ≤ Dex.size.toNat) :=
    OwnedData.word h.valid _ (h.nd 0 (by decide)) (dirty := [0, 1]) (by decide) (h.writable _ (by decide))
      (own 0 (by decide)) (off := off) (by rwa [h.dexSize])
  have cap := OwnedData.word h.valid _ (h.nd 1 (by decide)) (dirty := [0, 1]) (by decide)
    (h.writable _ (by decide)) (own 1 (by decide)) (off := PortfolioHeader.capitalOff)
    (by
      rw [h.pflSize]
      decide)
  exact (h.ledger_from hStack).weaken fun q hit => hit.elim (cap q) fun d =>
    d.elim (dex (off := Dex.totalCapitalOff) (by decide) q) (dex (off := Dex.vaultBalanceOff) (by decide) q)

private theorem ix_payload_span (hv : ValidSerializedInput s ACC_MEM_LO specs 9) :
    SpanValid (packet + 1) 8 := by
  have hNo := hv.noWrap
  have hAfter : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := by
    have hA := hv.accPtr_toNat (k := specs.length) (Nat.le_refl _)
    simpa [afterAccsPtr, accPtr, totalAccsBytes] using hA
  have hPkt : (packet).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hPkt1 : (packet + 1).toNat = (packet).toNat + 1 :=
    u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  exact ⟨by omega, by omega⟩

private theorem writeU64_mem_agree_inSpan (t₁ t₂ : SvmState) (p v z : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hIn : inSpan p 8 z) :
    (t₁.writeU64 p v).mem z = (t₂.writeU64 p v).mem z :=
  ReadBytesInverse.memEq_of_readU64_le hp
    ((SvmState.readU64_writeU64_same t₁ p v).trans (SvmState.readU64_writeU64_same t₂ p v).symm)
    z hIn.1 hIn.2

private theorem collatStaged_accMem_agree {base : SvmState} (h : CollatChecks s specs)
    (hStack : MemStackOr s base (fun _ => False)) :
    ∀ z, STACK_MEM_HI.toNat ≤ z.toNat → (collatStaged base specs).mem z = (collatStaged s specs).mem z := by
  have hIxSpan : SpanValid (packet + 1) 8 := ix_payload_span h.valid
  have hAmtEq : base.readU64 (packet + 1) = amount :=
    readU64_outside_writes hStack hIxSpan (fun _ _ => False.elim)
  have hBaseEq : ∀ z, STACK_MEM_HI.toNat ≤ z.toNat → base.mem z = s.mem z := fun z hz =>
    hStack z (fun hOr => hOr.elim (fun hLt => Nat.not_lt_of_ge hz hLt) id)
  have step {t₁ t₂ : SvmState} (hEq : ∀ z, STACK_MEM_HI.toNat ≤ z.toNat → t₁.mem z = t₂.mem z)
      (p y : UInt64) (hp : SpanValid p 8) :
      ∀ z, STACK_MEM_HI.toNat ≤ z.toNat → (subtract t₁ p y).mem z = (subtract t₂ p y).mem z := by
    have hRd : t₁.readU64 p = t₂.readU64 p :=
      readU64_eq_of_mem_agree (Nat.le_of_lt hp.2) (fun z hz => hEq z (Nat.le_trans hp.1 hz.1))
    intro z hz
    unfold subtract
    rw [hRd]
    by_cases hIn : inSpan p 8 z
    · exact writeU64_mem_agree_inSpan t₁ t₂ p (t₂.readU64 p - y) z (Nat.le_of_lt hp.2) hIn
    · have h1 := memStackOr_writeU64 (s := t₁) (a := p) (t₂.readU64 p - y) (Nat.le_of_lt hp.2) z
        (fun hOr => hOr.elim (Nat.not_lt_of_ge hz) hIn)
      have h2 := memStackOr_writeU64 (s := t₂) (a := p) (t₂.readU64 p - y) (Nat.le_of_lt hp.2) z
        (fun hOr => hOr.elim (Nat.not_lt_of_ge hz) hIn)
      exact h1.trans ((hEq z hz).trans h2.symm)
  have cSpan := (h.pflRegion.field (off := PortfolioHeader.capitalOff) (n := 8) (by decide)).span
  have tSpan := (h.dexRegion.field (off := Dex.totalCapitalOff) (n := 8) (by decide)).span
  have vSpan := (h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)).span
  have h1 := step hBaseEq (pflData + PortfolioHeader.capitalOff) amount cSpan
  have h2 := step h1 (dexData + Dex.totalCapitalOff) amount tSpan
  have h3 := step h2 (dexData + Dex.vaultBalanceOff) amount vSpan
  intro z hz
  unfold collatStaged
  rw [hAmtEq]
  exact h3 z hz

private theorem freshCtx_store_step (fc off v : UInt64) (st : SvmState)
    (hFcNat : fc.toNat = 12884901808) (ho : off.toNat ≤ 32) :
    ∃ m' : Ptr → UInt8,
      let st' : SvmState := { st with mem := m' }
      storeU64 fc off v st = .ok () st' ∧
      MemStackOr st st' (fun _ => False) ∧
      st'.readU64 (fc + off) = v ∧
      ∀ (o2 : UInt64), o2.toNat ≤ 32 → (o2.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ o2.toNat) →
        st'.readU64 (fc + o2) = st.readU64 (fc + o2) := by
  have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have hE1 : (fc + off).toNat = fc.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hBound : (fc + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hFit : (fc + off).toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hBound (by decide)
  have hFr : MemStackOr st (st.writeU64 (fc + off) v) (inSpan (fc + off) 8) :=
    memStackOr_writeU64 (s := st) (a := fc + off) v hFit
  have hPlain : st.writeU64 (fc + off) v = { st with mem := (st.writeU64 (fc + off) v).mem } := by
    cases st
    rfl
  refine ⟨(st.writeU64 (fc + off) v).mem,
    hPlain ▸ (fwd_storeU64 fc off v st hFit).run,
    hPlain ▸ stackOnly_of_span_below hFr hBound,
    hPlain ▸ SvmState.readU64_writeU64_same st (fc + off) v, fun o2 ho2 hDisj => ?_⟩
  have hE2 : (fc + o2).toNat = fc.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
  have hFit2 : (fc + o2).toNat + 8 ≤ 2 ^ 64 := by omega
  rw [← hPlain]
  refine readU64_eq_of_mem_agree hFit2 fun z ⟨hz1, hz2⟩ => SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
  unfold SymExec.WSpan at hw
  have := z.toNat_lt
  omega

private theorem freshCtx_setup {α : Type} (s : SvmState) (progId trailStart trailCnt : UInt64)
    (hSp : s.stackSp = STACK_MEM_HI) (k : UInt64 → Ptr → SolanaM α) :
    ∃ base : SvmState,
      MemStackOr s base (fun _ => False) ∧
      base = { s with mem := base.mem, stackSp := base.stackSp } ∧
      StackRoom base 449 ∧
      base.readU64 (base.stackSp + FreshCtx.progIdOff) = progId ∧
      base.readU64 (base.stackSp + FreshCtx.mktArrOff) = 0 ∧
      base.readU64 (base.stackSp + FreshCtx.nArrOff) = 0 ∧
      base.readU64 (base.stackSp + FreshCtx.trailStartOff) = trailStart ∧
      base.readU64 (base.stackSp + FreshCtx.trailCntOff) = trailCnt ∧
      (do
        let curSlot ← Core.Kernels.getClockSlot
        let freshCtx ← stackAlloc FreshCtx.size
        FreshCtx.set_progId freshCtx progId
        FreshCtx.set_mktArr freshCtx 0
        FreshCtx.set_nArr freshCtx 0
        FreshCtx.set_trailStart freshCtx trailStart
        FreshCtx.set_trailCnt freshCtx trailCnt
        k curSlot freshCtx) s = k s.slot base.stackSp base := by
  have hRoomClk : StackRoom s 41 := by
    rw [StackRoom, hSp]
    exact ⟨by decide, by decide⟩
  have hAlign : s.stackSp.toNat % 8 = 0 := by
    rw [hSp]
    decide
  obtain ⟨tClk, hClk, ⟨m0, sp0, hClkEq⟩, hClkStack, hSp0⟩ := getClockSlot_plain s hRoomClk hAlign
  subst hClkEq
  have hSp0Nat : sp0.toNat = 12884901848 := by
    rw [hSp] at hSp0
    exact hSp0
  have hAllocRoom : StackRoom { s with mem := m0, stackSp := sp0 }
      (FreshCtx.size + 7 &&& 18446744073709551608).toNat := by
    unfold StackRoom
    dsimp only
    rw [hSp0Nat]
    exact ⟨by decide, by decide⟩
  have hAlloc := fwd_stackAlloc FreshCtx.size { s with mem := m0, stackSp := sp0 } hAllocRoom
  let fc : Ptr := sp0 - (FreshCtx.size + 7 &&& 18446744073709551608)
  have hFcNat : fc.toNat = 12884901808 := by
    have h40 : (FreshCtx.size + 7 &&& 18446744073709551608).toNat = 40 := by decide
    rw [u64_sub_toNat_noWrap (by omega), hSp0Nat, h40]
  obtain ⟨m1, hs1, hM1, hR10, _⟩ :=
    freshCtx_store_step fc FreshCtx.progIdOff progId { s with mem := m0, stackSp := fc } hFcNat (by decide)
  obtain ⟨m2, hs2, hM2, hR21, hK2⟩ :=
    freshCtx_store_step fc FreshCtx.mktArrOff 0 { s with mem := m1, stackSp := fc } hFcNat (by decide)
  obtain ⟨m3, hs3, hM3, hR32, hK3⟩ :=
    freshCtx_store_step fc FreshCtx.nArrOff 0 { s with mem := m2, stackSp := fc } hFcNat (by decide)
  obtain ⟨m4, hs4, hM4, hR43, hK4⟩ :=
    freshCtx_store_step fc FreshCtx.trailStartOff trailStart { s with mem := m3, stackSp := fc } hFcNat (by decide)
  obtain ⟨m5, hs5, hM5, hR54, hK5⟩ :=
    freshCtx_store_step fc FreshCtx.trailCntOff trailCnt { s with mem := m4, stackSp := fc } hFcNat (by decide)
  let base : SvmState := { s with mem := m5, stackSp := fc }
  have hBaseStack : MemStackOr s base (fun _ => False) :=
    (((((hClkStack.trans_same hAlloc.mem).trans_same hM1).trans_same hM2).trans_same hM3).trans_same hM4).trans_same hM5
  have hBaseRoom : StackRoom base 449 := by
    unfold StackRoom
    change 449 ≤ fc.toNat ∧ fc.toNat ≤ STACK_MEM_HI.toNat
    rw [hFcNat]
    exact ⟨by decide, by decide⟩
  refine ⟨base, hBaseStack, rfl, hBaseRoom, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ({ s with mem := m5, stackSp := fc } : SvmState).readU64 (fc + FreshCtx.progIdOff) = progId
    rw [hK5 _ (by decide) (Or.inl (by decide)), hK4 _ (by decide) (Or.inl (by decide)),
      hK3 _ (by decide) (Or.inl (by decide)), hK2 _ (by decide) (Or.inl (by decide)), hR10]
  · change ({ s with mem := m5, stackSp := fc } : SvmState).readU64 (fc + FreshCtx.mktArrOff) = 0
    rw [hK5 _ (by decide) (Or.inl (by decide)), hK4 _ (by decide) (Or.inl (by decide)),
      hK3 _ (by decide) (Or.inl (by decide)), hR21]
  · change ({ s with mem := m5, stackSp := fc } : SvmState).readU64 (fc + FreshCtx.nArrOff) = 0
    rw [hK5 _ (by decide) (Or.inl (by decide)), hK4 _ (by decide) (Or.inl (by decide)), hR32]
  · change ({ s with mem := m5, stackSp := fc } : SvmState).readU64 (fc + FreshCtx.trailStartOff) = trailStart
    rw [hK5 _ (by decide) (Or.inl (by decide)), hR43]
  · exact hR54
  · refine (bind_ok ((kernel_getClock_iff s.slot s _).mpr hClk)).trans ?_
    refine (bind_ok hAlloc.run).trans ?_
    refine (bind_ok hs1).trans ?_
    refine (bind_ok hs2).trans ?_
    refine (bind_ok hs3).trans ?_
    refine (bind_ok hs4).trans ?_
    refine (bind_ok hs5).trans ?_
    rfl

private def collatDebitBody (amt : UInt64) : SolanaM Unit := do
  let freeCap ← PortfolioHeader.get_capital pflData
  let remFree ← checkedSub64 freeCap amt PErr.insufficientFunds
  let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm pflData)
  SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm pflData)) PErr.insufficientMargin
  PortfolioHeader.set_capital pflData remFree
  let _ ← Dex.sub_totalCapital dexData amt
  let _ ← Dex.sub_vaultBalance dexData amt
  let dec ← Dex.get_decimals dexData
  let bump ← Dex.get_vaultBump dexData
  CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3) (slot 5) amt dec
    TAG_DEX_VAULT (keyPtr (slot 0)) bump

private theorem collat_debit_suffix {base : SvmState} (h : CollatChecks s specs)
    (hBaseStack : MemStackOr s base (fun _ => False)) :
    collatDebitBody (specs := specs) amount base =
    CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3) (slot 5)
      amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump (collatStaged base specs) := by
  unfold collatDebitBody
  have hPflWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      base.readU64 (pflData + off) = s.readU64 (pflData + off) :=
    readU64_outside_writes hBaseStack (h.pflRegion.field (n := 8) ho).span (fun _ _ => False.elim)
  have hDexWord (off : UInt64) (ho : off.toNat + 8 ≤ Dex.size.toNat) :
      base.readU64 (dexData + off) = s.readU64 (dexData + off) :=
    readU64_outside_writes hBaseStack (h.dexRegion.field (n := 8) ho).span (fun _ _ => False.elim)
  have hAmtBase : base.readU64 (packet + 1) = amount :=
    readU64_outside_writes hBaseStack (ix_payload_span h.valid) (fun _ _ => False.elim)
  have hCapB := hPflWord PortfolioHeader.capitalOff (by decide)
  have hLkB := hPflWord PortfolioHeader.totalLockedMmOff (by decide)
  have hImB := hPflWord PortfolioHeader.totalImOff (by decide)
  have hTotB := hDexWord Dex.totalCapitalOff (by decide)
  have hVbB := hDexWord Dex.vaultBalanceOff (by decide)
  let cSpan := (h.pflRegion.field (off := PortfolioHeader.capitalOff) (n := 8) (by decide)).span
  let tSpan := (h.dexRegion.field (off := Dex.totalCapitalOff) (n := 8) (by decide)).span
  let vSpan := (h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)).span
  obtain ⟨stg1, hStg1⟩ : ∃ stg1, stg1 = subtract base (pflData + PortfolioHeader.capitalOff) amount := ⟨_, rfl⟩
  obtain ⟨stg2, hStg2⟩ : ∃ stg2, stg2 = subtract stg1 (dexData + Dex.totalCapitalOff) amount := ⟨_, rfl⟩
  obtain ⟨stg3, hStg3⟩ : ∃ stg3, stg3 = subtract stg2 (dexData + Dex.vaultBalanceOff) amount := ⟨_, rfl⟩
  have hStg3Eq : stg3 = collatStaged base specs := by
    unfold collatStaged
    rw [hAmtBase, hStg3, hStg2, hStg1]
  have hOne : MemStackOr base stg1 (inSpan (pflData + PortfolioHeader.capitalOff) 8) :=
    hStg1.symm ▸ wordFrame base amount cSpan
  have hTwo : MemStackOr base stg2 (fun q => inSpan (pflData + PortfolioHeader.capitalOff) 8 q ∨
      inSpan (dexData + Dex.totalCapitalOff) 8 q) :=
    hOne.trans (hStg2.symm ▸ wordFrame stg1 amount tSpan)
  have hTotStg1 : stg1.readU64 (dexData + Dex.totalCapitalOff) = s.readU64 (dexData + Dex.totalCapitalOff) := by
    rw [readU64_outside_writes hOne tSpan
      (Avoids.span ((h.dexRegion.field (by decide)).disjoint (h.pflRegion.field (by decide)) h.valid (by decide)))]
    exact hTotB
  have hVbStg2 : stg2.readU64 (dexData + Dex.vaultBalanceOff) = s.readU64 (dexData + Dex.vaultBalanceOff) := by
    rw [readU64_outside_writes hTwo vSpan (Avoids.spans₂
      ((h.dexRegion.field (by decide)).disjoint (h.pflRegion.field (by decide)) h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span (by decide) (by decide) (.inl (by decide))))]
    exact hVbB
  have hPrefix (off : UInt64) (early : off.toNat + 1 ≤ Dex.vaultBalanceOff.toNat) :
      stg3.readU8 (dexData + off) = s.readU8 (dexData + off) := by
    have fit := Nat.le_trans early (by decide : Dex.vaultBalanceOff.toNat ≤ Dex.size.toNat)
    have byte := h.dexRegion.field (n := 1) fit
    have hL := h.ledger_from hBaseStack
    rw [← hStg3Eq] at hL
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hVt : Dex.vaultBalanceOff.toNat ≤ Dex.totalCapitalOff.toNat := by decide
    exact readU8_outside_writes hL byte.span (Avoids.spans₃
      (byte.disjoint (h.pflRegion.field (by decide)) h.valid (by decide))
      (FrameAuto.fields_disjoint h.dexRegion.span fit (by decide) (.inl (by omega)))
      (FrameAuto.fields_disjoint h.dexRegion.span fit (by decide) (.inl early)))
  have hSetCap : PortfolioHeader.set_capital pflData (s.readU64 (pflData + PortfolioHeader.capitalOff) - amount) base =
      .ok () stg1 := by
    rw [hStg1]
    unfold PortfolioHeader.set_capital subtract
    rw [hCapB]
    exact (fwd_storeU64 _ _ _ _ (Nat.le_of_lt cSpan.2)).run
  have hSubTot : Dex.sub_totalCapital dexData amount Err.arithmeticOverflow stg1 =
      .ok (stg1.readU64 (dexData + Dex.totalCapitalOff) - amount) stg2 := by
    rw [hStg2]
    exact sub (p := dexData) (o := Dex.totalCapitalOff) (y := amount) (hTotStg1.symm ▸ h.totalCap)
  have hSubVb : Dex.sub_vaultBalance dexData amount Err.arithmeticOverflow stg2 =
      .ok (stg2.readU64 (dexData + Dex.vaultBalanceOff) - amount) stg3 := by
    rw [hStg3]
    exact sub (p := dexData) (o := Dex.vaultBalanceOff) (y := amount) (hVbStg2.symm ▸ h.balance)
  have hChkSub : checkedSub64 (s.readU64 (pflData + PortfolioHeader.capitalOff)) amount PErr.insufficientFunds base =
      .ok (s.readU64 (pflData + PortfolioHeader.capitalOff) - amount) base :=
    (checkedSub64_ok_iff ..).mpr ⟨UInt64.le_iff_toNat_le.mp h.capital, rfl,
      u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp h.capital), rfl⟩
  have hChkAdd : checkedAdd64 (s.readU64 (pflData + PortfolioHeader.capitalOff) - amount)
      (s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)) base =
      .ok (s.readU64 (pflData + PortfolioHeader.capitalOff) - amount +
        s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)) base :=
    (checkedAdd64_ok_iff ..).mpr ⟨h.totCapFit, rfl, MathAuto.toNat_add_eq h.totCapFit, rfl⟩
  have hGetCap : PortfolioHeader.get_capital pflData base =
      .ok (s.readU64 (pflData + PortfolioHeader.capitalOff)) base :=
    hCapB ▸ (fwd_loadU64 _ _ _).run
  have hGetLk : PortfolioHeader.get_totalLockedMm pflData base =
      .ok (s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)) base := hLkB ▸ (fwd_loadU64 _ _ _).run
  have hGetIm : PortfolioHeader.get_totalIm pflData base =
      .ok (s.readU64 (pflData + PortfolioHeader.totalImOff)) base := hImB ▸ (fwd_loadU64 _ _ _).run
  have hGetDec : Dex.get_decimals dexData stg3 = .ok decimals stg3 :=
    (hPrefix Dex.decimalsOff (by decide)) ▸ (fwd_loadU8 _ _ _).run
  have hGetBump : Dex.get_vaultBump dexData stg3 = .ok vaultBump stg3 :=
    (hPrefix Dex.vaultBumpOff (by decide)) ▸ (fwd_loadU8 _ _ _).run
  refine (bind_ok hGetCap).trans ?_
  refine (bind_ok hChkSub).trans ?_
  refine (bind_ok hGetLk).trans ?_
  refine (bind_ok hChkAdd).trans ?_
  refine (bind_ok hGetIm).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.margin))).trans ?_
  refine (bind_ok hSetCap).trans ?_
  refine (bind_ok hSubTot).trans ?_
  refine (bind_ok hSubVb).trans ?_
  refine (bind_ok hGetDec).trans ?_
  refine (bind_ok hGetBump).trans ?_
  rw [hStg3Eq]

/-- Core Op 7 (`handleWithdrawCollateral`) stages the three ledger debits (`pfl.capital`,
    `dex.totalCapital`, `dex.vaultBalance`) over a stack-only `FreshCtx` frame and reaches
    `CPI.tokenTransferCheckedSigned`. -/
theorem collat_reaches_transfer (h : CollatChecks s specs) (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ base, MemStackOr s base (fun _ => False) ∧
      base = { s with mem := base.mem, stackSp := base.stackSp } ∧
      StackRoom base 449 ∧
      handleWithdrawCollateral ACC_MEM_LO s = CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3)
        (slot 5) amount decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump (collatStaged base specs) := by
  let trailCnt := UInt64.ofNat (specs.length - 7)
  let trailStart := if trailCnt > 0 then slot 7 else 0
  let amt := s.readU64 (packet + 1)
  let freeCap := s.readU64 (pflData + PortfolioHeader.capitalOff)
  let lockedMm := s.readU64 (pflData + PortfolioHeader.totalLockedMmOff)
  let totalIm := s.readU64 (pflData + PortfolioHeader.totalImOff)
  let totCap := s.readU64 (dexData + Dex.totalCapitalOff)
  let vaultBal := s.readU64 (dexData + Dex.vaultBalanceOff)
  let rRead : Percolator.Core.Impl.WithdrawRead :=
    ⟨amt, freeCap, lockedMm, totalIm, totCap, vaultBal, decimals, vaultBump⟩
  let tailPost : SolanaM Unit := do
    let res ← (Percolator.Core.Impl.withdrawCompute rRead).run
    (LeanSVM.Writes.nil.put PortfolioHeader.capitalOff res.1).emit pflData
      ((LeanSVM.Writes.nil
          |>.put Dex.vaultBalanceOff res.2.2
          |>.put Dex.totalCapitalOff res.2.1).emit dexData
        (CPI.tokenTransferCheckedSigned (slot 6) (slot 5) (slot 4) (slot 3) (slot 5)
          amt decimals TAG_DEX_VAULT (keyPtr (slot 0)) vaultBump))
  let kAfter : UInt64 → Ptr → SolanaM Unit := fun curSlot freshCtx => do
    checkAllLegsFreshLoop pflData freshCtx curSlot 0 true
    tailPost
  obtain ⟨base, hBaseStack, hBasePlain, hBaseRoom, hFc0, hFc1, hFc2, hFc3, hFc4, hSetup⟩ :=
    freshCtx_setup s (packet + 9) trailStart trailCnt hSp kAfter
  have hFresh : checkAllLegsFreshLoop pflData base.stackSp s.slot 0 true base = .ok () base :=
    h.fresh base hBaseStack hFc0 hFc1 hFc2 hFc3 hFc4
  refine ⟨base, hBaseStack, hBasePlain, hBaseRoom, ?_⟩
  have hSg : AccountView.isSigner (slot 2) s = .ok true s := by
    unfold AccountView.isSigner
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.signer]
  have hWr (j : Nat) (hj : j ∈ [0, 1]) : AccountView.isWritable (slot j) s = .ok true s := by
    unfold AccountView.isWritable
    refine (bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
    simp [Pure.pure, SolanaM.pure, h.writable j hj]
  have hEq (p q : Ptr) (heq : readPubkey s p = readPubkey s q) : pubkeyEq p q s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [heq], rfl⟩
  have hNe (p q : Ptr) (hne : readPubkey s p ≠ readPubkey s q) : pubkeyEq p q s = .ok false s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simp [hne], rfl⟩
  have hLenD : AccountView.dataLen (slot 0) s = .ok Dex.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.dexSize.symm, rfl⟩
  have hLenP : AccountView.dataLen (slot 1) s = .ok PflOff.size s :=
    (rawLoadU64_ok_iff ..).mpr ⟨h.pflSize.symm, rfl⟩
  have hMgD : loadU32 dexData Dex.magicOff s = .ok MAGIC_DEX s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [Dex.magicOff, u64_add_0] using h.dexMagic.symm, rfl⟩
  have hMgP : loadU32 pflData PortfolioHeader.magicOff s = .ok MAGIC_PORTFOLIO s :=
    (loadU32_ok_iff ..).mpr ⟨by simpa [PortfolioHeader.magicOff, u64_add_0] using h.pflMagic.symm, rfl⟩
  have hTok : checkTokenProg (slot 6) s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl h.token⟩
  have hComp : (Percolator.Core.Impl.withdrawCompute rRead).run base =
      .ok (freeCap - amt, totCap - amt, vaultBal - amt) base := by
    rw [(Percolator.Core.Impl.withdrawCompute rRead).valid base]
    have hEv : (Percolator.Core.Impl.withdrawCompute rRead).eval =
        .ok (freeCap - amt, totCap - amt, vaultBal - amt) := by
      rw [Percolator.Verify.AbstractVaultSpecs.withdrawCompute_eval_ok_iff]
      exact ⟨h.capital, h.totCapFit, h.margin, h.totalCap, h.balance, rfl⟩
    rw [hEv]
    rfl
  have cSpan := (h.pflRegion.field (off := PortfolioHeader.capitalOff) (n := 8) (by decide)).span
  have tSpan := (h.dexRegion.field (off := Dex.totalCapitalOff) (n := 8) (by decide)).span
  have vSpan := (h.dexRegion.field (off := Dex.vaultBalanceOff) (n := 8) (by decide)).span
  have hAmtB : base.readU64 (packet + 1) = amt :=
    readU64_outside_writes hBaseStack (ix_payload_span h.valid) (fun _ _ hf => hf)
  have hCapB : base.readU64 (pflData + PortfolioHeader.capitalOff) = freeCap :=
    readU64_outside_writes hBaseStack cSpan (fun _ _ hf => hf)
  have hTotB : base.readU64 (dexData + Dex.totalCapitalOff) = totCap :=
    readU64_outside_writes hBaseStack tSpan (fun _ _ hf => hf)
  have hVbB : base.readU64 (dexData + Dex.vaultBalanceOff) = vaultBal :=
    readU64_outside_writes hBaseStack vSpan (fun _ _ hf => hf)
  have hStg1 : storeU64 pflData PortfolioHeader.capitalOff (freeCap - amt) base =
      .ok () (base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)) :=
    (fwd_storeU64 _ _ _ _ (Nat.le_of_lt cSpan.2)).run
  have hStg2 : storeU64 dexData Dex.totalCapitalOff (totCap - amt)
      (base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)) =
      .ok () ((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt)) :=
    (fwd_storeU64 _ _ _ _ (Nat.le_of_lt tSpan.2)).run
  have hStg3 : storeU64 dexData Dex.vaultBalanceOff (vaultBal - amt)
      ((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt)) =
      .ok () (((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt)).writeU64
        (dexData + Dex.vaultBalanceOff) (vaultBal - amt)) :=
    (fwd_storeU64 _ _ _ _ (Nat.le_of_lt vSpan.2)).run
  have hCollatEq :
      (((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt)).writeU64
        (dexData + Dex.vaultBalanceOff) (vaultBal - amt)) = collatStaged base specs := by
    have hOne : MemStackOr base (base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt))
        (inSpan (pflData + PortfolioHeader.capitalOff) 8) :=
      memStackOr_writeU64 _ (Nat.le_of_lt cSpan.2)
    have hTwo : MemStackOr base ((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt))
        (fun q => inSpan (pflData + PortfolioHeader.capitalOff) 8 q ∨ inSpan (dexData + Dex.totalCapitalOff) 8 q) :=
      hOne.trans (memStackOr_writeU64 _ (Nat.le_of_lt tSpan.2))
    have hTot1 : (base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).readU64
        (dexData + Dex.totalCapitalOff) = totCap := by
      rw [readU64_outside_writes hOne tSpan
        (Avoids.span ((h.dexRegion.field (by decide)).disjoint (h.pflRegion.field (by decide)) h.valid (by decide)))]
      exact hTotB
    have hVb2 : ((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
        (dexData + Dex.totalCapitalOff) (totCap - amt)).readU64 (dexData + Dex.vaultBalanceOff) = vaultBal := by
      rw [readU64_outside_writes hTwo vSpan (Avoids.spans₂
        ((h.dexRegion.field (by decide)).disjoint (h.pflRegion.field (by decide)) h.valid (by decide))
        (FrameAuto.fields_disjoint h.dexRegion.span (by decide) (by decide) (.inl (by decide))))]
      exact hVbB
    unfold collatStaged subtract
    dsimp only
    change (((base.writeU64 (pflData + PortfolioHeader.capitalOff) (freeCap - amt)).writeU64
      (dexData + Dex.totalCapitalOff) (totCap - amt)).writeU64
      (dexData + Dex.vaultBalanceOff) (vaultBal - amt)) = _
    rw [hAmtB, hCapB, hTot1, hVb2]
  have hQBind : ∀ {α β}
      (q : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  have hAssoc : ∀ {α β γ} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun y => f y >>= g) := by
    intro α β γ m f g
    funext st
    dsimp only [Bind.bind, SolanaM.bind]
    cases m st
    all_goals rfl
  have hPure : ∀ {α β} (y : α) (f : α → SolanaM β), (Pure.pure y >>= f) = f y :=
    fun _ _ => rfl
  unfold handleWithdrawCollateral
  refine (bind_ok (parseStrict7Trail_of_valid h.valid h.len h.marker)).trans ?_
  unfold LeanSVM.Verify.Query.CpiUpdate2.run
  dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler,
    Percolator.Core.Impl.withdrawClock, LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Writes.emit,
    LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run, Percolator.Core.Impl.withdrawTransferCall]
  simp only [hQBind, hQPure, hAssoc, hPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, Percolator.Core.Impl.checkTokenProgQuery]
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hSg).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 0 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hWr 1 (by decide))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 0 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_self_eq_true _))).trans ?_
  refine (bind_ok hMgD).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_self_eq_true _))).trans ?_
  refine (bind_ok (hEq _ _ (h.owned 1 (by decide)))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hLenP).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_self_eq_true _))).trans ?_
  refine (bind_ok hMgP).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_self_eq_true _))).trans ?_
  refine (bind_ok (hEq _ _ h.dex.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.owner.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok hTok).trans ?_
  refine (bind_ok (hEq _ _ h.mint.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ h.vault.symm)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.mintOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hEq _ _ (h.vaultOwner.trans h.token.symm))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (hNe _ _ h.distinct)).trans ?_
  refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
  refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true h.positive))).trans ?_
  iterate 5 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  iterate 2 refine (bind_ok (fwd_loadU8 _ _ _).run).trans ?_
  refine hSetup.trans ?_
  dsimp only [kAfter]
  refine (bind_ok hFresh).trans ?_
  dsimp only [tailPost]
  refine (bind_ok hComp).trans ?_
  refine (bind_ok hStg1).trans ?_
  refine (bind_ok hStg2).trans ?_
  refine (bind_ok hStg3).trans ?_
  rw [hCollatEq]
  rfl

theorem dispatch_collat (valid : ValidSerializedInput s ACC_MEM_LO specs 9)
    (tag : s.readU8 packet = IxOp.withdrawCollateral) :
    Core.dispatch ACC_MEM_LO s = handleWithdrawCollateral ACC_MEM_LO s := by
  rw [dispatch_eq_route valid.parseIxOnly_valid (show 1 ≤ (9 : UInt64).toNat by decide)]
  change route (s.readU8 packet) ACC_MEM_LO s = _
  rw [tag]
  rfl

/-- Core Op 7 (`handleWithdrawCollateral`) dispatches and pays via the shared `dispatch_paid_of_staged`
    helper, transferring the exact `MemStackOr` and SPL balances onto `collatStaged s specs`. -/
theorem collat_dispatch_paid {pid : Pubkey}
    (h : CollatChecks s specs) (tag : s.readU8 packet = IxOp.withdrawCollateral)
    (layout : CalleeEntry s specs 9) (pay : Payment s specs)
    (hSp : s.stackSp = STACK_MEM_HI) (caller : s.callerProgramId.length = 32)
    (policy : CpiPolicyAgave pid s.cpiHandler)
    (id : pubkeyToBytes (readPubkey s (packet + 9)) = s.callerProgramId) :
    ∃ t, Core.dispatch ACC_MEM_LO s = .ok () t ∧
      MemStackOr s t (DataByte ACC_MEM_LO specs) ∧
      MemStackOr (collatStaged s specs) t (transferBalanceWrites (slot 5) (slot 3)) ∧
      splBalance t (slot 5) = splBalance (collatStaged s specs) (slot 5) - amount ∧
      splBalance t (slot 3) = splBalance (collatStaged s specs) (slot 3) + amount ∧
      t.cpiBaselineMem = some t.mem := by
  obtain ⟨base, hBaseStack, hBasePlain, hBaseRoom, hReach⟩ := collat_reaches_transfer h hSp
  obtain ⟨m1, h1⟩ := subtract_plain (s := base) (t := base) (m := base.mem) (by
      cases base
      rfl) (pflData + PortfolioHeader.capitalOff) (base.readU64 (packet + 1))
  obtain ⟨m2, h2⟩ := subtract_plain h1 (dexData + Dex.totalCapitalOff) (base.readU64 (packet + 1))
  obtain ⟨m3, h3⟩ := subtract_plain h2 (dexData + Dex.vaultBalanceOff) (base.readU64 (packet + 1))
  have hPlain : collatStaged base specs =
      { s with mem := (collatStaged base specs).mem, stackSp := (collatStaged base specs).stackSp } := by
    have hStg : collatStaged base specs = { base with mem := m3 } := h3
    rw [hStg, hBasePlain]
  have hStgRoom : StackRoom (collatStaged base specs) 449 := hBaseRoom
  have hOwned := h.ownedLedger_from hBaseStack id
  obtain ⟨t, hRun, hSplFrame, hDeb, hCred, hReset⟩ := dispatch_paid_of_staged h.valid h.len h.nd layout pay
    hStgRoom caller policy hOwned hPlain ((dispatch_collat h.valid tag).trans hReach)
  have hData := data_only_of_owned h.valid h.len h.nd pay hOwned hSplFrame
  have hAccAgree := collatStaged_accMem_agree h hBaseStack
  have hSplFrameS : MemStackOr (collatStaged s specs) t (transferBalanceWrites (slot 5) (slot 3)) :=
    fun z hz => (hSplFrame z hz).trans (hAccAgree z (Nat.le_of_not_lt fun hLt => hz (Or.inl hLt)))
  have hTokBal (j : Nat) (hj : j < 7) (hLenTok : s.readU64 (slot j + ABI.accDataLenOffset) = 165) :
      splBalance (collatStaged base specs) (slot j) = splBalance (collatStaged s specs) (slot j) := by
    have hReg := record h.valid (Nat.lt_of_lt_of_le hj h.len) (h.nd j hj) (UInt64.le_of_eq hLenTok.symm)
    have hSpan := (hReg.field (off := 64) (n := 8) (by decide)).span
    exact readU64_eq_of_mem_agree (Nat.le_of_lt hSpan.2) fun z hz => hAccAgree z (Nat.le_trans hSpan.1 hz.1)
  rw [hTokBal 5 (by decide) pay.accounts.sourceSize] at hDeb
  rw [hTokBal 3 (by decide) pay.accounts.destSize] at hCred
  exact ⟨t, hRun, hData, hSplFrameS, hDeb, hCred, hReset⟩

variable {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {caller pid : Pubkey}
    {stack : List Pubkey} {linked : List (List UInt8)} {mem : UInt64 → UInt8} {inv : CpiInvocation}

local notation "cChild" => nested reg (d + 1) fb (caller :: stack) linked pid inv
local notation "cViews" => cpiCalleeAccSpecs mem inv

/-- Exact linked-CPI callee execution for Core Op 7 (`handleWithdrawCollateral`), preserving both
    the three Core ledger debits in `collatStaged` and the exact SPL balance write footprint
    `(slot 5, slot 3)`. Shares `dispatch_paid_of_staged` & `data_only_of_owned` with Ops 9/25. -/
theorem collat_linked_paid_exact {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (priv : cpiPrivilegesValid mem inv = true)
    (marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (cChild m i).1)
      linked (fun m i => (cChild m i).2) = some s)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = IxOp.withdrawCollateral)
    (checks : CollatChecks s cViews) (pay : Payment s cViews) :
    let stg := collatStaged s cViews
    let amt := s.readU64 (calleeIx mem inv + 1)
    ∃ t, linkedCore reg (d + 1) fb (caller :: stack) linked mem inv =
      (0, commitCpiCalleeWritable mem inv t) ∧ MemStackOr s t (DataByte ACC_MEM_LO cViews) ∧
      MemStackOr stg t (transferBalanceWrites (accPtr ACC_MEM_LO cViews 5) (accPtr ACC_MEM_LO cViews 3)) ∧
      splBalance t (accPtr ACC_MEM_LO cViews 5) = splBalance stg (accPtr ACC_MEM_LO cViews 5) - amt ∧
      splBalance t (accPtr ACC_MEM_LO cViews 3) = splBalance stg (accPtr ACC_MEM_LO cViews 3) + amt :=
  linked_core_debit_paid res unique registered key safe priv marshal policy width tag checks.valid
    fun op layout sp plen hPol id => collat_dispatch_paid checks op layout pay sp plen (pid := pid) hPol id

variable (reg d fb caller stack linked pid mem inv) in
/-- Core Op 7 (`handleWithdrawCollateral`) and token checks on the input accounts before the first debit. -/
def CollatInputs : Prop :=
  ∀ s, marshalCpiCalleeStateWith pid mem inv (fun m i => (cChild m i).1)
      linked (fun m i => (cChild m i).2) = some s →
    CollatChecks s cViews ∧ Payment s cViews

/-- Core Op 7 (`handleWithdrawCollateral`) passes the linked handler, writeback, and allocation checks. -/
theorem collat_invoke {resolved : List CpiAccountInfo} {vs : List AccountView}
    (registered : reg pid = some Core.dispatch)
    (key : memReadPubkey mem inv.progKeyPtr = pid)
    (priv : cpiPrivilegesValid mem inv = true)
    (policy : CpiPolicyAgave pid (linkedCore reg d fb (pid :: caller :: stack) linked))
    (width : inv.dataLen = 9) (tag : mem inv.dataPtr = IxOp.withdrawCollateral)
    (res : resolveCpiInfos mem inv = some resolved) (infos : inv.infos = resolved)
    (unique : (resolved.map (cpiInfoKey mem)).Nodup) (geometry : CpiSlotsGeom resolved vs)
    (safe : isIndirectReentrancy inv (caller :: stack) pid = false)
    (count : resolved.length ≤ 255)
    (sizes : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (inputs : CollatInputs reg d fb caller pid stack linked mem inv) :
    ∃ prop, cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      linkedCore reg (d + 1) fb (caller :: stack) linked mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧ inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC :=
  invoke_core_debit (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := pid)
    (stack := stack) (linked := linked) width res infos unique geometry count sizes fun s marshal =>
      let ⟨checks, pay⟩ := inputs s marshal
      let ⟨t, ok, frame, _, _, _⟩ := collat_linked_paid_exact (d := d) (fb := fb) (linked := linked)
        res unique registered key safe priv marshal policy width tag checks pay
      ⟨t, checks.valid, pay.accounts.budget, ok, frame⟩

/-- `collatStaged` leaves every data byte of any non-`dex`, non-`pfl` callee slot unchanged. -/
theorem collatStaged_mem_other {cs : SvmState} {vs : List SerializedAccSpec}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = PflOff.size)
    {j : Nat} (hj : j < 7) (hne0 : j ≠ 0) (hne1 : j ≠ 1) {len : UInt64}
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO vs j + ABI.accDataLenOffset) = len)
    {off : Nat} (hoff : off < len.toNat) :
    (collatStaged cs vs).mem (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) =
      cs.mem (dataPtr (accPtr ACC_MEM_LO vs j) + UInt64.ofNat off) :=
  threeDebitStaged_mem_other hValid hLen hNd hDexLen hPflLen (by decide) (by decide) (by decide)
    hj hne0 hne1 hLenJ hoff

/-- `collatStaged` debits `pfl.capital` by `amt` and leaves every other byte of `pfl` unchanged. -/
theorem collatStaged_mem_pfl {cs : SvmState} {vs : List SerializedAccSpec}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = PflOff.size) :
    let stg := collatStaged cs vs
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.capitalOff) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.capitalOff) - amt ∧
    ∀ off, off < PflOff.size.toNat →
      off < PortfolioHeader.capitalOff.toNat ∨ PortfolioHeader.capitalOff.toNat + 8 ≤ off →
      stg.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO vs 1) + UInt64.ofNat off) :=
  threeDebitStaged_mem_slot1 hValid hLen hNd hDexLen hPflLen (by decide) (by decide) (by decide)

/-- `collatStaged` debits `dex.totalCapital` and `dex.vaultBalance` by `amt` and leaves every other
    byte of `dex` unchanged. -/
theorem collatStaged_mem_dex {cs : SvmState} {vs : List SerializedAccSpec}
    (hValid : ValidSerializedInput cs ACC_MEM_LO vs 9)
    (hLen : 7 ≤ vs.length) (hNd : ∀ r (hr : r < 7), (vs[r]'(Nat.lt_of_lt_of_le hr hLen)).isDup = false)
    (hDexLen : cs.readU64 (accPtr ACC_MEM_LO vs 0 + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : cs.readU64 (accPtr ACC_MEM_LO vs 1 + ABI.accDataLenOffset) = PflOff.size) :
    let stg := collatStaged cs vs
    let amt := cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1)
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + Dex.totalCapitalOff) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + Dex.totalCapitalOff) - amt ∧
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + Dex.vaultBalanceOff) =
      cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 0) + Dex.vaultBalanceOff) - amt ∧
    ∀ off, off < Dex.size.toNat →
      (off < Dex.totalCapitalOff.toNat ∨ Dex.totalCapitalOff.toNat + 8 ≤ off) →
      (off < Dex.vaultBalanceOff.toNat ∨ Dex.vaultBalanceOff.toNat + 8 ≤ off) →
      stg.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) =
        cs.mem (dataPtr (accPtr ACC_MEM_LO vs 0) + UInt64.ofNat off) :=
  threeDebitStaged_mem_slot0 hValid hLen hNd hDexLen hPflLen (by decide) (by decide) (by decide) (by decide)

end CoreCollatFwd

section CoreCollatContract

open LeanSVM.Verify.HandlerContract

/-- Functional `#232` `Contract` for Core Op 7 (`WithdrawCollateral`): debits `dex` `totalCapital`
    and `vaultBalance`, debits `pfl` `capital`, then invokes classic SPL `Contract.splTransfer`
    from `vault` to `dst` over `coreSplScope`. -/
def coreCollatContract (dex pfl mint vault dst : Pubkey) (db : HandlerContract.AccountDb)
    (amt : UInt64) : Contract :=
  .seq (.words dex
    [(Dex.totalCapitalOff, byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat - amt),
     (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)])
    (.seq (.words pfl
      [(PortfolioHeader.capitalOff, byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt)])
      (.invoke (coreSplScope vault mint dst) (Contract.splTransfer db vault dst amt)))

/-- `coreCollatContract` only targets programs `core` and `splTokenProgId` (`Foreign` establishes
    program exclusion, while full account-ownership protection additionally requires `Enabled`). -/
theorem coreCollatContract_foreign {core dex pfl mint vault dst foreignOwner : Pubkey}
    {db : HandlerContract.AccountDb} {amt : UInt64}
    (hCore : core ≠ foreignOwner) (hTok : splTokenProgId ≠ foreignOwner) :
    (coreCollatContract dex pfl mint vault dst db amt).Foreign foreignOwner core := by
  refine ⟨⟨hCore, hCore, hCore⟩, ⟨hCore, hCore⟩, ?_⟩
  simp only [coreSplScope, Contract.splTransfer, Contract.Foreign]
  exact ⟨hTok, hTok, hTok⟩

/-- Under Core + classic SPL Token v1 preconditions, `coreCollatContract` is enabled under the
    2-level vault withdrawal PDA relation. -/
theorem coreCollatContract_enabled_of_spl
    {pid core auth dex pfl mint vault dst : Pubkey} {sc : Scope} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hProg : sc.program = core)
    (hWrDex : metaIsWritable sc.metas dex = true) (hWrPfl : metaIsWritable sc.metas pfl = true)
    (hWrV : metaIsWritable sc.metas vault = true) (hWrDst : metaIsWritable sc.metas dst = true)
    (hOwnDex : (db dex).owner = core) (hOwnPfl : (db pfl).owner = core)
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl)
    (hOwnV : (db vault).owner = splTokenProgId) (hOwnDst : (db dst).owner = splTokenProgId)
    (hSzV : 72 ≤ (db vault).data.size) (hSzDst : 72 ≤ (db dst).data.size)
    (hAmtLe : amt ≤ (db vault).splAmount)
    (hDstNoWrap : (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) :
    (coreCollatContract dex pfl mint vault dst db amt).Enabled
      (fun prog signer => (prog = pid ∧ signer = auth) ∨ (prog = core ∧ signer = vault)) sc db := by
  let pda : Pubkey → Pubkey → Prop := fun prog signer => (prog = pid ∧ signer = auth) ∨ (prog = core ∧ signer = vault)
  let wDex : Contract := .words dex
    [(Dex.totalCapitalOff, byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat - amt),
     (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)]
  let wPfl : Contract := .words pfl
    [(PortfolioHeader.capitalOff, byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt)]
  have hSzDex1 : (patch (db dex).data Dex.totalCapitalOff.toNat
      (u64ToLeBytes (byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat - amt))).size = Dex.size.toNat := by
    rw [patch_size, hSzDex]
  have hEnDex : wDex.Enabled pda sc db := by
    simp only [wDex, Contract.words, Contract.Enabled, Contract.apply, hWrDex, hProg, hOwnDex, u64_bytes_len, hSzDex,
      hSzDex1, ↓reduceIte, show Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat by decide,
      show Dex.vaultBalanceOff.toNat + 8 ≤ Dex.size.toNat by decide, and_self]
  have hPflAfterDex : wDex.apply db pfl = db pfl := words_apply_other dex pfl _ db hDP.symm
  have hEnPfl : wPfl.Enabled pda sc (wDex.apply db) := by
    simp only [wPfl, Contract.words, Contract.Enabled, hPflAfterDex, hWrPfl, hProg, hOwnPfl, u64_bytes_len, hSzPfl,
      show PortfolioHeader.capitalOff.toNat + 8 ≤ PflOff.size.toNat by decide, and_self]
  have hGrants : sc.grants (coreSplScope vault mint dst) pda := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [coreSplScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or,
        Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with rfl | rfl
      · exact hWrV
      · exact hWrDst
    · simp only [coreSplScope, List.mem_singleton] at hx
      rw [hx]
      exact Or.inr (Or.inr ⟨hProg, rfl⟩)
  let db2 := wPfl.apply (wDex.apply db)
  have hDb2V : db2 vault = db vault :=
    (words_apply_other pfl vault _ _ hV1).trans (words_apply_other dex vault _ _ hV0)
  have hDb2Dst : db2 dst = db dst :=
    (words_apply_other pfl dst _ _ hD1).trans (words_apply_other dex dst _ _ hD0)
  have hWrSplV : metaIsWritable (coreSplScope vault mint dst).metas vault = true := by
    simp [coreSplScope, metaIsWritable]
  have hWrSplDst : metaIsWritable (coreSplScope vault mint dst).metas dst = true := by
    simp [coreSplScope, metaIsWritable]
  have hEnSpl : (Contract.splTransfer db vault dst amt).Enabled pda (coreSplScope vault mint dst) db2 := by
    unfold Contract.splTransfer Contract.Enabled
    refine ⟨decide_eq_true ⟨hVD, hAmtLe, hDstNoWrap⟩, ⟨hWrSplV, ?_, ?_⟩, ?_⟩
    · change (db2 vault).owner = splTokenProgId
      rw [hDb2V]
      exact hOwnV
    · change 64 + (u64ToLeBytes ((db vault).splAmount - amt)).length ≤ (db2 vault).data.size
      rw [hDb2V, u64_bytes_len]
      omega
    have hDstEq : ((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst = db dst := by
      simp only [Contract.apply, show dst ≠ vault from hVD.symm, ↓reduceIte, hDb2Dst]
    change metaIsWritable (coreSplScope vault mint dst).metas dst = true ∧
      (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).owner = splTokenProgId ∧
      64 + (u64ToLeBytes ((db dst).splAmount + amt)).length ≤
        (((Contract.store vault 64 (u64ToLeBytes ((db vault).splAmount - amt))).apply db2) dst).data.size
    rw [hDstEq, u64_bytes_len]
    exact ⟨hWrSplDst, hOwnDst, by omega⟩
  exact ⟨hEnDex, hEnPfl, hGrants, hEnSpl⟩

/-- Exact functional effects of `coreCollatContract.apply` on `dex`, `pfl`, `vault`, `dst`,
    and every untouched account. -/
theorem coreCollatContract_apply_effects
    {dex pfl mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hSzDex : (db dex).data.size = Dex.size.toNat) (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl) :
    let ct := coreCollatContract dex pfl mint vault dst db amt
    byteArrayReadU64 (ct.apply db dex).data Dex.totalCapitalOff.toNat =
      byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat - amt ∧
    byteArrayReadU64 (ct.apply db dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt ∧
    byteArrayReadU64 (ct.apply db pfl).data PortfolioHeader.capitalOff.toNat =
      byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt ∧
    byteArrayReadU64 (ct.apply db pfl).data PortfolioHeader.totalLockedMmOff.toNat =
      byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat ∧
    byteArrayReadU64 (ct.apply db pfl).data PortfolioHeader.totalImOff.toNat =
      byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat ∧
    (ct.apply db vault).splAmount = (db vault).splAmount - amt ∧
    (ct.apply db dst).splAmount = (db dst).splAmount + amt ∧
    ∀ x, x ≠ dex → x ≠ pfl → x ≠ vault → x ≠ dst → ct.apply db x = db x := by
  intro ct
  obtain ⟨hDexEq, hPflEq, hVAmt, hDAmt, hOther⟩ :=
    twoWordsSpl_apply (mint := mint) (vault := vault) (dst := dst) (amt := amt)
      (fs1 := [(Dex.totalCapitalOff, byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat - amt),
        (Dex.vaultBalanceOff, byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat - amt)])
      (fs2 := [(PortfolioHeader.capitalOff, byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt)])
      hSzV hSzDst hDP hVD hV0 hV1 hD0 hD1
  dsimp only [ct, coreCollatContract]
  refine ⟨?_, ?_, ?_, ?_, ?_, hVAmt, hDAmt, hOther⟩
  · rw [hDexEq]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [byteArrayReadU64_patch_disjoint (by
      rw [patch_size, hSzDex]
      decide) (Or.inr (by decide))]
    exact Contract.byteArrayReadU64_patch_u64 (by
      rw [hSzDex]
      decide)
  · rw [hDexEq]
    simpa only [Contract.words, Contract.apply, ↓reduceIte] using
      patch_u64_readback (by
        rw [patch_size, hSzDex]
        decide)
  · rw [hPflEq]
    simpa only [Contract.words, Contract.apply, ↓reduceIte] using
      patch_u64_readback (by
        rw [hSzPfl]
        decide)
  · rw [hPflEq]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    exact byteArrayReadU64_patch_disjoint (by
      rw [hSzPfl]
      decide) (Or.inl (by decide))
  · rw [hPflEq]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    exact byteArrayReadU64_patch_disjoint (by
      rw [hSzPfl]
      decide) (Or.inr (by decide))

/-- Exact `Nat` debit/credit consequences of `coreCollatContract_apply_effects` under non-underflow
    and non-wrap bounds (DEX `totalCapital`, DEX `vaultBalance`, portfolio `capital`, vault SPL
    debit, and recipient SPL credit). -/
theorem coreCollatContract_apply_nat_exact
    {dex pfl mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    (hSzDex : (db dex).data.size = Dex.size.toNat)
    (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl)
    (hTot : amt ≤ byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat)
    (hVb : amt ≤ byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat)
    (hCap : amt ≤ byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat)
    (hSrc : amt ≤ (db vault).splAmount)
    (hDstFit : (db dst).splAmount.toNat + amt.toNat < 2 ^ 64) :
    let ct := coreCollatContract dex pfl mint vault dst db amt
    (byteArrayReadU64 (ct.apply db dex).data Dex.totalCapitalOff.toNat).toNat =
      (byteArrayReadU64 (db dex).data Dex.totalCapitalOff.toNat).toNat - amt.toNat ∧
    (byteArrayReadU64 (ct.apply db dex).data Dex.vaultBalanceOff.toNat).toNat =
      (byteArrayReadU64 (db dex).data Dex.vaultBalanceOff.toNat).toNat - amt.toNat ∧
    (byteArrayReadU64 (ct.apply db pfl).data PortfolioHeader.capitalOff.toNat).toNat =
      (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat).toNat - amt.toNat ∧
    (ct.apply db vault).splAmount.toNat = (db vault).splAmount.toNat - amt.toNat ∧
    (ct.apply db dst).splAmount.toNat = (db dst).splAmount.toNat + amt.toNat := by
  obtain ⟨h1, h2, h3, _, _, h6, h7, _⟩ :=
    coreCollatContract_apply_effects hSzDex hSzPfl hSzV hSzDst hDP hVD hV0 hV1 hD0 hD1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact UInt64.toNat_sub_of_le _ _ hTot
  · rw [h2]
    exact UInt64.toNat_sub_of_le _ _ hVb
  · rw [h3]
    exact UInt64.toNat_sub_of_le _ _ hCap
  · rw [h6]
    exact UInt64.toNat_sub_of_le _ _ hSrc
  · rw [h7]
    exact u64_add_toNat_noWrap hDstFit

end CoreCollatContract

end Percolator.Verify.PromiseCoreDebitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreDebitFwd."
