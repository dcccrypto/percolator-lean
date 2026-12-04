/-
  Percolator.Verify.InsReceiptSum
  **Receipt-Share Conservation Bound (`ChainReceiptsBounded`) & Complete Elimination of `hPosShares`**:

  Proves that the sum of shares across ALL live `MAGIC_INSURANCE` receipts for market `mKey`
  never exceeds `chainMktTotalInsShares c mKey`, inductively across EVERY transition:
    - `tick`, `externalTx`,
    - ALL 24 compiled opcodes of `Percolator.Program.dispatch` under `defaultCpiHandler`
      (including exact share-minting accounting in Op 8 `DepositInsurance` and exact
       share-burning accounting in Op 9 `WithdrawInsurance`!),
    - AND arbitrary external Op 23 matchers under `CpiPolicy` (ZERO `hMatcherLaw`, ZERO `hNoDup`)!

  As an immediate corollary, whenever user `u` holds a live receipt `rKey` with positive shares
  (`0 < chainInsReceiptShares c rKey`) and `u ∉ signers`, Op 9 CANNOT burn `mKey.totalInsShares`
  to `0` (`0 < chainMktTotalInsShares c' mKey` is PROVED as a theorem, eliminating `hPosShares`!).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainBridge

namespace Percolator.Verify.InsReceiptSum

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps hiding perc_requireNonDup_ok
open Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainTargetPure Percolator.Verify.ChainTargetSpl
open Percolator.Verify.ChainTargetSpl2 Percolator.Verify.ChainTargetOp12
open Percolator.Verify.ChainBridge

/-! ===========================================================================
    SECTION 1: `isLiveInsReceipt`, `ChainReceiptsBounded`, & LIST-SUM ARITHMETIC
    =========================================================================== -/

/-- `a` is an initialized `MAGIC_INSURANCE` receipt for market `mKey` owned by `df.percProgId`. -/
def isLiveInsReceipt (df : DeploymentFacts) (mKey : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = df.percProgId ∧
  a.data.size = InsOff.size.toNat ∧
  byteArrayReadU32 a.data InsOff.magic.toNat = MAGIC_INSURANCE ∧
  LeanSVM.Verify.byteArrayReadPubkey a.data InsOff.market.toNat = mKey

/-- **Receipt-Share Conservation Bound (`ChainReceiptsBounded df mKey c`)**:
    There exists a finite duplicate-free list `S : List Pubkey` covering ALL live `MAGIC_INSURANCE`
    receipts for `mKey` on `c` whose total shares do not exceed `chainMktTotalInsShares c mKey`. -/
def ChainReceiptsBounded (df : DeploymentFacts) (mKey : Pubkey) (c : Chain) : Prop :=
  ∃ S : List Pubkey,
    S.Nodup ∧
    (∀ k a, c.accts k = some a → isLiveInsReceipt df mKey a → k ∈ S) ∧
    (S.map (fun k => chainInsReceiptShares c k)).sum ≤ chainMktTotalInsShares c mKey

/-- Pointwise `≤` on list elements implies `≤` on mapped sums. -/
theorem list_sum_le_of_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Filtering a list never increases its mapped `Nat` sum. -/
theorem list_sum_filter_le {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
    · exact Nat.le_trans ih (Nat.le_add_left _ _)
    · exact Nat.add_le_add_left ih _

/-- Any element's value is `≤` the sum of the mapped list. -/
theorem list_mem_le_sum {α : Type} {L : List α} {x : α} (f : α → Nat) (hx : x ∈ L) :
    f x ≤ (L.map f).sum := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

/-- Increasing a single entry `r ∈ L` (with `L.Nodup`) by `d` increases the sum by `d`. -/
theorem list_sum_update_add {α : Type} {L : List α} {r : α} {d : Nat} (f g : α → Nat)
    (hNd : L.Nodup) (hr : r ∈ L)
    (hOther : ∀ k ∈ L, k ≠ r → g k = f k)
    (hAt : g r = f r + d) :
    (L.map g).sum = (L.map f).sum + d := by
  induction L with
  | nil => cases hr
  | cons a t ih =>
    have ⟨haNotIn, hNdT⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with rfl | ht
    · have hRest : t.map g = t.map f :=
        List.map_congr_left fun k hk => hOther k (List.mem_cons_of_mem r hk) (fun h => haNotIn (h ▸ hk))
      rw [hAt, hRest]; omega
    · have hNe : a ≠ r := fun h => haNotIn (h ▸ ht)
      have hRest := ih hNdT ht (fun k hk => hOther k (List.mem_cons_of_mem a hk))
      rw [hOther a (List.mem_cons_self ..) hNe, hRest]; omega

/-- Decreasing a single entry `r ∈ L` (with `L.Nodup`) by `d ≤ f r` decreases the sum by `d`. -/
theorem list_sum_update_sub {α : Type} {L : List α} {r : α} {d : Nat} (f g : α → Nat)
    (hNd : L.Nodup) (hr : r ∈ L) (hd : d ≤ f r)
    (hOther : ∀ k ∈ L, k ≠ r → g k = f k)
    (hAt : g r = f r - d) :
    (L.map g).sum + d = (L.map f).sum := by
  induction L with
  | nil => cases hr
  | cons a t ih =>
    have ⟨haNotIn, hNdT⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with rfl | ht
    · have hRest : t.map g = t.map f :=
        List.map_congr_left fun k hk => hOther k (List.mem_cons_of_mem r hk) (fun h => haNotIn (h ▸ hk))
      rw [hAt, hRest]; omega
    · have hNe : a ≠ r := fun h => haNotIn (h ▸ ht)
      have hRest := ih hNdT ht (fun k hk => hOther k (List.mem_cons_of_mem a hk))
      rw [hOther a (List.mem_cons_self ..) hNe]; omega

/-- **Automatic `0 < chainMktTotalInsShares` Corollary**:
    Any live user receipt with positive shares implies strictly positive `totalInsShares`
    whenever `ChainReceiptsBounded` holds! -/
theorem pos_totalInsShares_of_receipt_bounded
    (df : DeploymentFacts) {u mKey rKey : Pubkey} {c : Chain}
    (hRec : ChainInsReceiptOk df u mKey rKey c)
    (hRecPos : 0 < chainInsReceiptShares c rKey)
    (hBnd : ChainReceiptsBounded df mKey c) :
    0 < chainMktTotalInsShares c mKey := by
  obtain ⟨rA, hRAcc, hROwn, hRSz, hRMag, _, hRMkt⟩ := hRec
  obtain ⟨S, _, hCov, hSum⟩ := hBnd
  have hMem : rKey ∈ S := hCov rKey rA hRAcc ⟨hROwn, hRSz, hRMag, hRMkt⟩
  exact Nat.lt_of_lt_of_le hRecPos (Nat.le_trans (list_mem_le_sum (chainInsReceiptShares c) hMem) hSum)

/-- Extract a filtered duplicate-free cover `S_live` containing *exactly* live receipts on `c`. -/
theorem receiptsBounded_filter_live {df : DeploymentFacts} {mKey : Pubkey} {c : Chain}
    (hBnd : ChainReceiptsBounded df mKey c) :
    ∃ S : List Pubkey,
      S.Nodup ∧
      (∀ k, k ∈ S ↔ ∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a) ∧
      (S.map (fun k => chainInsReceiptShares c k)).sum ≤ chainMktTotalInsShares c mKey := by
  classical
  obtain ⟨S0, hNd0, hCov0, hSum0⟩ := hBnd
  let p : Pubkey → Bool := fun k => decide (∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a)
  refine ⟨S0.filter p, hNd0.filter p, fun k => ?_, Nat.le_trans (list_sum_filter_le S0 p _) hSum0⟩
  constructor
  · intro hk; exact of_decide_eq_true (List.mem_filter.mp hk).2
  · intro ⟨a, hA, hLive⟩
    exact List.mem_filter.mpr ⟨hCov0 k a hA hLive, decide_eq_true ⟨a, hA, hLive⟩⟩

/-- **Generic Preservation Criterion**:
    If `mKey.totalInsShares` does not decrease and every live receipt on `c'` was already live on `c`
    with `shares' ≤ shares`, then `ChainReceiptsBounded` is preserved! -/
theorem receiptsBounded_of_no_new_no_increase
    {df : DeploymentFacts} {mKey : Pubkey} {c c' : Chain}
    (hBnd : ChainReceiptsBounded df mKey c)
    (hMktLe : chainMktTotalInsShares c mKey ≤ chainMktTotalInsShares c' mKey)
    (hLive : ∀ k a', c'.accts k = some a' → isLiveInsReceipt df mKey a' →
      ∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a ∧
        (byteArrayReadU64 a'.data InsOff.shares.toNat).toNat ≤ (byteArrayReadU64 a.data InsOff.shares.toNat).toNat) :
    ChainReceiptsBounded df mKey c' := by
  classical
  obtain ⟨S, hNd, hCov, hSum⟩ := hBnd
  let p' : Pubkey → Bool := fun k => decide (∃ a', c'.accts k = some a' ∧ isLiveInsReceipt df mKey a')
  refine ⟨S.filter p', hNd.filter p', ?_, ?_⟩
  · intro k a' hA' hL'
    obtain ⟨a, hA, hL, _⟩ := hLive k a' hA' hL'
    exact List.mem_filter.mpr ⟨hCov k a hA hL, decide_eq_true ⟨a', hA', hL'⟩⟩
  · have hLe : ((S.filter p').map (chainInsReceiptShares c')).sum ≤ ((S.filter p').map (chainInsReceiptShares c)).sum :=
      list_sum_le_of_le (S.filter p') _ _ fun k hk => by
        obtain ⟨a', hA', hL'⟩ := of_decide_eq_true (List.mem_filter.mp hk).2
        obtain ⟨a, hA, _, hShLe⟩ := hLive k a' hA' hL'
        unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hA', hA]; exact hShLe
    exact Nat.le_trans hLe (Nat.le_trans (list_sum_filter_le S p' _) (Nat.le_trans hSum hMktLe))

/-- `tick` preserves `ChainReceiptsBounded`. -/
theorem receiptsBounded_tick {df : DeploymentFacts} {mKey : Pubkey} {c c' : Chain}
    (hAccts : c'.accts = c.accts) (hBnd : ChainReceiptsBounded df mKey c) :
    ChainReceiptsBounded df mKey c' :=
  receiptsBounded_of_no_new_no_increase hBnd
    (by unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hAccts]; exact Nat.le_refl _)
    (fun k a' hA' hL' => ⟨a', by rw [← hAccts]; exact hA', hL', Nat.le_refl _⟩)

/-- `externalTx` preserves `ChainReceiptsBounded`. -/
theorem receiptsBounded_externalTx {df : DeploymentFacts} {mKey : Pubkey} {c c' : Chain}
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
    (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
      c'.accts k = some a' → a'.owner = df.percProgId → ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) :
    ChainReceiptsBounded df mKey c' := by
  have hMktLe : chainMktTotalInsShares c mKey ≤ chainMktTotalInsShares c' mKey := by
    obtain ⟨mA, hMAcc, hMOwn, _⟩ := hMkt
    obtain ⟨lam', _, hM'⟩ := hProgOwned mKey mA hMAcc hMOwn
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hMAcc, hM']; exact Nat.le_refl _
  refine receiptsBounded_of_no_new_no_increase hBnd hMktLe fun k a' hA' hL' => ?_
  have hZeroBad : (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) → False := fun hNo => by
    have hZ := hNoFakeProg k a' hNo hA' hL'.1
    have h0 : byteArrayReadU32 a'.data InsOff.magic.toNat = 0 := by
      rw [show InsOff.magic.toNat = 0 from rfl]; unfold byteArrayReadU32
      rw [hZ 0 (by rw [hL'.2.1]; decide), hZ 1 (by rw [hL'.2.1]; decide),
          hZ 2 (by rw [hL'.2.1]; decide), hZ 3 (by rw [hL'.2.1]; decide)]; decide
    exact absurd (h0.symm.trans hL'.2.2.1) (by decide)
  cases hOld : c.accts k with
  | none => exact absurd (fun _ h => by rw [hOld] at h; cases h) hZeroBad
  | some a =>
    by_cases hOwn : a.owner = df.percProgId
    · obtain ⟨lam', _, hEq'⟩ := hProgOwned k a hOld hOwn; rw [hEq'] at hA'; cases hA'
      exact ⟨a, rfl, hL', Nat.le_refl _⟩
    · exact absurd (fun a0 h0 => by rw [hOld] at h0; cases h0; exact hOwn) hZeroBad

/-! ===========================================================================
    SECTION 2: REUSABLE `commitTx` SLOT COMBINATORS FOR `ChainReceiptsBounded`
    =========================================================================== -/

private abbrev NonDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false

private abbrev SlotHdrUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) : Prop :=
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
  (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private abbrev SlotUnch (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (j : Nat) (hj : j < metas.length) : Prop :=
  SlotHdrUnch c metas signers ix progId sPost j ∧
  (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x)

private theorem sIdx {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 a : AccountView} {ixS : LeanSVM.ByteSlice} {pid : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, pid) (serializeTx c metas signers ix progId))
    (hR : UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) a)
    (hnd : (serializeTx c metas signers ix progId).mem a = ABI.nonDupMarker) :
    ∃ (j : Nat) (hj : j < metas.length), a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∧ NonDup c metas signers j hj := by
  obtain ⟨j, hj, hEq, _, hFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hR
  exact ⟨j, hj, hEq, hFn hnd⟩

private theorem hdr_not_in_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : NonDup c metas signers j hj) (hndK : NonDup c metas signers k hk) {x : UInt64}
    (hxHdr : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
             inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_hdr_not_in_field_span c metas signers ix progId hB hj hk hndJ hndK hxHdr 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

private theorem data_not_in_other_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k)
    (hndJ : NonDup c metas signers j hj) (hndK : NonDup c metas signers k hk) {x : UInt64}
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (len : UInt64) (hfit : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) len x := by
  have h := slot_data_not_in_other_field_span c metas signers ix progId hB hj hk hne hndJ hndK hx 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
  rwa [u64_add_0] at h

/-- Lift `receiptsBounded_of_no_new_no_increase` to writable non-dup slots on `commitTx`. -/
theorem commitTx_receiptsBounded_of_slots
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (mKey : Pubkey)
    (hBnd : ChainReceiptsBounded df mKey c)
    (hMktLe : chainMktTotalInsShares c mKey ≤ chainMktTotalInsShares (commitTx c metas signers sPost) mKey)
    (hSlot : ∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      NonDup c metas signers j hj →
      metaIsWritable metas k = true →
      let a' := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable
      isLiveInsReceipt df mKey a' →
      ∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a ∧
        (byteArrayReadU64 a'.data InsOff.shares.toNat).toNat ≤ (byteArrayReadU64 a.data InsOff.shares.toNat).toNat) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  refine receiptsBounded_of_no_new_no_increase hBnd hMktLe fun k a' hA' hL' => ?_
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    rw [hCommit] at hA'; cases hA'
    exact hSlot k j hj hkj hnd hWrt hL'
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    rw [hRO] at hA'
    exact ⟨a', hA', hL', Nat.le_refl _⟩

/-- If slot `j` has unchanged `owner`, `dataLen`, and `data`, then `readChainAcctFromSlot` preserves `isLiveInsReceipt` and shares. -/
theorem slot_unchanged_preserves_liveIns
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Pubkey} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : NonDup c metas signers j hj)
    (hUnch : SlotUnch c metas signers ix df.percProgId sPost j hj) :
    let a' := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable
    isLiveInsReceipt df mKey a' →
    ∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a ∧
      (byteArrayReadU64 a'.data InsOff.shares.toNat).toNat ≤ (byteArrayReadU64 a.data InsOff.shares.toNat).toNat := by
  intro a' hL'
  have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
  let sPre := serializeTx c metas signers ix df.percProgId
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + 10240 < 2 ^ 64 := by rw [← hkj]; exact hI.2.1
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hPD := ChainOpSplSwaps.dataPtr_toNat (a := p) (by omega)
  have hOwnEq : a'.owner = (c.acctOrEmpty k).owner := by
    unfold a' readChainAcctFromSlot
    have hOwP : AccountView.ownerPtr p = p + 40 := rfl
    have h1 : LeanSVM.Verify.readPubkey sPost (p + 40) = LeanSVM.Verify.readPubkey sPre (p + 40) :=
      ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hP40]; omega) (by rw [hP40]; omega) fun x _ hx => hUnch.1.1 x hx
    rw [hOwP, h1, ← hOwP, hI.2.2.2.2.1, hkj]
  have hLenEq : sPost.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty k).data.size := by
    have h1 : sPost.readU64 (p + ABI.accDataLenOffset) = sPre.readU64 (p + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx =>
        hUnch.1.2 x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
    rw [h1, hI.2.2.2.2.2.2.1, hkj]
  have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); rw [hkj] at hSizeLt
  have hLenNat : (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hDataEq : a'.data = (c.acctOrEmpty k).data := by
    unfold a' readChainAcctFromSlot; dsimp only; rw [hLenNat]
    apply byteArray_ext_of_read_eq (LeanSVM.Verify.readByteArray_size sPost _ _)
    intro i hi
    have hi' : i < (c.acctOrEmpty k).data.size := by rw [LeanSVM.Verify.readByteArray_size] at hi; exact hi
    rw [byteArrayRead_readByteArray sPost (AccountView.dataPtr p) _ i hi']
    have hAddr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p) (k := i) (by rw [hPD]; omega)
    have hInD : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size
        (AccountView.dataPtr p + UInt64.ofNat i) := ⟨by change (AccountView.dataPtr p).toNat ≤ _; omega, by rw [hkj]; change _ < (AccountView.dataPtr p).toNat + _; omega⟩
    rw [hUnch.2 _ hInD]
    have hb := hI.2.2.2.2.2.2.2.2 i (by rw [hkj]; exact hi'); rw [hkj] at hb; exact hb
  cases hC : c.accts k with
  | none =>
    have hEmp : (c.acctOrEmpty k).data = ByteArray.empty := by unfold Chain.acctOrEmpty; rw [hC]
    have hSz := hL'.2.1; rw [hDataEq, hEmp] at hSz; exact absurd hSz (by decide)
  | some old =>
    have hOr : c.acctOrEmpty k = old := by unfold Chain.acctOrEmpty; rw [hC]
    rw [hOr] at hOwnEq hDataEq
    exact ⟨old, rfl, ⟨hOwnEq.symm.trans hL'.1, by rw [← hDataEq]; exact hL'.2.1,
      by rw [← hDataEq]; exact hL'.2.2.1, by rw [← hDataEq]; exact hL'.2.2.2⟩, by rw [hDataEq]; exact Nat.le_refl _⟩

/-- If slot `j` has unchanged `dataLen` and pre-size `≠ InsOff.size`, then `readChainAcctFromSlot` is NOT a live receipt. -/
theorem slot_size_ne_ins_not_live
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {k : Pubkey} {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj)
    (hLenUnch : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hSzNe : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ InsOff.size.toNat) :
    ¬ isLiveInsReceipt df mKey (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable) := by
  intro hL
  have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
  have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
    (readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx =>
      hLenUnch x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)).trans hI.2.2.2.2.2.2.1
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hPostSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data.size =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    unfold readChainAcctFromSlot; dsimp only
    rw [LeanSVM.Verify.readByteArray_size, hEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  exact hSzNe (hPostSz.symm.trans hL.2.1)

/-- If `mKey` is unchanged on `commitTx`, its `totalInsShares` is preserved. -/
theorem mktTotalInsShares_eq_of_unch {c c' : Chain} {mKey : Pubkey} {mA : ChainAcct}
    (hMAcc : c.accts mKey = some mA)
    (hUnch : ∃ mA', c'.accts mKey = some mA' ∧ mA'.owner = mA.owner ∧ mA'.data = mA.data) :
    chainMktTotalInsShares c' mKey = chainMktTotalInsShares c mKey := by
  obtain ⟨mA', hM', _, hD'⟩ := hUnch
  unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMAcc, hD']

/-- If `mKey` is at slot `jm` with header unchanged and `totalInsShares` equal in `sPost` vs `sPre`,
    then `chainMktTotalInsShares (commitTx ...) mKey = chainMktTotalInsShares c mKey`. -/
theorem commitTx_mktTotalInsShares_eq_of_slot
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c)
    {jm : Nat} (hjm : jm < metas.length) (hkj : (metas[jm]'hjm).key = mKey) (hnd : NonDup c metas signers jm hjm)
    (hHdr : SlotHdrUnch c metas signers ix df.percProgId sPost jm)
    (hShEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)) :
    chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
  by_cases hWrt : metaIsWritable metas mKey = true
  · obtain ⟨mA, hMAcc, _, hMSz0, _⟩ := hMkt
    obtain ⟨mA', hM', _, _, _, _, _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm hjm hkj hnd hWrt hHdr.1 hHdr.2
    have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hnd MktOff.totalInsShares.toNat (by rw [hOr, hMSz0]; decide)
    rw [hOr, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPre
    unfold chainMktTotalInsShares Chain.acctOrEmpty
    rw [hM', hMAcc, hU64' MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
      show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl, hShEq, hPre]
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hRO]

/-- Unified `ChainReceiptsBounded` preservation for typed DEX/MKT/PFL mutations (Ops 4, 5, 10, 11, 13, 14, 15, 16, 17). -/
theorem receiptsBounded_of_typed_mut
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (Mut : Nat → Prop)
    (hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j)
    (hDataUnch : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ Mut j →
      ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMutTy : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → Mut j →
      (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat ∨
      ((c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat ∧
        sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.totalInsShares) =
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.totalInsShares)) ∨
      (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    by_cases hHit : ∃ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey ∧ NonDup c metas signers j hj ∧ Mut j
    · obtain ⟨j0, hj0, hkj0, hnd0, hMut0⟩ := hHit
      have ⟨mA, hMAcc, _, hMSz0, _⟩ := hMkt
      have hSz : (c.acctOrEmpty (metas[j0]'hj0).key).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj0, hMAcc]; exact hMSz0
      rcases hMutTy j0 hj0 hnd0 hMut0 with h | ⟨_, hShEq⟩ | h
      · rw [h] at hSz; exact absurd hSz (by decide)
      · exact commitTx_mktTotalInsShares_eq_of_slot df c metas signers ix sPost mKey hB hMkt hj0 hkj0 hnd0 (hHdr j0 hj0 hnd0) hShEq
      · rw [h] at hSz; exact absurd hSz (by decide)
    · obtain ⟨mA, hMAcc, _⟩ := hMkt
      obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd =>
        ⟨(hHdr j hj hnd).1, (hHdr j hj hnd).2, fun x hx =>
          hDataUnch j hj hnd (fun hMut => hHit ⟨j, hj, hkj, hnd, hMut⟩) x (by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]; exact hx)⟩
      exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
  by_cases hMut : Mut j
  · rcases hMutTy j hj hnd hMut with h | ⟨h, _⟩ | h
    · exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdr j hj hnd).2 (by rw [h]; decide))
    · exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdr j hj hnd).2 (by rw [h]; decide))
    · exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdr j hj hnd).2 (by rw [h]; decide))
  · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd ⟨hHdr j hj hnd, hDataUnch j hj hnd hMut⟩ hL'

/-- `KernelRel1` preserves `ChainReceiptsBounded` (Ops 10, 13, 17). -/
theorem receiptsBounded_of_kernelRel1
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : NonDup c metas signers jd hjd) (hndM : NonDup c metas signers jm hjm) (hndP : NonDup c metas signers jp hjp)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
    (hRel : UserSecurity.KernelRel1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) :=
  receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (fun j => j = jd ∨ j = jm ∨ j = jp)
    (fun j hj hnd =>
      have hStep := fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hNot x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr (Or.inr h))) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _)))
    (fun _ _ _ hMut => by
      rcases hMut with rfl | rfl | rfl
      · exact Or.inl hDSz
      · exact Or.inr (Or.inl ⟨hMSz, hRel.mktInsPres.2.1⟩)
      · exact Or.inr (Or.inr hPSz))

/-- `KernelRel2` preserves `ChainReceiptsBounded` (Ops 11, 15). -/
theorem receiptsBounded_of_kernelRel2
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : NonDup c metas signers jd hjd) (hndM : NonDup c metas signers jm hjm)
    (hndP1 : NonDup c metas signers jp1 hjp1) (hndP2 : NonDup c metas signers jp2 hjp2)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hRel : UserSecurity.KernelRel2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) :=
  receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (fun j => j = jd ∨ j = jm ∨ j = jp1 ∨ j = jp2)
    (fun j hj hnd =>
      have hStep := fun x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp1 hnd hndP1 hx PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp2 hnd hndP2 hx PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hNot x hx => hRel.memOutside x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr (Or.inl h))) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp1 (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) hnd hndP1 hx PflOff.size (by rw [hP1Sz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp2 (fun h => hNot (Or.inr (Or.inr (Or.inr h)))) hnd hndP2 hx PflOff.size (by rw [hP2Sz]; exact Nat.le_refl _)))
    (fun _ _ _ hMut => by
      rcases hMut with rfl | rfl | rfl | rfl
      · exact Or.inl hDSz
      · exact Or.inr (Or.inl ⟨hMSz, hRel.mktInsPres.2.1⟩)
      · exact Or.inr (Or.inr hP1Sz)
      · exact Or.inr (Or.inr hP2Sz))

/-- Unified `ChainReceiptsBounded` preservation for 2-data + 2-SPL frames (Ops 6, 7, 20, 21). -/
theorem receiptsBounded_of_2data_2spl
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hBnd : ChainReceiptsBounded df mKey c)
    {j1 j2 jt1 jt2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hjt1 : jt1 < metas.length) (hjt2 : jt2 < metas.length)
    (hnd1 : NonDup c metas signers j1 hj1) (hnd2 : NonDup c metas signers j2 hj2)
    (hndT1 : NonDup c metas signers jt1 hjt1) (hndT2 : NonDup c metas signers jt2 hjt2)
    {n1 n2 : Nat}
    (hSz1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size = n1)
    (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = n2)
    (hN1NeIns : n1 ≠ InsOff.size.toNat) (hN2NeIns : n2 ≠ InsOff.size.toNat)
    (hT1OwnPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1)) = splTokenProgId)
    (hT2OwnPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2)) = splTokenProgId)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) n1 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) n2 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2) 253 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMktLe : chainMktTotalInsShares c mKey ≤ chainMktTotalInsShares (commitTx c metas signers sPost) mKey) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jt1 → j ≠ jt2 →
      SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd hnt1 hnt2 => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hb := hNB.1 x hx
      refine hGen x hb.1
        (if h : j = j1 then by subst h; rw [← hSz1]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj1 h hnd hnd1 x (by omega) (by omega)).1; rw [hSz1] at hD; exact hD)
        (if h : j = j2 then by subst h; rw [← hSz2]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj2 h hnd hnd2 x (by omega) (by omega)).1; rw [hSz2] at hD; exact hD)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt1 hnt1 hnd hndT1 x (by omega) (by omega)).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt2 hnt2 hnd hndT2 x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd hMktLe fun k j hj hkj hnd _ hL' => ?_
  by_cases hT1 : j = jt1
  · subst hT1; exact absurd (hL'.1.symm.trans hT1OwnPost) df.percProgNeSpl
  by_cases hT2 : j = jt2
  · subst hT2; exact absurd (hL'.1.symm.trans hT2OwnPost) df.percProgNeSpl
  by_cases h1 : j = j1
  · subst h1; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdr j hj hnd hT1 hT2).2 (by rw [hSz1]; exact hN1NeIns))
  by_cases h2 : j = j2
  · subst h2; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdr j hj hnd hT1 hT2).2 (by rw [hSz2]; exact hN2NeIns))
  refine slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd ⟨hHdr j hj hnd hT1 hT2, fun x hx => ?_⟩ hL'
  have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
  exact hGen x hb.1
    (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj1 h1 hnd hnd1 x (by omega) (by omega)).1; rw [hSz1] at hD; exact hD)
    (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj2 h2 hnd hnd2 x (by omega) (by omega)).1; rw [hSz2] at hD; exact hD)
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt1 hT1 hnd hndT1 x (by omega) (by omega)).2.2.1
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt2 hT2 hnd hndT2 x (by omega) (by omega)).2.2.1

private theorem genFrame_2data_2spl_unch {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {j1 j2 jt1 jt2 : Nat}
    (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hjt1 : jt1 < metas.length) (hjt2 : jt2 < metas.length)
    (hnd1 : NonDup c metas signers j1 hj1) (hnd2 : NonDup c metas signers j2 hj2)
    (hndT1 : NonDup c metas signers jt1 hjt1) (hndT2 : NonDup c metas signers jt2 hjt2)
    {n1 n2 : Nat} (hSz1 : (c.acctOrEmpty (metas[j1]'hj1).key).data.size = n1) (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = n2)
    (hGen : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1)) n1 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) n2 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt1) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jt2) 253 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdrUnch c metas signers ix df.percProgId sPost j) ∧
    (∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ j1 → j ≠ j2 → j ≠ jt1 → j ≠ jt2 → SlotUnch c metas signers ix df.percProgId sPost j hj) := by
  have hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jt1 → j ≠ jt2 → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd hnt1 hnt2 => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hb := hNB.1 x hx
      refine hGen x hb.1
        (if h : j = j1 then by subst h; rw [← hSz1]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj1 h hnd hnd1 x (by omega) (by omega)).1; rw [hSz1] at hD; exact hD)
        (if h : j = j2 then by subst h; rw [← hSz2]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj2 h hnd hnd2 x (by omega) (by omega)).1; rw [hSz2] at hD; exact hD)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt1 hnt1 hnd hndT1 x (by omega) (by omega)).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt2 hnt2 hnd hndT2 x (by omega) (by omega)).2.2.1
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  refine ⟨hHdr, fun j hj hnd h1 h2 hT1 hT2 => ⟨hHdr j hj hnd hT1 hT2, fun x hx => ?_⟩⟩
  have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
  exact hGen x hb.1
    (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj1 h1 hnd hnd1 x (by omega) (by omega)).1; rw [hSz1] at hD; exact hD)
    (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hj2 h2 hnd hnd2 x (by omega) (by omega)).1; rw [hSz2] at hD; exact hD)
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt1 hT1 hnd hndT1 x (by omega) (by omega)).2.2.1
    (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjt2 hT2 hnd hndT2 x (by omega) (by omega)).2.2.1

private theorem slot_magic_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj)
    {a : ChainAcct} (hOr : c.acctOrEmpty (metas[j]'hj).key = a) (h4 : 4 ≤ a.data.size) :
    (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayReadU32 a.data 0 := by
  have h := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 0 (by rw [hOr]; exact h4)
  rwa [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h

/-! ===========================================================================
    SECTION 3: OP 8 (`DepositInsurance`) EXACT RECEIPT-SHARE ACCOUNTING
    =========================================================================== -/

private theorem pubkeyCopy_ok_readPubkey {dst src : Ptr} {s s' : SvmState}
    (hDst : dst.toNat + 32 < 2 ^ 64) (hSrc : src.toNat + 32 < 2 ^ 64)
    (hDisj : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (h : pubkeyCopy dst src s = .ok () s') :
    LeanSVM.Verify.readPubkey s' dst = LeanSVM.Verify.readPubkey s src := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s0, l0, k0⟩ := bind_ok_elim h; unfold rawLoadU64 at l0; injection l0 with hw0 hs0; subst w0; subst s0
  obtain ⟨_, s1, w1s, k1⟩ := bind_ok_elim k0; unfold rawStoreU64 at w1s; injection w1s with _ hs1; subst s1
  obtain ⟨w1, s1b, l1, k1b⟩ := bind_ok_elim k1; unfold rawLoadU64 at l1; injection l1 with hw1 hs1b; subst w1; subst s1b
  obtain ⟨_, s2, w2s, k2⟩ := bind_ok_elim k1b; unfold rawStoreU64 at w2s; injection w2s with _ hs2; subst s2
  obtain ⟨w2, s2b, l2, k2b⟩ := bind_ok_elim k2; unfold rawLoadU64 at l2; injection l2 with hw2 hs2b; subst w2; subst s2b
  obtain ⟨_, s3, w3s, k3⟩ := bind_ok_elim k2b; unfold rawStoreU64 at w3s; injection w3s with _ hs3; subst s3
  obtain ⟨w3, s3b, l3, k3b⟩ := bind_ok_elim k3; unfold rawLoadU64 at l3; injection l3 with hw3 hs3b; subst w3; subst s3b
  unfold rawStoreU64 at k3b; injection k3b with _ hs'; subst s'
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
  have hd8 := u64_add_toNat_noWrap (a := dst) (b := 8) (by omega)
  have hd16 := u64_add_toNat_noWrap (a := dst) (b := 16) (by omega)
  have hd24 := u64_add_toNat_noWrap (a := dst) (b := 24) (by omega)
  have hs8 := u64_add_toNat_noWrap (a := src) (b := 8) (by omega)
  have hs16 := u64_add_toNat_noWrap (a := src) (b := 16) (by omega)
  have hs24 := u64_add_toNat_noWrap (a := src) (b := 24) (by omega)
  have hROut : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 < 2 ^ 64 → q.toNat + 8 < 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 q v).readU64 p = st.readU64 p :=
    fun st p q v hp hq hd => readU64_eq_of_memEqRange (Nat.le_of_lt hp) fun x hx =>
      UserSecurity.mem_writeU64_outside_pure st q x v hq (by unfold inSpan at hx; rcases hd with h | h <;> omega)
  have eSrc1 : (s.writeU64 dst (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) :=
    hROut s (src + 8) dst _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega)
  let s1 := s.writeU64 dst (s.readU64 src)
  let s2 := s1.writeU64 (dst + 8) (s1.readU64 (src + 8))
  let s3 := s2.writeU64 (dst + 16) (s2.readU64 (src + 16))
  have eSrc2 : s2.readU64 (src + 16) = s.readU64 (src + 16) := by
    dsimp only [s2, s1]
    rw [hROut _ (src + 16) (dst + 8) _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega),
        hROut _ (src + 16) dst _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega)]
  have eSrc3 : s3.readU64 (src + 24) = s.readU64 (src + 24) := by
    dsimp only [s3, s2, s1]
    rw [hROut _ (src + 24) (dst + 16) _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega),
        hROut _ (src + 24) (dst + 8) _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega),
        hROut _ (src + 24) dst _ (by omega) (by omega) (by rcases hDisj with h | h <;> omega)]
  change LeanSVM.Verify.readPubkey (s3.writeU64 (dst + 24) (s3.readU64 (src + 24))) dst = LeanSVM.Verify.readPubkey s src
  unfold LeanSVM.Verify.readPubkey
  rw [hROut _ dst (dst + 24) _ (by omega) (by omega) (by omega),
      hROut _ (dst + 8) (dst + 24) _ (by omega) (by omega) (by omega),
      hROut _ (dst + 16) (dst + 24) _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same, eSrc3]
  dsimp only [s3]
  rw [hROut _ dst (dst + 16) _ (by omega) (by omega) (by omega),
      hROut _ (dst + 8) (dst + 16) _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same, eSrc2]
  dsimp only [s2]
  rw [hROut _ dst (dst + 8) _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same, eSrc1]
  dsimp only [s1]
  rw [SvmState.readU64_writeU64_same]

private theorem wf_disj_slots {s : SvmState} {input : Ptr} {n : UInt64} {acc0 a b : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b) :
    a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 ≤ b.toNat ∨
    b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat :=
  ((hWf n acc0 ix progId hP0).2 a b ha hb nda ndb hne).2

private theorem peel_donate_flag' {ix : LeanSVM.ByteSlice} {s s' : SvmState} (jp : UInt8 → SolanaM Unit)
    (hIf : (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s') :
    ∃ donate : UInt8, jp donate s = .ok () s' := by
  by_cases h10 : ix.len >= 10 <;> simp only [h10, ↓reduceIte] at hIf
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hd; subst sd; exact ⟨d, kd⟩
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; cases hd; exact ⟨0, kd⟩

private theorem peel_fronted_flag' {b : Bool} {p : Ptr} {s s' : SvmState} (jp : UInt64 → SolanaM Unit)
    (hIf : (if b then (do let f ← pure 0; jp f) else (do let f ← loadU64 p MktOff.insFronted; jp f)) s = .ok () s') :
    ∃ f : UInt64, jp f s = .ok () s' := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hIf
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hf; subst sf; exact ⟨f, kf⟩
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; cases hf; exact ⟨0, kf⟩

private theorem readU64_eq_zero_of_bytes_zero (s : SvmState) (p : UInt64) (hNW : p.toNat + 8 < 2 ^ 64)
    (hZ : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = 0) : s.readU64 p = 0 := by
  have hOf : ∀ (k : Nat) (hk : k < 8), p + UInt64.ofNat k = p + UInt64.ofNat k := fun _ _ => rfl
  have e : ∀ (a b : Nat), a + b < 8 → p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := fun a b hab => by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]; omega
  unfold SvmState.readU64 SvmState.readU32
  have hb0 : s.mem p = 0 := by simpa [show (0 : UInt64) = UInt64.ofNat 0 from rfl, u64_add_0] using hZ 0 (by decide)
  have hb1 : s.mem (p + 1) = 0 := hZ 1 (by decide)
  have hb2 : s.mem (p + 2) = 0 := hZ 2 (by decide)
  have hb3 : s.mem (p + 3) = 0 := hZ 3 (by decide)
  have hb4 : s.mem (p + 4) = 0 := hZ 4 (by decide)
  have hb5 : s.mem (p + 4 + 1) = 0 := by rw [show p + 4 + 1 = p + UInt64.ofNat (4 + 1) from e 4 1 (by decide)]; exact hZ 5 (by decide)
  have hb6 : s.mem (p + 4 + 2) = 0 := by rw [show p + 4 + 2 = p + UInt64.ofNat (4 + 2) from e 4 2 (by decide)]; exact hZ 6 (by decide)
  have hb7 : s.mem (p + 4 + 3) = 0 := by rw [show p + 4 + 3 = p + UInt64.ofNat (4 + 3) from e 4 3 (by decide)]; exact hZ 7 (by decide)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; decide

private theorem peel_op8_rec_shares
    {n : UInt64} {dex mkt receipt lp : AccountView} {mid : UInt64} {rMag : UInt32} {s s' : SvmState} {input : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (hP0 : Input.parseIxOnly input s = .ok (n, dex, ix, progId) s)
    (hRMkt : UserSecurity.AccInTx n dex s mkt) (hRRec : UserSecurity.AccInTx n dex s receipt)
    (ndMkt : s.mem mkt = ABI.nonDupMarker) (ndRec : s.mem receipt = ABI.nonDupMarker)
    (hMNeR : mkt ≠ receipt) (hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hrMagV : rMag = s.readU32 (AccountView.dataPtr receipt + InsOff.magic))
    (jp : Unit → SolanaM Unit)
    (hIf : (if rMag == 0 then
        (do Program.zeroWordsLoop (AccountView.dataPtr receipt) 0 (InsOff.size >>> 3)
            storeU32 (AccountView.dataPtr receipt) InsOff.magic MAGIC_INSURANCE
            storeU64 (AccountView.dataPtr receipt) InsOff.marketId mid
            pubkeyCopy (AccountView.dataPtr receipt + InsOff.owner) (AccountView.keyPtr lp)
            let r ← pubkeyCopy (AccountView.dataPtr receipt + InsOff.market) (AccountView.keyPtr mkt)
            jp r)
      else
        (do let m2 ← loadU32 (AccountView.dataPtr receipt) InsOff.magic
            SolanaM.require (m2 == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq (AccountView.keyPtr lp) (AccountView.dataPtr receipt + InsOff.owner) PErr.ownerMismatch
            Program.requireKeyEq (AccountView.keyPtr mkt) (AccountView.dataPtr receipt + InsOff.market) PErr.marketMismatch
            let mid2 ← loadU64 (AccountView.dataPtr receipt) InsOff.marketId
            let r ← SolanaM.require (mid2 == mid) PErr.marketMismatch
            jp r)) s = .ok () s') :
    ∃ sR : SvmState,
      sR.cpiHandler = defaultCpiHandler ∧ sR.stackSp = s.stackSp ∧
      (∀ x, ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → sR.mem x = s.mem x) ∧
      sR.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
      LeanSVM.Verify.readPubkey sR (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      ((s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = 0 ∧ sR.readU64 (AccountView.dataPtr receipt + InsOff.shares) = 0) ∨
       (s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
        LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
        sR.readU64 (AccountView.dataPtr receipt + InsOff.shares) = s.readU64 (AccountView.dataPtr receipt + InsOff.shares))) ∧
      jp () sR = .ok () s' := by
  have ⟨_, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
  have ⟨_, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have hRD := ChainOpSplSwaps.dataPtr_toNat (a := receipt) (by omega)
  have hRSz : InsOff.size.toNat = 88 := rfl
  have hRNW : (AccountView.dataPtr receipt).toNat + 88 < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
  have hOutU64 : ∀ (st : SvmState) (b off v x : UInt64), b.toNat + off.toNat + 8 < 2 ^ 64 →
      ¬ inSpanNat (b + off) 8 x → (st.writeU64 (b + off) v).mem x = st.mem x := fun st b off v x hNW hNot =>
    UserSecurity.mem_writeU64_outside_pure st (b + off) x v (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by intro ⟨h1, h2⟩; exact hNot ⟨h1, h2⟩)
  by_cases hM0 : (rMag == 0) = true
  · simp only [hM0, ↓reduceIte] at hIf
    have hPreMag0 : s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = 0 := by rw [← hrMagV]; exact beq_iff_eq.mp hM0
    obtain ⟨_, b1, hb1, hIf⟩ := bind_ok_elim hIf; obtain ⟨_, b2, hb2, hIf⟩ := bind_ok_elim hIf
    obtain ⟨_, b3, hb3, hIf⟩ := bind_ok_elim hIf; obtain ⟨_, b4, hb4, hIf⟩ := bind_ok_elim hIf
    obtain ⟨_, b5, hb5, kJp⟩ := bind_ok_elim hIf
    have ⟨hSp1, _, hCpi1, hOut1, hZero1⟩ := UserSecurity.zeroWordsLoop_ok_pure (by have : (0 : UInt64).toNat = 0 := rfl; have : (InsOff.size >>> 3).toNat = 11 := rfl; omega) hb1
    have hb2e := UserSecurity.storeU32_ok_pure hb2; subst b2
    have hb3e := UserSecurity.storeU64_ok_pure hb3; subst b3
    have hR8 : (AccountView.dataPtr receipt + InsOff.marketId).toNat = (AccountView.dataPtr receipt).toNat + 8 := u64_add_toNat_noWrap (by have : InsOff.marketId.toNat = 8 := rfl; omega)
    have hR16 : (AccountView.dataPtr receipt + InsOff.owner).toNat = (AccountView.dataPtr receipt).toNat + 16 := u64_add_toNat_noWrap (by have : InsOff.owner.toNat = 16 := rfl; omega)
    have hR48 : (AccountView.dataPtr receipt + InsOff.market).toNat = (AccountView.dataPtr receipt).toNat + 48 := u64_add_toNat_noWrap (by have : InsOff.market.toNat = 48 := rfl; omega)
    have hR80 : (AccountView.dataPtr receipt + InsOff.shares).toNat = (AccountView.dataPtr receipt).toNat + 80 := u64_add_toNat_noWrap (by have : InsOff.shares.toNat = 80 := rfl; omega)
    have ⟨hSp4, _, hCpi4, hOut4⟩ := UserSecurity.pubkeyCopy_frame_ok_pure (by rw [hR16]; omega) hb4
    have ⟨hSp5, _, hCpi5, hOut5⟩ := UserSecurity.pubkeyCopy_frame_ok_pure (by rw [hR48]; omega) hb5
    have hMK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
    have hDisjRMK : (AccountView.dataPtr receipt + InsOff.market).toNat + 32 ≤ (AccountView.keyPtr mkt).toNat ∨
        (AccountView.keyPtr mkt).toNat + 32 ≤ (AccountView.dataPtr receipt + InsOff.market).toNat := by
      rw [hR48, hRD, hMK]
      rcases wf_disj_slots hWf hP0 hRRec hRMkt ndRec ndMkt hMNeR.symm with d | d
      · rw [hRecLen] at d; omega
      · omega
    have hOutB5 : ∀ x, ¬ inSpanNat (AccountView.dataPtr receipt) 88 x → b5.mem x = s.mem x := fun x hNot => by
      have hNot48 : ¬ ((AccountView.dataPtr receipt + InsOff.market).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr receipt + InsOff.market).toNat + 32) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
      have hNot16 : ¬ ((AccountView.dataPtr receipt + InsOff.owner).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr receipt + InsOff.owner).toNat + 32) := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
      have hNot8 : ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.marketId) 8 x := fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩
      have hNot0 : ¬ ((AccountView.dataPtr receipt + InsOff.magic).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr receipt + InsOff.magic).toNat + 4) := fun ⟨h1, h2⟩ => by rw [show InsOff.magic = 0 from rfl, u64_add_0] at h1 h2; exact hNot ⟨by omega, by omega⟩
      rw [(hOut5 x hNot48).symm, (hOut4 x hNot16).symm, hOutU64 _ _ _ _ x (by have : InsOff.marketId.toNat = 8 := rfl; omega) hNot8,
          mem_writeU32_outside _ _ x _ (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) (by rw [show InsOff.magic = 0 from rfl, u64_add_0] at hNot0 ⊢; exact hNot0)]
      exact hOut1 x (fun ⟨h1, h2⟩ => hNot (by have : (0 : UInt64).toNat = 0 := rfl; have : (InsOff.size >>> 3).toNat = 11 := rfl; exact ⟨by omega, by omega⟩))
    have h32c : (32 : UInt64).toNat = 32 := rfl
    have hMag5 : b5.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE := by
      have hEq : b5.readU32 (AccountView.dataPtr receipt + InsOff.magic) = (b1.writeU32 (AccountView.dataPtr receipt + InsOff.magic) MAGIC_INSURANCE).readU32 (AccountView.dataPtr receipt + InsOff.magic) :=
        ChainOpSplSwaps.readU32_eq_of_mem_agree (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) fun x _ hx => by
          unfold inSpanNat at hx; rw [show InsOff.magic = 0 from rfl, u64_add_0] at hx
          rw [(hOut5 x (by intro ⟨h1, h2⟩; omega)).symm, (hOut4 x (by intro ⟨h1, h2⟩; omega)).symm, hOutU64 _ _ _ _ x (by have : InsOff.marketId.toNat = 8 := rfl; omega) (by unfold inSpanNat; rw [hR8]; omega)]
      rw [hEq, readU32_writeU32_same]
    have hMkt5 : LeanSVM.Verify.readPubkey b5 (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
      rw [pubkeyCopy_ok_readPubkey (by rw [hR48]; omega) (by rw [hMK]; omega) hDisjRMK hb5]
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hMK]; omega) (by rw [hMK]; omega) fun x _ hx => by
        have hNotR : ¬ inSpanNat (AccountView.dataPtr receipt) 88 x := fun hin => by
          unfold inSpanNat at hx hin; rw [hMK] at hx; rw [hRD] at hin
          rcases wf_disj_slots hWf hP0 hRMkt hRRec ndMkt ndRec hMNeR with d | d
          · omega
          · rw [hRecLen] at d; omega
        rw [(hOut4 x (fun ⟨h1, h2⟩ => hNotR ⟨by omega, by omega⟩)).symm, hOutU64 _ _ _ _ x (by have : InsOff.marketId.toNat = 8 := rfl; omega) (fun ⟨h1, h2⟩ => hNotR ⟨by omega, by omega⟩),
            mem_writeU32_outside _ _ x _ (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) (fun ⟨h1, h2⟩ => by rw [show InsOff.magic = 0 from rfl, u64_add_0] at h1 h2; have : (4 : UInt64).toNat = 4 := rfl; exact hNotR ⟨by omega, by omega⟩)]
        exact hOut1 x (fun ⟨h1, h2⟩ => hNotR (by have : (0 : UInt64).toNat = 0 := rfl; have : (InsOff.size >>> 3).toNat = 11 := rfl; exact ⟨by omega, by omega⟩))
    have hSh5 : b5.readU64 (AccountView.dataPtr receipt + InsOff.shares) = 0 := by
      refine readU64_eq_zero_of_bytes_zero b5 (AccountView.dataPtr receipt + InsOff.shares) (by rw [hR80]; omega) fun i hi => ?_
      have hAi : (AccountView.dataPtr receipt + InsOff.shares + UInt64.ofNat i).toNat = (AccountView.dataPtr receipt).toNat + 80 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hR80]; omega), hR80]
      have hM0Eq : (AccountView.dataPtr receipt + InsOff.magic).toNat = (AccountView.dataPtr receipt).toNat := by
        rw [show InsOff.magic = 0 from rfl, u64_add_0]
      rw [(hOut5 _ (by intro ⟨h1, h2⟩; omega)).symm, (hOut4 _ (by intro ⟨h1, h2⟩; omega)).symm,
          hOutU64 _ _ _ _ _ (by have : InsOff.marketId.toNat = 8 := rfl; omega) (by unfold inSpanNat; rw [hR8, hAi]; omega),
          mem_writeU32_outside _ _ _ _ (by rw [hM0Eq]; omega) (by intro ⟨h1, h2⟩; rw [hM0Eq, hAi] at h1 h2; have : (4 : UInt64).toNat = 4 := rfl; omega)]
      exact hZero1 _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) (by have : (0 : UInt64).toNat = 0 := rfl; have : (InsOff.size >>> 3).toNat = 11 := rfl; omega)
    exact ⟨b5, hCpi5.trans (hCpi4.trans (hCpi1.trans hCpi)), hSp5.trans (hSp4.trans hSp1), hOutB5, hMag5, hMkt5, Or.inl ⟨hPreMag0, hSh5⟩, kJp⟩
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hIf
    obtain ⟨m2, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨hm2V, _⟩ := UserSecurity.loadU32_ok_pure h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨hm2B, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := requireKeyEq_ok h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, hRMktPre⟩ := requireKeyEq_ok h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    have hMagPre : s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE := by rw [← hm2V]; exact beq_iff_eq.mp hm2B
    exact ⟨s, hCpi, rfl, fun _ _ => rfl, hMagPre, hRMktPre.symm, Or.inr ⟨hMagPre, hRMktPre.symm, rfl⟩, kJp⟩

private theorem peel_op8_mint_shares {totSh amt ins : UInt64} {sR s' : SvmState}
    (hCpiR : sR.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ sR.stackSp.toNat) (hSpHi : sR.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (jp : UInt64 → SolanaM Unit)
    (hIf : (if totSh == 0 then (do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; let m ← pure amt; jp m)
            else (do SolanaM.require (ins > 0) PErr.nonzeroState; let m ← Math.mulDiv64 amt totSh ins; jp m)) sR = .ok () s') :
    ∃ (minted : UInt64) (sM : SvmState),
      sM.cpiHandler = defaultCpiHandler ∧ 1024 ≤ sM.stackSp.toNat ∧ sM.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sR.mem x) ∧ jp minted sM = .ok () s' := by
  by_cases hT0 : (totSh == 0) = true <;> simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hIf
  · obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨m, a, h, kJp⟩ := bind_ok_elim hIf; cases h
    exact ⟨amt, sR, hCpiR, by omega, hSpHi, fun _ _ => rfl, kJp⟩
  · obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨m, sM, hm, kJp⟩ := bind_ok_elim hIf
    have qm := (cfs_mulDiv64 (R := fun _ => False) amt totSh ins).2 sR m sM (by omega) hSpHi hm
    exact ⟨m, sM, qm.1.trans hCpiR, by have := qm.2.2.2.1; omega, Nat.le_trans qm.2.2.1 hSpHi, fun x hx => qm.2.2.2.2 x hx id, kJp⟩

private theorem peel_op8_dead_shares {cond : Bool} {mData nav : UInt64} {s3 s' : SvmState}
    (hNW : mData.toNat + MktOff.totalInsShares.toNat + 8 < 2 ^ 64) (jp : Unit → SolanaM Unit)
    (hIf : (if cond = true then (do let r ← Program.addU64At mData MktOff.totalInsShares nav; jp r) else jp ()) s3 = .ok () s') :
    ∃ s4 : SvmState,
      s4.stackSp = s3.stackSp ∧
      (∀ x, ¬ inSpanNat (mData + MktOff.totalInsShares) 8 x → s4.mem x = s3.mem x) ∧
      (s3.readU64 (mData + MktOff.totalInsShares)).toNat ≤ (s4.readU64 (mData + MktOff.totalInsShares)).toNat ∧
      jp () s4 = .ok () s' := by
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte] at hIf
  · exact ⟨s3, rfl, fun _ _ => rfl, Nat.le_refl _, hIf⟩
  · obtain ⟨_, s4, ha4, kJp⟩ := bind_ok_elim hIf; have ⟨hNW4, hs4⟩ := UserSecurity.addU64At_ok_pure ha4; subst s4
    refine ⟨s3.writeU64 (mData + MktOff.totalInsShares) (s3.readU64 (mData + MktOff.totalInsShares) + nav), rfl,
      fun x hNot => UserSecurity.mem_writeU64_outside_pure s3 (mData + MktOff.totalInsShares) x _
        (by rw [u64_add_toNat_noWrap (by omega)]; omega) (fun ⟨a, b⟩ => hNot ⟨a, b⟩), ?_, kJp⟩
    rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNW4]; exact Nat.le_add_right _ _

/-- Direct `defaultCpiHandler` share-accounting spec for Op 8 (`handleDepositInsurance`) —
    works uniformly for BOTH real DEX and foreign DEX with zero CPI-law assumptions. -/
private theorem op8_shares_spec
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hProgNeSpl : ∀ n acc0 ix progId, Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      LeanSVM.Verify.readPubkey s progId ≠ splTokenProgId)
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp lpTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧
      UserSecurity.AccInTx n dex s lp ∧ UserSecurity.AccInTx n dex s lpTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem lp = ABI.nonDupMarker ∧
      s.mem lpTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr lpTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      ((-- Donate branch: `totalInsShares` unchanged, no receipt touched
        s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) = s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
          ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x)) ∨
       (-- LP deposit branch: `mkt.totalInsShares` increases by `≥ minted`, `receipt` initialized or topped up by `minted`
        s.mem receipt = ABI.nonDupMarker ∧ s.mem (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr receipt) = LeanSVM.Verify.readPubkey s progId ∧
        s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        ∃ minted : UInt64,
          (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat + minted.toNat ≤
            (s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat ∧
          s'.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
          LeanSVM.Verify.readPubkey s' (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
          ((s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = 0 ∧
            (s'.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat = minted.toNat) ∨
           (s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
            LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
            (s'.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat =
              (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat + minted.toNat)) ∧
          (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
            ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
            ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
            ¬ inSpanNat lpTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x))) := by
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨n, hP0, _, hRDex, hRMkt, hRRec, hRLp, hRLT, hRMint, hRVp, hRTok⟩ := UserSecurity.parse8_reach h0
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndDex, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndMkt, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndLp, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndLT, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndMint, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndVp, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndTok, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hMWrt, _⟩ := requireWritable_mem_ne_zero h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hMktOwnU, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyEq_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokKey⟩ := checkDexVaultAndMint_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyNe_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨amt, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨donate, k⟩ := peel_donate_flag' _ k
  obtain ⟨dec, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  have hMktOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr mkt) = LeanSVM.Verify.readPubkey s progId := readPubkey_eq_of_user hMktOwnU
  have hPidNeSpl := hProgNeSpl n dex ix progId hP0
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp
  have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := ChainOpSplSwaps.dataPtr_toNat (a := dex) (by omega)
  have hMD := ChainOpSplSwaps.dataPtr_toNat (a := mkt) (by omega)
  have hDNeM : dex ≠ mkt := fun h => by subst h; rw [hDexLen] at hMktLen; exact absurd hMktLen (by decide)
  have hOutU64 : ∀ (st : SvmState) (b off v x : UInt64), b.toNat + off.toNat + 8 < 2 ^ 64 →
      ¬ inSpanNat (b + off) 8 x → (st.writeU64 (b + off) v).mem x = st.mem x := fun st b off v x hNW hNot =>
    UserSecurity.mem_writeU64_outside_pure st (b + off) x v (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by intro ⟨h1, h2⟩; exact hNot ⟨h1, h2⟩)
  have hNotSpanOfNe : ∀ {a b : AccountView}, UserSecurity.AccInTx n dex s a → UserSecurity.AccInTx n dex s b →
      s.mem a = ABI.nonDupMarker → s.mem b = ABI.nonDupMarker → a ≠ b →
      ∀ (x : UInt64), a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 →
      ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240) :=
    fun ha hb nda ndb hne x hx1 hx2 ⟨hb1, hb2⟩ => by
      rcases wf_disj_slots hWf hP0 ha hb nda ndb hne with d | d <;> omega
  have hDataDisjOff : ∀ {a b : AccountView} {sa sb : UInt64}, UserSecurity.AccInTx n dex s a → UserSecurity.AccInTx n dex s b →
      s.mem a = ABI.nonDupMarker → s.mem b = ABI.nonDupMarker → a ≠ b →
      s.readU64 (a + ABI.accDataLenOffset) = sa → s.readU64 (b + ABI.accDataLenOffset) = sb →
      ∀ (oa la ob lb : UInt64), oa.toNat + la.toNat ≤ sa.toNat → ob.toNat + lb.toNat ≤ sb.toNat →
      ∀ x, inSpanNat (AccountView.dataPtr a + oa) la.toNat x → ¬ inSpanNat (AccountView.dataPtr b + ob) lb.toNat x :=
    fun {a b sa sb} ha hb nda ndb hne hsa hsb oa la ob lb hfa hfb x hxa hxb => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb
      have hAD := ChainOpSplSwaps.dataPtr_toNat (a := a) (by omega); have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega)
      rw [hsa] at hAHi; rw [hsb] at hBHi
      have hAO := u64_add_toNat_noWrap (a := AccountView.dataPtr a) (b := oa) (by rw [hAD]; omega)
      have hBO := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := ob) (by rw [hBD]; omega)
      unfold inSpanNat at hxa hxb; rw [hAO, hAD] at hxa; rw [hBO, hBD] at hxb
      rcases wf_disj_slots hWf hP0 ha hb nda ndb hne with d | d
      · rw [hsa] at d; omega
      · rw [hsb] at d; omega
  by_cases hDon : (donate != 0) = true
  · simp only [hDon, ↓reduceIte] at k
    obtain ⟨_, sX, hX, k1⟩ := bind_ok_elim k
    obtain ⟨_, s1, ha1, k2⟩ := bind_ok_elim k1; have ⟨_, hs1⟩ := UserSecurity.addU64At_ok_pure ha1
    obtain ⟨_, s2, ha2, k3⟩ := bind_ok_elim k2; have ⟨_, hs2⟩ := UserSecurity.addU64At_ok_pure ha2
    have ⟨_, hs3⟩ := UserSecurity.addU64At_ok_pure k3
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg lpTok mint vaultPda lp amt dec s sX hCpi (by omega) hSpHi
      hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKey hX
    have ⟨hLTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg lpTok mint vaultPda lp amt dec s sX hCpi (by omega) hSpHi
      hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKey
      (fun hne => (wf_disj_slots hWf hP0 hRLT hRVp ndLT ndVp hne).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hX
    have hMNeLT : mkt ≠ lpTok := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hGen.2.2.2.1))
    have hMNeVp : mkt ≠ vaultPda := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hGen.2.2.2.2.1))
    have hDSz : DexOff.size.toNat = 208 := rfl; have hMSz : MktOff.size.toNat = 416 := rfl
    have hD160 : (AccountView.dataPtr dex).toNat + DexOff.vaultBalance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.vaultBalance.toNat = 160 := rfl; omega
    have hD176 : (AccountView.dataPtr dex).toNat + DexOff.totalInsurance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.totalInsurance.toNat = 176 := rfl; omega
    have hM224 : (AccountView.dataPtr mkt).toNat + MktOff.insurance.toNat + 8 < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.insurance.toNat = 224 := rfl; omega
    have hM248 : (AccountView.dataPtr mkt + MktOff.totalInsShares).toNat = mkt.toNat + 88 + 248 := by rw [u64_add_toNat_noWrap (by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.totalInsShares.toNat = 248 := rfl; omega), hMD]; rfl
    have hSufOut : ∀ x, ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.insurance) 8 x → s'.mem x = sX.mem x :=
      fun x h1 h2 h3 => by rw [hs3, hOutU64 _ _ _ _ x hM224 h3, hs2, hOutU64 _ _ _ _ x hD176 h2, hs1, hOutU64 _ _ _ _ x hD160 h1]
    have hHdrNotSuf : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x, inSpanNat a 88 x →
          ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∧
          ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x ∧
          ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.insurance) 8 x := fun a ha nda x hx => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; unfold inSpanNat at hx
      have hOne : ∀ {b : AccountView} {sb off : UInt64}, UserSecurity.AccInTx n dex s b → s.mem b = ABI.nonDupMarker →
          s.readU64 (b + ABI.accDataLenOffset) = sb → off.toNat + 8 ≤ sb.toNat → ¬ inSpanNat (AccountView.dataPtr b + off) 8 x :=
        fun {b sb off} hb ndb hsb hfit hin => by
          have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb; rw [hsb] at hBHi
          have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega)
          have hBO := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by rw [hBD]; omega)
          unfold inSpanNat at hin; rw [hBO, hBD] at hin
          by_cases heq : a = b
          · subst heq; omega
          · rcases wf_disj_slots hWf hP0 ha hb nda ndb heq with d | d
            · omega
            · rw [hsb] at d; omega
      exact ⟨hOne hRDex ndDex hDexLen (by decide), hOne hRDex ndDex hDexLen (by decide), hOne hRMkt ndMkt hMktLen (by decide)⟩
    have hPostOwn : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) =
        LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hO40 := ChainOpSplSwaps.ownerPtr_toNat (a := a) (by omega)
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hO40]; omega) (by rw [hO40]; omega) fun x _ hx => by
        have hIn88 : inSpanNat a 88 x := by unfold inSpanNat at hx ⊢; rw [hO40] at hx; omega
        have ⟨h1, h2, h3⟩ := hHdrNotSuf a ha nda x hIn88; exact hSufOut x h1 h2 h3
    refine ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp,
      ndDex, ndMkt, ndLp, ndLT, ndVp, hMWrt, hDexLen, hMktLen, hGen.2.2.2.1, hGen.2.2.2.2.1,
      (hPostOwn lpTok hRLT ndLT).trans hLTOwnX, (hPostOwn vaultPda hRVp ndVp).trans hVpOwnX, Or.inl ⟨?_, ?_⟩⟩
    · refine readU64_eq_of_memEqRange (by rw [hM248]; rw [hMktLen] at hMktHi; omega) fun x hx => ?_
      have hIn248 : inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x := by unfold inSpan at hx; exact hx
      have hM224Eq : (AccountView.dataPtr mkt + MktOff.insurance).toNat = mkt.toNat + 88 + 224 := by
        rw [u64_add_toNat_noWrap (by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.insurance.toNat = 224 := rfl; omega), hMD]; rfl
      rw [hSufOut x (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.vaultBalance 8 (by decide) (by decide) x hIn248)
        (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.totalInsurance 8 (by decide) (by decide) x hIn248)
        (fun hin => by unfold inSpanNat at hIn248 hin; rw [hM248] at hIn248; rw [hM224Eq] at hin; omega)]
      refine hGen.2.2.2.2.2.2.2.1 x (by unfold inSpan at hx; rw [hM248] at hx; omega) ?_ ?_
      · intro hLT; unfold inSpan at hx; rw [hM248] at hx; unfold inSpanNat at hLT; have : (8 : UInt64).toNat = 8 := rfl
        exact hNotSpanOfNe hRMkt hRLT ndMkt ndLT hMNeLT x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩
      · intro hVp; unfold inSpan at hx; rw [hM248] at hx; unfold inSpanNat at hVp; have : (8 : UInt64).toNat = 8 := rfl
        exact hNotSpanOfNe hRMkt hRVp ndMkt ndVp hMNeVp x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩
    · intro x hxLo hND hNM hNLT hNVp
      have hFit : ∀ {b : AccountView} {sb off : UInt64}, (AccountView.dataPtr b).toNat + sb.toNat < 2 ^ 64 →
          off.toNat + 8 ≤ sb.toNat → ¬ inSpanNat (AccountView.dataPtr b) sb.toNat x → ¬ inSpanNat (AccountView.dataPtr b + off) 8 x :=
        fun {b sb off} hNW hf hNot hin => hNot (by have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by omega); unfold inSpanNat at hin ⊢; rw [hbo] at hin; omega)
      rw [hSufOut x (hFit (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)
        (hFit (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)
        (hFit (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)]
      exact hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNVp
  · simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k
    obtain ⟨totSh, a, h, k⟩ := bind_ok_elim k; have ⟨hTotV, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨ins, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, k⟩ := peel_fronted_flag' _ k
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndRec, _⟩ := perc_requireNonDup_ok h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hRWrt, _⟩ := requireWritable_mem_ne_zero h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hRecOwn⟩ := requireKeyEq_ok h; subst a
    obtain ⟨rLen, a, h, k⟩ := bind_ok_elim k; have ⟨hrLenV, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hrLenB, _⟩ := UserSecurity.require_ok_elim h; subst a
    have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
    obtain ⟨mid, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨rMag, a, h, k⟩ := bind_ok_elim k; have ⟨hrMagV, _⟩ := UserSecurity.loadU32_ok_pure h; subst a
    have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
    have hRD := ChainOpSplSwaps.dataPtr_toNat (a := receipt) (by omega)
    have hRSz : InsOff.size.toNat = 88 := rfl; have hDSz : DexOff.size.toNat = 208 := rfl; have hMSz : MktOff.size.toNat = 416 := rfl
    have hRNW : (AccountView.dataPtr receipt).toNat + 88 < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; omega
    have hDNeR : dex ≠ receipt := fun h => by subst h; rw [hDexLen] at hRecLen; exact absurd hRecLen (by decide)
    have hMNeR : mkt ≠ receipt := fun h => by subst h; rw [hMktLen] at hRecLen; exact absurd hRecLen (by decide)
    -- Step A: Receipt init-or-verify branch → state `sR`
    obtain ⟨sR, hCpiR, hSpR, hOutR, hRMagR, hRMktR, hRShR, kMint⟩ :=
      peel_op8_rec_shares hWf hP0 hRMkt hRRec ndMkt ndRec hMNeR hRecLen hCpi hrMagV _ k
    -- Step B: Compute `minted` → state `sM` (stack only)
    obtain ⟨minted, sM, hCpiM, hSpMLo, hSpMHi, hMemM, k1⟩ :=
      peel_op8_mint_shares hCpiR (by rw [hSpR]; exact hSpLo) (by rw [hSpR]; exact hSpHi) _ kMint
    obtain ⟨_, a, h, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    -- Step C: `tokenTransferChecked` → `sX`
    obtain ⟨_, sX, hX, k1⟩ := bind_ok_elim k1
    have hHdrM : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x, inSpanNat a 88 x → sM.mem x = s.mem x := fun a ha nda x hx => by
      have ⟨hALo, _⟩ := (hWf n dex ix progId hP0).1 a ha nda
      rw [hMemM x (by unfold inSpanNat at hx; omega)]
      refine hOutR x fun hin => ?_; unfold inSpanNat at hx hin; rw [hRD] at hin
      by_cases heq : a = receipt
      · subst heq; omega
      · rcases wf_disj_slots hWf hP0 ha hRRec nda ndRec heq with d | d
        · omega
        · rw [hRecLen] at d; omega
    have hTokKeyM : LeanSVM.Verify.readPubkey sM (AccountView.keyPtr tokProg) = splTokenProgId := by
      have hTK := ChainOpSplSwaps.keyPtr_toNat (a := tokProg) (by omega)
      exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hTK]; omega) (by rw [hTK]; omega) fun x _ hx =>
        hHdrM tokProg hRTok ndTok x (by unfold inSpanNat at hx ⊢; rw [hTK] at hx; omega)).trans hTokKey
    have hGen := defaultCpi_tokenTransferChecked_general_ok tokProg lpTok mint vaultPda lp amt dec sM sX hCpiM (by omega) hSpMHi
      hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM hX
    have hLenM : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        sM.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha nda => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have h80c : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => hHdrM a ha nda x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have ⟨hLTOwnX, hVpOwnX, _⟩ := defaultCpi_tokenTransferChecked_post_owners tokProg lpTok mint vaultPda lp amt dec sM sX hCpiM (by omega) hSpMHi
      hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokKeyM
      (fun hne => by rw [hLenM lpTok hRLT ndLT, hLenM vaultPda hRVp ndVp]; exact (wf_disj_slots hWf hP0 hRLT hRVp ndLT ndVp hne).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hX
    have hOwnMS : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey sM (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hO40 := ChainOpSplSwaps.ownerPtr_toNat (a := a) (by omega)
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hO40]; omega) (by rw [hO40]; omega) fun x _ hx =>
        hHdrM a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO40] at hx; omega)
    have hLTOwnS : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr lpTok) = splTokenProgId := (hOwnMS lpTok hRLT ndLT).symm.trans hGen.2.2.2.1
    have hVpOwnS : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId := (hOwnMS vaultPda hRVp ndVp).symm.trans hGen.2.2.2.2.1
    have hMNeLT : mkt ≠ lpTok := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hLTOwnS))
    have hMNeVp : mkt ≠ vaultPda := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hVpOwnS))
    have hRNeLT : receipt ≠ lpTok := fun h => hPidNeSpl (hRecOwn.symm.trans (by rw [h]; exact hLTOwnS))
    have hRNeVp : receipt ≠ vaultPda := fun h => hPidNeSpl (hRecOwn.symm.trans (by rw [h]; exact hVpOwnS))
    -- Step D: Post-CPI state updates
    obtain ⟨_, s1, ha1, k1⟩ := bind_ok_elim k1; have ⟨_, hs1⟩ := UserSecurity.addU64At_ok_pure ha1
    obtain ⟨_, s2, ha2, k1⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.addU64At_ok_pure ha2
    obtain ⟨_, s3, ha3, k1⟩ := bind_ok_elim k1; have ⟨_, hs3⟩ := UserSecurity.addU64At_ok_pure ha3
    have hM248 : (AccountView.dataPtr mkt).toNat + MktOff.totalInsShares.toNat + 8 < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.totalInsShares.toNat = 248 := rfl; omega
    obtain ⟨s4, hSp4, hMem4Out, hMSh4Ge, k1⟩ := peel_op8_dead_shares hM248 _ k1
    obtain ⟨_, s5, ha5, k1⟩ := bind_ok_elim k1; have ⟨hNW5, hs5⟩ := UserSecurity.addU64At_ok_pure ha5
    obtain ⟨_, s6, ha6, k1⟩ := bind_ok_elim k1; have ⟨hNW6, hs6⟩ := UserSecurity.addU64At_ok_pure ha6
    obtain ⟨curSlot, s7, hClk, k1⟩ := bind_ok_elim k1
    have hSub376 : (sM.stackSp - 376).toNat = sM.stackSp.toNat - 376 := u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
    have hSp6X : s6.stackSp = sX.stackSp := by rw [hs6, writeU64_stackSp, hs5, writeU64_stackSp, hSp4, hs3, writeU64_stackSp, hs2, writeU64_stackSp, hs1, writeU64_stackSp]
    have qClk := (cfs_getClockSlot (R := fun _ => False)).2 s6 curSlot s7 (by rw [hSp6X, hGen.2.2.1, hSub376]; omega) (by rw [hSp6X, hGen.2.2.1, hSub376]; omega) hClk
    have hs' := UserSecurity.storeU32_ok_pure k1
    -- Bounds on offsets in dex, mkt, receipt
    have hD160 : (AccountView.dataPtr dex).toNat + DexOff.vaultBalance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.vaultBalance.toNat = 160 := rfl; omega
    have hD176 : (AccountView.dataPtr dex).toNat + DexOff.totalInsurance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.totalInsurance.toNat = 176 := rfl; omega
    have hM224 : (AccountView.dataPtr mkt).toNat + MktOff.insurance.toNat + 8 < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.insurance.toNat = 224 := rfl; omega
    have hR80 : (AccountView.dataPtr receipt).toNat + InsOff.shares.toNat + 8 < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; have : InsOff.shares.toNat = 80 := rfl; omega
    have hR4 : (AccountView.dataPtr receipt + InsOff.lastDepositBucket).toNat = receipt.toNat + 88 + 4 := by rw [u64_add_toNat_noWrap (by rw [hRD]; rw [hRecLen] at hRecHi; have : InsOff.lastDepositBucket.toNat = 4 := rfl; omega), hRD]; rfl
    have hM248p : (AccountView.dataPtr mkt + MktOff.totalInsShares).toNat = mkt.toNat + 88 + 248 := by rw [u64_add_toNat_noWrap (by omega), hMD]; rfl
    have hM224p : (AccountView.dataPtr mkt + MktOff.insurance).toNat = mkt.toNat + 88 + 224 := by rw [u64_add_toNat_noWrap (by omega), hMD]; rfl
    have hR80p : (AccountView.dataPtr receipt + InsOff.shares).toNat = receipt.toNat + 88 + 80 := by rw [u64_add_toNat_noWrap (by omega), hRD]; rfl
    have hR48p : (AccountView.dataPtr receipt + InsOff.market).toNat = receipt.toNat + 88 + 48 := by rw [u64_add_toNat_noWrap (by rw [hRD]; rw [hRecLen] at hRecHi; have : InsOff.market.toNat = 48 := rfl; omega), hRD]; rfl
    have h4c : (4 : UInt64).toNat = 4 := rfl; have h8c : (8 : UInt64).toNat = 8 := rfl
    -- Unified post-CPI memory agreement outside `{dex[208], mkt[416], receipt[88]}`
    have hSufOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.insurance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x →
        ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8 x →
        ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.lastDepositBucket) 4 x →
        s'.mem x = sX.mem x :=
      fun x hxLo h1 h2 h3 h4 h5 h6 => by
        rw [hs', mem_writeU32_outside _ _ x _ (by rw [hR4]; rw [hRecLen] at hRecHi; omega) (fun ⟨a, b⟩ => h6 ⟨a, by omega⟩),
            qClk.2.2.2.2 x hxLo id, hs6, hOutU64 _ _ _ _ x hR80 h5, hs5, hOutU64 _ _ _ _ x hM248 h4, hMem4Out x h4,
            hs3, hOutU64 _ _ _ _ x hM224 h3, hs2, hOutU64 _ _ _ _ x hD176 h2, hs1, hOutU64 _ _ _ _ x hD160 h1]
    have hHdrPost : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr a) =
        LeanSVM.Verify.readPubkey sX (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hO40 := ChainOpSplSwaps.ownerPtr_toNat (a := a) (by omega)
      refine ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hO40]; omega) (by rw [hO40]; omega) fun x _ hx => ?_
      have hOne : ∀ {b : AccountView} {sb off : UInt64} {len : Nat}, UserSecurity.AccInTx n dex s b → s.mem b = ABI.nonDupMarker →
          s.readU64 (b + ABI.accDataLenOffset) = sb → off.toNat + len ≤ sb.toNat → ¬ inSpanNat (AccountView.dataPtr b + off) len x :=
        fun {b sb off len} hb ndb hsb hfit hin => by
          have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb; rw [hsb] at hBHi
          have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega)
          have hBO := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by rw [hBD]; omega)
          unfold inSpanNat at hx hin; rw [hO40] at hx; rw [hBO, hBD] at hin
          by_cases heq : a = b
          · subst heq; omega
          · rcases wf_disj_slots hWf hP0 ha hb nda ndb heq with d | d
            · omega
            · rw [hsb] at d; omega
      exact hSufOut x (by unfold inSpanNat at hx; rw [hO40] at hx; omega)
        (hOne hRDex ndDex hDexLen (by decide)) (hOne hRDex ndDex hDexLen (by decide))
        (hOne hRMkt ndMkt hMktLen (by decide)) (hOne hRMkt ndMkt hMktLen (by decide))
        (hOne hRRec ndRec hRecLen (by decide)) (hOne hRRec ndRec hRecLen (by decide))
    -- Market `totalInsShares` on `s3` equals `s`, so on `s'` it is `≥ s + minted`
    have hMkt3EqS : s3.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) :=
      readU64_eq_of_memEqRange (by rw [hM248p]; rw [hMktLen] at hMktHi; omega) fun x hx => by
        have hIn248 : inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x := by unfold inSpan at hx; exact hx
        rw [hs3, hOutU64 _ _ _ _ x hM224 (fun hin => by unfold inSpanNat at hIn248 hin; rw [hM248p] at hIn248; rw [hM224p] at hin; omega),
            hs2, hOutU64 _ _ _ _ x hD176 (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.totalInsurance 8 (by decide) (by decide) x hIn248),
            hs1, hOutU64 _ _ _ _ x hD160 (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.vaultBalance 8 (by decide) (by decide) x hIn248)]
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; rw [hM248p] at hx; omega
        rw [hGen.2.2.2.2.2.2.2.1 x hxLo
          (fun hin => by unfold inSpan at hx; rw [hM248p] at hx; unfold inSpanNat at hin; exact hNotSpanOfNe hRMkt hRLT ndMkt ndLT hMNeLT x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩)
          (fun hin => by unfold inSpan at hx; rw [hM248p] at hx; unfold inSpanNat at hin; exact hNotSpanOfNe hRMkt hRVp ndMkt ndVp hMNeVp x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩),
          hMemM x hxLo]
        exact hOutR x (fun hin => by
          have hD := hDataDisjOff hRMkt hRRec ndMkt ndRec hMNeR hMktLen hRecLen MktOff.totalInsShares 8 0 InsOff.size (by decide) (by decide) x hIn248
          rw [u64_add_0] at hD; exact hD hin)
    have hMktPostGe : (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat + minted.toNat ≤
        (s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat := by
      have hEq5 : s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) =
          s5.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) :=
        readU64_eq_of_memEqRange (by rw [hM248p]; rw [hMktLen] at hMktHi; omega) fun x hx => by
          have hIn248 : inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x := by unfold inSpan at hx; exact hx
          have hNot4 : ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.lastDepositBucket) 4 x :=
            hDataDisjOff hRMkt hRRec ndMkt ndRec hMNeR hMktLen hRecLen MktOff.totalInsShares 8 InsOff.lastDepositBucket 4 (by decide) (by decide) x hIn248
          have hNot80 : ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8 x :=
            hDataDisjOff hRMkt hRRec ndMkt ndRec hMNeR hMktLen hRecLen MktOff.totalInsShares 8 InsOff.shares 8 (by decide) (by decide) x hIn248
          rw [hs', mem_writeU32_outside _ _ x _ (by rw [hR4]; rw [hRecLen] at hRecHi; omega) (fun ⟨a, b⟩ => hNot4 ⟨a, by omega⟩),
              qClk.2.2.2.2 x (by unfold inSpan at hx; rw [hM248p] at hx; omega) id, hs6, hOutU64 _ _ _ _ x hR80 hNot80]
      rw [hEq5, hs5, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNW5, ← hMkt3EqS]; omega
    -- Receipt `magic`, `market`, `shares` agree with `sR` up to `s5`!
    have hRecOn5 : ∀ x, inSpanNat (AccountView.dataPtr receipt) 88 x → s5.mem x = sR.mem x := fun x hx => by
      have hInR0 : inSpanNat (AccountView.dataPtr receipt + 0) 88 x := by rwa [u64_add_0]
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; rw [hRD] at hx; omega
      have hN248 := hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen 0 InsOff.size MktOff.totalInsShares 8 (by decide) (by decide) x hInR0
      have hN224 := hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen 0 InsOff.size MktOff.insurance 8 (by decide) (by decide) x hInR0
      have hN176 := hDataDisjOff hRRec hRDex ndRec ndDex hDNeR.symm hRecLen hDexLen 0 InsOff.size DexOff.totalInsurance 8 (by decide) (by decide) x hInR0
      have hN160 := hDataDisjOff hRRec hRDex ndRec ndDex hDNeR.symm hRecLen hDexLen 0 InsOff.size DexOff.vaultBalance 8 (by decide) (by decide) x hInR0
      rw [hs5, hOutU64 _ _ _ _ x hM248 hN248, hMem4Out x hN248, hs3, hOutU64 _ _ _ _ x hM224 hN224,
          hs2, hOutU64 _ _ _ _ x hD176 hN176, hs1, hOutU64 _ _ _ _ x hD160 hN160,
          hGen.2.2.2.2.2.2.2.1 x hxLo
            (fun hin => by unfold inSpanNat at hx hin; rw [hRD] at hx; exact hNotSpanOfNe hRRec hRLT ndRec ndLT hRNeLT x (by omega) (by rw [hRecLen]; omega) ⟨by omega, by omega⟩)
            (fun hin => by unfold inSpanNat at hx hin; rw [hRD] at hx; exact hNotSpanOfNe hRRec hRVp ndRec ndVp hRNeVp x (by omega) (by rw [hRecLen]; omega) ⟨by omega, by omega⟩),
          hMemM x hxLo]
    have hRMagPost : s'.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE := by
      rw [← hRMagR]
      exact ChainOpSplSwaps.readU32_eq_of_mem_agree (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [show InsOff.magic = 0 from rfl, u64_add_0] at hx
        rw [hs', mem_writeU32_outside _ _ x _ (by rw [hR4]; rw [hRecLen] at hRecHi; omega)
              (fun hin => by unfold inSpan at hin; rw [hR4] at hin; rw [hRD] at hx; have : (4 : UInt64).toNat = 4 := rfl; omega),
            qClk.2.2.2.2 x (by rw [hRD] at hx; omega) id,
            hs6, hOutU64 _ _ _ _ x hR80 (by unfold inSpanNat; rw [hR80p, hRD] at *; omega)]
        exact hRecOn5 x ⟨by omega, by omega⟩
    have hRMktPost : LeanSVM.Verify.readPubkey s' (AccountView.dataPtr receipt + InsOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
      rw [← hRMktR]
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [hR48p] at hx
        rw [hs', mem_writeU32_outside _ _ x _ (by rw [hR4]; rw [hRecLen] at hRecHi; omega)
              (fun hin => by unfold inSpan at hin; rw [hR4] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega),
            qClk.2.2.2.2 x (by omega) id, hs6, hOutU64 _ _ _ _ x hR80 (by unfold inSpanNat; rw [hR80p]; omega)]
        exact hRecOn5 x (by unfold inSpanNat; rw [hRD]; omega)
    have hRSh5Eq : s5.readU64 (AccountView.dataPtr receipt + InsOff.shares) =
        sR.readU64 (AccountView.dataPtr receipt + InsOff.shares) :=
      readU64_eq_of_memEqRange (by rw [hR80p]; rw [hRecLen] at hRecHi; omega) fun x hx =>
        hRecOn5 x (by unfold inSpan at hx; unfold inSpanNat; rw [hR80p] at hx; rw [hRD]; omega)
    have hRShPost : (s'.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat =
        (sR.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat + minted.toNat := by
      have hEq6 : s'.readU64 (AccountView.dataPtr receipt + InsOff.shares) =
          s6.readU64 (AccountView.dataPtr receipt + InsOff.shares) :=
        readU64_eq_of_memEqRange (by rw [hR80p]; rw [hRecLen] at hRecHi; omega) fun x hx => by
          unfold inSpan at hx; rw [hR80p] at hx
          rw [hs', mem_writeU32_outside _ _ x _ (by rw [hR4]; rw [hRecLen] at hRecHi; omega)
                (fun hin => by unfold inSpan at hin; rw [hR4] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega),
              qClk.2.2.2.2 x (by omega) id]
      rw [hEq6, hs6, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hNW6, hRSh5Eq]
    refine ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ix, progId, hP0, hRDex, hRMkt, hRRec, hRLp, hRLT, hRVp,
      ndDex, ndMkt, ndLp, ndLT, ndVp, hMWrt, hDexLen, hMktLen, hLTOwnS, hVpOwnS,
      (hHdrPost lpTok hRLT ndLT).trans hLTOwnX, (hHdrPost vaultPda hRVp ndVp).trans hVpOwnX,
      Or.inr ⟨ndRec, hRWrt, hRecOwn, hRecLen, minted, hMktPostGe, hRMagPost, hRMktPost, ?_, ?_⟩⟩
    · rcases hRShR with ⟨h0m, h0s⟩ | ⟨hIm, hImk, hEqs⟩
      · left; exact ⟨h0m, by rw [hRShPost, h0s]; exact Nat.zero_add _⟩
      · right; exact ⟨hIm, hImk, by rw [hRShPost, hEqs]⟩
    · intro x hxLo hND hNM hNR hNLT hNVp
      have hFit : ∀ {b : AccountView} {sb off : UInt64} {len : Nat}, (AccountView.dataPtr b).toNat + sb.toNat < 2 ^ 64 →
          off.toNat + len ≤ sb.toNat → ¬ inSpanNat (AccountView.dataPtr b) sb.toNat x → ¬ inSpanNat (AccountView.dataPtr b + off) len x :=
        fun {b sb off len} hNW hf hNot hin => hNot (by have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by omega); unfold inSpanNat at hin ⊢; rw [hbo] at hin; omega)
      rw [hSufOut x hxLo
        (hFit (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)
        (hFit (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)
        (hFit (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)
        (hFit (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)
        (hFit (by rw [hRD]; rw [hRecLen] at hRecHi; omega) (by decide) hNR)
        (hFit (by rw [hRD]; rw [hRecLen] at hRecHi; omega) (by decide) hNR),
        hGen.2.2.2.2.2.2.2.1 x hxLo hNLT hNVp, hMemM x hxLo, hOutR x hNR]

/-- **Op 8 (`DepositInsurance`) preserves `ChainReceiptsBounded df mKey`!** -/
theorem targetTx_op8_receiptsBounded
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c)
    (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ixS, progPtr, h0,
    hRD, hRM, hRR, hRL, hRLT, hRV, ndD, ndM, ndL, ndLT, ndV, hMWrt, hDLen, hMLen, hLTOwnPre, hVpOwnPre, hLTOwnPost, hVpOwnPost, hBranch⟩ :=
    op8_shares_spec hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf
      (fun _ _ _ _ hP0 => by rw [parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0]; exact df.percProgNeSpl) hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jlt, hjlt, rfl, hndLT⟩ := sIdx hB h0 hRLT ndLT
  obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPercNeTokPre : ∀ (j : Nat) (hj : j < metas.length) (hnd : NonDup c metas signers j hj),
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId → j ≠ jlt ∧ j ≠ jv := fun j hj hnd hOwn =>
    have hO := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans hOwn
    ⟨fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans hLTOwnPre),
     fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans hVpOwnPre)⟩
  rcases hBranch with ⟨hMShEq, hGen⟩ | ⟨ndR, hRWrt, hRecOwn, hRLen, minted, hMShGe, hRMagPost, hRMktPost, hRShCase, hGen⟩
  · -- Donate branch: use `receiptsBounded_of_2data_2spl`!
    have hHdrNotTok : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jlt → j ≠ jv →
        SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd h1 h2 => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB.1 x hx
        refine hGen x hb.1
          (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1
           else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
          (if h : j = jm then by subst h; rw [← hMSz]; exact hb.2.2.2.1
           else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt h1 hnd hndLT x (by omega) (by omega)).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hMktLe : chainMktTotalInsShares c mKey ≤ chainMktTotalInsShares (commitTx c metas signers sPost) mKey := by
      have ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
      by_cases hHitM : (metas[jm]'hjm).key = mKey
      · have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
        have ⟨h1, h2⟩ := hPercNeTokPre jm hjm hndM (by rw [hOr]; exact hMOwn)
        rw [commitTx_mktTotalInsShares_eq_of_slot df c metas signers ix sPost mKey hB hMkt hjm hHitM hndM (hHdrNotTok jm hjm hndM h1 h2) hMShEq]
        exact Nat.le_refl _
      · obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
          have ⟨h1, h2⟩ := hPercNeTokPre j hj hnd (by rw [hOr]; exact hMOwn)
          have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
          have hNeM : j ≠ jm := fun h => by subst h; exact hHitM hkj
          refine ⟨(hHdrNotTok j hj hnd h1 h2).1, (hHdrNotTok j hj hnd h1 h2).2, fun x hx => ?_⟩
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hOr]; exact hx)
          exact hGen x hb.1
            (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
            (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt h1 hnd hndLT x (by omega) (by omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
        rw [mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩]; exact Nat.le_refl _
    exact receiptsBounded_of_2data_2spl df c metas signers ix sPost mKey hB hBnd hjd hjm hjlt hjv hndD hndM hndLT hndV hDSz hMSz (by decide) (by decide) hLTOwnPost hVpOwnPost hGen hMktLe
  · -- LP deposit branch
    obtain ⟨jr, hjr, rfl, hndR⟩ := sIdx hB h0 hRR ndR
    have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
    have hHdrNotTok : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jlt → j ≠ jv →
        SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd h1 h2 => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB.1 x hx
        refine hGen x hb.1
          (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1
           else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
          (if h : j = jm then by subst h; rw [← hMSz]; exact hb.2.2.2.1
           else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
          (if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1
           else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at hD; exact hD)
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt h1 hnd hndLT x (by omega) (by omega)).2.2.1
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h2 hnd hndV x (by omega) (by omega)).2.2.1
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hUnchOther : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ jd → j ≠ jm → j ≠ jr → j ≠ jlt → j ≠ jv →
        SlotUnch c metas signers ix df.percProgId sPost j hj := fun j hj hnd h1 h2 h3 h4 h5 => by
      refine ⟨hHdrNotTok j hj hnd h4 h5, fun x hx => ?_⟩
      have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
      exact hGen x hb.1
        (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h1 hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
        (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h2 hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
        (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h3 hnd hndR x (by omega) (by omega)).1; rw [hRSz] at hD; exact hD)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt h4 hnd hndLT x (by omega) (by omega)).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv h5 hnd hndV x (by omega) (by omega)).2.2.1
    have hRecOwnC : (c.acctOrEmpty (metas[jr]'hjr).key).owner = df.percProgId := by
      rw [← (slotInfo c metas signers ix df.percProgId hB hjr hndR).2.2.2.2.1]
      exact hRecOwn.trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)
    have ⟨hRNeLT, hRNeVp⟩ := hPercNeTokPre jr hjr hndR hRecOwnC
    have hRWrtM : metaIsWritable metas (metas[jr]'hjr).key = true :=
      metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjr hndR hRWrt
    have hRC_ex : ∃ rOld, c.accts (metas[jr]'hjr).key = some rOld ∧ rOld.owner = df.percProgId ∧ rOld.data.size = InsOff.size.toNat := by
      cases hC : c.accts (metas[jr]'hjr).key with
      | none => have hE : (c.acctOrEmpty (metas[jr]'hjr).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
                rw [hRSz] at hE; exact absurd hE (by decide)
      | some rOld =>
        have hOr : c.acctOrEmpty (metas[jr]'hjr).key = rOld := by unfold Chain.acctOrEmpty; rw [hC]
        exact ⟨rOld, rfl, hOr ▸ hRecOwnC, hOr ▸ hRSz⟩
    obtain ⟨rOld, hROldAcc, hROldOwn, hROldSz⟩ := hRC_ex
    obtain ⟨rNew, hRNewAcc, hRNewOwn, hRNewSz, _, _, _, hRNewU32, hRNewU64, hRNewPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jr]'hjr).key rOld hB hROldAcc jr hjr rfl hndR hRWrtM
        (hHdrNotTok jr hjr hndR hRNeLT hRNeVp).1 (hHdrNotTok jr hjr hndR hRNeLT hRNeVp).2
    have hRNewMag : byteArrayReadU32 rNew.data InsOff.magic.toNat = MAGIC_INSURANCE := by
      rw [hRNewU32 InsOff.magic.toNat (by rw [hROldSz]; decide), show UInt64.ofNat InsOff.magic.toNat = InsOff.magic from rfl]; exact hRMagPost
    have hRNewMkt : LeanSVM.Verify.byteArrayReadPubkey rNew.data InsOff.market.toNat = (metas[jm]'hjm).key := by
      rw [hRNewPk InsOff.market.toNat (by rw [hROldSz]; decide), show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl,
          hRMktPost, (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1]
    have hRNewShEq : (byteArrayReadU64 rNew.data InsOff.shares.toNat).toNat =
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr) + InsOff.shares)).toNat := by
      rw [hRNewU64 InsOff.shares.toNat (by rw [hROldSz]; decide), show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl]
    by_cases hHitM : (metas[jm]'hjm).key = mKey
    · -- Sub-branch 1: depositing into the watched market `mKey`!
      obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
      have ⟨hMNeLT, hMNeVp⟩ := hPercNeTokPre jm hjm hndM (by rw [hOrM]; exact hMOwn)
      have hMWrtM : metaIsWritable metas mKey = true := by
        rw [← hHitM]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjm hndM hMWrt
      obtain ⟨mA', hM'Acc, _, _, _, _, _, _, hM'U64, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm hjm hHitM hndM hMWrtM
          (hHdrNotTok jm hjm hndM hMNeLT hMNeVp).1 (hHdrNotTok jm hjm hndM hMNeLT hMNeVp).2
      have hPreMSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
      rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreMSh
      have hMktPostGe : chainMktTotalInsShares c mKey + minted.toNat ≤ chainMktTotalInsShares (commitTx c metas signers sPost) mKey := by
        unfold chainMktTotalInsShares Chain.acctOrEmpty
        rw [hMAcc, hM'Acc, hM'U64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
            show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl, ← hPreMSh]
        exact hMShGe
      -- For every key `k ≠ (metas[jr]'hjr).key`: live-receipt status & shares are unchanged!
      have hOtherLive : ∀ k a', k ≠ (metas[jr]'hjr).key → (commitTx c metas signers sPost).accts k = some a' →
          isLiveInsReceipt df mKey a' → ∃ a, c.accts k = some a ∧ isLiveInsReceipt df mKey a ∧
            (byteArrayReadU64 a'.data InsOff.shares.toNat).toNat = (byteArrayReadU64 a.data InsOff.shares.toNat).toNat := by
        intro k a' hNeK hA' hL'
        by_cases hWrt : metaIsWritable metas k = true
        · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
          rw [hCommit] at hA'; cases hA'
          have hNT1 : j ≠ jlt := fun h => by subst h; exact absurd (hL'.1.symm.trans hLTOwnPost) df.percProgNeSpl
          have hNT2 : j ≠ jv := fun h => by subst h; exact absurd (hL'.1.symm.trans hVpOwnPost) df.percProgNeSpl
          have hND : j ≠ jd := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdrNotTok j hj hnd hNT1 hNT2).2 (by rw [hDSz]; decide))
          have hNM : j ≠ jm := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdrNotTok j hj hnd hNT1 hNT2).2 (by rw [hMSz]; decide))
          have hNR : j ≠ jr := fun h => by subst h; exact hNeK hkj.symm
          have hUnch := hUnchOther j hj hnd hND hNM hNR hNT1 hNT2
          -- Reuse `commitTx_data_unchanged_of_mem_agree` or direct `slot_unchanged_preserves_liveIns`
          obtain ⟨a, hA, hL, _⟩ := slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd hUnch hL'
          -- Also equal data!
          obtain ⟨a2, hA2, _, hD2, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hA fun j2 hj2 hkj2 hnd2 => by
            have hEqJ : j2 = j := if h : j2 = j then h else absurd (hkj2.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj2 hj h hnd2 hnd)
            subst hEqJ; exact ⟨hUnch.1.1, hUnch.1.2, fun x hx => hUnch.2 x (by unfold Chain.acctOrEmpty; rw [hkj, hA]; exact hx)⟩
          rw [hCommit] at hA2; cases hA2; exact ⟨a, hA, hL, by rw [hD2]⟩
        · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
          rw [hRO] at hA'; exact ⟨a', hA', hL', rfl⟩
      have hOtherShEq : ∀ k a, k ≠ (metas[jr]'hjr).key → c.accts k = some a → isLiveInsReceipt df mKey a →
          chainInsReceiptShares (commitTx c metas signers sPost) k = chainInsReceiptShares c k := fun k a hNeK hA hL => by
        obtain ⟨a', hA', _, hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hA fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hA]
          have ⟨h1, h2⟩ := hPercNeTokPre j hj hnd (by rw [hOr]; exact hL.1)
          have hND : j ≠ jd := fun h => by subst h; rw [hOr, hL.2.1] at hDSz; exact absurd hDSz (by decide)
          have hNM : j ≠ jm := fun h => by subst h; rw [hOr, hL.2.1] at hMSz; exact absurd hMSz (by decide)
          have hNR : j ≠ jr := fun h => by subst h; exact hNeK hkj.symm
          have hU := hUnchOther j hj hnd hND hNM hNR h1 h2
          exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hOr]; exact hx)⟩
        unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hA', hA, hD']
      obtain ⟨S, hNd, hMemIff, hSumLe⟩ := receiptsBounded_filter_live hBnd
      let rDep := (metas[jr]'hjr).key
      have hOrR : c.acctOrEmpty (metas[jr]'hjr).key = rOld := by unfold Chain.acctOrEmpty; rw [hROldAcc]
      have hPreRMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjr hndR InsOff.magic.toNat (by rw [hOrR, hROldSz]; decide)
      rw [hOrR, show UInt64.ofNat InsOff.magic.toNat = InsOff.magic from rfl] at hPreRMag
      rcases hRShCase with ⟨hMag0, hShPostM⟩ | ⟨hMagIns, hMktPre, hShPostAdd⟩
      · -- Fresh receipt initialization (`magic_pre = 0` → `rDep ∉ S`, take `rDep :: S`)
        have hNotInS : rDep ∉ S := fun hIn => by
          obtain ⟨a, hA, hL⟩ := (hMemIff rDep).mp hIn; rw [hROldAcc] at hA; cases hA
          exact absurd (hL.2.2.1.symm.trans (hPreRMag.symm.trans hMag0)) (by decide)
        refine ⟨rDep :: S, List.nodup_cons.mpr ⟨hNotInS, hNd⟩, ?_, ?_⟩
        · intro k a' hA' hL'
          by_cases hkr : k = rDep
          · subst hkr; exact List.mem_cons_self ..
          · obtain ⟨a, hA, hL, _⟩ := hOtherLive k a' hkr hA' hL'
            exact List.mem_cons_of_mem rDep ((hMemIff k).mpr ⟨a, hA, hL⟩)
        · simp only [List.map_cons, List.sum_cons]
          have hMapEq : S.map (fun k => chainInsReceiptShares (commitTx c metas signers sPost) k) =
              S.map (fun k => chainInsReceiptShares c k) :=
            List.map_congr_left fun k hk => by
              obtain ⟨a, hA, hL⟩ := (hMemIff k).mp hk
              exact hOtherShEq k a (fun h => hNotInS (by dsimp only [rDep]; rw [← h]; exact hk)) hA hL
          have hAtR : chainInsReceiptShares (commitTx c metas signers sPost) rDep = minted.toNat := by
            unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hRNewAcc, hRNewShEq, hShPostM]
          rw [hMapEq, hAtR]
          exact Nat.le_trans (by omega : minted.toNat + (S.map (fun k => chainInsReceiptShares c k)).sum ≤ chainMktTotalInsShares c mKey + minted.toNat) hMktPostGe
      · -- Existing receipt top-up (`magic_pre = MAGIC_INSURANCE` → `rDep ∈ S`, same `S`)
        have hPreRMkt := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjr hndR InsOff.market.toNat (by rw [hOrR, hROldSz]; decide)
        rw [hOrR, show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl] at hPreRMkt
        have hOldMktEq : LeanSVM.Verify.byteArrayReadPubkey rOld.data InsOff.market.toNat = mKey := by
          rw [← hPreRMkt, hMktPre, (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1, hHitM]
        have hInS : rDep ∈ S := (hMemIff rDep).mpr ⟨rOld, hROldAcc, hROldOwn, hROldSz, hPreRMag.symm.trans hMagIns, hOldMktEq⟩
        have hPreRSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjr hndR InsOff.shares.toNat (by rw [hOrR, hROldSz]; decide)
        rw [hOrR, show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl] at hPreRSh
        have hAtR : chainInsReceiptShares (commitTx c metas signers sPost) rDep = chainInsReceiptShares c rDep + minted.toNat := by
          unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hRNewAcc, hROldAcc, hRNewShEq, hShPostAdd, hPreRSh]
        refine ⟨S, hNd, ?_, ?_⟩
        · intro k a' hA' hL'
          by_cases hkr : k = rDep
          · subst hkr; exact hInS
          · obtain ⟨a, hA, hL, _⟩ := hOtherLive k a' hkr hA' hL'
            exact (hMemIff k).mpr ⟨a, hA, hL⟩
        · have hSumEq := list_sum_update_add (fun k => chainInsReceiptShares c k) (fun k => chainInsReceiptShares (commitTx c metas signers sPost) k) hNd hInS
            (fun k hk hne => by obtain ⟨a, hA, hL⟩ := (hMemIff k).mp hk; exact hOtherShEq k a hne hA hL) hAtR
          rw [hSumEq]
          exact Nat.le_trans (Nat.add_le_add_right hSumLe _) hMktPostGe
    · -- Sub-branch 2: depositing into a DIFFERENT market `(metas[jm]'hjm).key ≠ mKey`!
      have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
        obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
        obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
          have ⟨h1, h2⟩ := hPercNeTokPre j hj hnd (by rw [hOr]; exact hMOwn)
          have hU := hUnchOther j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
            (fun h => by subst h; exact hHitM hkj) (fun h => by subst h; rw [hOr, hMSz0] at hRSz; exact absurd hRSz (by decide)) h1 h2
          exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hOr]; exact hx)⟩
        exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
      refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
      by_cases hT1 : j = jlt; · subst hT1; exact absurd (hL'.1.symm.trans hLTOwnPost) df.percProgNeSpl
      by_cases hT2 : j = jv; · subst hT2; exact absurd (hL'.1.symm.trans hVpOwnPost) df.percProgNeSpl
      by_cases hD : j = jd; · subst hD; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdrNotTok j hj hnd hT1 hT2).2 (by rw [hDSz]; decide))
      by_cases hM : j = jm; · subst hM; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd (hHdrNotTok j hj hnd hT1 hT2).2 (by rw [hMSz]; decide))
      by_cases hR : j = jr
      · subst hR
        have hIr := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPDr := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = InsOff.size.toNat := by
          have hSz := hL'.2.1; unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [LeanSVM.Verify.readByteArray_size] at hSz
        have hMktRead : LeanSVM.Verify.byteArrayReadPubkey (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data InsOff.market.toNat =
            (metas[jm]'hjm).key := by
          unfold readChainAcctFromSlot; dsimp only
          rw [LeanSVM.Verify.byteArrayReadPubkey_readByteArray sPost _ _ InsOff.market.toNat (by rw [hLenEq]; decide)
              (by rw [hPDr, hLenEq]; rw [hRSz] at hIr; have : InsOff.size.toNat = 88 := rfl; omega),
              show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl, hRMktPost,
              (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1]
        exact absurd (hMktRead.symm.trans hL'.2.2.2) hHitM
      · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd (hUnchOther j hj hnd hD hM hR hT1 hT2) hL'

/-! ===========================================================================
    SECTION 4: OP 9 (`WithdrawInsurance`) SHARE ACCOUNTING & AUTOMATIC `hPosShares`
    =========================================================================== -/

private theorem peel_op9_not_empty {cond : Bool} {mData rData : UInt64} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (jp : Unit → SolanaM Unit)
    (hIf : (if cond = true then
        (do SolanaM.require ((← loadU64 mData MktOff.insFronted) == 0) PErr.nonzeroOi
            SolanaM.require ((← loadU64 mData MktOff.adlLong) == ADL_ONE && (← loadU64 mData MktOff.adlShort) == ADL_ONE) PErr.nonzeroOi
            let curSlot ← Program.getClockSlot
            let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
            let depBucket := (← loadU32 rData InsOff.lastDepositBucket).toUInt64
            let r ← SolanaM.require (curBucket >= depBucket && curBucket - depBucket >= INS_WITHDRAW_COOLDOWN_BUCKETS) PErr.nonzeroOi
            jp r)
      else jp ()) s = .ok () s') :
    ∃ sE : SvmState,
      sE.cpiHandler = defaultCpiHandler ∧ 1800 ≤ sE.stackSp.toNat ∧ sE.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sE.mem x = s.mem x) ∧ jp () sE = .ok () s' := by
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte] at hIf
  · exact ⟨s, hCpi, by omega, hSpHi, fun _ _ => rfl, hIf⟩
  · obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    obtain ⟨curSlot, sE, hClk, hIf⟩ := bind_ok_elim hIf
    have qClk := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sE (by omega) hSpHi hClk
    obtain ⟨_, a, h, hIf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU32_ok_pure h; subst a
    obtain ⟨_, a, h, kJp⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
    exact ⟨sE, qClk.1.trans hCpi, by have := qClk.2.2.2.1; omega, Nat.le_trans qClk.2.2.1 hSpHi,
      fun x hx => qClk.2.2.2.2 x hx id, kJp⟩

/-- Direct `defaultCpiHandler` share-accounting spec for Op 9 (`handleWithdrawInsurance`) —
    works uniformly for BOTH real DEX and foreign DEX with zero CPI-law assumptions. -/
private theorem op9_shares_spec
    {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input)
    (hProgNeSpl : ∀ n acc0 ix progId, Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      LeanSVM.Verify.readPubkey s progId ≠ splTokenProgId)
    (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt receipt lp destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (burnShares : UInt64),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s receipt ∧
      UserSecurity.AccInTx n dex s lp ∧ UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem receipt = ABI.nonDupMarker ∧
      s.mem lp = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.mem (mkt + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr receipt) = LeanSVM.Verify.readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.owner) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr lp) ∧
      LeanSVM.Verify.readPubkey s (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      burnShares.toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat ∧
      (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat ∧
      (s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat =
        (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat - burnShares.toNat ∧
      s'.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE ∧
      LeanSVM.Verify.readPubkey s' (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      (s'.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat =
        (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat - burnShares.toNat ∧
      ((∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → s'.mem x = s.mem x) ∨
       (LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey s' (AccountView.ownerPtr destTok) = splTokenProgId ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
          ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x →
          ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat destTok 253 x → s'.mem x = s.mem x))) := by
  unfold Program.handleWithdrawInsurance at hCall
  obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict8_ok_pure h0; subst s0
  obtain ⟨n, hP0, hRDex, hRMkt, hRRec, hRLp, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict8_reach h0
  have ⟨ndDex, ndMkt, ndRec, ndLp, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict8_nonDup h0
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hLpSig⟩ := UserSecurity.requireSigner_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hMWrt, _⟩ := requireWritable_mem_ne_zero h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hRWrt, _⟩ := requireWritable_mem_ne_zero h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hMktOwnU, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hRecOwnU, hRecLen, hRecMag0⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyEq_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hLpOwn⟩ := requireKeyEq_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hMktRec⟩ := requireKeyEq_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokKey⟩ := checkDexVaultAndMint_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := requireKeyNe_ok h; subst a
  obtain ⟨ins, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨sE, hCpiE, hSpELo, hSpEHi, hMemE, k⟩ := peel_op9_not_empty hCpi hSpLo hSpHi _ k
  obtain ⟨burnSh, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨curSh, a, h, k⟩ := bind_ok_elim k; have ⟨hCurV, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨totSh, a, h, k⟩ := bind_ok_elim k; have ⟨hTotV, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hCurLeTotB, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hBurnLeCurB, _⟩ := UserSecurity.require_ok_elim h; subst a
  obtain ⟨payout, sM, hMul, k⟩ := bind_ok_elim k
  have qMul := (cfs_mulDiv64 (R := fun _ => False) burnSh ins totSh).2 sE payout sM (by omega) hSpEHi hMul
  have hCpiM : sM.cpiHandler = defaultCpiHandler := qMul.1.trans hCpiE
  have hSpMHi : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans qMul.2.2.1 hSpEHi
  have hSpMLo : 1024 ≤ sM.stackSp.toNat := by have := qMul.2.2.2.1; omega
  have hMemM : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = s.mem x := fun x hx => (qMul.2.2.2.2 x hx id).trans (hMemE x hx)
  obtain ⟨_, p1, hp1_ok, k⟩ := bind_ok_elim k; have hp1 := UserSecurity.storeU64_ok_pure hp1_ok
  obtain ⟨_, p2, hp2_ok, k⟩ := bind_ok_elim k; have ⟨_, hp2⟩ := UserSecurity.subU64At_ok_pure hp2_ok
  have hMktOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr mkt) = LeanSVM.Verify.readPubkey s progId := readPubkey_eq_of_user hMktOwnU
  have hRecOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr receipt) = LeanSVM.Verify.readPubkey s progId := readPubkey_eq_of_user hRecOwnU
  have hRecMag : s.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE := by
    rwa [show InsOff.magic = 0 from rfl, u64_add_0]
  have hPidNeSpl := hProgNeSpl n dex ix progId hP0
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDD := ChainOpSplSwaps.dataPtr_toNat (a := dex) (by omega)
  have hMD := ChainOpSplSwaps.dataPtr_toNat (a := mkt) (by omega)
  have hRD := ChainOpSplSwaps.dataPtr_toNat (a := receipt) (by omega)
  have hDNeM : dex ≠ mkt := fun h => by subst h; rw [hDexLen] at hMktLen; exact absurd hMktLen (by decide)
  have hDNeR : dex ≠ receipt := fun h => by subst h; rw [hDexLen] at hRecLen; exact absurd hRecLen (by decide)
  have hMNeR : mkt ≠ receipt := fun h => by subst h; rw [hMktLen] at hRecLen; exact absurd hRecLen (by decide)
  have hDSz : DexOff.size.toNat = 208 := rfl; have hMSz : MktOff.size.toNat = 416 := rfl; have hRSz : InsOff.size.toNat = 88 := rfl
  have hD160 : (AccountView.dataPtr dex).toNat + DexOff.vaultBalance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.vaultBalance.toNat = 160 := rfl; omega
  have hD176 : (AccountView.dataPtr dex).toNat + DexOff.totalInsurance.toNat + 8 < 2 ^ 64 := by rw [hDD]; rw [hDexLen] at hDexHi; have : DexOff.totalInsurance.toNat = 176 := rfl; omega
  have hM224 : (AccountView.dataPtr mkt).toNat + MktOff.insurance.toNat + 8 < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.insurance.toNat = 224 := rfl; omega
  have hM248 : (AccountView.dataPtr mkt).toNat + MktOff.totalInsShares.toNat + 8 < 2 ^ 64 := by rw [hMD]; rw [hMktLen] at hMktHi; have : MktOff.totalInsShares.toNat = 248 := rfl; omega
  have hR80 : (AccountView.dataPtr receipt).toNat + InsOff.shares.toNat + 8 < 2 ^ 64 := by rw [hRD]; rw [hRecLen] at hRecHi; have : InsOff.shares.toNat = 80 := rfl; omega
  have hM248p : (AccountView.dataPtr mkt + MktOff.totalInsShares).toNat = mkt.toNat + 88 + 248 := by rw [u64_add_toNat_noWrap (by omega), hMD]; rfl
  have hM224p : (AccountView.dataPtr mkt + MktOff.insurance).toNat = mkt.toNat + 88 + 224 := by rw [u64_add_toNat_noWrap (by omega), hMD]; rfl
  have hR80p : (AccountView.dataPtr receipt + InsOff.shares).toNat = receipt.toNat + 88 + 80 := by rw [u64_add_toNat_noWrap (by omega), hRD]; rfl
  have hR48p : (AccountView.dataPtr receipt + InsOff.market).toNat = receipt.toNat + 88 + 48 := by rw [u64_add_toNat_noWrap (by rw [hRD]; rw [hRecLen] at hRecHi; have : InsOff.market.toNat = 48 := rfl; omega), hRD]; rfl
  have h8c : (8 : UInt64).toNat = 8 := rfl
  have hOutU64 : ∀ (st : SvmState) (b off v x : UInt64), b.toNat + off.toNat + 8 < 2 ^ 64 →
      ¬ inSpanNat (b + off) 8 x → (st.writeU64 (b + off) v).mem x = st.mem x := fun st b off v x hNW hNot =>
    UserSecurity.mem_writeU64_outside_pure st (b + off) x v (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by intro ⟨h1, h2⟩; exact hNot ⟨h1, h2⟩)
  have hDataDisjOff : ∀ {a b : AccountView} {sa sb : UInt64}, UserSecurity.AccInTx n dex s a → UserSecurity.AccInTx n dex s b →
      s.mem a = ABI.nonDupMarker → s.mem b = ABI.nonDupMarker → a ≠ b →
      s.readU64 (a + ABI.accDataLenOffset) = sa → s.readU64 (b + ABI.accDataLenOffset) = sb →
      ∀ (oa la ob lb : UInt64), oa.toNat + la.toNat ≤ sa.toNat → ob.toNat + lb.toNat ≤ sb.toNat →
      ∀ x, inSpanNat (AccountView.dataPtr a + oa) la.toNat x → ¬ inSpanNat (AccountView.dataPtr b + ob) lb.toNat x :=
    fun {a b sa sb} ha hb nda ndb hne hsa hsb oa la ob lb hfa hfb x hxa hxb => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb
      have hAD := ChainOpSplSwaps.dataPtr_toNat (a := a) (by omega); have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega)
      rw [hsa] at hAHi; rw [hsb] at hBHi
      have hAO := u64_add_toNat_noWrap (a := AccountView.dataPtr a) (b := oa) (by rw [hAD]; omega)
      have hBO := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := ob) (by rw [hBD]; omega)
      unfold inSpanNat at hxa hxb; rw [hAO, hAD] at hxa; rw [hBO, hBD] at hxb
      rcases wf_disj_slots hWf hP0 ha hb nda ndb hne with d | d
      · rw [hsa] at d; omega
      · rw [hsb] at d; omega
  have hNotSpanOfNe : ∀ {a b : AccountView}, UserSecurity.AccInTx n dex s a → UserSecurity.AccInTx n dex s b →
      s.mem a = ABI.nonDupMarker → s.mem b = ABI.nonDupMarker → a ≠ b →
      ∀ (x : UInt64), a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 →
      ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240) :=
    fun ha hb nda ndb hne x hx1 hx2 ⟨hb1, hb2⟩ => by rcases wf_disj_slots hWf hP0 ha hb nda ndb hne with d | d <;> omega
  -- `curSh` and `totSh` match `s`
  have hCurEq : curSh = s.readU64 (AccountView.dataPtr receipt + InsOff.shares) := by
    rw [hCurV]; exact readU64_eq_of_memEqRange (by rw [hR80p]; rw [hRecLen] at hRecHi; omega) fun x hx =>
      hMemE x (by unfold inSpan at hx; rw [hR80p] at hx; omega)
  have hTotEq : totSh = s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) := by
    rw [hTotV]; exact readU64_eq_of_memEqRange (by rw [hM248p]; rw [hMktLen] at hMktHi; omega) fun x hx =>
      hMemE x (by unfold inSpan at hx; rw [hM248p] at hx; omega)
  have hCurLeTot : (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat := by
    rw [← hCurEq, ← hTotEq]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
  have hBurnLeCur : burnSh.toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat := by
    rw [← hCurEq]; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
  -- Values on `p2`:
  have hP1Tot : p1.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) = s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) :=
    readU64_eq_of_memEqRange (by rw [hM248p]; rw [hMktLen] at hMktHi; omega) fun x hx => by
      have hIn248 : inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x := by unfold inSpan at hx; exact hx
      rw [hp1, hOutU64 _ _ _ _ x hR80 (hDataDisjOff hRMkt hRRec ndMkt ndRec hMNeR hMktLen hRecLen MktOff.totalInsShares 8 InsOff.shares 8 (by decide) (by decide) x hIn248)]
      exact hMemM x (by unfold inSpan at hx; rw [hM248p] at hx; omega)
  have hP2Tot : (p2.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat =
      (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat - burnSh.toNat := by
    rw [hp2, SvmState.readU64_writeU64_same, hP1Tot, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  have hP2RecSh : (p2.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat =
      (s.readU64 (AccountView.dataPtr receipt + InsOff.shares)).toNat - burnSh.toNat := by
    have hEq1 : p2.readU64 (AccountView.dataPtr receipt + InsOff.shares) = p1.readU64 (AccountView.dataPtr receipt + InsOff.shares) :=
      readU64_eq_of_memEqRange (by rw [hR80p]; rw [hRecLen] at hRecHi; omega) fun x hx => by
        have hIn80 : inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8 x := by unfold inSpan at hx; exact hx
        rw [hp2, hOutU64 _ _ _ _ x hM248 (hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen InsOff.shares 8 MktOff.totalInsShares 8 (by decide) (by decide) x hIn80)]
    rw [hEq1, hp1, SvmState.readU64_writeU64_same, hCurEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBurnLeCur)]
  have hP2Out : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr receipt + InsOff.shares) 8 x →
      ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x → p2.mem x = s.mem x := fun x hxLo h1 h2 => by
    rw [hp2, hOutU64 _ _ _ _ x hM248 h2, hp1, hOutU64 _ _ _ _ x hR80 h1, hMemM x hxLo]
  have hP2RMag : p2.readU32 (AccountView.dataPtr receipt + InsOff.magic) = MAGIC_INSURANCE := by
    rw [← hRecMag]
    exact ChainOpSplSwaps.readU32_eq_of_mem_agree (by rw [show InsOff.magic = 0 from rfl, u64_add_0, hRD]; rw [hRecLen] at hRecHi; omega)
      (by rw [show InsOff.magic = 0 from rfl, u64_add_0, hRD]; rw [hRecLen] at hRecHi; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [show InsOff.magic = 0 from rfl, u64_add_0] at hx
        have hInR0 : inSpanNat (AccountView.dataPtr receipt + 0) 4 x := by rwa [u64_add_0]
        exact hP2Out x (by rw [hRD] at hx; omega) (by unfold inSpanNat; rw [hR80p, hRD] at *; omega)
          (hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen 0 4 MktOff.totalInsShares 8 (by decide) (by decide) x hInR0)
  have hP2RMkt : LeanSVM.Verify.readPubkey p2 (AccountView.dataPtr receipt + InsOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    rw [← hMktRec.symm]
    exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) fun x _ hx =>
      hP2Out x (by unfold inSpanNat at hx; rw [hR48p] at hx; omega)
        (by unfold inSpanNat at hx ⊢; rw [hR48p] at hx; rw [hR80p]; omega)
        (hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen InsOff.market 32 MktOff.totalInsShares 8 (by decide) (by decide) x hx)
  have hFitOf : ∀ {b : AccountView} {sb off : UInt64} {x : UInt64}, (AccountView.dataPtr b).toNat + sb.toNat < 2 ^ 64 →
      off.toNat + 8 ≤ sb.toNat → ¬ inSpanNat (AccountView.dataPtr b) sb.toNat x → ¬ inSpanNat (AccountView.dataPtr b + off) 8 x :=
    fun {b sb off x} hNW hf hNot hin => hNot (by have hbo := u64_add_toNat_noWrap (a := AccountView.dataPtr b) (b := off) (by omega); unfold inSpanNat at hin ⊢; rw [hbo] at hin; omega)
  by_cases hPay : payout > 0
  · simp only [hPay, ↓reduceIte] at k
    obtain ⟨_, p3, hp3_ok, k⟩ := bind_ok_elim k; have ⟨_, hp3⟩ := UserSecurity.subU64At_ok_pure hp3_ok
    obtain ⟨_, p4, hp4_ok, k⟩ := bind_ok_elim k; have ⟨_, hp4⟩ := UserSecurity.subU64At_ok_pure hp4_ok
    obtain ⟨_, p5, hp5_ok, k⟩ := bind_ok_elim k; have ⟨_, hp5⟩ := UserSecurity.subU64At_ok_pure hp5_ok
    obtain ⟨dec, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
    obtain ⟨bump, a, h, hX⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
    have hP5Out2 : ∀ x, ¬ inSpanNat (AccountView.dataPtr mkt + MktOff.insurance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.totalInsurance) 8 x →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x → p5.mem x = p2.mem x := fun x h1 h2 h3 => by
      rw [hp5, hOutU64 _ _ _ _ x hD160 h3, hp4, hOutU64 _ _ _ _ x hD176 h2, hp3, hOutU64 _ _ _ _ x hM224 h1]
    have hP5OutS : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr receipt) InsOff.size.toNat x → p5.mem x = s.mem x := fun x hxLo hND hNM hNR => by
      rw [hP5Out2 x (hFitOf (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)
          (hFitOf (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)
          (hFitOf (by rw [hDD]; rw [hDexLen] at hDexHi; omega) (by decide) hND)]
      exact hP2Out x hxLo (hFitOf (by rw [hRD]; rw [hRecLen] at hRecHi; omega) (by decide) hNR)
        (hFitOf (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)
    have hP5Hdr : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        ∀ x, inSpanNat a 88 x → p5.mem x = s.mem x := fun a ha nda x hx => by
      have ⟨hALo, _⟩ := (hWf n dex ix progId hP0).1 a ha nda
      have hNotD : ∀ {b : AccountView} {sb : UInt64}, UserSecurity.AccInTx n dex s b → s.mem b = ABI.nonDupMarker →
          s.readU64 (b + ABI.accDataLenOffset) = sb → ¬ inSpanNat (AccountView.dataPtr b) sb.toNat x := fun {b sb} hb ndb hsb hin => by
        have ⟨_, hBHi⟩ := (hWf n dex ix progId hP0).1 b hb ndb
        have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega); unfold inSpanNat at hx hin; rw [hBD] at hin
        by_cases heq : a = b
        · subst heq; omega
        · rcases wf_disj_slots hWf hP0 ha hb nda ndb heq with d | d
          · omega
          · rw [hsb] at d; omega
      exact hP5OutS x (by unfold inSpanNat at hx; omega) (hNotD hRDex ndDex hDexLen) (hNotD hRMkt ndMkt hMktLen) (hNotD hRRec ndRec hRecLen)
    have hP5Key : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey p5 (AccountView.keyPtr a) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have hK8 := ChainOpSplSwaps.keyPtr_toNat (a := a) (by omega)
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hK8]; omega) (by rw [hK8]; omega) fun x _ hx =>
        hP5Hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hK8] at hx; omega)
    have hP5Own : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        LeanSVM.Verify.readPubkey p5 (AccountView.ownerPtr a) = LeanSVM.Verify.readPubkey s (AccountView.ownerPtr a) := fun a ha nda => by
      have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have hO40 := ChainOpSplSwaps.ownerPtr_toNat (a := a) (by omega)
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hO40]; omega) (by rw [hO40]; omega) fun x _ hx =>
        hP5Hdr a ha nda x (by unfold inSpanNat at hx ⊢; rw [hO40] at hx; omega)
    have hP5Len : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
        p5.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha nda => by
      have ⟨_, hAHi⟩ := (hWf n dex ix progId hP0).1 a ha nda; have h80c : ABI.accDataLenOffset.toNat = 80 := rfl
      have h80 := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx =>
        hP5Hdr a ha nda x (by unfold inSpan at hx; unfold inSpanNat; rw [h80] at hx; omega)
    have hCpi5 : p5.cpiHandler = defaultCpiHandler := by rw [hp5, writeU64_cpiHandler, hp4, writeU64_cpiHandler, hp3, writeU64_cpiHandler, hp2, writeU64_cpiHandler, hp1, writeU64_cpiHandler, hCpiM]
    have hSp5 : p5.stackSp = sM.stackSp := by rw [hp5, writeU64_stackSp, hp4, writeU64_stackSp, hp3, writeU64_stackSp, hp2, writeU64_stackSp, hp1, writeU64_stackSp]
    have hDK := ChainOpSplSwaps.keyPtr_toNat (a := dex) (by omega)
    have hGen := defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda payout dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by rw [hSp5]; omega) (by rw [hSp5]; exact hSpMHi)
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
      (by rw [hDK]; omega) (by rw [hDK]; omega) ((hP5Key tokProg hRTok ndTok).trans hTokKey) hX
    have ⟨hVpOwnPost, hDTOwnPost⟩ := defaultCpi_tokenTransferCheckedSigned_post_owners tokProg vaultPda mint destTok vaultPda payout dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump p5 s' hCpi5 (by rw [hSp5]; omega) (by rw [hSp5]; exact hSpMHi)
      hTokLo (by omega) hVpLo (by omega) hMintLo (by omega) hDTLo (by omega) hVpLo (by omega)
      ((hP5Key tokProg hRTok ndTok).trans hTokKey)
      (fun hne => by rw [hP5Len vaultPda hRVp ndVp, hP5Len destTok hRDT ndDT]; exact (wf_disj_slots hWf hP0 hRVp hRDT ndVp ndDT hne).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hX
    have hVpOwnPre : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId := (hP5Own vaultPda hRVp ndVp).symm.trans hGen.2.2.2.1
    have hDTOwnPre : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId := (hP5Own destTok hRDT ndDT).symm.trans hGen.2.2.2.2.1
    have hMNeVp : mkt ≠ vaultPda := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hVpOwnPre))
    have hMNeDT : mkt ≠ destTok := fun h => hPidNeSpl (hMktOwn.symm.trans (by rw [h]; exact hDTOwnPre))
    have hRNeVp : receipt ≠ vaultPda := fun h => hPidNeSpl (hRecOwn.symm.trans (by rw [h]; exact hVpOwnPre))
    have hRNeDT : receipt ≠ destTok := fun h => hPidNeSpl (hRecOwn.symm.trans (by rw [h]; exact hDTOwnPre))
    have hEqP2OnMkt248 : s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) = p2.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares) :=
      readU64_eq_of_memEqRange (by rw [hM248p]; rw [hMktLen] at hMktHi; omega) fun x hx => by
        have hIn248 : inSpanNat (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 x := by unfold inSpan at hx; exact hx
        rw [hGen.2.2.2.2.2.2.1 x (by unfold inSpan at hx; rw [hM248p] at hx; omega)
          (fun hin => by unfold inSpan at hx; rw [hM248p] at hx; unfold inSpanNat at hin; exact hNotSpanOfNe hRMkt hRVp ndMkt ndVp hMNeVp x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩)
          (fun hin => by unfold inSpan at hx; rw [hM248p] at hx; unfold inSpanNat at hin; exact hNotSpanOfNe hRMkt hRDT ndMkt ndDT hMNeDT x (by omega) (by rw [hMktLen]; omega) ⟨by omega, by omega⟩)]
        exact hP5Out2 x (fun hin => by unfold inSpanNat at hIn248 hin; rw [hM248p] at hIn248; rw [hM224p] at hin; omega)
          (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.totalInsurance 8 (by decide) (by decide) x hIn248)
          (hDataDisjOff hRMkt hRDex ndMkt ndDex hDNeM.symm hMktLen hDexLen MktOff.totalInsShares 8 DexOff.vaultBalance 8 (by decide) (by decide) x hIn248)
    have hEqP2OnRec : ∀ x, inSpanNat (AccountView.dataPtr receipt) 88 x → s'.mem x = p2.mem x := fun x hx => by
      have hInR0 : inSpanNat (AccountView.dataPtr receipt + 0) 88 x := by rwa [u64_add_0]
      rw [hGen.2.2.2.2.2.2.1 x (by unfold inSpanNat at hx; rw [hRD] at hx; omega)
        (fun hin => by unfold inSpanNat at hx hin; rw [hRD] at hx; exact hNotSpanOfNe hRRec hRVp ndRec ndVp hRNeVp x (by omega) (by rw [hRecLen]; omega) ⟨by omega, by omega⟩)
        (fun hin => by unfold inSpanNat at hx hin; rw [hRD] at hx; exact hNotSpanOfNe hRRec hRDT ndRec ndDT hRNeDT x (by omega) (by rw [hRecLen]; omega) ⟨by omega, by omega⟩)]
      exact hP5Out2 x
        (hDataDisjOff hRRec hRMkt ndRec ndMkt hMNeR.symm hRecLen hMktLen 0 InsOff.size MktOff.insurance 8 (by decide) (by decide) x hInR0)
        (hDataDisjOff hRRec hRDex ndRec ndDex hDNeR.symm hRecLen hDexLen 0 InsOff.size DexOff.totalInsurance 8 (by decide) (by decide) x hInR0)
        (hDataDisjOff hRRec hRDex ndRec ndDex hDNeR.symm hRecLen hDexLen 0 InsOff.size DexOff.vaultBalance 8 (by decide) (by decide) x hInR0)
    refine ⟨n, dex, mkt, receipt, lp, destTok, vaultPda, ix, progId, burnSh,
      hP0, hRDex, hRMkt, hRRec, hRLp, hRDT, hRVp, ndDex, ndMkt, ndRec, ndLp, ndDT, ndVp,
      hLpSig, hMWrt, hRWrt, hDexLen, hMktLen, hRecLen, hRecOwn, hRecMag, hLpOwn.symm, hMktRec.symm,
      hBurnLeCur, hCurLeTot, by rw [hEqP2OnMkt248, hP2Tot], ?_, ?_, ?_,
      Or.inr ⟨hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, fun x hxLo hND hNM hNR hNVp hNDT => by
        rw [hGen.2.2.2.2.2.2.1 x hxLo hNVp hNDT, hP5OutS x hxLo hND hNM hNR]⟩⟩
    · rw [← hP2RMag]
      exact ChainOpSplSwaps.readU32_eq_of_mem_agree (by rw [show InsOff.magic = 0 from rfl, u64_add_0, hRD]; rw [hRecLen] at hRecHi; omega)
        (by rw [show InsOff.magic = 0 from rfl, u64_add_0, hRD]; rw [hRecLen] at hRecHi; omega) fun x _ hx =>
          hEqP2OnRec x (by unfold inSpanNat at hx ⊢; rw [show InsOff.magic = 0 from rfl, u64_add_0] at hx; omega)
    · rw [← hP2RMkt]
      exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) (by rw [hR48p]; rw [hRecLen] at hRecHi; omega) fun x _ hx =>
        hEqP2OnRec x (by unfold inSpanNat at hx ⊢; rw [hR48p] at hx; rw [hRD]; omega)
    · rw [← hP2RecSh]
      exact congrArg UInt64.toNat <| readU64_eq_of_memEqRange (by rw [hR80p]; rw [hRecLen] at hRecHi; omega) fun x hx =>
        hEqP2OnRec x (by unfold inSpan at hx; unfold inSpanNat; rw [hR80p] at hx; rw [hRD]; omega)
  · simp only [hPay, ↓reduceIte] at k; cases k
    exact ⟨n, dex, mkt, receipt, lp, destTok, vaultPda, ix, progId, burnSh,
      hP0, hRDex, hRMkt, hRRec, hRLp, hRDT, hRVp, ndDex, ndMkt, ndRec, ndLp, ndDT, ndVp,
      hLpSig, hMWrt, hRWrt, hDexLen, hMktLen, hRecLen, hRecOwn, hRecMag, hLpOwn.symm, hMktRec.symm,
      hBurnLeCur, hCurLeTot, hP2Tot, hP2RMag, hP2RMkt, hP2RecSh,
      Or.inl fun x hxLo _ hNM hNR => hP2Out x hxLo
        (hFitOf (by rw [hRD]; rw [hRecLen] at hRecHi; omega) (by decide) hNR)
        (hFitOf (by rw [hMD]; rw [hMktLen] at hMktHi; omega) (by decide) hNM)⟩

/-- **Op 9 (`WithdrawInsurance`) preserves `ChainReceiptsBounded` AND PROVES `0 < chainMktTotalInsShares c' mKey`
    WITH ZERO `hPosShares` HYPOTHESIS!** -/
theorem targetTx_op9_receiptsBounded_and_posShares
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hBnd : ChainReceiptsBounded df mKey c)
    (hRecPos : 0 < chainInsReceiptShares c rKey)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) ∧
    0 < chainMktTotalInsShares (commitTx c metas signers sPost) mKey := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, lp, destTok, vaultPda, ixS, progPtr, burnSh, h0,
    hRD, hRM, hRR, hRL, hRDT, hRV, ndD, ndM, ndR, ndL, ndDT, ndV,
    hLpSig, hMWrt, hRWrt, hDLen, hMLen, hRLen, hRecOwn, hRecMag, hRecOwnKey, hRecMktKey,
    hBurnLeCur, hCurLeTot, hMShPost, hRMagPost, hRMktPost, hRShPost, hFrOrCpi⟩ :=
    op9_shares_spec hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf
      (fun _ _ _ _ hP0 => by rw [parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0]; exact df.percProgNeSpl) hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jr, hjr, rfl, hndR⟩ := sIdx hB h0 hRR ndR
  obtain ⟨jl, hjl, rfl, hndL⟩ := sIdx hB h0 hRL ndL
  obtain ⟨jdt, hjdt, rfl, hndDT⟩ := sIdx hB h0 hRDT ndDT
  obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧
       ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x) →
      sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 => by
    rcases hFrOrCpi with hNo | ⟨hVpO, hDTO, _, _, hCpiFr⟩
    · exact hNo x hLo h1 h2 h3
    · have ⟨hNV, hNDT⟩ := h4 hVpO hDTO; exact hCpiFr x hLo h1 h2 h3 hNV hNDT
  have hPercTokDisj : ∀ {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj),
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId →
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x := fun hj hnd hOwn x h1 h2 hVpO hDTO =>
    have hO := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans hOwn
    ⟨(slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans hVpO)) hnd hndV x h1 h2).2.2.1,
     (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans hDTO)) hnd hndDT x h1 h2).2.2.1⟩
  have hHdrOfPerc : ∀ {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj),
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun {j} hj hnd hOwn => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
      have hb := hNB.1 x hx
      exact hFrame5 x hb.1
        (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
        (if h : j = jm then by subst h; rw [← hMSz]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
        (if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1
         else by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at hD; exact hD)
        (hPercTokDisj hj hnd hOwn x (by omega) (by omega))
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hUnchOfPerc : ∀ {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj),
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId → j ≠ jd → j ≠ jm → j ≠ jr →
      SlotUnch c metas signers ix df.percProgId sPost j hj := fun hj hnd hOwn hND hNM hNR => by
    refine ⟨hHdrOfPerc hj hnd hOwn, fun x hx => ?_⟩
    have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx
    exact hFrame5 x hb.1
      (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd hND hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD)
      (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNM hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD)
      (by have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr hNR hnd hndR x (by omega) (by omega)).1; rw [hRSz] at hD; exact hD)
      (hPercTokDisj hj hnd hOwn x (by omega) (by omega))
  -- Also header unchanged whenever post-owner = `df.percProgId`!
  have hOwnPreOfPost : ∀ {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj) {k : Pubkey},
      (metas[j]'hj).key = k →
      (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).owner = df.percProgId →
      (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId ∧ SlotHdrUnch c metas signers ix df.percProgId sPost j := fun {j} hj hnd {k} hkj hOwnPost => by
    unfold readChainAcctFromSlot at hOwnPost; dsimp only at hOwnPost
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hHdrJ : SlotHdrUnch c metas signers ix df.percProgId sPost j := by
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := hNB.1 x hx
        have hND : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x := by
          by_cases h : j = jd
          · subst h; rw [← hDSz]; exact hb.2.2.2.1
          · have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd h hnd hndD x (by omega) (by omega)).1; rw [hDSz] at hD; exact hD
        have hNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x := by
          by_cases h : j = jm
          · subst h; rw [← hMSz]; exact hb.2.2.2.1
          · have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm h hnd hndM x (by omega) (by omega)).1; rw [hMSz] at hD; exact hD
        have hNR : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x := by
          by_cases h : j = jr
          · subst h; rw [← hRSz]; exact hb.2.2.2.1
          · have hD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjr h hnd hndR x (by omega) (by omega)).1; rw [hRSz] at hD; exact hD
        rcases hFrOrCpi with hNo | ⟨_, _, hVpP, hDTP, hCpiFr⟩
        · exact hNo x hb.1 hND hNM hNR
        · exact hCpiFr x hb.1 hND hNM hNR
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => by subst h; exact absurd (hOwnPost.symm.trans hVpP) df.percProgNeSpl) hnd hndV x (by omega) (by omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjdt (fun h => by subst h; exact absurd (hOwnPost.symm.trans hDTP) df.percProgNeSpl) hnd hndDT x (by omega) (by omega)).2.2.1
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    have hO40 := ChainOpSplSwaps.ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have hPreOwn : (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId := by
      rw [← hI.2.2.2.2.1]
      exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
        (by rw [hO40]; omega) (by rw [hO40]; omega) fun x _ hx => hHdrJ.1 x hx).symm.trans hOwnPost
    exact ⟨hPreOwn, hHdrJ⟩
  have hPercUnchK : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe3 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have ⟨hND, hNM, hNR⟩ := hNe3 j hj hkj
      have hU := hUnchOfPerc hj hnd (by rw [hOr]; exact hOwn) hND hNM hNR
      exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hOr]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  -- User's watched receipt `rKey` is distinct from `jr` because `u ∉ signers`!
  have hRecNeUser : (metas[jr]'hjr).key ≠ rKey := fun hEq => by
    obtain ⟨rA, hRAcc, _, hRSz0, _, hROwner, _⟩ := hInv.2.2.2.1
    have hOr : c.acctOrEmpty (metas[jr]'hjr).key = rA := by unfold Chain.acctOrEmpty; rw [hEq, hRAcc]
    have hIl := slotInfo c metas signers ix df.percProgId hB hjl hndL
    have hPreROwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjr hndR InsOff.owner.toNat (by rw [hOr, hRSz0]; decide)
    rw [hOr, show UInt64.ofNat InsOff.owner.toNat = InsOff.owner from rfl] at hPreROwn
    have hEqU : (metas[jl]'hjl).key = u := by rw [← hIl.2.2.2.1, ← hRecOwnKey, hPreROwn]; exact hROwner
    exact hNotSig (hEqU ▸ hIl.2.2.2.2.2.2.2.1.mp hLpSig)
  have hUserRecUnch : ChainInsReceiptOk df u mKey rKey (commitTx c metas signers sPost) ∧
      chainInsReceiptShares (commitTx c metas signers sPost) rKey = chainInsReceiptShares c rKey :=
    chainInsReceipt_of_unchanged hInv.2.2.2.1 fun old hOld => by
      obtain ⟨rA, hRAcc, hROwn, hRSz0, _⟩ := hInv.2.2.2.1; rw [hRAcc] at hOld; cases hOld
      exact hPercUnchK rKey old hRAcc hROwn fun j hj hkj =>
        ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hRAcc, hRSz0] at hDSz; exact absurd hDSz (by decide),
         fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hkj, hRAcc, hRSz0] at hMSz; exact absurd hMSz (by decide),
         fun h => by subst h; exact hRecNeUser hkj⟩
  -- Now prove `ChainReceiptsBounded df mKey c'`, from which `0 < chainMktTotalInsShares c' mKey` follows IMMEDIATELY!
  have hBndPost : ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
    have hRecOwnC : (c.acctOrEmpty (metas[jr]'hjr).key).owner = df.percProgId := by
      rw [← (slotInfo c metas signers ix df.percProgId hB hjr hndR).2.2.2.2.1]
      exact hRecOwn.trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)
    by_cases hHitM : (metas[jm]'hjm).key = mKey
    · -- Case 1: withdrawing from watched market `mKey`!
      obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hInv.2.2.1
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
      have hMWrtM : metaIsWritable metas mKey = true := by
        rw [← hHitM]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjm hndM hMWrt
      obtain ⟨mA', hM'Acc, _, _, _, _, _, _, hM'U64, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm hjm hHitM hndM hMWrtM
          (hHdrOfPerc hjm hndM (by rw [hOrM]; exact hMOwn)).1 (hHdrOfPerc hjm hndM (by rw [hOrM]; exact hMOwn)).2
      have hPreMSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
      rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreMSh
      have hMktPostSub : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey - burnSh.toNat := by
        unfold chainMktTotalInsShares Chain.acctOrEmpty
        rw [hM'Acc, hMAcc, hM'U64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
            show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl, hMShPost, hPreMSh]
      -- Burning receipt `rBurn := (metas[jr]'hjr).key`
      have hRC_ex : ∃ rOld, c.accts (metas[jr]'hjr).key = some rOld ∧ rOld.owner = df.percProgId ∧ rOld.data.size = InsOff.size.toNat := by
        cases hC : c.accts (metas[jr]'hjr).key with
        | none => have hE : (c.acctOrEmpty (metas[jr]'hjr).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
                  rw [hRSz] at hE; exact absurd hE (by decide)
        | some rOld =>
          have hOr : c.acctOrEmpty (metas[jr]'hjr).key = rOld := by unfold Chain.acctOrEmpty; rw [hC]
          exact ⟨rOld, rfl, hOr ▸ hRecOwnC, hOr ▸ hRSz⟩
      obtain ⟨rOld, hROldAcc, hROldOwn, hROldSz⟩ := hRC_ex
      have hRWrtM : metaIsWritable metas (metas[jr]'hjr).key = true :=
        metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjr hndR hRWrt
      obtain ⟨rNew, hRNewAcc, _, _, _, _, _, _, hRNewU64, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[jr]'hjr).key rOld hB hROldAcc jr hjr rfl hndR hRWrtM
          (hHdrOfPerc hjr hndR hRecOwnC).1 (hHdrOfPerc hjr hndR hRecOwnC).2
      have hOrR : c.acctOrEmpty (metas[jr]'hjr).key = rOld := by unfold Chain.acctOrEmpty; rw [hROldAcc]
      have hPreRMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjr hndR InsOff.magic.toNat (by rw [hOrR, hROldSz]; decide)
      have hPreRMkt := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjr hndR InsOff.market.toNat (by rw [hOrR, hROldSz]; decide)
      have hPreRSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjr hndR InsOff.shares.toNat (by rw [hOrR, hROldSz]; decide)
      rw [hOrR, show UInt64.ofNat InsOff.magic.toNat = InsOff.magic from rfl] at hPreRMag
      rw [hOrR, show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl] at hPreRMkt
      rw [hOrR, show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl] at hPreRSh
      have hOldLive : isLiveInsReceipt df mKey rOld :=
        ⟨hROldOwn, hROldSz, hPreRMag.symm.trans hRecMag,
         by rw [← hPreRMkt, hRecMktKey, (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1, hHitM]⟩
      let rBurn := (metas[jr]'hjr).key
      have hAtBurn : chainInsReceiptShares (commitTx c metas signers sPost) rBurn = chainInsReceiptShares c rBurn - burnSh.toNat := by
        unfold chainInsReceiptShares Chain.acctOrEmpty
        rw [hRNewAcc, hROldAcc, hRNewU64 InsOff.shares.toNat (by rw [hROldSz]; decide),
            show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl, hRShPost, hPreRSh]
      have hBurnLeR : burnSh.toNat ≤ chainInsReceiptShares c rBurn := by
        unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hROldAcc, ← hPreRSh]; exact hBurnLeCur
      obtain ⟨S, hNd, hMemIff, hSumLe⟩ := receiptsBounded_filter_live hBnd
      have hInS : rBurn ∈ S := (hMemIff rBurn).mpr ⟨rOld, hROldAcc, hOldLive⟩
      refine ⟨S, hNd, ?_, ?_⟩
      · intro k a' hA' hL'
        by_cases hkr : k = rBurn
        · subst hkr; exact hInS
        · by_cases hWrt : metaIsWritable metas k = true
          · obtain ⟨j, hj, hkj, hnd, hCom⟩ := commitTx_writable_slot c metas signers sPost hWrt
            rw [hCom] at hA'; cases hA'
            have ⟨hPreOwn, hHdrJ⟩ := hOwnPreOfPost hj hnd hkj hL'.1
            have hND : j ≠ jd := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hHdrJ.2 (by rw [hDSz]; decide))
            have hNM : j ≠ jm := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hHdrJ.2 (by rw [hMSz]; decide))
            have hNR : j ≠ jr := fun h => by subst h; exact hkr hkj.symm
            obtain ⟨a, hA, hL, _⟩ := slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd (hUnchOfPerc hj hnd hPreOwn hND hNM hNR) hL'
            exact (hMemIff k).mpr ⟨a, hA, hL⟩
          · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
            rw [hRO] at hA'; exact (hMemIff k).mpr ⟨a', hA', hL'⟩
      · have hOtherSh : ∀ k ∈ S, k ≠ rBurn → chainInsReceiptShares (commitTx c metas signers sPost) k = chainInsReceiptShares c k := fun k hk hne => by
          obtain ⟨a, hA, hL⟩ := (hMemIff k).mp hk
          obtain ⟨a', hA', _, hD'⟩ := hPercUnchK k a hA hL.1 fun j hj hkj =>
            ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hA, hL.2.1] at hDSz; exact absurd hDSz (by decide),
             fun h => by subst h; unfold Chain.acctOrEmpty at hMSz; rw [hkj, hA, hL.2.1] at hMSz; exact absurd hMSz (by decide),
             fun h => by subst h; exact hne hkj.symm⟩
          unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hA', hA, hD']
        have hSub := list_sum_update_sub (fun k => chainInsReceiptShares c k)
          (fun k => chainInsReceiptShares (commitTx c metas signers sPost) k) hNd hInS hBurnLeR hOtherSh hAtBurn
        rw [hMktPostSub]; omega
    · -- Case 2: withdrawing from a DIFFERENT market `(metas[jm]'hjm).key ≠ mKey`!
      have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
        obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hInv.2.2.1
        exact mktTotalInsShares_eq_of_unch hMAcc <| hPercUnchK mKey mA hMAcc hMOwn fun j hj hkj =>
          ⟨fun h => by subst h; unfold Chain.acctOrEmpty at hDSz; rw [hkj, hMAcc, hMSz0] at hDSz; exact absurd hDSz (by decide),
           fun h => by subst h; exact hHitM hkj,
           fun h => by subst h; unfold Chain.acctOrEmpty at hRSz; rw [hkj, hMAcc, hMSz0] at hRSz; exact absurd hRSz (by decide)⟩
      refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
      have ⟨hPreOwn, hHdrJ⟩ := hOwnPreOfPost hj hnd hkj hL'.1
      by_cases hD : j = jd; · subst hD; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hHdrJ.2 (by rw [hDSz]; decide))
      by_cases hM : j = jm; · subst hM; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hHdrJ.2 (by rw [hMSz]; decide))
      by_cases hR : j = jr
      · subst hR
        have hIr := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPDr := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = InsOff.size.toNat := by
          have hSz := hL'.2.1; unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [LeanSVM.Verify.readByteArray_size] at hSz
        have hMktRead : LeanSVM.Verify.byteArrayReadPubkey (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data InsOff.market.toNat =
            (metas[jm]'hjm).key := by
          unfold readChainAcctFromSlot; dsimp only
          rw [LeanSVM.Verify.byteArrayReadPubkey_readByteArray sPost _ _ InsOff.market.toNat (by rw [hLenEq]; decide)
              (by rw [hPDr, hLenEq]; rw [hRSz] at hIr; have : InsOff.size.toNat = 88 := rfl; omega),
              show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl, hRMktPost,
              (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.1]
        exact absurd (hMktRead.symm.trans hL'.2.2.2) hHitM
      · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd (hUnchOfPerc hj hnd hPreOwn hD hM hR) hL'
  exact ⟨hBndPost, pos_totalInsShares_of_receipt_bounded df hUserRecUnch.1 (by rw [hUserRecUnch.2]; exact hRecPos) hBndPost⟩

/-- **Op 9 (`WithdrawInsurance`) FULL `ChainStepOk ∧ ChainReceiptsBounded` WITH ZERO `hPosShares`!** -/
theorem targetTx_op9_ok_no_hPosShares
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hBnd : ChainReceiptsBounded df mKey c)
    (hRecPos : 0 < chainInsReceiptShares c rKey)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) ∧
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) :=
  have ⟨hBnd', hPos'⟩ := targetTx_op9_receiptsBounded_and_posShares df c metas signers ix sPost hNotSig hB hInv hBnd hRecPos hCall
  ⟨targetTx_op9_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv hPos' hCall, hBnd'⟩

/-! ===========================================================================
    SECTION 5: `ChainReceiptsBounded` PRESERVATION FOR ALL OTHER OPCODES (0..23)
    =========================================================================== -/

/-- **Op 0 (`InitDex`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op0_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, admin, vp, _, _, h0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen0, hVLenPost, hFrame⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD
  obtain ⟨ja, hja, rfl, hndA⟩ := sIdx hB h0 hRA ndA
  obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hVSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjv hndV hVLen0
  have hUnchOfNe : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ (j = jd ∨ j = jv) → SlotUnch c metas signers ix df.percProgId sPost j hj := fun j hj hnd hNot => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hStep := fun (x : UInt64) hxLo h1 h2 hOwn => by
      have hNotD := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD x h1 h2).1; rw [hDSz] at hNotD
      exact hFrame x hxLo hNotD (if h : j = ja then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x h1 h2).2.2.2.1)
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv (fun h => hNot (Or.inr h)) hnd hndV x h1 h2).2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1,
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep x hb.1 (by omega) (by omega) hb.2.2.2.2.2.1⟩,
      fun x hx => let hb := hNB.2 x hx; hStep x hb.1 (by omega) (by omega) hb.2.2.2.1⟩
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, _, hMSz0, _⟩ := hMkt
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      have hNot : ¬ (j = jd ∨ j = jv) := fun h => by
        rcases h with rfl | rfl
        · rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)
        · rw [hOr, hMSz0] at hVSz; exact absurd hVSz (by decide)
      have hU := hUnchOfNe j hj hnd hNot
      exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hOr]; exact hx)⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
  by_cases hEqV : j = jv
  · subst hEqV; have hSz := hL'.2.1; unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [LeanSVM.Verify.readByteArray_size, hVLenPost] at hSz; exact absurd hSz (by decide)
  · by_cases hEqD : j = jd
    · subst hEqD
      have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)
        exact hFrame x hb.1 (by rw [← hDSz]; exact hb.2.2.2.1)
          (if h : j = ja then h ▸ hb.2.2.2.2.2.1 else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x (by omega) (by omega)).2.2.2.1)
          (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by omega)).2.2.1
      exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hL (by rw [hDSz]; decide))
    · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd (hUnchOfNe j hj hnd (fun h => h.elim hEqD hEqV)) hL'

/-- **Op 2 (`CreateMarket`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op2_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, mkt, cr, cTok, fvTok, _, progPtr, cf, h0, hRD, hRM, hRC, hRCT, hRFV,
    ndD, ndM, ndC, ndCT, ndFV, hMMag0, hDLen, hMLen, hDOwnPtr, _, _, _, hCf0, hCfNe0⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jct, hjct, rfl, hndCT⟩ := sIdx hB h0 hRCT ndCT
  obtain ⟨jfv, hjfv, rfl, hndFV⟩ := sIdx hB h0 hRFV ndFV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hFitNM : DexOff.nextMarketId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  have hStep := fun (j : Nat) (hj : j < metas.length) (hnd : NonDup c metas signers j hj) (hNeM : j ≠ jm) (hNotCT : cf ≠ 0 → j ≠ jct) (hNotFV : cf ≠ 0 → j ≠ jfv) (x : UInt64) hxLo h1 h2 hNotNM => by
    have hNotM := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM x h1 h2).1; rw [hMSz] at hNotM
    by_cases hcf : cf = 0
    · exact hCf0 hcf x hxLo hNotNM hNotM
    · exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hxLo hNotNM hNotM
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (hNotCT hcf) hnd hndCT x h1 h2).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (hNotFV hcf) hnd hndFV x h1 h2).2.2.1
  have hOutOf3 := fun (j : Nat) (hj : j < metas.length) (hnd : NonDup c metas signers j hj) (hNeM : j ≠ jm) (hNotCT : cf ≠ 0 → j ≠ jct) (hNotFV : cf ≠ 0 → j ≠ jfv) =>
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    (⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inl hx) DexOff.nextMarketId 8 hFitNM),
      fun x hx => let hb := hNB.1 x (Or.inr hx); hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega) (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.nextMarketId 8 hFitNM)⟩,
      fun x hx hNotIf => let hb := hNB.2 x hx; hStep j hj hnd hNeM hNotCT hNotFV x hb.1 (by omega) (by omega)
          (if h : j = jd then hNotIf h else slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd h hnd hndD hx DexOff.nextMarketId 8 hFitNM)⟩ :
      SlotHdrUnch c metas signers ix df.percProgId sPost j ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (j = jd → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x) → sPost.mem x = sPre.mem x))
  have hPercNeTok := fun (j : Nat) (hj : j < metas.length) (hnd : NonDup c metas signers j hj) (hOwn : (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId) (hcf : cf ≠ 0) =>
    have hO := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans hOwn
    (⟨fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).1), fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).2.1)⟩ : j ≠ jct ∧ j ≠ jfv)
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, _⟩ := hMkt
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      have hNeM : j ≠ jm := fun h => by
        subst h; have hM := slot_magic_eq c metas signers ix df.percProgId hB hj hnd hOr (by rw [hMSz0]; decide)
        rw [show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hM; exact absurd (hM.symm.trans hMMag0) (by decide)
      have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hMOwn)
      have ⟨⟨a1, a2⟩, a3⟩ := hOutOf3 j hj hnd hNeM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
      exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx) (fun hEqD => by subst hEqD; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
  by_cases hTok : (cf ≠ 0 ∧ j = jct) ∨ (cf ≠ 0 ∧ j = jfv)
  · rcases hTok with ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩
    · exact absurd (hL'.1.symm.trans (hCfNe0 hcf).2.2.1) df.percProgNeSpl
    · exact absurd (hL'.1.symm.trans (hCfNe0 hcf).2.2.2.1) df.percProgNeSpl
  · by_cases hEqM : j = jm
    · subst hEqM
      have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)
        have hNotNM := slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD (Or.inr hx) DexOff.nextMarketId 8 hFitNM
        have hNotM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) MktOff.size.toNat x := by rw [← hMSz]; exact hb.2.2.2.1
        by_cases hcf : cf = 0
        · exact hCf0 hcf x hb.1 hNotNM hNotM
        · exact (hCfNe0 hcf).2.2.2.2.2.2.1 x hb.1 hNotNM hNotM
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjct (fun h => hTok (Or.inl ⟨hcf, h⟩)) hnd hndCT x (by omega) (by omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjfv (fun h => hTok (Or.inr ⟨hcf, h⟩)) hnd hndFV x (by omega) (by omega)).2.2.1
      exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hL (by rw [hMSz]; decide))
    · have ⟨⟨hO, hL⟩, hD⟩ := hOutOf3 j hj hnd hEqM (fun hcf h => hTok (Or.inl ⟨hcf, h⟩)) (fun hcf h => hTok (Or.inr ⟨hcf, h⟩))
      by_cases hEqD : j = jd
      · subst hEqD; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hL (by rw [hDSz]; decide))
      · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd ⟨⟨hO, hL⟩, fun x hx => hD x hx (fun h => absurd h hEqD)⟩ hL'

/-- **Op 4 (`UpdateOracle`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op4_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, hFrame, hPres⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (· = jm)
    (fun j hj hnd =>
      have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hne x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _)))
    (fun _ _ _ heq => by subst heq; exact Or.inr (Or.inl ⟨hMSz, hPres.2.1⟩))

/-- **Op 5 (`InitPortfolio`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op5_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ixS, progId⟩, s1, hP3, k1⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure hP3; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hPLen, _⟩ := UserSecurity.checkFreshAccount_ok_pure h5; subst s5
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  have hBndD := (hWf n _ _ _ h0).1 dex hRD ndD; have hBndP := (hWf n _ _ _ h0).1 pfl hRP ndP; rw [hDLen] at hBndD; rw [hPLen] at hBndP
  have hDD := ChainOpSplSwaps.dataPtr_toNat (a := dex) (by have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := ChainOpSplSwaps.dataPtr_toNat (a := pfl) (by have : PflOff.size.toNat = 976 := rfl; omega)
  have hDNext := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := DexOff.nextPortfolioId) (by have : DexOff.size.toNat = 208 := rfl; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega)
  have hP976 : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hPD]; have : PflOff.size.toNat = 976 := rfl; omega
  have hP976Le := Nat.le_of_lt hP976
  let R (x : UInt64) : Prop := inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hCfs : ChainOpSwap.CpiFreeSpec R 0 (do
      let dData := AccountView.dataPtr dex; let pid ← loadU64 dData DexOff.nextPortfolioId; storeU64 dData DexOff.nextPortfolioId (← checkedAdd64 pid 1)
      let fData := AccountView.dataPtr pfl; Program.zeroWordsLoop fData 0 (PflOff.size >>> 3)
      storeU32 fData PflOff.magic MAGIC_PORTFOLIO; storeU8 fData PflOff.legCount 0; storeU64 fData PflOff.portfolioId pid
      pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr dex); pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr owner)) :=
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_loadU64 _ _) fun _ => ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_checkedAdd64 _ _) fun pid1 =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_rawStoreU64 (AccountView.dataPtr dex + DexOff.nextPortfolioId) pid1 (by rw [hDNext, hDD]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) (fun _ _ hx => Or.inl hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_zeroWordsLoop_in (sz := PflOff.size.toNat) hP976 (fun _ hx => Or.inr hx) (PflOff.size >>> 3).toNat 0 (PflOff.size >>> 3) rfl (by decide)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU32_in (sz := PflOff.size.toNat) hP976Le (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU8_in (sz := PflOff.size.toNat) hP976Le (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_storeU64_in (sz := PflOff.size.toNat) hP976Le (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_bind0 (ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat) hP976Le (by decide) (fun _ hx => Or.inr hx)) fun _ =>
    ChainOpSwap.cfs_pubkeyCopy_in (sz := PflOff.size.toNat) hP976Le (by decide) (fun _ hx => Or.inr hx)
  have hFrame := (hCfs.2 sPre () sPost (Nat.zero_le _) (by rw [hRes.1]; decide) k5).2.2.2.2
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD
  obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hFitNP : DexOff.nextPortfolioId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (fun j => j = jd ∨ j = jp)
    (fun j hj hnd =>
      have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (fun h => h.elim (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
          (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _)))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hNot x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (fun h => h.elim (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
        (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr h)) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))))
    (fun _ _ _ hMut => by
      rcases hMut with rfl | rfl
      · exact Or.inl hDSz
      · exact Or.inr (Or.inr hPSz))

/-- **Op 6 (`DepositCollateral`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op6_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, pfl, _, ownerTok, vaultPda, _, _, h0, hRD, hRP, _, hROT, hRV,
    ndD, ndP, _, ndOT, ndV, _, hDLen, hPLen, _, _, hOTOwnPre, hVpOwnPre, hOTOwnPost, hVpOwnPost, _, _, hGenFrame, _⟩ :=
    op6_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  obtain ⟨jot, hjot, rfl, hndOT⟩ := sIdx hB h0 hROT ndOT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have ⟨_, hUnch4⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjp hjot hjv hndD hndP hndOT hndV hDSz hPSz hGenFrame
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      have hOwnJ : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr]; exact hMOwn
      have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
        (fun h => by subst h; rw [hOr, hMSz0] at hPSz; exact absurd hPSz (by decide))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hOTOwnPre))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hVpOwnPre))
      exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  exact receiptsBounded_of_2data_2spl df c metas signers ix sPost mKey hB hBnd hjd hjp hjot hjv hndD hndP hndOT hndV
    hDSz hPSz (by decide) (by decide) hOTOwnPost hVpOwnPost hGenFrame (by rw [hMktEq]; exact Nat.le_refl _)

/-- **Op 7 (`WithdrawCollateral`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op7_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, pfl, destTok, vaultPda, _, _, h0, hRD, hRP, hRDT, hRV,
    ndD, ndP, ndDT, ndV, hDLen, hPLen, _, _, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, _, _, hGenFrame, _⟩ :=
    op7_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  obtain ⟨jdt, hjdt, rfl, hndDT⟩ := sIdx hB h0 hRDT ndDT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have ⟨_, hUnch4⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjp hjv hjdt hndD hndP hndV hndDT hDSz hPSz hGenFrame
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      have hOwnJ : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr]; exact hMOwn
      have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
        (fun h => by subst h; rw [hOr, hMSz0] at hPSz; exact absurd hPSz (by decide))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hVpOwnPre))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hDTOwnPre))
      exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  exact receiptsBounded_of_2data_2spl df c metas signers ix sPost mKey hB hBnd hjd hjp hjv hjdt hndD hndP hndV hndDT
    hDSz hPSz (by decide) (by decide) hVpOwnPost hDTOwnPost hGenFrame (by rw [hMktEq]; exact Nat.le_refl _)

/-- **Op 10 (`RefreshLeg`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op10_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, _, _, _, h0, hn3, hM, hP, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op10_refreshLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  have ⟨ndD, ndM, ndP⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧ sPre.mem pfl = ABI.nonDupMarker := by
    unfold Program.handleRefreshLeg at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hM] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha3; subst a3; rw [hP] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, a5, ha5, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha5; subst a5
    obtain ⟨_, _, ha6, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, (perc_requireNonDup_ok ha6).1⟩
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 ⟨0, by omega, .zero⟩ ndD
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 ⟨1, by omega, .next .zero hM⟩ ndM
  obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 ⟨2, by omega, .next (.next .zero hM) hP⟩ ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  exact receiptsBounded_of_kernelRel1 df c metas signers ix sPost mKey hB hMkt hBnd hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 11 (`Trade`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op11_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hRew : ChainDexMktRewBpsLe df c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, ownerL, pflS, _, _, _, _, hP6, _, _, _, hPflNe, _, hDLen, _, hMOwn, hMLen, hMMag, _, hPLLen, _, _, hPSLen, _, _, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op11_trade_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, _, hRPS, _⟩ := UserSecurity.parse6_reach hP6
  have ⟨ndD, ndM, ndPL, ndPS⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧
      sPre.mem pflL = ABI.nonDupMarker ∧ sPre.mem pflS = ABI.nonDupMarker := by
    unfold Program.handleTrade at hCall
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure hp0; subst s0; rw [hP6] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, _, ha5, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, d3, (perc_requireNonDup_ok ha5).1⟩
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jp1, hjp1, rfl, hndP1⟩ := sIdx hB h0 hRPL ndPL; obtain ⟨jp2, hjp2, rfl, hndP2⟩ := sIdx hB h0 hRPS ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  have hRewLe : (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    cases hC : c.accts (metas[jm]'hjm).key with
    | none => have hE : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hMSz] at hE; exact absurd hE (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
      have hOwnM : mA.owner = df.percProgId := by rw [← hOr, ← (slotInfo c metas signers ix df.percProgId hB hjm hndM).2.2.2.2.1]; exact (readPubkey_eq_of_user hMOwn).trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
      rw [h64]; exact hRew _ mA hC hOwnM hOldSz ((slot_magic_eq c metas signers ix df.percProgId hB hjm hndM hOr (by rw [hOldSz]; decide)).symm.trans hMMag)
  exact receiptsBounded_of_kernelRel2 df c metas signers ix sPost mKey hB hMkt hBnd hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)) hRewLe)

private theorem op12_nonDup_all {input : Ptr} {s s' : SvmState} (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl lt mint vp tp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok lt s ∧ AccountView.nextCursor lt s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vp s ∧ AccountView.nextCursor vp s = .ok tp s ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem lt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧ s.mem tp = ABI.nonDupMarker := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2; obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨lt, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4; obtain ⟨mint, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6; obtain ⟨tp, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨d0, _⟩ := perc_requireNonDup_ok h8; subst s8; obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨d1, _⟩ := perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨d2, _⟩ := perc_requireNonDup_ok h10; subst s10; obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨d3, _⟩ := perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12; obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨d5, _⟩ := perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, _, h14, _⟩ := bind_ok_elim k; exact ⟨n, dex, mkt, pfl, lt, mint, vp, tp, ix, progId, h0, h2, h3, h4, h5, h6, h7, d0, d1, d2, d3, d5, (perc_requireNonDup_ok h14).1⟩

/-- **Op 12 (`Liquidate`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op12_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hDex : ChainDexConserved df c) (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, liqTok, vaultPda, ixS, progPtr, mLiqPfl, h0,
    hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV,
    hDLen, hMLen, _, hPLen, hMktDex, _, hVpLink, hLPInfo, hM1Info, hSwap, hNoCpiOrCpi⟩ :=
    op12_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
      (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP; obtain ⟨jlt, hjlt, rfl, hndLT⟩ := sIdx hB h0 hRLT ndLT
  obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hLPIdx : ∀ lp, mLiqPfl = some lp → ∃ (jlp : Nat) (hjlp : jlp < metas.length), NonDup c metas signers jlp hjlp ∧
      lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp ∧ (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat := fun lp hlp => by
    have ⟨hRLP, ndLP, hLPLen, _⟩ := hLPInfo lp hlp
    obtain ⟨jlp, hjlp, hLPEq, hndLP⟩ := sIdx hB h0 hRLP ndLP
    exact ⟨jlp, hjlp, hndLP, hLPEq, slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp hndLP (hLPEq ▸ hLPLen)⟩
  have hNotData : ∀ {j k} (hj : j < metas.length) (hk : k < metas.length), NonDup c metas signers j hj → NonDup c metas signers k hk →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      ∀ {m : Nat}, m ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) m x :=
    fun {j k} hj hk hJ hK x hx1 hx2 hCond {m} _ hin => by
      rcases hCond with hne | hhdr
      · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
      · by_cases hjk : j = k
        · subst hjk; have hI := slotInfo c metas signers ix df.percProgId hB hj hJ; have hPD := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega); unfold inSpanNat at hin; rw [hPD] at hin; omega
        · have h' := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hjk hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
  have hFrameSlot : ∀ {j} (hj : j < metas.length), NonDup c metas signers j hj →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ jd ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (j ≠ jm ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (j ≠ jp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (∀ lp, mLiqPfl = some lp → ∀ jlp (hjlp : jlp < metas.length), NonDup c metas signers jlp hjlp →
        lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp → (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
        j ≠ jlp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt) →
      sPost.mem x = sPre.mem x := fun {j} hj hnd x hx1 hx2 hD hM hP hLP hSpl => by
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (slotInfo c metas signers ix df.percProgId hB hj hnd).1 hx1
    have hND := hNotData hj hjd hnd hndD x hx1 hx2 hD (Nat.le_of_eq hDSz.symm)
    have hNM := hNotData hj hjm hnd hndM x hx1 hx2 hM (m := 352) (by rw [hMSz]; decide)
    have hNP := hNotData hj hjp hnd hndP x hx1 hx2 hP (Nat.le_of_eq hPSz.symm)
    have hNLP : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
      obtain ⟨jlp, hjlp, hndLP, hEq, hLPSz⟩ := hLPIdx lp hlp
      rw [hEq]; exact hNotData hj hjlp hnd hndLP x hx1 hx2 (hLP lp hlp jlp hjlp hndLP hEq hLPSz) (Nat.le_of_eq hLPSz.symm)
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hLTO, hVpP, hLTP, _, hCpiFr, _⟩
    · exact hNo x hLo hND hNM hNP hNLP
    · have ⟨hNV, hNLT⟩ := hSpl hVpO hLTO hVpP hLTP
      exact hCpiFr x hLo hND hNM hNP hNLP
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hNV hnd hndV x hx1 hx2).2.2.1
        (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjlt hNLT hnd hndLT x hx1 hx2).2.2.1
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
    · -- Real DEX: swap to `safeSplCpiHandler` and extract `hInsPres.2.1` + frame!
      obtain ⟨_, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex hjd hjv hndD hndV hDexEq hVpLink
      have hPtrNe := fun {i j} (hi : i < metas.length) (hj : j < metas.length) hI hJ (hne : i ≠ j)
          (h : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) => by
        have h1 := (slotInfo c metas signers ix df.percProgId hB hi hI).2.2.2.1
        rw [h, (slotInfo c metas signers ix df.percProgId hB hj hJ).2.2.2.1] at h1
        exact txAccSpecs_nonDup_key_ne c metas signers hi hj hne hI hJ h1.symm
      have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
      have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
        (hPtrNe hjv hjd hndV hndD fun h => by subst h; rw [hVSz] at hDSz; exact absurd hDSz (by decide))
        (hPtrNe hjv hjm hndV hndM fun h => by subst h; rw [hVSz] at hMSz; exact absurd hMSz (by decide))
        (hPtrNe hjv hjp hndV hndP fun h => by subst h; rw [hVSz] at hPSz; exact absurd hPSz (by decide))
      obtain ⟨n', dex', mkt', pfl', lt', mint', vp', tp', ix', pid', mode, liqFee, hP0', hn7',
        hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hModeEq, _, _, _, _, hMLen', _, _, hPLen', _, _, _, _, hVpLink', hLTNeVpK, hBody⟩ :=
        UserSecurity.compiled_op12_liquidate_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
      have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
          (h : m { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } = .ok v { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }) => by
        have h1 := hCfs.1 defaultCpiHandler _ _ v h; rwa [with_cpi_default hRes.2.2.1] at h1
      have hP0s := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0'; rw [h0] at hP0s; cases hP0s
      have hN1s := hCpi0 (cfs_nextCursor _) hN1; have hN2s := hCpi0 (cfs_nextCursor _) hN2; have hN3s := hCpi0 (cfs_nextCursor _) hN3
      have hN4s := hCpi0 (cfs_nextCursor _) hN4; have hN5s := hCpi0 (cfs_nextCursor _) hN5; have hN6s := hCpi0 (cfs_nextCursor _) hN6
      obtain ⟨n2, d2, m2, p2, lt2, mi2, vp2, tp2, ix2, pid2, hP0b, hN1b, hN2b, hN3b, hN4b, hN5b, hN6b, _, ndM', ndP', ndLT', ndV', ndT'⟩ := op12_nonDup_all hCall
      rw [h0] at hP0b; cases hP0b; rw [hN1s] at hN1b; cases hN1b; rw [hN2s] at hN2b; cases hN2b; rw [hN3s] at hN3b; cases hN3b
      rw [hN4s] at hN4b; cases hN4b; rw [hN5s] at hN5b; cases hN5b; rw [hN6s] at hN6b; cases hN6b
      have r1 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 1 mkt' := .next .zero hN1s
      have r2 := UserSecurity.CursorReachableN.next r1 hN2s; have r3 := UserSecurity.CursorReachableN.next r2 hN3s
      have r5 := UserSecurity.CursorReachableN.next (.next r3 hN4s) hN5s; have r6 := UserSecurity.CursorReachableN.next r5 hN6s
      obtain ⟨jm', hjm', rfl, hndM'⟩ := sIdx hB h0 ⟨1, by omega, r1⟩ ndM'; obtain ⟨jp', hjp', rfl, hndP'⟩ := sIdx hB h0 ⟨2, by omega, r2⟩ ndP'
      obtain ⟨jlt', hjlt', rfl, hndLT'⟩ := sIdx hB h0 ⟨3, by omega, r3⟩ ndLT'; obtain ⟨jv', hjv', rfl, hndV'⟩ := sIdx hB h0 ⟨5, by omega, r5⟩ ndV'
      obtain ⟨jt', hjt', rfl, hndT'⟩ := sIdx hB h0 ⟨6, by omega, r6⟩ ndT'
      rw [readU64_with_cpi] at hMLen' hPLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hLTNeVpK
      have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'
      have hPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp' hndP' hPLen'
      obtain ⟨_, hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex hjd hjv' hndD hndV' hDexEq (readPubkey_eq_of_user hVpLink')
      have hDNeV : jd ≠ jv' := fun h => by subst h; rw [hDSz] at hVSz'; exact absurd hVSz' (by decide)
      have hMNeV : jm' ≠ jv' := fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide)
      have hPNeV : jp' ≠ jv' := fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)
      have mkBuf := fun {j} hj hnd sz h => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := j) hj hnd (sz := sz) h
      have mkHdrD := fun {i j} hi hj hI hJ {sz} h => slot_hdrDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
      have mkKeyD := fun {i j} hi hj hI hJ {sz} h => slot_keyDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
      have mkDataD := fun {i j} hi hj hne hI hJ {s1 s2} h1 h2 => slot_disj_data_pair c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ (li := s1) (lj := s2) h1 h2
      have mkH3 := fun {j} (hj : j < metas.length) hnd => And.intro (mkHdrD hj hjd hnd hndD (Nat.le_of_eq hDSz.symm)) (And.intro (mkHdrD hj hjm' hnd hndM' (Nat.le_of_eq hMSz'.symm)) (mkHdrD hj hjp' hnd hndP' (Nat.le_of_eq hPSz'.symm)))
      have ⟨hTokAcc, hBody2⟩ := hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm' hjp' hndD hndM' hndP' hDSz hMSz' hPSz') (mkBuf hjt' hndT' 0 (Nat.zero_le _))
        (mkKeyD hjt' hjd hndT' hndD (Nat.le_of_eq hDSz.symm)) (mkKeyD hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm)) (mkKeyD hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
      have hLTSzOf : liqFee > 0 → (c.acctOrEmpty (metas[jlt']'hjlt').key).data.size = 165 := fun hPos => by
        have ⟨_, ⟨_, hLTSZ⟩⟩ := hTokAcc hPos (mkBuf hjv' hndV' 0 (Nat.zero_le _)) (mkBuf hjlt' hndLT' 0 (Nat.zero_le _))
          (mkH3 hjv' hndV').1 (mkH3 hjv' hndV').2.1 (mkH3 hjv' hndV').2.2 (mkH3 hjlt' hndLT').1 (mkH3 hjlt' hndLT').2.1 (mkH3 hjlt' hndLT').2.2
        rw [readU64_with_cpi] at hLTSZ; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt' hndLT' hLTSZ
      have mkHV := fun {j} (hj : j < metas.length) hnd (hPos : liqFee > 0) => And.intro (mkHdrD hj hjv' hnd hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)) (mkHdrD hj hjlt' hnd hndLT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSzOf hPos]; decide))
      have hOp12 := hBody2 fun hPos => let hL := hLTSzOf hPos
        ⟨mkBuf hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide), mkBuf hjlt' hndLT' UserSecurity.SPL_TOKEN_SIZE (by rw [hL]; decide),
         mkDataD hjd hjv' hDNeV hndD hndV' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjd hjlt' (fun h => by subst h; rw [hDSz] at hL; exact absurd hL (by decide)) hndD hndLT' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hL.symm),
         mkDataD hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjm' hjlt' (fun h => by subst h; rw [hMSz'] at hL; exact absurd hL (by decide)) hndM' hndLT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hL.symm),
         mkDataD hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjp' hjlt' (fun h => by subst h; rw [hPSz'] at hL; exact absurd hL (by decide)) hndP' hndLT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hL.symm)⟩
      have hPosOf : liqFee ≠ 0 → liqFee > 0 := fun hf0 => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
      have hCloseA := fun (P_lp : UInt64 → Prop)
          (hFr : ∀ x, UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size x →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size x →
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size x → P_lp x →
            (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧
              ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x)) → sPost.mem x = sPre.mem x)
          (hLP_hdr : ∀ (j : Nat) (hj : j < metas.length), NonDup c metas signers j hj → ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → P_lp x)
          (hLP_mkt : ∀ (j : Nat) (hj : j < metas.length), NonDup c metas signers j hj → (metas[j]'hj).key = mKey → ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x → P_lp x)
          (hShEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') + MktOff.totalInsShares) =
            sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') + MktOff.totalInsShares)) => by
        have hHdrAll : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd =>
          have hStep := fun x hx => hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
            (hdr_not_in_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm))
            (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm' hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
            (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp' hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_hdr j hj hnd x hx)
            (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
              slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjlt' hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
          ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
        by_cases hHitM' : (metas[jm']'hjm').key = mKey
        · exact commitTx_mktTotalInsShares_eq_of_slot df c metas signers ix sPost mKey hB hMkt hjm' hHitM' hndM' (hHdrAll jm' hjm' hndM') hShEq
        · obtain ⟨mA, hMAcc, _, hMSz0, _⟩ := hMkt
          obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
            have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
            refine ⟨(hHdrAll j hj hnd).1, (hHdrAll j hj hnd).2, fun x hx => ?_⟩
            have hx' : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hOr]; exact hx
            exact hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx').1
              (data_not_in_other_data c metas signers ix df.percProgId hB hj hjd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)) hnd hndD hx' DexOff.size (Nat.le_of_eq hDSz.symm))
              (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm' (fun h => by subst h; exact hHitM' hkj) hnd hndM' hx' MktOff.size (Nat.le_of_eq hMSz'.symm))
              (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp' (fun h => by subst h; rw [hOr, hMSz0] at hPSz'; exact absurd hPSz' (by decide)) hnd hndP' hx' PflOff.size (Nat.le_of_eq hPSz'.symm))
              (hLP_mkt j hj hnd hkj x hx')
              (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨
                slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjv' (fun h => by subst h; rw [hOr, hMSz0] at hVSz'; exact absurd hVSz' (by decide)) hnd hndV' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide),
                slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjlt' (fun h => by subst h; have hL := hLTSzOf (hPosOf hf0); rw [hOr, hMSz0] at hL; exact absurd hL (by decide)) hnd hndLT' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
          exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
      by_cases hm0 : mode = 0
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame', hInsPres⟩ := hOp12.1 hm0
        unfold UserSecurity.MktInsPres at hInsPres; simp only [readU64_with_cpi] at hFrame' hInsPres
        exact hCloseA (fun _ => True) (fun x h1 h2 h3 h4 _ h5 => hFrame' x h1 h2 h3 h4 h5) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) hInsPres.2.1
      · have hM1 : mode = 1 := UInt8.toNat_inj.mp (by have hne : mode.toNat ≠ 0 := fun h => hm0 (UInt8.toNat_inj.mp h); have : (1 : UInt8).toNat = 1 := rfl; omega)
        obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1 (mkH3 hjt' hndT').1 (mkH3 hjt' hndT').2.1 (mkH3 hjt' hndT').2.2 (mkHV hjt' hndT')
        have hN7s := hCpi0 (cfs_nextCursor _) hN7; have r7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 7 liqPfl := .next r6 hN7s
        obtain ⟨lp0, lo0, _, r7_0, hN8_0, ndLP0, ndLO0⟩ := hM1Info (by rw [readU8_with_cpi] at hModeEq; exact hModeEq.symm.trans hM1)
        have hLpEq0 : liqPfl = lp0 := cursorReachableN_det r7 r7_0
        obtain ⟨jlp', hjlp', rfl, hndLP'⟩ := sIdx hB h0 ⟨7, by omega, r7⟩ (hLpEq0 ▸ ndLP0)
        have hPidInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB h0
        have hIp' := slotInfo c metas signers ix df.percProgId hB hjp' hndP'
        have hKeyOrPidSafe : ∀ a : UInt64, (UserSecurity.inSpan progPtr 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) 32 a ∨
            UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 32 a) →
            UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a ∧
            ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a ∧
            (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a)) := fun a hA => by
          have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
            have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
            rcases hA with h1 | h2 | h3
            · unfold UserSecurity.inSpan at h1; omega
            · have hK := ChainOpSplSwaps.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega); unfold UserSecurity.inSpan at h2; rw [hK] at h2; omega
            · have hK := ChainOpSplSwaps.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega); unfold UserSecurity.inSpan at h3; rw [hK] at h3; omega
          have hOne : ∀ {k} (hk : k < metas.length), NonDup c metas signers k hk →
              ∀ {sz : UInt64}, sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun {k} hk hK {sz} hSz hin => by
            rcases hA with h1 | h2 | h3
            · have hIk := slotInfo c metas signers ix df.percProgId hB hk hK; have hDP := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega); have hPl := hPidInfo.2.2 k hk hK; unfold UserSecurity.inSpan at h1 hin; rw [hDP] at hin; omega
            · have hD := mkKeyD hjd hk hndD hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h2 hin; omega
            · have hD := mkKeyD hjp' hk hndP' hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h3 hin; omega
          exact ⟨hLoA, hOne hjd hndD (Nat.le_of_eq hDSz.symm), hOne hjm' hndM' (Nat.le_of_eq hMSz'.symm), hOne hjp' hndP' (Nat.le_of_eq hPSz'.symm),
            if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hOne hjv' hndV' (Nat.le_of_eq hVSz'.symm), hOne hjlt' hndLT' (Nat.le_of_eq (hLTSzOf (hPosOf hf0)).symm)⟩⟩
        have hKP_p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')).toNat + 32 < 2 ^ 64 := by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
        have hKP_d : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + 32 < 2 ^ 64 := by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
        have ⟨hN8', hLpNeP_k, _, hLPLen'⟩ := hLpHdrFn (mkBuf hjlp' hndLP' 0 (Nat.zero_le _)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2 (mkHV hjlp' hndLP') hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))
        rw [readU64_with_cpi] at hLPLen'; have hLPSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlp' hndLP' hLPLen'; have hN8s := hCpi0 (cfs_nextCursor _) hN8'
        have hLoEq0 : liqOwner = lo0 := by rw [← hLpEq0] at hN8_0; rw [hN8s] at hN8_0; cases hN8_0; rfl
        obtain ⟨jlo', hjlo', rfl, hndLO'⟩ := sIdx hB h0 ⟨8, by omega, .next r7 hN8s⟩ (hLoEq0 ▸ ndLO0)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFrame', hInsPres⟩ := hM1Post
          (mkBuf hjlp' hndLP' PflOff.size (by rw [hLPSz']; decide)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2
          (mkDataD hjlp' hjd (fun h => by subst h; rw [hLPSz'] at hDSz; exact absurd hDSz (by decide)) hndLP' hndD (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hDSz.symm))
          (mkDataD hjlp' hjm' (fun h => by subst h; rw [hLPSz'] at hMSz'; exact absurd hMSz' (by decide)) hndLP' hndM' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hMSz'.symm))
          (mkDataD hjlp' hjp' (fun h => by subst h; exact hLpNeP_k rfl) hndLP' hndP' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hPSz'.symm))
          (mkBuf hjlo' hndLO' 0 (Nat.zero_le _)) (mkH3 hjlo' hndLO').1 (mkH3 hjlo' hndLO').2.1 (mkH3 hjlo' hndLO').2.2
          (fun hPos => ⟨(mkHV hjlp' hndLP' hPos).1, (mkHV hjlp' hndLP' hPos).2,
            mkDataD hjlp' hjv' (fun h => by subst h; rw [hLPSz'] at hVSz'; exact absurd hVSz' (by decide)) hndLP' hndV' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hVSz'.symm),
            mkDataD hjlp' hjlt' (fun h => by subst h; have hL := hLTSzOf hPos; rw [hLPSz'] at hL; exact absurd hL (by decide)) hndLP' hndLT' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq (hLTSzOf hPos).symm),
            (mkHV hjlo' hndLO' hPos).1, (mkHV hjlo' hndLO' hPos).2⟩) hPidInfo.2.1 hKP_d hKP_p hKeyOrPidSafe
        unfold UserSecurity.MktInsPres at hInsPres; simp only [readU64_with_cpi] at hFrame' hInsPres
        exact hCloseA (fun x => ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp')) PflOff.size x) hFrame'
          (fun j hj hnd x hx => hdr_not_in_data c metas signers ix df.percProgId hB hj hjlp' hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
          (fun j hj hnd hkj x hx => by
            obtain ⟨mA, hMAcc, _, hMSz0, _⟩ := hMkt
            exact data_not_in_other_data c metas signers ix df.percProgId hB hj hjlp'
              (fun h => by subst h; unfold Chain.acctOrEmpty at hLPSz'; rw [hkj, hMAcc, hMSz0] at hLPSz'; exact absurd hLPSz' (by decide))
              hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
          hInsPres.2.1
    · -- Foreign DEX: `(metas[jm]'hjm).key ≠ mKey`, so `mKey` completely untouched!
      obtain ⟨mA, hMAcc, hMOwn, hMSz0, _, hMDex, _⟩ := hMkt
      have hMktNeM : (metas[jm]'hjm).key ≠ mKey := fun hEq => by
        have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hEq, hMAcc]
        have hSlot := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
        rw [hOr, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at hSlot
        exact hDexEq ((slotInfo c metas signers ix df.percProgId hB hjd hndD).2.2.2.1.symm.trans (hMktDex.symm.trans (hSlot.trans hMDex)))
      obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
        have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
          rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr]; exact hMOwn
        have hMem := fun x hx1 hx2 => hFrameSlot hj hnd x hx1 hx2
          (Or.inl (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide)))
          (Or.inl (fun h => by subst h; exact hMktNeM hkj))
          (Or.inl (fun h => by subst h; rw [hOr, hMSz0] at hPSz; exact absurd hPSz (by decide)))
          (fun _ _ _ _ _ _ hLPSz => Or.inl (fun h => by subst h; rw [hOr, hMSz0] at hLPSz; exact absurd hLPSz (by decide)))
          fun hVpO hLTO _ _ => ⟨fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO), fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)⟩
        have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
        exact ⟨fun x hx => have hb := hNB.1 x (Or.inl hx); hMem x (by omega) (by omega),
               fun x hx => have hb := hNB.1 x (Or.inr hx); hMem x (by omega) (by omega),
               fun x hx => have hb := hNB.2 x (by rw [hOr]; exact hx); hMem x (by omega) hb.2.2.1⟩
      exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  -- Every live receipt slot has size 88 ≠ 208, 416, 976 and owner = `df.percProgId ≠ splTokenProgId` → unchanged!
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
  have hSplNe : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
      LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
      LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
      LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt :=
    fun _ _ hVpP hLTP => ⟨fun h => by subst h; exact absurd (hL'.1.symm.trans hVpP) df.percProgNeSpl,
                          fun h => by subst h; exact absurd (hL'.1.symm.trans hLTP) df.percProgNeSpl⟩
  have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
  have hStep := fun x hx => by
    have hb := hNB.1 x hx
    exact hFrameSlot hj hnd x (by omega) (by omega) (Or.inr hb.2.2.1) (Or.inr hb.2.2.1) (Or.inr hb.2.2.1) (fun _ _ _ _ _ _ _ => Or.inr hb.2.2.1) hSplNe
  have hHdrJ : SlotHdrUnch c metas signers ix df.percProgId sPost j := ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = InsOff.size.toNat :=
    Classical.byContradiction fun hne => slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hnd hHdrJ.2 hne hL'
  refine slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd ⟨hHdrJ, fun x hx => ?_⟩ hL'
  have hb := hNB.2 x hx
  exact hFrameSlot hj hnd x (by omega) hb.2.2.1
    (Or.inl (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)))
    (Or.inl (fun h => by subst h; rw [hMSz] at hJSz; exact absurd hJSz (by decide)))
    (Or.inl (fun h => by subst h; rw [hPSz] at hJSz; exact absurd hJSz (by decide)))
    (fun _ _ _ _ _ _ hLPSz => Or.inl (fun h => by subst h; rw [hLPSz] at hJSz; exact absurd hJSz (by decide))) hSplNe

/-- **Op 13 (`ClearDeadLeg`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op13_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, hBody⟩ := UserSecurity.compiled_op13_clearDeadLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  exact receiptsBounded_of_kernelRel1 df c metas signers ix sPost mKey hB hMkt hBnd hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 14 (`StartWindDown`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op14_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM (parseStrict2_nonDup hP2).1
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm; have h416 : MktOff.size.toNat = 416 := rfl
  have hPD := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hOff : ∀ (o : UInt64), o.toNat ≤ 416 → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + o).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + o.toNat :=
    fun o ho => by rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
  have hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat ≠ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 →
      (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 136 ≤ x.toNat) → sPost.mem x = sPre.mem x := fun x hxLo hne4 hOut =>
    hFrame x hxLo (fun h => hne4 (by rw [h, hOff MktOff.status (by decide)]; rfl))
      (fun h => by unfold UserSecurity.inSpan at h; rw [hOff MktOff.windDownSlot (by decide)] at h; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hSh' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) := by
    have h248 := hOff MktOff.totalInsShares (by decide); have h248v : MktOff.totalInsShares.toNat = 248 := rfl
    exact readU64_eq_of_memEqRange (by rw [h248, h248v]; omega) fun x hx => by unfold inSpan at hx; rw [h248, h248v] at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hAgree x (by omega) (by omega) (Or.inr (by omega))
  have hOutM : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x → sPost.mem x = sPre.mem x :=
    fun x hxLo hNotM => hAgree x hxLo (fun h => hNotM (by unfold UserSecurity.inSpan; rw [hPD]; omega))
      (if hlt : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 then Or.inl hlt
       else if hge : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 136 ≤ x.toNat then Or.inr hge
       else absurd (by unfold UserSecurity.inSpan; rw [hPD]; omega) hNotM)
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (· = jm)
    (fun j hj hnd =>
      have hStep := fun x hx => hOutM x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hne x hx => hOutM x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _)))
    (fun _ _ _ heq => by subst heq; exact Or.inr (Or.inl ⟨hMSz, hSh'⟩))

/-- **Op 15 (`ForceClosePair`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op15_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, pflS, _, _, hP4, hPflNe, _, hDLen, _, _, hMLen, _, _, hPLLen, _, _, hPSLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op15_forceClosePair_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4; have ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jp1, hjp1, rfl, hndP1⟩ := sIdx hB h0 hRPL ndPL; obtain ⟨jp2, hjp2, rfl, hndP2⟩ := sIdx hB h0 hRPS ndPS
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  exact receiptsBounded_of_kernelRel2 df c metas signers ix sPost mKey hB hMkt hBnd hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)))

/-- **Op 16 (`ResolveMarket`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op16_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext hCall
  obtain ⟨n, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2; have ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame, hInsPres⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
      (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (fun j => j = jd ∨ j = jm)
    (fun j hj hnd =>
      have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hNot x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm (fun h => hNot (Or.inr h)) hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _)))
    (fun _ _ _ hMut => by
      rcases hMut with rfl | rfl
      · exact Or.inl hDSz
      · exact Or.inr (Or.inl ⟨hMSz, hInsPres.2.1⟩))

/-- **Op 17 (`ClaimResolved`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op17_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBody⟩ := UserSecurity.compiled_op17_claimResolved_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM; obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 hRP ndP
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  exact receiptsBounded_of_kernelRel1 df c metas signers ix sPost mKey hB hMkt hBnd hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 18 (`TombstoneMarket`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op18_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨n, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM (parseStrict1_nonDup hP1)
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨_, _, _, _, _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hFitSt : MktOff.status.toNat + (1 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jm]'hjm).key).data.size := by rw [hMSz]; decide
  have hNe := fun (x : UInt64) (h : ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) 1 x)
      (hEq : x = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) =>
    h (by subst hEq; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm; have h416 : MktOff.size.toNat = 416 := rfl
  have hPD := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have h4 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega)
  have h248 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.totalInsShares) (by rw [hPD]; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
  have hSh' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) :=
    readU64_eq_of_memEqRange (by rw [h248, hPD]; have : MktOff.totalInsShares.toNat = 248 := rfl; omega) fun x hx =>
      hFrame x fun hEq => by unfold inSpan at hx; rw [hEq, h4, h248] at hx; have : MktOff.status.toNat = 4 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl; omega
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (· = jm)
    (fun j hj hnd =>
      ⟨fun x hx => hFrame x (hNe x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.status 1 hFitSt)),
       fun x hx => hFrame x (hNe x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.status 1 hFitSt))⟩)
    (fun j hj hnd hne x hx => hFrame x (hNe x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.status 1 hFitSt)))
    (fun _ _ _ heq => by subst heq; exact Or.inr (Or.inl ⟨hMSz, hSh'⟩))

/-- **Op 19 (`CloseAccount`)** preserves `ChainReceiptsBounded`: closed account gets `MAGIC_CLOSED ≠ MAGIC_INSURANCE`! -/
theorem targetTx_op19_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨acc, auth, destRaw, dest, _, _, sz, hP3, hResDup, _, _, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec hCall
  obtain ⟨n, h0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
  have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
    unfold Program.handleCloseAccount at hCall
    obtain ⟨⟨_, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse3_ok_pure hp0; subst s0; rw [hP3] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure ha3; subst a3; rw [hResDup] at ha3; cases ha3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure ha4; subst a4
    obtain ⟨_, _, ha5, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha5] at k0
    obtain ⟨_, _, ha6, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha6] at k0
    obtain ⟨_, _, ha7, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, (ChainOpSplSwaps.requireKeyNe_ok ha7).2⟩
  have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndAuth hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hRDestRaw, hnd⟩; exact ⟨hRAuth, ndAuth⟩
  obtain ⟨ja, hja, rfl, hndA⟩ := sIdx hB h0 hRAcc ndAcc
  obtain ⟨jdst, hjdst, rfl, hndDst⟩ := sIdx hB h0 hRDest ndDest
  have hIa := slotInfo c metas signers ix df.percProgId hB hja hndA
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
    have hPDa := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
    have hIdst := slotInfo c metas signers ix df.percProgId hB hjdst hndDst
    have hL72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : (8 : UInt64).toNat = 8 := rfl
    rcases hD with d | d
    · left; omega
    · right; omega
  obtain ⟨hClosed, hFrame⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hja hndA (sz := sz) hSzLeC)
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdst hndDst (sz := 0) (Nat.zero_le _)) hDisjADst
  have hUnchNe : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → j ≠ ja → SlotUnch c metas signers ix df.percProgId sPost j hj := fun j hj hnd hne => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
    have hNotLam := fun {k : Nat} (hk : k < metas.length) (hndK : NonDup c metas signers k hk) (x : UInt64) h1 h2 hOwn =>
      if h : j = k then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk h hnd hndK x h1 h2).2.2.2.1
    exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hFrame x (hdr_not_in_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inl hx) sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.2.2.1),
      fun x hx => let hb := hNB.1 x (Or.inr hx); hFrame x (hdr_not_in_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inr hx) sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.2.2.1)⟩,
      fun x hx => let hb := hNB.2 x hx; hFrame x (data_not_in_other_data c metas signers ix df.percProgId hB hj hja hne hnd hndA hx sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.1)⟩
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, _, hMSz0, hMMag, _, hMSt, _⟩ := hMkt
    have hJaNeM : (metas[ja]'hja).key ≠ mKey := fun h => by
      have hOr : c.acctOrEmpty (metas[ja]'hja).key = mA := by unfold Chain.acctOrEmpty; rw [h, hMAcc]
      have hM := slot_magic_eq c metas signers ix df.percProgId hB hja hndA hOr (by rw [hMSz0]; decide)
      rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hStT⟩
      · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
      · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
      · have hSt := hIa.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
        rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hSt; exact hMSt (hSt.symm.trans hStT)
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hU := hUnchNe j hj hnd (fun h => by subst h; exact hJaNeM hkj)
      exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]; exact hx)⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hnd _ hL' => ?_
  by_cases hEqA : j = ja
  · subst hEqA
    exfalso; have hPDa := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have hSz := hL'.2.1; have hMag := hL'.2.2.1
    unfold readChainAcctFromSlot at hSz hMag; dsimp only at hSz hMag
    have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = InsOff.size.toNat := by rwa [LeanSVM.Verify.readByteArray_size] at hSz
    rw [show InsOff.magic.toNat = 0 from rfl,
      LeanSVM.Verify.byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide) (by rw [hPDa, hLenEq]; have : InsOff.size.toNat = 88 := rfl; omega),
      show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hClosed] at hMag; exact absurd hMag (by decide)
  · exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hnd (hUnchNe j hj hnd hEqA) hL'

/-- **Op 20 (`SweepSurplus`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op20_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleSweepSurplus ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, feeVaultTok, vaultPda, _, _, h0, hRD, hRFV, hRV,
    ndD, ndFV, ndV, hDLen, _, hVpOwnPre, hFVOwnPre, hVpOwnPost, hFVOwnPost, _, _, hGenFrame, _⟩ :=
    op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jfv, hjfv, rfl, hndFV⟩ := sIdx hB h0 hRFV ndFV; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have ⟨_, hUnch4⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjd hjv hjfv hndD hndD hndV hndFV hDSz hDSz (fun x hx h1 _ h3 h4 => hGenFrame x hx h1 h3 h4)
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
    obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
      have hOwnJ : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr]; exact hMOwn
      have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
        (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hVpOwnPre))
        (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hFVOwnPre))
      exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
    exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  exact receiptsBounded_of_2data_2spl df c metas signers ix sPost mKey hB hBnd hjd hjd hjv hjfv hndD hndD hndV hndFV
    hDSz hDSz (by decide) (by decide) hVpOwnPost hFVOwnPost (fun x hx h1 _ h3 h4 => hGenFrame x hx h1 h3 h4) (by rw [hMktEq]; exact Nat.le_refl _)

/-- **Op 21 (`ClaimReward`)** preserves `ChainReceiptsBounded` (writes ONLY `rewardAccrued` at off 360, disjoint from `totalInsShares` off 248!). -/
theorem targetTx_op21_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleClaimReward ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨_, dex, mkt, destTok, vaultPda, _, _, h0, hRD, hRM, hRDT, hRV,
    ndD, ndM, ndDT, ndV, hDLen, hMLen, _, _, hVpOwnPre, hDTOwnPre, hVpOwnPost, hDTOwnPost, _, _, hGenFrame, _⟩ :=
    op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, rfl, hndD⟩ := sIdx hB h0 hRD ndD; obtain ⟨jm, hjm, rfl, hndM⟩ := sIdx hB h0 hRM ndM
  obtain ⟨jdt, hjdt, rfl, hndDT⟩ := sIdx hB h0 hRDT ndDT; obtain ⟨jv, hjv, rfl, hndV⟩ := sIdx hB h0 hRV ndV
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm
  have h416 : MktOff.size.toNat = 416 := rfl; have h360 : MktOff.rewardAccrued.toNat = 360 := rfl
  have hPDm := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hMRewAcc := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by rw [hPDm]; omega)
  have hGenFull : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x → sPost.mem x = sPre.mem x :=
    fun x hx h1 h2 h3 h4 => hGenFrame x hx h1 (fun hin => h2 (by unfold inSpanNat at hin ⊢; rw [hMRewAcc] at hin; omega)) h3 h4
  have ⟨hHdrUnch, hUnch4⟩ := genFrame_2data_2spl_unch (df := df) hB hjd hjm hjv hjdt hndD hndM hndV hndDT hDSz hMSz hGenFull
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    have hMkt0 := hMkt; obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
    by_cases hHitM : (metas[jm]'hjm).key = mKey
    · have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
      have hOwnM : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = df.percProgId := by
        rw [hIm.2.2.2.2.1, hOr]; exact hMOwn
      have hNV : jm ≠ jv := fun h => by subst h; exact df.percProgNeSpl (hOwnM.symm.trans hVpOwnPre)
      have hNDT : jm ≠ jdt := fun h => by subst h; exact df.percProgNeSpl (hOwnM.symm.trans hDTOwnPre)
      have hMNeD : jm ≠ jd := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
      have h248 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.totalInsShares) (by rw [hPDm]; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
      have hShEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) =
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) :=
        readU64_eq_of_memEqRange (by rw [h248, hPDm]; have : MktOff.totalInsShares.toNat = 248 := rfl; omega) fun x hx => by
          have h248v : MktOff.totalInsShares.toNat = 248 := rfl; have h8v : (8 : UInt64).toNat = 8 := rfl
          unfold inSpan at hx; rw [h248] at hx
          have hInM : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (c.acctOrEmpty (metas[jm]'hjm).key).data.size x := by unfold inSpanNat; rw [hMSz]; omega
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hjm hndM).2 x hInM
          exact hGenFrame x hb.1
            (by have h := (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjd hMNeD hndM hndD x (by omega) (by omega)).1; rw [hDSz] at h; exact h)
            (fun hin => by unfold inSpanNat at hin; rw [hMRewAcc] at hin; omega)
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjv hNV hndM hndV x (by omega) (by omega)).2.2.1
            (slot_disj_other_nonDup c metas signers ix df.percProgId hB hjm hjdt hNDT hndM hndDT x (by omega) (by omega)).2.2.1
      exact commitTx_mktTotalInsShares_eq_of_slot df c metas signers ix sPost mKey hB hMkt0 hjm hHitM hndM (hHdrUnch jm hjm hndM hNV hNDT) hShEq
    · obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
        have hOwnJ : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
          rw [(slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1, hOr]; exact hMOwn
        have ⟨⟨a1, a2⟩, a3⟩ := hUnch4 j hj hnd (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
          (fun h => by subst h; exact hHitM hkj)
          (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hVpOwnPre))
          (fun h => by subst h; exact df.percProgNeSpl (hOwnJ.symm.trans hDTOwnPre))
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
      exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  exact receiptsBounded_of_2data_2spl df c metas signers ix sPost mKey hB hBnd hjd hjm hjv hjdt hndD hndM hndV hndDT
    hDSz hMSz (by decide) (by decide) hVpOwnPost hDTOwnPost hGenFull (by rw [hMktEq]; exact Nat.le_refl _)

/-- **Op 22 (`SetPortfolioMatcher`)** preserves `ChainReceiptsBounded`. -/
theorem targetTx_op22_receiptsBounded (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, _, _, hPLen, _, _, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ndP : sPre.mem pfl = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2
    obtain ⟨_, _, ha3, _⟩ := bind_ok_elim k0; exact (perc_requireNonDup_ok ha3).1
  obtain ⟨jp, hjp, rfl, hndP⟩ := sIdx hB h0 ⟨0, by omega, .zero⟩ ndP
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨_, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
  have hFitMc : PflOff.matcherCtx.toNat + (32 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jp]'hjp).key).data.size := by rw [hPSz]; decide
  exact receiptsBounded_of_typed_mut df c metas signers ix sPost mKey hB hMkt hBnd (· = jp)
    (fun j hj hnd =>
      ⟨fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.matcherCtx 32 hFitMc),
       fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.matcherCtx 32 hFitMc)⟩)
    (fun j hj hnd hne x hx => hFrame x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp hne hnd hndP hx PflOff.matcherCtx 32 hFitMc))
    (fun _ _ _ heq => by subst heq; exact Or.inr (Or.inr hPSz))

private theorem nonDup_of_marker (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hM : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker) :
    NonDup c metas signers j hj := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS
  cases hD : ((txAccSpecs c metas signers)[j]'hj').isDup with
  | false => exact hD
  | true =>
    simp only [hD, ↓reduceIte] at hS
    exact False.elim (hS.2 (hS.1.symm.trans hM))

private theorem accPtr_injective (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) :
    i = j := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hi' : i < (txAccSpecs c metas signers).length := hLenS ▸ hi
  have hj' : j < (txAccSpecs c metas signers).length := hLenS ▸ hj
  have hStrPos : ∀ k (hk : k < (txAccSpecs c metas signers).length), 8 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := by
    intro k hk
    have hS := hv.slotsValid k hk; unfold ValidAccSlot at hS
    cases hD : ((txAccSpecs c metas signers)[k]'hk).isDup with
    | true => unfold SerializedAccSpec.stride; simp [hD]
    | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds _ hS.2.2.2.2.2.2.2.2
      unfold SerializedAccSpec.stride; simp only [hD, Bool.false_eq_true, ↓reduceIte]; omega
  exact Classical.byContradiction fun hne => by
    have hD := hv.slots_disjoint hi' hj' hne
    have hSi := hStrPos i hi'; have hSj := hStrPos j hj'
    have hEqN := congrArg UInt64.toNat hEq
    rcases hD with d | d <;> omega

private theorem op23_matcher_extract_ins
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hPol : CpiPolicy df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hRew : ChainDexMktRewBpsLe df c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let sPre0 := serializeTx c metas signers ix df.percProgId
    ∃ (h6Lt : 6 < metas.length) (mkts : List AccountView) (mcLen : UInt64),
      (∀ j (hj : j < metas.length), j < 6 → NonDup c metas signers j hj) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat ∧
      mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId ∧
      (∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
        NonDup c metas signers idx hidx ∧
        m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size a →
        (∀ m ∈ mkts, ¬ UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a) →
        ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
        sPost.mem a = sPre0.mem a) ∧
      (∀ m ∈ mkts, sPost.readU64 (AccountView.dataPtr m + MktOff.totalInsShares) =
        sPre0.readU64 (AccountView.dataPtr m + MktOff.totalInsShares)) := by
  let sPre0 := serializeTx c metas signers ix df.percProgId
  let sPreW := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hSpEq : sPreW.stackSp = sPre0.stackSp := rfl
  have hMemW : sPreW.mem = sPre0.mem := rfl
  have hR32 : ∀ p, sPreW.readU32 p = sPre0.readU32 p := fun p => by unfold SvmState.readU32; rw [hMemW]
  have hR64 : ∀ p, sPreW.readU64 p = sPre0.readU64 p := fun p => by unfold SvmState.readU64; simp only [hR32]
  have hUPk : ∀ p, UserSecurity.readPubkey sPreW p = UserSecurity.readPubkey sPre0 p := fun p => by unfold UserSecurity.readPubkey; simp only [hR64]
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw df.percProgId hCpi hPol
  obtain ⟨n, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, afterMkts, ix0, progId0, mkts,
    hP0, hN1, hN2, hN3, hN4, hN5, hk1, hk8, hnk, hMktsLen, _, _,
    _, hDexLen, _, _, hTpLen, _, _, hLpLen, _,
    _, _, _, _, hMpNeP, hMcOwn, hNd05, hMktReach, hMktValid, hBody⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw (by rw [hSpEq, hRes.1]; decide) (by rw [hSpEq, hRes.1]; decide) hCall
  have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
      (h : m sPreW = .ok v sPreW) => by
    have h1 := hCfs.1 defaultCpiHandler sPreW _ v h; rwa [show { sPreW with cpiHandler := defaultCpiHandler } = sPre0 from with_cpi_default hRes.2.2.1] at h1
  have hP0_0 := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0
  have hProgInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB hP0_0
  have hProgEq := parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0_0
  have hv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv] at hP0_0; cases hP0_0
  have hnNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = metas.length := by
    rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  have h6Lt : 6 < metas.length := by omega
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
    have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
  have hR0 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) := .zero
  have hR1 := UserSecurity.CursorReachableN.next hR0 (hCpi0 (cfs_nextCursor _) hN1)
  have hR2 := UserSecurity.CursorReachableN.next hR1 (hCpi0 (cfs_nextCursor _) hN2)
  have hR3 := UserSecurity.CursorReachableN.next hR2 (hCpi0 (cfs_nextCursor _) hN3)
  have hR4 := UserSecurity.CursorReachableN.next hR3 (hCpi0 (cfs_nextCursor _) hN4)
  have hR5 := UserSecurity.CursorReachableN.next hR4 (hCpi0 (cfs_nextCursor _) hN5)
  have hIdxOfReach : ∀ (idx : Nat) (hidx : idx < metas.length) (a : AccountView),
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 idx a →
      a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx := fun idx hidx a hr =>
    ChainOpFrames.cursorReachable_accPtr hv idx a (by rw [hLenS]; exact hidx) (hAcc0 ▸ hr)
  have hTpEq := hIdxOfReach 1 (by omega) _ hR1; have hToEq := hIdxOfReach 2 (by omega) _ hR2
  have hLpEq := hIdxOfReach 3 (by omega) _ hR3; have hMpEq := hIdxOfReach 4 (by omega) _ hR4
  have hMcEq := hIdxOfReach 5 (by omega) _ hR5
  have hND0 : NonDup c metas signers 0 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      ((congrFun hMemW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).symm.trans hNd05.1)
  have hND1 : NonDup c metas signers 1 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hTpEq]; exact (congrFun hMemW takerPfl).symm.trans hNd05.2.1)
  have hND2 : NonDup c metas signers 2 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hToEq]; exact (congrFun hMemW takerOwner).symm.trans hNd05.2.2.1)
  have hND3 : NonDup c metas signers 3 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hLpEq]; exact (congrFun hMemW lpPfl).symm.trans hNd05.2.2.2.1)
  have hND4 : NonDup c metas signers 4 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hMpEq]; exact (congrFun hMemW matcherProg).symm.trans hNd05.2.2.2.2.1)
  have hND5 : NonDup c metas signers 5 (by omega) :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hMcEq]; exact (congrFun hMemW matcherCtx).symm.trans hNd05.2.2.2.2.2)
  have hND05All : ∀ j (hj : j < metas.length), j < 6 → NonDup c metas signers j hj := by
    intro j hj hj6
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hDSz  := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 ((hR64 _).symm.trans hDexLen)
  have hTpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 1) (by omega) hND1 ((hR64 _).symm.trans (hTpEq ▸ hTpLen))
  have hLpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 ((hR64 _).symm.trans (hLpEq ▸ hLpLen))
  have hMcInfo := slotInfo c metas signers ix df.percProgId hB (j := 5) (by omega) hND5
  have hMpInfo := slotInfo c metas signers ix df.percProgId hB (j := 4) (by omega) hND4
  have hLpInfo := slotInfo c metas signers ix df.percProgId hB (j := 3) (by omega) hND3
  let mcLen : UInt64 := sPre0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)
  have hMcLenNat : mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size :=
    (slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 5) (by omega) hND5 rfl).symm
  have hDexVB := serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 (sz := DexOff.size) (by rw [hDSz]; decide)
  have hCombMc : ∀ d a, UserSecurity.CursorReachableN matcherCtx sPreW d a →
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) sPre0 (5 + d) a := by
    intro d a hr; induction hr with | zero => exact hR5 | next _ hst ih => exact .next ih (hCpi0 (cfs_nextCursor _) hst)
  have ⟨hAfterReach, hAfterNd, hMktReachR⟩ := hMktReach (fun d a hd hr => by
    have hidx : 5 + d < metas.length := by omega
    rw [hIdxOfReach (5 + d) hidx a (hCombMc d a hr)]
    have hPtrN := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hidx))
    have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
    refine ⟨by omega, fun hM => ?_⟩
    have hnd := nonDup_of_marker c metas signers ix df.percProgId hB hidx hM
    have hIA := slotInfo c metas signers ix df.percProgId hB hidx hnd
    omega) hDexVB hProgInfo.1 hProgInfo.2.1
  have hMktIdx : ∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
      NonDup c metas signers idx hidx ∧
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat := fun m hm => by
    obtain ⟨d, hd, hrm, hmLen, hmNd⟩ := hMktReachR m hm; have hidx : 5 + (d + 1) < metas.length := by omega
    have hEq := hIdxOfReach (5 + (d + 1)) hidx m (hCombMc (d + 1) m hrm)
    have hnd := nonDup_of_marker c metas signers ix df.percProgId hB hidx (by rw [← hEq]; exact hmNd)
    exact ⟨5 + (d + 1), hidx, by omega, hnd, hEq,
      slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hidx hnd ((hR64 _).symm.trans (hEq ▸ hmLen))⟩
  have hMktVB : ∀ m ∈ mkts, UserSecurity.ValidAccBuf m MktOff.size := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm
    exact serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hidx hnd (by rw [hSz]; decide)
  have ⟨hMktMetaPre, _⟩ := hMktValid hDexVB hProgInfo.1 hProgInfo.2.1 hMktVB
  have hSlotDataDisj : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
      NonDup c metas signers i hi → NonDup c metas signers j hj →
      ∀ (li lj : UInt64), li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size → lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
        UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := fun {i j} hi hj hij hndi hndj li lj hli hlj =>
    slot_disj_data_pair c metas signers ix df.percProgId hB hi hj hij hndi hndj hli hlj
  have hMcDisjData : ∀ {j : Nat} (hj : j < metas.length), j ≠ 5 → NonDup c metas signers j hj →
      ∀ (lj : UInt64), lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ∀ a, UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj a →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun {j} hj hj5 hndj lj hlj a ha => by
    rw [hMcEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hj5.symm hND5 hndj
    have hPD := ChainOpSplSwaps.dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold UserSecurity.inSpan at ha; rw [hPD] at ha
    rcases hD with d | d <;> omega
  have hMpKeyB : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧ (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 := by
    rw [hMpEq, ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
  have hProgEqU : UserSecurity.readPubkey sPreW
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
      ⟨df.percProgId.w0, df.percProgId.w1, df.percProgId.w2, df.percProgId.w3⟩ := by
    rw [hUPk]
    have h0 := congrArg Pubkey.w0 hProgEq; have h1 := congrArg Pubkey.w1 hProgEq
    have h2 := congrArg Pubkey.w2 hProgEq; have h3 := congrArg Pubkey.w3 hProgEq
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨h0, h1, h2, h3⟩
  have hExtraReq : 7 + k.toNat ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat →
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
      (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
      (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
      UserSecurity.readPubkey sPreW (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey sPreW (AccountView.keyPtr matcherCtx) ∧
      UserSecurity.readPubkey sPreW (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey sPreW (AccountView.keyPtr matcherCtx) := by
    intro h7k
    have hIdx6k : 5 + (k.toNat + 1) < metas.length := by omega
    have hAfEq := hIdxOfReach (5 + (k.toNat + 1)) hIdx6k afterMkts (hCombMc (k.toNat + 1) afterMkts hAfterReach)
    have hAfLo : UserSecurity.ACC_MEM_LO.toNat ≤ afterMkts.toNat := by
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      rw [hAfEq]; have := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hIdx6k)); omega
    have hNdAf := nonDup_of_marker c metas signers ix df.percProgId hB hIdx6k
      (by rw [← hAfEq]; exact hAfterNd h7k hAfLo)
    have hAfInfo := slotInfo c metas signers ix df.percProgId hB hIdx6k hNdAf
    have hAfK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧ (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 := by
      rw [hAfEq, ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
    have hLpK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧ (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 := by
      rw [hLpEq, ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
    have hAfNeMc : UserSecurity.readPubkey sPreW (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey sPreW (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hAfEq, hMcEq, hAfInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers hIdx6k (by omega) (by omega) hNdAf hND5 hL
    have hLpNeMc : UserSecurity.readPubkey sPreW (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey sPreW (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hLpEq, hMcEq, hLpInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) hND3 hND5 hL
    exact ⟨hAfK.1, hAfK.2, hLpK.1, hLpK.2, hAfNeMc, hLpNeMc⟩
  have hMktVL2 : ∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr m)
      (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; rw [hTpEq, hLpEq]
    exact vl2_of_eq c metas signers ix df.percProgId hB (by omega) hidx (by omega) (by omega)
      hND0 hnd hND1 hND3 hDSz hSz hTpSz hLpSz (by decide)
  have hMktRewLe : ∀ m ∈ mkts, (sPre0.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; obtain ⟨hMO, _, hMM, _⟩ := hMktMetaPre _ hm
    have hIm := slotInfo c metas signers ix df.percProgId hB hidx hnd
    cases hC : c.accts (metas[idx]'hidx).key with
    | none => have hEmp : (c.acctOrEmpty (metas[idx]'hidx).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hSz] at hEmp; exact absurd hEmp (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[idx]'hidx).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := hOr ▸ hSz
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hidx hnd 0 (by rw [hOr, hOldSz]; decide)
        rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h.symm.trans ((hR32 _).symm.trans hMM)
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hidx hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
      rw [h64]; exact hRew _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user ((hUPk _).symm.trans (hMO.trans (hUPk _)))).trans hProgEq) hOldSz hMagM
  obtain ⟨_, hFrameW, _, _, _, _, _, _, _, _, _, _, _, hMktInsPresW⟩ :=
    hBody mcLen (by rw [hMcEq]; exact hR64 _) hDexVB
      (by rw [hMcEq]; exact hMcInfo.1) (by rw [hMcEq, hMcLenNat]; exact hMcInfo.2.1)
      hMpKeyB.1 hMpKeyB.2 hProgInfo.1 hProgInfo.2.1 hProgEqU hExtraReq hMktVB hMktVL2
      (fun x hx y hy hxy => by
        obtain ⟨ix1, hix1, _, hnd1, rfl, hSz1⟩ := hMktIdx x hx; obtain ⟨ix2, hix2, _, hnd2, rfl, hSz2⟩ := hMktIdx y hy
        exact hSlotDataDisj hix1 hix2 (fun h => hxy (by subst h; rfl)) hnd1 hnd2 MktOff.size MktOff.size (by rw [hSz1]; exact Nat.le_refl _) (by rw [hSz2]; exact Nat.le_refl _))
      (hMcDisjData (j := 0) (by omega) (by decide) hND0 DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (by rw [hTpEq]; exact hMcDisjData (j := 1) (by omega) (by decide) hND1 PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
      (by rw [hLpEq]; exact hMcDisjData (j := 3) (by omega) (by decide) hND3 PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
      (fun m hm => by
        obtain ⟨idx, hidx, hge6, hnd, rfl, hSz⟩ := hMktIdx m hm
        exact hMcDisjData hidx (by omega) hnd MktOff.size (by rw [hSz]; exact Nat.le_refl _))
      (fun m hm => by rw [hR64]; exact hMktRewLe m hm)
  have hMcOwnerNePerc : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := fun hEq =>
    readPubkey_ne_of_user (fun h => hMpNeP ((hUPk _).trans (h.trans (hUPk _).symm))) <|
      (readPubkey_eq_of_user ((hUPk _).symm.trans (hMcOwn.trans (hUPk _)))).symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hProgEq.symm))
  exact ⟨h6Lt, mkts, mcLen, hND05All, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMktIdx,
    fun a hLo h0 h1 h3 hM h5 => (hFrameW a hLo h0 (by rw [hTpEq]; exact h1) (by rw [hLpEq]; exact h3) hM (by rw [hMcEq]; exact h5)).trans (congrFun hMemW a),
    fun m hm => (hMktInsPresW m hm).2.1.trans (hR64 _)⟩

/-- **Op 23 (`TradeWithMatcher`)** preserves `ChainReceiptsBounded` under ANY matcher CPI satisfying
    `CpiPolicy df.percProgId hCpi` — ZERO `hMatcherLaw`, ZERO `hNoDup`! -/
theorem targetTx_op23_matcher_receiptsBounded
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) (mKey : Pubkey)
    (hPol : CpiPolicy df.percProgId hCpi)
    (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c) (hRew : ChainDexMktRewBpsLe df c) (hBnd : ChainReceiptsBounded df mKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  let sPre0 := serializeTx c metas signers ix df.percProgId
  obtain ⟨h6Lt, mkts, mcLen, hND05, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMktIdx, hFrame, hMktShEq⟩ :=
    op23_matcher_extract_ins df c metas signers ix hCpi sPost hPol hB hRew hCall
  have hMktMemInfo : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      NonDup c metas signers j hj ∧
      (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => by
    obtain ⟨idx, hidx, _, hnd, hEq, hSz⟩ := hMktIdx _ hm
    have hji : j = idx := accPtr_injective c metas signers ix df.percProgId hB hj hidx hEq
    subst hji; exact ⟨hnd, hSz⟩
  have hFrameOf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ k' (hk' : k' < metas.length) (len : UInt64), len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
        (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x) →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
      sPost.mem x = sPre0.mem x := fun x hLo hOut hNotMc =>
    hFrame x hLo (hOut 0 (by omega) DexOff.size (by rw [hDSz]; exact Nat.le_refl _) (Or.inl rfl))
      (hOut 1 (by omega) PflOff.size (by rw [hTpSz]; exact Nat.le_refl _) (Or.inr (Or.inl rfl)))
      (hOut 3 (by omega) PflOff.size (by rw [hLpSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inl rfl))))
      (fun m hm => by obtain ⟨idx, hidx, _, _, rfl, hSz⟩ := hMktIdx m hm; exact hOut idx hidx MktOff.size (by rw [hSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inr hm))))
      hNotMc
  have hTagNonDup : ∀ k' (hk' : k' < metas.length),
      (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
      NonDup c metas signers k' hk' := fun k' hk' hTag => by
    rcases hTag with rfl | rfl | rfl | hm
    · exact hND05 0 hk' (by decide)
    · exact hND05 1 hk' (by decide)
    · exact hND05 3 hk' (by decide)
    · exact (hMktMemInfo k' hk' hm).1
  have hOwnUnch : ∀ (j : Nat) (hj : j < metas.length), NonDup c metas signers j hj →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre0.mem x :=
    fun j hj hndj x hx => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
      have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
      have hP40 := ChainOpSplSwaps.ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      refine hFrameOf x (hNB.1 x (Or.inl hx)).1 (fun k' hk' len hfit hTag =>
        hdr_not_in_data c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inl hx) len hfit) ?_
      by_cases hj5 : j = 5
      · subst hj5; unfold inSpanNat at hx
        rw [show accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 40 = AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) from rfl, hP40] at hx; omega
      · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
        have hBnd := hNB.1 x (Or.inl hx); have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rcases hD with d | d <;> omega
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length), j ≠ 5 → NonDup c metas signers j hj →
      SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hj5 hndj => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
    refine ⟨hOwnUnch j hj hndj, fun x hx => hFrameOf x (hNB.1 x (Or.inr hx)).1 (fun k' hk' len hfit hTag =>
      hdr_not_in_data c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inr hx) len hfit) ?_⟩
    have hBnd := hNB.1 x (Or.inr hx); have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rcases hD with d | d <;> omega
  have hUnchSlot : ∀ (j : Nat) (hj : j < metas.length), NonDup c metas signers j hj →
      j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 → accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts →
      SlotUnch c metas signers ix df.percProgId sPost j hj := fun j hj hndj h0' h1' h3' h5' hNM => by
    have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm h5') (hND05 5 (by omega) (by decide)) hndj
    refine ⟨hHdrUnch j hj h5' hndj, fun x hx => hFrameOf x (hNB.2 x hx).1 (fun k' hk' len hfit hTag => ?_) ?_⟩
    · have hne : j ≠ k' := fun h => by subst h; rcases hTag with rfl | rfl | rfl | hm <;> contradiction
      exact data_not_in_other_data c metas signers ix df.percProgId hB hj hk' hne hndj (hTagNonDup k' hk' hTag) hx len hfit
    · have hBnd := hNB.2 x hx; have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rcases hD with d | d <;> omega
  have hMktEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
    by_cases hHit : ∃ jm, ∃ hjm : jm < metas.length, (metas[jm]'hjm).key = mKey ∧ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∈ mkts
    · obtain ⟨jm, hjm, hHitM, hInM⟩ := hHit
      have hndJm := (hMktMemInfo jm hjm hInM).1
      have hJmNe5 : jm ≠ 5 := by
        obtain ⟨idx, hidx, hge6, _, hEq, _⟩ := hMktIdx _ hInM
        have := accPtr_injective c metas signers ix df.percProgId hB hjm hidx hEq; omega
      exact commitTx_mktTotalInsShares_eq_of_slot df c metas signers ix sPost mKey hB hMkt hjm hHitM hndJm (hHdrUnch jm hjm hJmNe5 hndJm) (hMktShEq _ hInM)
    · obtain ⟨mA, hMAcc, hMOwn, hMSz0, _⟩ := hMkt
      obtain ⟨mA', hM', hO', hD', _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost mKey mA hB hMAcc fun j hj hkj hndj => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMAcc]
        have hU := hUnchSlot j hj hndj
          (fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide))
          (fun h => by subst h; rw [hOr, hMSz0] at hTpSz; exact absurd hTpSz (by decide))
          (fun h => by subst h; rw [hOr, hMSz0] at hLpSz; exact absurd hLpSz (by decide))
          (fun h => by subst h; exact hMcOwnerNePerc (by rw [hOr]; exact hMOwn))
          (fun hm => hHit ⟨j, hj, hkj, hm⟩)
        exact ⟨hU.1.1, hU.1.2, fun x hx => hU.2 x (by rw [hOr]; exact hx)⟩
      exact mktTotalInsShares_eq_of_unch hMAcc ⟨mA', hM', hO', hD'⟩
  refine commitTx_receiptsBounded_of_slots df c metas signers sPost mKey hBnd (by rw [hMktEq]; exact Nat.le_refl _) fun k j hj hkj hndj _ hL' => ?_
  have h5' : j ≠ 5 := fun h => by
    subst h; have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
    have hP40 := ChainOpSplSwaps.ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by omega)
    have hO := hOwnUnch 5 hj hndj
    have hEqO : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) = (c.acctOrEmpty (metas[5]'hj).key).owner :=
      (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
        (by rw [hP40]; omega) (by rw [hP40]; omega) fun x _ hx => hO x hx).trans hI.2.2.2.2.1
    exact hMcOwnerNePerc (hEqO.symm.trans hL'.1)
  have ⟨_, hL⟩ := hHdrUnch j hj h5' hndj
  by_cases hInM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts
  · exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hndj hL (by rw [(hMktMemInfo j hj hInM).2]; decide))
  · have h0' : j ≠ 0 := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hndj hL (by rw [hDSz]; decide))
    have h1' : j ≠ 1 := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hndj hL (by rw [hTpSz]; decide))
    have h3' : j ≠ 3 := fun h => by subst h; exact absurd hL' (slot_size_ne_ins_not_live df c metas signers ix sPost mKey hB hj hndj hL (by rw [hLpSz]; decide))
    exact slot_unchanged_preserves_liveIns df c metas signers ix sPost mKey hB hj hkj hndj (hUnchSlot j hj hndj h0' h1' h3' h5' hInM) hL'

/-! ===========================================================================
    SECTION 6: TOP-LEVEL `targetTx` DISCHARGE & `hPosShares`-FREE `ChainTrace`
    =========================================================================== -/

private theorem ite_ok_elim {α : Type} {c : Bool} {t e : SolanaM α} {s s' : SvmState} {v : α}
    (h : (if c = true then t else e) s = .ok v s') : (t s = .ok v s') ∨ (e s = .ok v s') := by
  by_cases hc : c = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
  · exact Or.inl h
  · exact Or.inr h

/-- **COMPLETE 24-OPCODE `targetTx` DISCHARGE WITH ZERO `hPosShares`!**
    Given `ChainWatchInv df u pKey mKey rKey c`, `ChainReceiptsBounded df mKey c`, and
    `0 < chainInsReceiptShares c rKey`, EVERY successful call to `Percolator.Program.dispatch`
    preserves BOTH `ChainStepOk df u pKey mKey rKey c c'` AND `ChainReceiptsBounded df mKey c'` —
    discharging `0 < chainMktTotalInsShares c' mKey` as a theorem for Op 9! -/
theorem targetTx_preserves_chain_invariants_no_hPosShares
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hBnd : ChainReceiptsBounded df mKey c)
    (hRecPos : 0 < chainInsReceiptShares c rKey)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) ∧
    ChainReceiptsBounded df mKey (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op0_ok df c metas signers ix sPost hB hInv k2, targetTx_op0_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · unfold Program.handleUpdateCreateFee at k2; cases k2
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op2_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2, targetTx_op2_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · unfold Program.handleUpdateMarketAuth at k2; cases k2
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op4_ok df c metas signers ix sPost hB hInv k2, targetTx_op4_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op5_ok df c metas signers ix sPost hB hInv k2, targetTx_op5_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op6_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2, targetTx_op6_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op7_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2, targetTx_op7_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op8_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2, targetTx_op8_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op9_ok_no_hPosShares df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv hBnd hRecPos k2
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op10_ok df c metas signers ix sPost hB hInv k2, targetTx_op10_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op11_ok df c metas signers ix sPost hNotSig hB hInv k2, targetTx_op11_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hInv.2.2.2.2 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op12_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2, targetTx_op12_receiptsBounded df c metas signers ix sPost mKey hB hInv.1 hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op13_ok df c metas signers ix sPost hB hInv k2, targetTx_op13_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op14_ok df c metas signers ix sPost hB hInv k2, targetTx_op14_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op15_ok df c metas signers ix sPost hB hInv k2, targetTx_op15_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op16_ok df c metas signers ix sPost hB hInv k2, targetTx_op16_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op17_ok df c metas signers ix sPost hB hInv k2, targetTx_op17_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op18_ok df c metas signers ix sPost hB hInv k2, targetTx_op18_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op19_ok df c metas signers ix sPost hNotSig hB hInv k2, targetTx_op19_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op20_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2, targetTx_op20_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op21_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2, targetTx_op21_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2; · exact ⟨targetTx_op22_ok df c metas signers ix sPost hNotSig hB hInv k2, targetTx_op22_receiptsBounded df c metas signers ix sPost mKey hB hInv.2.2.1 hBnd k2⟩
  rcases ite_ok_elim k2 with k2 | k2
  · exact absurd k2 (ChainOpFrames.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide))
  · cases k2

/-- **UNIFIED `hPosShares`-FREE MULTI-TX PRESERVATION (T1 + T3 + T4 + `ChainReceiptsBounded`)!**
    Operates directly over `ChainBridge.PercolatorBoundedTrace` (ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`). -/
theorem percolator_boundedTrace_preserves_t1_t3_t4
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u) (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < chainInsReceiptShares c₀ rKey)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainWatchInv df u pKey mKey rKey cₙ ∧
    ChainReceiptsBounded df mKey cₙ ∧
    chainPflCapital c₀ pKey ≤ chainPflCapital cₙ pKey ∧
    chainMktInsurance c₀ mKey * chainMktTotalInsShares cₙ mKey ≤ chainMktInsurance cₙ mKey * chainMktTotalInsShares c₀ mKey ∧
    chainInsReceiptShares cₙ rKey = chainInsReceiptShares c₀ rKey ∧
    ((chainInsReceiptShares c₀ rKey * chainMktInsurance c₀ mKey) / chainMktTotalInsShares c₀ mKey ≤
     (chainInsReceiptShares cₙ rKey * chainMktInsurance cₙ mKey) / chainMktTotalInsShares cₙ mKey) := by
  have hShPosOf : ∀ {c : Chain}, ChainMktInsOk df mKey c → 0 < chainMktTotalInsShares c mKey := fun hM => by
    obtain ⟨_, hMktEq, _, _, _, _, _, _, _, hShPos⟩ := hM; unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hMktEq]; exact hShPos
  have hExtNotSig : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers →
      u ∉ signers ∧ df.vaultPdaKey ∉ signers := fun signers hS =>
    ⟨fun hu => (hS u hu).elim (fun h => hNotAllowed h.1) (fun h => hInboundNeU u h.1 rfl),
     fun hv => (hS df.vaultPdaKey hv).elim (fun h => h.2 tcb.vaultPdaIsOffCurve) (fun h => hInboundNeVault df.vaultPdaKey h.1 rfl)⟩
  have hExecOk : ∀ (c1 : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
      ChainWatchInv df u pKey mKey rKey c1 → ChainReceiptsBounded df mKey c1 → 0 < chainInsReceiptShares c1 rKey →
      u ∉ signers → df.vaultPdaKey ∉ signers → AgaveTxBounds c1 metas signers ix →
      ChainStepOk df u pKey mKey rKey c1 (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix) ∧
      ChainReceiptsBounded df mKey (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix) :=
    fun c1 metas signers ix hInv1 hBnd1 hRecPos1 hNotSig hVaultNotSig hBounds => by
      unfold executeChainTxn; dsimp only
      cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
      | err _ _ => exact ⟨⟨hInv1, Nat.le_refl _, Nat.le_refl _, rfl⟩, hBnd1⟩
      | ok v sPost => cases v; exact targetTx_preserves_chain_invariants_no_hPosShares df tcb c1 metas signers ix sPost hNotSig hVaultNotSig hBounds hInv1 hBnd1 hRecPos1 hDisp
  induction hTr with
  | refl => exact ⟨hInv₀, hBnd₀, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | @step c1 c2 _ hStep ih =>
      obtain ⟨hInv₁, hBnd₁, hCap₀₁, hNav₀₁, hSh₀₁, _⟩ := ih
      have hRecPos₁ : 0 < chainInsReceiptShares c1 rKey := by rw [hSh₀₁]; exact hRecPos₀
      have ⟨hStepOk, hBnd₂⟩ :
          ChainStepOk df u pKey mKey rKey c1 c2 ∧
          ChainReceiptsBounded df mKey c2 := by
        cases hStep with
        | tick hSlot hAccts =>
            have hUnch : ∀ k old, c1.accts k = some old → ∃ a', c2.accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data :=
              fun k old h => ⟨old, by rw [hAccts]; exact h, rfl, rfl⟩
            have ⟨hU, hC⟩ := chainIdleUser_of_unchanged hInv₁.2.1 (hUnch pKey)
            have ⟨hM, hN⟩ := chainMktIns_of_unchanged hInv₁.2.2.1 (hUnch mKey)
            have ⟨hR, hS⟩ := chainInsReceipt_of_unchanged hInv₁.2.2.2.1 (hUnch rKey)
            exact ⟨⟨⟨chainDex_of_unchanged hInv₁.1 (hUnch df.dexKey) (hUnch df.vaultTokKey), hU, hM, hR,
              fun k a hA => hInv₁.2.2.2.2 k a (by rw [← hAccts]; exact hA)⟩, hC, hN, hS⟩,
              receiptsBounded_tick hAccts hBnd₁⟩
        | externalTx hProgOwned hNoNew hSplAuth _ =>
            exact ⟨percolator_chainStep_external_preserves_all df tcb hInv₁ hProgOwned hNoNew hSplAuth,
              receiptsBounded_externalTx hInv₁.2.2.1 hBnd₁ hProgOwned hNoNew⟩
        | targetTx metas signers ix hSign hBounds =>
            exact hExecOk c1 metas signers ix hInv₁ hBnd₁ hRecPos₁ (fun hu => hNotAllowed (hSign u hu).1)
              (offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)) hBounds
        | inboundCpi metas signers ix hSign hBounds =>
            have ⟨hNotSig, hVaultNotSig⟩ := hExtNotSig signers hSign
            exact hExecOk c1 metas signers ix hInv₁ hBnd₁ hRecPos₁ hNotSig hVaultNotSig hBounds
        | matcherTx metas signers ix hCpi hPol hOp23 hSign hBounds =>
            unfold executeChainTxnWithCpi; dsimp only
            cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
            | err _ _ =>
                exact ⟨⟨hInv₁, Nat.le_refl _, Nat.le_refl _, rfl⟩, hBnd₁⟩
            | ok v sPost =>
                cases v
                have hOp23Call : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) = .ok () sPost := by
                  unfold Program.dispatch at hDisp
                  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
                  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
                  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
                  have hRes1 := serializeTx_resets_runtime c1 metas signers ix df.percProgId
                  have h0' := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler _ _ _ h0
                  rw [show { serializeTxWithCpi c1 metas signers ix df.percProgId hCpi with cpiHandler := defaultCpiHandler } =
                    serializeTx c1 metas signers ix df.percProgId from with_cpi_default hRes1.2.2.1] at h0'
                  rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c1 metas signers ix df.percProgId hBounds.1 hBounds.2.1 hBounds.2.2)] at h0'; cases h0'
                  have hop23 : op = IxOp.tradeWithMatcher := by
                    rw [hop]; change (serializeTx c1 metas signers ix df.percProgId).mem _ = _
                    simpa [u64_add_0] using (serializeTx_ix_byte c1 metas signers ix df.percProgId hBounds.2.2 (i := 0) (by omega)).trans hOp23.2
                  rw [hop23] at k2
                  simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth, IxOp.updateOracle,
                    IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
                    IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.forceClosePair,
                    IxOp.resolveMarket, IxOp.claimResolved, IxOp.tombstoneMarket, IxOp.closeAccount, IxOp.sweepSurplus,
                    IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using k2
                exact ⟨targetTx_op23_matcher_ok df c1 metas signers ix hCpi sPost hPol (hExtNotSig signers hSign).1 hBounds hInv₁ hOp23Call,
                  targetTx_op23_matcher_receiptsBounded df c1 metas signers ix hCpi sPost mKey hPol hBounds hInv₁.2.2.1 hInv₁.2.2.2.2 hBnd₁ hOp23Call⟩
      obtain ⟨hInv₂, hCap₁₂, hNav₁₂, hSh₁₂⟩ := hStepOk
      have hNav₀₂ := T4.nav_ratio_trans hNav₀₁ hNav₁₂ (hShPosOf hInv₁.2.2.1)
      have hSh₀₂ : chainInsReceiptShares c2 rKey = chainInsReceiptShares c₀ rKey := hSh₁₂.trans hSh₀₁
      refine ⟨hInv₂, hBnd₂, Nat.le_trans hCap₀₁ hCap₁₂, hNav₀₂, hSh₀₂, ?_⟩
      rw [hSh₀₂]; exact T4.nav_ratio_redemption_monotone (chainInsReceiptShares c₀ rKey) (hShPosOf hInv₀.2.2.1) (hShPosOf hInv₂.2.2.1) hNav₀₂

/-- Z1 corollary: `maxFrontBps = 0` and non-tombstoned market status are preserved across ANY `PercolatorBoundedTrace`. -/
theorem percolator_boundedTrace_z1_maxFrontBps_zero_preserved
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u) (hInbNeUser : ∀ k, allowedInboundPdas k → k ≠ u)
    (hInbNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hInv₀ : ChainWatchInv df u pKey mKey rKey c₀)
    (hBnd₀ : ChainReceiptsBounded df mKey c₀)
    (hRecPos₀ : 0 < chainInsReceiptShares c₀ rKey)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ∃ aN, cₙ.accts mKey = some aN ∧ ChainIsInitMarket df.percProgId aN ∧
      byteArrayRead aN.data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
      LeanSVM.Verify.byteArrayReadU16 aN.data MktOff.maxFrontBps.toNat = 0 := by
  obtain ⟨mA, hmEq, hmOwn, hmSz, hmMag, _, hmSt, hmMfb0, _, _⟩ :=
    (percolator_boundedTrace_preserves_t1_t3_t4 df tcb hNotAllowed hInbNeUser hInbNeVault hInv₀ hBnd₀ hRecPos₀ hTr).1.2.2.1
  exact ⟨mA, hmEq, ⟨hmOwn, hmSz, hmMag⟩, hmSt, hmMfb0⟩

end Percolator.Verify.InsReceiptSum
