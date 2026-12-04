/-
  Percolator.Verify.ChainCommit
  **Persistent Account-Database `Chain` Invariants & `serializeTx`/`commitTx` Frame Bridges**:

  Clean reusable foundation for discharging `hTargetCommit` across ALL 24 compiled opcodes
  of `Percolator.Program.dispatch` directly on `LeanSVM.Verify`'s persistent Account-Database
  `Chain` / `serializeTx` / `commitTx`:
    1. Persistent `Chain` invariants:
       - `ChainDexConserved df c` (5-bucket conservation `C+I+R+S+F = V ≤ SPL`, SPL v1 `is_native = 0`),
       - `ChainIdleUserOk df u pKey c` + `chainPflCapital` (Prize 3),
       - `ChainMktInsOk df mKey c` + `chainMktInsurance` / `chainMktTotalInsShares` (Prizes 1 & 2),
       - `ChainInsReceiptOk df u mKey rKey c` + `chainInsReceiptShares` (Prizes 1 & 2 receipt),
       - `ChainDexMktRewBpsLe df c` (birth-immutable `rewardBps ≤ BPS_DEN` on `df.dexKey` markets).
    2. `serializeTx` → `SvmState` slot lookup, key uniqueness, data byte equality, signer rule,
       `TxSlotsWellFormed`, and `hSlotDisj` (for `ChainOp12Swap`).
    3. `commitTx` data-only preservation (`commitTx_data_unchanged_of_mem_agree`, permitting
       lamport changes!), updated-slot readers (`commitTx_slot_read`), SPL non-native credit
       preservation (`commitTx_spl_credit_preserves`), and `ChainDexMktRewBpsLe` preservation.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainOpFrames
import Percolator.Verify.ChainOpSplSwaps
import Percolator.Verify.ChainOpInsSwaps
import Percolator.Verify.ChainOp12Swap

namespace Percolator.Verify.ChainCommit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps

/-! ===========================================================================
    SECTION 1: PERSISTENT `Chain` INVARIANTS (T1 / T3 / T4Ins / T4InsReceipt)
    =========================================================================== -/

/-- Persistent DEX 5-bucket conservation & non-native SPL Token v1 vault backing on `Chain`! -/
def ChainDexConserved (df : DeploymentFacts) (c : Chain) : Prop :=
  ∃ (dexAcct vaultAcct : ChainAcct),
    df.vaultTokKey = df.vaultPdaKey ∧
    c.accts df.dexKey = some dexAcct ∧
    c.accts df.vaultTokKey = some vaultAcct ∧
    dexAcct.owner = df.percProgId ∧
    dexAcct.data.size = DexOff.size.toNat ∧
    byteArrayReadU32 dexAcct.data DexOff.magic.toNat = MAGIC_DEX ∧
    byteArrayReadPubkey dexAcct.data DexOff.vaultPda.toNat = df.vaultTokKey ∧
    vaultAcct.isInitSplTokenV1 ∧
    vaultAcct.splOwner = df.vaultPdaKey ∧
    vaultAcct.splDelegateOpt = 0 ∧
    vaultAcct.splIsNative = 0 ∧
    (byteArrayReadU64 dexAcct.data DexOff.totalCapital.toNat).toNat +
    (byteArrayReadU64 dexAcct.data DexOff.totalInsurance.toNat).toNat +
    (byteArrayReadU64 dexAcct.data DexOff.totalResidual.toNat).toNat +
    (byteArrayReadU64 dexAcct.data DexOff.totalSurplus.toNat).toNat +
    (byteArrayReadU64 dexAcct.data DexOff.totalRewards.toNat).toNat =
    (byteArrayReadU64 dexAcct.data DexOff.vaultBalance.toNat).toNat ∧
    (byteArrayReadU64 dexAcct.data DexOff.vaultBalance.toNat).toNat ≤ vaultAcct.splAmount.toNat

/-- Persistent idle, non-delegated user portfolio on `Chain` (Prize 3). -/
def ChainIdleUserOk (df : DeploymentFacts) (u pKey : Pubkey) (c : Chain) : Prop :=
  ∃ (pflAcct : ChainAcct),
    c.accts pKey = some pflAcct ∧
    pflAcct.owner = df.percProgId ∧
    pflAcct.data.size = PflOff.size.toNat ∧
    byteArrayReadU32 pflAcct.data PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
    byteArrayReadPubkey pflAcct.data PflOff.dex.toNat = df.dexKey ∧
    byteArrayReadPubkey pflAcct.data PflOff.owner.toNat = u ∧
    byteArrayReadPubkey pflAcct.data PflOff.matcherCtx.toNat = Pubkey.zero ∧
    (∀ idx : Nat, idx < MAX_LEGS.toNat →
      byteArrayRead pflAcct.data (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat) = 0)

/-- Persistent capital of portfolio `pKey` read directly from `Chain`. -/
def chainPflCapital (c : Chain) (pKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data PflOff.capital.toNat).toNat

/-- Persistent market insurance state on `Chain` (Prizes 1 & 2, `maxFrontBps = 0`, non-tombstoned). -/
def ChainMktInsOk (df : DeploymentFacts) (mKey : Pubkey) (c : Chain) : Prop :=
  ∃ (mktAcct : ChainAcct),
    c.accts mKey = some mktAcct ∧
    mktAcct.owner = df.percProgId ∧
    mktAcct.data.size = MktOff.size.toNat ∧
    byteArrayReadU32 mktAcct.data MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadPubkey mktAcct.data MktOff.dex.toNat = df.dexKey ∧
    byteArrayRead mktAcct.data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
    byteArrayReadU16 mktAcct.data MktOff.maxFrontBps.toNat = 0 ∧
    0 < (byteArrayReadU64 mktAcct.data MktOff.insurance.toNat).toNat ∧
    0 < (byteArrayReadU64 mktAcct.data MktOff.totalInsShares.toNat).toNat

/-- Persistent market insurance pot `I_m` read directly from `Chain`. -/
def chainMktInsurance (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.insurance.toNat).toNat

/-- Persistent market total insurance shares `S_m` read directly from `Chain`. -/
def chainMktTotalInsShares (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.totalInsShares.toNat).toNat

/-- Persistent `MAGIC_INSURANCE` receipt owned by `u` for market `mKey` on `Chain` (Prizes 1 & 2). -/
def ChainInsReceiptOk (df : DeploymentFacts) (u mKey rKey : Pubkey) (c : Chain) : Prop :=
  ∃ (recAcct : ChainAcct),
    c.accts rKey = some recAcct ∧
    recAcct.owner = df.percProgId ∧
    recAcct.data.size = InsOff.size.toNat ∧
    byteArrayReadU32 recAcct.data InsOff.magic.toNat = MAGIC_INSURANCE ∧
    byteArrayReadPubkey recAcct.data InsOff.owner.toNat = u ∧
    byteArrayReadPubkey recAcct.data InsOff.market.toNat = mKey

/-- Persistent LP share count of `InsReceipt` `rKey` read directly from `Chain`. -/
def chainInsReceiptShares (c : Chain) (rKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty rKey).data InsOff.shares.toNat).toNat

/-- Birth-immutable `rewardBps ≤ BPS_DEN` on every `df.percProgId`-owned `MAGIC_MARKET` in `Chain`
    (enforced unconditionally by Op 2 `CreateMarket` and never mutated thereafter). -/
def ChainDexMktRewBpsLe (df : DeploymentFacts) (c : Chain) : Prop :=
  ∀ (k : Pubkey) (a : ChainAcct),
    c.accts k = some a →
    a.owner = df.percProgId →
    a.data.size = MktOff.size.toNat →
    byteArrayReadU32 a.data MktOff.magic.toNat = MAGIC_MARKET →
    (byteArrayReadU64 a.data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat

/-- Combined persistent invariant bundle across all 5 watched structures on `Chain`. -/
def ChainWatchInv (df : DeploymentFacts) (u pKey mKey rKey : Pubkey) (c : Chain) : Prop :=
  ChainDexConserved df c ∧
  ChainIdleUserOk df u pKey c ∧
  ChainMktInsOk df mKey c ∧
  ChainInsReceiptOk df u mKey rKey c ∧
  ChainDexMktRewBpsLe df c

/-- Single-step persistent transition postcondition on `Chain`. -/
def ChainStepOk (df : DeploymentFacts) (u pKey mKey rKey : Pubkey) (c c' : Chain) : Prop :=
  ChainWatchInv df u pKey mKey rKey c' ∧
  chainPflCapital c pKey ≤ chainPflCapital c' pKey ∧
  chainMktInsurance c mKey * chainMktTotalInsShares c' mKey ≤
    chainMktInsurance c' mKey * chainMktTotalInsShares c mKey ∧
  chainInsReceiptShares c' rKey = chainInsReceiptShares c rKey

/-! ===========================================================================
    SECTION 2: `serializeTx` `AccInTx` SLOT LOOKUP & DISJOINTNESS BRIDGES
    =========================================================================== -/

private theorem accOffsetNat_add_stride_le_of_lt :
    ∀ {specs : List SerializedAccSpec} {i j : Nat} (hlt : i < j) (hj : j < specs.length),
      accOffsetNat specs i + (specs[i]'(Nat.lt_trans hlt hj)).stride.toNat ≤ accOffsetNat specs j
  | [], _, _, _, hj => by simp at hj
  | a :: rest, 0, j + 1, _, hj => by
    simp only [accOffsetNat, List.getElem_cons_zero, Nat.zero_add]
    exact Nat.le_add_right _ _
  | a :: rest, i + 1, j + 1, hlt, hj => by
    simp only [accOffsetNat, List.getElem_cons_succ]
    have ih := accOffsetNat_add_stride_le_of_lt (specs := rest) (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hj)
    omega

/-- Every `AccInTx` cursor in `serializeTx` points to an exact slot `j < metas.length`,
    and if `sPre.mem acc = ABI.nonDupMarker` then `specs[j].isDup = false`. -/
theorem serializeTx_accInTx_idx
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {n : UInt64} {acc0 acc : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) =
      .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId))
    (hAcc : UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) acc) :
    ∃ (j : Nat) (hj : j < metas.length),
      acc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∧
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) progPtr = progId ∧
      ((serializeTx c metas signers ix progId).mem acc = ABI.nonDupMarker →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) := by
  let sPre := serializeTx c metas signers ix progId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP := ValidSerializedInput.parseIxOnly_valid hv
  rw [hP] at h0; injection h0 with hTup _; rcases hTup with ⟨rfl, rfl, rfl, rfl⟩
  have hLenEq : specs.length = metas.length := txAccSpecs_length c metas signers
  have hN : (UInt64.ofNat specs.length).toNat = metas.length := by
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  obtain ⟨j, hjLt, hReach⟩ := hAcc
  have hj : j < metas.length := by rw [← hN]; exact hjLt
  have hj' : j < specs.length := by rw [hLenEq]; exact hj
  have hAcc0Eq : accPtr ACC_MEM_LO specs 0 = Input.firstAccount ACC_MEM_LO := by
    unfold accPtr Input.firstAccount
    have : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    rw [this]; exact u64_add_0 _
  rw [hAcc0Eq] at hReach
  have hAccEq : acc = accPtr ACC_MEM_LO specs j := cursorReachable_accPtr hv j acc hj' hReach
  have hProgEq : LeanSVM.Verify.readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = progId :=
    serializeTx_progId_eq c metas signers ix progId hB
  refine ⟨j, hj, hAccEq, hProgEq, fun hndMem => ?_⟩
  have hslot := hv.slotsValid j hj'
  unfold ValidAccSlot at hslot
  cases hd : (specs[j]'hj').isDup with
  | false => rfl
  | true =>
    have hslot' : sPre.mem (accPtr ACC_MEM_LO specs j) = (specs[j]'hj').dupIdx ∧
        (specs[j]'hj').dupIdx ≠ ABI.nonDupMarker := by
      simpa [specs, sPre, SvmState.readU8, hd] using hslot
    rw [hAccEq] at hndMem
    exact absurd (hslot'.1.symm.trans hndMem) hslot'.2

/-- `hSlotDisj` hypothesis for `ChainOp12Swap.op12_swap_or_general`, derived from `AgaveTxBounds`! -/
theorem serializeTx_slotDisj
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) :
    let sPre := serializeTx c metas signers ix progId
    ∀ n acc0 ixS progPtr, Input.parseIxOnly ACC_MEM_LO sPre = .ok (n, acc0, ixS, progPtr) sPre →
      ∀ a b, UserSecurity.AccInTx n acc0 sPre a → UserSecurity.AccInTx n acc0 sPre b →
        sPre.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧
        (a.toNat < b.toNat ∨ b.toNat + 88 + (sPre.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat) := by
  intro sPre n acc0 ixS progPtr h0 a b ha hb ndb hne
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  obtain ⟨ia, hia, haEq, _, _⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ha
  obtain ⟨ib, hib, hbEq, _, hndbFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hb
  change a = accPtr ACC_MEM_LO specs ia at haEq
  change b = accPtr ACC_MEM_LO specs ib at hbEq
  have hndb := hndbFn ndb
  have hia' : ia < specs.length := by rw [txAccSpecs_length]; exact hia
  have hib' : ib < specs.length := by rw [txAccSpecs_length]; exact hib
  have hpa : (accPtr ACC_MEM_LO specs ia).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs ia := hv.accPtr_toNat (Nat.le_of_lt hia')
  have hpb : (accPtr ACC_MEM_LO specs ib).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs ib := hv.accPtr_toNat (Nat.le_of_lt hib')
  have hIb := serializeTx_slot_info c metas signers ix progId hB hib hndb
  have hneIdx : ia ≠ ib := fun h => hne (by rw [haEq, hbEq, h])
  have hStr : (specs[ib]'hib').stride = ((specs[ib]'hib').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [specs, hndb]
  have hslotB := hv.slotsValid ib hib'
  unfold ValidAccSlot at hslotB; simp only [hndb, Bool.false_eq_true, ↓reduceIte] at hslotB
  have hBnd := accStride_bounds (specs[ib]'hib').dataLen hslotB.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hFldsB := txAccSpecs_nonDup_fields c metas signers hib hndb
  have hSizeLtB := hB.2.1 (metas[ib]'hib) (List.getElem_mem hib)
  have hDlenNat : (specs[ib]'hib').dataLen.toNat = (c.acctOrEmpty (metas[ib]'hib).key).data.size := by
    rw [hFldsB.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hDlenRead : (sPre.readU64 (b + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (metas[ib]'hib).key).data.size := by
    rw [hbEq, hIb.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine ⟨by rw [haEq]; omega, ?_⟩
  rcases Nat.lt_or_gt_of_ne hneIdx with hlt | hgt
  · left
    have hLe := accOffsetNat_add_stride_le_of_lt hlt hib'
    have hPos : 0 < (specs[ia]'hia').stride.toNat := by
      unfold SerializedAccSpec.stride
      cases hd : (specs[ia]'hia').isDup with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hSA := hv.slotsValid ia hia'; unfold ValidAccSlot at hSA; simp only [specs, hd, Bool.false_eq_true, ↓reduceIte] at hSA
        have := accStride_bounds (specs[ia]'hia').dataLen hSA.2.2.2.2.2.2.2.2; omega
    rw [haEq, hbEq]; omega
  · right
    have hLe := accOffsetNat_add_stride_le_of_lt hgt hia'
    rw [hDlenRead, haEq, hbEq]; omega

/-- Two non-dup `AccInTx` slots with equal key are the exact same pointer! -/
theorem serializeTx_nonDup_key_inj
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {n : UInt64} {acc0 a b : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) =
      .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId))
    (ha : UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) a)
    (hb : UserSecurity.AccInTx n acc0 (serializeTx c metas signers ix progId) b)
    (nda : (serializeTx c metas signers ix progId).mem a = ABI.nonDupMarker)
    (ndb : (serializeTx c metas signers ix progId).mem b = ABI.nonDupMarker)
    (hEqK : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr a) =
            LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr b)) :
    a = b := by
  obtain ⟨ia, hia, haEq, _, hndaFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 ha
  obtain ⟨ib, hib, hbEq, _, hndbFn⟩ := serializeTx_accInTx_idx c metas signers ix progId hB h0 hb
  have hIa := serializeTx_slot_info c metas signers ix progId hB hia (hndaFn nda)
  have hIb := serializeTx_slot_info c metas signers ix progId hB hib (hndbFn ndb)
  rw [haEq, hbEq] at hEqK ⊢
  rw [hIa.2.2.2.1, hIb.2.2.2.1] at hEqK
  by_cases hij : ia = ib
  · rw [hij]
  · exact absurd hEqK (txAccSpecs_nonDup_key_ne c metas signers hia hib hij (hndaFn nda) (hndbFn ndb))

/-- `UserSecurity.ValidAccBuf` for any non-dup slot `j < metas.length`. -/
theorem serializeTx_nonDup_validAccBuf
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) sz := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact ⟨by omega, by omega⟩

/-! ===========================================================================
    SECTION 3: `commitTx` SPL CREDIT & PERCOLATOR INVARIANT PRESERVATION
    =========================================================================== -/

/-- **NON-NATIVE SPL CREDIT PRESERVATION ON `commitTx`**:
    If `sPost` preserves every byte of `vaultTok` outside `dataPtr + 64 [8]` (or preserves `vaultTok`
    completely) and `splBalance sPre vaultTok ≤ splBalance sPost vaultTok`, then `commitTx`
    preserves `isInitSplTokenV1`, `splOwner`, `splDelegateOpt = 0`, `splIsNative = 0`, and
    `old.splAmount.toNat ≤ new.splAmount.toNat`! -/
theorem commitTx_spl_credit_preserves
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct)
    (hInit : oldAcct.isInitSplTokenV1)
    (hCredit : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      UserSecurity.splBalance (serializeTx c metas signers ix progId) p ≤ UserSecurity.splBalance sPost p ∧
      (∀ x : UInt64, inSpanNat p 253 x → ¬ inSpan (AccountView.dataPtr p + 64) 8 x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.isInitSplTokenV1 ∧
      a'.splOwner = oldAcct.splOwner ∧
      a'.splDelegateOpt = oldAcct.splDelegateOpt ∧
      a'.splIsNative = oldAcct.splIsNative ∧
      oldAcct.splAmount.toNat ≤ a'.splAmount.toNat := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hBalLe, hFrame⟩ := hCredit j hj hkj hnd
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    let sPre := serializeTx c metas signers ix progId
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    have hSz165 : oldAcct.data.size = 165 := hInit.2.1
    have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
    have hPHi : p.toNat + 88 + 165 + 10240 < 2 ^ 64 := by rw [← hSz165, ← hOr]; exact hI.2.1
    have hPD := dataPtr_toNat (a := p) (by omega)
    have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hP80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hP64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
    have hOwnU : ∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
      hFrame x (by change inSpanNat p 253 x; unfold inSpanNat at hx ⊢; rw [hP40] at hx; omega)
        (by change ¬ inSpan (AccountView.dataPtr p + 64) 8 x; unfold inSpan; unfold inSpanNat at hx; rw [hP40] at hx; rw [hP64]; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hLenU : ∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
      hFrame x (by change inSpanNat p 253 x; unfold inSpanNat at hx ⊢; rw [hP80] at hx; omega)
        (by change ¬ inSpan (AccountView.dataPtr p + 64) 8 x; unfold inSpan; unfold inSpanNat at hx; rw [hP80] at hx; rw [hP64]; have : (8 : UInt64).toNat = 8 := rfl; omega)
    obtain ⟨a', hA', hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt hOwnU hLenU
    have hByteUnch : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead a'.data i = byteArrayRead oldAcct.data i := fun i hi hOut => by
      rw [hByte' i (by omega)]
      have hAi : (AccountView.dataPtr p + UInt64.ofNat i).toNat = p.toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPD]; omega), hPD]
      have hIn253 : inSpanNat p 253 (AccountView.dataPtr p + UInt64.ofNat i) := ⟨by omega, by omega⟩
      have hNot64 : ¬ inSpan (AccountView.dataPtr p + 64) 8 (AccountView.dataPtr p + UInt64.ofNat i) := by
        unfold inSpan; rw [hP64, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hFrame (AccountView.dataPtr p + UInt64.ofNat i) hIn253 hNot64]
      have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr, hSz165]; exact hi); rw [hOr] at hb; exact hb
    have hStateEq : a'.splState = oldAcct.splState := hByteUnch 108 (by decide) (by right; decide)
    have hDelEq : a'.splDelegateOpt = oldAcct.splDelegateOpt := by
      unfold ChainAcct.splDelegateOpt byteArrayReadU32
      rw [hByteUnch 72 (by decide) (by right; decide), hByteUnch 73 (by decide) (by right; decide),
          hByteUnch 74 (by decide) (by right; decide), hByteUnch 75 (by decide) (by right; decide)]
    have hNatEq : a'.splIsNative = oldAcct.splIsNative := by
      unfold ChainAcct.splIsNative byteArrayReadU32
      rw [hByteUnch 109 (by decide) (by right; decide), hByteUnch 110 (by decide) (by right; decide),
          hByteUnch 111 (by decide) (by right; decide), hByteUnch 112 (by decide) (by right; decide)]
    have hSplOwnEq : a'.splOwner = oldAcct.splOwner := by
      unfold ChainAcct.splOwner LeanSVM.Verify.byteArrayReadPubkey byteArrayReadU64 byteArrayReadU32
      have h32 : ∀ m : Nat, m < 32 → byteArrayRead a'.data (32 + m) = byteArrayRead oldAcct.data (32 + m) :=
        fun m hm => hByteUnch (32 + m) (by omega) (by left; omega)
      simp only [h32 0 (by decide), h32 1 (by decide), h32 2 (by decide), h32 3 (by decide),
        h32 4 (by decide), h32 5 (by decide), h32 6 (by decide), h32 7 (by decide),
        h32 8 (by decide), h32 9 (by decide), h32 10 (by decide), h32 11 (by decide),
        h32 12 (by decide), h32 13 (by decide), h32 14 (by decide), h32 15 (by decide),
        h32 16 (by decide), h32 17 (by decide), h32 18 (by decide), h32 19 (by decide),
        h32 20 (by decide), h32 21 (by decide), h32 22 (by decide), h32 23 (by decide),
        h32 24 (by decide), h32 25 (by decide), h32 26 (by decide), h32 27 (by decide),
        h32 28 (by decide), h32 29 (by decide), h32 30 (by decide), h32 31 (by decide)]
    have hAmtPre : UserSecurity.splBalance sPre p = oldAcct.splAmount.toNat := by
      unfold UserSecurity.splBalance ChainAcct.splAmount
      have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd 64 (by rw [hOr, hSz165]; decide)
      rw [hOr] at hR; exact congrArg UInt64.toNat hR
    have hAmtPost : a'.splAmount.toNat = UserSecurity.splBalance sPost p := by
      unfold UserSecurity.splBalance ChainAcct.splAmount
      have hR := hU64' 64 (by omega)
      exact congrArg UInt64.toNat hR
    exact ⟨a', hA', ⟨hOwn'.trans hInit.1, hSz'.trans hSz165, hStateEq.trans hInit.2.2⟩,
      hSplOwnEq, hDelEq, hNatEq, by rw [hAmtPost, ← hAmtPre]; exact hBalLe⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨oldAcct, by rw [hRO, hOld], hInit, rfl, rfl, rfl, Nat.le_refl _⟩

/-- One-line helper: preserve `ChainDexMktRewBpsLe` by checking every writable non-dup slot `j`. -/
theorem commitTx_dexMktRewBpsLe_of_slots
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState)
    (hOldRew : ChainDexMktRewBpsLe df c)
    (hSlot : ∀ (k : Pubkey) (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas k = true →
      let a' := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable
      a'.owner = df.percProgId →
      a'.data.size = MktOff.size.toNat →
      byteArrayReadU32 a'.data MktOff.magic.toNat = MAGIC_MARKET →
      (byteArrayReadU64 a'.data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat) :
    ChainDexMktRewBpsLe df (commitTx c metas signers sPost) := by
  intro k a' hA' hOwn hSz hMag
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    rw [hCommit] at hA'; cases hA'
    exact hSlot k j hj hkj hnd hWrt hOwn hSz hMag
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    rw [hRO] at hA'
    exact hOldRew k a' hA' hOwn hSz hMag

/-- Helper: if `sPost.mem` agrees with `sPre.mem` on `owner[40..72)`, `dataLen[80..88)`, and
    `data[88..88+old.data.size)` at slot `j`, then `readChainAcctFromSlot` satisfies `ChainDexMktRewBpsLe`. -/
theorem slot_unchanged_preserves_rewBps
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hOldRew : ChainDexMktRewBpsLe df c)
    (k : Pubkey) (j : Nat) (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hMem : let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x : UInt64, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x : UInt64, inSpanNat (AccountView.dataPtr p) (c.acctOrEmpty k).data.size x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)) :
    let a' := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable
    a'.owner = df.percProgId →
    a'.data.size = MktOff.size.toNat →
    byteArrayReadU32 a'.data MktOff.magic.toNat = MAGIC_MARKET →
    (byteArrayReadU64 a'.data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  intro a' hOwn hSz hMag
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
  let sPre := serializeTx c metas signers ix df.percProgId
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + 10240 < 2 ^ 64 := by rw [← hkj]; exact hI.2.1
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hPD := dataPtr_toNat (a := p) (by omega)
  have hOwnEq : a'.owner = (c.acctOrEmpty k).owner := by
    unfold a' readChainAcctFromSlot
    have hOwP : AccountView.ownerPtr p = p + 40 := rfl
    have h1 : LeanSVM.Verify.readPubkey sPost (p + 40) = LeanSVM.Verify.readPubkey sPre (p + 40) :=
      readPubkey_eq_of_mem_agree (by rw [hP40]; omega) (by rw [hP40]; omega) fun x _ hx => hMem.1 x hx
    rw [hOwP, h1, ← hOwP, hI.2.2.2.2.1, hkj]
  have hLenEq : sPost.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty k).data.size := by
    have h1 : sPost.readU64 (p + ABI.accDataLenOffset) = sPre.readU64 (p + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx =>
        hMem.2.1 x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩)
    rw [h1, hI.2.2.2.2.2.2.1, hkj]
  have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); rw [hkj] at hSizeLt
  have hLenNat : (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k).data.size := by
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hDataEq : a'.data = (c.acctOrEmpty k).data := by
    unfold a' readChainAcctFromSlot; dsimp only; rw [hLenNat]
    apply byteArray_ext_of_read_eq (readByteArray_size sPost _ _)
    intro i hi
    have hi' : i < (c.acctOrEmpty k).data.size := by rw [readByteArray_size] at hi; exact hi
    rw [byteArrayRead_readByteArray sPost (AccountView.dataPtr p) _ i hi']
    have hAddr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p) (k := i) (by rw [hPD]; omega)
    have hInD : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty k).data.size
        (AccountView.dataPtr p + UInt64.ofNat i) := ⟨by change (AccountView.dataPtr p).toNat ≤ _; omega, by change _ < (AccountView.dataPtr p).toNat + _; omega⟩
    rw [hMem.2.2 _ hInD]
    have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hkj]; exact hi'); rw [hkj] at hb; exact hb
  cases hC : c.accts k with
  | none =>
    have hEmp : (c.acctOrEmpty k).data = ByteArray.empty := by unfold Chain.acctOrEmpty; rw [hC]
    rw [hDataEq, hEmp] at hSz; exact absurd hSz (by decide)
  | some old =>
    have hOr : c.acctOrEmpty k = old := by unfold Chain.acctOrEmpty; rw [hC]
    rw [hOr] at hOwnEq hDataEq
    rw [hDataEq] at hSz hMag ⊢; rw [hOwnEq] at hOwn
    exact hOldRew k old hC hOwn hSz hMag

/-- Helper: if `k` has `a.owner = df.percProgId` and `a.data = old.data`, then all 5 watched
    properties transfer immediately! -/
theorem chainStepOk_of_data_unchanged
    (df : DeploymentFacts) {u pKey mKey rKey : Pubkey} {c c' : Chain}
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hDex : ∃ dexA', c'.accts df.dexKey = some dexA' ∧
      ∀ dexA, c.accts df.dexKey = some dexA → dexA'.owner = dexA.owner ∧ dexA'.data = dexA.data)
    (hVault : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', c'.accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA'.splIsNative = vA.splIsNative ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat)
    (hPfl : ∃ pA', c'.accts pKey = some pA' ∧
      ∀ pA, c.accts pKey = some pA → pA'.owner = pA.owner ∧ pA'.data = pA.data)
    (hMkt : ∃ mA', c'.accts mKey = some mA' ∧
      ∀ mA, c.accts mKey = some mA → mA'.owner = mA.owner ∧ mA'.data = mA.data)
    (hRec : ∃ rA', c'.accts rKey = some rA' ∧
      ∀ rA, c.accts rKey = some rA → rA'.owner = rA.owner ∧ rA'.data = rA.data)
    (hRew : ChainDexMktRewBpsLe df c') :
    ChainStepOk df u pKey mKey rKey c c' := by
  obtain ⟨⟨dexA, vA, hVpEq, hDEq, hVEq, hDOwn, hDSz, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩,
    ⟨pA, hPEq, hPOwn, hPSz, hPMag, hPDex, hPOwner, hPMc, hPLegs⟩,
    ⟨mA, hMEq, hMOwn, hMSz, hMMag, hMDex, hMSt, hMfb, hMIns, hMSh⟩,
    ⟨rA, hREq, hROwn, hRSz, hRMag, hROwner, hRMkt⟩, _⟩ := hInv
  obtain ⟨dexA', hD', hDF⟩ := hDex; obtain ⟨hDO', hDD'⟩ := hDF dexA hDEq
  obtain ⟨vA', hV', hVI', hVO', hVD', hVN', hVAmt'⟩ := hVault vA hVEq
  obtain ⟨pA', hP', hPF⟩ := hPfl; obtain ⟨hPO', hPD'⟩ := hPF pA hPEq
  obtain ⟨mA', hM', hMF⟩ := hMkt; obtain ⟨hMO', hMD'⟩ := hMF mA hMEq
  obtain ⟨rA', hR', hRF⟩ := hRec; obtain ⟨hRO', hRD'⟩ := hRF rA hREq
  have hCapEq : chainPflCapital c' pKey = chainPflCapital c pKey := by
    unfold chainPflCapital Chain.acctOrEmpty; rw [hP', hPEq, hPD']
  have hInsEq : chainMktInsurance c' mKey = chainMktInsurance c mKey := by
    unfold chainMktInsurance Chain.acctOrEmpty; rw [hM', hMEq, hMD']
  have hShEq : chainMktTotalInsShares c' mKey = chainMktTotalInsShares c mKey := by
    unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hM', hMEq, hMD']
  have hRecShEq : chainInsReceiptShares c' rKey = chainInsReceiptShares c rKey := by
    unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hR', hREq, hRD']
  refine ⟨⟨⟨dexA', vA', hVpEq, hD', hV', hDO'.trans hDOwn, by rw [hDD']; exact hDSz,
      by rw [hDD']; exact hDMag, by rw [hDD']; exact hDVp,
      hVI', hVO'.trans hVOwn, hVD'.trans hVDel, hVN'.trans hVNat,
      by rw [hDD']; exact hFive, by rw [hDD']; exact Nat.le_trans hBacked hVAmt'⟩,
    ⟨pA', hP', hPO'.trans hPOwn, by rw [hPD']; exact hPSz, by rw [hPD']; exact hPMag,
      by rw [hPD']; exact hPDex, by rw [hPD']; exact hPOwner, by rw [hPD']; exact hPMc,
      by rw [hPD']; exact hPLegs⟩,
    ⟨mA', hM', hMO'.trans hMOwn, by rw [hMD']; exact hMSz, by rw [hMD']; exact hMMag,
      by rw [hMD']; exact hMDex, by rw [hMD']; exact hMSt, by rw [hMD']; exact hMfb,
      by rw [hMD']; exact hMIns, by rw [hMD']; exact hMSh⟩,
    ⟨rA', hR', hRO'.trans hROwn, by rw [hRD']; exact hRSz, by rw [hRD']; exact hRMag,
      by rw [hRD']; exact hROwner, by rw [hRD']; exact hRMkt⟩,
    hRew⟩,
    by rw [hCapEq]; exact Nat.le_refl _,
    by rw [hInsEq, hShEq]; exact Nat.le_refl _,
    hRecShEq⟩

/-! ===========================================================================
    SECTION 5: SHARED DISJOINTNESS & KERNEL-COMMIT HELPERS FOR ALL 24 OPCODES
    =========================================================================== -/

/-- Any non-dup slot `j`'s non-lamport bytes (`owner[40..72)`, `dataLen[80..88)`, `data[88..88+sz_j)`)
    are `≥ ACC_MEM_LO`, disjoint from its own `lamports[72..80)` (and `owner`/`dataLen` disjoint from
    its own `data`), and disjoint from EVERY byte `[p', p' + 88 + sz' + 10240)` of any other non-dup slot `j' ≠ j`! -/
theorem slot_nonLam_bounds
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let sz := (c.acctOrEmpty (metas[j]'hj).key).data.size
    (∀ x, (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x) →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 88 ∧
      ¬ inSpanNat (AccountView.dataPtr p) sz x ∧
      ¬ UserSecurity.inSpan (AccountView.dataPtr p) (UInt64.ofNat sz) x ∧
      ¬ inSpan (p + ABI.accLamportsOffset) 8 x ∧
      ¬ UserSecurity.inSpan (p + ABI.accLamportsOffset) 8 x) ∧
    (∀ x, inSpanNat (AccountView.dataPtr p) sz x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ p.toNat + 88 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + sz ∧
      ¬ inSpan (p + ABI.accLamportsOffset) 8 x ∧
      ¬ UserSecurity.inSpan (p + ABI.accLamportsOffset) 8 x) := by
  intro p sz
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hPHi : p.toNat + 88 + sz + 10240 < 2 ^ 64 := hI.2.1
  have hP40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hP72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hP80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  have hPD := dataPtr_toNat (a := p) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hSzU : (UInt64.ofNat sz).toNat = sz := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  constructor
  · intro x hx
    have hRange : (p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨ (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88) := by
      rcases hx with h | h
      · left; unfold inSpanNat at h; rw [hP40] at h; exact h
      · right; unfold inSpanNat at h; rw [hP80] at h; exact h
    refine ⟨by omega, by omega, by omega,
      fun h => by unfold inSpanNat at h; omega,
      fun h => by unfold UserSecurity.inSpan at h; rw [hSzU] at h; omega,
      fun h => by unfold inSpan at h; rw [hP72] at h; omega,
      fun h => by unfold UserSecurity.inSpan at h; rw [hP72] at h; omega⟩
  · intro x hx
    unfold inSpanNat at hx
    refine ⟨by omega, by omega, by omega,
      fun h => by unfold inSpan at h; rw [hP72] at h; omega,
      fun h => by unfold UserSecurity.inSpan at h; rw [hP72] at h; omega⟩

theorem slot_disj_other_nonDup
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let pi := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i
    let pj := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let szi := (c.acctOrEmpty (metas[i]'hi).key).data.size
    let szj := (c.acctOrEmpty (metas[j]'hj).key).data.size
    ∀ x : UInt64, pi.toNat ≤ x.toNat → x.toNat < pi.toNat + 88 + szi →
      ¬ inSpanNat (AccountView.dataPtr pj) szj x ∧
      ¬ UserSecurity.inSpan (AccountView.dataPtr pj) (UInt64.ofNat szj) x ∧
      ¬ inSpanNat pj 253 x ∧
      ¬ inSpan (pj + ABI.accLamportsOffset) 8 x ∧
      ¬ UserSecurity.inSpan (pj + ABI.accLamportsOffset) 8 x := by
  intro pi pj szi szj x hx1 hx2
  have hDisj : pi.toNat + 88 + szi + 10240 ≤ pj.toNat ∨ pj.toNat + 88 + szj + 10240 ≤ pi.toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndi hndj
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hPJHi : pj.toNat + 88 + szj + 10240 < 2 ^ 64 := hIj.2.1
  have hPDj := dataPtr_toNat (a := pj) (by omega)
  have hP72j : (pj + ABI.accLamportsOffset).toNat = pj.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSzjLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hSzjU : (UInt64.ofNat szj).toNat = szj := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  refine ⟨fun h => by unfold inSpanNat at h; rcases hDisj with d | d <;> omega,
    fun h => by unfold UserSecurity.inSpan at h; rw [hSzjU] at h; rcases hDisj with d | d <;> omega,
    fun h => by unfold inSpanNat at h; rcases hDisj with d | d <;> omega,
    fun h => by unfold inSpan at h; rw [hP72j] at h; rcases hDisj with d | d <;> omega,
    fun h => by unfold UserSecurity.inSpan at h; rw [hP72j] at h; rcases hDisj with d | d <;> omega⟩

theorem slot_disj_data_pair
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {li lj : UInt64}
    (hli : li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hlj : lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.spansDisjoint
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := by
  have hDisj := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndi hndj
  have hIi := serializeTx_slot_info c metas signers ix progId hB hi hndi
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hDi := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have hDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold UserSecurity.spansDisjoint
  rcases hDisj with d | d
  · left; omega
  · right; omega

theorem validLayout1_of_slots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hDM : jd ≠ jm) (hDP : jd ≠ jp) (hMP : jm ≠ jp)
    (hSzD : DexOff.size.toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size)
    (hSzM : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[jm]'hjm).key).data.size)
    (hSzP : PflOff.size.toNat ≤ (c.acctOrEmpty (metas[jp]'hjp).key).data.size) :
    UserSecurity.ValidLayout1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
  have hId := serializeTx_slot_info c metas signers ix progId hB hjd hndD
  have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
  have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
  have hDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega)
  have hDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hDp := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
  have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    slot_disj_data_pair c metas signers ix progId hB hjd hjm hDM hndD hndM hSzD hSzM,
    slot_disj_data_pair c metas signers ix progId hB hjd hjp hDP hndD hndP hSzD hSzP,
    slot_disj_data_pair c metas signers ix progId hB hjm hjp hMP hndM hndP hSzM hSzP⟩

theorem validLayout2_of_slots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length)
    (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hDM : jd ≠ jm) (hDP1 : jd ≠ jp1) (hDP2 : jd ≠ jp2)
    (hMP1 : jm ≠ jp1) (hMP2 : jm ≠ jp2) (hP12 : jp1 ≠ jp2)
    (hSzD : DexOff.size.toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size)
    (hSzM : MktOff.size.toNat ≤ (c.acctOrEmpty (metas[jm]'hjm).key).data.size)
    (hSzP1 : PflOff.size.toNat ≤ (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size)
    (hSzP2 : PflOff.size.toNat ≤ (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size) :
    UserSecurity.ValidLayout2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) :=
  ⟨validLayout1_of_slots c metas signers ix progId hB hjd hjm hjp1 hndD hndM hndP1 hDM hDP1 hMP1 hSzD hSzM hSzP1,
   validLayout1_of_slots c metas signers ix progId hB hjd hjm hjp2 hndD hndM hndP2 hDM hDP2 hMP2 hSzD hSzM hSzP2,
   slot_disj_data_pair c metas signers ix progId hB hjp1 hjp2 hP12 hndP1 hndP2 hSzP1 hSzP2⟩

/-- **REUSABLE DEX-ONLY UPDATE HELPER** (for any op preserving `DexMetaEq` & `dexFiveSum` while leaving `vaultTok` unchanged!). -/
theorem commitTx_dex_conserved_of_fiveSum_eq
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hDex : ChainDexConserved df c)
    (hVaultUnch : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA'.splIsNative = vA.splIsNative ∧
        vA.splAmount.toNat ≤ vA'.splAmount.toNat)
    (hDexSlot : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = df.dexKey →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas df.dexKey = true →
      let sPre := serializeTx c metas signers ix df.percProgId
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      UserSecurity.DexMetaEq (AccountView.dataPtr p) sPre sPost ∧
      UserSecurity.dexFiveSum sPost (AccountView.dataPtr p) = UserSecurity.dexFiveSum sPre (AccountView.dataPtr p)) :
    ChainDexConserved df (commitTx c metas signers sPost) := by
  obtain ⟨dexA, vA, hVpEq, hDEq, hVEq, hDOwn, hDSz, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex
  obtain ⟨vA', hV', hVI', hVO', hVD', hVN', hVAmt'⟩ := hVaultUnch vA hVEq
  by_cases hWrt : metaIsWritable metas df.dexKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hOwnU, hLenU, hMeta, hFiveEq⟩ := hDexSlot j hj hkj hnd hWrt
    obtain ⟨dexA', hD', hDO', hDSz', _, _, _, hU32', hU64', hPk'⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.dexKey dexA hB hDEq j hj hkj hnd hWrt hOwnU hLenU
    have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
    have hPreU32 : ∀ (off : UInt64), off.toNat + 4 ≤ DexOff.size.toNat →
        (serializeTx c metas signers ix df.percProgId).readU32
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          byteArrayReadU32 dexA.data off.toNat := fun off hfit => by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd off.toNat (by rw [hOr, hDSz]; exact hfit)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h
    have hPreU64 : ∀ (off : UInt64), off.toNat + 8 ≤ DexOff.size.toNat →
        (serializeTx c metas signers ix df.percProgId).readU64
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          byteArrayReadU64 dexA.data off.toNat := fun off hfit => by
      have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd off.toNat (by rw [hOr, hDSz]; exact hfit)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h
    have hPrePk : ∀ (off : UInt64), off.toNat + 32 ≤ DexOff.size.toNat →
        LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
          byteArrayReadPubkey dexA.data off.toNat := fun off hfit => by
      have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd off.toNat (by rw [hOr, hDSz]; exact hfit)
      rw [hOr] at h; simpa [UInt64.ofNat_toNat] using h
    have hMag' : byteArrayReadU32 dexA'.data DexOff.magic.toNat = MAGIC_DEX := by
      rw [hU32' DexOff.magic.toNat (by rw [hDSz]; decide), UInt64.ofNat_toNat, hMeta.1, hPreU32 DexOff.magic (by decide)]; exact hDMag
    have hVp' : byteArrayReadPubkey dexA'.data DexOff.vaultPda.toNat = df.vaultTokKey := by
      rw [hPk' DexOff.vaultPda.toNat (by rw [hDSz]; decide), UInt64.ofNat_toNat]
      have hEq : LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) =
          LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.vaultPda) :=
        congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : LeanSVM.Verify.Pubkey)) hMeta.2.2.1
      rw [hEq, hPrePk DexOff.vaultPda (by decide)]; exact hDVp
    have hVb' : byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat = byteArrayReadU64 dexA.data DexOff.vaultBalance.toNat := by
      rw [hU64' DexOff.vaultBalance.toNat (by rw [hDSz]; decide), UInt64.ofNat_toNat, hMeta.2.2.2.2, hPreU64 DexOff.vaultBalance (by decide)]
    have hFive' :
        (byteArrayReadU64 dexA'.data DexOff.totalCapital.toNat).toNat +
        (byteArrayReadU64 dexA'.data DexOff.totalInsurance.toNat).toNat +
        (byteArrayReadU64 dexA'.data DexOff.totalResidual.toNat).toNat +
        (byteArrayReadU64 dexA'.data DexOff.totalSurplus.toNat).toNat +
        (byteArrayReadU64 dexA'.data DexOff.totalRewards.toNat).toNat =
        (byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat).toNat := by
      rw [hU64' DexOff.totalCapital.toNat (by rw [hDSz]; decide),
          hU64' DexOff.totalInsurance.toNat (by rw [hDSz]; decide),
          hU64' DexOff.totalResidual.toNat (by rw [hDSz]; decide),
          hU64' DexOff.totalSurplus.toNat (by rw [hDSz]; decide),
          hU64' DexOff.totalRewards.toNat (by rw [hDSz]; decide), hVb']
      change UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = _
      rw [hFiveEq]; unfold UserSecurity.dexFiveSum
      rw [hPreU64 DexOff.totalCapital (by decide),
          hPreU64 DexOff.totalInsurance (by decide),
          hPreU64 DexOff.totalResidual (by decide),
          hPreU64 DexOff.totalSurplus (by decide),
          hPreU64 DexOff.totalRewards (by decide)]
      exact hFive
    exact ⟨dexA', vA', hVpEq, hD', hV', hDO'.trans hDOwn, hDSz'.trans hDSz, hMag', hVp',
      hVI', hVO'.trans hVOwn, hVD'.trans hVDel, hVN'.trans hVNat, hFive', by rw [hVb']; exact Nat.le_trans hBacked hVAmt'⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨dexA, vA', hVpEq, by rw [hRO, hDEq], hV', hDOwn, hDSz, hDMag, hDVp,
      hVI', hVO'.trans hVOwn, hVD'.trans hVDel, hVN'.trans hVNat, hFive, Nat.le_trans hBacked hVAmt'⟩

/-- **REUSABLE MKT-INS UPDATE HELPER** (for any op satisfying `MktInsPres` + preserving `magic, dex, status ≠ TOMBSTONED`). -/
theorem commitTx_mkt_ins_of_pres
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hMkt : ChainMktInsOk df mKey c)
    (hMktSlot : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = mKey →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas mKey = true →
      let sPre := serializeTx c metas signers ix df.percProgId
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      sPost.readU32 (AccountView.dataPtr p + MktOff.magic) = MAGIC_MARKET ∧
      LeanSVM.Verify.readPubkey sPost (AccountView.dataPtr p + MktOff.dex) = df.dexKey ∧
      sPost.mem (AccountView.dataPtr p + MktOff.status) ≠ STATUS_TOMBSTONED ∧
      UserSecurity.MktInsPres (AccountView.dataPtr p) sPre sPost) :
    ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
    chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
      chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
  obtain ⟨mA, hMEq, hMOwn, hMSz, hMMag, hMDex, hMSt, hMfb, hMIns, hMSh⟩ := hMkt
  by_cases hWrt : metaIsWritable metas mKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hOwnU, hLenU, hMag', hDex', hSt', hPres⟩ := hMktSlot j hj hkj hnd hWrt
    obtain ⟨mA', hM', hMO', hMSz', _, hByte', hU16', hU32', hU64', hPk'⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMEq j hj hkj hnd hWrt hOwnU hLenU
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
    have hPreU16 := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hj hnd MktOff.maxFrontBps.toNat (by rw [hOr, hMSz]; decide)
    rw [hOr] at hPreU16
    have hPreIns := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.insurance.toNat (by rw [hOr, hMSz]; decide)
    rw [hOr] at hPreIns
    have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hj hnd MktOff.totalInsShares.toNat (by rw [hOr, hMSz]; decide)
    rw [hOr] at hPreSh
    have hMfb' : byteArrayReadU16 mA'.data MktOff.maxFrontBps.toNat = 0 := by
      rw [hU16' MktOff.maxFrontBps.toNat (by rw [hMSz]; decide), UInt64.ofNat_toNat, hPres.1]
      simpa [UInt64.ofNat_toNat] using hPreU16.trans hMfb
    have hSh' : byteArrayReadU64 mA'.data MktOff.totalInsShares.toNat = byteArrayReadU64 mA.data MktOff.totalInsShares.toNat := by
      rw [hU64' MktOff.totalInsShares.toNat (by rw [hMSz]; decide), UInt64.ofNat_toNat, hPres.2.1]
      simpa [UInt64.ofNat_toNat] using hPreSh
    have hInsLe : (byteArrayReadU64 mA.data MktOff.insurance.toNat).toNat ≤
        (byteArrayReadU64 mA'.data MktOff.insurance.toNat).toNat := by
      have hLe := hPres.2.2 (by simpa [UInt64.ofNat_toNat] using hPreU16.trans hMfb)
        (by rw [show (serializeTx c metas signers ix df.percProgId).readU64
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.totalInsShares) =
              byteArrayReadU64 mA.data MktOff.totalInsShares.toNat by simpa [UInt64.ofNat_toNat] using hPreSh]; exact hMSh)
      unfold UserSecurity.mktIns at hLe
      rw [hU64' MktOff.insurance.toNat (by rw [hMSz]; decide), UInt64.ofNat_toNat]
      rw [show (serializeTx c metas signers ix df.percProgId).readU64
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.insurance) =
            byteArrayReadU64 mA.data MktOff.insurance.toNat by simpa [UInt64.ofNat_toNat] using hPreIns] at hLe
      exact hLe
    have hNav : chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
        chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
      unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty
      rw [hMEq, hM', hSh']; exact Nat.mul_le_mul_right _ hInsLe
    refine ⟨⟨mA', hM', hMO'.trans hMOwn, hMSz'.trans hMSz,
      by rw [hU32' MktOff.magic.toNat (by rw [hMSz]; decide)]; exact hMag',
      by rw [hPk' MktOff.dex.toNat (by rw [hMSz]; decide)]; exact hDex',
      by rw [hByte' MktOff.status.toNat (by rw [hMSz]; decide)]; exact hSt',
      hMfb', Nat.lt_of_lt_of_le hMIns hInsLe, by rw [hSh']; exact hMSh⟩, hNav⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    have hInsEq : chainMktInsurance (commitTx c metas signers sPost) mKey = chainMktInsurance c mKey := by
      unfold chainMktInsurance Chain.acctOrEmpty; rw [hRO]
    have hShEq : chainMktTotalInsShares (commitTx c metas signers sPost) mKey = chainMktTotalInsShares c mKey := by
      unfold chainMktTotalInsShares Chain.acctOrEmpty; rw [hRO]
    exact ⟨⟨mA, by rw [hRO, hMEq], hMOwn, hMSz, hMMag, hMDex, hMSt, hMfb, hMIns, hMSh⟩,
      by rw [hInsEq, hShEq]; exact Nat.le_refl _⟩

end Percolator.Verify.ChainCommit
