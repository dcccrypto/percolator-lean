/-
  Percolator.Verify.ChainTargetPure
  **Discharged `ChainStep.targetTx` Preservation — All 17 Non-SPL-CPI Opcodes**:

  Proves `ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)` directly on
  `serializeTx c metas signers ix df.percProgId` for EVERY non-SPL-CPI opcode of compiled
  `Percolator.Program.dispatch`, built on `Percolator.Verify.ChainLift`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainLift

namespace Percolator.Verify.ChainTargetPure

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainDispatch Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainCommit Percolator.Verify.ChainLift

export Percolator.Verify.ChainLift (readPubkey_eq_of_user readPubkey_ne_of_user idle_pfl_no_active_leg)

/-! ===========================================================================
    SECTION 1: SHARED COMMIT-LIFTING COMBINATORS & KERNELREL1/2 BRIDGES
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

private abbrev AcctUnch (c c' : Chain) (k : Pubkey) : Prop :=
  ∀ old, c.accts k = some old → ∃ a', c'.accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data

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

private theorem unchanged_of_not_mut (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {Mut : Nat → Prop}
    (hUnch : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ Mut j → SlotUnch c metas signers ix progId sPost j hj) (k : Pubkey)
    (hNotMut : ∀ old, c.accts k = some old → ∀ j (hj : j < metas.length), (metas[j]'hj).key = k → NonDup c metas signers j hj → ¬ Mut j) :
    AcctUnch c (commitTx c metas signers sPost) k := fun old hOld => by
  obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix progId sPost k old hB hOld fun j hj hkj hnd => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have ⟨⟨a1, a2⟩, a3⟩ := hUnch j hj hnd (hNotMut old hOld j hj hkj hnd)
    exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx)⟩
  exact ⟨a', hA', hO, hD⟩

private theorem chainStepOk_of_five_unchanged {df : DeploymentFacts} {c c' : Chain} {u pKey mKey rKey : Pubkey}
    (hInv : ChainWatchInv df u pKey mKey rKey c) (hD : AcctUnch c c' df.dexKey) (hV : AcctUnch c c' df.vaultTokKey)
    (hP : AcctUnch c c' pKey) (hM : AcctUnch c c' mKey) (hR : AcctUnch c c' rKey) (hRew : ChainDexMktRewBpsLe df c') :
    ChainStepOk df u pKey mKey rKey c c' := by
  have ⟨hUsr', hCapLe⟩ := chainIdleUser_of_unchanged hInv.2.1 hP
  have ⟨hMkt', hNav⟩ := chainMktIns_of_unchanged hInv.2.2.1 hM
  have ⟨hRec', hRecSh⟩ := chainInsReceipt_of_unchanged hInv.2.2.2.1 hR
  exact ⟨⟨chainDex_of_unchanged hInv.1 hD hV, hUsr', hMkt', hRec', hRew⟩, hCapLe, hNav, hRecSh⟩

private theorem mkt_slot_rewBps_of_eq (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c)
    {k : Pubkey} {jm : Nat} (hjm : jm < metas.length) (hkj : (metas[jm]'hjm).key = k) (hndM : NonDup c metas signers jm hjm)
    (hWrt : metaIsWritable metas k) (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hHdr : SlotHdrUnch c metas signers ix df.percProgId sPost jm)
    (hMagEq : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic))
    (hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).owner = df.percProgId)
    (hSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat)
    (hMag : byteArrayReadU32 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.magic.toNat = MAGIC_MARKET) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  have hI := slotInfo c metas signers ix df.percProgId hB hjm hndM
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by rw [hMSz] at hI; omega)
  have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
    unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [readByteArray_size] at hSz
  have hPreMag : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET := by
    unfold readChainAcctFromSlot at hMag; dsimp only at hMag
    rw [show MktOff.magic.toNat = 0 from rfl,
      byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide) (by rw [hPD, hLenEq]; rw [hMSz] at hI; have : MktOff.size.toNat = 416 := rfl; omega),
      show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hMag
    exact (show sPost.readU32 _ = (serializeTx c metas signers ix df.percProgId).readU32 _ by simpa [MktOff.magic, u64_add_0] using hMagEq).symm.trans hMag
  exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hjm hkj hndM hWrt hMSz hHdr.1 hHdr.2 hPreMag hRewEq hOwn

private theorem dex_fields_eq_of_mem_agree (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat)
    (hAgree : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) DexOff.size.toNat x →
      (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 136 ∨
       (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 152 ≤ x.toNat) → sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    UserSecurity.DexMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (serializeTx c metas signers ix progId) sPost ∧
    UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
      UserSecurity.dexFiveSum (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  have hI := slotInfo c metas signers ix progId hB hj hnd; rw [hSz] at hI; have h208 : DexOff.size.toNat = 208 := rfl
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hOff : ∀ (off : UInt64), off.toNat ≤ 208 →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off.toNat :=
    fun off hf => by rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
  have hU32 := fun (off : UInt64) (hf : off.toNat + 4 ≤ 136) =>
    have ho := hOff off (by omega)
    readU32_eq_of_mem_agree (s1 := sPost) (s2 := serializeTx c metas signers ix progId) (by rw [ho]; omega) (by rw [ho]; omega) fun x _ hx => by
      unfold inSpanNat at hx; rw [ho] at hx; exact hAgree x (by unfold inSpanNat; rw [hPD]; omega) (Or.inl (by omega))
  have hU64 := fun (off : UInt64) (hf : off.toNat + 8 ≤ 208) (hd : off.toNat + 8 ≤ 136 ∨ 152 ≤ off.toNat) =>
    have ho := hOff off (by omega)
    readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix progId) (by rw [ho]; omega) fun x hx => by
      unfold inSpan at hx; rw [ho] at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact hAgree x (by unfold inSpanNat; rw [hPD]; omega) (by rcases hd with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
  have hPk : ∀ (off : UInt64), off.toNat + 32 ≤ 136 →
      UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      UserSecurity.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hf => by
    have hK := fun (k : UInt64) (hk : k.toNat + 8 ≤ 32) =>
      hU64 (off + k) (by rw [u64_add_toNat_noWrap (by omega)]; omega) (Or.inl (by rw [u64_add_toNat_noWrap (by omega)]; omega))
    unfold UserSecurity.readPubkey
    rw [hU64 off (by omega) (Or.inl (by omega)), u64_add_assoc, hK 8 (by decide), u64_add_assoc, hK 16 (by decide), u64_add_assoc, hK 24 (by decide)]
  refine ⟨⟨hU32 DexOff.magic (by decide), hPk DexOff.quoteMint (by decide), hPk DexOff.vaultPda (by decide),
    hPk DexOff.feeVault (by decide), hU64 DexOff.vaultBalance (by decide) (by right; decide)⟩, ?_⟩
  unfold UserSecurity.dexFiveSum
  rw [hU64 DexOff.totalCapital (by decide) (by right; decide), hU64 DexOff.totalInsurance (by decide) (by right; decide),
      hU64 DexOff.totalResidual (by decide) (by right; decide), hU64 DexOff.totalSurplus (by decide) (by right; decide),
      hU64 DexOff.totalRewards (by decide) (by right; decide)]

private theorem slot_magic_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : NonDup c metas signers j hj)
    {old : ChainAcct} (hOr : c.acctOrEmpty (metas[j]'hj).key = old) (hGe4 : 4 ≤ old.data.size) :
    (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayReadU32 old.data 0 := by
  have h := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 0 (by rw [hOr]; omega)
  rwa [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h

private theorem pfl_owner_signer_ne_pKey (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hNotSig : u ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hUsr : ChainIdleUserOk df u pKey c)
    {jp jo : Nat} (hjp : jp < metas.length) (hjo : jo < metas.length) (hndP : NonDup c metas signers jp hjp) (hndO : NonDup c metas signers jo hjo)
    (hSig : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo + ABI.accIsSignerOffset) ≠ 0)
    (hKeyEq : UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jo)) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) + PflOff.owner)) :
    (metas[jp]'hjp).key ≠ pKey := fun hkj => by
  obtain ⟨pA, hPEq, _, hPSz0, _, _, hPOwner, _, _⟩ := hUsr
  have hOr : c.acctOrEmpty (metas[jp]'hjp).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
  have hIo := slotInfo c metas signers ix df.percProgId hB hjo hndO
  have hO56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjp hndP PflOff.owner.toNat (by rw [hOr, hPSz0]; decide)
  rw [hOr] at hO56
  have hEqU : (metas[jo]'hjo).key = u := by rw [← hIo.2.2.2.1, readPubkey_eq_of_user hKeyEq]; simpa [UInt64.ofNat_toNat] using hO56.trans hPOwner
  exact hNotSig (hEqU ▸ hIo.2.2.2.2.2.2.2.1.mp hSig)

private theorem idle_pfl_ne_of_active_leg (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    {u pKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hUsr : ChainIdleUserOk df u pKey c)
    {jp : Nat} (hjp : jp < metas.length) (hndP : NonDup c metas signers jp hjp)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) {sl : UInt64} (hLt : sl.toNat < MAX_LEGS.toNat)
    (hAct : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat →
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 →
      (serializeTx c metas signers ix df.percProgId).readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.active) ≠ 0) :
    (metas[jp]'hjp).key ≠ pKey := fun hkj => by
  have hI := slotInfo c metas signers ix df.percProgId hB hjp hndP
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by omega)
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hAct (by rw [hPD]; omega) (by rw [hPD]; rw [hPSz] at hI; omega) (idle_pfl_no_active_leg df c metas signers ix hB hUsr hjp hkj hndP sl hLt)

/-- Unified master commit bridge for typed DEX/MKT/PFL mutations (Ops 4, 5, 10, 11, 13, 14, 15, 16, 17). -/
private theorem chainStepOk_of_typed_mut (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c) (Mut : Nat → Prop)
    (hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j)
    (hDataUnch : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ Mut j →
      ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMutTy : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → Mut j →
      let sPre := serializeTx c metas signers ix df.percProgId
      let p := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      ((c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat ∧ UserSecurity.DexMetaEq p sPre sPost ∧ UserSecurity.dexFiveSum sPost p = UserSecurity.dexFiveSum sPre p) ∨
      ((c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat ∧
        sPost.readU32 (p + MktOff.magic) = sPre.readU32 (p + MktOff.magic) ∧
        UserSecurity.readPubkey sPost (p + MktOff.dex) = UserSecurity.readPubkey sPre (p + MktOff.dex) ∧
        (sPre.mem (p + MktOff.status) ≠ STATUS_TOMBSTONED → sPost.mem (p + MktOff.status) ≠ STATUS_TOMBSTONED) ∧
        sPost.readU64 (p + MktOff.rewardBps) = sPre.readU64 (p + MktOff.rewardBps) ∧ UserSecurity.MktInsPres p sPre sPost) ∨
      ((c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat ∧ (metas[j]'hj).key ≠ pKey)) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hUnch : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ Mut j → SlotUnch c metas signers ix df.percProgId sPost j hj :=
    fun j hj hnd hNot => ⟨hHdr j hj hnd, hDataUnch j hj hnd hNot⟩
  have hUnchSz := fun (k : Pubkey) {a : ChainAcct} (hAcc : c.accts k = some a) (hNe : a.data.size ≠ DexOff.size.toNat ∧ a.data.size ≠ MktOff.size.toNat ∧ a.data.size ≠ PflOff.size.toNat) =>
    unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnch k fun old hOld j hj hkj hnd hMut => by
      rw [hAcc] at hOld; cases hOld; have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = a.data.size := by unfold Chain.acctOrEmpty; rw [hkj, hAcc]
      rcases hMutTy j hj hnd hMut with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hNe.1 (hSz.symm.trans h)
      · exact hNe.2.1 (hSz.symm.trans h)
      · exact hNe.2.2 (hSz.symm.trans h)
  have hVUnch : AcctUnch c (commitTx c metas signers sPost) df.vaultTokKey := by
    obtain ⟨_, _, _, _, hV0, _, _, _, _, hVI, _, _, _, _, _⟩ := hDex0; exact hUnchSz _ hV0 (by rw [hVI.2.1]; decide)
  have ⟨hUsr', hCapLe⟩ := chainIdleUser_of_unchanged hUsr0
    (unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnch pKey fun _ hP j hj hkj hnd hMut => by
      obtain ⟨_, hP0, _, hPSz0, _, _, _, _, _⟩ := hUsr0; rw [hP0] at hP; cases hP
      have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hP0]; exact hPSz0
      rcases hMutTy j hj hnd hMut with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hne⟩
      · rw [h] at hSz; exact absurd hSz (by decide)
      · rw [h] at hSz; exact absurd hSz (by decide)
      · exact hne hkj)
  have hRUnch : AcctUnch c (commitTx c metas signers sPost) rKey := by
    obtain ⟨_, hR0, _, hRSz0, _, _, _⟩ := hRec0; exact hUnchSz _ hR0 (by rw [hRSz0]; decide)
  have ⟨hRec', hRecSh⟩ := chainInsReceipt_of_unchanged hRec0 hRUnch
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) := by
    by_cases hHit : ∃ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = df.dexKey ∧ NonDup c metas signers j hj ∧ Mut j
    · obtain ⟨j0, hj0, hkj0, hnd0, hMut0⟩ := hHit
      refine commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 (fun vA hVA => ?_) (fun j hj hkj hnd _ => ?_)
      · obtain ⟨_, _, _, _, hV0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hDex0; rw [hV0] at hVA; cases hVA
        obtain ⟨vA', hV', hVO, hVD⟩ := hVUnch vA hV0
        exact ⟨vA', hV', ⟨hVO.trans hVI0.1, by rw [hVD]; exact hVI0.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVI0.2.2⟩,
          by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
          by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩
      · have hjj : j = j0 := if h : j = j0 then h else absurd (hkj.trans hkj0.symm) (txAccSpecs_nonDup_key_ne c metas signers hj hj0 h hnd hnd0)
        subst hjj; obtain ⟨_, _, _, hD0, _, _, hDSz0, _, _, _, _, _, _, _, _⟩ := hDex0
        have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hD0]; exact hDSz0
        rcases hMutTy j hj hnd hMut0 with ⟨_, hMeta, hFive⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨(hHdr j hj hnd).1, (hHdr j hj hnd).2, hMeta, hFive⟩
        · rw [h] at hSz; exact absurd hSz (by decide)
        · rw [h] at hSz; exact absurd hSz (by decide)
    · exact chainDex_of_unchanged hDex0 (unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnch df.dexKey (fun _ _ j hj hkj hnd hMut => hHit ⟨j, hj, hkj, hnd, hMut⟩)) hVUnch
  have ⟨hMkt', hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
      chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
        chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
    by_cases hHit : ∃ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey ∧ NonDup c metas signers j hj ∧ Mut j
    · obtain ⟨j0, hj0, hkj0, hnd0, hMut0⟩ := hHit
      refine commitTx_mkt_ins_of_pres df c metas signers ix sPost mKey hB hMkt0 fun j hj hkj hnd _ => ?_
      have hjj : j = j0 := if h : j = j0 then h else absurd (hkj.trans hkj0.symm) (txAccSpecs_nonDup_key_ne c metas signers hj hj0 h hnd hnd0)
      subst hjj; obtain ⟨mA, hMEq, _, hMSz0, hMMag, hMDex, hMSt, _, _, _⟩ := hMkt0
      have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
      have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := by rw [hOr]; exact hMSz0
      rcases hMutTy j hj hnd hMut0 with ⟨h, _⟩ | ⟨_, hMagEq, hDexEq, hStImp, _, hPres⟩ | ⟨h, _⟩
      · rw [h] at hSz; exact absurd hSz (by decide)
      · have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd MktOff.magic.toNat (by rw [hOr, hMSz0]; decide)
        have hPreDex := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd MktOff.dex.toNat (by rw [hOr, hMSz0]; decide)
        have hPreSt := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
        rw [hOr] at hPreMag hPreDex hPreSt
        exact ⟨(hHdr j hj hnd).1, (hHdr j hj hnd).2, hMagEq.trans (by simpa [UInt64.ofNat_toNat] using hPreMag.trans hMMag),
          (readPubkey_eq_of_user hDexEq).trans (by simpa [UInt64.ofNat_toNat] using hPreDex.trans hMDex),
          hStImp (by rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hPreSt; rw [hPreSt]; exact hMSt), hPres⟩
      · rw [h] at hSz; exact absurd hSz (by decide)
    · exact chainMktIns_of_unchanged hMkt0 (unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnch mKey (fun _ _ j hj hkj hnd hMut => hHit ⟨j, hj, hkj, hnd, hMut⟩))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hMut : Mut j
      · rcases hMutTy j hj hnd hMut with ⟨h, _⟩ | ⟨h, hMagEq, _, _, hRewEq, _⟩ | ⟨h, _⟩
        · exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [h]; decide))
        · exact mkt_slot_rewBps_of_eq df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt h (hHdr j hj hnd) hMagEq hRewEq hOwn hSz hMag
        · exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd (hHdr j hj hnd).2 (by rw [h]; decide))
      · have hM := hUnch j hj hnd hMut
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hM.1.1, hM.1.2, fun x hx => hM.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag
  exact ⟨⟨hDex', hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecSh⟩

/-- Unified bridge when a single slot `j0` is mutated and distinct from all 5 watched keys (Ops 18, 19, 22). -/
private theorem chainStepOk_of_single_mut_excl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    {j0 : Nat} (hj0 : j0 < metas.length)
    (hUnchNe : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → ¬ (j = j0) → SlotUnch c metas signers ix df.percProgId sPost j hj)
    (hNeD : (metas[j0]'hj0).key ≠ df.dexKey) (hNeV : (metas[j0]'hj0).key ≠ df.vaultTokKey)
    (hNeP : (metas[j0]'hj0).key ≠ pKey) (hNeM : (metas[j0]'hj0).key ≠ mKey) (hNeR : (metas[j0]'hj0).key ≠ rKey)
    (hRew0 : ∀ k, (metas[j0]'hj0).key = k → NonDup c metas signers j0 hj0 → metaIsWritable metas k →
      (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (c.acctOrEmpty k).executable).owner = df.percProgId →
      (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat →
      byteArrayReadU32 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (c.acctOrEmpty k).executable).data MktOff.magic.toNat = MAGIC_MARKET →
      (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j0) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) :=
  have hUnchK := fun (k : Pubkey) (hNe : (metas[j0]'hj0).key ≠ k) =>
    unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnchNe k (fun _ _ _ _ hkj _ heq => hNe (heq ▸ hkj))
  chainStepOk_of_five_unchanged hInv (hUnchK _ hNeD) (hUnchK _ hNeV) (hUnchK _ hNeP) (hUnchK _ hNeM) (hUnchK _ hNeR)
    (commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.2.2.2 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      by_cases hEq : j = j0
      · subst hEq; exact hRew0 k hkj hnd hWrt hOwn hSz hMag
      · have hM := hUnchNe j hj hnd hEq
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.2.2.2 k j hj hkj hnd ⟨hM.1.1, hM.1.2, fun x hx => hM.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag)

/-- Op 17 (`handleClaimResolved`) requires an active leg on `pfl`. -/
private theorem op17_requires_active_leg {input : Ptr} {s s' : SvmState} (h : Program.handleClaimResolved input s = .ok () s') :
    ∃ (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (sl : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (dex, mkt, pfl, ix, progId) s ∧
      sl.toNat < MAX_LEGS.toNat ∧ s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
  unfold Program.handleClaimResolved at h
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, _, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, _, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, _, ha, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure ha] at k0
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha; subst a
  obtain ⟨_, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha; subst a
  obtain ⟨mid, a, ha, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha; subst a
  obtain ⟨sl, a, hFL, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ hFL; subst a
  obtain ⟨_, _, hReq, _⟩ := bind_ok_elim k0; have hSlLt : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (UserSecurity.require_ok_elim hReq).1)
  have hLoop : ∀ (k : Nat) (idx : UInt64), k + idx.toNat = MAX_LEGS.toNat → Program.findLegLoop (AccountView.dataPtr pfl) mid idx s = .ok sl s →
      s.readU8 (Program.legPtrAt (AccountView.dataPtr pfl) sl + LegOff.active) ≠ 0 := by
    intro k; induction k with
    | zero => intro idx hsum hL; unfold Program.findLegLoop at hL; have hGe : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega); simp only [hGe, ↓reduceDIte] at hL; cases hL; omega
    | succ k' ih =>
      intro idx hsum hL; unfold Program.findLegLoop at hL
      have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
      simp only [hNotGe, ↓reduceDIte] at hL; obtain ⟨act, s1, hAct, k1⟩ := bind_ok_elim hL; have ⟨hact, _⟩ := UserSecurity.loadU8_ok_pure hAct; subst s1
      have hSum1 : k' + (idx + 1).toNat = MAX_LEGS.toNat := by
        rw [u64_add_toNat_noWrap (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega
      by_cases ha0 : (act != 0) = true
      · simp only [ha0, ↓reduceIte] at k1; obtain ⟨mid', s2, hMid, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hMid; subst s2
        by_cases hm : (mid' == mid) = true
        · simp only [hm, ↓reduceIte] at k2; cases k2; rw [← hact]; exact bne_iff_ne.mp ha0
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at k2; exact ih (idx + 1) hSum1 k2
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at k1; exact ih (idx + 1) hSum1 k1
  exact ⟨dex, mkt, pfl, ix, progId, sl, h0, hSlLt, hLoop MAX_LEGS.toNat 0 (by decide) hFL⟩

/-- **MASTER `KernelRel1` COMMIT BRIDGE** (handles Ops 10, 13, 17). -/
theorem chainStepOk_of_kernelRel1
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) (hPflNe : (metas[jp]'hjp).key ≠ pKey)
    (hRel : UserSecurity.KernelRel1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) :=
  chainStepOk_of_typed_mut df c metas signers ix sPost hB hInv (fun j => j = jd ∨ j = jm ∨ j = jp)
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
    (fun j _ _ hMut => by
      rcases hMut with rfl | rfl | rfl
      · exact Or.inl ⟨hDSz, hRel.dexMeta, hRel.fiveEq⟩
      · exact Or.inr (Or.inl ⟨hMSz, hRel.mktMeta.1, hRel.mktMeta.2.2.1,
          fun h => by rwa [show sPost.mem _ = (serializeTx c metas signers ix df.percProgId).mem _ from hRel.mktMeta.2.1],
          hRel.mktMeta.2.2.2, hRel.mktInsPres⟩)
      · exact Or.inr (Or.inr ⟨hPSz, hPflNe⟩))

/-- **MASTER `KernelRel2` COMMIT BRIDGE** (handles Ops 11 and 15). -/
theorem chainStepOk_of_kernelRel2
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hP1Ne : (metas[jp1]'hjp1).key ≠ pKey) (hP2Ne : (metas[jp2]'hjp2).key ≠ pKey)
    (hRel : UserSecurity.KernelRel2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2))
      (serializeTx c metas signers ix df.percProgId) sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) :=
  chainStepOk_of_typed_mut df c metas signers ix sPost hB hInv (fun j => j = jd ∨ j = jm ∨ j = jp1 ∨ j = jp2)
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
    (fun j _ _ hMut => by
      rcases hMut with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hDSz, hRel.dexMeta, hRel.fiveEq⟩
      · exact Or.inr (Or.inl ⟨hMSz, hRel.mktMeta.1, hRel.mktMeta.2.2.1,
          fun h => by rwa [show sPost.mem _ = (serializeTx c metas signers ix df.percProgId).mem _ from hRel.mktMeta.2.1],
          hRel.mktMeta.2.2.2, hRel.mktInsPres⟩)
      · exact Or.inr (Or.inr ⟨hP1Sz, hP1Ne⟩)
      · exact Or.inr (Or.inr ⟨hP2Sz, hP2Ne⟩))

/-- Single-market-only mutation bridge (Op 4 `UpdateOracle`, Op 14 `StartWindDown`). -/
private theorem chainStepOk_of_mkt_only (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    {jm : Nat} (hjm : jm < metas.length) (hndM : NonDup c metas signers jm hjm) (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.magic))
    (hDex' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.dex) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.dex))
    (hSt' : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) ≠ STATUS_TOMBSTONED)
    (hRew' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hInsPres : UserSecurity.MktInsPres (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (serializeTx c metas signers ix df.percProgId) sPost)
    (hFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) :=
  chainStepOk_of_typed_mut df c metas signers ix sPost hB hInv (· = jm)
    (fun j hj hnd =>
      have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjm hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hne x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.size (by rw [hMSz]; exact Nat.le_refl _)))
    (fun _ _ _ heq => by subst heq; exact Or.inr (Or.inl ⟨hMSz, hMag', hDex', fun _ => hSt', hRew', hInsPres⟩))

/-! ===========================================================================
    SECTION 2: PER-OPCODE THEOREMS FOR ALL 17 NON-SPL-CPI OPCODES
    =========================================================================== -/

/-- **Op 0 (`InitDex`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op0_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, admin, vp, _, _, h0, hRD, hRA, hRV, ndD, ndA, ndV, hDMag0, hDLen, hVLen0, hVLenPost, hFrame⟩ :=
    op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨ja, hja, hAEq, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRA
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV; subst hDEq; subst hAEq; subst hVEq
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
  have hUnchK := fun (k : Pubkey) {a : ChainAcct} (hAcc : c.accts k = some a) (hNe0 : a.data.size ≠ 0) (hMagNe0 : a.data.size = DexOff.size.toNat → byteArrayReadU32 a.data 0 ≠ 0) =>
    unchanged_of_not_mut c metas signers ix df.percProgId sPost hB hUnchOfNe k fun old hOld j hj hkj hnd hMut => by
      rw [hAcc] at hOld; cases hOld; have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hAcc]
      rcases hMut with rfl | rfl
      · have hSzD : a.data.size = DexOff.size.toNat := by rw [← hOr]; exact hDSz
        exact hMagNe0 hSzD ((slot_magic_eq c metas signers ix df.percProgId hB hj hnd hOr (by rw [hSzD]; decide)).symm.trans hDMag0)
      · rw [hOr] at hVSz; exact hNe0 hVSz
  have hInv0 := hInv
  obtain ⟨⟨_, _, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _, _, _⟩, ⟨_, hPAcc, _, hPSz0, _, _, _, _, _⟩, ⟨_, hMAcc, _, hMSz0, _, _, _, _, _, _⟩, ⟨_, hRAcc, _, hRSz0, _, _, _⟩, hRew0⟩ := hInv
  refine chainStepOk_of_five_unchanged hInv0
    (hUnchK _ hDAcc (by rw [hDSz0]; decide) (fun _ => by rw [show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag]; decide))
    (hUnchK _ hVAcc (by rw [hVInit.2.1]; decide) (fun hs => by rw [hVInit.2.1] at hs; exact absurd hs (by decide)))
    (hUnchK _ hPAcc (by rw [hPSz0]; decide) (fun hs => by rw [hPSz0] at hs; exact absurd hs (by decide)))
    (hUnchK _ hMAcc (by rw [hMSz0]; decide) (fun hs => by rw [hMSz0] at hs; exact absurd hs (by decide)))
    (hUnchK _ hRAcc (by rw [hRSz0]; decide) (fun hs => by rw [hRSz0] at hs; exact absurd hs (by decide)))
    (commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqV : j = jv
      · subst hEqV; unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rw [readByteArray_size, hVLenPost] at hSz; exact absurd hSz (by decide)
      · by_cases hEqD : j = jd
        · subst hEqD
          have hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx => by
            have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x (Or.inr hx)
            exact hFrame x hb.1 (by rw [← hDSz]; exact hb.2.2.2.1)
              (if h : j = ja then h ▸ hb.2.2.2.2.2.1 else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hja h hnd hndA x (by omega) (by omega)).2.2.2.1)
              (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hjv hEqV hnd hndV x (by omega) (by omega)).2.2.1
          exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hL (by rw [hDSz]; decide))
        · have hM := hUnchOfNe j hj hnd (fun h => h.elim hEqD hEqV)
          exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hM.1.1, hM.1.2, fun x hx => hM.2 x (by rw [hkj]; exact hx)⟩ hOwn hSz hMag)

/-- **Op 2 (`CreateMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op2_ok (df : DeploymentFacts) {vaultBump : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨_, dex, mkt, cr, cTok, fvTok, _, progPtr, cf, h0, hRD, hRM, hRC, hRCT, hRFV,
    ndD, ndM, ndC, ndCT, ndFV, hMMag0, hDLen, hMLen, hDOwnPtr, _, hCrSig, hRewPost, hCf0, hCfNe0⟩ :=
    op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jc, hjc, hCEq, _, hndCFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRC
  obtain ⟨jct, hjct, hCTEq, _, hndCTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRCT
  obtain ⟨jfv, hjfv, hFVEq, _, hndFVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRFV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC; have hndCT := hndCTFn ndCT; have hndFV := hndFVFn ndFV
  subst hDEq; subst hMEq; subst hCEq; subst hCTEq; subst hFVEq
  have hDOwnP := hDOwnPtr.trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hFitNM : DexOff.nextMarketId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hPDd := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by rw [hDSz] at hId; omega)
  have hNM136 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd).toNat + 88 + 136 := by
    rw [u64_add_toNat_noWrap (by rw [hPDd]; rw [hDSz] at hId; have : DexOff.nextMarketId.toNat = 136 := rfl; omega), hPDd]; rfl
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
  have hInv0 := hInv; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hPercNeTok := fun (j : Nat) (hj : j < metas.length) (hnd : NonDup c metas signers j hj) (hOwn : (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId) (hcf : cf ≠ 0) =>
    have hO := (slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.trans hOwn
    (⟨fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).1), fun h => by subst h; exact df.percProgNeSpl (hO.symm.trans (hCfNe0 hcf).2.1)⟩ : j ≠ jct ∧ j ≠ jfv)
  have hVaultNeCT : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → (metas[j]'hj).key = df.vaultTokKey → cf ≠ 0 → j ≠ jct :=
    fun j hj hnd hkj hcf heq => by subst heq; exact foreign_vault_not_user_src df tcb c metas signers ix hVaultNotSig hB hDex0 hj hjc hnd hndC hCrSig (hCfNe0 hcf).2.2.2.2.2.1 hkj
  have hVault' : ∀ vA1, c.accts df.vaultTokKey = some vA1 →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧ vA'.isInitSplTokenV1 ∧
        vA'.splOwner = vA1.splOwner ∧ vA'.splDelegateOpt = vA1.splDelegateOpt ∧ vA'.splIsNative = vA1.splIsNative ∧ vA1.splAmount.toNat ≤ vA'.splAmount.toNat := fun vA1 hV1 => by
    obtain ⟨_, vA0, _, _, hVAcc, _, _, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0
    have hvEq : vA0 = vA1 := by rw [hVAcc] at hV1; cases hV1; rfl
    subst hvEq; apply commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA0 hB hVAcc hVInit
    intro j hj hkj hnd; have hOr : c.acctOrEmpty (metas[j]'hj).key = vA0 := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
    have hNeM : j ≠ jm := fun h => by subst h; rw [hOr, hVInit.2.1] at hMSz; exact absurd hMSz (by decide)
    have hNeD : j ≠ jd := fun h => by subst h; rw [hOr, hVInit.2.1] at hDSz; exact absurd hDSz (by decide)
    have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
    by_cases hEqFV : cf ≠ 0 ∧ j = jfv
    · obtain ⟨hcf, rfl⟩ := hEqFV
      have hNat0 : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 109) = 0 := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr] at h; exact h.trans hVNat
      have hPtrNe := fun {k : Nat} (hk : k < metas.length) (hne : j ≠ k) (hndK : NonDup c metas signers k hk)
          (heq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) =>
        txAccSpecs_nonDup_key_ne c metas signers hj hk hne hnd hndK (by rw [← hI.2.2.2.1, heq, (slotInfo c metas signers ix df.percProgId hB hk hndK).2.2.2.1])
      have ⟨hBal, hMem⟩ := (hCfNe0 hcf).2.2.2.2.2.2.2 hNat0 (hPtrNe hjd hNeD hndD) (hPtrNe hjm hNeM hndM)
      refine ⟨hBal, fun x hx253 hNot64 => hMem x hx253 hNot64 (Or.inr fun hCT => ?_)⟩
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjct (hVaultNeCT j hj hnd hkj hcf) hnd hndCT
      have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      unfold inSpanNat at hx253 hCT; rcases hD with d | d <;> omega
    · have hAll253 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x := fun x hx =>
        hStep j hj hnd hNeM (hVaultNeCT j hj hnd hkj) (fun hcf h => hEqFV ⟨hcf, h⟩) x
          (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; rw [hOr, hVInit.2.1]; omega)
          (fun hin => by unfold inSpanNat at hx hin; rw [hNM136] at hin; have hDisj := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD; have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rw [hOr, hVInit.2.1] at hDisj; rcases hDisj with d | d <;> omega)
      have hBalEq := ChainOpSplSwaps.splBalance_eq_of_mem_agree (s1 := sPost) (s2 := sPre) hI.1 (by rw [hOr, hVInit.2.1] at hI; omega) fun x _ hx => hAll253 x hx
      exact ⟨by rw [hBalEq]; exact Nat.le_refl _, fun x hx _ => hAll253 x hx⟩
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) :=
    commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hDex0 hVault' fun j hj hkj hnd _ => by
      obtain ⟨dexA, _, _, hDAcc, _, hDOwn, hDSz0, _, _, _, _, _, _, _, _⟩ := hDex0
      have hOr : c.acctOrEmpty (metas[j]'hj).key = dexA := by unfold Chain.acctOrEmpty; rw [hkj, hDAcc]
      have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = DexOff.size.toNat := by rw [hOr]; exact hDSz0
      have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hDOwn)
      have ⟨⟨hO, hL⟩, hD⟩ := hOutOf3 j hj hnd (fun h => by subst h; rw [hSzJ] at hMSz; exact absurd hMSz (by decide)) (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
      have ⟨hMeta, hFive⟩ := dex_fields_eq_of_mem_agree c metas signers ix df.percProgId sPost hB hj hnd hSzJ fun x hx hOut =>
        hD x (by rw [hSzJ]; exact hx) fun hEqD => by subst hEqD; intro hin; unfold inSpanNat at hin; rw [hNM136] at hin; omega
      exact ⟨hO, hL, hMeta, hFive⟩
  have hPercUnch := fun (k : Pubkey) {a : ChainAcct} (hAcc : c.accts k = some a) (hOwn : a.owner = df.percProgId)
      (hNeDSz : a.data.size ≠ DexOff.size.toNat) (hMagNe0 : a.data.size = MktOff.size.toNat → byteArrayReadU32 a.data 0 ≠ 0) =>
    (fun old hOld => by
      rw [hAcc] at hOld; cases hOld
      obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hAcc fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hAcc]
        have hNeM : j ≠ jm := fun h => by
          subst h; have hSzM : a.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
          exact hMagNe0 hSzM ((slot_magic_eq c metas signers ix df.percProgId hB hj hnd hOr (by rw [hSzM]; decide)).symm.trans hMMag0)
        have hNT := hPercNeTok j hj hnd (by rw [hOr]; exact hOwn)
        have ⟨⟨a1, a2⟩, a3⟩ := hOutOf3 j hj hnd hNeM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
        exact ⟨a1, a2, fun x hx => a3 x (by rw [hOr]; exact hx) (fun hEqD => by subst hEqD; rw [hOr] at hDSz; exact absurd hDSz hNeDSz)⟩
      exact ⟨a', hA', hO, hD⟩ : AcctUnch c (commitTx c metas signers sPost) k)
  obtain ⟨_, hPAcc, hPOwn, hPSz0, _, _, _, _, _⟩ := hUsr0
  obtain ⟨_, hMAcc, hMOwn, hMSz0, hMMag, _, _, _, _, _⟩ := hMkt0
  obtain ⟨_, hRAcc, hROwn, hRSz0, _, _, _⟩ := hRec0
  have ⟨hUsr', hCapLe⟩ := chainIdleUser_of_unchanged hInv0.2.1 (hPercUnch _ hPAcc hPOwn (by rw [hPSz0]; decide) (fun hs => by rw [hPSz0] at hs; exact absurd hs (by decide)))
  have ⟨hMkt', hNav⟩ := chainMktIns_of_unchanged hInv0.2.2.1 (hPercUnch _ hMAcc hMOwn (by rw [hMSz0]; decide) (fun _ => by rw [show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag]; decide))
  have ⟨hRec', hRecSh⟩ := chainInsReceipt_of_unchanged hInv0.2.2.2.1 (hPercUnch _ hRAcc hROwn (by rw [hRSz0]; decide) (fun hs => by rw [hRSz0] at hs; exact absurd hs (by decide)))
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd _ hOwn hSz hMag => by
      by_cases hEqM : j = jm
      · subst hEqM; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by rw [hMSz] at hI; omega)
        have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
          unfold readChainAcctFromSlot at hSz; dsimp only at hSz; rwa [readByteArray_size] at hSz
        unfold readChainAcctFromSlot; dsimp only
        rw [byteArrayReadU64_readByteArray sPost _ _ MktOff.rewardBps.toNat (by rw [hLenEq]; decide)
          (by rw [hPD]; rw [hMSz] at hI; have : MktOff.size.toNat = 416 := rfl; have : MktOff.rewardBps.toNat = 352 := rfl; omega)]
        simpa [UInt64.ofNat_toNat] using hRewPost
      · by_cases hEqD : j = jd
        · subst hEqD; have hNT := hPercNeTok j hj hnd ((slotInfo c metas signers ix df.percProgId hB hj hnd).2.2.2.2.1.symm.trans hDOwnP)
          have ⟨⟨_, hL⟩, _⟩ := hOutOf3 j hj hnd hEqM (fun hcf => (hNT hcf).1) (fun hcf => (hNT hcf).2)
          exact absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hL (by rw [hDSz]; decide))
        · by_cases hTok : (cf ≠ 0 ∧ j = jct) ∨ (cf ≠ 0 ∧ j = jfv)
          · rcases hTok with ⟨hcf, rfl⟩ | ⟨hcf, rfl⟩
            · exact absurd hOwn (spl_slot_not_perc_mkt df c metas signers sPost hj (hCfNe0 hcf).2.2.1)
            · exact absurd hOwn (spl_slot_not_perc_mkt df c metas signers sPost hj (hCfNe0 hcf).2.2.2.1)
          · have ⟨⟨hO, hL⟩, hD⟩ := hOutOf3 j hj hnd hEqM (fun hcf h => hTok (Or.inl ⟨hcf, h⟩)) (fun hcf h => hTok (Or.inr ⟨hcf, h⟩))
            exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hO, hL, fun x hx => hD x (by rw [hkj]; exact hx) (fun h => absurd h hEqD)⟩ hOwn hSz hMag
  exact ⟨⟨hDex', hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecSh⟩

/-- **Op 4 (`UpdateOracle`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op4_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, hMAct, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1; subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMeta, _, _, _, _, _, hFrame, hPres⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  exact chainStepOk_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz hMeta.1 hMeta.2.2.1
    (by rw [show sPost.mem _ = (serializeTx c metas signers ix df.percProgId).mem _ from hMeta.2.1, hMAct]; decide) hMeta.2.2.2 hPres hFrame

/-- **Op 5 (`InitPortfolio`)** direct `CpiFreeSpec` frame (works even when `owner = pfl`). -/
private theorem op5_initPortfolio_frame_direct {sPre sPost : SvmState} {input : Ptr}
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hWf : TxSlotsWellFormed sPre input)
    (hCall : Program.handleInitPortfolio input sPre = .ok () sPost) :
    ∃ (dex pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (owner : AccountView),
      parseStrict3 input PErr.aliasedAccounts sPre = .ok (dex, pfl, owner, ix, progId) sPre ∧
      sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧ sPre.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      sPre.readU32 (AccountView.dataPtr pfl + PflOff.magic) = 0 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → sPost.mem x = sPre.mem x) := by
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ix, progId⟩, s1, hP3, k1⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure hP3; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h5; subst s5
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  have hBndD := (hWf n _ _ _ h0).1 dex hRD ndD; have hBndP := (hWf n _ _ _ h0).1 pfl hRP ndP; rw [hDLen] at hBndD; rw [hPLen] at hBndP
  have hDD := dataPtr_toNat (a := dex) (by have : DexOff.size.toNat = 208 := rfl; omega)
  have hPD := dataPtr_toNat (a := pfl) (by have : PflOff.size.toNat = 976 := rfl; omega)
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
  have hRes := hCfs.2 sPre () sPost (Nat.zero_le _) hSpHi k5
  exact ⟨dex, pfl, ix, progId, owner, hP3, hDLen, hPLen, by rwa [show PflOff.magic = 0 from rfl, u64_add_0], fun x hx hNotD hNotP => hRes.2.2.2.2 x hx (fun h => h.elim hNotD hNotP)⟩

/-- **Op 5 (`InitPortfolio`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op5_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, pfl, _, _, _, hP3, hDLen, hPLen, hPMag0, hFrame⟩ :=
    op5_initPortfolio_frame_direct (by rw [hRes.1]; decide) (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) hCall
  obtain ⟨n, h0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndP, _⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndP := hndPFn ndP; subst hDEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  have hDNeP : jd ≠ jp := fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide)
  have hFitNP : DexOff.nextPortfolioId.toNat + (8 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jd]'hjd).key).data.size := by rw [hDSz]; decide
  refine chainStepOk_of_typed_mut df c metas signers ix sPost hB hInv (fun j => j = jd ∨ j = jp)
    (fun j hj hnd =>
      have hStep := fun x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
        (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjd hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
        (hdr_not_in_data c metas signers ix df.percProgId hB hj hjp hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
      ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩)
    (fun j hj hnd hNot x hx => hFrame x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx).1
      (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjd (fun h => hNot (Or.inl h)) hnd hndD hx DexOff.nextPortfolioId 8 hFitNP)
      (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp (fun h => hNot (Or.inr h)) hnd hndP hx PflOff.size (by rw [hPSz]; exact Nat.le_refl _)))
    (fun j hj hnd hMut => by
      rcases hMut with rfl | rfl
      · have ⟨hMeta, hFive⟩ := dex_fields_eq_of_mem_agree c metas signers ix df.percProgId sPost hB hj hnd hDSz fun x hx hOut => by
          have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; rw [hDSz] at hI
          have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h144 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + DexOff.nextPortfolioId).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 := by
            rw [u64_add_toNat_noWrap (by rw [hPD]; have : DexOff.nextPortfolioId.toNat = 144 := rfl; omega), hPD]; rfl
          exact hFrame x (by unfold inSpanNat at hx; rw [hPD] at hx; omega) (by intro hin; unfold inSpanNat at hin; rw [h144] at hin; omega)
            (data_not_in_other_data c metas signers ix df.percProgId hB hj hjp hDNeP hnd hndP (by rw [hDSz]; exact hx) PflOff.size (by rw [hPSz]; exact Nat.le_refl _))
        exact Or.inl ⟨hDSz, hMeta, hFive⟩
      · refine Or.inr (Or.inr ⟨hPSz, fun hkj => ?_⟩)
        obtain ⟨pA, hP, _, hPSz0, hPMag, _, _, _, _⟩ := hInv.2.1
        have hM := slot_magic_eq c metas signers ix df.percProgId hB hj hnd (by unfold Chain.acctOrEmpty; rw [hkj, hP]) (by rw [hPSz0]; decide)
        rw [show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag, show AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.magic from (u64_add_0 _).symm, hPMag0] at hM
        exact absurd hM (by decide))

/-- **Op 10 (`RefreshLeg`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op10_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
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
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, .next .zero hM⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, .next (.next .zero hM) hP⟩
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨_, _, _, _, _, _, sl, h0', hM', hP', hLt, hAct⟩ := T3.op10_requires_active_leg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  rw [h0] at h0'; cases h0'; rw [hM] at hM'; cases hM'; rw [hP] at hP'; cases hP'
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (idle_pfl_ne_of_active_leg df c metas signers ix hB hInv.2.1 hjp hndP hPSz hLt hAct)
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 11 (`Trade`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op11_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hNotSig : u ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, _, progPtr, hP6, hResDup, hSigL, hSigS,
    hPflNe, _, hDLen, _, hMOwn, hMLen, hMMag, _, hPLLen, _, _, hPSLen, _, _, _, _, hLOwn, hSOwn, hBody⟩ :=
    UserSecurity.compiled_op11_trade_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hROL, hRPS, hROSRaw⟩ := UserSecurity.parse6_reach hP6
  have ⟨ndD, ndM, ndPL, ndOL, ndPS⟩ : sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧
      sPre.mem pflL = ABI.nonDupMarker ∧ sPre.mem ownerL = ABI.nonDupMarker ∧ sPre.mem pflS = ABI.nonDupMarker := by
    unfold Program.handleTrade at hCall
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure hp0; subst s0; rw [hP6] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have ⟨d2, _⟩ := perc_requireNonDup_ok ha2; subst a2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d3, _⟩ := perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, a4, ha4, k0⟩ := bind_ok_elim k0; have ⟨d4, _⟩ := perc_requireNonDup_ok ha4; subst a4
    obtain ⟨_, _, ha5, _⟩ := bind_ok_elim k0; exact ⟨d1, d2, d3, d4, (perc_requireNonDup_ok ha5).1⟩
  have ⟨hROS, ndOS⟩ : UserSecurity.AccInTx n dex sPre ownerS ∧ sPre.mem ownerS = ABI.nonDupMarker := by
    rcases resolveDup_nonDup ndOL hResDup with ⟨rfl, hnd⟩ | rfl; exact ⟨hROSRaw, hnd⟩; exact ⟨hROL, ndOL⟩
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, hP1Eq, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jo1, hjo1, hO1Eq, _, hndO1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROL
  obtain ⟨jp2, hjp2, hP2Eq, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  obtain ⟨jo2, hjo2, hO2Eq, _, hndO2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hROS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndO1 := hndO1Fn ndOL; have hndP2 := hndP2Fn ndPS; have hndO2 := hndO2Fn ndOS
  subst hDEq; subst hMEq; subst hP1Eq; subst hO1Eq; subst hP2Eq; subst hO2Eq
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
      rw [h64]; exact hInv.2.2.2.2 _ mA hC hOwnM hOldSz ((slot_magic_eq c metas signers ix df.percProgId hB hjm hndM hOr (by rw [hOldSz]; decide)).symm.trans hMMag)
  exact chainStepOk_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz
    (pfl_owner_signer_ne_pKey df c metas signers ix hNotSig hB hInv.2.1 hjp1 hjo1 hndP1 hndO1 hSigL hLOwn)
    (pfl_owner_signer_ne_pKey df c metas signers ix hNotSig hB hInv.2.1 hjp2 hjo2 hndP2 hndO2 hSigS hSOwn)
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)) hRewLe)

/-- **Op 13 (`ClearDeadLeg`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op13_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, hBody⟩ := UserSecurity.compiled_op13_clearDeadLeg_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨_, _, _, _, _, sl, hP3', hLt, hAct⟩ := T3.op13_requires_active_leg (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall; rw [hP3] at hP3'; cases hP3'
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (idle_pfl_ne_of_active_leg df c metas signers ix hB hInv.2.1 hjp hndP hPSz hLt hAct)
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 14 (`StartWindDown`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op14_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId; have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict2_nonDup hP2).1; subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMag', hStWd, hDex', hRew', hIns', _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM; rw [hMSz] at hIm; have h416 : MktOff.size.toNat = 416 := rfl
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by omega)
  have hOff : ∀ (o : UInt64), o.toNat ≤ 416 → (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + o).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + o.toNat :=
    fun o ho => by rw [u64_add_toNat_noWrap (by rw [hPD]; omega), hPD]
  have hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat ≠ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 4 →
      (x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 ∨ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 136 ≤ x.toNat) → sPost.mem x = sPre.mem x := fun x hxLo hne4 hOut =>
    hFrame x hxLo (fun h => hne4 (by rw [h, hOff MktOff.status (by decide)]; rfl))
      (fun h => by unfold UserSecurity.inSpan at h; rw [hOff MktOff.windDownSlot (by decide)] at h; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hMfb' : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) = sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) := by
    have h6 := hOff MktOff.maxFrontBps (by decide); have h6v : MktOff.maxFrontBps.toNat = 6 := rfl
    have h7 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps + 1).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 7 := by
      rw [u64_add_toNat_noWrap (by rw [h6, h6v]; have : (1 : UInt64).toNat = 1 := rfl; omega), h6, h6v]; rfl
    unfold SvmState.readU16; rw [hAgree _ (by rw [h6]; omega) (by rw [h6, h6v]; omega) (Or.inl (by rw [h6, h6v]; omega)), hAgree _ (by rw [h7]; omega) (by rw [h7]; omega) (Or.inl (by rw [h7]; omega))]
  have hSh' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) = sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares) := by
    have h248 := hOff MktOff.totalInsShares (by decide); have h248v : MktOff.totalInsShares.toNat = 248 := rfl
    exact readU64_eq_of_memEqRange (by rw [h248, h248v]; omega) fun x hx => by unfold inSpan at hx; rw [h248, h248v] at hx; have : (8 : UInt64).toNat = 8 := rfl; exact hAgree x (by omega) (by omega) (Or.inr (by omega))
  exact chainStepOk_of_mkt_only df c metas signers ix sPost hB hInv hjm hndM hMSz hMag' hDex' (by rw [hStWd]; decide) hRew' ⟨hMfb', hSh', fun _ _ => by rw [hIns']; exact Nat.le_refl _⟩
    (fun x hxLo hNotM => hAgree x hxLo (fun h => hNotM (by unfold UserSecurity.inSpan; rw [hPD]; omega))
      (if hlt : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 128 then Or.inl hlt
       else if hge : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm).toNat + 88 + 136 ≤ x.toNat then Or.inr hge
       else absurd (by unfold UserSecurity.inSpan; rw [hPD]; omega) hNotM))

/-- **Op 15 (`ForceClosePair`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op15_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pflL, pflS, _, _, hP4, hPflNe, _, hDLen, _, _, hMLen, _, _, hPLLen, _, _, hPSLen, _, _, _, _, hBody⟩ :=
    UserSecurity.compiled_op15_forceClosePair_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, hRD, hRM, hRPL, hRPS⟩ := UserSecurity.parseStrict4_reach hP4; have ⟨ndD, ndM, ndPL, ndPS⟩ := parseStrict4_nonDup hP4
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp1, hjp1, hP1Eq, _, hndP1Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPL
  obtain ⟨jp2, hjp2, hP2Eq, _, hndP2Fn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP1 := hndP1Fn ndPL; have hndP2 := hndP2Fn ndPS; subst hDEq; subst hMEq; subst hP1Eq; subst hP2Eq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hP1Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp1 hndP1 hPLLen
  have hP2Sz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp2 hndP2 hPSLen
  obtain ⟨_, _, _, _, _, _, slL, slS, hP4', hLtL, hLtS, hActL, hActS⟩ := T3.op15_requires_active_legs (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall; rw [hP4] at hP4'; cases hP4'
  exact chainStepOk_of_kernelRel2 df c metas signers ix sPost hB hInv hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz
    (idle_pfl_ne_of_active_leg df c metas signers ix hB hInv.2.1 hjp1 hndP1 hP1Sz hLtL hActL)
    (idle_pfl_ne_of_active_leg df c metas signers ix hB hInv.2.1 hjp2 hndP2 hP2Sz hLtS hActS)
    (hBody (vl2_of_eq c metas signers ix df.percProgId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2 hDSz hMSz hP1Sz hP2Sz (fun h => by subst h; exact hPflNe rfl)))

/-- **Op 16 (`ResolveMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op16_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext hCall
  obtain ⟨n, h0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2; have ⟨ndD, ndM⟩ := parseStrict2_nonDup hP2
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; subst hDEq; subst hMEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hDNeM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  obtain ⟨hDexMeta, hFiveEq, _, _, _, _, hMMag', hMStRes, hMDex', hMRew', _, hFrame, hInsPres⟩ :=
    hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
      (slot_disj_data_pair c metas signers ix df.percProgId hB hjd hjm hDNeM hndD hndM (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm))
  exact chainStepOk_of_typed_mut df c metas signers ix sPost hB hInv (fun j => j = jd ∨ j = jm)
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
      · exact Or.inl ⟨hDSz, hDexMeta, hFiveEq⟩
      · exact Or.inr (Or.inl ⟨hMSz, hMMag', hMDex', fun _ => by rw [hMStRes]; decide, hMRew', hInsPres⟩))

/-- **Op 17 (`ClaimResolved`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op17_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨dex, mkt, pfl, _, _, hP3, _, hDLen, _, _, hMLen, _, _, hPLen, _, _, _, _, hBody⟩ := UserSecurity.compiled_op17_claimResolved_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
  obtain ⟨n, h0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3; have ⟨ndD, ndM, ndP⟩ := parseStrict3_nonDup hP3
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; subst hDEq; subst hMEq; subst hPEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨_, _, _, _, _, sl, hP3', hLt, hAct⟩ := op17_requires_active_leg hCall; rw [hP3] at hP3'; cases hP3'
  exact chainStepOk_of_kernelRel1 df c metas signers ix sPost hB hInv hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz
    (fun hkj => hAct (idle_pfl_no_active_leg df c metas signers ix hB hInv.2.1 hjp hkj hndP sl hLt))
    (hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm hjp hndD hndM hndP hDSz hMSz hPSz))

/-- **Op 18 (`TombstoneMarket`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op18_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTombstoneMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, hIns0, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec hCall
  obtain ⟨n, h0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  have hndM := hndMFn (parseStrict1_nonDup hP1); subst hMEq
  have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  obtain ⟨hMag', _, _, hRew', _, _, _, _, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
  have hFitSt : MktOff.status.toNat + (1 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jm]'hjm).key).data.size := by rw [hMSz]; decide
  have hNe := fun (x : UInt64) (h : ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) 1 x)
      (hEq : x = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) =>
    h (by subst hEq; unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    ⟨fun x hx => hFrame x (hNe x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inl hx) MktOff.status 1 hFitSt)),
     fun x hx => hFrame x (hNe x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjm hnd hndM (Or.inr hx) MktOff.status 1 hFitSt))⟩
  have hNeBySz := fun {k : Pubkey} {old : ChainAcct} (hAcc : c.accts k = some old) (hNe : old.data.size ≠ MktOff.size.toNat) (hkj : (metas[jm]'hjm).key = k) => by
    unfold Chain.acctOrEmpty at hMSz; rw [hkj, hAcc] at hMSz; exact hNe hMSz
  have hInv0 := hInv
  obtain ⟨⟨_, _, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, _, _⟩, ⟨_, hPAcc, _, hPSz0, _, _, _, _, _⟩, ⟨mA, hMEq, _, hMSz0, _, _, _, _, hMInsPos, _⟩, ⟨_, hRAcc, _, hRSz0, _, _, _⟩, hRew0⟩ := hInv
  exact chainStepOk_of_single_mut_excl df c metas signers ix sPost hB hInv0 hjm
    (fun j hj hnd hne => ⟨hHdr j hj hnd, fun x hx => hFrame x (hNe x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjm hne hnd hndM hx MktOff.status 1 hFitSt))⟩)
    (hNeBySz hDAcc (by rw [hDSz0]; decide)) (hNeBySz hVAcc (by rw [hVInit.2.1]; decide)) (hNeBySz hPAcc (by rw [hPSz0]; decide))
    (fun hkj => by
      have hOr : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.insurance.toNat (by rw [hOr, hMSz0]; decide)
      rw [hOr] at h64; have h0' : byteArrayReadU64 mA.data MktOff.insurance.toNat = 0 := by simpa [UInt64.ofNat_toNat] using h64.symm.trans hIns0
      rw [h0'] at hMInsPos; exact absurd hMInsPos (by decide))
    (hNeBySz hRAcc (by rw [hRSz0]; decide))
    (fun _ hkj hnd hWrt hOwn hSz hMag => mkt_slot_rewBps_of_eq df c metas signers ix sPost hB hRew0 hjm hkj hnd hWrt hMSz (hHdr jm hjm hnd) hMag' hRew' hOwn hSz hMag)

/-- **Op 19 (`CloseAccount`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op19_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hNotSig : u ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨acc, auth, destRaw, dest, _, progPtr, sz, hP3, hResDup, hAuthSig, hAccOwn, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec hCall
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
  obtain ⟨ja, hja, hAEq, _, hndAFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAcc
  obtain ⟨jau, hjau, hAuEq, _, hndAuFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRAuth
  obtain ⟨jdst, hjdst, hDstEq, _, hndDstFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDest
  have hndA := hndAFn ndAcc; have hndAu := hndAuFn ndAuth; have hndDst := hndDstFn ndDest; subst hAEq; subst hAuEq; subst hDstEq
  have hIa := slotInfo c metas signers ix df.percProgId hB hja hndA
  have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
    have hSzLt := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
    rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
  have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
    have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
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
  have hIau := slotInfo c metas signers ix df.percProgId hB hjau hndAu; have hInv0 := hInv
  obtain ⟨⟨_, vA, _, hDAcc, hVAcc, _, hDSz0, hDMag, _, hVInit, _, _, _, _, _⟩, ⟨_, hPAcc, _, hPSz0, hPMag, _, _, _, _⟩, ⟨mA, hMAcc, _, hMSz0, hMMag, _, hMSt, _, _, _⟩, ⟨rA, hRAcc, _, hRSz0, hRMag, hROwner, _⟩, _⟩ := hInv
  refine chainStepOk_of_single_mut_excl df c metas signers ix sPost hB hInv0 hja
    (fun j hj hnd hne => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      have hNotLam := fun {k : Nat} (hk : k < metas.length) (hndK : NonDup c metas signers k hk) (x : UInt64) h1 h2 hOwn =>
        if h : j = k then h ▸ hOwn else (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk h hnd hndK x h1 h2).2.2.2.1
      exact ⟨⟨fun x hx => let hb := hNB.1 x (Or.inl hx); hFrame x (hdr_not_in_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inl hx) sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.2.2.1),
        fun x hx => let hb := hNB.1 x (Or.inr hx); hFrame x (hdr_not_in_data c metas signers ix df.percProgId hB hj hja hnd hndA (Or.inr hx) sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.2.2.1)⟩,
        fun x hx => let hb := hNB.2 x hx; hFrame x (data_not_in_other_data c metas signers ix df.percProgId hB hj hja hne hnd hndA hx sz hSzLeC) (hNotLam hja hndA x (by omega) (by omega) hb.2.2.2.1) (hNotLam hjdst hndDst x (by omega) (by omega) hb.2.2.2.1)⟩)
    (fun h => by
      have hM := slot_magic_eq c metas signers ix df.percProgId hB hja hndA (by unfold Chain.acctOrEmpty; rw [h, hDAcc]) (by rw [hDSz0]; decide)
      rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hM, show (0 : Nat) = DexOff.magic.toNat from rfl, hDMag] at hm; exact absurd hm (by decide)))
    (fun h => by
      have hOr : c.acctOrEmpty (metas[ja]'hja).key = vA := by unfold Chain.acctOrEmpty; rw [h, hVAcc]
      exact df.percProgNeSpl ((show vA.owner = df.percProgId by rw [← hOr, ← hIa.2.2.2.2.1]; exact (readPubkey_eq_of_user hAccOwn).trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)).symm.trans hVInit.1))
    (fun h => by
      have hM := slot_magic_eq c metas signers ix df.percProgId hB hja hndA (by unfold Chain.acctOrEmpty; rw [h, hPAcc]) (by rw [hPSz0]; decide)
      rcases hKind with ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
      · exact pfl_owner_signer_ne_pKey df c metas signers ix hNotSig hB hInv0.2.1 hja hjau hndA hndAu hAuthSig hEqO h
      · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide)
      · rw [hM, show (0 : Nat) = PflOff.magic.toNat from rfl, hPMag] at hm; exact absurd hm (by decide))
    (fun h => by
      have hOr : c.acctOrEmpty (metas[ja]'hja).key = mA := by unfold Chain.acctOrEmpty; rw [h, hMAcc]
      have hM := slot_magic_eq c metas signers ix df.percProgId hB hja hndA hOr (by rw [hMSz0]; decide)
      rcases hKind with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, _, hStT⟩
      · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
      · rw [hM, show (0 : Nat) = MktOff.magic.toNat from rfl, hMMag] at hm; exact absurd hm (by decide)
      · have hSt := hIa.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr, hMSz0]; decide)
        rw [hOr, show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hSt; exact hMSt (hSt.symm.trans hStT))
    (fun h => by
      have hOr : c.acctOrEmpty (metas[ja]'hja).key = rA := by unfold Chain.acctOrEmpty; rw [h, hRAcc]
      have hM := slot_magic_eq c metas signers ix df.percProgId hB hja hndA hOr (by rw [hRSz0]; decide)
      rcases hKind with ⟨hm, _⟩ | ⟨_, _, hEqO, _⟩ | ⟨hm, _⟩
      · rw [hM, show (0 : Nat) = InsOff.magic.toNat from rfl, hRMag] at hm; exact absurd hm (by decide)
      · have h16 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hja hndA InsOff.owner.toNat (by rw [hOr, hRSz0]; decide)
        rw [hOr] at h16; have hEqU : (metas[jau]'hjau).key = u := by rw [← hIau.2.2.2.1, readPubkey_eq_of_user hEqO]; simpa [UInt64.ofNat_toNat] using h16.trans hROwner
        exact hNotSig (hEqU ▸ hIau.2.2.2.2.2.2.2.1.mp hAuthSig)
      · rw [hM, show (0 : Nat) = InsOff.magic.toNat from rfl, hRMag] at hm; exact absurd hm (by decide))
    (fun _ _ _ _ _ hSz hMag => by
      exfalso; have hPDa := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by omega)
      unfold readChainAcctFromSlot at hSz hMag; dsimp only at hSz hMag
      have hLenEq : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by rwa [readByteArray_size] at hSz
      rw [show MktOff.magic.toNat = 0 from rfl,
        byteArrayReadU32_readByteArray sPost _ _ 0 (by rw [hLenEq]; decide) (by rw [hPDa, hLenEq]; have : MktOff.size.toNat = 416 := rfl; omega),
        show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, hClosed] at hMag; exact absurd hMag (by decide))

/-- **Op 22 (`SetPortfolioMatcher`)** on `serializeTx` → `commitTx`. -/
theorem targetTx_op22_ok (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey} (hNotSig : u ∉ signers) (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨n, pfl, owner, _, _, h0, hn2, hOwnCur, hOwnSig, _, hPLen, _, hOwnKey, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec hCall
  have ⟨ndP, ndO⟩ : sPre.mem pfl = ABI.nonDupMarker ∧ sPre.mem owner = ABI.nonDupMarker := by
    unfold Program.handleSetPortfolioMatcher at hCall
    obtain ⟨⟨_, _, _, _⟩, s0, hp0, k0⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0; rw [h0] at hp0; cases hp0
    obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; have _ := UserSecurity.nextCursor_ok_pure ha2; subst a2; rw [hOwnCur] at ha2; cases ha2
    obtain ⟨_, a3, ha3, k0⟩ := bind_ok_elim k0; have ⟨d1, _⟩ := perc_requireNonDup_ok ha3; subst a3
    obtain ⟨_, _, ha4, _⟩ := bind_ok_elim k0; exact ⟨d1, (perc_requireNonDup_ok ha4).1⟩
  have hRP : UserSecurity.AccInTx n pfl sPre pfl := ⟨0, by omega, .zero⟩
  have hRO : UserSecurity.AccInTx n pfl sPre owner := ⟨1, by omega, .next .zero hOwnCur⟩
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP
  obtain ⟨jo, hjo, hOEq, _, hndOFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRO
  have hndP := hndPFn ndP; have hndO := hndOFn ndO; subst hPEq; subst hOEq
  have hPSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjp hndP hPLen
  obtain ⟨_, _, hFrame⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
  have hFitMc : PflOff.matcherCtx.toNat + (32 : UInt64).toNat ≤ (c.acctOrEmpty (metas[jp]'hjp).key).data.size := by rw [hPSz]; decide
  have hHdr : ∀ j (hj : j < metas.length), NonDup c metas signers j hj → SlotHdrUnch c metas signers ix df.percProgId sPost j := fun j hj hnd =>
    ⟨fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inl hx) PflOff.matcherCtx 32 hFitMc),
     fun x hx => hFrame x (slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hjp hnd hndP (Or.inr hx) PflOff.matcherCtx 32 hFitMc)⟩
  have hNeBySz := fun {k : Pubkey} {old : ChainAcct} (hAcc : c.accts k = some old) (hNe : old.data.size ≠ PflOff.size.toNat) (hkj : (metas[jp]'hjp).key = k) => by
    unfold Chain.acctOrEmpty at hPSz; rw [hkj, hAcc] at hPSz; exact hNe hPSz
  have hInv0 := hInv
  obtain ⟨⟨_, _, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, _, _⟩, _, ⟨_, hMAcc, _, hMSz0, _, _, _, _, _, _⟩, ⟨_, hRAcc, _, hRSz0, _, _, _⟩, _⟩ := hInv
  exact chainStepOk_of_single_mut_excl df c metas signers ix sPost hB hInv0 hjp
    (fun j hj hnd hne => ⟨hHdr j hj hnd, fun x hx => hFrame x (slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hjp hne hnd hndP hx PflOff.matcherCtx 32 hFitMc)⟩)
    (hNeBySz hDAcc (by rw [hDSz0]; decide)) (hNeBySz hVAcc (by rw [hVInit.2.1]; decide))
    (pfl_owner_signer_ne_pKey df c metas signers ix hNotSig hB hInv0.2.1 hjp hjo hndP hndO hOwnSig hOwnKey)
    (hNeBySz hMAcc (by rw [hMSz0]; decide)) (hNeBySz hRAcc (by rw [hRSz0]; decide))
    (fun _ _ hnd _ _ hSz _ => absurd hSz (slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hjp hnd (hHdr jp hjp hnd).2 (by rw [hPSz]; decide)))

end Percolator.Verify.ChainTargetPure
