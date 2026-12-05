/-
  Percolator.ChainDexTrace — V2.2 port helper: `ChainDexConserved` along `PercolatorBoundedTrace`
  WITHOUT the watched user / market / receipt bundle.

  Upstream 9a1eedf4 preserves `ChainCommit.ChainDexConserved` only inside the full
  `ChainWatchInv df u pKey mKey rKey` bundle (`InsReceiptSum.percolator_boundedTrace_preserves_t1_t3_t4`,
  which also needs `ChainReceiptsBounded`, a positive receipt share and signer separation for `u`).
  This module proves the dex-only statement

    `ChainDexConserved df c₀ ∧ ChainDexMktRewBpsLe df c₀ → PercolatorBoundedTrace … c₀ cₙ →
       ChainDexConserved df cₙ ∧ ChainDexMktRewBpsLe df cₙ`

  under the single signer side condition `∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey`.

  METHOD (no new per-opcode proof): for a program transaction on `c`, pick three fresh keys outside
  the transaction (`exists_fresh_key`), add a dummy idle portfolio, a dummy insurance market and a
  dummy receipt there (`patch`), and take `u := df.vaultPdaKey` (never a signer here). Serialization
  and commit only touch transaction keys, so the patched chain runs the SAME `Program.dispatch`
  execution (`serializeTx_patch`) and commits the same accounts off the dummy keys
  (`commitTx_patch_none`). Upstream's per-step `ChainWatchInv` lemmas
  (`ChainBridge.targetTx_preserves_chain_invariants`, `ChainBridge.targetTx_op23_matcher_ok`) then
  apply to the patched chain, and the dex / vault / market facts project back.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.ChainBuckets

namespace Percolator.ChainDexTrace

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

/-! ### 1. Fresh keys -/

theorem exists_nat_not_mem : ∀ (k : Nat) (S : List Nat), S.length < k → ∃ n, n < k ∧ n ∉ S
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, S, h => by
    by_cases hk : k ∈ S
    · have hlen := List.length_erase_of_mem hk
      have hpos := List.length_pos_of_mem hk
      obtain ⟨n, hn, hnS⟩ := exists_nat_not_mem k (S.erase k) (by omega)
      have hne : n ≠ k := Nat.ne_of_lt hn
      exact ⟨n, by omega, fun hm => hnS ((List.mem_erase_of_ne hne).mpr hm)⟩
    · exact ⟨k, by omega, hk⟩

/-- Any list of fewer than `2^64` pubkeys misses some pubkey. -/
theorem exists_fresh_key (L : List Pubkey) (hL : L.length < 2 ^ 64) : ∃ k : Pubkey, k ∉ L := by
  obtain ⟨n, hn, hnS⟩ := exists_nat_not_mem (L.length + 1) (L.map fun k => k.w0.toNat) (by simp)
  refine ⟨⟨UInt64.ofNat n, 0, 0, 0⟩, fun hm => hnS ?_⟩
  have h : (UInt64.ofNat n).toNat = n := by
    simp; omega
  exact List.mem_map.mpr ⟨_, hm, h⟩

/-! ### 2. Patched chain: extra accounts at keys outside the transaction -/

def patch (c : Chain) (D : Pubkey → Option ChainAcct) (hD : ∀ k a, D k = some a → a.key = k) : Chain :=
  { c with
    accts := fun k => match D k with
      | some a => some a
      | none => c.accts k
    keysConsistent := by
      intro k a h
      cases hk : D k with
      | some a' => simp only [hk, Option.some.injEq] at h; subst h; exact hD k _ hk
      | none => simp only [hk] at h; exact c.keysConsistent k a h }

theorem patch_accts_none {c : Chain} {D : Pubkey → Option ChainAcct} {hD : ∀ k a, D k = some a → a.key = k}
    {k : Pubkey} (h : D k = none) : (patch c D hD).accts k = c.accts k := by
  show (match D k with | some a => some a | none => c.accts k) = c.accts k
  rw [h]

theorem patch_accts_some {c : Chain} {D : Pubkey → Option ChainAcct} {hD : ∀ k a, D k = some a → a.key = k}
    {k : Pubkey} {a : ChainAcct} (h : D k = some a) : (patch c D hD).accts k = some a := by
  show (match D k with | some a => some a | none => c.accts k) = some a
  rw [h]

theorem patch_acctOrEmpty_none {c : Chain} {D : Pubkey → Option ChainAcct} {hD : ∀ k a, D k = some a → a.key = k}
    {k : Pubkey} (h : D k = none) : (patch c D hD).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty; rw [patch_accts_none h]

theorem txAccSpecsAux_congr (c1 c2 : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seen : List Pubkey),
      (∀ m ∈ ms, c1.acctOrEmpty m.key = c2.acctOrEmpty m.key) →
      txAccSpecsAux c1 allMetas signers seen ms = txAccSpecsAux c2 allMetas signers seen ms
  | [], _, _ => rfl
  | m :: rest, seen, h => by
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := h m (by simp)
    have ih := txAccSpecsAux_congr c1 c2 allMetas signers rest (m.key :: seen)
      (fun m' hm' => h m' (by simp [hm']))
    simp only [txAccSpecsAux, hm, ih]

theorem readAccsMem_congr (c1 c2 : Chain) :
    ∀ (pairs : List (TxAccMeta × SerializedAccSpec)) (rel : Nat),
      (∀ p ∈ pairs, c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key) →
      readAccsMem c1 rel pairs = readAccsMem c2 rel pairs
  | [], _, _ => rfl
  | (m, spec) :: rest, rel, h => by
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := h (m, spec) (by simp)
    have ih := fun rel' => readAccsMem_congr c1 c2 rest rel' (fun p hp => h p (by simp [hp]))
    simp only [readAccsMem, hm, ih]

section PatchTx
variable {c : Chain} {D : Pubkey → Option ChainAcct} {hD : ∀ k a, D k = some a → a.key = k}
  {metas : List TxAccMeta} {signers : List Pubkey}

theorem patch_acctOrEmpty_metas (hM : ∀ m ∈ metas, D m.key = none) :
    ∀ m ∈ metas, (patch c D hD).acctOrEmpty m.key = c.acctOrEmpty m.key :=
  fun m hm => patch_acctOrEmpty_none (hM m hm)

theorem txAccSpecs_patch (hM : ∀ m ∈ metas, D m.key = none) :
    txAccSpecs (patch c D hD) metas signers = txAccSpecs c metas signers :=
  txAccSpecsAux_congr _ _ metas signers metas [] (patch_acctOrEmpty_metas hM)

theorem serializeTx_patch (hM : ∀ m ∈ metas, D m.key = none) (ix : ByteArray) (progId : Pubkey) :
    serializeTx (patch c D hD) metas signers ix progId = serializeTx c metas signers ix progId := by
  have hS := txAccSpecs_patch (c := c) (signers := signers) (hD := hD) hM
  have hR : ∀ rel, readAccsMem (patch c D hD) rel (metas.zip (txAccSpecs c metas signers)) =
      readAccsMem c rel (metas.zip (txAccSpecs c metas signers)) := fun rel =>
    readAccsMem_congr _ _ _ rel (fun p hp => patch_acctOrEmpty_metas hM p.1 (List.of_mem_zip hp).1)
  unfold serializeTx serializeMem
  simp only [hS, hR]
  rfl

theorem serializeTxWithCpi_patch (hM : ∀ m ∈ metas, D m.key = none) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) :
    serializeTxWithCpi (patch c D hD) metas signers ix progId hCpi =
      serializeTxWithCpi c metas signers ix progId hCpi := by
  unfold serializeTxWithCpi; rw [serializeTx_patch hM]

theorem agaveTxBounds_patch (hM : ∀ m ∈ metas, D m.key = none) {ix : ByteArray}
    (h : AgaveTxBounds c metas signers ix) : AgaveTxBounds (patch c D hD) metas signers ix :=
  ⟨h.1, fun m hm => by rw [patch_acctOrEmpty_metas hM m hm]; exact h.2.1 m hm,
   by rw [txAccSpecs_patch hM]; exact h.2.2⟩

theorem commitAcctsGo_congr_at (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc acc' : Pubkey → Option ChainAcct), acc k = acc' k →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k =
        commitAcctsGo allMetas allSpecs sPost idx ms ss acc' k
  | _, [], _, _, _, h => by simp only [commitAcctsGo]; exact h
  | _, _ :: _, [], _, _, h => by simp only [commitAcctsGo]; exact h
  | idx, m :: ms', sp :: ss', acc, acc', h => by
    simp only [commitAcctsGo]
    apply commitAcctsGo_congr_at allMetas allSpecs sPost k (idx + 1) ms' ss'
    cases (metaIsWritable allMetas m.key && !sp.isDup) with
    | false => exact h
    | true => simp only [↓reduceIte]; split <;> first | rfl | exact h

theorem commitTx_patch_none (hM : ∀ m ∈ metas, D m.key = none) (sPost : SvmState) {k : Pubkey}
    (hk : D k = none) :
    (commitTx (patch c D hD) metas signers sPost).accts k = (commitTx c metas signers sPost).accts k := by
  unfold commitTx; dsimp only
  rw [txAccSpecs_patch hM]
  exact commitAcctsGo_congr_at _ _ _ _ _ _ _ _ _ (patch_accts_none hk)

end PatchTx

theorem metaIsWritable_of_not_mem {metas : List TxAccMeta} {k : Pubkey}
    (h : ∀ m ∈ metas, m.key ≠ k) : metaIsWritable metas k = false := by
  unfold metaIsWritable
  rw [List.any_eq_false]
  intro m hm hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact h m hm hc.1

/-! ### 3. Byte readback on `ByteArray` (restated: the lean-svm `SvmState` versions are private) -/

theorem readU32_of_bytes' (b0 b1 b2 b3 : UInt8) (v : UInt32)
    (h0 : b0 = v.toUInt8) (h1 : b1 = (v >>> 8).toUInt8)
    (h2 : b2 = (v >>> 16).toUInt8) (h3 : b3 = (v >>> 24).toUInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) = v := by
  subst h0; subst h1; subst h2; subst h3
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h4 with hc | hc | hc | hc
  · simp [hc, hi, show i < 16 by omega, show i < 24 by omega]
  · simp [show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
          show i - 8 < 8 by omega, hi, show 8 + (i - 8) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
          show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, hi, show 16 + (i - 16) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
          show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, hi, show 24 + (i - 24) = i by omega]

theorem u64Byte_lo_eq' (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v i = (v.toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 8 + j < 64 by omega, show 16 + j < 64 by omega, show 24 + j < 64 by omega])

theorem u64Byte_hi_eq' (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v (4 + i) = ((v >>> 32).toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 32 + j < 64 by omega, show 32 + (8 + j) = 40 + j by omega,
           show 32 + (16 + j) = 48 + j by omega, show 32 + (24 + j) = 56 + j by omega])

theorem byteArrayReadU64_of_bytes (ba : ByteArray) (off : Nat) (v : UInt64)
    (hb : ∀ i : Nat, i < 8 → byteArrayRead ba (off + i) = u64Byte v i) :
    byteArrayReadU64 ba off = v := by
  have h0 : byteArrayRead ba off = u64Byte v 0 := hb 0 (by decide)
  have h1 : byteArrayRead ba (off + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : byteArrayRead ba (off + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : byteArrayRead ba (off + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : byteArrayRead ba (off + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : byteArrayRead ba (off + 4 + 1) = u64Byte v 5 := hb 5 (by decide)
  have h6 : byteArrayRead ba (off + 4 + 2) = u64Byte v 6 := hb 6 (by decide)
  have h7 : byteArrayRead ba (off + 4 + 3) = u64Byte v 7 := hb 7 (by decide)
  have hLo : byteArrayReadU32 ba off = v.toUInt32 := by
    unfold byteArrayReadU32
    rw [h0, h1, h2, h3]
    exact readU32_of_bytes' _ _ _ _ v.toUInt32
      (by simpa using u64Byte_lo_eq' v 0 (by decide))
      (u64Byte_lo_eq' v 1 (by decide))
      (u64Byte_lo_eq' v 2 (by decide))
      (u64Byte_lo_eq' v 3 (by decide))
  have hHi : byteArrayReadU32 ba (off + 4) = (v >>> 32).toUInt32 := by
    unfold byteArrayReadU32
    rw [h4, h5, h6, h7]
    exact readU32_of_bytes' _ _ _ _ (v >>> 32).toUInt32
      (by simpa using u64Byte_hi_eq' v 0 (by decide))
      (u64Byte_hi_eq' v 1 (by decide))
      (u64Byte_hi_eq' v 2 (by decide))
      (u64Byte_hi_eq' v 3 (by decide))
  unfold byteArrayReadU64
  rw [hLo, hHi]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases hlt : i < 32
  · simp [hlt, hi]
  · simp [hlt, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem byteArrayReadPubkey_of_bytes (ba : ByteArray) (off : Nat) (pk : Pubkey)
    (hb : ∀ i : Nat, i < 32 → byteArrayRead ba (off + i) = pubkeyByte pk i) :
    byteArrayReadPubkey ba off = pk := by
  rcases pk with ⟨w0, w1, w2, w3⟩
  unfold byteArrayReadPubkey
  congr 1
  · exact byteArrayReadU64_of_bytes ba off w0 fun i hi => by
      rw [hb i (by omega)]; unfold pubkeyByte; simp [hi]
  · exact byteArrayReadU64_of_bytes ba (off + 8) w1 fun i hi => by
      rw [Nat.add_assoc, hb (8 + i) (by omega)]; unfold pubkeyByte
      simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  · exact byteArrayReadU64_of_bytes ba (off + 16) w2 fun i hi => by
      rw [Nat.add_assoc, hb (16 + i) (by omega)]; unfold pubkeyByte
      simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  · exact byteArrayReadU64_of_bytes ba (off + 24) w3 fun i hi => by
      rw [Nat.add_assoc, hb (24 + i) (by omega)]; unfold pubkeyByte
      simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]

/-! ### 4. Dummy portfolio / market / receipt data -/

def mkData (n : Nat) (f : Nat → UInt8) : ByteArray := ByteArray.mk (Array.ofFn (n := n) fun i => f i.val)

theorem mkData_size (n : Nat) (f : Nat → UInt8) : (mkData n f).size = n := Array.size_ofFn

theorem mkData_read {n : Nat} {f : Nat → UInt8} {i : Nat} (hi : i < n) : byteArrayRead (mkData n f) i = f i :=
  ChainBuckets.byteArrayRead_mk_ofFn n (fun j => f j.val) i hi

/-- Idle portfolio bytes: magic `PFLO`, dex at 24, owner at 56, everything else 0
    (so `matcherCtx = 0` and every leg's `active` byte is 0). -/
def pflByte (dex u : Pubkey) (i : Nat) : UInt8 :=
  if i < 4 then u64Byte MAGIC_PORTFOLIO.toUInt64 i
  else if 24 ≤ i ∧ i < 56 then pubkeyByte dex (i - 24)
  else if 56 ≤ i ∧ i < 88 then pubkeyByte u (i - 56)
  else 0

/-- Market bytes: magic `MKTP`, dex at 16, insurance = 1 (byte 224), totalInsShares = 1 (byte 248),
    everything else 0 (status 0, maxFrontBps 0, rewardBps 0). -/
def mktByte (dex : Pubkey) (i : Nat) : UInt8 :=
  if i < 4 then u64Byte MAGIC_MARKET.toUInt64 i
  else if 16 ≤ i ∧ i < 48 then pubkeyByte dex (i - 16)
  else if i = 224 then 1
  else if i = 248 then 1
  else 0

/-- Insurance receipt bytes: magic `INSR`, owner at 16, market at 48, everything else 0. -/
def recByte (u mkt : Pubkey) (i : Nat) : UInt8 :=
  if i < 4 then u64Byte MAGIC_INSURANCE.toUInt64 i
  else if 16 ≤ i ∧ i < 48 then pubkeyByte u (i - 16)
  else if 48 ≤ i ∧ i < 80 then pubkeyByte mkt (i - 48)
  else 0

def dummyPfl (df : DeploymentFacts) (u k : Pubkey) : ChainAcct :=
  { key := k, owner := df.percProgId, lamports := 0, data := mkData 976 (pflByte df.dexKey u) }
def dummyMkt (df : DeploymentFacts) (k : Pubkey) : ChainAcct :=
  { key := k, owner := df.percProgId, lamports := 0, data := mkData 416 (mktByte df.dexKey) }
def dummyRec (df : DeploymentFacts) (u mkt k : Pubkey) : ChainAcct :=
  { key := k, owner := df.percProgId, lamports := 0, data := mkData 88 (recByte u mkt) }

theorem u64Byte_one (i : Nat) (hi : i < 8) : u64Byte 1 i = if i = 0 then 1 else 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem u64Byte_zero (i : Nat) : u64Byte 0 i = 0 := by
  unfold u64Byte; simp

theorem pubkeyByte_zero (i : Nat) : pubkeyByte Pubkey.zero i = 0 := by
  unfold pubkeyByte Pubkey.zero; simp only [u64Byte_zero]; split <;> (try split) <;> (try split) <;> rfl

theorem dummyPfl_ok (df : DeploymentFacts) (u k : Pubkey) :
    let a := dummyPfl df u k
    a.owner = df.percProgId ∧
    a.data.size = PflOff.size.toNat ∧
    byteArrayReadU32 a.data PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
    byteArrayReadPubkey a.data PflOff.dex.toNat = df.dexKey ∧
    byteArrayReadPubkey a.data PflOff.owner.toNat = u ∧
    byteArrayReadPubkey a.data PflOff.matcherCtx.toNat = Pubkey.zero ∧
    (∀ idx : Nat, idx < MAX_LEGS.toNat →
      byteArrayRead a.data (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat + LegOff.active.toNat) = 0) := by
  intro a
  have hs : PflOff.size.toNat = 976 := rfl
  refine ⟨rfl, mkData_size _ _, ?_, ?_, ?_, ?_, ?_⟩
  · show byteArrayReadU32 (mkData 976 (pflByte df.dexKey u)) 0 = MAGIC_PORTFOLIO
    unfold byteArrayReadU32
    have hb : ∀ i, i < 4 → pflByte df.dexKey u i = u64Byte MAGIC_PORTFOLIO.toUInt64 i := fun i hi => by
      simp only [pflByte, hi, ↓reduceIte]
    rw [mkData_read (by decide), mkData_read (by decide), mkData_read (by decide), mkData_read (by decide),
      hb 0 (by decide), hb (0 + 1) (by decide), hb (0 + 2) (by decide), hb (0 + 3) (by decide)]
    decide
  · show byteArrayReadPubkey (mkData 976 (pflByte df.dexKey u)) 24 = df.dexKey
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega)]; unfold pflByte
      simp [show ¬ (24 + i < 4) by omega, show 24 + i < 56 by omega]
  · show byteArrayReadPubkey (mkData 976 (pflByte df.dexKey u)) 56 = u
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega)]; unfold pflByte
      simp [show ¬ (56 + i < 4) by omega, show ¬ (56 + i < 56) by omega, show 56 + i < 88 by omega]
  · show byteArrayReadPubkey (mkData 976 (pflByte df.dexKey u)) 112 = Pubkey.zero
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega), pubkeyByte_zero]; unfold pflByte
      simp [show ¬ (112 + i < 4) by omega, show ¬ (112 + i < 56) by omega, show ¬ (112 + i < 88) by omega]
  · intro idx hidx
    have hL : MAX_LEGS.toNat = 8 := rfl
    have h1 : PflOff.headerSize.toNat = 144 := rfl
    have h2 : PflOff.legStride.toNat = 104 := rfl
    have h3 : LegOff.active.toNat = 0 := rfl
    rw [hL] at hidx
    show byteArrayRead (mkData 976 (pflByte df.dexKey u)) _ = 0
    rw [h1, h2, h3, Nat.add_zero, mkData_read (by omega)]; unfold pflByte
    simp only [show ¬ (144 + idx * 104 < 4) by omega,
      show ¬ (24 ≤ 144 + idx * 104 ∧ 144 + idx * 104 < 56) by omega,
      show ¬ (56 ≤ 144 + idx * 104 ∧ 144 + idx * 104 < 88) by omega, ↓reduceIte]

theorem mktByte_u64_one (dex : Pubkey) (base : Nat) (hb : base = 224 ∨ base = 248) :
    byteArrayReadU64 (mkData 416 (mktByte dex)) base = 1 :=
  byteArrayReadU64_of_bytes _ _ _ fun i hi => by
    rw [mkData_read (by omega), u64Byte_one i hi]
    by_cases h0 : i = 0
    · subst h0; rcases hb with rfl | rfl <;> simp [mktByte]
    · simp only [mktByte, h0, show ¬ (base + i < 4) by omega, show ¬ (16 ≤ base + i ∧ base + i < 48) by omega,
        show ¬ (base + i = 224) by omega, show ¬ (base + i = 248) by omega, ↓reduceIte]

theorem mktByte_zero (dex : Pubkey) (i : Nat) (h1 : 48 ≤ i) (h2 : i ≠ 224) (h3 : i ≠ 248) :
    mktByte dex i = 0 := by
  simp only [mktByte, show ¬ (i < 4) by omega, show ¬ (16 ≤ i ∧ i < 48) by omega, h2, h3, ↓reduceIte]

theorem dummyMkt_ok (df : DeploymentFacts) (k : Pubkey) :
    let a := dummyMkt df k
    a.owner = df.percProgId ∧
    a.data.size = MktOff.size.toNat ∧
    byteArrayReadU32 a.data MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadPubkey a.data MktOff.dex.toNat = df.dexKey ∧
    byteArrayRead a.data MktOff.status.toNat ≠ STATUS_TOMBSTONED ∧
    byteArrayReadU16 a.data MktOff.maxFrontBps.toNat = 0 ∧
    0 < (byteArrayReadU64 a.data MktOff.insurance.toNat).toNat ∧
    0 < (byteArrayReadU64 a.data MktOff.totalInsShares.toNat).toNat ∧
    (byteArrayReadU64 a.data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  intro a
  have hlo : ∀ i, i < 4 → mktByte df.dexKey i = u64Byte MAGIC_MARKET.toUInt64 i := fun i hi => by
    simp only [mktByte, hi, ↓reduceIte]
  have hmid : ∀ i, 4 ≤ i → i < 16 → mktByte df.dexKey i = 0 := fun i h1 h2 => by
    simp only [mktByte, show ¬ (i < 4) by omega, show ¬ (16 ≤ i ∧ i < 48) by omega,
      show ¬ (i = 224) by omega, show ¬ (i = 248) by omega, ↓reduceIte]
  refine ⟨rfl, mkData_size _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show byteArrayReadU32 (mkData 416 (mktByte df.dexKey)) 0 = MAGIC_MARKET
    unfold byteArrayReadU32
    rw [mkData_read (by decide), mkData_read (by decide), mkData_read (by decide), mkData_read (by decide),
      hlo 0 (by decide), hlo (0 + 1) (by decide), hlo (0 + 2) (by decide), hlo (0 + 3) (by decide)]
    decide
  · show byteArrayReadPubkey (mkData 416 (mktByte df.dexKey)) 16 = df.dexKey
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega)]
      simp only [mktByte, show ¬ (16 + i < 4) by omega, show (16 ≤ 16 + i ∧ 16 + i < 48) by omega,
        Nat.add_sub_cancel_left, ↓reduceIte, and_self]
  · show byteArrayRead (mkData 416 (mktByte df.dexKey)) 4 ≠ STATUS_TOMBSTONED
    rw [mkData_read (by decide), hmid 4 (by decide) (by decide)]; decide
  · show byteArrayReadU16 (mkData 416 (mktByte df.dexKey)) 6 = 0
    unfold byteArrayReadU16
    rw [mkData_read (by decide), mkData_read (by decide), hmid 6 (by decide) (by decide),
      hmid (6 + 1) (by decide) (by decide)]
    decide
  · show 0 < (byteArrayReadU64 (mkData 416 (mktByte df.dexKey)) 224).toNat
    rw [mktByte_u64_one _ 224 (Or.inl rfl)]; decide
  · show 0 < (byteArrayReadU64 (mkData 416 (mktByte df.dexKey)) 248).toNat
    rw [mktByte_u64_one _ 248 (Or.inr rfl)]; decide
  · show (byteArrayReadU64 (mkData 416 (mktByte df.dexKey)) 352).toNat ≤ BPS_DEN.toNat
    rw [byteArrayReadU64_of_bytes _ _ 0 fun i hi => by
      rw [mkData_read (by omega), mktByte_zero _ _ (by omega) (by omega) (by omega), u64Byte_zero]]
    decide

theorem dummyRec_ok (df : DeploymentFacts) (u mkt k : Pubkey) :
    let a := dummyRec df u mkt k
    a.owner = df.percProgId ∧
    a.data.size = InsOff.size.toNat ∧
    byteArrayReadU32 a.data InsOff.magic.toNat = MAGIC_INSURANCE ∧
    byteArrayReadPubkey a.data InsOff.owner.toNat = u ∧
    byteArrayReadPubkey a.data InsOff.market.toNat = mkt := by
  intro a
  have hlo : ∀ i, i < 4 → recByte u mkt i = u64Byte MAGIC_INSURANCE.toUInt64 i := fun i hi => by
    simp only [recByte, hi, ↓reduceIte]
  refine ⟨rfl, mkData_size _ _, ?_, ?_, ?_⟩
  · show byteArrayReadU32 (mkData 88 (recByte u mkt)) 0 = MAGIC_INSURANCE
    unfold byteArrayReadU32
    rw [mkData_read (by decide), mkData_read (by decide), mkData_read (by decide), mkData_read (by decide),
      hlo 0 (by decide), hlo (0 + 1) (by decide), hlo (0 + 2) (by decide), hlo (0 + 3) (by decide)]
    decide
  · show byteArrayReadPubkey (mkData 88 (recByte u mkt)) 16 = u
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega)]
      simp only [recByte, show ¬ (16 + i < 4) by omega, show (16 ≤ 16 + i ∧ 16 + i < 48) by omega,
        Nat.add_sub_cancel_left, ↓reduceIte, and_self]
  · show byteArrayReadPubkey (mkData 88 (recByte u mkt)) 48 = mkt
    exact byteArrayReadPubkey_of_bytes _ _ _ fun i hi => by
      rw [mkData_read (by omega)]
      simp only [recByte, show ¬ (48 + i < 4) by omega, show ¬ (16 ≤ 48 + i ∧ 48 + i < 48) by omega,
        show (48 ≤ 48 + i ∧ 48 + i < 80) by omega, Nat.add_sub_cancel_left, ↓reduceIte, and_self]

/-! ### 5. The dummy patch and `ChainWatchInv` on the patched chain -/

def dummies (df : DeploymentFacts) (u p m r : Pubkey) : Pubkey → Option ChainAcct := fun k =>
  if k = p then some (dummyPfl df u p)
  else if k = m then some (dummyMkt df m)
  else if k = r then some (dummyRec df u m r)
  else none

theorem dummies_keys (df : DeploymentFacts) (u p m r : Pubkey) :
    ∀ k a, dummies df u p m r k = some a → a.key = k := by
  intro k a h
  unfold dummies at h
  by_cases hp : k = p
  · subst hp; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · by_cases hm : k = m
    · subst hm; simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · by_cases hr : k = r
      · subst hr; simp only [hp, hm, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
      · simp only [hp, hm, hr, ↓reduceIte] at h; cases h

theorem dummies_none {df : DeploymentFacts} {u p m r k : Pubkey} (hp : k ≠ p) (hm : k ≠ m) (hr : k ≠ r) :
    dummies df u p m r k = none := by
  simp only [dummies, hp, hm, hr, ↓reduceIte]

theorem dummies_some_mem {df : DeploymentFacts} {u p m r k : Pubkey} {a : ChainAcct}
    (h : dummies df u p m r k = some a) : k = p ∨ k = m ∨ k = r := by
  by_cases hp : k = p; · exact Or.inl hp
  by_cases hm : k = m; · exact Or.inr (Or.inl hm)
  by_cases hr : k = r; · exact Or.inr (Or.inr hr)
  rw [dummies_none hp hm hr] at h; cases h

/-- `ChainDexConserved` only looks at the accounts at `df.dexKey` and `df.vaultTokKey`. -/
theorem chainDexConserved_congr {df : DeploymentFacts} {c c' : Chain}
    (hd : c'.accts df.dexKey = c.accts df.dexKey) (hv : c'.accts df.vaultTokKey = c.accts df.vaultTokKey)
    (h : ChainDexConserved df c) : ChainDexConserved df c' := by
  obtain ⟨dA, vA, h0, hD, hV, rest⟩ := h
  exact ⟨dA, vA, h0, hd.trans hD, hv.trans hV, rest⟩

theorem watchInv_patch (df : DeploymentFacts) {c : Chain} {u p m r : Pubkey}
    (hDex : ChainDexConserved df c) (hRew : ChainDexMktRewBpsLe df c)
    (hpm : p ≠ m) (hpr : p ≠ r) (hmr : m ≠ r)
    (hdp : df.dexKey ≠ p) (hdm : df.dexKey ≠ m) (hdr : df.dexKey ≠ r)
    (hvp : df.vaultTokKey ≠ p) (hvm : df.vaultTokKey ≠ m) (hvr : df.vaultTokKey ≠ r) :
    ChainWatchInv df u p m r (patch c (dummies df u p m r) (dummies_keys df u p m r)) := by
  have hP : dummies df u p m r p = some (dummyPfl df u p) := by simp only [dummies, ↓reduceIte]
  have hM : dummies df u p m r m = some (dummyMkt df m) := by simp only [dummies, hpm.symm, ↓reduceIte]
  have hR : dummies df u p m r r = some (dummyRec df u m r) := by
    simp only [dummies, hpr.symm, hmr.symm, ↓reduceIte]
  refine ⟨chainDexConserved_congr (patch_accts_none (dummies_none hdp hdm hdr))
      (patch_accts_none (dummies_none hvp hvm hvr)) hDex, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dummyPfl_ok df u p
    exact ⟨_, patch_accts_some hP, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := dummyMkt_ok df m
    exact ⟨_, patch_accts_some hM, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := dummyRec_ok df u m r
    exact ⟨_, patch_accts_some hR, h1, h2, h3, h4, h5⟩
  · intro k a hA hOwn hSz hMag
    cases hk : dummies df u p m r k with
    | none => rw [patch_accts_none hk] at hA; exact hRew k a hA hOwn hSz hMag
    | some a' =>
      rw [patch_accts_some hk] at hA; cases hA
      rcases dummies_some_mem hk with rfl | rfl | rfl
      · rw [hP] at hk; cases hk
        exact absurd hSz (by show (mkData 976 _).size ≠ 416; rw [mkData_size]; decide)
      · rw [hM] at hk; cases hk; exact (dummyMkt_ok df k).2.2.2.2.2.2.2.2
      · rw [hR] at hk; cases hk
        exact absurd hSz (by show (mkData 88 _).size ≠ 416; rw [mkData_size]; decide)

/-! ### 6. Per-step preservation of the dex-only invariant -/

/-- The dex-only invariant: dex conservation plus birth-immutable `rewardBps ≤ BPS_DEN` on every
    program-owned market account. -/
def DexInv (df : DeploymentFacts) (c : Chain) : Prop :=
  ChainDexConserved df c ∧ ChainDexMktRewBpsLe df c

theorem not_mem_split {x a b : Pubkey} {metas : List TxAccMeta}
    (h : x ∉ a :: b :: metas.map (·.key)) : a ≠ x ∧ b ≠ x ∧ ∀ mt ∈ metas, mt.key ≠ x :=
  ⟨fun e => h (by simp [e]), fun e => h (by simp [e]),
   fun mt hmt e => h (by simp only [List.mem_cons, List.mem_map]; exact Or.inr (Or.inr ⟨mt, hmt, e⟩))⟩

theorem fresh_three (L : List Pubkey) (hL : L.length + 2 < 2 ^ 64) :
    ∃ p m r : Pubkey, p ∉ L ∧ m ∉ L ∧ r ∉ L ∧ p ≠ m ∧ p ≠ r ∧ m ≠ r := by
  obtain ⟨p, hp⟩ := exists_fresh_key L (by omega)
  obtain ⟨m, hm⟩ := exists_fresh_key (p :: L) (by simp; omega)
  obtain ⟨r, hr⟩ := exists_fresh_key (m :: p :: L) (by simp; omega)
  refine ⟨p, m, r, hp, fun h => hm (List.mem_cons_of_mem _ h),
    fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
    fun e => hm (by simp [e]), fun e => hr (by simp [e]), fun e => hr (by simp [e])⟩

/-- Fresh dummy keys for a transaction: outside its account list and distinct from dex / vault. -/
structure FreshFor (df : DeploymentFacts) (metas : List TxAccMeta) (p m r : Pubkey) : Prop where
  pm : p ≠ m
  pr : p ≠ r
  mr : m ≠ r
  dp : df.dexKey ≠ p
  dm : df.dexKey ≠ m
  dr : df.dexKey ≠ r
  vp : df.vaultTokKey ≠ p
  vm : df.vaultTokKey ≠ m
  vr : df.vaultTokKey ≠ r
  metas_p : ∀ mt ∈ metas, mt.key ≠ p
  metas_m : ∀ mt ∈ metas, mt.key ≠ m
  metas_r : ∀ mt ∈ metas, mt.key ≠ r

theorem exists_freshFor (df : DeploymentFacts) (metas : List TxAccMeta) (hLen : metas.length ≤ 255) :
    ∃ p m r, FreshFor df metas p m r := by
  obtain ⟨p, m, r, hp, hm, hr, hpm, hpr, hmr⟩ :=
    fresh_three (df.dexKey :: df.vaultTokKey :: metas.map (·.key)) (by simp; omega)
  obtain ⟨dp, vp, mp⟩ := not_mem_split hp
  obtain ⟨dm, vm, mm⟩ := not_mem_split hm
  obtain ⟨dr, vr, mr⟩ := not_mem_split hr
  exact ⟨p, m, r, ⟨hpm, hpr, hmr, dp, dm, dr, vp, vm, vr, mp, mm, mr⟩⟩

theorem FreshFor.dummies_metas {df : DeploymentFacts} {metas : List TxAccMeta} {p m r : Pubkey}
    (hF : FreshFor df metas p m r) (u : Pubkey) :
    ∀ mt ∈ metas, dummies df u p m r mt.key = none := fun mt hmt =>
  dummies_none (hF.metas_p mt hmt) (hF.metas_m mt hmt) (hF.metas_r mt hmt)

/-- Project the patched post-state's `ChainWatchInv` back onto the real post-state. -/
theorem dexInv_of_patch_commit (df : DeploymentFacts) {c : Chain} {u p m r : Pubkey}
    {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hF : FreshFor df metas p m r) (hRew : ChainDexMktRewBpsLe df c)
    (hW : ChainWatchInv df u p m r
      (commitTx (patch c (dummies df u p m r) (dummies_keys df u p m r)) metas signers sPost)) :
    DexInv df (commitTx c metas signers sPost) := by
  have hM := hF.dummies_metas u
  refine ⟨chainDexConserved_congr
      (commitTx_patch_none hM sPost (dummies_none hF.dp hF.dm hF.dr)).symm
      (commitTx_patch_none hM sPost (dummies_none hF.vp hF.vm hF.vr)).symm hW.1, ?_⟩
  intro k a hA hOwn hSz hMag
  cases hk : dummies df u p m r k with
  | none =>
    rw [← commitTx_patch_none (hD := dummies_keys df u p m r) hM sPost hk] at hA
    exact hW.2.2.2.2 k a hA hOwn hSz hMag
  | some a' =>
    have hNot : ∀ mt ∈ metas, mt.key ≠ k := fun mt hmt => by
      rcases dummies_some_mem hk with rfl | rfl | rfl
      · exact hF.metas_p mt hmt
      · exact hF.metas_m mt hmt
      · exact hF.metas_r mt hmt
    rw [commitTx_readOnly_eq c metas signers sPost (metaIsWritable_of_not_mem hNot)] at hA
    exact hRew k a hA hOwn hSz hMag

theorem patch_mkt_shares_pos (df : DeploymentFacts) {c : Chain} {u p m r : Pubkey}
    {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hF : FreshFor df metas p m r) :
    0 < chainMktTotalInsShares
      (commitTx (patch c (dummies df u p m r) (dummies_keys df u p m r)) metas signers sPost) m := by
  have hMm : dummies df u p m r m = some (dummyMkt df m) := by
    simp only [dummies, hF.pm.symm, ↓reduceIte]
  unfold chainMktTotalInsShares Chain.acctOrEmpty
  rw [commitTx_readOnly_eq _ metas signers sPost (metaIsWritable_of_not_mem hF.metas_m),
    patch_accts_some hMm]
  exact (dummyMkt_ok df m).2.2.2.2.2.2.2.1

/-- **Program transaction step** (`targetTx` / `inboundCpi` under `defaultCpiHandler`). -/
theorem executeChainTxn_preserves_dexInv
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hI : DexInv df c) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) :
    DexInv df (executeChainTxn c df.percProgId Program.dispatch metas signers ix) := by
  obtain ⟨p, m, r, hF⟩ := exists_freshFor df metas hB.1
  have hM := hF.dummies_metas df.vaultPdaKey
  have hW0 := watchInv_patch df (u := df.vaultPdaKey) hI.1 hI.2 hF.pm hF.pr hF.mr
    hF.dp hF.dm hF.dr hF.vp hF.vm hF.vr
  have hB' := agaveTxBounds_patch (hD := dummies_keys df df.vaultPdaKey p m r) hM hB
  unfold executeChainTxn; dsimp only
  cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) with
  | err _ _ => exact hI
  | ok v sPost =>
    cases v
    have hDisp' : Program.dispatch ACC_MEM_LO (serializeTx
        (patch c (dummies df df.vaultPdaKey p m r) (dummies_keys df df.vaultPdaKey p m r))
        metas signers ix df.percProgId) = .ok () sPost := by
      rw [serializeTx_patch hM]; exact hDisp
    have hStep := targetTx_preserves_chain_invariants df tcb _ metas signers ix sPost
      hVaultNotSig hVaultNotSig hB' hW0 (patch_mkt_shares_pos df hF) hDisp'
    exact dexInv_of_patch_commit df hF hI.2 hStep.1

/-- **Matcher transaction step** (`matcherTx`: op 23 under any `CpiPolicy` matcher handler). -/
theorem executeChainTxnWithCpi_op23_preserves_dexInv
    (df : DeploymentFacts)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hCpi : VerifyCpiHandler) (hPol : CpiPolicy df.percProgId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hI : DexInv df c) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hBounds : AgaveTxBounds c metas signers ix) :
    DexInv df (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi) := by
  obtain ⟨p, m, r, hF⟩ := exists_freshFor df metas hBounds.1
  have hM := hF.dummies_metas df.vaultPdaKey
  have hW0 := watchInv_patch df (u := df.vaultPdaKey) hI.1 hI.2 hF.pm hF.pr hF.mr
    hF.dp hF.dm hF.dr hF.vp hF.vm hF.vr
  have hB' := agaveTxBounds_patch (hD := dummies_keys df df.vaultPdaKey p m r) hM hBounds
  unfold executeChainTxnWithCpi; dsimp only
  cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) with
  | err _ _ => exact hI
  | ok v sPost =>
    cases v
    have hOp23Call : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost := by
      unfold Program.dispatch at hDisp
      obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
      obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
      obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
      have hRes1 := serializeTx_resets_runtime c metas signers ix df.percProgId
      have h0' := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler _ _ _ h0
      rw [show { serializeTxWithCpi c metas signers ix df.percProgId hCpi with cpiHandler := defaultCpiHandler } =
        serializeTx c metas signers ix df.percProgId from with_cpi_default hRes1.2.2.1] at h0'
      rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c metas signers ix df.percProgId hBounds.1 hBounds.2.1 hBounds.2.2)] at h0'; cases h0'
      have hop23 : op = IxOp.tradeWithMatcher := by
        rw [hop]; change (serializeTx c metas signers ix df.percProgId).mem _ = _
        simpa [u64_add_0] using (serializeTx_ix_byte c metas signers ix df.percProgId hBounds.2.2 (i := 0) (by omega)).trans hOp23.2
      rw [hop23] at k2
      simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth, IxOp.updateOracle,
        IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
        IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.forceClosePair,
        IxOp.resolveMarket, IxOp.claimResolved, IxOp.tombstoneMarket, IxOp.closeAccount, IxOp.sweepSurplus,
        IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using k2
    have hCall' : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi
        (patch c (dummies df df.vaultPdaKey p m r) (dummies_keys df df.vaultPdaKey p m r))
        metas signers ix df.percProgId hCpi) = .ok () sPost := by
      rw [serializeTxWithCpi_patch hM]; exact hOp23Call
    have hStep := targetTx_op23_matcher_ok df _ metas signers ix hCpi sPost hPol hVaultNotSig hB' hW0 hCall'
    exact dexInv_of_patch_commit df hF hI.2 hStep.1

/-- **External transaction step** (dex part of `percolator_chainStep_external_preserves_all`). -/
theorem external_preserves_dexInv
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hI : DexInv df c)
    (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
    (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
      c'.accts k = some a' → a'.owner = df.percProgId → ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
    (hSplAuth : ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
      ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨ ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
      ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧ a'.splIsNative = a.splIsNative ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat) :
    DexInv df c' := by
  obtain ⟨dexAcct, vaultAcct, hVpEq, hDexEq, hVaultEq, hDexOwn, hDexSize, hDexMagic, hDexVault,
    hVaultInit, hVaultOwner, hVaultNoDel, hVaultNat, hFiveSum, hVaultBacked⟩ := hI.1
  obtain ⟨lamD, _, hDex'⟩ := hProgOwned df.dexKey dexAcct hDexEq hDexOwn
  obtain ⟨v', hv', hVInit', _, hVOwn', hVDel', _, hVNat', hVBal'⟩ := hSplAuth df.vaultTokKey vaultAcct hVaultEq hVaultInit
    (Or.inl ⟨by rw [hVaultOwner]; exact tcb.vaultPdaIsOffCurve, hVaultOwner⟩) (Or.inl hVaultNoDel)
  have hRew' : ChainDexMktRewBpsLe df c' := fun k a' hA' hOwn' hSz' hMag' => by
    have hZeroBad : (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) → False := fun hNo => by
      have hZ := hNoFakeProg k a' hNo hA' hOwn'
      have h0 : byteArrayReadU32 a'.data 0 = 0 := by
        unfold byteArrayReadU32
        rw [hZ 0 (by rw [hSz']; decide), hZ 1 (by rw [hSz']; decide), hZ 2 (by rw [hSz']; decide), hZ 3 (by rw [hSz']; decide)]; decide
      exact absurd (h0.symm.trans hMag') (by decide)
    cases hOld : c.accts k with
    | none => exact absurd (fun _ h => by rw [hOld] at h; cases h) hZeroBad
    | some a =>
      by_cases hOwn : a.owner = df.percProgId
      · obtain ⟨lam', _, hEq'⟩ := hProgOwned k a hOld hOwn; rw [hEq'] at hA'; cases hA'; exact hI.2 k a hOld hOwn hSz' hMag'
      · exact absurd (fun a0 h0 => by rw [hOld] at h0; cases h0; exact hOwn) hZeroBad
  exact ⟨⟨{ dexAcct with lamports := lamD }, v', hVpEq, hDex', hv', hDexOwn, hDexSize, hDexMagic, hDexVault,
            hVInit', hVOwn'.trans hVaultOwner, hVDel'.trans hVaultNoDel, hVNat'.trans hVaultNat,
            hFiveSum, Nat.le_trans hVaultBacked hVBal'⟩, hRew'⟩

/-- **Tick step**: accounts unchanged. -/
theorem tick_preserves_dexInv (df : DeploymentFacts) {c c' : Chain} (hAccts : c'.accts = c.accts)
    (hI : DexInv df c) : DexInv df c' :=
  ⟨chainDexConserved_congr (by rw [hAccts]) (by rw [hAccts]) hI.1,
   fun k a hA => hI.2 k a (by rw [← hAccts]; exact hA)⟩

/-! ### 7. Trace theorem -/

/-- One `PercolatorBoundedStep` preserves `DexInv`. The only side condition: the vault PDA is not
    an allowed inbound-CPI PDA signer. -/
theorem percolator_boundedStep_preserves_dexInv
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c c' : Chain}
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hI : DexInv df c)
    (hStep : PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c c') :
    DexInv df c' := by
  have hExtVault : ∀ signers, ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers →
      df.vaultPdaKey ∉ signers := fun signers hS hv =>
    (hS df.vaultPdaKey hv).elim (fun h => h.2 tcb.vaultPdaIsOffCurve) (fun h => hInboundNeVault df.vaultPdaKey h.1 rfl)
  cases hStep with
  | tick _ hAccts => exact tick_preserves_dexInv df hAccts hI
  | externalTx hProgOwned hNoFake hSplAuth _ =>
    exact external_preserves_dexInv df tcb hI hProgOwned hNoFake hSplAuth
  | targetTx metas signers ix hSign hBounds =>
    exact executeChainTxn_preserves_dexInv df tcb hI
      (offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)) hBounds
  | inboundCpi metas signers ix hSign hBounds =>
    exact executeChainTxn_preserves_dexInv df tcb hI (hExtVault signers hSign) hBounds
  | matcherTx metas signers ix hCpi hPol hOp23 hSign hBounds =>
    exact executeChainTxnWithCpi_op23_preserves_dexInv df hCpi hPol hOp23 hI (hExtVault signers hSign) hBounds

/-- **MAIN THEOREM.** `ChainDexConserved` (with the birth-immutable `ChainDexMktRewBpsLe`) is preserved
    along every `PercolatorBoundedTrace`, with no watched user / portfolio / market / receipt, no
    `ChainReceiptsBounded`, no receipt-share positivity and no `u`-signer separation. -/
theorem percolator_boundedTrace_preserves_dexConserved
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hDex₀ : ChainDexConserved df c₀) (hRew₀ : ChainDexMktRewBpsLe df c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainDexConserved df cₙ ∧ ChainDexMktRewBpsLe df cₙ := by
  induction hTr with
  | refl => exact ⟨hDex₀, hRew₀⟩
  | step _ hStep ih => exact percolator_boundedStep_preserves_dexInv df tcb hInboundNeVault ih hStep

/-- Reader form of the main theorem (Toly's `C + I + R + S + F = V ∧ V ≤ T_actual`). -/
theorem chainDexConserved_readers_trace_dexOnly
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (hInboundNeVault : ∀ k, allowedInboundPdas k → k ≠ df.vaultPdaKey)
    (hDex₀ : ChainDexConserved df c₀) (hRew₀ : ChainDexMktRewBpsLe df c₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ChainBuckets.chainDexC df cₙ + ChainBuckets.chainDexI df cₙ + ChainBuckets.chainDexR df cₙ +
        ChainBuckets.chainDexS df cₙ + ChainBuckets.chainDexF df cₙ = ChainBuckets.chainDexV df cₙ ∧
      ChainBuckets.chainDexV df cₙ ≤ ChainBuckets.chainSplVaultBalance df cₙ :=
  ChainBuckets.chainDexConserved_readers
    (percolator_boundedTrace_preserves_dexConserved df tcb hInboundNeVault hDex₀ hRew₀ hTr).1

/-- Sanity: the upstream hypothesis bundle implies ours (so the new theorem is a strict
    generalisation of `ChainBuckets.chainDexConserved_readers_trace` for the dex conclusion). -/
theorem dexInv_of_watchInv {df : DeploymentFacts} {u pKey mKey rKey : Pubkey} {c : Chain}
    (h : ChainWatchInv df u pKey mKey rKey c) :
    ChainDexConserved df c ∧ ChainDexMktRewBpsLe df c :=
  ⟨h.1, h.2.2.2.2⟩

/-! ### 8. Non-vacuity of the start hypotheses (real mainnet keys) -/

/-- `ChainDexMktRewBpsLe` holds on the concrete `ChainBuckets.wChain` (no market-sized accounts). -/
theorem wChain_rewBpsLe :
    ChainDexMktRewBpsLe MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain := by
  intro k a hA _ hSz _
  have hne : MainnetFacts.MAINNET_VAULT_PDA ≠ MainnetFacts.MAINNET_DEX := by decide
  by_cases h1 : k = MainnetFacts.MAINNET_DEX
  · subst h1
    rw [ChainBuckets.wChain_dex] at hA; cases hA
    exact absurd hSz (by show ChainBuckets.wDexData.size ≠ 416; rw [ChainBuckets.wDexData_size]; decide)
  · by_cases h2 : k = MainnetFacts.MAINNET_VAULT_PDA
    · subst h2
      rw [ChainBuckets.wChain_vault] at hA; cases hA
      exact absurd hSz (by show ChainBuckets.wVaultData.size ≠ 416; rw [ChainBuckets.wVaultData_size]; decide)
    · simp only [ChainBuckets.wChain, h1, h2, ↓reduceIte] at hA; cases hA

/-- Both start hypotheses of the main theorem hold together on a concrete chain with non-trivial
    buckets (C=100, I=50, R=30, S=15, F=5, V=200, T=250), and the signer side condition holds for
    `allowedInboundPdas := fun _ => False`. -/
theorem dexOnly_hyps_nonvacuous :
    ChainDexConserved MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    ChainDexMktRewBpsLe MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    (∀ k : Pubkey, (fun _ => False) k → k ≠ MainnetFacts.mainnetDeploymentFacts.vaultPdaKey) :=
  ⟨ChainBuckets.wChain_dexConserved, wChain_rewBpsLe, fun _ h => h.elim⟩

end Percolator.ChainDexTrace
