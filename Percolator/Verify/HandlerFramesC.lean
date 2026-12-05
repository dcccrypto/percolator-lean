/-
  Percolator.Verify.HandlerFramesC
  Unified `Spec.ChainStepSummary` handler proofs for:
    - Dead opcodes (`1, 3, 20, ≥ 24`): `deadOp_dispatch_never_ok`, `deadOp_dispatch_summary`
    - Op 18 (`TombstoneMarket`): `op18_tombstoneMarket_summary`
    - Op 19 (`CloseAccount`): `op19_closeAccount_summary`
    - Op 21 (`ClaimReward`): `op21_claimReward_summary`
    - Op 22 (`SetPortfolioMatcher`): `op22_setPortfolioMatcher_summary`
    - Op 23 (`TradeWithMatcher`, native `LeanSVM.Verify.CpiPolicyAgave` centerpiece):
      `op23_tradeWithMatcher_summary`
    - 0-hypothesis Agave realloc (+10,240 B) + lamport + MRET matcher witness:
      `agaveReallocLamportMatcherCpi_satisfies_cpiPolicyAgave`,
      `concrete_succeeding_agave_matcher_witness`.

  Pure Lean 4 kernel standards: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 warnings, 0 heartbeat bumps, 0 `bv_decide`, 0 `native_decide`,
  0 `UserSecurity.*` references, 0 unconstrained existentials.
-/
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.HandlerFramesC

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.KernelSpecs

/-! ===========================================================================
    SECTION 1: SHARED COMMITLIFT, SLOT-GEOMETRY & MAGIC HELPERS
    =========================================================================== -/

private theorem readU32_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 4 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU32 p = s2.readU32 p := by
  have h0 : s1.mem p = s2.mem p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  unfold SvmState.readU32; rw [h0, h1, h2, h3]

private theorem readU64_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  have hLo : s1.readU32 p = s2.readU32 p := readU32_eq_of_mem_eq fun k hk => h k (by omega)
  have hHi : s1.readU32 (p + 4) = s2.readU32 (p + 4) := readU32_eq_of_mem_eq fun k hk => by
    have he : p + 4 + UInt64.ofNat k = p + UInt64.ofNat (4 + k) := by
      have : (4 : UInt64) + UInt64.ofNat k = UInt64.ofNat (4 + k) := by
        cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => cases k with | zero => rfl | succ _ => omega
      rw [u64_add_assoc, this]
    rw [he]; exact h (4 + k) (by omega)
  unfold SvmState.readU64; rw [hLo, hHi]

private theorem serializeTxWithCpi_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU8 p =
      (serializeTx c metas signers ix progId).readU8 p := by
  unfold SvmState.readU8; rw [serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readU32 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU32 p =
      (serializeTx c metas signers ix progId).readU32 p := by
  unfold SvmState.readU32; rw [serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU64 p =
      (serializeTx c metas signers ix progId).readU64 p := by
  unfold SvmState.readU64 SvmState.readU32; rw [serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readPubkey (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) p =
      readPubkey (serializeTx c metas signers ix progId) p := by
  unfold readPubkey; simp only [serializeTxWithCpi_readU64]

private theorem serializeTxWithCpi_accOwner (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (acc : AccountView) :
    accOwner (serializeTxWithCpi c metas signers ix progId hCpi) acc =
      accOwner (serializeTx c metas signers ix progId) acc :=
  serializeTxWithCpi_readPubkey c metas signers ix progId hCpi (AccountView.ownerPtr acc)

private theorem acct_some_of_dataSize_ne_zero {c : Chain} {k : Pubkey}
    (hne : (c.acctOrEmpty k).data.size ≠ 0) :
    ∃ a : ChainAcct, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty at hne ⊢
  cases h : c.accts k with
  | none => rw [h] at hne; exact absurd rfl hne
  | some a => exact ⟨a, rfl, rfl⟩

private theorem commitTx_none_size_zero_of_len_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) (hNone : c.accts k = none)
    (hLen : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {a' : ChainAcct} (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.data.size = 0 := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    rw [hCommit] at hPost; cases hPost
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = emptyChainAcct (metas[j]'hj).key 0 := by
      unfold Chain.acctOrEmpty emptyChainAcct; rw [hkj, hNone]
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 0 +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have := hI.2.1; rw [hOr] at this; exact this
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hDlenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        (serializeTx c metas signers ix progId).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) := by
      apply readU64_eq_of_mem_eq
      intro o ho
      have hAdd : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset + UInt64.ofNat o =
          accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80 + UInt64.ofNat o := rfl
      rw [hAdd]
      have h80' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := h80
      exact hLen j hj hkj hnd _ ⟨by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; exact Nat.le_add_right _ _,
        by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]; exact Nat.add_lt_add_left ho _⟩
    rw [readChainAcctFromSlot_size, hDlenEq, hI.2.2.2.2.2.2.1, hOr]; rfl
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost
    cases hPost

private theorem commitTx_untouched_acct_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    (hNotNewWrt : ¬ (c.accts k = none ∧ metaIsWritable metas k = true))
    (hAgree : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  cases hOld : c.accts k with
  | none =>
    have hRO : metaIsWritable metas k = false := by
      cases hw : metaIsWritable metas k with
      | false => rfl
      | true => exact absurd ⟨hOld, hw⟩ hNotNewWrt
    rw [commitTx_readOnly_eq c metas signers sPost hRO, hOld]
  | some a =>
    exact commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hOld
      (fun j hj hkj hnd x hx =>
        hAgree j hj hkj hnd x (by
          have hOr : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [hOld]
          rw [hOr]; exact hx))

private theorem inSpanNat_hdrData_sub_inSlotFull {p : Ptr} {sz : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpanNat (p + 40) (48 + sz) x) :
    inSlotFull p sz x := by
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat
  have h40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  rw [h40] at hx; omega

private theorem inSpanNat_len_sub_hdrData {p : Ptr} {sz : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpanNat (p + 80) 8 x) :
    inSpanNat (p + 40) (48 + sz) x := by
  unfold inSpanNat at hx ⊢
  have h40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have h80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  rw [h40]; rw [h80] at hx; omega

private theorem inSlotFull_ge_accLo {p : Ptr} {sz : Nat} {x : UInt64}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hx : inSlotFull p sz x) :
    ACC_MEM_LO.toNat ≤ x.toNat := by
  unfold inSlotFull inSpanNat at hx; omega

private theorem dataField_inSlotFull {p off w : Ptr} {sz : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hFit : off.toNat + w.toNat ≤ sz)
    (hx : inSpan (AccountView.dataPtr p + off) w x) :
    inSlotFull p sz x := by
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  have hOff : (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hPD]
  unfold inSpan at hx; rw [hOff] at hx
  unfold inSlotFull inSpanNat; omega

private theorem lamports_inSlotFull {p : Ptr} {sz : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpan (p + 72) 8 x) :
    inSlotFull p sz x := by
  have h72 : (p + 72).toNat = p.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  unfold inSpan at hx; rw [h72] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSlotFull inSpanNat; omega

private theorem nonDup_of_marker {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen)
    {j : Nat} (hj : j < specs.length)
    (hm : s.readU8 (accPtr input specs j) = ABI.nonDupMarker) :
    (specs[j]'hj).isDup = false := by
  have hV := hv.slotsValid j hj; unfold ValidAccSlot at hV
  cases hd : (specs[j]'hj).isDup with
  | false => rfl
  | true =>
    simp only [hd, ↓reduceIte] at hV
    exact absurd (hV.1.symm.trans hm) hV.2

private theorem dataSize_eq_of_slot_readU64
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64}
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1] at hLen
  have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj))
  have hMod := congrArg UInt64.toNat hLen
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hMod
  exact hMod

private theorem magic_mkt_ne_dex : MAGIC_MARKET ≠ MAGIC_DEX := by decide
private theorem magic_mkt_ne_pfl : MAGIC_MARKET ≠ MAGIC_PORTFOLIO := by decide
private theorem magic_mkt_ne_ins : MAGIC_MARKET ≠ MAGIC_INSURANCE := by decide
private theorem magic_mkt_ne_closed : MAGIC_MARKET ≠ MAGIC_CLOSED := by decide
private theorem magic_pfl_ne_dex : MAGIC_PORTFOLIO ≠ MAGIC_DEX := by decide
private theorem magic_pfl_ne_ins : MAGIC_PORTFOLIO ≠ MAGIC_INSURANCE := by decide
private theorem magic_pfl_ne_closed : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED := by decide
private theorem magic_ins_ne_dex : MAGIC_INSURANCE ≠ MAGIC_DEX := by decide
private theorem magic_ins_ne_closed : MAGIC_INSURANCE ≠ MAGIC_CLOSED := by decide
private theorem magic_dex_ne_closed : MAGIC_DEX ≠ MAGIC_CLOSED := by decide
private theorem magic_mret_ne_dex : MAGIC_MRET ≠ MAGIC_DEX := by decide
private theorem magic_mret_ne_mkt : MAGIC_MRET ≠ MAGIC_MARKET := by decide
private theorem magic_mret_ne_pfl : MAGIC_MRET ≠ MAGIC_PORTFOLIO := by decide
private theorem magic_mret_ne_ins : MAGIC_MRET ≠ MAGIC_INSURANCE := by decide
private theorem magic_mret_ne_closed : MAGIC_MRET ≠ MAGIC_CLOSED := by decide

private theorem liveKind_of_slot_check
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hOwn : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = progId)
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = exactLen)
    (hMag : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 0) = magic) :
    ∃ a, c.accts (metas[j]'hj).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = magic := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat :=
    dataSize_eq_of_slot_readU64 hB hj hnd hLen
  obtain ⟨a, hSome, hOr⟩ := acct_some_of_dataSize_ne_zero (c := c) (k := (metas[j]'hj).key)
    (by rw [hSz]; exact Nat.ne_of_gt (by omega))
  have hOwnEq : a.owner = progId := by
    rw [serializeTxWithCpi_accOwner] at hOwn
    unfold accOwner at hOwn; rw [hI.2.2.2.2.1, hOr] at hOwn; exact hOwn
  have hMagEq : acctMagic a = magic := by
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hSz]; omega)
    rw [hOr] at hR
    rw [serializeTxWithCpi_readU32] at hMag
    exact hR.symm.trans hMag
  exact ⟨a, hSome, hOwnEq, by rw [← hOr, hSz], hMagEq⟩

/-! ===========================================================================
    SECTION 2: DEAD-OPCODE REJECTION & SUMMARY (`1, 3, 20, ≥ 24`)
    =========================================================================== -/

/-- Dead opcodes (`1, 3, 20, ≥ 24`) unconditionally fail on `serializeTxWithCpi`. -/
theorem deadOp_dispatch_never_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hIxPos : 1 ≤ ix.size)
    (hDead : isDeadOp (byteArrayRead ix 0)) :
    Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) ≠ .ok () sPost := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hParse := hv.parseIxOnly_valid
  have hByte : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = byteArrayRead ix 0 := by
    rw [serializeTxWithCpi_readU8]
    have hb := serializeTx_ix_byte c metas signers ix df.percProgId hB.2.2 (i := 0) hIxPos
    simpa [SvmState.readU8, u64_add_0] using hb
  exact dispatch_dead_ops_never_ok ACC_MEM_LO _ _ sPost _ _ _ _ hParse (by rw [hByte]; exact hDead)

/-- Vacuous `ChainStepSummary` for deleted / dead opcodes (`1, 3, 20, ≥ 24`). -/
def deadOp_dispatch_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hIxPos : 1 ≤ ix.size)
    (hDead : isDeadOp (byteArrayRead ix 0))
    (hOk : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  False.elim (deadOp_dispatch_never_ok df c metas signers ix hCpi hB hIxPos hDead hOk)

/-! ===========================================================================
    SECTION 3: OP 18 (`TombstoneMarket`) — `op18_tombstoneMarket_summary`
    =========================================================================== -/

private theorem op18_exec_spec
    {sPre sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sPre ACC_MEM_LO specs ixLen)
    (hOk : Program.handleTombstoneMarket ACC_MEM_LO sPre = .ok () sPost) :
    ∃ h1 : 1 ≤ specs.length,
      (specs[0]'(by omega)).isDup = false ∧
      let mkt := accPtr ACC_MEM_LO specs 0
      let pid := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
      sPre.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner sPre mkt = readPubkey sPre pid ∧
      sPre.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      sPre.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET ∧
      sPost = sPre.writeU8 (AccountView.dataPtr mkt + MktOff.status) STATUS_TOMBSTONED := by
  unfold Program.handleTombstoneMarket at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨mkt, ixSlice, progId⟩, s1, hParse, k1⟩
  obtain ⟨hs1, hLen1, rfl, _, rfl, hnd0⟩ := hv.parseStrict1_ok hParse
  subst hs1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, hW, k2⟩
  rcases (prog_requireWritable_ok_iff _ _ _).mp hW with ⟨hWrtByte, hs2⟩; subst hs2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, hCM, k3⟩
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCM with ⟨hOwn, hDlen, hMag, hs3⟩; subst hs3
  have k4 := bind_loadU8_ok k3
  have ⟨_, k5⟩ := bind_require_ok k4
  have k6 := bind_loadU64_ok k5; have k7 := bind_loadU64_ok k6
  have k8 := bind_loadU64_ok k7; have k9 := bind_loadU64_ok k8
  have k10 := bind_loadU64_ok k9; have k11 := bind_loadU64_ok k10
  have k12 := bind_loadU64_ok k11; have k13 := bind_loadU64_ok k12
  have k14 := bind_loadU64_ok k13
  have ⟨_, k15⟩ := bind_require_ok k14
  rw [storeU8_ok_iff] at k15
  exact ⟨hLen1, hnd0, hWrtByte, hOwn, hDlen, hMag, k15⟩

private def op18_bundle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTombstoneMarket ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    { _s : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) } := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hExec := op18_exec_spec hv hOk
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hLenPos : 0 < metas.length := by obtain ⟨h1, _⟩ := hExec; omega
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [hSL]; exact hLenPos)).isDup = false := hExec.2.1
  have hWrtByte : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hExec.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hPid : readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hOwn0 : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := hExec.2.2.2.1.trans hPid
  have hDlen0 := hExec.2.2.2.2.1
  have hMag0 := hExec.2.2.2.2.2.1
  have hsPost := hExec.2.2.2.2.2.2
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hLenPos hnd0 hWrtByte
  have hLive0 := liveKind_of_slot_check hB hLenPos hnd0 (by decide) hOwn0 hDlen0 hMag0
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB hLenPos hnd0
  have hMktSz : (c.acctOrEmpty (metas[0]'hLenPos).key).data.size = MktOff.size.toNat :=
    dataSize_eq_of_slot_readU64 hB hLenPos hnd0 hDlen0
  have hMemEq : ∀ x : UInt64,
      x ≠ AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro x hne
    rw [hsPost]
    have hOut := mem_writeU8_outside (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status)
      x STATUS_TOMBSTONED (fun hin => by
        unfold inSpan at hin
        have h1 : (1 : UInt64).toNat = 1 := rfl
        exact hne (UInt64.toNat_inj.mp (by omega)))
    rw [hOut, serializeTxWithCpi_mem]
  have hOtherAgree : ∀ k, k ≠ (metas[0]'hLenPos).key →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro k hkNe j hj hkj hndj x hx
    apply hMemEq x; intro hEq
    have hjNe0 : j ≠ 0 := fun hEq0 => hkNe (by rw [← hkj]; simp [hEq0])
    have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
        (c.acctOrEmpty (metas[0]'hLenPos).key).data.size x := by
      rw [hEq]
      exact dataField_inSlotFull hI0.2.1 (w := 1) (by rw [hMktSz]; decide)
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hkj]; exact inSpanNat_hdrData_sub_inSlotFull (by rw [← hkj]; exact hIj.2.1) hx
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hLenPos hj (Ne.symm hjNe0) hnd0 hndj hInj hIn0
  have hOtherSome : ∀ k a, k ≠ (metas[0]'hLenPos).key → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := fun k a hne hOld =>
    commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB
      (fun h => by rw [hOld] at h; cases h.1) (hOtherAgree k hne) |>.trans hOld
  have hOtherNoneSz0 : ∀ k a', k ≠ (metas[0]'hLenPos).key → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := fun k a' hne hNone hPost =>
    commitTx_none_size_zero_of_len_agree c metas signers ix df.percProgId sPost k hB hNone
      (fun j hj hkj hndj x hx => by
        have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
        exact hOtherAgree k hne j hj hkj hndj x (inSpanNat_len_sub_hdrData (by rw [← hkj]; exact hIj.2.1) hx)) hPost
  have hMktPost : ∀ mAcct, c.accts (metas[0]'hLenPos).key = some mAcct →
      ∃ mAcct', (commitTx c metas signers sPost).accts (metas[0]'hLenPos).key = some mAcct' ∧
        mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧
        mAcct'.executable = mAcct.executable ∧
        (∀ i : Nat, i ≠ MktOff.status.toNat → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i) := by
    intro mAcct hOld
    have hOr : c.acctOrEmpty (metas[0]'hLenPos).key = mAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNW0 := hI0.2.1; rw [hOr] at hNW0
    have hSzM : mAcct.data.size = 360 := by rw [← hOr]; exact hMktSz
    have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hSt4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 92 := by
      rw [u64_add_toNat_noWrap (by have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 80).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    obtain ⟨mAcct', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[0]'hLenPos).key mAcct hB hOld
        0 hLenPos rfl hnd0 hWrt0
        (fun x hx => hMemEq x fun hEq => by rw [hEq] at hx; unfold inSpanNat at hx; rw [h40, hSt4] at hx; omega)
        (fun x hx => hMemEq x fun hEq => by rw [hEq] at hx; unfold inSpanNat at hx; rw [h80, hSt4] at hx; omega)
    refine ⟨mAcct', hCommit, hOwn', hSz', hExec', fun i hiNe => ?_⟩
    by_cases hi : i < mAcct.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hPD]
      rw [hMemEq _ (fun hEq => hiNe (by
        have := congrArg UInt64.toNat hEq; rw [hAi, hSt4] at this
        have : MktOff.status.toNat = 4 := rfl; omega))]
      have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
    · unfold byteArrayRead
      have hi' : ¬ (i < mAcct'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  have hMktFieldEq : ∀ m1 m2 : ChainAcct,
      (∀ i : Nat, i ≠ MktOff.status.toNat → byteArrayRead m2.data i = byteArrayRead m1.data i) →
      acctMagic m2 = acctMagic m1 ∧
      acctMktInsurance m2 = acctMktInsurance m1 ∧
      acctMktTotalInsShares m2 = acctMktTotalInsShares m1 ∧
      acctMktRealizedPool m2 = acctMktRealizedPool m1 ∧
      acctMktTotalPosPnl m2 = acctMktTotalPosPnl m1 ∧
      acctMktDeficitMode m2 = acctMktDeficitMode m1 ∧
      acctMktOiLong m2 = acctMktOiLong m1 ∧
      acctMktOiShort m2 = acctMktOiShort m1 ∧
      acctMktRawBasisLong m2 = acctMktRawBasisLong m1 ∧
      acctMktRawBasisShort m2 = acctMktRawBasisShort m1 ∧
      acctMktAdlLong m2 = acctMktAdlLong m1 ∧
      acctMktAdlShort m2 = acctMktAdlShort m1 := by
    intro m1 m2 hB4; have h4 : MktOff.status.toNat = 4 := rfl
    refine ⟨Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB4 (0 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (184 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (200 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (176 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (192 + j) (by omega),
      hB4 5 (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (208 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (216 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (224 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (232 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (240 + j) (by omega),
      Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB4 (248 + j) (by omega)⟩
  have hNeOfMagic : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_MARKET → k ≠ (metas[0]'hLenPos).key := by
    intro k a hk hmag hEq; subst hEq
    obtain ⟨m0, hm0, _, _, hMag0'⟩ := hLive0; rw [hm0] at hk; cases hk; exact hmag hMag0'
  have hNeOfOwner : ∀ k a, c.accts k = some a → a.owner ≠ df.percProgId → k ≠ (metas[0]'hLenPos).key := by
    intro k a hk hown hEq; subst hEq
    obtain ⟨m0, hm0, hOwn0', _, _⟩ := hLive0; rw [hm0] at hk; cases hk; exact hown hOwn0'
  refine ⟨
  { dexConservedPres := fun hCon => by
      rcases hCon with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩
      have hdNe := hNeOfMagic _ d hd (by rw [hlive.2.2]; exact Ne.symm magic_mkt_ne_dex)
      have hvNe := hNeOfOwner _ v hv' (by rw [hinit.1]; exact Ne.symm df.percProgNeSpl)
      exact ⟨hVt, d, v, hOtherSome _ d hdNe hd, hlive, hm, hp, h4,
        hOtherSome _ v hvNe hv', hinit, hvm, hvo, hdel, hle⟩
    receiptsBoundedPres := fun hAll mKey =>
      SharePool.receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey rAcct hr2 hR => by
          by_cases hEq : rKey = (metas[0]'hLenPos).key
          · subst hEq
            obtain ⟨m1, hm1, _, _, hMag1⟩ := hLive0
            obtain ⟨m1', hm1', _, _, _, hB4⟩ := hMktPost m1 hm1
            rw [hm1'] at hr2; cases hr2
            exact absurd (hR.1.2.2.symm.trans ((hMktFieldEq m1 rAcct hB4).1.trans hMag1)) magic_mkt_ne_ins.symm
          · cases hr1 : c.accts rKey with
            | none => have := hR.1.2.1; rw [hOtherNoneSz0 rKey rAcct hEq hr1 hr2] at this; cases this
            | some a1 => rw [hOtherSome rKey a1 hEq hr1] at hr2; cases hr2; exact rfl)
        (fun mAcct2 hm2 hLiveM2 => by
          by_cases hEq : mKey = (metas[0]'hLenPos).key
          · subst hEq
            obtain ⟨m1, hm1, hOwn1, hSz1, hMag1⟩ := hLive0
            obtain ⟨m1', hm1', _, _, _, hB4⟩ := hMktPost m1 hm1
            rw [hm1'] at hm2; cases hm2
            exact ⟨m1, hm1, ⟨hOwn1, hSz1, hMag1⟩, by rw [(hMktFieldEq m1 mAcct2 hB4).2.2.1]; exact Nat.le_refl _⟩
          · cases hm1 : c.accts mKey with
            | none => have := hLiveM2.2.1; rw [hOtherNoneSz0 mKey mAcct2 hEq hm1 hm2] at this; cases this
            | some m1 => rw [hOtherSome mKey m1 hEq hm1] at hm2; cases hm2; exact ⟨mAcct2, rfl, hLiveM2, Nat.le_refl _⟩)
        (fun mAcct hm1 hLiveOrCl => by
          by_cases hEq : mKey = (metas[0]'hLenPos).key
          · subst hEq
            obtain ⟨mAcct', hm2, hOwn', hSz', _, hB4⟩ := hMktPost mAcct hm1
            exact ⟨mAcct', hm2, hLiveOrCl.elim
              (fun hM => Or.inl ⟨hOwn'.trans hM.1, hSz'.trans hM.2.1, (hMktFieldEq mAcct mAcct' hB4).1.trans hM.2.2⟩)
              (fun hC => Or.inr ⟨hOwn'.trans hC.1, by rw [hSz']; exact hC.2.1, (hMktFieldEq mAcct mAcct' hB4).1.trans hC.2.2⟩)⟩
          · exact ⟨mAcct, hOtherSome mKey mAcct hEq hm1, hLiveOrCl⟩)
    dirtyKeys := fun k => k = (metas[0]'hLenPos).key ∨ (c.accts k = none ∧ metaIsWritable metas k = true)
    untouchedPres := fun k hk =>
      commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB
        (fun h => hk (Or.inr h)) (hOtherAgree k fun h => hk (Or.inl h))
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      have hNe := hNeOfMagic _ a1 h1 (by rw [hLive1.2.2]; exact Ne.symm magic_mkt_ne_dex)
      rw [hOtherSome _ a1 hNe h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ _ i hF => by
      by_cases hEq : mKey = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        exact hB4 i (by unfold MktBirthFrozenOff at hF; have : MktOff.status.toNat = 4 := rfl; omega)
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; rfl
    closedAbsorbing := fun k a1 h1 hCl =>
      ⟨a1, hOtherSome k a1 (hNeOfMagic k a1 h1 (by rw [hCl.2.2]; exact Ne.symm magic_mkt_ne_closed)) h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive _ =>
      ⟨a1, hOtherSome pKey a1 (hNeOfMagic pKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)) h1,
        hLive, rfl, rfl, rfl⟩
    insOwnerGated := fun rKey a1 h1 hLive _ =>
      ⟨a1, hOtherSome rKey a1 (hNeOfMagic rKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_ins)) h1,
        hLive, rfl, rfl, rfl⟩
    insNavMonotone := fun mKey a1 a2 _ h1 h2 _ _ _ _ => by
      by_cases hEq : mKey = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := hMktFieldEq a1 a2 hB4; rw [hF.2.1, hF.2.2.1]; exact Nat.le_refl _
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      by_cases hEq : mKey = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := hMktFieldEq a1 a2 hB4
        have hLive1 : isLiveMktAcct df.percProgId a1 :=
          ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩
        rw [hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2]
        exact hNb hLive1
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      by_cases hEq : mKey = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := hMktFieldEq a1 a2 hB4
        have hLive1 : isLiveMktAcct df.percProgId a1 :=
          ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩
        rw [hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2]
        exact hAdl hLive1
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 _ _ _ _ _ => by
      by_cases hEq : mKey = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := hMktFieldEq a1 a2 hB4
        refine ⟨MktValueEvent.zero _, Or.inr rfl, rfl, ?_⟩
        unfold MktValueEvent.valid MktValueEvent.zero; dsimp only
        rw [hF.2.2.2.1, hF.2.2.2.2.1]; exact ⟨(fun h => by cases h), by omega⟩
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2
        exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
      have hNe := hNeOfMagic pKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)
      exact ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 hNe h1, hLive, hLive, hDex, hOwn, rfl, rfl,
        allLegsBytesEq_refl a1⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      by_cases hEq : m = (metas[0]'hLenPos).key
      · subst hEq; obtain ⟨m0, hm0, _⟩ := hLive0; rw [h1] at hm0; cases hm0
      · have hSz := hOtherNoneSz0 m a2 hEq h1 h2; have := hL2.2.1; rw [hSz] at this; cases this),
     fun m a1 h1 hL1 => by
      by_cases hEq : m = (metas[0]'hLenPos).key
      · subst hEq
        obtain ⟨a2, h2, hOwn2, hSz2, _, hB4⟩ := hMktPost a1 h1
        exact ⟨a2, h2, Or.inl ⟨hOwn2.trans hL1.1, hSz2.trans hL1.2.1, (hMktFieldEq a1 a2 hB4).1.trans hL1.2.2⟩⟩
      · exact ⟨a1, hOtherSome m a1 hEq h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 _ _ hD1 hD2 => by
      by_cases hEq : m = (metas[0]'hLenPos).key
      · subst hEq
        obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1
        rw [h2'] at h2; cases h2
        exact hD2 ((hMktFieldEq a1 a2 hB4).2.2.2.2.2.1.trans hD1)
      · rw [hOtherSome m a1 hEq h1] at h2; cases h2
        exact hD2 hD1⟩⟩

/-- **Op 18 (`handleTombstoneMarket`) Chain Step Summary**:
    Transitions a fully-zeroed `STATUS_RESOLVED` market to `STATUS_TOMBSTONED` by writing ONLY
    the single byte `MktOff.status` (`+4`). Preserves all 4-bucket balances, `MktBirthFrozenOff`,
    insurance NAV, S1(a), ADL pro-rata, and every other account bit-identically. -/
def op18_tombstoneMarket_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTombstoneMarket ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  (op18_bundle df c metas signers ix hCpi hB hOk).val

/-- **Op 18 (`handleTombstoneMarket`) Market Lifecycle Companion**:
    No `none → live Market`, every live market stays live (only `status` byte `+4` changes),
    and `deficitMode` is untouched. -/
theorem op18_mktLifecycle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTombstoneMarket ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2) ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ (op18_tombstoneMarket_summary df c metas signers ix hCpi hB hOk).settleRecords,
        r.mktKey = m ∧ 0 < r.shortfall) :=
  let h := (op18_bundle df c metas signers ix hCpi hB hOk).property
  ⟨h.1, h.2.1, fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => False.elim (h.2.2 m a1 a2 h1 h2 hL1 hL2 hD1 hD2)⟩

/-! ===========================================================================
    SECTION 4: OP 19 (`CloseAccount`) — `op19_closeAccount_summary`
    =========================================================================== -/

private theorem op19_exec_spec
    {sPre sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sPre ACC_MEM_LO specs ixLen)
    (hOk : Program.handleCloseAccount ACC_MEM_LO sPre = .ok () sPost) :
    ∃ (h3 : 3 ≤ specs.length) (destIdx : Nat) (hDestLt : destIdx < specs.length),
      (destIdx = 2 ∨ destIdx = 1) ∧
      (specs[0]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isDup = false ∧
      (specs[destIdx]'hDestLt).isDup = false ∧
      let acc := accPtr ACC_MEM_LO specs 0
      let auth := accPtr ACC_MEM_LO specs 1
      let dest := accPtr ACC_MEM_LO specs destIdx
      let pid := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
      let data := AccountView.dataPtr acc
      let dlen := sPre.readU64 (acc + ABI.accDataLenOffset)
      let magic := sPre.readU32 (data + 0)
      sPre.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      sPre.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
      sPre.readU8 (dest + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner sPre acc = readPubkey sPre pid ∧
      ((magic = MAGIC_PORTFOLIO ∧ dlen = PflOff.size ∧
        readPubkey sPre (AccountView.keyPtr auth) = readPubkey sPre (data + PflOff.owner) ∧
        sPre.readU64 (data + PflOff.capital) = 0 ∧
        sPre.readU64 (data + PflOff.totalLockedMm) = 0 ∧
        sPre.readU8 (data + PflOff.legCount) = 0) ∨
       (magic = MAGIC_INSURANCE ∧ dlen = InsOff.size ∧
        readPubkey sPre (AccountView.keyPtr auth) = readPubkey sPre (data + InsOff.owner) ∧
        sPre.readU64 (data + InsOff.shares) = 0) ∨
       (magic = MAGIC_MARKET ∧ dlen = MktOff.size ∧
        sPre.readU8 (data + MktOff.status) = STATUS_TOMBSTONED)) ∧
      ((data.toNat + dlen.toNat ≤ 2 ^ 64) → (acc.toNat + 88 < 2 ^ 64) → (dest.toNat + 88 < 2 ^ 64) →
        (acc.toNat + 88 + dlen.toNat ≤ dest.toNat ∨ dest.toNat + 80 ≤ acc.toNat + 88) →
        sPost.readU32 (data + 0) = MAGIC_CLOSED ∧
        ∀ x : UInt64,
          ¬ inSpan data dlen x →
          ¬ inSpan (acc + ABI.accLamportsOffset) 8 x →
          ¬ inSpan (dest + ABI.accLamportsOffset) 8 x →
          sPost.mem x = sPre.mem x) := by
  unfold Program.handleCloseAccount at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨acc, auth, destRaw, ixSlice, progId⟩, s1, hParse, k1⟩
  obtain ⟨hs1, h3, rfl, rfl, rfl, _, rfl⟩ := hv.parse3_ok hParse; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, s2, hND0, k2⟩
  rcases (prog_requireNonDup_ok_iff _ _ _).mp hND0 with ⟨hM0, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s3, hND1, k3⟩
  rcases (prog_requireNonDup_ok_iff _ _ _).mp hND1 with ⟨hM1, hs3⟩; subst s3
  have hnd0 := nonDup_of_marker hv (by omega) hM0
  have hnd1 := nonDup_of_marker hv (by omega) hM1
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨dest, s4, hRes, k4⟩
  obtain ⟨hs4, destIdx, hDestLt, hDestCases, rfl, hndDest⟩ :=
    hv.resolveDup_slot_ok (k := 2) (prev := 1) (by omega) (by omega) hnd1 hRes
  subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, hSig, k5⟩
  rcases (prog_requireSigner_ok_iff _ _ _).mp hSig with ⟨hSigB, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, hWAcc, k6⟩
  rcases (prog_requireWritable_ok_iff _ _ _).mp hWAcc with ⟨hWAccB, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, hWDest, k7⟩
  rcases (prog_requireWritable_ok_iff _ _ _).mp hWDest with ⟨hWDestB, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, hNe, k8⟩
  rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe with ⟨hKeyNe, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, hOwnEq, k9⟩
  rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEq with ⟨hOwn, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨dlen, s10, hDlen, k10⟩
  unfold AccountView.dataLen at hDlen; rcases (rawLoadU64_ok_iff _ _ _ _).mp hDlen with ⟨rfl, hs10⟩; subst s10
  have k11 := bind_loadU32_ok k10
  have hBrSpec : ∃ closeWords : UInt64,
      closeWords.toNat * 8 = (sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat ∧
      ((sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_PORTFOLIO ∧
        sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = PflOff.size ∧
        readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) =
          readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.owner) ∧
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.capital) = 0 ∧
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.totalLockedMm) = 0 ∧
        sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.legCount) = 0) ∨
       (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_INSURANCE ∧
        sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = InsOff.size ∧
        readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) =
          readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + InsOff.owner) ∧
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + InsOff.shares) = 0) ∨
       (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_MARKET ∧
        sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = MktOff.size ∧
        sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.status) = STATUS_TOMBSTONED)) ∧
      (do
        Program.zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) 0 closeWords
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) 0 MAGIC_CLOSED
        let accLam ← AccountView.lamports (accPtr ACC_MEM_LO specs 0)
        let destLam ← AccountView.lamports (accPtr ACC_MEM_LO specs destIdx)
        AccountView.setLamports (accPtr ACC_MEM_LO specs destIdx) (← checkedAdd64 destLam accLam)
        AccountView.setLamports (accPtr ACC_MEM_LO specs 0) 0) sPre = .ok () sPost := by
    by_cases hP : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_PORTFOLIO
    · have hPt : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr hP
      simp only [hPt, ↓reduceIte] at k11
      have ⟨hSzP, k12⟩ := bind_require_ok k11; have hSzEq := beq_iff_eq.mp hSzP
      rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s', hO, k13⟩
      rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hO with ⟨hOE, hs'⟩; subst s'
      have k14 := bind_loadU64_ok k13; have k15 := bind_loadU64_ok k14
      have k16 := bind_loadU8_ok k15; have k17 := bind_loadU64_ok k16; have k18 := bind_loadU64_ok k17
      have ⟨hZs, k19⟩ := bind_require_ok k18
      rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨cw, s', hCw, kTail⟩
      rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hZs
      exact ⟨PflOff.size >>> 3, by rw [hSzEq]; decide,
        Or.inl ⟨hP, hSzEq, hOE, hZs.1.1.1.1, hZs.1.1.1.2, hZs.1.1.2⟩, kTail⟩
    · have hPf : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_PORTFOLIO) = false := beq_eq_false_iff_ne.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte] at k11
      by_cases hI : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_INSURANCE
      · have hIt : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_INSURANCE) = true := beq_iff_eq.mpr hI
        simp only [hIt, ↓reduceIte] at k11
        have ⟨hSzI, k12⟩ := bind_require_ok k11; have hSzEq := beq_iff_eq.mp hSzI
        rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s', hO, k13⟩
        rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hO with ⟨hOE, hs'⟩; subst s'
        have k14 := bind_loadU64_ok k13
        have ⟨hZs, k15⟩ := bind_require_ok k14
        rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨cw, s', hCw, kTail⟩
        rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
        exact ⟨InsOff.size >>> 3, by rw [hSzEq]; decide,
          Or.inr (Or.inl ⟨hI, hSzEq, hOE, beq_iff_eq.mp hZs⟩), kTail⟩
      · have hIf : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_INSURANCE) = false := beq_eq_false_iff_ne.mpr hI
        simp only [hIf, Bool.false_eq_true, ↓reduceIte] at k11
        by_cases hM : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_MARKET
        · have hMt : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_MARKET) = true := beq_iff_eq.mpr hM
          simp only [hMt, ↓reduceIte] at k11
          have ⟨hSzM, k12⟩ := bind_require_ok k11; have hSzEq := beq_iff_eq.mp hSzM
          have k13 := bind_loadU8_ok k12
          have ⟨hSt, k14⟩ := bind_require_ok k13
          rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨cw, s', hCw, kTail⟩
          rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
          exact ⟨MktOff.size >>> 3, by rw [hSzEq]; decide,
            Or.inr (Or.inr ⟨hM, hSzEq, beq_iff_eq.mp hSt⟩), kTail⟩
        · have hMf : (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) == MAGIC_MARKET) = false := beq_eq_false_iff_ne.mpr hM
          simp only [hMf, Bool.false_eq_true, ↓reduceIte] at k11; cases k11
  rcases hBrSpec with ⟨closeWords, hWordsEq, hKind, kTail⟩
  rcases (bind_ok_iff _ _ _ _ _).mp kTail with ⟨_, sZ, hZero, kT1⟩
  rcases (bind_ok_iff _ _ _ _ _).mp kT1 with ⟨_, sM, hMagW, kT2⟩
  rw [storeU32_ok_iff] at hMagW; subst sM
  rcases (bind_ok_iff _ _ _ _ _).mp kT2 with ⟨accLam, sL1, hL1, kT3⟩
  unfold AccountView.lamports at hL1; rcases (rawLoadU64_ok_iff _ _ _ _).mp hL1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp kT3 with ⟨destLam, sL2, hL2, kT4⟩
  unfold AccountView.lamports at hL2; rcases (rawLoadU64_ok_iff _ _ _ _).mp hL2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp kT4 with ⟨newDestLam, sL3, hAdd, kT5⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hAdd with ⟨_, rfl, _, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp kT5 with ⟨_, sL4, hSL4, kT6⟩
  unfold AccountView.setLamports at hSL4; rw [rawStoreU64_ok_iff] at hSL4; subst sL4
  unfold AccountView.setLamports at kT6; rw [rawStoreU64_ok_iff] at kT6; subst sPost
  refine ⟨h3, destIdx, hDestLt, hDestCases, hnd0, hnd1, hndDest, hSigB, hWAccB, hWDestB, hOwn, hKind, ?_⟩
  intro hDataNW hAccNW hDestNW hSlotSep
  have hDlenGe4 : 4 ≤ (sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat := by
    rcases hKind with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> (rw [h]; decide)
  have hAccLamNW : (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]
    have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
  have hDestLamNW : (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]
    have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
  have hData0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0).toNat + 4 ≤ 2 ^ 64 := by
    rw [u64_add_0]; omega
  have hZeroFoot := zeroWordsLoop_writesWithin (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) 0 closeWords
    (by rw [u64_add_0]; omega) (by change 0 + closeWords.toNat * 8 < 2 ^ 64; have := (sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset)).toNat_lt; omega) sPre () sZ hZero
  have hSlotDisjDest : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) 4 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset) 8 x := by
    intro x hx hin
    have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
      rw [u64_add_0]; exact dataPtr_toNat_of_lt (by omega)
    have hDL : (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs destIdx).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold inSpan at hx hin; rw [hD0] at hx; rw [hDL] at hin
    have h4 : (4 : UInt64).toNat = 4 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hSlotSep with hL | hR <;> omega
  have hAccLamDisj : ∀ x, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) 4 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 8 x := by
    intro x hx hin
    have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
      rw [u64_add_0]; exact dataPtr_toNat_of_lt (by omega)
    have hAL : (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold inSpan at hx hin; rw [hD0] at hx; rw [hAL] at hin
    have h4 : (4 : UInt64).toNat = 4 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; omega
  have hPostMagic : (((sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).writeU64
      (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset)
      ((sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).readU64
          (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset) +
       (sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).readU64
          (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset))).writeU64
      (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_CLOSED := by
    have hEq32 : (((sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).writeU64
        (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset)
        ((sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).readU64
            (accPtr ACC_MEM_LO specs destIdx + ABI.accLamportsOffset) +
         (sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).readU64
            (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset))).writeU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) 0).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) =
      (sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) MAGIC_CLOSED).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) := by
      apply readU32_eq_of_mem_eq; intro o ho
      have hIn4 : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) 4
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0 + UInt64.ofNat o) := by
        unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]
        have : (4 : UInt64).toNat = 4 := rfl; omega
      rw [mem_writeU64_outside_span _ _ _ _ hAccLamNW (hAccLamDisj _ hIn4),
          mem_writeU64_outside_span _ _ _ _ hDestLamNW (hSlotDisjDest _ hIn4)]
    rw [hEq32]; exact readU32_writeU32_same sZ _ MAGIC_CLOSED
  refine ⟨hPostMagic, fun x hxData hxAccLam hxDestLam => ?_⟩
  have hx04 : ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) 4 x := fun hin =>
    hxData (by unfold inSpan at hin ⊢; rw [u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega)
  have hxZW : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) (closeWords.toNat * 8) x := fun hin =>
    hxData (by unfold inSpanNat at hin; unfold inSpan; rw [u64_add_0] at hin; omega)
  rw [mem_writeU64_outside_span _ _ x _ hAccLamNW hxAccLam,
      mem_writeU64_outside_span _ _ x _ hDestLamNW hxDestLam,
      mem_writeU32_outside _ _ x _ hData0NW hx04]
  exact hZeroFoot x hxZW

private noncomputable def op19_bundle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCloseAccount ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    { _s : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) } := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hExec := op19_exec_spec hv hOk
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hM3 : 3 ≤ metas.length := by obtain ⟨h3, _⟩ := hExec; omega
  have hDestEx : ∃ (destIdx : Nat) (hDestLt : destIdx < metas.length),
      (destIdx = 2 ∨ destIdx = 1) ∧
      ((txAccSpecs c metas signers)[destIdx]'(by rw [hSL]; exact hDestLt)).isDup = false ∧
      let acc := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
      let auth := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
      let dest := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx
      let pid := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size
      let data := AccountView.dataPtr acc
      let dlen := (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (acc + ABI.accDataLenOffset)
      let magic := (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (data + 0)
      ((txAccSpecs c metas signers)[0]'(by rw [hSL]; omega)).isDup = false ∧
      ((txAccSpecs c metas signers)[1]'(by rw [hSL]; omega)).isDup = false ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (dest + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi) acc =
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) pid ∧
      ((magic = MAGIC_PORTFOLIO ∧ dlen = PflOff.size ∧
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr auth) =
          readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (data + PflOff.owner) ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + PflOff.capital) = 0 ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + PflOff.totalLockedMm) = 0 ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (data + PflOff.legCount) = 0) ∨
       (magic = MAGIC_INSURANCE ∧ dlen = InsOff.size ∧
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr auth) =
          readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (data + InsOff.owner) ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + InsOff.shares) = 0) ∨
       (magic = MAGIC_MARKET ∧ dlen = MktOff.size ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (data + MktOff.status) = STATUS_TOMBSTONED)) ∧
      ((data.toNat + dlen.toNat ≤ 2 ^ 64) → (acc.toNat + 88 < 2 ^ 64) → (dest.toNat + 88 < 2 ^ 64) →
        (acc.toNat + 88 + dlen.toNat ≤ dest.toNat ∨ dest.toNat + 80 ≤ acc.toNat + 88) →
        sPost.readU32 (data + 0) = MAGIC_CLOSED ∧
        ∀ x : UInt64,
          ¬ inSpan data dlen x →
          ¬ inSpan (acc + ABI.accLamportsOffset) 8 x →
          ¬ inSpan (dest + ABI.accLamportsOffset) 8 x →
          sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
    obtain ⟨_, dIdx, hDLt, hDC, hnd0, hnd1, hndD, h1, h2, h3, h4, h5, h6⟩ := hExec
    exact ⟨dIdx, by omega, hDC, hndD, hnd0, hnd1, h1, h2, h3, h4, h5, fun a b c' d' =>
      let ⟨hm, ho⟩ := h6 a b c' d'
      ⟨hm, fun x x1 x2 x3 => (ho x x1 x2 x3).trans (by rw [serializeTxWithCpi_mem])⟩⟩
  suffices ∀ (destIdx : Nat) (hDestLt : destIdx < metas.length),
      ((destIdx = 2 ∨ destIdx = 1) ∧
      ((txAccSpecs c metas signers)[destIdx]'(by rw [hSL]; exact hDestLt)).isDup = false ∧
      let acc := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
      let auth := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
      let dest := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx
      let pid := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size
      let data := AccountView.dataPtr acc
      let dlen := (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (acc + ABI.accDataLenOffset)
      let magic := (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (data + 0)
      ((txAccSpecs c metas signers)[0]'(by rw [hSL]; omega)).isDup = false ∧
      ((txAccSpecs c metas signers)[1]'(by rw [hSL]; omega)).isDup = false ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (dest + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi) acc =
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) pid ∧
      ((magic = MAGIC_PORTFOLIO ∧ dlen = PflOff.size ∧
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr auth) =
          readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (data + PflOff.owner) ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + PflOff.capital) = 0 ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + PflOff.totalLockedMm) = 0 ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (data + PflOff.legCount) = 0) ∨
       (magic = MAGIC_INSURANCE ∧ dlen = InsOff.size ∧
        readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr auth) =
          readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (data + InsOff.owner) ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (data + InsOff.shares) = 0) ∨
       (magic = MAGIC_MARKET ∧ dlen = MktOff.size ∧
        (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8 (data + MktOff.status) = STATUS_TOMBSTONED)) ∧
      ((data.toNat + dlen.toNat ≤ 2 ^ 64) → (acc.toNat + 88 < 2 ^ 64) → (dest.toNat + 88 < 2 ^ 64) →
        (acc.toNat + 88 + dlen.toNat ≤ dest.toNat ∨ dest.toNat + 80 ≤ acc.toNat + 88) →
        sPost.readU32 (data + 0) = MAGIC_CLOSED ∧
        ∀ x : UInt64,
          ¬ inSpan data dlen x →
          ¬ inSpan (acc + ABI.accLamportsOffset) 8 x →
          ¬ inSpan (dest + ABI.accLamportsOffset) 8 x →
          sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)) →
      { _s : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
        (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
          ¬ isLiveMktAcct df.percProgId a2) ∧
        (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
          ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
            (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
        (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
          isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
          acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) } from
    this hDestEx.choose hDestEx.choose_spec.choose hDestEx.choose_spec.choose_spec
  intro destIdx hDestLt hD
  have hDestCases := hD.1; have hndD := hD.2.1; have hnd0 := hD.2.2.1; have hnd1 := hD.2.2.2.1
  have hSigB : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accIsSignerOffset) ≠ 0 := by
    have h := hD.2.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hWAccB : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hD.2.2.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hOwnRaw := hD.2.2.2.2.2.2.2.1; have hKind := hD.2.2.2.2.2.2.2.2.1; have hMemRaw := hD.2.2.2.2.2.2.2.2.2
  have hPid : readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hOwn0 : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := hOwnRaw.trans hPid
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hDestLt hndD
  have hAuthSig : (metas[1]'(by omega)).key ∈ signers := hI1.2.2.2.2.2.2.2.1.mp hSigB
  have hWrtAcc : metaIsWritable metas (metas[0]'(by omega)).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 hWAccB
  have hAccPre : ∃ a0, c.accts (metas[0]'(by omega)).key = some a0 ∧
      a0.owner = df.percProgId ∧ 4 ≤ a0.data.size ∧
      ((isLivePflAcct df.percProgId a0 ∧ acctPflOwner a0 = (metas[1]'(by omega)).key ∧
        acctPflCapital a0 = 0 ∧ acctPflTotalLockedMm a0 = 0 ∧ acctPflLegCount a0 = 0) ∨
       (isLiveInsAcct df.percProgId a0 ∧ acctInsOwner a0 = (metas[1]'(by omega)).key ∧
        acctInsShares a0 = 0) ∨
       (isLiveMktAcct df.percProgId a0 ∧ acctMktStatus a0 = STATUS_TOMBSTONED)) := by
    rcases hKind with ⟨hM, hL, hOwnP, hCap0, hLck0, hLeg0⟩ | ⟨hM, hL, hOwnI, hSh0⟩ | ⟨hM, hL, hStT⟩
    · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hL hM
      have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
      rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hOwnP
      rw [serializeTxWithCpi_readU64] at hCap0 hLck0; rw [serializeTxWithCpi_readU8] at hLeg0
      have hOw : acctPflOwner a0 = (metas[1]'(by omega)).key := by
        have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := PflOff.owner.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans (hOwnP.symm.trans hI1.2.2.2.1)
      have hCp : acctPflCapital a0 = 0 := by
        have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := PflOff.capital.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans hCap0
      have hLk : acctPflTotalLockedMm a0 = 0 := by
        have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := PflOff.totalLockedMm.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans hLck0
      have hLg : acctPflLegCount a0 = 0 := by
        have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := PflOff.legCount.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans hLeg0
      exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inl ⟨⟨hOwnE, hSzE, hMagE⟩, hOw, hCp, hLk, hLg⟩⟩
    · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hL hM
      have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
      rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hOwnI
      rw [serializeTxWithCpi_readU64] at hSh0
      have hOw : acctInsOwner a0 = (metas[1]'(by omega)).key := by
        have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := InsOff.owner.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans (hOwnI.symm.trans hI1.2.2.2.1)
      have hSh : acctInsShares a0 = 0 := by
        have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := InsOff.shares.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans hSh0
      exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inr (Or.inl ⟨⟨hOwnE, hSzE, hMagE⟩, hOw, hSh⟩)⟩
    · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hL hM
      have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
      rw [serializeTxWithCpi_readU8] at hStT
      have hSt : acctMktStatus a0 = STATUS_TOMBSTONED := by
        have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
          (off := MktOff.status.toNat) (by rw [hOr, hSzE]; decide)
        rw [hOr] at hR; exact hR.symm.trans hStT
      exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inr (Or.inr ⟨⟨hOwnE, hSzE, hMagE⟩, hSt⟩)⟩
  have hDlenNat : ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (metas[0]'(by omega)).key).data.size :=
    (dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hnd0 rfl).symm
  have hNW0 := hI0.2.1; have hNWD := hID.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
  have hDestNe0 : destIdx ≠ 0 := by rcases hDestCases with h | h <;> omega
  have hDisj0D := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 0) (j := destIdx)
    (by omega) hDestLt (Ne.symm hDestNe0) hnd0 hndD
  have hSep0D : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 +
      ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx).toNat + 80 ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := by
    rw [hDlenNat]; rcases hDisj0D with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have ⟨hPostMag, hMemOut⟩ := hMemRaw (by rw [hPD0, hDlenNat]; omega) (by omega) (by omega) hSep0D
  have hDataUnch : ∀ k a, k ≠ (metas[0]'(by omega)).key → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable := by
    intro k a hkNe hOld
    apply commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hOld
    intro j hj hkj hndj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hjNe0 : j ≠ 0 := fun hEq => hkNe (by rw [← hkj]; simp [hEq])
    have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hNWj : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOrJ]; exact hIj.2.1
    have hNotIn0 : ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
            ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)) x ∧
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset) 8 x := by
      intro x hx
      have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        rw [hOrJ]; exact inSlotHeaderOrData_sub_inSlotFull hNWj hx
      refine ⟨fun hin => ?_, fun hin => ?_⟩
      · have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
            (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x := by
          unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [hPD0, hDlenNat] at hin; omega
        exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
          (Ne.symm hjNe0) hnd0 hndj hInj hIn0
      · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
          (Ne.symm hjNe0) hnd0 hndj hInj (lamports_inSlotFull hNW0 hin)
    have hNotInDestLam : ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + ABI.accLamportsOffset) 8 x := by
      intro x hx hin
      by_cases hjd : j = destIdx
      · subst j
        have h40n : (40 : UInt64).toNat = 40 := rfl
        have h72n : (72 : UInt64).toNat = 72 := rfl
        have h80n : (80 : UInt64).toNat = 80 := rfl
        have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 40) (by omega)
        have h72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 72) (by omega)
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 80) (by omega)
        have hPDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (by omega)
        unfold inSpan at hin; change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + 72).toNat ≤ _ ∧ _ at hin
        rw [h72] at hin; have h8 : (8 : UInt64).toNat = 8 := rfl
        rcases hx with h1 | h2 | h3
        · unfold inSpanNat at h1; rw [h40] at h1; omega
        · unfold inSpanNat at h2; rw [h80] at h2; omega
        · unfold inSpanNat at h3; rw [hPDj] at h3; omega
      · have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          rw [hOrJ]; exact inSlotHeaderOrData_sub_inSlotFull hNWj hx
        exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLt hj (Ne.symm hjd)
          hndD hndj hInj (lamports_inSlotFull hNWD hin)
    refine ⟨fun x hx => hMemOut x (hNotIn0 x (Or.inl hx)).1 (hNotIn0 x (Or.inl hx)).2 (hNotInDestLam x (Or.inl hx)),
      fun x hx => hMemOut x (hNotIn0 x (Or.inr (Or.inl hx))).1 (hNotIn0 x (Or.inr (Or.inl hx))).2 (hNotInDestLam x (Or.inr (Or.inl hx))),
      fun x hx => hMemOut x (hNotIn0 x (Or.inr (Or.inr hx))).1 (hNotIn0 x (Or.inr (Or.inr hx))).2 (hNotInDestLam x (Or.inr (Or.inr hx)))⟩
  have hOtherAgree : ∀ k, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[destIdx]'hDestLt).key →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro k hk0 hkD j hj hkj hndj x hx
    have hj0 : j ≠ 0 := fun h => hk0 (by rw [← hkj]; simp [h])
    have hjD : j ≠ destIdx := fun h => hkD (by rw [← hkj]; simp [h])
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hkj]; exact inSpanNat_hdrData_sub_inSlotFull (by rw [← hkj]; exact hIj.2.1) hx
    apply hMemOut x
    · intro hin
      have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
          (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x := by
        unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [hPD0, hDlenNat] at hin; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
        (Ne.symm hj0) hnd0 hndj hInj hIn0
    · intro hin
      exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
        (Ne.symm hj0) hnd0 hndj hInj (lamports_inSlotFull hNW0 hin)
    · intro hin
      exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLt hj
        (Ne.symm hjD) hndD hndj hInj (lamports_inSlotFull hNWD hin)
  have hOtherNoneSz0 : ∀ k a', k ≠ (metas[0]'(by omega)).key → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hk0 hNone hPost
    apply commitTx_none_size_zero_of_len_agree c metas signers ix df.percProgId sPost k hB hNone _ hPost
    intro j hj hkj hndj x hx
    have hj0 : j ≠ 0 := fun h => hk0 (by rw [← hkj]; simp [h])
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
      inSlotHeaderOrData_sub_inSlotFull hIj.2.1 (Or.inr (Or.inl hx))
    apply hMemOut x
    · intro hin
      have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
          (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x := by
        unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [hPD0, hDlenNat] at hin; omega
      exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
        (Ne.symm hj0) hnd0 hndj hInj hIn0
    · intro hin
      exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
        (Ne.symm hj0) hnd0 hndj hInj (lamports_inSlotFull hNW0 hin)
    · intro hin
      by_cases hjd : j = destIdx
      · subst j
        have h72n : (72 : UInt64).toNat = 72 := rfl
        have h80n : (80 : UInt64).toNat = 80 := rfl
        have h72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 72) (by have := hIj.2.1; omega)
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 80) (by have := hIj.2.1; omega)
        unfold inSpan at hin; unfold inSpanNat at hx
        change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + 72).toNat ≤ _ ∧ _ at hin
        rw [h72] at hin; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega
      · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLt hj
          (Ne.symm hjd) hndD hndj hInj (lamports_inSlotFull hNWD hin)
  have hAccClosed : ∃ a0', (commitTx c metas signers sPost).accts (metas[0]'(by omega)).key = some a0' ∧
      isClosedAcct df.percProgId a0' := by
    obtain ⟨a0, hSome, hOwnE, hGe4, _⟩ := hAccPre
    have hNotD : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
      intro x hx
      have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
          (c.acctOrEmpty (metas[0]'(by omega)).key).data.size x :=
        inSlotHeaderOrData_sub_inSlotFull hNW0 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
      have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40)
        (by have : (40 : UInt64).toNat = 40 := rfl; omega)
      have h72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 72)
        (by have : (72 : UInt64).toNat = 72 := rfl; omega)
      have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80)
        (by have : (80 : UInt64).toNat = 80 := rfl; omega)
      have h40n : (40 : UInt64).toNat = 40 := rfl
      have h72n : (72 : UInt64).toNat = 72 := rfl
      have h80n : (80 : UInt64).toNat = 80 := rfl
      apply hMemOut x
      · intro hin; unfold inSpan at hin; rw [hPD0] at hin
        rcases hx with h1 | h2
        · unfold inSpanNat at h1; rw [h40] at h1; omega
        · unfold inSpanNat at h2; rw [h80] at h2; omega
      · intro hin; unfold inSpan at hin; change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 72).toNat ≤ _ ∧ _ at hin
        rw [h72] at hin; have : (8 : UInt64).toNat = 8 := rfl
        rcases hx with h1 | h2
        · unfold inSpanNat at h1; rw [h40] at h1; omega
        · unfold inSpanNat at h2; rw [h80] at h2; omega
      · intro hin
        exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLt (by omega)
          hDestNe0 hndD hnd0 hIn0 (lamports_inSlotFull hNWD hin)
    obtain ⟨a0', hCommit, hOwn', hSz', _, _, _, hU32', _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[0]'(by omega)).key a0 hB hSome
        0 (by omega) rfl hnd0 hWrtAcc
        (fun x hx => hNotD x (Or.inl hx)) (fun x hx => hNotD x (Or.inr hx))
    exact ⟨a0', hCommit, hOwn'.trans hOwnE, by rw [hSz']; exact hGe4,
      (hU32' 0 (by omega)).trans hPostMag⟩
  have hPostNotAcc : ∀ k a2, (commitTx c metas signers sPost).accts k = some a2 →
      acctMagic a2 ≠ MAGIC_CLOSED → k ≠ (metas[0]'(by omega)).key := by
    intro k a2 h2 hNeCl hEq; subst hEq
    obtain ⟨a0', h0', hCl⟩ := hAccClosed; rw [h0'] at h2; cases h2; exact hNeCl hCl.2.2
  have hAccNotDexOrCl : ∀ k a, c.accts k = some a →
      (acctMagic a = MAGIC_DEX ∨ acctMagic a = MAGIC_CLOSED ∨ a.owner ≠ df.percProgId) →
      k ≠ (metas[0]'(by omega)).key := by
    intro k a hk hBad hEq; subst hEq
    obtain ⟨a0, h0, hOwn0', _, hK0⟩ := hAccPre; rw [h0] at hk; cases hk
    rcases hBad with hD | hC | hO
    · rcases hK0 with ⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩
      · rw [hL.2.2] at hD; exact magic_pfl_ne_dex hD
      · rw [hL.2.2] at hD; exact magic_ins_ne_dex hD
      · rw [hL.2.2] at hD; exact magic_mkt_ne_dex hD
    · rcases hK0 with ⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩
      · rw [hL.2.2] at hC; exact magic_pfl_ne_closed hC
      · rw [hL.2.2] at hC; exact magic_ins_ne_closed hC
      · rw [hL.2.2] at hC; exact magic_mkt_ne_closed hC
    · exact hO hOwn0'
  have hPostDataEq : ∀ k a2, (commitTx c metas signers sPost).accts k = some a2 →
      acctMagic a2 ≠ MAGIC_CLOSED → 0 < a2.data.size →
      ∃ a1, c.accts k = some a1 ∧ a2.owner = a1.owner ∧ a2.data = a1.data := by
    intro k a2 h2 hNeCl hPos
    have hkNe := hPostNotAcc k a2 h2 hNeCl
    cases h1 : c.accts k with
    | none => have := hOtherNoneSz0 k a2 hkNe h1 h2; omega
    | some a1 =>
      obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch k a1 hkNe h1
      rw [h2'] at h2; cases h2; exact ⟨a1, rfl, hO, hD⟩
  refine ⟨
  { dexConservedPres := fun hCon => by
      rcases hCon with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩
      have hdNe := hAccNotDexOrCl _ d hd (Or.inl hlive.2.2)
      have hvNe := hAccNotDexOrCl _ v hv' (Or.inr (Or.inr (by rw [hinit.1]; exact Ne.symm df.percProgNeSpl)))
      obtain ⟨d', hd', hDO, hDD, _⟩ := hDataUnch _ d hdNe hd
      obtain ⟨v', hv'', hVO, hVD, _⟩ := hDataUnch _ v hvNe hv'
      refine ⟨hVt, d', v', hd', ?_, ?_, ?_, ?_, hv'', ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨hDO.trans hlive.1, by rw [hDD]; exact hlive.2.1, by unfold acctMagic; rw [hDD]; exact hlive.2.2⟩
      · unfold acctDexQuoteMint; rw [hDD]; exact hm
      · unfold acctDexVaultPda; rw [hDD]; exact hp
      · unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
        rw [hDD]; exact h4
      · exact ⟨hVO.trans hinit.1, by rw [hVD]; exact hinit.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hinit.2.2⟩
      · unfold ChainAcct.splMint; rw [hVD]; exact hvm
      · unfold ChainAcct.splOwner; rw [hVD]; exact hvo
      · unfold ChainAcct.splDelegateOpt; rw [hVD]; exact hdel
      · unfold acctDexVaultBalance ChainAcct.splAmount; rw [hDD, hVD]; exact hle
    receiptsBoundedPres := fun hAll mKey => by
      constructor
      · intro rKey rAcct2 hr2 hR2 hPos2
        obtain ⟨rAcct1, hr1, hRO, hRD⟩ := hPostDataEq rKey rAcct2 hr2
          (by rw [hR2.1.2.2]; exact magic_ins_ne_closed) (by rw [hR2.1.2.1]; decide)
        have hR1 : isLiveInsAcct df.percProgId rAcct1 ∧ acctInsMarket rAcct1 = mKey :=
          ⟨⟨hRO.symm.trans hR2.1.1, by rw [← hRD]; exact hR2.1.2.1, by unfold acctMagic; rw [← hRD]; exact hR2.1.2.2⟩,
           by unfold acctInsMarket; rw [← hRD]; exact hR2.2⟩
        obtain ⟨mAcct1, hm1, hLiveOrCl⟩ := (hAll mKey).1 rKey rAcct1 hr1 hR1 (by unfold acctInsShares; dsimp only at hPos2 ⊢; rw [← hRD]; exact hPos2)
        by_cases hEq : mKey = (metas[0]'(by omega)).key
        · subst hEq; obtain ⟨a0', h0', hCl'⟩ := hAccClosed; exact ⟨a0', h0', Or.inr hCl'⟩
        · obtain ⟨mAcct2, hm2, hMO, hMD, _⟩ := hDataUnch mKey mAcct1 hEq hm1
          exact ⟨mAcct2, hm2, hLiveOrCl.elim
            (fun hL => Or.inl ⟨hMO.trans hL.1, by rw [hMD]; exact hL.2.1, by unfold acctMagic; rw [hMD]; exact hL.2.2⟩)
            (fun hC => Or.inr ⟨hMO.trans hC.1, by rw [hMD]; exact hC.2.1, by unfold acctMagic; rw [hMD]; exact hC.2.2⟩)⟩
      · intro rKeys mAcct2 hNodup hm2 hLiveM2 hAllR
        obtain ⟨mAcct1, hm1, hMO, hMD⟩ := hPostDataEq mKey mAcct2 hm2
          (by rw [hLiveM2.2.2]; exact magic_mkt_ne_closed) (by rw [hLiveM2.2.1]; decide)
        have hLiveM1 : isLiveMktAcct df.percProgId mAcct1 :=
          ⟨hMO.symm.trans hLiveM2.1, by rw [← hMD]; exact hLiveM2.2.1, by unfold acctMagic; rw [← hMD]; exact hLiveM2.2.2⟩
        rw [SharePool.sum_map_eq_of_eq rKeys _ (fun k => (acctInsShares (c.acctOrEmpty k)).toNat) fun rKey hrMem => by
          obtain ⟨rAcct2, hr2, hR2⟩ := hAllR rKey hrMem
          obtain ⟨rAcct1, hr1, _, hRD⟩ := hPostDataEq rKey rAcct2 hr2
            (by rw [hR2.1.2.2]; exact magic_ins_ne_closed) (by rw [hR2.1.2.1]; decide)
          simp [Chain.acctOrEmpty, hr2, hr1, acctInsShares, hRD]]
        unfold acctMktTotalInsShares; dsimp only; rw [hMD]
        exact (hAll mKey).2 rKeys mAcct1 hNodup hm1 hLiveM1 fun rKey hrMem => by
          obtain ⟨rAcct2, hr2, hR2⟩ := hAllR rKey hrMem
          obtain ⟨rAcct1, hr1, hRO, hRD⟩ := hPostDataEq rKey rAcct2 hr2
            (by rw [hR2.1.2.2]; exact magic_ins_ne_closed) (by rw [hR2.1.2.1]; decide)
          exact ⟨rAcct1, hr1, ⟨hRO.symm.trans hR2.1.1, by rw [← hRD]; exact hR2.1.2.1,
            by unfold acctMagic; rw [← hRD]; exact hR2.1.2.2⟩, by unfold acctInsMarket; rw [← hRD]; exact hR2.2⟩
    dirtyKeys := fun k => k = (metas[0]'(by omega)).key ∨ k = (metas[destIdx]'hDestLt).key ∨
        (c.accts k = none ∧ metaIsWritable metas k = true)
    untouchedPres := fun k hk =>
      commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB
        (fun h => hk (Or.inr (Or.inr h)))
        (hOtherAgree k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h))))
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      have hNe := hAccNotDexOrCl _ a1 h1 (Or.inl hLive1.2.2)
      obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch _ a1 hNe h1
      rw [h2'] at h2; cases h2
      exact ⟨⟨hO.trans hLive1.1, by rw [hD]; exact hLive1.2.1, by unfold acctMagic; rw [hD]; exact hLive1.2.2⟩,
        fun i _ => by rw [hD]⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ hLive2 i _ => by
      have hNe := hPostNotAcc mKey a2 h2 (by rw [hLive2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', _, hD, _⟩ := hDataUnch mKey a1 hNe h1
      rw [h2'] at h2; cases h2; rw [hD]
    closedAbsorbing := fun k a1 h1 hCl => by
      have hNe := hAccNotDexOrCl k a1 h1 (Or.inr (Or.inl hCl.2.2))
      obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch k a1 hNe h1
      exact ⟨a2, h2, hO.trans hCl.1, by rw [hD]; exact hCl.2.1, by unfold acctMagic; rw [hD]; exact hCl.2.2⟩
    pflOwnerGated := fun pKey a1 h1 hLive hNoSig => by
      have hNe : pKey ≠ (metas[0]'(by omega)).key := fun hEq => by
        subst hEq; obtain ⟨a0, h0, _, _, hK0⟩ := hAccPre; rw [h0] at h1; cases h1
        rcases hK0 with ⟨_, hOwnP, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩
        · exact hNoSig (hOwnP.symm ▸ hAuthSig)
        · exact magic_pfl_ne_ins (hLive.2.2.symm.trans hL.2.2)
        · exact magic_mkt_ne_pfl (hL.2.2.symm.trans hLive.2.2)
      obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch pKey a1 hNe h1
      exact ⟨a2, h2, ⟨hO.trans hLive.1, by rw [hD]; exact hLive.2.1, by unfold acctMagic; rw [hD]; exact hLive.2.2⟩,
        by unfold acctPflOwner; rw [hD], by unfold acctPflDex; rw [hD], by unfold acctPflMatcherCtx; rw [hD]⟩
    insOwnerGated := fun rKey a1 h1 hLive hNoSig => by
      have hNe : rKey ≠ (metas[0]'(by omega)).key := fun hEq => by
        subst hEq; obtain ⟨a0, h0, _, _, hK0⟩ := hAccPre; rw [h0] at h1; cases h1
        rcases hK0 with ⟨hL, _⟩ | ⟨_, hOwnI, _⟩ | ⟨hL, _⟩
        · exact magic_pfl_ne_ins (hL.2.2.symm.trans hLive.2.2)
        · exact hNoSig (hOwnI.symm ▸ hAuthSig)
        · exact magic_mkt_ne_ins (hL.2.2.symm.trans hLive.2.2)
      obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch rKey a1 hNe h1
      exact ⟨a2, h2, ⟨hO.trans hLive.1, by rw [hD]; exact hLive.2.1, by unfold acctMagic; rw [hD]; exact hLive.2.2⟩,
        by unfold acctInsOwner; rw [hD], by unfold acctInsMarket; rw [hD], by unfold acctInsShares; rw [hD]⟩
    insNavMonotone := fun mKey a1 a2 _ h1 h2 _ hLive2 _ _ => by
      have hNe := hPostNotAcc mKey a2 h2 (by rw [hLive2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', _, hD, _⟩ := hDataUnch mKey a1 hNe h1
      rw [h2'] at h2; cases h2
      unfold acctMktInsurance acctMktTotalInsShares; rw [hD]; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      have hNe := hPostNotAcc mKey a2 h2 (by rw [hLive2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch mKey a1 hNe h1
      rw [h2'] at h2; cases h2
      have hLive1 : isLiveMktAcct df.percProgId a1 :=
        ⟨hO.symm.trans hLive2.1, by rw [← hD]; exact hLive2.2.1, by unfold acctMagic; rw [← hD]; exact hLive2.2.2⟩
      unfold acctMktDeficitMode acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort
        acctMktAdlLong acctMktAdlShort
      rw [hD]; exact hNb hLive1
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      have hNe := hPostNotAcc mKey a2 h2 (by rw [hLive2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch mKey a1 hNe h1
      rw [h2'] at h2; cases h2
      have hLive1 : isLiveMktAcct df.percProgId a1 :=
        ⟨hO.symm.trans hLive2.1, by rw [← hD]; exact hLive2.2.1, by unfold acctMagic; rw [← hD]; exact hLive2.2.2⟩
      unfold acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
      rw [hD]; exact hAdl hLive1
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ _ _ => by
      have hNe := hPostNotAcc mKey a2 h2 (by rw [hLive2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', _, hD, _⟩ := hDataUnch mKey a1 hNe h1
      rw [h2'] at h2; cases h2
      refine ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, ?_⟩
      unfold MktValueEvent.valid MktValueEvent.zero acctMktTotalPosPnl acctMktRealizedPool; dsimp only
      rw [hD]; exact ⟨(fun h => by cases h), by omega⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
      by_cases hEq : pKey = (metas[0]'(by omega)).key
      · subst hEq
        obtain ⟨a0, h0, _, _, hK0⟩ := hAccPre; rw [h0] at h1; cases h1
        rcases hK0 with ⟨_, hOwnP, hCap0, hLck0, hLeg0⟩ | ⟨hL, _⟩ | ⟨hL, _⟩
        · obtain ⟨a2, h2, hCl⟩ := hAccClosed
          have huSig : u ∈ signers := by rw [← hOwn, hOwnP]; exact hAuthSig
          exact ⟨.closedFlat, ⟨huSig, a1, a2, h0, h2, hLive, hCap0, hLck0, hLeg0, hCl⟩⟩
        · exact absurd (hLive.2.2.symm.trans hL.2.2) magic_pfl_ne_ins
        · exact absurd (hL.2.2.symm.trans hLive.2.2) magic_mkt_ne_pfl
      · obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch pKey a1 hEq h1
        exact ⟨.noop, ⟨a1, a2, h1, h2, hLive,
          ⟨hO.trans hLive.1, by rw [hD]; exact hLive.2.1, by unfold acctMagic; rw [hD]; exact hLive.2.2⟩,
          by unfold acctPflDex; rw [hD]; exact hDex,
          by unfold acctPflOwner; rw [hD]; exact hOwn,
          by unfold acctPflCapital; rw [hD],
          by unfold acctPflTotalLockedMm; rw [hD],
          fun _ _ _ _ => by rw [hD]⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      have hNe := hPostNotAcc m a2 h2 (by rw [hL2.2.2]; exact magic_mkt_ne_closed)
      have hSz := hOtherNoneSz0 m a2 hNe h1 h2; have := hL2.2.1; rw [hSz] at this; cases this),
     fun m a1 h1 hL1 => by
      by_cases hEq : m = (metas[0]'(by omega)).key
      · subst hEq
        obtain ⟨a0', h0', hCl'⟩ := hAccClosed
        exact ⟨a0', h0', Or.inr hCl'⟩
      · obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch m a1 hEq h1
        exact ⟨a2, h2, Or.inl ⟨hO.trans hL1.1, by rw [hD]; exact hL1.2.1, by unfold acctMagic; rw [hD]; exact hL1.2.2⟩⟩,
     fun m a1 a2 h1 h2 _ hL2 hD1 hD2 => by
      have hNe := hPostNotAcc m a2 h2 (by rw [hL2.2.2]; exact magic_mkt_ne_closed)
      obtain ⟨a2', h2', _, hD, _⟩ := hDataUnch m a1 hNe h1
      rw [h2'] at h2; cases h2
      have hEqDef : acctMktDeficitMode a2 = acctMktDeficitMode a1 := by unfold acctMktDeficitMode; rw [hD]
      exact hD2 (hEqDef.trans hD1)⟩⟩

/-- **Op 19 (`handleCloseAccount`) Chain Step Summary**:
    Unified rent-reclaim for flat empty `Portfolio` (signed by owner, emits `.closedFlat`),
    zero-share `InsReceipt` (signed by owner), or `STATUS_TOMBSTONED` `Market`. Stamps
    permanent `MAGIC_CLOSED` ("DEAD") and preserves `ChainAllReceiptsBounded`, `ChainDexConserved`,
    birth-frozen bytes of all live accounts, and owner-gating! -/
noncomputable def op19_closeAccount_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCloseAccount ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  (op19_bundle df c metas signers ix hCpi hB hOk).val

/-- **Op 19 (`handleCloseAccount`) Market Lifecycle Companion**:
    No `none → live Market`, closing a tombstoned market transitions it to `MAGIC_CLOSED`,
    and every other live market retains bit-identical data (including `deficitMode`). -/
theorem op19_mktLifecycle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleCloseAccount ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2) ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ (op19_closeAccount_summary df c metas signers ix hCpi hB hOk).settleRecords,
        r.mktKey = m ∧ 0 < r.shortfall) :=
  let h := (op19_bundle df c metas signers ix hCpi hB hOk).property
  ⟨h.1, h.2.1, fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => False.elim (h.2.2 m a1 a2 h1 h2 hL1 hL2 hD1 hD2)⟩

/-! ===========================================================================
    SECTION 5: OP 22 (`SetPortfolioMatcher`) — `op22_setPortfolioMatcher_summary`
    =========================================================================== -/

private theorem op22_exec_spec
    {sPre sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sPre ACC_MEM_LO specs ixLen)
    (hOk : Program.handleSetPortfolioMatcher ACC_MEM_LO sPre = .ok () sPost) :
    ∃ h2 : 2 ≤ specs.length,
      (specs[0]'(by omega)).isDup = false ∧
      (specs[1]'(by omega)).isDup = false ∧
      let pfl := accPtr ACC_MEM_LO specs 0
      let owner := accPtr ACC_MEM_LO specs 1
      let pid := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
      let fData := AccountView.dataPtr pfl
      sPre.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      sPre.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner sPre pfl = readPubkey sPre pid ∧
      sPre.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      sPre.readU32 (fData + 0) = MAGIC_PORTFOLIO ∧
      readPubkey sPre (AccountView.keyPtr owner) = readPubkey sPre (fData + PflOff.owner) ∧
      ((fData.toNat + PflOff.size.toNat ≤ 2 ^ 64) →
        memEqOutside sPost.mem sPre.mem (inSpan (fData + PflOff.matcherCtx) 32)) := by
  unfold Program.handleSetPortfolioMatcher at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨n, pfl, ixSlice, progId⟩, s1, hParse, k1⟩
  rw [hv.parseIxOnly_valid] at hParse; cases hParse
  have ⟨hGe2, k2⟩ := bind_require_ok k1
  have hLen2 : 2 ≤ specs.length := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe2)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64] at h; exact h
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨owner, s2, hNxt1, k3⟩
  rw [hv.nextCursor_at (k := 0) (by omega)] at hNxt1; cases hNxt1
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s3, hND0, k4⟩
  rcases (prog_requireNonDup_ok_iff _ _ _).mp hND0 with ⟨hM0, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s4, hND1, k5⟩
  rcases (prog_requireNonDup_ok_iff _ _ _).mp hND1 with ⟨hM1, hs4⟩; subst s4
  have hnd0 := nonDup_of_marker hv (by omega) hM0
  have hnd1 := nonDup_of_marker hv (by omega) hM1
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s5, hSig, k6⟩
  rcases (prog_requireSigner_ok_iff _ _ _).mp hSig with ⟨hSigB, hs5⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s6, hW, k7⟩
  rcases (prog_requireWritable_ok_iff _ _ _).mp hW with ⟨hWB, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s7, hCM, k8⟩
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCM with ⟨hOwn, hDlen, hMag, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s8, hOwnEq, k9⟩
  rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEq with ⟨hOwnKey, hs8⟩; subst s8
  refine ⟨hLen2, hnd0, hnd1, hSigB, hWB, hOwn, hDlen, hMag, hOwnKey, fun hNW => ?_⟩
  have hMC : PflOff.matcherCtx.toNat = 112 := rfl
  have hPSz : PflOff.size.toNat = 976 := rfl
  have hMCNW : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.matcherCtx).toNat + 32 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  by_cases hGe3 : UInt64.ofNat specs.length ≥ 3
  · simp only [hGe3, ↓reduceIte] at k9
    rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨mc, s9, hNxt2, k10⟩
    have hs9 := PureM.nextCursor _ _ _ _ hNxt2; subst s9
    rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s10, hND2, k11⟩
    have hs10 := pureM_prog_requireNonDup _ _ _ _ hND2; subst s10
    exact WritesWithin.pubkeyCopy _ _ hMCNW sPre () sPost k11
  · simp only [hGe3, ↓reduceIte] at k9
    rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s9, h9, k10⟩; rw [storeU64_ok_iff] at h9; subst s9
    rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s10, h10, k11⟩; rw [storeU64_ok_iff] at h10; subst s10
    rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s11, h11, k12⟩; rw [storeU64_ok_iff] at h11; subst s11
    rw [storeU64_ok_iff] at k12; subst sPost
    have hAdd : ∀ o : UInt64, o.toNat ≤ 24 →
        AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + (PflOff.matcherCtx + o) =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + PflOff.matcherCtx) + o := fun o ho => by
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega),
          u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
      omega
    intro x hx
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hOut : ∀ o : UInt64, o.toNat + 8 ≤ 32 →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + (PflOff.matcherCtx + o)) 8 x := fun o ho hin => by
      rw [hAdd o (by omega)] at hin; unfold inSpan at hin hx
      rw [u64_add_toNat_noWrap (by omega)] at hin; exact hx ⟨by omega, by omega⟩
    have hNWo : ∀ o : UInt64, o.toNat + 8 ≤ 32 →
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + (PflOff.matcherCtx + o)).toNat + 8 ≤ 2 ^ 64 := fun o ho => by
      rw [hAdd o (by omega), u64_add_toNat_noWrap (by omega)]; omega
    rw [mem_writeU64_outside_span _ _ x _ (hNWo 24 (by decide)) (hOut 24 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNWo 16 (by decide)) (hOut 16 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNWo 8 (by decide)) (hOut 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNWo 0 (by decide)) (hOut 0 (by decide))]

private def op22_bundle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    { _s : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) } := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hExec := op22_exec_spec hv hOk
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hM2 : 2 ≤ metas.length := by obtain ⟨h2, _⟩ := hExec; omega
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [hSL]; omega)).isDup = false := hExec.2.1
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.1
  have hSigB : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accIsSignerOffset) ≠ 0 := by
    have h := hExec.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hWB : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hExec.2.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hOwnRaw := hExec.2.2.2.2.2.1; have hDlen := hExec.2.2.2.2.2.2.1
  have hMag := hExec.2.2.2.2.2.2.2.1; have hOwnKey := hExec.2.2.2.2.2.2.2.2.1
  have hFootRaw := hExec.2.2.2.2.2.2.2.2.2
  have hPid : readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hOwn0 : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := hOwnRaw.trans hPid
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
  have hSigOwn : (metas[1]'(by omega)).key ∈ signers := hI1.2.2.2.2.2.2.2.1.mp hSigB
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 hWB
  have hLive0 := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hDlen hMag
  have hPflSz : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PflOff.size.toNat :=
    dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hnd0 hDlen
  have hNW0 := hI0.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
  have hFoot : memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem
      (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx) 32) := by
    have hf := hFootRaw (by rw [hPD0, ← hPflSz]; omega)
    intro x hx; exact (hf x hx).trans (by rw [serializeTxWithCpi_mem])
  have hPflOwn0 : ∀ pAcct, c.accts (metas[0]'(by omega)).key = some pAcct →
      acctPflOwner pAcct = (metas[1]'(by omega)).key := by
    intro pAcct hp
    have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = pAcct := by unfold Chain.acctOrEmpty; rw [hp]
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
      (off := PflOff.owner.toNat) (by rw [hPflSz]; decide)
    rw [hOr] at hR
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hOwnKey
    exact hR.symm.trans (hOwnKey.symm.trans hI1.2.2.2.1)
  have hOtherAgree : ∀ k, k ≠ (metas[0]'(by omega)).key →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro k hkNe j hj hkj hndj x hx
    apply hFoot x; intro hin
    have hjNe0 : j ≠ 0 := fun hEq0 => hkNe (by rw [← hkj]; simp [hEq0])
    have hIn0 := dataField_inSlotFull hNW0 (by rw [hPflSz]; decide) hin
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hkj]; exact inSpanNat_hdrData_sub_inSlotFull (by rw [← hkj]; exact hIj.2.1) hx
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj
      (Ne.symm hjNe0) hnd0 hndj hInj hIn0
  have hOtherSome : ∀ k a, k ≠ (metas[0]'(by omega)).key → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := fun k a hne hOld =>
    commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB
      (fun h => by rw [hOld] at h; cases h.1) (hOtherAgree k hne) |>.trans hOld
  have hOtherNoneSz0 : ∀ k a', k ≠ (metas[0]'(by omega)).key → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := fun k a' hne hNone hPost =>
    commitTx_none_size_zero_of_len_agree c metas signers ix df.percProgId sPost k hB hNone
      (fun j hj hkj hndj x hx => by
        have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
        exact hOtherAgree k hne j hj hkj hndj x (inSpanNat_len_sub_hdrData (by rw [← hkj]; exact hIj.2.1) hx)) hPost
  have hPflPost : ∀ pAcct, c.accts (metas[0]'(by omega)).key = some pAcct →
      ∃ pAcct', (commitTx c metas signers sPost).accts (metas[0]'(by omega)).key = some pAcct' ∧
        pAcct'.owner = pAcct.owner ∧ pAcct'.data.size = pAcct.data.size ∧
        pAcct'.executable = pAcct.executable ∧
        (∀ i : Nat, (i < 112 ∨ 144 ≤ i) → byteArrayRead pAcct'.data i = byteArrayRead pAcct.data i) := by
    intro pAcct hOld
    have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = pAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hSzP : pAcct.data.size = 976 := by rw [← hOr]; exact hPflSz
    have hMC : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + 112 := by
      rw [u64_add_toNat_noWrap (by have : PflOff.matcherCtx.toNat = 112 := rfl; rw [hPD0, ← hOr] at *; omega), hPD0]; rfl
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40)
      (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80)
      (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h80n : (80 : UInt64).toNat = 80 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    obtain ⟨pAcct', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[0]'(by omega)).key pAcct hB hOld
        0 (by omega) rfl hnd0 hWrt0
        (fun x hx => hFoot x fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h40] at hx; rw [hMC] at hin; omega)
        (fun x hx => hFoot x fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h80] at hx; rw [hMC] at hin; omega)
    refine ⟨pAcct', hCommit, hOwn', hSz', hExec', fun i hiOut => ?_⟩
    by_cases hi : i < pAcct.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPD0]; rw [hOr] at hNW0; omega), hPD0]
      rw [hFoot _ (fun hin => by unfold inSpan at hin; rw [hAi, hMC] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega)]
      have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
    · unfold byteArrayRead
      have hi' : ¬ (i < pAcct'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  have hNeOfMagic : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_PORTFOLIO → k ≠ (metas[0]'(by omega)).key := by
    intro k a hk hmag hEq; subst hEq
    obtain ⟨p0, hp0, _, _, hMag0⟩ := hLive0; rw [hp0] at hk; cases hk; exact hmag hMag0
  have hNeOfOwner : ∀ k a, c.accts k = some a → a.owner ≠ df.percProgId → k ≠ (metas[0]'(by omega)).key := by
    intro k a hk hown hEq; subst hEq
    obtain ⟨p0, hp0, hOwn0', _, _⟩ := hLive0; rw [hp0] at hk; cases hk; exact hown hOwn0'
  have hNonPflPostEq : ∀ k a2, (commitTx c metas signers sPost).accts k = some a2 →
      (isLiveMktAcct df.percProgId a2 ∨ isLiveInsAcct df.percProgId a2) → c.accts k = some a2 := by
    intro k a2 h2 hKind
    by_cases hEq : k = (metas[0]'(by omega)).key
    · subst hEq
      obtain ⟨p1, hp1, _, _, hMag1⟩ := hLive0
      obtain ⟨p1', hp1', _, _, _, hB'⟩ := hPflPost p1 hp1
      rw [hp1'] at h2; cases h2
      have hMag' : acctMagic a2 = MAGIC_PORTFOLIO :=
        (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB' (0 + j) (Or.inl (by omega))).trans hMag1
      rcases hKind with hM | hI
      · rw [hM.2.2] at hMag'; exact absurd hMag' magic_mkt_ne_pfl
      · rw [hI.2.2] at hMag'; exact absurd hMag'.symm magic_pfl_ne_ins
    · cases h1 : c.accts k with
      | none =>
        have hSz0 := hOtherNoneSz0 k a2 hEq h1 h2
        rcases hKind with hM | hI
        · have := hM.2.1; rw [hSz0] at this; cases this
        · have := hI.2.1; rw [hSz0] at this; cases this
      | some a1 => rw [hOtherSome k a1 hEq h1] at h2; cases h2; exact rfl
  refine ⟨
  { dexConservedPres := fun hCon => by
      rcases hCon with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩
      have hdNe := hNeOfMagic _ d hd (by rw [hlive.2.2]; exact Ne.symm magic_pfl_ne_dex)
      have hvNe := hNeOfOwner _ v hv' (by rw [hinit.1]; exact Ne.symm df.percProgNeSpl)
      exact ⟨hVt, d, v, hOtherSome _ d hdNe hd, hlive, hm, hp, h4,
        hOtherSome _ v hvNe hv', hinit, hvm, hvo, hdel, hle⟩
    receiptsBoundedPres := fun hAll mKey =>
      SharePool.receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey rAcct hr2 hR => hNonPflPostEq rKey rAcct hr2 (Or.inr hR.1))
        (fun mAcct2 hm2 hLiveM2 => ⟨mAcct2, hNonPflPostEq mKey mAcct2 hm2 (Or.inl hLiveM2), hLiveM2, Nat.le_refl _⟩)
        (fun mAcct hm1 hLiveOrCl =>
          ⟨mAcct, hOtherSome mKey mAcct (hLiveOrCl.elim
            (fun hM => hNeOfMagic mKey mAcct hm1 (by rw [hM.2.2]; exact magic_mkt_ne_pfl))
            (fun hC => hNeOfMagic mKey mAcct hm1 (by rw [hC.2.2]; exact Ne.symm magic_pfl_ne_closed))) hm1, hLiveOrCl⟩)
    dirtyKeys := fun k => k = (metas[0]'(by omega)).key ∨ (c.accts k = none ∧ metaIsWritable metas k = true)
    untouchedPres := fun k hk =>
      commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB
        (fun h => hk (Or.inr h)) (hOtherAgree k fun h => hk (Or.inl h))
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      have hNe := hNeOfMagic _ a1 h1 (by rw [hLive1.2.2]; exact Ne.symm magic_pfl_ne_dex)
      rw [hOtherSome _ a1 hNe h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hLive1 _ => by
      have hNe := hNeOfMagic mKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)
      rw [hOtherSome mKey a1 hNe h1] at h2; cases h2; exact fun _ _ => rfl
    closedAbsorbing := fun k a1 h1 hCl =>
      ⟨a1, hOtherSome k a1 (hNeOfMagic k a1 h1 (by rw [hCl.2.2]; exact Ne.symm magic_pfl_ne_closed)) h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive hNoSig => by
      have hNe : pKey ≠ (metas[0]'(by omega)).key := fun hEq => by
        subst hEq; exact hNoSig ((hPflOwn0 a1 h1).symm ▸ hSigOwn)
      exact ⟨a1, hOtherSome pKey a1 hNe h1, hLive, rfl, rfl, rfl⟩
    insOwnerGated := fun rKey a1 h1 hLive _ =>
      ⟨a1, hOtherSome rKey a1 (hNeOfMagic rKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_pfl_ne_ins)) h1,
        hLive, rfl, rfl, rfl⟩
    insNavMonotone := fun mKey a1 a2 _ h1 h2 hLive1 _ _ _ => by
      have hNe := hNeOfMagic mKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)
      rw [hOtherSome mKey a1 hNe h1] at h2; cases h2; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      have h1' := hNonPflPostEq mKey a2 h2 (Or.inl hLive2)
      rw [h1] at h1'; cases h1'; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      have h1' := hNonPflPostEq mKey a2 h2 (Or.inl hLive2)
      rw [h1] at h1'; cases h1'; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 hLive1 _ _ _ _ => by
      have hNe := hNeOfMagic mKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)
      rw [hOtherSome mKey a1 hNe h1] at h2; cases h2
      exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
      by_cases hEq : pKey = (metas[0]'(by omega)).key
      · subst hEq
        obtain ⟨a2, h2, hOwn', hSz', _, hB'⟩ := hPflPost a1 h1
        have hMag' : acctMagic a2 = MAGIC_PORTFOLIO :=
          (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB' (0 + j) (Or.inl (by omega))).trans hLive.2.2
        have hDex2 : acctPflDex a2 = df.dexKey :=
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hB' (24 + j) (Or.inl (by omega))).trans hDex
        have hOwn2 : acctPflOwner a2 = u :=
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hB' (56 + j) (Or.inl (by omega))).trans hOwn
        have hCap2 : acctPflCapital a2 = acctPflCapital a1 :=
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (88 + j) (Or.inl (by omega))
        have hLck2 : acctPflTotalLockedMm a2 = acctPflTotalLockedMm a1 :=
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (16 + j) (Or.inl (by omega))
        have hLegs : allLegsBytesEq a1 a2 := fun slotIdx _ j _ =>
          (hB' (legOffNat slotIdx + j) (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm
        exact ⟨.noop, ⟨a1, a2, h1, h2, hLive, ⟨hOwn'.trans hLive.1, hSz'.trans hLive.2.1, hMag'⟩,
          hDex2, hOwn2, hCap2, hLck2, hLegs⟩⟩
      · exact ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 hEq h1, hLive, hLive, hDex, hOwn, rfl, rfl,
          allLegsBytesEq_refl a1⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      have hPre := hNonPflPostEq m a2 h2 (Or.inl hL2); rw [h1] at hPre; cases hPre),
     fun m a1 h1 hL1 => by
      have hNe := hNeOfMagic m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_pfl)
      exact ⟨a1, hOtherSome m a1 hNe h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 hL1 _ hD1 hD2 => by
      have hNe := hNeOfMagic m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_pfl)
      rw [hOtherSome m a1 hNe h1] at h2; cases h2
      exact hD2 hD1⟩⟩

/-- **Op 22 (`handleSetPortfolioMatcher`) Chain Step Summary**:
    Owner-signed update of ONLY `pfl.matcherCtx` (`[112..144)` of the 144 B portfolio header).
    Preserves `capital`, `totalLockedMm`, all 8 legs bit-identically (emitting `.noop`),
    `pflOwnerGated` (since `owner ∈ signers` is enforced), and every other account verbatim. -/
def op22_setPortfolioMatcher_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  (op22_bundle df c metas signers ix hCpi hB hOk).val

/-- **Op 22 (`handleSetPortfolioMatcher`) Market Lifecycle Companion**:
    No `none → live Market`, and every live market is completely untouched (since slot 0 is a `Portfolio`). -/
theorem op22_mktLifecycle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2) ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ (op22_setPortfolioMatcher_summary df c metas signers ix hCpi hB hOk).settleRecords,
        r.mktKey = m ∧ 0 < r.shortfall) :=
  let h := (op22_bundle df c metas signers ix hCpi hB hOk).property
  ⟨h.1, h.2.1, fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => False.elim (h.2.2 m a1 a2 h1 h2 hL1 hL2 hD1 hD2)⟩

/-! ===========================================================================
    SECTION 6: OP 21 (`ClaimReward`) — `op21_claimReward_summary`
    =========================================================================== -/

private theorem memWriteU64_outside_u64 (mem : UInt64 → UInt8) (p x v : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hout : ¬ inSpan p 8 x) :
    memWriteU64 mem p v x = mem x :=
  memWriteU64_outside mem p x v hNW hout

private theorem memReadU64_eq_of_mem_eq_span {m1 m2 : UInt64 → UInt8} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p := by
  let s1 : SvmState := { SvmState.empty with mem := m1 }
  let s2 : SvmState := { SvmState.empty with mem := m2 }
  rw [show m1 = s1.mem from rfl, show m2 = s2.mem from rfl, memReadU64_eq_readU64, memReadU64_eq_readU64]
  exact readU64_eq_of_mem_eq (s1 := s1) (s2 := s2) (p := p) h

private theorem memReadU64_writeU64_disj (mem : UInt64 → UInt8) (p q v : UInt64)
    (hNWp : p.toNat + 8 ≤ 2 ^ 64) (hNWq : q.toNat + 8 ≤ 2 ^ 64)
    (hDisj : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    memReadU64 (memWriteU64 mem p v) q = memReadU64 mem q :=
  memReadU64_writeU64_disjoint mem p q v hNWp hNWq (by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj with h | h <;> omega)

private theorem memReadU64_writeU64_same_mem (mem : UInt64 → UInt8) (p v : UInt64)
    (_hNW : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (memWriteU64 mem p v) p = v :=
  memReadU64_writeU64_same mem p v

/-- General SPL Token v1 `TransferChecked` (op 12) exact post-amounts and frames under
    `defaultCpiHandler` — works for BOTH non-native AND native wSOL accounts! -/
private theorem defaultCpiHandler_splTransferChecked_anyNative
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : (src.dataPtr + 64).toNat + 65 ≤ (dst.dataPtr + 64).toNat ∨
               (dst.dataPtr + 64).toNat + 8 ≤ (src.dataPtr + 64).toNat)
    (hDisjSL : (src.dataPtr + 64).toNat + 65 ≤ src.lamportsPtr.toNat ∨
               src.lamportsPtr.toNat + 8 ≤ (src.dataPtr + 64).toNat)
    (hDisjSDL : (src.dataPtr + 64).toNat + 65 ≤ dst.lamportsPtr.toNat ∨
                dst.lamportsPtr.toNat + 8 ≤ (src.dataPtr + 64).toNat)
    (hDisjDL : (dst.dataPtr + 64).toNat + 8 ≤ src.lamportsPtr.toNat ∨
               src.lamportsPtr.toNat + 8 ≤ (dst.dataPtr + 64).toNat)
    (hDisjDDL : (dst.dataPtr + 64).toNat + 8 ≤ dst.lamportsPtr.toNat ∨
                dst.lamportsPtr.toNat + 8 ≤ (dst.dataPtr + 64).toNat) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest
    hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  -- Unpack exact `mem'` for both native and non-native
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
    rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
  have hLen10 : ¬ (inv.dataLen < 10) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
      !(mint.dataLen == 82) || mem (mint.dataPtr + 45) != 1 ||
      mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) || !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hMintBad] at hOk
    by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
        cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
        memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
        (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
        memEq32 mem src.dataPtr dst.dataPtr)) = true
    · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
    · simp only [hVABad] at hOk
      by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
      · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
      · simp only [hNatMis] at hOk
        by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
            !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
              decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
        · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
        · simp only [hNoAuth] at hOk
          by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
          · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
          · simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
            let amt := memReadU64 mem (inv.dataPtr + 1)
            let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
            let delOpt := memReadU32 mem (src.dataPtr + 72)
            let delAmt := memReadU64 mem (src.dataPtr + 121)
            let isDel := !isOwner && delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (delAmt ≥ amt)
            let m0 : UInt64 → UInt8 :=
              if isDel then
                let newDel := delAmt - amt
                let md := memWriteU64 mem (src.dataPtr + 121) newDel
                if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
              else mem
            let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
            let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
            have h121 : (src.dataPtr + 121).toNat = (src.dataPtr + 64).toNat + 57 := by
              have hS : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
              rw [hS, u64_add_toNat_noWrap (by have : (57 : UInt64).toNat = 57 := rfl; omega)]; rfl
            have h72 : (src.dataPtr + 72).toNat = (src.dataPtr + 64).toNat + 8 := by
              have hS : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
              rw [hS, u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
            have hm0Dst : memReadU64 m0 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
              have hOut : ∀ x, inSpan (dst.dataPtr + 64) 8 x → m0 x = mem x := fun x hx => by
                dsimp only [m0]
                have hNot121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => by
                  unfold inSpan at hx hin; rw [h121] at hin
                  have : (8 : UInt64).toNat = 8 := rfl; rcases hDisjSD with h | h <;> omega
                have hNot72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => by
                  unfold inSpan at hx; unfold inSpanNat at hin; rw [h72] at hin
                  have : (8 : UInt64).toNat = 8 := rfl; rcases hDisjSD with h | h <;> omega
                split
                · split
                  · rw [memZeroBytes_outside _ (src.dataPtr + 72) x 36 (by omega) hNot72]
                    exact memWriteU64_outside_u64 mem (src.dataPtr + 121) x _ (by omega) hNot121
                  · exact memWriteU64_outside_u64 mem (src.dataPtr + 121) x _ (by omega) hNot121
                · rfl
              apply memReadU64_eq_of_mem_eq_span; intro k hk
              exact hOut _ (by unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
            have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
              change memReadU64 (memWriteU64 m0 (src.dataPtr + 64) _) (dst.dataPtr + 64) = _
              rw [memReadU64_writeU64_disj m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW
                (by rcases hDisjSD with h | h <;> omega), hm0Dst]
            by_cases hOv : dstAmt + amt < dstAmt
            · change (if dstAmt + amt < dstAmt then (1, mem) else _) = (0, mem') at hOk
              simp only [hOv, ↓reduceIte] at hOk; cases hOk
            · change (if dstAmt + amt < dstAmt then (1, mem) else _) = (0, mem') at hOk
              simp only [hOv, ↓reduceIte] at hOk
              have hNoOv : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                rw [← hDstEq]
                exact Classical.byContradiction fun hGe => by
                  have hWrap : (dstAmt + amt).toNat < dstAmt.toNat := by
                    rw [UInt64.toNat_add]
                    have hDlt := dstAmt.toNat_lt; have hAlt := amt.toNat_lt
                    have : (dstAmt.toNat + amt.toNat) % 2 ^ 64 = dstAmt.toNat + amt.toNat - 2 ^ 64 := by omega
                    omega
                  exact hOv (UInt64.lt_iff_toNat_lt.mpr hWrap)
              let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
              have hm2Src : memReadU64 m2 (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt := by
                change memReadU64 (memWriteU64 m1 (dst.dataPtr + 64) _) (src.dataPtr + 64) = _
                rw [memReadU64_writeU64_disj m1 (dst.dataPtr + 64) (src.dataPtr + 64) _ hDstDNW (by omega)
                  (by rcases hDisjSD with h | h <;> omega)]
                exact memReadU64_writeU64_same_mem m0 (src.dataPtr + 64) _ (by omega)
              have hm2Dst : memReadU64 m2 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt := by
                rw [← hDstEq]; exact memReadU64_writeU64_same_mem m1 (dst.dataPtr + 64) _ hDstDNW
              have hm2Tight : delOpt = 0 → ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x →
                  ¬ inSpan (dst.dataPtr + 64) 8 x → m2 x = mem x := by
                intro hDel0 x hxS hxD
                have hNotDel : isDel = false := by dsimp only [isDel]; rw [hDel0]; simp
                have hm0Eq : m0 = mem := by dsimp only [m0]; simp [hNotDel]
                change memWriteU64 (memWriteU64 m0 (src.dataPtr + 64) _) (dst.dataPtr + 64) _ x = mem x
                rw [memWriteU64_outside_u64 _ _ x _ hDstDNW hxD,
                    memWriteU64_outside_u64 _ _ x _ (by omega) hxS, hm0Eq]
              have hPostAmts : memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
                  memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
                  (delOpt = 0 → ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
                    ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
                by_cases hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true
                · change (if (memReadU32 mem (src.dataPtr + 109) != 0) = true then _ else (0, m2)) = (0, mem') at hOk
                  simp only [hNat, ↓reduceIte] at hOk
                  by_cases hLBad : (memReadU64 m2 src.lamportsPtr < amt ||
                      memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr) = true
                  · change (if (memReadU64 m2 src.lamportsPtr < amt ||
                        memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr) = true
                      then (1, mem) else _) = (0, mem') at hOk
                    simp only [hLBad, ↓reduceIte] at hOk; cases hOk
                  · change (if (memReadU64 m2 src.lamportsPtr < amt ||
                        memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr) = true
                      then (1, mem)
                      else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt))
                        dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))) = (0, mem') at hOk
                    have hLBadF : (memReadU64 m2 src.lamportsPtr < amt ||
                        memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr) = false :=
                      Bool.eq_false_iff.mpr hLBad
                    simp only [hLBadF, Bool.false_eq_true, ↓reduceIte] at hOk
                    have hMemEq : mem' = memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt))
                        dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt) := (Prod.mk.inj hOk).2.symm
                    rw [hMemEq]
                    refine ⟨?_, ?_, fun hDel0 x hxS hxD hxSL hxDL => ?_⟩
                    · rw [memReadU64_writeU64_disj _ dst.lamportsPtr (src.dataPtr + 64) _ hDstLNW (by omega)
                            (by rcases hDisjSDL with h | h <;> omega),
                          memReadU64_writeU64_disj _ src.lamportsPtr (src.dataPtr + 64) _ hSrcLNW (by omega)
                            (by rcases hDisjSL with h | h <;> omega), hm2Src]
                    · rw [memReadU64_writeU64_disj _ dst.lamportsPtr (dst.dataPtr + 64) _ hDstLNW hDstDNW
                            (by rcases hDisjDDL with h | h <;> omega),
                          memReadU64_writeU64_disj _ src.lamportsPtr (dst.dataPtr + 64) _ hSrcLNW hDstDNW
                            (by rcases hDisjDL with h | h <;> omega), hm2Dst]
                    · rw [memWriteU64_outside_u64 _ dst.lamportsPtr x _ hDstLNW hxDL,
                          memWriteU64_outside_u64 _ src.lamportsPtr x _ hSrcLNW hxSL]
                      exact hm2Tight hDel0 x hxS hxD
                · change (if (memReadU32 mem (src.dataPtr + 109) != 0) = true then _ else (0, m2)) = (0, mem') at hOk
                  have hNatF : (memReadU32 mem (src.dataPtr + 109) != 0) = false := Bool.eq_false_iff.mpr hNat
                  simp only [hNatF, Bool.false_eq_true, ↓reduceIte] at hOk
                  have hMemEq : mem' = m2 := (Prod.mk.inj hOk).2.symm
                  rw [hMemEq]
                  exact ⟨hm2Src, hm2Dst, fun hDel0 x hxS hxD _ _ => hm2Tight hDel0 x hxS hxD⟩
              refine ⟨hNoOv, hPostAmts.1, hPostAmts.2.1, hGen.2.2, fun hDel0 => ?_⟩
              exact ⟨hGen.2.1.elim id (fun h1 => by rw [hDel0] at h1; cases h1), hPostAmts.2.2 hDel0⟩

private def cpiExecTransferCheckedBodyC (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source  ← loadU64 accs4Ptr 0
  let mint    ← loadU64 accs4Ptr 8
  let dest    ← loadU64 accs4Ptr 16
  let auth    ← loadU64 accs4Ptr 24
  let buf     ← stackAlloc 344
  let metas   := buf + 40
  let infos   := buf + 104
  let data    := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  CPI.writeMeta metas        source 1 0
  CPI.writeMeta (metas + 16) mint   0 0
  CPI.writeMeta (metas + 32) dest   1 0
  CPI.writeMeta (metas + 48) auth   0 1
  CPI.writeAccountInfo infos         source
  CPI.writeAccountInfo (infos + 56)  mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) auth
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

private theorem tokenTransferCheckedSigned_eq_bodyC
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0  src
      storeU64 sbuf 8  mint
      storeU64 sbuf 16 dst
      storeU64 sbuf 24 pda
      let seedBuf    := sbuf + 32
      let seedsArr   := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      cpiExecTransferCheckedBodyC tokProg sbuf amt dec signersArr) := rfl

private theorem memReadBytes_eq_of_mem_eq_c (m1 m2 : UInt64 → UInt8) (p : Ptr) (n : Nat)
    (hNW : p.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := h p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ k' =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by
        have : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => h x (by unfold inSpanNat at hx ⊢; omega))]

private theorem memReadBytes_u32_c (s : SvmState) (p : Ptr) (v : UInt32) (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : s.readU32 p = v) : memReadBytes s.mem p 4 = u32ToLeBytes v := by
  subst h
  unfold memReadBytes memReadBytes memReadBytes memReadBytes memReadBytes
  unfold u32ToLeBytes SvmState.readU32
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2n : (2 : UInt64).toNat = 2 := rfl
  have h3n : (3 : UInt64).toNat = 3 := rfl
  have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
  have hp2 : (p + 2).toNat = p.toNat + 2 := by rw [u64_add_toNat_noWrap (by omega), h2n]
  have e2 : p + 1 + 1 = p + 2 := UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap (by omega), hp1, hp2, h1])
  have e3 : p + 2 + 1 = p + 3 := UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap (by omega), hp2, u64_add_toNat_noWrap (by omega), h1, h3n])
  rw [e2, e3]
  have hU8Ge : ∀ (b : UInt8) (i : Nat), 8 ≤ i → b.toBitVec.getLsbD i = false := fun b i hi => by
    simp [BitVec.getLsbD_eq_getElem?_getD, show ¬ (i < 8) by omega]
  have b0 : ((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24).toUInt8 = s.mem p :=
    u32_byte0 _ _ _ _
  have b1 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 8).toUInt8 = s.mem (p + 1) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega,
          show 8 + k - 8 = k by omega, show 8 + k < 16 by omega, show 8 + k < 24 by omega]
  have b2 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 16).toUInt8 = s.mem (p + 2) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 16 + k < 32 by omega, show ¬ (16 + k < 8) by omega,
          show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega,
          show 16 + k - 16 = k by omega, hU8Ge _ (16 + k) (by omega), hU8Ge _ (16 + k - 8) (by omega)]
  have b3 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 24).toUInt8 = s.mem (p + 3) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 24 + k < 32 by omega, show ¬ (24 + k < 8) by omega,
          show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega,
          show 24 + k - 24 = k by omega, hU8Ge _ (24 + k) (by omega),
          hU8Ge _ (24 + k - 8) (by omega), hU8Ge _ (24 + k - 16) (by omega)]
  dsimp only; rw [b0, b1, b2, b3]

private theorem memReadBytes_add_c (mem : UInt64 → UInt8) (p : Ptr) (n m : Nat)
    (hNW : p.toNat + n + m ≤ 2 ^ 64) :
    memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m := by
  induction n generalizing p with
  | zero => simp [memReadBytes]
  | succ k ih =>
    cases m with
    | zero => simp [memReadBytes]
    | succ m' =>
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
      have hEq : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]; omega)
      have hStep : memReadBytes mem p ((k + 1) + (m' + 1)) = mem p :: memReadBytes mem (p + 1) (k + (m' + 1)) := by
        rw [Nat.succ_add]; rfl
      have hLhs : memReadBytes mem p (k + 1) = mem p :: memReadBytes mem (p + 1) k := rfl
      rw [hStep, hLhs, List.cons_append, ih (p + 1) (by omega), hEq]

private theorem memReadBytes_u64_c (s : SvmState) (p : Ptr) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) := by
  have h1 : (p + 4).toNat = p.toNat + 4 := by
    have : (4 : UInt64).toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have hsplit : memReadBytes s.mem p 8 = memReadBytes s.mem p 4 ++ memReadBytes s.mem (p + 4) 4 := by
    simpa using memReadBytes_add_c s.mem p 4 4 (by omega)
  rw [hsplit, memReadBytes_u32_c s p (s.readU32 p) (by omega) rfl,
      memReadBytes_u32_c s (p + 4) (s.readU32 (p + 4)) (by omega) rfl]
  unfold u32ToLeBytes u64ToLeBytes SvmState.readU64
  simp only [List.cons_append, List.nil_append]
  have hLo : ∀ a b : UInt32, (a.toUInt64 ||| b.toUInt64 <<< 32).toUInt8 = a.toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 8).toUInt8 = (a >>> 8).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 16).toUInt8 = (a >>> 16).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 24).toUInt8 = (a >>> 24).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 32).toUInt8 = b.toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 40).toUInt8 = (b >>> 8).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 48).toUInt8 = (b >>> 16).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 56).toUInt8 = (b >>> 24).toUInt8 := by
    intro a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, show k < 32 by omega, show k < 64 by omega,
            show 8 + k < 32 by omega, show 16 + k < 32 by omega, show 24 + k < 32 by omega,
            show 8 + k < 64 by omega, show 16 + k < 64 by omega, show 24 + k < 64 by omega,
            show 32 + k < 64 by omega, show 40 + k < 64 by omega, show 48 + k < 64 by omega,
            show 56 + k < 64 by omega,
            show ¬ (32 + k < 32) by omega, show ¬ (40 + k < 32) by omega,
            show ¬ (48 + k < 32) by omega, show ¬ (56 + k < 32) by omega,
            show 32 ≤ 40 + k by omega, show 32 ≤ 48 + k by omega, show 32 ≤ 56 + k by omega,
            show 40 + k - 32 = 8 + k by omega, show 48 + k - 32 = 16 + k by omega,
            show 56 + k - 32 = 24 + k by omega]
      all_goals (try omega)
  rcases hLo (s.readU32 p) (s.readU32 (p + 4)) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem memReadBytes_pubkey_c (s : SvmState) (p : Ptr) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hp8 : (p + 8).toNat = p.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp16 : (p + 16).toNat = p.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hp24 : (p + 24).toNat = p.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have e16 : p + 8 + UInt64.ofNat 8 = p + 16 := UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega), hp8, hp16])
  have e24 : p + 16 + UInt64.ofNat 8 = p + 24 := UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by omega), hp16, hp24])
  have h1 : memReadBytes s.mem p 32 =
      memReadBytes s.mem p 8 ++ memReadBytes s.mem (p + 8) 8 ++
      memReadBytes s.mem (p + 16) 8 ++ memReadBytes s.mem (p + 24) 8 := by
    have s1 := memReadBytes_add_c s.mem p 8 24 (by omega)
    have s2 := memReadBytes_add_c s.mem (p + 8) 8 16 (by omega)
    have s3 := memReadBytes_add_c s.mem (p + 16) 8 8 (by omega)
    change memReadBytes s.mem p (8 + 24) = _
    rw [s1, show UInt64.ofNat 8 = (8 : UInt64) from rfl, show (24 : Nat) = 8 + 16 from rfl, s2, e16,
        show (16 : Nat) = 8 + 8 from rfl, s3, e24]
    simp [List.append_assoc]
  rw [h1, memReadBytes_u64_c s p (by omega), memReadBytes_u64_c s (p + 8) (by omega),
      memReadBytes_u64_c s (p + 16) (by omega), memReadBytes_u64_c s (p + 24) (by omega)]
  rfl

private theorem storeU64_step {st st' : SvmState} {p o v : UInt64}
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) (h : storeU64 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.readU64 (p + o) = v ∧
    (∀ x : UInt64, x.toNat < (p + o).toNat ∨ (p + o).toNat + 8 ≤ x.toNat → st'.mem x = st.mem x) := by
  rw [storeU64_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx =>
    mem_writeU64_outside_span _ _ x _ hNW (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩

private theorem storeU8_step {st st' : SvmState} {p o : UInt64} {v : UInt8}
    (h : storeU8 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.mem (p + o) = v ∧
    (∀ x : UInt64, x.toNat ≠ (p + o).toNat → st'.mem x = st.mem x) := by
  rw [storeU8_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, mem_writeU8_same _ _ _, fun x hx =>
    mem_writeU8_ne _ _ x _ (fun hEq => hx (congrArg UInt64.toNat hEq))⟩

private def pda3BufSpec (s : SvmState) (sbuf keySeedPtr : Ptr) (tagU32 : UInt32) (bump : UInt8) : Prop :=
  s.readU32 (sbuf + 32) = tagU32 ∧ s.mem (sbuf + 36) = bump ∧
  s.readU64 (sbuf + 40) = sbuf + 32 ∧ s.readU64 (sbuf + 48) = 4 ∧
  s.readU64 (sbuf + 56) = keySeedPtr ∧ s.readU64 (sbuf + 64) = 32 ∧
  s.readU64 (sbuf + 72) = sbuf + 36 ∧ s.readU64 (sbuf + 80) = 1 ∧
  s.readU64 (sbuf + 88) = sbuf + 40 ∧ s.readU64 (sbuf + 96) = 3

private theorem sbuf104_bind_spec
    {src mint dst pda keySeedPtr sbuf : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s s' : SvmState} {k : SolanaM Unit} (hNW : sbuf.toNat + 104 < 2 ^ 64)
    (hOk : (do
      storeU64 sbuf 0 src; storeU64 sbuf 8 mint; storeU64 sbuf 16 dst; storeU64 sbuf 24 pda
      storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
      storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4
      storeU64 (sbuf + 40) 16 keySeedPtr; storeU64 (sbuf + 40) 24 32
      storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
      storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3; k) s = .ok () s') :
    ∃ st, st.stackSp = s.stackSp ∧ st.cpiHandler = s.cpiHandler ∧ st.callerProgramId = s.callerProgramId ∧
      st.txDataAllocated = s.txDataAllocated ∧
      st.readU64 sbuf = src ∧ st.readU64 (sbuf + 8) = mint ∧
      st.readU64 (sbuf + 16) = dst ∧ st.readU64 (sbuf + 24) = pda ∧
      pda3BufSpec st sbuf keySeedPtr tagU32 bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 104 x → st.mem x = s.mem x) ∧ k st = .ok () s' := by
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, st, h14, hK⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc,
    show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl,
    show (40 : UInt64) + 32 = 72 from rfl, show (40 : UInt64) + 40 = 80 from rfl,
    show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hD : ∀ (st0 : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) →
      (st0.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) := fun st0 p q v hp hq hd =>
    readU64_writeU64_disjoint_span st0 _ _ v (by rw [hO q (by omega)]; omega) (by rw [hO p (by omega)]; omega)
      (by unfold spansDisjoint; rw [hO p (by omega), hO q (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hD8 : ∀ (st0 : SvmState) (p : UInt64) (v : UInt8), p.toNat + 8 ≤ 32 →
      (st0.writeU8 (sbuf + 36) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) := fun st0 p v hp =>
    readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx =>
      mem_writeU8_ne _ _ x _ fun heq => by
        subst heq; unfold inSpan at hx; rw [hO p (by omega), hO 36 (by decide)] at hx
        have : (8 : UInt64).toNat = 8 := rfl; have : (36 : UInt64).toNat = 36 := rfl; omega
  have hD32 : ∀ (st0 : SvmState) (p : UInt64) (v : UInt32), p.toNat + 8 ≤ 32 →
      (st0.writeU32 (sbuf + 32) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) := fun st0 p v hp =>
    readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx =>
      mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) fun hin => by
        unfold inSpan at hx hin; rw [hO p (by omega)] at hx; rw [hO 32 (by decide)] at hin
        have : (8 : UInt64).toNat = 8 := rfl; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega
  have hM : ∀ (st0 : SvmState) (q v x : UInt64), 40 ≤ q.toNat → q.toNat + 8 ≤ 104 → x.toNat < sbuf.toNat + 40 →
      (st0.writeU64 (sbuf + q) v).mem x = st0.mem x := fun st0 q v x hq1 hq2 hx =>
    mem_writeU64_outside_span st0 _ x v (by rw [hO q (by omega)]; omega) fun hin => by
      unfold inSpan at hin; rw [hO q (by omega)] at hin; omega
  have hOut : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → ¬ inSpanNat sbuf 104 x →
      (st0.writeU64 (sbuf + q) v).mem x = st0.mem x := fun st0 q v x hq hx =>
    mem_writeU64_outside_span st0 _ x v (by rw [hO q (by omega)]; omega) fun hin =>
      hx ⟨by unfold inSpan at hin; rw [hO q (by omega)] at hin; omega,
          by unfold inSpan at hin; rw [hO q (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hS6_st : ∀ x : UInt64, x.toNat < sbuf.toNat + 40 → st.mem x = s6.mem x := fun x hx => by
    rw [h14, hM _ 96 _ x (by decide) (by decide) hx, h13, hM _ 88 _ x (by decide) (by decide) hx,
        h12, hM _ 80 _ x (by decide) (by decide) hx, h11, hM _ 72 _ x (by decide) (by decide) hx,
        h10, hM _ 64 _ x (by decide) (by decide) hx, h9, hM _ 56 _ x (by decide) (by decide) hx,
        h8, hM _ 48 _ x (by decide) (by decide) hx, h7, hM _ 40 _ x (by decide) (by decide) hx]
  have hS6_r64 : ∀ p : UInt64, p.toNat + 8 ≤ 32 → st.readU64 (sbuf + p) = s4.readU64 (sbuf + p) := fun p hp => by
    have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl; have h64 : (64 : UInt64).toNat = 64 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl; have h96 : (96 : UInt64).toNat = 96 := rfl
    rw [h14, hD _ p 96 _ (by omega) (by decide) (by omega), h13, hD _ p 88 _ (by omega) (by decide) (by omega),
        h12, hD _ p 80 _ (by omega) (by decide) (by omega), h11, hD _ p 72 _ (by omega) (by decide) (by omega),
        h10, hD _ p 64 _ (by omega) (by decide) (by omega), h9, hD _ p 56 _ (by omega) (by decide) (by omega),
        h8, hD _ p 48 _ (by omega) (by decide) (by omega), h7, hD _ p 40 _ (by omega) (by decide) (by omega),
        h6, hD8 _ p _ hp, h5, hD32 _ p _ hp]
  refine ⟨st,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h14, SvmState.readU64_writeU64_same]⟩, ?_, hK⟩
  · rw [show sbuf = sbuf + 0 from (u64_add_0 sbuf).symm, hS6_r64 0 (by decide),
        h4, hD _ 0 24 _ (by decide) (by decide) (by decide), h3, hD _ 0 16 _ (by decide) (by decide) (by decide),
        h2, hD _ 0 8 _ (by decide) (by decide) (by decide), u64_add_0, h1, SvmState.readU64_writeU64_same]
  · rw [hS6_r64 8 (by decide), h4, hD _ 8 24 _ (by decide) (by decide) (by decide),
        h3, hD _ 8 16 _ (by decide) (by decide) (by decide), h2, SvmState.readU64_writeU64_same]
  · rw [hS6_r64 16 (by decide), h4, hD _ 16 24 _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same]
  · rw [hS6_r64 24 (by decide), h4, SvmState.readU64_writeU64_same]
  · rw [readU32_eq_of_memEqRange (s2 := s5) (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (fun x hx => by
          unfold inSpan at hx; rw [hO 32 (by decide)] at hx; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl
          rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega]),
        h5, readU32_writeU32_same]
  · have h36 := hO 36 (by decide); have : (36 : UInt64).toNat = 36 := rfl
    rw [hS6_st _ (by omega), h6, mem_writeU8_same]
  · rw [h14, hD _ 40 96 _ (by decide) (by decide) (by decide), h13, hD _ 40 88 _ (by decide) (by decide) (by decide),
        h12, hD _ 40 80 _ (by decide) (by decide) (by decide), h11, hD _ 40 72 _ (by decide) (by decide) (by decide),
        h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide),
        h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 48 96 _ (by decide) (by decide) (by decide), h13, hD _ 48 88 _ (by decide) (by decide) (by decide),
        h12, hD _ 48 80 _ (by decide) (by decide) (by decide), h11, hD _ 48 72 _ (by decide) (by decide) (by decide),
        h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide),
        h8, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 56 96 _ (by decide) (by decide) (by decide), h13, hD _ 56 88 _ (by decide) (by decide) (by decide),
        h12, hD _ 56 80 _ (by decide) (by decide) (by decide), h11, hD _ 56 72 _ (by decide) (by decide) (by decide),
        h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 64 96 _ (by decide) (by decide) (by decide), h13, hD _ 64 88 _ (by decide) (by decide) (by decide),
        h12, hD _ 64 80 _ (by decide) (by decide) (by decide), h11, hD _ 64 72 _ (by decide) (by decide) (by decide),
        h10, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 72 96 _ (by decide) (by decide) (by decide), h13, hD _ 72 88 _ (by decide) (by decide) (by decide),
        h12, hD _ 72 80 _ (by decide) (by decide) (by decide), h11, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 80 96 _ (by decide) (by decide) (by decide), h13, hD _ 80 88 _ (by decide) (by decide) (by decide),
        h12, SvmState.readU64_writeU64_same]
  · rw [h14, hD _ 88 96 _ (by decide) (by decide) (by decide), h13, SvmState.readU64_writeU64_same]
  · intro x hx
    rw [h14, hOut _ 96 _ x (by decide) hx, h13, hOut _ 88 _ x (by decide) hx,
        h12, hOut _ 80 _ x (by decide) hx, h11, hOut _ 72 _ x (by decide) hx,
        h10, hOut _ 64 _ x (by decide) hx, h9, hOut _ 56 _ x (by decide) hx,
        h8, hOut _ 48 _ x (by decide) hx, h7, hOut _ 40 _ x (by decide) hx,
        h6, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega,
                                                   by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega⟩),
        h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
          (fun hin => hx ⟨by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; omega,
                          by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
        h4, hOut _ 24 _ x (by decide) hx, h3, hOut _ 16 _ x (by decide) hx, h2, hOut _ 8 _ x (by decide) hx,
        h1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)]

/-- Complete `CpiPolicyAgave` specification for `CPI.tokenTransferCheckedSigned` (op 12):
    handles BOTH native and non-native SPL Token v1 accounts, tight `delOpt = 0` frame,
    and PDA-seed extraction when `pda` is not a top-level transaction signer! -/
private theorem cpiPolicyAgave_tokenTransferCheckedSigned_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 ≤ 2 ^ 64)
    (hKeySeedOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    accOwner s src = splTokenProgId ∧
    accOwner s dst = splTokenProgId ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) =
      s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) ∧
    (s.mem (pda + ABI.accIsSignerOffset) = 0 → s.callerProgramId.length = 32 →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
        pubkeyToBytes (accKey s pda)) := by
  rw [tokenTransferCheckedSigned_eq_bodyC] at hOk
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sbuf, sA, hAl1, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl1
  rcases hAl1 with ⟨rfl, rfl⟩
  let sbuf : Ptr := s.stackSp - 104
  have hSbufN : sbuf.toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  have hSbufO : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨sSbuf, hSpSb, hCpiSb, hCidSb, _, hR0, hR8, hR16, hR24, hPdaBuf, hSbOut, hExec⟩ :=
    sbuf104_bind_spec (by change sbuf.toNat + 104 < 2 ^ 64; omega) hOk
  unfold cpiExecTransferCheckedBodyC at hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  have hExec := bind_loadU64_ok hExec; have hExec := bind_loadU64_ok hExec
  rw [u64_add_0, hR0, hR8, hR16, hR24] at hExec
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨buf, sB, hAl2, hExec⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl2
  rcases hAl2 with ⟨rfl, rfl⟩
  let buf : Ptr := sSbuf.stackSp - 344
  have hBufN : buf.toNat = sbuf.toNat - 344 := by
    change (sSbuf.stackSp - 344).toNat = sbuf.toNat - 344
    rw [hSpSb]; change (sbuf - 344).toNat = sbuf.toNat - 344
    exact u64_sub_toNat_noWrap (by omega)
  have hBufO : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hBufOffLt : ∀ c : UInt64, ∀ len : Nat, c.toNat + len ≤ 344 → (buf + c).toNat + len ≤ 2 ^ 64 :=
    fun c len hcl => by rw [hBufO c (by omega)]; omega
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD0, hD0, hExec⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD1, hD1, hExec⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sD2, hD2, hExec⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM0, hM0, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM1, hM1, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM2, hM2, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sM3, hM3, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI0, hI0, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI1, hI1, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI2, hI2, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sI3, hI3, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨_, sMid, hIx, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨rc, sPost', hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, rfl⟩; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 40 16 (by decide)) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 56 16 (by decide)) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 72 16 (by decide)) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (hBufOffLt 88 16 (by decide)) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 104 56 (by decide)) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 160 56 (by decide)) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 216 56 (by decide)) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (hBufOffLt 272 56 (by decide)) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by change buf.toNat + 40 ≤ 2 ^ 64; omega) hIx
  have h328 : (buf + 328).toNat = buf.toNat + 328 := hBufO 328 (by decide)
  have h329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega), h328]; rfl
  have h337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), h328]; rfl
  have hWData : ∀ x, ¬ inSpanNat (buf + 328) 10 x → sD2.mem x = sSbuf.mem x := fun x hx => by
    rw [hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by change (buf + 328).toNat ≤ x.toNat; change x = buf + 328 + 9 at h; rw [h, h337, h328]; omega, by change x.toNat < (buf + 328).toNat + 10; change x = buf + 328 + 9 at h; rw [h, h337, h328]; omega⟩),
        mem_writeU64_outside_span _ _ x _ (by change (buf + 328 + 1).toNat + 8 ≤ 2 ^ 64; omega) (fun hin => hx ⟨by have := hin.1; change (buf + 328 + 1).toNat ≤ _ at this; omega, by have := hin.2; change _ < (buf + 328 + 1).toNat + _ at this; have : (8 : UInt64).toNat = 8 := rfl; omega⟩),
        mem_writeU8_ne _ _ x _ (fun h => hx ⟨by change (buf + 328).toNat ≤ _; change x = buf + 328 at h; rw [h]; exact Nat.le_refl _, by change _ < (buf + 328).toNat + 10; change x = buf + 328 at h; rw [h]; omega⟩)]
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat buf 344 x → ¬ inSpanNat (buf + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hBufO c (by omega)] at this; omega,
                                  by have := hin.2; rw [hBufO c (by omega)] at this; omega⟩
  have hMidOutBuf : ∀ x, ¬ inSpanNat buf 344 x → sMid.mem x = sSbuf.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hMidOutSbuf : ∀ x, sbuf.toNat ≤ x.toNat → sMid.mem x = sSbuf.mem x := fun x hx =>
    hMidOutBuf x (fun hin => by unfold inSpanNat at hin; omega)
  have hMidOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (hMidOutSbuf x (by omega)).trans (hSbOut x (fun hin => by unfold inSpanNat at hin; change _ ≤ _ ∧ _ < sbuf.toNat + 104 at hin; omega))
  have hStepAcc : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s.mem x) := fun st1 st2 c len hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hBufO c (by omega)] at hin; omega]; exact h2 x hx
  have hAccD2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sD2.mem x = s.mem x := fun x hx =>
    (hWData x (fun hin => by unfold inSpanNat at hin; omega)).trans (hSbOut x (fun hin => by unfold inSpanNat at hin; change _ ≤ _ ∧ _ < sbuf.toNat + 104 at hin; omega))
  have hAccM3 := hStepAcc _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAcc _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAcc _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAcc _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2 hAccD2)))
  have hAccI0 := hStepAcc _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAccM3
  have hAccI1 := hStepAcc _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAccI0
  have hAccI2 := hStepAcc _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAccI1
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x :=
    fun c1 l1 c2 l2 h1 h2 hd x hx hin => by
      unfold inSpanNat at hx hin; rw [hBufO c1 (by omega)] at hx; rw [hBufO c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (buf + 328) 10 x → sMid.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sMid.mem (buf + 328) = 12 := by
    rw [hDataEq _ ⟨Nat.le_refl _, by omega⟩, hD2, hD1, hD0, u64_add_0,
        mem_writeU8_ne _ _ _ _ (fun h => by have := congrArg UInt64.toNat h; change (buf + 328).toNat = (buf + 328 + 9).toNat at this; omega),
        mem_writeU64_outside_span _ _ _ _ (by change (buf + 328 + 1).toNat + 8 ≤ 2 ^ 64; omega) (fun hin => by unfold inSpan at hin; change (buf + 328 + 1).toNat ≤ (buf + 328).toNat ∧ _ at hin; omega), mem_writeU8_same]
  have hAmt : memReadU64 sMid.mem (buf + 328 + 1) = amt := by
    rw [memReadU64_eq_readU64, readU64_eq_of_memEqRange (s1 := sMid) (s2 := sD1) (by omega) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hDataEq x ⟨by omega, by omega⟩, hD2, mem_writeU8_ne _ _ x _ (fun h => by subst h; change (buf + 328 + 1).toNat ≤ (buf + 328 + 9).toNat ∧ (buf + 328 + 9).toNat < _ at hx; omega)]),
      hD1, SvmState.readU64_writeU64_same]
  have hDecInfo : ∀ (ptr : Ptr) (sI : SvmState) (acc : AccountView) (sPrev : SvmState),
      ptr.toNat + 51 < 2 ^ 64 → (∀ x, inSpanNat ptr 51 x → sMid.mem x = sI.mem x) →
      sI.readU64 ptr = AccountView.keyPtr acc → sI.readU64 (ptr + 8) = acc + ABI.accLamportsOffset →
      sI.readU64 (ptr + 16) = sPrev.readU64 (acc + ABI.accDataLenOffset) →
      sI.readU64 (ptr + 24) = AccountView.dataPtr acc → sI.readU64 (ptr + 32) = AccountView.ownerPtr acc →
      sI.mem (ptr + 48) = sPrev.mem (acc + ABI.accIsSignerOffset) →
      sI.mem (ptr + 49) = sPrev.mem (acc + ABI.accIsWritableOffset) →
      ({ infoPtr := ptr, keyPtr := memReadU64 sMid.mem ptr, lamportsPtr := memReadU64 sMid.mem (ptr + 8),
         dataLen := memReadU64 sMid.mem (ptr + 16), dataPtr := memReadU64 sMid.mem (ptr + 24),
         ownerPtr := memReadU64 sMid.mem (ptr + 32), isSigner := sMid.mem (ptr + 48) != 0,
         isWritable := sMid.mem (ptr + 49) != 0 } : CpiAccountInfo) =
      { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
        dataLen := sPrev.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
        ownerPtr := AccountView.ownerPtr acc, isSigner := sPrev.mem (acc + ABI.accIsSignerOffset) != 0,
        isWritable := sPrev.mem (acc + ABI.accIsWritableOffset) != 0 } := by
    intro ptr sI acc sPrev hNW hEq h0 h1 h2 h3 h4 h5 h6
    have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sMid.mem (ptr + off) = sI.readU64 (ptr + off) := fun off ho => by
      have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
    have hR8 : ∀ off : UInt64, off.toNat < 51 → sMid.mem (ptr + off) = sI.mem (ptr + off) := fun off ho =>
      hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
    rw [show memReadU64 sMid.mem ptr = sI.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
        hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
        hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]
  have hInfo0 := hDecInfo (buf + 104) sI0 src sM3 (by rw [hBufO 104 (by decide)]; have : (104 : UInt64).toNat = 104 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 104 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (104 : UInt64).toNat = 104 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
      hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
    hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
    hS_I0.2.2.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.2.2.1
  have hInfo1 := hDecInfo (buf + 160) sI1 mint sI0 (by rw [hBufO 160 (by decide)]; have : (160 : UInt64).toNat = 160 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 160 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (160 : UInt64).toNat = 160 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 272 51 (by decide) (by decide) (by decide) x hx),
      hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 160 51 216 51 (by decide) (by decide) (by decide) x hx)])
    hS_I1.2.2.2.2.1 hS_I1.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.1
    hS_I1.2.2.2.2.2.2.2.2.2.1 hS_I1.2.2.2.2.2.2.2.2.2.2.1
  have hInfo2 := hDecInfo (buf + 216) sI2 dst sI1 (by rw [hBufO 216 (by decide)]; have : (216 : UInt64).toNat = 216 := rfl; omega)
    (fun x hx => by rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 216 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (216 : UInt64).toNat = 216 := rfl; omega),
      hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
    hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
    hS_I2.2.2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.2.2.1
  have hInfo3 := hDecInfo (buf + 272) sI3 pda sI2 (by rw [hBufO 272 (by decide)]; have : (272 : UInt64).toNat = 272 := rfl; omega)
    (fun x hx => hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufO 272 (by decide)] at hx; change _ ≤ _ ∧ _ < buf.toNat + 40 at hin; have : (272 : UInt64).toNat = 272 := rfl; omega))
    hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
    hS_I3.2.2.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.2.2.1
  have hMidCpi : sMid.cpiHandler = hCpi := by
    rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]; exact hCpiSb.trans hCpiEq
  have hMidCid : sMid.callerProgramId = s.callerProgramId := by
    rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]; exact hCidSb
  have hSgNe0 : sbuf + 88 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h; rw [hSbufO 88 (by decide)] at this; change sbuf.toNat + 88 = 0 at this; omega
  have hSLen : (if sbuf + 88 == 0 then (0 : UInt64) else 1) = 1 := by simp [beq_false_of_ne hSgNe0]
  rw [hSLen] at hSys
  obtain ⟨_, _, _, proposedMem, hHandCall, _, _, _, _, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 104) 4 (sbuf + 88) 1 sMid s' hSys
  let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 (sbuf + 88) 1 sMid.callerProgramId sMid.txDataAllocated
  have hInvInfos : inv.infos = [
      ({ infoPtr := buf + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
         dataLen := sM3.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src,
         ownerPtr := AccountView.ownerPtr src, isSigner := sM3.mem (src + ABI.accIsSignerOffset) != 0,
         isWritable := sM3.mem (src + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo),
      { infoPtr := buf + 160, keyPtr := AccountView.keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
        dataLen := sI0.readU64 (mint + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr mint,
        ownerPtr := AccountView.ownerPtr mint, isSigner := sI0.mem (mint + ABI.accIsSignerOffset) != 0,
        isWritable := sI0.mem (mint + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
        dataLen := sI1.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst,
        ownerPtr := AccountView.ownerPtr dst, isSigner := sI1.mem (dst + ABI.accIsSignerOffset) != 0,
        isWritable := sI1.mem (dst + ABI.accIsWritableOffset) != 0 },
      { infoPtr := buf + 272, keyPtr := AccountView.keyPtr pda, lamportsPtr := pda + ABI.accLamportsOffset,
        dataLen := sI2.readU64 (pda + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr pda,
        ownerPtr := AccountView.ownerPtr pda, isSigner := sI2.mem (pda + ABI.accIsSignerOffset) != 0,
        isWritable := sI2.mem (pda + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos sMid.mem (buf + 104) 4 = _
    unfold decodeCpiInfos; rw [hInfo0, show buf + 104 + 56 = buf + 160 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo1, show buf + 160 + 56 = buf + 216 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo2, show buf + 216 + 56 = buf + 272 by rw [u64_add_assoc]; rfl]
    unfold decodeCpiInfos; rw [hInfo3]; rfl
  have hPkAcc : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sMid p = readPubkey s p :=
    fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hMidOutAcc x (by unfold inSpan at hx; omega)
  have h64Acc : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → sMid.readU64 p = s.readU64 p :=
    fun p h1 h2 => readU64_eq_of_memEqRange h2 fun x hx => hMidOutAcc x (by unfold inSpan at hx; omega)
  have h32Acc : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → sMid.readU32 p = s.readU32 p :=
    fun p h1 h2 => readU32_eq_of_memEqRange h2 fun x hx => hMidOutAcc x (by unfold inSpan at hx; omega)
  have hProgSpl : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sMid inv, show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
    have hK := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    exact (hPkAcc _ (by omega) (by omega)).trans hTok
  have hDefOk : defaultCpiHandler sMid.mem inv = (0, proposedMem) := by
    rw [hMidCpi] at hHandCall; exact (hPol.1 sMid.mem inv (Or.inl hProgSpl)).symm.trans hHandCall
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
  have hDstD := dataPtr_toNat_of_lt (a := dst) (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega), hSrcD]; rfl
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; have : (64 : UInt64).toNat = 64 := rfl; omega), hDstD]; rfl
  have hSLam : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
  have hDLam : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
  have hNotSelf : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst) = false := by
    cases heq : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
    · rfl
    · exfalso; apply hSrcNeDst
      have h1 : accKey sMid src = accKey sMid dst := (memEq32_iff_readPubkey sMid _ _).mp heq
      have hKS := keyPtr_toNat_of_lt (a := src) (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
      have hKD := keyPtr_toNat_of_lt (a := dst) (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
      unfold accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1
  have hSsz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hTC := defaultCpiHandler_splTransferChecked_anyNative sMid.mem proposedMem inv _ _ _ _ []
    hProgSpl (by rw [show inv.dataLen = 10 from hS_Ix.2.2.2.2.2.2.2.2.1]; decide)
    (by rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1]; exact hOp12)
    hInvInfos hDefOk hNotSelf
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rcases hSrcDstDisj with h | h <;> omega) (by dsimp only; omega)
    (by dsimp only; rcases hSrcDstDisj with h | h <;> omega)
    (by dsimp only; rcases hSrcDstDisj with h | h <;> omega) (by dsimp only; omega)
  rcases hTC with ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hBalLe, hNoOv, hSrcBalP, hDstBalP, hGenFr, hDel0Fr⟩
  rw [show inv.dataPtr = buf + 328 from hS_Ix.2.2.2.2.2.2.2.1, hAmt] at hBalLe hNoOv hSrcBalP hDstBalP
  have hSrcPre : memReadU64 sMid.mem (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + SPL_TOKEN_AMOUNT_OFF) :=
    h64Acc _ (by omega) (by omega)
  have hDstPre : memReadU64 sMid.mem (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + SPL_TOKEN_AMOUNT_OFF) :=
    h64Acc _ (by omega) (by omega)
  have hWrt64 : ∀ (info : CpiAccountInfo) (acc : AccountView) (idx : Nat), info ∈ inv.infos →
      cpiCalleeIsWritable sMid.mem inv idx info = true → memEq32 sMid.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataPtr = AccountView.dataPtr acc → info.dataLen = 165 →
      ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 + 165 ≤ 2 ^ 64 →
      s'.readU64 (AccountView.dataPtr acc + SPL_TOKEN_AMOUNT_OFF) = memReadU64 proposedMem (AccountView.dataPtr acc + 64) := by
    intro info acc idx hMemI hWI hOwnI hDP hDL hALo hANW
    have hD := dataPtr_toNat_of_lt (a := acc) (by omega)
    have h64 : (AccountView.dataPtr acc + 64).toNat = acc.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD]; rfl
    exact readU64_eq_of_memEqRange (s1 := s') (s2 := { SvmState.empty with mem := proposedMem }) (by change (AccountView.dataPtr acc + 64).toNat + 8 ≤ 2 ^ 64; omega) fun x hx => by
      rw [hMemPost x]
      have hIn : x - info.dataPtr < info.dataLen := by
        rw [hDP, hDL]; unfold inSpan at hx; change (AccountView.dataPtr acc + 64).toNat ≤ _ ∧ _ at hx
        rw [h64] at hx
        have : (8 : UInt64).toNat = 8 := rfl; have : (165 : UInt64).toNat = 165 := rfl
        exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega), hD]; omega)
      rw [cpiAddrWritable_of_owned_data sMid.mem proposedMem inv info x hMemI
        (cpiMetaAllowsWrite_of_calleeWritable sMid.mem inv idx info hWI) hOwnI (by rw [hDL]; decide) hIn]; rfl
  refine ⟨?_, ?_, by rwa [hSrcPre] at hBalLe, by rwa [hDstPre] at hNoOv, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : accOwner sMid src = accKey sMid tokProg := by
      unfold accOwner accKey; rw [← show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
      exact (memEq32_iff_readPubkey sMid _ _).mp hSrcOwn
    have hOS := ownerPtr_toNat_of_lt (a := src) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accOwner accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1.trans hTok
  · have h1 : accOwner sMid dst = accKey sMid tokProg := by
      unfold accOwner accKey; rw [← show inv.progKeyPtr = AccountView.keyPtr tokProg from hS_Ix.2.2.2.2.1]
      exact (memEq32_iff_readPubkey sMid _ _).mp hDstOwn
    have hOD := ownerPtr_toNat_of_lt (a := dst) (by omega); have hKT := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accOwner accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1.trans hTok
  · rw [hWrt64 _ src 0 (by rw [hInvInfos]; simp) hW0 hSrcOwn rfl hSrcSz hSrcOk.1 hSrcOk.2, hSrcBalP, hSrcPre]
  · rw [hWrt64 _ dst 2 (by rw [hInvInfos]; simp) hW2 hDstOwn rfl hDstSz hDstOk.1 hDstOk.2, hDstBalP, hDstPre]
  · intro x hx h1 h2 h3 h4; rw [hMemPost x]; split
    · rw [hGenFr x h1 h2 h3 h4]; exact hMidOutAcc x hx
    · exact hMidOutAcc x hx
  · intro hDel0
    have hS72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
      rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hSrcD]; rfl
    obtain ⟨hOw, hTight⟩ := hDel0Fr ((h32Acc (AccountView.dataPtr src + 72) (by omega) (by omega)).trans hDel0)
    have hOwEq : readPubkey s (AccountView.dataPtr src + 32) = accKey s pda := by
      have h1 : readPubkey sMid (AccountView.dataPtr src + 32) = accKey sMid pda := (memEq32_iff_readPubkey sMid _ _).mp hOw
      have hS32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by
        rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), hSrcD]; rfl
      have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
      unfold accKey at h1; rw [hPkAcc _ (by omega) (by omega), hPkAcc _ (by omega) (by omega)] at h1; exact h1
    exact ⟨hOwEq, fun x hx h1 h2 h3 h4 => by
      rw [hMemPost x]; split
      · rw [hTight x h1 h2 h3 h4]; exact hMidOutAcc x hx
      · exact hMidOutAcc x hx⟩
  · intro hNoSig hCidLen
    have hPdaSig0 : sI2.mem (pda + ABI.accIsSignerOffset) = 0 := by
      have h1 : (pda + ABI.accIsSignerOffset).toNat = pda.toNat + 1 :=
        u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
      exact (hAccI2 _ (by omega)).trans hNoSig
    unfold cpiCalleeIsSigner at hS3
    simp only [hPdaSig0, bne_self_eq_false, Bool.false_or] at hS3
    split at hS3
    · cases hS3
    · split at hS3
      · simp only [Bool.and_eq_true] at hS3
        have hSeeds := hS3.2
        have hCidLen' : sMid.callerProgramId.length = 32 := by rw [hMidCid]; exact hCidLen
        have hNe : ∀ c : UInt64, c.toNat ≤ 96 → sbuf + c ≠ 0 := fun c hc h => by
          have := congrArg UInt64.toNat h; rw [hSbufO c (by omega)] at this; change sbuf.toNat + c.toNat = 0 at this; omega
        have hKsNe : keySeedPtr ≠ 0 := fun h => by
          have := congrArg UInt64.toNat h; change keySeedPtr.toNat = 0 at this; omega
        have hRdSb : ∀ c : UInt64, c.toNat + 8 ≤ 104 → memReadU64 sMid.mem (sbuf + c) = sSbuf.readU64 (sbuf + c) := fun c hc => by
          rw [memReadU64_eq_readU64]
          exact readU64_eq_of_memEqRange (by rw [hSbufO c (by omega)]; omega) fun x hx =>
            hMidOutSbuf x (by unfold inSpan at hx; rw [hSbufO c (by omega)] at hx; omega)
        rcases hPdaBuf with ⟨hTag, hBmp, hA0, hL0, hA1, hL1, hA2, hL2, hSg0, hSg1⟩
        unfold cpiSignedBySeeds cpiSignedBySeedsLoop at hSeeds
        simp only [show ((1 : UInt64) == 0) = false by decide, show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
          beq_false_of_ne (hNe 88 (by decide)), Bool.false_or, show (1 : UInt64).toNat = 1 from rfl,
          cpiSignedBySeedsLoop, show inv.seedsPtr = sbuf + 88 from rfl, show inv.seedsLen = 1 from rfl,
          show inv.callerProgramId = sMid.callerProgramId from rfl] at hSeeds
        have hS0' : memReadU64 sMid.mem (sbuf + 88) = sbuf + 40 := (hRdSb 88 (by decide)).trans hSg0
        have hSL' : memReadU64 sMid.mem (sbuf + 88 + 8) = 3 := by
          rw [u64_add_assoc, show (88 : UInt64) + 8 = 96 from rfl]; exact (hRdSb 96 (by decide)).trans hSg1
        simp only [hS0', hSL', show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
          show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 40 (by decide)),
          Bool.true_and, Bool.false_or, hCidLen', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          show (3 : UInt64).toNat = 3 from rfl] at hSeeds
        have hD0' : memReadU64 sMid.mem (sbuf + 40) = sbuf + 32 := (hRdSb 40 (by decide)).trans hA0
        have hD1' : memReadU64 sMid.mem (sbuf + 40 + 8) = 4 := by
          rw [u64_add_assoc, show (40 : UInt64) + 8 = 48 from rfl]; exact (hRdSb 48 (by decide)).trans hL0
        have hD2' : memReadU64 sMid.mem (sbuf + 40 + 16) = keySeedPtr := by
          rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl]; exact (hRdSb 56 (by decide)).trans hA1
        have hD3' : memReadU64 sMid.mem (sbuf + 40 + 16 + 8) = 32 := by
          rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 8) = 64 from rfl]; exact (hRdSb 64 (by decide)).trans hL1
        have hD4' : memReadU64 sMid.mem (sbuf + 40 + 16 + 16) = sbuf + 36 := by
          rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 16) = 72 from rfl]; exact (hRdSb 72 (by decide)).trans hA2
        have hD5' : memReadU64 sMid.mem (sbuf + 40 + 16 + 16 + 8) = 1 := by
          rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + (16 + 8)) = 80 from rfl]; exact (hRdSb 80 (by decide)).trans hL2
        have hDec : decodeSignerSeedGroup sMid.mem (sbuf + 40) 3 =
            some (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) := by
          simp only [decodeSignerSeedGroup, hD0', hD1', hD2', hD3', hD4', hD5',
            show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
            show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
            show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
            show ((4 : UInt64) != 0) = true by decide, show ((32 : UInt64) != 0) = true by decide,
            show ((1 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 32 (by decide)),
            beq_false_of_ne hKsNe, beq_false_of_ne (hNe 36 (by decide)),
            Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
            show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
          have h32 : (sbuf + 32).toNat = sbuf.toNat + 32 := hSbufO 32 (by decide)
          have hb0 : memReadBytes sMid.mem (sbuf + 32) 4 = u32ToLeBytes tagU32 := by
            rw [memReadBytes_eq_of_mem_eq_c sMid.mem sSbuf.mem (sbuf + 32) 4 (by omega)
              (fun x hx => hMidOutSbuf x (by unfold inSpanNat at hx; omega))]
            exact memReadBytes_u32_c sSbuf (sbuf + 32) tagU32 (by omega) hTag
          have hb1 : memReadBytes sMid.mem keySeedPtr 32 = pubkeyToBytes (readPubkey s keySeedPtr) := by
            rw [memReadBytes_eq_of_mem_eq_c sMid.mem s.mem keySeedPtr 32 hKeySeedOk.2
              (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; omega))]
            exact memReadBytes_pubkey_c s keySeedPtr hKeySeedOk.2
          have hb2 : memReadBytes sMid.mem (sbuf + 36) 1 = [bump] := by
            unfold memReadBytes memReadBytes; rw [hMidOutSbuf (sbuf + 36) (by rw [hSbufO 36 (by decide)]; omega), hBmp]
          rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
        rw [hDec] at hSeeds; dsimp only at hSeeds
        have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
        have hPdaB : memReadBytes sMid.mem (AccountView.keyPtr pda) 32 = pubkeyToBytes (accKey s pda) := by
          rw [memReadBytes_eq_of_mem_eq_c sMid.mem s.mem (AccountView.keyPtr pda) 32 (by omega)
            (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; omega))]
          exact memReadBytes_pubkey_c s (AccountView.keyPtr pda) (by omega)
        rw [hPdaB, hMidCid] at hSeeds; simp only [Bool.or_false] at hSeeds; exact beq_iff_eq.mp hSeeds
      · cases hS3

/-- Pure `SvmState`-level execution spec of `Program.handleClaimReward`. -/
private theorem op21_exec_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sPre sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sPre ACC_MEM_LO specs ixLen)
    (hCpiEq : sPre.cpiHandler = hCpi)
    (hSpLo : 448 ≤ sPre.stackSp.toNat) (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : Program.handleClaimReward ACC_MEM_LO sPre = .ok () sPost) :
    ∃ h7 : 7 ≤ specs.length,
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      (specs[6]'(by omega)).isDup = false ∧
      let dex := accPtr ACC_MEM_LO specs 0
      let mkt := accPtr ACC_MEM_LO specs 1
      let rewAuth := accPtr ACC_MEM_LO specs 2
      let mint := accPtr ACC_MEM_LO specs 3
      let vaultPda := accPtr ACC_MEM_LO specs 4
      let destTok := accPtr ACC_MEM_LO specs 5
      let tokProg := accPtr ACC_MEM_LO specs 6
      let pid := afterAccsPtr ACC_MEM_LO specs + 8 + ixLen
      let dData := AccountView.dataPtr dex
      let mData := AccountView.dataPtr mkt
      sPre.readU8 (rewAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      sPre.readU8 (dex + ABI.accIsWritableOffset) ≠ 0 ∧
      sPre.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
      sPre.readU8 (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧
      sPre.readU8 (destTok + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner sPre dex = readPubkey sPre pid ∧
      sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      sPre.readU32 (dData + 0) = MAGIC_DEX ∧
      accOwner sPre mkt = readPubkey sPre pid ∧
      sPre.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      sPre.readU32 (mData + 0) = MAGIC_MARKET ∧
      accKey sPre dex = readPubkey sPre (mData + MktOff.dex) ∧
      accKey sPre tokProg = splTokenProgId ∧
      accKey sPre mint = readPubkey sPre (dData + DexOff.quoteMint) ∧
      accKey sPre vaultPda = readPubkey sPre (dData + DexOff.vaultPda) ∧
      accKey sPre destTok ≠ accKey sPre vaultPda ∧
      (DexPtrValid dData → MktPtrValid mData →
        (dex.toNat + 88 + DexOff.size.toNat ≤ mkt.toNat ∨ mkt.toNat + 88 + MktOff.size.toNat ≤ dex.toNat) →
        ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ mkt.toNat ∧ mkt.toNat + 88 + MktOff.size.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ vaultPda.toNat ∧ vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ destTok.toNat ∧ destTok.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ 2 ^ 64 →
        ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64 →
        (dex.toNat + 88 + DexOff.size.toNat ≤ vaultPda.toNat ∨ vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dex.toNat) →
        (dex.toNat + 88 + DexOff.size.toNat ≤ destTok.toNat ∨ destTok.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dex.toNat) →
        (dex.toNat + 88 + DexOff.size.toNat ≤ tokProg.toNat ∨ tokProg.toNat + 88 ≤ dex.toNat) →
        (mkt.toNat + 88 + MktOff.size.toNat ≤ vaultPda.toNat ∨ vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ mkt.toNat) →
        (mkt.toNat + 88 + MktOff.size.toNat ≤ destTok.toNat ∨ destTok.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ mkt.toNat) →
        (mkt.toNat + 88 + MktOff.size.toNat ≤ tokProg.toNat ∨ tokProg.toNat + 88 ≤ mkt.toNat) →
        (vaultPda.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ destTok.toNat ∨ destTok.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ vaultPda.toNat) →
        ∃ claimAmt : UInt64,
          0 < claimAmt.toNat ∧
          claimAmt.toNat ≤ (sPre.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
          claimAmt.toNat ≤ (sPre.readU64 (dData + DexOff.totalRewards)).toNat ∧
          claimAmt.toNat ≤ (sPre.readU64 (dData + DexOff.vaultBalance)).toNat ∧
          claimAmt.toNat ≤ (sPre.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
          (sPre.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + claimAmt.toNat < 2 ^ 64 ∧
          accOwner sPre vaultPda = splTokenProgId ∧
          accOwner sPre destTok = splTokenProgId ∧
          sPost.readU64 (mData + MktOff.rewardAccrued) = sPre.readU64 (mData + MktOff.rewardAccrued) - claimAmt ∧
          sPost.readU64 (dData + DexOff.totalRewards) = sPre.readU64 (dData + DexOff.totalRewards) - claimAmt ∧
          sPost.readU64 (dData + DexOff.vaultBalance) = sPre.readU64 (dData + DexOff.vaultBalance) - claimAmt ∧
          sPost.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) =
            sPre.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) - claimAmt ∧
          sPost.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) =
            sPre.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + claimAmt ∧
          (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ inSpan (mData + MktOff.rewardAccrued) 8 x →
            ¬ inSpan (dData + DexOff.totalRewards) 8 x →
            ¬ inSpan (dData + DexOff.vaultBalance) 8 x →
            ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x →
            ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x →
            ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
            ¬ inSpan (destTok + ABI.accLamportsOffset) 8 x →
            sPost.mem x = sPre.mem x) ∧
          (sPre.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
            readPubkey sPre (AccountView.dataPtr vaultPda + 32) = accKey sPre vaultPda ∧
            ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
              ¬ inSpan (mData + MktOff.rewardAccrued) 8 x →
              ¬ inSpan (dData + DexOff.totalRewards) 8 x →
              ¬ inSpan (dData + DexOff.vaultBalance) 8 x →
              ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
              ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x →
              ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
              ¬ inSpan (destTok + ABI.accLamportsOffset) 8 x →
              sPost.mem x = sPre.mem x) ∧
          (sPre.mem (vaultPda + ABI.accIsSignerOffset) = 0 → sPre.callerProgramId.length = 32 →
            pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sPre dex) (sPre.readU8 (dData + DexOff.vaultBump)))
              sPre.callerProgramId = pubkeyToBytes (accKey sPre vaultPda))) := by
  unfold Program.handleClaimReward at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ixSlice, progId⟩, s1, hParse, k1⟩
  obtain ⟨hs1, h7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ := hv.parseStrict7_ok hParse
  subst s1
  have ⟨_, k2⟩ := bind_require_ok k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s2, hSig, k3⟩; rcases (prog_requireSigner_ok_iff _ _ _).mp hSig with ⟨hSigB, _⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s3, hWD, k4⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp hWD with ⟨hWDB, _⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s4, hWM, k5⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp hWM with ⟨hWMB, _⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s5, hWV, k6⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp hWV with ⟨hWVB, _⟩; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s6, hWT, k7⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp hWT with ⟨hWTB, _⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s7, hCD, k8⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCD with ⟨hOD, hLD, hMD, _⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s8, hCM, k9⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCM with ⟨hOM, hLM, hMM, _⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s9, hDM, k10⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDM with ⟨hDexMkt, _⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s10, hVM, k11⟩
  rcases (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hVM with ⟨_, _, _, hTok, hMint, hVpda, _⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s11, hNe, k12⟩; rcases (prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe with ⟨hDestNeVp, _⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨isZ, s12, hPZ, k13⟩; rcases (prog_pubkeyIsZero_ok_iff _ _ _ _).mp hPZ with ⟨_, _⟩; subst s12
  have ⟨_, k14⟩ := bind_require_ok k13
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s13, hRA, k15⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp hRA with ⟨_, _⟩; subst s13
  have k16 := bind_loadU64_ok k15
  have k17 := bind_loadU64_ok k16
  let claimAmt := if (sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) == 0) = true
                  then sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued)
                  else sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  have ⟨hClaimRng, k18⟩ := bind_require_ok k17
  have hClaimPos : 0 < claimAmt.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hClaimRng
    exact UInt64.lt_iff_toNat_lt.mp hClaimRng.1
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, sSub1, hSub1, k19⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, sSub2, hSub2, k20⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, sSub3, hSub3, k21⟩
  have k22 := bind_loadU8_ok k21
  have k23 := bind_loadU8_ok k22
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, sCpi, hCpiCall, k24⟩
  have k25 := bind_loadU64_ok k24
  unfold log64 sysLog64 at k25; cases k25
  have hDstNeV : accKey sPre (accPtr ACC_MEM_LO specs 5) ≠ accKey sPre (accPtr ACC_MEM_LO specs 4) := by
    rw [hVpda]; exact hDestNeVp
  refine ⟨h7, nd0, nd1, nd2, nd3, nd4, nd5, nd6, hSigB, hWDB, hWMB, hWVB, hWTB,
    hOD, hLD, hMD, hOM, hLM, hMM, hDexMkt, hTok, hMint, hVpda, hDstNeV, ?_⟩
  intro hd hm hDisjDM hDexOk hMktOk hVpOk hDtOk hTpOk hDV hDD hDT hMV hMDt hMT hVD
  have hDsz : DexOff.size.toNat = 128 := rfl
  have hMsz : MktOff.size.toNat = 360 := rfl
  have hSsz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  -- Unpack the 3 subU64At steps
  have ⟨hM1, hSp1, _⟩ := subU64At_step hm (by decide) hSub1
  have ⟨hM2, hSp2, _⟩ := subU64At_step hd (by decide) hSub2
  have ⟨hM3, hSp3, _⟩ := subU64At_step hd (by decide) hSub3
  have ⟨hLe1, hEqS1⟩ := (prog_subU64At_ok_iff _ _ _ _ _).mp hSub1
  have ⟨hLe2, hEqS2⟩ := (prog_subU64At_ok_iff _ _ _ _ _).mp hSub2
  have ⟨hLe3, hEqS3⟩ := (prog_subU64At_ok_iff _ _ _ _ _).mp hSub3
  have hR1 : sSub1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) - claimAmt := by
    rw [hEqS1]; exact SvmState.readU64_writeU64_same _ _ _
  have hR2 : sSub2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) =
      sSub1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) - claimAmt := by
    rw [hEqS2]; exact SvmState.readU64_writeU64_same _ _ _
  have hR3 : sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
      sSub2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) - claimAmt := by
    rw [hEqS3]; exact SvmState.readU64_writeU64_same _ _ _
  have hSub3Out : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      sSub3.mem x = sPre.mem x := fun x h1 h2 h3 =>
    (hM3 x h3).trans ((hM2 x h2).trans (hM1 x h1))
  have hSub3Cpi : sSub3.cpiHandler = hCpi := by
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub3 with ⟨_, rfl⟩
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub2 with ⟨_, rfl⟩
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub1 with ⟨_, rfl⟩
    exact hCpiEq
  have hSub3Cid : sSub3.callerProgramId = sPre.callerProgramId := by
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub3 with ⟨_, rfl⟩
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub2 with ⟨_, rfl⟩
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSub1 with ⟨_, rfl⟩
    rfl
  have hSub3Sp : sSub3.stackSp = sPre.stackSp := hSp3.trans (hSp2.trans hSp1)
  have hPD_D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hPD_M := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hPD_V := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
  have hPD_Dt := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
  have hInSub3 : ∀ x : UInt64,
      (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) 8 x →
        (accPtr ACC_MEM_LO specs 1).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.size.toNat) ∧
      (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) 8 x →
        (accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.size.toNat) ∧
      (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
        (accPtr ACC_MEM_LO specs 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.size.toNat) := by
    intro x
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMsz : MktOff.size.toNat = 360 := rfl; have hDsz : DexOff.size.toNat = 128 := rfl
    have hRA : MktOff.rewardAccrued.toNat = 304 := rfl
    have hTR : DexOff.totalRewards.toNat = 120 := rfl; have hVB : DexOff.vaultBalance.toNat = 88 := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · unfold inSpan at h; rw [u64_add_toNat_noWrap (by omega), hPD_M] at h; omega
    · unfold inSpan at h; rw [u64_add_toNat_noWrap (by omega), hPD_D] at h; omega
    · unfold inSpan at h; rw [u64_add_toNat_noWrap (by omega), hPD_D] at h; omega
  have hSub3OnSlot : ∀ (acc : AccountView) (sz : Nat),
      (acc.toNat + 88 + sz ≤ (accPtr ACC_MEM_LO specs 0).toNat ∨ (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.size.toNat ≤ acc.toNat) →
      (acc.toNat + 88 + sz ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨ (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.size.toNat ≤ acc.toNat) →
      ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 + sz → sSub3.mem x = sPre.mem x := by
    intro acc sz hD hM x hx1 hx2
    exact hSub3Out x
      (fun hin => by have := (hInSub3 x).1 hin; rcases hM with h | h <;> omega)
      (fun hin => by have := (hInSub3 x).2.1 hin; rcases hD with h | h <;> omega)
      (fun hin => by have := (hInSub3 x).2.2 hin; rcases hD with h | h <;> omega)
  have hSub3Tok : accKey sSub3 (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    have hKT := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hSub3OnSlot (accPtr ACC_MEM_LO specs 6) 0 (by rcases hDT with h | h <;> omega) (by rcases hMT with h | h <;> omega)
        x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)).trans hTok
  have hSub3Ne : accKey sSub3 (accPtr ACC_MEM_LO specs 4) ≠ accKey sSub3 (accPtr ACC_MEM_LO specs 5) := by
    have hKV := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
    have hKD := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h1 := readPubkey_eq_of_memEqRange (s1 := sSub3) (s2 := sPre) (a := AccountView.keyPtr (accPtr ACC_MEM_LO specs 4))
      (by omega) fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
        (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega)
        x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
    have h2 := readPubkey_eq_of_memEqRange (s1 := sSub3) (s2 := sPre) (a := AccountView.keyPtr (accPtr ACC_MEM_LO specs 5))
      (by omega) fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 5) SPL_TOKEN_SIZE.toNat
        (by rcases hDD with h | h <;> omega) (by rcases hMDt with h | h <;> omega)
        x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
    unfold accKey; rw [h1, h2]; exact Ne.symm hDstNeV
  have hKDex := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hCpiSpec := cpiPolicyAgave_tokenTransferCheckedSigned_ok hPol
    (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3)
    (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) claimAmt
    (sSub3.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.decimals))
    TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
    (sSub3.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump))
    sSub3 sCpi hSub3Cpi (by rw [hSub3Sp]; omega) (by rw [hSub3Sp]; omega)
    hSub3Tok hSub3Ne hVpOk hDtOk hTpOk ⟨hVpOk.1, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨by omega, by omega⟩ hVD hCpiCall
  rcases hCpiSpec with ⟨hOwnV', hOwnDt', hAmtLeV', hNoOvDt', hPostV', hPostDt', hCpiF, hDel0F, hPdaF⟩
  -- Bridge sSub3 reads back to sPre for dex/mkt/vaultPda/destTok
  have hPreV64 : sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + SPL_TOKEN_AMOUNT_OFF) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + SPL_TOKEN_AMOUNT_OFF) := by
    have hP64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 88 + 64 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hPD_V]; rfl
    exact readU64_eq_of_memEqRange (by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat + 8 ≤ 2 ^ 64; omega)
      fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
        (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
        (by unfold inSpan at hx; change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat ≤ _ ∧ _ at hx; omega)
        (by unfold inSpan at hx; change _ ∧ x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat + (8 : UInt64).toNat at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hPreDt64 : sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + SPL_TOKEN_AMOUNT_OFF) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + SPL_TOKEN_AMOUNT_OFF) := by
    have hP64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 + 64 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hPD_Dt]; rfl
    exact readU64_eq_of_memEqRange (by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat + 8 ≤ 2 ^ 64; omega)
      fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 5) SPL_TOKEN_SIZE.toNat
        (by rcases hDD with h | h <;> omega) (by rcases hMDt with h | h <;> omega) x
        (by unfold inSpan at hx; change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat ≤ _ ∧ _ at hx; omega)
        (by unfold inSpan at hx; change _ ∧ x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat + (8 : UInt64).toNat at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hPreOwnV : accOwner sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId := by
    have hOV := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      (hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
        (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
        (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)).symm).trans hOwnV'
  have hPreOwnDt : accOwner sPre (accPtr ACC_MEM_LO specs 5) = splTokenProgId := by
    have hODt := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      (hSub3OnSlot (accPtr ACC_MEM_LO specs 5) SPL_TOKEN_SIZE.toNat
        (by rcases hDD with h | h <;> omega) (by rcases hMDt with h | h <;> omega) x
        (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)).symm).trans hOwnDt'
  have hSub2TR : sSub1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) :=
    readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hM1 x (fun hin => by have h1 := (hInSub3 x).1 hin; have h2 := (hInSub3 x).2.1 hx; rcases hDisjDM with h | h <;> omega)
  have hSub3VB : sSub2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) := by
    have hVB_NW := (hd.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)).2.1
    exact (readU64_eq_of_memEqRange hVB_NW fun x hx => hM2 x (fun hin => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hTR : DexOff.totalRewards.toNat = 120 := rfl; have hVB : DexOff.vaultBalance.toNat = 88 := rfl
      unfold inSpan at hx hin
      rw [u64_add_toNat_noWrap (by omega), hPD_D] at hx hin; omega)).trans
      (readU64_eq_of_memEqRange hVB_NW fun x hx => hM1 x (fun hin => by
        have h1 := (hInSub3 x).1 hin; have h2 := (hInSub3 x).2.2 hx; rcases hDisjDM with h | h <;> omega))
  -- Show sCpi agrees with sSub3 on dex and mkt (since vaultPda & destTok are disjoint from dex & mkt!)
  have hCpiOnSlot : ∀ (acc : AccountView) (sz : Nat),
      ACC_MEM_LO.toNat ≤ acc.toNat →
      (acc.toNat + 88 + sz ≤ (accPtr ACC_MEM_LO specs 4).toNat ∨ (accPtr ACC_MEM_LO specs 4).toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ acc.toNat) →
      (acc.toNat + 88 + sz ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨ (accPtr ACC_MEM_LO specs 5).toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ acc.toNat) →
      ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 + sz → sCpi.mem x = sSub3.mem x := by
    intro acc sz hLo hV hDt x hx1 hx2
    have h64 : (64 : UInt64).toNat = 64 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    exact hCpiF x (by omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD_V] at hin; rcases hV with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD_Dt] at hin; rcases hDt with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hV with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hDt with h | h <;> omega)
  have hPostRA : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) - claimAmt := by
    have hRA_NW := (hm.off_noWrap (off := MktOff.rewardAccrued) (w := 8) (by decide) (by decide)).2.1
    have hCpiEqSub3 : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) =
        sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) :=
      readU64_eq_of_memEqRange hRA_NW fun x hx =>
        hCpiOnSlot (accPtr ACC_MEM_LO specs 1) MktOff.size.toNat hMktOk.1 hMV hMDt x
          (by have := (hInSub3 x).1 hx; omega) (by have := (hInSub3 x).1 hx; omega)
    have h3Eq1 : sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) =
        sSub1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) :=
      (readU64_eq_of_memEqRange hRA_NW fun x hx => hM3 x (fun hin => by
        have h1 := (hInSub3 x).1 hx; have h2 := (hInSub3 x).2.2 hin; rcases hDisjDM with h | h <;> omega)).trans
      (readU64_eq_of_memEqRange hRA_NW fun x hx => hM2 x (fun hin => by
        have h1 := (hInSub3 x).1 hx; have h2 := (hInSub3 x).2.1 hin; rcases hDisjDM with h | h <;> omega))
    rw [hCpiEqSub3, h3Eq1, hR1]
  have hPostTR : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) - claimAmt := by
    have hTR_NW := (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
    have hCpiEqSub3 : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) =
        sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) :=
      readU64_eq_of_memEqRange hTR_NW fun x hx =>
        hCpiOnSlot (accPtr ACC_MEM_LO specs 0) DexOff.size.toNat hDexOk.1 hDV hDD x
          (by have := (hInSub3 x).2.1 hx; omega) (by have := (hInSub3 x).2.1 hx; omega)
    have h3Eq2 : sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) =
        sSub2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) :=
      readU64_eq_of_memEqRange hTR_NW fun x hx => hM3 x (fun hin => by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hTR : DexOff.totalRewards.toNat = 120 := rfl; have hVB : DexOff.vaultBalance.toNat = 88 := rfl
        unfold inSpan at hx hin
        rw [u64_add_toNat_noWrap (by omega), hPD_D] at hx hin; omega)
    rw [hCpiEqSub3, h3Eq2, hR2, hSub2TR]
  have hPostVB : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) - claimAmt := by
    have hVB_NW := (hd.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)).2.1
    have hCpiEqSub3 : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
        sSub3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) :=
      readU64_eq_of_memEqRange hVB_NW fun x hx =>
        hCpiOnSlot (accPtr ACC_MEM_LO specs 0) DexOff.size.toNat hDexOk.1 hDV hDD x
          (by have := (hInSub3 x).2.2 hx; omega) (by have := (hInSub3 x).2.2 hx; omega)
    rw [hCpiEqSub3, hR3, hSub3VB]
  refine ⟨claimAmt, hClaimPos, hLe1, by rwa [hSub2TR] at hLe2, by rwa [hSub3VB] at hLe3,
    by rwa [hPreV64] at hAmtLeV', by rwa [hPreDt64] at hNoOvDt', hPreOwnV, hPreOwnDt,
    hPostRA, hPostTR, hPostVB, by rwa [hPreV64] at hPostV', by rwa [hPreDt64] at hPostDt',
    fun x hx h1 h2 h3 h4 h5 h6 h7' => (hCpiF x hx h4 h5 h6 h7').trans (hSub3Out x h1 h2 h3),
    fun hDel0 => ?_, fun hNoSig hCidLen => ?_⟩
  · have hDelSub3 : sSub3.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 72) = 0 := by
      have hP72 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 72).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 88 + 72 := by
        rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hPD_V]; rfl
      exact (readU32_eq_of_memEqRange (by omega) fun x hx =>
        hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
          (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
          (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)).trans hDel0
    obtain ⟨hAuthSub3, hTight⟩ := hDel0F hDelSub3
    have hP32 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 32).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 88 + 32 := by
      rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), hPD_V]; rfl
    have hKV := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
    have hAuthPre : readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 32) =
        accKey sPre (accPtr ACC_MEM_LO specs 4) := by
      have h1 := readPubkey_eq_of_memEqRange (s1 := sSub3) (s2 := sPre) (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 32)
        (by omega) fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
          (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
          (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
      have h2 := readPubkey_eq_of_memEqRange (s1 := sSub3) (s2 := sPre) (a := AccountView.keyPtr (accPtr ACC_MEM_LO specs 4))
        (by omega) fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
          (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
          (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
      exact h1.symm.trans (hAuthSub3.trans h2)
    exact ⟨hAuthPre, fun x hx h1 h2 h3 h4 h5 h6 h7' => (hTight x hx h4 h5 h6 h7').trans (hSub3Out x h1 h2 h3)⟩
  · have hNoSigSub3 : sSub3.mem (accPtr ACC_MEM_LO specs 4 + ABI.accIsSignerOffset) = 0 := by
      have hS1 : (accPtr ACC_MEM_LO specs 4 + ABI.accIsSignerOffset).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 1 :=
        u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
      exact (hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
        (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) _ (by omega) (by omega)).trans hNoSig
    have hPda := hPdaF hNoSigSub3 (by rw [hSub3Cid]; exact hCidLen)
    have hBmpEq : sSub3.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump) =
        sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump) := by
      have h5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 93 := by
        rw [u64_add_toNat_noWrap (by have : DexOff.vaultBump.toNat = 5 := rfl; omega), hPD_D]; rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact hSub3Out _
        (fun hin => by have := (hInSub3 _).1 hin; rcases hDisjDM with h | h <;> omega)
        (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.totalRewards.toNat = 120 := rfl; omega), hPD_D] at hin; have : DexOff.totalRewards.toNat = 120 := rfl; omega)
        (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega), hPD_D] at hin; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
    have hDexKeyEq : readPubkey sSub3 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) =
        accKey sPre (accPtr ACC_MEM_LO specs 0) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => hSub3Out x
        (fun hin => by have := (hInSub3 x).1 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; rcases hDisjDM with h | h <;> omega)
        (fun hin => by have := (hInSub3 x).2.1 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
        (fun hin => by have := (hInSub3 x).2.2 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
    have hVpKeyEq : accKey sSub3 (accPtr ACC_MEM_LO specs 4) = accKey sPre (accPtr ACC_MEM_LO specs 4) := by
      have hKV := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hSub3OnSlot (accPtr ACC_MEM_LO specs 4) SPL_TOKEN_SIZE.toNat
        (by rcases hDV with h | h <;> omega) (by rcases hMV with h | h <;> omega) x
        (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
    rw [hSub3Cid, hBmpEq, hDexKeyEq, hVpKeyEq] at hPda; exact hPda

/-- Chain-level post-state facts for Op 21 (`handleClaimReward`), factored out of
    `op21_claimReward_summary` to keep proof terms compact and fast. -/
private theorem op21_post_facts
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hVaultNoSig : df.vaultPdaKey ∉ signers)
    (hVaultUnique : ∀ (otherKey : Pubkey) (otherBump : UInt8),
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
        pubkeyToBytes df.vaultPdaKey → otherKey = df.dexKey)
    (hOk : Program.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ (k0 k1 k4 k5 : Pubkey) (amt : Nat),
      (∃ a, c.accts k0 = some a ∧ a.owner = df.percProgId ∧ a.data.size = DexOff.size.toNat ∧ acctMagic a = MAGIC_DEX) ∧
      (∃ a, c.accts k1 = some a ∧ a.owner = df.percProgId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET) ∧
      (c.acctOrEmpty k4).owner = splTokenProgId ∧
      (c.acctOrEmpty k5).owner = splTokenProgId ∧
      (∀ k, k ≠ k0 → k ≠ k1 → k ≠ k4 → k ≠ k5 →
        ¬ (c.accts k = none ∧ metaIsWritable metas k = true) →
        (commitTx c metas signers sPost).accts k = c.accts k) ∧
      (∀ k a', k ≠ k0 → k ≠ k1 → k ≠ k4 → k ≠ k5 →
        c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) ∧
      (∀ dAcct, c.accts k0 = some dAcct →
        k4 = acctDexVaultPda dAcct ∧
        ∃ dAcct', (commitTx c metas signers sPost).accts k0 = some dAcct' ∧
          dAcct'.owner = dAcct.owner ∧ dAcct'.data.size = dAcct.data.size ∧
          (∀ i : Nat, (i < 88 ∨ (96 ≤ i ∧ i < 120)) → byteArrayRead dAcct'.data i = byteArrayRead dAcct.data i) ∧
          amt ≤ (acctDexTotalRewards dAcct).toNat ∧ amt ≤ (acctDexVaultBalance dAcct).toNat ∧
          (acctDexTotalRewards dAcct').toNat + amt = (acctDexTotalRewards dAcct).toNat ∧
          (acctDexVaultBalance dAcct').toNat + amt = (acctDexVaultBalance dAcct).toNat) ∧
      (∀ mAcct, c.accts k1 = some mAcct →
        ∃ mAcct', (commitTx c metas signers sPost).accts k1 = some mAcct' ∧
          mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧
          (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i)) ∧
      (∀ a', (commitTx c metas signers sPost).accts k4 = some a' → a'.owner = splTokenProgId) ∧
      (∀ a', (commitTx c metas signers sPost).accts k5 = some a' → a'.owner = splTokenProgId) ∧
      (∀ vAcct, c.accts k4 = some vAcct → vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 →
        ∃ vAcct', (commitTx c metas signers sPost).accts k4 = some vAcct' ∧
          vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧
          vAcct'.splOwner = vAcct.splOwner ∧ vAcct'.splDelegateOpt = 0 ∧
          amt ≤ vAcct.splAmount.toNat ∧ vAcct'.splAmount.toNat + amt = vAcct.splAmount.toNat) ∧
      (∀ vAcct, c.accts k5 = some vAcct → vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 →
        ∃ vAcct', (commitTx c metas signers sPost).accts k5 = some vAcct' ∧
          vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧
          vAcct'.splOwner = vAcct.splOwner ∧ vAcct'.splDelegateOpt = 0 ∧
          vAcct'.splAmount.toNat = vAcct.splAmount.toNat + amt) ∧
      (k4 = df.vaultPdaKey → k0 = df.dexKey) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hExec := op21_exec_spec hPol hv rfl (by change 448 ≤ STACK_MEM_HI.toNat; decide) (Nat.le_refl _) hOk
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hM7 : 7 ≤ metas.length := by obtain ⟨h7, _⟩ := hExec; omega
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [hSL]; omega)).isDup = false := hExec.2.1
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.1
  have hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.2.1
  have hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.2.2.1
  have hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.2.2.2.1
  have hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.2.2.2.2.1
  have hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [hSL]; omega)).isDup = false := hExec.2.2.2.2.2.2.2.1
  have hR := hExec.2.2.2.2.2.2.2.2
  have hWDB : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hR.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hWMB : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hR.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hWVB : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hR.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hWTB : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 := by
    have h := hR.2.2.2.2.1; rw [serializeTxWithCpi_readU8] at h; exact h
  have hPid : readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hOwnD : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId := hR.2.2.2.2.2.1.trans hPid
  have hOwnM : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) = df.percProgId := hR.2.2.2.2.2.2.2.2.1.trans hPid
  have hLiveD := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwnD hR.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.1
  have hLiveM := liveKind_of_slot_check hB (j := 1) (by omega) hnd1 (by decide) hOwnM hR.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.1
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 hWDB
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1 hWMB
  have hWrt4 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4 hWVB
  have hWrt5 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 5) (by omega) hnd5 hWTB
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6) (by omega) hnd6
  have hSz0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = 128 := dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hnd0 hR.2.2.2.2.2.2.1
  have hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 360 := dataSize_eq_of_slot_readU64 hB (j := 1) (by omega) hnd1 hR.2.2.2.2.2.2.2.2.2.1
  -- Extract SPL size = 165 for slots 4 and 5 (via `hI4`/`hI5` + `hR.2.2.2...`)
  have hAccSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hSsz : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hDsz : DexOff.size.toNat = 128 := rfl
  have hMsz : MktOff.size.toNat = 360 := rfl
  have hSlotDisj : ∀ (a b : Nat) (ha : a < metas.length) (hb : b < metas.length) (hne : a ≠ b)
      (hnda : ((txAccSpecs c metas signers)[a]'(by rw [hSL]; exact ha)).isDup = false)
      (hndb : ((txAccSpecs c metas signers)[b]'(by rw [hSL]; exact hb)).isDup = false)
      (sa sb : Nat), sa ≤ (c.acctOrEmpty (metas[a]'ha).key).data.size + 10240 →
      sb ≤ (c.acctOrEmpty (metas[b]'hb).key).data.size + 10240 →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat + 88 + sa ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b).toNat + 88 + sb ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat := by
    intro a b ha hb hne hnda hndb sa sb hsa hsb
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB ha hb hne hnda hndb
    rcases hD with hL | hR'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
  have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  have hBody := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    ⟨by have := hI0.1; omega, by have := hI0.2.1; omega⟩
    ⟨by have := hI1.1; omega, by have := hI1.2.1; omega⟩
    (hSlotDisj 0 1 (by omega) (by omega) (by decide) hnd0 hnd1 128 360 (by omega) (by omega))
    ⟨hI0.1, by have := hI0.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩
    ⟨hI4.1, by have := hI4.2.1; omega⟩ ⟨hI5.1, by have := hI5.2.1; omega⟩
    ⟨hI6.1, by have := hI6.2.1; omega⟩
    (hSlotDisj 0 4 (by omega) (by omega) (by decide) hnd0 hnd4 128 165 (by omega) (by omega))
    (hSlotDisj 0 5 (by omega) (by omega) (by decide) hnd0 hnd5 128 165 (by omega) (by omega))
    (by have h := hSlotDisj 0 6 (by omega) (by omega) (by decide) hnd0 hnd6 128 0 (by omega) (by omega); rcases h with hL | hR' <;> omega)
    (hSlotDisj 1 4 (by omega) (by omega) (by decide) hnd1 hnd4 360 165 (by omega) (by omega))
    (hSlotDisj 1 5 (by omega) (by omega) (by decide) hnd1 hnd5 360 165 (by omega) (by omega))
    (by have h := hSlotDisj 1 6 (by omega) (by omega) (by decide) hnd1 hnd6 360 0 (by omega) (by omega); rcases h with hL | hR' <;> omega)
    (hSlotDisj 4 5 (by omega) (by omega) (by decide) hnd4 hnd5 165 165 (by omega) (by omega))
  have hVpR := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let claimAmt := hBody.choose
  have hB0 := hBody.choose_spec
  have hLeTR := hB0.2.2.1
  have hLeVB := hB0.2.2.2.1
  have hAmtLeV := hB0.2.2.2.2.1
  have hNoOvDt := hB0.2.2.2.2.2.1
  have hOV := hB0.2.2.2.2.2.2.1
  have hODt := hB0.2.2.2.2.2.2.2.1
  have hPostTR := hB0.2.2.2.2.2.2.2.2.2.1
  have hPostVB := hB0.2.2.2.2.2.2.2.2.2.2.1
  have hPostV := hB0.2.2.2.2.2.2.2.2.2.2.2.1
  have hPostDt := hB0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := hB0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDel0F := hB0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPdaF := hB0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hExec hR hB0
  -- Distinct keys among slots 0, 1, 4, 5
  have hOwnV_chain : (c.acctOrEmpty (metas[4]'(by omega)).key).owner = splTokenProgId := by
    rw [serializeTxWithCpi_accOwner] at hOV; unfold accOwner at hOV; rw [hI4.2.2.2.2.1] at hOV; exact hOV
  have hOwnDt_chain : (c.acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId := by
    rw [serializeTxWithCpi_accOwner] at hODt; unfold accOwner at hODt; rw [hI5.2.2.2.2.1] at hODt; exact hODt
  have hOwnLenRange : ∀ (p x : UInt64), p.toNat + 88 ≤ 2 ^ 64 → inSlotOwnerDataLen p x →
      (p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨ (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88) := by
    intro p x hp hx
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h80n : (80 : UInt64).toNat = 80 := rfl
    have h40 := u64_add_toNat_noWrap (a := p) (b := 40) (by omega)
    have h80 := u64_add_toNat_noWrap (a := p) (b := 80) (by omega)
    rcases hx with h1 | h2
    · unfold inSpanNat at h1; rw [h40] at h1; exact Or.inl (by omega)
    · unfold inSpanNat at h2; rw [h80] at h2; exact Or.inr (by omega)
  -- Dirty-slot memory agreement for any key outside `{slot0, slot1, slot4, slot5}`
  have hOtherAgree : ∀ k, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key →
      k ≠ (metas[4]'(by omega)).key → k ≠ (metas[5]'(by omega)).key →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty k).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro k hk0 hk1 hk4 hk5 j hj hkj hndj x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hkj]; exact inSpanNat_hdrData_sub_inSlotFull (by rw [← hkj]; exact hIj.2.1) hx
    have hj0 : j ≠ 0 := fun h => hk0 (by rw [← hkj]; simp [h])
    have hj1 : j ≠ 1 := fun h => hk1 (by rw [← hkj]; simp [h])
    have hj4 : j ≠ 4 := fun h => hk4 (by rw [← hkj]; simp [h])
    have hj5 : j ≠ 5 := fun h => hk5 (by rw [← hkj]; simp [h])
    have hDisjIn : ∀ (i : Nat) (hi : i < metas.length) (hne : i ≠ j)
        (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false),
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x := fun i hi hne hndi hin =>
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hi hj hne hndi hndj hInj hin
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hOut := hF x (inSlotFull_ge_accLo hIj.1 hInj)
      (fun hin => hDisjIn 1 (by omega) (Ne.symm hj1) hnd1 (dataField_inSlotFull hI1.2.1 (by rw [hSz1]; decide) hin))
      (fun hin => hDisjIn 0 (by omega) (Ne.symm hj0) hnd0 (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin))
      (fun hin => hDisjIn 0 (by omega) (Ne.symm hj0) hnd0 (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin))
      (fun hin => hDisjIn 4 (by omega) (Ne.symm hj4) hnd4 (by
        unfold inSpan at hin; unfold inSlotFull inSpanNat
        rw [u64_add_toNat_noWrap (by have := hI4.2.1; omega), hPD4] at hin; omega))
      (fun hin => hDisjIn 5 (by omega) (Ne.symm hj5) hnd5 (by
        unfold inSpan at hin; unfold inSlotFull inSpanNat
        rw [u64_add_toNat_noWrap (by have := hI5.2.1; omega), hPD5] at hin; omega))
      (fun hin => hDisjIn 4 (by omega) (Ne.symm hj4) hnd4 (lamports_inSlotFull hI4.2.1 hin))
      (fun hin => hDisjIn 5 (by omega) (Ne.symm hj5) hnd5 (lamports_inSlotFull hI5.2.1 hin))
    rw [hOut, serializeTxWithCpi_mem]
  have hOtherNoneSz0 : ∀ k a', k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key →
      k ≠ (metas[4]'(by omega)).key → k ≠ (metas[5]'(by omega)).key →
      c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 :=
    fun k a' h0 h1 h4 h5 hNone hPost =>
      commitTx_none_size_zero_of_len_agree c metas signers ix df.percProgId sPost k hB hNone
        (fun j hj hkj hndj x hx => by
          have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
          exact hOtherAgree k h0 h1 h4 h5 j hj hkj hndj x (inSpanNat_len_sub_hdrData (by rw [← hkj]; exact hIj.2.1) hx)) hPost
  -- Helper: post-state readbacks for dex (slot 0), mkt (slot 1), vaultPda (slot 4), destTok (slot 5)
  have hSlotMemAgree : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false),
      ∀ (x : UInt64), inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
        (c.acctOrEmpty (metas[i]'hi).key).data.size x →
      (i ≠ 1 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rewardAccrued) 8 x) ∧
      (i ≠ 0 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) 8 x) ∧
      (i ≠ 0 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x) ∧
      (i ≠ 4 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 64) 65 x) ∧
      (i ≠ 5 → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) 8 x) ∧
      (i ≠ 4 → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accLamportsOffset) 8 x) ∧
      (i ≠ 5 → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accLamportsOffset) 8 x) := by
    intro i hi hndi x hx
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    refine ⟨fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 1) (j := i) (by omega) hi (Ne.symm hne) hnd1 hndi hx (dataField_inSlotFull hI1.2.1 (by rw [hSz1]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := i) (by omega) hi (Ne.symm hne) hnd0 hndi hx (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := i) (by omega) hi (Ne.symm hne) hnd0 hndi hx (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 4) (j := i) (by omega) hi (Ne.symm hne) hnd4 hndi hx (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have := hI4.2.1; omega), hPD4] at hin; omega),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := i) (by omega) hi (Ne.symm hne) hnd5 hndi hx (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have := hI5.2.1; omega), hPD5] at hin; omega),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 4) (j := i) (by omega) hi (Ne.symm hne) hnd4 hndi hx (lamports_inSlotFull hI4.2.1 hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := i) (by omega) hi (Ne.symm hne) hnd5 hndi hx (lamports_inSlotFull hI5.2.1 hin)⟩
  -- Post-state of dex (slot 0)
  have hDexPost : ∀ dAcct, c.accts (metas[0]'(by omega)).key = some dAcct →
      ∃ dAcct', (commitTx c metas signers sPost).accts (metas[0]'(by omega)).key = some dAcct' ∧
        dAcct'.owner = dAcct.owner ∧ dAcct'.data.size = dAcct.data.size ∧
        (∀ i : Nat, (i < 88 ∨ (96 ≤ i ∧ i < 120)) → byteArrayRead dAcct'.data i = byteArrayRead dAcct.data i) ∧
        (claimAmt.toNat ≤ (acctDexTotalRewards dAcct).toNat ∧ claimAmt.toNat ≤ (acctDexVaultBalance dAcct).toNat ∧
          (acctDexTotalRewards dAcct').toNat + claimAmt.toNat = (acctDexTotalRewards dAcct).toNat ∧
          (acctDexVaultBalance dAcct').toNat + claimAmt.toNat = (acctDexVaultBalance dAcct).toNat) := by
    intro dAcct hOld
    have hOr : c.acctOrEmpty (metas[0]'(by omega)).key = dAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNW0 := hI0.2.1
    have h88n : DexOff.vaultBalance.toNat = 88 := rfl; have h120n : DexOff.totalRewards.toNat = 120 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hVBp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + 88 := by
      rw [u64_add_toNat_noWrap (by omega), hPD0]; omega
    have hTRp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + 120 := by
      rw [u64_add_toNat_noWrap (by omega), hPD0]; omega
    have hMeta0 : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hIn0 := inSlotHeaderOrData_sub_inSlotFull hNW0 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
      have hDisj := hSlotMemAgree 0 (by omega) hnd0 x hIn0
      have hRng := hOwnLenRange _ x (by omega) hx
      rw [hF x (inSlotFull_ge_accLo hI0.1 hIn0) (hDisj.1 (by decide))
        (fun hin => by unfold inSpan at hin; rw [hTRp] at hin; rcases hRng with h1 | h2 <;> omega)
        (fun hin => by unfold inSpan at hin; rw [hVBp] at hin; rcases hRng with h1 | h2 <;> omega)
        (hDisj.2.2.2.1 (by decide)) (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)),
        serializeTxWithCpi_mem]
    obtain ⟨dAcct', hCommit, hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[0]'(by omega)).key dAcct hB hOld
        0 (by omega) rfl hnd0 hWrt0 (fun x hx => hMeta0 x (Or.inl hx)) (fun x hx => hMeta0 x (Or.inr hx))
    have hPreTR : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) =
        acctDexTotalRewards dAcct := by
      rw [serializeTxWithCpi_readU64]
      have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := 120) (by omega)
      rw [hOr] at h; exact h
    have hPreVB : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        acctDexVaultBalance dAcct := by
      rw [serializeTxWithCpi_readU64]
      have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := 88) (by omega)
      rw [hOr] at h; exact h
    have hLeTR' : claimAmt.toNat ≤ (acctDexTotalRewards dAcct).toNat := by rw [← hPreTR]; exact hLeTR
    have hLeVB' : claimAmt.toNat ≤ (acctDexVaultBalance dAcct).toNat := by rw [← hPreVB]; exact hLeVB
    have hPostTR' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) =
        acctDexTotalRewards dAcct - claimAmt := by rw [← hPreTR]; exact hPostTR
    have hPostVB' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) =
        acctDexVaultBalance dAcct - claimAmt := by rw [← hPreVB]; exact hPostVB
    refine ⟨dAcct', hCommit, hOwn', hSz', fun i hiOut => ?_, hLeTR', hLeVB', ?_, ?_⟩
    · by_cases hi : i < dAcct.data.size
      · rw [hByte' i hi]
        have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hOr] at hNW0; omega), hPD0]
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
            (c.acctOrEmpty (metas[0]'(by omega)).key).data.size
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i) := by
          unfold inSlotFull inSpanNat; rw [hAi, hOr]; omega
        have hDisj := hSlotMemAgree 0 (by omega) hnd0 _ hIn0
        rw [hF _ (inSlotFull_ge_accLo hI0.1 hIn0) (hDisj.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [hAi, hTRp] at hin; omega)
          (fun hin => by unfold inSpan at hin; rw [hAi, hVBp] at hin; omega)
          (hDisj.2.2.2.1 (by decide)) (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)),
          serializeTxWithCpi_mem]
        have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
      · unfold byteArrayRead; have hi' : ¬ (i < dAcct'.data.size) := by rw [hSz']; exact hi
        simp only [hi, hi', ↓reduceDIte]
    · have h := hU64' 120 (by rw [← hOr, hSz0]; decide)
      change acctDexTotalRewards dAcct' = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) at h
      rw [h, hPostTR', u64_sub_toNat_noWrap hLeTR']; omega
    · have h := hU64' 88 (by rw [← hOr, hSz0]; decide)
      change acctDexVaultBalance dAcct' = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) at h
      rw [h, hPostVB', u64_sub_toNat_noWrap hLeVB']; omega
  -- Post-state of mkt (slot 1): ONLY MktOff.rewardAccrued (`[304..312)`) changes!
  have hMktPost : ∀ mAcct, c.accts (metas[1]'(by omega)).key = some mAcct →
      ∃ mAcct', (commitTx c metas signers sPost).accts (metas[1]'(by omega)).key = some mAcct' ∧
        mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧
        (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i) := by
    intro mAcct hOld
    have hOr : c.acctOrEmpty (metas[1]'(by omega)).key = mAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNW1 := hI1.2.1
    have h304n : MktOff.rewardAccrued.toNat = 304 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hRAp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rewardAccrued).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 + 304 := by
      rw [u64_add_toNat_noWrap (by omega), hPD1]; omega
    have hMeta1 : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hIn1 := inSlotHeaderOrData_sub_inSlotFull hNW1 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
      have hDisj := hSlotMemAgree 1 (by omega) hnd1 x hIn1
      have hRng := hOwnLenRange _ x (by omega) hx
      rw [hF x (inSlotFull_ge_accLo hI1.1 hIn1)
        (fun hin => by unfold inSpan at hin; rw [hRAp] at hin; rcases hRng with h1 | h2 <;> omega)
        (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide)) (hDisj.2.2.2.1 (by decide))
        (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)),
        serializeTxWithCpi_mem]
    obtain ⟨mAcct', hCommit, hOwn', hSz', _, hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[1]'(by omega)).key mAcct hB hOld
        1 (by omega) rfl hnd1 hWrt1 (fun x hx => hMeta1 x (Or.inl hx)) (fun x hx => hMeta1 x (Or.inr hx))
    refine ⟨mAcct', hCommit, hOwn', hSz', fun i hiOut => ?_⟩
    by_cases hi : i < mAcct.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat i).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hOr] at hNW1; omega), hPD1]
      have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
          (c.acctOrEmpty (metas[1]'(by omega)).key).data.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat i) := by
        unfold inSlotFull inSpanNat; rw [hAi, hOr]; omega
      have hDisj := hSlotMemAgree 1 (by omega) hnd1 _ hIn1
      rw [hF _ (inSlotFull_ge_accLo hI1.1 hIn1)
        (fun hin => by unfold inSpan at hin; rw [hAi, hRAp] at hin; omega)
        (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide)) (hDisj.2.2.2.1 (by decide))
        (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)),
        serializeTxWithCpi_mem]
      have hb := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
    · unfold byteArrayRead; have hi' : ¬ (i < mAcct'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  -- Post-state of SPL slots 4 & 5: owner stays `splTokenProgId ≠ df.percProgId`!
  have hSplOwnerPost : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false)
      (hWrti : metaIsWritable metas (metas[i]'hi).key = true)
      (hCase : i = 4 ∨ i = 5) {a' : ChainAcct},
      (commitTx c metas signers sPost).accts (metas[i]'hi).key = some a' →
      a'.owner = splTokenProgId := by
    intro i hi hndi hWrti hCase a' hPost
    have hCommit := commitTx_writable_at_slot c metas signers sPost hWrti hi rfl hndi
    rw [hCommit] at hPost; cases hPost
    rw [readChainAcctFromSlot_owner]
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hNWi := hIi.2.1
    have hOwnP := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
    have hOwnEq : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) =
        readPubkey (serializeTx c metas signers ix df.percProgId)
          (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) := by
      apply readPubkey_eq_of_memEqRange (by omega); intro x hx
      have hIn : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
        inSlotHeaderOrData_sub_inSlotFull hNWi (inSlotOwnerDataLen_sub_inSlotHeaderOrData (Or.inl (by
          unfold inSpan at hx; unfold inSpanNat
          have h40n : (40 : UInt64).toNat = 40 := rfl
          have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := 40) (by omega)
          rw [h40]; rw [hOwnP] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)))
      have hDisj := hSlotMemAgree i hi hndi x hIn
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h72n : ABI.accLamportsOffset.toNat = 72 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h64n : (64 : UInt64).toNat = 64 := rfl
      have h65n : (65 : UInt64).toNat = 65 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      rcases hCase with rfl | rfl
      · rw [hF x (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide))
          (hDisj.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hx hin; rw [hOwnP] at hx; rw [u64_add_toNat_noWrap (by omega), hPD4] at hin; omega)
          (hDisj.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hx hin; rw [hOwnP] at hx; rw [u64_add_toNat_noWrap (by omega)] at hin; omega)
          (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]
      · rw [hF x (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide))
          (hDisj.2.2.1 (by decide)) (hDisj.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hx hin; rw [hOwnP] at hx; rw [u64_add_toNat_noWrap (by omega), hPD5] at hin; omega)
          (hDisj.2.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hx hin; rw [hOwnP] at hx; rw [u64_add_toNat_noWrap (by omega)] at hin; omega),
          serializeTxWithCpi_mem]
    rw [hOwnEq, hIi.2.2.2.2.1]
    rcases hCase with rfl | rfl
    · exact hOwnV_chain
    · exact hOwnDt_chain
  -- Helper: SPL slot 4/5 post-state readback when `c.accts (metas[i]).key = some vAcct` and `vAcct.isInitSplTokenV1`
  have hSplSlotPost : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false)
      (hWrti : metaIsWritable metas (metas[i]'hi).key = true)
      (vAcct : ChainAcct), c.accts (metas[i]'hi).key = some vAcct →
      vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 →
      (i = 4 ∨ i = 5) →
      ∃ vAcct', (commitTx c metas signers sPost).accts (metas[i]'hi).key = some vAcct' ∧
        vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧
        vAcct'.splOwner = vAcct.splOwner ∧ vAcct'.splDelegateOpt = 0 ∧
        vAcct'.splAmount = splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) := by
    intro i hi hndi hWrti vAcct hOld hInit hDel0 hCase
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hOr : c.acctOrEmpty (metas[i]'hi).key = vAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNWi := hIi.2.1
    have hPDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
    have h72n : ABI.accLamportsOffset.toNat = 72 := rfl; have h64n : (64 : UInt64).toNat = 64 := rfl
    have h65n : (65 : UInt64).toNat = 65 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have hMetaI : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx => by
      have hIn := inSlotHeaderOrData_sub_inSlotFull hNWi (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
      have hDisj := hSlotMemAgree i hi hndi x hIn
      have hRng := hOwnLenRange _ x (by omega) hx
      rcases hCase with rfl | rfl
      · rw [hF x (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD4] at hin; rcases hRng with h1 | h2 <;> omega)
          (hDisj.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hRng with h1 | h2 <;> omega)
          (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]
      · rw [hF x (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide))
          (hDisj.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD5] at hin; rcases hRng with h1 | h2 <;> omega)
          (hDisj.2.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hRng with h1 | h2 <;> omega),
          serializeTxWithCpi_mem]
    obtain ⟨vAcct', hCommit, hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[i]'hi).key vAcct hB hOld
        i hi rfl hndi hWrti (fun x hx => hMetaI x (Or.inl hx)) (fun x hx => hMetaI x (Or.inr hx))
    have hNonAmt : ∀ o : Nat, o < 165 → (o < 64 ∨ 72 ≤ o) → byteArrayRead vAcct'.data o = byteArrayRead vAcct.data o := by
      intro o ho hNA
      rw [hByte' o (by rw [hInit.2.1]; exact ho)]
      have hAo : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + UInt64.ofNat o).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + o := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hOr, hInit.2.1] at hNWi; omega), hPDi]
      have hIn : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
          (c.acctOrEmpty (metas[i]'hi).key).data.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + UInt64.ofNat o) := by
        unfold inSlotFull inSpanNat; rw [hAo, hOr, hInit.2.1]; omega
      have hDisj := hSlotMemAgree i hi hndi _ hIn
      have hb := hIi.2.2.2.2.2.2.2.2.2 o (by rw [hOr, hInit.2.1]; exact ho); rw [hOr] at hb
      rcases hCase with rfl | rfl
      · have hDelS : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 72) = 0 := by
          rw [serializeTxWithCpi_readU32]
          have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4 (off := 72) (by rw [hOr, hInit.2.1]; decide)
          rw [hOr] at h; exact h.trans hDel0
        obtain ⟨_, hTight⟩ := hDel0F hDelS
        rw [hTight _ (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD4, hAo] at hin; omega)
          (hDisj.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hAo] at hin; omega)
          (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]; exact hb
      · rw [hF _ (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide))
          (hDisj.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD5, hAo] at hin; omega)
          (hDisj.2.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hAo] at hin; omega),
          serializeTxWithCpi_mem]; exact hb
    refine ⟨vAcct', hCommit,
      ⟨hOwn'.trans hInit.1, hSz'.trans hInit.2.1, (hNonAmt 108 (by decide) (Or.inr (by decide))).trans hInit.2.2⟩,
      Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by simpa using hNonAmt j (by omega) (Or.inl (by omega)),
      Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hNonAmt (32 + j) (by omega) (Or.inl (by omega)),
      (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hNonAmt (72 + j) (by omega) (Or.inr (by omega))).trans hDel0, ?_⟩
    unfold ChainAcct.splAmount splBalance SPL_TOKEN_AMOUNT_OFF
    exact hU64' 64 (by rw [hInit.2.1]; decide)
  refine ⟨(metas[0]'(by omega)).key, (metas[1]'(by omega)).key, (metas[4]'(by omega)).key, (metas[5]'(by omega)).key,
    claimAmt.toNat, hLiveD, hLiveM, hOwnV_chain, hOwnDt_chain,
    fun k h0 h1 h4 h5 hNotN => commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB hNotN (hOtherAgree k h0 h1 h4 h5),
    hOtherNoneSz0, fun dAcct hOld => ?_, hMktPost,
    fun _ hPost => hSplOwnerPost 4 (by omega) hnd4 hWrt4 (Or.inl rfl) hPost,
    fun _ hPost => hSplOwnerPost 5 (by omega) hnd5 hWrt5 (Or.inr rfl) hPost,
    fun vAcct hOld hInit hDel => ?_, fun vAcct hOld hInit hDel => ?_, fun hKey4 => ?_⟩
  · refine ⟨?_, hDexPost dAcct hOld⟩
    have hVpR' := hVpR; unfold accKey at hVpR'
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hVpR'
    have hOr0 : c.acctOrEmpty (metas[0]'(by omega)).key = dAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hR0 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
      (off := DexOff.vaultPda.toNat) (by rw [hSz0]; decide)
    rw [hOr0] at hR0; exact hI4.2.2.2.1.symm.trans (hVpR'.trans hR0)
  · obtain ⟨v', hv', hInit', hVm', hVo', hDel', hBal'⟩ := hSplSlotPost 4 (by omega) hnd4 hWrt4 vAcct hOld hInit hDel (Or.inl rfl)
    have hPreV : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + SPL_TOKEN_AMOUNT_OFF) = vAcct.splAmount := by
      rw [serializeTxWithCpi_readU64]
      have hOr4 : c.acctOrEmpty (metas[4]'(by omega)).key = vAcct := by unfold Chain.acctOrEmpty; rw [hOld]
      have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4 (off := 64)
        (by rw [hOr4, hInit.2.1]; decide)
      rw [hOr4] at h; exact h
    have hLeV' : claimAmt.toNat ≤ vAcct.splAmount.toNat := by rw [← hPreV]; exact hAmtLeV
    have hPostV' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + SPL_TOKEN_AMOUNT_OFF) =
        vAcct.splAmount - claimAmt := by rw [← hPreV]; exact hPostV
    refine ⟨v', hv', hInit', hVm', hVo', hDel', hLeV', ?_⟩
    rw [hBal']; unfold splBalance; rw [hPostV', u64_sub_toNat_noWrap hLeV']; omega
  · obtain ⟨v', hv', hInit', hVm', hVo', hDel', hBal'⟩ := hSplSlotPost 5 (by omega) hnd5 hWrt5 vAcct hOld hInit hDel (Or.inr rfl)
    have hPreDt : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + SPL_TOKEN_AMOUNT_OFF) = vAcct.splAmount := by
      rw [serializeTxWithCpi_readU64]
      have hOr5 : c.acctOrEmpty (metas[5]'(by omega)).key = vAcct := by unfold Chain.acctOrEmpty; rw [hOld]
      have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 5) (by omega) hnd5 (off := 64)
        (by rw [hOr5, hInit.2.1]; decide)
      rw [hOr5] at h; exact h
    have hNoOv' : vAcct.splAmount.toNat + claimAmt.toNat < 2 ^ 64 := by rw [← hPreDt]; exact hNoOvDt
    have hPostDt' : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + SPL_TOKEN_AMOUNT_OFF) =
        vAcct.splAmount + claimAmt := by rw [← hPreDt]; exact hPostDt
    refine ⟨v', hv', hInit', hVm', hVo', hDel', ?_⟩
    rw [hBal']; unfold splBalance; rw [hPostDt', u64_add_toNat_noWrap hNoOv']
  · have hNoSig4 : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accIsSignerOffset) = 0 := by
      rw [serializeTxWithCpi_mem]
      exact Classical.byContradiction fun hNz => hVaultNoSig (hKey4 ▸ hI4.2.2.2.2.2.2.2.1.mp hNz)
    have hCidEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).callerProgramId = pubkeyToBytes df.percProgId := rfl
    have hDer := hPdaF hNoSig4 (by rw [hCidEq]; rfl)
    rw [hCidEq] at hDer
    have hK0 : accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = (metas[0]'(by omega)).key := by
      unfold accKey; rw [serializeTxWithCpi_readPubkey]; exact hI0.2.2.2.1
    have hK4 : accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = df.vaultPdaKey := by
      unfold accKey; rw [serializeTxWithCpi_readPubkey, hI4.2.2.2.1, hKey4]
    rw [hK0, hK4] at hDer
    exact hVaultUnique _ _ hDer

/-- **Op 21 (`handleClaimReward`) Chain Step Summary**:
    `rewAuth`-signed transfer of `claimAmt ≤ mkt.rewardAccrued` from `vaultPda` to `destTok`
    under ANY `CpiPolicyAgave` handler. Decrements `mkt.rewardAccrued`, `dex.totalRewards`,
    `dex.vaultBalance`, and `vaultTok.splAmount` in lockstep (preserving 4-bucket solvency
    `C + I + R + F = V ≤ T_actual` for BOTH native and non-native SPL vaults, and blocking
    rogue-DEX vault debits via off-curve `hVaultNoSig` + `hVaultUnique`!). -/
noncomputable def op21_claimReward_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hVaultNoSig : df.vaultPdaKey ∉ signers)
    (hVaultUnique : ∀ (otherKey : Pubkey) (otherBump : UInt8),
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
        pubkeyToBytes df.vaultPdaKey → otherKey = df.dexKey)
    (hOk : Program.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers := by
  have hFacts := op21_post_facts df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk
  suffices ∀ (k0 k1 k4 k5 : Pubkey) (amt : Nat),
      (∃ a, c.accts k0 = some a ∧ a.owner = df.percProgId ∧ a.data.size = DexOff.size.toNat ∧ acctMagic a = MAGIC_DEX) ∧
      (∃ a, c.accts k1 = some a ∧ a.owner = df.percProgId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET) ∧
      (c.acctOrEmpty k4).owner = splTokenProgId ∧
      (c.acctOrEmpty k5).owner = splTokenProgId ∧
      (∀ k, k ≠ k0 → k ≠ k1 → k ≠ k4 → k ≠ k5 →
        ¬ (c.accts k = none ∧ metaIsWritable metas k = true) →
        (commitTx c metas signers sPost).accts k = c.accts k) ∧
      (∀ k a', k ≠ k0 → k ≠ k1 → k ≠ k4 → k ≠ k5 →
        c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) ∧
      (∀ dAcct, c.accts k0 = some dAcct →
        k4 = acctDexVaultPda dAcct ∧
        ∃ dAcct', (commitTx c metas signers sPost).accts k0 = some dAcct' ∧
          dAcct'.owner = dAcct.owner ∧ dAcct'.data.size = dAcct.data.size ∧
          (∀ i : Nat, (i < 88 ∨ (96 ≤ i ∧ i < 120)) → byteArrayRead dAcct'.data i = byteArrayRead dAcct.data i) ∧
          amt ≤ (acctDexTotalRewards dAcct).toNat ∧ amt ≤ (acctDexVaultBalance dAcct).toNat ∧
          (acctDexTotalRewards dAcct').toNat + amt = (acctDexTotalRewards dAcct).toNat ∧
          (acctDexVaultBalance dAcct').toNat + amt = (acctDexVaultBalance dAcct).toNat) ∧
      (∀ mAcct, c.accts k1 = some mAcct →
        ∃ mAcct', (commitTx c metas signers sPost).accts k1 = some mAcct' ∧
          mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧
          (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i)) ∧
      (∀ a', (commitTx c metas signers sPost).accts k4 = some a' → a'.owner = splTokenProgId) ∧
      (∀ a', (commitTx c metas signers sPost).accts k5 = some a' → a'.owner = splTokenProgId) ∧
      (∀ vAcct, c.accts k4 = some vAcct → vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 →
        ∃ vAcct', (commitTx c metas signers sPost).accts k4 = some vAcct' ∧
          vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧
          vAcct'.splOwner = vAcct.splOwner ∧ vAcct'.splDelegateOpt = 0 ∧
          amt ≤ vAcct.splAmount.toNat ∧ vAcct'.splAmount.toNat + amt = vAcct.splAmount.toNat) ∧
      (∀ vAcct, c.accts k5 = some vAcct → vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 →
        ∃ vAcct', (commitTx c metas signers sPost).accts k5 = some vAcct' ∧
          vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧
          vAcct'.splOwner = vAcct.splOwner ∧ vAcct'.splDelegateOpt = 0 ∧
          vAcct'.splAmount.toNat = vAcct.splAmount.toNat + amt) ∧
      (k4 = df.vaultPdaKey → k0 = df.dexKey) →
      Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers from
    this hFacts.choose hFacts.choose_spec.choose hFacts.choose_spec.choose_spec.choose
      hFacts.choose_spec.choose_spec.choose_spec.choose hFacts.choose_spec.choose_spec.choose_spec.choose_spec.choose
      hFacts.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  intro k0 k1 k4 k5 amt hF0
  have hLiveD := hF0.1
  have hLiveM := hF0.2.1
  have hOwnV := hF0.2.2.1
  have hOwnDt := hF0.2.2.2.1
  have hUntouched := hF0.2.2.2.2.1
  have hOtherNoneSz0 := hF0.2.2.2.2.2.1
  have hDexPost := hF0.2.2.2.2.2.2.1
  have hMktPost := hF0.2.2.2.2.2.2.2.1
  have hSplOwn4 := hF0.2.2.2.2.2.2.2.2.1
  have hSplOwn5 := hF0.2.2.2.2.2.2.2.2.2.1
  have hSpl4Post := hF0.2.2.2.2.2.2.2.2.2.2.1
  have hSpl5Post := hF0.2.2.2.2.2.2.2.2.2.2.2.1
  have hNoRogue := hF0.2.2.2.2.2.2.2.2.2.2.2.2
  have hOtherSome : ∀ k a, k ≠ k0 → k ≠ k1 → k ≠ k4 → k ≠ k5 →
      c.accts k = some a → (commitTx c metas signers sPost).accts k = some a := fun k a h0 h1 h4 h5 hOld =>
    (hUntouched k h0 h1 h4 h5 (fun h => by rw [hOld] at h; cases h.1)).trans hOld
  have hPercNe45 : ∀ k a, c.accts k = some a → a.owner = df.percProgId → k ≠ k4 ∧ k ≠ k5 := fun k a hk hO => by
    have hOr : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [hk]
    exact ⟨fun hEq => df.percProgNeSpl (by rw [← hO, ← hOr, hEq]; exact hOwnV),
           fun hEq => df.percProgNeSpl (by rw [← hO, ← hOr, hEq]; exact hOwnDt)⟩
  have hPercNe01 : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_DEX → acctMagic a ≠ MAGIC_MARKET →
      k ≠ k0 ∧ k ≠ k1 := fun k a hk hND hNM =>
    ⟨fun hEq => by rw [hEq] at hk; obtain ⟨d0, hd0, _, _, hMD0⟩ := hLiveD; rw [hd0] at hk; exact hND ((Option.some.inj hk) ▸ hMD0),
     fun hEq => by rw [hEq] at hk; obtain ⟨m0, hm0, _, _, hMM0⟩ := hLiveM; rw [hm0] at hk; exact hNM ((Option.some.inj hk) ▸ hMM0)⟩
  have hMktFieldEq : ∀ m1 m2 : ChainAcct,
      (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead m2.data i = byteArrayRead m1.data i) →
      acctMagic m2 = acctMagic m1 ∧ acctMktInsurance m2 = acctMktInsurance m1 ∧
      acctMktTotalInsShares m2 = acctMktTotalInsShares m1 ∧ acctMktRealizedPool m2 = acctMktRealizedPool m1 ∧
      acctMktTotalPosPnl m2 = acctMktTotalPosPnl m1 ∧ acctMktDeficitMode m2 = acctMktDeficitMode m1 ∧
      acctMktOiLong m2 = acctMktOiLong m1 ∧ acctMktOiShort m2 = acctMktOiShort m1 ∧
      acctMktRawBasisLong m2 = acctMktRawBasisLong m1 ∧ acctMktRawBasisShort m2 = acctMktRawBasisShort m1 ∧
      acctMktAdlLong m2 = acctMktAdlLong m1 ∧ acctMktAdlShort m2 = acctMktAdlShort m1 := fun m1 m2 hB' =>
    ⟨Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB' (0 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (184 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (200 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (176 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (192 + j) (Or.inl (by omega)),
     hB' 5 (Or.inl (by decide)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (208 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (216 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (224 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (232 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (240 + j) (Or.inl (by omega)),
     Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (248 + j) (Or.inl (by omega))⟩
  have hInsPostEq : ∀ rKey rAcct, (commitTx c metas signers sPost).accts rKey = some rAcct →
      isLiveInsAcct df.percProgId rAcct → c.accts rKey = some rAcct := by
    intro rKey rAcct hr2 hLiveR
    have hNe4 : rKey ≠ k4 := fun hEq => df.percProgNeSpl (hLiveR.1.symm.trans (hSplOwn4 rAcct (hEq ▸ hr2)))
    have hNe5 : rKey ≠ k5 := fun hEq => df.percProgNeSpl (hLiveR.1.symm.trans (hSplOwn5 rAcct (hEq ▸ hr2)))
    have hNe0 : rKey ≠ k0 := fun hEq => by
      obtain ⟨d0, hd0, _, _, hMD0⟩ := hLiveD
      obtain ⟨_, d0', hd0', _, _, hB0, _⟩ := hDexPost d0 hd0
      rw [hEq, hd0'] at hr2; cases hr2
      have hMag : acctMagic rAcct = MAGIC_DEX :=
        (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB0 (0 + j) (Or.inl (by omega))).trans hMD0
      rw [hLiveR.2.2] at hMag; exact magic_ins_ne_dex hMag
    have hNe1 : rKey ≠ k1 := fun hEq => by
      obtain ⟨m0, hm0, _, _, hMM0⟩ := hLiveM
      obtain ⟨m0', hm0', _, _, hB1⟩ := hMktPost m0 hm0
      rw [hEq, hm0'] at hr2; cases hr2
      have hMag := (hMktFieldEq m0 rAcct hB1).1.trans hMM0
      rw [hLiveR.2.2] at hMag; exact magic_mkt_ne_ins hMag.symm
    cases hr1 : c.accts rKey with
    | none => have := hLiveR.2.1; rw [hOtherNoneSz0 rKey rAcct hNe0 hNe1 hNe4 hNe5 hr1 hr2] at this; cases this
    | some a1 => rw [hOtherSome rKey a1 hNe0 hNe1 hNe4 hNe5 hr1] at hr2; cases hr2; exact rfl
  have hMktPostCases : ∀ mKey m2, (commitTx c metas signers sPost).accts mKey = some m2 →
      isLiveMktAcct df.percProgId m2 →
      (mKey = k1 ∧ ∃ m1, c.accts mKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
        (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead m2.data i = byteArrayRead m1.data i)) ∨
      c.accts mKey = some m2 := by
    intro mKey m2 hm2 hLiveM2
    have hNe4 : mKey ≠ k4 := fun hEq => df.percProgNeSpl (hLiveM2.1.symm.trans (hSplOwn4 m2 (hEq ▸ hm2)))
    have hNe5 : mKey ≠ k5 := fun hEq => df.percProgNeSpl (hLiveM2.1.symm.trans (hSplOwn5 m2 (hEq ▸ hm2)))
    have hNe0 : mKey ≠ k0 := fun hEq => by
      obtain ⟨d0, hd0, _, _, hMD0⟩ := hLiveD
      obtain ⟨_, d0', hd0', _, _, hB0, _⟩ := hDexPost d0 hd0
      rw [hEq, hd0'] at hm2; cases hm2
      have hMag : acctMagic m2 = MAGIC_DEX :=
        (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB0 (0 + j) (Or.inl (by omega))).trans hMD0
      rw [hLiveM2.2.2] at hMag; exact magic_mkt_ne_dex hMag
    by_cases hEq1 : mKey = k1
    · obtain ⟨m1, hm1, hO1, hS1, hM1⟩ := hLiveM
      obtain ⟨m1', hm1', _, _, hB1⟩ := hMktPost m1 hm1
      rw [hEq1, hm1'] at hm2; cases hm2
      exact Or.inl ⟨hEq1, m1, hEq1 ▸ hm1, ⟨hO1, hS1, hM1⟩, hB1⟩
    · cases hm1 : c.accts mKey with
      | none => have := hLiveM2.2.1; rw [hOtherNoneSz0 mKey m2 hNe0 hEq1 hNe4 hNe5 hm1 hm2] at this; cases this
      | some a1 => rw [hOtherSome mKey a1 hNe0 hEq1 hNe4 hNe5 hm1] at hm2; cases hm2; exact Or.inr rfl
  exact
  { dexConservedPres := fun hCon => by
      rcases hCon with ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩
      have ⟨hdNe4, hdNe5⟩ := hPercNe45 _ d hd hlive.1
      have hdNe1 : df.dexKey ≠ k1 := fun hEq => by
        obtain ⟨m0, hm0, _, _, hMM0⟩ := hLiveM; rw [hEq, hm0] at hd; cases hd
        exact magic_mkt_ne_dex (hMM0.symm.trans hlive.2.2)
      have hvNe0 : df.vaultTokKey ≠ k0 := fun hEq => by
        obtain ⟨d0, hd0, hOD0, _, _⟩ := hLiveD; rw [hEq, hd0] at hv'; cases hv'
        exact df.percProgNeSpl (hOD0.symm.trans hinit.1)
      have hvNe1 : df.vaultTokKey ≠ k1 := fun hEq => by
        obtain ⟨m0, hm0, hOM0, _, _⟩ := hLiveM; rw [hEq, hm0] at hv'; cases hv'
        exact df.percProgNeSpl (hOM0.symm.trans hinit.1)
      by_cases hDexEq : df.dexKey = k0
      · obtain ⟨hK4Vp, d', hd', hDO, hDS, hDB, hAmtTR, hAmtVB, hTREq, hVBEq⟩ := hDexPost d (hDexEq ▸ hd)
        rw [← hDexEq] at hd'
        have hLiveD' : isLiveDexAcct df.percProgId d' :=
          ⟨hDO.trans hlive.1, hDS.trans hlive.2.1,
           (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hDB (0 + j) (Or.inl (by omega))).trans hlive.2.2⟩
        have hQm' : acctDexQuoteMint d' = df.quoteMintKey :=
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hDB (8 + j) (Or.inl (by omega))).trans hm
        have hVp' : acctDexVaultPda d' = df.vaultPdaKey :=
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hDB (40 + j) (Or.inl (by omega))).trans hp
        have h4' : acctDexFourBuckets d' = (acctDexVaultBalance d').toNat := by
          have hC : acctDexTotalCapital d' = acctDexTotalCapital d :=
            Spec.byteArrayReadU64_eq_of_bytes fun j hj => hDB (96 + j) (Or.inr (by omega))
          have hI : acctDexTotalInsurance d' = acctDexTotalInsurance d :=
            Spec.byteArrayReadU64_eq_of_bytes fun j hj => hDB (104 + j) (Or.inr (by omega))
          have hRes : acctDexTotalResidual d' = acctDexTotalResidual d :=
            Spec.byteArrayReadU64_eq_of_bytes fun j hj => hDB (112 + j) (Or.inr (by omega))
          unfold acctDexFourBuckets at h4 ⊢; rw [hC, hI, hRes]; omega
        have hVtEq4 : df.vaultTokKey = k4 := by rw [hVt, ← hp, ← hK4Vp]
        obtain ⟨v', hv'', hInit', hVm', hVo', hDel', hAmtV, hBalEq⟩ := hSpl4Post v (hVtEq4 ▸ hv') hinit hdel
        rw [← hVtEq4] at hv''
        exact ⟨hVt, d', v', hd', hLiveD', hQm', hVp', h4', hv'', hInit', hVm'.trans hvm, hVo'.trans hvo, hDel', by omega⟩
      · have hdPost : (commitTx c metas signers sPost).accts df.dexKey = some d :=
          hOtherSome df.dexKey d hDexEq hdNe1 hdNe4 hdNe5 hd
        by_cases hVt4 : df.vaultTokKey = k4
        · exact absurd (hNoRogue (hVt4.symm.trans hVt)).symm hDexEq
        · by_cases hVt5 : df.vaultTokKey = k5
          · obtain ⟨v', hv'', hInit', hVm', hVo', hDel', hBalEq⟩ := hSpl5Post v (hVt5 ▸ hv') hinit hdel
            rw [← hVt5] at hv''
            exact ⟨hVt, d, v', hdPost, hlive, hm, hp, h4, hv'', hInit', hVm'.trans hvm, hVo'.trans hvo, hDel', by omega⟩
          · exact ⟨hVt, d, v, hdPost, hlive, hm, hp, h4,
              hOtherSome df.vaultTokKey v hvNe0 hvNe1 hVt4 hVt5 hv', hinit, hvm, hvo, hdel, hle⟩
    receiptsBoundedPres := fun hAll mKey =>
      SharePool.receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey rAcct hr2 hR => hInsPostEq rKey rAcct hr2 hR.1)
        (fun mAcct2 hm2 hLiveM2 => by
          rcases hMktPostCases mKey mAcct2 hm2 hLiveM2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
          · exact ⟨m1, hm1, hL1, by rw [(hMktFieldEq m1 mAcct2 hB1).2.2.1]; exact Nat.le_refl _⟩
          · exact ⟨mAcct2, hm1, hLiveM2, Nat.le_refl _⟩)
        (fun mAcct hm1 hLiveOrCl => by
          by_cases hEq1 : mKey = k1
          · obtain ⟨mAcct', hm2, hO', hS', hB1⟩ := hMktPost mAcct (hEq1 ▸ hm1)
            rw [← hEq1] at hm2
            exact ⟨mAcct', hm2, hLiveOrCl.elim
              (fun hL => Or.inl ⟨hO'.trans hL.1, hS'.trans hL.2.1, (hMktFieldEq mAcct mAcct' hB1).1.trans hL.2.2⟩)
              (fun hC => Or.inr ⟨hO'.trans hC.1, by rw [hS']; exact hC.2.1, (hMktFieldEq mAcct mAcct' hB1).1.trans hC.2.2⟩)⟩
          · have ⟨hNe4, hNe5⟩ := hPercNe45 mKey mAcct hm1 (hLiveOrCl.elim (fun h => h.1) (fun h => h.1))
            have hNe0 : mKey ≠ k0 := fun hEq => by
              obtain ⟨d0, hd0, _, _, hMD0⟩ := hLiveD; rw [hEq, hd0] at hm1; cases hm1
              rcases hLiveOrCl with hL | hC
              · exact magic_mkt_ne_dex (hL.2.2.symm.trans hMD0)
              · exact magic_dex_ne_closed (hMD0.symm.trans hC.2.2)
            exact ⟨mAcct, hOtherSome mKey mAcct hNe0 hEq1 hNe4 hNe5 hm1, hLiveOrCl⟩)
    dirtyKeys := fun k => k = k0 ∨ k = k1 ∨ k = k4 ∨ k = k5 ∨ (c.accts k = none ∧ metaIsWritable metas k = true)
    untouchedPres := fun k hk =>
      hUntouched k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
        (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun h => hk (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      by_cases hEq0 : df.dexKey = k0
      · obtain ⟨_, d', hd', hO', hS', hB0, _⟩ := hDexPost a1 (hEq0 ▸ h1)
        rw [← hEq0] at hd'; rw [hd'] at h2; cases h2
        exact ⟨⟨hO'.trans hLive1.1, hS'.trans hLive1.2.1,
          (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB0 (0 + j) (Or.inl (by omega))).trans hLive1.2.2⟩,
          fun i hF => hB0 i (Or.inl (by unfold DexBirthFrozenOff at hF; omega))⟩
      · have ⟨hNe4, hNe5⟩ := hPercNe45 _ a1 h1 hLive1.1
        have hNe1 : df.dexKey ≠ k1 := fun hEq => by
          obtain ⟨m0, hm0, _, _, hMM0⟩ := hLiveM; rw [hEq, hm0] at h1; cases h1
          exact magic_mkt_ne_dex (hMM0.symm.trans hLive1.2.2)
        rw [hOtherSome _ a1 hEq0 hNe1 hNe4 hNe5 h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ hLive2 i hF => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact hB1 i (by unfold MktBirthFrozenOff at hF; omega)
      · rw [hm1] at h1; cases h1; rfl
    closedAbsorbing := fun k a1 h1 hCl => by
      have ⟨hNe4, hNe5⟩ := hPercNe45 k a1 h1 hCl.1
      have ⟨hNe0, hNe1⟩ := hPercNe01 k a1 h1 (by rw [hCl.2.2]; exact Ne.symm magic_dex_ne_closed)
        (by rw [hCl.2.2]; exact Ne.symm magic_mkt_ne_closed)
      exact ⟨a1, hOtherSome k a1 hNe0 hNe1 hNe4 hNe5 h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive _ => by
      have ⟨hNe4, hNe5⟩ := hPercNe45 pKey a1 h1 hLive.1
      have ⟨hNe0, hNe1⟩ := hPercNe01 pKey a1 h1 (by rw [hLive.2.2]; exact magic_pfl_ne_dex)
        (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)
      exact ⟨a1, hOtherSome pKey a1 hNe0 hNe1 hNe4 hNe5 h1, hLive, rfl, rfl, rfl⟩
    insOwnerGated := fun rKey a1 h1 hLive _ => by
      have ⟨hNe4, hNe5⟩ := hPercNe45 rKey a1 h1 hLive.1
      have ⟨hNe0, hNe1⟩ := hPercNe01 rKey a1 h1 (by rw [hLive.2.2]; exact magic_ins_ne_dex)
        (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_ins)
      exact ⟨a1, hOtherSome rKey a1 hNe0 hNe1 hNe4 hNe5 h1, hLive, rfl, rfl, rfl⟩
    insNavMonotone := fun mKey a1 a2 _ h1 h2 _ hLive2 _ _ => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        have hF := hMktFieldEq a1 a2 hB1; rw [hF.2.1, hF.2.2.1]; exact Nat.le_refl _
      · rw [hm1] at h1; cases h1; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        have hF := hMktFieldEq a1 a2 hB1
        rw [hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2]
        exact hNb hL1
      · rw [hm1] at h1; cases h1; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        have hF := hMktFieldEq a1 a2 hB1
        rw [hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2]
        exact hAdl hL1
      · rw [hm1] at h1; cases h1; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ _ _ => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        have hF := hMktFieldEq a1 a2 hB1
        refine ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, ?_⟩
        unfold MktValueEvent.valid MktValueEvent.zero; dsimp only
        rw [hF.2.2.2.1, hF.2.2.2.2.1]; exact ⟨(fun h => by cases h), by omega⟩
      · rw [hm1] at h1; cases h1
        exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
      have ⟨hNe4, hNe5⟩ := hPercNe45 pKey a1 h1 hLive.1
      have ⟨hNe0, hNe1⟩ := hPercNe01 pKey a1 h1 (by rw [hLive.2.2]; exact magic_pfl_ne_dex)
        (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)
      exact ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 hNe0 hNe1 hNe4 hNe5 h1, hLive, hLive, hDex, hOwn,
        rfl, rfl, allLegsBytesEq_refl a1⟩⟩ }

/-- **Op 21 (`handleClaimReward`) Market Lifecycle Companion**:
    Every live market stays live (only `rewardAccrued` `[312..320)` is modified on slot 1)
    and `deficitMode` (`+5`) is untouched. -/
theorem op21_mktLifecycle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hVaultNoSig : df.vaultPdaKey ∉ signers)
    (hVaultUnique : ∀ (otherKey : Pubkey) (otherBump : UInt8),
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT otherKey otherBump) (pubkeyToBytes df.percProgId) =
        pubkeyToBytes df.vaultPdaKey → otherKey = df.dexKey)
    (hOk : Program.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2) ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ (op21_claimReward_summary df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk).settleRecords,
        r.mktKey = m ∧ 0 < r.shortfall) := by
  obtain ⟨k0, k1, k4, k5, _, hLiveD, hLiveM, hOwnV, hOwnDt, hUntouched, hOtherNoneSz0, _, hMktPost, hSplOwn4, hSplOwn5, _⟩ :=
    op21_post_facts df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk
  have hMktNe045 : ∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      m ≠ k0 ∧ m ≠ k4 ∧ m ≠ k5 := fun m a1 h1 hL1 => by
    have hOr : c.acctOrEmpty m = a1 := by unfold Chain.acctOrEmpty; rw [h1]
    refine ⟨fun hEq => by subst hEq; obtain ⟨d0, hd0, _, _, hMagD⟩ := hLiveD; rw [h1] at hd0; cases hd0; exact magic_mkt_ne_dex (hL1.2.2.symm.trans hMagD),
            fun hEq => by subst hEq; rw [hOr, hL1.1] at hOwnV; exact df.percProgNeSpl hOwnV,
            fun hEq => by subst hEq; rw [hOr, hL1.1] at hOwnDt; exact df.percProgNeSpl hOwnDt⟩
  refine ⟨fun m a2 h1 h2 hL2 => ?_, fun m a1 h1 hL1 => ?_, fun m a1 a2 h1 h2 hL1 _ hD1 hD2 => False.elim ?_⟩
  · have hNe0 : m ≠ k0 := fun hEq => by subst hEq; obtain ⟨d0, hd0, _⟩ := hLiveD; rw [h1] at hd0; cases hd0
    have hNe1 : m ≠ k1 := fun hEq => by subst hEq; obtain ⟨m0, hm0, _⟩ := hLiveM; rw [h1] at hm0; cases hm0
    have hNe4 : m ≠ k4 := fun hEq => by subst hEq; exact df.percProgNeSpl (hL2.1.symm.trans (hSplOwn4 a2 h2))
    have hNe5 : m ≠ k5 := fun hEq => by subst hEq; exact df.percProgNeSpl (hL2.1.symm.trans (hSplOwn5 a2 h2))
    have hSz := hOtherNoneSz0 m a2 hNe0 hNe1 hNe4 hNe5 h1 h2; have := hL2.2.1; rw [hSz] at this; cases this
  · by_cases hEq : m = k1
    · subst hEq
      obtain ⟨m2, hm2, hO, hS, hB1⟩ := hMktPost a1 h1
      have hMag2 : acctMagic m2 = MAGIC_MARKET :=
        (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB1 (0 + j) (Or.inl (by omega))).trans hL1.2.2
      exact ⟨m2, hm2, Or.inl ⟨hO.trans hL1.1, hS.trans hL1.2.1, hMag2⟩⟩
    · have ⟨hNe0, hNe4, hNe5⟩ := hMktNe045 m a1 h1 hL1
      have hUnch := hUntouched m hNe0 hEq hNe4 hNe5 (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      exact ⟨a1, hUnch.trans h1, Or.inl hL1⟩
  · by_cases hEq : m = k1
    · subst hEq
      obtain ⟨m2, hm2, _, _, hB1⟩ := hMktPost a1 h1
      rw [hm2] at h2; cases h2
      have hEqDef : acctMktDeficitMode a2 = acctMktDeficitMode a1 := hB1 5 (Or.inl (by omega))
      exact hD2 (hEqDef.trans hD1)
    · have ⟨hNe0, hNe4, hNe5⟩ := hMktNe045 m a1 h1 hL1
      have hUnch := hUntouched m hNe0 hEq hNe4 hNe5 (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      rw [hUnch, h1] at h2; cases h2
      exact hD2 hD1

/-! ## 7. Op 23 (`TradeWithMatcher`) under Native `LeanSVM.Verify.CpiPolicyAgave` -/

/-! ### 7A. Unified `CallerStackStep` + `TradeCoreExtPost` (unconditional frame + 4-bucket + S1(a) flat-side + kernel lift) -/

private theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem if_unit_jp_elim {α : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a >>= k else k ()) s = .ok r s') :
    ∃ s1, (a s = .ok () s1 ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, s1, ha, hk⟩; exact ⟨s1, Or.inl ha, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

private theorem if_val_jp_elim {β α : Type} {c : Prop} [Decidable c] {a b : SolanaM β} {k : β → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then a >>= k else b >>= k) s = .ok r s') :
    ∃ v s1, (a s = .ok v s1 ∨ b s = .ok v s1) ∧ k v s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨v, s1, ha, hk⟩; exact ⟨v, s1, Or.inl ha, hk⟩
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨v, s1, hb, hk⟩; exact ⟨v, s1, Or.inr hb, hk⟩

private theorem storeU64_bind_step {st st' : SvmState} {p o v : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64)
    (h : (storeU64 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.readU64 (p + o) = v ∧
      (∀ x : UInt64, ¬ inSpanNat (p + o) 8 x → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hw, hk⟩
  have ⟨sp, cp, id, rd, fr⟩ := storeU64_step hNW hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (by unfold inSpanNat at hx; omega)⟩

private theorem storeU8_bind_step {st st' : SvmState} {p o : UInt64} {v : UInt8} {α : Type} {k : Unit → SolanaM α} {r : α}
    (h : (storeU8 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.mem (p + o) = v ∧
      (∀ x : UInt64, x ≠ p + o → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hw, hk⟩
  have ⟨sp, cp, id, rd, fr⟩ := storeU8_step hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (fun hEq => hx (UInt64.toNat_inj.mp hEq))⟩

private theorem bind_rawLoadU8_ok {α : Type} {p : Ptr} {k : UInt8 → SolanaM α} {s s' : SvmState} {r : α}
    (h : (rawLoadU8 p >>= k) s = .ok r s') : k (s.mem p) s = .ok r s' := h

private theorem syncLegFootprint_to_pflMutable {fData slotIdx x : Ptr}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (h : SyncLegFootprint fData slotIdx x) : PflMutableFootprint fData x := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx h)))))

/-! ### 7C. Caller-Stack Preservation (`CallerStackStep`) for `tradeCore` & `tradeNettedCore` -/

/-- Exact caller-stack preservation: stack pointer decreases by at most `n` bytes AND every
    byte in `[s.stackSp, ACC_MEM_LO)` (all caller stack frames!) is bit-for-bit untouched. -/
private def CallerStackStep (n : Nat) (s s' : SvmState) : Prop :=
  StackStep s s' n ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x

private theorem CallerStackStep.refl (s : SvmState) (n : Nat) : CallerStackStep n s s :=
  ⟨StackStep.refl s n, fun _ _ _ => rfl⟩

private theorem CallerStackStep.mono {n1 n2 : Nat} {s s' : SvmState} (h : CallerStackStep n1 s s') (hle : n1 ≤ n2) :
    CallerStackStep n2 s s' := ⟨⟨by have := h.1.1; omega, h.1.2⟩, h.2⟩

private theorem CallerStackStep.trans {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : CallerStackStep n1 s s1) (h2 : CallerStackStep n2 s1 s2) :
    CallerStackStep (n1 + n2) s s2 :=
  ⟨h1.1.trans h2.1, fun x hx1 hx2 => (h2.2 x (Nat.le_trans h1.1.2 hx1) hx2).trans (h1.2 x hx1 hx2)⟩

private theorem CallerStackStep.of_accWrite {s s' : SvmState} {R : UInt64 → Prop}
    (hSp : s'.stackSp = s.stackSp) (hMem : memEqOutside s'.mem s.mem R)
    (hR : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat) : CallerStackStep 0 s s' :=
  ⟨by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => hMem x (fun hr => absurd (hR x hr) (by omega))⟩

private theorem CallerStackStep.of_storeU64 {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : storeU64 b o v s = .ok () s') : CallerStackStep 0 s s' := by
  have hO := hv.off_noWrap (w := 8) hfit (by decide)
  have ⟨sp, _, _, _, fr⟩ := storeU64_step hO.2.1 h
  exact ⟨by unfold StackStep; rw [sp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => fr x (Or.inl (by omega))⟩

private theorem CallerStackStep.of_storeU8 {b len o : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat)
    (h : storeU8 b o v s = .ok () s') : CallerStackStep 0 s s' := by
  have hO := hv.off_noWrap (w := 1) hfit (by decide)
  have ⟨sp, _, _, _, fr⟩ := storeU8_step h
  exact ⟨by unfold StackStep; rw [sp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => fr x (by omega)⟩

private theorem CallerStackStep.of_addU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.addU64At b o v s = .ok () s') : CallerStackStep 0 s s' := by
  have ⟨hm, sp, _⟩ := addU64At_step hv hfit h
  exact CallerStackStep.of_accWrite sp hm (fun x hx => by
    have hSub := hv.inSpan_sub hfit hx; exact Nat.le_trans hv.1 hSub.1)

private theorem CallerStackStep.of_subU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.subU64At b o v s = .ok () s') : CallerStackStep 0 s s' := by
  have ⟨hm, sp, _⟩ := subU64At_step hv hfit h
  exact CallerStackStep.of_accWrite sp hm (fun x hx => by
    have hSub := hv.inSpan_sub hfit hx; exact Nat.le_trans hv.1 hSub.1)

private theorem mulDiv64_cs {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : CallerStackStep 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem mulDiv64Ceil_cs {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : CallerStackStep 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem mulDiv64Sat_cs {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64Sat a b d s = .ok q s') : CallerStackStep 8 s s' := by
  unfold Program.mulDiv64Sat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · exact mulDiv64_cs hSp hMd

private theorem mulDiv64CeilSat_cs {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64CeilSat a b d s = .ok q s') : CallerStackStep 8 s s' := by
  unfold Program.mulDiv64CeilSat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · rw [bind_ok_iff] at hMd; rcases hMd with ⟨qv, s1, h1, h2⟩
    have c1 := mulDiv64_cs hSp h1
    have hs' : s' = s1 := by
      rcases ite_sol_cases h2 with hM | h2
      · exact ((pure_ok_iff _ _ _ _).mp hM).2
      · rcases ite_sol_cases h2 with hLo | hHi
        · rcases ite_sol_cases hLo with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
        · rcases ite_sol_cases hHi with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
    subst hs'; exact c1

private theorem getClockSlot_cs {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok r s') : CallerStackStep 40 s s' := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40u]; exact h40), h40u]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have hEqLean : LeanSVM.getClockSlot s = .ok r s' := by
    unfold Program.getClockSlot at h
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢
    exact h
  have ⟨_, hSp', hMem⟩ := getClockSlot_ok_spec r s s' h40 hNe hEqLean
  exact ⟨by unfold StackStep; rw [hSp', hSubNat]; omega,
    fun x hx _ => hMem x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40u] at hin; omega)⟩

private theorem computeMarginReq_cs {q p bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginReq q p bps s = .ok r s') : CallerStackStep 16 s s' := by
  unfold Program.computeMarginReq at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨n, s1, h1, h2⟩
    have c1 := mulDiv64Ceil_cs (hSp.mono (by omega)) h1
    have c2 := mulDiv64Ceil_cs (c1.1.room_after (need := 8) hSp) h2
    exact c1.trans c2

private theorem computeMarginWithFloor_cs {q p bps fl r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginWithFloor q p bps fl s = .ok r s') : CallerStackStep 16 s s' := by
  unfold Program.computeMarginWithFloor at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨v, s1, h1, h2⟩
    rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'
    exact computeMarginReq_cs hSp h1

private theorem deriveAdlU64_cs {oi rb r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.deriveAdlU64 oi rb s = .ok r s') : CallerStackStep 8 s s' := by
  unfold Program.deriveAdlU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · exact mulDiv64_cs hSp hNz

private theorem proportionalRawRedU64_cs {qty rL rS oiS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.proportionalRawRedU64 qty rL rS oiS s = .ok r s') : CallerStackStep 8 s s' := by
  unfold Program.proportionalRawRedU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact mulDiv64Ceil_cs hSp hMd

private theorem postAdlRawAddU64_cs {qty oiS rS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.postAdlRawAddU64 qty oiS rS s = .ok r s') : CallerStackStep 8 s s' := by
  unfold Program.postAdlRawAddU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · have ⟨_, hNz⟩ := bind_require_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact mulDiv64Ceil_cs hSp hMd

private theorem legCloseCapU64_cs {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerStackStep 8 s s' := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            exact mulDiv64Ceil_cs hSp hMd

private theorem legEffectiveQty_cs {mD lp r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.legEffectiveQty mD lp s = .ok r s') : CallerStackStep 8 s s' := by
  unfold Program.legEffectiveQty at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · have hNz := bind_loadU64_ok hNz
    exact mulDiv64_cs hSp hNz

private theorem syncLegMargins_cs {mD fD slot cur : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.syncLegMargins mD fD slot cur s = .ok () s') : CallerStackStep 40 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.syncLegMargins at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨eff, s1, hEff, h⟩
  have c1 := legEffectiveQty_cs (hSp.mono (by omega)) hEff
  have hSp1 : StackRoom s1 32 := c1.1.room_after (need := 32) hSp
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newMm, s2, hMm, h⟩
  have c2 := computeMarginWithFloor_cs (hSp1.mono (by omega)) hMm
  have hSp2 : StackRoom s2 16 := c2.1.room_after (need := 16) hSp1
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newIm, s3, hIm, h⟩
  have c3 := computeMarginWithFloor_cs hSp2 hIm
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, w1, h⟩; have cw1 := CallerStackStep.of_storeU64 hf (by decide) w1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, w2, h⟩; have cw2 := CallerStackStep.of_storeU64 hf (by decide) w2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, w3, h⟩; have cw3 := CallerStackStep.of_storeU64 hLpV (by decide) w3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, w4, h⟩; have cw4 := CallerStackStep.of_storeU64 hLpV (by decide) w4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, w5, h⟩; have cw5 := CallerStackStep.of_storeU64 hLpV (by decide) w5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s9, w6, h⟩; have cw6 := CallerStackStep.of_storeU8 hLpV (by decide) w6
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s10, w7, h⟩; have cw7 := CallerStackStep.of_storeU8 hLpV (by decide) w7
  have h := bind_loadU64_ok h
  have cTail : CallerStackStep 0 s10 s' := by
    rcases ite_sol_cases h with hRel | hNRel
    · rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sa, wa, hRel⟩
      rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sb, wb, wc⟩
      exact ((CallerStackStep.of_storeU64 hLpV (by decide) wa).trans
        (CallerStackStep.of_subU64At hf (by decide) wb)).trans (CallerStackStep.of_addU64At hf (by decide) wc)
    · rcases ite_sol_cases hNRel with hNeed | hNo
      · have hNeed := bind_loadU64_ok hNeed
        rcases ite_sol_cases hNeed with hTop | hNoTop
        · rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sa, wa, hTop⟩
          rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sb, wb, wc⟩
          exact ((CallerStackStep.of_storeU64 hf (by decide) wa).trans
            (CallerStackStep.of_addU64At hf (by decide) wb)).trans
            (CallerStackStep.of_storeU64 hLpV (by decide) wc)
        · rw [pure_ok_iff] at hNoTop; rcases hNoTop with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s10 0
      · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s10 0
  exact (((((((((c1.trans c2).trans c3).trans cw1).trans cw2).trans cw3).trans cw4).trans cw5).trans cw6).trans cw7).trans cTail |>.mono (by omega)

private theorem verifyLegFreshAgainstMkt_cs {fD lp mkt progId cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegFreshAgainstMkt fD lp mkt progId cur reqL s = .ok () s') :
    CallerStackStep 24 s s' := by
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.dataLen _) h with ⟨_, _, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU32_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU8_ok h
  rcases ite_sol_cases h with hNorm | hBk
  · have ⟨_, hNorm⟩ := bind_require_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU8_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s1, h1, hNorm⟩
    have c1 := mulDiv64_cs (hSp.mono (by omega)) h1
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s2, h2, hNorm⟩
    have c2 := computeMarginWithFloor_cs (c1.1.room_after (need := 16) hSp) h2
    have hNorm := bind_loadU64_ok hNorm; rw [require_ok_iff] at hNorm; rcases hNorm with ⟨_, hs'⟩; subst s'
    exact (c1.trans c2).mono (by omega)
  · have ⟨_, hBk⟩ := bind_require_ok hBk; have hBk := bind_loadU64_ok hBk
    rw [bind_ok_iff] at hBk; rcases hBk with ⟨_, s1, h1, hBk⟩
    have c1 := mulDiv64CeilSat_cs (hSp.mono (by omega)) h1
    have hBk := bind_loadU64_ok hBk; have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    rw [require_ok_iff] at hBk; rcases hBk with ⟨_, hs'⟩; subst s'
    exact c1.mono (by omega)

private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' h; unfold Program.findMktInArrLoop at h
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at h
    have h := bind_loadU64_ok h
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨_, _, h⟩
    rcases ite_sol_cases h with hF | hN
    · rw [pure_ok_iff] at hF; exact hF.2
    · exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' hN
  · simp only [hlt, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; exact h.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (Program.findMktInTrailLoop cur lpKey rem) := by
  intro s r s' h; unfold Program.findMktInTrailLoop at h
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at h
    have h := bind_rawLoadU8_ok h
    have hNext : (do let nxt ← AccountView.nextCursor cur; Program.findMktInTrailLoop nxt lpKey (rem - 1)) s = .ok r s' ∨ s' = s := by
      rcases ite_sol_cases h with hNd | hDup
      · rcases bind_pureM_ok (PureM.pubkeyEq _ _) hNd with ⟨_, _, hNd⟩
        rcases ite_sol_cases hNd with hRet | hCont
        · rw [pure_ok_iff] at hRet; exact Or.inr hRet.2
        · exact Or.inl hCont
      · exact Or.inl hDup
    rcases hNext with hCont | hEq
    · rcases bind_pureM_ok (PureM.nextCursor cur) hCont with ⟨nxt, _, hRec⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hRec
    · exact hEq
  · simp only [hpos, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; exact h.2
termination_by rem.toNat
decreasing_by
  have hpos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem verifyLegMktFresh_cs {fD lp fCtx cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegMktFresh fD lp fCtx cur reqL s = .ok () s') :
    CallerStackStep 24 s s' := by
  unfold Program.verifyLegMktFresh at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases if_val_jp_elim h with ⟨m1, s1, hm1, h⟩
  have hs1 : s1 = s := by
    rcases hm1 with hA | hP
    · exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hA
    · exact ((pure_ok_iff _ _ _ _).mp hP).2
  subst s1
  have hTail : ∀ (mF : UInt64),
      (SolanaM.require (mF != 0) PErr.stalePortfolioLeg >>= fun _ =>
        Program.verifyLegFreshAgainstMkt fD lp mF (s.readU64 (fCtx + 0)) cur reqL) s = .ok () s' →
      CallerStackStep 24 s s' := fun mF ht => by
    have ⟨_, ht⟩ := bind_require_ok ht
    exact verifyLegFreshAgainstMkt_cs hSp ht
  dsimp only at h
  rcases ite_sol_cases h with hP | hElse
  · rw [bind_ok_iff] at hP; rcases hP with ⟨mF, sa, hp, ht⟩
    rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht
  · rcases ite_sol_cases hElse with hTr | hNTr
    · rw [bind_ok_iff] at hTr; rcases hTr with ⟨mF, sa, hft, ht⟩
      have hsa := findMktInTrailLoop_pure _ _ _ s mF sa hft; subst sa; exact hTail mF ht
    · rw [bind_ok_iff] at hNTr; rcases hNTr with ⟨mF, sa, hp, ht⟩
      rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht

private theorem checkAllLegsFreshLoop_cs {fD fCtx cur idx : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : Program.checkAllLegsFreshLoop fD fCtx cur idx reqL s = .ok () s') :
    CallerStackStep ((MAX_LEGS - idx).toNat * 24) s s' := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s _
  · simp only [hge, ↓reduceDIte] at h
    have hlt : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
    have hStepN : (MAX_LEGS - idx).toNat * 24 = 24 + (MAX_LEGS - (idx + 1)).toNat * 24 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega
    have h := bind_loadU8_ok h
    have hOne : ∃ s1, CallerStackStep 24 s s1 ∧ Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL s1 = .ok () s' := by
      rcases ite_sol_cases h with hAct | hNoAct
      · have hAct := bind_loadU8_ok hAct
        rcases ite_sol_cases hAct with hNF | hFl
        · have hNF := bind_loadU64_ok hNF; have ⟨_, hNF⟩ := bind_require_ok hNF
          have hF : (if (fCtx != 0) = true then
              Program.verifyLegMktFresh fD (Program.legPtrAt fD idx) fCtx cur reqL >>= fun _ =>
                Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL
            else Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL) s = .ok () s' := by
            rcases ite_sol_cases hNF with hReq | hNReq
            · have hReq := bind_loadU8_ok hReq; have hReq := bind_loadU64_ok hReq; have hReq := bind_loadU64_ok hReq
              have ⟨_, hReq⟩ := bind_require_ok hReq; exact hReq
            · exact hNReq
          rcases ite_sol_cases hF with hV | hNV
          · rw [bind_ok_iff] at hV; rcases hV with ⟨_, s1, hv, hRec⟩
            exact ⟨s1, verifyLegMktFresh_cs (hSp.mono (by omega)) hv, hRec⟩
          · exact ⟨s, CallerStackStep.refl s 24, hNV⟩
        · exact ⟨s, CallerStackStep.refl s 24, hFl⟩
      · exact ⟨s, CallerStackStep.refl s 24, hNoAct⟩
    rcases hOne with ⟨s1, c1, hRec⟩
    have c2 := checkAllLegsFreshLoop_cs (c1.1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by rw [hStepN]; omega))) hRec
    rw [hStepN]; exact c1.trans c2
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega

private theorem requirePortfolioIm_cs {fD fCtx cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 192)
    (h : Program.requirePortfolioIm fD fCtx cur s = .ok () s') : CallerStackStep 192 s s' := by
  unfold Program.requirePortfolioIm at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hLoop, h⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have c1 := checkAllLegsFreshLoop_cs (by rw [h192]; exact hSp) hLoop
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  have h := bind_loadU64_ok h; rw [require_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'
  rw [h192] at c1; exact c1

private theorem applyExecSpread_cs {mD fLD fSD qty ep : UInt64} {cl : Bool} {s s' : SvmState}
    (hfL : PflPtrValid fLD) (hfS : PflPtrValid fSD) (hSp : StackRoom s 16)
    (h : Program.applyExecSpread mD fLD fSD qty ep cl s = .ok () s') : CallerStackStep 16 s s' := by
  unfold Program.applyExecSpread at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 16
  · have hNz := bind_loadU64_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 16
    · have hTail : ∀ (st : SvmState), StackRoom st 8 →
          (do let spread ← Math.mulDiv64Ceil qty (if ep > s.readU64 (mD + MktOff.markPrice) then ep - s.readU64 (mD + MktOff.markPrice) else s.readU64 (mD + MktOff.markPrice) - ep) POS_SCALE
              if spread > 0 then
                if ep > s.readU64 (mD + MktOff.markPrice) then do
                  let cL ← loadU64 fLD PflOff.capital
                  SolanaM.require (cL >= spread) PErr.insufficientFunds
                  storeU64 fLD PflOff.capital (cL - spread)
                  Program.addU64At fSD PflOff.capital spread
                else do
                  let cS ← loadU64 fSD PflOff.capital
                  SolanaM.require (cS >= spread) PErr.insufficientFunds
                  storeU64 fSD PflOff.capital (cS - spread)
                  Program.addU64At fLD PflOff.capital spread
              else pure ()) st = .ok () s' → CallerStackStep 8 st s' := fun st hsp hSpd => by
        rw [bind_ok_iff] at hSpd; rcases hSpd with ⟨sp, s2, hMd, hSpd⟩
        have c2 := mulDiv64Ceil_cs hsp hMd
        have c3 : CallerStackStep 0 s2 s' := by
          rcases ite_sol_cases hSpd with hPos | hZ
          · rcases ite_sol_cases hPos with hGt | hLe
            · have hGt := bind_loadU64_ok hGt; have ⟨_, hGt⟩ := bind_require_ok hGt
              rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, s3, hw, ha⟩
              exact (CallerStackStep.of_storeU64 hfL (by decide) hw).trans (CallerStackStep.of_addU64At hfS (by decide) ha)
            · have hLe := bind_loadU64_ok hLe; have ⟨_, hLe⟩ := bind_require_ok hLe
              rw [bind_ok_iff] at hLe; rcases hLe with ⟨_, s3, hw, ha⟩
              exact (CallerStackStep.of_storeU64 hfS (by decide) hw).trans (CallerStackStep.of_addU64At hfL (by decide) ha)
          · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s2 0
        exact (c2.trans c3).mono (by omega)
      rcases ite_sol_cases hNe with hC | hNC
      · have hC := bind_loadU64_ok hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨_, s1, hMd, hC⟩
        have ⟨_, hRest⟩ := bind_require_ok hC
        have c1 := mulDiv64_cs (hSp.mono (by omega)) hMd
        exact (c1.trans (hTail s1 (c1.1.room_after (need := 8) hSp) hRest)).mono (by omega)
      · exact (hTail s (hSp.mono (by omega)) hNC).mono (by omega)

private theorem creditTradeFee_cs {dD mD tot : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD)
    (h : Program.creditTradeFee dD mD tot s = .ok () s') : CallerStackStep 0 s s' := by
  unfold Program.creditTradeFee at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩
  exact ((CallerStackStep.of_subU64At hd (by decide) h1).trans (CallerStackStep.of_addU64At hm (by decide) h2)).trans
    (CallerStackStep.of_addU64At hd (by decide) h3)

private theorem updatePremiumEwma_cs {mD qty ep mp oiRef fee : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mD) (hSp : StackRoom s 24)
    (h : Program.updatePremiumEwma mD qty ep mp oiRef fee s = .ok () s') : CallerStackStep 24 s s' := by
  unfold Program.updatePremiumEwma at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 24
  · have h1 := bind_loadU64_ok h1
    rcases ite_sol_cases h1 with h0 | h2
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 24
    · rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s1, hm1, h2⟩
      have c1 := mulDiv64_cs (hSp.mono (by omega)) hm1
      have h2 := bind_loadU64_ok h2
      rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s2, hm2, h2⟩
      have c2 := mulDiv64_cs ((c1.1.room_after (need := 16) hSp).mono (by omega)) hm2
      rcases ite_sol_cases h2 with h0 | h3
      · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact (c1.trans c2).mono (by omega)
      · have h3 := bind_loadU64_ok h3
        have hSp2 : StackRoom s2 8 := c2.1.room_after (need := 8) (c1.1.room_after (need := 16) hSp)
        have c3 : CallerStackStep 8 s2 s' := by
          rcases ite_sol_cases h3 with hGe | hLt
          · rw [bind_ok_iff] at hGe; rcases hGe with ⟨_, sa, hm3, hGe⟩
            rw [bind_ok_iff] at hGe; rcases hGe with ⟨_, sb, hp, hSt⟩
            rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩
            exact ((mulDiv64_cs hSp2 hm3).trans (CallerStackStep.of_storeU64 hm (by decide) hSt)).mono (by omega)
          · rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, sa, hm3, hLt⟩
            rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, sb, hp, hSt⟩
            rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩
            exact ((mulDiv64_cs hSp2 hm3).trans (CallerStackStep.of_storeU64 hm (by decide) hSt)).mono (by omega)
        exact ((c1.trans c2).trans c3).mono (by omega)

private theorem realizeWinnerPnl_cs {dD mD fD pp r : UInt64} {fh : Bool} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hSp : StackRoom s 8)
    (h : Program.realizeWinnerPnl dD mD fD pp fh s = .ok r s') : CallerStackStep 8 s s' := by
  have hHC : ∀ (a b c q : UInt64) (st st' : SvmState), StackRoom st 8 → Program.haircutPayoutU64 a b c st = .ok q st' → CallerStackStep 8 st st' :=
    fun a b c q st st' hs hh => by
      unfold Program.haircutPayoutU64 at hh
      rcases ite_sol_cases hh with h0 | h1
      · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst st'; exact CallerStackStep.refl st 8
      · exact mulDiv64_cs hs h1
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hDef | hNorm
    · have hDef := bind_loadU64_ok hDef; have hDef := bind_loadU64_ok hDef
      rcases ite_sol_cases hDef with hOpen | hFlat
      · rw [pure_ok_iff] at hOpen; rcases hOpen with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8
      · rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨pay, s1, hHc, hFlat⟩
        have c1 := hHC _ _ _ pay s s1 hSp hHc
        have hTailDef : ∀ (st : SvmState),
            (do Program.subU64At mD MktOff.totalPosPnl pp
                if (← loadU64 mD MktOff.totalPosPnl) == 0 then storeU8 mD MktOff.deficitMode 0
                return 0) st = .ok r s' → CallerStackStep 0 st s' := fun st hf1 => by
          rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, s3, hSubP, hf1⟩
          have c3 := CallerStackStep.of_subU64At hm (by decide) hSubP
          have hf1 := bind_loadU64_ok hf1
          have c4 : CallerStackStep 0 s3 s' := by
            rcases ite_sol_cases hf1 with h0 | hNz
            · rw [bind_ok_iff] at h0; rcases h0 with ⟨_, sa, hw, hRet⟩
              rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
              exact CallerStackStep.of_storeU8 hm (by decide) hw
            · rw [pure_ok_iff] at hNz; rcases hNz with ⟨_, rfl⟩; exact CallerStackStep.refl _ 0
          exact c3.trans c4
        have c24 : CallerStackStep 0 s1 s' := by
          rcases ite_sol_cases hFlat with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, h1, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, h2, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, h3, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, h4, hR⟩
            exact ((((CallerStackStep.of_subU64At hm (by decide) h1).trans (CallerStackStep.of_subU64At hd (by decide) h2)).trans
              (CallerStackStep.of_addU64At hf (by decide) h3)).trans (CallerStackStep.of_addU64At hd (by decide) h4)).trans (hTailDef s2 hR)
          · exact hTailDef s1 hZ
        exact (c1.trans c24).mono (by omega)
    · rcases ite_sol_cases hNorm with hFull | hPend
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨pay, s1, hHc, hFull⟩
        have c1 := hHC _ _ _ pay s s1 hSp hHc
        have hTailNorm : ∀ (st : SvmState),
            (do Program.subU64At mD MktOff.totalPosPnl pp; return 0) st = .ok r s' → CallerStackStep 0 st s' := fun st hf1 => by
          rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, sa, hSubP, hRet⟩
          rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
          exact CallerStackStep.of_subU64At hm (by decide) hSubP
        have c23 : CallerStackStep 0 s1 s' := by
          rcases ite_sol_cases hFull with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, h1, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, h2, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, h3, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, h4, hR⟩
            exact ((((CallerStackStep.of_subU64At hm (by decide) h1).trans (CallerStackStep.of_subU64At hd (by decide) h2)).trans
              (CallerStackStep.of_addU64At hf (by decide) h3)).trans (CallerStackStep.of_addU64At hd (by decide) h4)).trans (hTailNorm s2 hR)
          · exact hTailNorm s1 hZ
        exact (c1.trans c23).mono (by omega)
      · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, hs'⟩; subst s'; exact CallerStackStep.refl s 8

private theorem if_unit2_jp_elim {α : Type} {c : Prop} [Decidable c] {a b : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= fun _ => b >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((∃ sa, a s = .ok () sa ∧ b sa = .ok () s1) ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, sa, ha, _, s1, hb, hk⟩; exact ⟨s1, Or.inl ⟨sa, ha, hb⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

private theorem settleFirewallLoss_cs {dD mD fD lp pp loss : UInt64} {ab : Bool} {r : UInt64 × UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hl : SpanValid lp PflOff.legStride)
    (h : Program.settleFirewallLoss dD mD fD lp pp loss ab s = .ok r s') : CallerStackStep 0 s s' := by
  unfold Program.settleFirewallLoss at h
  rcases if_unit_jp_elim h with ⟨s1, h1, h⟩
  have c1 : CallerStackStep 0 s s1 := by
    rcases h1 with h1 | rfl
    · exact CallerStackStep.of_subU64At hm (by decide) h1
    · exact CallerStackStep.refl _ 0
  have h := bind_loadU64_ok h
  rcases if_unit_jp_elim h with ⟨s2, h2, h⟩
  have c2 : CallerStackStep 0 s1 s2 := by
    rcases h2 with h2 | rfl
    · exact CallerStackStep.of_storeU64 hf (by decide) h2
    · exact CallerStackStep.refl _ 0
  have h := bind_loadU64_ok h
  rcases if_unit2_jp_elim h with ⟨s3, h3, h⟩
  have c3 : CallerStackStep 0 s2 s3 := by
    rcases h3 with ⟨sa, ha, hb⟩ | rfl
    · exact (CallerStackStep.of_storeU64 hl (by decide) ha).trans (CallerStackStep.of_subU64At hf (by decide) hb)
    · exact CallerStackStep.refl _ 0
  rw [bind_ok_iff] at h; rcases h with ⟨sf, s4, hWo, h⟩
  have c4 : CallerStackStep 0 s3 s4 := by
    unfold Program.writeOffShortfall at hWo
    rcases ite_sol_cases hWo with h0 | hNz
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact CallerStackStep.refl _ 0
    · rcases ite_sol_cases hNz with hFail | hW
      · unfold SolanaM.fail at hFail; cases hFail
      · rw [bind_ok_iff] at hW; rcases hW with ⟨_, sa, ha, hr⟩
        rw [pure_ok_iff] at hr; rcases hr with ⟨_, rfl⟩
        exact CallerStackStep.of_storeU8 hm (by decide) ha
  have c5 : CallerStackStep 0 s4 s' := by
    rcases ite_sol_cases h with hP | hZ
    · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, ha, hP⟩
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, hCr, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
      have ca := CallerStackStep.of_subU64At hd (by decide) ha
      unfold Program.creditMarketFromLoser at hCr
      rcases ite_sol_cases hCr with hP2 | hZ2
      · rw [bind_ok_iff] at hP2; rcases hP2 with ⟨_, sc, hb, hc⟩
        exact (ca.trans (CallerStackStep.of_addU64At hm (by decide) hb)).trans (CallerStackStep.of_addU64At hd (by decide) hc)
      · rw [pure_ok_iff] at hZ2; rcases hZ2 with ⟨_, rfl⟩; exact ca
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact CallerStackStep.refl _ 0
  exact ((((c1.trans c2).trans c3).trans c4).trans c5).mono (by omega)

private theorem settleAndRefreshLeg_cs {dD mD fD slot cur sf : UInt64} {fh ab : Bool} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hIdx : slot.toNat < 8)
    (hSp : StackRoom s 56) (h : Program.settleAndRefreshLeg dD mD fD slot cur fh ab s = .ok sf s') :
    CallerStackStep 56 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.settleAndRefreshLeg at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have hTail : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
      (do let posPnl ← Program.realizeWinnerPnl dD mD fD pp fh
          storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
          Program.syncLegMargins mD fD slot cur
          return sf0) st = .ok sf s' → CallerStackStep 48 st s' := fun pp sf0 st hsp ht => by
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s2, hRel, ht⟩
    have c2 := realizeWinnerPnl_cs hd hm hf (hsp.mono (by omega)) hRel
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s3, hSt, ht⟩
    have c3 := CallerStackStep.of_storeU64 hLpV (by decide) hSt
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s4, hSy, hRet⟩
    have c4 := syncLegMargins_cs hf hIdx (c3.1.room_after (need := 40) (c2.1.room_after (need := 40) hsp)) hSy
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
    exact ((c2.trans c3).trans c4).mono (by omega)
  dsimp only at h
  rcases ite_sol_cases h with hAct | hNo
  · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
    have hAfterK : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
        (do storeU64 (Program.legPtrAt fD slot) LegOff.entryK
              (s.readU64 (mD + if s.readU8 (Program.legPtrAt fD slot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            let posPnl ← Program.realizeWinnerPnl dD mD fD pp fh
            storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
            Program.syncLegMargins mD fD slot cur
            return sf0) st = .ok sf s' → CallerStackStep 48 st s' := fun pp sf0 st hsp hk => by
      rw [bind_ok_iff] at hk; rcases hk with ⟨_, sb, hSt, hk⟩
      have cb := CallerStackStep.of_storeU64 hLpV (by decide) hSt
      exact (cb.trans (hTail pp sf0 sb (cb.1.room_after (need := 48) hsp) hk)).mono (by omega)
    rcases ite_sol_cases hAct with hG | hL
    · rw [bind_ok_iff] at hG; rcases hG with ⟨_, sb, hMd, hCr⟩
      have cb := mulDiv64Sat_cs (hSp.mono (by omega)) hMd
      rw [bind_ok_iff] at hCr; rcases hCr with ⟨pp', sc, hCs, hK⟩
      unfold Program.creditSatGain at hCs
      have hCs := bind_loadU64_ok hCs
      rw [bind_ok_iff] at hCs; rcases hCs with ⟨_, sd, hSt, hR2⟩
      rw [pure_ok_iff] at hR2; rcases hR2 with ⟨_, hsc⟩; subst sc
      have c1 := cb.trans (CallerStackStep.of_storeU64 hm (by decide) hSt)
      exact (c1.trans (hAfterK pp' 0 sd (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
    · rcases ite_sol_cases hL with hLoss | hEq
      · rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨_, sb, hMd, hLoss⟩
        have cb := mulDiv64CeilSat_cs (hSp.mono (by omega)) hMd
        rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨⟨pp', sf'⟩, sc, hFl, hLoss⟩
        have cc := settleFirewallLoss_cs hd hm hf hLpV hFl
        rcases ite_sol_cases hLoss with hW | hP
        · rw [bind_ok_iff] at hW; rcases hW with ⟨_, sd, hSt, hK⟩
          have c1 := (cb.trans cc).trans (CallerStackStep.of_storeU64 hm (by decide) hSt)
          exact (c1.trans (hAfterK pp' sf' sd (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
        · have c1 := cb.trans cc
          exact (c1.trans (hAfterK pp' sf' sc (c1.1.room_after (need := 48) hSp) hP)).mono (by omega)
      · exact (hAfterK _ 0 s (hSp.mono (by omega)) hEq).mono (by omega)
  · exact (hTail _ 0 s (hSp.mono (by omega)) hNo).mono (by omega)

private theorem findOrAllocLegSlot_cs {fD mKey mid slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (h : Program.findOrAllocLegSlot fD mKey mid s = .ok slot s') :
    CallerStackStep 0 s s' ∧ slot.toNat < 8 := by
  have ⟨hSlot, hSpEq, hMem⟩ := findOrAllocLegSlot_spec fD mKey mid slot s s' hf h
  exact ⟨CallerStackStep.of_accWrite hSpEq hMem (fun x hx => by
    rcases hx with h1 | h2
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) h1).1
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h2)).1), hSlot⟩

private theorem freeLegIfEmpty_cs {fD slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (h : Program.freeLegIfEmpty fD slot s = .ok () s') :
    CallerStackStep 0 s s' := by
  have ⟨hMem, hSpEq, _, _⟩ := kernel_freeLegIfEmpty_spec fD slot s s' hf hIdx h
  exact CallerStackStep.of_accWrite hSpEq hMem (fun x hx => by
    rcases hx with h1 | h2
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) h1).1
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)).1)


/-- Flat-side ADL=1 condition (`rawBasisSide = 0 → adlSide = ADL_ONE`). -/
private def SvmMktFlatAdlOne (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.rawBasisLong) = 0 → s.readU64 (mData + MktOff.adlLong) = ADL_ONE) ∧
  (s.readU64 (mData + MktOff.rawBasisShort) = 0 → s.readU64 (mData + MktOff.adlShort) = ADL_ONE)

/-- Svm-level flat-side S1(a) invariant matching `Spec.ChainMktNoBankruptcyNoAdl`:
    whenever `rawBasisSide = 0`, `oiSide = 0` and `adlSide = ADL_ONE`. -/
private def SvmMktFlatSideAdl (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.rawBasisLong) = 0 →
    s.readU64 (mData + MktOff.oiLong) = 0 ∧ s.readU64 (mData + MktOff.adlLong) = ADL_ONE) ∧
  (s.readU64 (mData + MktOff.rawBasisShort) = 0 →
    s.readU64 (mData + MktOff.oiShort) = 0 ∧ s.readU64 (mData + MktOff.adlShort) = ADL_ONE)

/-- Lightweight precondition-free postcondition for `tradeCore` / `tradeNettedCore`:
    tracks `TradeCoreFootprint`, `CallerStackStep` (caller-stack + stack-depth),
    unconditional 4-bucket conservation, `deficitMode = 0` preservation, and `SvmMktFlatAdlOne`. -/
private def TradeCoreLitePost (dData mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
  CallerStackStep nStack s s' ∧
  ((s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
   (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
  (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
  (SvmMktFlatAdlOne mData s → SvmMktFlatAdlOne mData s')

private theorem TradeCoreLitePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCoreLitePost dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCoreLitePost dData mData fLData fSData n2 s s' :=
  ⟨h.1, h.2.1.mono hle, h.2.2⟩

private theorem TradeCoreLitePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCoreLitePost dData mData fSData fLData n s s') :
    TradeCoreLitePost dData mData fLData fSData n s s' :=
  ⟨memEqOutside_weaken h.1 (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)), h.2⟩

private theorem TradeCoreLitePost.refl {dData mData fLData fSData : Ptr} (n : Nat) (s : SvmState) :
    TradeCoreLitePost dData mData fLData fSData n s s :=
  ⟨memEqOutside_refl _ _, CallerStackStep.refl s n, rfl, id, id⟩

private theorem TradeCoreLitePost.trans {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : TradeCoreLitePost dData mData fLData fSData n1 s s1)
    (h2 : TradeCoreLitePost dData mData fLData fSData n2 s1 s2) :
    TradeCoreLitePost dData mData fLData fSData (n1 + n2) s s2 :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h1.2.1.trans h2.2.1,
   h2.2.2.1.trans h1.2.2.1, fun h0 => h2.2.2.2.1 (h1.2.2.2.1 h0),
   fun hF => h2.2.2.2.2 (h1.2.2.2.2 hF)⟩

private theorem TradeCoreLitePost.of_pflOnly {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (fun x => PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)))
    (hCS : CallerStackStep n s s') :
    TradeCoreLitePost dData mData fLData fSData n s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx))
              (fun h => not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx))
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx))
              (fun h => not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx))
  have hEqDef : s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hMem fun hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hInM))
              (fun h => not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hInM))
  refine ⟨memEqOutside_weaken hMem (fun _ h => h.elim Or.inl fun h => Or.inr (h.elim
      (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))))))))))))
      (fun hs => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))))))))))))))),
    hCS, by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
      hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    fun h0 => by rw [hEqDef]; exact h0,
    fun hFl => by
      unfold SvmMktFlatAdlOne at hFl ⊢
      rw [hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
          hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]
      exact hFl⟩

private theorem TradeCoreLitePost.of_accMem {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hAcc : AccMemUnchanged s s') (hCS : CallerStackStep n s s') :
    TradeCoreLitePost dData mData fLData fSData n s s' :=
  TradeCoreLitePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS
    (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) hCS

private theorem tradeCoreLite_of_settleL (dData mData fLData fSData slotIdx curSlot sf : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fLData slotIdx curSlot false false s = .ok sf s') :
    TradeCoreLitePost dData mData fLData fSData 56 s s' := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fLData slotIdx curSlot sf false false s s'
    hd hm hfL hIdx hDM hDFL hMFL hSp hok
  have hCS := settleAndRefreshLeg_cs hd hm hfL hIdx hSp hok
  rcases hS with ⟨hMem, _, hCR, _, _, _, hSf0F, hDef0, _⟩
  have hSf0 : sf = 0 := hSf0F rfl
  have hMemTC : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hMem fun _ h => h.elim Or.inl fun h => Or.inr (by
      rcases h with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_to_pflMutable hfL hIdx h))))))))))))))))))
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
      s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' d1 d2 =>
    hd.memEqOutside_readU64 hf' hMem fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hd hf' (by decide) d1 hx h
      · exact spanValid_field_disj hd hf' (by decide) d2 hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_to_pflMutable hfL hIdx h).subset_pfl hfL) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 =>
    hm.memEqOutside_readU64 hf' hMem fun _ hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_to_pflMutable hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub hf' hx)
  refine ⟨hMemTC, hCS,
    by rw [hEqD DexOff.totalInsurance (by decide) (by decide) (by decide),
           hEqD DexOff.totalRewards (by decide) (by decide) (by decide)]; omega,
    hDef0 hSf0, fun hFl => by
      unfold SvmMktFlatAdlOne at hFl ⊢
      rw [hEqM MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hFl⟩

private theorem tradeCoreLite_of_creditAndEwma
    (dData mData fLData fSData totalFee qty execPrice markP oiRef fee : UInt64) (s s1 s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hSp : StackRoom s 24)
    (hCr : Program.creditTradeFee dData mData totalFee s = .ok () s1)
    (hEw : Program.updatePremiumEwma mData qty execPrice markP oiRef fee s1 = .ok () s') :
    TradeCoreLitePost dData mData fLData fSData 24 s s' := by
  have ⟨hM1, hSp1, _, _, _, _, _, hB3⟩ := kernel_creditTradeFee_spec dData mData totalFee s s1 hd hm hDM hCr
  have hCS1 := creditTradeFee_cs hd hm hCr
  have hSp1r : StackRoom s1 24 := by unfold StackRoom at hSp ⊢; rw [hSp1]; exact hSp
  have ⟨hM2, _⟩ := kernel_updatePremiumEwma_spec mData qty execPrice markP oiRef fee s1 s' hm hSp1r hEw
  have hCS2 := updatePremiumEwma_cs hm hSp1r hEw
  have hRes1 : s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
    hd.memEqOutside_readU64 (by decide) (memEqOutside_weaken hM1 fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hEqM1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 hf' (memEqOutside_weaken hM1 fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
  have hDef1 : s1.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hIn : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) (memEqOutside_weaken hM1 fun _ h => Or.inr h) fun hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hIn h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hIn h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
  have hEqD2 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s1.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 hf' hM2 fun _ hx h => spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
  have hEqM2 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true →
      s'.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 hf' hM2 fun _ hx h => spanValid_field_disj hm hf' (by decide) d1 hx h
  have hDef2 : s'.readU8 (mData + MktOff.deficitMode) = s1.readU8 (mData + MktOff.deficitMode) := by
    have hIn : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hM2 fun h => spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
  have hP01 : TradeCoreLitePost dData mData fLData fSData 0 s s1 :=
    ⟨memEqOutside_weaken hM1 fun _ h => Or.inr (by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))),
      hCS1, by rw [hRes1]; omega, fun h0 => by rw [hDef1]; exact h0, fun hFl => by
        unfold SvmMktFlatAdlOne at hFl ⊢
        rw [hEqM1 MktOff.rawBasisLong (by decide) (by decide), hEqM1 MktOff.rawBasisShort (by decide) (by decide),
            hEqM1 MktOff.adlLong (by decide) (by decide), hEqM1 MktOff.adlShort (by decide) (by decide)]
        exact hFl⟩
  have hP12 : TradeCoreLitePost dData mData fLData fSData 24 s1 s' :=
    ⟨memEqOutside_weaken hM2 fun _ h => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))),
      hCS2, by rw [hEqD2 DexOff.totalCapital (by decide), hEqD2 DexOff.totalInsurance (by decide),
        hEqD2 DexOff.totalResidual (by decide), hEqD2 DexOff.totalRewards (by decide)],
      fun h0 => by rw [hDef2]; exact h0, fun hFl => by
        unfold SvmMktFlatAdlOne at hFl ⊢
        rw [hEqM2 MktOff.rawBasisLong (by decide) (by decide), hEqM2 MktOff.rawBasisShort (by decide) (by decide),
            hEqM2 MktOff.adlLong (by decide) (by decide), hEqM2 MktOff.adlShort (by decide) (by decide)]
        exact hFl⟩
  exact (hP01.trans hP12).mono (by omega)

private theorem tradeCoreLite_of_activeLegStep (dData mData fLData fSData : Ptr) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hMem : memEqOutside s'.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨
      PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x))
    (hCS : CallerStackStep 0 s s') :
    TradeCoreLitePost dData mData fLData fSData 0 s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 hf' (memEqOutside_weaken hMem fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 hf' (memEqOutside_weaken hMem fun _ h => Or.inr h) fun _ hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx)
  have hDef : s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hIn : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) (memEqOutside_weaken hMem fun _ h => Or.inr h) fun hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hIn)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hIn)
  refine ⟨memEqOutside_weaken hMem fun _ h => Or.inr (by
      rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))),
    hCS, by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
      hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    fun h0 => by rw [hDef]; exact h0, fun hFl => by
      unfold SvmMktFlatAdlOne at hFl ⊢
      rw [hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
          hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]
      exact hFl⟩

private theorem oiAdlSixStores_lite_bind
    {α : Type} {dData mData fLData fSData oiL' oiS' rL' rS' : UInt64}
    {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hSp : StackRoom s 16)
    (h : (storeU64 mData MktOff.oiLong oiL' >>= fun _ =>
          storeU64 mData MktOff.oiShort oiS' >>= fun _ =>
          storeU64 mData MktOff.rawBasisLong rL' >>= fun _ =>
          storeU64 mData MktOff.rawBasisShort rS' >>= fun _ =>
          Program.deriveAdlU64 oiL' rL' >>= fun aL =>
          storeU64 mData MktOff.adlLong aL >>= fun _ =>
          Program.deriveAdlU64 oiS' rS' >>= fun aS =>
          storeU64 mData MktOff.adlShort aS >>= k) s = .ok r s') :
    ∃ s1, TradeCoreLitePost dData mData fLData fSData 16 s s1 ∧ k () s1 = .ok r s' := by
  have hNW := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, h⟩; have c1 := CallerStackStep.of_storeU64 hm (by decide) h1
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, h2, h⟩; have c2 := CallerStackStep.of_storeU64 hm (by decide) h2
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s3, h3, h⟩; have c3 := CallerStackStep.of_storeU64 hm (by decide) h3
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, h4, h⟩; have c4 := CallerStackStep.of_storeU64 hm (by decide) h4
  have c04 := ((c1.trans c2).trans c3).trans c4
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨aL, s5, h5, h⟩
  have hSp4 : StackRoom s4 16 := c04.1.room_after (need := 16) hSp
  have ⟨hAL_eq, hA5, _⟩ := deriveAdlU64_spec oiL' rL' aL s4 s5 (hSp4.mono (by omega)) h5
  have c5 := deriveAdlU64_cs (hSp4.mono (by omega)) h5
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s6, h6, h⟩; have c6 := CallerStackStep.of_storeU64 hm (by decide) h6
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨aS, s7, h7, h⟩
  have hSp6 : StackRoom s6 8 := (c5.trans c6).1.room_after (need := 8) hSp4
  have ⟨hAS_eq, hA7, _⟩ := deriveAdlU64_spec oiS' rS' aS s6 s7 hSp6 h7
  have c7 := deriveAdlU64_cs hSp6 h7
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s8, h8, hk⟩; have c8 := CallerStackStep.of_storeU64 hm (by decide) h8
  rw [storeU64_ok_iff] at h1 h2 h3 h4 h6 h8
  have hMem : memEqOutside s8.mem s.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := by
    intro x hx; rw [h8, mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))]
    rw [hA7 x (fun h => hx (Or.inl h)), h6, mem_writeU64_outside_span _ _ x _ (hNW MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))]
    rw [hA5 x (fun h => hx (Or.inl h)), h4, mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
    rw [h3, mem_writeU64_outside_span _ _ x _ (hNW MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
    rw [h2, mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
    rw [h1, mem_writeU64_outside_span _ _ x _ (hNW MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s8.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 hf' hMem fun _ hx hr => by
      rcases hr with h | h | h | h | h | h <;> exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
  have hDef : s8.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hIn : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hMem fun hr => by
      rcases hr with h | h | h | h | h | h <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hIn h
  have hRdF : ∀ (o1 o2 : UInt64) (v : UInt64) (st : SvmState), o1.toNat + 8 ≤ MktOff.size.toNat → o2.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true →
      (st.writeU64 (mData + o2) v).readU64 (mData + o1) = st.readU64 (mData + o1) := fun o1 o2 v st h1 h2 hd' =>
    readU64_eq_of_memEqRange (hNW o1 h1) fun _ hx =>
      mem_writeU64_outside_span _ _ _ _ (hNW o2 h2) (fun hin => spanValid_field_disj hm h1 h2 hd' hx hin)
  have hAccRd : ∀ (o : UInt64) (st1 st2 : SvmState), o.toNat + 8 ≤ MktOff.size.toNat → AccMemUnchanged st1 st2 →
      st2.readU64 (mData + o) = st1.readU64 (mData + o) := fun o st1 st2 ho hA =>
    hm.memEqOutside_readU64 (R := fun _ => False) ho (memEqOutside_weaken hA fun _ h => Or.inl h) (fun _ _ h => h)
  have hRL8 : s8.readU64 (mData + MktOff.rawBasisLong) = rL' := by
    rw [h8, hRdF _ MktOff.adlShort _ _ (by decide) (by decide) (by decide), hAccRd _ _ _ (by decide) hA7,
        h6, hRdF _ MktOff.adlLong _ _ (by decide) (by decide) (by decide), hAccRd _ _ _ (by decide) hA5,
        h4, hRdF _ MktOff.rawBasisShort _ _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same]
  have hRS8 : s8.readU64 (mData + MktOff.rawBasisShort) = rS' := by
    rw [h8, hRdF _ MktOff.adlShort _ _ (by decide) (by decide) (by decide), hAccRd _ _ _ (by decide) hA7,
        h6, hRdF _ MktOff.adlLong _ _ (by decide) (by decide) (by decide), hAccRd _ _ _ (by decide) hA5,
        h4, SvmState.readU64_writeU64_same]
  have hAL8 : s8.readU64 (mData + MktOff.adlLong) = aL := by
    rw [h8, hRdF _ MktOff.adlShort _ _ (by decide) (by decide) (by decide), hAccRd _ _ _ (by decide) hA7,
        h6, SvmState.readU64_writeU64_same]
  have hAS8 : s8.readU64 (mData + MktOff.adlShort) = aS := by rw [h8, SvmState.readU64_writeU64_same]
  refine ⟨s8, ⟨memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun h => Or.inr (by
      rcases h with h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))),
    (((c04.trans c5).trans c6).trans (c7.trans c8)).mono (by omega),
    by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
           hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    fun h0 => by rw [hDef]; exact h0,
    fun _ => ⟨fun h0 => by rw [hRL8] at h0; rw [hAL8]; apply UInt64.toNat_inj.mp; rw [hAL_eq, h0]; simp [deriveAdlNat],
              fun h0 => by rw [hRS8] at h0; rw [hAS8]; apply UInt64.toNat_inj.mp; rw [hAS_eq, h0]; simp [deriveAdlNat]⟩⟩, hk⟩

private theorem mulDivCap_lite_jp {α : Type} {dData mData fLData fSData oi rawB rLeg : UInt64}
    {k : UInt64 → SolanaM α} {s s' : SvmState} {r : α}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hSp : StackRoom s 8)
    (h : (if (oi == rawB) = true then pure (if rLeg < oi then rLeg else oi) >>= k
          else Math.mulDiv64Ceil rLeg oi rawB >>= fun q => pure (if q < oi then q else oi) >>= k) s = .ok r s') :
    ∃ cap s1, TradeCoreLitePost dData mData fLData fSData 8 s s1 ∧ k cap s1 = .ok r s' := by
  rcases ite_sol_cases h with h0 | h1
  · rw [bind_ok_iff] at h0; rcases h0 with ⟨cap, sa, hp, hk⟩
    rw [pure_ok_iff] at hp; rcases hp with ⟨_, hEq⟩; subst sa; exact ⟨cap, s, TradeCoreLitePost.refl 8 s, hk⟩
  · rw [bind_ok_iff] at h1; rcases h1 with ⟨q, sa, hMd, h1⟩
    rw [bind_ok_iff] at h1; rcases h1 with ⟨cap, sb, hp, hk⟩
    rw [pure_ok_iff] at hp; rcases hp with ⟨_, hEq⟩; subst sb
    exact ⟨cap, sa, TradeCoreLitePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS
      (WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q s sa hSp.1 hSp.2 hMd) (mulDiv64Ceil_cs hSp hMd), hk⟩

private theorem flatOpen_lite_jp {α : Type} {c : Prop} [Decidable c]
    {dData mData fLData fSData slotIdx kOff : UInt64} {sideV : UInt8}
    {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hIdx : slotIdx.toNat < 8)
    (h : (if c then (storeU8 (Program.legPtrAt fLData slotIdx) LegOff.side sideV >>= fun _ =>
            loadU64 mData kOff >>= fun kv => storeU64 (Program.legPtrAt fLData slotIdx) LegOff.entryK kv >>= fun _ =>
            Program.addU64At mData MktOff.activeLegs 1 >>= k) else k ()) s = .ok r s') :
    ∃ s1, TradeCoreLitePost dData mData fLData fSData 0 s s1 ∧ k () s1 = .ok r s' := by
  have hLpV := legPtrAt_spanValid hfL hIdx
  rcases ite_sol_cases h with hF | hNF
  · rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, sa, h1, hF⟩; have c1 := CallerStackStep.of_storeU8 hLpV (by decide) h1
    have hF := bind_loadU64_ok hF
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, sb, h2, hF⟩; have c2 := CallerStackStep.of_storeU64 hLpV (by decide) h2
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, sc, h3, hk⟩; have c3 := CallerStackStep.of_addU64At hm (by decide) h3
    rw [storeU8_ok_iff] at h1; rw [storeU64_ok_iff] at h2; have ⟨hM3, _, _⟩ := addU64At_step hm (by decide) h3
    have hMem : memEqOutside sc.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨
        PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x) := fun x hx => by
      rw [hM3 x (fun h => hx (Or.inl h)), h2,
          mem_writeU64_outside_span _ _ x _ (hLpV.off_noWrap (by decide) (by decide)).2.1
            (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdx (hLpV.inSpan_sub (by decide) h)))))))))),
          h1, mem_writeU8_outside _ _ x _
            (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdx (hLpV.inSpan_sub (by decide) h))))))))))]
    exact ⟨sc, tradeCoreLite_of_activeLegStep dData mData fLData fSData s sc hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hMem ((c1.trans c2).trans c3), hk⟩
  · exact ⟨s, TradeCoreLitePost.refl 0 s, hNF⟩

private theorem flatClose_lite_jp {α : Type} {c : Prop} [Decidable c]
    {dData mData fLData fSData slotIdx : UInt64} {k : Unit → SolanaM α} {s s' : SvmState} {r : α}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hIdx : slotIdx.toNat < 8)
    (h : (if c then (storeU8 (Program.legPtrAt fLData slotIdx) LegOff.side SIDE_FLAT >>= fun _ =>
            Program.subU64At mData MktOff.activeLegs 1 >>= k) else k ()) s = .ok r s') :
    ∃ s1, TradeCoreLitePost dData mData fLData fSData 0 s s1 ∧ k () s1 = .ok r s' := by
  have hLpV := legPtrAt_spanValid hfL hIdx
  rcases ite_sol_cases h with hF | hNF
  · rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, sa, h1, hF⟩; have c1 := CallerStackStep.of_storeU8 hLpV (by decide) h1
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, sb, h2, hk⟩; have c2 := CallerStackStep.of_subU64At hm (by decide) h2
    rw [storeU8_ok_iff] at h1; have ⟨hM2, _, _⟩ := subU64At_step hm (by decide) h2
    have hMem : memEqOutside sb.mem s.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨
        PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x) := fun x hx => by
      rw [hM2 x (fun h => hx (Or.inl h)), h1, mem_writeU8_outside _ _ x _
        (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdx (hLpV.inSpan_sub (by decide) h))))))))))]
    exact ⟨sb, tradeCoreLite_of_activeLegStep dData mData fLData fSData s sb hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hMem (c1.trans c2), hk⟩
  · exact ⟨s, TradeCoreLitePost.refl 0 s, hNF⟩

private theorem tradeCore_lite_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 720)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreLitePost dData mData fLData fSData 720 s s' := by
  have hOfAcc := fun {n st st'} hA hCS => TradeCoreLitePost.of_accMem (n := n) (s := st) (s' := st') hd hm hfL hfS hDFL hDFS hMFL hMFS hA hCS
  have hOfPfl := fun {n st st'} hM hCS => TradeCoreLitePost.of_pflOnly (n := n) (s := st) (s' := st') hd hm hfL hfS hDFL hDFS hMFL hMFS hM hCS
  have hSyncL : ∀ (slot cur : UInt64) (st st' : SvmState), slot.toNat < 8 → StackRoom st 40 →
      Program.syncLegMargins mData fLData slot cur st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 40 st st' :=
    fun slot cur st st' hi hsp hs =>
      let ⟨hM, _, _⟩ := kernel_syncLegMargins_spec mData fLData slot cur st st' hfL hi hsp hs
      hOfPfl (memEqOutside_weaken hM fun _ h => h.elim Or.inl fun hp => Or.inr (Or.inl (syncLegFootprint_to_pflMutable hfL hi hp)))
        (syncLegMargins_cs hfL hi hsp hs)
  have hSyncS : ∀ (slot cur : UInt64) (st st' : SvmState), slot.toNat < 8 → StackRoom st 40 →
      Program.syncLegMargins mData fSData slot cur st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 40 st st' :=
    fun slot cur st st' hi hsp hs =>
      let ⟨hM, _, _⟩ := kernel_syncLegMargins_spec mData fSData slot cur st st' hfS hi hsp hs
      hOfPfl (memEqOutside_weaken hM fun _ h => h.elim Or.inl fun hp => Or.inr (Or.inr (syncLegFootprint_to_pflMutable hfS hi hp)))
        (syncLegMargins_cs hfS hi hsp hs)
  have hFreeL : ∀ (slot : UInt64) (st st' : SvmState), slot.toNat < 8 →
      Program.freeLegIfEmpty fLData slot st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 0 st st' :=
    fun slot st st' hi hf =>
      let ⟨hM, _, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slot st st' hfL hi hf
      hOfPfl (memEqOutside_weaken hM fun _ h => Or.inr (Or.inl (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hi h2))))))))
        (freeLegIfEmpty_cs hfL hi hf)
  have hFreeS : ∀ (slot : UInt64) (st st' : SvmState), slot.toNat < 8 →
      Program.freeLegIfEmpty fSData slot st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 0 st st' :=
    fun slot st st' hi hf =>
      let ⟨hM, _, _, _⟩ := kernel_freeLegIfEmpty_spec fSData slot st st' hfS hi hf
      hOfPfl (memEqOutside_weaken hM fun _ h => Or.inr (Or.inr (h.elim Or.inl fun h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hi h2))))))))
        (freeLegIfEmpty_cs hfS hi hf)
  have hReqIm : ∀ (fD fresh cur : UInt64) (st st' : SvmState), PflPtrValid fD → StackRoom st 192 →
      Program.requirePortfolioIm fD fresh cur st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 192 st st' :=
    fun fD fresh cur st st' hfP hsp hi =>
      let ⟨hA, _, _⟩ := kernel_requirePortfolioIm_spec fD fresh cur st st' hfP hsp hi
      hOfAcc hA (requirePortfolioIm_cs hsp hi)
  have hSprLS : ∀ (qty ep : UInt64) (cl : Bool) (st st' : SvmState), StackRoom st 16 →
      Program.applyExecSpread mData fLData fSData qty ep cl st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 16 st st' :=
    fun qty ep cl st st' hsp hs =>
      let ⟨hM, _, _, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty ep cl st st' hfL hfS hLS hsp hs
      hOfPfl (memEqOutside_weaken hM fun _ h => h.elim Or.inl fun hp => Or.inr (hp.elim
        (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl)))) (fun hr => Or.inr (Or.inr (Or.inr (Or.inl hr))))))
        (applyExecSpread_cs hfL hfS hsp hs)
  have hSprSL : ∀ (qty ep : UInt64) (cl : Bool) (st st' : SvmState), StackRoom st 16 →
      Program.applyExecSpread mData fSData fLData qty ep cl st = .ok () st' → TradeCoreLitePost dData mData fLData fSData 16 st st' :=
    fun qty ep cl st st' hsp hs =>
      let ⟨hM, _, _, _⟩ := kernel_applyExecSpread_spec mData fSData fLData qty ep cl st st' hfS hfL (spansDisjoint_symm hLS) hsp hs
      hOfPfl (memEqOutside_weaken hM fun _ h => h.elim Or.inl fun hp => Or.inr (hp.elim
        (fun hr => Or.inr (Or.inr (Or.inr (Or.inl hr)))) (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl))))))
        (applyExecSpread_cs hfS hfL hsp hs)
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have ⟨_, hAccClk, _⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hPClk := hOfAcc hAccClk (getClockSlot_cs (hSp.mono (by omega)) hClk)
  have hSpClk : StackRoom sClk 680 := hPClk.2.1.1.room_after (need := 680) hSp
  have hok := bind_loadU64_ok hok
  have hTailLog : ∀ (sBody : SvmState), TradeCoreLitePost dData mData fLData fSData 680 sClk sBody →
      (do let __do_lift ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
            (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) sBody = .ok () s' →
      TradeCoreLitePost dData mData fLData fSData 720 s s' := fun sBody hPB hLog => by
    have hLog := bind_loadU64_ok hLog
    have ⟨hMemL, hSpL⟩ := log64_spec _ _ _ _ _ sBody s' hLog
    have hPL := hOfAcc (fun x _ => by rw [hMemL])
      (⟨by unfold StackStep; rw [hSpL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩, fun x _ _ => by rw [hMemL]⟩ : CallerStackStep 0 sBody s')
    exact ((hPClk.trans hPB).trans hPL).mono (by omega)
  rcases ite_sol_cases hok with hMode0 | hNot0
  · -- MODE 0
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hMode0 := bind_loadU8_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hFL, hMode0⟩
    have ⟨hIdxL, _, hM1⟩ := findOrAllocLegSlot_spec fLData _ _ slotL sClk s1 hfL hFL
    have hP1 := hOfPfl (memEqOutside_weaken hM1 fun _ hr => Or.inr (Or.inl (hr.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL h)))))))) (findOrAllocLegSlot_cs hfL hFL).1
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
    have ⟨hIdxS, _, hM2⟩ := findOrAllocLegSlot_spec fSData _ _ slotS s1 s2 hfS hFS
    have hP2 := hOfPfl (memEqOutside_weaken hM2 fun _ hr => Or.inr (Or.inr (hr.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS h)))))))) (findOrAllocLegSlot_cs hfS hFS).1
    have hP02 := hP1.trans hP2; have hSp2 : StackRoom s2 680 := hP02.2.1.1.room_after (need := 680) hSpClk
    have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfL, s3, hSetL, hMode0⟩
    have hP3 := tradeCoreLite_of_settleL dData mData fLData fSData slotL curSlot sfL s2 s3 hd hm hfL hIdxL hDM hDFL hMFL (hSp2.mono (by omega)) hSetL
    have hSp3 : StackRoom s3 624 := hP3.2.1.1.room_after (need := 624) hSp2
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfS, s4, hSetS, hMode0⟩
    have hP4 := (tradeCoreLite_of_settleL dData mData fSData fLData slotS curSlot sfS s3 s4 hd hm hfS hIdxS hDM hDFS hMFS (hSp3.mono (by omega)) hSetS).symm_pfl
    have hSp4 : StackRoom s4 568 := hP4.2.1.1.room_after (need := 568) hSp3
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩
    have hP5 := hSprLS _ _ true s4 s5 (hSp4.mono (by omega)) hSpr
    have hP05 := ((hP02.trans hP3).trans hP4).trans hP5
    have hSp5 : StackRoom s5 552 := hP5.2.1.1.room_after (need := 552) hSp4
    have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', _, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', _, hMode0⟩
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨openNot, s6, hON, hMode0⟩
    have hP6 := hOfAcc (WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hSp5.2 hON) (mulDiv64Ceil_cs (hSp5.mono (by omega)) hON)
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hSp6 : StackRoom s6 544 := hP6.2.1.1.room_after (need := 544) hSp5
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
    have ⟨hA7, _, _⟩ := postAdlRawAddU64_spec _ _ _ rawAddL s6 s7 (hSp6.mono (by omega)) hRAL
    have hP7 := hOfAcc hA7 (postAdlRawAddU64_cs (hSp6.mono (by omega)) hRAL)
    have hSp7 : StackRoom s7 536 := hP7.2.1.1.room_after (need := 536) hSp6
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
    have ⟨hA8, _, _⟩ := postAdlRawAddU64_spec _ _ _ rawAddS s7 s8 (hSp7.mono (by omega)) hRAS
    have hP8 := hOfAcc hA8 (postAdlRawAddU64_cs (hSp7.mono (by omega)) hRAS)
    have hSp8 : StackRoom s8 528 := hP8.2.1.1.room_after (need := 528) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', _, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', _, hMode0⟩
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFeeC, hMode0⟩
    have ⟨_, hA9, _⟩ := computeMarginReq_spec _ _ _ fee s8 s9 (hSp8.mono (by omega)) hFeeC
    have hP9 := hOfAcc hA9 (computeMarginReq_cs (hSp8.mono (by omega)) hFeeC)
    have hP09 := (((hP05.trans hP6).trans hP7).trans hP8).trans hP9
    have hSp9 : StackRoom s9 512 := hP9.2.1.1.room_after (need := 512) hSp8
    have hFeeBlock : ∃ s10, TradeCoreLitePost dData mData fLData fSData 24 s9 s10 ∧
        (do if (s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = true then
              storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
              storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong)
              Program.addU64At mData MktOff.activeLegs 1
            if (s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = true then
              storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
              storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
              Program.addU64At mData MktOff.activeLegs 1
            Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
            Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
            storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.syncLegMargins mData fLData slotL curSlot
            Program.syncLegMargins mData fSData slotS curSlot
            Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
            Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
            let __do_lift ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
              (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s10 = .ok () s' := by
      rcases ite_sol_cases hMode0 with hFeePos | hFeeZero
      · have hFeePos := bind_loadU64_ok hFeePos; have hFeePos := bind_loadU64_ok hFeePos
        have ⟨_, hFeePos⟩ := bind_require_ok hFeePos
        rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, sa, hStL, hFeePos⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, sb, hStS, hFeePos⟩
        rcases bind_pureM_ok (PureM.checkedAdd64 fee fee) hFeePos with ⟨totFee, _, hFeePos⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, sc, hCr, hFeePos⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, s10, hEw, hRest⟩
        have cSt := (CallerStackStep.of_storeU64 hfL (by decide) hStL).trans (CallerStackStep.of_storeU64 hfS (by decide) hStS)
        rw [storeU64_ok_iff] at hStL hStS
        have hPab := hOfPfl (fun x hx => by
          rw [hStS, mem_writeU64_outside_span _ _ x _ (hfS.off_noWrap (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
              hStL, mem_writeU64_outside_span _ _ x _ (hfL.off_noWrap (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))))]) cSt
        have hPbc := tradeCoreLite_of_creditAndEwma dData mData fLData fSData totFee _ _ _ _ _ sb sc s10 hd hm hDM
          (hPab.2.1.1.room_after (need := 24) (hSp9.mono (by omega))) hCr hEw
        exact ⟨s10, (hPab.trans hPbc).mono (by omega), hRest⟩
      · exact ⟨s9, TradeCoreLitePost.refl 24 s9, hFeeZero⟩
    rcases hFeeBlock with ⟨s10, hP10, hMode0⟩
    have hSp10 : StackRoom s10 488 := hP10.2.1.1.room_after (need := 488) hSp9
    obtain ⟨s11, hP11, hMode0⟩ := flatOpen_lite_jp hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hIdxL hMode0
    obtain ⟨s12, hP12', hMode0⟩ := flatOpen_lite_jp hd hm hfS hfL hDM hDFS hDFL hMFS hMFL hIdxS hMode0
    have hP12 := hP12'.symm_pfl
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s13, hAddL, hMode0⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s14, hAddS, hMode0⟩
    have hLpLV := legPtrAt_spanValid hfL hIdxL; have hLpSV := legPtrAt_spanValid hfS hIdxS
    have ⟨hM13, _, _⟩ := addU64At_step hLpLV (by decide) hAddL
    have ⟨hM14, _, _⟩ := addU64At_step hLpSV (by decide) hAddS
    have hP134 := hOfPfl (fun x hx => by
        rw [hM14 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS (hLpSV.inSpan_sub (by decide) h)))))))))),
            hM13 x (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL (hLpLV.inSpan_sub (by decide) h))))))))))] )
      ((CallerStackStep.of_addU64At hLpLV (by decide) hAddL).trans (CallerStackStep.of_addU64At hLpSV (by decide) hAddS))
    have hSp14 : StackRoom s14 488 := ((hP11.trans hP12).trans hP134).2.1.1.room_after (need := 488) hSp10
    obtain ⟨s15, hP15, hMode0⟩ := oiAdlSixStores_lite_bind hd hm hDM (hSp14.mono (by omega)) hMode0
    have hSp15 : StackRoom s15 472 := hP15.2.1.1.room_after (need := 472) hSp14
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s16, hSyL, hMode0⟩
    have hP16 := hSyncL slotL curSlot s15 s16 hIdxL (hSp15.mono (by omega)) hSyL
    have hSp16 : StackRoom s16 432 := hP16.2.1.1.room_after (need := 432) hSp15
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s17, hSyS, hMode0⟩
    have hP17 := hSyncS slotS curSlot s16 s17 hIdxS (hSp16.mono (by omega)) hSyS
    have hSp17 : StackRoom s17 392 := hP17.2.1.1.room_after (need := 392) hSp16
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s18, hImL, hMode0⟩
    have hP18 := hReqIm fLData _ curSlot s17 s18 hfL (hSp17.mono (by omega)) hImL
    have hSp18 : StackRoom s18 200 := hP18.2.1.1.room_after (need := 200) hSp17
    rcases (bind_ok_iff _ _ _ _ _).mp hMode0 with ⟨_, s19, hImS, hLog⟩
    have hP19 := hReqIm fSData _ curSlot s18 s19 hfS (hSp18.mono (by omega)) hImS
    exact hTailLog s19 (((((((((hP09.trans hP10).trans hP11).trans hP12).trans hP134).trans hP15).trans hP16).trans hP17).trans hP18).trans hP19 |>.mono (by omega)) hLog
  · rcases ite_sol_cases hNot0 with hMode1 | hNot1
    · -- MODE 1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode1 with ⟨slotL, _, hMode1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hMode1 with ⟨slotS, _, hMode1⟩
      have ⟨hSLt, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSLt
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSLt.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSLt.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1; have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
      have hP1 := tradeCoreLite_of_settleL dData mData fLData fSData slotL curSlot sfL sClk s1 hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL
      have hSp1 : StackRoom s1 624 := hP1.2.1.1.room_after (need := 624) hSpClk
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
      have hP2 := (tradeCoreLite_of_settleL dData mData fSData fLData slotS curSlot sfS s1 s2 hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega)) hSetS).symm_pfl
      have hSp2 : StackRoom s2 568 := hP2.2.1.1.room_after (need := 568) hSp1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      obtain ⟨_, s3, hP3, hMode1⟩ := mulDivCap_lite_jp hd hm hfL hfS hDFL hDFS hMFL hMFS (hSp2.mono (by omega)) hMode1
      have hSp3 : StackRoom s3 560 := hP3.2.1.1.room_after (need := 560) hSp2
      obtain ⟨_, s4, hP4, hMode1⟩ := mulDivCap_lite_jp hd hm hfL hfS hDFL hDFS hMFL hMFS (hSp3.mono (by omega)) hMode1
      have hSp4 : StackRoom s4 552 := hP4.2.1.1.room_after (need := 552) hSp3
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s5, hRedL, hMode1⟩
      have ⟨hA5, _, _⟩ := proportionalRawRedU64_spec _ _ _ _ redL s4 s5 (hSp4.mono (by omega)) hRedL
      have hP5 := hOfAcc hA5 (proportionalRawRedU64_cs (hSp4.mono (by omega)) hRedL)
      have hSp5 : StackRoom s5 544 := hP5.2.1.1.room_after (need := 544) hSp4
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s6, hRedS, hMode1⟩
      have ⟨hA6, _, _⟩ := proportionalRawRedU64_spec _ _ _ _ redS s5 s6 (hSp5.mono (by omega)) hRedS
      have hP6 := hOfAcc hA6 (proportionalRawRedU64_cs (hSp5.mono (by omega)) hRedS)
      have hSp6 : StackRoom s6 536 := hP6.2.1.1.room_after (need := 536) hSp5
      have ⟨_, hMode1⟩ := bind_require_ok hMode1; have ⟨_, hMode1⟩ := bind_require_ok hMode1
      obtain ⟨s7, hP7, hMode1⟩ := oiAdlSixStores_lite_bind hd hm hDM (hSp6.mono (by omega)) hMode1
      have hSp7 : StackRoom s7 520 := hP7.2.1.1.room_after (need := 520) hSp6
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s8a, hStL, hMode1⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s8, hStS, hMode1⟩
      have hLpLV := legPtrAt_spanValid hfL hIdxL; have hLpSV := legPtrAt_spanValid hfS hIdxS
      have c8 := (CallerStackStep.of_storeU64 hLpLV (by decide) hStL).trans (CallerStackStep.of_storeU64 hLpSV (by decide) hStS)
      rw [storeU64_ok_iff] at hStL hStS
      have hP8 := hOfPfl (fun x hx => by
        rw [hStS, mem_writeU64_outside_span _ _ x _ (hLpSV.off_noWrap (by decide) (by decide)).2.1
              (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS (hLpSV.inSpan_sub (by decide) h)))))))))),
            hStL, mem_writeU64_outside_span _ _ x _ (hLpLV.off_noWrap (by decide) (by decide)).2.1
              (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL (hLpLV.inSpan_sub (by decide) h))))))))))]) c8
      obtain ⟨s9, hP9, hMode1⟩ := flatClose_lite_jp hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hIdxL hMode1
      obtain ⟨s10, hP10', hMode1⟩ := flatClose_lite_jp hd hm hfS hfL hDM hDFS hDFL hMFS hMFL hIdxS hMode1
      have hP10 := hP10'.symm_pfl
      have hSp10 : StackRoom s10 520 := ((hP8.trans hP9).trans hP10).2.1.1.room_after (need := 520) hSp7
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s11, hSyL, hMode1⟩
      have hP11 := hSyncL slotL curSlot s10 s11 hIdxL (hSp10.mono (by omega)) hSyL
      have hSp11 : StackRoom s11 480 := hP11.2.1.1.room_after (need := 480) hSp10
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s12, hSyS, hMode1⟩
      have hP12 := hSyncS slotS curSlot s11 s12 hIdxS (hSp11.mono (by omega)) hSyS
      have hSp12 : StackRoom s12 440 := hP12.2.1.1.room_after (need := 440) hSp11
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s13, hSpr, hMode1⟩
      have hP13 := hSprSL _ _ _ s12 s13 (hSp12.mono (by omega)) hSpr
      have hSp13 : StackRoom s13 424 := hP13.2.1.1.room_after (need := 424) hSp12
      have hMode1 := bind_loadU64_ok hMode1
      have hIm14 : ∃ s14, TradeCoreLitePost dData mData fLData fSData 192 s13 s14 ∧
          (do Program.freeLegIfEmpty fLData slotL
              Program.freeLegIfEmpty fSData slotS
              let __do_lift ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
                (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s14 = .ok () s' := by
        rcases ite_sol_cases hMode1 with hOut | hSkip
        · rcases ite_sol_cases hOut with hS | hL
          · rw [bind_ok_iff] at hS; rcases hS with ⟨_, s14, hImS, hRest⟩
            exact ⟨s14, hReqIm fSData _ curSlot s13 s14 hfS (hSp13.mono (by omega)) hImS, hRest⟩
          · rw [bind_ok_iff] at hL; rcases hL with ⟨_, s14, hImL, hRest⟩
            exact ⟨s14, hReqIm fLData _ curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL, hRest⟩
        · exact ⟨s13, TradeCoreLitePost.refl 192 s13, hSkip⟩
      rcases hIm14 with ⟨s14, hP14, hMode1⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s15, hFrL, hMode1⟩
      have hP15 := hFreeL slotL s14 s15 hIdxL hFrL
      rcases (bind_ok_iff _ _ _ _ _).mp hMode1 with ⟨_, s16, hFrS, hLog⟩
      have hP16 := hFreeS slotS s15 s16 hIdxS hFrS
      exact hTailLog s16 ((((((((((((((((hP1.trans hP2).trans hP3).trans hP4).trans hP5).trans hP6).trans hP7).trans hP8).trans hP9).trans hP10).trans hP11).trans hP12).trans hP13).trans hP14).trans hP15).trans hP16).mono (by omega)) hLog
    · rcases ite_sol_cases hNot1 with hMode23 | hErr
      · -- MODE 2 / MODE 3
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rcases if_unit_jp_elim hMode23 with ⟨s0f, hFrO, hMode23⟩
        have hs0f : s0f = sClk := hFrO.elim (fun h => checkOracleFresh_pure mData curSlot sClk () s0f h) id
        subst s0f
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode23 with ⟨slotSell, _, hMode23⟩
        have ⟨hSLt, hMode23⟩ := bind_require_ok hMode23
        have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSLt)
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hFB, hMode23⟩
        have ⟨hIdxBuy, _, hM1⟩ := findOrAllocLegSlot_spec fSData _ _ slotBuy sClk s1 hfS hFB
        have hP1 := hOfPfl (memEqOutside_weaken hM1 fun _ hr => Or.inr (Or.inr (hr.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy h)))))))) (findOrAllocLegSlot_cs hfS hFB).1
        have hSp1 : StackRoom s1 680 := hP1.2.1.1.room_after (need := 680) hSpClk
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sf1, s2, hSet1, hMode23⟩
        have hP2 := tradeCoreLite_of_settleL dData mData fLData fSData slotSell curSlot sf1 s1 s2 hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega)) hSet1
        have hSp2 : StackRoom s2 624 := hP2.2.1.1.room_after (need := 624) hSp1
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sf2, s3, hSet2, hMode23⟩
        have hP3 := (tradeCoreLite_of_settleL dData mData fSData fLData slotBuy curSlot sf2 s2 s3 hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2.mono (by omega)) hSet2).symm_pfl
        have hSp3 : StackRoom s3 568 := hP3.2.1.1.room_after (need := 568) hSp2
        have hMode23 := bind_loadU64_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        obtain ⟨_, s4, hP4, hMode23⟩ := mulDivCap_lite_jp hd hm hfL hfS hDFL hDFS hMFL hMFS (hSp3.mono (by omega)) hMode23
        have hSp4 : StackRoom s4 560 := hP4.2.1.1.room_after (need := 560) hSp3
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s5, hRX, hMode23⟩
        have ⟨hA5, _, _⟩ := proportionalRawRedU64_spec _ _ _ _ rawXfer s4 s5 (hSp4.mono (by omega)) hRX
        have hP5 := hOfAcc hA5 (proportionalRawRedU64_cs (hSp4.mono (by omega)) hRX)
        have hSp5 : StackRoom s5 552 := hP5.2.1.1.room_after (need := 552) hSp4
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s6, hStR, hMode23⟩
        have hLpSellV := legPtrAt_spanValid hfL hIdxSell; have hLpBuyV := legPtrAt_spanValid hfS hIdxBuy
        have c6 := CallerStackStep.of_storeU64 hLpSellV (by decide) hStR; rw [storeU64_ok_iff] at hStR
        have hP6 := hOfPfl (fun x hx => by
          rw [hStR, mem_writeU64_outside_span _ _ x _ (hLpSellV.off_noWrap (by decide) (by decide)).2.1
            (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxSell (hLpSellV.inSpan_sub (by decide) h))))))))))]) c6
        obtain ⟨s7, hP7, hMode23⟩ := flatClose_lite_jp hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hIdxSell hMode23
        have hSp7 : StackRoom s7 552 := (hP6.trans hP7).2.1.1.room_after (need := 552) hSp5
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s8, hSySell, hMode23⟩
        have hP8 := hSyncL slotSell curSlot s7 s8 hIdxSell (hSp7.mono (by omega)) hSySell
        have hSp8 : StackRoom s8 512 := hP8.2.1.1.room_after (need := 512) hSp7
        rcases if_val_jp_elim hMode23 with ⟨_, s9, hSprB, hMode23⟩
        have hP9 : TradeCoreLitePost dData mData fLData fSData 16 s8 s9 :=
          hSprB.elim (hSprSL _ _ true s8 s9 (hSp8.mono (by omega))) (hSprLS _ _ true s8 s9 (hSp8.mono (by omega)))
        have hSp9 : StackRoom s9 496 := hP9.2.1.1.room_after (need := 496) hSp8
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s10, hFeeC, hMode23⟩
        have ⟨_, hA10, _⟩ := computeMarginReq_spec _ _ _ fee s9 s10 (hSp9.mono (by omega)) hFeeC
        have hP10 := hOfAcc hA10 (computeMarginReq_cs (hSp9.mono (by omega)) hFeeC)
        have hSp10 : StackRoom s10 480 := hP10.2.1.1.room_after (need := 480) hSp9
        have hP11_blk : ∃ s11, TradeCoreLitePost dData mData fLData fSData 24 s10 s11 ∧
            (do if (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true then
                  storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT)
                  storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.kLong else MktOff.kShort))
                  Program.addU64At mData MktOff.activeLegs 1
                Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                Program.syncLegMargins mData fSData slotBuy curSlot
                Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
                if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != s9.readU64 (mData + MktOff.markPrice)) = true then
                  if (((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < s9.readU64 (mData + MktOff.markPrice))) ||
                      (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > s9.readU64 (mData + MktOff.markPrice)))) = true) then
                    Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
                Program.freeLegIfEmpty fLData slotSell
                let __do_lift ← loadU64 mData MktOff.markPrice
                log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
                  (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s11 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hFeePos | hFeeZero
          · have hFeePos := bind_loadU64_ok hFeePos; have ⟨_, hFeePos⟩ := bind_require_ok hFeePos
            rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, sa, hStC, hFeePos⟩
            rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, sb, hCr, hFeePos⟩
            rcases (bind_ok_iff _ _ _ _ _).mp hFeePos with ⟨_, s11, hEw, hRest⟩
            have cSt := CallerStackStep.of_storeU64 hfS (by decide) hStC; rw [storeU64_ok_iff] at hStC
            have hPa := hOfPfl (fun x hx => by
              rw [hStC, mem_writeU64_outside_span _ _ x _ (hfS.off_noWrap (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]) cSt
            have hPb := tradeCoreLite_of_creditAndEwma dData mData fLData fSData fee _ _ _ _ _ sa sb s11 hd hm hDM
              (hPa.2.1.1.room_after (need := 24) (hSp10.mono (by omega))) hCr hEw
            exact ⟨s11, (hPa.trans hPb).mono (by omega), hRest⟩
          · exact ⟨s10, TradeCoreLitePost.refl 24 s10, hFeeZero⟩
        rcases hP11_blk with ⟨s11, hP11, hMode23⟩
        have hSp11 : StackRoom s11 456 := hP11.2.1.1.room_after (need := 456) hSp10
        obtain ⟨s12, hP12', hMode23⟩ := flatOpen_lite_jp hd hm hfS hfL hDM hDFS hDFL hMFS hMFL hIdxBuy hMode23
        have hP12 := hP12'.symm_pfl
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s13, hAddB, hMode23⟩
        have ⟨hM13, _, _⟩ := addU64At_step hLpBuyV (by decide) hAddB
        have hP13 := hOfPfl (fun x hx => hM13 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy (hLpBuyV.inSpan_sub (by decide) h)))))))))))
          (CallerStackStep.of_addU64At hLpBuyV (by decide) hAddB)
        have hSp13 : StackRoom s13 456 := (hP12.trans hP13).2.1.1.room_after (need := 456) hSp11
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s14, hSyB, hMode23⟩
        have hP14 := hSyncS slotBuy curSlot s13 s14 hIdxBuy (hSp13.mono (by omega)) hSyB
        have hSp14 : StackRoom s14 416 := hP14.2.1.1.room_after (need := 416) hSp13
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s15, hImB, hMode23⟩
        have hP15 := hReqIm fSData _ curSlot s14 s15 hfS (hSp14.mono (by omega)) hImB
        have hSp15 : StackRoom s15 224 := hP15.2.1.1.room_after (need := 224) hSp14
        have hIm16 : ∃ s16, TradeCoreLitePost dData mData fLData fSData 192 s15 s16 ∧
            (do Program.freeLegIfEmpty fLData slotSell
                let __do_lift ← loadU64 mData MktOff.markPrice
                log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
                  (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s16 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hOut | hSkip
          · rcases ite_sol_cases hOut with hImL | hSkip2
            · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s16, hImL, hRest⟩
              exact ⟨s16, hReqIm fLData _ curSlot s15 s16 hfL (hSp15.mono (by omega)) hImL, hRest⟩
            · exact ⟨s15, TradeCoreLitePost.refl 192 s15, hSkip2⟩
          · exact ⟨s15, TradeCoreLitePost.refl 192 s15, hSkip⟩
        rcases hIm16 with ⟨s16, hP16, hMode23⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hMode23 with ⟨_, s17, hFrSell, hLog⟩
        have hP17 := hFreeL slotSell s16 s17 hIdxSell hFrSell
        exact hTailLog s17 (((((((((((((((((hP1.trans hP2).trans hP3).trans hP4).trans hP5).trans hP6).trans hP7).trans hP8).trans hP9).trans hP10).trans hP11).trans hP12).trans hP13).trans hP14).trans hP15).trans hP16).trans hP17).mono (by omega)) hLog
      · unfold SolanaM.fail at hErr; cases hErr

private theorem tradeNettedCore_lite_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreLitePost dData mData fBuyer fSeller 2232 s s' := by
  have hOfAcc := fun {n st st'} hA hCS => TradeCoreLitePost.of_accMem (n := n) (s := st) (s' := st') hd hm hfB hfS hDFB hDFS hMFB hMFS hA hCS
  have hHiLt := STACK_MEM_HI.toNat_lt
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok; have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have hP1 := hOfAcc (kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB).1 (legCloseCapU64_cs (hSp.mono (by omega)) hCB)
  have hSp1 : StackRoom s1 2224 := hP1.2.1.1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have hP2 := hOfAcc (kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS).1 (legCloseCapU64_cs (hSp1.mono (by omega)) hCS)
  have hSp2 : StackRoom s2 2216 := hP2.2.1.1.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAl, hok⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl; rcases hAl with ⟨rfl, rfl⟩
  have hSubN : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by have := hSp2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  have hCS_al : CallerStackStep 40 s2 { s2 with stackSp := s2.stackSp - 40 } :=
    ⟨⟨by dsimp only; rw [hSubN]; exact Nat.le_refl _, by dsimp only; rw [hSubN]; exact Nat.sub_le _ _⟩, fun _ _ _ => rfl⟩
  have hSp3a : StackRoom { s2 with stackSp := s2.stackSp - 40 } 2176 := hCS_al.1.room_after (need := 2176) hSp2
  have hP_al := TradeCoreLitePost.of_accMem (s := s2) (s' := { s2 with stackSp := s2.stackSp - 40 }) hd hm hfB hfS hDFB hDFS hMFB hMFS (fun _ _ => rfl) hCS_al
  -- Helper: write subArgs field while preserving caller stack above `s2.stackSp` (note: `subArgs` is in `[s2.stackSp - 40, s2.stackSp)`!)
  have hSubSt64 : ∀ (o v : UInt64) (st st' : SvmState), st.stackSp.toNat ≤ s2.stackSp.toNat - 40 → o.toNat + 8 ≤ 40 →
      storeU64 (s2.stackSp - 40) o v st = .ok () st' →
      AccMemUnchanged st st' ∧ StackStep st st' 0 ∧ (∀ x : UInt64, s2.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → st'.mem x = st.mem x) :=
    fun o v st st' hst hfit h => by
      have hNW : ((s2.stackSp - 40) + o).toNat + 8 ≤ 2 ^ 64 := by rw [u64_add_toNat_noWrap (by have := hSp2.1; have := hSp2.2; omega)]; have := hSp2.2; omega
      have ⟨sp, _, _, _, fr⟩ := storeU64_step hNW h
      exact ⟨fun x hx => fr x (Or.inr (by rw [u64_add_toNat_noWrap (by have := hSp2.1; have := hSp2.2; omega)]; have := hSp2.1; have := hSp2.2; omega)),
             ⟨by rw [sp]; exact Nat.le_refl _, by rw [sp]; exact Nat.le_refl _⟩,
             fun x hx _ => fr x (Or.inr (by rw [u64_add_toNat_noWrap (by have := hSp2.1; have := hSp2.2; omega)]; have := hSp2.1; omega))⟩
  have hSubSt8 : ∀ (o : UInt64) (v : UInt8) (st st' : SvmState), st.stackSp.toNat ≤ s2.stackSp.toNat - 40 → o.toNat + 1 ≤ 40 →
      storeU8 (s2.stackSp - 40) o v st = .ok () st' →
      AccMemUnchanged st st' ∧ StackStep st st' 0 ∧ (∀ x : UInt64, s2.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → st'.mem x = st.mem x) :=
    fun o v st st' hst hfit h => by
      have ⟨sp, _, _, _, fr⟩ := storeU8_step h
      exact ⟨fun x hx => fr x (by rw [u64_add_toNat_noWrap (by have := hSp2.1; have := hSp2.2; omega)]; have := hSp2.1; have := hSp2.2; omega),
             ⟨by rw [sp]; exact Nat.le_refl _, by rw [sp]; exact Nat.le_refl _⟩,
             fun x hx _ => fr x (by rw [u64_add_toNat_noWrap (by have := hSp2.1; have := hSp2.2; omega)]; have := hSp2.1; omega)⟩
  -- Define a local `SubStep` that tracks caller-stack preservation above `s2.stackSp` (since `subArgs` sits in `[s2.stackSp - 40, s2.stackSp)`)
  let SubLite (n : Nat) (st st' : SvmState) : Prop :=
    memEqOutside st'.mem st.mem (MemStackOr (TradeCoreFootprint dData mData fBuyer fSeller)) ∧
    StackStep st st' n ∧
    (∀ x : UInt64, s2.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → st'.mem x = st.mem x) ∧
    ((st'.readU64 (dData + DexOff.totalCapital)).toNat + (st'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (st'.readU64 (dData + DexOff.totalResidual)).toNat + (st'.readU64 (dData + DexOff.totalRewards)).toNat =
     (st.readU64 (dData + DexOff.totalCapital)).toNat + (st.readU64 (dData + DexOff.totalInsurance)).toNat +
      (st.readU64 (dData + DexOff.totalResidual)).toNat + (st.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (st.readU8 (mData + MktOff.deficitMode) = 0 → st'.readU8 (mData + MktOff.deficitMode) = 0) ∧
    (SvmMktFlatAdlOne mData st → SvmMktFlatAdlOne mData st')
  have hSubTrans : ∀ {n1 n2 st1 st2 st3}, SubLite n1 st1 st2 → SubLite n2 st2 st3 → SubLite (n1 + n2) st1 st3 :=
    fun h1 h2 => ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), h1.2.1.trans h2.2.1,
      fun x hx1 hx2 => (h2.2.2.1 x hx1 hx2).trans (h1.2.2.1 x hx1 hx2),
      h2.2.2.2.1.trans h1.2.2.2.1, fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h), fun h => h2.2.2.2.2.2 (h1.2.2.2.2.2 h)⟩
  have hSubMono : ∀ {n1 n2 st1 st2}, SubLite n1 st1 st2 → n1 ≤ n2 → SubLite n2 st1 st2 :=
    fun h hle => ⟨h.1, ⟨by have := h.2.1.1; omega, h.2.1.2⟩, h.2.2⟩
  have hSubRefl : ∀ n st, SubLite n st st := fun n st => ⟨memEqOutside_refl _ _, StackStep.refl st n, fun _ _ _ => rfl, rfl, id, id⟩
  have hSubOfLite : ∀ {n st1 st2}, st1.stackSp.toNat ≤ s2.stackSp.toNat → TradeCoreLitePost dData mData fBuyer fSeller n st1 st2 → SubLite n st1 st2 :=
    fun hle h => ⟨h.1, h.2.1.1, fun x hx1 hx2 => h.2.1.2 x (Nat.le_trans hle hx1) hx2, h.2.2⟩
  have hSubOfAcc : ∀ {n st1 st2}, AccMemUnchanged st1 st2 → StackStep st1 st2 n →
      (∀ x : UInt64, s2.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → st2.mem x = st1.mem x) → SubLite n st1 st2 := by
    intro n st1 st2 hA hSt hC
    have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → st2.readU64 (dData + o) = st1.readU64 (dData + o) := fun o hf' =>
      hd.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hA fun _ h => Or.inl h) (fun _ _ h => h)
    have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → st2.readU64 (mData + o) = st1.readU64 (mData + o) := fun o hf' =>
      hm.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hA fun _ h => Or.inl h) (fun _ _ h => h)
    have hDef : st2.readU8 (mData + MktOff.deficitMode) = st1.readU8 (mData + MktOff.deficitMode) :=
      hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hA fun _ h => Or.inl h) (fun h => h)
    exact ⟨memEqOutside_weaken hA fun _ h => Or.inl h, hSt, hC,
      by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
             hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
      fun h0 => by rw [hDef]; exact h0,
      fun hFl => by
        unfold SvmMktFlatAdlOne at hFl ⊢
        rw [hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
            hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]; exact hFl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s3b, hW1, hok⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s3c, hW2, hok⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, s3, hW3, hok⟩
  have h3a_sp : ({ s2 with stackSp := s2.stackSp - 40 } : SvmState).stackSp.toNat ≤ s2.stackSp.toNat - 40 := by dsimp only; omega
  have w1 := hSubSt64 0 _ _ _ h3a_sp (by decide) hW1
  have w2 := hSubSt64 24 _ _ _ (Nat.le_trans w1.2.1.2 h3a_sp) (by decide) hW2
  have w3 := hSubSt64 32 _ _ _ (Nat.le_trans w2.2.1.2 (Nat.le_trans w1.2.1.2 h3a_sp)) (by decide) hW3
  have hS3 := (hSubOfAcc w1.1 w1.2.1 w1.2.2 |> fun a => hSubTrans a (hSubOfAcc w2.1 w2.2.1 w2.2.2)) |> fun a => hSubTrans a (hSubOfAcc w3.1 w3.2.1 w3.2.2)
  have hS3_le : s3.stackSp.toNat ≤ s2.stackSp.toNat - 40 := Nat.le_trans hS3.2.1.2 h3a_sp
  have hSp3 : StackRoom s3 2176 := hS3.2.1.room_after (need := 2176) hSp3a
  -- Step 1: optional Mode 1 (`cBoth > 0`)
  let cBoth := if s.readU64 (argsPtr + 16) < (if closeB < closeS then closeB else closeS) then s.readU64 (argsPtr + 16) else (if closeB < closeS then closeB else closeS)
  let rem1 := s.readU64 (argsPtr + 16) - cBoth
  have hStep1 : ∃ s4, SubLite 720 s3 s4 ∧
      (have __do_jp := fun (__r : Unit) (rem2 : UInt64) =>
        if rem2 > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem2; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()
       if rem1 > 0 then do
         let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
         let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
         if remS > 0 then
           have cHo := if rem1 < remS then rem1 else remS
           do storeU64 (s2.stackSp - 40) 8 2; storeU64 (s2.stackSp - 40) 16 cHo; Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40); __do_jp () (rem1 - cHo)
         else if remB > 0 then
           have cHo := if rem1 < remB then rem1 else remB
           do storeU64 (s2.stackSp - 40) 8 3; storeU64 (s2.stackSp - 40) 16 cHo; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40); __do_jp () (rem1 - cHo)
         else __do_jp () rem1
       else __do_jp () rem1) s4 = .ok () s' := by
    rcases ite_sol_cases hok with hM1 | hSkip
    · rcases (bind_ok_iff _ _ _ _ _).mp hM1 with ⟨_, s31, hw1, hM1⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hM1 with ⟨_, s32, hw2, hM1⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hM1 with ⟨_, s33, hw3, hM1⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hM1 with ⟨_, s4, hTC, hRest⟩
      have a1 := hSubSt64 8 1 _ _ hS3_le (by decide) hw1
      have a2 := hSubSt8 9 _ _ _ (Nat.le_trans a1.2.1.2 hS3_le) (by decide) hw2
      have a3 := hSubSt64 16 _ _ _ (Nat.le_trans a2.2.1.2 (Nat.le_trans a1.2.1.2 hS3_le)) (by decide) hw3
      have hW := hSubTrans (hSubTrans (hSubOfAcc a1.1 a1.2.1 a1.2.2) (hSubOfAcc a2.1 a2.2.1 a2.2.2)) (hSubOfAcc a3.1 a3.2.1 a3.2.2)
      have hL := (tradeCore_lite_spec dData mData fSeller fBuyer (s2.stackSp - 40) s33 s4 hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS)
        (hW.2.1.room_after (need := 720) (hSp3.mono (by omega))) hTC).symm_pfl
      exact ⟨s4, hSubMono (hSubTrans hW (hSubOfLite (by have := hW.2.1.2; omega) hL)) (by omega), hRest⟩
    · exact ⟨s3, hSubRefl 720 s3, hSkip⟩
  rcases hStep1 with ⟨s4, hP34, hok⟩
  have hSp4 : StackRoom s4 1456 := hP34.2.1.room_after (need := 1456) hSp3
  have hS4_le : s4.stackSp.toNat ≤ s2.stackSp.toNat - 40 := Nat.le_trans hP34.2.1.2 hS3_le
  -- Step 2: optional Mode 2 / Mode 3 (`rem1 > 0`)
  have hStep2 : ∃ (rem2 : UInt64) (s5 : SvmState), SubLite 736 s4 s5 ∧
      (if rem2 > 0 then do storeU64 (s2.stackSp - 40) 8 0; storeU64 (s2.stackSp - 40) 16 rem2; Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40) else pure ()) s5 = .ok () s' := by
    rcases ite_sol_cases hok with hR1 | hR0
    · rw [bind_ok_iff] at hR1; rcases hR1 with ⟨remS, s4a, hCS1, hR1⟩
      have h4a := hOfAcc (kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS s4 s4a (hSp4.mono (by omega)) hCS1).1 (legCloseCapU64_cs (hSp4.mono (by omega)) hCS1)
      have hS4a := hSubOfLite (by omega) h4a
      have hSp4a : StackRoom s4a 1448 := hS4a.2.1.room_after (need := 1448) hSp4
      rw [bind_ok_iff] at hR1; rcases hR1 with ⟨remB, s4b, hCB1, hR1⟩
      have h4b := hOfAcc (kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB s4a s4b (hSp4a.mono (by omega)) hCB1).1 (legCloseCapU64_cs (hSp4a.mono (by omega)) hCB1)
      have hS4b := hSubOfLite (by have := hS4a.2.1.2; omega) h4b
      have hS4ab := hSubTrans hS4a hS4b
      have hSp4b : StackRoom s4b 1440 := hS4b.2.1.room_after (need := 1440) hSp4a
      have hS4b_le : s4b.stackSp.toNat ≤ s2.stackSp.toNat - 40 := Nat.le_trans hS4ab.2.1.2 hS4_le
      rcases ite_sol_cases hR1 with hM2 | hNot2
      · rcases (bind_ok_iff _ _ _ _ _).mp hM2 with ⟨_, sa, hw1, hM2⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hM2 with ⟨_, sb, hw2, hM2⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hM2 with ⟨_, s5, hTC, hTail⟩
        have a1 := hSubSt64 8 2 _ _ hS4b_le (by decide) hw1
        have a2 := hSubSt64 16 _ _ _ (Nat.le_trans a1.2.1.2 hS4b_le) (by decide) hw2
        have hW := hSubTrans (hSubOfAcc a1.1 a1.2.1 a1.2.2) (hSubOfAcc a2.1 a2.2.1 a2.2.2)
        have hL := (tradeCore_lite_spec dData mData fSeller fBuyer (s2.stackSp - 40) sb s5 hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS)
          (hW.2.1.room_after (need := 720) (hSp4b.mono (by omega))) hTC).symm_pfl
        exact ⟨_, s5, hSubMono (hSubTrans hS4ab (hSubTrans hW (hSubOfLite (by have := hW.2.1.2; omega) hL))) (by omega), hTail⟩
      · rcases ite_sol_cases hNot2 with hM3 | hSkip
        · rcases (bind_ok_iff _ _ _ _ _).mp hM3 with ⟨_, sa, hw1, hM3⟩
          rcases (bind_ok_iff _ _ _ _ _).mp hM3 with ⟨_, sb, hw2, hM3⟩
          rcases (bind_ok_iff _ _ _ _ _).mp hM3 with ⟨_, s5, hTC, hTail⟩
          have a1 := hSubSt64 8 3 _ _ hS4b_le (by decide) hw1
          have a2 := hSubSt64 16 _ _ _ (Nat.le_trans a1.2.1.2 hS4b_le) (by decide) hw2
          have hW := hSubTrans (hSubOfAcc a1.1 a1.2.1 a1.2.2) (hSubOfAcc a2.1 a2.2.1 a2.2.2)
          have hL := tradeCore_lite_spec dData mData fBuyer fSeller (s2.stackSp - 40) sb s5 hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS
            (hW.2.1.room_after (need := 720) (hSp4b.mono (by omega))) hTC
          exact ⟨_, s5, hSubMono (hSubTrans hS4ab (hSubTrans hW (hSubOfLite (by have := hW.2.1.2; omega) hL))) (by omega), hTail⟩
        · exact ⟨_, s4b, hSubMono hS4ab (by omega), hSkip⟩
    · exact ⟨_, s4, hSubRefl 736 s4, hR0⟩
  rcases hStep2 with ⟨rem2, s5, hP45, hStep3⟩
  have hSp5 : StackRoom s5 720 := hP45.2.1.room_after (need := 720) hSp4
  have hS5_le : s5.stackSp.toNat ≤ s2.stackSp.toNat - 40 := Nat.le_trans hP45.2.1.2 hS4_le
  -- Step 3: optional Mode 0 (`rem2 > 0`)
  have hP56 : SubLite 720 s5 s' := by
    rcases ite_sol_cases hStep3 with hM0 | hSkip
    · rcases (bind_ok_iff _ _ _ _ _).mp hM0 with ⟨_, sa, hw1, hM0⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hM0 with ⟨_, sb, hw2, hTC⟩
      have a1 := hSubSt64 8 0 _ _ hS5_le (by decide) hw1
      have a2 := hSubSt64 16 _ _ _ (Nat.le_trans a1.2.1.2 hS5_le) (by decide) hw2
      have hW := hSubTrans (hSubOfAcc a1.1 a1.2.1 a1.2.2) (hSubOfAcc a2.1 a2.2.1 a2.2.2)
      have hL := tradeCore_lite_spec dData mData fBuyer fSeller (s2.stackSp - 40) sb s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS
        (hW.2.1.room_after (need := 720) hSp5) hTC
      exact hSubMono (hSubTrans hW (hSubOfLite (by have := hW.2.1.2; omega) hL)) (by omega)
    · rw [pure_ok_iff] at hSkip; rcases hSkip with ⟨_, rfl⟩; exact hSubRefl 720 s'
  have hAllSub := hSubTrans (hSubTrans (hSubTrans hS3 hP34) hP45) hP56
  have hP2_end : TradeCoreLitePost dData mData fBuyer fSeller 2216 s2 s' :=
    ⟨fun x hx => (hAllSub.1 x hx).trans (hP_al.1 x hx),
     ⟨⟨by have := (hCS_al.1.trans hAllSub.2.1).1; omega, (hCS_al.1.trans hAllSub.2.1).2⟩, fun x hx1 hx2 => hAllSub.2.2.1 x hx1 hx2⟩,
     hAllSub.2.2.2.1.trans hP_al.2.2.1,
     fun h0 => hAllSub.2.2.2.2.1 (hP_al.2.2.2.1 h0),
     fun hFl => hAllSub.2.2.2.2.2 (hP_al.2.2.2.2 hFl)⟩
  exact ((hP1.trans hP2).trans hP2_end).mono (by omega)

/-- Full precondition-free compositional postcondition for `tradeCore` / `tradeNettedCore`:
    combines `TradeCoreLitePost` (unconditional `TradeCoreFootprint`, `CallerStackStep`,
    exact 4-bucket conservation, untouched `insurance`, `deficitMode = 0`) with 1-line
    `KernelSpecs.kernel_tradeCore_spec` / `kernel_tradeNettedCore_spec` lift for S1(a),
    ADL pro-rata, flat-side S1(a), and P4 pure-`Nat` value conservation! -/
private def TradeCoreExtPost (dData mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
  StackStep s s' nStack ∧
  ((s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
   (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
  s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
  (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
  (SvmMktNoBankruptcyNoAdl mData s → SvmMktFlatSideAdl mData s → SvmMktAdlProRataInv mData s →
    SvmMktNoBankruptcyNoAdl mData s' ∧ SvmMktFlatSideAdl mData s' ∧ SvmMktAdlProRataInv mData s' ∧
    (∃ gain loss haircut : Nat,
      haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat + gain))

private theorem TradeCoreExtPost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCoreExtPost dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCoreExtPost dData mData fLData fSData n2 s s' :=
  ⟨h.1, ⟨by have := h.2.1.1; omega, h.2.1.2⟩, h.2.2⟩

private theorem TradeCoreExtPost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCoreExtPost dData mData fSData fLData n s s') :
    TradeCoreExtPost dData mData fLData fSData n s s' :=
  ⟨memEqOutside_weaken h.1 (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)), h.2⟩

private theorem TradeCoreExtPost.pre_accMem {dData mData fLData fSData : Ptr} {n : Nat} {s sa s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hAcc : AccMemUnchanged s sa) (hSp : sa.stackSp = s.stackSp)
    (h : TradeCoreExtPost dData mData fLData fSData n sa s') :
    TradeCoreExtPost dData mData fLData fSData n s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sa.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAcc fun _ h => Or.inl h) (fun _ _ h => h)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAcc fun _ h => Or.inl h) (fun _ _ h => h)
  have hEqDef : sa.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) :=
    hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc fun _ h => Or.inl h) (fun h => h)
  refine ⟨fun x hx => (h.1 x hx).trans (hAcc x (fun hSt => hx (Or.inl hSt))),
    by unfold StackStep; rw [← hSp]; exact h.2.1,
    by rw [h.2.2.1, hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
           hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    h.2.2.2.1.trans (hEqM MktOff.insurance (by decide)),
    fun h0 => h.2.2.2.2.1 (by rw [hEqDef]; exact h0),
    fun hNb hFl hAdl => by
      have hNb' : SvmMktNoBankruptcyNoAdl mData sa := by
        unfold SvmMktNoBankruptcyNoAdl at hNb ⊢
        rw [hEqDef, hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
            hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
            hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]; exact hNb
      have hFl' : SvmMktFlatSideAdl mData sa := by
        unfold SvmMktFlatSideAdl at hFl ⊢
        rw [hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
            hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
            hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]; exact hFl
      have hAdl' : SvmMktAdlProRataInv mData sa := by
        unfold SvmMktAdlProRataInv at hAdl ⊢
        rw [hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
            hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
            hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]; exact hAdl
      obtain ⟨h1, h2, h3, g, l, hc, hp4⟩ := h.2.2.2.2.2 hNb' hFl' hAdl'
      rw [hEqM MktOff.totalPosPnl (by decide), hEqM MktOff.realizedPool (by decide)] at hp4
      exact ⟨h1, h2, h3, g, l, hc, hp4⟩⟩

private theorem TradeCoreExtPost.of_lite_and_kernel {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLite : TradeCoreLitePost dData mData fLData fSData n s s')
    (hKern : SvmMktNoBankruptcyNoAdl mData s → SvmMktAdlProRataInv mData s → TradeCorePost dData mData fLData fSData n s s') :
    CallerStackStep n s s' ∧ TradeCoreExtPost dData mData fLData fSData n s s' := by
  have hIns : s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
    TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hLite.1
  refine ⟨hLite.2.1, hLite.1, hLite.2.1.1, hLite.2.2.1, hIns, hLite.2.2.2.1, fun hNb hFl hAdl => ?_⟩
  have hK := hKern hNb hAdl
  have hFl1 := hLite.2.2.2.2 ⟨fun h => (hFl.1 h).2, fun h => (hFl.2 h).2⟩
  have hAdl' := hK.2.2.2.2.2.2.1
  refine ⟨hK.2.2.2.2.2.1,
    ⟨fun h0 => ⟨UInt64.toNat_inj.mp (by have := hAdl'.1; rw [h0] at this; exact Nat.eq_zero_of_le_zero this), hFl1.1 h0⟩,
     fun h0 => ⟨UInt64.toNat_inj.mp (by have := hAdl'.2.1; rw [h0] at this; exact Nat.eq_zero_of_le_zero this), hFl1.2 h0⟩⟩,
    hAdl', hK.2.2.2.2.2.2.2⟩

private theorem tradeCore_ext_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 720)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    CallerStackStep 720 s s' ∧ TradeCoreExtPost dData mData fLData fSData 720 s s' :=
  TradeCoreExtPost.of_lite_and_kernel hd hm hfL hfS hDM hMFL hMFS
    (tradeCore_lite_spec dData mData fLData fSData argsPtr s s' hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok)
    (fun hNb hAdl => kernel_tradeCore_spec dData mData fLData fSData argsPtr s s' hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hNb hAdl hok)

private theorem tradeNettedCore_ext_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    CallerStackStep 2232 s s' ∧ TradeCoreExtPost dData mData fBuyer fSeller 2232 s s' :=
  TradeCoreExtPost.of_lite_and_kernel hd hm hfB hfS hDM hMFB hMFS
    (tradeNettedCore_lite_spec dData mData fBuyer fSeller argsPtr s s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hok)
    (fun hNb hAdl => kernel_tradeNettedCore_spec dData mData fBuyer fSeller argsPtr s s' hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hNb hAdl hok)

/-! ### 7B. `prepMatcherOffersLoop_spec` & `cpiCallMatcher_agave_frame` (W2 `CpiPolicyAgave`) -/

private theorem checkDistinctMarketIdLoop_pure (mktArr : Ptr) (mid j count : UInt64) :
    PureM (Program.checkDistinctMarketIdLoop mktArr mid j count) := by
  intro s r s' hok
  unfold Program.checkDistinctMarketIdLoop at hok
  by_cases hlt : j < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    exact checkDistinctMarketIdLoop_pure mktArr mid (j + 1) count s r s' hok
  · simp only [hlt, ↓reduceDIte] at hok
    rw [pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - j.toNat)
decreasing_by
  have hlt' : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem prepMatcherOffersLoop_spec
    {sOrig : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput sOrig ACC_MEM_LO specs ixLen)
    (dex : AccountView) (progId ixPtr mktArr reqBuf ctxBuf k curSlot : Ptr)
    (hK : k.toNat ≤ 8) (hLen : 6 + k.toNat ≤ specs.length)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hReqBufLo : reqBuf.toNat + 416 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hDisjCM : ctxBuf.toNat + 56 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ ctxBuf.toNat)
    (hDisjCR : ctxBuf.toNat + 56 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ ctxBuf.toNat)
    (hDisjMR : mktArr.toNat + 64 ≤ reqBuf.toNat ∨ reqBuf.toNat + 416 ≤ mktArr.toNat)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (ret : Ptr) (s s' : SvmState)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = sOrig.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr dex)
    (hCtx8 : s.readU64 (ctxBuf + 8) = progId)
    (hCtx16 : s.readU64 (ctxBuf + 16) = ixPtr)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCtx48 : s.readU64 (ctxBuf + 48) = curSlot)
    (hIxOk : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hProgOk : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hDexOk : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 ≤ 2 ^ 64)
    (hok : Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs (6 + i.toNat)) ctxBuf i s = .ok ret s') :
    ret = accPtr ACC_MEM_LO specs (6 + k.toNat) ∧
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    AccMemUnchanged s s' ∧
    (∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) →
      (x.toNat < mktArr.toNat + i.toNat * 8 ∨ mktArr.toNat + 64 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s'.mem x = s.mem x) ∧
    (∀ j : Nat, i.toNat ≤ j → (hj : j < k.toNat) →
      let m := accPtr ACC_MEM_LO specs (6 + j)
      let hjS : 6 + j < specs.length := by omega
      (specs[6 + j]'hjS).isDup = false ∧
      (specs[6 + j]'hjS).isWritable ≠ 0 ∧
      accOwner sOrig m = readPubkey sOrig progId ∧
      sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET ∧
      readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex ∧
      s'.readU64 (mktArr + UInt64.ofNat (j * 8)) = m ∧
      let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
      0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.prepMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx40] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hiS : 6 + i.toNat < specs.length := by omega
      let m := accPtr ACC_MEM_LO specs (6 + i.toNat)
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hok := bind_rawLoadU8_ok hok
      have ⟨hNdB, hok⟩ := bind_require_ok hok
      have hSlotLo : ACC_MEM_LO.toNat ≤ m.toNat := by
        rw [hv.accPtr_toNat (Nat.le_of_lt hiS)]; have := hv.aboveAccLo; omega
      have hNd : (specs[6 + i.toNat]'hiS).isDup = false := by
        apply nonDup_of_marker hv hiS
        have hEq : s.mem m = sOrig.mem m := hAccEq m hSlotLo
        unfold SvmState.readU8; rw [← hEq]; exact beq_iff_eq.mp hNdB
      have hV := hv.slotsValid (6 + i.toNat) hiS
      unfold ValidAccSlot at hV; simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hV
      have hSlotNW : m.toNat + 88 + (specs[6 + i.toNat]'hiS).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        have hpk := hv.accPtr_toNat (Nat.le_of_lt hiS)
        have hNoW := hv.noWrap
        have hSucc := accOffsetNat_succ hiS
        have hMono := accOffsetNat_mono (Nat.succ_le_of_lt hiS) (Nat.le_refl specs.length)
        have hBnd := accStride_bounds (specs[6 + i.toNat]'hiS).dataLen hV.2.2.2.2.2.2.2.2
        have hStr : (specs[6 + i.toNat]'hiS).stride =
            ((specs[6 + i.toNat]'hiS).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          unfold SerializedAccSpec.stride; simp [hNd]
        rw [hStr] at hSucc
        unfold totalAccsBytes at hNoW
        have hmEq : m.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs (6 + i.toNat) := hpk
        have hSuccEq : accOffsetNat specs (6 + i.toNat).succ = accOffsetNat specs (6 + i.toNat) +
            ((specs[6 + i.toNat]'hiS).dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat := hSucc
        omega
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sW, hWrtOk, hok⟩
      have hWrtPure : sW = s ∧ (specs[6 + i.toNat]'hiS).isWritable ≠ 0 := by
        unfold Program.requireWritable AccountView.isWritable rawLoadU8 at hWrtOk
        simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hWrtOk
        rw [require_ok_iff] at hWrtOk
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 :=
          u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        have hmEq : s.readU8 (m + ABI.accIsWritableOffset) = sOrig.readU8 (m + ABI.accIsWritableOffset) := hAccEq _ (by omega)
        refine ⟨hWrtOk.2, fun h0 => ?_⟩
        have hB : s.readU8 (accPtr ACC_MEM_LO specs (6 + i.toNat) + ABI.accIsWritableOffset) = 0 := hmEq.trans (hV.2.2.1.trans h0)
        rw [hB] at hWrtOk; exact absurd hWrtOk.1 (by decide)
      rcases hWrtPure with ⟨hSW, hWrt⟩; subst sW
      -- `checkOwnedMagic m progId MktOff.size MAGIC_MARKET`
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sA, hCh, hok⟩
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_mem_eq fun o ho => hAccEq _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => by
          have h8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
          have h16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
          have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
          unfold readPubkey
          rw [hEqRd64 p h1 (by omega), hEqRd64 (p + 8) (by omega) (by omega),
              hEqRd64 (p + 16) (by omega) (by omega), hEqRd64 (p + 24) (by omega) (by omega)]
      have hChPure : sA = s ∧ accOwner sOrig m = readPubkey sOrig progId ∧
          sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
          sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        unfold Program.checkOwnedMagic at hCh
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCh with ⟨_, hOwnOk, hCh⟩
        rw [bind_ok_iff] at hCh; rcases hCh with ⟨dlen, sA1, hDL, hCh⟩
        have hDLp := PureM.dataLen m s dlen sA1 hDL; subst sA1
        unfold AccountView.dataLen rawLoadU64 at hDL; cases hDL
        have ⟨hLenB, hCh⟩ := bind_require_ok hCh
        have hCh := bind_loadU32_ok hCh
        rw [require_ok_iff] at hCh; rcases hCh with ⟨hMagB, hsA⟩
        have hOwnS : readPubkey s (AccountView.ownerPtr m) = readPubkey s progId := by
          unfold Program.requireKeyEq at hOwnOk
          rw [bind_ok_iff] at hOwnOk; rcases hOwnOk with ⟨b, sb, hpe, hrq⟩
          rw [pubkeyEq_ok_iff] at hpe; rcases hpe with ⟨rfl, rfl⟩
          rw [require_ok_iff] at hrq; exact of_decide_eq_true hrq.1
        have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
        have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hDP88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
        have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        refine ⟨hsA, ?_, ?_, ?_⟩
        · unfold accOwner; rw [← hEqPk _ (by omega) (by omega), hOwnS, hEqPk _ hProgOk.1 hProgOk.2]
        · rw [← hEqRd64 _ (by omega) (by omega)]; exact beq_iff_eq.mp hLenB
        · have hR32 : s.readU32 (AccountView.dataPtr m + 0) = sOrig.readU32 (AccountView.dataPtr m + 0) :=
            readU32_eq_of_mem_eq fun o ho => by
              have h0 : (AccountView.dataPtr m + 0 + UInt64.ofNat o).toNat = m.toNat + 88 + o := by
                rw [u64_add_0, u64_add_ofNat_toNat_noWrap (by omega), hDP88]
              exact hAccEq _ (by omega)
          rw [← hR32]; exact beq_iff_eq.mp hMagB
      rcases hChPure with ⟨hsA, hOwnEq, hLenEq, hMagEq⟩; subst sA
      have hSpecDL : (specs[6 + i.toNat]'hiS).dataLen = MktOff.size := by
        rw [← hV.2.2.2.2.2.2.2.1]; exact hLenEq
      have hMktNW : m.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := by rw [← hSpecDL]; omega
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hDexOkM, hok⟩
      have hDexEq : readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex := by
        have hS : readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr m + MktOff.dex) := by
          unfold Program.requireKeyEq at hDexOkM
          rw [bind_ok_iff] at hDexOkM; rcases hDexOkM with ⟨b, sb, hpe, hrq⟩
          rw [pubkeyEq_ok_iff] at hpe; rcases hpe with ⟨rfl, rfl⟩
          rw [require_ok_iff] at hrq; exact of_decide_eq_true hrq.1
        have hKD : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        have hDP : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
        have hMD : (AccountView.dataPtr m + MktOff.dex).toNat = m.toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hDP]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 360 := rfl; omega), hDP]
        unfold accKey
        rw [← hEqPk _ (by omega) (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 360 := rfl; omega),
            ← hS, hEqPk _ (by omega) (by omega)]
      have hok := bind_loadU64_ok hok
      rcases bind_pureM_ok (checkDistinctMarketIdLoop_pure mktArr _ 0 i) hok with ⟨_, _, hok⟩
      have hi8 : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
        rw [u64_add_toNat_noWrap (by rw [hi8]; omega), hi8]
      obtain ⟨s1, hok, sp1, cp1, id1, rMktI, mMktI⟩ := storeU64_bind_step (by omega) hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨hModeQty, hok⟩ := bind_require_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have hi48 : (i * 48).toNat = i.toNat * 48 := by
        rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
        have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
        rw [u64_add_toNat_noWrap (by omega), h32, hi48]
      have hROffAdd : ∀ c : UInt64, c.toNat ≤ 48 → (reqBuf + 32 + i * 48 + c).toNat = reqBuf.toNat + 32 + i.toNat * 48 + c.toNat :=
        fun c hc => by rw [u64_add_toNat_noWrap (by omega), hROff]
      obtain ⟨s2, hok, sp2, cp2, id2, _, m2⟩ := storeU8_bind_step hok
      obtain ⟨s3, hok, sp3, cp3, id3, _, m3⟩ := storeU8_bind_step hok
      obtain ⟨s4, hok, sp4, cp4, id4, _, m4⟩ := storeU8_bind_step hok
      obtain ⟨s5, hok, sp5, cp5, id5, _, m5⟩ := storeU64_bind_step (by rw [hROffAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hok
      obtain ⟨s6, hok, sp6, cp6, id6, _, m6⟩ := storeU64_bind_step (by rw [hROffAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hok
      obtain ⟨s7, hok, sp7, cp7, id7, _, m7⟩ := storeU64_bind_step (by rw [hROffAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hok
      have hok := bind_loadU64_ok hok
      obtain ⟨s8, hok, sp8, cp8, id8, _, m8⟩ := storeU64_bind_step (by rw [hROffAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hok
      have hok := bind_loadU64_ok hok
      obtain ⟨s9, hok, sp9, cp9, id9, _, m9⟩ := storeU64_bind_step (by rw [hROffAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hok
      have hS9Frame : ∀ x : UInt64, (x.toNat < reqBuf.toNat + 32 ∨ reqBuf.toNat + 416 ≤ x.toNat) → s9.mem x = s1.mem x := by
        intro x hx
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl
        have h2n : (2 : UInt64).toNat = 2 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
        have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
        rw [m9 x (by unfold inSpanNat; rw [hROffAdd 40 (by decide)]; omega),
            m8 x (by unfold inSpanNat; rw [hROffAdd 32 (by decide)]; omega),
            m7 x (by unfold inSpanNat; rw [hROffAdd 24 (by decide)]; omega),
            m6 x (by unfold inSpanNat; rw [hROffAdd 16 (by decide)]; omega),
            m5 x (by unfold inSpanNat; rw [hROffAdd 8 (by decide)]; omega),
            m4 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 2 (by decide)] at this; omega),
            m3 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 1 (by decide)] at this; omega),
            m2 x (fun h => by have := congrArg UInt64.toNat h; rw [hROffAdd 0 (by decide)] at this; omega)]
      have hS9Acc : AccMemUnchanged s s9 := fun x hx => by
        rw [hS9Frame x (Or.inr (by omega)), mMktI x (by unfold inSpanNat; omega)]
      have hS9Orig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s9.mem x = sOrig.mem x := fun x hx =>
        (hS9Acc x (by omega)).trans (hAccEq x hx)
      -- `AccountView.nextCursor m s9` agrees with `sOrig`
      rw [bind_ok_iff] at hok; rcases hok with ⟨nxt, s10, hNxt, hok⟩
      have hs10 : s10 = s9 := PureM.nextCursor m s9 nxt s10 hNxt
      subst s10
      have hNxtEq : nxt = accPtr ACC_MEM_LO specs (6 + (i + 1).toNat) := by
        have hNxtOrig : AccountView.nextCursor m sOrig = .ok (accPtr ACC_MEM_LO specs (6 + i.toNat + 1)) sOrig :=
          hv.nextCursor_at hiS
        rw [nextCursor_ok_iff] at hNxt hNxtOrig
        have hEqU8 : s9.readU8 m = sOrig.readU8 m := hS9Orig m hSlotLo
        have hEqDL : s9.readU64 (m + ABI.accDataLenOffset) = sOrig.readU64 (m + ABI.accDataLenOffset) := by
          apply readU64_eq_of_mem_eq; intro o ho
          have h80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          exact hS9Orig _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hi1, ← Nat.add_assoc, hNxt.2, hEqU8, hEqDL, ← hNxtOrig.2]
      subst hNxtEq
      -- `ctxBuf` preserved in `s9`
      have hS9Ctx : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 56 → s9.mem x = s.mem x := fun x hx1 hx2 => by
        rw [hS9Frame x (by rcases hDisjCR with h | h <;> omega),
            mMktI x (by unfold inSpanNat; rcases hDisjCM with h | h <;> omega)]
      have hCtxRd : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s9.readU64 (ctxBuf + o) = s.readU64 (ctxBuf + o) := fun o ho =>
        readU64_eq_of_mem_eq fun b hb => hS9Ctx _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
          (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hRec := prepMatcherOffersLoop_spec hv dex progId ixPtr mktArr reqBuf ctxBuf k curSlot
        hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig
        ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24)
        ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40)
        ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hok
      rcases hRec with ⟨hRet, hSpR, hCpR, hIdR, hAccR, hReqR, hCtxR, hAllR⟩
      have hSp9 : s9.stackSp = s.stackSp := sp9.trans (sp8.trans (sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1)))))))
      have hCp9 : s9.cpiHandler = s.cpiHandler := cp9.trans (cp8.trans (cp7.trans (cp6.trans (cp5.trans (cp4.trans (cp3.trans (cp2.trans cp1)))))))
      have hId9 : s9.callerProgramId = s.callerProgramId := id9.trans (id8.trans (id7.trans (id6.trans (id5.trans (id4.trans (id3.trans (id2.trans id1)))))))
      refine ⟨hRet, hSpR.trans hSp9, hCpR.trans hCp9, hIdR.trans hId9,
        fun x hx => (hAccR x hx).trans (hS9Acc x hx),
        fun x hx1 hx2 => (hReqR x hx1 (by rw [hi1]; omega)).trans
          ((hS9Frame x hx1).trans (mMktI x (by unfold inSpanNat; omega))),
        fun x hx1 hx2 => (hCtxR x hx1 hx2).trans (hS9Ctx x hx1 hx2),
        fun j hj1 hj2 => ?_⟩
      by_cases hEqJ : j = i.toNat
      · subst hEqJ
        have hMktEq : s'.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
          have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          rw [hOf]
          have hRd9 : s9.readU64 (mktArr + i * 8) = m :=
            (readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI
          have hRdS' : s'.readU64 (mktArr + i * 8) = s9.readU64 (mktArr + i * 8) := by
            apply readU64_eq_of_mem_eq; intro b hb
            have hA : (mktArr + i * 8 + UInt64.ofNat b).toNat = mktArr.toNat + i.toNat * 8 + b := by
              rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]
            exact hReqR _ (by rcases hDisjMR with h | h <;> omega) (Or.inl (by rw [hi1]; omega))
          exact hRdS'.trans hRd9
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hModeQty
        have hIxOff : (2 + i * 18).toNat = 2 + i.toNat * 18 := by
          have h18 : (i * 18).toNat = i.toNat * 18 := by
            rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), show (2 : UInt64).toNat = 2 from rfl, h18]
        have hIxOf : UInt64.ofNat (2 + i.toNat * 18) = 2 + i * 18 :=
          UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hIxOff])
        have hModeOrig : sOrig.readU8 (ixPtr + UInt64.ofNat (2 + i.toNat * 18)) = s1.readU8 (ixPtr + (2 + i * 18)) := by
          rw [hIxOf]; unfold SvmState.readU8
          have hP : (ixPtr + (2 + i * 18)).toNat = ixPtr.toNat + 2 + i.toNat * 18 := by
            rw [u64_add_toNat_noWrap (by omega), hIxOff]; omega
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        have hQtyOrig : sOrig.readU64 (ixPtr + UInt64.ofNat (2 + i.toNat * 18) + 2) = s1.readU64 (ixPtr + (2 + i * 18 + 2)) := by
          rw [hIxOf, u64_add_assoc]
          have hP : (ixPtr + (2 + i * 18 + 2)).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 := by
            have hA : (2 + i * 18 + 2).toNat = 2 + i.toNat * 18 + 2 := by
              rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega), hIxOff, show (2 : UInt64).toNat = 2 from rfl]
            rw [u64_add_toNat_noWrap (by omega), hA]; omega
          apply readU64_eq_of_mem_eq; intro b hb
          have hB : (ixPtr + (2 + i * 18 + 2) + UInt64.ofNat b).toNat = ixPtr.toNat + 2 + i.toNat * 18 + 2 + b := by
            rw [u64_add_ofNat_toNat_noWrap (by omega), hP]
          rw [mMktI _ (by unfold inSpanNat; omega), hAccEq _ (by omega)]
        refine ⟨hNd, hWrt, hOwnEq, hLenEq, hMagEq, hDexEq, hMktEq, ?_, ?_⟩
        · rw [hModeOrig]; rcases hModeQty.1 with (h0 | h1') | h4
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
          · exact Or.inr (Or.inr h4)
        · rw [hQtyOrig]; exact UInt64.lt_iff_toNat_lt.mp hModeQty.2
      · exact hAllR j (by rw [hi1]; omega) hj2
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨rfl, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by
        have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      rw [hEqIK]
      exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by
      have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [hEqIK]
    exact ⟨rfl, rfl, rfl, rfl, memEqOutside_refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **W2 Agave `CpiPolicyAgave` Frame for `Program.cpiCallMatcher` (`nInfos = 1` or `nInfos = 3`)**:
    Instantiates `LeanSVM.Verify.cpiPolicyAgave_single_writable_no_signer_frame` directly:
    1. Automatically proves `matcherProg ≠ splTokenProgId ∧ matcherProg ≠ systemProgId`!
    2. Preserves ALL caller stack `[s.stackSp, ACC_MEM_LO)` (`mktArr`, `reqBuf`, `ctxBuf`) bit-identically!
    3. Preserves EVERY byte `≥ ACC_MEM_LO` outside `[matcherCtx + 40, matcherCtx + 88 + dlen + 10240)` bit-identically! -/
private theorem cpiCallMatcher_agave_frame
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (matcherProg matcherCtx extraAcc lpPfl reqPtr : Ptr) (packedMeta : UInt64) (s s' : SvmState)
    (hCpiEq : s.cpiHandler = hCpi)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : (packedMeta &&& 3) = 1 ∨ (packedMeta &&& 3) = 3)
    (hReqOp : s.mem reqPtr = 2)
    (hReqHi : s.stackSp.toNat ≤ reqPtr.toNat)
    (hNotSelf : accKey s matcherProg ≠ progId)
    (hMpOk : ACC_MEM_LO.toNat ≤ matcherProg.toNat ∧ matcherProg.toNat + 88 ≤ 2 ^ 64)
    (hMcOk : ACC_MEM_LO.toNat ≤ matcherCtx.toNat ∧
      matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hExtra3 : (packedMeta &&& 3) = 3 →
      ACC_MEM_LO.toNat ≤ extraAcc.toNat ∧ extraAcc.toNat + 88 ≤ 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ lpPfl.toNat ∧ lpPfl.toNat + 88 ≤ 2 ^ 64 ∧
      accKey s extraAcc ≠ accKey s matcherCtx ∧
      accKey s lpPfl ≠ accKey s matcherCtx)
    (hok : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    accKey s matcherProg ≠ splTokenProgId ∧
    accKey s matcherProg ≠ systemProgId ∧
    s'.stackSp = s.stackSp - 256 ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧
         a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
      s'.mem a = s.mem a) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.cpiCallMatcher at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨buf, s0, hAl, hok⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨hBufEq, hs0⟩; subst s0
  have hAlign256 : ((256 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 256 := by decide
  rw [hAlign256] at hBufEq; subst hBufEq
  let buf : Ptr := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 := u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hBOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hBAdd : ∀ a b : UInt64, a.toNat + b.toNat ≤ 256 → (buf + a + b).toNat = buf.toNat + a.toNat + b.toNat := by
    intro a b hab; rw [u64_add_assoc, hBOff (a + b) (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega
  have h40n : (40 : UInt64).toNat = 40 := rfl; have h88n : (88 : UInt64).toNat = 88 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl; have h112n : (112 : UInt64).toNat = 112 := rfl
  have hB40 := hBOff 40 (by decide); have hB88 := hBOff 88 (by decide)
  have hB56 := hBAdd 40 16 (by decide); have hB72 := hBAdd 40 32 (by decide)
  have hB144 := hBAdd 88 56 (by decide); have hB200 := hBAdd 88 112 (by decide)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hM0, hok⟩
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s2, hI0, hok⟩
  have hM0s := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s1 (by omega) hM0
  have hI0s := writeAccountInfo_ok_spec (buf + 88) matcherCtx s1 s2 (by omega) hI0
  have h2Out : ∀ x : UInt64, x.toNat < buf.toNat + 40 ∨ buf.toNat + 50 ≤ x.toNat ∧ x.toNat < buf.toNat + 88 ∨ buf.toNat + 139 ≤ x.toNat → s2.mem x = s.mem x :=
    fun x hx => (hI0s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (hM0s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega))
  -- Split cleanly on `nInfos = 1` vs `nInfos = 3`
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok
    dsimp only at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))
    have hMidSp : sMid.stackSp = buf := hIxs.1.trans (hI0s.1.trans hM0s.1)
    have hMidCpi : sMid.cpiHandler = hCpi := (hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.1
    have hInvMP : inv.metasPtr = buf + 40 := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
    have hInvML : inv.metasLen = 1 := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
    have hInvDP : inv.dataPtr = reqPtr := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.2.1
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hMetas1 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0,
           isSigner := sMid.mem (buf + 40 + 9) != 0 }] := by
      rw [hInvMP, hInvML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas; rfl
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by
      have hB49 := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hNoSig : ∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false := by
      intro idx info; unfold cpiCalleeIsSigner
      by_cases hG : (inv.metasLen == 0 || inv.metasPtr == 0) = true
      · simp only [hG, ↓reduceIte]
      · simp only [hG, hMetas1]
        cases idx with
        | zero => simp [hM0Sig]
        | succ _ => rfl
    let info0 : CpiAccountInfo :=
      { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88),
        lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8), dataLen := memReadU64 sMid.mem (buf + 88 + 16),
        dataPtr := memReadU64 sMid.mem (buf + 88 + 24), ownerPtr := memReadU64 sMid.mem (buf + 88 + 32),
        isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 }
    have hInfos1 : inv.infos = [info0] := by
      dsimp only [inv, decodeCpiInvocation, info0]; rw [show (1 : UInt64).toNat = 1 from rfl]
      unfold decodeCpiInfos decodeCpiInfos; rfl
    have hMidI0Rd64 : ∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c) := fun c hc => by
      rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq; intro b hb
      exact hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega)
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq fun b hb => hMidOut _ (by
        have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
    have hMidNotSelf : readPubkey sMid (AccountView.keyPtr matcherProg) ≠ progId := by
      have hEq : readPubkey sMid (AccountView.keyPtr matcherProg) = accKey s matcherProg := by
        have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega)
        have hRd : ∀ o : UInt64, o.toNat + 8 ≤ 32 → sMid.readU64 (AccountView.keyPtr matcherProg + o) = s.readU64 (AccountView.keyPtr matcherProg + o) := fun o ho =>
          readU64_eq_of_mem_eq fun b hb => hMidOut _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
        unfold accKey readPubkey; rw [← u64_add_0 (AccountView.keyPtr matcherProg), hRd 0 (by decide), u64_add_0,
          hRd 8 (by decide), hRd 16 (by decide), hRd 24 (by decide)]
      rw [hEq]; exact hNotSelf
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig
      hMidNotSelf (fun info hMem _ => by rw [hInfos1] at hMem; exact List.mem_singleton.mp hMem)
      (by dsimp only [info0]; exact (hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1)
      (by dsimp only [info0]; exact (hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by dsimp only [info0]; rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]
          exact readU64_eq_of_mem_eq fun b hb => hM0s.2.2.2.2.2.2.2 _ (by
            have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega))
      (by dsimp only [info0]; exact (hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1)
      (callerStackHi := s.stackSp) (by dsimp only [info0]; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = accKey s matcherProg := by
      have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega)
      have hRd : ∀ o : UInt64, o.toNat + 8 ≤ 32 → sMid.readU64 (AccountView.keyPtr matcherProg + o) = s.readU64 (AccountView.keyPtr matcherProg + o) := fun o ho =>
        readU64_eq_of_mem_eq fun b hb => hMidOut _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
      unfold accKey readPubkey; rw [← u64_add_0 (AccountView.keyPtr matcherProg), hRd 0 (by decide), u64_add_0,
        hRd 8 (by decide), hRd 16 (by decide), hRd 24 (by decide)]
    rw [hMpEq, hMidSp, hMidMcDL] at hF
    exact ⟨hF.1, hF.2.1, hF.2.2.1,
      fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1),
      fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  · -- `nInfos = 3`
    have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok
    have hGe2T : (3 : UInt64) ≥ 2 := by decide
    have hEq3T : ((3 : UInt64) == 3) = true := by decide
    simp only [hGe2T, hEq3T, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hM1, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hI1, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hM2, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hI2, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys
    have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1
    have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
    have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2
    have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
    have hMidSp : sMid.stackSp = buf := hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans (hI0s.1.trans hM0s.1)))))
    have hMidCpi : sMid.cpiHandler = hCpi :=
      (hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans (hI0s.2.1.trans hM0s.2.1)))))).trans hCpiEq
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.1
    have hInvMP : inv.metasPtr = buf + 40 := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
    have hInvML : inv.metasLen = 3 := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
    have hInvDP : inv.dataPtr = reqPtr := by
      dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.2.1
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have ha16_2 : buf + 40 + 16 + 16 = buf + 40 + 32 := by rw [u64_add_assoc]; rfl
    have ha56_2 : buf + 88 + 56 + 56 = buf + 88 + 112 := by rw [u64_add_assoc]; rfl
    let mkMeta (p : Ptr) : CpiAccountMeta :=
      { pubkeyPtr := memReadU64 sMid.mem p, isWritable := sMid.mem (p + 8) != 0, isSigner := sMid.mem (p + 9) != 0 }
    have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
        [mkMeta (buf + 40), mkMeta (buf + 40 + 16), mkMeta (buf + 40 + 32)] := by
      rw [hInvMP, hInvML, show (3 : UInt64).toNat = 3 from rfl]
      unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [ha16_2]
    have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]
      exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 40 + UInt64.ofNat b).toNat = buf.toNat + 40 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB40]; omega
        rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hM1s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]).trans hM0s.2.2.2.2.1
    have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by
      have hA := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM1s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by
      have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB56]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.1
    have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by
      have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB56]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.2.1
    have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by
      have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB72]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.1
    have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by
      have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB72]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.2.1
    have hNoSig : ∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false := by
      intro idx info; unfold cpiCalleeIsSigner
      by_cases hG : (inv.metasLen == 0 || inv.metasPtr == 0) = true
      · simp only [hG, ↓reduceIte]
      · simp only [hG, hMetas3]
        cases idx with
        | zero => simp [mkMeta, hM0_sg]
        | succ k => cases k with
          | zero => simp [mkMeta, hM1_sg]
          | succ k => cases k with
            | zero => simp [mkMeta, hM2_sg]
            | succ _ => rfl
    let mkInfo (p : Ptr) : CpiAccountInfo :=
      { infoPtr := p, keyPtr := memReadU64 sMid.mem p, lamportsPtr := memReadU64 sMid.mem (p + 8),
        dataLen := memReadU64 sMid.mem (p + 16), dataPtr := memReadU64 sMid.mem (p + 24),
        ownerPtr := memReadU64 sMid.mem (p + 32), isSigner := sMid.mem (p + 48) != 0,
        isWritable := sMid.mem (p + 49) != 0 }
    have hInfos3 : inv.infos = [mkInfo (buf + 88), mkInfo (buf + 88 + 56), mkInfo (buf + 88 + 112)] := by
      dsimp only [inv, decodeCpiInvocation, mkInfo]; rw [show (3 : UInt64).toNat = 3 from rfl]
      unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos; rw [ha56_2]
    have hMidI0Rd64 : ∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c) := fun c hc => by
      rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq; intro b hb
      have hA : (buf + 88 + c + UInt64.ofNat b).toNat = buf.toNat + 88 + c.toNat + b := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM1s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]
    have hI1K : (mkInfo (buf + 88 + 56)).keyPtr = AccountView.keyPtr extraAcc := by
      dsimp only [mkInfo]; rw [memReadU64_eq_readU64]
      exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 88 + 56 + UInt64.ofNat b).toNat = buf.toNat + 144 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB144]; omega
        rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]).trans hI1s.2.2.2.2.1
    have hI2K : (mkInfo (buf + 88 + 112)).keyPtr = AccountView.keyPtr lpPfl := by
      dsimp only [mkInfo]; rw [memReadU64_eq_readU64]
      exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 88 + 112 + UInt64.ofNat b).toNat = buf.toNat + 200 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB200]; omega
        rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]).trans hI2s.2.2.2.2.1
    have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
        readPubkey sMid (AccountView.keyPtr acc) = accKey s acc := fun acc hLo hNW => by
      have hKp := keyPtr_toNat_of_lt (a := acc) (by omega)
      have hRd : ∀ o : UInt64, o.toNat + 8 ≤ 32 → sMid.readU64 (AccountView.keyPtr acc + o) = s.readU64 (AccountView.keyPtr acc + o) := fun o ho =>
        readU64_eq_of_mem_eq fun b hb => hMidOut _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega), u64_add_toNat_noWrap (by omega)]; omega)
      unfold accKey readPubkey; rw [← u64_add_0 (AccountView.keyPtr acc), hRd 0 (by decide), u64_add_0,
        hRd 8 (by decide), hRd 16 (by decide), hRd 24 (by decide)]
    have hOnlyWrt : ∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true → info = mkInfo (buf + 88) := by
      intro info hMem hW
      rw [hInfos3] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · rfl
      · exfalso; unfold cpiMetaAllowsWrite at hW
        by_cases hG : (!((mkInfo (buf + 88 + 56)).isWritable) || inv.metasLen == 0 || inv.metasPtr == 0) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)] at hW; cases hW
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hG), hMetas3] at hW
          simp only [List.any_cons, List.any_nil, Bool.or_false] at hW
          dsimp only [mkMeta] at hW
          rw [hM0_p, hM1_w, hM2_w, hI1K] at hW
          simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
          have hEq := (memEq32_iff_readPubkey sMid (AccountView.keyPtr extraAcc) (AccountView.keyPtr matcherCtx)).mp hW.2
          rw [hMidKeyEq extraAcc hExLo hExNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq
          exact hExNe hEq
      · exfalso; unfold cpiMetaAllowsWrite at hW
        by_cases hG : (!((mkInfo (buf + 88 + 112)).isWritable) || inv.metasLen == 0 || inv.metasPtr == 0) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)] at hW; cases hW
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hG), hMetas3] at hW
          simp only [List.any_cons, List.any_nil, Bool.or_false] at hW
          dsimp only [mkMeta] at hW
          rw [hM0_p, hM1_w, hM2_w, hI2K] at hW
          simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
          have hEq := (memEq32_iff_readPubkey sMid (AccountView.keyPtr lpPfl) (AccountView.keyPtr matcherCtx)).mp hW.2
          rw [hMidKeyEq lpPfl hLpLo hLpNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq
          exact hLpNe hEq
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq fun b hb => hMidOut _ (by
        have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig
      (by rw [hMidKeyEq matcherProg hMpOk.1 hMpOk.2]; exact hNotSelf) hOnlyWrt
      (by dsimp only [mkInfo]; exact (hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1)
      (by dsimp only [mkInfo]; exact (hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by dsimp only [mkInfo]; rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]
          exact readU64_eq_of_mem_eq fun b hb => hM0s.2.2.2.2.2.2.2 _ (by
            have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega))
      (by dsimp only [mkInfo]; exact (hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1)
      (callerStackHi := s.stackSp) (by dsimp only [mkInfo]; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMidKeyEq matcherProg hMpOk.1 hMpOk.2, hMidSp, hMidMcDL] at hF
    exact ⟨hF.1, hF.2.1, hF.2.2.1,
      fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1),
      fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩

private theorem spansDisjoint_elim {a la b lb x : UInt64}
    (hd : spansDisjoint a la b lb) (ha : inSpan a la x) (hb : inSpan b lb x) : False := by
  unfold spansDisjoint inSpan at *; omega

/-- Exact mutable-field footprint of a single market `mData` across `tradeCore`/`tradeNettedCore`. -/
private def MktTradeMutableFootprint (mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.oiLong) 8 x ∨
    inSpan (mData + MktOff.oiShort) 8 x ∨
    inSpan (mData + MktOff.rawBasisLong) 8 x ∨
    inSpan (mData + MktOff.rawBasisShort) 8 x ∨
    inSpan (mData + MktOff.adlLong) 8 x ∨
    inSpan (mData + MktOff.adlShort) 8 x ∨
    inSpan (mData + MktOff.activeLegs) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x ∨
    inSpan (mData + MktOff.deficitMode) 1 x ∨
    inSpan (mData + MktOff.lastRampSlot) 8 x ∨
    inSpan (mData + MktOff.premiumEwma) 8 x

/-- Exact mutable-field footprint of `dex` across `tradeCore`/`tradeNettedCore`. -/
private def DexTradeMutableFootprint (dData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x

/-- Union footprint of `settleMatcherOffersLoop` over markets `i .. k - 1`. -/
private def SettleLoopFootprint (dData takerData lpData : Ptr) (mktAt : Nat → AccountView) (i k : Nat) : UInt64 → Prop :=
  fun x =>
    DexTradeMutableFootprint dData x ∨
    PflMutableFootprint takerData x ∨
    PflMutableFootprint lpData x ∨
    (∃ j, i ≤ j ∧ j < k ∧ MktTradeMutableFootprint (AccountView.dataPtr (mktAt j)) x)

private theorem mktTradeMutable_subset {mData x : Ptr} (hm : MktPtrValid mData)
    (h : MktTradeMutableFootprint mData x) : inSpan mData MktOff.size x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact hm.inSpan_sub (by decide) h

private theorem dexTradeMutable_subset {dData x : Ptr} (hd : DexPtrValid dData)
    (h : DexTradeMutableFootprint dData x) : inSpan dData DexOff.size x := by
  rcases h with h | h | h <;> exact hd.inSpan_sub (by decide) h

private theorem tradeCoreFootprint_to_settleLoop {dData takerData lpData : Ptr} {mktAt : Nat → AccountView}
    {i j k : Nat} {x : UInt64} (hij : i ≤ j) (hjk : j < k)
    (h : TradeCoreFootprint dData (AccountView.dataPtr (mktAt j)) takerData lpData x) :
    SettleLoopFootprint dData takerData lpData mktAt i k x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inl h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inl h))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))⟩))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- Compositional multi-market (`k ∈ [1..8]`) specification of `Program.settleMatcherOffersLoop`:
    tracks global footprint, per-market isolation (`SvmMktNoBankruptcyNoAdl`, `SvmMktFlatSideAdl`,
    `SvmMktAdlProRataInv`, exact untouched `insurance`, P4 pure-`Nat` value identity), unconditional
    global 4-bucket conservation, and exact M1–M3 `MatcherFillBounds`! -/
private theorem settleMatcherOffersLoop_spec
    (dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k : Ptr)
    (mktAt : Nat → AccountView)
    (hK : k.toNat ≤ 8)
    (hd : DexPtrValid dData) (hfT : PflPtrValid takerData) (hfL : PflPtrValid lpData)
    (hDT : spansDisjoint dData DexOff.size takerData PflOff.size)
    (hDL : spansDisjoint dData DexOff.size lpData PflOff.size)
    (hTL : spansDisjoint takerData PflOff.size lpData PflOff.size)
    (hMktV : ∀ j, j < k.toNat → MktPtrValid (AccountView.dataPtr (mktAt j)))
    (hDM : ∀ j, j < k.toNat → spansDisjoint dData DexOff.size (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMT : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size takerData PflOff.size)
    (hML : ∀ j, j < k.toNat → spansDisjoint (AccountView.dataPtr (mktAt j)) MktOff.size lpData PflOff.size)
    (hMM : ∀ j1 j2, j1 < k.toNat → j2 < k.toNat → j1 ≠ j2 →
      spansDisjoint (AccountView.dataPtr (mktAt j1)) MktOff.size (AccountView.dataPtr (mktAt j2)) MktOff.size)
    -- Stack layout: `ctxBuf`, `mktArr`, `argsBuf` all sit in `[s.stackSp, STACK_MEM_HI)` (never clobbered by sub-calls!)
    (hCtxLo : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hArgsLo : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hDisjAC : argsBuf.toNat + 40 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 40 ≤ argsBuf.toNat)
    (hDisjAM : argsBuf.toNat + 40 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ argsBuf.toNat)
    -- `ixPtr` and `mcData + 16 .. + 16 + 16*k` are account memory disjoint from `dData`, `takerData`, `lpData`, `mkt_j`
    (hIxAcc : ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + 2 + k.toNat * 18 < 2 ^ 64)
    (hIxDisjD : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) dData DexOff.size)
    (hIxDisjT : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) takerData PflOff.size)
    (hIxDisjL : spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) lpData PflOff.size)
    (hIxDisjM : ∀ j, j < k.toNat → spansDisjoint ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (hMcAcc : ACC_MEM_LO.toNat ≤ mcData.toNat ∧ mcData.toNat + 16 + k.toNat * 16 < 2 ^ 64)
    (hMcDisjD : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) dData DexOff.size)
    (hMcDisjT : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) takerData PflOff.size)
    (hMcDisjL : spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) lpData PflOff.size)
    (hMcDisjM : ∀ j, j < k.toNat → spansDisjoint mcData (UInt64.ofNat (16 + k.toNat * 16)) (AccountView.dataPtr (mktAt j)) MktOff.size)
    (i : UInt64) (hi : i.toNat ≤ k.toNat) (s s' : SvmState)
    (hSp : StackRoom s ((k.toNat - i.toNat) * 2232))
    (hSpBelowC : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hSpBelowM : s.stackSp.toNat ≤ mktArr.toNat)
    (hSpBelowA : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx0 : s.readU64 (ctxBuf + 0) = ixPtr)
    (hCtx8 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx16 : s.readU64 (ctxBuf + 16) = mcData)
    (hCtx24 : s.readU64 (ctxBuf + 24) = k)
    (hCtx32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hMktArr : ∀ j, i.toNat ≤ j → j < k.toNat → s.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j)
    (hModes : ∀ j, i.toNat ≤ j → j < k.toNat →
      let m := s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4)
    (hok : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (SettleLoopFootprint dData takerData lpData mktAt i.toNat k.toNat)) ∧
    StackStep s s' ((k.toNat - i.toNat) * 2232) ∧
    ((s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
     (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (∀ j, i.toNat ≤ j → j < k.toNat →
      let mD := AccountView.dataPtr (mktAt j)
      s'.readU64 (mD + MktOff.insurance) = s.readU64 (mD + MktOff.insurance) ∧
      (SvmMktNoBankruptcyNoAdl mD s → SvmMktFlatSideAdl mD s → SvmMktAdlProRataInv mD s →
        SvmMktNoBankruptcyNoAdl mD s' ∧ SvmMktFlatSideAdl mD s' ∧ SvmMktAdlProRataInv mD s' ∧
        (∃ g l hc : Nat,
          hc + (s'.readU64 (mD + MktOff.totalPosPnl)).toNat + (s.readU64 (mD + MktOff.realizedPool)).toNat + l =
            (s.readU64 (mD + MktOff.totalPosPnl)).toNat + (s'.readU64 (mD + MktOff.realizedPool)).toNat + g)) ∧
      (∃ b : MatcherFillBounds, b.valid) ∧
      (s.readU8 (mD + MktOff.deficitMode) = 0 → s'.readU8 (mD + MktOff.deficitMode) = 0)) := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold Program.settleMatcherOffersLoop at hok
  by_cases hLt8 : i < MAX_LEGS
  · simp only [hLt8, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
    by_cases hLtK : i < k
    · simp only [hLtK, ↓reduceIte] at hok
      have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hok := bind_loadU64_ok hok; rw [hCtx0] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx8] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx16] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx32] at hok
      have hi8 : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega)])
      have hok := bind_loadU64_ok hok; rw [hi8, hMktArr i.toNat (Nat.le_refl _) hiLtK] at hok
      have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hok⟩
      have hValS := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s sVal hVal
      rcases hValS with ⟨hsVal, _, _, hEpPos, hEpMax, hFqPos, hFqMax, hLim⟩
      subst sVal
      have hBndI : ∃ b : MatcherFillBounds, b.valid := by
        let tb := if ((s.readU8 (ixPtr + (2 + i * 18)) != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
                      (s.readU8 (ixPtr + (2 + i * 18)) == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0)) = true
                  then (1 : UInt8) else 0
        refine ⟨{ execPrice := execPrice.toNat, fillQty := fillQty.toNat,
                  maxQty := (s.readU64 (ixPtr + (2 + i * 18 + 2))).toNat,
                  limitPrice := (s.readU64 (ixPtr + (2 + i * 18 + 10))).toNat,
                  markPrice := 0, maxMoveBps := 0,
                  takerIsBuying := decide (tb ≠ 0), clampSpread := false }, ?_⟩
        unfold MatcherFillBounds.valid; dsimp only
        refine ⟨hEpPos, hEpMax, hFqPos, hFqMax, fun hLimNz => ?_, fun h => by cases h⟩
        have hLimU : s.readU64 (ixPtr + (2 + i * 18 + 10)) ≠ 0 := fun h0 => hLimNz (by rw [h0]; rfl)
        have ⟨hBuy, hSell⟩ := hLim hLimU
        exact ⟨fun hT => hBuy (of_decide_eq_true hT), fun hF => hSell (by rw [decide_eq_false_iff_not] at hF; exact Classical.not_not.mp hF)⟩
      -- 5 stack stores into `argsBuf`
      have hAOff : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = argsBuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
      have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
      have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
      have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
      have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
      obtain ⟨sa1, hok, spa1, _, _, _, ma1⟩ := storeU64_bind_step hA0 hok
      obtain ⟨sa2, hok, spa2, _, _, _, ma2⟩ := storeU64_bind_step hA8 hok
      obtain ⟨sa3, hok, spa3, _, _, _, ma3⟩ := storeU8_bind_step hok
      obtain ⟨sa4, hok, spa4, _, _, _, ma4⟩ := storeU64_bind_step hA16 hok
      obtain ⟨sa5, hok, spa5, _, _, _, ma5⟩ := storeU64_bind_step hA24 hok
      have hSaSp : sa5.stackSp = s.stackSp := spa5.trans (spa4.trans (spa3.trans (spa2.trans spa1)))
      have hSaOut : ∀ x : UInt64, (x.toNat < argsBuf.toNat ∨ argsBuf.toNat + 40 ≤ x.toNat) → sa5.mem x = s.mem x := fun x hx => by
        have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
        have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
        have h24n : (24 : UInt64).toNat = 24 := rfl
        rw [ma5 x (by unfold inSpanNat; rw [hAOff 24 (by decide)]; omega),
            ma4 x (by unfold inSpanNat; rw [hAOff 16 (by decide)]; omega),
            ma3 x (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 9 (by decide)] at this; omega),
            ma2 x (by unfold inSpanNat; rw [hAOff 8 (by decide)]; omega),
            ma1 x (by unfold inSpanNat; rw [hAOff 0 (by decide)]; omega)]
      have hSaAcc : AccMemUnchanged s sa5 := fun x hx => hSaOut x (Or.inr (by omega))
      -- Execute `tradeNettedCore` or `tradeCore` on `mktAt i.toNat` (returns BOTH `CallerStackStep` and `TradeCoreExtPost`!)
      rcases if_val_jp_elim hok with ⟨_, s1, hTrade, hRest⟩
      have hSpA : StackRoom sa5 2232 := by
        have h : StackRoom s 2232 := hSp.mono (Nat.le_mul_of_pos_left 2232 (by omega))
        unfold StackRoom at h ⊢; rw [hSaSp]; exact h
      have hMI := hMktV i.toNat hiLtK
      have hDMI := hDM i.toNat hiLtK
      have hMTI := hMT i.toNat hiLtK
      have hMLI := hML i.toNat hiLtK
      have hBoth : CallerStackStep 2232 sa5 s1 ∧ TradeCoreExtPost dData (AccountView.dataPtr (mktAt i.toNat)) takerData lpData 2232 sa5 s1 := by
        by_cases hTLong : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
        · simp only [hTLong] at hTrade
          rcases hTrade with hNet | hCore
          · exact tradeNettedCore_ext_spec dData _ takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL hSpA hNet
          · have ⟨hc, he⟩ := tradeCore_ext_spec dData _ takerData lpData argsBuf sa5 s1
              hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL (hSpA.mono (by omega)) hCore
            exact ⟨hc.mono (by omega), he.mono (by omega)⟩
        · simp only [hTLong] at hTrade
          rcases hTrade with hNet | hCore
          · have ⟨hc, he⟩ := tradeNettedCore_ext_spec dData _ lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) hSpA hNet
            exact ⟨hc, he.symm_pfl⟩
          · have ⟨hc, he⟩ := tradeCore_ext_spec dData _ lpData takerData argsBuf sa5 s1
              hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) (hSpA.mono (by omega)) hCore
            exact ⟨hc.mono (by omega), (he.mono (by omega)).symm_pfl⟩
      have hCS1 := hBoth.1
      have hStepI : TradeCoreExtPost dData (AccountView.dataPtr (mktAt i.toNat)) takerData lpData 2232 s s1 :=
        TradeCoreExtPost.pre_accMem hd hMI hSaAcc hSaSp hBoth.2
      -- Every byte in `ctxBuf..+40` and `mktArr..+64` is preserved from `s` to `s1`!
      have hCtxMemEq : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 40 → s1.mem x = s.mem x := fun x hx1 hx2 =>
        (hCS1.2 x (by rw [hSaSp]; omega) (by omega)).trans (hSaOut x (by rcases hDisjAC with h | h <;> omega))
      have hMktArrMemEq : ∀ x : UInt64, mktArr.toNat ≤ x.toNat → x.toNat < mktArr.toNat + 64 → s1.mem x = s.mem x := fun x hx1 hx2 =>
        (hCS1.2 x (by rw [hSaSp]; omega) (by omega)).trans (hSaOut x (by rcases hDisjAM with h | h <;> omega))
      have hCtxRd64 : ∀ c : UInt64, c.toNat + 8 ≤ 40 → s1.readU64 (ctxBuf + c) = s.readU64 (ctxBuf + c) := fun c hc =>
        readU64_eq_of_mem_eq fun b hb => by
          have hc0 : (ctxBuf + c).toNat = ctxBuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
          have hbc : ((ctxBuf + c) + UInt64.ofNat b).toNat = ctxBuf.toNat + c.toNat + b := by
            rw [u64_add_ofNat_toNat_noWrap (by rw [hc0]; omega), hc0]
          exact hCtxMemEq _ (by omega) (by omega)
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hSp1 : StackRoom s1 ((k.toNat - (i + 1).toNat) * 2232) :=
        hStepI.2.1.room_after (need := (k.toNat - (i + 1).toNat) * 2232)
          (hSp.mono (by rw [hI1]; omega))
      have hMktArr1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → s1.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j := fun j hj1 hj2 => by
        rw [← hMktArr j (by omega) hj2]
        exact readU64_eq_of_mem_eq fun b hb => by
          have hc0 : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := u64_add_ofNat_toNat_noWrap (by omega)
          have hbc : ((mktArr + UInt64.ofNat (j * 8)) + UInt64.ofNat b).toNat = mktArr.toNat + j * 8 + b := by
            rw [u64_add_ofNat_toNat_noWrap (by rw [hc0]; omega), hc0]
          exact hMktArrMemEq _ (by omega) (by omega)
      -- Helper: `hStepI.1` leaves any byte outside `dData`, `takerData`, `lpData`, `mktAt i` (with `≥ STACK_MEM_HI`) unchanged!
      have hStepI_notIn : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
          ¬ inSpan dData DexOff.size x → ¬ inSpan takerData PflOff.size x →
          ¬ inSpan lpData PflOff.size x → ¬ inSpan (AccountView.dataPtr (mktAt i.toNat)) MktOff.size x →
          s1.mem x = s.mem x := fun x hx hnd hnt hnl hnm =>
        hStepI.1 x fun hor => by
          rcases hor with hSt | hFt
          · omega
          · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
            · exact hnd (hd.inSpan_sub (by decide) h)
            · exact hnd (hd.inSpan_sub (by decide) h)
            · exact hnd (hd.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnt (h.subset_pfl hfT)
            · exact hnl (h.subset_pfl hfL)
      have hModes1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          let m := s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18)); m = 0 ∨ m = 1 ∨ m = 4 := fun j hj1 hj2 => by
        have hInIx : inSpan ixPtr (UInt64.ofNat (2 + k.toNat * 18)) (ixPtr + UInt64.ofNat (2 + j * 18)) := by
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        have hEq : s1.readU8 (ixPtr + UInt64.ofNat (2 + j * 18)) = s.readU8 (ixPtr + UInt64.ofNat (2 + j * 18)) :=
          hStepI_notIn (ixPtr + UInt64.ofNat (2 + j * 18))
            (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
            (fun h => spansDisjoint_elim hIxDisjD hInIx h) (fun h => spansDisjoint_elim hIxDisjT hInIx h)
            (fun h => spansDisjoint_elim hIxDisjL hInIx h) (fun h => spansDisjoint_elim (hIxDisjM i.toNat hiLtK) hInIx h)
        dsimp only; rw [hEq]; exact hModes j (by omega) hj2
      -- Recursive call at `i + 1`!
      have hRec := settleMatcherOffersLoop_spec dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k mktAt
        hK hd hfT hfL hDT hDL hTL hMktV hDM hMT hML hMM
        hCtxLo hMktArrLo hArgsLo hDisjAC hDisjAM
        hIxAcc hIxDisjD hIxDisjT hIxDisjL hIxDisjM
        hMcAcc hMcDisjD hMcDisjT hMcDisjL hMcDisjM
        (i + 1) (by omega) s1 s' hSp1
        (Nat.le_trans hStepI.2.1.2 hSpBelowC) (Nat.le_trans hStepI.2.1.2 hSpBelowM) (Nat.le_trans hStepI.2.1.2 hSpBelowA)
        ((hCtxRd64 0 (by decide)).trans hCtx0) ((hCtxRd64 8 (by decide)).trans hCtx8)
        ((hCtxRd64 16 (by decide)).trans hCtx16) ((hCtxRd64 24 (by decide)).trans hCtx24)
        ((hCtxRd64 32 (by decide)).trans hCtx32) hMktArr1 hModes1 hRest
      rcases hRec with ⟨hRecMem, hRecSp, hRecCons, hRecMkts⟩
      -- Helper: any market `j > i` is completely untouched by step `i` (`s → s1`)!
      have hMktGtUnch : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x → s1.mem x = s.mem x := fun j hj1 hj2 x hx => by
        have hMJ := hMktV j hj2
        have hLoX : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hMJ.1 hx.1
        exact hStepI_notIn x hLoX
          (fun h => spansDisjoint_elim (hDM j hj2) h hx) (fun h => spansDisjoint_elim (hMT j hj2) hx h)
          (fun h => spansDisjoint_elim (hML j hj2) hx h) (fun h => spansDisjoint_elim (hMM j i.toNat hj2 hiLtK (by omega)) hx h)
      -- Helper: market `i` is completely untouched by recursive steps `i + 1 .. k - 1` (`s1 → s'`)!
      have hMktIUnchRec : ∀ x : UInt64, inSpan (AccountView.dataPtr (mktAt i.toNat)) MktOff.size x → s'.mem x = s1.mem x := fun x hx =>
        hRecMem x fun hor => by
          have hLoX : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hMI.1 hx.1
          rcases hor with hSt | hFt
          · omega
          · rcases hFt with hD | hT | hL | ⟨j, hj1, hj2, hM⟩
            · exact spansDisjoint_elim hDMI (dexTradeMutable_subset hd hD) hx
            · exact spansDisjoint_elim hMTI hx (hT.subset_pfl hfT)
            · exact spansDisjoint_elim hMLI hx (hL.subset_pfl hfL)
            · exact spansDisjoint_elim (hMM i.toNat j hiLtK hj2 (by omega)) hx (mktTradeMutable_subset (hMktV j hj2) hM)
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. Global footprint
        intro x hOut
        have hNotI : ¬ MemStackOr (TradeCoreFootprint dData (AccountView.dataPtr (mktAt i.toNat)) takerData lpData) x := fun h =>
          hOut (match h with
            | Or.inl hSt => Or.inl hSt
            | Or.inr hFt => Or.inr (tradeCoreFootprint_to_settleLoop (Nat.le_refl _) hiLtK hFt))
        have hNotR : ¬ MemStackOr (SettleLoopFootprint dData takerData lpData mktAt (i + 1).toNat k.toNat) x := fun h =>
          hOut (match h with
            | Or.inl hSt => Or.inl hSt
            | Or.inr (Or.inl hD) => Or.inr (Or.inl hD)
            | Or.inr (Or.inr (Or.inl hT)) => Or.inr (Or.inr (Or.inl hT))
            | Or.inr (Or.inr (Or.inr (Or.inl hL))) => Or.inr (Or.inr (Or.inr (Or.inl hL)))
            | Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj1, hj2, hM⟩))) => Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, hj2, hM⟩))))
        exact (hRecMem x hNotR).trans (hStepI.1 x hNotI)
      · -- 2. StackStep
        have hSum : 2232 + (k.toNat - (i + 1).toNat) * 2232 = (k.toNat - i.toNat) * 2232 := by rw [hI1]; omega
        exact hSum ▸ hStepI.2.1.trans hRecSp
      · -- 3. Unconditional 4-bucket conservation
        exact hRecCons.trans hStepI.2.2.1
      · -- 4. Per-market invariants & M1–M3 `MatcherFillBounds`
        intro j hj1 hj2
        by_cases hEqJ : j = i.toNat
        · subst j
          have hRd64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
              s'.readU64 (AccountView.dataPtr (mktAt i.toNat) + o) = s1.readU64 (AccountView.dataPtr (mktAt i.toNat) + o) := fun o ho =>
            readU64_eq_of_mem_eq fun b hb => hMktIUnchRec _ (hMI.inSpan_sub (off := o) (w := 8) ho (by
              have hnw := (hMI.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
              unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          have hRd8 : ∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat →
              s'.readU8 (AccountView.dataPtr (mktAt i.toNat) + o) = s1.readU8 (AccountView.dataPtr (mktAt i.toNat) + o) := fun o ho =>
            hMktIUnchRec _ (hMI.inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
          have hIns : s'.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.insurance) =
              s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.insurance) := by
            rw [hRd64 MktOff.insurance (by decide)]; exact hStepI.2.2.2.1
          have hInv : SvmMktNoBankruptcyNoAdl (AccountView.dataPtr (mktAt i.toNat)) s →
              SvmMktFlatSideAdl (AccountView.dataPtr (mktAt i.toNat)) s →
              SvmMktAdlProRataInv (AccountView.dataPtr (mktAt i.toNat)) s →
              SvmMktNoBankruptcyNoAdl (AccountView.dataPtr (mktAt i.toNat)) s' ∧
              SvmMktFlatSideAdl (AccountView.dataPtr (mktAt i.toNat)) s' ∧
              SvmMktAdlProRataInv (AccountView.dataPtr (mktAt i.toNat)) s' ∧
              (∃ g l hc : Nat,
                hc + (s'.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.totalPosPnl)).toNat +
                  (s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.realizedPool)).toNat + l =
                (s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.totalPosPnl)).toNat +
                  (s'.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.realizedPool)).toNat + g) := fun hnb hfl hadl => by
            obtain ⟨h1, h2, h3, g, l, hc, hId⟩ := hStepI.2.2.2.2.2 hnb hfl hadl
            refine ⟨?_, ?_, ?_, g, l, hc, ?_⟩
            · unfold SvmMktNoBankruptcyNoAdl at h1 ⊢
              rw [hRd8 MktOff.deficitMode (by decide), hRd64 MktOff.oiLong (by decide), hRd64 MktOff.rawBasisLong (by decide),
                  hRd64 MktOff.oiShort (by decide), hRd64 MktOff.rawBasisShort (by decide),
                  hRd64 MktOff.adlLong (by decide), hRd64 MktOff.adlShort (by decide)]; exact h1
            · unfold SvmMktFlatSideAdl at h2 ⊢
              rw [hRd64 MktOff.rawBasisLong (by decide), hRd64 MktOff.oiLong (by decide), hRd64 MktOff.adlLong (by decide),
                  hRd64 MktOff.rawBasisShort (by decide), hRd64 MktOff.oiShort (by decide), hRd64 MktOff.adlShort (by decide)]; exact h2
            · unfold SvmMktAdlProRataInv at h3 ⊢
              rw [hRd64 MktOff.oiLong (by decide), hRd64 MktOff.rawBasisLong (by decide), hRd64 MktOff.adlLong (by decide),
                  hRd64 MktOff.oiShort (by decide), hRd64 MktOff.rawBasisShort (by decide), hRd64 MktOff.adlShort (by decide)]; exact h3
            · rw [hRd64 MktOff.totalPosPnl (by decide), hRd64 MktOff.realizedPool (by decide)]; exact hId
          exact ⟨hIns, hInv, hBndI, fun h0 => by
            rw [hRd8 MktOff.deficitMode (by decide)]; exact hStepI.2.2.2.2.1 h0⟩
        · have hjGt : (i + 1).toNat ≤ j := by omega
          have hMJ := hMktV j hj2
          have hRd64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
              s1.readU64 (AccountView.dataPtr (mktAt j) + o) = s.readU64 (AccountView.dataPtr (mktAt j) + o) := fun o ho =>
            readU64_eq_of_mem_eq fun b hb => hMktGtUnch j hjGt hj2 _ (hMJ.inSpan_sub (off := o) (w := 8) ho (by
              have hnw := (hMJ.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
              unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          have hRd8 : ∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat →
              s1.readU8 (AccountView.dataPtr (mktAt j) + o) = s.readU8 (AccountView.dataPtr (mktAt j) + o) := fun o ho =>
            hMktGtUnch j hjGt hj2 _ (hMJ.inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
          have ⟨hIns, hInv, hBnd, hDef⟩ := hRecMkts j hjGt hj2
          refine ⟨?_, ?_, hBnd, fun h0 => hDef (by rw [hRd8 MktOff.deficitMode (by decide)]; exact h0)⟩
          · rw [hRd64 MktOff.insurance (by decide)] at hIns; exact hIns
          · intro hnb hfl hadl
            obtain ⟨h1, h2, h3, g, l, hc, hId⟩ := hInv
              (by unfold SvmMktNoBankruptcyNoAdl at hnb ⊢
                  rw [hRd8 MktOff.deficitMode (by decide), hRd64 MktOff.oiLong (by decide), hRd64 MktOff.rawBasisLong (by decide),
                      hRd64 MktOff.oiShort (by decide), hRd64 MktOff.rawBasisShort (by decide),
                      hRd64 MktOff.adlLong (by decide), hRd64 MktOff.adlShort (by decide)]; exact hnb)
              (by unfold SvmMktFlatSideAdl at hfl ⊢
                  rw [hRd64 MktOff.rawBasisLong (by decide), hRd64 MktOff.oiLong (by decide), hRd64 MktOff.adlLong (by decide),
                      hRd64 MktOff.rawBasisShort (by decide), hRd64 MktOff.oiShort (by decide), hRd64 MktOff.adlShort (by decide)]; exact hfl)
              (by unfold SvmMktAdlProRataInv at hadl ⊢
                  rw [hRd64 MktOff.oiLong (by decide), hRd64 MktOff.rawBasisLong (by decide), hRd64 MktOff.adlLong (by decide),
                      hRd64 MktOff.oiShort (by decide), hRd64 MktOff.rawBasisShort (by decide), hRd64 MktOff.adlShort (by decide)]; exact hadl)
            rw [hRd64 MktOff.totalPosPnl (by decide), hRd64 MktOff.realizedPool (by decide)] at hId
            exact ⟨h1, h2, h3, g, l, hc, hId⟩
    · simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨_, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by
        have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      refine ⟨memEqOutside_refl _ _, StackStep.refl s _, rfl, fun j hj1 hj2 => by omega⟩
  · simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok
    rcases hok with ⟨_, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by
      have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    refine ⟨memEqOutside_refl _ _, StackStep.refl s _, rfl, fun j hj1 hj2 => by omega⟩
termination_by (MAX_LEGS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt8
  have h8 : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _ : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-! #### 7D. End-to-End Op 23 (`TradeWithMatcher`) Execution, Chain Lift & Unified Summary -/

/-- Exact post-state facts extracted from a succeeding `Program.handleTradeWithMatcher` call
    under ANY `CpiPolicyAgave progId hCpi` external matcher CPI handler. -/
private structure Op23ExecPost (progId : Pubkey) (s sPost : SvmState)
    (specs : List SerializedAccSpec) (k : Nat) : Prop where
  hkPos      : 1 ≤ k
  hkLe       : k ≤ 8
  hLen       : 6 + k ≤ specs.length
  hNd0       : (specs[0]'(by omega)).isDup = false
  hNd1       : (specs[1]'(by omega)).isDup = false
  hNd2       : (specs[2]'(by omega)).isDup = false
  hNd3       : (specs[3]'(by omega)).isDup = false
  hNd4       : (specs[4]'(by omega)).isDup = false
  hNd5       : (specs[5]'(by omega)).isDup = false
  hWrt0      : s.readU8 (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0
  hWrt1      : s.readU8 (accPtr ACC_MEM_LO specs 1 + ABI.accIsWritableOffset) ≠ 0
  hSig2      : s.readU8 (accPtr ACC_MEM_LO specs 2 + ABI.accIsSignerOffset) ≠ 0
  hWrt3      : s.readU8 (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0
  hWrt5      : s.readU8 (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0
  hOwn0      : accOwner s (accPtr ACC_MEM_LO specs 0) = progId
  hLen0      : s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size
  hMag0      : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_DEX
  hOwn1      : accOwner s (accPtr ACC_MEM_LO specs 1) = progId
  hLen1      : s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size
  hMag1      : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) = MAGIC_PORTFOLIO
  hDex1      : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0)
  hOwner1    : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.owner) = accKey s (accPtr ACC_MEM_LO specs 2)
  hOwn3      : accOwner s (accPtr ACC_MEM_LO specs 3) = progId
  hLen3      : s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size
  hMag3      : s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 0) = MAGIC_PORTFOLIO
  hDex3      : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0)
  hMcNz3     : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero
  hMcEq3     : accKey s (accPtr ACC_MEM_LO specs 5) = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx)
  hOwn5      : accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4)
  hMpNeProg  : accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId
  hMpNeSpl   : accKey s (accPtr ACC_MEM_LO specs 4) ≠ splTokenProgId
  hPostMcMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) = MAGIC_MRET
  hMktNd     : ∀ j (hj : j < k), (specs[6 + j]'(by omega)).isDup = false
  hMktWrt    : ∀ j (hj : j < k), (specs[6 + j]'(by omega)).isWritable ≠ 0
  hMktOwn    : ∀ j, j < k → accOwner s (accPtr ACC_MEM_LO specs (6 + j)) = progId
  hMktLen    : ∀ j, j < k → s.readU64 (accPtr ACC_MEM_LO specs (6 + j) + ABI.accDataLenOffset) = MktOff.size
  hMktMag    : ∀ j, j < k → s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + 0) = MAGIC_MARKET
  hMktDex    : ∀ j, j < k → readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0)
  hMode0     : ∃ mode0 : UInt8, mode0 = 0 ∨ mode0 = 1 ∨ mode0 = 4
  hFootprint :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ DexTradeMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) x →
      ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) x →
      ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) x →
      ¬ (let p5 := accPtr ACC_MEM_LO specs 5
         p5.toNat + 40 ≤ x.toNat ∧ x.toNat < p5.toNat + 88 + (s.readU64 (p5 + ABI.accDataLenOffset)).toNat + 10240) →
      ¬ (∃ j, j < k ∧ MktTradeMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) x) →
      sPost.mem x = s.mem x
  hCons4 :
    let dD := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
    (sPost.readU64 (dD + DexOff.totalCapital)).toNat + (sPost.readU64 (dD + DexOff.totalInsurance)).toNat +
      (sPost.readU64 (dD + DexOff.totalResidual)).toNat + (sPost.readU64 (dD + DexOff.totalRewards)).toNat =
    (s.readU64 (dD + DexOff.totalCapital)).toNat + (s.readU64 (dD + DexOff.totalInsurance)).toNat +
      (s.readU64 (dD + DexOff.totalResidual)).toNat + (s.readU64 (dD + DexOff.totalRewards)).toNat
  hMktPost : ∀ j, j < k →
    let mD := AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))
    sPost.readU64 (mD + MktOff.insurance) = s.readU64 (mD + MktOff.insurance) ∧
    (SvmMktNoBankruptcyNoAdl mD s → SvmMktFlatSideAdl mD s → SvmMktAdlProRataInv mD s →
      SvmMktNoBankruptcyNoAdl mD sPost ∧ SvmMktFlatSideAdl mD sPost ∧ SvmMktAdlProRataInv mD sPost ∧
      (∃ g l hc : Nat,
        hc + (sPost.readU64 (mD + MktOff.totalPosPnl)).toNat + (s.readU64 (mD + MktOff.realizedPool)).toNat + l =
          (s.readU64 (mD + MktOff.totalPosPnl)).toNat + (sPost.readU64 (mD + MktOff.realizedPool)).toNat + g)) ∧
    (∃ b : MatcherFillBounds, b.valid) ∧
    (s.readU8 (mD + MktOff.deficitMode) = 0 → sPost.readU8 (mD + MktOff.deficitMode) = 0)

/-- Helper: extract non-dup slot pointer bounds (`ACC_MEM_LO ≤ p`, `p + 88 + dataLen + 10240 < 2^64`). -/
private theorem validSlot_nonDup_bounds {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    {idx : Nat} (hi : idx < specs.length) (hnd : (specs[idx]'hi).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat ∧
    s.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) = (specs[idx]'hi).dataLen ∧
    (accPtr ACC_MEM_LO specs idx).toNat + 88 + (specs[idx]'hi).dataLen.toNat + 10240 < 2 ^ 64 := by
  have hV := hv.slotsValid idx hi
  unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hNoW := hv.noWrap
  have hSucc : accOffsetNat specs (idx + 1) = accOffsetNat specs idx + (specs[idx]'hi).stride.toNat := accOffsetNat_succ hi
  have hMono : accOffsetNat specs (idx + 1) ≤ accOffsetNat specs specs.length := accOffsetNat_mono (Nat.succ_le_of_lt hi) (Nat.le_refl specs.length)
  have hBnd := accStride_bounds (specs[idx]'hi).dataLen hV.2.2.2.2.2.2.2.2
  have hStr : (specs[idx]'hi).stride = ((specs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  rw [hStr] at hSucc
  unfold totalAccsBytes at hNoW
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine ⟨by have := hv.aboveAccLo; omega, hV.2.2.2.2.2.2.2.1, ?_⟩
  omega

/-- Helper: `SpanValid` for a non-dup slot whose `dataLen = sz`. -/
private theorem validSlot_spanValid {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    {idx : Nat} (hi : idx < specs.length) (hnd : (specs[idx]'hi).isDup = false)
    {sz : UInt64} (hSz : s.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) = sz) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz := by
  have ⟨hLo, hDL, hNW⟩ := validSlot_nonDup_bounds hv hi hnd
  have hEq : (specs[idx]'hi).dataLen = sz := hDL.symm.trans hSz
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  rw [hEq] at hNW
  exact ⟨by omega, by omega⟩

/-- Helper: `spansDisjoint` between two distinct non-dup account data spans of sizes `≤ dataLen`. -/
private theorem validSlot_data_disjoint {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    {i j : Nat} (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j)
    (hni : (specs[i]'hi).isDup = false) (hnj : (specs[j]'hj).isDup = false)
    {li lj : UInt64}
    (hli : li.toNat ≤ (specs[i]'hi).dataLen.toNat) (hlj : lj.toNat ≤ (specs[j]'hj).dataLen.toNat) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) li
                  (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) lj := by
  have hD := hv.data_disjoint hi hj hne hni hnj
  have ⟨_, _, hNWi⟩ := validSlot_nonDup_bounds hv hi hni
  have ⟨_, _, hNWj⟩ := validSlot_nonDup_bounds hv hj hnj
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAddI : ((specs[i]'hi).dataLen + ABI.maxPermittedDataIncrease).toNat = (specs[i]'hi).dataLen.toNat + 10240 :=
    u64_add_toNat_noWrap (by omega)
  have hAddJ : ((specs[j]'hj).dataLen + ABI.maxPermittedDataIncrease).toNat = (specs[j]'hj).dataLen.toNat + 10240 :=
    u64_add_toNat_noWrap (by omega)
  dsimp only at hD; unfold spansDisjoint at hD ⊢; rw [hAddI, hAddJ] at hD; omega

/-- Helper: `ixPtr = afterAccsPtr ACC_MEM_LO specs + 8` sits strictly above every non-dup slot's data span. -/
private theorem validSlot_ix_disjoint {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    {idx : Nat} (hi : idx < specs.length) (hnd : (specs[idx]'hi).isDup = false)
    {lIx lData : UInt64} (hlData : lData.toNat ≤ (specs[idx]'hi).dataLen.toNat) :
    spansDisjoint (afterAccsPtr ACC_MEM_LO specs + 8) lIx (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) lData := by
  have ⟨_, _, hNW⟩ := validSlot_nonDup_bounds hv hi hnd
  have hV := hv.slotsValid idx hi
  unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hBnd := accStride_bounds (specs[idx]'hi).dataLen hV.2.2.2.2.2.2.2.2
  have hStr : (specs[idx]'hi).stride = ((specs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hAfter := hv.accPtr_toNat (Nat.le_refl specs.length)
  have hAfterEq : afterAccsPtr ACC_MEM_LO specs = accPtr ACC_MEM_LO specs specs.length := rfl
  have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hTot := accOffsetNat_add_stride_le_total hi
  have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hIx8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 :=
    u64_add_toNat_noWrap (by rw [hAfterEq, hAfter]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hBnd' : 88 + (specs[idx]'hi).dataLen.toNat + 10240 ≤ (specs[idx]'hi).stride.toNat := by
    rw [hStr]; have := hBnd.1; omega
  unfold totalAccsBytes at hTot
  unfold spansDisjoint; rw [hIx8, hAfterEq, hAfter, hDP, hpk]; omega

/-- Helper: any non-dup slot `idx ≠ 5` is completely disjoint from slot 5's Agave CPI mutable region
    `[p5 + 40, p5 + 88 + dlen5 + 10240)`. -/
private theorem validSlot_disjoint_from_slot5_cpi {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    {idx : Nat} (hi : idx < specs.length) (h5 : 5 < specs.length) (hne : idx ≠ 5)
    (hni : (specs[idx]'hi).isDup = false) (hn5 : (specs[5]'h5).isDup = false)
    {sz : UInt64} (hSz : sz.toNat ≤ (specs[idx]'hi).dataLen.toNat)
    {x : UInt64} (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x) :
    let p5 := accPtr ACC_MEM_LO specs 5
    ¬ (p5.toNat + 40 ≤ x.toNat ∧ x.toNat < p5.toNat + 88 + (s.readU64 (p5 + ABI.accDataLenOffset)).toNat + 10240) := by
  have ⟨_, hDL5, hNW5⟩ := validSlot_nonDup_bounds hv h5 hn5
  have ⟨_, _, hNWi⟩ := validSlot_nonDup_bounds hv hi hni
  have hVi := hv.slotsValid idx hi
  have hV5 := hv.slotsValid 5 h5
  unfold ValidAccSlot at hVi hV5; simp only [hni, hn5, Bool.false_eq_true, ↓reduceIte] at hVi hV5
  have hBi := accStride_bounds (specs[idx]'hi).dataLen hVi.2.2.2.2.2.2.2.2
  have hB5 := accStride_bounds (specs[5]'h5).dataLen hV5.2.2.2.2.2.2.2.2
  have hSi : (specs[idx]'hi).stride = ((specs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hni]
  have hS5 : (specs[5]'h5).stride = ((specs[5]'h5).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hn5]
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hBi' : 88 + (specs[idx]'hi).dataLen.toNat + 10240 ≤ (specs[idx]'hi).stride.toNat := by rw [hSi]; have := hBi.1; omega
  have hB5' : 88 + (specs[5]'h5).dataLen.toNat + 10240 ≤ (specs[5]'h5).stride.toNat := by rw [hS5]; have := hB5.1; omega
  have hDisj := hv.slots_disjoint hi h5 hne
  have hDPi : (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  dsimp only; intro hIn
  have hIn' : (accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (specs[5]'h5).dataLen.toNat + 10240 := by
    rw [← hDL5]; exact hIn
  unfold inSpan at hx; rw [hDPi] at hx
  rcases hDisj with h1 | h2 <;> omega

private theorem prog_getClockSlot_full {r : UInt64} {s s' : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI) (h : Program.getClockSlot s = .ok r s') :
    s'.stackSp = STACK_MEM_HI - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have hEqLean : LeanSVM.getClockSlot s = .ok r s' := by
    unfold Program.getClockSlot at h; unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢
    exact h
  have h40 : 40 ≤ s.stackSp.toNat := by rw [hSp]; decide
  have hNe : s.stackSp - 40 ≠ 0 := by rw [hSp]; decide
  have ⟨_, hSp', hMem⟩ := getClockSlot_ok_spec r s s' h40 hNe hEqLean
  have hCpi : s'.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.getClockSlot at hEqLean
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at hEqLean
    rcases hEqLean with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    rw [hAlign] at hbuf; subst hbuf
    unfold getClock sysGetClock at hclk
    have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hNe
    rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
    cases hclk; rfl
  refine ⟨by rw [hSp', hSp], hCpi, fun x hx => hMem x (fun hin => by
    unfold inSpan at hin; rw [hSp] at hin
    have h1 : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
    have h2 : (40 : UInt64).toNat = 40 := rfl
    have h3 : ACC_MEM_LO.toNat = 0x400000000 := rfl
    omega)⟩

/-- **End-to-End Execution Spec for Op 23 (`Program.handleTradeWithMatcher`) under ANY `CpiPolicyAgave`**. -/
private theorem op23_exec_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hCpiEq : s.cpiHandler = hCpi)
    (hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) = progId)
    (hSpEq : s.stackSp = STACK_MEM_HI)
    (hNdNe : ∀ i j (hi : i < specs.length) (hj : j < specs.length), i ≠ j →
      (specs[i]'hi).isDup = false → (specs[j]'hj).isDup = false →
      accKey s (accPtr ACC_MEM_LO specs i) ≠ accKey s (accPtr ACC_MEM_LO specs j))
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ k : Nat, Op23ExecPost progId s sPost specs k := by
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Program.handleTradeWithMatcher at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨n, dex, ix, progIdPtr⟩, s0, hP, hOk⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hOk
  have ⟨hN7Ix20, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN7Ix20
  have hOk := bind_loadU8_ok hOk
  let k8 : UInt8 := s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let k : UInt64 := k8.toUInt64
  have ⟨hkBnd, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hOk⟩ := bind_require_ok hOk
  simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hOk⟩ := bind_require_ok hOk
  simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ specs.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hSLt := hv.lenLt64
    have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSLt]
    have hLe := UInt64.le_iff_toNat_le.mp hNGe; rw [h6k, hOf] at hLe; omega
  have hIx2k : 2 + k.toNat * 18 ≤ ixLen.toNat := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by
      rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by
      rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2] at hLe; omega
  -- Advance 6 `AccountView.nextCursor` calls (`slots 0..6`), normalizing `0+1+...` to `1..6`
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨takerPfl, s1, hN0, hOk⟩
  rw [hv.nextCursor_at (by omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨takerOwner, s1, hN1, hOk⟩
  rw [hv.nextCursor_at (by omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨lpPfl, s1, hN2, hOk⟩
  rw [hv.nextCursor_at (by omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨matcherProg, s1, hN3, hOk⟩
  rw [hv.nextCursor_at (by omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨matcherCtx, s1, hN4, hOk⟩
  rw [hv.nextCursor_at (by omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mkt0, s1, hN5, hOk⟩
  rw [hv.nextCursor_at (by omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  -- 6 `requireNonDup` + `requireSigner` + 4 `requireWritable` + `requireKeyNe` + 3 `checkOwnedMagic` + 3 `requireKeyEq`
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd4Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd5Ok, hOk⟩
  have hNd0 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, hSig2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt5Ok, hOk⟩
  have hSig2 := ((prog_requireSigner_ok_iff _ _ _).mp hSig2Ok).1
  have hWrt0 := ((prog_requireWritable_ok_iff _ _ _).mp hWrt0Ok).1
  have hWrt1 := ((prog_requireWritable_ok_iff _ _ _).mp hWrt1Ok).1
  have hWrt3 := ((prog_requireWritable_ok_iff _ _ _).mp hWrt3Ok).1
  have hWrt5 := ((prog_requireWritable_ok_iff _ _ _).mp hWrt5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm0, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm1, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm3, hOk⟩
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCm0 with ⟨hOwn0P, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCm1 with ⟨hOwn1P, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCm3 with ⟨hOwn3P, hLen3, hMag3, _⟩
  have hOwn0 : accOwner s (accPtr ACC_MEM_LO specs 0) = progId := hOwn0P.trans hProgIdEq
  have hOwn1 : accOwner s (accPtr ACC_MEM_LO specs 1) = progId := hOwn1P.trans hProgIdEq
  have hOwn3 : accOwner s (accPtr ACC_MEM_LO specs 3) = progId := hOwn3P.trans hProgIdEq
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn1KOk, hOk⟩
  have hDex1 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) :=
    ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDex1Ok).1.symm
  have hDex3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) :=
    ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDex3Ok).1.symm
  have hOwner1 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.owner) = accKey s (accPtr ACC_MEM_LO specs 2) :=
    ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwn1KOk).1.symm
  -- 6 matcher checks
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hOk with ⟨isZ, hPzOk, hOk⟩
  have ⟨hNotZ, hOk⟩ := bind_require_ok hOk
  have hMcNz3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero := by
    have hPz := ((prog_pubkeyIsZero_ok_iff _ _ _ _).mp hPzOk).1
    rw [hPz] at hNotZ; simpa using hNotZ
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hMcEqOk, hOk⟩
  have hMcEq3 : accKey s (accPtr ACC_MEM_LO specs 5) = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) :=
    ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hMcEqOk).1
  rcases bind_pureM_ok (PureM.isExecutable _) hOk with ⟨_, _, hOk⟩
  have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, hMpNeOk, hOk⟩
  have hMpNeProg : accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId := by
    rw [← hProgIdEq]; exact ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hMpNeOk).1
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn5Ok, hOk⟩
  have hOwn5 : accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4) :=
    ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwn5Ok).1
  rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨mcDL, hMcDLOk, hOk⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by
    unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hOk⟩ := bind_require_ok hOk
  simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by
      rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by
      rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; omega
  -- `preSeq`, `getClockSlot`
  have hOk := bind_loadU64_ok hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨curSlot, sClk, hClk, hOk⟩
  have ⟨hClkSp, hClkCpi, hClkAcc⟩ := prog_getClockSlot_full hSpEq hClk
  -- 3 `stackAlloc`: `mktArr = STACK_MEM_HI - 104`, `reqBuf = STACK_MEM_HI - 520`, `ctxBuf = STACK_MEM_HI - 576`
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktArr, sa1, hA1, hOk⟩
  rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨hMktArrEq, hsa1⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨reqBuf, sa2, hA2, hOk⟩
  rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨hReqBufEq, hsa2⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ctxBuf, sa3, hA3, hOk⟩
  rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨hCtxBufEq, hsa3⟩
  have hMktArrVal : mktArr = STACK_MEM_HI - 104 := by rw [hMktArrEq, hClkSp]; decide
  have hReqBufVal : reqBuf = STACK_MEM_HI - 520 := by rw [hReqBufEq, hsa1]; dsimp only; rw [hMktArrVal]; decide
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := by rw [hCtxBufEq, hsa2]; dsimp only; rw [hReqBufVal]; decide
  have hMktArrNat : mktArr.toNat = 0x300000000 - 104 := by rw [hMktArrVal]; decide
  have hReqBufNat : reqBuf.toNat = 0x300000000 - 520 := by rw [hReqBufVal]; decide
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by rw [hCtxBufVal]; decide
  have hSa3Sp : sa3.stackSp = ctxBuf := by rw [hsa3]
  have hSa3Cpi : sa3.cpiHandler = hCpi := by rw [hsa3, hsa2, hsa1]; exact hClkCpi.trans hCpiEq
  have hSa3Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sa3.mem x = s.mem x := fun x hx => by
    rw [hsa3, hsa2, hsa1]; exact hClkAcc x hx
  -- 12 stores into `reqBuf` and `ctxBuf`
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (reqBuf + c).toNat = (0x300000000 - 520) + c.toNat := fun c hc => by
    rw [u64_add_toNat_noWrap (by omega), hReqBufNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by
    rw [u64_add_toNat_noWrap (by omega), hCtxBufNat]
  obtain ⟨st1, hOk, sp1, cp1, id1, rReq0, m1⟩ := storeU8_bind_step hOk
  obtain ⟨st2, hOk, sp2, cp2, id2, _, m2⟩ := storeU8_bind_step hOk
  have hOk := bind_loadU64_ok hOk
  obtain ⟨st3, hOk, sp3, cp3, id3, _, m3⟩ := storeU64_bind_step (by rw [hReqAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hOk
  obtain ⟨st4, hOk, sp4, cp4, id4, _, m4⟩ := storeU64_bind_step (by rw [hReqAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hOk
  obtain ⟨st5, hOk, sp5, cp5, id5, _, m5⟩ := storeU64_bind_step (by rw [hReqAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hOk
  obtain ⟨st6, hOk, sp6, cp6, id6, rCtx0, m6⟩ := storeU64_bind_step (by rw [hCtxAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega) hOk
  obtain ⟨st7, hOk, sp7, cp7, id7, rCtx8, m7⟩ := storeU64_bind_step (by rw [hCtxAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hOk
  obtain ⟨st8, hOk, sp8, cp8, id8, rCtx16, m8⟩ := storeU64_bind_step (by rw [hCtxAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hOk
  obtain ⟨st9, hOk, sp9, cp9, id9, rCtx24, m9⟩ := storeU64_bind_step (by rw [hCtxAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hOk
  obtain ⟨st10, hOk, sp10, cp10, id10, rCtx32, m10⟩ := storeU64_bind_step (by rw [hCtxAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hOk
  obtain ⟨st11, hOk, sp11, cp11, id11, rCtx40, m11⟩ := storeU64_bind_step (by rw [hCtxAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hOk
  obtain ⟨st12, hOk, sp12, cp12, id12, rCtx48, m12⟩ := storeU64_bind_step (by rw [hCtxAdd 48 (by decide)]; have : (48 : UInt64).toNat = 48 := rfl; omega) hOk
  have hSt12Sp : st12.stackSp = ctxBuf :=
    (sp12.trans (sp11.trans (sp10.trans (sp9.trans (sp8.trans (sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))))))))).trans hSa3Sp
  have hSt12Cpi : st12.cpiHandler = hCpi :=
    (cp12.trans (cp11.trans (cp10.trans (cp9.trans (cp8.trans (cp7.trans (cp6.trans (cp5.trans (cp4.trans (cp3.trans (cp2.trans cp1))))))))))).trans hSa3Cpi
  have hSt12Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x := fun x hx => by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
    rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
        m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
        m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
        m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega),
        m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        m6 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega),
        m5 x (by unfold inSpanNat; rw [hReqAdd 24 (by decide)]; omega),
        m4 x (by unfold inSpanNat; rw [hReqAdd 16 (by decide)]; omega),
        m3 x (by unfold inSpanNat; rw [hReqAdd 8 (by decide)]; omega),
        m2 x (by intro hEq; have := congrArg UInt64.toNat hEq; rw [hReqAdd 1 (by decide)] at this; omega),
        m1 x (by intro hEq; have := congrArg UInt64.toNat hEq; rw [hReqAdd 0 (by decide)] at this; omega),
        hSa3Acc x hx]
  have hSt12Req0 : st12.mem reqBuf = 2 := by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
    rw [m12 _ (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
        m11 _ (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
        m10 _ (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
        m9 _ (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        m8 _ (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega),
        m7 _ (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        m6 _ (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega),
        m5 _ (by unfold inSpanNat; rw [hReqAdd 24 (by decide)]; omega),
        m4 _ (by unfold inSpanNat; rw [hReqAdd 16 (by decide)]; omega),
        m3 _ (by unfold inSpanNat; rw [hReqAdd 8 (by decide)]; omega),
        m2 _ (by intro hEq; have := congrArg UInt64.toNat hEq; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega)]
    simpa [SvmState.readU8, u64_add_0] using rReq0
  have hCtxRd12 : ∀ o : UInt64, o.toNat ≤ 48 → ∀ stA stB : SvmState,
      (∀ x : UInt64, (ctxBuf + o).toNat ≤ x.toNat → x.toNat < (ctxBuf + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (ctxBuf + o) = stB.readU64 (ctxBuf + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_eq fun b hb => hEq _
      (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
      (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
  have hC12_0 : st12.readU64 (ctxBuf + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) :=
    (hCtxRd12 0 (by decide) _ _ fun x hx1 hx2 => by
      have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
      have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 0 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
          m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
          m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega),
          m7 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans rCtx0
  have hC12_8 : st12.readU64 (ctxBuf + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + ixLen :=
    (hCtxRd12 8 (by decide) _ _ fun x hx1 hx2 => by
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
      have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 8 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
          m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
          m8 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans rCtx8
  have hC12_16 : st12.readU64 (ctxBuf + 16) = afterAccsPtr ACC_MEM_LO specs + 8 :=
    (hCtxRd12 16 (by decide) _ _ fun x hx1 hx2 => by
      have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
      have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 16 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
          m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          m9 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans rCtx16
  have hC12_24 : st12.readU64 (ctxBuf + 24) = mktArr :=
    (hCtxRd12 24 (by decide) _ _ fun x hx1 hx2 => by
      have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 24 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega),
          m10 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans rCtx24
  have hC12_32 : st12.readU64 (ctxBuf + 32) = reqBuf :=
    (hCtxRd12 32 (by decide) _ _ fun x hx1 hx2 => by
      have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl
      have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 32 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega),
          m11 x (by unfold inSpanNat; rw [hCtxAdd 40 (by decide)]; omega)]).trans rCtx32
  have hC12_40 : st12.readU64 (ctxBuf + 40) = k :=
    (hCtxRd12 40 (by decide) _ _ fun x hx1 hx2 => by
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
      rw [hCtxAdd 40 (by decide)] at hx1 hx2
      rw [m12 x (by unfold inSpanNat; rw [hCtxAdd 48 (by decide)]; omega)]).trans rCtx40
  have hC12_48 : st12.readU64 (ctxBuf + 48) = curSlot := rCtx48
  -- Geometry bounds for `ixPtr`, `progIdPtr`, `dex`, `matcherProg`, `matcherCtx`, `lpPfl`
  have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
    hv.accPtr_toNat (Nat.le_refl specs.length)
  have hIxPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat specs specs.length := by
    rw [u64_add_toNat_noWrap (by rw [hAfterNat]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAfterNat]
    have : (8 : UInt64).toNat = 8 := rfl; omega
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat specs specs.length + ixLen.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hIxPtrNat]; omega), hIxPtrNat]
  have hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64 := ⟨by omega, by omega⟩
  have hProgOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat + 32 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  obtain ⟨hLo0, hDL0, hNW0⟩ := validSlot_nonDup_bounds hv (by omega) hNd0
  obtain ⟨hLo1, hDL1, hNW1⟩ := validSlot_nonDup_bounds hv (by omega) hNd1
  obtain ⟨hLo3, hDL3, hNW3⟩ := validSlot_nonDup_bounds hv (by omega) hNd3
  obtain ⟨hLo4, _, hNW4⟩ := validSlot_nonDup_bounds hv (by omega) hNd4
  obtain ⟨hLo5, hDL5, hNW5⟩ := validSlot_nonDup_bounds hv (by omega) hNd5
  -- Run `prepMatcherOffersLoop`
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨afterMkts, sPrep, hPrep, hOk⟩
  have hPrepS := prepMatcherOffersLoop_spec hv (accPtr ACC_MEM_LO specs 0)
    (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) (afterAccsPtr ACC_MEM_LO specs + 8)
    mktArr reqBuf ctxBuf k curSlot hkLe hLen6k
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Acc
    hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    hIxOk hProgOk ⟨hLo0, by omega⟩ hPrep
  rcases hPrepS with ⟨rfl, hPrepSp, hPrepCpi, _, hPrepAcc, hPrepFrame, _, hPrepMkts⟩
  have hPrepSpEq : sPrep.stackSp = ctxBuf := hPrepSp.trans hSt12Sp
  have hPrepCpiEq : sPrep.cpiHandler = hCpi := hPrepCpi.trans hSt12Cpi
  have hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x :=
    fun x hx => (hPrepAcc x (by omega)).trans (hSt12Acc x hx)
  have hPrepReq0 : sPrep.mem reqBuf = 2 := by
    rw [hPrepFrame reqBuf (Or.inl (by omega)) (Or.inl (by omega))]; exact hSt12Req0
  -- Helper: `sPrep` agrees with `s` on `accKey`, `readU64` in account memory
  have hPrepEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sPrep p = readPubkey s p :=
    fun p h1 h2 => by
      have hRd64 : ∀ q : Ptr, ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 8 ≤ 2 ^ 64 → sPrep.readU64 q = s.readU64 q :=
        fun q hq1 hq2 => readU64_eq_of_mem_eq fun b hb => hPrepAccOrig _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
      have h8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
      have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
      unfold readPubkey
      rw [hRd64 p h1 (by omega), hRd64 (p + 8) (by omega) (by omega),
          hRd64 (p + 16) (by omega) (by omega), hRd64 (p + 24) (by omega) (by omega)]
  have hPrepAccKey : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 88 ≤ 2 ^ 64 → accKey sPrep p = accKey s p :=
    fun p h1 h2 => hPrepEqPk _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
  have hPrepDL5 : sPrep.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) =
      s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) :=
    readU64_eq_of_mem_eq fun b hb => hPrepAccOrig _ (by
      have h80 : (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
      rw [u64_add_ofNat_toNat_noWrap (by rw [h80]; omega), h80]; omega)
  -- Branch `if n >= 7 + k`: BOTH branches invoke `cpiCallMatcher_agave_frame hPol`!
  have hKCases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    have hk8 : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨
               k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
    rcases hk8 with h|h|h|h|h|h|h|h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
    · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
  have hCpiJoin :
      ∃ sCpi,
        accKey s (accPtr ACC_MEM_LO specs 4) ≠ splTokenProgId ∧
        sCpi.stackSp = ctxBuf - 256 ∧
        (∀ a : UInt64, ctxBuf.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → sCpi.mem a = sPrep.mem a) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧
             a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240) →
          sCpi.mem a = s.mem a) ∧
        (do
          Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
            (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1)
          let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
          storeU64 freshCtx 8 mktArr
          storeU64 freshCtx 16 k
          storeU64 freshCtx 24 (accPtr ACC_MEM_LO specs (6 + k.toNat))
          storeU64 freshCtx 32 trailCnt
          let argsBuf ← stackAlloc 40
          storeU64 argsBuf 32 freshCtx
          storeU64 ctxBuf 0 (afterAccsPtr ACC_MEM_LO specs + 8)
          storeU64 ctxBuf 8 mktArr
          storeU64 ctxBuf 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
          storeU64 ctxBuf 24 k
          storeU64 ctxBuf 32 argsBuf
          Program.settleMatcherOffersLoop
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
            ctxBuf 0) sCpi = .ok () sPost := by
    by_cases hN7k : UInt64.ofNat specs.length ≥ 7 + k
    · have hN7k' : UInt64.ofNat specs.length ≥ 7 + (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64 := hN7k
      simp only [hN7k', ↓reduceIte] at hOk
      have hLen7k : 6 + k.toNat < specs.length := by
        have h7k : (7 + k).toNat = 7 + k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
        have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
        have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hOf] at hLe; omega
      have hOk := bind_rawLoadU8_ok hOk
      have ⟨hNdExB, hOk⟩ := bind_require_ok hOk
      have hLoEx : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + k.toNat)).toNat := by
        rw [hv.accPtr_toNat (Nat.le_of_lt hLen7k)]; have := hv.aboveAccLo; omega
      have hNdEx : (specs[6 + k.toNat]'hLen7k).isDup = false := by
        apply nonDup_of_marker hv hLen7k
        have hEq : sPrep.mem (accPtr ACC_MEM_LO specs (6 + k.toNat)) = s.mem (accPtr ACC_MEM_LO specs (6 + k.toNat)) :=
          hPrepAccOrig _ hLoEx
        unfold SvmState.readU8; rw [← hEq]; exact beq_iff_eq.mp hNdExB
      obtain ⟨_, _, hNWEx⟩ := validSlot_nonDup_bounds hv hLen7k hNdEx
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sCpi, hCpiCall, hRest⟩
      have hMask3 : (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
        rcases hKCases with hk|hk|hk|hk|hk|hk|hk|hk <;> (rw [hk]; decide)
      have hF := cpiCallMatcher_agave_frame hPol
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
        (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3)
        reqBuf (((32 + k * 48) <<< 8) ||| 3) sPrep sCpi hPrepCpiEq
        (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega)
        (Or.inr hMask3) hPrepReq0 (by rw [hPrepSpEq]; omega)
        (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg)
        ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩
        (fun _ => ⟨hLoEx, by omega, hLo3, by omega,
          by rw [hPrepAccKey _ hLoEx (by omega), hPrepAccKey _ hLo5 (by omega)]
             exact hNdNe (6 + k.toNat) 5 hLen7k (by omega) (by omega) hNdEx hNd5,
          by rw [hPrepAccKey _ hLo3 (by omega), hPrepAccKey _ hLo5 (by omega)]
             exact hNdNe 3 5 (by omega) (by omega) (by omega) hNd3 hNd5⟩) hCpiCall
      rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF
      exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩
    · have hN7k' : ¬ (UInt64.ofNat specs.length ≥ 7 + (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64) := hN7k
      simp only [hN7k', ↓reduceIte] at hOk
      rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sCpi, hCpiCall, hRest⟩
      have hMask1 : (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 := by
        rcases hKCases with hk|hk|hk|hk|hk|hk|hk|hk <;> (rw [hk]; decide)
      have hF := cpiCallMatcher_agave_frame hPol
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
        reqBuf (((32 + k * 48) <<< 8) ||| 1) sPrep sCpi hPrepCpiEq
        (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega)
        (Or.inl hMask1) hPrepReq0 (by rw [hPrepSpEq]; omega)
        (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg)
        ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩
        (fun h3 => absurd (hMask1.symm.trans h3) (by decide)) hCpiCall
      rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF
      exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩
  rcases hCpiJoin with ⟨sCpi, hMpNeSpl, hCpiSp, hCpiStk, hCpiAcc, hRest⟩
  -- `validateMatcherHeader`
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  have hValS := kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH
  rcases hValS with ⟨hsVal, hMcMagCpi, _, _⟩
  subst sVal
  -- 2 `stackAlloc` (`freshCtx = STACK_MEM_HI - 872`, `argsBuf = STACK_MEM_HI - 912`) + 11 stack stores
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨freshCtx, sf1, hAf1, hRest⟩
  rw [stackAlloc_ok_iff] at hAf1; rcases hAf1 with ⟨hFreshEq, hsf1⟩
  have hFreshVal : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hCpiSp, hCtxBufVal]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshVal]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = (0x300000000 - 872) + c.toNat := fun c hc => by
    rw [u64_add_toNat_noWrap (by omega), hFreshNat]
  obtain ⟨sf2, hRest, spf2, _, _, _, mf2⟩ := storeU64_bind_step (by rw [hFreshAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega) hRest
  obtain ⟨sf3, hRest, spf3, _, _, _, mf3⟩ := storeU64_bind_step (by rw [hFreshAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hRest
  obtain ⟨sf4, hRest, spf4, _, _, _, mf4⟩ := storeU64_bind_step (by rw [hFreshAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hRest
  obtain ⟨sf5, hRest, spf5, _, _, _, mf5⟩ := storeU64_bind_step (by rw [hFreshAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hRest
  obtain ⟨sf6, hRest, spf6, _, _, _, mf6⟩ := storeU64_bind_step (by rw [hFreshAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hRest
  have hSf6Sp : sf6.stackSp = freshCtx := (spf6.trans (spf5.trans (spf4.trans (spf3.trans spf2)))).trans (by rw [hsf1])
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨argsBuf, sf7, hAf7, hRest⟩
  rw [stackAlloc_ok_iff] at hAf7; rcases hAf7 with ⟨hArgsEq, hsf7⟩
  have hArgsVal : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, hSf6Sp, hFreshVal]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsVal]; decide
  have hArgsAdd : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = (0x300000000 - 912) + c.toNat := fun c hc => by
    rw [u64_add_toNat_noWrap (by omega), hArgsNat]
  obtain ⟨sf8, hRest, spf8, _, _, _, mf8⟩ := storeU64_bind_step (by rw [hArgsAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hRest
  obtain ⟨sf9, hRest, spf9, _, _, rc0, mf9⟩ := storeU64_bind_step (by rw [hCtxAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega) hRest
  obtain ⟨sf10, hRest, spf10, _, _, rc8, mf10⟩ := storeU64_bind_step (by rw [hCtxAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega) hRest
  obtain ⟨sf11, hRest, spf11, _, _, rc16, mf11⟩ := storeU64_bind_step (by rw [hCtxAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega) hRest
  obtain ⟨sf12, hRest, spf12, _, _, rc24, mf12⟩ := storeU64_bind_step (by rw [hCtxAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) hRest
  obtain ⟨sf13, hRest, spf13, _, _, rc32, mf13⟩ := storeU64_bind_step (by rw [hCtxAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) hRest
  have hSf13Sp : sf13.stackSp = argsBuf :=
    (spf13.trans (spf12.trans (spf11.trans (spf10.trans (spf9.trans spf8))))).trans (by rw [hsf7])
  have hSf13Out : ∀ x : UInt64, (0x300000000 - 520 ≤ x.toNat) → sf13.mem x = sCpi.mem x := fun x hx => by
    have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have hSf7Mem : sf7.mem = sf6.mem := by rw [hsf7]
    have hSf1Mem : sf1.mem = sCpi.mem := by rw [hsf1]
    rw [mf13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
        mf12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
        mf11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega),
        mf10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega),
        mf9 x (by unfold inSpanNat; rw [hCtxAdd 0 (by decide)]; omega),
        mf8 x (by unfold inSpanNat; rw [hArgsAdd 32 (by decide)]; omega),
        hSf7Mem,
        mf6 x (by unfold inSpanNat; rw [hFreshAdd 32 (by decide)]; omega),
        mf5 x (by unfold inSpanNat; rw [hFreshAdd 24 (by decide)]; omega),
        mf4 x (by unfold inSpanNat; rw [hFreshAdd 16 (by decide)]; omega),
        mf3 x (by unfold inSpanNat; rw [hFreshAdd 8 (by decide)]; omega),
        mf2 x (by unfold inSpanNat; rw [hFreshAdd 0 (by decide)]; omega), hSf1Mem]
  have hSf13Ctx0 : sf13.readU64 (ctxBuf + 0) = afterAccsPtr ACC_MEM_LO specs + 8 :=
    (hCtxRd12 0 (by decide) _ _ fun x hx1 hx2 => by
      have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
      have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl
      rw [hCtxAdd 0 (by decide)] at hx1 hx2
      rw [mf13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          mf12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
          mf11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega),
          mf10 x (by unfold inSpanNat; rw [hCtxAdd 8 (by decide)]; omega)]).trans rc0
  have hSf13Ctx8 : sf13.readU64 (ctxBuf + 8) = mktArr :=
    (hCtxRd12 8 (by decide) _ _ fun x hx1 hx2 => by
      have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
      have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      rw [hCtxAdd 8 (by decide)] at hx1 hx2
      rw [mf13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          mf12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega),
          mf11 x (by unfold inSpanNat; rw [hCtxAdd 16 (by decide)]; omega)]).trans rc8
  have hSf13Ctx16 : sf13.readU64 (ctxBuf + 16) = AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) :=
    (hCtxRd12 16 (by decide) _ _ fun x hx1 hx2 => by
      have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
      have h32n : (32 : UInt64).toNat = 32 := rfl
      rw [hCtxAdd 16 (by decide)] at hx1 hx2
      rw [mf13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega),
          mf12 x (by unfold inSpanNat; rw [hCtxAdd 24 (by decide)]; omega)]).trans rc16
  have hSf13Ctx24 : sf13.readU64 (ctxBuf + 24) = k :=
    (hCtxRd12 24 (by decide) _ _ fun x hx1 hx2 => by
      have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      rw [hCtxAdd 24 (by decide)] at hx1 hx2
      rw [mf13 x (by unfold inSpanNat; rw [hCtxAdd 32 (by decide)]; omega)]).trans rc24
  have hSf13Ctx32 : sf13.readU64 (ctxBuf + 32) = argsBuf := rc32
  -- Extract per-market facts from `hPrepMkts`
  have hMktNd : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by omega)).isDup = false :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).1
  have hMktWrt : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by omega)).isWritable ≠ 0 :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.1
  have hMktOwn : ∀ j (hj : j < k.toNat), accOwner s (accPtr ACC_MEM_LO specs (6 + j)) = progId :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2.1.trans hProgIdEq
  have hMktLen : ∀ j (hj : j < k.toNat), s.readU64 (accPtr ACC_MEM_LO specs (6 + j) + ABI.accDataLenOffset) = MktOff.size :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2.2.1
  have hMktMag : ∀ j (hj : j < k.toNat), s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + 0) = MAGIC_MARKET :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.1
  have hMktDex : ∀ j (hj : j < k.toNat), readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + MktOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) :=
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.1
  -- Disjointness & `SpanValid` for `settleMatcherOffersLoop_spec`
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := validSlot_spanValid hv (by omega) hNd0 hLen0
  have hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := validSlot_spanValid hv (by omega) hNd1 hLen1
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) := validSlot_spanValid hv (by omega) hNd3 hLen3
  have hMktV : ∀ j, j < k.toNat → MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) :=
    fun j hj => validSlot_spanValid hv (by omega) (hMktNd j hj) (hMktLen j hj)
  have hLen0Eq : (specs[0]'(by omega)).dataLen = DexOff.size := hDL0.symm.trans hLen0
  have hLen1Eq : (specs[1]'(by omega)).dataLen = PflOff.size := hDL1.symm.trans hLen1
  have hLen3Eq : (specs[3]'(by omega)).dataLen = PflOff.size := hDL3.symm.trans hLen3
  have hLenMktEq : ∀ j (hj : j < k.toNat), (specs[6 + j]'(by omega)).dataLen = MktOff.size :=
    fun j hj => (validSlot_nonDup_bounds hv (by omega) (hMktNd j hj)).2.1.symm.trans (hMktLen j hj)
  have hMcLenOf : (UInt64.ofNat (16 + k.toNat * 16)).toNat ≤ (specs[5]'(by omega)).dataLen.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ← hDL5]; exact hMcLenNat
  have hSf13MktArr : ∀ j, 0 ≤ j → j < k.toNat →
      sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = accPtr ACC_MEM_LO specs (6 + j) := fun j _ hj => by
    have hRd : sf13.readU64 (mktArr + UInt64.ofNat (j * 8)) = sPrep.readU64 (mktArr + UInt64.ofNat (j * 8)) :=
      readU64_eq_of_mem_eq fun b hb => by
        have hp : (mktArr + UInt64.ofNat (j * 8)).toNat = (0x300000000 - 104) + j * 8 := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), hMktArrNat]
        have hpb : (mktArr + UInt64.ofNat (j * 8) + UInt64.ofNat b).toNat = (0x300000000 - 104) + j * 8 + b := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), hp]
        exact (hSf13Out _ (by omega)).trans (hCpiStk _ (by omega) (by omega))
    rw [hRd]; exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.1
  have hSf13IxEq : ∀ x : UInt64,
      (afterAccsPtr ACC_MEM_LO specs + 8).toNat ≤ x.toNat → x.toNat < (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 →
      sf13.mem x = s.mem x := fun x hx1 hx2 => by
    have hSlot5Lt : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240 ≤
        (afterAccsPtr ACC_MEM_LO specs + 8).toNat := by
      have hV5 := hv.slotsValid 5 (by omega); unfold ValidAccSlot at hV5; simp only [hNd5, Bool.false_eq_true, ↓reduceIte] at hV5
      have hB5 := accStride_bounds (specs[5]'(by omega)).dataLen hV5.2.2.2.2.2.2.2.2
      have hS5 : (specs[5]'(by omega)).stride = ((specs[5]'(by omega)).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride; simp [hNd5]
      have hp5 := hv.accPtr_toNat (show 5 ≤ specs.length by omega)
      have hTot := accOffsetNat_add_stride_le_total (show 5 < specs.length by omega)
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hB5' : 88 + (specs[5]'(by omega)).dataLen.toNat + 10240 ≤ (specs[5]'(by omega)).stride.toNat := by
        rw [hS5]; have := hB5.1; omega
      unfold totalAccsBytes at hTot
      rw [hDL5]; omega
    exact (hSf13Out x (by omega)).trans (hCpiAcc x (by omega) (by omega))
  have hSf13Modes : ∀ j, 0 ≤ j → j < k.toNat →
      let m := sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18))
      m = 0 ∨ m = 1 ∨ m = 4 := fun j _ hj => by
    have hEq : sf13.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) =
        s.readU8 ((afterAccsPtr ACC_MEM_LO specs + 8) + UInt64.ofNat (2 + j * 18)) :=
      hSf13IxEq _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega) (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
    rw [hEq]; exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.2.1
  have hDP5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
  -- Run `settleMatcherOffersLoop_spec` at `i = 0`!
  have hLoop := settleMatcherOffersLoop_spec
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (afterAccsPtr ACC_MEM_LO specs + 8) mktArr
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) argsBuf ctxBuf k
    (fun j => accPtr ACC_MEM_LO specs (6 + j)) hkLe
    hdV hfTV hfLV
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd0 hNd1 (by rw [hLen0Eq]; exact Nat.le_refl _) (by rw [hLen1Eq]; exact Nat.le_refl _))
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd0 hNd3 (by rw [hLen0Eq]; exact Nat.le_refl _) (by rw [hLen3Eq]; exact Nat.le_refl _))
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd1 hNd3 (by rw [hLen1Eq]; exact Nat.le_refl _) (by rw [hLen3Eq]; exact Nat.le_refl _))
    hMktV
    (fun j hj => validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd0 (hMktNd j hj) (by rw [hLen0Eq]; exact Nat.le_refl _) (by rw [hLenMktEq j hj]; exact Nat.le_refl _))
    (fun j hj => validSlot_data_disjoint hv (by omega) (by omega) (by omega) (hMktNd j hj) hNd1 (by rw [hLenMktEq j hj]; exact Nat.le_refl _) (by rw [hLen1Eq]; exact Nat.le_refl _))
    (fun j hj => validSlot_data_disjoint hv (by omega) (by omega) (by omega) (hMktNd j hj) hNd3 (by rw [hLenMktEq j hj]; exact Nat.le_refl _) (by rw [hLen3Eq]; exact Nat.le_refl _))
    (fun j1 j2 hj1 hj2 hne => validSlot_data_disjoint hv (by omega) (by omega) (by omega) (hMktNd j1 hj1) (hMktNd j2 hj2) (by rw [hLenMktEq j1 hj1]; exact Nat.le_refl _) (by rw [hLenMktEq j2 hj2]; exact Nat.le_refl _))
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    hIxOk
    (validSlot_ix_disjoint hv (by omega) hNd0 (by rw [hLen0Eq]; exact Nat.le_refl _))
    (validSlot_ix_disjoint hv (by omega) hNd1 (by rw [hLen1Eq]; exact Nat.le_refl _))
    (validSlot_ix_disjoint hv (by omega) hNd3 (by rw [hLen3Eq]; exact Nat.le_refl _))
    (fun j hj => validSlot_ix_disjoint hv (by omega) (hMktNd j hj) (by rw [hLenMktEq j hj]; exact Nat.le_refl _))
    ⟨by rw [hDP5]; omega, by rw [hDP5]; rw [hDL5] at hMcLenNat; omega⟩
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd0 hMcLenOf (by rw [hLen0Eq]; exact Nat.le_refl _))
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd1 hMcLenOf (by rw [hLen1Eq]; exact Nat.le_refl _))
    (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd3 hMcLenOf (by rw [hLen3Eq]; exact Nat.le_refl _))
    (fun j hj => validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 (hMktNd j hj) hMcLenOf (by rw [hLenMktEq j hj]; exact Nat.le_refl _))
    0 (Nat.zero_le _) sf13 sPost
    (by unfold StackRoom; rw [hSf13Sp]; omega)
    (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega) (by rw [hSf13Sp]; omega)
    hSf13Ctx0 hSf13Ctx8 hSf13Ctx16 hSf13Ctx24 hSf13Ctx32 hSf13MktArr hSf13Modes hRest
  rcases hLoop with ⟨hLoopMem, _, hLoopCons, hLoopMkts⟩
  -- Helper: `sf13` agrees with `s` on `dData` (slot 0) and every `mkt_j` (slot `6 + j`)!
  have hSf13DexEq : ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size x → sf13.mem x = s.mem x := fun x hx =>
    (hSf13Out x (by have := hdV.1; unfold inSpan at hx; omega)).trans
      (hCpiAcc x (by have := hdV.1; unfold inSpan at hx; have : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega); omega)
        (validSlot_disjoint_from_slot5_cpi hv (by omega) (by omega) (by omega) hNd0 hNd5 (by rw [hLen0Eq]; exact Nat.le_refl _) hx))
  have hSf13MktEq : ∀ j (hj : j < k.toNat), ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) MktOff.size x → sf13.mem x = s.mem x := fun j hj x hx => by
    have hMV := hMktV j hj
    obtain ⟨hLoM, _, hNWM⟩ := validSlot_nonDup_bounds hv (by omega) (hMktNd j hj)
    have hDPM : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))).toNat = (accPtr ACC_MEM_LO specs (6 + j)).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs (6 + j)) (by omega)
    exact (hSf13Out x (by unfold inSpan at hx; omega)).trans
      (hCpiAcc x (by unfold inSpan at hx; omega)
        (validSlot_disjoint_from_slot5_cpi hv (by omega) (by omega) (by omega) (hMktNd j hj) hNd5 (by rw [hLenMktEq j hj]; exact Nat.le_refl _) hx))
  have hDexRd64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) := fun o ho =>
    readU64_eq_of_mem_eq fun b hb => hSf13DexEq _ (hdV.inSpan_sub (off := o) (w := 8) ho (by
      have hnw := (hdV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hMktRd64 : ∀ j (hj : j < k.toNat) (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := fun j hj o ho =>
    readU64_eq_of_mem_eq fun b hb => hSf13MktEq j hj _ ((hMktV j hj).inSpan_sub (off := o) (w := 8) ho (by
      have hnw := ((hMktV j hj).off_noWrap (off := o) (w := 8) ho (by decide)).2.1
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hMktRd8 : ∀ j (hj : j < k.toNat) (o : UInt64), o.toNat + 1 ≤ MktOff.size.toNat →
      sf13.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := fun j hj o ho =>
    hSf13MktEq j hj _ ((hMktV j hj).inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
  -- `sPost.readU32 (mcData + 0) = MAGIC_MRET` (since `mcData + 0..+4` is untouched by `settleMatcherOffersLoop`!)
  have hPostMcMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) = MAGIC_MRET := by
    have hEq : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) =
        sCpi.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0) := by
      apply readU32_eq_of_mem_eq; intro b hb
      have hB : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0 + UInt64.ofNat b).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 + b := by
        rw [u64_add_0, u64_add_ofNat_toNat_noWrap (by rw [hDP5]; omega), hDP5]
      have hInMc : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) (UInt64.ofNat (16 + k.toNat * 16))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0 + UInt64.ofNat b) := by
        unfold inSpan; rw [hB, hDP5, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      have hNotLp : ¬ MemStackOr (SettleLoopFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
          (fun j => accPtr ACC_MEM_LO specs (6 + j)) 0 k.toNat)
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 0 + UInt64.ofNat b) := by
        rintro (hSt | (hD | hT | hL | ⟨j, _, hj, hM⟩))
        · rw [hB] at hSt; omega
        · exact spansDisjoint_elim (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd0 hMcLenOf (by rw [hLen0Eq]; exact Nat.le_refl _)) hInMc (dexTradeMutable_subset hdV hD)
        · exact spansDisjoint_elim (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd1 hMcLenOf (by rw [hLen1Eq]; exact Nat.le_refl _)) hInMc (hT.subset_pfl hfTV)
        · exact spansDisjoint_elim (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 hNd3 hMcLenOf (by rw [hLen3Eq]; exact Nat.le_refl _)) hInMc (hL.subset_pfl hfLV)
        · exact spansDisjoint_elim (validSlot_data_disjoint hv (by omega) (by omega) (by omega) hNd5 (hMktNd j hj) hMcLenOf (by rw [hLenMktEq j hj]; exact Nat.le_refl _)) hInMc (mktTradeMutable_subset (hMktV j hj) hM)
      exact (hLoopMem _ hNotLp).trans (hSf13Out _ (by rw [hB]; omega))
    rw [hEq]; exact hMcMagCpi
  -- Mode of leg 0
  have hMode0 : ∃ mode0 : UInt8, mode0 = 0 ∨ mode0 = 1 ∨ mode0 = 4 :=
    ⟨s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat (2 + 0 * 18)),
     (hPrepMkts 0 (Nat.zero_le _) (by omega)).2.2.2.2.2.2.2.1⟩
  refine ⟨k.toNat, {
    hkPos := hkPos, hkLe := hkLe, hLen := hLen6k,
    hNd0 := hNd0, hNd1 := hNd1, hNd2 := hNd2, hNd3 := hNd3, hNd4 := hNd4, hNd5 := hNd5,
    hWrt0 := hWrt0, hWrt1 := hWrt1, hSig2 := hSig2, hWrt3 := hWrt3, hWrt5 := hWrt5,
    hOwn0 := hOwn0, hLen0 := hLen0, hMag0 := hMag0,
    hOwn1 := hOwn1, hLen1 := hLen1, hMag1 := hMag1, hDex1 := hDex1, hOwner1 := hOwner1,
    hOwn3 := hOwn3, hLen3 := hLen3, hMag3 := hMag3, hDex3 := hDex3, hMcNz3 := hMcNz3, hMcEq3 := hMcEq3,
    hOwn5 := hOwn5, hMpNeProg := hMpNeProg, hMpNeSpl := hMpNeSpl, hPostMcMag := hPostMcMag,
    hMktNd := hMktNd, hMktWrt := hMktWrt, hMktOwn := hMktOwn, hMktLen := hMktLen, hMktMag := hMktMag, hMktDex := hMktDex,
    hMode0 := hMode0,
    hFootprint := fun x hxLo hNotD hNotT hNotL hNot5 hNotM => by
      have hNotLp : ¬ MemStackOr (SettleLoopFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
          (fun j => accPtr ACC_MEM_LO specs (6 + j)) 0 k.toNat) x := by
        rintro (hSt | (hD | hT | hL | ⟨j, _, hj, hM⟩))
        · omega
        · exact hNotD hD
        · exact hNotT hT
        · exact hNotL hL
        · exact hNotM ⟨j, hj, hM⟩
      exact (hLoopMem x hNotLp).trans ((hSf13Out x (by omega)).trans (hCpiAcc x hxLo hNot5)),
    hCons4 := by
      have hC := hLoopCons
      rw [hDexRd64 DexOff.totalCapital (by decide), hDexRd64 DexOff.totalInsurance (by decide),
          hDexRd64 DexOff.totalResidual (by decide), hDexRd64 DexOff.totalRewards (by decide)] at hC
      exact hC,
    hMktPost := fun j hj => by
      have ⟨hIns, hInv, hBnd, hDef⟩ := hLoopMkts j (Nat.zero_le _) hj
      refine ⟨by rw [hMktRd64 j hj MktOff.insurance (by decide)] at hIns; exact hIns,
        fun hnb hfl hadl => by
          obtain ⟨h1, h2, h3, g, l, hc, hId⟩ := hInv
            (by unfold SvmMktNoBankruptcyNoAdl at hnb ⊢
                rw [hMktRd8 j hj MktOff.deficitMode (by decide), hMktRd64 j hj MktOff.oiLong (by decide),
                    hMktRd64 j hj MktOff.rawBasisLong (by decide), hMktRd64 j hj MktOff.oiShort (by decide),
                    hMktRd64 j hj MktOff.rawBasisShort (by decide), hMktRd64 j hj MktOff.adlLong (by decide),
                    hMktRd64 j hj MktOff.adlShort (by decide)]; exact hnb)
            (by unfold SvmMktFlatSideAdl at hfl ⊢
                rw [hMktRd64 j hj MktOff.rawBasisLong (by decide), hMktRd64 j hj MktOff.oiLong (by decide),
                    hMktRd64 j hj MktOff.adlLong (by decide), hMktRd64 j hj MktOff.rawBasisShort (by decide),
                    hMktRd64 j hj MktOff.oiShort (by decide), hMktRd64 j hj MktOff.adlShort (by decide)]; exact hfl)
            (by unfold SvmMktAdlProRataInv at hadl ⊢
                rw [hMktRd64 j hj MktOff.oiLong (by decide), hMktRd64 j hj MktOff.rawBasisLong (by decide),
                    hMktRd64 j hj MktOff.adlLong (by decide), hMktRd64 j hj MktOff.oiShort (by decide),
                    hMktRd64 j hj MktOff.rawBasisShort (by decide), hMktRd64 j hj MktOff.adlShort (by decide)]; exact hadl)
          rw [hMktRd64 j hj MktOff.totalPosPnl (by decide), hMktRd64 j hj MktOff.realizedPool (by decide)] at hId
          exact ⟨h1, h2, h3, g, l, hc, hId⟩,
        hBnd, fun h0 => hDef (by rw [hMktRd8 j hj MktOff.deficitMode (by decide)]; exact h0)⟩
  }⟩

/-- Helper: `dex` byte `i < 96` is never inside `DexTradeMutableFootprint`. -/
private theorem dex_lt96_not_mutable {dData : Ptr} (hd : DexPtrValid dData) {i : Nat} (hi : i < 96) :
    ¬ DexTradeMutableFootprint dData (dData + UInt64.ofNat i) := by
  have hSz : DexOff.size.toNat = 128 := rfl
  have hDi : (dData + UInt64.ofNat i).toNat = dData.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by have := hd.2; omega)
  rintro (h | h | h) <;> (unfold inSpan at h; rw [hDi] at h)
  · rw [u64_add_toNat_noWrap (by have := hd.2; have : DexOff.totalCapital.toNat = 96 := rfl; omega)] at h
    have : DexOff.totalCapital.toNat = 96 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hd.2; have : DexOff.totalResidual.toNat = 112 := rfl; omega)] at h
    have : DexOff.totalResidual.toNat = 112 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hd.2; have : DexOff.totalRewards.toNat = 120 := rfl; omega)] at h
    have : DexOff.totalRewards.toNat = 120 := rfl; omega

/-- Helper: `pfl` bytes in `magic [0,4)`, `dex [24,56)`, `owner [56,88)`, or `matcherCtx [112,144)`
    are never inside `PflMutableFootprint`. -/
private theorem pfl_frozen_not_mutable {fData : Ptr} (hf : PflPtrValid fData) {i : Nat}
    (hi : i < 4 ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144)) :
    ¬ PflMutableFootprint fData (fData + UInt64.ofNat i) := by
  have hSz : PflOff.size.toNat = 976 := rfl
  have hFi : (fData + UInt64.ofNat i).toNat = fData.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by have := hf.2; omega)
  rintro (h | h | h | h | h | h) <;>
    (unfold inSpan at h; rw [hFi] at h)
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.legCount.toNat = 4 := rfl; omega)] at h
    have : PflOff.legCount.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)] at h
    have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.capital.toNat = 88 := rfl; omega)] at h
    have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.totalMm.toNat = 96 := rfl; omega)] at h
    have : PflOff.totalMm.toNat = 96 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.totalIm.toNat = 104 := rfl; omega)] at h
    have : PflOff.totalIm.toNat = 104 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; omega)] at h
    have : PflOff.headerSize.toNat = 144 := rfl; omega

/-- Helper: `mkt` bytes in `MktBirthFrozenOff` or `totalInsShares [200, 208)` are never inside `MktTradeMutableFootprint`. -/
private theorem mkt_frozen_not_mutable {mData : Ptr} (hm : MktPtrValid mData) {i : Nat}
    (hi : MktBirthFrozenOff i ∨ (200 ≤ i ∧ i < 208)) :
    ¬ MktTradeMutableFootprint mData (mData + UInt64.ofNat i) := by
  have hSz : MktOff.size.toNat = 360 := rfl
  have hiLt : i < 360 := by unfold MktBirthFrozenOff at hi; omega
  have hMi : (mData + UInt64.ofNat i).toNat = mData.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by have := hm.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  unfold MktBirthFrozenOff at hi
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
    (unfold inSpan at h; rw [hMi] at h)
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.realizedPool.toNat = 176 := rfl; omega)] at h
    have : MktOff.realizedPool.toNat = 176 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.totalPosPnl.toNat = 192 := rfl; omega)] at h
    have : MktOff.totalPosPnl.toNat = 192 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.oiLong.toNat = 208 := rfl; omega)] at h
    have : MktOff.oiLong.toNat = 208 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.oiShort.toNat = 216 := rfl; omega)] at h
    have : MktOff.oiShort.toNat = 216 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.rawBasisLong.toNat = 224 := rfl; omega)] at h
    have : MktOff.rawBasisLong.toNat = 224 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.rawBasisShort.toNat = 232 := rfl; omega)] at h
    have : MktOff.rawBasisShort.toNat = 232 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.adlLong.toNat = 240 := rfl; omega)] at h
    have : MktOff.adlLong.toNat = 240 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.adlShort.toNat = 248 := rfl; omega)] at h
    have : MktOff.adlShort.toNat = 248 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.activeLegs.toNat = 288 := rfl; omega)] at h
    have : MktOff.activeLegs.toNat = 288 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.rewardAccrued.toNat = 304 := rfl; omega)] at h
    have : MktOff.rewardAccrued.toNat = 304 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.deficitMode.toNat = 5 := rfl; omega)] at h
    have : MktOff.deficitMode.toNat = 5 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.lastRampSlot.toNat = 120 := rfl; omega)] at h
    have : MktOff.lastRampSlot.toNat = 120 := rfl; omega
  · rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.premiumEwma.toNat = 352 := rfl; omega)] at h
    have : MktOff.premiumEwma.toNat = 352 := rfl; omega

/-- Chain-level post-state facts for Op 23 (`TradeWithMatcher`) under ANY `CpiPolicyAgave`. -/
private structure Op23ChainPost (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (sPost : SvmState)
    (kCnt : Nat) (k0 k1 k2 k3 k5 : Pubkey) (mkts : Fin kCnt → Pubkey)
    (mode0 : UInt8) (bounds0 : MatcherFillBounds) : Prop where
  hkPos         : 1 ≤ kCnt
  hMode0        : mode0 = 0 ∨ mode0 = 1 ∨ mode0 = 4
  hBnd0         : bounds0.valid
  hSig2         : k2 ∈ signers
  hLive0        : ∃ a, c.accts k0 = some a ∧ isLiveDexAcct df.percProgId a
  hLive1        : ∃ a, c.accts k1 = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = k0 ∧ acctPflOwner a = k2
  hLive3        : ∃ a, c.accts k3 = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = k0 ∧ acctPflMatcherCtx a ≠ Pubkey.zero
  hOwn5Pre      : (c.acctOrEmpty k5).owner ≠ df.percProgId ∧ (c.acctOrEmpty k5).owner ≠ splTokenProgId
  hPost5NotPerc : ∀ a', (commitTx c metas signers sPost).accts k5 = some a' →
    ¬ isLiveDexAcct df.percProgId a' ∧ ¬ isLiveMktAcct df.percProgId a' ∧
    ¬ isLivePflAcct df.percProgId a' ∧ ¬ isLiveInsAcct df.percProgId a' ∧ ¬ isClosedAcct df.percProgId a'
  hLiveMkts     : ∀ j : Fin kCnt, ∃ a, c.accts (mkts j) = some a ∧ isLiveMktAcct df.percProgId a ∧ acctMktDex a = k0
  hUntouched    : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
    ¬ (c.accts k = none ∧ metaIsWritable metas k = true) →
    (commitTx c metas signers sPost).accts k = c.accts k
  hNoneZero     : ∀ k a', k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
    c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0
  hPost0        : ∀ d1, c.accts k0 = some d1 →
    ∃ d2, (commitTx c metas signers sPost).accts k0 = some d2 ∧
      isLiveDexAcct df.percProgId d2 ∧
      (∀ i : Nat, i < 96 → byteArrayRead d2.data i = byteArrayRead d1.data i) ∧
      ((acctDexTotalCapital d2).toNat + (acctDexTotalInsurance d2).toNat +
         (acctDexTotalResidual d2).toNat + (acctDexTotalRewards d2).toNat =
       (acctDexTotalCapital d1).toNat + (acctDexTotalInsurance d1).toNat +
         (acctDexTotalResidual d1).toNat + (acctDexTotalRewards d1).toNat)
  hPost1        : ∀ a1, c.accts k1 = some a1 →
    ∃ a2, (commitTx c metas signers sPost).accts k1 = some a2 ∧
      isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = acctPflDex a1 ∧ acctPflOwner a2 = acctPflOwner a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1
  hPost3        : ∀ a1, c.accts k3 = some a1 →
    ∃ a2, (commitTx c metas signers sPost).accts k3 = some a2 ∧
      isLivePflAcct df.percProgId a2 ∧
      acctPflDex a2 = acctPflDex a1 ∧ acctPflOwner a2 = acctPflOwner a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1
  hPostMkt      : ∀ (j : Fin kCnt) m1, c.accts (mkts j) = some m1 →
    ∃ m2, (commitTx c metas signers sPost).accts (mkts j) = some m2 ∧
      isLiveMktAcct df.percProgId m2 ∧
      (∀ i : Nat, (MktBirthFrozenOff i ∨ (200 ≤ i ∧ i < 208)) → byteArrayRead m2.data i = byteArrayRead m1.data i) ∧
      acctMktInsurance m2 = acctMktInsurance m1 ∧
      (ChainMktNoBankruptcyNoAdl df.percProgId m1 → ChainMktAdlProRataInv df.percProgId m1 →
        ChainMktNoBankruptcyNoAdl df.percProgId m2 ∧ ChainMktAdlProRataInv df.percProgId m2 ∧
        (∃ g l hc : Nat,
          hc + (acctMktTotalPosPnl m2).toNat + (acctMktRealizedPool m1).toNat + l =
            (acctMktTotalPosPnl m1).toNat + (acctMktRealizedPool m2).toNat + g))
  hMktDef0      : ∀ (j : Fin kCnt) m1 m2, c.accts (mkts j) = some m1 →
    (commitTx c metas signers sPost).accts (mkts j) = some m2 →
    acctMktDeficitMode m1 = 0 → acctMktDeficitMode m2 = 0

/-- Standalone helper: read a single byte from `serializeTxWithCpi` slot `idx`. -/
private theorem op23_slotRdByte
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (idx : Nat) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (a : ChainAcct) (ha : c.accts (metas[idx]'hi).key = some a) (o : Nat) (ho : o < a.data.size) :
    (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o) =
      byteArrayRead a.data o := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  rw [hOr] at hI; rw [serializeTxWithCpi_mem]; exact hI.2.2.2.2.2.2.2.2.2 o ho

/-- Standalone helper: read a `UInt64` from `serializeTxWithCpi` slot `idx`. -/
private theorem op23_slotRd64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (idx : Nat) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (a : ChainAcct) (ha : c.accts (metas[idx]'hi).key = some a) (o : Nat) (ho : o + 8 ≤ a.data.size) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o) =
      byteArrayReadU64 a.data o := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  rw [hOr] at hI
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
  have hAdd : ∀ b : Nat, b < 8 →
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + UInt64.ofNat b =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (o + b) := fun b hb => by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega), hDP]; have := hI.2.1; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega)]; omega
  have hB : ∀ b : Nat, b < 8 →
      (serializeTxWithCpi c metas signers ix progId hCpi).mem
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + UInt64.ofNat b) =
        byteArrayRead a.data (o + b) := fun b hb => by
    rw [hAdd b hb]; exact op23_slotRdByte c metas signers ix progId hCpi hB idx hi hnd a ha (o + b) (by omega)
  have h0 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o) = byteArrayRead a.data o := by
    simpa [u64_add_0] using hB 0 (by omega)
  have h1 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 1) = byteArrayRead a.data (o + 1) := hB 1 (by omega)
  have h2 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 2) = byteArrayRead a.data (o + 2) := hB 2 (by omega)
  have h3 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 3) = byteArrayRead a.data (o + 3) := hB 3 (by omega)
  have h4 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 4) = byteArrayRead a.data (o + 4) := hB 4 (by omega)
  have h5 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 4 + 1) = byteArrayRead a.data (o + 5) := by
    rw [u64_add_assoc]; exact hB 5 (by omega)
  have h6 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 4 + 2) = byteArrayRead a.data (o + 6) := by
    rw [u64_add_assoc]; exact hB 6 (by omega)
  have h7 : (serializeTxWithCpi c metas signers ix progId hCpi).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + 4 + 3) = byteArrayRead a.data (o + 7) := by
    rw [u64_add_assoc]; exact hB 7 (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Standalone helper: read a `Pubkey` from `serializeTxWithCpi` slot `idx`. -/
private theorem op23_slotRdPk
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix)
    (idx : Nat) (hi : idx < metas.length)
    (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (a : ChainAcct) (ha : c.accts (metas[idx]'hi).key = some a) (o : Nat) (ho : o + 32 ≤ a.data.size) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o) =
      byteArrayReadPubkey a.data o := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
  rw [hOr] at hI
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
  have hAdd : ∀ d : Nat, d ≤ 24 →
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat o + UInt64.ofNat d =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) + UInt64.ofNat (o + d) := fun d hd => by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega), hDP]; have := hI.2.1; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega),
        u64_add_ofNat_toNat_noWrap (by rw [hDP]; have := hI.2.1; omega)]; omega
  unfold readPubkey byteArrayReadPubkey
  rw [op23_slotRd64 c metas signers ix progId hCpi hB idx hi hnd a ha o (by omega),
      show (8 : UInt64) = UInt64.ofNat 8 from rfl, hAdd 8 (by omega), op23_slotRd64 c metas signers ix progId hCpi hB idx hi hnd a ha (o + 8) (by omega),
      show (16 : UInt64) = UInt64.ofNat 16 from rfl, hAdd 16 (by omega), op23_slotRd64 c metas signers ix progId hCpi hB idx hi hnd a ha (o + 16) (by omega),
      show (24 : UInt64) = UInt64.ofNat 24 from rfl, hAdd 24 (by omega), op23_slotRd64 c metas signers ix progId hCpi hB idx hi hnd a ha (o + 24) (by omega)]

/-- Standalone helper: read a `UInt64` from a post-state `ChainAcct` whose bytes agree with `sPost.mem`. -/
private theorem op23_postRd64
    (sPost : SvmState) (a2 : ChainAcct) (base : Ptr) (sz : Nat)
    (hNW : base.toNat + sz < 2 ^ 64)
    (hByte : ∀ i : Nat, i < sz → byteArrayRead a2.data i = sPost.mem (base + UInt64.ofNat i))
    (o : UInt64) (ho : o.toNat + 8 ≤ sz) :
    byteArrayReadU64 a2.data o.toNat = sPost.readU64 (base + o) := by
  have hB : ∀ k : Nat, k < 8 →
      byteArrayRead a2.data (o.toNat + k) = sPost.mem (base + o + UInt64.ofNat k) := fun k hk => by
    rw [hByte (o.toNat + k) (by omega)]
    congr 1; apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega),
        u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega)]; omega),
        u64_add_toNat_noWrap (by omega)]; omega
  have h0 : byteArrayRead a2.data o.toNat = sPost.mem (base + o) := by
    have := hB 0 (by omega); rw [Nat.add_zero, show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at this; exact this
  have h1 : byteArrayRead a2.data (o.toNat + 1) = sPost.mem (base + o + 1) := hB 1 (by omega)
  have h2 : byteArrayRead a2.data (o.toNat + 2) = sPost.mem (base + o + 2) := hB 2 (by omega)
  have h3 : byteArrayRead a2.data (o.toNat + 3) = sPost.mem (base + o + 3) := hB 3 (by omega)
  have h4 : byteArrayRead a2.data (o.toNat + 4) = sPost.mem (base + o + 4) := hB 4 (by omega)
  have h5 : byteArrayRead a2.data (o.toNat + 4 + 1) = sPost.mem (base + o + 4 + 1) := by
    rw [Nat.add_assoc, u64_add_assoc]; exact hB 5 (by omega)
  have h6 : byteArrayRead a2.data (o.toNat + 4 + 2) = sPost.mem (base + o + 4 + 2) := by
    rw [Nat.add_assoc, u64_add_assoc]; exact hB 6 (by omega)
  have h7 : byteArrayRead a2.data (o.toNat + 4 + 3) = sPost.mem (base + o + 4 + 3) := by
    rw [Nat.add_assoc, u64_add_assoc]; exact hB 7 (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Lift `op23_exec_spec` through `serializeTxWithCpi` + `commitTx` to `Op23ChainPost`. -/
private theorem op23_post_facts
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ (kCnt : Nat) (k0 k1 k2 k3 k5 : Pubkey) (mkts : Fin kCnt → Pubkey) (mode0 : UInt8) (bounds0 : MatcherFillBounds),
      Op23ChainPost df c metas signers sPost kCnt k0 k1 k2 k3 k5 mkts mode0 bounds0 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hPid : readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) = df.percProgId := by
    rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB
  have hNdNe : ∀ i j (hi : i < (txAccSpecs c metas signers).length) (hj : j < (txAccSpecs c metas signers).length), i ≠ j →
      ((txAccSpecs c metas signers)[i]'hi).isDup = false → ((txAccSpecs c metas signers)[j]'hj).isDup = false →
      accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) ≠
      accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
    intro i j hi hj hne hni hnj
    have hiM : i < metas.length := by omega
    have hjM : j < metas.length := by omega
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hiM hni
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hjM hnj
    have hKi : accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = (metas[i]'hiM).key := by
      unfold accKey; rw [serializeTxWithCpi_readPubkey]; exact hIi.2.2.2.1
    have hKj : accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = (metas[j]'hjM).key := by
      unfold accKey; rw [serializeTxWithCpi_readPubkey]; exact hIj.2.2.2.1
    rw [hKi, hKj]; exact txAccSpecs_nonDup_key_ne c metas signers hiM hjM hne hni hnj
  obtain ⟨kCnt, hEx⟩ := op23_exec_spec hPol hv rfl hPid rfl hNdNe hOk
  have hLenM : 6 + kCnt ≤ metas.length := hSL ▸ hEx.hLen
  let k0 := (metas[0]'(by omega)).key
  let k1 := (metas[1]'(by omega)).key
  let k2 := (metas[2]'(by omega)).key
  let k3 := (metas[3]'(by omega)).key
  let k4 := (metas[4]'(by omega)).key
  let k5 := (metas[5]'(by omega)).key
  let mkts : Fin kCnt → Pubkey := fun j => (metas[6 + j.val]'(by omega)).key
  obtain ⟨mode0, hMode0⟩ := hEx.hMode0
  obtain ⟨bounds0, hBnd0⟩ := (hEx.hMktPost 0 (by have := hEx.hkPos; omega)).2.2.1
  -- Slot infos & keys
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hEx.hNd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hEx.hNd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 2) (by omega) hEx.hNd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 3) (by omega) hEx.hNd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 4) (by omega) hEx.hNd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hEx.hNd5
  have hIM : ∀ j : Fin kCnt, _ := fun j => serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt)
  have hKeyAt : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [hSL]; exact hi)).isDup = false),
      accKey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hi).key := fun idx hi hnd => by
    unfold accKey; rw [serializeTxWithCpi_readPubkey]; exact (serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd).2.2.2.1
  -- Signer & Writability
  have hSig2 : k2 ∈ signers := hI2.2.2.2.2.2.2.2.1.mp (by have h := hEx.hSig2; rw [serializeTxWithCpi_readU8] at h; exact h)
  have hWrt0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hEx.hNd0
      (by have h := hEx.hWrt0; rw [serializeTxWithCpi_readU8] at h; exact h)
  have hWrt1 : metaIsWritable metas k1 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 1) (by omega) hEx.hNd1
      (by have h := hEx.hWrt1; rw [serializeTxWithCpi_readU8] at h; exact h)
  have hWrt3 : metaIsWritable metas k3 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 3) (by omega) hEx.hNd3
      (by have h := hEx.hWrt3; rw [serializeTxWithCpi_readU8] at h; exact h)
  have hWrt5 : metaIsWritable metas k5 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 5) (by omega) hEx.hNd5
      (by have h := hEx.hWrt5; rw [serializeTxWithCpi_readU8] at h; exact h)
  have hWrtM : ∀ j : Fin kCnt, metaIsWritable metas (mkts j) = true := fun j => by
    have hV := hv.slotsValid (6 + j.val) (by rw [hSL]; omega)
    unfold ValidAccSlot at hV; simp only [hEx.hMktNd j.val j.isLt, Bool.false_eq_true, ↓reduceIte] at hV
    have hW : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) (6 + j.val) + ABI.accIsWritableOffset) ≠ 0 := by
      rw [hV.2.2.1]; exact hEx.hMktWrt j.val j.isLt
    exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 6 + j.val) (by omega)
      (hEx.hMktNd j.val j.isLt) (by rw [serializeTxWithCpi_readU8] at hW; exact hW)
  -- Pre-state live kinds & field reads
  have hLive0' := liveKind_of_slot_check hB (j := 0) (by omega) hEx.hNd0 (by decide) hEx.hOwn0 hEx.hLen0 hEx.hMag0
  have hLive1' := liveKind_of_slot_check hB (j := 1) (by omega) hEx.hNd1 (by decide) hEx.hOwn1 hEx.hLen1 hEx.hMag1
  have hLive3' := liveKind_of_slot_check hB (j := 3) (by omega) hEx.hNd3 (by decide) hEx.hOwn3 hEx.hLen3 hEx.hMag3
  have hLiveM' : ∀ j : Fin kCnt, ∃ a, c.accts (mkts j) = some a ∧ a.owner = df.percProgId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET :=
    fun j => liveKind_of_slot_check hB (j := 6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt) (by decide)
      (hEx.hMktOwn j.val j.isLt) (hEx.hMktLen j.val j.isLt) (hEx.hMktMag j.val j.isLt)
  have hSlotRdByte := op23_slotRdByte c metas signers ix df.percProgId hCpi hB
  have hSlotRd64 := op23_slotRd64 c metas signers ix df.percProgId hCpi hB
  have hSlotRdPk := op23_slotRdPk c metas signers ix df.percProgId hCpi hB
  -- Slot 5 pre-owner ≠ `df.percProgId` and ≠ `splTokenProgId`
  have hOwn5Pre : (c.acctOrEmpty k5).owner ≠ df.percProgId ∧ (c.acctOrEmpty k5).owner ≠ splTokenProgId := by
    have hEq5 : (c.acctOrEmpty k5).owner = k4 := by
      have hO : accOwner (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = (c.acctOrEmpty k5).owner := by
        unfold accOwner; rw [serializeTxWithCpi_readPubkey]; exact hI5.2.2.2.2.1
      rw [← hO, hEx.hOwn5, hKeyAt 4 (by omega) hEx.hNd4]
    rw [hEq5]
    exact ⟨by change (metas[4]'(by omega)).key ≠ _; rw [← hKeyAt 4 (by omega) hEx.hNd4]; exact hEx.hMpNeProg,
           by change (metas[4]'(by omega)).key ≠ _; rw [← hKeyAt 4 (by omega) hEx.hNd4]; exact hEx.hMpNeSpl⟩
  let sPre := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let specs := txAccSpecs c metas signers
  have hSlotBnd : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat ∧
      (accPtr ACC_MEM_LO specs idx).toNat + 88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + 10240 < 2 ^ 64 := fun idx hi hnd => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨hI.1, by have := hI.2.1; exact this⟩
  -- Slot 5 post-state NEVER a live/closed Percolator account!
  have hPost5NotPerc : ∀ a', (commitTx c metas signers sPost).accts k5 = some a' →
      ¬ isLiveDexAcct df.percProgId a' ∧ ¬ isLiveMktAcct df.percProgId a' ∧
      ¬ isLivePflAcct df.percProgId a' ∧ ¬ isLiveInsAcct df.percProgId a' ∧ ¬ isClosedAcct df.percProgId a' := by
    intro a' ha'
    have hCom5 := commitTx_writable_at_slot c metas signers sPost hWrt5 (j := 5) (by omega) rfl hEx.hNd5
    rw [hCom5] at ha'; cases ha'
    have hSz5 : (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable).data.size =
        (sPost.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
      unfold readChainAcctFromSlot; exact readByteArray_size _ _ _
    have hMagIf4 : 4 ≤ (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable).data.size →
        acctMagic (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable) = MAGIC_MRET := fun h4 => by
      have hRd : ∀ i : Nat, i < 4 →
          byteArrayRead (readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
            (sPost.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat) i =
          sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + UInt64.ofNat i) := fun i hi =>
        byteArrayRead_readByteArray _ _ _ i (by rw [← hSz5]; omega)
      have hM : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) = MAGIC_MRET := by
        have h := hEx.hPostMcMag; rw [u64_add_0] at h; exact h
      unfold SvmState.readU32 at hM
      unfold acctMagic byteArrayReadU32 readChainAcctFromSlot; dsimp only
      rw [hRd 0 (by omega), hRd 1 (by omega), hRd 2 (by omega), hRd 3 (by omega),
          show (UInt64.ofNat 0) = 0 from rfl, u64_add_0,
          show (UInt64.ofNat 1) = 1 from rfl, show (UInt64.ofNat 2) = 2 from rfl, show (UInt64.ofNat 3) = 3 from rfl]
      exact hM
    refine ⟨fun h => magic_mret_ne_dex ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
            fun h => magic_mret_ne_mkt ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
            fun h => magic_mret_ne_pfl ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
            fun h => magic_mret_ne_ins ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
            fun h => magic_mret_ne_closed ((hMagIf4 h.2.1).symm.trans h.2.2)⟩
  -- Helper: any non-dup slot `idx` distinct from `{0, 1, 3, 5, 6..6+k-1}` is completely untouched in `sPost`!
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd0 hEx.hLen0
  have hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd1 hEx.hLen1
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd3 hEx.hLen3
  have hMktV : ∀ j : Fin kCnt, MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) :=
    fun j => validSlot_spanValid hv (by rw [hSL]; omega) (hEx.hMktNd j.val j.isLt) (hEx.hMktLen j.val j.isLt)
  have hSz0 : (c.acctOrEmpty k0).data.size = 128 := dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hEx.hNd0 hEx.hLen0
  have hSz1 : (c.acctOrEmpty k1).data.size = 976 := dataSize_eq_of_slot_readU64 hB (j := 1) (by omega) hEx.hNd1 hEx.hLen1
  have hSz3 : (c.acctOrEmpty k3).data.size = 976 := dataSize_eq_of_slot_readU64 hB (j := 3) (by omega) hEx.hNd3 hEx.hLen3
  have hSzM : ∀ j : Fin kCnt, (c.acctOrEmpty (mkts j)).data.size = 360 :=
    fun j => dataSize_eq_of_slot_readU64 hB (j := 6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt) (hEx.hMktLen j.val j.isLt)
  have hSlotDisjFull : ∀ (i j : Nat) (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
      (specs[i]'(by rw [hSL]; exact hi)).isDup = false → (specs[j]'(by rw [hSL]; exact hj)).isDup = false →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
    fun i j hi hj hne hni hnj x hx => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hi hj hne hni hnj hx
  have hSpanInSlot : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (sz : UInt64) (_ : sz.toNat = (c.acctOrEmpty (metas[idx]'hi).key).data.size)
      (x : UInt64) (_ : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x),
      inSlotFull (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x := by
    intro idx hi hnd sz hsz x hx
    have ⟨_, hNW⟩ := hSlotBnd idx hi hnd
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 88 :=
      dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs idx) (by omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold inSlotFull inSpanNat; unfold inSpan at hx; rw [hDP] at hx; omega
  have h5CpiInSlot : ∀ x : UInt64,
      (accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ x.toNat ∧
        x.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (sPre.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240 →
      inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).data.size x := by
    intro x hx
    have ⟨_, hNW5⟩ := hSlotBnd 5 (by omega) hEx.hNd5
    have hDL5 : (sPre.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty k5).data.size := by
      have h := hI5.2.2.2.2.2.2.1; rw [← serializeTxWithCpi_readU64 (hCpi := hCpi)] at h
      dsimp only [sPre, specs]
      rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold inSlotFull inSpanNat; rw [hDL5] at hx; omega
  -- Helper: mem agreement on a non-core slot `j` (`inSlotFull` → `sPost.mem x = sPre.mem x`)
  have hOtherSlotEq : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      idx ≠ 0 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → (∀ j : Fin kCnt, idx ≠ 6 + j.val) →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x →
        sPost.mem x = sPre.mem x := by
    intro idx hi hnd hne0 hne1 hne3 hne5 hneM x hx
    have ⟨hLo, _⟩ := hSlotBnd idx hi hnd
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hx; omega
    exact hEx.hFootprint x hLoX
      (fun h => hSlotDisjFull 0 idx (by omega) hi (by omega) hEx.hNd0 hnd x hx (hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) x (dexTradeMutable_subset hdV h)))
      (fun h => hSlotDisjFull 1 idx (by omega) hi (by omega) hEx.hNd1 hnd x hx (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) x (h.subset_pfl hfTV)))
      (fun h => hSlotDisjFull 3 idx (by omega) hi (by omega) hEx.hNd3 hnd x hx (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) x (h.subset_pfl hfLV)))
      (fun h => hSlotDisjFull 5 idx (by omega) hi (by omega) hEx.hNd5 hnd x hx (h5CpiInSlot x h))
      (fun ⟨j, hj, hM⟩ => hSlotDisjFull (6 + j) idx (by omega) hi (by intro heq; exact hneM ⟨j, hj⟩ heq.symm) (hEx.hMktNd j hj) hnd x hx
        (hSpanInSlot (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) x (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM)))
  -- Untouched & NoneZero
  have hUntouched : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
      ¬ (c.accts k = none ∧ metaIsWritable metas k = true) →
      (commitTx c metas signers sPost).accts k = c.accts k := by
    intro k hk0 hk1 hk3 hk5 hkM hNotNw
    refine commitTx_untouched_acct_eq c metas signers ix df.percProgId sPost k hB hNotNw ?_
    intro idx hi hki hnd x hx
    have h0 : idx ≠ 0 := fun h => hk0 (by rw [← hki]; subst h; rfl)
    have h1 : idx ≠ 1 := fun h => hk1 (by rw [← hki]; subst h; rfl)
    have h3 : idx ≠ 3 := fun h => hk3 (by rw [← hki]; subst h; rfl)
    have h5 : idx ≠ 5 := fun h => hk5 (by rw [← hki]; subst h; rfl)
    have hM : ∀ j : Fin kCnt, idx ≠ 6 + j.val := fun j h => hkM j (by rw [← hki]; subst h; rfl)
    have ⟨_, hNW⟩ := hSlotBnd idx hi hnd
    have h40 : (accPtr ACC_MEM_LO specs idx + 40).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hIn : inSlotFull (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x := by
      unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; rw [hki]; omega
    exact (hOtherSlotEq idx hi hnd h0 h1 h3 h5 hM x hIn).trans (by rfl)
  have hNoneZero : ∀ k a', k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
      c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hk0 hk1 hk3 hk5 hkM hNone hPost
    refine commitTx_none_size_zero_of_len_agree c metas signers ix df.percProgId sPost k hB hNone ?_ hPost
    intro idx hi hki hnd x hx
    have h0 : idx ≠ 0 := fun h => hk0 (by rw [← hki]; subst h; rfl)
    have h1 : idx ≠ 1 := fun h => hk1 (by rw [← hki]; subst h; rfl)
    have h3 : idx ≠ 3 := fun h => hk3 (by rw [← hki]; subst h; rfl)
    have h5 : idx ≠ 5 := fun h => hk5 (by rw [← hki]; subst h; rfl)
    have hM : ∀ j : Fin kCnt, idx ≠ 6 + j.val := fun j h => hkM j (by rw [← hki]; subst h; rfl)
    have ⟨_, hNW⟩ := hSlotBnd idx hi hnd
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hIn : inSlotFull (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x := by
      unfold inSpanNat at hx; unfold inSlotFull inSpanNat
      have h80 : (accPtr ACC_MEM_LO specs idx + 80).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 80 :=
        u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
      rw [h80] at hx; omega
    exact (hOtherSlotEq idx hi hnd h0 h1 h3 h5 hM x hIn).trans (by rfl)
  -- Helper: header bytes `[p + 40, p + 88)` of any slot `idx ∈ {0, 1, 3, 6+j}` are untouched in `sPost`!
  have hCoreHdrEq : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      idx ≠ 5 →
      (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO specs idx + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO specs idx + 80) 8 x → sPost.mem x = sPre.mem x) := by
    intro idx hi hnd hne5
    have ⟨hLo, hNW⟩ := hSlotBnd idx hi hnd
    have h40 : (accPtr ACC_MEM_LO specs idx + 40).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have h80 : (accPtr ACC_MEM_LO specs idx + 80).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hNotData : ∀ (i : Nat) (hi2 : i < metas.length) (hni : (specs[i]'(by rw [hSL]; exact hi2)).isDup = false)
        (sz : UInt64) (_ : sz.toNat = (c.acctOrEmpty (metas[i]'hi2).key).data.size) (x : UInt64),
        (accPtr ACC_MEM_LO specs idx).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs idx).toNat + 88 →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)) sz x := by
      intro i hi2 hni sz hsz x hx hIn
      by_cases hEq : i = idx
      · subst hEq
        have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO specs i)).toNat = (accPtr ACC_MEM_LO specs i).toNat + 88 :=
          dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs i) (by omega)
        unfold inSpan at hIn; rw [hDP] at hIn; omega
      · have hxIn : inSlotFull (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).data.size x := by
          unfold inSlotFull inSpanNat; omega
        exact hSlotDisjFull i idx hi2 hi hEq hni hnd x hxIn (hSpanInSlot i hi2 hni sz hsz x hIn)
    have hRun : ∀ x : UInt64, (accPtr ACC_MEM_LO specs idx).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO specs idx).toNat + 88 →
        sPost.mem x = sPre.mem x := fun x hx =>
      hEx.hFootprint x (by omega)
        (fun h => hNotData 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) x hx (dexTradeMutable_subset hdV h))
        (fun h => hNotData 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) x hx (h.subset_pfl hfTV))
        (fun h => hNotData 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) x hx (h.subset_pfl hfLV))
        (fun h => hSlotDisjFull 5 idx (by omega) hi hne5.symm hEx.hNd5 hnd x (by unfold inSlotFull inSpanNat; omega) (h5CpiInSlot x h))
        (fun ⟨j, hj, hM⟩ => hNotData (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) x hx (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM))
    exact ⟨fun x hx => hRun x (by unfold inSpanNat at hx; rw [h40] at hx; omega),
           fun x hx => hRun x (by unfold inSpanNat at hx; rw [h80] at hx; omega)⟩
  -- Helper: post-state committed account at any slot `idx ∈ {0, 1, 3, 6+j}` preserves `owner`, `data.size`, and reads `sPost.mem`!
  have hCoreCommit : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hw : metaIsWritable metas (metas[idx]'hi).key = true) (hne5 : idx ≠ 5)
      (a1 : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a1),
      let a2 := readChainAcctFromSlot sPost (metas[idx]'hi).key (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).executable
      (commitTx c metas signers sPost).accts (metas[idx]'hi).key = some a2 ∧
      a2.owner = a1.owner ∧ a2.data.size = a1.data.size ∧
      (∀ o : Nat, o < a1.data.size → byteArrayRead a2.data o = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o)) := by
    intro idx hi hnd hw hne5 a1 ha1
    have hCom := commitTx_writable_at_slot c metas signers sPost hw hi rfl hnd
    have ⟨hOwnM, hLenM⟩ := hCoreHdrEq idx hi hnd hne5
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a1 := by unfold Chain.acctOrEmpty; rw [ha1]
    have ⟨_, hNW⟩ := hSlotBnd idx hi hnd
    rw [hOr] at hI hNW
    have h40 : (accPtr ACC_MEM_LO specs idx + 40).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    have h80 : (accPtr ACC_MEM_LO specs idx + 80).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hOwn2 : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO specs idx)) = a1.owner := by
      have hOP : AccountView.ownerPtr (accPtr ACC_MEM_LO specs idx) = accPtr ACC_MEM_LO specs idx + 40 := rfl
      rw [hOP]
      have hRd64 : ∀ d : UInt64, d.toNat + 8 ≤ 32 →
          sPost.readU64 (accPtr ACC_MEM_LO specs idx + 40 + d) = sPre.readU64 (accPtr ACC_MEM_LO specs idx + 40 + d) := fun d hd =>
        readU64_eq_of_mem_eq fun b hb => hOwnM _ (by
          unfold inSpanNat
          have hD : (accPtr ACC_MEM_LO specs idx + 40 + d).toNat = (accPtr ACC_MEM_LO specs idx + 40).toNat + d.toNat :=
            u64_add_toNat_noWrap (by rw [h40]; omega)
          rw [u64_add_ofNat_toNat_noWrap (by rw [hD, h40]; omega), hD]; omega)
      have hEq : readPubkey sPost (accPtr ACC_MEM_LO specs idx + 40) = readPubkey sPre (accPtr ACC_MEM_LO specs idx + 40) := by
        unfold readPubkey
        rw [← u64_add_0 (accPtr ACC_MEM_LO specs idx + 40), hRd64 0 (by decide), u64_add_0,
            hRd64 8 (by decide), hRd64 16 (by decide), hRd64 24 (by decide)]
      rw [hEq, ← hOP]; dsimp only [sPre, specs]; rw [serializeTxWithCpi_readPubkey]; exact hI.2.2.2.2.1
    have hDL2 : (sPost.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset)).toNat = a1.data.size := by
      have hEq : sPost.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) =
          sPre.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) :=
        readU64_eq_of_mem_eq fun b hb => hLenM _ (by
          unfold inSpanNat
          rw [show ABI.accDataLenOffset = (80 : UInt64) from rfl, u64_add_ofNat_toNat_noWrap (by rw [h80]; omega)]; omega)
      rw [hEq]; dsimp only [sPre, specs]
      rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨hCom, hOwn2, by unfold readChainAcctFromSlot; rw [readByteArray_size, hDL2], fun o ho => by
      unfold readChainAcctFromSlot; dsimp only; exact byteArrayRead_readByteArray _ _ _ o (by rw [hDL2]; exact ho)⟩
  -- Helper: post-state `byteArrayReadU64` on committed core slot
  have hPostRd64 : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hw : metaIsWritable metas (metas[idx]'hi).key = true) (hne5 : idx ≠ 5)
      (a1 : ChainAcct) (ha1 : c.accts (metas[idx]'hi).key = some a1) (o : UInt64) (_ : o.toNat + 8 ≤ a1.data.size),
      let a2 := readChainAcctFromSlot sPost (metas[idx]'hi).key (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).executable
      byteArrayReadU64 a2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + o) := by
    intro idx hi hnd hw hne5 a1 ha1 o ho
    have ⟨_, _, _, hByte2⟩ := hCoreCommit idx hi hnd hw hne5 a1 ha1
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a1 := by unfold Chain.acctOrEmpty; rw [ha1]
    have ⟨_, hNW⟩ := hSlotBnd idx hi hnd; rw [hOr] at hNW
    have hDP : (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)).toNat = (accPtr ACC_MEM_LO specs idx).toNat + 88 :=
      dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs idx) (by omega)
    exact op23_postRd64 sPost _ (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) a1.data.size (by rw [hDP]; omega) hByte2 o ho
  -- `hPost0` (slot 0 = dex)
  have hPost0 : ∀ d1, c.accts k0 = some d1 →
      ∃ d2, (commitTx c metas signers sPost).accts k0 = some d2 ∧
        isLiveDexAcct df.percProgId d2 ∧
        (∀ i : Nat, i < 96 → byteArrayRead d2.data i = byteArrayRead d1.data i) ∧
        ((acctDexTotalCapital d2).toNat + (acctDexTotalInsurance d2).toNat +
           (acctDexTotalResidual d2).toNat + (acctDexTotalRewards d2).toNat =
         (acctDexTotalCapital d1).toNat + (acctDexTotalInsurance d1).toNat +
           (acctDexTotalResidual d1).toNat + (acctDexTotalRewards d1).toNat) := by
    intro d1 hd1
    rcases hLive0' with ⟨d0, hd0, hOwnD, hSzD, hMagD⟩; rw [hd1] at hd0; cases hd0
    have hDexSz : DexOff.size.toNat = 128 := rfl
    let d2 := readChainAcctFromSlot sPost k0 (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).executable
    have ⟨hCom, hOwn2, hSz2, hByte2⟩ := hCoreCommit 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1
    have ⟨hLo0, _⟩ := hSlotBnd 0 (by omega) hEx.hNd0
    have hLt96 : ∀ i : Nat, i < 96 → byteArrayRead d2.data i = byteArrayRead d1.data i := fun i hi => by
      have hxIn : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i) := by
        unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hdV.2; omega)]; omega
      have hFull0 := hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) _ hxIn
      have hLoX : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat := by
        unfold inSlotFull inSpanNat at hFull0; omega
      have hEq := hEx.hFootprint _ hLoX (dex_lt96_not_mutable hdV hi)
        (fun h => hSlotDisjFull 1 0 (by omega) (by omega) (by omega) hEx.hNd1 hEx.hNd0 _ hFull0 (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) _ (h.subset_pfl hfTV)))
        (fun h => hSlotDisjFull 3 0 (by omega) (by omega) (by omega) hEx.hNd3 hEx.hNd0 _ hFull0 (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) _ (h.subset_pfl hfLV)))
        (fun h => hSlotDisjFull 5 0 (by omega) (by omega) (by omega) hEx.hNd5 hEx.hNd0 _ hFull0 (h5CpiInSlot _ h))
        (fun ⟨j, hj, hM⟩ => hSlotDisjFull (6 + j) 0 (by omega) (by omega) (by omega) (hEx.hMktNd j hj) hEx.hNd0 _ hFull0
          (hSpanInSlot (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) _ (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM)))
      rw [hByte2 i (by omega), hEq, hSlotRdByte 0 (by omega) hEx.hNd0 d1 hd1 i (by omega)]
    have hMag2 : acctMagic d2 = MAGIC_DEX := by
      rw [← hMagD]; unfold acctMagic byteArrayReadU32
      rw [hLt96 0 (by omega), hLt96 1 (by omega), hLt96 2 (by omega), hLt96 3 (by omega)]
    refine ⟨d2, hCom, ⟨hOwn2.trans hOwnD, hSz2.trans hSzD, hMag2⟩, hLt96, ?_⟩
    have hC4 := hEx.hCons4
    have hPreC : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) = acctDexTotalCapital d1 :=
      hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 96 (by omega)
    have hPreI : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) = acctDexTotalInsurance d1 :=
      hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 104 (by omega)
    have hPreR : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalResidual) = acctDexTotalResidual d1 :=
      hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 112 (by omega)
    have hPreF : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) = acctDexTotalRewards d1 :=
      hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 120 (by omega)
    have hPostC : acctDexTotalCapital d2 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) :=
      hPostRd64 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1 DexOff.totalCapital (by rw [hSzD]; decide)
    have hPostI : acctDexTotalInsurance d2 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) :=
      hPostRd64 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1 DexOff.totalInsurance (by rw [hSzD]; decide)
    have hPostR : acctDexTotalResidual d2 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalResidual) :=
      hPostRd64 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1 DexOff.totalResidual (by rw [hSzD]; decide)
    have hPostF : acctDexTotalRewards d2 = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) :=
      hPostRd64 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1 DexOff.totalRewards (by rw [hSzD]; decide)
    rw [hPostC, hPostI, hPostR, hPostF, ← hPreC, ← hPreI, ← hPreR, ← hPreF]
    exact hC4
  -- Helper for both portfolios (`idx = 1` and `idx = 3`)
  have hPostPfl : ∀ (idx : Nat) (hIdx : idx = 1 ∨ idx = 3),
      ∀ a1, c.accts (metas[idx]'(by omega)).key = some a1 →
        ∃ a2, (commitTx c metas signers sPost).accts (metas[idx]'(by omega)).key = some a2 ∧
          isLivePflAcct df.percProgId a2 ∧
          acctPflDex a2 = acctPflDex a1 ∧ acctPflOwner a2 = acctPflOwner a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1 := by
    intro idx hIdx a1 ha1
    have hNdI : (specs[idx]'(by rw [hSL]; omega)).isDup = false := by rcases hIdx with rfl | rfl; exact hEx.hNd1; exact hEx.hNd3
    have hWrtI : metaIsWritable metas (metas[idx]'(by omega)).key = true := by rcases hIdx with rfl | rfl; exact hWrt1; exact hWrt3
    have hV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) := by rcases hIdx with rfl | rfl; exact hfTV; exact hfLV
    have hSzI : (c.acctOrEmpty (metas[idx]'(by omega)).key).data.size = 976 := by rcases hIdx with rfl | rfl; exact hSz1; exact hSz3
    have hLiveI : a1.owner = df.percProgId ∧ a1.data.size = 976 ∧ acctMagic a1 = MAGIC_PORTFOLIO := by
      rcases hIdx with rfl | rfl
      · rcases hLive1' with ⟨a0, h0, hO, hS, hM⟩; rw [ha1] at h0; cases h0; exact ⟨hO, hS, hM⟩
      · rcases hLive3' with ⟨a0, h0, hO, hS, hM⟩; rw [ha1] at h0; cases h0; exact ⟨hO, hS, hM⟩
    let a2 := readChainAcctFromSlot sPost (metas[idx]'(by omega)).key (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'(by omega)).key).executable
    have ⟨hCom, hOwn2, hSz2, hByte2⟩ := hCoreCommit idx (by omega) hNdI hWrtI (by omega) a1 ha1
    have ⟨hLoI, _⟩ := hSlotBnd idx (by omega) hNdI
    have hFroz : ∀ i : Nat, (i < 4 ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144)) →
        byteArrayRead a2.data i = byteArrayRead a1.data i := fun i hi => by
      have hxIn : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) PflOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat i) := by
        have hSz : PflOff.size.toNat = 976 := rfl
        unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hV.2; omega)]; omega
      have hFull := hSpanInSlot idx (by omega) hNdI PflOff.size (by rw [hSzI]; rfl) _ hxIn
      have hLoX : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat i).toNat := by
        unfold inSlotFull inSpanNat at hFull; omega
      have hNotT : ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat i) := fun h => by
        rcases hIdx with rfl | rfl
        · exact pfl_frozen_not_mutable hV hi h
        · exact hSlotDisjFull 1 3 (by omega) (by omega) (by omega) hEx.hNd1 hEx.hNd3 _ hFull (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) _ (h.subset_pfl hfTV))
      have hNotL : ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat i) := fun h => by
        rcases hIdx with rfl | rfl
        · exact hSlotDisjFull 3 1 (by omega) (by omega) (by omega) hEx.hNd3 hEx.hNd1 _ hFull (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) _ (h.subset_pfl hfLV))
        · exact pfl_frozen_not_mutable hV hi h
      have hEq := hEx.hFootprint _ hLoX
        (fun h => hSlotDisjFull 0 idx (by omega) (by omega) (by omega) hEx.hNd0 hNdI _ hFull (hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) _ (dexTradeMutable_subset hdV h)))
        hNotT hNotL
        (fun h => hSlotDisjFull 5 idx (by omega) (by omega) (by omega) hEx.hNd5 hNdI _ hFull (h5CpiInSlot _ h))
        (fun ⟨j, hj, hM⟩ => hSlotDisjFull (6 + j) idx (by omega) (by omega) (by omega) (hEx.hMktNd j hj) hNdI _ hFull
          (hSpanInSlot (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) _ (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM)))
      rw [hByte2 i (by omega), hEq, hSlotRdByte idx (by omega) hNdI a1 ha1 i (by omega)]
    have hEq64 : ∀ o : Nat, (∀ b : Nat, b < 8 → byteArrayRead a2.data (o + b) = byteArrayRead a1.data (o + b)) →
        byteArrayReadU64 a2.data o = byteArrayReadU64 a1.data o := fun o hb => by
      have h0 : byteArrayRead a2.data o = byteArrayRead a1.data o := by simpa using hb 0 (by omega)
      have h5 : byteArrayRead a2.data (o + 4 + 1) = byteArrayRead a1.data (o + 4 + 1) := by rw [Nat.add_assoc]; exact hb 5 (by omega)
      have h6 : byteArrayRead a2.data (o + 4 + 2) = byteArrayRead a1.data (o + 4 + 2) := by rw [Nat.add_assoc]; exact hb 6 (by omega)
      have h7 : byteArrayRead a2.data (o + 4 + 3) = byteArrayRead a1.data (o + 4 + 3) := by rw [Nat.add_assoc]; exact hb 7 (by omega)
      unfold byteArrayReadU64 byteArrayReadU32
      rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), h5, h6, h7]
    have hEqPk : ∀ o : Nat, (∀ b : Nat, b < 32 → byteArrayRead a2.data (o + b) = byteArrayRead a1.data (o + b)) →
        byteArrayReadPubkey a2.data o = byteArrayReadPubkey a1.data o := fun o hb => by
      unfold byteArrayReadPubkey
      rw [hEq64 o (fun b h => hb b (by omega)),
          hEq64 (o + 8) (fun b h => by rw [Nat.add_assoc]; exact hb (8 + b) (by omega)),
          hEq64 (o + 16) (fun b h => by rw [Nat.add_assoc]; exact hb (16 + b) (by omega)),
          hEq64 (o + 24) (fun b h => by rw [Nat.add_assoc]; exact hb (24 + b) (by omega))]
    refine ⟨a2, hCom, ⟨hOwn2.trans hLiveI.1, hSz2.trans hLiveI.2.1, ?_⟩,
      hEqPk 24 (fun b hb => hFroz (24 + b) (Or.inr (Or.inl (by omega)))),
      hEqPk 56 (fun b hb => hFroz (56 + b) (Or.inr (Or.inl (by omega)))),
      hEqPk 112 (fun b hb => hFroz (112 + b) (Or.inr (Or.inr (by omega))))⟩
    rw [← hLiveI.2.2]; unfold acctMagic byteArrayReadU32
    rw [hFroz 0 (Or.inl (by omega)), hFroz 1 (Or.inl (by omega)), hFroz 2 (Or.inl (by omega)), hFroz 3 (Or.inl (by omega))]
  -- `hPostMkt` (slots `6 + j`)
  have hPostMkt : ∀ (j : Fin kCnt) m1, c.accts (mkts j) = some m1 →
      ∃ m2, (commitTx c metas signers sPost).accts (mkts j) = some m2 ∧
        isLiveMktAcct df.percProgId m2 ∧
        (∀ i : Nat, (MktBirthFrozenOff i ∨ (200 ≤ i ∧ i < 208)) → byteArrayRead m2.data i = byteArrayRead m1.data i) ∧
        acctMktInsurance m2 = acctMktInsurance m1 ∧
        (ChainMktNoBankruptcyNoAdl df.percProgId m1 → ChainMktAdlProRataInv df.percProgId m1 →
          ChainMktNoBankruptcyNoAdl df.percProgId m2 ∧ ChainMktAdlProRataInv df.percProgId m2 ∧
          (∃ g l hc : Nat,
            hc + (acctMktTotalPosPnl m2).toNat + (acctMktRealizedPool m1).toNat + l =
              (acctMktTotalPosPnl m1).toNat + (acctMktRealizedPool m2).toNat + g)) := by
    intro j m1 hm1
    rcases hLiveM' j with ⟨m0, h0, hOwnM, hSzMj, hMagM⟩; rw [hm1] at h0; cases h0
    have hMktSz : MktOff.size.toNat = 360 := rfl
    have hNdJ := hEx.hMktNd j.val j.isLt
    let m2 := readChainAcctFromSlot sPost (mkts j) (accPtr ACC_MEM_LO specs (6 + j.val)) (c.acctOrEmpty (mkts j)).executable
    have ⟨hCom, hOwn2, hSz2, hByte2⟩ := hCoreCommit (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1
    have hMV := hMktV j
    have ⟨hLoJ, _⟩ := hSlotBnd (6 + j.val) (by omega) hNdJ
    have hFroz : ∀ i : Nat, (MktBirthFrozenOff i ∨ (200 ≤ i ∧ i < 208)) → byteArrayRead m2.data i = byteArrayRead m1.data i := fun i hi => by
      have hiLt : i < 360 := by unfold MktBirthFrozenOff at hi; omega
      have hxIn : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) MktOff.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + UInt64.ofNat i) := by
        unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hMV.2; omega)]; omega
      have hFull := hSpanInSlot (6 + j.val) (by omega) hNdJ MktOff.size (by rw [hSzM j]; rfl) _ hxIn
      have hLoX : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + UInt64.ofNat i).toNat := by
        unfold inSlotFull inSpanNat at hFull; omega
      have hEq := hEx.hFootprint _ hLoX
        (fun h => hSlotDisjFull 0 (6 + j.val) (by omega) (by omega) (by omega) hEx.hNd0 hNdJ _ hFull (hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) _ (dexTradeMutable_subset hdV h)))
        (fun h => hSlotDisjFull 1 (6 + j.val) (by omega) (by omega) (by omega) hEx.hNd1 hNdJ _ hFull (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) _ (h.subset_pfl hfTV)))
        (fun h => hSlotDisjFull 3 (6 + j.val) (by omega) (by omega) (by omega) hEx.hNd3 hNdJ _ hFull (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) _ (h.subset_pfl hfLV)))
        (fun h => hSlotDisjFull 5 (6 + j.val) (by omega) (by omega) (by omega) hEx.hNd5 hNdJ _ hFull (h5CpiInSlot _ h))
        (fun ⟨j', hj', hM⟩ => by
          by_cases hEqJ : j' = j.val
          · subst hEqJ; exact mkt_frozen_not_mutable hMV hi hM
          · exact hSlotDisjFull (6 + j') (6 + j.val) (by omega) (by omega) (by omega) (hEx.hMktNd j' hj') hNdJ _ hFull
              (hSpanInSlot (6 + j') (by omega) (hEx.hMktNd j' hj') MktOff.size (by rw [hSzM ⟨j', hj'⟩]; rfl) _ (mktTradeMutable_subset (hMktV ⟨j', hj'⟩) hM)))
      rw [hByte2 i (by omega), hEq, hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 i (by omega)]
    have hMag2 : acctMagic m2 = MAGIC_MARKET := by
      rw [← hMagM]; unfold acctMagic byteArrayReadU32
      rw [hFroz 0 (Or.inl (Or.inl (by omega))), hFroz 1 (Or.inl (Or.inl (by omega))),
          hFroz 2 (Or.inl (Or.inl (by omega))), hFroz 3 (Or.inl (Or.inl (by omega)))]
    have hLiveM2 : isLiveMktAcct df.percProgId m2 := ⟨hOwn2.trans hOwnM, hSz2.trans hSzMj, hMag2⟩
    have hPreRd64 : ∀ (o : UInt64), o.toNat + 8 ≤ 360 →
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) = byteArrayReadU64 m1.data o.toNat := fun o ho => by
      have hEq := hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 o.toNat (by omega)
      rw [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat] at hEq
      exact hEq
    have hPstRd64 : ∀ (o : UInt64), o.toNat + 8 ≤ 360 →
        byteArrayReadU64 m2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) := fun o ho =>
      hPostRd64 (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1 o (by omega)
    have hPreDef : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) = acctMktDeficitMode m1 :=
      hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 5 (by omega)
    have hPstDef : acctMktDeficitMode m2 = sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) :=
      hByte2 5 (by omega)
    have ⟨hIns, hInv, _, _⟩ := hEx.hMktPost j.val j.isLt
    refine ⟨m2, hCom, hLiveM2, hFroz, ?_, ?_⟩
    · unfold acctMktInsurance
      rw [hPstRd64 MktOff.insurance (by decide), ← hPreRd64 MktOff.insurance (by decide)]; exact hIns
    · intro hnb hadl
      have hnb1 := hnb ⟨hOwnM, hSzMj, hMagM⟩
      have hadl1 := hadl ⟨hOwnM, hSzMj, hMagM⟩
      have hSvmNb : SvmMktNoBankruptcyNoAdl (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktNoBankruptcyNoAdl
        rw [hPreDef, hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.rawBasisLong (by decide),
            hPreRd64 MktOff.oiShort (by decide), hPreRd64 MktOff.rawBasisShort (by decide),
            hPreRd64 MktOff.adlLong (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hnb1.1
      have hSvmFl : SvmMktFlatSideAdl (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktFlatSideAdl
        rw [hPreRd64 MktOff.rawBasisLong (by decide), hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.adlLong (by decide),
            hPreRd64 MktOff.rawBasisShort (by decide), hPreRd64 MktOff.oiShort (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hnb1.2
      have hSvmAdl : SvmMktAdlProRataInv (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktAdlProRataInv
        rw [hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.rawBasisLong (by decide), hPreRd64 MktOff.adlLong (by decide),
            hPreRd64 MktOff.oiShort (by decide), hPreRd64 MktOff.rawBasisShort (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hadl1
      obtain ⟨hNb2, hFl2, hAdl2, g, l, hc, hId⟩ := hInv hSvmNb hSvmFl hSvmAdl
      refine ⟨fun _ => ?_, fun _ => ?_, g, l, hc, ?_⟩
      · unfold acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
        rw [hPstDef, hPstRd64 MktOff.oiLong (by decide), hPstRd64 MktOff.rawBasisLong (by decide),
            hPstRd64 MktOff.oiShort (by decide), hPstRd64 MktOff.rawBasisShort (by decide),
            hPstRd64 MktOff.adlLong (by decide), hPstRd64 MktOff.adlShort (by decide)]
        exact ⟨hNb2, hFl2⟩
      · unfold acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
        rw [hPstRd64 MktOff.oiLong (by decide), hPstRd64 MktOff.rawBasisLong (by decide), hPstRd64 MktOff.adlLong (by decide),
            hPstRd64 MktOff.oiShort (by decide), hPstRd64 MktOff.rawBasisShort (by decide), hPstRd64 MktOff.adlShort (by decide)]
        exact hAdl2
      · unfold acctMktTotalPosPnl acctMktRealizedPool
        rw [hPstRd64 MktOff.totalPosPnl (by decide), hPstRd64 MktOff.realizedPool (by decide),
            ← hPreRd64 MktOff.totalPosPnl (by decide), ← hPreRd64 MktOff.realizedPool (by decide)]
        exact hId
  -- Assemble `Op23ChainPost`!
  refine ⟨kCnt, k0, k1, k2, k3, k5, mkts, mode0, bounds0, {
    hkPos := hEx.hkPos, hMode0 := hMode0, hBnd0 := hBnd0, hSig2 := hSig2,
    hLive0 := by rcases hLive0' with ⟨a, ha, hO, hS, hM⟩; exact ⟨a, ha, hO, hS, hM⟩,
    hLive1 := by
      rcases hLive1' with ⟨a, ha, hO, hS, hM⟩
      have hPflSz : PflOff.size.toNat = 976 := rfl
      have hD : acctPflDex a = k0 :=
        (hSlotRdPk 1 (by omega) hEx.hNd1 a ha 24 (by omega)).symm.trans (hEx.hDex1.trans (hKeyAt 0 (by omega) hEx.hNd0))
      have hOw : acctPflOwner a = k2 :=
        (hSlotRdPk 1 (by omega) hEx.hNd1 a ha 56 (by omega)).symm.trans (hEx.hOwner1.trans (hKeyAt 2 (by omega) hEx.hNd2))
      exact ⟨a, ha, ⟨hO, hS, hM⟩, hD, hOw⟩,
    hLive3 := by
      rcases hLive3' with ⟨a, ha, hO, hS, hM⟩
      have hPflSz : PflOff.size.toNat = 976 := rfl
      have hD : acctPflDex a = k0 :=
        (hSlotRdPk 3 (by omega) hEx.hNd3 a ha 24 (by omega)).symm.trans (hEx.hDex3.trans (hKeyAt 0 (by omega) hEx.hNd0))
      have hMc : acctPflMatcherCtx a ≠ Pubkey.zero :=
        fun h => hEx.hMcNz3 ((hSlotRdPk 3 (by omega) hEx.hNd3 a ha 112 (by omega)).trans h)
      exact ⟨a, ha, ⟨hO, hS, hM⟩, hD, hMc⟩,
    hOwn5Pre := hOwn5Pre, hPost5NotPerc := hPost5NotPerc,
    hLiveMkts := fun j => by
      rcases hLiveM' j with ⟨a, ha, hO, hS, hM⟩
      have hMktSz : MktOff.size.toNat = 360 := rfl
      have hD : acctMktDex a = k0 :=
        (hSlotRdPk (6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt) a ha 16 (by omega)).symm.trans
          ((hEx.hMktDex j.val j.isLt).trans (hKeyAt 0 (by omega) hEx.hNd0))
      exact ⟨a, ha, ⟨hO, hS, hM⟩, hD⟩,
    hUntouched := hUntouched, hNoneZero := hNoneZero,
    hPost0 := hPost0,
    hPost1 := hPostPfl 1 (Or.inl rfl),
    hPost3 := hPostPfl 3 (Or.inr rfl),
    hPostMkt := hPostMkt,
    hMktDef0 := fun j m1 m2 hm1 hm2 hD1 => by
      rcases hLiveM' j with ⟨m0, h0, _, hSzMj, _⟩; rw [hm1] at h0; cases h0
      have hMktSz : MktOff.size.toNat = 360 := rfl
      have hNdJ := hEx.hMktNd j.val j.isLt
      have ⟨hCom, _, _, hByte2⟩ := hCoreCommit (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1
      rw [hCom] at hm2; cases hm2
      have hPreDef : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) = acctMktDeficitMode m1 :=
        hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 5 (by omega)
      have hPstDef : acctMktDeficitMode (readChainAcctFromSlot sPost (mkts j) (accPtr ACC_MEM_LO specs (6 + j.val)) (c.acctOrEmpty (mkts j)).executable) =
          sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) :=
        hByte2 5 (by omega)
      rw [hPstDef]
      exact (hEx.hMktPost j.val j.isLt).2.2.2 (hPreDef.trans hD1)
  }⟩

/-- **Op 23 (`TradeWithMatcher`) Unified `ChainStepSummary` under Native `LeanSVM.Verify.CpiPolicyAgave`**!
    Works for BOTH `defaultCpiHandler` AND ANY arbitrary external PropAMM matcher program
    satisfying Agave-exact `CpiPolicyAgave df.percProgId hCpi` (ZERO `AgaveMatcherCpiLaw`, ZERO `hNoDup`!). -/
noncomputable def op23_tradeWithMatcher_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers := by
  have hFacts := op23_post_facts df c metas signers ix hCpi hPol hB hOk
  let kCnt := Classical.choose hFacts
  have hF1 := Classical.choose_spec hFacts
  let k0 := Classical.choose hF1; have hF2 := Classical.choose_spec hF1
  let k1 := Classical.choose hF2; have hF3 := Classical.choose_spec hF2
  let k2 := Classical.choose hF3; have hF4 := Classical.choose_spec hF3
  let k3 := Classical.choose hF4; have hF5 := Classical.choose_spec hF4
  let k5 := Classical.choose hF5; have hF6 := Classical.choose_spec hF5
  let mkts := Classical.choose hF6; have hF7 := Classical.choose_spec hF6
  let mode0 := Classical.choose hF7; have hF8 := Classical.choose_spec hF7
  let bounds0 := Classical.choose hF8
  have hP : Op23ChainPost df c metas signers sPost kCnt k0 k1 k2 k3 k5 mkts mode0 bounds0 := Classical.choose_spec hF8
  let c2 := commitTx c metas signers sPost
  -- Helper: extract a concrete `MktValueEvent` (with `shortfall = 0`) for each `j : Fin kCnt`
  let mktEvAt : Fin kCnt → MktValueEvent := fun j =>
    let hM := hP.hLiveMkts j
    let m1 := Classical.choose hM
    @dite _ (ChainMktNoBankruptcyNoAdl df.percProgId m1 ∧ ChainMktAdlProRataInv df.percProgId m1) (Classical.propDecidable _)
      (fun hInv =>
        let hPost := hP.hPostMkt j m1 (Classical.choose_spec hM).1
        let hP4 := ((Classical.choose_spec hPost).2.2.2.2 hInv.1 hInv.2).2.2
        let g := Classical.choose hP4
        let hP4' := Classical.choose_spec hP4
        let l := Classical.choose hP4'
        let hc := Classical.choose (Classical.choose_spec hP4')
        { mktKey := mkts j, gain := g, loss := l, shortfall := 0, haircut := hc, dust := 0, adlTriggered := false, effRemoved := 0 })
      (fun _ => MktValueEvent.zero (mkts j))
  let mktEvList : List MktValueEvent := (List.finRange kCnt).map mktEvAt
  -- Helper: any pre-live account of kind `X` cannot alias `k5` or wrong-magic core slots
  have hNotCoreOfPre : ∀ k a, c.accts k = some a →
      (a.owner = df.percProgId → k ≠ k5) ∧
      (a.owner = splTokenProgId → k ≠ k0 ∧ k ≠ k1 ∧ k ≠ k3 ∧ k ≠ k5 ∧ ∀ j : Fin kCnt, k ≠ mkts j) := by
    intro k a ha
    refine ⟨fun hO hEq => by
        subst hEq; have hOr : c.acctOrEmpty k5 = a := by unfold Chain.acctOrEmpty; rw [ha]
        exact hP.hOwn5Pre.1 (by rw [hOr]; exact hO),
      fun hO => ⟨fun hEq => by
          subst hEq; rcases hP.hLive0 with ⟨a0, h0, hO0, _, _⟩; rw [ha] at h0; cases h0
          exact df.percProgNeSpl (hO0.symm.trans hO),
        fun hEq => by
          subst hEq; rcases hP.hLive1 with ⟨a1, h1, ⟨hO1, _, _⟩, _, _⟩; rw [ha] at h1; cases h1
          exact df.percProgNeSpl (hO1.symm.trans hO),
        fun hEq => by
          subst hEq; rcases hP.hLive3 with ⟨a3, h3, ⟨hO3, _, _⟩, _, _⟩; rw [ha] at h3; cases h3
          exact df.percProgNeSpl (hO3.symm.trans hO),
        fun hEq => by
          subst hEq; have hOr : c.acctOrEmpty k5 = a := by unfold Chain.acctOrEmpty; rw [ha]
          exact hP.hOwn5Pre.2 (by rw [hOr]; exact hO),
        fun j hEq => by
          subst hEq; rcases hP.hLiveMkts j with ⟨am, hm, ⟨hOm, _, _⟩, _⟩; rw [ha] at hm; cases hm
          exact df.percProgNeSpl (hOm.symm.trans hO)⟩⟩
  have hNotMktOfPre : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_MARKET → ∀ j : Fin kCnt, k ≠ mkts j :=
    fun k a ha hNe j hEq => by subst hEq; rcases hP.hLiveMkts j with ⟨am, hm, ⟨_, _, hM⟩, _⟩; rw [ha] at hm; cases hm; exact hNe hM
  have hNotPflOfPre : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_PORTFOLIO → k ≠ k1 ∧ k ≠ k3 :=
    fun k a ha hNe =>
      ⟨fun hEq => by subst hEq; rcases hP.hLive1 with ⟨a1, h1, ⟨_, _, hM⟩, _, _⟩; rw [ha] at h1; cases h1; exact hNe hM,
       fun hEq => by subst hEq; rcases hP.hLive3 with ⟨a3, h3, ⟨_, _, hM⟩, _, _⟩; rw [ha] at h3; cases h3; exact hNe hM⟩
  have hNotDexOfPre : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_DEX → k ≠ k0 :=
    fun k a ha hNe hEq => by subst hEq; rcases hP.hLive0 with ⟨a0, h0, _, _, hM⟩; rw [ha] at h0; cases h0; exact hNe hM
  have hEqByte64 : ∀ (a1 a2 : ChainAcct) (o : Nat),
      (∀ b : Nat, b < 8 → byteArrayRead a2.data (o + b) = byteArrayRead a1.data (o + b)) →
      byteArrayReadU64 a2.data o = byteArrayReadU64 a1.data o := fun a1 a2 o hb => by
    have h0 : byteArrayRead a2.data o = byteArrayRead a1.data o := by simpa using hb 0 (by omega)
    have h5 : byteArrayRead a2.data (o + 4 + 1) = byteArrayRead a1.data (o + 4 + 1) := by rw [Nat.add_assoc]; exact hb 5 (by omega)
    have h6 : byteArrayRead a2.data (o + 4 + 2) = byteArrayRead a1.data (o + 4 + 2) := by rw [Nat.add_assoc]; exact hb 6 (by omega)
    have h7 : byteArrayRead a2.data (o + 4 + 3) = byteArrayRead a1.data (o + 4 + 3) := by rw [Nat.add_assoc]; exact hb 7 (by omega)
    unfold byteArrayReadU64 byteArrayReadU32
    rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), h5, h6, h7]
  have hEqBytePk : ∀ (a1 a2 : ChainAcct) (o : Nat),
      (∀ b : Nat, b < 32 → byteArrayRead a2.data (o + b) = byteArrayRead a1.data (o + b)) →
      byteArrayReadPubkey a2.data o = byteArrayReadPubkey a1.data o := fun a1 a2 o hb => by
    unfold byteArrayReadPubkey
    rw [hEqByte64 a1 a2 o (fun b h => hb b (by omega)),
        hEqByte64 a1 a2 (o + 8) (fun b h => by rw [Nat.add_assoc]; exact hb (8 + b) (by omega)),
        hEqByte64 a1 a2 (o + 16) (fun b h => by rw [Nat.add_assoc]; exact hb (16 + b) (by omega)),
        hEqByte64 a1 a2 (o + 24) (fun b h => by rw [Nat.add_assoc]; exact hb (24 + b) (by omega))]
  -- Post-live `Market` classification: either `mKey = mkts j` OR `c2.accts mKey = c.accts mKey`!
  have hMktClass : ∀ mKey a2, c2.accts mKey = some a2 → isLiveMktAcct df.percProgId a2 →
      (∃ j : Fin kCnt, mKey = mkts j) ∨ c2.accts mKey = c.accts mKey := by
    intro mKey a2 ha2 hLive2
    by_cases hInM : ∃ j : Fin kCnt, mKey = mkts j
    · exact Or.inl hInM
    · right
      have hNotM : ∀ j : Fin kCnt, mKey ≠ mkts j := fun j h => hInM ⟨j, h⟩
      have hNe0 : mKey ≠ k0 := fun hEq => by
        subst hEq; rcases hP.hLive0 with ⟨d1, hd1, _⟩
        obtain ⟨d2, hd2, hLiveD2, _, _⟩ := hP.hPost0 d1 hd1
        rw [ha2] at hd2; cases hd2; exact magic_mkt_ne_dex (hLive2.2.2.symm.trans hLiveD2.2.2)
      have hNe1 : mKey ≠ k1 := fun hEq => by
        subst hEq; rcases hP.hLive1 with ⟨p1, hp1, _⟩
        obtain ⟨p2, hp2, hLiveP2, _, _, _⟩ := hP.hPost1 p1 hp1
        rw [ha2] at hp2; cases hp2; exact magic_mkt_ne_pfl (hLive2.2.2.symm.trans hLiveP2.2.2)
      have hNe3 : mKey ≠ k3 := fun hEq => by
        subst hEq; rcases hP.hLive3 with ⟨p1, hp1, _⟩
        obtain ⟨p2, hp2, hLiveP2, _, _, _⟩ := hP.hPost3 p1 hp1
        rw [ha2] at hp2; cases hp2; exact magic_mkt_ne_pfl (hLive2.2.2.symm.trans hLiveP2.2.2)
      have hNe5 : mKey ≠ k5 := fun hEq => by
        subst hEq; exact (hP.hPost5NotPerc a2 ha2).2.1 hLive2
      have hNotNone : ¬ (c.accts mKey = none ∧ metaIsWritable metas mKey = true) := fun ⟨hNone, _⟩ => by
        have hZ := hP.hNoneZero mKey a2 hNe0 hNe1 hNe3 hNe5 hNotM hNone ha2
        have := hLive2.2.1; have : MktOff.size.toNat = 360 := rfl; omega
      exact hP.hUntouched mKey hNe0 hNe1 hNe3 hNe5 hNotM hNotNone
  -- Any live `InsReceipt` post-tx was untouched!
  have hInsPostUnch : ∀ rKey r2, c2.accts rKey = some r2 → isLiveInsAcct df.percProgId r2 → c2.accts rKey = c.accts rKey := by
    intro rKey r2 hr2 hLive2
    have hNe0 : rKey ≠ k0 := fun hEq => by
      subst hEq; rcases hP.hLive0 with ⟨d1, hd1, _⟩; obtain ⟨d2, hd2, hL, _, _⟩ := hP.hPost0 d1 hd1
      rw [hr2] at hd2; cases hd2; exact magic_ins_ne_dex (hLive2.2.2.symm.trans hL.2.2)
    have hNe1 : rKey ≠ k1 := fun hEq => by
      subst hEq; rcases hP.hLive1 with ⟨p1, hp1, _⟩; obtain ⟨p2, hp2, hL, _, _, _⟩ := hP.hPost1 p1 hp1
      rw [hr2] at hp2; cases hp2; exact magic_pfl_ne_ins (hL.2.2.symm.trans hLive2.2.2)
    have hNe3 : rKey ≠ k3 := fun hEq => by
      subst hEq; rcases hP.hLive3 with ⟨p1, hp1, _⟩; obtain ⟨p2, hp2, hL, _, _, _⟩ := hP.hPost3 p1 hp1
      rw [hr2] at hp2; cases hp2; exact magic_pfl_ne_ins (hL.2.2.symm.trans hLive2.2.2)
    have hNe5 : rKey ≠ k5 := fun hEq => by subst hEq; exact (hP.hPost5NotPerc r2 hr2).2.2.2.1 hLive2
    have hNeM : ∀ j : Fin kCnt, rKey ≠ mkts j := fun j hEq => by
      subst hEq; rcases hP.hLiveMkts j with ⟨m1, hm1, _⟩; obtain ⟨m2, hm2, hL, _, _, _⟩ := hP.hPostMkt j m1 hm1
      rw [hr2] at hm2; cases hm2; exact magic_mkt_ne_ins (hL.2.2.symm.trans hLive2.2.2)
    have hNotNone : ¬ (c.accts rKey = none ∧ metaIsWritable metas rKey = true) := fun ⟨hNone, _⟩ => by
      have hZ := hP.hNoneZero rKey r2 hNe0 hNe1 hNe3 hNe5 hNeM hNone hr2
      have := hLive2.2.1; have : InsOff.size.toNat = 88 := rfl; omega
    exact hP.hUntouched rKey hNe0 hNe1 hNe3 hNe5 hNeM hNotNone
  exact {
    dexConservedPres := fun hCons => by
      rcases hCons with ⟨hVt, d1, v1, hd1, hLiveD1, hMint, hVp, h4, hv1, hInitV, hVm, hVo, hDel, hLe⟩
      have hVUnch : c2.accts df.vaultTokKey = c.accts df.vaultTokKey := by
        have ⟨h0, h1, h3, h5, hM⟩ := (hNotCoreOfPre df.vaultTokKey v1 hv1).2 hInitV.1
        exact hP.hUntouched df.vaultTokKey h0 h1 h3 h5 hM (fun ⟨hN, _⟩ => by rw [hv1] at hN; cases hN)
      by_cases hDexEq : df.dexKey = k0
      · rw [hDexEq] at hd1
        obtain ⟨d2, hd2, hLiveD2, hLt96, hC4Eq⟩ := hP.hPost0 d1 hd1
        have hMint2 : acctDexQuoteMint d2 = df.quoteMintKey := by
          rw [← hMint]; exact hEqBytePk d1 d2 8 (fun b hb => hLt96 (8 + b) (by omega))
        have hVp2 : acctDexVaultPda d2 = df.vaultPdaKey := by
          rw [← hVp]; exact hEqBytePk d1 d2 40 (fun b hb => hLt96 (40 + b) (by omega))
        have hVb2 : acctDexVaultBalance d2 = acctDexVaultBalance d1 :=
          hEqByte64 d1 d2 88 (fun b hb => hLt96 (88 + b) (by omega))
        exact ⟨hVt, d2, v1, by rw [hDexEq]; exact hd2, hLiveD2, hMint2, hVp2, by unfold acctDexFourBuckets at h4 ⊢; rw [hC4Eq, hVb2]; exact h4,
          hVUnch.trans hv1, hInitV, hVm, hVo, hDel, by rw [hVb2]; exact hLe⟩
      · have ⟨hNe1, hNe3⟩ := hNotPflOfPre df.dexKey d1 hd1 (by rw [hLiveD1.2.2]; exact magic_pfl_ne_dex.symm)
        have hNe5 := (hNotCoreOfPre df.dexKey d1 hd1).1 hLiveD1.1
        have hNeM := hNotMktOfPre df.dexKey d1 hd1 (by rw [hLiveD1.2.2]; exact magic_mkt_ne_dex.symm)
        have hDUnch : c2.accts df.dexKey = c.accts df.dexKey :=
          hP.hUntouched df.dexKey hDexEq hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [hd1] at hN; cases hN)
        exact ⟨hVt, d1, v1, hDUnch.trans hd1, hLiveD1, hMint, hVp, h4,
          hVUnch.trans hv1, hInitV, hVm, hVo, hDel, hLe⟩,
    receiptsBoundedPres := fun hAll mKey =>
      SharePool.receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey r2 hr2 hR => by rw [← hInsPostUnch rKey r2 hr2 hR.1]; exact hr2)
        (fun m2 hm2 hLiveM2 => by
          rcases hMktClass mKey m2 hm2 hLiveM2 with ⟨j, rfl⟩ | hUnch
          · rcases hP.hLiveMkts j with ⟨m1, hm1, hLiveM1, _⟩
            obtain ⟨m2', hm2', _, hFroz, _, _⟩ := hP.hPostMkt j m1 hm1
            rw [hm2] at hm2'; cases hm2'
            have hSh : acctMktTotalInsShares m2 = acctMktTotalInsShares m1 :=
              hEqByte64 m1 m2 200 (fun b hb => hFroz (200 + b) (Or.inr (by omega)))
            exact ⟨m1, hm1, hLiveM1, by rw [hSh]; exact Nat.le_refl _⟩
          · exact ⟨m2, hUnch ▸ hm2, hLiveM2, Nat.le_refl _⟩)
        (fun m1 hm1 hM1Kind => by
          rcases hM1Kind with hLiveM1 | hClosedM1
          · by_cases hInM : ∃ j : Fin kCnt, mKey = mkts j
            · rcases hInM with ⟨j, rfl⟩
              obtain ⟨m2, hm2, hLiveM2, _, _, _⟩ := hP.hPostMkt j m1 hm1
              exact ⟨m2, hm2, Or.inl hLiveM2⟩
            · have hNe0 := hNotDexOfPre mKey m1 hm1 (by rw [hLiveM1.2.2]; exact magic_mkt_ne_dex)
              have ⟨hNe1, hNe3⟩ := hNotPflOfPre mKey m1 hm1 (by rw [hLiveM1.2.2]; exact magic_mkt_ne_pfl)
              have hNe5 := (hNotCoreOfPre mKey m1 hm1).1 hLiveM1.1
              have hUnch := hP.hUntouched mKey hNe0 hNe1 hNe3 hNe5 (fun j h => hInM ⟨j, h⟩) (fun ⟨hN, _⟩ => by rw [hm1] at hN; cases hN)
              exact ⟨m1, by rw [hUnch]; exact hm1, Or.inl hLiveM1⟩
          · have hNe0 := hNotDexOfPre mKey m1 hm1 (by rw [hClosedM1.2.2]; exact magic_dex_ne_closed.symm)
            have ⟨hNe1, hNe3⟩ := hNotPflOfPre mKey m1 hm1 (by rw [hClosedM1.2.2]; exact magic_pfl_ne_closed.symm)
            have hNe5 := (hNotCoreOfPre mKey m1 hm1).1 hClosedM1.1
            have hNeM := hNotMktOfPre mKey m1 hm1 (by rw [hClosedM1.2.2]; exact magic_mkt_ne_closed.symm)
            have hUnch := hP.hUntouched mKey hNe0 hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [hm1] at hN; cases hN)
            exact ⟨m1, by rw [hUnch]; exact hm1, Or.inr hClosedM1⟩),
    dirtyKeys := fun k => k = k0 ∨ k = k1 ∨ k = k3 ∨ k = k5 ∨ (∃ j : Fin kCnt, k = mkts j) ∨ (c.accts k = none ∧ metaIsWritable metas k = true),
    untouchedPres := fun k hNot =>
      hP.hUntouched k (fun h => hNot (Or.inl h)) (fun h => hNot (Or.inr (Or.inl h)))
        (fun h => hNot (Or.inr (Or.inr (Or.inl h)))) (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun j h => hNot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h⟩))))))
        (fun h => hNot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      by_cases hEq : df.dexKey = k0
      · rw [hEq] at h1 h2
        obtain ⟨d2, hd2, hLive2, hLt96, _⟩ := hP.hPost0 a1 h1
        rw [h2] at hd2; cases hd2
        exact ⟨hLive2, fun i hi => hLt96 i (by unfold DexBirthFrozenOff at hi; omega)⟩
      · have ⟨hNe1, hNe3⟩ := hNotPflOfPre df.dexKey a1 h1 (by rw [hLive1.2.2]; exact magic_pfl_ne_dex.symm)
        have hNe5 := (hNotCoreOfPre df.dexKey a1 h1).1 hLive1.1
        have hNeM := hNotMktOfPre df.dexKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_dex.symm)
        have hUnch := hP.hUntouched df.dexKey hEq hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
        rw [hUnch, h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩,
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hLive1 hLive2 i hi => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m2, hm2, _, hFroz, _, _⟩ := hP.hPostMkt j a1 h1
        rw [h2] at hm2; cases hm2; exact hFroz i (Or.inl hi)
      · rw [hUnch, h1] at h2; cases h2; rfl,
    closedAbsorbing := fun k a1 h1 hCl => by
      have hNe0 := hNotDexOfPre k a1 h1 (by rw [hCl.2.2]; exact magic_dex_ne_closed.symm)
      have ⟨hNe1, hNe3⟩ := hNotPflOfPre k a1 h1 (by rw [hCl.2.2]; exact magic_pfl_ne_closed.symm)
      have hNe5 := (hNotCoreOfPre k a1 h1).1 hCl.1
      have hNeM := hNotMktOfPre k a1 h1 (by rw [hCl.2.2]; exact magic_mkt_ne_closed.symm)
      have hUnch := hP.hUntouched k hNe0 hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      exact ⟨a1, by rw [hUnch]; exact h1, hCl⟩,
    pflOwnerGated := fun pKey a1 h1 hLive1 hNotSig => by
      by_cases hEq1 : pKey = k1
      · subst hEq1
        rcases hP.hLive1 with ⟨a0, h0, _, _, hOw1⟩; rw [h1] at h0; cases h0
        exact False.elim (hNotSig (hOw1 ▸ hP.hSig2))
      · by_cases hEq3 : pKey = k3
        · subst hEq3
          obtain ⟨a2, ha2, hL2, hD2, hO2, hM2⟩ := hP.hPost3 a1 h1
          exact ⟨a2, ha2, hL2, hO2, hD2, hM2⟩
        · have hNe0 := hNotDexOfPre pKey a1 h1 (by rw [hLive1.2.2]; exact magic_pfl_ne_dex)
          have hNe5 := (hNotCoreOfPre pKey a1 h1).1 hLive1.1
          have hNeM := hNotMktOfPre pKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl.symm)
          have hUnch := hP.hUntouched pKey hNe0 hEq1 hEq3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
          exact ⟨a1, by rw [hUnch]; exact h1, hLive1, rfl, rfl, rfl⟩,
    insOwnerGated := fun rKey a1 h1 hLive1 _ => by
      have hNe0 := hNotDexOfPre rKey a1 h1 (by rw [hLive1.2.2]; exact magic_ins_ne_dex)
      have ⟨hNe1, hNe3⟩ := hNotPflOfPre rKey a1 h1 (by rw [hLive1.2.2]; exact magic_pfl_ne_ins.symm)
      have hNe5 := (hNotCoreOfPre rKey a1 h1).1 hLive1.1
      have hNeM := hNotMktOfPre rKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_ins.symm)
      have hUnch := hP.hUntouched rKey hNe0 hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      exact ⟨a1, by rw [hUnch]; exact h1, hLive1, rfl, rfl, rfl⟩,
    insNavMonotone := fun mKey a1 a2 _ h1 h2 _ hLive2 _ _ => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m2, hm2, _, hFroz, hIns, _⟩ := hP.hPostMkt j a1 h1
        rw [h2] at hm2; cases hm2
        have hSh : acctMktTotalInsShares a2 = acctMktTotalInsShares a1 :=
          hEqByte64 a1 a2 200 (fun b hb => hFroz (200 + b) (Or.inr (by omega)))
        rw [hSh, hIns]; exact Nat.le_refl _
      · rw [hUnch, h1] at h2; cases h2; exact Nat.le_refl _,
    settleRecords := [],
    settleRecordsValid := (fun _ h => nomatch h),
    settleCrossMktIso := (fun _ h => nomatch h),
    mktEvents := mktEvList,
    mktShortfallFromSettle := fun e he => by
      have hMem := List.mem_map.mp he
      rcases hMem with ⟨j, _, rfl⟩
      dsimp only [mktEvAt]; split <;> exact Nat.zero_le _,
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hnb hadl => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, _, hPres⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact (hPres hnb hadl).1
        · rw [hUnch, h1] at h2; cases h2; exact hnb
      · intro h; exact False.elim (hLive2 h),
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 hnb hadl => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, _, hPres⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact (hPres hnb hadl).2.1
        · rw [hUnch, h1] at h2; cases h2; exact hadl
      · intro h; exact False.elim (hLive2 h),
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ hnb hadl => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · have hM := hP.hLiveMkts j
        have hm1Eq : Classical.choose hM = a1 :=
          Option.some.inj ((Classical.choose_spec hM).1.symm.trans h1)
        have hInv : ChainMktNoBankruptcyNoAdl df.percProgId (Classical.choose hM) ∧
            ChainMktAdlProRataInv df.percProgId (Classical.choose hM) := by
          rw [hm1Eq]; exact ⟨hnb, hadl⟩
        refine ⟨mktEvAt j, Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩),
          by dsimp only [mktEvAt]; rw [dite_eq_left_of_eq_true (eq_true hInv)], ?_⟩
        unfold MktValueEvent.valid; dsimp only [mktEvAt]; rw [dite_eq_left_of_eq_true (eq_true hInv)]; dsimp only
        refine ⟨(fun h => nomatch h), ?_⟩
        have hPost := hP.hPostMkt j (Classical.choose hM) (Classical.choose_spec hM).1
        have hm2Eq : Classical.choose hPost = a2 :=
          Option.some.inj ((Classical.choose_spec hPost).1.symm.trans h2)
        have hP4 := ((Classical.choose_spec hPost).2.2.2.2 hInv.1 hInv.2).2.2
        have hId := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP4))
        have hTpp1 := congrArg (fun a => (acctMktTotalPosPnl a).toNat) hm1Eq
        have hRp1 := congrArg (fun a => (acctMktRealizedPool a).toNat) hm1Eq
        have hTpp2 := congrArg (fun a => (acctMktTotalPosPnl a).toNat) hm2Eq
        have hRp2 := congrArg (fun a => (acctMktRealizedPool a).toNat) hm2Eq
        omega
      · rw [hUnch, h1] at h2; cases h2
        exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩,
    pflBoundedEvent := fun u pKey ⟨a1, ha1, hLive1, hDex1, hOwn1⟩ => by
      have hJ0 : Fin kCnt := ⟨0, by have := hP.hkPos; omega⟩
      by_cases hEq1 : pKey = k1
      · subst hEq1
        rcases hP.hLive1 with ⟨a0, h0, _, hD0, hOw0⟩; rw [ha1] at h0; cases h0
        have hk0Eq : k0 = df.dexKey := hD0.symm.trans hDex1
        obtain ⟨a2, ha2, hL2, hD2, hO2, _⟩ := hP.hPost1 a1 ha1
        obtain ⟨m1, hm1, hLm1, hMd1⟩ := hP.hLiveMkts hJ0
        refine ⟨.matcherTrade (mkts hJ0) mode0 bounds0 0 0 0 true,
          hP.hMode0, hP.hBnd0, a1, a2, ha1, ha2, hLive1, hL2, hD2.trans hDex1, hO2.trans hOwn1,
          (fun _ => hOwn1 ▸ hOw0 ▸ hP.hSig2), (fun h => nomatch h), m1, hm1, hLm1, hMd1.trans hk0Eq⟩
      · by_cases hEq3 : pKey = k3
        · subst hEq3
          rcases hP.hLive3 with ⟨a0, h0, _, hD0, hMcNz⟩; rw [ha1] at h0; cases h0
          have hk0Eq : k0 = df.dexKey := hD0.symm.trans hDex1
          obtain ⟨a2, ha2, hL2, hD2, hO2, _⟩ := hP.hPost3 a1 ha1
          obtain ⟨m1, hm1, hLm1, hMd1⟩ := hP.hLiveMkts hJ0
          refine ⟨.matcherTrade (mkts hJ0) mode0 bounds0 0 0 0 false,
            hP.hMode0, hP.hBnd0, a1, a2, ha1, ha2, hLive1, hL2, hD2.trans hDex1, hO2.trans hOwn1,
            (fun h => nomatch h), (fun _ => hMcNz), m1, hm1, hLm1, hMd1.trans hk0Eq⟩
        · have hNe0 := hNotDexOfPre pKey a1 ha1 (by rw [hLive1.2.2]; exact magic_pfl_ne_dex)
          have hNe5 := (hNotCoreOfPre pKey a1 ha1).1 hLive1.1
          have hNeM := hNotMktOfPre pKey a1 ha1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl.symm)
          have hUnch := hP.hUntouched pKey hNe0 hEq1 hEq3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [ha1] at hN; cases hN)
          exact ⟨.noop, a1, a1, ha1, by rw [hUnch]; exact ha1, hLive1, hLive1, hDex1, hOwn1, rfl, rfl, fun _ _ _ _ => rfl⟩
  }

/-- **Op 23 (`handleTradeWithMatcher`) Market Lifecycle Companion**:
    Every live market stays live (each batch market `mkts j` stays live and all other live markets
    are untouched), and `deficitMode = 0` is preserved across all `k` trade iterations. -/
theorem op23_mktLifecycle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
      ¬ isLiveMktAcct df.percProgId a2) ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 →
      ∃ r ∈ (op23_tradeWithMatcher_summary df c metas signers ix hCpi hPol hB hOk).settleRecords,
        r.mktKey = m ∧ 0 < r.shortfall) := by
  obtain ⟨kCnt, k0, k1, k2, k3, k5, mkts, mode0, bounds0, hP⟩ :=
    op23_post_facts df c metas signers ix hCpi hPol hB hOk
  have hMktNe0135 : ∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      m ≠ k0 ∧ m ≠ k1 ∧ m ≠ k3 ∧ m ≠ k5 := fun m a1 h1 hL1 => by
    have hOr : c.acctOrEmpty m = a1 := by unfold Chain.acctOrEmpty; rw [h1]
    refine ⟨fun hEq => by subst hEq; obtain ⟨a0, h0, hL0⟩ := hP.hLive0; rw [h1] at h0; cases h0; exact magic_mkt_ne_dex (hL1.2.2.symm.trans hL0.2.2),
            fun hEq => by subst hEq; obtain ⟨a0, h0, hL0, _⟩ := hP.hLive1; rw [h1] at h0; cases h0; exact magic_mkt_ne_pfl (hL1.2.2.symm.trans hL0.2.2),
            fun hEq => by subst hEq; obtain ⟨a0, h0, hL0, _⟩ := hP.hLive3; rw [h1] at h0; cases h0; exact magic_mkt_ne_pfl (hL1.2.2.symm.trans hL0.2.2),
            fun hEq => by subst hEq; exact hP.hOwn5Pre.1 (by rw [hOr]; exact hL1.1)⟩
  refine ⟨fun m a2 h1 h2 hL2 => ?_, fun m a1 h1 hL1 => ?_, fun m a1 a2 h1 h2 hL1 _ hD1 hD2 => False.elim ?_⟩
  · have hNe0 : m ≠ k0 := fun hEq => by subst hEq; obtain ⟨a0, h0, _⟩ := hP.hLive0; rw [h1] at h0; cases h0
    have hNe1 : m ≠ k1 := fun hEq => by subst hEq; obtain ⟨a0, h0, _⟩ := hP.hLive1; rw [h1] at h0; cases h0
    have hNe3 : m ≠ k3 := fun hEq => by subst hEq; obtain ⟨a0, h0, _⟩ := hP.hLive3; rw [h1] at h0; cases h0
    have hNe5 : m ≠ k5 := fun hEq => by subst hEq; exact (hP.hPost5NotPerc a2 h2).2.1 hL2
    have hNeM : ∀ j : Fin kCnt, m ≠ mkts j := fun j hEq => by subst hEq; obtain ⟨a0, h0, _⟩ := hP.hLiveMkts j; rw [h1] at h0; cases h0
    have hSz := hP.hNoneZero m a2 hNe0 hNe1 hNe3 hNe5 hNeM h1 h2; have := hL2.2.1; rw [hSz] at this; cases this
  · by_cases hIn : ∃ j : Fin kCnt, m = mkts j
    · rcases hIn with ⟨j, rfl⟩
      obtain ⟨m2, hm2, hL2, _⟩ := hP.hPostMkt j a1 h1
      exact ⟨m2, hm2, Or.inl hL2⟩
    · have ⟨hNe0, hNe1, hNe3, hNe5⟩ := hMktNe0135 m a1 h1 hL1
      have hUnch := hP.hUntouched m hNe0 hNe1 hNe3 hNe5 (fun j h => hIn ⟨j, h⟩) (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      exact ⟨a1, hUnch.trans h1, Or.inl hL1⟩
  · by_cases hIn : ∃ j : Fin kCnt, m = mkts j
    · rcases hIn with ⟨j, rfl⟩
      exact hD2 (hP.hMktDef0 j a1 a2 h1 h2 hD1)
    · have ⟨hNe0, hNe1, hNe3, hNe5⟩ := hMktNe0135 m a1 h1 hL1
      have hUnch := hP.hUntouched m hNe0 hNe1 hNe3 hNe5 (fun j h => hIn ⟨j, h⟩) (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)
      rw [hUnch, h1] at h2; cases h2
      exact hD2 hD1

/-! ===========================================================================
    SECTION 8: 0-HYPOTHESIS CONCRETE AGAVE REALLOC + LAMPORT + MRET MATCHER WITNESS
    =========================================================================== -/

private theorem memIsZero32_false_of_not_sys_c {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : ¬ isSystemProgInv mem inv) : memIsZero32 mem inv.progKeyPtr = false := by
  unfold isSystemProgInv at h
  cases hZ : memIsZero32 mem inv.progKeyPtr with
  | false => rfl
  | true => exact absurd hZ h

private theorem splProgMatch_false_of_not_spl_c {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : ¬ isSplTokenV1Inv mem inv) :
    (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
     memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
     memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
     memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
  unfold isSplTokenV1Inv at h
  cases hT : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) with
  | false => rfl
  | true =>
    exfalso; apply h
    simp only [Bool.and_eq_true, beq_iff_eq] at hT
    exact ⟨hT.1.1.1, hT.1.1.2, hT.1.2, hT.2⟩

/-- **Concrete Agave Realloc (+10,240 B) + Lamport (+1) + MRET PropAMM Matcher CPI Handler**:
    Delegates System Program and SPL Token v1 to `defaultCpiHandler`; enforces `cpiPrivilegesValid`;
    for a writable callee-owned `matcherCtx` (`info0`) with `dataLen ≥ 32`:
      1. Mutates `info0.lamportsPtr` by `+1` lamport,
      2. Reallocs `info0` by the maximum Agave increment `+10,240 B` (updating BOTH
         `info0.lamportsPtr + 8` and `info0.infoPtr + 16`),
      3. Writes valid `MRET` header (`MAGIC_MRET`, `status = 0`, `reqSeq = memReadU64 mem (inv.dataPtr + 24)`),
      4. Writes leg 0 quote `(execPrice, fillQty)` at `info0.dataPtr + 16 .. +32`, and
      5. Writes sentinel byte `0xAB` at the exact max realloc boundary `info0.dataPtr + info0.dataLen + 10239`! -/
def agaveReallocLamportMatcherCpi (execPrice fillQty : UInt64) : VerifyCpiHandler := fun mem inv =>
  if memIsZero32 mem inv.progKeyPtr then defaultCpiHandler mem inv
  else if (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
           memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
           memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
           memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) then defaultCpiHandler mem inv
  else if !cpiPrivilegesValid mem inv then (1, mem)
  else
    match inv.infos with
    | info0 :: _ =>
      if cpiMetaAllowsWrite mem inv info0 &&
         memEq32 mem info0.ownerPtr inv.progKeyPtr &&
         decide (32 ≤ info0.dataLen.toNat) &&
         decide (info0.dataPtr.toNat + info0.dataLen.toNat + 10240 < 2 ^ 64) &&
         decide (info0.lamportsPtr.toNat + 16 < 2 ^ 64) &&
         decide (info0.infoPtr.toNat + 24 < 2 ^ 64) &&
         decide ((memReadU64 mem info0.lamportsPtr).toNat + 1 < 2 ^ 64) then
        let newLam := memReadU64 mem info0.lamportsPtr + 1
        let newLen := info0.dataLen + 10240
        let reqSeq := memReadU64 mem (inv.dataPtr + 24)
        let m1 := memWriteU64 mem info0.lamportsPtr newLam
        let m2 := memWriteU64 m1 (info0.lamportsPtr + 8) newLen
        let m3 := memWriteU64 m2 (info0.infoPtr + 16) newLen
        let m4 := memWriteU64 m3 info0.dataPtr MAGIC_MRET.toUInt64
        let m5 := memWriteU64 m4 (info0.dataPtr + 8) reqSeq
        let m6 := memWriteU64 m5 (info0.dataPtr + 16) execPrice
        let m7 := memWriteU64 m6 (info0.dataPtr + 24) fillQty
        let m8 := fun a => if a == info0.dataPtr + info0.dataLen + 10239 then (0xAB : UInt8) else m7 a
        (0, m8)
      else (1, mem)
    | [] => (1, mem)

/-- **0-Hypothesis Theorem**: `agaveReallocLamportMatcherCpi` satisfies Agave-exact
    `LeanSVM.Verify.CpiPolicyAgave progId` for EVERY `progId`, `execPrice`, `fillQty`! -/
theorem agaveReallocLamportMatcherCpi_satisfies_cpiPolicyAgave
    (progId : Pubkey) (execPrice fillQty : UInt64) :
    CpiPolicyAgave progId (agaveReallocLamportMatcherCpi execPrice fillQty) := by
  constructor
  · intro mem inv hSysOrSpl
    unfold agaveReallocLamportMatcherCpi
    rcases hSysOrSpl with hSpl | hSys
    · by_cases hz : memIsZero32 mem inv.progKeyPtr = true
      · simp [hz]
      · have ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
            memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
            memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
            memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = true := by
          unfold isSplTokenV1Inv at hSpl; simp [hSpl]
        simp [hz, ht]
    · unfold isSystemProgInv at hSys; simp [hSys]
  · intro mem mem' inv hNotSpl hNotSys _ hOk
    unfold agaveReallocLamportMatcherCpi at hOk
    simp only [memIsZero32_false_of_not_sys_c hNotSys,
      splProgMatch_false_of_not_spl_c hNotSpl, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hPriv : cpiPrivilegesValid mem inv with
    | false => simp [hPriv] at hOk
    | true =>
      simp only [hPriv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hInfos : inv.infos with
      | nil => rw [hInfos] at hOk; cases hOk
      | cons info0 rest =>
        rw [hInfos] at hOk
        by_cases hCond : (cpiMetaAllowsWrite mem inv info0 &&
            memEq32 mem info0.ownerPtr inv.progKeyPtr &&
            decide (32 ≤ info0.dataLen.toNat) &&
            decide (info0.dataPtr.toNat + info0.dataLen.toNat + 10240 < 2 ^ 64) &&
            decide (info0.lamportsPtr.toNat + 16 < 2 ^ 64) &&
            decide (info0.infoPtr.toNat + 24 < 2 ^ 64) &&
            decide ((memReadU64 mem info0.lamportsPtr).toNat + 1 < 2 ^ 64)) = true
        · simp only [hCond, ↓reduceIte, Prod.mk.injEq] at hOk; obtain ⟨_, rfl⟩ := hOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          obtain ⟨⟨⟨⟨⟨⟨hW0, hO0⟩, hD32⟩, hDNW⟩, hLNW⟩, hINW⟩, _⟩ := hCond
          have hIn0 : info0 ∈ info0 :: rest := List.mem_cons_self
          have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
          have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
          have h24n : (24 : UInt64).toNat = 24 := rfl
          have hL8 : (info0.lamportsPtr + 8).toNat = info0.lamportsPtr.toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hI16 : (info0.infoPtr + 16).toNat = info0.infoPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
          have hD8 : (info0.dataPtr + 8).toNat = info0.dataPtr.toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hD16 : (info0.dataPtr + 16).toNat = info0.dataPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
          have hD24 : (info0.dataPtr + 24).toNat = info0.dataPtr.toNat + 24 := u64_add_toNat_noWrap (by omega)
          have hDBnd : (info0.dataPtr + info0.dataLen + 10239).toNat = info0.dataPtr.toNat + info0.dataLen.toNat + 10239 := by
            have h1 : (info0.dataPtr + info0.dataLen).toNat = info0.dataPtr.toNat + info0.dataLen.toNat := u64_add_toNat_noWrap (by omega)
            rw [u64_add_toNat_noWrap (by rw [h1]; have : (10239 : UInt64).toNat = 10239 := rfl; omega), h1]; rfl
          have hStepFrame : ∀ x : UInt64,
              ¬ inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x →
              ¬ inSpan info0.lamportsPtr 8 x →
              ¬ inSpan (info0.lamportsPtr + 8) 8 x →
              ¬ inSpan (info0.infoPtr + 16) 8 x →
              (fun a => if a == info0.dataPtr + info0.dataLen + 10239 then (0xAB : UInt8) else
                memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64
                  (memWriteU64 (memWriteU64 (memWriteU64 mem info0.lamportsPtr (memReadU64 mem info0.lamportsPtr + 1))
                    (info0.lamportsPtr + 8) (info0.dataLen + 10240))
                    (info0.infoPtr + 16) (info0.dataLen + 10240))
                  info0.dataPtr MAGIC_MRET.toUInt64) (info0.dataPtr + 8) (memReadU64 mem (inv.dataPtr + 24)))
                  (info0.dataPtr + 16) execPrice) (info0.dataPtr + 24) fillQty a) x = mem x := fun x hND hNL hNL8 hNI16 => by
            dsimp only
            have hNeBnd : (x == info0.dataPtr + info0.dataLen + 10239) = false := beq_false_of_ne fun hEq =>
              hND (by unfold inSpanNat; rw [hEq, hDBnd, hMaxInc]; omega)
            rw [hNeBnd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [memWriteU64_outside_u64 _ _ x _ (by omega) (fun h => hND (by unfold inSpan at h; unfold inSpanNat; rw [hD24] at h; omega)),
                memWriteU64_outside_u64 _ _ x _ (by omega) (fun h => hND (by unfold inSpan at h; unfold inSpanNat; rw [hD16] at h; omega)),
                memWriteU64_outside_u64 _ _ x _ (by omega) (fun h => hND (by unfold inSpan at h; unfold inSpanNat; rw [hD8] at h; omega)),
                memWriteU64_outside_u64 _ _ x _ (by omega) (fun h => hND (by unfold inSpan at h; unfold inSpanNat; omega)),
                memWriteU64_outside_u64 _ _ x _ (by omega) hNI16,
                memWriteU64_outside_u64 _ _ x _ (by omega) hNL8,
                memWriteU64_outside_u64 _ _ x _ (by omega) hNL]
          refine ⟨fun x hND hNL hNDL _ => hStepFrame x (hND info0 hIn0 hW0 hO0) (hNL info0 hIn0 hW0)
              (hNDL info0 hIn0 hW0 hO0).2 (hNDL info0 hIn0 hW0 hO0).1,
            fun info _ _ _ hDisjOwn hDisjLam hSameLam => ?_,
            fun hAccLo x hxLt hNI16 => hStepFrame x
              (fun h => by have := (hAccLo info0 hIn0).2.1; unfold inSpanNat at h; omega)
              (fun h => by have := (hAccLo info0 hIn0).1; unfold inSpan at h; omega)
              (fun h => by have := (hAccLo info0 hIn0).1; unfold inSpan at h; rw [hL8] at h; omega)
              (hNI16 info0 hIn0 hW0 hO0)⟩
          have hNeLam : info0.lamportsPtr ≠ info.lamportsPtr := fun hEq => by
            have := hSameLam info0 hIn0 hW0 hEq; rw [hO0] at this; cases this
          have hBytes : ∀ k : Nat, k < 8 →
              (fun a => if a == info0.dataPtr + info0.dataLen + 10239 then (0xAB : UInt8) else
                memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64
                  (memWriteU64 (memWriteU64 (memWriteU64 mem info0.lamportsPtr (memReadU64 mem info0.lamportsPtr + 1))
                    (info0.lamportsPtr + 8) (info0.dataLen + 10240))
                    (info0.infoPtr + 16) (info0.dataLen + 10240))
                  info0.dataPtr MAGIC_MRET.toUInt64) (info0.dataPtr + 8) (memReadU64 mem (inv.dataPtr + 24)))
                  (info0.dataPtr + 16) execPrice) (info0.dataPtr + 24) fillQty a) (info.lamportsPtr + UInt64.ofNat k) =
                mem (info.lamportsPtr + UInt64.ofNat k) := fun k hk =>
            hStepFrame _ (hDisjOwn info0 hIn0 hW0 hO0 k hk).1 (hDisjLam info0 hIn0 hW0 hNeLam k hk)
              (hDisjOwn info0 hIn0 hW0 hO0 k hk).2.2.1 (hDisjOwn info0 hIn0 hW0 hO0 k hk).2.1
          have hEqLam : memReadU64 (fun a => if a == info0.dataPtr + info0.dataLen + 10239 then (0xAB : UInt8) else
              memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64
                (memWriteU64 (memWriteU64 (memWriteU64 mem info0.lamportsPtr (memReadU64 mem info0.lamportsPtr + 1))
                  (info0.lamportsPtr + 8) (info0.dataLen + 10240))
                  (info0.infoPtr + 16) (info0.dataLen + 10240))
                info0.dataPtr MAGIC_MRET.toUInt64) (info0.dataPtr + 8) (memReadU64 mem (inv.dataPtr + 24)))
                (info0.dataPtr + 16) execPrice) (info0.dataPtr + 24) fillQty a) info.lamportsPtr =
              memReadU64 mem info.lamportsPtr :=
            memReadU64_eq_of_mem_eq_span hBytes
          rw [hEqLam]
          exact Nat.le_refl _
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- **0-Hypothesis Concrete Succeeding Agave Realloc + Lamport + MRET Matcher Witness**:
    Instantiates a concrete non-overlapping CPI invocation where `agaveReallocLamportMatcherCpi`
    satisfies `CpiPolicyAgave`, returns `ret = 0`, mutates `matcherCtx` lamports (`5000 → 5001`),
    reallocs `matcherCtx` by the full `+10,240 B` Agave limit (`64 → 10,304` in BOTH serialized
    header and `SolAccountInfo.data_len`), writes `0xAB` to the max realloc boundary byte, AND
    passes BOTH `Program.validateMatcherHeader` and `Program.validateMatcherLeg`! -/
theorem concrete_succeeding_agave_matcher_witness :
    let progId : Pubkey := ⟨0xAAA1, 0, 0, 0⟩
    let handler := agaveReallocLamportMatcherCpi 1000000 100
    let progKeyPtr : Ptr := 0x400000100
    let metaPtr    : Ptr := 0x200000100
    let infoPtr    : Ptr := 0x200000200
    let ixDataPtr  : Ptr := 0x200000300
    let keyPtr     : Ptr := 0x400001008
    let ownerPtr   : Ptr := 0x400001028
    let lamPtr     : Ptr := 0x400001048
    let dataPtr    : Ptr := 0x400001058
    let info0 : CpiAccountInfo :=
      { infoPtr := infoPtr, keyPtr := keyPtr, lamportsPtr := lamPtr,
        dataLen := 64, dataPtr := dataPtr, ownerPtr := ownerPtr,
        isSigner := false, isWritable := true }
    let inv : CpiInvocation :=
      { progKeyPtr := progKeyPtr, metasPtr := metaPtr, metasLen := 1,
        dataPtr := ixDataPtr, dataLen := 80, infos := [info0],
        seedsPtr := 0, seedsLen := 0, callerProgramId := pubkeyToBytes progId, txDataAllocated := 0 }
    let mem0 : UInt64 → UInt8 :=
      let m1 := memWriteU64 (fun _ => 0) progKeyPtr 0x1111111111111111
      let m2 := memWriteU64 m1 ownerPtr 0x1111111111111111
      let m3 := memWriteU64 m2 keyPtr 0x2222222222222222
      let m4 := memWriteU64 m3 metaPtr keyPtr
      let m5 := fun a => if a == metaPtr + 8 then (1 : UInt8) else m4 a
      let m6 := memWriteU64 m5 lamPtr 5000
      let m7 := memWriteU64 m6 (lamPtr + 8) 64
      let m8 := memWriteU64 m7 (infoPtr + 16) 64
      memWriteU64 m8 (ixDataPtr + 24) 42
    let res := handler mem0 inv
    let sPost : SvmState := { SvmState.empty with mem := res.2 }
    CpiPolicyAgave progId handler ∧
    res.1 = 0 ∧
    memReadU64 res.2 lamPtr = 5001 ∧
    memReadU64 res.2 (lamPtr + 8) = 10304 ∧
    memReadU64 res.2 (infoPtr + 16) = 10304 ∧
    res.2 (dataPtr + 64 + 10239) = 0xAB ∧
    Program.validateMatcherHeader dataPtr 42 sPost = .ok () sPost ∧
    Program.validateMatcherLeg (dataPtr + 16) 500 1500000 1 sPost = .ok (1000000, 100) sPost := by
  dsimp only
  refine ⟨agaveReallocLamportMatcherCpi_satisfies_cpiPolicyAgave ⟨0xAAA1, 0, 0, 0⟩ 1000000 100,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.HandlerFramesC
