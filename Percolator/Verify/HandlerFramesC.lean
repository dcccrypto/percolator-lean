/-
  Percolator.Verify.HandlerFramesC
  Unified `Spec.ChainStepSummary` handler proofs for:
    - Dead opcodes (`1, 3, 15, 20, ≥ 24`): `deadOp_dispatch_never_ok`, `deadOp_dispatch_summary`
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

private theorem serializeTxWithCpi_readU8 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU8 p = (serializeTx c metas signers ix progId).readU8 p := by
  simp [SvmState.readU8, serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readU16 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU16 p = (serializeTx c metas signers ix progId).readU16 p := by
  simp [SvmState.readU16, serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readU32 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU32 p = (serializeTx c metas signers ix progId).readU32 p := by
  simp [SvmState.readU32, serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readU64 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c metas signers ix progId hCpi).readU64 p = (serializeTx c metas signers ix progId).readU64 p := by
  simp [SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_readPubkey (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (p : Ptr) :
    readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) p = readPubkey (serializeTx c metas signers ix progId) p := by
  simp [readPubkey, SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]

private theorem serializeTxWithCpi_accOwner (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (acc : AccountView) :
    accOwner (serializeTxWithCpi c metas signers ix progId hCpi) acc = accOwner (serializeTx c metas signers ix progId) acc :=
  serializeTxWithCpi_readPubkey c metas signers ix progId hCpi (AccountView.ownerPtr acc)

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
      rw [u64_add_assoc]; congr 1
      cases k with
      | zero => rfl
      | succ k => cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with | zero => rfl | succ _ => omega
    rw [he]; exact h (4 + k) (by omega)
  unfold SvmState.readU64; rw [hLo, hHi]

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
  unfold inSpan at hx; rw [hOff] at hx; unfold inSlotFull inSpanNat; omega

private theorem lamports_inSlotFull {p : Ptr} {sz : Nat} {x : UInt64}
    (hNW : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hx : inSpan (p + 72) 8 x) :
    inSlotFull p sz x := by
  have h72 : (p + 72).toNat = p.toNat + 72 := u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)
  unfold inSpan at hx; rw [h72] at hx; have : (8 : UInt64).toNat = 8 := rfl; unfold inSlotFull inSpanNat; omega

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
private theorem magic_mkt_ne_closed : MAGIC_MARKET ≠ MAGIC_CLOSED := by decide
private theorem magic_pfl_ne_dex : MAGIC_PORTFOLIO ≠ MAGIC_DEX := by decide
private theorem magic_pfl_ne_closed : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED := by decide
private theorem magic_dex_ne_closed : MAGIC_DEX ≠ MAGIC_CLOSED := by decide
private theorem magic_mret_ne_dex : MAGIC_MRET ≠ MAGIC_DEX := by decide
private theorem magic_mret_ne_mkt : MAGIC_MRET ≠ MAGIC_MARKET := by decide
private theorem magic_mret_ne_pfl : MAGIC_MRET ≠ MAGIC_PORTFOLIO := by decide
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
  cases hSome : c.accts (metas[j]'hj).key with
  | none =>
    exfalso; have : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by
      unfold Chain.acctOrEmpty; rw [hSome]; rfl
    omega
  | some a =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hSome]
    have hOwnEq : a.owner = progId := by
      rw [serializeTxWithCpi_accOwner] at hOwn; unfold accOwner at hOwn; rw [hI.2.2.2.2.1, hOr] at hOwn; exact hOwn
    have hMagEq : acctMagic a = magic := by
      have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hSz]; omega)
      rw [hOr] at hR; rw [serializeTxWithCpi_readU32] at hMag; exact hR.symm.trans hMag
    exact ⟨a, rfl, hOwnEq, by rw [← hOr, hSz], hMagEq⟩

/-- Shared invariant lift when a `Market` account's core risk/oracle/fronting/NAV bytes are
    preserved (e.g. Op 18 only mutating byte `4`, Op 21 only mutating `[304..312)`, or Op 19 `data` eq). -/
private theorem mkt_coreBytes_eq_invs {progId : Pubkey} {m1 m2 : ChainAcct}
    (hB : ∀ i : Nat, i ≠ 4 → (i < 304 ∨ 312 ≤ i) → byteArrayRead m2.data i = byteArrayRead m1.data i) :
    acctMagic m2 = acctMagic m1 ∧
    acctMktDeficitMode m2 = acctMktDeficitMode m1 ∧
    acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1 ∧
    acctMktMarkPrice m2 = acctMktMarkPrice m1 ∧
    acctMktKLong m2 = acctMktKLong m1 ∧
    acctMktKShort m2 = acctMktKShort m1 ∧
    acctMktInsurance m2 = acctMktInsurance m1 ∧
    acctMktInsFronted m2 = acctMktInsFronted m1 ∧
    (isLiveMktAcct progId m1 → ChainMktNoBankruptcyNoAdl progId m1 → ChainMktNoBankruptcyNoAdl progId m2) ∧
    (isLiveMktAcct progId m1 → ChainMktAdlProRataInv progId m1 → ChainMktAdlProRataInv progId m2) ∧
    (isLiveMktAcct progId m1 → ChainMktMaxFrontValid progId m1 → ChainMktMaxFrontValid progId m2) ∧
    (∀ mKey, (MktValueEvent.zero mKey).valid m1 m2) := by
  have hMag : acctMagic m2 = acctMagic m1 := Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB (0 + j) (by omega) (Or.inl (by omega))
  have hDef : acctMktDeficitMode m2 = acctMktDeficitMode m1 := hB 5 (by decide) (Or.inl (by decide))
  have hMaxF : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1 := Spec.byteArrayReadU16_eq_of_bytes fun j hj => hB (6 + j) (by omega) (Or.inl (by omega))
  have hMp : acctMktMarkPrice m2 = acctMktMarkPrice m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (80 + j) (by omega) (Or.inl (by omega))
  have hRp : acctMktRealizedPool m2 = acctMktRealizedPool m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (176 + j) (by omega) (Or.inl (by omega))
  have hIns : acctMktInsurance m2 = acctMktInsurance m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (184 + j) (by omega) (Or.inl (by omega))
  have hTpp : acctMktTotalPosPnl m2 = acctMktTotalPosPnl m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (192 + j) (by omega) (Or.inl (by omega))
  have hOiL : acctMktOiLong m2 = acctMktOiLong m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (208 + j) (by omega) (Or.inl (by omega))
  have hOiS : acctMktOiShort m2 = acctMktOiShort m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (216 + j) (by omega) (Or.inl (by omega))
  have hRbL : acctMktRawBasisLong m2 = acctMktRawBasisLong m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (224 + j) (by omega) (Or.inl (by omega))
  have hRbS : acctMktRawBasisShort m2 = acctMktRawBasisShort m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (232 + j) (by omega) (Or.inl (by omega))
  have hAdlL : acctMktAdlLong m2 = acctMktAdlLong m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (240 + j) (by omega) (Or.inl (by omega))
  have hAdlS : acctMktAdlShort m2 = acctMktAdlShort m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (248 + j) (by omega) (Or.inl (by omega))
  have hKL : acctMktKLong m2 = acctMktKLong m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (256 + j) (by omega) (Or.inl (by omega))
  have hKS : acctMktKShort m2 = acctMktKShort m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (264 + j) (by omega) (Or.inl (by omega))
  have hFr : acctMktInsFronted m2 = acctMktInsFronted m1 := Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (360 + j) (by omega) (Or.inr (by omega))
  refine ⟨hMag, hDef, hMaxF, hMp, hKL, hKS, hIns, hFr,
    fun hL1 hNb _ => by rw [hDef, hOiL, hRbL, hOiS, hRbS, hAdlL, hAdlS]; exact hNb hL1,
    fun hL1 hAdl _ => by rw [hOiL, hRbL, hOiS, hRbS, hAdlL, hAdlS]; exact hAdl hL1,
    fun hL1 hMF _ => by rw [hMaxF, hFr]; exact hMF hL1,
    fun mKey => by
      unfold MktValueEvent.valid MktValueEvent.zero AdlScaleBound; dsimp only
      rw [hTpp, hRp, hFr, hOiL, hRbL, hAdlL, hOiS, hRbS, hAdlS]
      exact ⟨(fun h => by cases h), by omega, id,
        fun h => h.elim (fun hL => absurd rfl hL) (fun hS => absurd rfl hS),
        fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩⟩

/-- Shared pot-mutex lift when a `Market` account's `realizedPool` (`[176..184)`) and
    `insFronted` (`[360..368)`) bytes are preserved (Ops 18, 19, 21). -/
private theorem mkt_coreBytes_eq_potMutex {progId : Pubkey} {m1 m2 : ChainAcct}
    (hB : ∀ i : Nat, i ≠ 4 → (i < 304 ∨ 312 ≤ i) → byteArrayRead m2.data i = byteArrayRead m1.data i)
    (hL1 : isLiveMktAcct progId m1) :
    ChainMktPotMutex progId m1 → ChainMktPotMutex progId m2 :=
  chainMktPotMutex_of_unchanged hL1
    (Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (176 + j) (by omega) (Or.inl (by omega)))
    (Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB (360 + j) (by omega) (Or.inr (by omega)))

/-! ===========================================================================
    SECTION 2: DEAD-OPCODE REJECTION & SUMMARY (`1, 3, 15, 20, ≥ 24`)
    =========================================================================== -/

/-- Dead opcodes (`1, 3, 15, 20, ≥ 24`) unconditionally fail on `serializeTxWithCpi`. -/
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

/-- Vacuous `ChainStepSummary` for deleted / dead opcodes (`1, 3, 15, 20, ≥ 24`). -/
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
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hLenPos : 0 < metas.length := by
    unfold Program.handleTombstoneMarket at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hParse, _⟩
    have := (hv.parseStrict1_ok hParse).2.1; omega
  let k0 := (metas[0]'hLenPos).key
  have hCore :
      (∃ m0, c.accts k0 = some m0 ∧ m0.owner = df.percProgId ∧ m0.data.size = MktOff.size.toNat ∧ acctMagic m0 = MAGIC_MARKET) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false →
          (metas[i]'hi).key = k0 → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ mAcct, c.accts k0 = some mAcct →
        ∃ mAcct', (commitTx c metas signers sPost).accts k0 = some mAcct' ∧
          mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧ mAcct'.executable = mAcct.executable ∧
          (∀ i : Nat, i ≠ MktOff.status.toNat → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i)) := by
    unfold Program.handleTombstoneMarket at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨⟨mkt, _, progId⟩, s1, hParse, k1⟩
    obtain ⟨hs1, hLen1, rfl, _, rfl, hnd0⟩ := hv.parseStrict1_ok hParse; subst hs1
    rcases (bind_ok_iff ..).mp k1 with ⟨_, s2, hW, k2⟩; rcases (prog_requireWritable_ok_iff ..).mp hW with ⟨hWrtByte, hs2⟩; subst hs2
    rcases (bind_ok_iff ..).mp k2 with ⟨_, s3, hCM, k3⟩; have hs3 := ((prog_checkOwnedMagic_ok_iff ..).mp hCM).2.2.2; subst hs3
    have ⟨_, k5⟩ := bind_require_ok (bind_loadU8_ok k3)
    have k6 := bind_loadU64_ok k5; have k7 := bind_loadU64_ok k6
    have k8 := bind_loadU64_ok k7; have k9 := bind_loadU64_ok k8
    have k10 := bind_loadU64_ok k9; have k11 := bind_loadU64_ok k10
    have k12 := bind_loadU64_ok k11; have k13 := bind_loadU64_ok k12
    have k14 := bind_loadU64_ok k13; have k15 := bind_loadU64_ok k14
    have ⟨_, k16⟩ := bind_require_ok k15
    rw [storeU8_ok_iff] at k16
    obtain ⟨m0, hm0, hOwn0, hSz0, hMag0, _, _, _, _⟩ :=
      Spec.requireOwnedMagicAcct_ok (serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi) hB hLenPos hnd0 (by decide) hCM
    have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hLenPos hnd0 (by rw [serializeTxWithCpi_readU8] at hWrtByte; exact hWrtByte)
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB hLenPos hnd0
    have hMktSz : (c.acctOrEmpty k0).data.size = MktOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hm0]; exact hSz0
    have hMemEq : ∀ x : UInt64, x ≠ AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hne => by
      rw [k16, mem_writeU8_ne _ _ x _ hne, serializeTxWithCpi_mem]
    refine ⟨⟨m0, hm0, hOwn0, hSz0, hMag0⟩,
      fun x _ hDisj => hMemEq x fun hEq => hDisj 0 hLenPos hnd0 rfl (by
        rw [hEq]; exact dataField_inSlotFull hI0.2.1 (w := 1) (by rw [hMktSz]; decide) ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩),
      fun mAcct hOld => ?_⟩
    have hOr : c.acctOrEmpty k0 = mAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNW0 := hI0.2.1; rw [hOr] at hNW0
    have hSzM : mAcct.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMktSz
    have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hSt4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 92 := by
      have : MktOff.size.toNat = 400 := rfl; rw [u64_add_toNat_noWrap (by rw [hPD]; have : MktOff.status.toNat = 4 := rfl; omega), hPD]; rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl; have h80n : (80 : UInt64).toNat = 80 := rfl
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40) (by omega)
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80) (by omega)
    obtain ⟨mAcct', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 mAcct hB hOld 0 hLenPos rfl hnd0 hWrt0
        (fun x hx => hMemEq x fun hEq => by rw [hEq] at hx; unfold inSpanNat at hx; rw [h40, hSt4] at hx; omega)
        (fun x hx => hMemEq x fun hEq => by rw [hEq] at hx; unfold inSpanNat at hx; rw [h80, hSt4] at hx; omega)
    refine ⟨mAcct', hCommit, hOwn', hSz', hExec', fun i hiNe => ?_⟩
    by_cases hi : i < mAcct.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), hPD]
      rw [hMemEq _ (fun hEq => hiNe (by have := congrArg UInt64.toNat hEq; rw [hAi, hSt4] at this; have : MktOff.status.toNat = 4 := rfl; omega))]
      have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rwa [hOr] at hb
    · unfold byteArrayRead; have hi' : ¬ (i < mAcct'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  have hLive0 := hCore.1; have hMemDirty := hCore.2.1; have hMktPost := hCore.2.2
  have hOtherSome : ∀ k a, k ≠ k0 → c.accts k = some a → (commitTx c metas signers sPost).accts k = some a :=
    fun k a hne hOld => commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hne hOld
  have hOtherNoneSz0 : ∀ k a', k ≠ k0 → c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 :=
    fun k a' hne hNone hPost => (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hne hNone hPost).1
  have hNeOfMagic : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_MARKET → k ≠ k0 := fun k a hk hmag hEq => by
    subst hEq; obtain ⟨m0, hm0, _, _, hMag0⟩ := hLive0; rw [hm0] at hk; cases hk; exact hmag hMag0
  have hNeOfOwner : ∀ k a, c.accts k = some a → a.owner ≠ df.percProgId → k ≠ k0 := fun k a hk hown hEq => by
    subst hEq; obtain ⟨m0, hm0, hOwn0, _, _⟩ := hLive0; rw [hm0] at hk; cases hk; exact hown hOwn0
  refine ⟨
  { dexConservedPres := fun ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩ =>
      ⟨hVt, d, v, hOtherSome _ d (hNeOfMagic _ d hd (by rw [hlive.2.2]; exact Ne.symm magic_mkt_ne_dex)) hd, hlive, hm, hp, h4,
        hOtherSome _ v (hNeOfOwner _ v hv' (not_owned_by_of_isInitSplTokenV1 df.percProgNeSpl hinit)) hv', hinit, hvm, hvo, hdel, hle⟩
    dirtyKeys := dirtyKeysWithNew c metas (· = k0)
    untouchedPres := fun k hk => commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hk
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      rw [hOtherSome _ a1 (hNeOfMagic _ a1 h1 (by rw [hLive1.2.2]; exact Ne.symm magic_mkt_ne_dex)) h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ _ i hF => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        exact hB4 i (by unfold MktBirthFrozenOff at hF; have : MktOff.status.toNat = 4 := rfl; omega)
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; rfl
    closedAbsorbing := fun k a1 h1 hCl =>
      ⟨a1, hOtherSome k a1 (hNeOfMagic k a1 h1 (by rw [hCl.2.2]; exact Ne.symm magic_mkt_ne_closed)) h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive _ =>
      ⟨a1, hOtherSome pKey a1 (hNeOfMagic pKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)) h1, hLive, rfl, rfl, rfl⟩
    mktMaxFrontPres := fun mKey a1 a2 h1 h2 hMF hLive2 => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact hF.2.2.2.2.2.2.2.2.2.2.1 ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩ hMF hLive2
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hMF hLive2
    mktPotMutexPres := fun mKey a1 a2 h1 h2 hPM hLive2 => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact mkt_coreBytes_eq_potMutex (fun i hi _ => hB4 i hi)
          ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩ hPM hLive2
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hPM hLive2
    mktInsStep := fun mKey a1 a2 h1 h2 _ => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact mktInsStepLaw_of_unchanged hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact mktInsStepLaw_of_unchanged rfl rfl
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 _ _ => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost m1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1⟩
      · rw [hOtherSome mKey m1 hEq h1] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact hF.2.2.2.2.2.2.2.2.1 ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩ hNb hLive2
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', hOwn', hSz', _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        have hF := mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)
        exact hF.2.2.2.2.2.2.2.2.2.1 ⟨hOwn'.symm.trans hLive2.1, hSz'.symm.trans hLive2.2.1, hF.1.symm.trans hLive2.2.2⟩ hAdl hLive2
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 _ _ _ _ _ _ => by
      by_cases hEq : mKey = k0
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        exact ⟨MktValueEvent.zero k0, Or.inr rfl, rfl, (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)).2.2.2.2.2.2.2.2.2.2.2 k0⟩
      · rw [hOtherSome mKey a1 hEq h1] at h2; cases h2; exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey ⟨a1, h1, hLive, hDex, hOwn⟩ =>
      ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 (hNeOfMagic pKey a1 h1 (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)) h1,
        hLive, hLive, hDex, hOwn, rfl, rfl, allLegsBytesEq_refl a1⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      by_cases hEq : m = k0
      · subst hEq; obtain ⟨m0, hm0, _⟩ := hLive0; rw [h1] at hm0; cases hm0
      · have := hL2.2.1; rw [hOtherNoneSz0 m a2 hEq h1 h2] at this; cases this),
     fun m a1 h1 hL1 => by
      by_cases hEq : m = k0
      · subst hEq; obtain ⟨a2, h2, hOwn2, hSz2, _, hB4⟩ := hMktPost a1 h1
        exact ⟨a2, h2, Or.inl ⟨hOwn2.trans hL1.1, hSz2.trans hL1.2.1, (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)).1.trans hL1.2.2⟩⟩
      · exact ⟨a1, hOtherSome m a1 hEq h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 _ _ hD1 hD2 => by
      by_cases hEq : m = k0
      · subst hEq; obtain ⟨a2', h2', _, _, _, hB4⟩ := hMktPost a1 h1; rw [h2'] at h2; cases h2
        exact hD2 ((mkt_coreBytes_eq_invs (progId := df.percProgId) (fun i hi _ => hB4 i hi)).2.1.trans hD1)
      · rw [hOtherSome m a1 hEq h1] at h2; cases h2; exact hD2 hD1⟩⟩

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

private def op19_bundle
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
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hM3 : 3 ≤ metas.length := by
    unfold Program.handleCloseAccount at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hP, _⟩
    have := (hv.parse3_ok hP).2.1; omega
  let k0 := (metas[0]'(by omega)).key
  let k1 := (metas[1]'(by omega)).key
  let k2 := (metas[2]'(by omega)).key
  have hCore :
      (k1 ∈ signers) ∧
      (∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId ∧ 4 ≤ a0.data.size ∧
        ((isLivePflAcct df.percProgId a0 ∧ acctPflOwner a0 = k1 ∧
          acctPflCapital a0 = 0 ∧ acctPflTotalLockedMm a0 = 0 ∧ acctPflLegCount a0 = 0) ∨
         (isLiveMktAcct df.percProgId a0 ∧ acctMktStatus a0 = STATUS_TOMBSTONED))) ∧
      (∃ a0', (commitTx c metas signers sPost).accts k0 = some a0' ∧ isClosedAcct df.percProgId a0') ∧
      (∀ k a, k ≠ k0 → c.accts k = some a →
        ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
          a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable) ∧
      (∀ k a', k ≠ k0 → c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false →
          ((metas[i]'hi).key = k0 ∨ (metas[i]'hi).key = k1 ∨ (metas[i]'hi).key = k2) →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
    let sPre := serializeTxWithCpi c metas signers ix df.percProgId hCpi
    unfold Program.handleCloseAccount at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨⟨acc, auth, destRaw, ixSlice, progId⟩, s1, hParse, k1'⟩
    obtain ⟨hs1, h3, rfl, rfl, rfl, _, rfl⟩ := hv.parse3_ok hParse; subst hs1
    rcases (bind_ok_iff ..).mp k1' with ⟨_, s2, hND0, k2'⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND0 with ⟨hM0, rfl⟩
    rcases (bind_ok_iff ..).mp k2' with ⟨_, s3, hND1, k3⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND1 with ⟨hM1, rfl⟩
    have hnd0 := nonDup_of_marker_on_validInput hv (by omega) hM0
    have hnd1 := nonDup_of_marker_on_validInput hv (by omega) hM1
    rcases (bind_ok_iff ..).mp k3 with ⟨dest, s4, hRes, k4⟩
    obtain ⟨hs4, destIdx, hDestLt, hDestCases, rfl, hndD⟩ := hv.resolveDup_slot_ok (k := 2) (prev := 1) (by omega) (by omega) hnd1 hRes; subst hs4
    rcases (bind_ok_iff ..).mp k4 with ⟨_, s5, hSig, k5⟩; rcases (prog_requireSigner_ok_iff ..).mp hSig with ⟨hSigB, rfl⟩
    rcases (bind_ok_iff ..).mp k5 with ⟨_, s6, hWA, k6⟩; rcases (prog_requireWritable_ok_iff ..).mp hWA with ⟨hWAB, rfl⟩
    rcases (bind_ok_iff ..).mp k6 with ⟨_, s7, hWD, k7⟩; rcases (prog_requireWritable_ok_iff ..).mp hWD with ⟨_, rfl⟩
    rcases (bind_ok_iff ..).mp k7 with ⟨_, s8, hNe, k8⟩; rcases (prog_requireKeyNe_ok_iff ..).mp hNe with ⟨_, rfl⟩
    rcases (bind_ok_iff ..).mp k8 with ⟨_, s9, hOw, k9⟩; rcases (prog_requireKeyEq_ok_iff ..).mp hOw with ⟨hOwnRaw, rfl⟩
    rcases (bind_ok_iff ..).mp k9 with ⟨dlen, s10, hDlen, k10⟩
    unfold AccountView.dataLen at hDlen; rcases (rawLoadU64_ok_iff ..).mp hDlen with ⟨rfl, rfl⟩
    have k11 := bind_loadU32_ok k10
    have hDestLtM : destIdx < metas.length := by omega
    have hDestNe0 : destIdx ≠ 0 := by rcases hDestCases with h | h <;> omega
    have hBr : ∃ closeWords : UInt64,
        closeWords.toNat * 8 = (sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat ∧
        ((sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_PORTFOLIO ∧
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = PflOff.size ∧
          readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) =
            readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.owner) ∧
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.capital) = 0 ∧
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.totalLockedMm) = 0 ∧
          sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.legCount) = 0) ∨
         (sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_MARKET ∧
          sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = MktOff.size ∧
          sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.status) = STATUS_TOMBSTONED)) ∧
        (do Program.zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 closeWords
            storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 MAGIC_CLOSED
            let accLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
            let destLam ← AccountView.lamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx)
            AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (← checkedAdd64 destLam accLam)
            AccountView.setLamports (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 0) sPre = .ok () sPost := by
      by_cases hP : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_PORTFOLIO
      · have hPt : ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr hP
        simp only [hPt, ↓reduceIte] at k11
        have ⟨hSzP, k12⟩ := bind_require_ok k11; have hSzEq := beq_iff_eq.mp hSzP
        rcases (bind_ok_iff ..).mp k12 with ⟨_, _, hO, k13⟩; rcases (prog_requireKeyEq_ok_iff ..).mp hO with ⟨hOE, rfl⟩
        have k14 := bind_loadU64_ok k13; have k15 := bind_loadU64_ok k14; have k16 := bind_loadU8_ok k15
        have k17 := bind_loadU64_ok k16; have k18 := bind_loadU64_ok k17
        have ⟨hZs, k19⟩ := bind_require_ok k18
        rcases (bind_ok_iff ..).mp k19 with ⟨_, _, hCw, kTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hZs
        exact ⟨PflOff.size >>> 3, by rw [hSzEq]; decide, Or.inl ⟨hP, hSzEq, hOE, hZs.1.1.1.1, hZs.1.1.1.2, hZs.1.1.2⟩, kTail⟩
      · have hPf : ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_PORTFOLIO) = false := beq_eq_false_iff_ne.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at k11
        by_cases hM : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_MARKET
        · have hMt : ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = true := beq_iff_eq.mpr hM
          simp only [hMt, ↓reduceIte] at k11
          have ⟨hSzM, k12⟩ := bind_require_ok k11; have hSzEq := beq_iff_eq.mp hSzM
          have ⟨hSt, k14⟩ := bind_require_ok (bind_loadU8_ok k12)
          rcases (bind_ok_iff ..).mp k14 with ⟨_, _, hCw, kTail⟩; rw [pure_ok_iff] at hCw; rcases hCw with ⟨rfl, rfl⟩
          exact ⟨MktOff.size >>> 3, by rw [hSzEq]; decide, Or.inr ⟨hM, hSzEq, beq_iff_eq.mp hSt⟩, kTail⟩
        · have hMf : ((serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) == MAGIC_MARKET) = false := beq_eq_false_iff_ne.mpr hM
          simp only [hMf, Bool.false_eq_true, ↓reduceIte] at k11; cases k11
    rcases hBr with ⟨closeWords, hWordsEq, hKind, kTail⟩
    rcases (bind_ok_iff ..).mp kTail with ⟨_, sZ, hZero, kT1⟩
    rcases (bind_ok_iff ..).mp kT1 with ⟨_, sM, hMagW, kT2⟩; rw [storeU32_ok_iff] at hMagW; subst sM
    rcases (bind_ok_iff ..).mp kT2 with ⟨_, _, hL1, kT3⟩; unfold AccountView.lamports at hL1; rcases (rawLoadU64_ok_iff ..).mp hL1 with ⟨rfl, rfl⟩
    rcases (bind_ok_iff ..).mp kT3 with ⟨_, _, hL2, kT4⟩; unfold AccountView.lamports at hL2; rcases (rawLoadU64_ok_iff ..).mp hL2 with ⟨rfl, rfl⟩
    rcases (bind_ok_iff ..).mp kT4 with ⟨_, _, hAdd, kT5⟩; rcases (checkedAdd64_ok_iff ..).mp hAdd with ⟨_, rfl, _, rfl⟩
    rcases (bind_ok_iff ..).mp kT5 with ⟨_, sL4, hSL4, kT6⟩; unfold AccountView.setLamports at hSL4; rw [rawStoreU64_ok_iff] at hSL4; subst sL4
    unfold AccountView.setLamports at kT6; rw [rawStoreU64_ok_iff] at kT6
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
    have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hDestLtM hndD
    have hNW0 := hI0.2.1; have hNWD := hID.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hDlenNat : (sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty (metas[0]'(by omega)).key).data.size :=
      (dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hnd0 rfl).symm
    have hOwn0 : accOwner sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) = df.percProgId :=
      hOwnRaw.trans (by rw [serializeTxWithCpi_readPubkey]; exact serializeTx_progId_eq c metas signers ix df.percProgId hB)
    have hAuthSig : k1 ∈ signers := hI1.2.2.2.2.2.2.2.1.mp (by rw [serializeTxWithCpi_readU8] at hSigB; exact hSigB)
    have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (by rw [serializeTxWithCpi_readU8] at hWAB; exact hWAB)
    have hAccPre : ∃ a0, c.accts k0 = some a0 ∧ a0.owner = df.percProgId ∧ 4 ≤ a0.data.size ∧
        ((isLivePflAcct df.percProgId a0 ∧ acctPflOwner a0 = k1 ∧ acctPflCapital a0 = 0 ∧ acctPflTotalLockedMm a0 = 0 ∧ acctPflLegCount a0 = 0) ∨
         (isLiveMktAcct df.percProgId a0 ∧ acctMktStatus a0 = STATUS_TOMBSTONED)) := by
      rcases hKind with ⟨hM, hL, hOwnP, hCap0, hLck0, hLeg0⟩ | ⟨hM, hL, hStT⟩
      · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hL hM
        have hOr : c.acctOrEmpty k0 = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
        rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hOwnP
        rw [serializeTxWithCpi_readU64] at hCap0 hLck0; rw [serializeTxWithCpi_readU8] at hLeg0
        exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inl ⟨⟨hOwnE, hSzE, hMagE⟩,
          (by have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := PflOff.owner.toNat) (by rw [hOr, hSzE]; decide); rw [hOr] at hR; exact hR.symm.trans (hOwnP.symm.trans hI1.2.2.2.1)),
          (by have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := PflOff.capital.toNat) (by rw [hOr, hSzE]; decide); rw [hOr] at hR; exact hR.symm.trans hCap0),
          (by have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := PflOff.totalLockedMm.toNat) (by rw [hOr, hSzE]; decide); rw [hOr] at hR; exact hR.symm.trans hLck0),
          (by have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := PflOff.legCount.toNat) (by rw [hOr, hSzE]; decide); rw [hOr] at hR; exact hR.symm.trans hLeg0)⟩⟩
      · obtain ⟨a0, hSome, hOwnE, hSzE, hMagE⟩ := liveKind_of_slot_check hB (j := 0) (by omega) hnd0 (by decide) hOwn0 hL hM
        have hOr : c.acctOrEmpty k0 = a0 := by unfold Chain.acctOrEmpty; rw [hSome]
        rw [serializeTxWithCpi_readU8] at hStT
        exact ⟨a0, hSome, hOwnE, by rw [hSzE]; decide, Or.inr ⟨⟨hOwnE, hSzE, hMagE⟩,
          by have hR := serializeTx_slot_readU8 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := MktOff.status.toNat) (by rw [hOr, hSzE]; decide); rw [hOr] at hR; exact hR.symm.trans hStT⟩⟩
    have hDlenGe4 : 4 ≤ (sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat := by
      rcases hKind with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> (rw [h]; decide)
    have hLamNW : ∀ (p : Ptr), p.toNat + 88 < 2 ^ 64 → (p + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := fun p hp => by
      rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
    have hAccLamNW := hLamNW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hDestLamNW := hLamNW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (by omega)
    have hData0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0).toNat + 4 ≤ 2 ^ 64 := by rw [u64_add_0]; omega
    have hZeroFoot := zeroWordsLoop_writesWithin (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 0 closeWords
      (by rw [u64_add_0]; omega) (by change 0 + closeWords.toNat * 8 < 2 ^ 64; have := (sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)).toNat_lt; omega) sPre () sZ hZero
    have hMemOut : ∀ x : UInt64,
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset)) x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + ABI.accLamportsOffset) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hxD hxAL hxDL => by
      rw [kT6, mem_writeU64_outside_span _ _ x _ hAccLamNW hxAL, mem_writeU64_outside_span _ _ x _ hDestLamNW hxDL,
          mem_writeU32_outside _ _ x _ hData0NW (fun hin => hxD (by unfold inSpan at hin ⊢; rw [u64_add_0] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega)),
          hZeroFoot x (fun hin => hxD (by unfold inSpanNat at hin; unfold inSpan; rw [u64_add_0] at hin; omega)), serializeTxWithCpi_mem]
    have hDisj0D := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 0) (j := destIdx) (by omega) hDestLtM (Ne.symm hDestNe0) hnd0 hndD
    have hPostMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) = MAGIC_CLOSED := by
      have hEq32 : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) =
          (sZ.writeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) MAGIC_CLOSED).readU32
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) := by
        apply readU32_eq_of_mem_eq; intro o ho
        have hAO : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0 + UInt64.ofNat o).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + o := by
          rw [u64_add_0, u64_add_ofNat_toNat_noWrap (by omega), hPD0]
        have hAL := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := ABI.accLamportsOffset) (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
        have hDL := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := ABI.accLamportsOffset) (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
        have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
        rw [kT6, mem_writeU64_outside_span _ _ _ _ hAccLamNW (fun hin => by unfold inSpan at hin; rw [hAO, hAL] at hin; omega),
            mem_writeU64_outside_span _ _ _ _ hDestLamNW (fun hin => by unfold inSpan at hin; rw [hAO, hDL] at hin; rcases hDisj0D with hL | hR <;> omega)]
      rw [hEq32]; exact readU32_writeU32_same sZ _ MAGIC_CLOSED
    have hSlotNonLamEq : ∀ (j : Nat) (hj : j < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by rw [hSL]; exact hj)).isDup = false)
        (a : ChainAcct) (_ : c.acctOrEmpty (metas[j]'hj).key = a), j ≠ 0 →
        ∀ x, inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) a.data.size x →
          sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
      intro j hj hndj a hOrJ hjNe0 x hx
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
      have hNWj : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOrJ]; exact hIj.2.1
      have hInj : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
        rw [hOrJ]; exact inSlotHeaderOrData_sub_inSlotFull hNWj hx
      apply hMemOut x
      · intro hin; exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj (Ne.symm hjNe0) hnd0 hndj hInj
          (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [hPD0, hDlenNat] at hin; omega)
      · intro hin; exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := j) (by omega) hj (Ne.symm hjNe0) hnd0 hndj hInj (lamports_inSlotFull hNW0 hin)
      · intro hin
        by_cases hjd : j = destIdx
        · subst j
          have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
          have h72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
          have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (b := 80) (by have : (80 : UInt64).toNat = 80 := rfl; omega)
          have hPDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx) (by omega)
          unfold inSpan at hin; change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) destIdx + 72).toNat ≤ _ ∧ _ at hin
          rw [h72] at hin; have : (40 : UInt64).toNat = 40 := rfl; have : (72 : UInt64).toNat = 72 := rfl; have : (80 : UInt64).toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl
          rcases hx with h1 | h2 | h3
          · unfold inSpanNat at h1; rw [h40] at h1; omega
          · unfold inSpanNat at h2; rw [h80] at h2; omega
          · unfold inSpanNat at h3; rw [hPDj] at h3; omega
        · exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLtM hj (Ne.symm hjd) hndD hndj hInj (lamports_inSlotFull hNWD hin)
    have hAccClosed : ∃ a0', (commitTx c metas signers sPost).accts k0 = some a0' ∧ isClosedAcct df.percProgId a0' := by
      obtain ⟨a0, hSome, hOwnE, hGe4, _⟩ := hAccPre
      have hNotD : ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
        intro x hx
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x :=
          inSlotHeaderOrData_sub_inSlotFull hNW0 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
        have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
        have h72 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 72) (by have : (72 : UInt64).toNat = 72 := rfl; omega)
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80) (by have : (80 : UInt64).toNat = 80 := rfl; omega)
        have : (40 : UInt64).toNat = 40 := rfl; have : (72 : UInt64).toNat = 72 := rfl; have : (80 : UInt64).toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl
        apply hMemOut x
        · intro hin; unfold inSpan at hin; rw [hPD0] at hin; rcases hx with h1 | h2 <;> (unfold inSpanNat at *; (first | rw [h40] at h1 | rw [h80] at h2); omega)
        · intro hin; unfold inSpan at hin; change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 72).toNat ≤ _ ∧ _ at hin; rw [h72] at hin
          rcases hx with h1 | h2 <;> (unfold inSpanNat at *; (first | rw [h40] at h1 | rw [h80] at h2); omega)
        · intro hin; exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDestLtM (by omega) hDestNe0 hndD hnd0 hIn0 (lamports_inSlotFull hNWD hin)
      obtain ⟨a0', hCommit, hOwn', hSz', _, _, _, hU32', _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 a0 hB hSome 0 (by omega) rfl hnd0 hWrt0
          (fun x hx => hNotD x (Or.inl hx)) (fun x hx => hNotD x (Or.inr hx))
      exact ⟨a0', hCommit, hOwn'.trans hOwnE, by rw [hSz']; exact hGe4, (hU32' 0 (by omega)).trans hPostMag⟩
    refine ⟨hAuthSig, hAccPre, hAccClosed,
      fun k a hkNe hOld => commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k a hB hOld fun j hj hkj hndj => by
        have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
        have hjNe0 : j ≠ 0 := fun hEq => hkNe (by subst hEq; exact hkj.symm)
        exact ⟨fun x hx => hSlotNonLamEq j hj hndj a hOrJ hjNe0 x (Or.inl hx),
               fun x hx => hSlotNonLamEq j hj hndj a hOrJ hjNe0 x (Or.inr (Or.inl hx)),
               fun x hx => hSlotNonLamEq j hj hndj a hOrJ hjNe0 x (Or.inr (Or.inr hx))⟩,
      fun k a' hk0 hNone hPost => commitTx_noNoneToLive_of_header_preserved c metas signers ix df.percProgId sPost hB hNone hPost fun j hj hkj hndj x hx =>
        hSlotNonLamEq j hj hndj (c.acctOrEmpty (metas[j]'hj).key) rfl (fun h => hk0 (by subst h; exact hkj.symm)) x (Or.inr (Or.inl (by unfold inSpan at hx; exact hx))),
      fun x _ hDisj => hMemOut x
        (fun hin => hDisj 0 (by omega) hnd0 (Or.inl rfl) (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [hPD0, hDlenNat] at hin; omega))
        (fun hin => hDisj 0 (by omega) hnd0 (Or.inl rfl) (lamports_inSlotFull hNW0 hin))
        (fun hin => hDisj destIdx hDestLtM hndD (by rcases hDestCases with h | h <;> subst h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)) (lamports_inSlotFull hNWD hin))⟩
  have hAuthSig := hCore.1; have hAccPre := hCore.2.1; have hAccClosed := hCore.2.2.1
  have hDataUnch := hCore.2.2.2.1; have hOtherNoneSz0 := hCore.2.2.2.2.1; have hMemDirty := hCore.2.2.2.2.2
  have hPostNotAcc : ∀ k a2, (commitTx c metas signers sPost).accts k = some a2 → acctMagic a2 ≠ MAGIC_CLOSED → k ≠ k0 := by
    intro k a2 h2 hNeCl hEq; subst hEq; obtain ⟨a0', h0', hCl⟩ := hAccClosed; rw [h0'] at h2; cases h2; exact hNeCl hCl.2.2
  have hAccNotDexOrCl : ∀ k a, c.accts k = some a → (acctMagic a = MAGIC_DEX ∨ acctMagic a = MAGIC_CLOSED ∨ a.owner ≠ df.percProgId) → k ≠ k0 := by
    intro k a hk hBad hEq; subst hEq; obtain ⟨a0, h0, hOwn0', _, hK0⟩ := hAccPre; rw [h0] at hk; cases hk
    rcases hBad with hD | hC | hO
    · rcases hK0 with ⟨hL, _⟩ | ⟨hL, _⟩ <;> rw [hL.2.2] at hD; exact magic_pfl_ne_dex hD; exact magic_mkt_ne_dex hD
    · rcases hK0 with ⟨hL, _⟩ | ⟨hL, _⟩ <;> rw [hL.2.2] at hC; exact magic_pfl_ne_closed hC; exact magic_mkt_ne_closed hC
    · exact hO hOwn0'
  have hMktEq : ∀ mKey a1 a2, c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a2 → a2.owner = a1.owner ∧ a2.data = a1.data ∧ isLiveMktAcct df.percProgId a1 := fun mKey a1 a2 h1 h2 hL2 => by
    obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch mKey a1 (hPostNotAcc mKey a2 h2 (by rw [hL2.2.2]; exact magic_mkt_ne_closed)) h1
    rw [h2'] at h2; cases h2
    exact ⟨hO, hD, ⟨hO.symm.trans hL2.1, by rw [← hD]; exact hL2.2.1, by unfold acctMagic; rw [← hD]; exact hL2.2.2⟩⟩
  refine ⟨
  { dexConservedPres := fun ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩ => by
      obtain ⟨d', hd', hDO, hDD, _⟩ := hDataUnch _ d (hAccNotDexOrCl _ d hd (Or.inl hlive.2.2)) hd
      obtain ⟨v', hv'', hVO, hVD, _⟩ := hDataUnch _ v (hAccNotDexOrCl _ v hv' (Or.inr (Or.inr (not_owned_by_of_isInitSplTokenV1 df.percProgNeSpl hinit)))) hv'
      exact ⟨hVt, d', v', hd', ⟨hDO.trans hlive.1, hDD ▸ hlive.2.1, by unfold acctMagic; rw [hDD]; exact hlive.2.2⟩,
        by unfold acctDexQuoteMint; rw [hDD]; exact hm, by unfold acctDexVaultPda; rw [hDD]; exact hp,
        by unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance; rw [hDD]; exact h4,
        hv'', ⟨hVO.trans hinit.1, hVD ▸ hinit.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hinit.2.2⟩,
        by unfold ChainAcct.splMint; rw [hVD]; exact hvm, by unfold ChainAcct.splOwner; rw [hVD]; exact hvo,
        by unfold ChainAcct.splDelegateOpt; rw [hVD]; exact hdel, by unfold acctDexVaultBalance ChainAcct.splAmount; rw [hDD, hVD]; exact hle⟩
    dirtyKeys := dirtyKeysWithNew c metas (fun k => k = k0 ∨ k = k1 ∨ k = k2)
    untouchedPres := fun k hk =>
      commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost (fun k => k = k0 ∨ k = k1 ∨ k = k2) hB hMemDirty hk
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      obtain ⟨a2', h2', hO, hD, _⟩ := hDataUnch _ a1 (hAccNotDexOrCl _ a1 h1 (Or.inl hLive1.2.2)) h1
      rw [h2'] at h2; cases h2
      exact ⟨⟨hO.trans hLive1.1, hD ▸ hLive1.2.1, by unfold acctMagic; rw [hD]; exact hLive1.2.2⟩, fun _ _ => by rw [hD]⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ hLive2 _ _ => by rw [(hMktEq mKey a1 a2 h1 h2 hLive2).2.1]
    closedAbsorbing := fun k a1 h1 hCl => by
      obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch k a1 (hAccNotDexOrCl k a1 h1 (Or.inr (Or.inl hCl.2.2))) h1
      exact ⟨a2, h2, hO.trans hCl.1, hD ▸ hCl.2.1, by unfold acctMagic; rw [hD]; exact hCl.2.2⟩
    pflOwnerGated := fun pKey a1 h1 hLive hNoSig => by
      have hNe : pKey ≠ k0 := fun hEq => by
        subst hEq; obtain ⟨a0, h0, _, _, hK0⟩ := hAccPre; rw [h0] at h1; cases h1
        rcases hK0 with ⟨_, hOwnP, _⟩ | ⟨hL, _⟩
        · exact hNoSig (hOwnP.symm ▸ hAuthSig)
        · exact magic_mkt_ne_pfl (hL.2.2.symm.trans hLive.2.2)
      obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch pKey a1 hNe h1
      exact ⟨a2, h2, ⟨hO.trans hLive.1, hD ▸ hLive.2.1, by unfold acctMagic; rw [hD]; exact hLive.2.2⟩,
        by unfold acctPflOwner; rw [hD], by unfold acctPflDex; rw [hD], by unfold acctPflMatcherCtx; rw [hD]⟩
    mktMaxFrontPres := fun mKey a1 a2 h1 h2 hMF hLive2 => by
      obtain ⟨_, hD, hL1⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun _ _ _ => by rw [hD])).2.2.2.2.2.2.2.2.2.2.1 hL1 hMF hLive2
    mktPotMutexPres := fun mKey a1 a2 h1 h2 hPM hLive2 => by
      obtain ⟨_, hD, hL1⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact chainMktPotMutex_of_unchanged hL1
        (by unfold acctMktRealizedPool; rw [hD]) (by unfold acctMktInsFronted; rw [hD]) hPM hLive2
    mktInsStep := fun mKey a1 a2 h1 h2 _ hLive1 hLive2 => by
      obtain ⟨_, hD, _⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact mktInsStepLaw_of_unchanged (by unfold acctMktInsurance; rw [hD]) (by unfold acctMktInsFronted; rw [hD]) hLive1 hLive2
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 _ hLive2 => by
      obtain ⟨_, hD, _⟩ := hMktEq mKey m1 m2 h1 h2 hLive2
      unfold acctMktMarkPrice acctMktKLong acctMktKShort; rw [hD]; exact ⟨rfl, rfl, rfl⟩
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      obtain ⟨_, hD, hL1⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun _ _ _ => by rw [hD])).2.2.2.2.2.2.2.2.1 hL1 hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      obtain ⟨_, hD, hL1⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun _ _ _ => by rw [hD])).2.2.2.2.2.2.2.2.2.1 hL1 hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ _ _ _ => by
      obtain ⟨_, hD, _⟩ := hMktEq mKey a1 a2 h1 h2 hLive2
      exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, (mkt_coreBytes_eq_invs (progId := df.percProgId) (fun _ _ _ => by rw [hD])).2.2.2.2.2.2.2.2.2.2.2 mKey⟩
    pflBoundedEvent := fun u pKey ⟨a1, h1, hLive, hDex, hOwn⟩ => by
      by_cases hEq : pKey = k0
      · subst hEq; obtain ⟨a0, h0, _, _, hK0⟩ := hAccPre; rw [h0] at h1; cases h1
        rcases hK0 with ⟨_, hOwnP, hCap0, hLck0, hLeg0⟩ | ⟨hL, _⟩
        · obtain ⟨a2, h2, hCl⟩ := hAccClosed
          exact ⟨.closedFlat, ⟨by rw [← hOwn, hOwnP]; exact hAuthSig, a1, a2, h0, h2, hLive, hCap0, hLck0, hLeg0, hCl⟩⟩
        · exact absurd (hL.2.2.symm.trans hLive.2.2) magic_mkt_ne_pfl
      · obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch pKey a1 hEq h1
        exact ⟨.noop, ⟨a1, a2, h1, h2, hLive, ⟨hO.trans hLive.1, hD ▸ hLive.2.1, by unfold acctMagic; rw [hD]; exact hLive.2.2⟩,
          by unfold acctPflDex; rw [hD]; exact hDex, by unfold acctPflOwner; rw [hD]; exact hOwn,
          by unfold acctPflCapital; rw [hD], by unfold acctPflTotalLockedMm; rw [hD], fun _ _ _ _ => by rw [hD]⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      have hSz := hOtherNoneSz0 m a2 (hPostNotAcc m a2 h2 (by rw [hL2.2.2]; exact magic_mkt_ne_closed)) h1 h2; have := hL2.2.1; rw [hSz] at this; cases this),
     fun m a1 h1 hL1 => by
      by_cases hEq : m = k0
      · subst hEq; obtain ⟨a0', h0', hCl'⟩ := hAccClosed; exact ⟨a0', h0', Or.inr hCl'⟩
      · obtain ⟨a2, h2, hO, hD, _⟩ := hDataUnch m a1 hEq h1
        exact ⟨a2, h2, Or.inl ⟨hO.trans hL1.1, hD ▸ hL1.2.1, by unfold acctMagic; rw [hD]; exact hL1.2.2⟩⟩,
     fun m a1 a2 h1 h2 _ hL2 hD1 hD2 => by
      obtain ⟨_, hD, _⟩ := hMktEq m a1 a2 h1 h2 hL2
      exact hD2 (by unfold acctMktDeficitMode; rw [hD]; exact hD1)⟩⟩

/-- **Op 19 (`handleCloseAccount`) Chain Step Summary**:
    Unified rent-reclaim for flat empty `Portfolio` (signed by owner, emits `.closedFlat`)
    or `STATUS_TOMBSTONED` `Market`. Stamps permanent `MAGIC_CLOSED` ("DEAD") and preserves
    `ChainDexConserved`, birth-frozen bytes of all live accounts, and owner-gating! -/
def op19_closeAccount_summary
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
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hM2 : 2 ≤ metas.length := by
    unfold Program.handleSetPortfolioMatcher at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨⟨n, pfl, ixSlice, progId⟩, s1, hParse, k1⟩
    rw [hv.parseIxOnly_valid] at hParse; cases hParse
    have ⟨hGe2, _⟩ := bind_require_ok k1
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe2)
    have : (2 : UInt64).toNat = 2 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64] at h; omega
  let k0 := (metas[0]'(by omega)).key
  have hCore :
      (∃ p0, c.accts k0 = some p0 ∧ p0.owner = df.percProgId ∧ p0.data.size = PflOff.size.toNat ∧ acctMagic p0 = MAGIC_PORTFOLIO) ∧
      ((metas[1]'(by omega)).key ∈ signers) ∧
      (∀ pAcct, c.accts k0 = some pAcct → acctPflOwner pAcct = (metas[1]'(by omega)).key) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false →
          (metas[i]'hi).key = k0 → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ pAcct, c.accts k0 = some pAcct →
        ∃ pAcct', (commitTx c metas signers sPost).accts k0 = some pAcct' ∧
          pAcct'.owner = pAcct.owner ∧ pAcct'.data.size = pAcct.data.size ∧ pAcct'.executable = pAcct.executable ∧
          (∀ i : Nat, (i < 112 ∨ 144 ≤ i) → byteArrayRead pAcct'.data i = byteArrayRead pAcct.data i)) := by
    unfold Program.handleSetPortfolioMatcher at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨⟨n, pfl, ixSlice, progId⟩, s1, hParse, k1⟩
    rw [hv.parseIxOnly_valid] at hParse; cases hParse
    have ⟨_, k2⟩ := bind_require_ok k1
    rcases (bind_ok_iff ..).mp k2 with ⟨owner, s2, hNxt1, k3⟩; rw [hv.nextCursor_at (k := 0) (by omega)] at hNxt1; cases hNxt1
    rcases (bind_ok_iff ..).mp k3 with ⟨_, s3, hND0, k4⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND0 with ⟨hM0, rfl⟩
    rcases (bind_ok_iff ..).mp k4 with ⟨_, s4, hND1, k5⟩; rcases (prog_requireNonDup_ok_iff ..).mp hND1 with ⟨hM1, rfl⟩
    have hnd0 := nonDup_of_marker_on_validInput hv (by rw [hSL]; omega) hM0
    have hnd1 := nonDup_of_marker_on_validInput hv (by rw [hSL]; omega) hM1
    rcases (bind_ok_iff ..).mp k5 with ⟨_, s5, hSig, k6⟩; rcases (prog_requireSigner_ok_iff ..).mp hSig with ⟨hSigB, rfl⟩
    rcases (bind_ok_iff ..).mp k6 with ⟨_, s6, hW, k7⟩; rcases (prog_requireWritable_ok_iff ..).mp hW with ⟨hWB, rfl⟩
    rcases (bind_ok_iff ..).mp k7 with ⟨_, s7, hCM, k8⟩; have hs7 := ((prog_checkOwnedMagic_ok_iff ..).mp hCM).2.2.2; subst hs7
    rcases (bind_ok_iff ..).mp k8 with ⟨_, s8, hOwnEq, k9⟩; rcases (prog_requireKeyEq_ok_iff ..).mp hOwnEq with ⟨hOwnKey, rfl⟩
    obtain ⟨p0, hp0, hOwn0, hSz0, hMag0, hSpan0, _, _, _⟩ :=
      Spec.requireOwnedMagicAcct_ok (serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi) hB (by omega) hnd0 (by decide) hCM
    have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
    have hSigOwn : (metas[1]'(by omega)).key ∈ signers := hI1.2.2.2.2.2.2.2.1.mp (by rw [serializeTxWithCpi_readU8] at hSigB; exact hSigB)
    have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (by rw [serializeTxWithCpi_readU8] at hWB; exact hWB)
    have hPflSz : (c.acctOrEmpty k0).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hp0]; exact hSz0
    have hNW0 := hI0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by omega)
    have hMC : PflOff.matcherCtx.toNat = 112 := rfl; have hPSz : PflOff.size.toNat = 976 := rfl
    have hMCNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx).toNat + 32 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by have := hSpan0.2; omega)]; have := hSpan0.2; omega
    have hFoot : memEqOutside sPost.mem (serializeTx c metas signers ix df.percProgId).mem
        (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx) 32) := by
      have hf : memEqOutside sPost.mem (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem
          (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx) 32) := by
        by_cases hGe3 : UInt64.ofNat (txAccSpecs c metas signers).length ≥ 3
        · simp only [hGe3, ↓reduceIte] at k9
          rcases (bind_ok_iff ..).mp k9 with ⟨mc, s9, hNxt2, k10⟩; have hs9 := PureM.nextCursor _ _ _ _ hNxt2; subst s9
          rcases (bind_ok_iff ..).mp k10 with ⟨_, s10, hND2, k11⟩; have hs10 := pureM_prog_requireNonDup _ _ _ _ hND2; subst s10
          exact WritesWithin.pubkeyCopy _ _ hMCNW _ () sPost k11
        · simp only [hGe3, ↓reduceIte] at k9
          rcases (bind_ok_iff ..).mp k9 with ⟨_, s9, h9, k10⟩; rw [storeU64_ok_iff] at h9; subst s9
          rcases (bind_ok_iff ..).mp k10 with ⟨_, s10, h10, k11⟩; rw [storeU64_ok_iff] at h10; subst s10
          rcases (bind_ok_iff ..).mp k11 with ⟨_, s11, h11, k12⟩; rw [storeU64_ok_iff] at h11; subst s11
          rw [storeU64_ok_iff] at k12; subst sPost
          have hOut : ∀ (o : UInt64) (_ : o.toNat + 8 ≤ 32) (x : UInt64),
              ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx) 32 x →
              ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + (PflOff.matcherCtx + o)).toNat + 8 ≤ 2 ^ 64 ∧
               ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + (PflOff.matcherCtx + o)) 8 x) := fun o ho x hx => by
            have hEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + (PflOff.matcherCtx + o) =
                (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx) + o := (u64_add_assoc ..).symm
            rw [hEq, u64_add_toNat_noWrap (by omega)]
            exact ⟨by omega, fun hin => by unfold inSpan at hin hx; rw [u64_add_toNat_noWrap (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; have : (32 : UInt64).toNat = 32 := rfl; exact hx ⟨by omega, by omega⟩⟩
          intro x hx
          rw [mem_writeU64_outside_span _ _ x _ (hOut 24 (by decide) x hx).1 (hOut 24 (by decide) x hx).2,
              mem_writeU64_outside_span _ _ x _ (hOut 16 (by decide) x hx).1 (hOut 16 (by decide) x hx).2,
              mem_writeU64_outside_span _ _ x _ (hOut 8 (by decide) x hx).1 (hOut 8 (by decide) x hx).2,
              mem_writeU64_outside_span _ _ x _ (hOut 0 (by decide) x hx).1 (hOut 0 (by decide) x hx).2]
      intro x hx; exact (hf x hx).trans (by rw [serializeTxWithCpi_mem])
    refine ⟨⟨p0, hp0, hOwn0, hSz0, hMag0⟩, hSigOwn, fun pAcct hp => ?_,
      fun x _ hDisj => hFoot x fun hin => hDisj 0 (by omega) hnd0 rfl (dataField_inSlotFull hNW0 (by rw [hPflSz]; decide) hin),
      fun pAcct hOld => ?_⟩
    · have hOr : c.acctOrEmpty k0 = pAcct := by unfold Chain.acctOrEmpty; rw [hp]
      have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := PflOff.owner.toNat) (by rw [hPflSz]; decide)
      rw [hOr] at hR; rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey] at hOwnKey
      exact hR.symm.trans (hOwnKey.symm.trans hI1.2.2.2.1)
    · have hOr : c.acctOrEmpty k0 = pAcct := by unfold Chain.acctOrEmpty; rw [hOld]
      have hSzP : pAcct.data.size = 976 := by rw [← hOr]; exact hPflSz
      have hMCp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + PflOff.matcherCtx).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + 112 := by
        rw [u64_add_toNat_noWrap (by rw [hPD0, ← hOr] at *; omega), hPD0]; rfl
      have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
      have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (b := 80) (by have : (80 : UInt64).toNat = 80 := rfl; omega)
      have h40n : (40 : UInt64).toNat = 40 := rfl; have h80n : (80 : UInt64).toNat = 80 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
      obtain ⟨pAcct', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 pAcct hB hOld 0 (by omega) rfl hnd0 hWrt0
          (fun x hx => hFoot x fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h40] at hx; rw [hMCp] at hin; omega)
          (fun x hx => hFoot x fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h80] at hx; rw [hMCp] at hin; omega)
      refine ⟨pAcct', hCommit, hOwn', hSz', hExec', fun i hiOut => ?_⟩
      by_cases hi : i < pAcct.data.size
      · rw [hByte' i hi]
        have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hPD0]; rw [hOr] at hNW0; omega), hPD0]
        rw [hFoot _ (fun hin => by unfold inSpan at hin; rw [hAi, hMCp] at hin; omega)]
        have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rwa [hOr] at hb
      · unfold byteArrayRead; have hi' : ¬ (i < pAcct'.data.size) := by rw [hSz']; exact hi
        simp only [hi, hi', ↓reduceDIte]
  have hLive0 := hCore.1; have hSigOwn := hCore.2.1; have hPflOwn0 := hCore.2.2.1
  have hMemDirty := hCore.2.2.2.1; have hPflPost := hCore.2.2.2.2
  have hOtherSome : ∀ k a, k ≠ k0 → c.accts k = some a → (commitTx c metas signers sPost).accts k = some a :=
    fun k a hne hOld => commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hne hOld
  have hOtherNoneSz0 : ∀ k a', k ≠ k0 → c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 :=
    fun k a' hne hNone hPost => (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hne hNone hPost).1
  have hNeOfMagic : ∀ k a, c.accts k = some a → acctMagic a ≠ MAGIC_PORTFOLIO → k ≠ k0 := fun k a hk hmag hEq => by
    subst hEq; obtain ⟨p0, hp0, _, _, hMag0⟩ := hLive0; rw [hp0] at hk; cases hk; exact hmag hMag0
  have hNeOfOwner : ∀ k a, c.accts k = some a → a.owner ≠ df.percProgId → k ≠ k0 := fun k a hk hown hEq => by
    subst hEq; obtain ⟨p0, hp0, hOwn0, _, _⟩ := hLive0; rw [hp0] at hk; cases hk; exact hown hOwn0
  have hMktPostEq : ∀ k a2, (commitTx c metas signers sPost).accts k = some a2 → isLiveMktAcct df.percProgId a2 → c.accts k = some a2 := by
    intro k a2 h2 hM
    by_cases hEq : k = k0
    · subst hEq; obtain ⟨p0, hp0, _, _, hMag0⟩ := hLive0; obtain ⟨p1', hp1', _, _, _, hB'⟩ := hPflPost p0 hp0; rw [hp1'] at h2; cases h2
      have hMag' : acctMagic a2 = MAGIC_PORTFOLIO := (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB' (0 + j) (Or.inl (by omega))).trans hMag0
      rw [hM.2.2] at hMag'; exact absurd hMag' magic_mkt_ne_pfl
    · cases h1 : c.accts k with
      | none => have := hM.2.1; rw [hOtherNoneSz0 k a2 hEq h1 h2] at this; cases this
      | some a1 => rw [hOtherSome k a1 hEq h1] at h2; cases h2; exact rfl
  refine ⟨
  { dexConservedPres := fun ⟨hVt, d, v, hd, hlive, hm, hp, h4, hv', hinit, hvm, hvo, hdel, hle⟩ =>
      ⟨hVt, d, v, hOtherSome _ d (hNeOfMagic _ d hd (by rw [hlive.2.2]; exact Ne.symm magic_pfl_ne_dex)) hd, hlive, hm, hp, h4,
        hOtherSome _ v (hNeOfOwner _ v hv' (not_owned_by_of_isInitSplTokenV1 df.percProgNeSpl hinit)) hv', hinit, hvm, hvo, hdel, hle⟩
    dirtyKeys := dirtyKeysWithNew c metas (· = k0)
    untouchedPres := fun k hk => commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost (· = k0) hB hMemDirty hk
    dexBirthFrozen := fun a1 a2 h1 h2 hLive1 => by
      rw [hOtherSome _ a1 (hNeOfMagic _ a1 h1 (by rw [hLive1.2.2]; exact Ne.symm magic_pfl_ne_dex)) h1] at h2; cases h2; exact ⟨hLive1, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hLive1 _ => by
      rw [hOtherSome mKey a1 (hNeOfMagic mKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)) h1] at h2; cases h2; exact fun _ _ => rfl
    closedAbsorbing := fun k a1 h1 hCl =>
      ⟨a1, hOtherSome k a1 (hNeOfMagic k a1 h1 (by rw [hCl.2.2]; exact Ne.symm magic_pfl_ne_closed)) h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive hNoSig =>
      ⟨a1, hOtherSome pKey a1 (fun hEq => by subst hEq; exact hNoSig ((hPflOwn0 a1 h1).symm ▸ hSigOwn)) h1, hLive, rfl, rfl, rfl⟩
    mktMaxFrontPres := fun mKey a1 a2 h1 h2 hMF hLive2 => by
      have h1' := hMktPostEq mKey a2 h2 hLive2; rw [h1] at h1'; cases h1'; exact hMF hLive2
    mktPotMutexPres := fun mKey a1 a2 h1 h2 hPM hLive2 => by
      have h1' := hMktPostEq mKey a2 h2 hLive2; rw [h1] at h1'; cases h1'; exact hPM hLive2
    mktInsStep := fun mKey a1 a2 h1 h2 _ hLive1 hLive2 => by
      have h1' := hMktPostEq mKey a2 h2 hLive2; rw [h1] at h1'; cases h1'; exact mktInsStepLaw_of_unchanged rfl rfl hLive1 hLive2
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 hLive1 _ => by
      rw [hOtherSome mKey m1 (hNeOfMagic mKey m1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)) h1] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      have h1' := hMktPostEq mKey a2 h2 hLive2; rw [h1] at h1'; cases h1'; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      have h1' := hMktPostEq mKey a2 h2 hLive2; rw [h1] at h1'; cases h1'; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 hLive1 _ _ _ _ _ => by
      rw [hOtherSome mKey a1 (hNeOfMagic mKey a1 h1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl)) h1] at h2; cases h2
      exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey ⟨a1, h1, hLive, hDex, hOwn⟩ => by
      by_cases hEq : pKey = k0
      · subst hEq; obtain ⟨a2, h2, hOwn', hSz', _, hB'⟩ := hPflPost a1 h1
        exact ⟨.noop, ⟨a1, a2, h1, h2, hLive,
          ⟨hOwn'.trans hLive.1, hSz'.trans hLive.2.1, (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hB' (0 + j) (Or.inl (by omega))).trans hLive.2.2⟩,
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hB' (24 + j) (Or.inl (by omega))).trans hDex,
          (Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hB' (56 + j) (Or.inl (by omega))).trans hOwn,
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (88 + j) (Or.inl (by omega)),
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hB' (16 + j) (Or.inl (by omega)),
          fun slotIdx _ j _ => (hB' (legOffNat slotIdx + j) (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm⟩⟩
      · exact ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 hEq h1, hLive, hLive, hDex, hOwn, rfl, rfl, allLegsBytesEq_refl a1⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by have hPre := hMktPostEq m a2 h2 hL2; rw [h1] at hPre; cases hPre),
     fun m a1 h1 hL1 => ⟨a1, hOtherSome m a1 (hNeOfMagic m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_pfl)) h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 hL1 _ hD1 hD2 => by
      rw [hOtherSome m a1 (hNeOfMagic m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_pfl)) h1] at h2; cases h2; exact hD2 hD1⟩⟩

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
  rcases hBase with ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  have hSD65 : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 := by
    unfold spansDisjoint; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisjSD with h | h <;> omega
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) ∧
      (memReadU32 mem (src.dataPtr + 72) = 0 →
        ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
          ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hSD65 hSrcDNW hDstDNW with ⟨hOv, hS', hD', _⟩
      exact ⟨hOv, hS', hD', fun hDel0 x hx1 hx2 _ _ =>
        (defaultCpiHandler_splTransferChecked_delZero_frame mem mem' inv src mint dst auth rest
          hProg hLen hOp hInfos hOk hDel0 hNN (by omega) hDstDNW).2 x hx1 hx2⟩
    · rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen
        have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
            cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
            memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
            (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) && memEq32 mem src.dataPtr dst.dataPtr)) = true
        · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
        · simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
          · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
          · simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                  decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
            · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
            · simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
              · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
              · simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
                let amt := memReadU64 mem (inv.dataPtr + 1)
                let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
                let m0 := if isDel then let newDel := memReadU64 mem (src.dataPtr + 121) - amt
                  let md := memWriteU64 mem (src.dataPtr + 121) newDel; if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md else mem
                let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
                let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
                let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
                have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
                change (if dstAmt + amt < dstAmt then (1, mem)
                  else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
                    if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
                    else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
                  else (0, m2)) = (0, mem') at hOk
                by_cases hOv : dstAmt + amt < dstAmt
                · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
                · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
                  split at hOk; · cases hOk
                  injection hOk with _ hm'; subst hm'
                  have h121 : (src.dataPtr + 121).toNat = (src.dataPtr + 64).toNat + 57 := by
                    rw [show src.dataPtr + 121 = src.dataPtr + 64 + 57 by rw [u64_add_assoc]; rfl, u64_add_toNat_noWrap (by have : (57 : UInt64).toNat = 57 := rfl; omega)]; rfl
                  have h72 : (src.dataPtr + 72).toNat = (src.dataPtr + 64).toNat + 8 := by
                    rw [show src.dataPtr + 72 = src.dataPtr + 64 + 8 by rw [u64_add_assoc]; rfl, u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
                  have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
                    change memReadU64 (memWriteU64 m0 (src.dataPtr + 64) _) (dst.dataPtr + 64) = _
                    rw [memReadU64_writeU64_disj m0 _ _ _ (by omega) hDstDNW (by rcases hDisjSD with h | h <;> omega)]
                    apply memReadU64_eq_of_mem_eq_span; intro k hk
                    have hx : inSpan (dst.dataPtr + 64) 8 (dst.dataPtr + 64 + UInt64.ofNat k) := by
                      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega
                    have hNot121 : ¬ inSpan (src.dataPtr + 121) 8 (dst.dataPtr + 64 + UInt64.ofNat k) := fun hin => by
                      unfold inSpan at hx hin; rw [h121] at hin; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisjSD with h | h <;> omega
                    have hNot72 : ¬ inSpanNat (src.dataPtr + 72) 36 (dst.dataPtr + 64 + UInt64.ofNat k) := fun hin => by
                      unfold inSpan at hx; unfold inSpanNat at hin; rw [h72] at hin; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisjSD with h | h <;> omega
                    dsimp only [m0]; split
                    · split
                      · rw [memZeroBytes_outside _ _ _ 36 (by omega) hNot72, memWriteU64_outside_u64 _ _ _ _ (by omega) hNot121]
                      · exact memWriteU64_outside_u64 _ _ _ _ (by omega) hNot121
                    · rfl
                  have hNoOv : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                    rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv)
                  refine ⟨hNoOv, ?_, ?_, fun hDel0 x hxS hxD hxSL hxDL => ?_⟩
                  · rw [memReadU64_writeU64_disj _ dst.lamportsPtr (src.dataPtr + 64) _ hDstLNW (by omega) (by rcases hDisjSDL with h | h <;> omega),
                        memReadU64_writeU64_disj _ src.lamportsPtr (src.dataPtr + 64) _ hSrcLNW (by omega) (by rcases hDisjSL with h | h <;> omega),
                        memReadU64_writeU64_disj m1 (dst.dataPtr + 64) (src.dataPtr + 64) _ hDstDNW (by omega) (by rcases hDisjSD with h | h <;> omega),
                        memReadU64_writeU64_same]
                  · rw [memReadU64_writeU64_disj _ dst.lamportsPtr (dst.dataPtr + 64) _ hDstLNW hDstDNW (by rcases hDisjDDL with h | h <;> omega),
                        memReadU64_writeU64_disj _ src.lamportsPtr (dst.dataPtr + 64) _ hSrcLNW hDstDNW (by rcases hDisjDL with h | h <;> omega),
                        memReadU64_writeU64_same, hDstEq]
                  · have hDelF : isDel = false := by simp [isDel, hDel0]
                    rw [memWriteU64_outside_u64 _ dst.lamportsPtr x _ hDstLNW hxDL,
                        memWriteU64_outside_u64 _ src.lamportsPtr x _ hSrcLNW hxSL]
                    change memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt) x = mem x
                    rw [memWriteU64_outside_u64 m1 (dst.dataPtr + 64) x _ hDstDNW hxD]
                    dsimp only [m1]
                    rw [memWriteU64_outside_u64 m0 (src.dataPtr + 64) x _ (by omega) hxS]
                    simp [m0, hDelF]
  exact ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAmtLe, hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2.1,
    hGen.2.2, fun hDel0 => ⟨hGen.2.1.elim id (fun h1 => by rw [hDel0] at h1; cases h1), hNatSpec.2.2.2 hDel0⟩⟩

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
    (hNW : p.toNat + n ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := h p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ _ =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => h x (by unfold inSpanNat at hx ⊢; omega))]

private theorem memReadBytes_u32_c (s : SvmState) (p : Ptr) (v : UInt32) (h : s.readU32 p = v) :
    memReadBytes s.mem p 4 = u32ToLeBytes v := by
  subst h; simp only [memReadBytes, u32ToLeBytes, SvmState.readU32, u64_add_assoc]
  have hb : ∀ (b0 b1 b2 b3 : UInt8),
      let w : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧ (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 := fun b0 b1 b2 b3 => by
    dsimp only; refine ⟨u32_byte0 _ _ _ _, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, show 8 + k < 16 by omega, show 8 + k < 24 by omega, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega,
        show ¬ (16 + k < 8) by omega, show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega, show 16 + k < 32 by omega,
        show ¬ (24 + k < 8) by omega, show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega, show 24 + k < 32 by omega,
        BitVec.getLsbD_of_ge b0.toBitVec (16 + k) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + k - 8) (by omega),
        BitVec.getLsbD_of_ge b0.toBitVec (24 + k) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + k - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (24 + k - 16) (by omega)])
  have h4 := hb (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
  rw [show (1 : UInt64) + 1 = 2 from rfl, show (1 : UInt64) + 2 = 3 from rfl, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]

private theorem memReadBytes_add_c (mem : UInt64 → UInt8) (p : Ptr) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, memReadBytes_add_c mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

private theorem memReadBytes_pubkey_c (s : SvmState) (p : Ptr) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h8 : ∀ q : Ptr, memReadBytes s.mem q 8 = u64ToLeBytes (s.readU64 q) := fun q => by
    have hsp := memReadBytes_add_c s.mem q 4 4
    rw [show (4 : Nat) + 4 = 8 from rfl, show UInt64.ofNat 4 = 4 from rfl,
        memReadBytes_u32_c s q _ rfl, memReadBytes_u32_c s (q + 4) _ rfl] at hsp
    rw [hsp]; unfold u32ToLeBytes u64ToLeBytes SvmState.readU64; simp only [List.cons_append, List.nil_append]
    have hLo : ∀ a b : UInt32, (a.toUInt64 ||| b.toUInt64 <<< 32).toUInt8 = a.toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 8).toUInt8 = (a >>> 8).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 16).toUInt8 = (a >>> 16).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 24).toUInt8 = (a >>> 24).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 32).toUInt8 = b.toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 40).toUInt8 = (b >>> 8).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 48).toUInt8 = (b >>> 16).toUInt8 ∧
        ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 56).toUInt8 = (b >>> 24).toUInt8 := fun a b => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
        apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [hk, show k < 32 by omega, show k < 64 by omega, show 8 + k < 32 by omega, show 16 + k < 32 by omega,
          show 24 + k < 32 by omega, show 8 + k < 64 by omega, show 16 + k < 64 by omega, show 24 + k < 64 by omega,
          show 32 + k < 64 by omega, show 40 + k < 64 by omega, show 48 + k < 64 by omega, show 56 + k < 64 by omega,
          show ¬ (32 + k < 32) by omega, show ¬ (40 + k < 32) by omega, show ¬ (48 + k < 32) by omega, show ¬ (56 + k < 32) by omega,
          show 32 ≤ 40 + k by omega, show 32 ≤ 48 + k by omega, show 32 ≤ 56 + k by omega,
          show 40 + k - 32 = 8 + k by omega, show 48 + k - 32 = 16 + k by omega, show 56 + k - 32 = 24 + k by omega]; all_goals (try omega))
    rcases hLo (s.readU32 q) (s.readU32 (q + 4)) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
  have s1 := memReadBytes_add_c s.mem p 8 24; have s2 := memReadBytes_add_c s.mem (p + 8) 8 16
  have s3 := memReadBytes_add_c s.mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl, show (16 : UInt64) + 8 = 24 from rfl] at s1 s2 s3
  rw [s1, s2, s3, h8 p, h8 (p + 8), h8 (p + 16), h8 (p + 24)]; simp only [pubkeyToBytes, readPubkey, List.append_assoc]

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
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st, h14, hK⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc, show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 40 = 80 from rfl, show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hM : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → (x.toNat < sbuf.toNat + q.toNat ∨ sbuf.toNat + q.toNat + 8 ≤ x.toNat) →
      (st0.writeU64 (sbuf + q) v).mem x = st0.mem x := fun st0 q v x hq hx =>
    mem_writeU64_outside_span st0 _ x v (by rw [hO q (by omega)]; omega) fun hin => by
      unfold inSpan at hin; rw [hO q (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hD : ∀ (st0 : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st0.writeU64 (sbuf + q) v).readU64 (sbuf + p) = st0.readU64 (sbuf + p) :=
    fun st0 p q v hp hq hd => readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx =>
      hM st0 q v x hq (by unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hOut : ∀ (st0 : SvmState) (q v x : UInt64), q.toNat + 8 ≤ 104 → ¬ inSpanNat sbuf 104 x → (st0.writeU64 (sbuf + q) v).mem x = st0.mem x :=
    fun st0 q v x hq hx => hM st0 q v x hq (by unfold inSpanNat at hx; omega)
  have hS6_st : ∀ x : UInt64, x.toNat < sbuf.toNat + 40 → st.mem x = s6.mem x := fun x hx => by
    rw [h14, hM _ 96 _ x (by decide) (Or.inl (by have : (96 : UInt64).toNat = 96 := rfl; omega)),
        h13, hM _ 88 _ x (by decide) (Or.inl (by have : (88 : UInt64).toNat = 88 := rfl; omega)),
        h12, hM _ 80 _ x (by decide) (Or.inl (by have : (80 : UInt64).toNat = 80 := rfl; omega)),
        h11, hM _ 72 _ x (by decide) (Or.inl (by have : (72 : UInt64).toNat = 72 := rfl; omega)),
        h10, hM _ 64 _ x (by decide) (Or.inl (by have : (64 : UInt64).toNat = 64 := rfl; omega)),
        h9, hM _ 56 _ x (by decide) (Or.inl (by have : (56 : UInt64).toNat = 56 := rfl; omega)),
        h8, hM _ 48 _ x (by decide) (Or.inl (by have : (48 : UInt64).toNat = 48 := rfl; omega)),
        h7, hM _ 40 _ x (by decide) (Or.inl (by have : (40 : UInt64).toNat = 40 := rfl; omega))]
  have hS4_r64 : ∀ p : UInt64, p.toNat + 8 ≤ 32 → st.readU64 (sbuf + p) = s4.readU64 (sbuf + p) := fun p hp =>
    readU64_eq_of_memEqRange (by rw [hO p (by omega)]; omega) fun x hx => by
      unfold inSpan at hx; rw [hO p (by omega)] at hx; have : (8 : UInt64).toNat = 8 := rfl
      rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ (fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (32 : UInt64).toNat = 32 := rfl; omega)]
  refine ⟨st,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; rfl,
    by rw [show sbuf = sbuf + 0 from (u64_add_0 sbuf).symm, hS4_r64 0 (by decide), h4, hD _ 0 24 _ (by decide) (by decide) (by decide), h3, hD _ 0 16 _ (by decide) (by decide) (by decide), h2, hD _ 0 8 _ (by decide) (by decide) (by decide), u64_add_0, h1, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 8 (by decide), h4, hD _ 8 24 _ (by decide) (by decide) (by decide), h3, hD _ 8 16 _ (by decide) (by decide) (by decide), h2, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 16 (by decide), h4, hD _ 16 24 _ (by decide) (by decide) (by decide), h3, SvmState.readU64_writeU64_same],
    by rw [hS4_r64 24 (by decide), h4, SvmState.readU64_writeU64_same],
    ⟨by rw [readU32_eq_of_memEqRange (s2 := s5) (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (fun x hx => by
            unfold inSpan at hx; rw [hO 32 (by decide)] at hx; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl
            rw [hS6_st x (by omega), h6, mem_writeU8_ne _ _ x _ fun heq => by subst heq; rw [hO 36 (by decide)] at hx; have : (36 : UInt64).toNat = 36 := rfl; omega]),
          h5, readU32_writeU32_same],
     by have := hO 36 (by decide); have : (36 : UInt64).toNat = 36 := rfl; rw [hS6_st _ (by omega), h6, mem_writeU8_same],
     by rw [h14, hD _ 40 96 _ (by decide) (by decide) (by decide), h13, hD _ 40 88 _ (by decide) (by decide) (by decide), h12, hD _ 40 80 _ (by decide) (by decide) (by decide), h11, hD _ 40 72 _ (by decide) (by decide) (by decide), h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide), h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 48 96 _ (by decide) (by decide) (by decide), h13, hD _ 48 88 _ (by decide) (by decide) (by decide), h12, hD _ 48 80 _ (by decide) (by decide) (by decide), h11, hD _ 48 72 _ (by decide) (by decide) (by decide), h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide), h8, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 56 96 _ (by decide) (by decide) (by decide), h13, hD _ 56 88 _ (by decide) (by decide) (by decide), h12, hD _ 56 80 _ (by decide) (by decide) (by decide), h11, hD _ 56 72 _ (by decide) (by decide) (by decide), h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 64 96 _ (by decide) (by decide) (by decide), h13, hD _ 64 88 _ (by decide) (by decide) (by decide), h12, hD _ 64 80 _ (by decide) (by decide) (by decide), h11, hD _ 64 72 _ (by decide) (by decide) (by decide), h10, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 72 96 _ (by decide) (by decide) (by decide), h13, hD _ 72 88 _ (by decide) (by decide) (by decide), h12, hD _ 72 80 _ (by decide) (by decide) (by decide), h11, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 80 96 _ (by decide) (by decide) (by decide), h13, hD _ 80 88 _ (by decide) (by decide) (by decide), h12, SvmState.readU64_writeU64_same],
     by rw [h14, hD _ 88 96 _ (by decide) (by decide) (by decide), h13, SvmState.readU64_writeU64_same],
     by rw [h14, SvmState.readU64_writeU64_same]⟩,
    fun x hx => by
      rw [h14, hOut _ 96 _ x (by decide) hx, h13, hOut _ 88 _ x (by decide) hx, h12, hOut _ 80 _ x (by decide) hx,
          h11, hOut _ 72 _ x (by decide) hx, h10, hOut _ 64 _ x (by decide) hx, h9, hOut _ 56 _ x (by decide) hx,
          h8, hOut _ 48 _ x (by decide) hx, h7, hOut _ 40 _ x (by decide) hx,
          h6, mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega,
                                                     by rw [heq, hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega⟩),
          h5, mem_writeU32_outside _ _ x _ (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
            (fun hin => hx ⟨by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; omega,
                            by unfold inSpan at hin; rw [hO 32 (by decide)] at hin; have : (4 : UInt64).toNat = 4 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega⟩),
          h4, hOut _ 24 _ x (by decide) hx, h3, hOut _ 16 _ x (by decide) hx, h2, hOut _ 8 _ x (by decide) hx,
          h1, mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)],
    hK⟩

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
            exact memReadBytes_u32_c sSbuf (sbuf + 32) tagU32 hTag
          have hb1 : memReadBytes sMid.mem keySeedPtr 32 = pubkeyToBytes (readPubkey s keySeedPtr) := by
            rw [memReadBytes_eq_of_mem_eq_c sMid.mem s.mem keySeedPtr 32 hKeySeedOk.2
              (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; omega))]
            exact memReadBytes_pubkey_c s keySeedPtr
          have hb2 : memReadBytes sMid.mem (sbuf + 36) 1 = [bump] := by
            unfold memReadBytes memReadBytes; rw [hMidOutSbuf (sbuf + 36) (by rw [hSbufO 36 (by decide)]; omega), hBmp]
          rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
        rw [hDec] at hSeeds; dsimp only at hSeeds
        have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
        have hPdaB : memReadBytes sMid.mem (AccountView.keyPtr pda) 32 = pubkeyToBytes (accKey s pda) := by
          rw [memReadBytes_eq_of_mem_eq_c sMid.mem s.mem (AccountView.keyPtr pda) 32 (by omega)
            (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; omega))]
          exact memReadBytes_pubkey_c s (AccountView.keyPtr pda)
        rw [hPdaB, hMidCid] at hSeeds; simp only [Bool.or_false, Bool.and_eq_true] at hSeeds; exact beq_iff_eq.mp hSeeds.1
      · cases hS3

/-- State-level tail of Op 21 (`handleClaimReward`): 3 `subU64At` updates + PDA-signed SPL
    `TransferChecked` CPI + `log64`, cleanly separated from `commitTx` lifting. -/
private theorem op21_state_tail
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {dex mkt mint vaultPda destTok tokProg : AccountView} {claimAmt logTag logArg : UInt64} {sPre sPost : SvmState}
    (hCpiEq : sPre.cpiHandler = hCpi) (hSpEq : sPre.stackSp = STACK_MEM_HI)
    (hTok : accKey sPre tokProg = splTokenProgId)
    (hNeVD : accKey sPre vaultPda ≠ accKey sPre destTok)
    (hd : DexPtrValid (AccountView.dataPtr dex)) (hm : MktPtrValid (AccountView.dataPtr mkt))
    (hLo0 : ACC_MEM_LO.toNat ≤ dex.toNat ∧ dex.toNat + 88 + 128 ≤ 2 ^ 64)
    (hLo1 : ACC_MEM_LO.toNat ≤ mkt.toNat ∧ mkt.toNat + 88 + 400 ≤ 2 ^ 64)
    (hLo4 : ACC_MEM_LO.toNat ≤ vaultPda.toNat ∧ vaultPda.toNat + 88 + 165 ≤ 2 ^ 64)
    (hLo5 : ACC_MEM_LO.toNat ≤ destTok.toNat ∧ destTok.toNat + 88 + 165 ≤ 2 ^ 64)
    (hLo6 : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 ≤ 2 ^ 64)
    (hDisjDM : dex.toNat + 88 + 128 ≤ mkt.toNat ∨ mkt.toNat + 88 + 400 ≤ dex.toNat)
    (hDisjD4 : dex.toNat + 88 + 128 ≤ vaultPda.toNat ∨ vaultPda.toNat + 88 + 165 ≤ dex.toNat)
    (hDisjD5 : dex.toNat + 88 + 128 ≤ destTok.toNat ∨ destTok.toNat + 88 + 165 ≤ dex.toNat)
    (hDisjD6 : dex.toNat + 88 + 128 ≤ tokProg.toNat ∨ tokProg.toNat + 88 ≤ dex.toNat)
    (hDisjM4 : mkt.toNat + 88 + 400 ≤ vaultPda.toNat ∨ vaultPda.toNat + 88 + 165 ≤ mkt.toNat)
    (hDisjM5 : mkt.toNat + 88 + 400 ≤ destTok.toNat ∨ destTok.toNat + 88 + 165 ≤ mkt.toNat)
    (hDisjM6 : mkt.toNat + 88 + 400 ≤ tokProg.toNat ∨ tokProg.toNat + 88 ≤ mkt.toNat)
    (hDisj45 : vaultPda.toNat + 88 + 165 ≤ destTok.toNat ∨ destTok.toNat + 88 + 165 ≤ vaultPda.toNat)
    (hOk : (do
      Program.subU64At (AccountView.dataPtr mkt) MktOff.rewardAccrued claimAmt
      Program.subU64At (AccountView.dataPtr dex) DexOff.totalRewards claimAmt
      Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance claimAmt
      let decimals ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
      let vaultBump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda claimAmt decimals TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
      let mktId ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
      log64 logTag mktId claimAmt logArg 0) sPre = .ok () sPost) :
    accOwner sPre vaultPda = splTokenProgId ∧ accOwner sPre destTok = splTokenProgId ∧
    claimAmt.toNat ≤ (sPre.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)).toNat ∧
    claimAmt.toNat ≤ (sPre.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
    sPost.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = sPre.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) - claimAmt ∧
    sPost.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = sPre.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - claimAmt ∧
    claimAmt.toNat ≤ (sPre.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF)).toNat ∧
    (sPre.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF)).toNat + claimAmt.toNat < 2 ^ 64 ∧
    sPost.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) = sPre.readU64 (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) - claimAmt ∧
    sPost.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) = sPre.readU64 (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) + claimAmt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr vaultPda + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x →
      ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (destTok + ABI.accLamportsOffset) 8 x → sPost.mem x = sPre.mem x) ∧
    (sPre.readU32 (AccountView.dataPtr vaultPda + 72) = 0 →
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x →
        ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (destTok + ABI.accLamportsOffset) 8 x → sPost.mem x = sPre.mem x) ∧
    (sPre.mem (vaultPda + ABI.accIsSignerOffset) = 0 → sPre.callerProgramId.length = 32 →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sPre dex) (sPre.readU8 (AccountView.dataPtr dex + DexOff.vaultBump)))
        sPre.callerProgramId = pubkeyToBytes (accKey sPre vaultPda)) := by
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sSub1, hSub1, k19⟩
  rcases (bind_ok_iff ..).mp k19 with ⟨_, sSub2, hSub2, k20⟩
  rcases (bind_ok_iff ..).mp k20 with ⟨_, sSub3, hSub3, k21⟩
  have k22 := bind_loadU8_ok k21; have k23 := bind_loadU8_ok k22
  rcases (bind_ok_iff ..).mp k23 with ⟨_, sCpi, hCpiCall, k24⟩
  have k25 := bind_loadU64_ok k24; unfold log64 sysLog64 at k25; injection k25 with _ hsCpi
  have hPostMem : sPost.mem = sCpi.mem := by rw [← hsCpi]
  have hPostR64 : ∀ p, sPost.readU64 p = sCpi.readU64 p := fun p => by simp [SvmState.readU64, SvmState.readU32, hPostMem]
  have hPD0 := dataPtr_toNat_of_lt (a := dex) (by omega); have hPD1 := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have hPD4 := dataPtr_toNat_of_lt (a := vaultPda) (by omega); have hPD5 := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have ⟨hM1, hSp1, _⟩ := subU64At_step hm (by decide) hSub1
  have ⟨hM2, hSp2, _⟩ := subU64At_step hd (by decide) hSub2
  have ⟨hM3, hSp3, _⟩ := subU64At_step hd (by decide) hSub3
  have ⟨_, hEqS1⟩ := (prog_subU64At_ok_iff ..).mp hSub1
  have ⟨hLe2, hEqS2⟩ := (prog_subU64At_ok_iff ..).mp hSub2
  have ⟨hLe3, hEqS3⟩ := (prog_subU64At_ok_iff ..).mp hSub3
  have hSub3Out : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x →
      ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
      sSub3.mem x = sPre.mem x := fun x h1 h2 h3 => (hM3 x h3).trans ((hM2 x h2).trans (hM1 x h1))
  have hSub3Meta : sSub3.cpiHandler = hCpi ∧ sSub3.callerProgramId = sPre.callerProgramId ∧ sSub3.stackSp = STACK_MEM_HI :=
    ⟨by rw [hEqS3, hEqS2, hEqS1]; exact hCpiEq, by rw [hEqS3, hEqS2, hEqS1]; rfl, hSp3.trans (hSp2.trans (hSp1.trans hSpEq))⟩
  have hInSub3 : ∀ x : UInt64,
      (inSpan (AccountView.dataPtr mkt + MktOff.rewardAccrued) 8 x → mkt.toNat + 88 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 + 400) ∧
      (inSpan (AccountView.dataPtr dex + DexOff.totalRewards) 8 x → dex.toNat + 88 ≤ x.toNat ∧ x.toNat < dex.toNat + 88 + 128) ∧
      (inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x → dex.toNat + 88 ≤ x.toNat ∧ x.toNat < dex.toNat + 88 + 128) := fun x => by
    have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.rewardAccrued.toNat = 304 := rfl
    have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (unfold inSpan at h; rw [u64_add_toNat_noWrap (by omega)] at h; omega)
  have hSub3Disj : ∀ (p : AccountView) (sz : Nat),
      (dex.toNat + 88 + 128 ≤ p.toNat ∨ p.toNat + 88 + sz ≤ dex.toNat) →
      (mkt.toNat + 88 + 400 ≤ p.toNat ∨ p.toNat + 88 + sz ≤ mkt.toNat) →
      ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → sSub3.mem x = sPre.mem x := fun p sz hD hM x hx1 hx2 =>
    hSub3Out x (fun hin => by have := (hInSub3 x).1 hin; rcases hM with h | h <;> omega)
      (fun hin => by have := (hInSub3 x).2.1 hin; rcases hD with h | h <;> omega)
      (fun hin => by have := (hInSub3 x).2.2 hin; rcases hD with h | h <;> omega)
  have hSub3_4 := hSub3Disj vaultPda 165 hDisjD4 hDisjM4
  have hSub3_5 := hSub3Disj destTok 165 hDisjD5 hDisjM5
  have hKeyEq : ∀ (p : AccountView) (sz : Nat), p.toNat + 88 + sz ≤ 2 ^ 64 →
      (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + sz → sSub3.mem x = sPre.mem x) →
      accKey sSub3 p = accKey sPre p := fun p sz hNW hEq => by
    have hK := keyPtr_toNat_of_lt (a := p) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hVpKeyEq := hKeyEq vaultPda 165 hLo4.2 hSub3_4
  have hCpiSpec := cpiPolicyAgave_tokenTransferCheckedSigned_ok hPol tokProg vaultPda mint destTok vaultPda claimAmt
    (sSub3.readU8 (AccountView.dataPtr dex + DexOff.decimals)) TAG_DEX_VAULT (AccountView.keyPtr dex)
    (sSub3.readU8 (AccountView.dataPtr dex + DexOff.vaultBump)) sSub3 sCpi hSub3Meta.1
    (by rw [hSub3Meta.2.2]; decide) (by rw [hSub3Meta.2.2]; exact Nat.le_refl _)
    ((hKeyEq tokProg 0 hLo6.2 (hSub3Disj tokProg 0 hDisjD6 hDisjM6)).trans hTok)
    (by rw [hVpKeyEq, hKeyEq destTok 165 hLo5.2 hSub3_5]; exact hNeVD)
    hLo4 hLo5 hLo6 ⟨hLo4.1, by omega⟩ ⟨by have := keyPtr_toNat_of_lt (a := dex) (by omega); omega, by have := keyPtr_toNat_of_lt (a := dex) (by omega); omega⟩
    hDisj45 hCpiCall
  rcases hCpiSpec with ⟨hOwnV', hOwnDt', hAmtLeV', hNoOvDt', hPostV', hPostDt', hCpiF, hDel0F', hPdaF'⟩
  have hPre64 : ∀ (p : AccountView), p.toNat + 88 + 165 ≤ 2 ^ 64 →
      (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + 165 → sSub3.mem x = sPre.mem x) →
      sSub3.readU64 (AccountView.dataPtr p + SPL_TOKEN_AMOUNT_OFF) = sPre.readU64 (AccountView.dataPtr p + SPL_TOKEN_AMOUNT_OFF) := fun p hNW hEq => by
    have hD := dataPtr_toNat_of_lt (a := p) (by omega)
    have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD]; rfl
    exact readU64_eq_of_memEqRange (by change (AccountView.dataPtr p + 64).toNat + 8 ≤ 2 ^ 64; omega) fun x hx =>
      hEq x (by unfold inSpan at hx; change (AccountView.dataPtr p + 64).toNat ≤ _ ∧ _ at hx; omega)
        (by unfold inSpan at hx; change _ ∧ x.toNat < (AccountView.dataPtr p + 64).toNat + (8 : UInt64).toNat at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hPreV64 := hPre64 vaultPda hLo4.2 hSub3_4; have hPreDt64 := hPre64 destTok hLo5.2 hSub3_5
  have hSub2TR : sSub1.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) = sPre.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) :=
    readU64_eq_of_memEqRange (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
      fun x hx => hM1 x (fun hin => by have h1 := (hInSub3 x).1 hin; have h2 := (hInSub3 x).2.1 hx; rcases hDisjDM with h | h <;> omega)
  have hSub3VB : sSub2.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) = sPre.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) := by
    have hVB_NW := (hd.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)).2.1
    exact (readU64_eq_of_memEqRange hVB_NW fun x hx => hM2 x (fun hin => by
      have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl
      unfold inSpan at hx hin; rw [u64_add_toNat_noWrap (by omega), hPD0] at hx hin; omega)).trans
      (readU64_eq_of_memEqRange hVB_NW fun x hx => hM1 x (fun hin => by have h1 := (hInSub3 x).1 hin; have h2 := (hInSub3 x).2.2 hx; rcases hDisjDM with h | h <;> omega))
  have hCpiOn0 : ∀ x : UInt64, dex.toNat ≤ x.toNat → x.toNat < dex.toNat + 88 + 128 → sPost.mem x = sSub3.mem x := fun x hx1 hx2 => by
    have : (64 : UInt64).toNat = 64 := rfl; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [hPostMem]; exact hCpiF x (by omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD4] at hin; rcases hDisjD4 with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD5] at hin; rcases hDisjD5 with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hDisjD4 with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega)] at hin; rcases hDisjD5 with h | h <;> omega)
  have hOwnEq : ∀ (p : AccountView), p.toNat + 88 + 165 ≤ 2 ^ 64 →
      (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 + 165 → sSub3.mem x = sPre.mem x) →
      accOwner sSub3 p = splTokenProgId → accOwner sPre p = splTokenProgId := fun p hNW hEq hO => by
    have hOp := ownerPtr_toNat_of_lt (a := p) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => (hEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)).symm).trans hO
  refine ⟨hOwnEq vaultPda hLo4.2 hSub3_4 hOwnV', hOwnEq destTok hLo5.2 hSub3_5 hOwnDt',
    by rwa [hSub2TR] at hLe2, by rwa [hSub3VB] at hLe3,
    by have hNW := (hd.off_noWrap (off := DexOff.totalRewards) (w := 8) (by decide) (by decide)).2.1
       rw [readU64_eq_of_memEqRange hNW fun x hx => hCpiOn0 x (by have := (hInSub3 x).2.1 hx; omega) (by have := (hInSub3 x).2.1 hx; omega),
           readU64_eq_of_memEqRange hNW fun x hx => hM3 x (fun hin => by have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalRewards.toNat = 120 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; unfold inSpan at hx hin; rw [u64_add_toNat_noWrap (by omega), hPD0] at hx hin; omega),
           hEqS2, SvmState.readU64_writeU64_same, hSub2TR],
    by have hNW := (hd.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)).2.1
       rw [readU64_eq_of_memEqRange hNW fun x hx => hCpiOn0 x (by have := (hInSub3 x).2.2 hx; omega) (by have := (hInSub3 x).2.2 hx; omega),
           hEqS3, SvmState.readU64_writeU64_same, hSub3VB],
    by rwa [hPreV64] at hAmtLeV', by rwa [hPreDt64] at hNoOvDt',
    by rw [hPostR64, ← hPreV64]; exact hPostV', by rw [hPostR64, ← hPreDt64]; exact hPostDt',
    fun x hx h1 h2 h3 h4 h5 h6 h7' => by rw [hPostMem]; exact (hCpiF x hx h4 h5 h6 h7').trans (hSub3Out x h1 h2 h3),
    fun hDel0 => by
      have hP72 : (AccountView.dataPtr vaultPda + 72).toNat = vaultPda.toNat + 160 := by
        rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hPD4]; rfl
      have hTight := (hDel0F' ((readU32_eq_of_memEqRange (by omega) fun x hx => hSub3_4 x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; omega)).trans hDel0)).2
      exact fun x hx h1 h2 h3 h4 h5 h6 h7' => by rw [hPostMem]; exact (hTight x hx h4 h5 h6 h7').trans (hSub3Out x h1 h2 h3),
    fun hNoSig hCidLen => by
      have hS1 := u64_add_toNat_noWrap (a := vaultPda) (b := ABI.accIsSignerOffset) (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
      have hPda := hPdaF' ((hSub3_4 _ (by omega) (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)).trans hNoSig) (by rw [hSub3Meta.2.1]; exact hCidLen)
      have hBmpEq : sSub3.readU8 (AccountView.dataPtr dex + DexOff.vaultBump) = sPre.readU8 (AccountView.dataPtr dex + DexOff.vaultBump) := by
        have h5 : (AccountView.dataPtr dex + DexOff.vaultBump).toNat = dex.toNat + 93 := by
          rw [u64_add_toNat_noWrap (by have : DexOff.vaultBump.toNat = 5 := rfl; omega), hPD0]; rfl
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSub3Out _ (fun hin => by have := (hInSub3 _).1 hin; rcases hDisjDM with h | h <;> omega)
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.totalRewards.toNat = 120 := rfl; omega), hPD0] at hin; have : DexOff.totalRewards.toNat = 120 := rfl; omega)
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega), hPD0] at hin; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      have hKDex := keyPtr_toNat_of_lt (a := dex) (by omega)
      have hDexKeyEq : readPubkey sSub3 (AccountView.keyPtr dex) = accKey sPre dex :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => hSub3Out x
          (fun hin => by have := (hInSub3 x).1 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; rcases hDisjDM with h | h <;> omega)
          (fun hin => by have := (hInSub3 x).2.1 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
          (fun hin => by have := (hInSub3 x).2.2 hin; unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; omega)
      rw [hSub3Meta.2.1, hBmpEq, hDexKeyEq, hVpKeyEq] at hPda; exact hPda⟩

/-- Chain-level post-state facts for Op 21 (`handleClaimReward`), directly on `AgaveTxBounds`
    using `Spec.requireDexAcct_ok`, `Spec.requireMktAcct_ok`, `op21_state_tail`, and `HandlerFootprint`. -/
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
  let sPre := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix df.percProgId hCpi hB
  have hSL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  unfold Program.handleClaimReward at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨⟨dex, mkt, rewAuth, mint, vaultPda, destTok, tokProg, ixSlice, progId⟩, s1, hParse, k1⟩
  obtain ⟨hs1, h7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  subst hs1; have hM7 : 7 ≤ metas.length := by omega
  have ⟨_, k2⟩ := bind_require_ok k1
  rcases (bind_ok_iff ..).mp k2 with ⟨_, _, hSig, k3⟩; rcases (prog_requireSigner_ok_iff ..).mp hSig with ⟨_, rfl⟩
  rcases (bind_ok_iff ..).mp k3 with ⟨_, _, hWD, k4⟩; rcases (prog_requireWritable_ok_iff ..).mp hWD with ⟨hWDB, rfl⟩
  rcases (bind_ok_iff ..).mp k4 with ⟨_, _, hWM, k5⟩; rcases (prog_requireWritable_ok_iff ..).mp hWM with ⟨hWMB, rfl⟩
  rcases (bind_ok_iff ..).mp k5 with ⟨_, _, hWV, k6⟩; rcases (prog_requireWritable_ok_iff ..).mp hWV with ⟨hWVB, rfl⟩
  rcases (bind_ok_iff ..).mp k6 with ⟨_, _, hWT, k7⟩; rcases (prog_requireWritable_ok_iff ..).mp hWT with ⟨hWTB, rfl⟩
  rcases (bind_ok_iff ..).mp k7 with ⟨_, _, hCD, k8⟩; have hs7 := ((prog_checkOwnedMagic_ok_iff ..).mp hCD).2.2.2; subst hs7
  rcases (bind_ok_iff ..).mp k8 with ⟨_, _, hCM, k9⟩; have hs8 := ((prog_checkOwnedMagic_ok_iff ..).mp hCM).2.2.2; subst hs8
  rcases (bind_ok_iff ..).mp k9 with ⟨_, _, hDM, k10⟩; have hs9 := ((prog_requireKeyEq_ok_iff ..).mp hDM).2; subst hs9
  rcases (bind_ok_iff ..).mp k10 with ⟨_, _, hVM, k11⟩; rcases (prog_checkDexVaultAndMint_ok_iff ..).mp hVM with ⟨_, _, _, hTok, _, hVpR, rfl⟩
  rcases (bind_ok_iff ..).mp k11 with ⟨_, _, hNe, k12⟩; rcases (prog_requireKeyNe_ok_iff ..).mp hNe with ⟨hDestNeVp, rfl⟩
  rcases (bind_ok_iff ..).mp k12 with ⟨_, _, hPZ, k13⟩; rcases (prog_pubkeyIsZero_ok_iff ..).mp hPZ with ⟨_, rfl⟩
  have ⟨_, k14⟩ := bind_require_ok k13
  rcases (bind_ok_iff ..).mp k14 with ⟨_, _, hRA, k15⟩; rcases (prog_requireKeyEq_ok_iff ..).mp hRA with ⟨_, rfl⟩
  have ⟨_, k18⟩ := bind_require_ok (bind_loadU64_ok (bind_loadU64_ok k15))
  let claimAmt := if (sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1) == 0) = true
                  then sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rewardAccrued)
                  else sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  obtain ⟨d0, hd0, hLiveD0, hd', _, _, _⟩ := Spec.requireDexAcct_ok (serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi) hB (by omega) hnd0 hCD
  obtain ⟨m0, hm0, hLiveM0, _, hm', _, _, _⟩ := Spec.requireMktAcct_ok (serializeTxWithCpi_mem c metas signers ix df.percProgId hCpi) hB (by omega) (by omega) hnd0 hnd1 hCM hDM
  have hLiveD : ∃ a, c.accts (metas[0]'(by omega)).key = some a ∧ a.owner = df.percProgId ∧ a.data.size = DexOff.size.toNat ∧ acctMagic a = MAGIC_DEX := ⟨d0, hd0, hLiveD0.1, hLiveD0.2.1, hLiveD0.2.2⟩
  have hLiveM : ∃ a, c.accts (metas[1]'(by omega)).key = some a ∧ a.owner = df.percProgId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET := ⟨m0, hm0, hLiveM0.1, hLiveM0.2.1, hLiveM0.2.2⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (by rw [serializeTxWithCpi_readU8] at hWDB; exact hWDB)
  have hWrt1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1 (by rw [serializeTxWithCpi_readU8] at hWMB; exact hWMB)
  have hWrt4 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4 (by rw [serializeTxWithCpi_readU8] at hWVB; exact hWVB)
  have hWrt5 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 5) (by omega) hnd5 (by rw [serializeTxWithCpi_readU8] at hWTB; exact hWTB)
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 1) (by omega) hnd1
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 6) (by omega) hnd6
  have hSz0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = 128 := by unfold Chain.acctOrEmpty; rw [hd0]; exact hLiveD0.2.1
  have hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 400 := by unfold Chain.acctOrEmpty; rw [hm0]; exact hLiveM0.2.1
  have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have hSlotDisj : ∀ (a b : Nat) (ha : a < metas.length) (hb : b < metas.length) (hne : a ≠ b)
      (hnda : ((txAccSpecs c metas signers)[a]'(by rw [hSL]; exact ha)).isDup = false)
      (hndb : ((txAccSpecs c metas signers)[b]'(by rw [hSL]; exact hb)).isDup = false)
      (sa sb : Nat), sa ≤ (c.acctOrEmpty (metas[a]'ha).key).data.size + 10240 → sb ≤ (c.acctOrEmpty (metas[b]'hb).key).data.size + 10240 →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat + 88 + sa ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b).toNat + 88 + sb ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a).toNat := fun a b ha hb hne hnda hndb sa sb hsa hsb => by
    rcases serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB ha hb hne hnda hndb with hL | hR'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
  have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  obtain ⟨hOV, hODt, hLeTR, hLeVB, hPostTR, hPostVB, hAmtLeV, hNoOvDt, hPostV, hPostDt, hF, hDel0F, hPdaF⟩ :=
    op21_state_tail hPol (sPre := sPre) rfl rfl hTok (by rw [hVpR]; exact Ne.symm hDestNeVp) hd' hm'
      ⟨hI0.1, by have := hI0.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩ ⟨hI4.1, by have := hI4.2.1; omega⟩
      ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩
      (hSlotDisj 0 1 (by omega) (by omega) (by decide) hnd0 hnd1 128 400 (by omega) (by omega))
      (hSlotDisj 0 4 (by omega) (by omega) (by decide) hnd0 hnd4 128 165 (by omega) (by omega))
      (hSlotDisj 0 5 (by omega) (by omega) (by decide) hnd0 hnd5 128 165 (by omega) (by omega))
      (hSlotDisj 0 6 (by omega) (by omega) (by decide) hnd0 hnd6 128 0 (by omega) (by omega))
      (hSlotDisj 1 4 (by omega) (by omega) (by decide) hnd1 hnd4 400 165 (by omega) (by omega))
      (hSlotDisj 1 5 (by omega) (by omega) (by decide) hnd1 hnd5 400 165 (by omega) (by omega))
      (hSlotDisj 1 6 (by omega) (by omega) (by decide) hnd1 hnd6 400 0 (by omega) (by omega))
      (hSlotDisj 4 5 (by omega) (by omega) (by decide) hnd4 hnd5 165 165 (by omega) (by omega)) k18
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
  have hMemDirty : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false →
        ((metas[i]'hi).key = (metas[0]'(by omega)).key ∨ (metas[i]'hi).key = (metas[1]'(by omega)).key ∨
         (metas[i]'hi).key = (metas[4]'(by omega)).key ∨ (metas[i]'hi).key = (metas[5]'(by omega)).key) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := fun x hx hDisj => by
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [hF x hx
      (fun hin => hDisj 1 (by omega) hnd1 (Or.inr (Or.inl rfl)) (dataField_inSlotFull hI1.2.1 (by rw [hSz1]; decide) hin))
      (fun hin => hDisj 0 (by omega) hnd0 (Or.inl rfl) (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin))
      (fun hin => hDisj 0 (by omega) hnd0 (Or.inl rfl) (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin))
      (fun hin => hDisj 4 (by omega) hnd4 (Or.inr (Or.inr (Or.inl rfl))) (by
        unfold inSpan at hin; unfold inSlotFull inSpanNat
        rw [u64_add_toNat_noWrap (by have := hI4.2.1; omega), hPD4] at hin; omega))
      (fun hin => hDisj 5 (by omega) hnd5 (Or.inr (Or.inr (Or.inr rfl))) (by
        unfold inSpan at hin; unfold inSlotFull inSpanNat
        rw [u64_add_toNat_noWrap (by have := hI5.2.1; omega), hPD5] at hin; omega))
      (fun hin => hDisj 4 (by omega) hnd4 (Or.inr (Or.inr (Or.inl rfl))) (lamports_inSlotFull hI4.2.1 hin))
      (fun hin => hDisj 5 (by omega) hnd5 (Or.inr (Or.inr (Or.inr rfl))) (lamports_inSlotFull hI5.2.1 hin)),
      serializeTxWithCpi_mem]
  have hOtherNoneSz0 : ∀ k a', k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key →
      k ≠ (metas[4]'(by omega)).key → k ≠ (metas[5]'(by omega)).key →
      c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 :=
    fun k a' h0 h1 h4 h5 hNone hPost =>
      (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix df.percProgId sPost
        (fun k => k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key ∨
                  k = (metas[4]'(by omega)).key ∨ k = (metas[5]'(by omega)).key) hB hMemDirty
        (fun h => by rcases h with h | h | h | h; exact h0 h; exact h1 h; exact h4 h; exact h5 h) hNone hPost).1
  -- Post-state of dex (slot 0), mkt (slot 1), vaultPda (slot 4), destTok (slot 5)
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
    have h64n : (64 : UInt64).toNat = 64 := rfl; have h65n : (65 : UInt64).toNat = 65 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    refine ⟨fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 1) (j := i) (by omega) hi (Ne.symm hne) hnd1 hndi hx (dataField_inSlotFull hI1.2.1 (by rw [hSz1]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := i) (by omega) hi (Ne.symm hne) hnd0 hndi hx (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 0) (j := i) (by omega) hi (Ne.symm hne) hnd0 hndi hx (dataField_inSlotFull hI0.2.1 (by rw [hSz0]; decide) hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 4) (j := i) (by omega) hi (Ne.symm hne) hnd4 hndi hx (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have := hI4.2.1; omega), hPD4] at hin; omega),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := i) (by omega) hi (Ne.symm hne) hnd5 hndi hx (by unfold inSpan at hin; unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have := hI5.2.1; omega), hPD5] at hin; omega),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 4) (j := i) (by omega) hi (Ne.symm hne) hnd4 hndi hx (lamports_inSlotFull hI4.2.1 hin),
      fun hne hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB (i := 5) (j := i) (by omega) hi (Ne.symm hne) hnd5 hndi hx (lamports_inSlotFull hI5.2.1 hin)⟩
  have hMetaEq : ∀ (i : Nat) (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false),
      ∀ x, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro i hi hndi x hx
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hIn := inSlotHeaderOrData_sub_inSlotFull hIi.2.1 (inSlotOwnerDataLen_sub_inSlotHeaderOrData hx)
    have hDisj := hSlotMemAgree i hi hndi x hIn
    have hRng := hOwnLenRange _ x (by have := hIi.2.1; omega) hx
    have hD8 : ∀ (j : Nat) (hj : j < metas.length) (off w : UInt64), j = i → off.toNat + w.toNat ≤ 10240 →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x := fun j hj off w heq ho hin => by
      subst heq; have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIi.2.1; omega)
      unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have := hIi.2.1; omega), hPD] at hin; rcases hRng with h1 | h2 <;> omega
    have hL8 : ∀ (j : Nat), j = i → ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x := fun j heq hin => by
      subst heq; unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have := hIi.2.1; omega)] at hin
      have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases hRng with h1 | h2 <;> omega
    rw [hF x (inSlotFull_ge_accLo hIi.1 hIn)
      (if h : i = 1 then hD8 1 (by omega) MktOff.rewardAccrued 8 h.symm (by decide) else hDisj.1 h)
      (if h : i = 0 then hD8 0 (by omega) DexOff.totalRewards 8 h.symm (by decide) else hDisj.2.1 h)
      (if h : i = 0 then hD8 0 (by omega) DexOff.vaultBalance 8 h.symm (by decide) else hDisj.2.2.1 h)
      (if h : i = 4 then hD8 4 (by omega) 64 65 h.symm (by decide) else hDisj.2.2.2.1 h)
      (if h : i = 5 then hD8 5 (by omega) 64 8 h.symm (by decide) else hDisj.2.2.2.2.1 h)
      (if h : i = 4 then hL8 4 h.symm else hDisj.2.2.2.2.2.1 h)
      (if h : i = 5 then hL8 5 h.symm else hDisj.2.2.2.2.2.2 h), serializeTxWithCpi_mem]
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
    obtain ⟨dAcct', hCommit, hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[0]'(by omega)).key dAcct hB hOld
        0 (by omega) rfl hnd0 hWrt0 (fun x hx => hMetaEq 0 (by omega) hnd0 x (Or.inl hx)) (fun x hx => hMetaEq 0 (by omega) hnd0 x (Or.inr hx))
    have hPreTR : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) = acctDexTotalRewards dAcct := by
      rw [serializeTxWithCpi_readU64]; have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := 120) (by omega); rwa [hOr] at h
    have hPreVB : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dAcct := by
      rw [serializeTxWithCpi_readU64]; have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0 (off := 88) (by omega); rwa [hOr] at h
    have hLeTR' : claimAmt.toNat ≤ (acctDexTotalRewards dAcct).toNat := by rw [← hPreTR]; exact hLeTR
    have hLeVB' : claimAmt.toNat ≤ (acctDexVaultBalance dAcct).toNat := by rw [← hPreVB]; exact hLeVB
    refine ⟨dAcct', hCommit, hOwn', hSz', fun i hiOut => ?_, hLeTR', hLeVB', ?_, ?_⟩
    · by_cases hi : i < dAcct.data.size
      · rw [hByte' i hi]
        have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hOr] at hNW0; omega), hPD0]
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'(by omega)).key).data.size
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat i) := by unfold inSlotFull inSpanNat; rw [hAi, hOr]; omega
        have hDisj := hSlotMemAgree 0 (by omega) hnd0 _ hIn0
        rw [hF _ (inSlotFull_ge_accLo hI0.1 hIn0) (hDisj.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.totalRewards.toNat = 120 := rfl; omega), hPD0, hAi] at hin; have : DexOff.totalRewards.toNat = 120 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : DexOff.vaultBalance.toNat = 88 := rfl; omega), hPD0, hAi] at hin; have : DexOff.vaultBalance.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (hDisj.2.2.2.1 (by decide)) (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]
        have hb := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rwa [hOr] at hb
      · unfold byteArrayRead; have hi' : ¬ (i < dAcct'.data.size) := by rw [hSz']; exact hi
        simp only [hi, hi', ↓reduceDIte]
    · have h := hU64' 120 (by rw [← hOr, hSz0]; decide)
      change acctDexTotalRewards dAcct' = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalRewards) at h
      rw [h, hPostTR, hPreTR, u64_sub_toNat_noWrap hLeTR']; omega
    · have h := hU64' 88 (by rw [← hOr, hSz0]; decide)
      change acctDexVaultBalance dAcct' = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) at h
      rw [h, hPostVB, hPreVB, u64_sub_toNat_noWrap hLeVB']; omega
  -- Post-state of mkt (slot 1): ONLY MktOff.rewardAccrued (`[304..312)`) changes!
  have hMktPost : ∀ mAcct, c.accts (metas[1]'(by omega)).key = some mAcct →
      ∃ mAcct', (commitTx c metas signers sPost).accts (metas[1]'(by omega)).key = some mAcct' ∧
        mAcct'.owner = mAcct.owner ∧ mAcct'.data.size = mAcct.data.size ∧
        (∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead mAcct'.data i = byteArrayRead mAcct.data i) := by
    intro mAcct hOld
    have hOr : c.acctOrEmpty (metas[1]'(by omega)).key = mAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNW1 := hI1.2.1
    obtain ⟨mAcct', hCommit, hOwn', hSz', _, hByte', _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[1]'(by omega)).key mAcct hB hOld
        1 (by omega) rfl hnd1 hWrt1 (fun x hx => hMetaEq 1 (by omega) hnd1 x (Or.inl hx)) (fun x hx => hMetaEq 1 (by omega) hnd1 x (Or.inr hx))
    refine ⟨mAcct', hCommit, hOwn', hSz', fun i hiOut => ?_⟩
    by_cases hi : i < mAcct.data.size
    · rw [hByte' i hi]
      have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hOr] at hNW1; omega), hPD1]
      have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'(by omega)).key).data.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat i) := by unfold inSlotFull inSpanNat; rw [hAi, hOr]; omega
      have hDisj := hSlotMemAgree 1 (by omega) hnd1 _ hIn1
      rw [hF _ (inSlotFull_ge_accLo hI1.1 hIn1)
        (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by have : MktOff.rewardAccrued.toNat = 304 := rfl; omega), hPD1, hAi] at hin; have : MktOff.rewardAccrued.toNat = 304 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide)) (hDisj.2.2.2.1 (by decide)) (hDisj.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.1 (by decide)) (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]
      have hb := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rwa [hOr] at hb
    · unfold byteArrayRead; have hi' : ¬ (i < mAcct'.data.size) := by rw [hSz']; exact hi
      simp only [hi, hi', ↓reduceDIte]
  -- Post-state of SPL slots 4 & 5: owner stays `splTokenProgId ≠ df.percProgId`!
  have hSplOwnerPost : ∀ (i : Nat) (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false)
      (hWrti : metaIsWritable metas (metas[i]'hi).key = true) (hCase : i = 4 ∨ i = 5) {a' : ChainAcct},
      (commitTx c metas signers sPost).accts (metas[i]'hi).key = some a' → a'.owner = splTokenProgId := by
    intro i hi hndi hWrti hCase a' hPost
    have hCommit := commitTx_writable_at_slot c metas signers sPost hWrti hi rfl hndi; rw [hCommit] at hPost; cases hPost
    rw [readChainAcctFromSlot_owner]
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hOwnP := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hIi.2.1; omega)
    have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; have := hIi.2.1; omega)
    rw [readPubkey_eq_of_memEqRange (s2 := serializeTx c metas signers ix df.percProgId) (by have := hIi.2.1; omega) (fun x hx =>
      hMetaEq i hi hndi x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [h40]; rw [hOwnP] at hx; have : (40 : UInt64).toNat = 40 := rfl; have : (32 : UInt64).toNat = 32 := rfl; omega))),
      hIi.2.2.2.2.1]
    rcases hCase with rfl | rfl; exact hOwnV_chain; exact hOwnDt_chain
  -- Helper: SPL slot 4/5 post-state readback when `c.accts (metas[i]).key = some vAcct` and `vAcct.isInitSplTokenV1`
  have hSplSlotPost : ∀ (i : Nat) (hi : i < metas.length) (hndi : ((txAccSpecs c metas signers)[i]'(by rw [hSL]; exact hi)).isDup = false)
      (hWrti : metaIsWritable metas (metas[i]'hi).key = true) (vAcct : ChainAcct), c.accts (metas[i]'hi).key = some vAcct →
      vAcct.isInitSplTokenV1 → vAcct.splDelegateOpt = 0 → (i = 4 ∨ i = 5) →
      ∃ vAcct', (commitTx c metas signers sPost).accts (metas[i]'hi).key = some vAcct' ∧
        vAcct'.isInitSplTokenV1 ∧ vAcct'.splMint = vAcct.splMint ∧ vAcct'.splOwner = vAcct.splOwner ∧
        vAcct'.splDelegateOpt = 0 ∧ vAcct'.splAmount = splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) := by
    intro i hi hndi hWrti vAcct hOld hInit hDel0 hCase
    have hIi := serializeTx_slot_info c metas signers ix df.percProgId hB hi hndi
    have hOr : c.acctOrEmpty (metas[i]'hi).key = vAcct := by unfold Chain.acctOrEmpty; rw [hOld]
    have hNWi := hIi.2.1; have hPDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
    have h72n : ABI.accLamportsOffset.toNat = 72 := rfl; have h64n : (64 : UInt64).toNat = 64 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨vAcct', hCommit, hOwn', hSz', _, hByte', _, _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[i]'hi).key vAcct hB hOld
        i hi rfl hndi hWrti (fun x hx => hMetaEq i hi hndi x (Or.inl hx)) (fun x hx => hMetaEq i hi hndi x (Or.inr hx))
    have hNonAmt : ∀ o : Nat, o < 165 → (o < 64 ∨ 72 ≤ o) → byteArrayRead vAcct'.data o = byteArrayRead vAcct.data o := by
      intro o ho hNA; rw [hByte' o (by rw [hInit.2.1]; exact ho)]
      have hAo : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + UInt64.ofNat o).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + o := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hOr, hInit.2.1] at hNWi; omega), hPDi]
      have hIn : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + UInt64.ofNat o) := by unfold inSlotFull inSpanNat; rw [hAo, hOr, hInit.2.1]; omega
      have hDisj := hSlotMemAgree i hi hndi _ hIn
      have hb := hIi.2.2.2.2.2.2.2.2.2 o (by rw [hOr, hInit.2.1]; exact ho); rw [hOr] at hb
      rcases hCase with rfl | rfl
  -- In `op21_post_facts`, `hDel0F` directly returns the tight frame (no `obtain ⟨_, hTight⟩`).
      · have hDelS : sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 72) = 0 := by
          change (serializeTxWithCpi c metas signers ix df.percProgId hCpi).readU32 _ = 0
          rw [serializeTxWithCpi_readU32]; have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB (j := 4) (by omega) hnd4 (off := 72) (by rw [hOr, hInit.2.1]; decide); rw [hOr] at h; exact h.trans hDel0
        have hTight := hDel0F hDelS
        rw [hTight _ (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD4, hAo] at hin; omega) (hDisj.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hAo] at hin; omega) (hDisj.2.2.2.2.2.2 (by decide)), serializeTxWithCpi_mem]; exact hb
      · rw [hF _ (inSlotFull_ge_accLo hIi.1 hIn) (hDisj.1 (by decide)) (hDisj.2.1 (by decide)) (hDisj.2.2.1 (by decide)) (hDisj.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hPD5, hAo] at hin; omega) (hDisj.2.2.2.2.2.1 (by decide))
          (fun hin => by unfold inSpan at hin; rw [u64_add_toNat_noWrap (by omega), hAo] at hin; omega), serializeTxWithCpi_mem]; exact hb
    refine ⟨vAcct', hCommit, ⟨hOwn'.trans hInit.1, hSz'.trans hInit.2.1, (hNonAmt 108 (by decide) (Or.inr (by decide))).trans hInit.2.2⟩,
      Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => by simpa using hNonAmt j (by omega) (Or.inl (by omega)),
      Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hNonAmt (32 + j) (by omega) (Or.inl (by omega)),
      (Spec.byteArrayReadU32_eq_of_bytes fun j hj => hNonAmt (72 + j) (by omega) (Or.inr (by omega))).trans hDel0, ?_⟩
    unfold ChainAcct.splAmount splBalance SPL_TOKEN_AMOUNT_OFF; exact hU64' 64 (by rw [hInit.2.1]; decide)
  refine ⟨(metas[0]'(by omega)).key, (metas[1]'(by omega)).key, (metas[4]'(by omega)).key, (metas[5]'(by omega)).key,
    claimAmt.toNat, hLiveD, hLiveM, hOwnV_chain, hOwnDt_chain,
    fun k h0 h1 h4 h5 hNotN => commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost
      (fun k => k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key ∨
                k = (metas[4]'(by omega)).key ∨ k = (metas[5]'(by omega)).key) hB hMemDirty
      (fun h => by rcases h with (h | h | h | h) | hN; exact h0 h; exact h1 h; exact h4 h; exact h5 h; exact hNotN hN),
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

private noncomputable def op21_bundle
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
    { _s : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) } := by
  have hFacts := op21_post_facts df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk
  have hF1 := hFacts.choose_spec
  have hF2 := hF1.choose_spec
  have hF3 := hF2.choose_spec
  have hF4 := hF3.choose_spec
  have hF0 := hF4.choose_spec
  generalize hF4.choose = amt at hF0
  generalize hF3.choose = k5 at hF0
  generalize hF2.choose = k4 at hF0
  generalize hF1.choose = k1 at hF0
  generalize hFacts.choose = k0 at hF0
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
  have hMktInv := fun (m1 m2 : ChainAcct) (hB' : ∀ i : Nat, (i < 304 ∨ 312 ≤ i) → byteArrayRead m2.data i = byteArrayRead m1.data i) =>
    mkt_coreBytes_eq_invs (progId := df.percProgId) (m1 := m1) (m2 := m2) (fun i _ hI => hB' i hI)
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
  refine ⟨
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
    dirtyKeys := dirtyKeysWithNew c metas (fun k => k = k0 ∨ k = k1 ∨ k = k4 ∨ k = k5)
    untouchedPres := fun k hk =>
      hUntouched k (fun h => hk (Or.inl (Or.inl h))) (fun h => hk (Or.inl (Or.inr (Or.inl h))))
        (fun h => hk (Or.inl (Or.inr (Or.inr (Or.inl h))))) (fun h => hk (Or.inl (Or.inr (Or.inr (Or.inr h)))))
        (fun h => hk (Or.inr h))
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
    mktMaxFrontPres := fun mKey a1 a2 h1 h2 hMF hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact (hMktInv a1 a2 hB1).2.2.2.2.2.2.2.2.2.2.1 hL1 hMF hLive2
      · rw [hm1] at h1; cases h1; exact hMF hLive2
    mktPotMutexPres := fun mKey a1 a2 h1 h2 hPM hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        exact mkt_coreBytes_eq_potMutex (fun i _ hI => hB1 i hI) hL1 hPM hLive2
      · rw [hm1] at h1; cases h1; exact hPM hLive2
    mktInsStep := fun mKey a1 a2 h1 h2 _ hLive1 hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1
        have hF := hMktInv a1 a2 hB1
        exact mktInsStepLaw_of_unchanged hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hLive1 hLive2
      · rw [hm1] at h1; cases h1; exact mktInsStepLaw_of_unchanged rfl rfl hLive1 hLive2
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 _ hLive2 => by
      rcases hMktPostCases mKey m2 h2 hLive2 with ⟨_, m1', hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; have hF := hMktInv m1 m2 hB1; exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1⟩
      · rw [hm1] at h1; cases h1; exact ⟨rfl, rfl, rfl⟩
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNb _ hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact (hMktInv a1 a2 hB1).2.2.2.2.2.2.2.2.1 hL1 hNb hLive2
      · rw [hm1] at h1; cases h1; exact hNb hLive2
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 _ hAdl hLive2 => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, hL1, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact (hMktInv a1 a2 hB1).2.2.2.2.2.2.2.2.2.1 hL1 hAdl hLive2
      · rw [hm1] at h1; cases h1; exact hAdl hLive2
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ _ _ _ => by
      rcases hMktPostCases mKey a2 h2 hLive2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, (hMktInv a1 a2 hB1).2.2.2.2.2.2.2.2.2.2.2 mKey⟩
      · rw [hm1] at h1; cases h1; exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
      have ⟨hNe4, hNe5⟩ := hPercNe45 pKey a1 h1 hLive.1
      have ⟨hNe0, hNe1⟩ := hPercNe01 pKey a1 h1 (by rw [hLive.2.2]; exact magic_pfl_ne_dex)
        (by rw [hLive.2.2]; exact Ne.symm magic_mkt_ne_pfl)
      exact ⟨.noop, ⟨a1, a1, h1, hOtherSome pKey a1 hNe0 hNe1 hNe4 hNe5 h1, hLive, hLive, hDex, hOwn,
        rfl, rfl, allLegsBytesEq_refl a1⟩⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      rcases hMktPostCases m a2 h2 hL2 with ⟨_, m1, hm1, _⟩ | hm1 <;> (rw [h1] at hm1; cases hm1)),
     fun m a1 h1 hL1 => by
      by_cases hEq : m = k1
      · subst hEq; obtain ⟨m2, hm2, hO, hS, hB1⟩ := hMktPost a1 h1
        exact ⟨m2, hm2, Or.inl ⟨hO.trans hL1.1, hS.trans hL1.2.1, (hMktInv a1 m2 hB1).1.trans hL1.2.2⟩⟩
      · have ⟨hNe4, hNe5⟩ := hPercNe45 m a1 h1 hL1.1
        have hNe0 : m ≠ k0 := fun hE => by obtain ⟨d0, hd0, _, _, hMagD⟩ := hLiveD; rw [hE, hd0] at h1; cases h1; exact magic_mkt_ne_dex (hL1.2.2.symm.trans hMagD)
        exact ⟨a1, hOtherSome m a1 hNe0 hEq hNe4 hNe5 h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 _ hL2 hD1 hD2 => by
      rcases hMktPostCases m a2 h2 hL2 with ⟨_, m1, hm1, _, hB1⟩ | hm1
      · rw [hm1] at h1; cases h1; exact hD2 ((hMktInv a1 a2 hB1).2.1.trans hD1)
      · rw [hm1] at h1; cases h1; exact hD2 hD1⟩⟩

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
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  (op21_bundle df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk).val

/-- **Op 21 (`handleClaimReward`) Market Lifecycle Companion**:
    Every live market stays live (only `rewardAccrued` `[304..312)` is modified on slot 1)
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
        r.mktKey = m ∧ 0 < r.shortfall) :=
  let h := (op21_bundle df c metas signers ix hCpi hPol hB hVaultNoSig hVaultUnique hOk).property
  ⟨h.1, h.2.1, fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => False.elim (h.2.2 m a1 a2 h1 h2 hL1 hL2 hD1 hD2)⟩

/-! ## 7. Op 23 (`TradeWithMatcher`) under Native `LeanSVM.Verify.CpiPolicyAgave` -/

/-! ### 7A. Unified `KernelSpecs.TradeCorePost` Bridge & Non-Resolved Status Helpers -/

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

private theorem readU8_writeU64_same_c (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by rw [UInt64.add_assoc]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by rw [UInt64.add_assoc, UInt64.add_assoc]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by rw [UInt64.add_assoc]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]

/-- Every succeeding `Program.tradeCore` enforces `mkt.status ∈ {ACTIVE, WINDDOWN}`, hence `≠ STATUS_RESOLVED`. -/
private theorem tradeCore_status_ne_resolved (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have hok := bind_loadU64_ok hok
  by_cases h0 : (s.readU8 (argsPtr + 8) == 0) = true
  · simp only [h0, ↓reduceIte] at hok
    have ⟨hSt, _⟩ := bind_require_ok hok
    rw [beq_iff_eq.mp hSt]; decide
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : (s.readU8 (argsPtr + 8) == 1) = true
    · simp only [h1, ↓reduceIte] at hok
      have ⟨hSt, _⟩ := bind_require_ok hok
      simp only [Bool.or_eq_true, beq_iff_eq] at hSt
      rcases hSt with h | h <;> (rw [h]; decide)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h23 : ((s.readU8 (argsPtr + 8) == 2) || (s.readU8 (argsPtr + 8) == 3)) = true
      · simp only [h23, ↓reduceIte] at hok
        have ⟨hSt, _⟩ := bind_require_ok hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hSt
        rcases hSt with h | h <;> (rw [h]; decide)
      · simp only [h23, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

private theorem ite_sol_cases_h {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') : (c ∧ a s = .ok r s') ∨ (¬ c ∧ b s = .ok r s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

/-- Every succeeding `Program.tradeNettedCore` (`qty > 0`) executes at least one `tradeCore` sub-call
    after stack-only setup, hence `mkt.status ≠ STATUS_RESOLVED`. -/
private theorem tradeNettedCore_status_ne_resolved (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 2232)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by
  have hStEq : ∀ {sa sb : SvmState}, AccMemUnchanged sa sb →
      sb.readU8 (mData + MktOff.status) = sa.readU8 (mData + MktOff.status) := fun hA =>
    hA (mData + MktOff.status) (by have := hm.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide); have := hm.1; omega)
  have hS64 : ∀ (subArgs off val : UInt64) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) val) := fun subArgs off val st hB ho x hx =>
    mem_writeU64_outside_span st _ x _ (by have := STACK_MEM_HI.toNat_lt; rw [u64_add_toNat_noWrap (by omega)]; omega) fun hin => by
      unfold inSpan at hin; have := STACK_MEM_HI.toNat_lt; rw [u64_add_toNat_noWrap (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hS8 : ∀ (subArgs off : UInt64) (val : UInt8) (st : SvmState), subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat < 40 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) val) := fun subArgs off val st hB ho x hx =>
    mem_writeU8_ne st _ x _ fun hEq => by have := STACK_MEM_HI.toNat_lt; have hNat := congrArg UInt64.toNat hEq; rw [u64_add_toNat_noWrap (by omega)] at hNat; omega
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hSp1 : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1.mono (by omega)) hCS
  have hSp2 : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  rw [show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hSubEq; subst hSubEq
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have : (40 : UInt64).toNat = 40 := rfl; have := hSp2.1; have := hSp2.2; rw [u64_sub_toNat_noWrap (by omega)]; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA03 : AccMemUnchanged s s3 := (hA1.trans hA2).trans
    (((show AccMemUnchanged s2 s3b by rw [hW1]; exact hS64 _ 0 _ _ hSubBound (by decide)).trans
      (show AccMemUnchanged s3b s3c by rw [hW2]; exact hS64 _ 24 _ _ hSubBound (by decide))).trans
      (show AccMemUnchanged s3c s3 by rw [hW3]; exact hS64 _ 32 _ _ hSubBound (by decide)))
  have hSp3 : StackRoom s3 2176 := by
    have : (40 : UInt64).toNat = 40 := rfl; have := hSp2.1; have := hSp2.2
    unfold StackRoom; rw [show s3.stackSp = s2.stackSp - 40 by rw [hW3, hW2, hW1]; rfl]; rw [u64_sub_toNat_noWrap (by omega)]; omega
  have hTail2 : ∀ {f1 f2 : Ptr} {sb sc sd sr : SvmState} {v1 v2 : UInt64}, AccMemUnchanged s sb →
      storeU64 (s2.stackSp - 40) 8 v1 sb = .ok () sc → storeU64 (s2.stackSp - 40) 16 v2 sc = .ok () sd →
      Program.tradeCore dData mData f1 f2 (s2.stackSp - 40) sd = .ok () sr →
      s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := fun {f1 f2 sb sc sd _ _ _} hAsb hWc hWd hTC => by
    rw [storeU64_ok_iff] at hWc hWd
    have hAbd : AccMemUnchanged sb sd :=
      (show AccMemUnchanged sb sc by rw [hWc]; exact hS64 _ 8 _ _ hSubBound (by decide)).trans
      (show AccMemUnchanged sc sd by rw [hWd]; exact hS64 _ 16 _ _ hSubBound (by decide))
    rw [← hStEq (hAsb.trans hAbd)]; exact tradeCore_status_ne_resolved _ _ f1 f2 _ _ _ hTC
  have hPhase2 : ∀ (rem1 : UInt64), rem1 > 0 →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if rem1 > 0 then do
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem1
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
        else pure ()
      else if rem1 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem1
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) s3 = .ok () s' →
      s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := fun rem1 hRem1Pos hStep => by
    rcases ite_sol_cases_h hStep with ⟨_, hRem1⟩ | ⟨hZero, _⟩
    · rw [bind_ok_iff] at hRem1; rcases hRem1 with ⟨remS, sa, hRS, hRem1⟩
      have ⟨hA3a, hSt3a⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS s3 sa (hSp3.mono (by omega)) hRS
      rw [bind_ok_iff] at hRem1; rcases hRem1 with ⟨remB, sb, hRB, hRem1⟩
      have ⟨hAab, _⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb ((hSt3a.room_after (need := 2168) hSp3).mono (by omega)) hRB
      have hA0b : AccMemUnchanged s sb := (hA03.trans hA3a).trans hAab
      rcases ite_sol_cases_h hRem1 with ⟨_, hS⟩ | ⟨_, hNS⟩
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, _, hWc, hS⟩
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, _, hWd, hS⟩
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, _, hTC, _⟩
        exact hTail2 hA0b hWc hWd hTC
      · rcases ite_sol_cases_h hNS with ⟨_, hB⟩ | ⟨_, hNB⟩
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, _, hWc, hB⟩
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, _, hWd, hB⟩
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, _, hTC, _⟩
          exact hTail2 hA0b hWc hWd hTC
        · rcases ite_sol_cases_h hNB with ⟨_, hF⟩ | ⟨hZ2, _⟩
          · rw [bind_ok_iff] at hF; rcases hF with ⟨_, _, hWc, hF⟩
            rw [bind_ok_iff] at hF; rcases hF with ⟨_, _, hWd, hF⟩
            exact hTail2 hA0b hWc hWd hF
          · exact absurd hRem1Pos hZ2
    · exact absurd hRem1Pos hZero
  rcases ite_sol_cases_h hok with ⟨_, hPos⟩ | ⟨hNoBoth, hNeg⟩
  · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s4a, hWa, hPos⟩; rw [storeU64_ok_iff] at hWa
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s4b, hWb, hPos⟩; rw [storeU8_ok_iff] at hWb
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s4c, hWc, hPos⟩; rw [storeU64_ok_iff] at hWc
    rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, _, hTC, _⟩
    have hA3c : AccMemUnchanged s3 s4c :=
      ((show AccMemUnchanged s3 s4a by rw [hWa]; exact hS64 _ 8 _ _ hSubBound (by decide)).trans
       (show AccMemUnchanged s4a s4b by rw [hWb]; exact hS8 _ 9 _ _ hSubBound (by decide))).trans
       (show AccMemUnchanged s4b s4c by rw [hWc]; exact hS64 _ 16 _ _ hSubBound (by decide))
    rw [← hStEq (hA03.trans hA3c)]; exact tradeCore_status_ne_resolved _ _ _ _ _ _ _ hTC
  · refine hPhase2 _ ?_ hNeg
    have hCB0 : (if s.readU64 (argsPtr + 16) < (if closeB < closeS then closeB else closeS) then s.readU64 (argsPtr + 16) else if closeB < closeS then closeB else closeS) = 0 :=
      UInt64.toNat_inj.mp (by have : ¬ (0 < _ ) := fun h => hNoBoth (UInt64.lt_iff_toNat_lt.mpr h); have : (0 : UInt64).toNat = 0 := rfl; omega)
    rw [hCB0, UInt64.sub_zero]; exact UInt64.lt_iff_toNat_lt.mpr hQtyPos

/-- Lift `TradeCorePost` across a stack-only prefix `AccMemUnchanged s sa` (`sa.stackSp = s.stackSp`). -/
private theorem tradeCorePost_pre_accMem {dData mData fLData fSData : Ptr} {n : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWide : UInt8} {s sa s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hAcc : AccMemUnchanged s sa) (hSpEq : sa.stackSp = s.stackSp)
    (hPost : TradeCorePost dData mData fLData fSData n mode qty execPrice allowWide sa s') :
    TradeCoreCorePost dData mData fLData fSData n s s' ∧
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWide s s' := by
  have hSt0 : StackStep s sa 0 := by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hCore : TradeCoreCorePost dData mData fLData fSData n s s' := by
    have hT := (TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hAcc hSt0).trans hPost.core
    simpa [Nat.zero_add] using hT
  have hM : memEqOutside sa.mem s.mem (MemStackOr (fun _ => False)) := memEqOutside_weaken hAcc fun _ h => Or.inl h
  have hMR64 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mData + o) = s.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 ho hM (fun _ _ h => h)
  have hPflCap : ∀ {fX : Ptr}, PflPtrValid fX → svmPflTotalCap fX sa = svmPflTotalCap fX s := fun {fX} hf => by
    unfold svmPflTotalCap
    rw [hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h),
        hf.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)]
  have hPflCl : ∀ {fX : Ptr}, PflPtrValid fX → (SvmPflLegsClean fX s → SvmPflLegsClean fX sa) := fun {fX} hf hCl j hj hAct hRaw => by
    have hLpV := legPtrAt_spanValid hf hj
    have hA : sa.readU8 (Program.legPtrAt fX j + LegOff.active) = s.readU8 (Program.legPtrAt fX j + LegOff.active) :=
      hLpV.memEqOutside_readU8 (by decide) hM (fun h => h)
    have hS : sa.readU8 (Program.legPtrAt fX j + LegOff.side) = s.readU8 (Program.legPtrAt fX j + LegOff.side) :=
      hLpV.memEqOutside_readU8 (by decide) hM (fun h => h)
    have hR : sa.readU64 (Program.legPtrAt fX j + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fX j + LegOff.rawBasis) :=
      hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h)
    rw [hS]; exact hCl j hj (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)
  have hPflLoss : ∀ {fX : Ptr}, PflPtrValid fX → svmPflMktLossSum mData fX sa = svmPflMktLossSum mData fX s := fun {fX} hf => by
    apply svmPflMktLossSum_eq_of_slots; intro j hj
    have hLpV := legPtrAt_spanValid hf hj
    exact svmLegLossAt_eq_of_fields (hMR64 MktOff.marketId (by decide)) (hMR64 MktOff.kLong (by decide)) (hMR64 MktOff.kShort (by decide))
      (hLpV.memEqOutside_readU8 (by decide) hM (fun h => h))
      (hLpV.memEqOutside_readU8 (by decide) hM (fun h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
      (hLpV.memEqOutside_readU64 (by decide) hM (fun _ _ h => h))
  refine ⟨hCore, ?_⟩
  rcases hPost.cap with ⟨h1, h2, h3, h4, h5, sL, sS, fL, fS, spL, spS, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.maxMoveBps (by decide)] at h3
  rw [hMR64 MktOff.markPrice (by decide), hMR64 MktOff.tradeFeeBps (by decide)] at c1 c2
  rw [hMR64 MktOff.rewardAccrued (by decide)] at c3
  rw [hMR64 MktOff.markPrice (by decide)] at c4
  rw [hPflCap hfL] at c5; rw [hPflCap hfS] at c6
  rw [hPflLoss hfL] at c7 c9; rw [hPflLoss hfS] at c8 c10
  exact ⟨h1, h2, h3, fun hc => h4 (hPflCl hfL hc), fun hc => h5 (hPflCl hfS hc),
    sL, sS, fL, fS, spL, spS, c1, c2, c3, c4, c5, c6,
    fun h => c7 (h.elim Or.inl (fun hc => Or.inr (hPflCl hfL hc))),
    fun h => c8 (h.elim Or.inl (fun hc => Or.inr (hPflCl hfS hc))),
    fun hc => c9 (hPflCl hfL hc), fun hc => c10 (hPflCl hfS hc)⟩

/-! ### 7B. `prepMatcherOffersLoop_spec` & `cpiCallMatcher_agave_frame` (W2 `CpiPolicyAgave`) -/

private theorem checkDistinctMarketIdLoop_spec (mktArr : Ptr) (mid j count : UInt64)
    (s s' : SvmState) (hCnt : count.toNat ≤ 8)
    (hok : Program.checkDistinctMarketIdLoop mktArr mid j count s = .ok () s') :
    s' = s ∧
    ∀ j0 : Nat, j.toNat ≤ j0 → j0 < count.toNat →
      s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + UInt64.ofNat (j0 * 8))) + MktOff.marketId) ≠ mid := by
  unfold Program.checkDistinctMarketIdLoop at hok
  by_cases hlt : j < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hltN : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have ⟨hNeB, hok⟩ := bind_require_ok hok
    have hNe : s.readU64 (AccountView.dataPtr (s.readU64 (mktArr + j * 8)) + MktOff.marketId) ≠ mid := by
      simpa using hNeB
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have ⟨hEqS, hRec⟩ := checkDistinctMarketIdLoop_spec mktArr mid (j + 1) count s s' hCnt hok
    refine ⟨hEqS, fun j0 hj01 hj02 => ?_⟩
    by_cases hEqJ : j0 = j.toNat
    · subst hEqJ
      have hOf : UInt64.ofNat (j.toNat * 8) = j * 8 := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)])
      rw [hOf]; exact hNe
    · exact hRec j0 (by rw [hj1]; omega) hj02
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok
    have hNotLt : ¬ j.toNat < count.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    exact ⟨hok.2, fun j0 hj1 hj2 => by omega⟩
termination_by (count.toNat - j.toNat)
decreasing_by
  have _ : j.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _ : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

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
    (hPrev : ∀ j0 : Nat, (hj0 : j0 < i.toNat) →
      let m0 := accPtr ACC_MEM_LO specs (6 + j0)
      s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧
      ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64)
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
      (let mode := sOrig.readU8 (ixPtr + UInt64.ofNat (2 + j * 18))
       (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧
       0 < (sOrig.readU64 (ixPtr + UInt64.ofNat (2 + j * 18) + 2)).toNat) ∧
      (∀ j0 : Nat, j0 < j →
        sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
        sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId))) := by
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
        apply nonDup_of_marker_on_validInput hv hiS
        have hEq : s.mem m = sOrig.mem m := hAccEq m hSlotLo
        rw [← hEq]; exact beq_iff_eq.mp hNdB
      have hV := hv.slotsValid (6 + i.toNat) hiS
      unfold ValidAccSlot at hV; simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hV
      obtain ⟨_, _, hSlotNW⟩ := validSlot_nonDup_bounds hv hiS hNd
      change m.toNat + 88 + (specs[6 + i.toNat]'hiS).dataLen.toNat + 10240 < 2 ^ 64 at hSlotNW
      have hEqRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s.readU64 p = sOrig.readU64 p :=
        fun p h1 h2 => readU64_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      have hEqPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s p = readPubkey sOrig p :=
        fun p h1 h2 => readPubkey_eq_of_memEqRange h2 fun x hx => hAccEq x (by unfold inSpan at hx; omega)
      rcases bind_pureM_ok (pureM_prog_requireWritable _) hok with ⟨_, hWrtOk, hok⟩
      have hWrt : (specs[6 + i.toNat]'hiS).isWritable ≠ 0 := fun h0 => by
        have hW := ((prog_requireWritable_ok_iff _ _ _).mp hWrtOk).1
        have h2 : (m + ABI.accIsWritableOffset).toNat = m.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
        exact hW ((hAccEq (m + ABI.accIsWritableOffset) (by omega)).trans (hV.2.2.1.trans h0))
      rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hok with ⟨_, hCh, hok⟩
      rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hCh with ⟨hOwnS, hLenS, hMagS, _⟩
      have hOwnPtr : (AccountView.ownerPtr m).toNat = m.toNat + 40 := ownerPtr_toNat_of_lt (by omega)
      have hDL80 : (m + ABI.accDataLenOffset).toNat = m.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hDP88 : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
      have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hOwnEq : accOwner sOrig m = readPubkey sOrig progId := by
        unfold accOwner; rw [← hEqPk (AccountView.ownerPtr m) (by omega) (by omega)]
        exact hOwnS.trans (hEqPk _ hProgOk.1 hProgOk.2)
      have hLenEq : sOrig.readU64 (m + ABI.accDataLenOffset) = MktOff.size := by rw [← hEqRd64 _ (by omega) (by omega)]; exact hLenS
      have hMagEq : sOrig.readU32 (AccountView.dataPtr m + 0) = MAGIC_MARKET := by
        rw [← readU32_eq_of_memEqRange (s1 := s) (s2 := sOrig) (by rw [u64_add_0]; omega) fun x hx =>
          hAccEq x (by unfold inSpan at hx; rw [u64_add_0] at hx; omega)]; exact hMagS
      have hSpecDL : (specs[6 + i.toNat]'hiS).dataLen = MktOff.size := by rw [← hV.2.2.2.2.2.2.2.1]; exact hLenEq
      have hMktNW : m.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := by rw [← hSpecDL]; omega
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hok with ⟨_, hDexOkM, hok⟩
      have hDexEq : readPubkey sOrig (AccountView.dataPtr m + MktOff.dex) = accKey sOrig dex := by
        have hS := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDexOkM).1
        have hKD : (AccountView.keyPtr dex).toNat = dex.toNat + 8 := keyPtr_toNat_of_lt (by omega)
        have hMD : (AccountView.dataPtr m + MktOff.dex).toNat = m.toNat + 88 + MktOff.dex.toNat := by
          rw [u64_add_toNat_noWrap (by rw [hDP88]; have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 400 := rfl; omega), hDP88]
        unfold accKey
        rw [← hEqPk _ (by omega) (by have : MktOff.dex.toNat = 16 := rfl; have : MktOff.size.toNat = 400 := rfl; omega), ← hS, hEqPk _ (by omega) (by omega)]
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sDist, hDistOk, hok⟩
      have ⟨hDistEq, hDistMid⟩ := checkDistinctMarketIdLoop_spec mktArr _ 0 i s sDist (by omega) hDistOk
      subst sDist
      have hDistMidOrig : ∀ j0 : Nat, j0 < i.toNat →
          sOrig.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId) ≠
          sOrig.readU64 (AccountView.dataPtr m + MktOff.marketId) := fun j0 hj0 => by
        have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 hj0
        have hNeS := hDistMid j0 (Nat.zero_le _) hj0
        rw [hArr0] at hNeS
        have hMktSz : MktOff.size.toNat = 400 := rfl
        have hMidOff : MktOff.marketId.toNat = 8 := rfl
        have hDP0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0))).toNat = (accPtr ACC_MEM_LO specs (6 + j0)).toNat + 88 :=
          dataPtr_toNat_of_lt (by omega)
        have hDPi : (AccountView.dataPtr m).toNat = m.toNat + 88 := dataPtr_toNat_of_lt (by omega)
        have hM0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j0)) + MktOff.marketId).toNat = (accPtr ACC_MEM_LO specs (6 + j0)).toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDP0]; omega), hDP0, hMidOff]
        have hMi : (AccountView.dataPtr m + MktOff.marketId).toNat = m.toNat + 88 + 8 := by
          rw [u64_add_toNat_noWrap (by rw [hDPi]; omega), hDPi, hMidOff]
        rw [← hEqRd64 _ (by omega) (by omega), ← hEqRd64 _ (by omega) (by omega)]
        exact hNeS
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
      have hPrev9 : ∀ j0 : Nat, j0 < (i + 1).toNat →
          let m0 := accPtr ACC_MEM_LO specs (6 + j0)
          s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = m0 ∧
          ACC_MEM_LO.toNat ≤ m0.toNat ∧ m0.toNat + 88 + MktOff.size.toNat < 2 ^ 64 := fun j0 hj0 => by
        by_cases hEqJ : j0 = i.toNat
        · subst hEqJ
          have hOf : UInt64.ofNat (i.toNat * 8) = i * 8 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hi8])
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (i.toNat * 8)) = m := by
            rw [hOf]
            exact (readU64_eq_of_mem_eq fun b hb => hS9Frame _ (by rw [u64_add_ofNat_toNat_noWrap (by omega), hMktI]; rcases hDisjMR with h | h <;> omega)).trans rMktI
          exact ⟨hRd9, hSlotLo, hMktNW⟩
        · have hj0Lt : j0 < i.toNat := by omega
          have ⟨hArr0, hLo0, hNW0⟩ := hPrev j0 hj0Lt
          have hRd9 : s9.readU64 (mktArr + UInt64.ofNat (j0 * 8)) = s.readU64 (mktArr + UInt64.ofNat (j0 * 8)) := by
            apply readU64_eq_of_mem_eq; intro b hb
            have hA : (mktArr + UInt64.ofNat (j0 * 8) + UInt64.ofNat b).toNat = mktArr.toNat + j0 * 8 + b := by
              rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
                  u64_add_ofNat_toNat_noWrap (by omega)]
            rw [hS9Frame _ (by rcases hDisjMR with h | h <;> omega), mMktI _ (by unfold inSpanNat; omega)]
          exact ⟨hRd9.trans hArr0, hLo0, hNW0⟩
      have hRec := prepMatcherOffersLoop_spec hv dex progId ixPtr mktArr reqBuf ctxBuf k curSlot
        hK hLen hMktArrLo hReqBufLo hCtxLo hDisjCM hDisjCR hDisjMR
        (i + 1) (by omega) ret s9 s' hS9Orig
        ((hCtxRd 0 (by decide)).trans hCtx0) ((hCtxRd 8 (by decide)).trans hCtx8)
        ((hCtxRd 16 (by decide)).trans hCtx16) ((hCtxRd 24 (by decide)).trans hCtx24)
        ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40)
        ((hCtxRd 48 (by decide)).trans hCtx48) hIxOk hProgOk hDexOk hPrev9 hok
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
        refine ⟨hNd, hWrt, hOwnEq, hLenEq, hMagEq, hDexEq, hMktEq, ⟨?_, ?_⟩, hDistMidOrig⟩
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
  -- Unified post-`writeInstruction` tail shared by both `nInfos = 1` and `nInfos = 3`!
  have hTail : ∀ (nInfos : UInt64) (sMid : SvmState),
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x) →
      sMid.stackSp = buf → sMid.cpiHandler = hCpi →
      (∀ c : UInt64, c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 88 + c) = s2.readU64 (buf + 88 + c)) →
      sMid.readU64 buf = AccountView.keyPtr matcherProg →
      sMid.readU64 (buf + 8) = buf + 40 → sMid.readU64 (buf + 16) = nInfos → sMid.readU64 (buf + 24) = reqPtr →
      (let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
       (∀ idx info, cpiCalleeIsSigner sMid.mem inv idx info = false) ∧
       (∀ info ∈ inv.infos, cpiMetaAllowsWrite sMid.mem inv info = true →
         info = { infoPtr := buf + 88, keyPtr := memReadU64 sMid.mem (buf + 88),
                  lamportsPtr := memReadU64 sMid.mem (buf + 88 + 8), dataLen := memReadU64 sMid.mem (buf + 88 + 16),
                  dataPtr := memReadU64 sMid.mem (buf + 88 + 24), ownerPtr := memReadU64 sMid.mem (buf + 88 + 32),
                  isSigner := sMid.mem (buf + 88 + 48) != 0, isWritable := sMid.mem (buf + 88 + 49) != 0 })) →
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sMid = .ok 0 s' →
      accKey s matcherProg ≠ splTokenProgId ∧ accKey s matcherProg ≠ systemProgId ∧ s'.stackSp = s.stackSp - 256 ∧
      (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → s'.mem a = s.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ (matcherCtx.toNat + 40 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240) →
        s'.mem a = s.mem a) := by
    intro nInfos sMid hMidOut hMidSp hMidCpi hMidI0Rd64 hIx0 hIx8 hIx16 hIx24 ⟨hNoSig, hOnlyWrt⟩ hSys
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) nInfos 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx0
    have hInvDP : inv.dataPtr = reqPtr := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIx24
    have hNe1 : sMid.mem inv.dataPtr ≠ 1 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hNe18 : sMid.mem inv.dataPtr ≠ 18 := by rw [hInvDP, hMidOut reqPtr hReqHi, hReqOp]; decide
    have hMidMcDL : sMid.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_eq fun b hb => hMidOut _ (by
        have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega)
    have hMpEq : readPubkey sMid (AccountView.keyPtr matcherProg) = accKey s matcherProg := by
      have hKp := keyPtr_toNat_of_lt (a := matcherProg) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
    have hF := cpiPolicyAgave_single_writable_no_signer_frame hPol hMidCpi hSys hInvProg hNe1 hNe18 hNoSig
      (by rw [hMpEq]; exact hNotSelf) hOnlyWrt
      (by exact (hMidI0Rd64 32 (by decide)).trans hI0s.2.2.2.2.2.2.2.2.1)
      (by exact (hMidI0Rd64 8 (by decide)).trans hI0s.2.2.2.2.2.1)
      (by rw [hMidI0Rd64 16 (by decide), hI0s.2.2.2.2.2.2.1, hMidMcDL]
          exact readU64_eq_of_mem_eq fun b hb => hM0s.2.2.2.2.2.2.2 _ (by
            have h80 : (matcherCtx + ABI.accDataLenOffset).toNat = matcherCtx.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
            unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), h80]; omega))
      (by exact (hMidI0Rd64 24 (by decide)).trans hI0s.2.2.2.2.2.2.2.1)
      (callerStackHi := s.stackSp) (by dsimp only; omega) (by omega) hMcOk.1 (by rw [hMidMcDL]; exact hMcOk.2)
    rw [hMpEq, hMidSp, hMidMcDL] at hF
    exact ⟨hF.1, hF.2.1, hF.2.2.1, fun a ha1 ha2 => (hF.2.2.2.1 a ha1 ha2).trans (hMidOut a ha1),
      fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hMidOut a (by omega))⟩
  -- Split cleanly on `nInfos = 1` vs `nInfos = 3`
  rcases hNInfos with hN1 | hN3
  · rw [hN1] at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) ≥ 2)))] at hok; dsimp only at hok
    rw [ite_eq_right (fun h => absurd h (by decide : ¬ ((1 : UInt64) == 3) = true))] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr (packedMeta >>> 8) s2 sMid (by omega) hIx
    have hM0Sig : sMid.mem (buf + 40 + 9) = 0 := by
      have hB49 := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    apply hTail 1 sMid
      (fun x hx => (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega)))))
      (hIxs.1.trans (hI0s.1.trans hM0s.1)) ((hIxs.2.1.trans (hI0s.2.1.trans hM0s.2.1)).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq; intro b hb
        exact hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner
      have hMP : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasPtr = buf + 40 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : (decodeCpiInvocation sMid.mem buf (buf + 88) 1 0 0 sMid.callerProgramId sMid.txDataAllocated).metasLen = 1 := by
        dsimp only [decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      split; · rfl
      · rw [hMP, hML, show (1 : UInt64).toNat = 1 from rfl]; unfold decodeCpiMetas decodeCpiMetas
        cases idx with | zero => simp [hM0Sig] | succ _ => rfl
    · intro info hMem _; dsimp only [decodeCpiInvocation] at hMem
      rw [show (1 : UInt64).toNat = 1 from rfl] at hMem; unfold decodeCpiInfos decodeCpiInfos at hMem
      exact List.mem_singleton.mp hMem
  · have ⟨hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩ := hExtra3 hN3
    rw [hN3] at hok; simp only [show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hM1, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hI1, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s5, hM2, hok⟩; rw [bind_ok_iff] at hok; rcases hok with ⟨_, s6, hI2, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, sMid, hIx, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨rc, sSys, hSys, hReq⟩
    rw [require_ok_iff] at hReq; rcases hReq with ⟨hRc0, hs'⟩; subst sSys; have hRcEq : rc = 0 := beq_iff_eq.mp hRc0; subst hRcEq
    have hM1s := writeMeta_ok_spec (buf + 40 + 16) extraAcc 0 0 s2 s3 (by omega) hM1
    have hI1s := writeAccountInfo_ok_spec (buf + 88 + 56) extraAcc s3 s4 (by omega) hI1
    have hM2s := writeMeta_ok_spec (buf + 40 + 32) lpPfl 0 0 s4 s5 (by omega) hM2
    have hI2s := writeAccountInfo_ok_spec (buf + 88 + 112) lpPfl s5 s6 (by omega) hI2
    have hIxs := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 3 reqPtr (packedMeta >>> 8) s6 sMid (by omega) hIx
    have hMidOut : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
      (hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans ((hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans
      ((hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)).trans (h2Out x (Or.inr (Or.inr (by omega))))))))
    have hSt_s2 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 ∨ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 144) → sMid.mem x = s2.mem x := fun x hx1 hx2 => by
      rw [hIxs.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
          hM1s.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega)]
    have hM0_p : memReadU64 sMid.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 40 + UInt64.ofNat b).toNat = buf.toNat + 40 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB40]; omega
        exact (hSt_s2 _ (by omega) (Or.inl (by omega))).trans (hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega))).trans hM0s.2.2.2.2.1
    have hM0_sg : sMid.mem (buf + 40 + 9) = 0 := by
      have hA := hBAdd 40 9 (by decide); have : (9 : UInt64).toNat = 9 := rfl
      rw [hSt_s2 _ (by omega) (Or.inl (by omega)), hI0s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM0s.2.2.2.2.2.2.1
    have hM1_w : sMid.mem (buf + 40 + 16 + 8) = 0 := by
      have hA : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB56]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.1
    have hM1_sg : sMid.mem (buf + 40 + 16 + 9) = 0 := by
      have hA : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB56]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
          hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI1s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM1s.2.2.2.2.2.2.1
    have hM2_w : sMid.mem (buf + 40 + 32 + 8) = 0 := by
      have hA : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), hB72]; have : (8 : UInt64).toNat = 8 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.1
    have hM2_sg : sMid.mem (buf + 40 + 32 + 9) = 0 := by
      have hA : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := by rw [u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega), hB72]; have : (9 : UInt64).toNat = 9 := rfl; omega
      rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]; exact hM2s.2.2.2.2.2.2.1
    have hI1K : memReadU64 sMid.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 88 + 56 + UInt64.ofNat b).toNat = buf.toNat + 144 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB144]; omega
        rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega), hI2s.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
            hM2s.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]).trans hI1s.2.2.2.2.1
    have hI2K : memReadU64 sMid.mem (buf + 88 + 112) = AccountView.keyPtr lpPfl := by
      rw [memReadU64_eq_readU64]; exact (readU64_eq_of_mem_eq fun b hb => by
        have hA : (buf + 88 + 112 + UInt64.ofNat b).toNat = buf.toNat + 200 + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), hB200]; omega
        rw [hIxs.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega)]).trans hI2s.2.2.2.2.1
    have hMidKeyEq : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
        readPubkey sMid (AccountView.keyPtr acc) = accKey s acc := fun acc hLo hNW => by
      have hKp := keyPtr_toNat_of_lt (a := acc) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hMidOut x (by unfold inSpan at hx; omega)
    let inv := decodeCpiInvocation sMid.mem buf (buf + 88) 3 0 0 sMid.callerProgramId sMid.txDataAllocated
    have hMetas3 : decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := memReadU64 sMid.mem (buf + 40), isWritable := sMid.mem (buf + 40 + 8) != 0, isSigner := sMid.mem (buf + 40 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 16), isWritable := sMid.mem (buf + 40 + 16 + 8) != 0, isSigner := sMid.mem (buf + 40 + 16 + 9) != 0 },
         { pubkeyPtr := memReadU64 sMid.mem (buf + 40 + 32), isWritable := sMid.mem (buf + 40 + 32 + 8) != 0, isSigner := sMid.mem (buf + 40 + 32 + 9) != 0 }] := by
      have hMP : inv.metasPtr = buf + 40 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.1
      have hML : inv.metasLen = 3 := by dsimp only [inv, decodeCpiInvocation]; rw [memReadU64_eq_readU64]; exact hIxs.2.2.2.2.2.2.1
      rw [hMP, hML, show (3 : UInt64).toNat = 3 from rfl]
      unfold decodeCpiMetas decodeCpiMetas decodeCpiMetas decodeCpiMetas; rw [show buf + 40 + 16 + 16 = buf + 40 + 32 by rw [u64_add_assoc]; rfl]
    apply hTail 3 sMid hMidOut
      (hIxs.1.trans (hI2s.1.trans (hM2s.1.trans (hI1s.1.trans (hM1s.1.trans (hI0s.1.trans hM0s.1))))))
      ((hIxs.2.1.trans (hI2s.2.1.trans (hM2s.2.1.trans (hI1s.2.1.trans (hM1s.2.1.trans (hI0s.2.1.trans hM0s.2.1)))))).trans hCpiEq)
      (fun c hc => by
        rw [memReadU64_eq_readU64]; apply readU64_eq_of_mem_eq; intro b hb
        have hA : (buf + 88 + c + UInt64.ofNat b).toNat = buf.toNat + 88 + c.toNat + b := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hBAdd 88 c (by omega)]; omega), hBAdd 88 c (by omega)]; omega
        exact hSt_s2 _ (by omega) (Or.inr (by omega)))
      hIxs.2.2.2.2.1 hIxs.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.1 hIxs.2.2.2.2.2.2.2.1 ⟨?_, ?_⟩ hSys
    · intro idx info; unfold cpiCalleeIsSigner; split; · rfl
      · rw [hMetas3]; cases idx with | zero => simp [hM0_sg] | succ k => cases k with | zero => simp [hM1_sg] | succ k => cases k with | zero => simp [hM2_sg] | succ _ => rfl
    · intro info hMem hW
      have hDis : ∀ (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 ≤ 2 ^ 64 →
          accKey s acc ≠ accKey s matcherCtx → info.keyPtr = AccountView.keyPtr acc → False := fun acc hLo hNW hNe hK => by
        unfold cpiMetaAllowsWrite at hW; split at hW; · cases hW
        · rw [hMetas3] at hW; simp only [List.any_cons, List.any_nil, Bool.or_false] at hW
          rw [hM0_p, hM1_w, hM2_w, hK] at hW; simp only [bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hW
          have hEq := (memEq32_iff_readPubkey sMid _ _).mp hW.2
          rw [hMidKeyEq acc hLo hNW, hMidKeyEq matcherCtx hMcOk.1 (by omega)] at hEq; exact hNe hEq
      dsimp only [decodeCpiInvocation] at hMem; rw [show (3 : UInt64).toNat = 3 from rfl] at hMem
      unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos at hMem
      rw [show buf + 88 + 56 + 56 = buf + 88 + 112 by rw [u64_add_assoc]; rfl] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · rfl
      · exact False.elim (hDis extraAcc hExLo hExNW hExNe hI1K)
      · exact False.elim (hDis lpPfl hLpLo hLpNW hLpNe hI2K)

private theorem spansDisjoint_elim {a la b lb x : UInt64}
    (hd : spansDisjoint a la b lb) (ha : inSpan a la x) (hb : inSpan b lb x) : False := by
  unfold spansDisjoint inSpan at *; omega

/-- Exact mutable-field footprint of a single market `mData` across `tradeCore`/`tradeNettedCore`. -/
private def MktTradeMutableFootprint (mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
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
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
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
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact hm.inSpan_sub (by decide) h

private theorem dexTradeMutable_subset {dData x : Ptr} (hd : DexPtrValid dData)
    (h : DexTradeMutableFootprint dData x) : inSpan dData DexOff.size x := by
  rcases h with h | h | h | h <;> exact hd.inSpan_sub (by decide) h

private theorem tradeCoreFootprint_to_settleLoop {dData takerData lpData : Ptr} {mktAt : Nat → AccountView}
    {i j k : Nat} {x : UInt64} (hij : i ≤ j) (hjk : j < k)
    (h : TradeCoreFootprint dData (AccountView.dataPtr (mktAt j)) takerData lpData x) :
    SettleLoopFootprint dData takerData lpData mktAt i k x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inl h)⟩))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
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
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hij, hjk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))⟩))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- SVM-level per-leg matcher fill record produced by `settleMatcherOffersLoop_spec`
    (lifts directly to `Spec.MatcherTradeLeg`). -/
private structure SvmMatcherLeg where
  mktIdx     : Nat
  mode       : UInt8
  bounds     : MatcherFillBounds
  settleLoss : Nat
  fee        : Nat
  spreadPaid : Nat

private def SvmMatcherLeg.valid (mktAt : Nat → AccountView) (fData : Ptr) (lo hi : Nat) (s : SvmState)
    (l : SvmMatcherLeg) : Prop :=
  lo ≤ l.mktIdx ∧ l.mktIdx < hi ∧
  (l.mode = 0 ∨ l.mode = 1 ∨ l.mode = 4) ∧
  l.bounds.valid ∧
  let mD := AccountView.dataPtr (mktAt l.mktIdx)
  l.bounds.markPrice = (s.readU64 (mD + MktOff.markPrice)).toNat ∧
  l.bounds.maxMoveBps = (s.readU64 (mD + MktOff.maxMoveBps)).toNat ∧
  l.fee ≤ maxTradeFeeNat l.mode l.bounds.fillQty (s.readU64 (mD + MktOff.markPrice)).toNat (s.readU64 (mD + MktOff.tradeFeeBps)).toNat ∧
  l.spreadPaid ≤ maxTradeSpreadNat l.mode l.bounds.fillQty l.bounds.execPrice (s.readU64 (mD + MktOff.markPrice)).toNat ∧
  ((l.mode ≠ 4 ∨ SvmPflLegsClean fData s) → l.settleLoss ≤ svmPflMktLossSum mD fData s)

/-- Single-iteration step of `Program.settleMatcherOffersLoop` (non-recursive):
    validates offer `i`, writes `argsBuf`, runs `tradeNettedCore`/`tradeCore`, constructs
    `legTI`/`legLI : SvmMatcherLeg`, and preserves `ctxBuf` & `mktArr`. -/
private theorem settleMatcherOffersLoop_step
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
    (hCtxLo : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hMktArrLo : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hArgsLo : argsBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hDisjAC : argsBuf.toNat + 40 ≤ ctxBuf.toNat ∨ ctxBuf.toNat + 40 ≤ argsBuf.toNat)
    (hDisjAM : argsBuf.toNat + 40 ≤ mktArr.toNat ∨ mktArr.toNat + 64 ≤ argsBuf.toNat)
    (i : UInt64) (hLt8 : i < MAX_LEGS) (hLtK : i < k) (s s' : SvmState)
    (hSp : StackRoom s ((k.toNat - i.toNat) * 2232))
    (hSpBelowC : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hSpBelowM : s.stackSp.toNat ≤ mktArr.toNat)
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
    ∃ (s1 : SvmState) (legTI legLI : SvmMatcherLeg),
      TradeCoreCorePost dData (AccountView.dataPtr (mktAt i.toNat)) takerData lpData 2232 s s1 ∧
      s.readU8 (AccountView.dataPtr (mktAt i.toNat) + MktOff.status) ≠ STATUS_RESOLVED ∧
      legTI.valid mktAt takerData i.toNat k.toNat s ∧
      legLI.valid mktAt lpData i.toNat k.toNat s ∧
      (SvmPflLegsClean takerData s → SvmPflLegsClean takerData s1) ∧
      (SvmPflLegsClean lpData s → SvmPflLegsClean lpData s1) ∧
      svmPflTotalCap takerData s ≤ svmPflTotalCap takerData s1 + legTI.settleLoss + legTI.fee + legTI.spreadPaid ∧
      svmPflTotalCap lpData s ≤ svmPflTotalCap lpData s1 + legLI.settleLoss + legLI.fee + legLI.spreadPaid ∧
      (∀ c : UInt64, c.toNat + 8 ≤ 40 → s1.readU64 (ctxBuf + c) = s.readU64 (ctxBuf + c)) ∧
      (∀ j, (i + 1).toNat ≤ j → j < k.toNat → s1.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j) ∧
      Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) s1 = .ok () s' := by
  have hHiLt := STACK_MEM_HI.toNat_lt
  unfold Program.settleMatcherOffersLoop at hok
  simp only [hLt8, ↓reduceDIte] at hok
  have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
  simp only [hLtK, ↓reduceIte] at hok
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
  let modeI := s.readU8 (ixPtr + (2 + i * 18))
  let limI := s.readU64 (ixPtr + (2 + i * 18 + 10))
  let allowWideI : UInt8 := if limI != 0 then 1 else 0
  have hIxOffI : 2 + i * 18 = UInt64.ofNat (2 + i.toNat * 18) := UInt64.toNat_inj.mp (by
    have h18 : (i * 18).toNat = i.toNat * 18 := by
      rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega),
        show (2 : UInt64).toNat = 2 from rfl, h18, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hModeI : modeI = 0 ∨ modeI = 1 ∨ modeI = 4 := by
    dsimp only [modeI]; rw [hIxOffI]; exact hModes i.toNat (Nat.le_refl _) hiLtK
  rw [bind_ok_iff] at hok; rcases hok with ⟨⟨execPrice, fillQty⟩, sVal, hVal, hok⟩
  have hValS := kernel_validateMatcherLeg_spec _ _ _ execPrice fillQty _ s sVal hVal
  rcases hValS with ⟨hsVal, _, _, hEpPos, hEpMax, hFqPos, hFqMax, hLim⟩
  subst sVal
  have hAOff : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = argsBuf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hA0 : (argsBuf + 0).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 0 (by decide), show (0 : UInt64).toNat = 0 from rfl]; omega
  have hA8 : (argsBuf + 8).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega
  have hA16 : (argsBuf + 16).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega
  have hA24 : (argsBuf + 24).toNat + 8 ≤ 2 ^ 64 := by rw [hAOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega
  obtain ⟨sa1, hok, spa1, _, _, _, ma1⟩ := storeU64_bind_step hA0 hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨_, sa2, hW2, hok⟩
  have hSt2 := storeU64_step hA8 hW2
  have hW2Eq : sa2 = sa1.writeU64 (argsBuf + 8) modeI.toUInt64 := (storeU64_ok_iff ..).mp hW2
  have spa2 := hSt2.1
  have ma2 : ∀ x : UInt64, ¬ inSpanNat (argsBuf + 8) 8 x → sa2.mem x = sa1.mem x := fun x hx =>
    hSt2.2.2.2.2 x (by unfold inSpanNat at hx; omega)
  obtain ⟨sa3, hok, spa3, _, _, rA9, ma3⟩ := storeU8_bind_step hok
  obtain ⟨sa4, hok, spa4, _, _, rA16, ma4⟩ := storeU64_bind_step hA16 hok
  obtain ⟨sa5, hok, spa5, _, _, rA24, ma5⟩ := storeU64_bind_step hA24 hok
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
  have hSa5_mode : sa5.readU8 (argsBuf + 8) = modeI := by
    have h8n : (8 : UInt64).toNat = 8 := rfl; have h9n : (9 : UInt64).toNat = 9 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
    have hEq2 : sa5.readU8 (argsBuf + 8) = sa2.readU8 (argsBuf + 8) := by
      unfold SvmState.readU8
      rw [ma5 _ (by unfold inSpanNat; rw [hAOff 8 (by decide), hAOff 24 (by decide)]; omega),
          ma4 _ (by unfold inSpanNat; rw [hAOff 8 (by decide), hAOff 16 (by decide)]; omega),
          ma3 _ (fun h => by have := congrArg UInt64.toNat h; rw [hAOff 8 (by decide), hAOff 9 (by decide)] at this; omega)]
    rw [hEq2, hW2Eq, readU8_writeU64_same_c _ _ _ hA8]
    exact UInt8.toNat_inj.mp (by simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt modeI.toNat_lt])
  have hSa5_aw : sa5.readU8 (argsBuf + 9) = allowWideI := by
    have h9n : (9 : UInt64).toNat = 9 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl
    have h24n : (24 : UInt64).toNat = 24 := rfl
    unfold SvmState.readU8
    rw [ma5 _ (by unfold inSpanNat; rw [hAOff 9 (by decide), hAOff 24 (by decide)]; omega),
        ma4 _ (by unfold inSpanNat; rw [hAOff 9 (by decide), hAOff 16 (by decide)]; omega)]
    exact rA9
  have hSa5_qty : sa5.readU64 (argsBuf + 16) = fillQty := by
    have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
    exact (readU64_eq_of_mem_eq fun b hb => ma5 _ (by
      unfold inSpanNat; rw [u64_add_ofNat_toNat_noWrap (by omega), hAOff 16 (by decide), hAOff 24 (by decide)]; omega)).trans rA16
  have hSa5_ep : sa5.readU64 (argsBuf + 24) = execPrice := rA24
  have hSpA : StackRoom sa5 2232 := by
    have h : StackRoom s 2232 := hSp.mono (Nat.le_mul_of_pos_left 2232 (by omega))
    unfold StackRoom at h ⊢; rw [hSaSp]; exact h
  have hMI := hMktV i.toNat hiLtK
  have hDMI := hDM i.toNat hiLtK
  have hMTI := hMT i.toNat hiLtK
  have hMLI := hML i.toNat hiLtK
  have hTradeSplit : ∃ s1,
      TradeCorePost dData (AccountView.dataPtr (mktAt i.toNat)) takerData lpData 2232
        modeI fillQty.toNat execPrice.toNat allowWideI sa5 s1 ∧
      sa5.readU8 (AccountView.dataPtr (mktAt i.toNat) + MktOff.status) ≠ STATUS_RESOLVED ∧
      Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) s1 = .ok () s' := by
    by_cases hM4 : (modeI == 4) = true
    · have hM4Eq : modeI = 4 := beq_iff_eq.mp hM4
      simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = true from hM4, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hNet, hRest⟩
      refine ⟨s1, ?_, ?_, hRest⟩
      · by_cases hTLong : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
        · simp only [hTLong, ↓reduceIte] at hNet
          have hE := kernel_tradeNettedCore_spec dData _ takerData lpData argsBuf sa5 s1
            hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL hSpA hNet
          rw [hSa5_qty, hSa5_ep, hSa5_aw] at hE; rw [hM4Eq]; exact hE
        · simp only [hTLong, Bool.false_eq_true, ↓reduceIte] at hNet
          have hE := (kernel_tradeNettedCore_spec dData _ lpData takerData argsBuf sa5 s1
            hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) hSpA hNet).symm_pfl
          rw [hSa5_qty, hSa5_ep, hSa5_aw] at hE; rw [hM4Eq]; exact hE
      · by_cases hTLong : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
        · simp only [hTLong, ↓reduceIte] at hNet
          exact tradeNettedCore_status_ne_resolved _ _ _ _ _ _ _ hMI hSpA hNet
        · simp only [hTLong, Bool.false_eq_true, ↓reduceIte] at hNet
          exact tradeNettedCore_status_ne_resolved _ _ _ _ _ _ _ hMI hSpA hNet
    · simp only [show (s.readU8 (ixPtr + (2 + i * 18)) == 4) = false from Bool.eq_false_iff.mpr hM4, Bool.false_eq_true, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hCore, hRest⟩
      refine ⟨s1, ?_, ?_, hRest⟩
      · by_cases hTLong : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
        · simp only [hTLong, ↓reduceIte] at hCore
          have hE := (kernel_tradeCore_spec dData _ takerData lpData argsBuf sa5 s1
            hd hMI hfT hfL hDMI hDT hDL hMTI hMLI hTL (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega)
          rw [hSa5_mode, hSa5_qty, hSa5_ep, hSa5_aw] at hE; exact hE
        · simp only [hTLong, Bool.false_eq_true, ↓reduceIte] at hCore
          have hE := ((kernel_tradeCore_spec dData _ lpData takerData argsBuf sa5 s1
            hd hMI hfL hfT hDMI hDL hDT hMLI hMTI (spansDisjoint_symm hTL) (hSpA.mono (by omega)) hCore).mono (n2 := 2232) (by omega)).symm_pfl
          rw [hSa5_mode, hSa5_qty, hSa5_ep, hSa5_aw] at hE; exact hE
      · by_cases hTLong : (s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) = true
        · simp only [hTLong, ↓reduceIte] at hCore; exact tradeCore_status_ne_resolved _ _ _ _ _ _ _ hCore
        · simp only [hTLong, Bool.false_eq_true, ↓reduceIte] at hCore; exact tradeCore_status_ne_resolved _ _ _ _ _ _ _ hCore
  rcases hTradeSplit with ⟨s1, hPost1, hNotResA, hRest⟩
  have hNotRes : s.readU8 (AccountView.dataPtr (mktAt i.toNat) + MktOff.status) ≠ STATUS_RESOLVED := by
    have hEq : sa5.readU8 (AccountView.dataPtr (mktAt i.toNat) + MktOff.status) =
        s.readU8 (AccountView.dataPtr (mktAt i.toNat) + MktOff.status) :=
      hSaAcc _ (by
        have hNW := hMI.off_noWrap (off := MktOff.status) (w := 1) (by decide) (by decide)
        have := hMI.1; omega)
    rw [← hEq]; exact hNotResA
  have ⟨hCoreI, hCapI⟩ := tradeCorePost_pre_accMem hd hMI hfT hfL hDT hDL hMTI hMLI hSaAcc hSaSp hPost1
  rcases hCapI with ⟨_, _, hClampI, hClTI, hClLI, sLossT, sLossL, feeT, feeL, sprT, sprL,
    hFeeTI, hFeeLI, _, hSprTI, hCapTI, hCapLI, hLossTI, hLossLI, _, _⟩
  let tb : UInt8 := if ((modeI != 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) != 0) ||
                        (modeI == 1 && s.readU8 (ixPtr + (2 + i * 18 + 1)) == 0)) = true then 1 else 0
  let bndsI : MatcherFillBounds := {
    execPrice := execPrice.toNat, fillQty := fillQty.toNat,
    maxQty := (s.readU64 (ixPtr + (2 + i * 18 + 2))).toNat,
    limitPrice := limI.toNat,
    markPrice := (s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.markPrice)).toNat,
    maxMoveBps := (s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.maxMoveBps)).toNat,
    takerIsBuying := decide (tb ≠ 0),
    clampSpread := decide (modeI = 0 ∨ limI = 0)
  }
  have hBndsValid : bndsI.valid := by
    unfold MatcherFillBounds.valid; dsimp only [bndsI]
    refine ⟨hEpPos, hEpMax, hFqPos, hFqMax, fun hLimNz => ?_, fun hCl => ?_⟩
    · have hLimU : limI ≠ 0 := fun h0 => hLimNz (by rw [h0]; rfl)
      have ⟨hBuy, hSell⟩ := hLim hLimU
      exact ⟨fun hT => hBuy (of_decide_eq_true hT), fun hF => hSell (by rw [decide_eq_false_iff_not] at hF; exact Classical.not_not.mp hF)⟩
    · have hCond : (modeI = 0 ∨ modeI = 2 ∨ modeI = 3) ∨ ((modeI = 1 ∨ modeI = 4) ∧ allowWideI = 0) := by
        rcases of_decide_eq_true hCl with h0 | hL0
        · exact Or.inl (Or.inl h0)
        · rcases hModeI with h0 | h1 | h4
          · exact Or.inl (Or.inl h0)
          · exact Or.inr ⟨Or.inl h1, by dsimp only [allowWideI]; simp [hL0]⟩
          · exact Or.inr ⟨Or.inr h4, by dsimp only [allowWideI]; simp [hL0]⟩
      exact hClampI hCond (by omega)
  let legTI : SvmMatcherLeg := { mktIdx := i.toNat, mode := modeI, bounds := bndsI, settleLoss := sLossT, fee := feeT, spreadPaid := sprT }
  let legLI : SvmMatcherLeg := { mktIdx := i.toNat, mode := modeI, bounds := bndsI, settleLoss := sLossL, fee := feeL, spreadPaid := sprL }
  have hLegTIValid : legTI.valid mktAt takerData i.toNat k.toNat s :=
    ⟨Nat.le_refl _, hiLtK, hModeI, hBndsValid, rfl, rfl, hFeeTI,
     Nat.le_trans (Nat.le_add_right sprT sprL) hSprTI, hLossTI⟩
  have hLegLIValid : legLI.valid mktAt lpData i.toNat k.toNat s :=
    ⟨Nat.le_refl _, hiLtK, hModeI, hBndsValid, rfl, rfl, hFeeLI,
     Nat.le_trans (Nat.le_add_left sprL sprT) hSprTI, hLossLI⟩
  have hCtxMemEq : ∀ x : UInt64, ctxBuf.toNat ≤ x.toNat → x.toNat < ctxBuf.toNat + 40 → s1.mem x = s.mem x := fun x hx1 hx2 =>
    (hPost1.cf.2 x (by rw [hSaSp]; omega) (by omega)).trans (hSaOut x (by rcases hDisjAC with h | h <;> omega))
  have hMktArrMemEq : ∀ x : UInt64, mktArr.toNat ≤ x.toNat → x.toNat < mktArr.toNat + 64 → s1.mem x = s.mem x := fun x hx1 hx2 =>
    (hPost1.cf.2 x (by rw [hSaSp]; omega) (by omega)).trans (hSaOut x (by rcases hDisjAM with h | h <;> omega))
  have hCtxRd64 : ∀ c : UInt64, c.toNat + 8 ≤ 40 → s1.readU64 (ctxBuf + c) = s.readU64 (ctxBuf + c) := fun c hc =>
    readU64_eq_of_mem_eq fun b hb => by
      have hc0 : (ctxBuf + c).toNat = ctxBuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
      have hbc : ((ctxBuf + c) + UInt64.ofNat b).toNat = ctxBuf.toNat + c.toNat + b := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hc0]; omega), hc0]
      exact hCtxMemEq _ (by omega) (by omega)
  have hI1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hMktArr1 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → s1.readU64 (mktArr + UInt64.ofNat (j * 8)) = mktAt j := fun j hj1 hj2 => by
    rw [← hMktArr j (by omega) hj2]
    exact readU64_eq_of_mem_eq fun b hb => by
      have hc0 : (mktArr + UInt64.ofNat (j * 8)).toNat = mktArr.toNat + j * 8 := u64_add_ofNat_toNat_noWrap (by omega)
      have hbc : ((mktArr + UInt64.ofNat (j * 8)) + UInt64.ofNat b).toNat = mktArr.toNat + j * 8 + b := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hc0]; omega), hc0]
      exact hMktArrMemEq _ (by omega) (by omega)
  exact ⟨s1, legTI, legLI, hCoreI, hNotRes, hLegTIValid, hLegLIValid, hClTI, hClLI, hCapTI, hCapLI, hCtxRd64, hMktArr1, hRest⟩

/-- Compositional multi-market (`k ∈ [1..8]`) specification of `Program.settleMatcherOffersLoop`:
    tracks global footprint, per-market isolation (fronting conservation, S1(a), ADL pro-rata,
    P4 with fronting, `deficitMode = 0`), unconditional global 4-bucket conservation, AND exact
    per-portfolio telescoping `SvmMatcherLeg` lists for BOTH taker and LP! -/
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
    (hMidNe : ∀ j1 j2, i.toNat ≤ j1 → j1 < j2 → j2 < k.toNat →
      s.readU64 (AccountView.dataPtr (mktAt j1) + MktOff.marketId) ≠
      s.readU64 (AccountView.dataPtr (mktAt j2) + MktOff.marketId))
    (hok : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (SettleLoopFootprint dData takerData lpData mktAt i.toNat k.toNat)) ∧
    StackStep s s' ((k.toNat - i.toNat) * 2232) ∧
    ((s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
     (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (∀ j, i.toNat ≤ j → j < k.toNat →
      let mD := AccountView.dataPtr (mktAt j)
      ((s'.readU64 (mD + MktOff.insurance)).toNat + (s'.readU64 (mD + MktOff.insFronted)).toNat =
         (s.readU64 (mD + MktOff.insurance)).toNat + (s.readU64 (mD + MktOff.insFronted)).toNat ∧
       s'.readU16 (mD + MktOff.maxFrontBps) = s.readU16 (mD + MktOff.maxFrontBps) ∧
       (SvmMktMaxFrontValid mD s → SvmMktMaxFrontValid mD s') ∧
       (SvmMktPotMutex mD s → SvmMktPotMutex mD s') ∧
       ((s.readU64 (mD + MktOff.insurance)).toNat ≤ (s'.readU64 (mD + MktOff.insurance)).toNat ∨
        (s'.readU64 (mD + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
          ((s'.readU64 (mD + MktOff.insurance)).toNat + (s'.readU64 (mD + MktOff.insFronted)).toNat) *
            (s.readU16 (mD + MktOff.maxFrontBps)).toNat) ∧
       s.readU8 (mD + MktOff.status) ≠ STATUS_RESOLVED) ∧
      (SvmMktNoBankruptcyNoAdl mD s → SvmMktAdlProRataInv mD s →
        SvmMktNoBankruptcyNoAdl mD s' ∧ SvmMktAdlProRataInv mD s') ∧
      (∃ g l hc : Nat,
        hc + (s'.readU64 (mD + MktOff.totalPosPnl)).toNat + (s.readU64 (mD + MktOff.realizedPool)).toNat +
          (s'.readU64 (mD + MktOff.insFronted)).toNat + l =
        (s.readU64 (mD + MktOff.totalPosPnl)).toNat + (s'.readU64 (mD + MktOff.realizedPool)).toNat +
          (s.readU64 (mD + MktOff.insFronted)).toNat + g) ∧
      (s.readU8 (mD + MktOff.deficitMode) = 0 → s'.readU8 (mD + MktOff.deficitMode) = 0) ∧
      (SvmAdlScaleBound mD s →
        (s.readU64 (mD + MktOff.adlLong)).toNat ≤ (s'.readU64 (mD + MktOff.adlLong)).toNat ∧
        (s.readU64 (mD + MktOff.adlShort)).toNat ≤ (s'.readU64 (mD + MktOff.adlShort)).toNat)) ∧
    (∃ legsT legsL : List SvmMatcherLeg,
      legsT.length = k.toNat - i.toNat ∧ legsL.length = k.toNat - i.toNat ∧
      (∀ l ∈ legsT, l.valid mktAt takerData i.toNat k.toNat s) ∧
      (∀ l ∈ legsL, l.valid mktAt lpData i.toNat k.toNat s) ∧
      svmPflTotalCap takerData s ≤ svmPflTotalCap takerData s' +
        listSum (legsT.map (·.settleLoss)) + listSum (legsT.map (·.fee)) + listSum (legsT.map (·.spreadPaid)) ∧
      svmPflTotalCap lpData s ≤ svmPflTotalCap lpData s' +
        listSum (legsL.map (·.settleLoss)) + listSum (legsL.map (·.fee)) + listSum (legsL.map (·.spreadPaid))) := by
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  -- Helper: transport `SvmMktNoBankruptcyNoAdl`, `SvmMktAdlProRataInv`, and `MktValueEvent` P4 across equal market fields.
  have hMktInvsLift : ∀ (mD : Ptr) (sa sb : SvmState),
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mD + o) = sb.readU64 (mD + o)) →
      (∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat → sa.readU8 (mD + o) = sb.readU8 (mD + o)) →
      (SvmMktNoBankruptcyNoAdl mD sb → SvmMktNoBankruptcyNoAdl mD sa) ∧
      (SvmMktAdlProRataInv mD sb → SvmMktAdlProRataInv mD sa) ∧
      (SvmAdlScaleBound mD sb → SvmAdlScaleBound mD sa) := fun mD sa sb h64 h8 =>
    ⟨fun h => by unfold SvmMktNoBankruptcyNoAdl at h ⊢; rw [h8 MktOff.deficitMode (by decide), h64 MktOff.oiLong (by decide), h64 MktOff.rawBasisLong (by decide), h64 MktOff.oiShort (by decide), h64 MktOff.rawBasisShort (by decide), h64 MktOff.adlLong (by decide), h64 MktOff.adlShort (by decide)]; exact h,
     fun h => by unfold SvmMktAdlProRataInv at h ⊢; rw [h64 MktOff.oiLong (by decide), h64 MktOff.rawBasisLong (by decide), h64 MktOff.adlLong (by decide), h64 MktOff.oiShort (by decide), h64 MktOff.rawBasisShort (by decide), h64 MktOff.adlShort (by decide)]; exact h,
     fun h => by unfold SvmAdlScaleBound at h ⊢; rw [h64 MktOff.oiLong (by decide), h64 MktOff.rawBasisLong (by decide), h64 MktOff.adlLong (by decide), h64 MktOff.oiShort (by decide), h64 MktOff.rawBasisShort (by decide), h64 MktOff.adlShort (by decide)]; exact h⟩
  by_cases hLt8 : i < MAX_LEGS
  · by_cases hLtK : i < k
    · have hiLtK : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hLtK
      have hMI := hMktV i.toNat hiLtK
      have hDMI := hDM i.toNat hiLtK
      have hMTI := hMT i.toNat hiLtK
      have hMLI := hML i.toNat hiLtK
      have hI1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨s1, legTI, legLI, hStepI, hNotResI, hLegTIValid, hLegLIValid, hClTI, hClLI,
        hCapTI, hCapLI, hCtxRd64, hMktArr1, hRest⟩ :=
        settleMatcherOffersLoop_step dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k mktAt
          hK hd hfT hfL hDT hDL hTL hMktV hDM hMT hML hCtxLo hMktArrLo hArgsLo hDisjAC hDisjAM
          i hLt8 hLtK s s' hSp hSpBelowC hSpBelowM hCtx0 hCtx8 hCtx16 hCtx24 hCtx32 hMktArr hModes hok
      have hSp1 : StackRoom s1 ((k.toNat - (i + 1).toNat) * 2232) :=
        hStepI.st.room_after (need := (k.toNat - (i + 1).toNat) * 2232) (hSp.mono (by rw [hI1]; omega))
      -- Helper: `hStepI.memOut` leaves any byte outside `dData`, `takerData`, `lpData`, `mktAt i` (with `≥ STACK_MEM_HI`) unchanged!
      have hStepI_notIn : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
          ¬ inSpan dData DexOff.size x → ¬ inSpan takerData PflOff.size x →
          ¬ inSpan lpData PflOff.size x → ¬ inSpan (AccountView.dataPtr (mktAt i.toNat)) MktOff.size x →
          s1.mem x = s.mem x := fun x hx hnd hnt hnl hnm =>
        hStepI.memOut x fun hor => by
          rcases hor with hSt | hFt
          · omega
          · rcases hFt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
            · exact hnd (hd.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
            · exact hnm (hMI.inSpan_sub (by decide) h)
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
      -- Helper: any market `j > i` is completely untouched by step `i` (`s → s1`)!
      have hMktGtUnch : ∀ j, (i + 1).toNat ≤ j → j < k.toNat →
          ∀ x : UInt64, inSpan (AccountView.dataPtr (mktAt j)) MktOff.size x → s1.mem x = s.mem x := fun j hj1 hj2 x hx => by
        exact hStepI_notIn x (Nat.le_trans (hMktV j hj2).1 hx.1)
          (fun h => spansDisjoint_elim (hDM j hj2) h hx) (fun h => spansDisjoint_elim (hMT j hj2) hx h)
          (fun h => spansDisjoint_elim (hML j hj2) hx h) (fun h => spansDisjoint_elim (hMM j i.toNat hj2 hiLtK (by omega)) hx h)
      have hMktEqFields : ∀ (mD : Ptr) (hm : MktPtrValid mD) (sa sb : SvmState), (∀ x, inSpan mD MktOff.size x → sa.mem x = sb.mem x) →
          (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sa.readU64 (mD + o) = sb.readU64 (mD + o)) ∧
          (∀ o : UInt64, o.toNat + 2 ≤ MktOff.size.toNat → sa.readU16 (mD + o) = sb.readU16 (mD + o)) ∧
          (∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat → sa.readU8 (mD + o) = sb.readU8 (mD + o)) := fun mD hm sa sb hEq =>
        ⟨fun o ho => readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx => hEq x (hm.inSpan_sub ho hx),
         fun o ho => by
           have h0 : sa.mem (mD + o) = sb.mem (mD + o) := hEq _ (hm.inSpan_sub (off := o) (w := 2) ho ⟨Nat.le_refl _, by have : (2 : UInt64).toNat = 2 := rfl; omega⟩)
           have h1 : sa.mem (mD + o + 1) = sb.mem (mD + o + 1) := hEq _ (hm.inSpan_sub (off := o) (w := 2) ho (by
             have hnw := (hm.off_noWrap (off := o) (w := 2) ho (by decide)).2.1
             have h1n : (1 : UInt64).toNat = 1 := rfl; have h2n : (2 : UInt64).toNat = 2 := rfl
             unfold inSpan; rw [u64_add_toNat_noWrap (a := mD + o) (b := 1) (by omega)]; omega))
           unfold SvmState.readU16; rw [h0, h1],
         fun o ho => hEq _ (hm.inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)⟩
      have hMktGtRd64 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          s1.readU64 (AccountView.dataPtr (mktAt j) + o) = s.readU64 (AccountView.dataPtr (mktAt j) + o) :=
        fun j hj1 hj2 => (hMktEqFields _ (hMktV j hj2) s1 s (hMktGtUnch j hj1 hj2)).1
      have hMktGtRd16 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → ∀ o : UInt64, o.toNat + 2 ≤ MktOff.size.toNat →
          s1.readU16 (AccountView.dataPtr (mktAt j) + o) = s.readU16 (AccountView.dataPtr (mktAt j) + o) :=
        fun j hj1 hj2 => (hMktEqFields _ (hMktV j hj2) s1 s (hMktGtUnch j hj1 hj2)).2.1
      have hMktGtRd8 : ∀ j, (i + 1).toNat ≤ j → j < k.toNat → ∀ o : UInt64, o.toNat + 1 ≤ MktOff.size.toNat →
          s1.readU8 (AccountView.dataPtr (mktAt j) + o) = s.readU8 (AccountView.dataPtr (mktAt j) + o) :=
        fun j hj1 hj2 => (hMktEqFields _ (hMktV j hj2) s1 s (hMktGtUnch j hj1 hj2)).2.2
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
      have hMidNe1 : ∀ j1 j2, (i + 1).toNat ≤ j1 → j1 < j2 → j2 < k.toNat →
          s1.readU64 (AccountView.dataPtr (mktAt j1) + MktOff.marketId) ≠
          s1.readU64 (AccountView.dataPtr (mktAt j2) + MktOff.marketId) := fun j1 j2 hj1 hj12 hj2 => by
        rw [hMktGtRd64 j1 hj1 (by omega) MktOff.marketId (by decide),
            hMktGtRd64 j2 (by omega) hj2 MktOff.marketId (by decide)]
        exact hMidNe j1 j2 (by omega) hj12 hj2
      -- Recursive call at `i + 1`!
      have hRec := settleMatcherOffersLoop_spec dData takerData lpData ixPtr mktArr mcData argsBuf ctxBuf k mktAt
        hK hd hfT hfL hDT hDL hTL hMktV hDM hMT hML hMM
        hCtxLo hMktArrLo hArgsLo hDisjAC hDisjAM
        hIxAcc hIxDisjD hIxDisjT hIxDisjL hIxDisjM
        hMcAcc hMcDisjD hMcDisjT hMcDisjL hMcDisjM
        (i + 1) (by omega) s1 s' hSp1
        (Nat.le_trans hStepI.st.2 hSpBelowC) (Nat.le_trans hStepI.st.2 hSpBelowM) (Nat.le_trans hStepI.st.2 hSpBelowA)
        ((hCtxRd64 0 (by decide)).trans hCtx0) ((hCtxRd64 8 (by decide)).trans hCtx8)
        ((hCtxRd64 16 (by decide)).trans hCtx16) ((hCtxRd64 24 (by decide)).trans hCtx24)
        ((hCtxRd64 32 (by decide)).trans hCtx32) hMktArr1 hModes1 hMidNe1 hRest
      rcases hRec with ⟨hRecMem, hRecSp, hRecCons, hRecMkts, legsTR, legsLR, hLenTR, hLenLR, hValTR, hValLR, hCapTR, hCapLR⟩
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
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
        exact (hRecMem x hNotR).trans (hStepI.memOut x hNotI)
      · -- 2. StackStep
        have hSum : 2232 + (k.toNat - (i + 1).toNat) * 2232 = (k.toNat - i.toNat) * 2232 := by rw [hI1]; omega
        exact hSum ▸ hStepI.st.trans hRecSp
      · -- 3. Unconditional 4-bucket conservation
        exact hRecCons.trans hStepI.cons4
      · -- 4. Per-market fronting + S1(a)/ADL/P4 + deficitMode
        intro j hj1 hj2
        by_cases hEqJ : j = i.toNat
        · subst j
          obtain ⟨hRd64, hRd16, hRd8⟩ := hMktEqFields _ hMI s' s1 hMktIUnchRec
          have ⟨hNbL, hAdlL, _⟩ := hMktInvsLift _ s' s1 hRd64 hRd8
          refine ⟨⟨by rw [hRd64 MktOff.insurance (by decide), hRd64 MktOff.insFronted (by decide)]; exact hStepI.navEq,
                   (hRd16 MktOff.maxFrontBps (by decide)).trans hStepI.maxFrEq,
                   fun hMF => svmMktMaxFrontValid_of_fields_eq (hRd16 MktOff.maxFrontBps (by decide)) (hRd64 MktOff.insFronted (by decide)) (hStepI.maxFrValid hMF),
                   fun hPM => svmMktPotMutex_of_fields_eq (hRd64 MktOff.realizedPool (by decide)) (hRd64 MktOff.insFronted (by decide)) (hStepI.potMutexPres hPM),
                   by rw [hRd64 MktOff.insurance (by decide), hRd64 MktOff.insFronted (by decide)]; exact hStepI.insCap,
                   hNotResI⟩,
            fun hnb hadl => let ⟨h1, h3⟩ := hStepI.nbAdl hnb hadl; ⟨hNbL h1, hAdlL h3⟩,
            by rcases hStepI.p4 with ⟨g, l, hc, hId⟩
               exact ⟨g, l, hc, by rw [hRd64 MktOff.totalPosPnl (by decide), hRd64 MktOff.realizedPool (by decide), hRd64 MktOff.insFronted (by decide)]; exact hId⟩,
            fun h0 => by rw [hRd8 MktOff.deficitMode (by decide)]; exact hStepI.def0 h0,
            fun hB => by rw [hRd64 MktOff.adlLong (by decide), hRd64 MktOff.adlShort (by decide)]; exact hStepI.adlMono hB⟩
        · have hjGt : (i + 1).toNat ≤ j := by omega
          have ⟨⟨hNav, hMax, hMF, hPM, hCap, hNR⟩, hInv, hP4, hDef, hAdlMono⟩ := hRecMkts j hjGt hj2
          have ⟨hNbL, hAdlL, hBndL⟩ := hMktInvsLift _ s1 s (hMktGtRd64 j hjGt hj2) (hMktGtRd8 j hjGt hj2)
          refine ⟨⟨by rw [hMktGtRd64 j hjGt hj2 MktOff.insurance (by decide), hMktGtRd64 j hjGt hj2 MktOff.insFronted (by decide)] at hNav; exact hNav,
                   hMax.trans (hMktGtRd16 j hjGt hj2 MktOff.maxFrontBps (by decide)),
                   fun h => hMF (svmMktMaxFrontValid_of_fields_eq (hMktGtRd16 j hjGt hj2 MktOff.maxFrontBps (by decide)) (hMktGtRd64 j hjGt hj2 MktOff.insFronted (by decide)) h),
                   fun h => hPM (svmMktPotMutex_of_fields_eq (hMktGtRd64 j hjGt hj2 MktOff.realizedPool (by decide)) (hMktGtRd64 j hjGt hj2 MktOff.insFronted (by decide)) h),
                   by rw [hMktGtRd64 j hjGt hj2 MktOff.insurance (by decide), hMktGtRd16 j hjGt hj2 MktOff.maxFrontBps (by decide)] at hCap; exact hCap,
                   by rw [← hMktGtRd8 j hjGt hj2 MktOff.status (by decide)]; exact hNR⟩,
            fun hnb hadl => hInv (hNbL hnb) (hAdlL hadl),
            by rcases hP4 with ⟨g, l, hc, hId⟩
               rw [hMktGtRd64 j hjGt hj2 MktOff.totalPosPnl (by decide), hMktGtRd64 j hjGt hj2 MktOff.realizedPool (by decide), hMktGtRd64 j hjGt hj2 MktOff.insFronted (by decide)] at hId
               exact ⟨g, l, hc, hId⟩,
            fun h0 => hDef (by rw [hMktGtRd8 j hjGt hj2 MktOff.deficitMode (by decide)]; exact h0),
            fun hB => by
              have hM := hAdlMono (hBndL hB)
              rw [hMktGtRd64 j hjGt hj2 MktOff.adlLong (by decide), hMktGtRd64 j hjGt hj2 MktOff.adlShort (by decide)] at hM
              exact hM⟩
      · -- 5. Per-portfolio telescoping `SvmMatcherLeg` lists!
        have hLiftRec : ∀ (fX : Ptr) (legI : SvmMatcherLeg) (legsR : List SvmMatcherLeg),
            OtherMktLegsPres fX (s.readU64 (AccountView.dataPtr (mktAt i.toNat) + MktOff.marketId)) s s1 →
            (SvmPflLegsClean fX s → SvmPflLegsClean fX s1) →
            legI.valid mktAt fX i.toNat k.toNat s → (∀ l ∈ legsR, l.valid mktAt fX (i + 1).toNat k.toNat s1) →
            ∀ l ∈ legI :: legsR, l.valid mktAt fX i.toNat k.toNat s := fun fX legI legsR hOth hCl hLegI hValR l hl => by
          rcases List.mem_cons.mp hl with rfl | hMemR
          · exact hLegI
          · rcases hValR l hMemR with ⟨hLoL, hHiL, hMdL, hBvL, hMpL, hMmL, hFeeL, hSprL, hLossL⟩
            have hSumEq := hOth.preserves_other_lossSum (hMidNe i.toNat l.mktIdx (Nat.le_refl _) (by omega) hHiL).symm
              (hMktGtRd64 l.mktIdx hLoL hHiL MktOff.marketId (by decide)) (hMktGtRd64 l.mktIdx hLoL hHiL MktOff.kLong (by decide)) (hMktGtRd64 l.mktIdx hLoL hHiL MktOff.kShort (by decide))
            rw [hMktGtRd64 l.mktIdx hLoL hHiL MktOff.markPrice (by decide)] at hMpL hFeeL hSprL
            rw [hMktGtRd64 l.mktIdx hLoL hHiL MktOff.maxMoveBps (by decide)] at hMmL
            rw [hMktGtRd64 l.mktIdx hLoL hHiL MktOff.tradeFeeBps (by decide)] at hFeeL
            exact ⟨by omega, hHiL, hMdL, hBvL, hMpL, hMmL, hFeeL, hSprL, fun hC => by rw [← hSumEq]; exact hLossL (hC.elim Or.inl fun hc => Or.inr (hCl hc))⟩
        refine ⟨legTI :: legsTR, legLI :: legsLR, by simp [hLenTR, hI1]; omega, by simp [hLenLR, hI1]; omega,
          hLiftRec takerData legTI legsTR hStepI.otherL hClTI hLegTIValid hValTR,
          hLiftRec lpData legLI legsLR hStepI.otherS hClLI hLegLIValid hValLR,
          by simp only [List.map_cons, listSum]; omega, by simp only [List.map_cons, listSum]; omega⟩
    · unfold Program.settleMatcherOffersLoop at hok; simp only [hLt8, ↓reduceDIte] at hok
      have hok := bind_loadU64_ok hok; rw [hCtx24] at hok
      simp only [hLtK, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨_, hs'⟩; subst s'
      have hEqIK : i.toNat = k.toNat := by
        have hNotLt : ¬ i.toNat < k.toNat := fun h => hLtK (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      refine ⟨memEqOutside_refl _ _, StackStep.refl s _, rfl, fun j hj1 hj2 => by omega,
        ⟨[], [], by simp; omega, by simp; omega, (fun _ h => nomatch h), (fun _ h => nomatch h),
         by simp [listSum], by simp [listSum]⟩⟩
  · unfold Program.settleMatcherOffersLoop at hok; simp only [hLt8, ↓reduceDIte, pure_ok_iff] at hok
    rcases hok with ⟨_, hs'⟩; subst s'
    have hEqIK : i.toNat = k.toNat := by
      have hNotLt : ¬ i.toNat < 8 := fun h => hLt8 (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    refine ⟨memEqOutside_refl _ _, StackStep.refl s _, rfl, fun j hj1 hj2 => by omega,
      ⟨[], [], by simp; omega, by simp; omega, (fun _ h => nomatch h), (fun _ h => nomatch h),
       by simp [listSum], by simp [listSum]⟩⟩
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
    ((sPost.readU64 (mD + MktOff.insurance)).toNat + (sPost.readU64 (mD + MktOff.insFronted)).toNat =
       (s.readU64 (mD + MktOff.insurance)).toNat + (s.readU64 (mD + MktOff.insFronted)).toNat ∧
     sPost.readU16 (mD + MktOff.maxFrontBps) = s.readU16 (mD + MktOff.maxFrontBps) ∧
     (SvmMktMaxFrontValid mD s → SvmMktMaxFrontValid mD sPost) ∧
     (SvmMktPotMutex mD s → SvmMktPotMutex mD sPost) ∧
     ((s.readU64 (mD + MktOff.insurance)).toNat ≤ (sPost.readU64 (mD + MktOff.insurance)).toNat ∨
      (sPost.readU64 (mD + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
        ((sPost.readU64 (mD + MktOff.insurance)).toNat + (sPost.readU64 (mD + MktOff.insFronted)).toNat) *
          (s.readU16 (mD + MktOff.maxFrontBps)).toNat) ∧
     s.readU8 (mD + MktOff.status) ≠ STATUS_RESOLVED) ∧
    (SvmMktNoBankruptcyNoAdl mD s → SvmMktAdlProRataInv mD s →
      SvmMktNoBankruptcyNoAdl mD sPost ∧ SvmMktAdlProRataInv mD sPost) ∧
    (∃ g l hc : Nat,
      hc + (sPost.readU64 (mD + MktOff.totalPosPnl)).toNat + (s.readU64 (mD + MktOff.realizedPool)).toNat +
        (sPost.readU64 (mD + MktOff.insFronted)).toNat + l =
      (s.readU64 (mD + MktOff.totalPosPnl)).toNat + (sPost.readU64 (mD + MktOff.realizedPool)).toNat +
        (s.readU64 (mD + MktOff.insFronted)).toNat + g) ∧
    (s.readU8 (mD + MktOff.deficitMode) = 0 → sPost.readU8 (mD + MktOff.deficitMode) = 0) ∧
    (SvmAdlScaleBound mD s →
      (s.readU64 (mD + MktOff.adlLong)).toNat ≤ (sPost.readU64 (mD + MktOff.adlLong)).toNat ∧
      (s.readU64 (mD + MktOff.adlShort)).toNat ≤ (sPost.readU64 (mD + MktOff.adlShort)).toNat)
  hLegs :
    let mktAt := fun j => accPtr ACC_MEM_LO specs (6 + j)
    let fT := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
    let fL := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)
    ∃ legsT legsL : List SvmMatcherLeg,
      legsT.length = k ∧ legsL.length = k ∧
      (∀ l ∈ legsT, l.valid mktAt fT 0 k s) ∧
      (∀ l ∈ legsL, l.valid mktAt fL 0 k s) ∧
      svmPflTotalCap fT s ≤ svmPflTotalCap fT sPost +
        listSum (legsT.map (·.settleLoss)) + listSum (legsT.map (·.fee)) + listSum (legsT.map (·.spreadPaid)) ∧
      svmPflTotalCap fL s ≤ svmPflTotalCap fL sPost +
        listSum (legsL.map (·.settleLoss)) + listSum (legsL.map (·.fee)) + listSum (legsL.map (·.spreadPaid))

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

/-- Helper: lift `svmPflTotalCap`, `SvmPflLegsClean`, and `svmPflMktLossSum` across memory equality on a portfolio + market. -/
private theorem pfl_memEq_lift {fX : Ptr} {sa sb : SvmState} (hf : PflPtrValid fX)
    (hEqF : ∀ x, inSpan fX PflOff.size x → sa.mem x = sb.mem x) :
    svmPflTotalCap fX sa = svmPflTotalCap fX sb ∧
    (SvmPflLegsClean fX sb → SvmPflLegsClean fX sa) ∧
    (∀ mD : Ptr, sa.readU64 (mD + MktOff.marketId) = sb.readU64 (mD + MktOff.marketId) →
      sa.readU64 (mD + MktOff.kLong) = sb.readU64 (mD + MktOff.kLong) →
      sa.readU64 (mD + MktOff.kShort) = sb.readU64 (mD + MktOff.kShort) →
      svmPflMktLossSum mD fX sa = svmPflMktLossSum mD fX sb) := by
  have hRd64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sa.readU64 (fX + o) = sb.readU64 (fX + o) := fun o ho =>
    readU64_eq_of_mem_eq fun b hb => hEqF _ (hf.inSpan_sub (off := o) (w := 8) ho (by
      have hnw := (hf.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
      unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hLegEq : ∀ i : UInt64, i.toNat < 8 →
      let lp := Program.legPtrAt fX i
      sa.readU8 (lp + LegOff.active) = sb.readU8 (lp + LegOff.active) ∧
      sa.readU8 (lp + LegOff.side) = sb.readU8 (lp + LegOff.side) ∧
      sa.readU64 (lp + LegOff.marketId) = sb.readU64 (lp + LegOff.marketId) ∧
      sa.readU64 (lp + LegOff.rawBasis) = sb.readU64 (lp + LegOff.rawBasis) ∧
      sa.readU64 (lp + LegOff.entryK) = sb.readU64 (lp + LegOff.entryK) := fun i hi => by
    have hLpV := legPtrAt_spanValid hf hi
    have h1 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → sa.readU8 (Program.legPtrAt fX i + o) = sb.readU8 (Program.legPtrAt fX i + o) := fun o ho =>
      hEqF _ (hf.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide)
        (legPtrAt_inSpan_legs hf hi (hLpV.inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)))
    have h8 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sa.readU64 (Program.legPtrAt fX i + o) = sb.readU64 (Program.legPtrAt fX i + o) := fun o ho =>
      readU64_eq_of_mem_eq fun b hb => hEqF _ (hf.inSpan_sub (off := PflOff.headerSize) (w := PflOff.size - PflOff.headerSize) (by decide)
        (legPtrAt_inSpan_legs hf hi (hLpV.inSpan_sub (off := o) (w := 8) ho (by
          have hnw := (hLpV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1
          unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))))
    exact ⟨h1 LegOff.active (by decide), h1 LegOff.side (by decide), h8 LegOff.marketId (by decide), h8 LegOff.rawBasis (by decide), h8 LegOff.entryK (by decide)⟩
  refine ⟨by unfold svmPflTotalCap; rw [hRd64 PflOff.capital (by decide), hRd64 PflOff.totalLockedMm (by decide)],
    fun hCl i hi hAct hRaw => by have ⟨a, sd, _, r, _⟩ := hLegEq i hi; rw [sd]; exact hCl i hi (by rw [← a]; exact hAct) (by rw [← r]; exact hRaw),
    fun mD hMid hKL hKS => svmPflMktLossSum_eq_of_slots fun i hi => by
      have ⟨a, sd, m, r, e⟩ := hLegEq i hi; exact svmLegLossAt_eq_of_fields hMid hKL hKS a sd m r e⟩

/-- Helper: unpack `validateMatcherHeader` + `freshCtx`/`argsBuf`/`ctxBuf` stack setup between `cpiCallMatcher` and `settleMatcherOffersLoop`. -/
private theorem op23_post_cpi_setup
    {sCpi sPost : SvmState} {mcData pidPtr mktArr ixPtr ctxBuf k afterMkt trailCnt dData fT fL expSeq : Ptr}
    (hCtxBufVal : ctxBuf = STACK_MEM_HI - 576)
    (hCpiSp : sCpi.stackSp = ctxBuf - 256)
    (hRest : (do
      Program.validateMatcherHeader mcData expSeq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pidPtr; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 k
      storeU64 freshCtx 24 afterMkt; storeU64 freshCtx 32 trailCnt
      let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 ixPtr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 mcData
      storeU64 ctxBuf 24 k; storeU64 ctxBuf 32 argsBuf
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0) sCpi = .ok () sPost) :
    ∃ sf13 : SvmState,
      sCpi.readU32 (mcData + 0) = MAGIC_MRET ∧
      sf13.stackSp = STACK_MEM_HI - 912 ∧
      (∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → sf13.mem x = sCpi.mem x) ∧
      sf13.readU64 (ctxBuf + 0) = ixPtr ∧ sf13.readU64 (ctxBuf + 8) = mktArr ∧
      sf13.readU64 (ctxBuf + 16) = mcData ∧ sf13.readU64 (ctxBuf + 24) = k ∧
      sf13.readU64 (ctxBuf + 32) = STACK_MEM_HI - 912 ∧
      Program.settleMatcherOffersLoop dData fT fL ctxBuf 0 sf13 = .ok () sPost := by
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sVal, hValH, hRest⟩
  rcases kernel_validateMatcherHeader_spec _ _ sCpi sVal hValH with ⟨hsVal, hMcMagCpi, _, _⟩; subst sVal
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨freshCtx, sf1, hAf1, hRest⟩
  rw [stackAlloc_ok_iff] at hAf1; rcases hAf1 with ⟨hFreshEq, hsf1⟩
  have hFreshVal : freshCtx = STACK_MEM_HI - 872 := by rw [hFreshEq, hCpiSp, hCtxBufVal]; decide
  have hFreshNat : freshCtx.toNat = 0x300000000 - 872 := by rw [hFreshVal]; decide
  have hCtxNat : ctxBuf.toNat = 0x300000000 - 576 := by rw [hCtxBufVal]; decide
  have hFreshAdd : ∀ c : UInt64, c.toNat ≤ 40 → (freshCtx + c).toNat = (0x300000000 - 872) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hFreshNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (ctxBuf + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf2, hf2, hRest⟩; rw [storeU64_ok_iff] at hf2
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf3, hf3, hRest⟩; rw [storeU64_ok_iff] at hf3
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf4, hf4, hRest⟩; rw [storeU64_ok_iff] at hf4
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf5, hf5, hRest⟩; rw [storeU64_ok_iff] at hf5
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf6, hf6, hRest⟩; rw [storeU64_ok_iff] at hf6
  have hSf6Sp : sf6.stackSp = freshCtx := by rw [hf6, hf5, hf4, hf3, hf2, hsf1]; rfl
  rw [bind_ok_iff] at hRest; rcases hRest with ⟨argsBuf, sf7, hAf7, hRest⟩
  rw [stackAlloc_ok_iff] at hAf7; rcases hAf7 with ⟨hArgsEq, hsf7⟩
  have hArgsVal : argsBuf = STACK_MEM_HI - 912 := by rw [hArgsEq, hSf6Sp, hFreshVal]; decide
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by rw [hArgsVal]; decide
  have hArgsAdd : ∀ c : UInt64, c.toNat ≤ 40 → (argsBuf + c).toNat = (0x300000000 - 912) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hArgsNat]
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf8, hf8, hRest⟩; rw [storeU64_ok_iff] at hf8
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf9, hf9, hRest⟩; rw [storeU64_ok_iff] at hf9
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf10, hf10, hRest⟩; rw [storeU64_ok_iff] at hf10
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf11, hf11, hRest⟩; rw [storeU64_ok_iff] at hf11
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf12, hf12, hRest⟩; rw [storeU64_ok_iff] at hf12
  rcases (bind_ok_iff ..).mp hRest with ⟨_, sf13, hf13, hRest⟩; rw [storeU64_ok_iff] at hf13
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (ctxBuf + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O ctxBuf o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hFreshM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 32 → stB = stA.writeU64 (freshCtx + o) v →
      (0x300000000 - 520 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O freshCtx o v (by rw [hFreshAdd o (by omega)]; omega) h x (by rw [hFreshAdd o (by omega)]; omega)
  have hCtxRd : ∀ (o : UInt64) (_ : o.toNat ≤ 48) (stA stB : SvmState),
      (∀ x : UInt64, (ctxBuf + o).toNat ≤ x.toNat → x.toNat < (ctxBuf + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (ctxBuf + o) = stB.readU64 (ctxBuf + o) := fun o ho _ _ hEq =>
    readU64_eq_of_memEqRange (by rw [hCtxAdd o (by omega)]; omega) fun x hx => hEq x hx.1 (by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h32n : (32 : UInt64).toNat = 32 := rfl
  refine ⟨sf13, hMcMagCpi, by rw [hf13, hf12, hf11, hf10, hf9, hf8, hsf7]; exact hArgsVal, fun x hx => by
    have h7m : sf7.mem = sf6.mem := by rw [hsf7]
    have h1m : sf1.mem = sCpi.mem := by rw [hsf1]
    rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega),
        hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega),
        hCtxM _ _ 0 _ x (by decide) hf9 (by omega), hW64O argsBuf 32 _ (by rw [hArgsAdd 32 (by decide)]; omega) hf8 x (by rw [hArgsAdd 32 (by decide)]; omega),
        h7m, hFreshM _ _ 32 _ x (by decide) hf6 hx, hFreshM _ _ 24 _ x (by decide) hf5 hx,
        hFreshM _ _ 16 _ x (by decide) hf4 hx, hFreshM _ _ 8 _ x (by decide) hf3 hx, hFreshM _ _ 0 _ x (by decide) hf2 hx, h1m],
    (hCtxRd 0 (by decide) _ sf9 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega), hCtxM _ _ 8 _ x (by decide) hf10 (by omega)]).trans (by rw [hf9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 8 (by decide) _ sf10 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega), hCtxM _ _ 16 _ x (by decide) hf11 (by omega)]).trans (by rw [hf10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 16 (by decide) _ sf11 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega), hCtxM _ _ 24 _ x (by decide) hf12 (by omega)]).trans (by rw [hf11]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd 24 (by decide) _ sf12 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 32 _ x (by decide) hf13 (by omega)]).trans (by rw [hf12]; exact SvmState.readU64_writeU64_same ..),
    by rw [hf13, SvmState.readU64_writeU64_same, hArgsVal], hRest⟩

/-- Helper: unpack the 3 `stackAlloc` (`mktArr`, `reqBuf`, `ctxBuf`) + 12 stores before `prepMatcherOffersLoop`. -/
private theorem op23_req_ctx_setup {α : Type}
    {s sClk sPost : SvmState} {hCpi : VerifyCpiHandler}
    {k8 : UInt8} {k curSlot lpData reqSeq dexKeyPtr pidPtr ixPtr : Ptr} {cont : Ptr → Ptr → Ptr → SolanaM α} {r : α}
    (hClkSp : sClk.stackSp = STACK_MEM_HI - 40) (hClkCpi : sClk.cpiHandler = hCpi)
    (hClkAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hOk : (do
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← loadU64 lpData PflOff.capital)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 reqSeq
      storeU64 ctxBuf 0 dexKeyPtr
      storeU64 ctxBuf 8 pidPtr
      storeU64 ctxBuf 16 ixPtr
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k
      storeU64 ctxBuf 48 curSlot
      cont mktArr reqBuf ctxBuf) sClk = .ok r sPost) :
    let mktArr : Ptr := STACK_MEM_HI - 104
    let reqBuf : Ptr := STACK_MEM_HI - 520
    let ctxBuf : Ptr := STACK_MEM_HI - 576
    ∃ st12 : SvmState,
      st12.stackSp = ctxBuf ∧ st12.cpiHandler = hCpi ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
      st12.mem reqBuf = 2 ∧
      st12.readU64 (ctxBuf + 0) = dexKeyPtr ∧ st12.readU64 (ctxBuf + 8) = pidPtr ∧
      st12.readU64 (ctxBuf + 16) = ixPtr ∧ st12.readU64 (ctxBuf + 24) = mktArr ∧
      st12.readU64 (ctxBuf + 32) = reqBuf ∧ st12.readU64 (ctxBuf + 40) = k ∧
      st12.readU64 (ctxBuf + 48) = curSlot ∧ cont mktArr reqBuf ctxBuf st12 = .ok r sPost := by
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨mktArr, sa1, hA1, hOk⟩; rw [stackAlloc_ok_iff] at hA1; rcases hA1 with ⟨hMktArrEq, hsa1⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨reqBuf, sa2, hA2, hOk⟩; rw [stackAlloc_ok_iff] at hA2; rcases hA2 with ⟨hReqBufEq, hsa2⟩
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨ctxBuf, sa3, hA3, hOk⟩; rw [stackAlloc_ok_iff] at hA3; rcases hA3 with ⟨hCtxBufEq, hsa3⟩
  have hMktArrVal : mktArr = STACK_MEM_HI - 104 := by rw [hMktArrEq, hClkSp]; decide
  have hReqBufVal : reqBuf = STACK_MEM_HI - 520 := by rw [hReqBufEq, hsa1]; dsimp only; rw [hMktArrVal]; decide
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := by rw [hCtxBufEq, hsa2]; dsimp only; rw [hReqBufVal]; decide
  subst hMktArrVal hReqBufVal hCtxBufVal
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqAdd : ∀ c : UInt64, c.toNat ≤ 32 → (STACK_MEM_HI - 520 + c).toNat = (0x300000000 - 520) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hReqBufNat]
  have hCtxAdd : ∀ c : UInt64, c.toNat ≤ 56 → (STACK_MEM_HI - 576 + c).toNat = (0x300000000 - 576) + c.toNat := fun c hc => by rw [u64_add_toNat_noWrap (by omega), hCtxBufNat]
  have hW64O : ∀ {st st' : SvmState} (base o v : UInt64), (base + o).toNat + 8 ≤ 2 ^ 64 → st' = st.writeU64 (base + o) v →
      ∀ x : UInt64, (x.toNat < (base + o).toNat ∨ (base + o).toNat + 8 ≤ x.toNat) → st'.mem x = st.mem x := fun base o v hnw h x hx => by
    rw [h]; exact mem_writeU64_outside_span _ _ x _ hnw (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st1, h1, hOk⟩; rw [storeU8_ok_iff] at h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st2, h2, hOk⟩; rw [storeU8_ok_iff] at h2
  have hOk := bind_loadU64_ok hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st5, h5, hOk⟩; rw [storeU64_ok_iff] at h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st6, h6, hOk⟩; rw [storeU64_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, st12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h1n : (1 : UInt64).toNat = 1 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl; have h40n : (40 : UInt64).toNat = 40 := rfl; have h48n : (48 : UInt64).toNat = 48 := rfl
  have hCtxM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 48 → stB = stA.writeU64 (STACK_MEM_HI - 576 + o) v →
      (x.toNat < 0x300000000 - 576 + o.toNat ∨ 0x300000000 - 576 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hCtxAdd o (by omega)]; omega) h x (by rw [hCtxAdd o (by omega)]; omega)
  have hReqM : ∀ (stA stB : SvmState) (o v x : UInt64), o.toNat ≤ 24 → stB = stA.writeU64 (STACK_MEM_HI - 520 + o) v →
      (x.toNat < 0x300000000 - 520 + o.toNat ∨ 0x300000000 - 520 + o.toNat + 8 ≤ x.toNat) → stB.mem x = stA.mem x := fun stA stB o v x ho h hx =>
    hW64O _ o v (by rw [hReqAdd o (by omega)]; omega) h x (by rw [hReqAdd o (by omega)]; omega)
  have hSt12Ge520 : ∀ x : UInt64, 0x300000000 - 520 ≤ x.toNat → st12.mem x = st5.mem x := fun x hx => by
    rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega),
        hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega),
        hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega), hCtxM _ _ 0 _ x (by decide) h6 (by omega)]
  have hCtxRd12 : ∀ o : UInt64, o.toNat ≤ 48 → ∀ stA stB : SvmState,
      (∀ x : UInt64, (STACK_MEM_HI - 576 + o).toNat ≤ x.toNat → x.toNat < (STACK_MEM_HI - 576 + o).toNat + 8 → stA.mem x = stB.mem x) →
      stA.readU64 (STACK_MEM_HI - 576 + o) = stB.readU64 (STACK_MEM_HI - 576 + o) := fun o ho _ _ hEq =>
    readU64_eq_of_mem_eq fun b hb => hEq _ (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
      (by rw [u64_add_ofNat_toNat_noWrap (by rw [hCtxAdd o (by omega)]; omega)]; omega)
  refine ⟨st12, by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3]; rfl,
    by rw [h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hsa3, hsa2, hsa1]; exact hClkCpi,
    fun x hx => by
      rw [hSt12Ge520 x (by omega), hReqM _ _ 24 _ x (by decide) h5 (by omega), hReqM _ _ 16 _ x (by decide) h4 (by omega),
          hReqM _ _ 8 _ x (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide)] at this; omega),
          h1, mem_writeU8_ne _ _ x _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 0 (by decide)] at this; omega), hsa3, hsa2, hsa1]; exact hClkAcc x hx,
    by rw [hSt12Ge520 _ (by omega), hReqM _ _ 24 _ _ (by decide) h5 (by omega), hReqM _ _ 16 _ _ (by decide) h4 (by omega),
          hReqM _ _ 8 _ _ (by decide) h3 (by omega), h2, mem_writeU8_ne _ _ _ _ (fun he => by have := congrArg UInt64.toNat he; rw [hReqAdd 1 (by decide), hReqBufNat] at this; omega),
          h1, u64_add_0, mem_writeU8_same],
    (hCtxRd12 0 (by decide) _ st6 fun x hx1 hx2 => by rw [hCtxAdd 0 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega), hCtxM _ _ 8 _ x (by decide) h7 (by omega)]).trans (by rw [h6]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 8 (by decide) _ st7 fun x hx1 hx2 => by rw [hCtxAdd 8 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega), hCtxM _ _ 16 _ x (by decide) h8 (by omega)]).trans (by rw [h7]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 16 (by decide) _ st8 fun x hx1 hx2 => by rw [hCtxAdd 16 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega), hCtxM _ _ 24 _ x (by decide) h9 (by omega)]).trans (by rw [h8]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 24 (by decide) _ st9 fun x hx1 hx2 => by rw [hCtxAdd 24 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega), hCtxM _ _ 32 _ x (by decide) h10 (by omega)]).trans (by rw [h9]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 32 (by decide) _ st10 fun x hx1 hx2 => by rw [hCtxAdd 32 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega), hCtxM _ _ 40 _ x (by decide) h11 (by omega)]).trans (by rw [h10]; exact SvmState.readU64_writeU64_same ..),
    (hCtxRd12 40 (by decide) _ st11 fun x hx1 hx2 => by rw [hCtxAdd 40 (by decide)] at hx1 hx2; rw [hCtxM _ _ 48 _ x (by decide) h12 (by omega)]).trans (by rw [h11]; exact SvmState.readU64_writeU64_same ..),
    by rw [h12]; exact SvmState.readU64_writeU64_same .., hOk⟩

/-- Helper: Op 23 matcher CPI call phase (branching on `n ≥ 7 + k` for 3-account vs 1-account CPI). -/
private theorem op23_cpi_phase_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {s sPrep sPost : SvmState} {specs : List SerializedAccSpec} {ixLen k : UInt64} {kCont : SolanaM Unit}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hNdNe : ∀ i j (hi : i < specs.length) (hj : j < specs.length), i ≠ j →
      (specs[i]'hi).isDup = false → (specs[j]'hj).isDup = false →
      accKey s (accPtr ACC_MEM_LO specs i) ≠ accKey s (accPtr ACC_MEM_LO specs j))
    (hkPos : 1 ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hLen6k : 6 + k.toNat ≤ specs.length)
    (hNd3 : (specs[3]'(by omega)).isDup = false) (hNd4 : (specs[4]'(by omega)).isDup = false) (hNd5 : (specs[5]'(by omega)).isDup = false)
    (hMpNeProg : accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId)
    (hPrepSpEq : sPrep.stackSp = STACK_MEM_HI - 576) (hPrepCpiEq : sPrep.cpiHandler = hCpi)
    (hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x)
    (hPrepReq0 : sPrep.mem (STACK_MEM_HI - 520) = 2)
    (hOk : ((do
      if UInt64.ofNat specs.length ≥ 7 + k then do
        SolanaM.require ((← rawLoadU8 (accPtr ACC_MEM_LO specs (6 + k.toNat))) == ABI.nonDupMarker) PErr.aliasedAccounts
        Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
          (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3)
          (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
      else
        Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
          (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
      kCont) : SolanaM Unit) sPrep = .ok () sPost) :
    ∃ sCpi,
      accKey s (accPtr ACC_MEM_LO specs 4) ≠ splTokenProgId ∧ sCpi.stackSp = (STACK_MEM_HI - 576) - 256 ∧
      (∀ a : UInt64, (STACK_MEM_HI - 576).toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → sCpi.mem a = sPrep.mem a) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ ((accPtr ACC_MEM_LO specs 5).toNat + 40 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO specs 5).toNat + 88 + (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat + 10240) →
        sCpi.mem a = s.mem a) ∧
      kCont sCpi = .ok () sPost := by
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccLoVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hReqBufNat : (STACK_MEM_HI - 520).toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : (STACK_MEM_HI - 576).toNat = 0x300000000 - 576 := by decide
  obtain ⟨hLo3, _, hNW3⟩ := validSlot_nonDup_bounds hv (by omega) hNd3
  obtain ⟨hLo4, _, hNW4⟩ := validSlot_nonDup_bounds hv (by omega) hNd4
  obtain ⟨hLo5, hDL5, hNW5⟩ := validSlot_nonDup_bounds hv (by omega) hNd5
  have hPrepAccKey : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 88 ≤ 2 ^ 64 → accKey sPrep p = accKey s p := fun p h1 h2 =>
    readPubkey_eq_of_memEqRange (by rw [keyPtr_toNat_of_lt (by omega)]; omega) fun x hx => hPrepAccOrig x (by unfold inSpan at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)
  have hPrepDL5 : sPrep.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      fun x hx => hPrepAccOrig x (by unfold inSpan at hx; rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; omega)
  have hShiftMask : (((32 + k * 48) <<< 8) ||| 1) &&& 3 = 1 ∧ (((32 + k * 48) <<< 8) ||| 3) &&& 3 = 3 := by
    have hk8 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      have h1 : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 ∨ k.toNat = 8 := by omega
      rcases h1 with h | h | h | h | h | h | h | h <;> first | exact Or.inl (UInt64.toNat_inj.mp h) | exact Or.inr (Or.inl (UInt64.toNat_inj.mp h)) | exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))) | exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
    rcases hk8 with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  by_cases hN7k : UInt64.ofNat specs.length ≥ 7 + k
  · simp only [hN7k, ↓reduceIte] at hOk
    have hLen7k : 6 + k.toNat < specs.length := by
      have h7k : (7 + k).toNat = 7 + k.toNat := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
      have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
      have hLe := UInt64.le_iff_toNat_le.mp hN7k; rw [h7k, hOf] at hLe; omega
    have ⟨hNdExB, hOk⟩ := bind_require_ok (bind_rawLoadU8_ok hOk)
    have hLoEx : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs (6 + k.toNat)).toNat := by rw [hv.accPtr_toNat (Nat.le_of_lt hLen7k)]; have := hv.aboveAccLo; omega
    have hNdEx : (specs[6 + k.toNat]'hLen7k).isDup = false :=
      nonDup_of_marker_on_validInput hv hLen7k (by rw [← hPrepAccOrig _ hLoEx]; exact beq_iff_eq.mp hNdExB)
    obtain ⟨_, _, hNWEx⟩ := validSlot_nonDup_bounds hv hLen7k hNdEx
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sCpi, hCpiCall, hRest⟩
    have hF := cpiCallMatcher_agave_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs (6 + k.toNat)) (accPtr ACC_MEM_LO specs 3) (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3) sPrep sCpi hPrepCpiEq
      (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega) (Or.inr hShiftMask.2) hPrepReq0 (by rw [hPrepSpEq]; omega)
      (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg) ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩
      (fun _ => ⟨hLoEx, by omega, hLo3, by omega,
        by rw [hPrepAccKey _ hLoEx (by omega), hPrepAccKey _ hLo5 (by omega)]; exact hNdNe (6 + k.toNat) 5 hLen7k (by omega) (by omega) hNdEx hNd5,
        by rw [hPrepAccKey _ hLo3 (by omega), hPrepAccKey _ hLo5 (by omega)]; exact hNdNe 3 5 (by omega) (by omega) (by omega) hNd3 hNd5⟩) hCpiCall
    rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF
    exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩
  · simp only [hN7k, ↓reduceIte] at hOk
    rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, sCpi, hCpiCall, hRest⟩
    have hMask1 := hShiftMask.1
    have hF := cpiCallMatcher_agave_frame hPol (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
      (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1) sPrep sCpi hPrepCpiEq
      (by rw [hPrepSpEq]; omega) (by rw [hPrepSpEq]; omega) (Or.inl hMask1) hPrepReq0 (by rw [hPrepSpEq]; omega)
      (by rw [hPrepAccKey _ hLo4 (by omega)]; exact hMpNeProg) ⟨hLo4, by omega⟩ ⟨hLo5, by rw [hPrepDL5, hDL5]; omega⟩
      (fun h3 => absurd (hMask1.symm.trans h3) (by decide)) hCpiCall
    rw [hPrepAccKey _ hLo4 (by omega), hPrepSpEq, hPrepDL5] at hF
    exact ⟨sCpi, hF.1, hF.2.2.1, hF.2.2.2.1, fun a ha1 ha2 => (hF.2.2.2.2 a ha1 ha2).trans (hPrepAccOrig a ha1), hRest⟩

/-- Named post-setup body of `Program.handleTradeWithMatcher` (identical by `rfl` to the tail after
    `storeU64 ctxBuf 48 curSlot`), keeping `op23_parse_prefix_spec` and `op23_exec_spec` fast. -/
private def op23_tail_body (specs : List SerializedAccSpec) (ixLen k reqSeq : UInt64) : SolanaM Unit := do
  let afterMkts ← Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs 6) (STACK_MEM_HI - 576) 0
  if UInt64.ofNat specs.length ≥ 7 + k then do
    SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) afterMkts (accPtr ACC_MEM_LO specs 3)
      (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 3)
  else
    Program.cpiCallMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) 0 0
      (STACK_MEM_HI - 520) (((32 + k * 48) <<< 8) ||| 1)
  Program.validateMatcherHeader (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) reqSeq
  let trailCnt := if UInt64.ofNat specs.length > 6 + k then UInt64.ofNat specs.length - (6 + k) else 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
  storeU64 freshCtx 8 (STACK_MEM_HI - 104); storeU64 freshCtx 16 k
  storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
  let argsBuf ← stackAlloc 40; storeU64 argsBuf 32 freshCtx
  storeU64 (STACK_MEM_HI - 576) 0 (afterAccsPtr ACC_MEM_LO specs + 8)
  storeU64 (STACK_MEM_HI - 576) 8 (STACK_MEM_HI - 104)
  storeU64 (STACK_MEM_HI - 576) 16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5))
  storeU64 (STACK_MEM_HI - 576) 24 k; storeU64 (STACK_MEM_HI - 576) 32 argsBuf
  Program.settleMatcherOffersLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3))
    (STACK_MEM_HI - 576) 0

/-- Helper: Op 23 parsing + header/matcher/clock validation prefix (factored out of `op23_exec_spec`
    so both lemmas elaborate well below default heartbeats). -/
private theorem op23_parse_prefix_spec
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {s sPost : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hCpiEq : s.cpiHandler = hCpi)
    (hProgIdEq : readPubkey s (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) = progId)
    (hSpEq : s.stackSp = STACK_MEM_HI)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ (k : UInt64) (hkEq : k = (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64)
      (hkPos : 1 ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hLen6k : 6 + k.toNat ≤ specs.length),
      2 + k.toNat * 18 ≤ ixLen.toNat ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      s.readU8 (accPtr ACC_MEM_LO specs 2 + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 0 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 1 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s (accPtr ACC_MEM_LO specs 0) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + 0) = MAGIC_DEX ∧
      accOwner s (accPtr ACC_MEM_LO specs 1) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.owner) = accKey s (accPtr ACC_MEM_LO specs 2) ∧
      accOwner s (accPtr ACC_MEM_LO specs 3) = progId ∧
      s.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 0) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.dex) = accKey s (accPtr ACC_MEM_LO specs 0) ∧
      readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero ∧
      accKey s (accPtr ACC_MEM_LO specs 5) = readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ∧
      accOwner s (accPtr ACC_MEM_LO specs 5) = accKey s (accPtr ACC_MEM_LO specs 4) ∧
      accKey s (accPtr ACC_MEM_LO specs 4) ≠ progId ∧
      16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat ∧
      ∃ curSlot st12,
        st12.stackSp = STACK_MEM_HI - 576 ∧ st12.cpiHandler = hCpi ∧
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st12.mem x = s.mem x) ∧
        st12.mem (STACK_MEM_HI - 520) = 2 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 0) = AccountView.keyPtr (accPtr ACC_MEM_LO specs 0) ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 8) = afterAccsPtr ACC_MEM_LO specs + 8 + ixLen ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 16) = afterAccsPtr ACC_MEM_LO specs + 8 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 24) = STACK_MEM_HI - 104 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 32) = STACK_MEM_HI - 520 ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 40) = k ∧
        st12.readU64 ((STACK_MEM_HI - 576) + 48) = curSlot ∧
        op23_tail_body specs ixLen k (s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 8) + 1) st12 = .ok () sPost := by
  unfold Program.handleTradeWithMatcher at hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨⟨n, dex, ix, progIdPtr⟩, s0, hP, hOk⟩
  rw [hv.parseIxOnly_valid] at hP; cases hP; dsimp only at hOk
  have ⟨hN7Ix20, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN7Ix20
  have hOk := bind_loadU8_ok hOk
  let k : UInt64 := (s.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toUInt64
  have ⟨hkBnd, hOk⟩ := bind_require_ok hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkBnd
  have hkPos : 1 ≤ k.toNat := by have : (1 : UInt64).toNat = 1 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.1
  have hkLe : k.toNat ≤ 8 := by have : MAX_LEGS.toNat = 8 := rfl; exact UInt64.le_iff_toNat_le.mp hkBnd.2
  have ⟨hNGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hNGe
  have ⟨hIxGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hIxGe
  have hLen6k : 6 + k.toNat ≤ specs.length := by
    have h6k : (6 + k).toNat = 6 + k.toNat := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
    have hOf : (UInt64.ofNat specs.length).toNat = specs.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hLe := UInt64.le_iff_toNat_le.mp hNGe; rw [h6k, hOf] at hLe; omega
  have hIx2k : 2 + k.toNat * 18 ≤ ixLen.toNat := by
    have h18 : (k * 18).toNat = k.toNat * 18 := by rw [UInt64.toNat_mul, show (18 : UInt64).toNat = 18 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h2 : (2 + k * 18).toNat = 2 + k.toNat * 18 := by rw [u64_add_toNat_noWrap (by rw [h18]; have : (2 : UInt64).toNat = 2 := rfl; omega), h18]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hIxGe; rw [h2] at hLe; omega
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN0, hOk⟩; rw [hv.nextCursor_at (by omega), show (0 + 1 : Nat) = 1 from rfl] at hN0; cases hN0
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN1, hOk⟩; rw [hv.nextCursor_at (by omega), show (1 + 1 : Nat) = 2 from rfl] at hN1; cases hN1
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN2, hOk⟩; rw [hv.nextCursor_at (by omega), show (2 + 1 : Nat) = 3 from rfl] at hN2; cases hN2
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN3, hOk⟩; rw [hv.nextCursor_at (by omega), show (3 + 1 : Nat) = 4 from rfl] at hN3; cases hN3
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN4, hOk⟩; rw [hv.nextCursor_at (by omega), show (4 + 1 : Nat) = 5 from rfl] at hN4; cases hN4
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨_, _, hN5, hOk⟩; rw [hv.nextCursor_at (by omega), show (5 + 1 : Nat) = 6 from rfl] at hN5; cases hN5
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd4Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hOk with ⟨_, hNd5Ok, hOk⟩
  have hNd0 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd0Ok).1
  have hNd1 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd1Ok).1
  have hNd2 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd2Ok).1
  have hNd3 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd3Ok).1
  have hNd4 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd4Ok).1
  have hNd5 := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hNd5Ok).1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hOk with ⟨_, hSig2Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt0Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hOk with ⟨_, hWrt5Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, _, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm0, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm1, hOk⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hOk with ⟨_, hCm3, hOk⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm0 with ⟨hOwn0P, hLen0, hMag0, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm1 with ⟨hOwn1P, hLen1, hMag1, _⟩
  rcases (prog_checkOwnedMagic_ok_iff ..).mp hCm3 with ⟨hOwn3P, hLen3, hMag3, _⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex1Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hDex3Ok, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn1KOk, hOk⟩
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hOk with ⟨_, hPzOk, hOk⟩
  have ⟨hNotZ, hOk⟩ := bind_require_ok hOk
  have hMcNz3 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + PflOff.matcherCtx) ≠ Pubkey.zero := by
    have hPz := ((prog_pubkeyIsZero_ok_iff ..).mp hPzOk).1; rw [hPz] at hNotZ; simpa using hNotZ
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hMcEqOk, hOk⟩
  rcases bind_pureM_ok (PureM.isExecutable _) hOk with ⟨_, _, hOk⟩; have ⟨_, hOk⟩ := bind_require_ok hOk
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hOk with ⟨_, hMpNeOk, hOk⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hOk with ⟨_, hOwn5Ok, hOk⟩
  rcases bind_pureM_ok (PureM.dataLen _) hOk with ⟨mcDL, hMcDLOk, hOk⟩
  have hMcDLEq : mcDL = s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) := by unfold AccountView.dataLen rawLoadU64 at hMcDLOk; cases hMcDLOk; rfl
  have ⟨hMcLenGe, hOk⟩ := bind_require_ok hOk; simp only [decide_eq_true_eq] at hMcLenGe
  have hMcLenNat : 16 + k.toNat * 16 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
    rw [hMcDLEq] at hMcLenGe
    have h16k : (k * 16).toNat = k.toNat * 16 := by rw [UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h16 : (16 + k * 16).toNat = 16 + k.toNat * 16 := by rw [u64_add_toNat_noWrap (by rw [h16k]; have : (16 : UInt64).toNat = 16 := rfl; omega), h16k]; rfl
    have hLe := UInt64.le_iff_toNat_le.mp hMcLenGe; rw [h16] at hLe; omega
  have hOk := bind_loadU64_ok hOk
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨curSlot, sClk, hClk, hOk⟩
  have ⟨hClkSp, hClkCpi, hClkAcc⟩ := prog_getClockSlot_full hSpEq hClk
  obtain ⟨st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩ :=
    op23_req_ctx_setup (s := s) hClkSp (hClkCpi.trans hCpiEq) hClkAcc hOk
  exact ⟨k, rfl, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    ((prog_requireSigner_ok_iff ..).mp hSig2Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt0Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt1Ok).1, ((prog_requireWritable_ok_iff ..).mp hWrt3Ok).1,
    ((prog_requireWritable_ok_iff ..).mp hWrt5Ok).1, hOwn0P.trans hProgIdEq, hLen0, hMag0,
    hOwn1P.trans hProgIdEq, hLen1, hMag1, ((prog_requireKeyEq_ok_iff ..).mp hDex1Ok).1.symm,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn1KOk).1.symm, hOwn3P.trans hProgIdEq, hLen3, hMag3,
    ((prog_requireKeyEq_ok_iff ..).mp hDex3Ok).1.symm, hMcNz3, ((prog_requireKeyEq_ok_iff ..).mp hMcEqOk).1,
    ((prog_requireKeyEq_ok_iff ..).mp hOwn5Ok).1, by rw [← hProgIdEq]; exact ((prog_requireKeyNe_ok_iff ..).mp hMpNeOk).1,
    hMcLenNat, curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0, hC0, hC8, hC16, hC24, hC32, hC40, hC48, hOk⟩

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
  obtain ⟨k, _, hkPos, hkLe, hLen6k, hIx2k, hNd0, hNd1, hNd2, hNd3, hNd4, hNd5,
    hSig2, hWrt0, hWrt1, hWrt3, hWrt5, hOwn0, hLen0, hMag0, hOwn1, hLen1, hMag1, hDex1, hOwner1,
    hOwn3, hLen3, hMag3, hDex3, hMcNz3, hMcEq3, hOwn5, hMpNeProg, hMcLenNat,
    curSlot, st12, hSt12Sp, hSt12Cpi, hSt12Acc, hSt12Req0,
    hC12_0, hC12_8, hC12_16, hC12_24, hC12_32, hC12_40, hC12_48, hOk⟩ :=
    op23_parse_prefix_spec hv hCpiEq hProgIdEq hSpEq hOk
  unfold op23_tail_body at hOk
  let mktArr : Ptr := STACK_MEM_HI - 104
  let reqBuf : Ptr := STACK_MEM_HI - 520
  let ctxBuf : Ptr := STACK_MEM_HI - 576
  have hCtxBufVal : ctxBuf = STACK_MEM_HI - 576 := rfl
  have hMktArrNat : mktArr.toNat = 0x300000000 - 104 := by decide
  have hReqBufNat : reqBuf.toNat = 0x300000000 - 520 := by decide
  have hCtxBufNat : ctxBuf.toNat = 0x300000000 - 576 := by decide
  -- Geometry bounds for `ixPtr`, `progIdPtr`, `dex`, `matcherProg`, `matcherCtx`, `lpPfl`
  have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hAfterNat : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := hv.accPtr_toNat (Nat.le_refl specs.length)
  have hIxPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat specs specs.length := by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by rw [hAfterNat]; omega), hAfterNat]; omega
  have hProgPtrNat : (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat = ACC_MEM_LO.toNat + 16 + accOffsetNat specs specs.length + ixLen.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hIxPtrNat]; omega), hIxPtrNat]
  have hIxOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8).toNat ∧ (afterAccsPtr ACC_MEM_LO specs + 8).toNat + 2 + k.toNat * 18 < 2 ^ 64 := ⟨by omega, by omega⟩
  have hProgOk : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat ∧ (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen).toNat + 32 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  obtain ⟨hLo0, hDL0, hNW0⟩ := validSlot_nonDup_bounds hv (by omega) hNd0
  obtain ⟨hLo1, hDL1, hNW1⟩ := validSlot_nonDup_bounds hv (by omega) hNd1
  obtain ⟨hLo3, hDL3, hNW3⟩ := validSlot_nonDup_bounds hv (by omega) hNd3
  obtain ⟨hLo4, _, hNW4⟩ := validSlot_nonDup_bounds hv (by omega) hNd4
  obtain ⟨hLo5, hDL5, hNW5⟩ := validSlot_nonDup_bounds hv (by omega) hNd5
  -- Run `prepMatcherOffersLoop`
  rw [bind_ok_iff] at hOk; rcases hOk with ⟨afterMkts, sPrep, hPrep, hOk⟩
  have hPrepS := prepMatcherOffersLoop_spec hv (accPtr ACC_MEM_LO specs 0) (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)
    (afterAccsPtr ACC_MEM_LO specs + 8) mktArr reqBuf ctxBuf k curSlot hkLe hLen6k
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    0 (Nat.zero_le _) afterMkts st12 sPrep hSt12Acc hC12_0 hC12_8 hC12_16 hC12_24 hC12_32 hC12_40 hC12_48
    hIxOk hProgOk ⟨hLo0, by omega⟩ (fun _ h => by have : (0 : UInt64).toNat = 0 := rfl; omega) hPrep
  rcases hPrepS with ⟨rfl, hPrepSp, hPrepCpi, _, hPrepAcc, hPrepFrame, _, hPrepMkts⟩
  have hPrepSpEq : sPrep.stackSp = ctxBuf := hPrepSp.trans hSt12Sp
  have hPrepCpiEq : sPrep.cpiHandler = hCpi := hPrepCpi.trans hSt12Cpi
  have hPrepAccOrig : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => (hPrepAcc x (by omega)).trans (hSt12Acc x hx)
  have hPrepReq0 : sPrep.mem reqBuf = 2 := by rw [hPrepFrame reqBuf (Or.inl (by omega)) (Or.inl (by omega))]; exact hSt12Req0
  obtain ⟨sCpi, hMpNeSpl, hCpiSp, hCpiStk, hCpiAcc, hRest⟩ :=
    op23_cpi_phase_spec hPol hv hNdNe hkPos hkLe hLen6k hNd3 hNd4 hNd5 hMpNeProg hPrepSpEq hPrepCpiEq hPrepAccOrig hPrepReq0 hOk
  obtain ⟨sf13, hMcMagCpi, hSf13Sp, hSf13Out, hSf13Ctx0, hSf13Ctx8, hSf13Ctx16, hSf13Ctx24, hSf13Ctx32, hRest⟩ :=
    op23_post_cpi_setup hCtxBufVal hCpiSp hRest
  let argsBuf : Ptr := STACK_MEM_HI - 912
  have hArgsNat : argsBuf.toNat = 0x300000000 - 912 := by decide
  have hSf13SpNat : (STACK_MEM_HI - 912).toNat = 0x300000000 - 912 := by decide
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
        exact (hSf13Out _ (by omega)).trans (hCpiStk _ (by rw [← hCtxBufVal, hCtxBufNat]; omega) (by omega))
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
    rw [hEq]; exact (hPrepMkts j (Nat.zero_le _) hj).2.2.2.2.2.2.2.1.1
  -- Helper: `sf13` agrees with `s` on any non-slot-5 data span (`dex`, `takerPfl`, `lpPfl`, `mkt_j`)!
  have hSf13SlotEq : ∀ (idx : Nat) (hi : idx < specs.length) (hne5 : idx ≠ 5) (hnd : (specs[idx]'hi).isDup = false)
      (sz : UInt64) (_ : sz.toNat ≤ (specs[idx]'hi).dataLen.toNat) (x : UInt64),
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x → sf13.mem x = s.mem x := fun idx hi hne5 hnd sz hsz x hx => by
    obtain ⟨hLo, _, hNW⟩ := validSlot_nonDup_bounds hv hi hnd
    have hDP := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs idx) (by omega)
    exact (hSf13Out x (by unfold inSpan at hx; omega)).trans
      (hCpiAcc x (by unfold inSpan at hx; omega) (validSlot_disjoint_from_slot5_cpi hv hi (by omega) hne5 hnd hNd5 hsz hx))
  have hDexRd64 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + o) := fun o ho =>
    readU64_eq_of_memEqRange (hdV.off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hSf13SlotEq 0 (by omega) (by decide) hNd0 DexOff.size (by rw [hLen0Eq]; exact Nat.le_refl _) x (hdV.inSpan_sub ho hx)
  have hMktRd64 : ∀ j (hj : j < k.toNat) (o : UInt64), o.toNat + 8 ≤ MktOff.size.toNat →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := fun j hj o ho =>
    readU64_eq_of_memEqRange ((hMktV j hj).off_noWrap (off := o) (w := 8) ho (by decide)).2.1 fun x hx =>
      hSf13SlotEq (6 + j) (by omega) (by omega) (hMktNd j hj) MktOff.size (by rw [hLenMktEq j hj]; exact Nat.le_refl _) x ((hMktV j hj).inSpan_sub ho hx)
  have hMktRd8 : ∀ j (hj : j < k.toNat) (o : UInt64), o.toNat + 1 ≤ MktOff.size.toNat →
      sf13.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := fun j hj o ho =>
    hSf13SlotEq (6 + j) (by omega) (by omega) (hMktNd j hj) MktOff.size (by rw [hLenMktEq j hj]; exact Nat.le_refl _) _
      ((hMktV j hj).inSpan_sub (off := o) (w := 1) ho ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
  have hMktRd16 : ∀ j (hj : j < k.toNat) (o : UInt64), o.toNat + 2 ≤ MktOff.size.toNat →
      sf13.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := fun j hj o ho => by
    have h0 : sf13.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) = s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o) := hMktRd8 j hj o (by omega)
    have h1 : sf13.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o + 1) = s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o + 1) := by
      rw [show AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + o + 1 = AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j)) + (o + 1) by rw [u64_add_assoc]]
      exact hMktRd8 j hj (o + 1) (by rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; have : MktOff.size.toNat = 400 := rfl; omega)]; have : (1 : UInt64).toNat = 1 := rfl; omega)
    unfold SvmState.readU16; rw [h0, h1]
  have hSf13MidNe : ∀ j1 j2, 0 ≤ j1 → j1 < j2 → j2 < k.toNat →
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j1)) + MktOff.marketId) ≠
      sf13.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j2)) + MktOff.marketId) := fun j1 j2 _ hj12 hj2 => by
    rw [hMktRd64 j1 (by omega) MktOff.marketId (by decide), hMktRd64 j2 hj2 MktOff.marketId (by decide)]
    exact (hPrepMkts j2 (Nat.zero_le _) hj2).2.2.2.2.2.2.2.2 j1 hj12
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
    hSf13Ctx0 hSf13Ctx8 hSf13Ctx16 hSf13Ctx24 hSf13Ctx32 hSf13MktArr hSf13Modes hSf13MidNe hRest
  rcases hLoop with ⟨hLoopMem, _, hLoopCons, hLoopMkts, legsT, legsL, hLenT, hLenL, hValT, hValL, hCapT, hCapL⟩
  -- Transport `svmPflTotalCap`, `SvmPflLegsClean`, `svmPflMktLossSum` from `sf13` to `s` for slots 1 & 3!
  have ⟨hCapTEq, hClTLift, hSumTBase⟩ := pfl_memEq_lift hfTV (hSf13SlotEq 1 (by omega) (by decide) hNd1 PflOff.size (by rw [hLen1Eq]; exact Nat.le_refl _))
  have ⟨hCapLEq, hClLLift, hSumLBase⟩ := pfl_memEq_lift hfLV (hSf13SlotEq 3 (by omega) (by decide) hNd3 PflOff.size (by rw [hLen3Eq]; exact Nat.le_refl _))
  have hSumTEq : ∀ j (hj : j < k.toNat),
      svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) sf13 =
      svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) s :=
    fun j hj => hSumTBase _ (hMktRd64 j hj MktOff.marketId (by decide)) (hMktRd64 j hj MktOff.kLong (by decide)) (hMktRd64 j hj MktOff.kShort (by decide))
  have hSumLEq : ∀ j (hj : j < k.toNat),
      svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) sf13 =
      svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) s :=
    fun j hj => hSumLBase _ (hMktRd64 j hj MktOff.marketId (by decide)) (hMktRd64 j hj MktOff.kLong (by decide)) (hMktRd64 j hj MktOff.kShort (by decide))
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
  refine ⟨k.toNat, {
    hkPos := hkPos, hkLe := hkLe, hLen := hLen6k,
    hNd0 := hNd0, hNd1 := hNd1, hNd2 := hNd2, hNd3 := hNd3, hNd4 := hNd4, hNd5 := hNd5,
    hWrt0 := hWrt0, hWrt1 := hWrt1, hSig2 := hSig2, hWrt3 := hWrt3, hWrt5 := hWrt5,
    hOwn0 := hOwn0, hLen0 := hLen0, hMag0 := hMag0,
    hOwn1 := hOwn1, hLen1 := hLen1, hMag1 := hMag1, hDex1 := hDex1, hOwner1 := hOwner1,
    hOwn3 := hOwn3, hLen3 := hLen3, hMag3 := hMag3, hDex3 := hDex3, hMcNz3 := hMcNz3, hMcEq3 := hMcEq3,
    hOwn5 := hOwn5, hMpNeProg := hMpNeProg, hMpNeSpl := hMpNeSpl, hPostMcMag := hPostMcMag,
    hMktNd := hMktNd, hMktWrt := hMktWrt, hMktOwn := hMktOwn, hMktLen := hMktLen, hMktMag := hMktMag, hMktDex := hMktDex,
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
      have ⟨⟨hNav, hMax, hMF, hPM, hCap, hNR⟩, hInv, hP4, hDef, hAdlMono⟩ := hLoopMkts j (Nat.zero_le _) hj
      refine ⟨⟨by rw [hMktRd64 j hj MktOff.insurance (by decide), hMktRd64 j hj MktOff.insFronted (by decide)] at hNav; exact hNav,
               hMax.trans (hMktRd16 j hj MktOff.maxFrontBps (by decide)),
               fun h => hMF (svmMktMaxFrontValid_of_fields_eq (hMktRd16 j hj MktOff.maxFrontBps (by decide))
                 (hMktRd64 j hj MktOff.insFronted (by decide)) h),
               fun h => hPM (svmMktPotMutex_of_fields_eq (hMktRd64 j hj MktOff.realizedPool (by decide))
                 (hMktRd64 j hj MktOff.insFronted (by decide)) h),
               by rw [hMktRd64 j hj MktOff.insurance (by decide), hMktRd16 j hj MktOff.maxFrontBps (by decide)] at hCap; exact hCap,
               by rw [← hMktRd8 j hj MktOff.status (by decide)]; exact hNR⟩,
        fun hnb hadl => hInv
          (by unfold SvmMktNoBankruptcyNoAdl at hnb ⊢
              rw [hMktRd8 j hj MktOff.deficitMode (by decide), hMktRd64 j hj MktOff.oiLong (by decide),
                  hMktRd64 j hj MktOff.rawBasisLong (by decide), hMktRd64 j hj MktOff.oiShort (by decide),
                  hMktRd64 j hj MktOff.rawBasisShort (by decide), hMktRd64 j hj MktOff.adlLong (by decide),
                  hMktRd64 j hj MktOff.adlShort (by decide)]; exact hnb)
          (by unfold SvmMktAdlProRataInv at hadl ⊢
              rw [hMktRd64 j hj MktOff.oiLong (by decide), hMktRd64 j hj MktOff.rawBasisLong (by decide),
                  hMktRd64 j hj MktOff.adlLong (by decide), hMktRd64 j hj MktOff.oiShort (by decide),
                  hMktRd64 j hj MktOff.rawBasisShort (by decide), hMktRd64 j hj MktOff.adlShort (by decide)]; exact hadl),
        by rcases hP4 with ⟨g, l, hc, hId⟩
           rw [hMktRd64 j hj MktOff.totalPosPnl (by decide), hMktRd64 j hj MktOff.realizedPool (by decide),
               hMktRd64 j hj MktOff.insFronted (by decide)] at hId
           exact ⟨g, l, hc, hId⟩,
        fun h0 => hDef (by rw [hMktRd8 j hj MktOff.deficitMode (by decide)]; exact h0),
        fun hB => by
          have hB1 : SvmAdlScaleBound (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) sf13 := by
            unfold SvmAdlScaleBound at hB ⊢
            rw [hMktRd64 j hj MktOff.oiLong (by decide), hMktRd64 j hj MktOff.rawBasisLong (by decide),
                hMktRd64 j hj MktOff.adlLong (by decide), hMktRd64 j hj MktOff.oiShort (by decide),
                hMktRd64 j hj MktOff.rawBasisShort (by decide), hMktRd64 j hj MktOff.adlShort (by decide)]
            exact hB
          have hM := hAdlMono hB1
          rw [hMktRd64 j hj MktOff.adlLong (by decide), hMktRd64 j hj MktOff.adlShort (by decide)] at hM
          exact hM⟩,
    hLegs :=
      let liftVal : ∀ (fX : Ptr), (SvmPflLegsClean fX s → SvmPflLegsClean fX sf13) →
          (∀ j (hj : j < k.toNat), svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) fX sf13 =
            svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j))) fX s) →
          ∀ (legs : List SvmMatcherLeg), (∀ l ∈ legs, l.valid (fun j => accPtr ACC_MEM_LO specs (6 + j)) fX 0 k.toNat sf13) →
          ∀ l ∈ legs, l.valid (fun j => accPtr ACC_MEM_LO specs (6 + j)) fX 0 k.toNat s :=
        fun fX hCl hSum legs hAll l hl => by
          rcases hAll l hl with ⟨hLo, hHi, hMd, hBv, hMp, hMm, hFee, hSpr, hLoss⟩; dsimp only at hMp hMm hFee hSpr
          rw [hMktRd64 l.mktIdx hHi MktOff.markPrice (by decide)] at hMp hFee hSpr
          rw [hMktRd64 l.mktIdx hHi MktOff.maxMoveBps (by decide)] at hMm; rw [hMktRd64 l.mktIdx hHi MktOff.tradeFeeBps (by decide)] at hFee
          exact ⟨hLo, hHi, hMd, hBv, hMp, hMm, hFee, hSpr, fun hC => by rw [← hSum l.mktIdx hHi]; exact hLoss (hC.elim Or.inl fun hc => Or.inr (hCl hc))⟩
      ⟨legsT, legsL, by simpa using hLenT, by simpa using hLenL, liftVal _ hClTLift hSumTEq legsT hValT, liftVal _ hClLLift hSumLEq legsL hValL,
       by rw [← hCapTEq]; exact hCapT, by rw [← hCapLEq]; exact hCapL⟩
  }⟩

/-- Helper: `dex` byte `i < 96` is never inside `DexTradeMutableFootprint`. -/
private theorem dex_lt96_not_mutable {dData : Ptr} (hd : DexPtrValid dData) {i : Nat} (hi : i < 96) :
    ¬ DexTradeMutableFootprint dData (dData + UInt64.ofNat i) := by
  have hDi := u64_add_ofNat_toNat_noWrap (a := dData) (k := i) (by have := hd.2; have : DexOff.size.toNat = 128 := rfl; omega)
  have hNot : ∀ o : UInt64, 96 ≤ o.toNat → o.toNat + 8 ≤ 128 → ¬ inSpan (dData + o) 8 (dData + UInt64.ofNat i) := fun o ho1 ho2 h => by
    unfold inSpan at h; rw [hDi, u64_add_toNat_noWrap (by have := hd.2; have : DexOff.size.toNat = 128 := rfl; omega)] at h; omega
  rintro (h | h | h | h)
  · exact hNot DexOff.totalInsurance (by decide) (by decide) h
  · exact hNot DexOff.totalCapital (by decide) (by decide) h
  · exact hNot DexOff.totalResidual (by decide) (by decide) h
  · exact hNot DexOff.totalRewards (by decide) (by decide) h

/-- Helper: `pfl` bytes in `magic [0,4)`, `dex [24,56)`, `owner [56,88)`, or `matcherCtx [112,144)`
    are never inside `PflMutableFootprint`. -/
private theorem pfl_frozen_not_mutable {fData : Ptr} (hf : PflPtrValid fData) {i : Nat}
    (hi : i < 4 ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144)) :
    ¬ PflMutableFootprint fData (fData + UInt64.ofNat i) := by
  have hFi := u64_add_ofNat_toNat_noWrap (a := fData) (k := i) (by have := hf.2; have : PflOff.size.toNat = 976 := rfl; omega)
  have hNot : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 976 → (i < o.toNat ∨ o.toNat + w.toNat ≤ i) →
      ¬ inSpan (fData + o) w (fData + UInt64.ofNat i) := fun o w ho hd h => by
    unfold inSpan at h; rw [hFi, u64_add_toNat_noWrap (by have := hf.2; have : PflOff.size.toNat = 976 := rfl; omega)] at h; omega
  rintro (h | h | h | h | h | h)
  · exact hNot PflOff.legCount 1 (by decide) (by have : PflOff.legCount.toNat = 4 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega) h
  · exact hNot PflOff.totalLockedMm 8 (by decide) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h
  · exact hNot PflOff.capital 8 (by decide) (by have : PflOff.capital.toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h
  · exact hNot PflOff.totalMm 8 (by decide) (by have : PflOff.totalMm.toNat = 96 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h
  · exact hNot PflOff.totalIm 8 (by decide) (by have : PflOff.totalIm.toNat = 104 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega) h
  · exact hNot PflOff.headerSize (8 * PflOff.legStride) (by decide) (by have : PflOff.headerSize.toNat = 144 := rfl; omega) h

/-- Helper: `mkt` bytes in `MktBirthFrozenOff`, `status` (`4`), `markPrice [80, 88)`,
    or `kLong/kShort [256, 272)` are never inside `MktTradeMutableFootprint`. -/
private theorem mkt_frozen_not_mutable {mData : Ptr} (hm : MktPtrValid mData) {i : Nat}
    (hi : MktBirthFrozenOff i ∨ i = 4 ∨ (80 ≤ i ∧ i < 88) ∨ (256 ≤ i ∧ i < 272)) :
    ¬ MktTradeMutableFootprint mData (mData + UInt64.ofNat i) := by
  have hiLt : i < 400 := by unfold MktBirthFrozenOff at hi; omega
  have hMi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by have := hm.2; have : MktOff.size.toNat = 400 := rfl; omega)
  have hNot : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 400 → (i < o.toNat ∨ o.toNat + w.toNat ≤ i) →
      ¬ inSpan (mData + o) w (mData + UInt64.ofNat i) := fun o w ho hd h => by
    unfold inSpan at h; rw [hMi, u64_add_toNat_noWrap (by have := hm.2; have : MktOff.size.toNat = 400 := rfl; omega)] at h; omega
  unfold MktBirthFrozenOff at hi
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
    exact hNot _ _ (by decide) (by simp only [MktOff.insurance, MktOff.insFronted, MktOff.realizedPool, MktOff.totalPosPnl, MktOff.oiLong, MktOff.oiShort, MktOff.rawBasisLong, MktOff.rawBasisShort, MktOff.adlLong, MktOff.adlShort, MktOff.activeLegs, MktOff.rewardAccrued, MktOff.deficitMode, MktOff.lastRampSlot, MktOff.premiumEwma, UInt64.reduceToNat]; omega) h

/-- Chain-level post-state facts for Op 23 (`TradeWithMatcher`) under ANY `CpiPolicyAgave`. -/
private structure Op23ChainPost (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (sPost : SvmState)
    (kCnt : Nat) (k0 k1 k2 k3 k5 : Pubkey) (mkts : Fin kCnt → Pubkey)
    (legsT legsL : List MatcherTradeLeg) : Prop where
  hkPos         : 1 ≤ kCnt
  hLegsTNe      : legsT ≠ []
  hLegsTLen     : legsT.length ≤ MAX_LEGS.toNat
  hLegsLNe      : legsL ≠ []
  hLegsLLen     : legsL.length ≤ MAX_LEGS.toNat
  hSig2         : k2 ∈ signers
  hLive0        : ∃ a, c.accts k0 = some a ∧ isLiveDexAcct df.percProgId a
  hLive1        : ∃ a, c.accts k1 = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = k0 ∧ acctPflOwner a = k2
  hLive3        : ∃ a, c.accts k3 = some a ∧ isLivePflAcct df.percProgId a ∧ acctPflDex a = k0 ∧ acctPflMatcherCtx a ≠ Pubkey.zero
  hOwn5Pre      : (c.acctOrEmpty k5).owner ≠ df.percProgId ∧ (c.acctOrEmpty k5).owner ≠ splTokenProgId
  hPost5NotPerc : ∀ a', (commitTx c metas signers sPost).accts k5 = some a' →
    ¬ isLiveDexAcct df.percProgId a' ∧ ¬ isLiveMktAcct df.percProgId a' ∧
    ¬ isLivePflAcct df.percProgId a' ∧ ¬ isClosedAcct df.percProgId a'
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
  hLegsTValid   : k0 = df.dexKey → ∀ a1, c.accts k1 = some a1 → ∀ l ∈ legsT, l.valid df c a1
  hLegsLValid   : k0 = df.dexKey → ∀ a1, c.accts k3 = some a1 → ∀ l ∈ legsL, l.valid df c a1
  hCapT         : ∀ a1 a2, c.accts k1 = some a1 → (commitTx c metas signers sPost).accts k1 = some a2 →
    acctPflTotalCap a1 ≤ acctPflTotalCap a2 +
      listSum (legsT.map (·.settleLoss)) + listSum (legsT.map (·.fee)) + listSum (legsT.map (·.spreadPaid))
  hCapL         : ∀ a1 a2, c.accts k3 = some a1 → (commitTx c metas signers sPost).accts k3 = some a2 →
    acctPflTotalCap a1 ≤ acctPflTotalCap a2 +
      listSum (legsL.map (·.settleLoss)) + listSum (legsL.map (·.fee)) + listSum (legsL.map (·.spreadPaid))
  hPostMkt      : ∀ (j : Fin kCnt) m1, c.accts (mkts j) = some m1 →
    ∃ m2, (commitTx c metas signers sPost).accts (mkts j) = some m2 ∧
      isLiveMktAcct df.percProgId m2 ∧
      (∀ i : Nat, (MktBirthFrozenOff i ∨ i = 4 ∨ (80 ≤ i ∧ i < 88) ∨ (256 ≤ i ∧ i < 272)) →
        byteArrayRead m2.data i = byteArrayRead m1.data i) ∧
      ((ChainMktMaxFrontValid df.percProgId m1 → ChainMktMaxFrontValid df.percProgId m2) ∧
       (ChainMktPotMutex df.percProgId m1 → ChainMktPotMutex df.percProgId m2) ∧
       MktInsStepLaw df.percProgId signers m1 m2) ∧
      (ChainMktNoBankruptcyNoAdl df.percProgId m1 → ChainMktAdlProRataInv df.percProgId m1 →
        ChainMktNoBankruptcyNoAdl df.percProgId m2 ∧ ChainMktAdlProRataInv df.percProgId m2) ∧
      (∃ g l hc : Nat,
        hc + (acctMktTotalPosPnl m2).toNat + (acctMktRealizedPool m1).toNat + (acctMktInsFronted m2).toNat + l =
          (acctMktTotalPosPnl m1).toNat + (acctMktRealizedPool m2).toNat + (acctMktInsFronted m1).toNat + g)
  hMktDef0      : ∀ (j : Fin kCnt) m1 m2, c.accts (mkts j) = some m1 →
    (commitTx c metas signers sPost).accts (mkts j) = some m2 →
    acctMktDeficitMode m1 = 0 → acctMktDeficitMode m2 = 0
  hMktAdlMono   : ∀ (j : Fin kCnt) m1 m2, c.accts (mkts j) = some m1 →
    (commitTx c metas signers sPost).accts (mkts j) = some m2 →
    AdlScaleBound m1 →
    (acctMktAdlLong m1).toNat ≤ (acctMktAdlLong m2).toNat ∧
    (acctMktAdlShort m1).toNat ≤ (acctMktAdlShort m2).toNat

/-- Pure SVM-to-chain portfolio bridge: equates `svmPflTotalCap`, `SvmPflLegsClean`, and
    `svmPflMktLossSum` to `acctPflTotalCap`, `PflLegsClean`, and `acctPflMktLossSum`. -/
private theorem op23_pfl_bridge (s : SvmState) (fD : Ptr) (a1 : ChainAcct)
    (hf : PflPtrValid fD)
    (hRd8 : ∀ o : Nat, o < 976 → s.readU8 (fD + UInt64.ofNat o) = byteArrayRead a1.data o)
    (hRd64 : ∀ o : Nat, o + 8 ≤ 976 → s.readU64 (fD + UInt64.ofNat o) = byteArrayReadU64 a1.data o) :
    svmPflTotalCap fD s = acctPflTotalCap a1 ∧
    (PflLegsClean a1 → SvmPflLegsClean fD s) ∧
    (∀ (mD : Ptr) (m1 : ChainAcct),
      s.readU64 (mD + MktOff.marketId) = acctMktMarketId m1 →
      s.readU64 (mD + MktOff.kLong) = acctMktKLong m1 →
      s.readU64 (mD + MktOff.kShort) = acctMktKShort m1 →
      svmPflMktLossSum mD fD s = acctPflMktLossSum m1 a1) := by
  have hLegPtr : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat ≤ 104),
      Program.legPtrAt fD i + o = fD + UInt64.ofNat (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLP := legPtrAt_toNat hf hi
    have hPflSz : PflOff.size.toNat = 976 := rfl
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    apply UInt64.toNat_inj.mp
    rw [u64_add_toNat_noWrap (by rw [hLP]; have := hf.2; omega), hLP,
        u64_add_ofNat_toNat_noWrap (by have := hf.2; omega), hLegOff]; omega
  have hLegRd8 : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat < 104),
      s.readU8 (Program.legPtrAt fD i + o) = byteArrayRead a1.data (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    rw [hLegPtr i hi o (by omega)]; exact hRd8 _ (by rw [hLegOff]; omega)
  have hLegRd64 : ∀ (i : UInt64) (_ : i.toNat < 8) (o : UInt64) (_ : o.toNat + 8 ≤ 104),
      s.readU64 (Program.legPtrAt fD i + o) = byteArrayReadU64 a1.data (legOffNat i.toNat + o.toNat) := fun i hi o ho => by
    have hLegOff : legOffNat i.toNat = 144 + i.toNat * 104 := rfl
    rw [hLegPtr i hi o (by omega)]; exact hRd64 _ (by rw [hLegOff]; omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold svmPflTotalCap acctPflTotalCap acctPflCapital acctPflTotalLockedMm
    have hC : s.readU64 (fD + PflOff.capital) = byteArrayReadU64 a1.data PflOff.capital.toNat := hRd64 88 (by decide)
    have hL : s.readU64 (fD + PflOff.totalLockedMm) = byteArrayReadU64 a1.data PflOff.totalLockedMm.toNat := hRd64 16 (by decide)
    rw [hC, hL]
  · intro hClean i hi hAct hRaw
    rw [hLegRd8 i hi LegOff.active (by decide)] at hAct
    rw [hLegRd64 i hi LegOff.rawBasis (by decide)] at hRaw
    rw [hLegRd8 i hi LegOff.side (by decide)]
    exact hClean i.toNat hi hAct hRaw
  · intro mD m1 hMidM hKLM hKSM
    have hSlotEq : ∀ (i : UInt64) (_ : i.toNat < 8), svmLegLossAt mD fD i s = acctLegSettleLoss m1 a1 i.toNat := fun i hi => by
      unfold svmLegLossAt acctLegSettleLoss acctLegSide acctLegRawBasis acctLegEntryK acctLegActive acctLegMarketId
      dsimp only
      rw [hLegRd8 i hi LegOff.side (by decide), hLegRd64 i hi LegOff.rawBasis (by decide),
          hLegRd64 i hi LegOff.entryK (by decide), hLegRd8 i hi LegOff.active (by decide),
          hLegRd64 i hi LegOff.marketId (by decide), hMidM]
      by_cases hSide : byteArrayRead a1.data (legOffNat i.toNat + LegOff.side.toNat) = SIDE_LONG
      · simp only [hSide, beq_self_eq_true, ↓reduceIte]; rw [hKLM]
      · have hBeq : (byteArrayRead a1.data (legOffNat i.toNat + LegOff.side.toNat) == SIDE_LONG) = false := beq_false_of_ne hSide
        simp only [hSide, hBeq, Bool.false_eq_true, ↓reduceIte]; rw [hKSM]
    unfold svmPflMktLossSum acctPflMktLossSum
    rw [hSlotEq 0 (by decide), hSlotEq 1 (by decide), hSlotEq 2 (by decide), hSlotEq 3 (by decide),
        hSlotEq 4 (by decide), hSlotEq 5 (by decide), hSlotEq 6 (by decide), hSlotEq 7 (by decide)]; rfl

/-- Lift `op23_exec_spec` through `serializeTxWithCpi` + `commitTx` to `Op23ChainPost`. -/
private theorem op23_post_facts
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ∃ (kCnt : Nat) (k0 k1 k2 k3 k5 : Pubkey) (mkts : Fin kCnt → Pubkey) (legsT legsL : List MatcherTradeLeg),
      Op23ChainPost df c metas signers sPost kCnt k0 k1 k2 k3 k5 mkts legsT legsL := by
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
  let sPre := serializeTxWithCpi c metas signers ix df.percProgId hCpi
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'(by omega)).key
  let k1 := (metas[1]'(by omega)).key
  let k2 := (metas[2]'(by omega)).key
  let k3 := (metas[3]'(by omega)).key
  let k4 := (metas[4]'(by omega)).key
  let k5 := (metas[5]'(by omega)).key
  let mkts : Fin kCnt → Pubkey := fun j => (metas[6 + j.val]'(by omega)).key
  -- Slot infos & key/readback helpers via `CommitLift` + `HandlerFootprint`
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 2) (by omega) hEx.hNd2
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 5) (by omega) hEx.hNd5
  have hKeyAt : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      accKey sPre (accPtr ACC_MEM_LO specs idx) = (metas[idx]'hi).key := fun idx hi hnd => by
    unfold accKey; dsimp only [sPre, specs]; rw [serializeTxWithCpi_readPubkey]
    exact (serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd).2.2.2.1
  have hSlotRdByte : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a) (o : Nat) (_ : o < a.data.size),
      sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o) = byteArrayRead a.data o := fun idx hi hnd a ha o ho => by
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have h := serializeTx_slot_readU8 c metas signers ix df.percProgId hB hi hnd o (by rw [hOr]; exact ho)
    rw [hOr] at h; exact (serializeTxWithCpi_readU8 c metas signers ix df.percProgId hCpi _).trans h
  have hSlotRd16 : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a) (o : Nat) (_ : o + 2 ≤ a.data.size),
      sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o) = byteArrayReadU16 a.data o := fun idx hi hnd a ha o ho => by
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have h := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hi hnd o (by rw [hOr]; exact ho)
    rw [hOr] at h; exact (serializeTxWithCpi_readU16 c metas signers ix df.percProgId hCpi _).trans h
  have hSlotRd64 : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a) (o : Nat) (_ : o + 8 ≤ a.data.size),
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o) = byteArrayReadU64 a.data o := fun idx hi hnd a ha o ho => by
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hi hnd o (by rw [hOr]; exact ho)
    rw [hOr] at h; exact (serializeTxWithCpi_readU64 c metas signers ix df.percProgId hCpi _).trans h
  have hSlotRdPk : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (a : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a) (o : Nat) (_ : o + 32 ≤ a.data.size),
      readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o) = byteArrayReadPubkey a.data o := fun idx hi hnd a ha o ho => by
    have hOr : c.acctOrEmpty (metas[idx]'hi).key = a := by unfold Chain.acctOrEmpty; rw [ha]
    have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hi hnd o (by rw [hOr]; exact ho)
    rw [hOr] at h; exact (serializeTxWithCpi_readPubkey c metas signers ix df.percProgId hCpi _).trans h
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
    have hW : sPre.readU8 (accPtr ACC_MEM_LO specs (6 + j.val) + ABI.accIsWritableOffset) ≠ 0 := by
      rw [hV.2.2.1]; exact hEx.hMktWrt j.val j.isLt
    exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB (j := 6 + j.val) (by omega)
      (hEx.hMktNd j.val j.isLt) (by rw [serializeTxWithCpi_readU8] at hW; exact hW)
  -- Pre-state live kinds & sizes
  have hLive0' := liveKind_of_slot_check hB (j := 0) (by omega) hEx.hNd0 (by decide) hEx.hOwn0 hEx.hLen0 hEx.hMag0
  have hLive1' := liveKind_of_slot_check hB (j := 1) (by omega) hEx.hNd1 (by decide) hEx.hOwn1 hEx.hLen1 hEx.hMag1
  have hLive3' := liveKind_of_slot_check hB (j := 3) (by omega) hEx.hNd3 (by decide) hEx.hOwn3 hEx.hLen3 hEx.hMag3
  have hLiveM' : ∀ j : Fin kCnt, ∃ a, c.accts (mkts j) = some a ∧ a.owner = df.percProgId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET :=
    fun j => liveKind_of_slot_check hB (j := 6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt) (by decide)
      (hEx.hMktOwn j.val j.isLt) (hEx.hMktLen j.val j.isLt) (hEx.hMktMag j.val j.isLt)
  -- Slot 5 pre-owner ≠ `df.percProgId` and ≠ `splTokenProgId`
  have hOwn5Pre : (c.acctOrEmpty k5).owner ≠ df.percProgId ∧ (c.acctOrEmpty k5).owner ≠ splTokenProgId := by
    have hEq5 : (c.acctOrEmpty k5).owner = k4 := by
      have hO : accOwner sPre (accPtr ACC_MEM_LO specs 5) = (c.acctOrEmpty k5).owner := by
        unfold accOwner; dsimp only [sPre, specs]; rw [serializeTxWithCpi_readPubkey]; exact hI5.2.2.2.2.1
      rw [← hO, hEx.hOwn5, hKeyAt 4 (by omega) hEx.hNd4]
    rw [hEq5]
    exact ⟨by change (metas[4]'(by omega)).key ≠ _; rw [← hKeyAt 4 (by omega) hEx.hNd4]; exact hEx.hMpNeProg,
           by change (metas[4]'(by omega)).key ≠ _; rw [← hKeyAt 4 (by omega) hEx.hNd4]; exact hEx.hMpNeSpl⟩
  have hSlotBnd : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat ∧
      (accPtr ACC_MEM_LO specs idx).toNat + 88 + (c.acctOrEmpty (metas[idx]'hi).key).data.size + 10240 < 2 ^ 64 := fun idx hi hnd => by
    have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hi hnd
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨hI.1, by have := hI.2.1; exact this⟩
  -- Slot 5 post-state NEVER a live/closed Percolator account!
  have hPost5NotPerc : ∀ a', (commitTx c metas signers sPost).accts k5 = some a' →
      ¬ isLiveDexAcct df.percProgId a' ∧ ¬ isLiveMktAcct df.percProgId a' ∧
      ¬ isLivePflAcct df.percProgId a' ∧ ¬ isClosedAcct df.percProgId a' := fun a' ha' => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt5 (j := 5) (by omega) rfl hEx.hNd5] at ha'; cases ha'
    have hMagIf4 : 4 ≤ (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable).data.size →
        acctMagic (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable) = MAGIC_MRET := fun h4 => by
      have hRb : ∀ k : Nat, k < 4 → byteArrayRead (readChainAcctFromSlot sPost k5 (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).executable).data k =
          sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + UInt64.ofNat k) := fun k hk => by
        have hLt : k < (sPost.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset)).toNat := by
          simpa [readChainAcctFromSlot, readByteArray_size] using Nat.lt_of_lt_of_le hk h4
        exact byteArrayRead_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)) _ k hLt
      unfold acctMagic byteArrayReadU32; simp only [Nat.zero_add, hRb 0 (by decide), hRb 1 (by decide), hRb 2 (by decide), hRb 3 (by decide)]
      simpa [SvmState.readU32, u64_add_0] using hEx.hPostMcMag
    exact ⟨fun h => magic_mret_ne_dex ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
           fun h => magic_mret_ne_mkt ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
           fun h => magic_mret_ne_pfl ((hMagIf4 (by rw [h.2.1]; decide)).symm.trans h.2.2),
           fun h => magic_mret_ne_closed ((hMagIf4 h.2.1).symm.trans h.2.2)⟩
  -- Core slot spans & disjointness
  have hdV : DexPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd0 hEx.hLen0
  have hfTV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd1 hEx.hLen1
  have hfLV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) := validSlot_spanValid hv (by rw [hSL]; omega) hEx.hNd3 hEx.hLen3
  have hMktV : ∀ j : Fin kCnt, MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) :=
    fun j => validSlot_spanValid hv (by rw [hSL]; omega) (hEx.hMktNd j.val j.isLt) (hEx.hMktLen j.val j.isLt)
  have hSz0 : (c.acctOrEmpty k0).data.size = 128 := dataSize_eq_of_slot_readU64 hB (j := 0) (by omega) hEx.hNd0 hEx.hLen0
  have hSz1 : (c.acctOrEmpty k1).data.size = 976 := dataSize_eq_of_slot_readU64 hB (j := 1) (by omega) hEx.hNd1 hEx.hLen1
  have hSz3 : (c.acctOrEmpty k3).data.size = 976 := dataSize_eq_of_slot_readU64 hB (j := 3) (by omega) hEx.hNd3 hEx.hLen3
  have hSzM : ∀ j : Fin kCnt, (c.acctOrEmpty (mkts j)).data.size = 400 :=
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
      dsimp only [sPre, specs]; rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold inSlotFull inSpanNat; rw [hDL5] at hx; omega
  -- SDK `HandlerFootprint` dirty-key frame (`hUntouched` + `hNoneZero` in 2 lines!)
  have hMemDirty : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        (specs[i]'(by rw [hSL]; exact hi)).isDup = false →
        ((metas[i]'hi).key = k0 ∨ (metas[i]'hi).key = k1 ∨ (metas[i]'hi).key = k3 ∨ (metas[i]'hi).key = k5 ∨ (∃ j : Fin kCnt, (metas[i]'hi).key = mkts j)) →
        ¬ inSlotFull (accPtr ACC_MEM_LO specs i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x := by
    intro x hxLo hOut
    rw [← serializeTxWithCpi_mem (hCpi := hCpi)]
    exact hEx.hFootprint x hxLo
      (fun h => hOut 0 (by omega) hEx.hNd0 (Or.inl rfl) (hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) x (dexTradeMutable_subset hdV h)))
      (fun h => hOut 1 (by omega) hEx.hNd1 (Or.inr (Or.inl rfl)) (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) x (h.subset_pfl hfTV)))
      (fun h => hOut 3 (by omega) hEx.hNd3 (Or.inr (Or.inr (Or.inl rfl))) (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) x (h.subset_pfl hfLV)))
      (fun h => hOut 5 (by omega) hEx.hNd5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (h5CpiInSlot x h))
      (fun ⟨j, hj, hM⟩ => hOut (6 + j) (by omega) (hEx.hMktNd j hj) (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨j, hj⟩, rfl⟩))))
        (hSpanInSlot (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) x (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM)))
  have hUntouched : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
      ¬ (c.accts k = none ∧ metaIsWritable metas k = true) →
      (commitTx c metas signers sPost).accts k = c.accts k := fun k hk0 hk1 hk3 hk5 hkM hNotNw =>
    commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost
      (fun k => k = k0 ∨ k = k1 ∨ k = k3 ∨ k = k5 ∨ (∃ j : Fin kCnt, k = mkts j)) hB hMemDirty fun h => by
      rcases h with (h | h | h | h | ⟨j, h⟩) | hNw
      · exact hk0 h
      · exact hk1 h
      · exact hk3 h
      · exact hk5 h
      · exact hkM j h
      · exact hNotNw hNw
  have hNoneZero : ∀ k a', k ≠ k0 → k ≠ k1 → k ≠ k3 → k ≠ k5 → (∀ j : Fin kCnt, k ≠ mkts j) →
      c.accts k = none → (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := fun k a' hk0 hk1 hk3 hk5 hkM hNone hPost =>
    (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix df.percProgId sPost
      (fun k => k = k0 ∨ k = k1 ∨ k = k3 ∨ k = k5 ∨ (∃ j : Fin kCnt, k = mkts j)) hB hMemDirty
      (fun h => by rcases h with h | h | h | h | ⟨j, h⟩; exact hk0 h; exact hk1 h; exact hk3 h; exact hk5 h; exact hkM j h)
      hNone hPost).1
  -- Header bytes `[p + 40, p + 88)` of any slot `idx ∈ {0, 1, 3, 6+j}` are untouched in `sPost`!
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
      · exact hSlotDisjFull i idx hi2 hi hEq hni hnd x (by unfold inSlotFull inSpanNat; omega) (hSpanInSlot i hi2 hni sz hsz x hIn)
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
  -- Post-state committed account at any slot `idx ∈ {0, 1, 3, 6+j}` preserves `owner`, `data.size`, and reads `sPost`!
  have hCoreCommit : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (hw : metaIsWritable metas (metas[idx]'hi).key = true) (hne5 : idx ≠ 5)
      (a1 : ChainAcct) (_ : c.accts (metas[idx]'hi).key = some a1),
      let a2 := readChainAcctFromSlot sPost (metas[idx]'hi).key (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'hi).key).executable
      (commitTx c metas signers sPost).accts (metas[idx]'hi).key = some a2 ∧
      a2.owner = a1.owner ∧ a2.data.size = a1.data.size ∧
      (∀ o : Nat, o < a1.data.size → byteArrayRead a2.data o = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + UInt64.ofNat o)) ∧
      (∀ o : UInt64, o.toNat + 2 ≤ a1.data.size → byteArrayReadU16 a2.data o.toNat = sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + o)) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ a1.data.size → byteArrayReadU64 a2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx) + o)) := by
    intro idx hi hnd hw hne5 a1 ha1
    have ⟨hOwnM, hLenM⟩ := hCoreHdrEq idx hi hnd hne5
    obtain ⟨a2', hCom', hOwn', hSz', _, hByte', hU16', _, hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost (metas[idx]'hi).key a1 hB ha1 idx hi rfl hnd hw
        (fun x hx => (hOwnM x hx).trans (congrFun (serializeTxWithCpi_mem ..) x))
        (fun x hx => (hLenM x hx).trans (congrFun (serializeTxWithCpi_mem ..) x))
    have hCom := commitTx_writable_at_slot c metas signers sPost hw hi rfl hnd
    rw [hCom] at hCom'; cases hCom'
    exact ⟨hCom, hOwn', hSz', hByte',
      fun o ho => by simpa [UInt64.ofNat_toNat] using hU16' o.toNat ho,
      fun o ho => by simpa [UInt64.ofNat_toNat] using hU64' o.toNat ho⟩
  -- Shared helper: any non-mutable byte of slot `idx ∈ {0, 1, 3, 6+j}` is untouched in `sPost`!
  have hCoreByteEq : ∀ (idx : Nat) (hi : idx < metas.length) (hnd : (specs[idx]'(by rw [hSL]; exact hi)).isDup = false)
      (sz : UInt64) (_ : sz.toNat = (c.acctOrEmpty (metas[idx]'hi).key).data.size) (hne5 : idx ≠ 5)
      (x : UInt64) (_ : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) sz x),
      (idx = 0 → ¬ DexTradeMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) x) →
      (idx = 1 → ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) x) →
      (idx = 3 → ¬ PflMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) x) →
      (∀ j : Fin kCnt, idx = 6 + j.val → ¬ MktTradeMutableFootprint (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) x) →
      sPost.mem x = sPre.mem x := fun idx hi hnd sz hsz hne5 x hx hN0 hN1 hN3 hNM => by
    have hFull := hSpanInSlot idx hi hnd sz hsz x hx
    have hLoX : ACC_MEM_LO.toNat ≤ x.toNat := by have := (hSlotBnd idx hi hnd).1; unfold inSlotFull inSpanNat at hFull; omega
    exact hEx.hFootprint x hLoX
      (fun h => if h0 : idx = 0 then hN0 h0 h else hSlotDisjFull 0 idx (by omega) hi (Ne.symm h0) hEx.hNd0 hnd x hFull (hSpanInSlot 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) x (dexTradeMutable_subset hdV h)))
      (fun h => if h1 : idx = 1 then hN1 h1 h else hSlotDisjFull 1 idx (by omega) hi (Ne.symm h1) hEx.hNd1 hnd x hFull (hSpanInSlot 1 (by omega) hEx.hNd1 PflOff.size (by rw [hSz1]; rfl) x (h.subset_pfl hfTV)))
      (fun h => if h3 : idx = 3 then hN3 h3 h else hSlotDisjFull 3 idx (by omega) hi (Ne.symm h3) hEx.hNd3 hnd x hFull (hSpanInSlot 3 (by omega) hEx.hNd3 PflOff.size (by rw [hSz3]; rfl) x (h.subset_pfl hfLV)))
      (fun h => hSlotDisjFull 5 idx (by omega) hi hne5.symm hEx.hNd5 hnd x hFull (h5CpiInSlot x h))
      (fun ⟨j, hj, hM⟩ => if hJ : idx = 6 + j then hNM ⟨j, hj⟩ hJ hM else hSlotDisjFull (6 + j) idx (by omega) hi (Ne.symm hJ) (hEx.hMktNd j hj) hnd x hFull (hSpanInSlot (6 + j) (by omega) (hEx.hMktNd j hj) MktOff.size (by rw [hSzM ⟨j, hj⟩]; rfl) x (mktTradeMutable_subset (hMktV ⟨j, hj⟩) hM)))
  -- `hPost0` (slot 0 = dex)
  have hPost0 : ∀ d1, c.accts k0 = some d1 →
      ∃ d2, (commitTx c metas signers sPost).accts k0 = some d2 ∧
        isLiveDexAcct df.percProgId d2 ∧
        (∀ i : Nat, i < 96 → byteArrayRead d2.data i = byteArrayRead d1.data i) ∧
        ((acctDexTotalCapital d2).toNat + (acctDexTotalInsurance d2).toNat +
           (acctDexTotalResidual d2).toNat + (acctDexTotalRewards d2).toNat =
         (acctDexTotalCapital d1).toNat + (acctDexTotalInsurance d1).toNat +
           (acctDexTotalResidual d1).toNat + (acctDexTotalRewards d1).toNat) := fun d1 hd1 => by
    rcases hLive0' with ⟨d0, hd0, hOwnD, hSzD, hMagD⟩; rw [hd1] at hd0; cases hd0
    have hDexSz : DexOff.size.toNat = 128 := rfl
    let d2 := readChainAcctFromSlot sPost k0 (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).executable
    have ⟨hCom, hOwn2, hSz2, hByte2, _, hPst64⟩ := hCoreCommit 0 (by omega) hEx.hNd0 hWrt0 (by omega) d1 hd1
    have hLt96 : ∀ i : Nat, i < 96 → byteArrayRead d2.data i = byteArrayRead d1.data i := fun i hi => by
      rw [hByte2 i (by omega),
          hCoreByteEq 0 (by omega) hEx.hNd0 DexOff.size (by rw [hSz0]; rfl) (by omega) _
            (by unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hdV.2; omega)]; omega)
            (fun _ => dex_lt96_not_mutable hdV hi) (fun h => by omega) (fun h => by omega) (fun _ h => by omega),
          hSlotRdByte 0 (by omega) hEx.hNd0 d1 hd1 i (by omega)]
    refine ⟨d2, hCom, ⟨hOwn2.trans hOwnD, hSz2.trans hSzD, by rw [← hMagD]; exact Spec.byteArrayReadU32_eq_of_bytes fun b hb => by rw [Nat.zero_add]; exact hLt96 b (by omega)⟩, hLt96, ?_⟩
    unfold acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards
    rw [hPst64 DexOff.totalCapital (by rw [hSzD]; decide), hPst64 DexOff.totalInsurance (by rw [hSzD]; decide),
        hPst64 DexOff.totalResidual (by rw [hSzD]; decide), hPst64 DexOff.totalRewards (by rw [hSzD]; decide),
        show DexOff.totalCapital.toNat = 96 from rfl, show DexOff.totalInsurance.toNat = 104 from rfl,
        show DexOff.totalResidual.toNat = 112 from rfl, show DexOff.totalRewards.toNat = 120 from rfl,
        ← hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 96 (by omega), ← hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 104 (by omega),
        ← hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 112 (by omega), ← hSlotRd64 0 (by omega) hEx.hNd0 d1 hd1 120 (by omega)]
    exact hEx.hCons4
  -- Helper for both portfolios (`idx = 1` and `idx = 3`)
  have hPostPfl : ∀ (idx : Nat) (hIdx : idx = 1 ∨ idx = 3),
      ∀ a1, c.accts (metas[idx]'(by omega)).key = some a1 →
        ∃ a2, (commitTx c metas signers sPost).accts (metas[idx]'(by omega)).key = some a2 ∧
          isLivePflAcct df.percProgId a2 ∧
          acctPflDex a2 = acctPflDex a1 ∧ acctPflOwner a2 = acctPflOwner a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1 := fun idx hIdx a1 ha1 => by
    have hNdI : (specs[idx]'(by rw [hSL]; omega)).isDup = false := by rcases hIdx with rfl | rfl; exact hEx.hNd1; exact hEx.hNd3
    have hWrtI : metaIsWritable metas (metas[idx]'(by omega)).key = true := by rcases hIdx with rfl | rfl; exact hWrt1; exact hWrt3
    have hV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) := by rcases hIdx with rfl | rfl; exact hfTV; exact hfLV
    have hSzI : (c.acctOrEmpty (metas[idx]'(by omega)).key).data.size = 976 := by rcases hIdx with rfl | rfl; exact hSz1; exact hSz3
    have hLiveI : a1.owner = df.percProgId ∧ a1.data.size = 976 ∧ acctMagic a1 = MAGIC_PORTFOLIO := by
      rcases hIdx with rfl | rfl
      · rcases hLive1' with ⟨a0, h0, hO, hS, hM⟩; rw [ha1] at h0; cases h0; exact ⟨hO, hS, hM⟩
      · rcases hLive3' with ⟨a0, h0, hO, hS, hM⟩; rw [ha1] at h0; cases h0; exact ⟨hO, hS, hM⟩
    let a2 := readChainAcctFromSlot sPost (metas[idx]'(by omega)).key (accPtr ACC_MEM_LO specs idx) (c.acctOrEmpty (metas[idx]'(by omega)).key).executable
    have ⟨hCom, hOwn2, hSz2, hByte2, _, _⟩ := hCoreCommit idx (by omega) hNdI hWrtI (by omega) a1 ha1
    have hFroz : ∀ i : Nat, (i < 4 ∨ (24 ≤ i ∧ i < 88) ∨ (112 ≤ i ∧ i < 144)) →
        byteArrayRead a2.data i = byteArrayRead a1.data i := fun i hi => by
      have hSz : PflOff.size.toNat = 976 := rfl
      rw [hByte2 i (by omega),
          hCoreByteEq idx (by omega) hNdI PflOff.size (by rw [hSzI]; rfl) (by omega) _
            (by unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hV.2; omega)]; omega)
            (fun h => by omega) (fun h => by subst h; exact pfl_frozen_not_mutable hV hi)
            (fun h => by subst h; exact pfl_frozen_not_mutable hV hi) (fun _ h => by omega),
          hSlotRdByte idx (by omega) hNdI a1 ha1 i (by omega)]
    refine ⟨a2, hCom, ⟨hOwn2.trans hLiveI.1, hSz2.trans hLiveI.2.1,
        by rw [← hLiveI.2.2]; exact Spec.byteArrayReadU32_eq_of_bytes fun b hb => by rw [Nat.zero_add]; exact hFroz b (Or.inl (by omega))⟩,
      Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hFroz (24 + b) (Or.inr (Or.inl (by omega))),
      Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hFroz (56 + b) (Or.inr (Or.inl (by omega))),
      Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hFroz (112 + b) (Or.inr (Or.inr (by omega)))⟩
  -- `hPostMkt` (slots `6 + j`)
  have hPostMkt : ∀ (j : Fin kCnt) m1, c.accts (mkts j) = some m1 →
      ∃ m2, (commitTx c metas signers sPost).accts (mkts j) = some m2 ∧
        isLiveMktAcct df.percProgId m2 ∧
        (∀ i : Nat, (MktBirthFrozenOff i ∨ i = 4 ∨ (80 ≤ i ∧ i < 88) ∨ (256 ≤ i ∧ i < 272)) →
          byteArrayRead m2.data i = byteArrayRead m1.data i) ∧
        ((ChainMktMaxFrontValid df.percProgId m1 → ChainMktMaxFrontValid df.percProgId m2) ∧
         (ChainMktPotMutex df.percProgId m1 → ChainMktPotMutex df.percProgId m2) ∧
         MktInsStepLaw df.percProgId signers m1 m2) ∧
        (ChainMktNoBankruptcyNoAdl df.percProgId m1 → ChainMktAdlProRataInv df.percProgId m1 →
          ChainMktNoBankruptcyNoAdl df.percProgId m2 ∧ ChainMktAdlProRataInv df.percProgId m2) ∧
        (∃ g l hc : Nat,
          hc + (acctMktTotalPosPnl m2).toNat + (acctMktRealizedPool m1).toNat + (acctMktInsFronted m2).toNat + l =
            (acctMktTotalPosPnl m1).toNat + (acctMktRealizedPool m2).toNat + (acctMktInsFronted m1).toNat + g) := fun j m1 hm1 => by
    rcases hLiveM' j with ⟨m0, h0, hOwnM, hSzMj, hMagM⟩; rw [hm1] at h0; cases h0
    have hMktSz : MktOff.size.toNat = 400 := rfl
    have hNdJ := hEx.hMktNd j.val j.isLt
    let m2 := readChainAcctFromSlot sPost (mkts j) (accPtr ACC_MEM_LO specs (6 + j.val)) (c.acctOrEmpty (mkts j)).executable
    have ⟨hCom, hOwn2, hSz2, hByte2, hPst16, hPst64⟩ := hCoreCommit (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1
    have hMV := hMktV j
    have hFroz : ∀ i : Nat, (MktBirthFrozenOff i ∨ i = 4 ∨ (80 ≤ i ∧ i < 88) ∨ (256 ≤ i ∧ i < 272)) →
        byteArrayRead m2.data i = byteArrayRead m1.data i := fun i hi => by
      have hiLt : i < 400 := by unfold MktBirthFrozenOff at hi; omega
      rw [hByte2 i (by omega),
          hCoreByteEq (6 + j.val) (by omega) hNdJ MktOff.size (by rw [hSzM j]; rfl) (by omega) _
            (by unfold inSpan; rw [u64_add_ofNat_toNat_noWrap (by have := hMV.2; omega)]; omega)
            (fun h => by omega) (fun h => by omega) (fun h => by omega)
            (fun j' h => by have : j' = j := Fin.ext (by omega); subst this; exact mkt_frozen_not_mutable hMV hi),
          hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 i (by omega)]
    have hMag2 : acctMagic m2 = MAGIC_MARKET := by
      rw [← hMagM]; exact Spec.byteArrayReadU32_eq_of_bytes fun b hb => by rw [Nat.zero_add]; exact hFroz b (Or.inl (Or.inl (by omega)))
    have hLiveM2 : isLiveMktAcct df.percProgId m2 := ⟨hOwn2.trans hOwnM, hSz2.trans hSzMj, hMag2⟩
    have hPreRd16 : ∀ (o : UInt64), o.toNat + 2 ≤ 400 →
        sPre.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) = byteArrayReadU16 m1.data o.toNat := fun o ho => by
      have hEq := hSlotRd16 (6 + j.val) (by omega) hNdJ m1 hm1 o.toNat (by omega)
      rwa [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat] at hEq
    have hPreRd64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 →
        sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) = byteArrayReadU64 m1.data o.toNat := fun o ho => by
      have hEq := hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 o.toNat (by omega)
      rwa [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat] at hEq
    have hPstRd16 : ∀ (o : UInt64), o.toNat + 2 ≤ 400 →
        byteArrayReadU16 m2.data o.toNat = sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) := fun o ho =>
      hPst16 o (by omega)
    have hPstRd64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 →
        byteArrayReadU64 m2.data o.toNat = sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) := fun o ho =>
      hPst64 o (by omega)
    have hPreDef : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) = acctMktDeficitMode m1 :=
      hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 5 (by omega)
    have hPstDef : acctMktDeficitMode m2 = sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) :=
      hByte2 5 (by omega)
    have hPreSt : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.status) = acctMktStatus m1 :=
      hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 4 (by omega)
    have hStEq : acctMktStatus m2 = acctMktStatus m1 := hFroz 4 (Or.inr (Or.inl rfl))
    have ⟨⟨hNavEq, _, hMFInv, hPMInv, hInsCap, hNotRes⟩, hInv, hP4, _, _⟩ := hEx.hMktPost j.val j.isLt
    refine ⟨m2, hCom, hLiveM2, hFroz, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro hMF1 _
      have hSvmMF1 : SvmMktMaxFrontValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktMaxFrontValid
        rw [hPreRd16 MktOff.maxFrontBps (by decide), hPreRd64 MktOff.insFronted (by decide)]
        exact hMF1 ⟨hOwnM, hSzMj, hMagM⟩
      have hSvmMF2 := hMFInv hSvmMF1
      unfold acctMktMaxFrontBps acctMktInsFronted
      rw [hPstRd16 MktOff.maxFrontBps (by decide), hPstRd64 MktOff.insFronted (by decide)]
      exact hSvmMF2
    · intro hPM1 _
      have hSvmPM1 : SvmMktPotMutex (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktPotMutex
        rw [hPreRd64 MktOff.realizedPool (by decide), hPreRd64 MktOff.insFronted (by decide)]
        exact hPM1 ⟨hOwnM, hSzMj, hMagM⟩
      have hSvmPM2 := hPMInv hSvmPM1
      unfold acctMktRealizedPool acctMktInsFronted
      rw [hPstRd64 MktOff.realizedPool (by decide), hPstRd64 MktOff.insFronted (by decide)]
      exact hSvmPM2
    · apply mktInsStepLaw_of_settle
      · rw [hStEq, ← hPreSt]; exact hNotRes
      · unfold acctMktInsurance acctMktInsFronted
        rw [hPstRd64 MktOff.insurance (by decide), hPstRd64 MktOff.insFronted (by decide),
            ← hPreRd64 MktOff.insurance (by decide), ← hPreRd64 MktOff.insFronted (by decide)]
        exact hNavEq
      · unfold acctMktInsurance acctMktInsFronted acctMktMaxFrontBps
        rw [hPstRd64 MktOff.insurance (by decide), hPstRd64 MktOff.insFronted (by decide),
            ← hPreRd64 MktOff.insurance (by decide), ← hPreRd16 MktOff.maxFrontBps (by decide)]
        exact hInsCap
    · intro hnb hadl
      have hnb1 := hnb ⟨hOwnM, hSzMj, hMagM⟩
      have hadl1 := hadl ⟨hOwnM, hSzMj, hMagM⟩
      have hSvmNb : SvmMktNoBankruptcyNoAdl (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktNoBankruptcyNoAdl
        rw [hPreDef, hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.rawBasisLong (by decide),
            hPreRd64 MktOff.oiShort (by decide), hPreRd64 MktOff.rawBasisShort (by decide),
            hPreRd64 MktOff.adlLong (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hnb1
      have hSvmAdl : SvmMktAdlProRataInv (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmMktAdlProRataInv
        rw [hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.rawBasisLong (by decide), hPreRd64 MktOff.adlLong (by decide),
            hPreRd64 MktOff.oiShort (by decide), hPreRd64 MktOff.rawBasisShort (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hadl1
      obtain ⟨hNb2, hAdl2⟩ := hInv hSvmNb hSvmAdl
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · unfold acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
        rw [hPstDef, hPstRd64 MktOff.oiLong (by decide), hPstRd64 MktOff.rawBasisLong (by decide),
            hPstRd64 MktOff.oiShort (by decide), hPstRd64 MktOff.rawBasisShort (by decide),
            hPstRd64 MktOff.adlLong (by decide), hPstRd64 MktOff.adlShort (by decide)]
        exact hNb2
      · unfold acctMktOiLong acctMktRawBasisLong acctMktOiShort acctMktRawBasisShort acctMktAdlLong acctMktAdlShort
        rw [hPstRd64 MktOff.oiLong (by decide), hPstRd64 MktOff.rawBasisLong (by decide), hPstRd64 MktOff.adlLong (by decide),
            hPstRd64 MktOff.oiShort (by decide), hPstRd64 MktOff.rawBasisShort (by decide), hPstRd64 MktOff.adlShort (by decide)]
        exact hAdl2
    · rcases hP4 with ⟨g, l, hc, hId⟩
      refine ⟨g, l, hc, ?_⟩
      unfold acctMktTotalPosPnl acctMktRealizedPool acctMktInsFronted
      rw [hPstRd64 MktOff.totalPosPnl (by decide), hPstRd64 MktOff.realizedPool (by decide), hPstRd64 MktOff.insFronted (by decide),
          ← hPreRd64 MktOff.totalPosPnl (by decide), ← hPreRd64 MktOff.realizedPool (by decide), ← hPreRd64 MktOff.insFronted (by decide)]
      exact hId
  -- Lift `SvmMatcherLeg` lists (`hEx.hLegs`) to `Spec.MatcherTradeLeg` + chain capital bounds!
  obtain ⟨svmLegsT, svmLegsL, hLenT, hLenL, hValT, hValL, hCapSvmT, hCapSvmL⟩ := hEx.hLegs
  let liftLeg : SvmMatcherLeg → MatcherTradeLeg := fun l =>
    { mktKey := if h : l.mktIdx < kCnt then mkts ⟨l.mktIdx, h⟩ else Pubkey.zero,
      mode := l.mode, bounds := l.bounds, settleLoss := l.settleLoss,
      fee := l.fee, spreadPaid := l.spreadPaid, spreadRecv := 0 }
  let legsT : List MatcherTradeLeg := svmLegsT.map liftLeg
  let legsL : List MatcherTradeLeg := svmLegsL.map liftLeg
  have hPflBridge : ∀ (idx : Nat) (hIdx : idx = 1 ∨ idx = 3),
      ∀ a1, c.accts (metas[idx]'(by omega)).key = some a1 →
        let fD := AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)
        svmPflTotalCap fD sPre = acctPflTotalCap a1 ∧
        (∀ a2, (commitTx c metas signers sPost).accts (metas[idx]'(by omega)).key = some a2 →
          svmPflTotalCap fD sPost = acctPflTotalCap a2) ∧
        (PflLegsClean a1 → SvmPflLegsClean fD sPre) ∧
        (∀ (j : Fin kCnt) m1, c.accts (mkts j) = some m1 →
          svmPflMktLossSum (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) fD sPre = acctPflMktLossSum m1 a1) := by
    intro idx hIdx a1 ha1
    have hNdI : (specs[idx]'(by rw [hSL]; omega)).isDup = false := by rcases hIdx with rfl | rfl; exact hEx.hNd1; exact hEx.hNd3
    have hWrtI : metaIsWritable metas (metas[idx]'(by omega)).key = true := by rcases hIdx with rfl | rfl; exact hWrt1; exact hWrt3
    have hV : PflPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) := by rcases hIdx with rfl | rfl; exact hfTV; exact hfLV
    have hSzI : a1.data.size = 976 := by
      rcases hIdx with rfl | rfl
      · rcases hLive1' with ⟨a0, h0, _, hS, _⟩; rw [ha1] at h0; cases h0; exact hS
      · rcases hLive3' with ⟨a0, h0, _, hS, _⟩; rw [ha1] at h0; cases h0; exact hS
    have ⟨hCap1, hCl1, hLoss1⟩ := op23_pfl_bridge sPre _ a1 hV
      (fun o ho => hSlotRdByte idx (by omega) hNdI a1 ha1 o (by rw [hSzI]; exact ho))
      (fun o ho => hSlotRd64 idx (by omega) hNdI a1 ha1 o (by rw [hSzI]; exact ho))
    refine ⟨hCap1, fun a2 ha2 => ?_, hCl1, fun j m1 hm1 => ?_⟩
    · have ⟨hCom, _, _, _, _, hPst64⟩ := hCoreCommit idx (by omega) hNdI hWrtI (by omega) a1 ha1
      rw [hCom] at ha2; cases ha2
      unfold svmPflTotalCap acctPflTotalCap acctPflCapital acctPflTotalLockedMm
      rw [hPst64 PflOff.capital (by rw [hSzI]; decide), hPst64 PflOff.totalLockedMm (by rw [hSzI]; decide)]
    · rcases hLiveM' j with ⟨m0, h0, _, hSzMj, _⟩; rw [hm1] at h0; cases h0
      have hMktSz : MktOff.size.toNat = 400 := rfl
      have hNdJ := hEx.hMktNd j.val j.isLt
      exact hLoss1 _ m1
        (hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 8 (by omega))
        (hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 256 (by omega))
        (hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 264 (by omega))
  have hLiftValid : ∀ (idx : Nat) (hIdx : idx = 1 ∨ idx = 3) (svmLegs : List SvmMatcherLeg),
      (∀ l ∈ svmLegs, l.valid (fun j => accPtr ACC_MEM_LO specs (6 + j)) (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) 0 kCnt sPre) →
      k0 = df.dexKey → ∀ a1, c.accts (metas[idx]'(by omega)).key = some a1 →
      ∀ l ∈ svmLegs.map liftLeg, l.valid df c a1 := by
    intro idx hIdx svmLegs hAll hk0 a1 ha1 l hl
    rcases List.mem_map.mp hl with ⟨sl, hSlMem, rfl⟩
    have ⟨_, hLt, hMd, hBv, hMp, hMm, hFee, hSpr, hLoss⟩ := hAll sl hSlMem
    let j : Fin kCnt := ⟨sl.mktIdx, hLt⟩
    rcases hLiveM' j with ⟨m1, hm1, hOm, hSzMj, hMagm⟩
    have hMktSz : MktOff.size.toNat = 400 := rfl
    have hNdJ := hEx.hMktNd j.val j.isLt
    have hDexM : acctMktDex m1 = df.dexKey :=
      (hSlotRdPk (6 + j.val) (by omega) hNdJ m1 hm1 16 (by omega)).symm.trans
        ((hEx.hMktDex j.val j.isLt).trans ((hKeyAt 0 (by omega) hEx.hNd0).trans hk0))
    have ⟨_, _, hCl, hSum⟩ := hPflBridge idx hIdx a1 ha1
    have hMpE : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.markPrice) = acctMktMarkPrice m1 :=
      hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 80 (by omega)
    have hMmE : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.maxMoveBps) = acctMktMaxMoveBps m1 :=
      hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 160 (by omega)
    have hTfE : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.tradeFeeBps) = acctMktTradeFeeBps m1 :=
      hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 152 (by omega)
    refine ⟨hMd, hBv, m1, ?_, ⟨hOm, hSzMj, hMagm⟩, hDexM, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩
    · dsimp only [liftLeg]; simp only [hLt, ↓reduceDIte]; exact hm1
    · dsimp only [liftLeg]; rw [← hMpE]; exact hMp
    · dsimp only [liftLeg]; rw [← hMmE]; exact hMm
    · dsimp only [liftLeg]; rw [← hMpE, ← hTfE]; exact hFee
    · dsimp only [liftLeg]; rw [← hMpE]; exact hSpr
    · intro hC; dsimp only [liftLeg]; rw [← hSum j m1 hm1]; exact hLoss (hC.elim Or.inl fun hc => Or.inr (hCl hc))
  have hMapSums : ∀ (svmLegs : List SvmMatcherLeg),
      (svmLegs.map liftLeg).map (·.settleLoss) = svmLegs.map (·.settleLoss) ∧
      (svmLegs.map liftLeg).map (·.fee) = svmLegs.map (·.fee) ∧
      (svmLegs.map liftLeg).map (·.spreadPaid) = svmLegs.map (·.spreadPaid) := fun svmLegs =>
    ⟨by rw [List.map_map]; rfl, by rw [List.map_map]; rfl, by rw [List.map_map]; rfl⟩
  -- Assemble `Op23ChainPost`!
  refine ⟨kCnt, k0, k1, k2, k3, k5, mkts, legsT, legsL, {
    hkPos := hEx.hkPos,
    hLegsTNe := by intro h; have := congrArg List.length h; simp [legsT, hLenT] at this; have := hEx.hkPos; omega,
    hLegsTLen := by simp [legsT, hLenT]; have := hEx.hkLe; have : MAX_LEGS.toNat = 8 := rfl; omega,
    hLegsLNe := by intro h; have := congrArg List.length h; simp [legsL, hLenL] at this; have := hEx.hkPos; omega,
    hLegsLLen := by simp [legsL, hLenL]; have := hEx.hkLe; have : MAX_LEGS.toNat = 8 := rfl; omega,
    hSig2 := hSig2,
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
      have hMktSz : MktOff.size.toNat = 400 := rfl
      have hD : acctMktDex a = k0 :=
        (hSlotRdPk (6 + j.val) (by omega) (hEx.hMktNd j.val j.isLt) a ha 16 (by omega)).symm.trans
          ((hEx.hMktDex j.val j.isLt).trans (hKeyAt 0 (by omega) hEx.hNd0))
      exact ⟨a, ha, ⟨hO, hS, hM⟩, hD⟩,
    hUntouched := hUntouched, hNoneZero := hNoneZero,
    hPost0 := hPost0,
    hPost1 := hPostPfl 1 (Or.inl rfl),
    hPost3 := hPostPfl 3 (Or.inr rfl),
    hLegsTValid := hLiftValid 1 (Or.inl rfl) svmLegsT hValT,
    hLegsLValid := hLiftValid 3 (Or.inr rfl) svmLegsL hValL,
    hCapT := fun a1 a2 ha1 ha2 => by
      have ⟨hPreC, hPstC, _, _⟩ := hPflBridge 1 (Or.inl rfl) a1 ha1
      have ⟨hS1, hS2, hS3⟩ := hMapSums svmLegsT
      rw [← hPreC, ← hPstC a2 ha2, hS1, hS2, hS3]; exact hCapSvmT,
    hCapL := fun a1 a2 ha1 ha2 => by
      have ⟨hPreC, hPstC, _, _⟩ := hPflBridge 3 (Or.inr rfl) a1 ha1
      have ⟨hS1, hS2, hS3⟩ := hMapSums svmLegsL
      rw [← hPreC, ← hPstC a2 ha2, hS1, hS2, hS3]; exact hCapSvmL,
    hPostMkt := hPostMkt,
    hMktDef0 := fun j m1 m2 hm1 hm2 hD1 => by
      rcases hLiveM' j with ⟨m0, h0, _, hSzMj, _⟩; rw [hm1] at h0; cases h0
      have hMktSz : MktOff.size.toNat = 400 := rfl
      have hNdJ := hEx.hMktNd j.val j.isLt
      have ⟨hCom, _, _, hByte2, _, _⟩ := hCoreCommit (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1
      rw [hCom] at hm2; cases hm2
      have hPreDef : sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) = acctMktDeficitMode m1 :=
        hSlotRdByte (6 + j.val) (by omega) hNdJ m1 hm1 5 (by omega)
      have hPstDef : acctMktDeficitMode (readChainAcctFromSlot sPost (mkts j) (accPtr ACC_MEM_LO specs (6 + j.val)) (c.acctOrEmpty (mkts j)).executable) =
          sPost.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + MktOff.deficitMode) :=
        hByte2 5 (by omega)
      rw [hPstDef]
      exact (hEx.hMktPost j.val j.isLt).2.2.2.1 (hPreDef.trans hD1),
    hMktAdlMono := fun j m1 m2 hm1 hm2 hBnd1 => by
      rcases hLiveM' j with ⟨m0, h0, _, hSzMj, _⟩; rw [hm1] at h0; cases h0
      have hMktSz : MktOff.size.toNat = 400 := rfl
      have hNdJ := hEx.hMktNd j.val j.isLt
      have ⟨hCom, _, _, _, _, hPst64⟩ := hCoreCommit (6 + j.val) (by omega) hNdJ (hWrtM j) (by omega) m1 hm1
      rw [hCom] at hm2; cases hm2
      have hPreRd64 : ∀ (o : UInt64), o.toNat + 8 ≤ 400 →
          sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val)) + o) = byteArrayReadU64 m1.data o.toNat := fun o ho => by
        have hEq := hSlotRd64 (6 + j.val) (by omega) hNdJ m1 hm1 o.toNat (by omega)
        rwa [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat] at hEq
      have hSvmBnd : SvmAdlScaleBound (AccountView.dataPtr (accPtr ACC_MEM_LO specs (6 + j.val))) sPre := by
        unfold SvmAdlScaleBound
        rw [hPreRd64 MktOff.oiLong (by decide), hPreRd64 MktOff.rawBasisLong (by decide),
            hPreRd64 MktOff.adlLong (by decide), hPreRd64 MktOff.oiShort (by decide),
            hPreRd64 MktOff.rawBasisShort (by decide), hPreRd64 MktOff.adlShort (by decide)]
        exact hBnd1
      have hMono := (hEx.hMktPost j.val j.isLt).2.2.2.2 hSvmBnd
      unfold acctMktAdlLong acctMktAdlShort
      rw [hPst64 MktOff.adlLong (by rw [hSzMj]; decide), hPst64 MktOff.adlShort (by rw [hSzMj]; decide),
          ← hPreRd64 MktOff.adlLong (by decide), ← hPreRd64 MktOff.adlShort (by decide)]
      exact hMono
  }⟩

private noncomputable def op23_bundle
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave df.percProgId hCpi)
    {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOk : Program.handleTradeWithMatcher ACC_MEM_LO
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
  have hFacts := op23_post_facts df c metas signers ix hCpi hPol hB hOk
  let kCnt := Classical.choose hFacts
  have hF1 := Classical.choose_spec hFacts
  let k0 := Classical.choose hF1; have hF2 := Classical.choose_spec hF1
  let k1 := Classical.choose hF2; have hF3 := Classical.choose_spec hF2
  let k2 := Classical.choose hF3; have hF4 := Classical.choose_spec hF3
  let k3 := Classical.choose hF4; have hF5 := Classical.choose_spec hF4
  let k5 := Classical.choose hF5; have hF6 := Classical.choose_spec hF5
  let mkts := Classical.choose hF6; have hF7 := Classical.choose_spec hF6
  let legsT := Classical.choose hF7; have hF8 := Classical.choose_spec hF7
  let legsL := Classical.choose hF8
  have hP : Op23ChainPost df c metas signers sPost kCnt k0 k1 k2 k3 k5 mkts legsT legsL := Classical.choose_spec hF8
  let c2 := commitTx c metas signers sPost
  -- Extract concrete `MktValueEvent` (with `shortfall = 0`, `frontWriteOff = 0`) for each `j : Fin kCnt`
  let mktEvAt : Fin kCnt → MktValueEvent := fun j =>
    let hM := hP.hLiveMkts j
    let m1 := Classical.choose hM
    let hPost := hP.hPostMkt j m1 (Classical.choose_spec hM).1
    let hP4 := (Classical.choose_spec hPost).2.2.2.2.2
    let g := Classical.choose hP4
    let hP4' := Classical.choose_spec hP4
    let l := Classical.choose hP4'
    let hc := Classical.choose (Classical.choose_spec hP4')
    { mktKey := mkts j, gain := g, loss := l, shortfall := 0, haircut := hc, dust := 0,
      adlTriggered := false, effRemoved := 0, frontWriteOff := 0 }
  let mktEvList : List MktValueEvent := (List.finRange kCnt).map mktEvAt
  -- Any pre-live account of kind `X` cannot alias `k5` or wrong-magic core slots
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
        have := hLive2.2.1; have : MktOff.size.toNat = 400 := rfl; omega
      exact hP.hUntouched mKey hNe0 hNe1 hNe3 hNe5 hNotM hNotNone
  refine ⟨
  { dexConservedPres := fun hCons => by
      rcases hCons with ⟨hVt, d1, v1, hd1, hLiveD1, hMint, hVp, h4, hv1, hInitV, hVm, hVo, hDel, hLe⟩
      have hVUnch : c2.accts df.vaultTokKey = c.accts df.vaultTokKey := by
        have ⟨h0, h1, h3, h5, hM⟩ := (hNotCoreOfPre df.vaultTokKey v1 hv1).2 hInitV.1
        exact hP.hUntouched df.vaultTokKey h0 h1 h3 h5 hM (fun ⟨hN, _⟩ => by rw [hv1] at hN; cases hN)
      by_cases hDexEq : df.dexKey = k0
      · rw [hDexEq] at hd1
        obtain ⟨d2, hd2, hLiveD2, hLt96, hC4Eq⟩ := hP.hPost0 d1 hd1
        have hMint2 : acctDexQuoteMint d2 = df.quoteMintKey := by
          rw [← hMint]; exact Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hLt96 (8 + b) (by omega)
        have hVp2 : acctDexVaultPda d2 = df.vaultPdaKey := by
          rw [← hVp]; exact Spec.byteArrayReadPubkey_eq_of_bytes fun b hb => hLt96 (40 + b) (by omega)
        have hVb2 : acctDexVaultBalance d2 = acctDexVaultBalance d1 :=
          Spec.byteArrayReadU64_eq_of_bytes fun b hb => hLt96 (88 + b) (by omega)
        exact ⟨hVt, d2, v1, by rw [hDexEq]; exact hd2, hLiveD2, hMint2, hVp2, by unfold acctDexFourBuckets at h4 ⊢; rw [hC4Eq, hVb2]; exact h4,
          hVUnch.trans hv1, hInitV, hVm, hVo, hDel, by rw [hVb2]; exact hLe⟩
      · have ⟨hNe1, hNe3⟩ := hNotPflOfPre df.dexKey d1 hd1 (by rw [hLiveD1.2.2]; exact magic_pfl_ne_dex.symm)
        have hNe5 := (hNotCoreOfPre df.dexKey d1 hd1).1 hLiveD1.1
        have hNeM := hNotMktOfPre df.dexKey d1 hd1 (by rw [hLiveD1.2.2]; exact magic_mkt_ne_dex.symm)
        have hDUnch : c2.accts df.dexKey = c.accts df.dexKey :=
          hP.hUntouched df.dexKey hDexEq hNe1 hNe3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [hd1] at hN; cases hN)
        exact ⟨hVt, d1, v1, hDUnch.trans hd1, hLiveD1, hMint, hVp, h4,
          hVUnch.trans hv1, hInitV, hVm, hVo, hDel, hLe⟩,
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
    mktBirthFrozen := fun mKey a1 a2 h1 h2 _ hLive2 i hi => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m2, hm2, _, hFroz, _⟩ := hP.hPostMkt j a1 h1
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
    mktMaxFrontPres := fun mKey a1 a2 h1 h2 hMF1 => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, ⟨hMFPres, _, _⟩, _⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact hMFPres hMF1
        · rw [hUnch, h1] at h2; cases h2; exact hMF1
      · intro h; exact False.elim (hLive2 h),
    mktPotMutexPres := fun mKey a1 a2 h1 h2 hPM1 => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, ⟨_, hPMPres, _⟩, _⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact hPMPres hPM1
        · rw [hUnch, h1] at h2; cases h2; exact hPM1
      · intro h; exact False.elim (hLive2 h),
    mktInsStep := fun mKey a1 a2 h1 h2 _ hLive1 hLive2 => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m2, hm2, _, _, ⟨_, _, hLaw⟩, _⟩ := hP.hPostMkt j a1 h1
        rw [h2] at hm2; cases hm2; exact hLaw hLive1 hLive2
      · rw [hUnch, h1] at h2; cases h2; exact mktInsStepLaw_of_unchanged rfl rfl hLive1 hLive2,
    settleRecords := [],
    settleRecordsValid := (fun _ h => nomatch h),
    settleCrossMktIso := (fun _ h => nomatch h),
    oracleMarkClamped := oracleMarkClamped_of_unchanged fun mKey m1 m2 h1 h2 _ hLive2 => by
      rcases hMktClass mKey m2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m2', hm2', _, hFroz, _⟩ := hP.hPostMkt j m1 h1
        rw [h2] at hm2'; cases hm2'
        exact ⟨Spec.byteArrayReadU64_eq_of_bytes fun b hb => hFroz (80 + b) (Or.inr (Or.inr (Or.inl (by omega)))),
               Spec.byteArrayReadU64_eq_of_bytes fun b hb => hFroz (256 + b) (Or.inr (Or.inr (Or.inr (by omega)))),
               Spec.byteArrayReadU64_eq_of_bytes fun b hb => hFroz (264 + b) (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · rw [hUnch, h1] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩,
    mktEvents := mktEvList,
    mktShortfallFromSettle := fun e he => by
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩; exact Nat.zero_le _,
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hnb hadl => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, _, hPres, _⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact (hPres hnb hadl).1
        · rw [hUnch, h1] at h2; cases h2; exact hnb
      · intro h; exact False.elim (hLive2 h),
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 hnb hadl => by
      by_cases hLive2 : isLiveMktAcct df.percProgId a2
      · rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
        · obtain ⟨m2, hm2, _, _, _, hPres, _⟩ := hP.hPostMkt j a1 h1
          rw [h2] at hm2; cases hm2; exact (hPres hnb hadl).2
        · rw [hUnch, h1] at h2; cases h2; exact hadl
      · intro h; exact False.elim (hLive2 h),
    mktValueConserved := fun mKey a1 a2 h1 h2 _ hLive2 _ hnb hadl _ => by
      rcases hMktClass mKey a2 h2 hLive2 with ⟨j, rfl⟩ | hUnch
      · have hM := hP.hLiveMkts j
        have hm1Eq : Classical.choose hM = a1 :=
          Option.some.inj ((Classical.choose_spec hM).1.symm.trans h1)
        refine ⟨mktEvAt j, Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), rfl, ?_⟩
        unfold MktValueEvent.valid; dsimp only [mktEvAt]
        have hPost := hP.hPostMkt j (Classical.choose hM) (Classical.choose_spec hM).1
        have hm2Eq : Classical.choose hPost = a2 :=
          Option.some.inj ((Classical.choose_spec hPost).1.symm.trans h2)
        have hPres := (Classical.choose_spec hPost).2.2.2.2.1 (hm1Eq.symm ▸ hnb) (hm1Eq.symm ▸ hadl)
        have hBnd2 : AdlScaleBound a2 := Spec.adlScaleBound_of_invs hLive2 (hm2Eq ▸ hPres.1) (hm2Eq ▸ hPres.2)
        have hP4 := (Classical.choose_spec hPost).2.2.2.2.2
        have hId := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP4))
        have hTpp1 := congrArg (fun a => (acctMktTotalPosPnl a).toNat) hm1Eq
        have hRp1 := congrArg (fun a => (acctMktRealizedPool a).toNat) hm1Eq
        have hFr1 := congrArg (fun a => (acctMktInsFronted a).toNat) hm1Eq
        have hTpp2 := congrArg (fun a => (acctMktTotalPosPnl a).toNat) hm2Eq
        have hRp2 := congrArg (fun a => (acctMktRealizedPool a).toNat) hm2Eq
        have hFr2 := congrArg (fun a => (acctMktInsFronted a).toNat) hm2Eq
        exact ⟨(fun h => nomatch h), by omega, fun _ => hBnd2, fun _ => hBnd2,
          fun _ hBnd1 => hP.hMktAdlMono j a1 a2 h1 h2 hBnd1⟩
      · rw [hUnch, h1] at h2; cases h2
        exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩,
    pflBoundedEvent := fun u pKey ⟨a1, ha1, hLive1, hDex1, hOwn1⟩ => by
      by_cases hEq1 : pKey = k1
      · subst hEq1
        rcases hP.hLive1 with ⟨a0, h0, _, hD0, hOw0⟩; rw [ha1] at h0; cases h0
        have hk0Eq : k0 = df.dexKey := hD0.symm.trans hDex1
        obtain ⟨a2, ha2, hL2, hD2, hO2, _⟩ := hP.hPost1 a1 ha1
        exact ⟨.matcherTrade legsT true, hP.hLegsTNe, hP.hLegsTLen,
          a1, a2, ha1, ha2, hLive1, hL2, hD2.trans hDex1, hO2.trans hOwn1,
          (fun _ => hOwn1 ▸ hOw0 ▸ hP.hSig2), (fun h => nomatch h),
          hP.hLegsTValid hk0Eq a1 ha1, hP.hCapT a1 a2 ha1 ha2⟩
      · by_cases hEq3 : pKey = k3
        · subst hEq3
          rcases hP.hLive3 with ⟨a0, h0, _, hD0, hMcNz⟩; rw [ha1] at h0; cases h0
          have hk0Eq : k0 = df.dexKey := hD0.symm.trans hDex1
          obtain ⟨a2, ha2, hL2, hD2, hO2, _⟩ := hP.hPost3 a1 ha1
          exact ⟨.matcherTrade legsL false, hP.hLegsLNe, hP.hLegsLLen,
            a1, a2, ha1, ha2, hLive1, hL2, hD2.trans hDex1, hO2.trans hOwn1,
            (fun h => nomatch h), (fun _ => hMcNz),
            hP.hLegsLValid hk0Eq a1 ha1, hP.hCapL a1 a2 ha1 ha2⟩
        · have hNe0 := hNotDexOfPre pKey a1 ha1 (by rw [hLive1.2.2]; exact magic_pfl_ne_dex)
          have hNe5 := (hNotCoreOfPre pKey a1 ha1).1 hLive1.1
          have hNeM := hNotMktOfPre pKey a1 ha1 (by rw [hLive1.2.2]; exact magic_mkt_ne_pfl.symm)
          have hUnch := hP.hUntouched pKey hNe0 hEq1 hEq3 hNe5 hNeM (fun ⟨hN, _⟩ => by rw [ha1] at hN; cases hN)
          exact ⟨.noop, a1, a1, ha1, by rw [hUnch]; exact ha1, hLive1, hLive1, hDex1, hOwn1, rfl, rfl, fun _ _ _ _ => rfl⟩ },
    ⟨(fun m a2 h1 h2 hL2 => by
      rcases hMktClass m a2 h2 hL2 with ⟨j, rfl⟩ | hUnch
      · obtain ⟨m0, hm0, _⟩ := hP.hLiveMkts j; rw [h1] at hm0; cases hm0
      · rw [hUnch, h1] at h2; cases h2),
     fun m a1 h1 hL1 => by
      by_cases hIn : ∃ j : Fin kCnt, m = mkts j
      · rcases hIn with ⟨j, rfl⟩
        obtain ⟨m2, hm2, hL2, _⟩ := hP.hPostMkt j a1 h1; exact ⟨m2, hm2, Or.inl hL2⟩
      · have hNe0 := hNotDexOfPre m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_dex)
        have ⟨hNe1, hNe3⟩ := hNotPflOfPre m a1 h1 (by rw [hL1.2.2]; exact magic_mkt_ne_pfl)
        have hNe5 := (hNotCoreOfPre m a1 h1).1 hL1.1
        exact ⟨a1, (hP.hUntouched m hNe0 hNe1 hNe3 hNe5 (fun j h => hIn ⟨j, h⟩) (fun ⟨hN, _⟩ => by rw [h1] at hN; cases hN)).trans h1, Or.inl hL1⟩,
     fun m a1 a2 h1 h2 _ hL2 hD1 hD2 => by
      rcases hMktClass m a2 h2 hL2 with ⟨j, rfl⟩ | hUnch
      · exact hD2 (hP.hMktDef0 j a1 a2 h1 h2 hD1)
      · rw [hUnch, h1] at h2; cases h2; exact hD2 hD1⟩⟩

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
    Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers :=
  (op23_bundle df c metas signers ix hCpi hPol hB hOk).val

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
        r.mktKey = m ∧ 0 < r.shortfall) :=
  let h := (op23_bundle df c metas signers ix hCpi hPol hB hOk).property
  ⟨h.1, h.2.1, fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => False.elim (h.2.2 m a1 a2 h1 h2 hL1 hL2 hD1 hD2)⟩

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
