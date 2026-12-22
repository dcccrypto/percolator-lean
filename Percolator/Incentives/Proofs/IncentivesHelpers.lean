import Percolator.Incentives.Audit.Incentives
import Percolator.Verify.TypedCertifiedIncentivesModule
import LeanSVM.Verify.HandlerFootprint
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Incentives.Proofs.IncentivesHelpers

Shared bridge lemmas lifting `Percolator.Verify.AbstractIncentivesSpecs` and
`Percolator.Verify.TypedCertifiedIncentivesModule` to `Percolator.Incentives.Audit`:
- Real-dispatch routing (`LocalTxSetup` & `AgaveTxBounds`)
- Pre-state typed struct / header / signer / writable readbacks
- Universal `WritesOnly` -> `commitTx` unconditional non-target frame & post-state `BytesMatch`
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. Dispatch & Execution Bridges -/

theorem incOk_iff_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    incOk c pid ms sg ix = true ↔
      ∃ post, Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold incOk Contract.succeeded
  cases h : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact ⟨fun _ => ⟨post, rfl⟩, fun _ => rfl⟩
  | err _ _ =>
    exact ⟨fun hc => (by cases hc), fun ⟨_, hk⟩ => (by cases hk)⟩

theorem runInc_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (h : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    runInc c pid ms sg ix = commitTx c ms sg post := by
  simp [runInc, executeChainTxn, h]

theorem incRejects_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (h : ∀ post, Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    incRejects c pid ms sg ix := by
  cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hd (h post)
  | err e t =>
    simp [incRejects, incOk, runInc, Contract.succeeded, executeChainTxn, hd]

theorem not_succeeded_of_not_ok {s : SvmStep Unit} (h : ∀ post, s ≠ .ok () post) :
    ¬ Contract.succeeded s := by
  cases s with
  | ok u post =>
    cases u
    exact absurd rfl (h post)
  | err _ _ =>
    simp [Contract.succeeded]

theorem opcodeInput_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (op : UInt8) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = op) :
    OpcodeInput op ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  refine ⟨_, _, _, _, hv.parseIxOnly_valid, ?_, ?_⟩
  · have hlt : ix.size < 2 ^ 64 := by
      have := hB.2.2
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    exact hIx
  · have hb := serializeTx_ix_readU8 (progId := pid) hB (s := serializeTx c ms sg ix pid)
      (fun _ _ => rfl) (off := 0) (by omega)
    simpa [u64_add_0] using hb.trans hTag

theorem opcodeInput_with_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (op : UInt8) (hIx : 0 < ix.size)
    (hTag : byteArrayRead ix 0 = op) :
    OpcodeInput op ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid cpiH hB
  refine ⟨_, _, _, _, hv.parseIxOnly_valid, ?_, ?_⟩
  · have hlt : ix.size < 2 ^ 64 := by
      have := hB.2.2
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    exact hIx
  · have hb := serializeTx_ix_readU8 (progId := pid) hB
      (s := { serializeTx c ms sg ix pid with cpiHandler := cpiH })
      (fun _ _ => rfl) (off := 0) (by omega)
    simpa [u64_add_0] using hb.trans hTag

/-! ### 2. Slot Geometry, Non-Dup & Pre-State Readbacks -/

theorem nonDup_of_local {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false :=
  txAccSpecs_prefix_nonDup c ms sg (by simpa using S.keys) hj hj

theorem parse_eq_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {n : UInt64} {a0 : AccountView} {ixs : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok (n, a0, ixs, progId)
      (serializeTx c ms sg ix pid)) :
    n = UInt64.ofNat ms.length ∧ a0 = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 ∧
    ixs = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩ ∧
    progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have h0 := hv.parseIxOnly_valid
  rw [txAccSpecs_length] at h0
  rw [h0] at hp
  cases hp
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem parse_eq_with_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpiH : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix)
    {n : UInt64} {a0 : AccountView} {ixs : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
      .ok (n, a0, ixs, progId) { serializeTx c ms sg ix pid with cpiHandler := cpiH }) :
    n = UInt64.ofNat ms.length ∧ a0 = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 ∧
    ixs = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩ ∧
    progId = afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid cpiH hB
  have h0 := hv.parseIxOnly_valid
  rw [txAccSpecs_length] at h0
  change parseIxOnly ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpiH) = _ at hp
  rw [h0] at hp
  cases hp
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem nextCursor_eq_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length) {next : AccountView}
    (hc : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (serializeTx c ms sg ix pid) = .ok next (serializeTx c ms sg ix pid)) :
    next = accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1) := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hj' : j < (txAccSpecs c ms sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have h0 := hv.nextCursor_at (k := j) hj'
  rw [h0] at hc
  cases hc
  rfl

theorem nextCursor_eq_with_cpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpiH : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length) {next : AccountView}
    (hc : AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      { serializeTx c ms sg ix pid with cpiHandler := cpiH } =
      .ok next { serializeTx c ms sg ix pid with cpiHandler := cpiH }) :
    next = accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1) := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid cpiH hB
  have hj' : j < (txAccSpecs c ms sg).length := by
    rw [txAccSpecs_length]
    exact hj
  have h0 := hv.nextCursor_at (k := j) hj'
  change AccountView.nextCursor _ (serializeTxWithCpi c ms sg ix pid cpiH) = _ at hc
  rw [h0] at hc
  cases hc
  rfl

theorem dataPtr_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (pid : Pubkey) (hB : AgaveTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 := by
  have hI := serializeTx_slot_info c ms sg ix pid hB hj hnd
  have hfit : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + ABI.accDataOffset.toNat < 2 ^ 64 := by
    have h1 := hI.2.1
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    omega
  exact MathAuto.toNat_add_eq hfit

theorem keyPtr_toNat_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (pid : Pubkey) (hB : AgaveTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false) :
    (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 8 := by
  have hI := serializeTx_slot_info c ms sg ix pid hB hj hnd
  have hfit : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + ABI.accKeyOffset.toNat < 2 ^ 64 := by
    have h1 := hI.2.1
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    omega
  exact MathAuto.toNat_add_eq hfit

theorem slot_spanValid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {sz : UInt64}
    (hSz : sz.toNat ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) sz := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have hdp := dataPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have := hI.1
  have := hI.2.1
  exact ⟨by omega, by omega⟩

theorem slot_disjoint_ne {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (hne : i ≠ j) :
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i).toNat + 88 +
        (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ∨
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
        (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i).toNat := by
  by_cases hle : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i).toNat ≤
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat
  · left
    exact Classical.byContradiction fun hgt =>
      inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hi hj hne
        (nonDup_of_local S hi) (nonDup_of_local S hj)
        (x := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)
  · right
    exact Classical.byContradiction fun hgt =>
      inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hi hj hne
        (nonDup_of_local S hi) (nonDup_of_local S hj)
        (x := accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)

theorem slot_data_disjoint {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (hne : i ≠ j)
    {sz1 sz2 : UInt64}
    (h1 : sz1.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    (h2 : sz2.toNat ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) sz1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) sz2 := by
  have hdpi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
  have hdpj := dataPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  unfold spansDisjoint
  rcases slot_disjoint_ne S hi hj hne with hlt | hgt
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem slot_key_aboveStack {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    AboveStack (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) 32 := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have hkp := keyPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have := hI.1
  have := hI.2.1
  exact ⟨by omega, by omega⟩

theorem slot_data_disjoint_key {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {i j : Nat} (hi : i < ms.length) (hj : j < ms.length) (hne : i ≠ j)
    {sz1 : UInt64} (h1 : sz1.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size) :
    spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) sz1
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) 32 := by
  have hdpi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
  have hkpj := keyPtr_toNat_eq pid S.bounds hj (nonDup_of_local S hj)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold spansDisjoint
  rcases slot_disjoint_ne S hi hj hne with hlt | hgt
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem slot_readU8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : Nat}
    (hoff : off < (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    (serializeTx c ms sg ix pid).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
      byteArrayRead (c.acctOrEmpty (ms[j]'hj).key).data off :=
  (serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)).2.2.2.2.2.2.2.2.2 off hoff

theorem slot_readU32_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : Nat}
    (hoff : off + 4 ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    (serializeTx c ms sg ix pid).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
      byteArrayReadU32 (c.acctOrEmpty (ms[j]'hj).key).data off :=
  serializeTx_slot_readU32 c ms sg ix pid S.bounds hj (nonDup_of_local S hj) off hoff

theorem slot_readU64_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : Nat}
    (hoff : off + 8 ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    (serializeTx c ms sg ix pid).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
      byteArrayReadU64 (c.acctOrEmpty (ms[j]'hj).key).data off :=
  serializeTx_slot_readU64 c ms sg ix pid S.bounds hj (nonDup_of_local S hj) off hoff

theorem slot_readPubkey_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) {off : Nat}
    (hoff : off + 32 ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    readPubkey (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
      byteArrayReadPubkey (c.acctOrEmpty (ms[j]'hj).key).data off :=
  serializeTx_slot_readPubkey c ms sg ix pid S.bounds hj (nonDup_of_local S hj) off hoff

theorem slot_dataLen_toNat {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    ((serializeTx c ms sg ix pid).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (ms[j]'hj).key).data.size := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have hSz := S.bounds.2.1 (ms[j]'hj) (List.getElem_mem hj)
  rw [hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem slot_signer_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    (serializeTx c ms sg ix pid).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsSignerOffset) ≠ 0 ↔
      (ms[j]'hj).key ∈ sg := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  change (serializeTx c ms sg ix pid).mem _ ≠ 0 ↔ _
  exact hI.2.2.2.2.2.2.2.1

theorem slot_writable_meta {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length)
    (hw : (serializeTx c ms sg ix pid).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsWritableOffset) ≠ 0) :
    metaIsWritable ms (ms[j]'hj).key = true := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  change (serializeTx c ms sg ix pid).mem _ ≠ 0 at hw
  exact hI.2.2.2.2.2.2.2.2.1.mp hw

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ b : Nat, b < 8 → s1.mem (p + UInt64.ofNat b) = s2.mem (p + UInt64.ofNat b)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64 SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by
    have t : s1.mem (p + 0) = s2.mem (p + 0) := h 0 (by decide)
    simpa [u64_add_0] using t
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  have h4 : s1.mem (p + 4) = s2.mem (p + 4) := h 4 (by decide)
  have h5 : s1.mem (p + 4 + 1) = s2.mem (p + 4 + 1) := by simpa [UInt64.add_assoc] using h 5 (by decide)
  have h6 : s1.mem (p + 4 + 2) = s2.mem (p + 4 + 2) := by simpa [UInt64.add_assoc] using h 6 (by decide)
  have h7 : s1.mem (p + 4 + 3) = s2.mem (p + 4 + 3) := by simpa [UInt64.add_assoc] using h 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### 3. Generic Struct Readback (Shared by Pre-State & Post-State) -/

structure BytesMatch (s : SvmState) (ptr : Ptr) (ba : ByteArray) : Prop where
  r8  : ∀ off, off < ba.size → byteArrayRead ba off = s.readU8 (ptr + UInt64.ofNat off)
  r32 : ∀ off, off + 4 ≤ ba.size → byteArrayReadU32 ba off = s.readU32 (ptr + UInt64.ofNat off)
  r64 : ∀ off, off + 8 ≤ ba.size → byteArrayReadU64 ba off = s.readU64 (ptr + UInt64.ofNat off)
  rPk : ∀ off, off + 32 ≤ ba.size → byteArrayReadPubkey ba off = readPubkey s (ptr + UInt64.ofNat off)

theorem bytesMatch_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    {j : Nat} (hj : j < ms.length) :
    BytesMatch (serializeTx c ms sg ix pid)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j))
      (c.acctOrEmpty (ms[j]'hj).key).data :=
  ⟨fun _ h => (slot_readU8_eq S hj h).symm, fun _ h => (slot_readU32_eq S hj h).symm,
   fun _ h => (slot_readU64_eq S hj h).symm, fun _ h => (slot_readPubkey_eq S hj h).symm⟩

theorem BytesMatch.cfg {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 208) : IncentiveConfig.readBytes ba = IncentiveConfig.read s ptr := by
  unfold IncentiveConfig.readBytes IncentiveConfig.read
  simp only [IncentiveConfig.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.r8 4 (by omega), m.r8 5 (by omega),
    m.rPk 8 (by omega), m.rPk 40 (by omega), m.rPk 72 (by omega), m.r64 104 (by omega),
    m.r64 112 (by omega), m.r64 120 (by omega), m.r64 128 (by omega), m.r64 136 (by omega),
    m.r64 144 (by omega), m.r64 152 (by omega), m.r64 160 (by omega), m.r64 168 (by omega),
    m.r64 176 (by omega), m.r64 184 (by omega), m.r64 192 (by omega), m.r64 200 (by omega)⟩
theorem BytesMatch.target {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 144) : IncentiveTarget.readBytes ba = IncentiveTarget.read s ptr := by
  unfold IncentiveTarget.readBytes IncentiveTarget.read
  simp only [IncentiveTarget.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.r8 4 (by omega),
    m.rPk 8 (by omega), m.rPk 40 (by omega), m.rPk 72 (by omega), m.r64 104 (by omega),
    m.r64 112 (by omega), m.r64 120 (by omega), m.r64 128 (by omega), m.r64 136 (by omega)⟩
theorem BytesMatch.pool {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 104) : EpochPool.readBytes ba = EpochPool.read s ptr := by
  unfold EpochPool.readBytes EpochPool.read
  simp only [EpochPool.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.rPk 8 (by omega),
    m.r64 40 (by omega), m.r64 48 (by omega), m.r64 56 (by omega), m.r64 64 (by omega),
    m.rPk 72 (by omega)⟩
theorem BytesMatch.chk {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 160) : ReceiptCheckpoint.readBytes ba = ReceiptCheckpoint.read s ptr := by
  unfold ReceiptCheckpoint.readBytes ReceiptCheckpoint.read
  simp only [ReceiptCheckpoint.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.r8 4 (by omega),
    m.rPk 8 (by omega), m.rPk 40 (by omega), m.rPk 72 (by omega), m.rPk 104 (by omega),
    m.r64 136 (by omega), m.r64 144 (by omega), m.r64 152 (by omega)⟩
theorem BytesMatch.applied {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 80) : AppliedProposal.readBytes ba = AppliedProposal.read s ptr := by
  unfold AppliedProposal.readBytes AppliedProposal.read
  simp only [AppliedProposal.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.r8 4 (by omega),
    m.rPk 8 (by omega), m.rPk 40 (by omega), m.r64 72 (by omega)⟩
theorem BytesMatch.prop {s : SvmState} {ptr : Ptr} {ba : ByteArray} (m : BytesMatch s ptr ba)
    (hSz : ba.size = 144) : GovProposal.readBytes ba = GovProposal.read s ptr := by
  unfold GovProposal.readBytes GovProposal.read
  simp only [GovProposal.mk.injEq]
  refine ⟨by simpa [u64_add_0] using m.r32 0 (by omega), m.r8 4 (by omega), m.r8 5 (by omega),
    m.r8 6 (by omega), m.rPk 8 (by omega), m.r64 40 (by omega), m.rPk 48 (by omega),
    m.rPk 80 (by omega), m.r64 112 (by omega), m.r64 120 (by omega), m.r64 128 (by omega),
    m.r64 136 (by omega)⟩

/-! ### 4. Universal `commitTx` Frame & Post-State `BytesMatch` -/

theorem commitTx_frame_full {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {DirtyKeys : Pubkey → Prop}
    (hB : AgaveTxBounds c ms sg ix) (hLive : IncLive c ms)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < ms.length),
        ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
        DirtyKeys (ms[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
            (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c ms sg ix pid).mem x)
    {k : Pubkey} (hNotDirty : ¬ DirtyKeys k) :
    (commitTx c ms sg sPost).accts k = c.accts k := by
  cases hC : c.accts k with
  | some a =>
    exact commitTx_unchanged_of_not_dirtyKey_some c ms sg ix pid sPost DirtyKeys hB hMem
      hNotDirty hC (fun hw => hLive k hw a hC)
  | none =>
    cases hW : metaIsWritable ms k with
    | false => rw [commitTx_readOnly_eq c ms sg sPost hW, hC]
    | true =>
      obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c ms sg sPost hW
      have hI := serializeTx_slot_info c ms sg ix pid hB hj hnd
      have hLamEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
          (serializeTx c ms sg ix pid).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) := by
        apply readU64_eq_of_mem_agree
        intro b hb
        have hI2 := hI.2.1
        have hI1 := hI.1
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have hbN : (UInt64.ofNat b).toNat = b := Nat.mod_eq_of_lt (by omega)
        have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72 := by
          rw [MathAuto.toNat_add_eq (by omega), h72]
        have hPb : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset +
            UInt64.ofNat b).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72 + b := by
          rw [MathAuto.toNat_add_eq (by omega), hP, hbN]
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
            (c.acctOrEmpty (ms[j]'hj).key).data.size
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset + UInt64.ofNat b) := by
          unfold inSlotFull inSpanNat
          omega
        apply hMem _ (by omega)
        intro i hi hndi hDi
        exact inSlotFull_disjoint_of_ne c ms sg ix pid hB hi hj
          (fun hEq => by
            subst hEq
            exact hNotDirty (hkj ▸ hDi)) hndi hnd hInJ
      have hLam0 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) = 0 := by
        rw [hLamEq, hI.2.2.2.2.2.1, hkj, Chain.acctOrEmpty, hC]
      exact commitTx_slot_reaped c ms sg sPost hW hj hkj hnd hLam0

theorem bytesMatch_post_of_hdr_kept {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    {j : Nat} (hj : j < ms.length) (hW : metaIsWritable ms (ms[j]'hj).key = true)
    (hPos : 0 < (c.acctOrEmpty (ms[j]'hj).key).data.size)
    (hLam : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
      (serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset))
    (hLen : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      (serializeTx c ms sg ix pid).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)) :
    ((commitTx c ms sg sPost).acctOrEmpty (ms[j]'hj).key).data.size =
        (c.acctOrEmpty (ms[j]'hj).key).data.size ∧
      BytesMatch sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j))
        ((commitTx c ms sg sPost).acctOrEmpty (ms[j]'hj).key).data := by
  have hnd := nonDup_of_local S hj
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj hnd
  have hSome : ∃ a0, c.accts (ms[j]'hj).key = some a0 := by
    cases hc : c.accts (ms[j]'hj).key with
    | none => simp [Chain.acctOrEmpty, hc] at hPos
    | some a0 => exact ⟨a0, rfl⟩
  obtain ⟨a0, ha0⟩ := hSome
  have hLamNe : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ≠ 0 := by
    rw [hLam, hI.2.2.2.2.2.1, Chain.acctOrEmpty, ha0]
    exact hLive (ms[j]'hj).key hW a0 ha0
  have hPost := commitTx_slot_live c ms sg sPost hW hj rfl hnd hLamNe
  have hSz : (readChainAcctFromSlot sPost (ms[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (c.acctOrEmpty (ms[j]'hj).key).executable).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size := by
    have hD := commitTx_slot_data_size c ms sg sPost hj rfl hnd hW hPost
    rw [hLen, slot_dataLen_toNat S hj] at hD
    exact hD
  have hdp := dataPtr_toNat_eq pid S.bounds hj hnd
  have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat +
      (readChainAcctFromSlot sPost (ms[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (c.acctOrEmpty (ms[j]'hj).key).executable).data.size < 2 ^ 64 := by
    have := hI.2.1
    omega
  unfold Chain.acctOrEmpty
  rw [hPost]
  exact ⟨hSz,
    ⟨fun off hoff => commitTx_slot_readU8 c ms sg sPost hj rfl hnd hW hPost off hoff,
     fun off hoff => commitTx_slot_readU32 c ms sg sPost hj rfl hnd hW hPost off hoff hNW,
     fun off hoff => commitTx_slot_readU64 c ms sg sPost hj rfl hnd hW hPost off hoff
       (by
         dsimp only at hoff
         omega),
     fun off hoff => commitTx_slot_readPubkey c ms sg sPost hj rfl hnd hW hPost off hoff hNW⟩⟩

theorem mem_eq_of_data_writesOnly {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {DirtyKeys : Pubkey → Prop}
    {written : List (Ptr × UInt64)} (S : LocalTxSetup c ms sg ix pid)
    (hWO : WritesOnly (serializeTx c ms sg ix pid) sPost written)
    (hIn : ∀ w ∈ written, ∃ (i : Nat) (hi : i < ms.length),
      DirtyKeys (ms[i]'hi).key ∧
      w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) ∧
      w.2.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < ms.length),
        ((txAccSpecs c ms sg)[i]'(txAccSpecs_length c ms sg ▸ hi)).isDup = false →
        DirtyKeys (ms[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)
            (c.acctOrEmpty (ms[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c ms sg ix pid).mem x) ∧
    (∀ (j : Nat), j < ms.length →
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
        (serializeTx c ms sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ∧
      sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
        (serializeTx c ms sg ix pid).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)) := by
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨fun x hxLo hOut => ?_, fun j hj => ?_⟩
  · refine hWO x (by omega) (fun w hw hwx => ?_)
    obtain ⟨i, hi, hDi, hPtr, hSz⟩ := hIn w hw
    have hdpi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
    rw [hPtr] at hwx
    obtain ⟨hx1, hx2⟩ := hwx
    rw [hdpi] at hx1 hx2
    exact hOut i hi (nonDup_of_local S hi) hDi (by
      unfold inSlotFull inSpanNat
      omega)
  · have hIj := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
    have hHdr : ∀ (off : UInt64) (offN : Nat), off.toNat = offN → 40 ≤ offN → offN + 8 ≤ 88 →
        sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off) =
          (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off) := by
      intro off offN hoff hge hle
      apply readU64_eq_of_mem_agree
      intro b hb
      have hIj2 := hIj.2.1
      have hIj1 := hIj.1
      have hbN : (UInt64.ofNat b).toNat = b := Nat.mod_eq_of_lt (by omega)
      have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + offN := by
        rw [MathAuto.toNat_add_eq (by omega), hoff]
      have hPb : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off + UInt64.ofNat b).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + offN + b := by
        rw [MathAuto.toNat_add_eq (by omega), hP, hbN]
      refine hWO _ (by omega) (fun w hw hwx => ?_)
      obtain ⟨i, hi, _, hPtr, hSz⟩ := hIn w hw
      have hdpi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
      rw [hPtr] at hwx
      obtain ⟨hx1, hx2⟩ := hwx
      rw [hdpi] at hx1 hx2
      by_cases hij : i = j
      · subst hij
        omega
      · exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hi hj hij
          (nonDup_of_local S hi) (nonDup_of_local S hj)
          (x := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off + UInt64.ofNat b)
          ⟨by omega, by omega⟩
          ⟨by
             rw [hPb]
             omega,
           by
             rw [hPb]
             omega⟩
    exact ⟨hHdr ABI.accLamportsOffset 72 rfl (by decide) (by decide),
      hHdr ABI.accDataLenOffset 80 rfl (by decide) (by decide)⟩

end Percolator.Incentives.Proofs
