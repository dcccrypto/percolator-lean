import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceDepositCommit
import Percolator.Verify.AbstractInsuranceSpecs
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceDeposit

Kernel-pure universal proofs for Half 2 Op 1 (`Deposit`) and unknown-opcode dispatch rejection
directly over REAL compiled `Percolator.InsuranceModule.dispatch`:
- `deposit_zero_dilution_and_books : DepositZeroDilutionAndBooks` (including **Issue `#252`**
  `insFronted = 0` gate & immediate cash-out bound)
- `deposit_rejects_fronted_or_bad_auth : DepositRejectsFrontedOrBadAuth`
- `dispatch_rejects_unknown_opcode : DispatchRejectsUnknownOpcode`
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### Shared `serializeTxWithCpi` Readback & Rollback Helpers -/

private theorem insCpiOk_false_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (hNo : ∀ s', InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) ≠ .ok () s') :
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts := by
  unfold insCpiOk runInsCpi executeChainTxnWithCpi Contract.succeeded
  cases h : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | ok u s' =>
    cases u
    exact absurd h (hNo s')
  | err e s' => simp [h]

private theorem sWithCpi_ixLt64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) : ix.size < 2 ^ 64 := by
  have := S.bounds.2.2
  omega

private theorem withCpi_readPubkey {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler} (p : Ptr) :
    readPubkey (serializeTxWithCpi c ms sg ix pid cpi) p =
      readPubkey (serializeTx c ms sg ix pid) p := rfl

private theorem slot_readU8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {off : UInt64}
    (hFit : off.toNat + 1 ≤ (c.acctOrEmpty (ms[k]'hk).key).data.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) + off) =
      byteArrayRead (c.acctOrEmpty (ms[k]'hk).key).data off.toNat :=
  (S.facts k hk).readU8 off hFit

private theorem slot_readU32_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {off : UInt64}
    (hFit : off.toNat + 4 ≤ (c.acctOrEmpty (ms[k]'hk).key).data.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) + off) =
      byteArrayReadU32 (c.acctOrEmpty (ms[k]'hk).key).data off.toNat :=
  (S.facts k hk).readU32 off hFit

private theorem slot_readU64_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (c.acctOrEmpty (ms[k]'hk).key).data.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) + off) =
      byteArrayReadU64 (c.acctOrEmpty (ms[k]'hk).key).data off.toNat :=
  (S.facts k hk).readU64 off hFit

private theorem slot_readPubkey_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) {off : UInt64}
    (hFit : off.toNat + 32 ≤ (c.acctOrEmpty (ms[k]'hk).key).data.size) :
    readPubkey (serializeTxWithCpi c ms sg ix pid cpi)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) + off) =
      byteArrayReadPubkey (c.acctOrEmpty (ms[k]'hk).key).data off.toNat := by
  rw [withCpi_readPubkey]
  exact (S.facts k hk).readPubkey off hFit

private theorem slot_key_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) :
    readPubkey (serializeTxWithCpi c ms sg ix pid cpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)) =
      (ms[k]'hk).key := by
  rw [withCpi_readPubkey]
  exact (S.facts k hk).key

private theorem slot_owner_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) :
    readPubkey (serializeTxWithCpi c ms sg ix pid cpi)
        (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)) =
      (c.acctOrEmpty (ms[k]'hk).key).owner := by
  rw [withCpi_readPubkey]
  exact (S.facts k hk).owner

private theorem slot_dataLen_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) :
    ((serializeTxWithCpi c ms sg ix pid cpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty (ms[k]'hk).key).data.size := by
  have h1 : (serializeTxWithCpi c ms sg ix pid cpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (ms[k]'hk).key).data.size := (S.facts k hk).dataLen
  have hLt : (c.acctOrEmpty (ms[k]'hk).key).data.size < 2 ^ 64 := by
    have := S.bounds.2.1 (ms[k]'hk) (List.getElem_mem hk)
    omega
  rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]

private theorem slot_signer_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {k : Nat} (hk : k < ms.length) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + ABI.accIsSignerOffset) ≠ 0 ↔
      (ms[k]'hk).key ∈ sg :=
  (S.facts k hk).signer

private theorem ix_readU8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {off : UInt64} (hFit : off.toNat < ix.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayRead ix off.toNat :=
  S.ixByte off hFit

private theorem ix_readU64_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {off : UInt64} (hFit : off.toNat + 8 ≤ ix.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayReadU64 ix off.toNat :=
  S.ixWord off hFit

private theorem progId_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) :
    readPubkey (serializeTxWithCpi c ms sg ix pid cpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) = pid :=
  S.progIdRead

/-! ### Pure Issue `#252` Immediate Cash-Out Arithmetic Bound -/

/-- When `insFronted = 0` (`nav = ins > 0`), any subsequent LP deposit (`amount`, `totSh > 0`)
    minting `minted = floor(amount * totSh / ins) > 0` with `newTotSh = totSh + minted` has
    immediate cash-out `cashOut = floor(minted * (ins + amount) / newTotSh)` satisfying:
    1. `cashOut ≤ amount` (zero arbitrage against existing LPs),
    2. `amount * newTotSh < (cashOut + 1) * newTotSh + ins` (zero `insFronted` dilution),
    3. `ins ≤ newTotSh → amount ≤ cashOut + 1` (at most 1 atom floor rounding dust). -/
private theorem issue252_immediate_cashout_bound {amount totSh ins minted newTotSh : Nat}
    (hIns : 0 < ins) (hMint : minted = floorMulDivNat amount totSh ins)
    (hNew : newTotSh = totSh + minted) (hPos : 0 < newTotSh) :
    let cashOut := floorMulDivNat minted (ins + amount) newTotSh
    cashOut ≤ amount ∧
    amount * newTotSh < (cashOut + 1) * newTotSh + ins ∧
    (ins ≤ newTotSh → amount ≤ cashOut + 1) := by
  have hInsNe : ins ≠ 0 := by omega
  have hNewNe : newTotSh ≠ 0 := by omega
  simp only [floorMulDivNat, hInsNe, hNewNe, ↓reduceIte] at hMint ⊢
  have hMulLe : minted * ins ≤ amount * totSh := by
    rw [hMint]
    exact Nat.div_mul_le_self (amount * totSh) ins
  have hUpperMul : minted * (ins + amount) ≤ amount * newTotSh := by
    rw [Nat.mul_add, hNew, Nat.mul_add, Nat.mul_comm minted amount]
    omega
  have hUpper : (minted * (ins + amount)) / newTotSh ≤ amount := by
    have h1 := Nat.div_le_div_right (c := newTotSh) hUpperMul
    rwa [Nat.mul_div_cancel amount hPos] at h1
  have hDivLt : amount * totSh < (minted + 1) * ins := by
    rw [hMint, Nat.add_mul, Nat.one_mul]
    have hMod := Nat.mod_lt (amount * totSh) hIns
    have hEq := Nat.div_add_mod (amount * totSh) ins
    rw [Nat.mul_comm] at hEq
    omega
  have hMidLt : amount * newTotSh < minted * (ins + amount) + ins := by
    rw [hNew, Nat.mul_add, Nat.mul_add, Nat.mul_comm amount minted]
    rw [Nat.add_mul, Nat.one_mul] at hDivLt
    omega
  have hCashLt : minted * (ins + amount) <
      ((minted * (ins + amount)) / newTotSh + 1) * newTotSh := by
    rw [Nat.add_mul, Nat.one_mul]
    have hMod := Nat.mod_lt (minted * (ins + amount)) hPos
    have hEq := Nat.div_add_mod (minted * (ins + amount)) newTotSh
    rw [Nat.mul_comm] at hEq
    omega
  have hLower : amount * newTotSh <
      ((minted * (ins + amount)) / newTotSh + 1) * newTotSh + ins := by omega
  refine ⟨hUpper, hLower, fun hLe => ?_⟩
  have hStep : amount * newTotSh < ((minted * (ins + amount)) / newTotSh + 2) * newTotSh := by
    have : ((minted * (ins + amount)) / newTotSh + 2) * newTotSh =
        ((minted * (ins + amount)) / newTotSh + 1) * newTotSh + newTotSh := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hLt2 : amount < (minted * (ins + amount)) / newTotSh + 2 :=
    Nat.lt_of_mul_lt_mul_right hStep
  omega

/-! ### Op 1 (`Deposit`) Universal Backward Proof -/

private theorem peekPoolKind_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 1 ≤ ms.length) :
    let s0 := serializeTxWithCpi c ms sg ix pid cpi
    let k := if InsPoolOff.poolKind.toNat < (c.acctOrEmpty (ms[0]'hLen).key).data.size
      then byteArrayRead (c.acctOrEmpty (ms[0]'hLen).key).data InsPoolOff.poolKind.toNat else 0
    peekPoolKind ACC_MEM_LO s0 = .ok k s0 := by
  intro s0 k
  have hv := S.bounds.valid_input_withCpi pid cpi
  have hN : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hGe1 : (UInt64.ofNat (txAccSpecs c ms sg).length ≥ 1) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hN]
    exact hLen
  have hDL := slot_dataLen_eq (cpi := cpi) S hLen
  unfold peekPoolKind
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  rw [bind_ok (by
    unfold AccountView.dataLen rawLoadU64
    rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
      .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)) s0)]
  have hCmp : (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) >
      InsPoolOff.poolKind) ↔
      InsPoolOff.poolKind.toNat < (c.acctOrEmpty (ms[0]'hLen).key).data.size := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hDL]
  by_cases hFit : InsPoolOff.poolKind.toNat < (c.acctOrEmpty (ms[0]'hLen).key).data.size
  · have hGt : (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) >
        InsPoolOff.poolKind) := hCmp.mpr hFit
    simp only [decide_eq_true hGe1, decide_eq_true hGt, Bool.and_self, ↓reduceIte, k, hFit]
    have hRd := slot_readU8_eq (cpi := cpi) S hLen (off := InsPoolOff.poolKind) (by omega)
    simpa [loadU8, rawLoadU8, SvmState.readU8] using congrArg (fun v => SvmStep.ok v s0) hRd
  · have hNGt : ¬ (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) >
        InsPoolOff.poolKind) := fun h => hFit (hCmp.mp h)
    simp only [decide_eq_true hGe1, decide_eq_false hNGt, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, k, hFit]
    rfl

private theorem dispatch_op1_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    let s0 := serializeTxWithCpi c ms sg ix pid cpi
    InsuranceModule.dispatch ACC_MEM_LO s0 = handleDeposit ACC_MEM_LO s0 := by
  intro s0
  have hv := S.bounds.valid_input_withCpi pid cpi
  have hGe1 : UInt64.ofNat ix.size ≥ 1 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (sWithCpi_ixLt64 S)]
    exact hIx
  have hB0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
    simpa only [UInt64.toNat_zero, hOp] using ix_readU8_eq (cpi := cpi) S (off := 0) hIx
  unfold InsuranceModule.dispatch
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe1, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [show (serializeTxWithCpi c ms sg ix pid cpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 from hB0]
  rfl

private theorem peel_optLoadU64 {β : Type} {p : Prop} [Decidable p] {ptr o : Ptr}
    {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (if p then loadU64 ptr o >>= f else f 0) s = .ok r t) :
    ∃ v : UInt64, (if p then v = s.readU64 (ptr + o) else v = 0) ∧ f v s = .ok r t := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Bind.bind, SolanaM.bind, loadU64, rawLoadU64] at h
    exact ⟨s.readU64 (ptr + o), by simp [hp], h⟩
  · simp only [hp, ↓reduceIte] at h
    exact ⟨0, by simp [hp], h⟩

private theorem list_ge10 {α : Type} : ∀ {l : List α}, 10 ≤ l.length →
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest, _ =>
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rest, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _], h => by simp at h

private theorem dep_post_min_step {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {pool receipt owner dex mkt srcTok mint vault tok core : TxAccMeta} {rest : List TxAccMeta}
    {minSh amount minted newTotSh nav : UInt64} {kind : UInt8} {s' : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    (hMsEq : ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest)
    (h10 : 10 ≤ ms.length)
    (hPoolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size)
    (hRecSz : (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat)
    (hMinEq : if UInt64.ofNat ix.size ≥ 17 then minSh = byteArrayReadU64 ix 9 else minSh = 0)
    (hPM : (do
      SolanaM.require (minted >= minSh) IErr.minSharesNotMet
      let rMagic ← loadU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.magic
      if rMagic == 0 then do
        SolanaM.require
          (← AccountView.isSigner (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
          Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) 0
          (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
          InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + InsRecOff.pool)
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))
        pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + InsRecOff.owner)
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))
      else do
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require
          (← pubkeyEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + InsRecOff.pool)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0))) IErr.poolMismatch
        SolanaM.require
          (← pubkeyEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) + InsRecOff.owner)
            (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2))) PErr.ownerMismatch
      let oldRecSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.shares
      let oldMin ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh minted
      let curSlot ← InsuranceModule.getClockSlot
      let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) InsPoolOff.totalShares newTotSh
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.shares newRecSh
      storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1))
        InsRecOff.lastDepositBucket curBucket.toUInt32
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.lastDepositSlot curSlot
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.startSlot curSlot
      let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)) InsRecOff.minShares newMin
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3)
      storeU64 accs7 8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
      storeU64 accs7 16 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2)
      storeU64 accs7 24 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)
      storeU64 accs7 32 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6)
      storeU64 accs7 40 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 7)
      storeU64 accs7 48 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 8)
      cpiDepositInsurance (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 9) accs7 amount (poolDepositOp kind)
      log64 EVT_INS_DEPOSIT amount minted newTotSh nav) (serializeTxWithCpi c ms sg ix pid cpi) = .ok () s') :
    (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
    ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0 → receipt.key ∈ sg) ∧
    ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pool = pool.key ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).owner = owner.key) ∧
    s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool.key).lamports ∧
    s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty pool.key).data.size ∧
    s'.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh ∧
    s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt.key).lamports ∧
    s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty receipt.key).data.size ∧
    s'.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
      (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
        then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) + minted := by
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hRdRMag := slot_readU32_eq (cpi := cpi) S (k := 1) (by omega) (off := InsRecOff.magic) (by
    have : InsRecOff.magic.toNat = 0 := rfl
    have : InsRecOff.size.toNat = 136 := rfl
    simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
    omega)
  have hRMagEq : s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1) +
      InsRecOff.magic) = (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic := by
    have hK1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
    rw [hK1] at hRdRMag
    exact hRdRMag
  have hRdRSh := slot_readU64_eq (cpi := cpi) S (k := 1) (by omega) (off := InsRecOff.shares) (by
    have : InsRecOff.shares.toNat = 8 := rfl
    have : InsRecOff.size.toNat = 136 := rfl
    simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
    omega)
  have hRShEq : s0.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares := by
    have hK1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
    rw [hK1] at hRdRSh
    exact hRdRSh
  have hPoolSz' : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    change InsPoolOff.size.toNat ≤ (c.acctOrEmpty (ms[0]'(by omega)).key).data.size
    simpa [hMsEq] using hPoolSz
  have hRecSz' : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
    change (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = InsRecOff.size.toNat
    simpa [hMsEq] using hRecSz
  have hW1 := FrameAuto.slot_data_span (w := InsRecOff.size) (S.nonDup ⟨1, by omega⟩) (by
    rw [hRecSz']
    exact Nat.le_add_right _ _)
  have hSpan1 : SpanValid (S.slots.dataPtr 1) InsRecOff.size :=
    FrameAuto.slot_spanValid hW1 (S.nonDup ⟨1, by omega⟩)
  obtain ⟨hMinOk, hPM⟩ := SvmPeel.bind_require_ok hPM
  have hMinCheck : 17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted := by
    intro h17Nat
    have h17 : UInt64.ofNat ix.size ≥ 17 := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (sWithCpi_ixLt64 S)]
      exact h17Nat
    rw [ite_eq_left h17] at hMinEq
    rw [← hMinEq]
    exact of_decide_eq_true hMinOk
  obtain ⟨rMagic, sRM, hLrm, hPM⟩ := (bind_ok_iff ..).mp hPM
  obtain ⟨hRmV, hSrm⟩ := (loadU32_ok_iff ..).mp hLrm
  rw [hSrm, hRmV, hRMagEq] at hPM
  have hBooksOf : ∀ (sRec : SvmState),
      sRec.stackSp = STACK_MEM_HI →
      (∀ x, ¬ inSpan (S.slots.dataPtr 1) InsRecOff.size x → sRec.mem x = s0.mem x) →
      sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
          then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) →
      (do
        let oldRecSh ← loadU64 (S.slots.dataPtr 1) InsRecOff.shares
        let oldMin ← loadU64 (S.slots.dataPtr 1) InsRecOff.minShares
        let newRecSh ← checkedAdd64 oldRecSh minted
        let curSlot ← InsuranceModule.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares newTotSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.shares newRecSh
        storeU32 (S.slots.dataPtr 1) InsRecOff.lastDepositBucket curBucket.toUInt32
        storeU64 (S.slots.dataPtr 1) InsRecOff.lastDepositSlot curSlot
        storeU64 (S.slots.dataPtr 1) InsRecOff.startSlot curSlot
        let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
        storeU64 (S.slots.dataPtr 1) InsRecOff.minShares newMin
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 3)
        storeU64 accs7 8 (S.slots.slotPtr 4)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 5)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount (poolDepositOp kind)
        log64 EVT_INS_DEPOSIT amount minted newTotSh nav) sRec = .ok () s' →
      s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool.key).lamports ∧
      s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty pool.key).data.size ∧
      s'.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh ∧
      s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt.key).lamports ∧
      s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty receipt.key).data.size ∧
      s'.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
          then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) + minted := by
    intro sRec hSpR hOutR hShR hTail
    have hBooks := dep_post_rec_books (cpi := cpi) S h10 hPoolSz' hRecSz'
      hSpR hOutR hShR hTail
    refine ⟨?_, ?_, hBooks.2.2.1, ?_, ?_, hBooks.2.2.2.2.2⟩
    · have h := hBooks.1
      change s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
        (c.acctOrEmpty (ms[0]'(by omega)).key).lamports at h
      simpa [hMsEq] using h
    · have h := hBooks.2.1
      change s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size at h
      simpa [hMsEq] using h
    · have h := hBooks.2.2.2.1
      change s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
        (c.acctOrEmpty (ms[1]'(by omega)).key).lamports at h
      simpa [hMsEq] using h
    · have h := hBooks.2.2.2.2.1
      change s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (ms[1]'(by omega)).key).data.size at h
      simpa [hMsEq] using h
  by_cases hRm0 : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
  · simp only [beq_iff_eq.mpr hRm0, ↓reduceIte] at hPM
    obtain ⟨bSig, sSig, hIsSig, hPM⟩ := (bind_ok_iff ..).mp hPM
    unfold AccountView.isSigner rawLoadU8 at hIsSig
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hIsSig
    obtain ⟨hbEq, hsEq⟩ := SvmStep.ok.inj hIsSig
    rw [← hsEq] at hPM
    obtain ⟨hSigOk, hInit⟩ := SvmPeel.bind_require_ok hPM
    have hSg : receipt.key ∈ sg := by
      have h1 := (slot_signer_iff (cpi := cpi) S (k := 1) (by omega)).mp
        (bne_iff_ne.mp (hbEq.trans hSigOk))
      simpa [hMsEq] using h1
    obtain ⟨sRec, hSpI, hOutI, hShI, hTail⟩ := dep_freshRec_init_frame hSpan1 hInit
    have hShI' : sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
          then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) := by
      simpa only [hRm0, ↓reduceIte] using hShI
    have hB := hBooksOf sRec hSpI hOutI hShI' hTail
    exact ⟨hMinCheck, fun _ => hSg, fun hNe => absurd hRm0 hNe, hB⟩
  · simp only [beq_eq_false_iff_ne.mpr hRm0, Bool.false_eq_true, ↓reduceIte] at hPM
    obtain ⟨hEqMag, hPM⟩ := SvmPeel.bind_require_ok hPM
    obtain ⟨_, sP1, hPkP, hPM⟩ := (bind_ok_iff ..).mp hPM
    obtain ⟨hPBool, hPM⟩ := SvmPeel.bind_require_ok hPM
    obtain ⟨hPEq, rfl⟩ := (pubkeyEq_ok_iff ..).mp (by rwa [hPBool] at hPkP)
    obtain ⟨_, sP2, hPkO, hPM⟩ := (bind_ok_iff ..).mp hPM
    obtain ⟨hOBool, hTail⟩ := SvmPeel.bind_require_ok hPM
    obtain ⟨hOEq, rfl⟩ := (pubkeyEq_ok_iff ..).mp (by rwa [hOBool] at hPkO)
    have hK0 := slot_key_eq (cpi := cpi) S (k := 0) (by omega)
    have hK2 := slot_key_eq (cpi := cpi) S (k := 2) (by omega)
    have hRP := slot_readPubkey_eq (cpi := cpi) S (k := 1) (by omega) (off := InsRecOff.pool) (by
      have : InsRecOff.pool.toNat = 16 := rfl
      have : InsRecOff.size.toNat = 136 := rfl
      simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    have hRO := slot_readPubkey_eq (cpi := cpi) S (k := 1) (by omega) (off := InsRecOff.owner) (by
      have : InsRecOff.owner.toNat = 48 := rfl
      have : InsRecOff.size.toNat = 136 := rfl
      simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
      omega)
    have hM0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
    have hM1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
    have hM2 : (ms[2]'(by omega)).key = owner.key := by simp [hMsEq]
    rw [hM0] at hK0
    rw [hM2] at hK2
    rw [hM1] at hRP hRO
    rw [hRP, hK0] at hPEq
    rw [hRO, hK2] at hOEq
    have hShI' : s0.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
          then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) := by
      simpa only [hRm0, ↓reduceIte] using hRShEq
    have hB := hBooksOf s0 rfl (fun _ _ => rfl) hShI' hTail
    exact ⟨hMinCheck, fun h => absurd h hRm0,
      fun _ => ⟨beq_iff_eq.mp hEqMag, of_decide_eq_true hPEq.symm, of_decide_eq_true hOEq.symm⟩,
      hB⟩

private theorem deposit_zero_dilution_core {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : insCpiOk c pid ms sg ix cpi = true) :
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest minted newTotSh s',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      let amount := byteArrayReadU64 ix 1
      let p0 := InsPoolView.readBytes (c.acctOrEmpty pool.key).data
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let nav := if p0.kind = 0 then m0.insurance else m0.buffer
      0 < amount ∧ owner.key ∈ sg ∧
      (c.acctOrEmpty pool.key).owner = pid ∧
      InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size ∧
      p0.magic = MAGIC_INS_POOL ∧ p0.core = core.key ∧ p0.dex = dex.key ∧
      p0.market = mkt.key ∧ p0.quoteMint = mint.key ∧
      (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId) ∧
      (c.acctOrEmpty mkt.key).owner = core.key ∧
      Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size ∧
      m0.magic = MAGIC_MARKET ∧ m0.marketId = p0.marketId ∧ m0.status = STATUS_ACTIVE ∧
      (p0.kind = 0 → m0.insFronted = 0) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat ∧
      (r0.magic = 0 → receipt.key ∈ sg) ∧
      (r0.magic ≠ 0 → r0.magic = MAGIC_INS_RECPT ∧ r0.pool = pool.key ∧ r0.owner = owner.key) ∧
      (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
      ((p0.totalShares = 0 ∧ DEAD_INS_SHARES < amount ∧
          minted = amount - DEAD_INS_SHARES ∧
          nav.toNat + amount.toNat < 2 ^ 64 ∧ newTotSh = nav + amount) ∨
        (0 < p0.totalShares ∧ 0 < nav ∧ 0 < minted ∧
          minted.toNat = floorMulDivNat amount.toNat p0.totalShares.toNat nav.toNat ∧
          p0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧ newTotSh = p0.totalShares + minted ∧
          minted.toNat * nav.toNat ≤ amount.toNat * p0.totalShares.toNat ∧
          (p0.kind = 0 →
            let cashOut := floorMulDivNat minted.toNat (m0.insurance.toNat + amount.toNat) newTotSh.toNat
            cashOut ≤ amount.toNat ∧
            amount.toNat * newTotSh.toNat < (cashOut + 1) * newTotSh.toNat + m0.insurance.toNat ∧
            (m0.insurance.toNat ≤ newTotSh.toNat → amount.toNat ≤ cashOut + 1)))) ∧
      InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () s' ∧
      metaIsWritable ms pool.key = true ∧ metaIsWritable ms receipt.key = true ∧
      s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool.key).lamports ∧
      s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty pool.key).data.size ∧
      s'.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh ∧
      s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt.key).lamports ∧
      s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty receipt.key).data.size ∧
      s'.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (if r0.magic = 0 then 0 else r0.shares) + minted := by
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hDisp : InsuranceModule.dispatch ACC_MEM_LO s0 = handleDeposit ACC_MEM_LO s0 :=
    dispatch_op1_eq S hIx hOp
  unfold insCpiOk Contract.succeeded at hOk
  cases hRun : InsuranceModule.dispatch ACC_MEM_LO s0 with
  | err _ _ =>
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
      InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hRun] at hOk
    cases hOk
  | ok u s' =>
    cases u
    have hDispRun : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
        .ok () s' := hRun
    rw [hDisp] at hRun
    have hv := S.bounds.valid_input_withCpi pid cpi
    have hLenSpec : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
    unfold handleDeposit at hRun
    obtain ⟨kind, sK, hPeek, hDepK⟩ := (bind_ok_iff ..).mp hRun
    have hPeekEq : sK = s0 := by
      unfold peekPoolKind at hPeek
      rw [bind_ok hv.parseIxOnly_valid] at hPeek
      dsimp only at hPeek
      rw [bind_ok (by
        unfold AccountView.dataLen rawLoadU64
        rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
          .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)) s0)] at hPeek
      split at hPeek
      · simp [loadU8, rawLoadU8] at hPeek
        exact hPeek.2.symm
      · simp [Pure.pure, SolanaM.pure] at hPeek
        exact hPeek.2.symm
    subst hPeekEq
    unfold handleDepositK at hDepK
    svm_symexec hDepK using [InsuranceModule.requireNonDup, checkInsPool]
    cases hv.parseIxOnly_valid.symm.trans hparse
    have h10 : 10 ≤ ms.length := by
      have := UInt64.le_iff_toNat_le.mp hreq.1
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hLenSpec] at this
      exact this
    have hIxSz : ix.size = 9 ∨ 17 ≤ ix.size := by
      have hIxLt := sWithCpi_ixLt64 S
      rcases hreq.2 with h9 | h17
      · left
        have := congrArg UInt64.toNat h9
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at this
        exact this
      · right
        have := UInt64.le_iff_toNat_le.mp h17
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at this
        exact this
    have hIx9 : 9 ≤ ix.size := by omega
    obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, hMsEq⟩ := list_ge10 h10
    have hc (i : Nat) (hi : i < 9) :
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (i + 1)) s0 :=
      hv.nextCursor_at (by omega)
    cases (hc 0 (by decide)).symm.trans hcursor
    cases (hc 1 (by decide)).symm.trans hcursor_1
    cases (hc 2 (by decide)).symm.trans hcursor_2
    cases (hc 3 (by decide)).symm.trans hcursor_3
    cases (hc 4 (by decide)).symm.trans hcursor_4
    cases (hc 5 (by decide)).symm.trans hcursor_5
    cases (hc 6 (by decide)).symm.trans hcursor_6
    cases (hc 7 (by decide)).symm.trans hcursor_7
    cases (hc 8 (by decide)).symm.trans hcursor_8
    have hWPool : metaIsWritable ms pool.key = true := by
      have h1 := (serializeTx_isWritable_iff c ms sg ix pid S.bounds (k := 0) (by omega)
        (S.slots.hNonDup ⟨0, by omega⟩ (S.nonDup ⟨0, by omega⟩))).mp hreq_1
      simpa [hMsEq] using h1
    have hWRec : metaIsWritable ms receipt.key = true := by
      have h1 := (serializeTx_isWritable_iff c ms sg ix pid S.bounds (k := 1) (by omega)
        (S.slots.hNonDup ⟨1, by omega⟩ (S.nonDup ⟨1, by omega⟩))).mp hreq_2
      simpa [hMsEq] using h1
    have hOwnerSg : owner.key ∈ sg := by
      have h := (slot_signer_iff (cpi := cpi) S (k := 2) (by omega)).mp hreq_3
      simpa [hMsEq] using h
    have hPoolOwn : (c.acctOrEmpty pool.key).owner = pid := by
      have h1 := slot_owner_eq (cpi := cpi) S (k := 0) (by omega)
      have h2 := progId_eq (cpi := cpi) S
      rw [h1, h2] at hreq_8
      simpa [hMsEq] using hreq_8
    have hPoolSz : InsPoolOff.size.toNat ≤ (c.acctOrEmpty pool.key).data.size := by
      have h1 := UInt64.le_iff_toNat_le.mp hreq_9
      rw [slot_dataLen_eq (cpi := cpi) S (k := 0) (by omega)] at h1
      simpa [hMsEq] using h1
    have hKindEq : kind = (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).kind := by
      have hP := peekPoolKind_eq (cpi := cpi) S (by omega)
      rw [hP] at hPeek
      have hK := (SvmStep.ok.inj hPeek).1.symm
      have hFit : InsPoolOff.poolKind.toNat < (c.acctOrEmpty pool.key).data.size := by
        have : InsPoolOff.poolKind.toNat = 5 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        omega
      have hFit' : InsPoolOff.poolKind.toNat < (c.acctOrEmpty (ms[0]'(by omega)).key).data.size := by
        simpa [hMsEq] using hFit
      rw [ite_eq_left hFit'] at hK
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.kindOff, InsPoolOff.poolKind] using hK
    have hPoolMag : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).magic = MAGIC_INS_POOL := by
      have hRd := slot_readU32_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.magic) (by
        have : InsPoolOff.magic.toNat = 0 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hRd] at hreq_10
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.magicOff, InsPoolOff.magic] using hreq_10
    have hTok : tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId := by
      have hK := slot_key_eq (cpi := cpi) S (k := 8) (by omega)
      have hCheck := ((LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp
        hcheckTokenOr2022ProgWithErr).2
      change readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 8)) = splTokenProgId ∨
        readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 8)) = splToken2022ProgId at hCheck
      rw [hK] at hCheck
      simpa [hMsEq] using hCheck
    have hAmtEq : s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) =
        byteArrayReadU64 ix 1 := ix_readU64_eq (cpi := cpi) S (off := 1) (by
      change 1 + 8 ≤ ix.size
      omega)
    have hAmtPos : 0 < byteArrayReadU64 ix 1 := by
      rw [← hAmtEq]
      exact hreq_11
    obtain ⟨minSh, hMinRaw, hTail⟩ := peel_optLoadU64 hDepK
    have hMinEq : if UInt64.ofNat ix.size ≥ 17 then minSh = byteArrayReadU64 ix 9 else minSh = 0 := by
      by_cases h17 : UInt64.ofNat ix.size ≥ 17
      · have h17Nat : 17 ≤ ix.size := by
          have := UInt64.le_iff_toNat_le.mp h17
          rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (sWithCpi_ixLt64 S)] at this
        have hRd9 := ix_readU64_eq (cpi := cpi) S (off := 9) (by
          change 9 + 8 ≤ ix.size
          omega)
        simp only [h17, ↓reduceIte] at hMinRaw ⊢
        exact hMinRaw.trans hRd9
      · simp only [h17, ↓reduceIte] at hMinRaw ⊢
        exact hMinRaw
    svm_symexec hTail using [requireMarketId]
    -- Pool pubkey bindings
    have hPoolCore : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).core = core.key := by
      have hK := slot_key_eq (cpi := cpi) S (k := 9) (by omega)
      have hP := slot_readPubkey_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.percolatorProg) (by
        have : InsPoolOff.percolatorProg.toNat = 24 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hK, hP] at hreq_12
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.coreOff, InsPoolOff.percolatorProg] using hreq_12.symm
    have hPoolDex : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).dex = dex.key := by
      have hK := slot_key_eq (cpi := cpi) S (k := 3) (by omega)
      have hP := slot_readPubkey_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.dex) (by
        have : InsPoolOff.dex.toNat = 56 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hK, hP] at hreq_13
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.dexOff, InsPoolOff.dex] using hreq_13.symm
    have hPoolMkt : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).market = mkt.key := by
      have hK := slot_key_eq (cpi := cpi) S (k := 4) (by omega)
      have hP := slot_readPubkey_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.market) (by
        have : InsPoolOff.market.toNat = 88 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hK, hP] at hreq_14
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.marketOff, InsPoolOff.market] using hreq_14.symm
    have hPoolMint : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).quoteMint = mint.key := by
      have hK := slot_key_eq (cpi := cpi) S (k := 6) (by omega)
      have hP := slot_readPubkey_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.quoteMint) (by
        have : InsPoolOff.quoteMint.toNat = 120 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hK, hP] at hreq_15
      simpa [hMsEq, InsPoolView.readBytes, InsPoolView.quoteMintOff, InsPoolOff.quoteMint] using hreq_15.symm
    -- Market checks
    have hMktOwn : (c.acctOrEmpty mkt.key).owner = core.key := by
      have hO := slot_owner_eq (cpi := cpi) S (k := 4) (by omega)
      have hK := slot_key_eq (cpi := cpi) S (k := 9) (by omega)
      rw [hO, hK] at hreq_16
      simpa [hMsEq] using hreq_16
    have hMktSz : Market.size.toNat ≤ (c.acctOrEmpty mkt.key).data.size := by
      have h1 := UInt64.le_iff_toNat_le.mp hreq_17
      rw [slot_dataLen_eq (cpi := cpi) S (k := 4) (by omega)] at h1
      simpa [hMsEq, MktOff.size, Market.size] using h1
    have hMktMag : (Market.readBytes (c.acctOrEmpty mkt.key).data).magic = MAGIC_MARKET := by
      have hRd := slot_readU32_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.magic) (by
        have hFit : MktOff.magic.toNat + 4 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      rw [hRd] at hreq_18
      simpa [hMsEq, Market.readBytes, MktOff.magic] using hreq_18
    have hMktId : (Market.readBytes (c.acctOrEmpty mkt.key).data).marketId =
        (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).marketId := by
      have hRdM := slot_readU64_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.marketId) (by
        have hFit : MktOff.marketId.toNat + 8 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      have hRdP := slot_readU64_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.marketId) (by
        have hFit : InsPoolOff.marketId.toNat + 8 ≤ InsPoolOff.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      rw [hRdM, hRdP] at hreq_19
      simpa [hMsEq, Market.readBytes, InsPoolView.readBytes, InsPoolView.marketIdOff,
        Market.marketIdOff, MktOff.marketId, InsPoolOff.marketId] using hreq_19.symm
    have hMktSt : (Market.readBytes (c.acctOrEmpty mkt.key).data).status = STATUS_ACTIVE := by
      have hRd := slot_readU8_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.status) (by
        have hFit : MktOff.status.toNat + 1 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      rw [hRd] at hreq_20
      simpa [hMsEq, Market.readBytes, MktOff.status] using hreq_20
    -- Peel `depositNav` (#252 `insFronted = 0` gate!)
    obtain ⟨nav, sN, hDepNav, hAfterNav⟩ := (bind_ok_iff ..).mp hTail
    have hNavProps : sN = s0 ∧
        ((InsPoolView.readBytes (c.acctOrEmpty pool.key).data).kind = 0 →
          (Market.readBytes (c.acctOrEmpty mkt.key).data).insFronted = 0) ∧
        nav = (if (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).kind = 0
          then (Market.readBytes (c.acctOrEmpty mkt.key).data).insurance
          else (Market.readBytes (c.acctOrEmpty mkt.key).data).buffer) := by
      unfold depositNav at hDepNav
      have hRdIns := slot_readU64_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.insurance) (by
        have hFit : MktOff.insurance.toNat + 8 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      have hRdFr := slot_readU64_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.insFronted) (by
        have hFit : MktOff.insFronted.toNat + 8 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      have hRdBuf := slot_readU64_eq (cpi := cpi) S (k := 4) (by omega) (off := MktOff.buffer) (by
        have hFit : MktOff.buffer.toNat + 8 ≤ Market.size.toNat := by decide
        simp only [hMsEq, List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      by_cases hk0 : kind = 0
      · simp only [beq_iff_eq.mpr hk0, ↓reduceIte] at hDepNav
        obtain ⟨hFr0, hPureNav⟩ := SvmPeel.bind_require_ok (by
          simpa [Bind.bind, SolanaM.bind, loadU64, rawLoadU64] using hDepNav)
        obtain ⟨hNavV, hSN⟩ := SvmStep.ok.inj hPureNav
        have hFrEq : (Market.readBytes (c.acctOrEmpty mkt.key).data).insFronted = 0 := by
          have hEq := beq_iff_eq.mp hFr0
          rw [hRdFr] at hEq
          have hK4 : (ms[4]'(by omega)).key = mkt.key := by simp [hMsEq]
          rw [hK4] at hEq
          exact hEq
        refine ⟨hSN.symm, fun _ => hFrEq, ?_⟩
        rw [← hKindEq, ite_eq_left hk0, ← hNavV, hRdIns]
        have hK4 : (ms[4]'(by omega)).key = mkt.key := by simp [hMsEq]
        rw [hK4]
        rfl
      · simp only [beq_eq_false_iff_ne.mpr hk0, Bool.false_eq_true, ↓reduceIte, loadU64, rawLoadU64] at hDepNav
        obtain ⟨hNavV, hSN⟩ := SvmStep.ok.inj hDepNav
        refine ⟨hSN.symm, fun hk => absurd (hKindEq.trans hk) hk0, ?_⟩
        rw [← hKindEq, ite_eq_right hk0, ← hNavV, hRdBuf]
        have hK4 : (ms[4]'(by omega)).key = mkt.key := by simp [hMsEq]
        rw [hK4]
        rfl
    obtain ⟨rfl, hFr0, hNavEq⟩ := hNavProps
    svm_symexec hAfterNav
    have hRecOwn : (c.acctOrEmpty receipt.key).owner = pid := by
      have hO := slot_owner_eq (cpi := cpi) S (k := 1) (by omega)
      have hP := progId_eq (cpi := cpi) S
      rw [hO, hP] at hreq_21
      simpa [hMsEq] using hreq_21
    have hRecSz : (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat := by
      have h1 := congrArg UInt64.toNat hreq_22
      rw [slot_dataLen_eq (cpi := cpi) S (k := 1) (by omega)] at h1
      simpa [hMsEq] using h1
    have hTotEq : s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
        InsPoolOff.totalShares) =
        (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares := by
      have hRd := slot_readU64_eq (cpi := cpi) S (k := 0) (by omega) (off := InsPoolOff.totalShares) (by
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        have : InsPoolOff.size.toNat = 168 := rfl
        simp only [hMsEq, List.getElem_cons_zero]
        omega)
      have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
      rw [hK0] at hRd
      exact hRd
    -- Peel share minting join-point block
    rw [hTotEq, hAmtEq] at hAfterNav
    have hMintAndPost :
        ∃ minted newTotSh : UInt64,
          (17 ≤ ix.size → byteArrayReadU64 ix 9 ≤ minted) ∧
          ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0 → receipt.key ∈ sg) ∧
          ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 →
            (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = MAGIC_INS_RECPT ∧
            (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pool = pool.key ∧
            (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).owner = owner.key) ∧
          ((InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares = 0 ∧
            DEAD_INS_SHARES < byteArrayReadU64 ix 1 ∧
            minted = byteArrayReadU64 ix 1 - DEAD_INS_SHARES ∧
            nav.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 ∧
            newTotSh = nav + byteArrayReadU64 ix 1 ∨
          0 < (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares ∧
            0 < nav ∧ 0 < minted ∧
            minted.toNat = floorMulDivNat (byteArrayReadU64 ix 1).toNat
              (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat nav.toNat ∧
            (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat + minted.toNat < 2 ^ 64 ∧
            newTotSh = (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares + minted ∧
            minted.toNat * nav.toNat ≤
              (byteArrayReadU64 ix 1).toNat *
                (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat ∧
            ((InsPoolView.readBytes (c.acctOrEmpty pool.key).data).kind = 0 →
              let cashOut := floorMulDivNat minted.toNat
                ((Market.readBytes (c.acctOrEmpty mkt.key).data).insurance.toNat +
                  (byteArrayReadU64 ix 1).toNat) newTotSh.toNat
              cashOut ≤ (byteArrayReadU64 ix 1).toNat ∧
              (byteArrayReadU64 ix 1).toNat * newTotSh.toNat <
                (cashOut + 1) * newTotSh.toNat +
                  (Market.readBytes (c.acctOrEmpty mkt.key).data).insurance.toNat ∧
              ((Market.readBytes (c.acctOrEmpty mkt.key).data).insurance.toNat ≤ newTotSh.toNat →
                (byteArrayReadU64 ix 1).toNat ≤ cashOut + 1))) ∧
          s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty pool.key).lamports ∧
          s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
            UInt64.ofNat (c.acctOrEmpty pool.key).data.size ∧
          s'.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh ∧
          s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty receipt.key).lamports ∧
          s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
            UInt64.ofNat (c.acctOrEmpty receipt.key).data.size ∧
          s'.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
            (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
              then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares) + minted := by
      by_cases hT0 : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares = 0
      · simp only [beq_iff_eq.mpr hT0, ↓reduceIte] at hAfterNav
        obtain ⟨hDead, hAfterNav⟩ := SvmPeel.bind_require_ok hAfterNav
        obtain ⟨nT, sA, hAdd, hAfterNav⟩ := (bind_ok_iff ..).mp hAfterNav
        obtain ⟨hNoOv, rfl, _, hsA⟩ := (checkedAdd64_ok_iff ..).mp hAdd
        rw [hsA] at hAfterNav
        simp only [pure_bind] at hAfterNav
        obtain ⟨hMinC, hR0, hRNe, hB1, hB2, hB3, hB4, hB5, hB6⟩ :=
          dep_post_min_step S hMsEq h10 hPoolSz hRecSz hMinEq hAfterNav
        exact ⟨byteArrayReadU64 ix 1 - DEAD_INS_SHARES, nav + byteArrayReadU64 ix 1,
          hMinC, hR0, hRNe, Or.inl ⟨hT0, of_decide_eq_true hDead, rfl, hNoOv, rfl⟩,
          hB1, hB2, hB3, hB4, hB5, hB6⟩
      · simp only [beq_eq_false_iff_ne.mpr hT0, Bool.false_eq_true, ↓reduceIte] at hAfterNav
        obtain ⟨hNavPos, hAfterNav⟩ := SvmPeel.bind_require_ok hAfterNav
        obtain ⟨m, sD, hMd, hAfterNav⟩ := (bind_ok_iff ..).mp hAfterNav
        unfold depositMintShares at hMd
        obtain ⟨_, hMEq, hsD⟩ := (Math.mulDiv64_ok_iff ..).mp hMd
        rw [hsD] at hAfterNav
        obtain ⟨hMPos, hAfterNav⟩ := SvmPeel.bind_require_ok hAfterNav
        obtain ⟨nT, sA, hAdd, hAfterNav⟩ := (bind_ok_iff ..).mp hAfterNav
        obtain ⟨hNoOv, rfl, _, hsA⟩ := (checkedAdd64_ok_iff ..).mp hAdd
        rw [hsA] at hAfterNav
        simp only [pure_bind] at hAfterNav
        obtain ⟨hMinC, hR0, hRNe, hB1, hB2, hB3, hB4, hB5, hB6⟩ :=
          dep_post_min_step S hMsEq h10 hPoolSz hRecSz hMinEq hAfterNav
        have hTPos : 0 < (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares :=
          UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hT0 (UInt64.toNat_inj.mp h))
        have hNPos : 0 < nav := of_decide_eq_true hNavPos
        have hMOk : 0 < m := of_decide_eq_true hMPos
        have hNavNe : nav.toNat ≠ 0 := Nat.ne_of_gt (UInt64.lt_iff_toNat_lt.mp hNPos)
        have hFloor : m.toNat = floorMulDivNat (byteArrayReadU64 ix 1).toNat
            (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat nav.toNat := by
          simpa [floorMulDivNat, hNavNe] using hMEq
        have hNonDil : m.toNat * nav.toNat ≤
            (byteArrayReadU64 ix 1).toNat *
              (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat := by
          rw [hMEq]
          exact Nat.div_mul_le_self _ _
        refine ⟨m, (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares + m,
          hMinC, hR0, hRNe, Or.inr ⟨hTPos, hNPos, hMOk, hFloor, hNoOv, rfl, hNonDil, fun hk0 => ?_⟩,
          hB1, hB2, hB3, hB4, hB5, hB6⟩
        have hNavIns : nav = (Market.readBytes (c.acctOrEmpty mkt.key).data).insurance := by
          rw [hNavEq, ite_eq_left hk0]
        have hInsPos : 0 < (Market.readBytes (c.acctOrEmpty mkt.key).data).insurance.toNat := by
          rw [← hNavIns]
          exact UInt64.lt_iff_toNat_lt.mp hNPos
        have hSumNat : ((InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares + m).toNat =
            (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat + m.toNat :=
          u64_add_toNat_noWrap hNoOv
        have hNewPos : 0 < ((InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares + m).toNat := by
          have := UInt64.lt_iff_toNat_lt.mp hMOk
          omega
        exact issue252_immediate_cashout_bound hInsPos (hNavIns ▸ hFloor) hSumNat hNewPos
    obtain ⟨minted, newTotSh, hMinCheck, hRec0, hRecNe, hPricing,
      hB1, hB2, hB3, hB4, hB5, hB6⟩ := hMintAndPost
    refine ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh, s',
      hMsEq, hIxSz, hAmtPos, hOwnerSg, hPoolOwn, hPoolSz, hPoolMag, hPoolCore, hPoolDex,
      hPoolMkt, hPoolMint, hTok, hMktOwn, hMktSz, hMktMag, hMktId, hMktSt, hFr0,
      hRecOwn, hRecSz, hRec0, hRecNe, hMinCheck, ?_,
      rfl, hWPool, hWRec, hB1, hB2, hB3, hB4, hB5, hB6⟩
    simpa only [hNavEq] using hPricing

theorem deposit_zero_dilution_and_books : DepositZeroDilutionAndBooks := by
  intro c pid ms sg ix cpi S hLive hIx hOp hOk
  obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh, s',
    hMsEq, hIxSz, hAmtPos, hOwnerSg, hPoolOwn, hPoolSz, hPoolMag, hPoolCore, hPoolDex,
    hPoolMkt, hPoolMint, hTok, hMktOwn, hMktSz, hMktMag, hMktId, hMktSt, hFr0,
    hRecOwn, hRecSz, hRec0, hRecNe, hMinCheck, hPricing,
    hDispRun, hWPool, hWRec, hPLamp, hPDL, hPTot, hRLamp, hRDL, hRSh⟩ :=
    deposit_zero_dilution_core S hIx hOp hOk
  have h10 : 10 ≤ ms.length := by
    rw [hMsEq]
    simp
  have hRunEq : runInsCpi c pid ms sg ix cpi = commitTx c ms sg s' := by
    unfold runInsCpi executeChainTxnWithCpi
    dsimp only
    rw [hDispRun]
  have hPLive : s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) ≠ 0 := by
    rw [hPLamp]
    cases hAc : c.accts pool.key with
    | none =>
      have : (c.acctOrEmpty pool.key).data.size = 0 := by simp [Chain.acctOrEmpty, hAc]
      have : InsPoolOff.size.toNat = 168 := rfl
      omega
    | some a =>
      have hL := hLive pool.key hWPool a hAc
      simpa [Chain.acctOrEmpty, hAc] using hL
  have hRLive : s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) ≠ 0 := by
    rw [hRLamp]
    cases hAc : c.accts receipt.key with
    | none =>
      have : (c.acctOrEmpty receipt.key).data.size = 0 := by simp [Chain.acctOrEmpty, hAc]
      have : InsRecOff.size.toNat = 136 := rfl
      omega
    | some a =>
      have hL := hLive receipt.key hWRec a hAc
      simpa [Chain.acctOrEmpty, hAc] using hL
  have hPFit : InsPoolOff.totalShares.toNat + 8 ≤
      (s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat := by
    rw [hPDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have hB := S.sizes pool (by simp [hMsEq])
      have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
      omega)]
    have : InsPoolOff.totalShares.toNat = 16 := rfl
    have : InsPoolOff.size.toNat = 168 := rfl
    omega
  have hRFit : InsRecOff.shares.toNat + 8 ≤
      (s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat := by
    rw [hRDL, hRecSz]
    decide
  have hW0 : metaIsWritable ms (ms[0]'(by omega)).key = true := by simpa [hMsEq] using hWPool
  have hW1 : metaIsWritable ms (ms[1]'(by omega)).key = true := by simpa [hMsEq] using hWRec
  obtain ⟨p', hp'Lk, hp'Tot⟩ :=
    dep_commit_slot_u64 S 0 (by omega) hW0 hPLive InsPoolOff.totalShares newTotSh hPFit hPTot
  obtain ⟨r', hr'Lk, hr'Sh⟩ :=
    dep_commit_slot_u64 S 1 (by omega) hW1 hRLive InsRecOff.shares _ hRFit hRSh
  have hp'Lk' : (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' := by
    rw [hRunEq]
    simpa [hMsEq] using hp'Lk
  have hr'Lk' : (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' := by
    rw [hRunEq]
    simpa [hMsEq] using hr'Lk
  exact ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh, p', r',
    hMsEq, hIxSz, hAmtPos, hOwnerSg,
    ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, hPoolDex, hPoolMkt, hPoolMint⟩,
    hTok, hMktOwn, hMktSz, hMktMag, hMktId, hMktSt, hFr0,
    hRecOwn, hRecSz, hRec0, hRecNe, hMinCheck, hPricing,
    hp'Lk', hr'Lk', hp'Tot, hr'Sh⟩

theorem deposit_rejects_fronted_or_bad_auth : DepositRejectsFrontedOrBadAuth := by
  intro c pid pool receipt owner dex mkt srcTok mint vault tok core rest sg ix cpi
  dsimp only
  intro S hIx hOp hBad
  refine insCpiOk_false_of_not_ok fun s' hRun => ?_
  have hOk : insCpiOk c pid (pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault ::
      tok :: core :: rest) sg ix cpi = true := by
    simp [insCpiOk, Contract.succeeded, hRun]
  obtain ⟨p1, r1, o1, d1, m1, s1, mi1, v1, t1, co1, rs1, _, _, _, hMs, _, hAmtPos, hOwnSg,
    _, _, _, _, _, _, _, _, _, _, _, _, hMktSt, hFr0, _, _, hRecSg, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    deposit_zero_dilution_core S hIx hOp hOk
  cases hMs
  rcases hBad with hNoSg | ⟨_, hAmt0⟩ | ⟨hk0, hFrNe⟩ | hStNe | ⟨hMag0, hNoRecSg⟩
  · exact hNoSg hOwnSg
  · rw [hAmt0] at hAmtPos
    exact absurd hAmtPos (by decide)
  · exact hFrNe (hFr0 hk0)
  · exact hStNe hMktSt
  · exact hNoRecSg (hRecSg hMag0)

theorem dispatch_rejects_unknown_opcode : DispatchRejectsUnknownOpcode := by
  intro c pid ms sg ix cpi S hBad
  refine insCpiOk_false_of_not_ok fun s' hRun => ?_
  have hv := S.bounds.valid_input_withCpi pid cpi
  unfold InsuranceModule.dispatch at hRun
  rw [bind_ok hv.parseIxOnly_valid] at hRun
  dsimp only at hRun
  obtain ⟨hGe1, hRest⟩ := SvmPeel.bind_require_ok hRun
  have hIxPos : 0 < ix.size := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe1)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (sWithCpi_ixLt64 S)] at h1
  rcases hBad with h0 | h6
  · omega
  · have hB0 := ix_readU8_eq (cpi := cpi) S (off := 0) hIxPos
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8] at hRest
    rw [hB0] at hRest
    have hNe (v : UInt8) (hv : v < 6) : (byteArrayRead ix 0 == v) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      rw [h] at h6
      have h1 := UInt8.le_iff_toNat_le.mp h6
      have h2 := UInt8.lt_iff_toNat_lt.mp hv
      omega
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide),
      hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), SolanaM.fail] at hRest

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
