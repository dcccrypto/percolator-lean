/-
  Percolator.Verify.ChainDispatch
  **Derived `defaultCpiHandler` Specs for `LeanSVM.CPI` Helpers + `serializeTx` Layout Bridge**:

  Provides the exact bridge from `LeanSVM.Verify`'s persistent Account-Database serialization
  (`serializeTx`, `commitTx`, `defaultCpiHandler`) to `Percolator.Program.dispatch`:
    1. `serializeTx` slot/disjointness/cursor mapping (`serializeTx_parseIxOnly`,
       `serializeTx_accPtr_valid`, `serializeTx_nonDup_disjoint`, `commitTx_acct_unchanged_of_memEq`).
    2. Derived `defaultCpiHandler` specs for ALL 6 `LeanSVM.CPI` helpers used by `Program.dispatch`:
       - `defaultCpi_systemTransfer_ok`
       - `defaultCpi_systemAllocateSigned_ok`
       - `defaultCpi_systemAssignSigned_ok`
       - `defaultCpi_tokenInitializeAccount3_ok`
       - `defaultCpi_tokenTransferChecked_ok` (both general native/non-native frame & tight non-native frame)
       - `defaultCpi_tokenTransferCheckedSigned_ok` (plus bounded fixed-target PDA seed uniqueness
         `readPubkey s keySeed = df.dexKey` derived from `PercolatorTCB.vaultPdaBoundedUnique` +
         `offCurve_not_in_signers`!).
    3. `safeSplCpiHandler` + `CpiIndep` handler-swap toolkit allowing `Op 12 (Liquidate)` (when
       `dex.key = df.dexKey`) and other vault-scoped CPI ops to reuse `DispatchOps*` with ZERO
       assumed CPI laws!

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.DispatchOps12to23
import Percolator.Verify.ChainCpi
import Percolator.Verify.T4Fronting

namespace Percolator.Verify.ChainDispatch

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a sm, m s = .ok a sm ∧ f a sm = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

/-! ===========================================================================
    SECTION 1: `serializeTx` CURSOR, SLOT VALIDITY, & `commitTx` FRAME BRIDGE
    =========================================================================== -/

/-- For any non-duplicate slot `j < metas.length` in `serializeTx`, `ValidAccBuf` holds AND
    `accPtr j` is disjoint from `progIdPtr`! -/
theorem serializeTx_slot_valid_and_disj_progId
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let p := accPtr ACC_MEM_LO specs j
    let dlen := (specs[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen
    let progPtr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + dlen.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    spansDisjoint progPtr 32 p (88 + dlen) ∧
    UserSecurity.ValidAccBuf p dlen := by
  dsimp only
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hP := serializeTx_nonDup_disj_progId c metas signers ix progId hB hj hnd
  have hF := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hSz := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDN : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen.toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hAdd88 : (88 + ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen).toNat =
      88 + ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)]; rfl
  refine ⟨hI.1, by rw [hDN]; exact hI.2.1, Or.inr (by rw [hAdd88, hDN]; omega), ⟨hI.1, by omega⟩⟩

/-- If two non-duplicate slots `i, j` in `serializeTx` have `i ≠ j`, their full `[p, p + 88 + dataLen)`
    spans are `spansDisjoint`, AND their keys are strictly distinct! -/
theorem serializeTx_nonDup_pair_disjoint
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    let pi := accPtr ACC_MEM_LO specs i
    let pj := accPtr ACC_MEM_LO specs j
    let di := (specs[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen
    let dj := (specs[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen
    (metas[i]'hi).key ≠ (metas[j]'hj).key ∧
    spansDisjoint pi (88 + di) pj (88 + dj) ∧
    spansDisjoint (AccountView.dataPtr pi) di (AccountView.dataPtr pj) dj := by
  dsimp only
  have hIi := serializeTx_slot_info c metas signers ix progId hB hi hndi
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndi hndj
  have hFi := txAccSpecs_nonDup_fields c metas signers hi hndi
  have hFj := txAccSpecs_nonDup_fields c metas signers hj hndj
  have hSzi := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
  have hSzj := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDNi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen.toNat =
      (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    rw [hFi.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hDNj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen.toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hFj.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hAddI : (88 + ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).dataLen).toNat = 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega), hDNi]; rfl
  have hAddJ : (88 + ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen).toNat = 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega), hDNj]; rfl
  have hdpi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have hdpj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  refine ⟨txAccSpecs_nonDup_key_ne c metas signers hi hj hne hndi hndj, ?_, ?_⟩
  · unfold spansDisjoint; rw [hAddI, hAddJ]
    exact hD.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  · unfold spansDisjoint; rw [hdpi, hdpj, hDNi, hDNj]
    exact hD.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- If `sPost` agrees with `sPre = serializeTx c metas signers ix progId` on `[accPtr j + 40, +88 + dlen)`
    (owner, lamports, dataLen, data) whenever `k` is writable in `metas` at its unique non-dup slot `j`,
    then `commitTx c metas signers sPost` leaves `c.accts k` completely unchanged! -/
theorem commitTx_acct_eq_of_slot_unchanged
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct)
    (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct)
    (hUnch : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64,
        inSpanNat (p + 40) (48 + oldAcct.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.lamports = oldAcct.lamports ∧
      a'.data = oldAcct.data ∧ a'.executable = oldAcct.executable :=
  ⟨oldAcct, commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k oldAcct hB hOld hUnch,
    rfl, rfl, rfl, rfl⟩

/-! ===========================================================================
    SECTION 2: DERIVED `defaultCpiHandler` SPECS FOR `LeanSVM.CPI` HELPERS
    =========================================================================== -/

private theorem decodeCpiInfos_1 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 1 = [{
      infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
      dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
      ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
      isWritable := mem (p + 49) != 0 }] := rfl

private theorem decodeCpiInfos_2 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 2 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 1 := rfl

private theorem decodeCpiInfos_4 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 4 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 3 := rfl

private theorem decodeCpiInfos_3 (mem : UInt64 → UInt8) (p : UInt64) :
    decodeCpiInfos mem p 3 =
      { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
        dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
        ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0,
        isWritable := mem (p + 49) != 0 } ::
      decodeCpiInfos mem (p + 56) 2 := rfl

/-- Helper: `storeU8/storeU32/storeU64` + `writeMeta` + `writeAccountInfo` + `writeInstruction`
    inside a stack buffer `[buf, buf + len)` (`buf + len ≤ STACK_MEM_HI < ACC_MEM_LO`)
    never modify ANY byte `x ≥ ACC_MEM_LO`! -/
private theorem stack_buf_disj_acc (buf x : UInt64) (len : Nat)
    (hHi : buf.toNat + len ≤ STACK_MEM_HI.toNat) (hx : ACC_MEM_LO.toNat ≤ x.toNat) :
    ¬ inSpanNat buf len x := by
  intro ⟨_, h2⟩
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  omega

private theorem mem_writeU8_other (s : SvmState) (p q : UInt64) (v : UInt8) (hne : q ≠ p) :
    (s.writeU8 p v).mem q = s.mem q := by
  unfold SvmState.writeU8; dsimp only; simp [hne]

private theorem mem_writeU32_outside_span (s : SvmState) (p x : UInt64) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : ¬ inSpanNat p 4 x) :
    (s.writeU32 p v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16; dsimp only
  have hne : ∀ c : UInt64, c.toNat < 4 → x ≠ p + c := fun c hc heq => by
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact hx ⟨by rw [heq, hpc]; omega, by rw [heq, hpc]; omega⟩
  rw [show p + 2 + 1 = p + 3 by rw [u64_add_assoc]; rfl,
      mem_writeU8_other _ _ _ _ (hne 3 (by decide)),
      mem_writeU8_other _ _ _ _ (hne 2 (by decide)),
      mem_writeU8_other _ _ _ _ (hne 1 (by decide)),
      mem_writeU8_other _ _ _ _ (by rw [← u64_add_0 p]; exact hne 0 (by decide))]

/-- Helper: `pubkeyCopy dst src` preserves `stackSp`, `cpiHandler`, `callerProgramId`, `txDataAllocated`,
    writes `[dst, dst + 32)` and leaves every byte outside `[dst, dst + 32)` unchanged! -/
private theorem pubkeyCopy_frame (dst src : Ptr) (s s' : SvmState)
    (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x) := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s1, h1, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨rfl, hs1⟩; rw [hs1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h2
  obtain ⟨w1, s3, h3, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h3; rcases h3 with ⟨rfl, hs3⟩; rw [hs3] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h4
  obtain ⟨w2, s5, h5, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h5; rcases h5 with ⟨rfl, hs5⟩; rw [hs5] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h; rw [rawStoreU64_ok_iff] at h6
  obtain ⟨w3, s7, h7, h⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h7; rcases h7 with ⟨rfl, hs7⟩; rw [hs7] at h
  rw [rawStoreU64_ok_iff] at h
  have hF : ∀ (a b : SvmState) (off v : UInt64), b = a.writeU64 (dst + off) v → off.toNat + 8 ≤ 32 →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧
      b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated ∧
      (∀ x, ¬ inSpanNat dst 32 x → b.mem x = a.mem x) := by
    intro a b off v heq hoff; rw [heq]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    have hpo : (dst + off).toNat = dst.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span a (dst + off) x v (by omega)
      (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
  have f1 := hF s s2 0 _ (by rw [u64_add_0]; exact h2) (by decide)
  have f2 := hF s2 s4 8 _ h4 (by decide)
  have f3 := hF s4 s6 16 _ h6 (by decide)
  have f4 := hF s6 s' 24 _ h (by decide)
  exact ⟨f4.1.trans (f3.1.trans (f2.1.trans f1.1)),
    f4.2.1.trans (f3.2.1.trans (f2.2.1.trans f1.2.1)),
    f4.2.2.1.trans (f3.2.2.1.trans (f2.2.2.1.trans f1.2.2.1)),
    f4.2.2.2.1.trans (f3.2.2.2.1.trans (f2.2.2.2.1.trans f1.2.2.2.1)),
    fun x hx => (f4.2.2.2.2 x hx).trans ((f3.2.2.2.2 x hx).trans ((f2.2.2.2.2 x hx).trans (f1.2.2.2.2 x hx)))⟩

/-- Helper: `systemTransfer` under `defaultCpiHandler` only modifies `[fromAcc+72, +80)` and
    `[toAcc+72, +80)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (h : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 200 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemTransfer at h
  have hAlign200 : ((200 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 200 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign200] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 :=
    u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
  have hHi200 : (s.stackSp - 200).toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hNW200 : (s.stackSp - 200).toNat + 200 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 200 < 2 ^ 64 := by decide
    omega
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 200 → (s.stackSp - 200 + c).toNat = (s.stackSp - 200).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h
  obtain ⟨rc, s9, hCpiCall, hReq⟩ := bind_ok_elim h
  have ⟨hRcB, hs9'⟩ := require_ok_elim hReq; subst hs9'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hSp8 := writeInstruction_ok_spec _ _ _ _ _ _ s7 s8 (by omega) h8
  have hSp7 := writeAccountInfo_ok_spec _ _ s6 s7 (by
    rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)]
    have : (128 : UInt64).toNat = 128 := rfl; omega) h7
  have hSp6 := writeAccountInfo_ok_spec _ _ s5 s6 (by
    rw [hBufOff 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega) h6
  have hSp5 := writeMeta_ok_spec _ _ _ _ s4 s5 (by
    rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)]
    have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  have hSp4 := writeMeta_ok_spec _ _ _ _ s3 s4 (by
    rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s8.mem x = s.mem x := by
    intro x hx
    have hNot : ¬ inSpanNat (s.stackSp - 200) 200 x := stack_buf_disj_acc _ x 200 hHi200 hx
    have hSubIn : ∀ off len : Nat, off + len ≤ 200 → ¬ inSpanNat (s.stackSp - 200 + UInt64.ofNat off) len x := fun off len hle ⟨ha, hb⟩ => by
      have ho : (s.stackSp - 200 + UInt64.ofNat off).toNat = (s.stackSp - 200).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
      exact hNot ⟨by omega, by omega⟩
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => hNot ⟨hin.1, by have := hin.2; omega⟩)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (by rw [show s.stackSp - 200 + 72 + 56 = s.stackSp - 200 + UInt64.ofNat 128 by rw [u64_add_assoc]; rfl]; exact hSubIn 128 51 (by decide))
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (hSubIn 72 51 (by decide))
    have hm5 := hSp5.2.2.2.2.2.2.2 x (by rw [show s.stackSp - 200 + 40 + 16 = s.stackSp - 200 + UInt64.ofNat 56 by rw [u64_add_assoc]; rfl]; exact hSubIn 56 10 (by decide))
    have hm4 := hSp4.2.2.2.2.2.2.2 x (hSubIn 40 10 (by decide))
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]
      have hp : (s.stackSp - 200 + 184 + 4).toNat = (s.stackSp - 200).toNat + 188 := by
        rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, hBufOff 188 (by decide)]; rfl
      exact mem_writeU64_outside_span s2 _ x _ (by omega) (fun hin => hNot ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2]
      have hp : (s.stackSp - 200 + 184 + 0).toNat = (s.stackSp - 200).toNat + 184 := by
        rw [u64_add_0, hBufOff 184 (by decide)]; rfl
      exact mem_writeU32_outside_span _ _ x _ (by omega) (fun hin => hNot ⟨by have := hin.1; omega, by have := hin.2; omega⟩)
    exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))
  have hSp8Sp : s8.stackSp = s.stackSp - 200 := by
    rw [hSp8.1, hSp7.1, hSp6.1, hSp5.1, hSp4.1, h3, h2]; rfl
  have hSp8Cpi : s8.cpiHandler = defaultCpiHandler := by
    rw [hSp8.2.1, hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, h3, h2]; exact hCpi
  have hSp8Caller : s8.callerProgramId = s.callerProgramId := by
    rw [hSp8.2.2.1, hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, h3, h2]; rfl
  -- Unpack `sysInvokeSignedC`:
  obtain ⟨_, _, _, propMem, hDef, hSp9, hCpi9, hCaller9, _, hMem9⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s8 s' hCpiCall
  rw [hSp8Cpi] at hDef
  refine ⟨hCpi9.trans hSp8Cpi, hCaller9.trans hSp8Caller, hSp9.trans hSp8Sp, ?_⟩
  -- Use `sysInvokeSignedC_preserves_non_writable` / `defaultCpiHandler` on `[fromAcc+72, +80)` & `[toAcc+72, +80)`:
  -- Notice `inv.infos` has 2 entries (`fromAcc`, `toAcc`) with `lamportsPtr = fromAcc + 72` and `toAcc + 72`!
  -- Even simpler: `inv.dataPtr = buf + 184`, `inv.dataLen = 12`, `memReadU32 (buf + 184) = 2`,
  -- AND `mem (buf + 184) = 2`, so under `defaultCpiHandler`, ONLY System Transfer (op 2) can return `0`!
  have hIxData : (decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
      s8.callerProgramId s8.txDataAllocated).dataPtr = s.stackSp - 200 + 184 := by
    unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.1
  have hIxDLen : (decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
      s8.callerProgramId s8.txDataAllocated).dataLen = 12 := by
    unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.2.1
  have hOpVal : memReadU32 s8.mem (s.stackSp - 200 + 184) = 2 := by
    rw [memReadU32_eq_readU32]
    have hDisjBuf : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 200).toNat + 184 →
        ∀ x, inSpan (s.stackSp - 200 + 184) 4 x → ¬ inSpanNat p len x := by
      intro p len hle x hx hin
      have h184 : (s.stackSp - 200 + 184).toNat = (s.stackSp - 200).toNat + 184 :=
        u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)
      unfold inSpan at hx; unfold inSpanNat at hin; omega
    have hEq2 : s8.readU32 (s.stackSp - 200 + 184) = s2.readU32 (s.stackSp - 200 + 184) := by
      apply readU32_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)]; have : (184 : UInt64).toNat = 184 := rfl; omega)
      intro x hx
      have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 40 (by omega) x hx)
      have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 51 (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, u64_add_toNat_noWrap (by have : (128 : UInt64).toNat = 128 := rfl; omega)]; have : (128 : UInt64).toNat = 128 := rfl; omega) x hx)
      have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf _ 51 (by rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega)]; have : (72 : UInt64).toNat = 72 := rfl; omega) x hx)
      have hm5 := hSp5.2.2.2.2.2.2.2 x (hDisjBuf _ 10 (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)]; have : (56 : UInt64).toNat = 56 := rfl; omega) x hx)
      have hm4 := hSp4.2.2.2.2.2.2.2 x (hDisjBuf _ 10 (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega) x hx)
      have hm3 : s3.mem x = s2.mem x := by
        rw [h3]
        have hp : (s.stackSp - 200 + 184 + 4).toNat = (s.stackSp - 200).toNat + 188 := by
          rw [u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl, u64_add_toNat_noWrap (by have : (188 : UInt64).toNat = 188 := rfl; omega)]; rfl
        have h184 : (s.stackSp - 200 + 184).toNat = (s.stackSp - 200).toNat + 184 :=
          u64_add_toNat_noWrap (by have : (184 : UInt64).toNat = 184 := rfl; omega)
        exact mem_writeU64_outside_span s2 _ x _ (by omega) (fun hin => by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; have := hin.1; omega)
      exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3))))
    rw [hEq2, h2, u64_add_0, readU32_writeU32_same]
  have hB0 : s8.mem (s.stackSp - 200 + 184) = 2 := by
    have h1 := congrArg UInt32.toUInt8 hOpVal
    rw [memReadU32_eq_readU32] at h1
    unfold SvmState.readU32 at h1
    dsimp only at h1
    rw [u32_byte0] at h1
    exact h1
  -- Under `defaultCpiHandler`, `opSpl = 2 ∉ {3,7,8,12,18}` so `isSystem = true` is FORCED,
  -- and `opSys = 2` executes System Transfer which writes ONLY `i0.lamportsPtr` and `i1.lamportsPtr`!
  have hLam0 : memReadU64 s8.mem (s.stackSp - 200 + 72 + 8) = fromAcc + ABI.accLamportsOffset := by
    rw [memReadU64_eq_readU64]
    have hEq : s8.readU64 (s.stackSp - 200 + 72 + 8) = s6.readU64 (s.stackSp - 200 + 72 + 8) := by
      apply LeanSVM.Verify.readU64_eq_of_memEqRange (by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hBufOff 80 (by decide)]; have : (80 : UInt64).toNat = 80 := rfl; omega)
      intro x hx
      have h80 : (s.stackSp - 200 + 72 + 8).toNat = (s.stackSp - 200).toNat + 80 := by
        rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hBufOff 80 (by decide)]; rfl
      have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
      have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by
        unfold inSpan at hx; unfold inSpanNat at hin
        rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin
        have : (8 : UInt64).toNat = 8 := rfl; have : (128 : UInt64).toNat = 128 := rfl; omega)
      exact hm8.trans hm7
    rw [hEq]; exact hSp6.2.2.2.2.2.1
  have hLam1 : memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 8) = toAcc + ABI.accLamportsOffset := by
    rw [memReadU64_eq_readU64]
    have hEq : s8.readU64 (s.stackSp - 200 + 72 + 56 + 8) = s7.readU64 (s.stackSp - 200 + 72 + 56 + 8) := by
      apply LeanSVM.Verify.readU64_eq_of_memEqRange (by rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl, hBufOff 136 (by decide)]; have : (136 : UInt64).toNat = 136 := rfl; omega)
      intro x hx
      have h136 : (s.stackSp - 200 + 72 + 56 + 8).toNat = (s.stackSp - 200).toNat + 136 := by
        rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl, hBufOff 136 (by decide)]; rfl
      exact hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
    rw [hEq]; exact hSp7.2.2.2.2.2.1
  intro x hxLo hxFrom hxTo
  rw [hMem9 x]
  suffices hProp : propMem x = s8.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  let inv := decodeCpiInvocation s8.mem (s.stackSp - 200) (s.stackSp - 200 + 72) 2 0 0
    s8.callerProgramId s8.txDataAllocated
  have hInvData : inv.dataPtr = s.stackSp - 200 + 184 := hIxData
  have hInvDLen : inv.dataLen = 12 := hIxDLen
  change defaultCpiHandler s8.mem inv = (0, propMem) at hDef
  unfold defaultCpiHandler at hDef
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys amtSys _ opSpl at hDef
  cases hSys : isSystem
  · simp -zeta only [hSys, Bool.false_eq_true, ↓reduceIte] at hDef
    cases hSpl : isSplTokenV1
    · simp -zeta only [hSpl, Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
    · have hOpSpl2 : opSpl = 2 := by change s8.mem inv.dataPtr = 2; rw [hInvData]; exact hB0
      simp -zeta only [hSpl, hInvDLen, show ¬ ((12 : UInt64) < 1) by decide, ↓reduceIte] at hDef
      rw [hOpSpl2] at hDef
      simp -zeta only [show ((2 : UInt8) == 3) = false by decide,
        show ((2 : UInt8) == 12) = false by decide,
        show ((2 : UInt8) == 7) = false by decide,
        show ((2 : UInt8) == 8) = false by decide,
        show ((2 : UInt8) == 18) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hDef
      cases hDef
  · have hOpSys2 : opSys = 2 := by change memReadU32 s8.mem inv.dataPtr = 2; rw [hInvData]; exact hOpVal
    simp -zeta only [hSys, hInvDLen, show ¬ ((12 : UInt64) < 4) by decide,
      show ¬ ((12 : UInt64) < 12) by decide, ↓reduceIte] at hDef
    rw [hOpSys2] at hDef
    simp -zeta only [show ((2 : UInt32) == 2) = true by decide, ↓reduceIte] at hDef
    have hInfos2 : inv.infos =
        [{ infoPtr := s.stackSp - 200 + 72,
           keyPtr := memReadU64 s8.mem (s.stackSp - 200 + 72),
           lamportsPtr := fromAcc + ABI.accLamportsOffset,
           dataLen := memReadU64 s8.mem (s.stackSp - 200 + 72 + 16),
           dataPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 24),
           ownerPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 32),
           isSigner := s8.mem (s.stackSp - 200 + 72 + 48) != 0,
           isWritable := s8.mem (s.stackSp - 200 + 72 + 49) != 0 },
         { infoPtr := s.stackSp - 200 + 72 + 56,
           keyPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56),
           lamportsPtr := toAcc + ABI.accLamportsOffset,
           dataLen := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 16),
           dataPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 24),
           ownerPtr := memReadU64 s8.mem (s.stackSp - 200 + 72 + 56 + 32),
           isSigner := s8.mem (s.stackSp - 200 + 72 + 56 + 48) != 0,
           isWritable := s8.mem (s.stackSp - 200 + 72 + 56 + 49) != 0 }] := by
      unfold inv decodeCpiInvocation; dsimp only
      rw [show (2 : UInt64).toNat = 2 from rfl, decodeCpiInfos_2, decodeCpiInfos_1, hLam0, hLam1]
    rw [hInfos2] at hDef; dsimp -zeta only at hDef
    split at hDef
    · cases hDef
    · dsimp only at hDef
      split at hDef
      · cases hDef
      · split at hDef
        · cases hDef
        · injection hDef with _ hm; rw [← hm]
          have hFL : (fromAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
          have hTL : (toAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)]; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega
          rw [memWriteU64_outside _ (toAcc + ABI.accLamportsOffset) x _ hTL hxTo,
              memWriteU64_outside s8.mem (fromAcc + ABI.accLamportsOffset) x _ hFL hxFrom]

/-- Helper: `writePdaSigner3` (inlined in `systemAllocateSigned` and `systemAssignSigned`) only writes
    inside `[sbuf, sbuf + 72)` and leaves `stackSp`, `cpiHandler`, `callerProgramId`, `txDataAllocated` unchanged. -/
private theorem store8_pda3_frame (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (s s' : SvmState) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (h : (do
      storeU32 sbuf 0 tagU32
      storeU8  sbuf 4 bump
      storeU64 (sbuf + 8) 0  sbuf
      storeU64 (sbuf + 8) 8  4
      storeU64 (sbuf + 8) 16 keySeedPtr
      storeU64 (sbuf + 8) 24 32
      storeU64 (sbuf + 8) 32 (sbuf + 4)
      storeU64 (sbuf + 8) 40 1
      storeU64 (sbuf + 56) 0 (sbuf + 8)
      storeU64 (sbuf + 56) 8 3
      return (sbuf + 56)) s = .ok (sbuf + 56) s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h1
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h8
  obtain ⟨_, s9, h9, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h9
  obtain ⟨_, s10, h10, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h10
  have hRet : s' = s10 := by cases h; rfl
  rw [hRet]
  have h8Off : (sbuf + 8).toNat = sbuf.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h56Off : (sbuf + 56).toNat = sbuf.toNat + 56 := u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)
  have hU64 : ∀ (a b : SvmState) (p : UInt64) (v : UInt64), b = a.writeU64 p v →
      sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 72 →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧
      b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → b.mem x = a.mem x) := by
    intro a b p v heq hlo hhi; rw [heq]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU64_outside_span a p x v (by omega)
      (fun hin => hx ⟨by have := hin.1; omega, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)⟩
  have f1 : s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
      s1.callerProgramId = s.callerProgramId ∧ s1.txDataAllocated = s.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → s1.mem x = s.mem x) := by
    rw [h1, u64_add_0]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU32_outside_span s sbuf x tagU32 (by omega)
      (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)⟩
  have f2 : s2.stackSp = s1.stackSp ∧ s2.cpiHandler = s1.cpiHandler ∧
      s2.callerProgramId = s1.callerProgramId ∧ s2.txDataAllocated = s1.txDataAllocated ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → s2.mem x = s1.mem x) := by
    rw [h2]
    refine ⟨rfl, rfl, rfl, rfl, fun x hx => mem_writeU8_ne s1 (sbuf + 4) x bump (fun heq => by
      subst heq; apply hx; unfold inSpanNat; rw [u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)]
      have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩)⟩
  have f3 := hU64 s2 s3 (sbuf + 8 + 0) sbuf h3 (by rw [u64_add_0, h8Off]; omega) (by rw [u64_add_0, h8Off]; omega)
  have f4 := hU64 s3 s4 (sbuf + 8 + 8) 4 h4 (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h8Off]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have f5 := hU64 s4 s5 (sbuf + 8 + 16) keySeedPtr h5 (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega), h8Off]; have : (16 : UInt64).toNat = 16 := rfl; omega)
  have f6 := hU64 s5 s6 (sbuf + 8 + 24) 32 h6 (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega), h8Off]; have : (24 : UInt64).toNat = 24 := rfl; omega)
  have f7 := hU64 s6 s7 (sbuf + 8 + 32) (sbuf + 4) h7 (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), h8Off]; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have f8 := hU64 s7 s8 (sbuf + 8 + 40) 1 h8 (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), h8Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega), h8Off]; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have f9 := hU64 s8 s9 (sbuf + 56 + 0) (sbuf + 8) h9 (by rw [u64_add_0, h56Off]; omega) (by rw [u64_add_0, h56Off]; omega)
  have f10 := hU64 s9 s10 (sbuf + 56 + 8) 3 h10 (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h56Off]; omega)
    (by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega), h56Off]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact ⟨f10.1.trans (f9.1.trans (f8.1.trans (f7.1.trans (f6.1.trans (f5.1.trans (f4.1.trans (f3.1.trans (f2.1.trans f1.1)))))))),
    f10.2.1.trans (f9.2.1.trans (f8.2.1.trans (f7.2.1.trans (f6.2.1.trans (f5.2.1.trans (f4.2.1.trans (f3.2.1.trans (f2.2.1.trans f1.2.1)))))))),
    f10.2.2.1.trans (f9.2.2.1.trans (f8.2.2.1.trans (f7.2.2.1.trans (f6.2.2.1.trans (f5.2.2.1.trans (f4.2.2.1.trans (f3.2.2.1.trans (f2.2.2.1.trans f1.2.2.1)))))))),
    f10.2.2.2.1.trans (f9.2.2.2.1.trans (f8.2.2.2.1.trans (f7.2.2.2.1.trans (f6.2.2.2.1.trans (f5.2.2.2.1.trans (f4.2.2.2.1.trans (f3.2.2.2.1.trans (f2.2.2.2.1.trans f1.2.2.2.1)))))))),
    fun x hx => (f10.2.2.2.2 x hx).trans ((f9.2.2.2.2 x hx).trans ((f8.2.2.2.2 x hx).trans
      ((f7.2.2.2.2 x hx).trans ((f6.2.2.2.2 x hx).trans ((f5.2.2.2.2 x hx).trans
      ((f4.2.2.2.2 x hx).trans ((f3.2.2.2.2 x hx).trans ((f2.2.2.2.2 x hx).trans (f1.2.2.2.2 x hx)))))))))⟩

/-- Helper: `systemAllocateSigned` under `defaultCpiHandler` requires `pdaAcc` System-owned with `dataLen = 0`,
    and ONLY modifies `[pdaAcc + 80, pdaAcc + 88 + space)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemAllocateSigned_ok
    (sysProg pdaAcc : AccountView) (space : UInt64)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hPdaLo : ACC_MEM_LO.toNat ≤ pdaAcc.toNat)
    (hPdaNW : pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (h : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 200 ∧
    LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ ∧
    s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (pdaAcc + 80) (8 + space.toNat) x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemAllocateSigned at h
  have hAlign200 : ((200 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 200 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign200] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 200).toNat = s.stackSp.toNat - 200 :=
    u64_sub_toNat_noWrap (by have : (200 : UInt64).toNat = 200 := rfl; omega)
  have hHi200 : (s.stackSp - 200).toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hNW200 : (s.stackSp - 200).toNat + 200 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 200 < 2 ^ 64 := by decide
    omega
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 200 → (s.stackSp - 200 + c).toNat = (s.stackSp - 200).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [storeU64_ok_iff] at h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 200 + 40) pdaAcc 1 1 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeAccountInfo_ok_spec (s.stackSp - 200 + 56) pdaAcc s4 s5 (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeInstruction_ok_spec (s.stackSp - 200) (AccountView.keyPtr sysProg) (s.stackSp - 200 + 40) 1 (s.stackSp - 200 + 112) 12 s5 s6 (by omega) h6
  obtain ⟨signersArr, s7, h7, h⟩ := bind_ok_elim h
  have h7' : (do
      storeU32 (s.stackSp - 200 + 128) 0 tagU32
      storeU8  (s.stackSp - 200 + 128) 4 bump
      storeU64 (s.stackSp - 200 + 128 + 8) 0  (s.stackSp - 200 + 128)
      storeU64 (s.stackSp - 200 + 128 + 8) 8  4
      storeU64 (s.stackSp - 200 + 128 + 8) 16 keySeedPtr
      storeU64 (s.stackSp - 200 + 128 + 8) 24 32
      storeU64 (s.stackSp - 200 + 128 + 8) 32 (s.stackSp - 200 + 128 + 4)
      storeU64 (s.stackSp - 200 + 128 + 8) 40 1
      storeU64 (s.stackSp - 200 + 128 + 56) 0 (s.stackSp - 200 + 128 + 8)
      storeU64 (s.stackSp - 200 + 128 + 56) 8 3
      return (s.stackSp - 200 + 128 + 56)) s6 = .ok signersArr s7 := h7
  have hSignEq : signersArr = s.stackSp - 200 + 128 + 56 := by
    have h7c := h7'
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    cases h7c; rfl
  subst hSignEq
  have hSp7 := store8_pda3_frame (s.stackSp - 200 + 128) tagU32 keySeedPtr bump s6 s7
    (by rw [hBufOff 128 (by decide)]; have : (128 : UInt64).toNat = 128 := rfl; omega) h7'
  obtain ⟨rc, s8, h8, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s8 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s7.mem x = s.mem x := by
    intro x hx
    have hm7 := hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]; apply mem_writeU64_outside_span s2 _ x space
      · rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega
      · intro hin; unfold inSpan at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin
        have : (116 : UInt64).toNat = 116 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 8
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hCpi7 : s7.cpiHandler = defaultCpiHandler := by
    rw [hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, h3, h2]; exact hCpi
  have hCall7 : s7.callerProgramId = s.callerProgramId := by
    rw [hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, h3, h2]; rfl
  have hSp7Eq : s7.stackSp = s.stackSp - 200 := by
    rw [hSp7.1, hSp6.1, hSp5.1, hSp4.1, h3, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack8, hCpi8, hCall8, _, hMem8⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h8
  rw [hCpi7] at hPropCall
  have hEq76 : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 200).toNat + 128 →
      ∀ x, inSpanNat p len x → s7.mem x = s6.mem x := fun p len hle x hx =>
    hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
  let inv := decodeCpiInvocation s7.mem (s.stackSp - 200) (s.stackSp - 200 + 56) 1
    (s.stackSp - 200 + 128 + 56) 1 s7.callerProgramId s7.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hEq76 (s.stackSp - 200) 8 (by omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 200 + 112 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 200 + 24) 8 (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 200 + 32) 8 (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.2.1
  have hInvSys : isSystemProgInv s7.mem inv := by
    have hSys7 : LeanSVM.Verify.readPubkey s7 (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
      rw [readPubkey_eq_of_memEqRange hSysNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hSysProg
    exact isSystemProgInv_of_zero s7 inv (by rw [hInvProg]; exact hSys7)
  have hBuf56 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 →
      s7.readU64 (s.stackSp - 200 + 56 + off) = s5.readU64 (s.stackSp - 200 + 56 + off) := by
    intro off hoff
    have hP : (s.stackSp - 200 + 56 + off).toNat = (s.stackSp - 200).toNat + 56 + off.toNat := by
      rw [u64_add_toNat_noWrap (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega), hBufOff 56 (by decide)]
      have : (56 : UInt64).toNat = 56 := rfl; omega
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    have h1 := hEq76 (s.stackSp - 200 + 56 + off) 8 (by omega) x ⟨hx.1, hx.2⟩
    have h2 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
    exact h1.trans h2
  have hDataEq : ∀ x, inSpanNat (s.stackSp - 200 + 112) 12 x → s7.mem x = s3.mem x := by
    intro x hx
    have h112 := hBufOff 112 (by decide)
    have h112N : (112 : UInt64).toNat = 112 := rfl
    have hm7 := hEq76 (s.stackSp - 200 + 112) 12 (by omega) x hx
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    exact hm7.trans (hm6.trans (hm5.trans hm4))
  have hOp8 : memReadU32 s7.mem inv.dataPtr = 8 := by
    rw [hInvData, memReadU32_eq_readU32]
    have h112 := hBufOff 112 (by decide); have h112N : (112 : UInt64).toNat = 112 := rfl
    have hEq : s7.readU32 (s.stackSp - 200 + 112) = s2.readU32 (s.stackSp - 200 + 112) := by
      apply readU32_eq_of_memEqRange (by omega)
      intro x hx
      have h73 := hDataEq x ⟨hx.1, by have := hx.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩
      have h32 : s3.mem x = s2.mem x := by
        rw [h3]
        have h116 : (s.stackSp - 200 + 112 + 4).toNat = (s.stackSp - 200).toNat + 116 := by
          rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; rfl
        exact mem_writeU64_outside_span s2 _ x space (by omega)
          (fun hin => by unfold inSpan at hx hin; have : (4 : UInt64).toNat = 4 := rfl; omega)
      exact h73.trans h32
    rw [hEq, h2, u64_add_0, readU32_writeU32_same]
  have hSpaceEq : memReadU64 s7.mem (inv.dataPtr + 4) = space := by
    rw [hInvData, memReadU64_eq_readU64]
    have h116 : (s.stackSp - 200 + 112 + 4).toNat = (s.stackSp - 200).toNat + 116 := by
      rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; rfl
    have hEq : s7.readU64 (s.stackSp - 200 + 112 + 4) = s3.readU64 (s.stackSp - 200 + 112 + 4) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hDataEq x ⟨by unfold inSpan at hx; rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega,
        by unfold inSpan at hx; rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    rw [hEq, h3, SvmState.readU64_writeU64_same]
  have hInfos1 : inv.infos =
      [{ infoPtr := s.stackSp - 200 + 56,
         keyPtr := AccountView.keyPtr pdaAcc,
         lamportsPtr := pdaAcc + ABI.accLamportsOffset,
         dataLen := s4.readU64 (pdaAcc + ABI.accDataLenOffset),
         dataPtr := AccountView.dataPtr pdaAcc,
         ownerPtr := AccountView.ownerPtr pdaAcc,
         isSigner := s7.mem (s.stackSp - 200 + 56 + 48) != 0,
         isWritable := s7.mem (s.stackSp - 200 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (1 : UInt64).toNat = 1 from rfl, decodeCpiInfos_1]
    simp only [memReadU64_eq_readU64]
    have h0 := hBuf56 0 (by decide); rw [u64_add_0] at h0
    rw [h0, hSp5.2.2.2.2.1, hBuf56 8 (by decide), hSp5.2.2.2.2.2.1,
        hBuf56 16 (by decide), hSp5.2.2.2.2.2.2.1,
        hBuf56 24 (by decide), hSp5.2.2.2.2.2.2.2.1,
        hBuf56 32 (by decide), hSp5.2.2.2.2.2.2.2.2.1]
  have hDlenS4 : s4.readU64 (pdaAcc + ABI.accDataLenOffset) = s.readU64 (pdaAcc + ABI.accDataLenOffset) := by
    have hP80 : (pdaAcc + ABI.accDataLenOffset).toNat = pdaAcc.toNat + 80 := by
      rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; rfl
    apply readU64_eq_of_memEqRange (by omega)
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; omega
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 : s3.mem x = s2.mem x := by
      rw [h3]; apply mem_writeU64_outside_span s2 _ x space
      · rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega
      · intro hin; unfold inSpan at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin
        have : (116 : UInt64).toNat = 116 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 8
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm4.trans (hm3.trans hm2)
  have hAllocOk := defaultCpiHandler_systemAllocate_ok s7.mem propMem inv _ [] hInvSys
    (by rw [hInvDLen]; decide) hOp8 hInfos1 hPropCall
  have hOwnZero : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ := by
    have hZ := hAllocOk.2.2.2.1
    unfold memIsZero32 at hZ
    simp only [memReadU64_eq_readU64, beq_iff_eq] at hZ
    have hor0 : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) hab
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) hab
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa using this.2
    have h1 := hor0 _ _ hZ; have h2 := hor0 _ _ h1.1; have h3 := hor0 _ _ h2.1
    have hOw7 : LeanSVM.Verify.readPubkey s7 (AccountView.ownerPtr pdaAcc) = ⟨0, 0, 0, 0⟩ := by
      unfold LeanSVM.Verify.readPubkey; rw [h3.1, h3.2, h2.2, h1.2]
    have hOwNW : (AccountView.ownerPtr pdaAcc).toNat + 32 ≤ 2 ^ 64 := by
      change (pdaAcc + 40).toNat + 32 ≤ 2 ^ 64
      rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega
    have hOwEq : LeanSVM.Verify.readPubkey s7 (AccountView.ownerPtr pdaAcc) =
        LeanSVM.Verify.readPubkey s (AccountView.ownerPtr pdaAcc) :=
      readPubkey_eq_of_memEqRange hOwNW (fun x hx => hAccPre x (by
        unfold inSpan at hx; change (pdaAcc + 40).toNat ≤ x.toNat ∧ _ at hx
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx
        have : (40 : UInt64).toNat = 40 := rfl; omega))
    exact hOwEq.symm.trans hOw7
  refine ⟨by rw [hCpi8, hCpi7], by rw [hCall8, hCall7], by rw [hStack8, hSp7Eq],
    hOwnZero, by rw [← hDlenS4]; exact hAllocOk.2.2.1, ?_⟩
  intro x hxLo hxOut
  rw [hMem8 x]
  suffices hProp : propMem x = s7.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  change defaultCpiHandler s7.mem inv = (0, propMem) at hPropCall
  unfold defaultCpiHandler at hPropCall
  have hSysT : ((memReadU64 s7.mem inv.progKeyPtr ||| memReadU64 s7.mem (inv.progKeyPtr + 8) |||
      memReadU64 s7.mem (inv.progKeyPtr + 16) ||| memReadU64 s7.mem (inv.progKeyPtr + 24)) == 0) = true := hInvSys
  simp only [hSysT, hInvDLen, hOp8, hInfos1, hSpaceEq, ↓reduceIte,
    show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide,
    Bool.false_eq_true] at hPropCall
  split at hPropCall
  · cases hPropCall
  · injection hPropCall with _ hm; rw [← hm]
    have hP80 : (pdaAcc + 80).toNat = pdaAcc.toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hP88 : (AccountView.dataPtr pdaAcc).toNat = pdaAcc.toNat + 88 := by
      unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]; rfl
    have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + 80 := by
      rw [u64_add_assoc]; rfl
    rw [memZeroBytes_outside _ (AccountView.dataPtr pdaAcc) x space.toNat (by rw [hP88]; omega)
          (fun hin => hxOut ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩)]
    rw [hLam8, memWriteU64_outside _ (pdaAcc + 80) x space (by rw [hP80]; omega)
          (fun hin => hxOut ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)]
    have hInfo16 : (s.stackSp - 200 + 56 + 16).toNat = (s.stackSp - 200).toNat + 72 := by
      rw [u64_add_assoc, show (56 : UInt64) + 16 = 72 from rfl, hBufOff 72 (by decide)]; rfl
    exact memWriteU64_outside s7.mem (s.stackSp - 200 + 56 + 16) x space (by omega)
      (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- Helper: `systemAssignSigned` under `defaultCpiHandler` ONLY modifies `[ownerPtr pdaAcc, +32)` above `ACC_MEM_LO`! -/
theorem defaultCpi_systemAssignSigned_ok
    (sysProg pdaAcc : AccountView) (newOwnerKeyPtr : Ptr)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hPdaNW : pdaAcc.toNat + 88 ≤ 2 ^ 64)
    (h : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 224 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x →
      s'.mem x = s.mem x) := by
  unfold CPI.systemAssignSigned at h
  have hAlign224 : ((224 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 224 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign224] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 224).toNat = s.stackSp.toNat - 224 :=
    u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; omega)
  have hHi224 : (s.stackSp - 224).toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hNW224 : (s.stackSp - 224).toNat + 224 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 224 < 2 ^ 64 := by decide
    omega
  have hAccLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 224 → (s.stackSp - 224 + c).toNat = (s.stackSp - 224).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU32_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h
  have hSp3 := pubkeyCopy_frame (s.stackSp - 224 + 112 + 4) newOwnerKeyPtr s2 s3
    (by rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)]; have : (116 : UInt64).toNat = 116 := rfl; omega) h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 224 + 40) pdaAcc 1 1 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeAccountInfo_ok_spec (s.stackSp - 224 + 56) pdaAcc s4 s5 (by rw [hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeInstruction_ok_spec (s.stackSp - 224) (AccountView.keyPtr sysProg) (s.stackSp - 224 + 40) 1 (s.stackSp - 224 + 112) 36 s5 s6 (by omega) h6
  obtain ⟨signersArr, s7, h7, h⟩ := bind_ok_elim h
  have h7' : (do
      storeU32 (s.stackSp - 224 + 152) 0 tagU32
      storeU8  (s.stackSp - 224 + 152) 4 bump
      storeU64 (s.stackSp - 224 + 152 + 8) 0  (s.stackSp - 224 + 152)
      storeU64 (s.stackSp - 224 + 152 + 8) 8  4
      storeU64 (s.stackSp - 224 + 152 + 8) 16 keySeedPtr
      storeU64 (s.stackSp - 224 + 152 + 8) 24 32
      storeU64 (s.stackSp - 224 + 152 + 8) 32 (s.stackSp - 224 + 152 + 4)
      storeU64 (s.stackSp - 224 + 152 + 8) 40 1
      storeU64 (s.stackSp - 224 + 152 + 56) 0 (s.stackSp - 224 + 152 + 8)
      storeU64 (s.stackSp - 224 + 152 + 56) 8 3
      return (s.stackSp - 224 + 152 + 56)) s6 = .ok signersArr s7 := h7
  have hSignEq : signersArr = s.stackSp - 224 + 152 + 56 := by
    have h7c := h7'
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c; obtain ⟨_, _, _, h7c⟩ := bind_ok_elim h7c
    cases h7c; rfl
  subst hSignEq
  have hSp7 := store8_pda3_frame (s.stackSp - 224 + 152) tagU32 keySeedPtr bump s6 s7
    (by rw [hBufOff 152 (by decide)]; have : (152 : UInt64).toNat = 152 := rfl; omega) h7'
  obtain ⟨rc, s8, h8, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s8 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s7.mem x = s.mem x := by
    intro x hx
    have hm7 := hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 152 (by decide)] at hin; have : (152 : UInt64).toNat = 152 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin; have : (116 : UInt64).toNat = 116 := rfl; omega)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; apply mem_writeU32_outside_span _ _ x 1
      · rw [hBufOff 112 (by decide)]; have : (112 : UInt64).toNat = 112 := rfl; omega
      · intro hin; unfold inSpanNat at hin; rw [hBufOff 112 (by decide)] at hin
        have : (112 : UInt64).toNat = 112 := rfl; omega
    exact hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hCpi7 : s7.cpiHandler = defaultCpiHandler := by
    rw [hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, hSp3.2.1, h2]; exact hCpi
  have hCall7 : s7.callerProgramId = s.callerProgramId := by
    rw [hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, hSp3.2.2.1, h2]; rfl
  have hSp7Eq : s7.stackSp = s.stackSp - 224 := by
    rw [hSp7.1, hSp6.1, hSp5.1, hSp4.1, hSp3.1, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack8, hCpi8, hCall8, _, hMem8⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h8
  rw [hCpi7] at hPropCall
  have hEq76 : ∀ (p : UInt64) (len : Nat), p.toNat + len ≤ (s.stackSp - 224).toNat + 152 →
      ∀ x, inSpanNat p len x → s7.mem x = s6.mem x := fun p len hle x hx =>
    hSp7.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hBufOff 152 (by decide)] at hin; have : (152 : UInt64).toNat = 152 := rfl; omega)
  let inv := decodeCpiInvocation s7.mem (s.stackSp - 224) (s.stackSp - 224 + 56) 1
    (s.stackSp - 224 + 152 + 56) 1 s7.callerProgramId s7.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx => hEq76 (s.stackSp - 224) 8 (by omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 224 + 112 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 224 + 24) 8 (by rw [hBufOff 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 36 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]
    rw [readU64_eq_of_memEqRange (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega)
      (fun x hx => hEq76 (s.stackSp - 224 + 32) 8 (by rw [hBufOff 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) x ⟨hx.1, hx.2⟩)]
    exact hSp6.2.2.2.2.2.2.2.2.1
  have hInvSys : isSystemProgInv s7.mem inv := by
    have hSys7 : LeanSVM.Verify.readPubkey s7 (AccountView.keyPtr sysProg) = ⟨0, 0, 0, 0⟩ := by
      rw [readPubkey_eq_of_memEqRange hSysNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hSysProg
    exact isSystemProgInv_of_zero s7 inv (by rw [hInvProg]; exact hSys7)
  have hOp1 : memReadU32 s7.mem inv.dataPtr = 1 := by
    rw [hInvData, memReadU32_eq_readU32]
    have h112 := hBufOff 112 (by decide); have h112N : (112 : UInt64).toNat = 112 := rfl
    have hEq : s7.readU32 (s.stackSp - 224 + 112) = s2.readU32 (s.stackSp - 224 + 112) := by
      apply readU32_eq_of_memEqRange (by omega)
      intro x hx
      have hm7 := hEq76 (s.stackSp - 224 + 112) 4 (by omega) x ⟨hx.1, hx.2⟩
      have hm6 := hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)
      have hm5 := hSp5.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
      have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hBufOff 116 (by decide)] at hin; have : (116 : UInt64).toNat = 116 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
      exact hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3)))
    rw [hEq, h2, u64_add_0, readU32_writeU32_same]
  have hOwnPtr : memReadU64 s7.mem (s.stackSp - 224 + 56 + 32) = AccountView.ownerPtr pdaAcc := by
    rw [memReadU64_eq_readU64]
    have h88 : (s.stackSp - 224 + 56 + 32).toNat = (s.stackSp - 224).toNat + 88 := by
      rw [u64_add_assoc, show (56 : UInt64) + 32 = 88 from rfl, hBufOff 88 (by decide)]; rfl
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx =>
      (hEq76 (s.stackSp - 224 + 56 + 32) 8 (by omega) x ⟨hx.1, hx.2⟩).trans
      (hSp6.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)))]
    exact hSp5.2.2.2.2.2.2.2.2.1
  have hInfos1 : inv.infos =
      [{ infoPtr := s.stackSp - 224 + 56,
         keyPtr := memReadU64 s7.mem (s.stackSp - 224 + 56),
         lamportsPtr := memReadU64 s7.mem (s.stackSp - 224 + 56 + 8),
         dataLen := memReadU64 s7.mem (s.stackSp - 224 + 56 + 16),
         dataPtr := memReadU64 s7.mem (s.stackSp - 224 + 56 + 24),
         ownerPtr := AccountView.ownerPtr pdaAcc,
         isSigner := s7.mem (s.stackSp - 224 + 56 + 48) != 0,
         isWritable := s7.mem (s.stackSp - 224 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (1 : UInt64).toNat = 1 from rfl, decodeCpiInfos_1, hOwnPtr]
  refine ⟨by rw [hCpi8, hCpi7], by rw [hCall8, hCall7], by rw [hStack8, hSp7Eq], ?_⟩
  intro x hxLo hxOut
  rw [hMem8 x]
  suffices hProp : propMem x = s7.mem x by rw [hProp]; split <;> exact hAccPre x hxLo
  change defaultCpiHandler s7.mem inv = (0, propMem) at hPropCall
  unfold defaultCpiHandler at hPropCall
  have hSysT : ((memReadU64 s7.mem inv.progKeyPtr ||| memReadU64 s7.mem (inv.progKeyPtr + 8) |||
      memReadU64 s7.mem (inv.progKeyPtr + 16) ||| memReadU64 s7.mem (inv.progKeyPtr + 24)) == 0) = true := hInvSys
  simp only [hSysT, hInvDLen, hOp1, hInfos1, ↓reduceIte,
    show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide, Bool.false_eq_true] at hPropCall
  split at hPropCall
  · injection hPropCall with _ hm; rw [← hm]
  · split at hPropCall
    · cases hPropCall
    · injection hPropCall with _ hm; rw [← hm]
      have hOwNW : (AccountView.ownerPtr pdaAcc).toNat + 32 ≤ 2 ^ 64 := by
        change (pdaAcc + 40).toNat + 32 ≤ 2 ^ 64
        rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; have : (40 : UInt64).toNat = 40 := rfl; omega
      exact memCopyBytes_outside s7.mem (AccountView.ownerPtr pdaAcc) (inv.dataPtr + 4) x 32 hOwNW hxOut

/-- Helper: `tokenInitializeAccount3` under `defaultCpiHandler` requires `acc` uninitialized (`state == 0`)
    and ONLY modifies `[dataPtr acc, +165)` above `ACC_MEM_LO`! -/
theorem defaultCpi_tokenInitializeAccount3_ok
    (tokProg acc mint : AccountView) (ownerKeyPtr : Ptr) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr tokProg).toNat)
    (hTokNW : (AccountView.keyPtr tokProg).toNat + 32 ≤ 2 ^ 64)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat)
    (hAccNW : acc.toNat + 88 + 165 ≤ 2 ^ 64)
    (h : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp = s.stackSp - 224 ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    s.readU8 (AccountView.dataPtr acc + 108) = 0 ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      s'.mem x = s.mem x) := by
  unfold CPI.tokenInitializeAccount3 at h
  have hAlign224 : ((224 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 224 := by decide
  obtain ⟨buf, s1, hAlloc, h⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign224] at hAlloc
  injection hAlloc with hBuf hs1; subst hBuf; subst hs1
  have hSub : (s.stackSp - 224).toNat = s.stackSp.toNat - 224 :=
    u64_sub_toNat_noWrap (by have : (224 : UInt64).toNat = 224 := rfl; omega)
  have hHi224 : (s.stackSp - 224).toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hNW224 : (s.stackSp - 224).toNat + 224 < 2 ^ 64 := by
    have hSM : STACK_MEM_HI.toNat + 224 < 2 ^ 64 := by decide
    omega
  have hAccLoB : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufOff : ∀ c : UInt64, c.toNat ≤ 224 → (s.stackSp - 224 + c).toNat = (s.stackSp - 224).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [storeU8_ok_iff] at h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h
  have hSp3 := pubkeyCopy_frame (s.stackSp - 224 + 184 + 1) ownerKeyPtr s2 s3
    (by rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)]; have : (185 : UInt64).toNat = 185 := rfl; omega) h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h
  have hSp4 := writeMeta_ok_spec (s.stackSp - 224 + 40) acc 1 0 s3 s4 (by rw [hBufOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok_elim h
  have hSp5 := writeMeta_ok_spec (s.stackSp - 224 + 40 + 16) mint 0 0 s4 s5
    (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) h5
  obtain ⟨_, s6, h6, h⟩ := bind_ok_elim h
  have hSp6 := writeAccountInfo_ok_spec (s.stackSp - 224 + 72) acc s5 s6 (by rw [hBufOff 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega) h6
  obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h
  have hSp7 := writeAccountInfo_ok_spec (s.stackSp - 224 + 72 + 56) mint s6 s7
    (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)]; have : (128 : UInt64).toNat = 128 := rfl; omega) h7
  obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h
  have hSp8 := writeInstruction_ok_spec (s.stackSp - 224) (AccountView.keyPtr tokProg) (s.stackSp - 224 + 40) 2 (s.stackSp - 224 + 184) 33 s7 s8 (by omega) h8
  obtain ⟨rc, s9, h9, hReq⟩ := bind_ok_elim h
  have hRc : rc = 0 ∧ s' = s9 := by
    unfold SolanaM.require SolanaM.fail at hReq
    split at hReq
    · next hc => cases hReq; exact ⟨beq_iff_eq.mp hc, rfl⟩
    · cases hReq
  rcases hRc with ⟨rfl, rfl⟩
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s8.mem x = s.mem x := by
    intro x hx
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 72 (by decide)] at hin; have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
    have hm2 : s2.mem x = s.mem x := by
      rw [h2, u64_add_0]; exact mem_writeU8_ne _ _ x 18 (fun heq => by subst heq; rw [hBufOff 184 (by decide)] at hx; have : (184 : UInt64).toNat = 184 := rfl; omega)
    exact hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))
  have hCpi8 : s8.cpiHandler = defaultCpiHandler := by
    rw [hSp8.2.1, hSp7.2.1, hSp6.2.1, hSp5.2.1, hSp4.2.1, hSp3.2.1, h2]; exact hCpi
  have hCall8 : s8.callerProgramId = s.callerProgramId := by
    rw [hSp8.2.2.1, hSp7.2.2.1, hSp6.2.2.1, hSp5.2.2.1, hSp4.2.2.1, hSp3.2.2.1, h2]; rfl
  have hSp8Eq : s8.stackSp = s.stackSp - 224 := by
    rw [hSp8.1, hSp7.1, hSp6.1, hSp5.1, hSp4.1, hSp3.1, h2]; rfl
  obtain ⟨_, _, _, propMem, hPropCall, hStack9, hCpi9, hCall9, _, hMem9⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ h9
  rw [hCpi8] at hPropCall
  let inv := decodeCpiInvocation s8.mem (s.stackSp - 224) (s.stackSp - 224 + 72) 2 0 0
    s8.callerProgramId s8.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.1
  have hInvData : inv.dataPtr = s.stackSp - 224 + 184 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 33 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hSp8.2.2.2.2.2.2.2.2.1
  have hInvTok : isSplTokenV1Inv s8.mem inv := by
    have hTok8 : LeanSVM.Verify.readPubkey s8 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [readPubkey_eq_of_memEqRange hTokNW (fun x hx => hAccPre x (by unfold inSpan at hx; omega))]
      exact hTokProg
    exact isSplTokenV1Inv_of_readPubkey s8 inv (by rw [hInvProg]; exact hTok8)
  have hOp18 : s8.mem inv.dataPtr = 18 := by
    rw [hInvData]
    have h184 := hBufOff 184 (by decide); have h184N : (184 : UInt64).toNat = 184 := rfl
    have hm8 := hSp8.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; omega)
    have hm7 := hSp7.2.2.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; omega)
    have hm6 := hSp6.2.2.2.2.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [hBufOff 72 (by decide)] at hin; have : (72 : UInt64).toNat = 72 := rfl; omega)
    have hm5 := hSp5.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
    have hm4 := hSp4.2.2.2.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have hm3 := hSp3.2.2.2.2 (s.stackSp - 224 + 184) (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
    rw [hm8, hm7, hm6, hm5, hm4, hm3, h2, u64_add_0]
    unfold SvmState.writeU8; simp
  have hDPtr : memReadU64 s8.mem (s.stackSp - 224 + 72 + 24) = AccountView.dataPtr acc := by
    rw [memReadU64_eq_readU64]
    have h96 : (s.stackSp - 224 + 72 + 24).toNat = (s.stackSp - 224).toNat + 96 := by
      rw [u64_add_assoc, show (72 : UInt64) + 24 = 96 from rfl, hBufOff 96 (by decide)]; rfl
    rw [readU64_eq_of_memEqRange (by omega) (fun x hx =>
      (hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)).trans
      (hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)))]
    exact hSp6.2.2.2.2.2.2.2.1
  have hInfos2 : inv.infos =
      [{ infoPtr := s.stackSp - 224 + 72,
         keyPtr := memReadU64 s8.mem (s.stackSp - 224 + 72),
         lamportsPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 8),
         dataLen := memReadU64 s8.mem (s.stackSp - 224 + 72 + 16),
         dataPtr := AccountView.dataPtr acc,
         ownerPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 32),
         isSigner := s8.mem (s.stackSp - 224 + 72 + 48) != 0,
         isWritable := s8.mem (s.stackSp - 224 + 72 + 49) != 0 },
       { infoPtr := s.stackSp - 224 + 72 + 56,
         keyPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56),
         lamportsPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 8),
         dataLen := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 16),
         dataPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 24),
         ownerPtr := memReadU64 s8.mem (s.stackSp - 224 + 72 + 56 + 32),
         isSigner := s8.mem (s.stackSp - 224 + 72 + 56 + 48) != 0,
         isWritable := s8.mem (s.stackSp - 224 + 72 + 56 + 49) != 0 }] := by
    unfold inv decodeCpiInvocation; dsimp only
    rw [show (2 : UInt64).toNat = 2 from rfl, decodeCpiInfos_2, decodeCpiInfos_1, hDPtr]
  have hInitOk := defaultCpiHandler_splInitializeAccount3_ok s8.mem propMem inv _ _ [] hInvTok
    (by rw [hInvDLen]; decide) hOp18 hInfos2 hPropCall
  have hDataNW : (AccountView.dataPtr acc).toNat + 165 ≤ 2 ^ 64 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
    have : ABI.accDataOffset.toNat = 88 := rfl; omega
  have hSt0 : s.readU8 (AccountView.dataPtr acc + 108) = 0 := by
    have h1 := hInitOk.2.2.2.2.2.1
    have h108Lo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr acc + 108).toNat := by
      rw [u64_add_toNat_noWrap (by have : (108 : UInt64).toNat = 108 := rfl; omega)]
      unfold AccountView.dataPtr
      rw [u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)]
      have : ABI.accDataOffset.toNat = 88 := rfl; have : (108 : UInt64).toNat = 108 := rfl; omega
    unfold SvmState.readU8; rw [← hAccPre _ h108Lo]; exact h1
  have hLen165 : s.readU64 (acc + ABI.accDataLenOffset) = 165 := by
    have h1 : memReadU64 s8.mem (s.stackSp - 224 + 72 + 16) = 165 := hInitOk.2.2.2.1
    rw [memReadU64_eq_readU64] at h1
    have h88 : (s.stackSp - 224 + 72 + 16).toNat = (s.stackSp - 224).toNat + 88 := by
      rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hBufOff 88 (by decide)]; rfl
    have hEq6 : s8.readU64 (s.stackSp - 224 + 72 + 16) = s6.readU64 (s.stackSp - 224 + 72 + 16) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hSp8.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega)).trans
        (hSp7.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hBufOff 128 (by decide)] at hin; have : (128 : UInt64).toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))
    have h5S : s5.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) := by
      have h80 : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      exact readU64_eq_of_memEqRange (by rw [h80]; omega) fun x hx => by
        have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; rw [h80] at hx; omega
        have hm5 := hSp5.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hBufOff 56 (by decide)] at hin; have : (56 : UInt64).toNat = 56 := rfl; omega)
        have hm4 := hSp4.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [hBufOff 40 (by decide)] at hin; have : (40 : UInt64).toNat = 40 := rfl; omega)
        have hm3 := hSp3.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; rw [u64_add_assoc, show (184 : UInt64) + 1 = 185 from rfl, hBufOff 185 (by decide)] at hin; have : (185 : UInt64).toNat = 185 := rfl; omega)
        have hm2 : s2.mem x = s.mem x := by
          rw [h2, u64_add_0]; exact mem_writeU8_ne _ _ x 18 (fun heq => by subst heq; rw [hBufOff 184 (by decide)] at hxLo; have : (184 : UInt64).toNat = 184 := rfl; omega)
        exact hm5.trans (hm4.trans (hm3.trans hm2))
    rw [← h5S, ← hSp6.2.2.2.2.2.2.1, ← hEq6]; exact h1
  refine ⟨by rw [hCpi9, hCpi8], by rw [hCall9, hCall8], by rw [hStack9, hSp8Eq], hLen165, hSt0, ?_⟩
  intro x hxLo hxOut
  rw [hMem9 x]
  have hFrame := (hInitOk.2.2.2.2.2.2.2.2 hDataNW).2.2.2.2.2.2 x hxOut
  rw [hFrame]; split <;> exact hAccPre x hxLo

end Percolator.Verify.ChainDispatch


namespace Percolator.UserSecurity

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input

/-- Bounded tx-account membership: `acc` is at 0-based index `idx < n` in the Solana input buffer
    starting at `acc0` (strictly excluding trailing instruction data and unallocated memory!). -/
def AccInTx (n : UInt64) (acc0 : AccountView) (s : SvmState) (acc : AccountView) : Prop :=
  ∃ idx : Nat, idx < n.toNat ∧ CursorReachableN acc0 s idx acc

theorem resolveDup_eq_or {raw orig res : AccountView} {idx : UInt8} {err : UInt64} {s : SvmState}
    (h : AccountView.resolveDup raw idx orig err s = .ok res s) :
    res = raw ∨ res = orig :=
  (resolveDup_ok_pure h).2

private theorem skipAccounts_cons {cur nxt after : Ptr} {rem : UInt64} {s : SvmState}
    (hPos : 1 ≤ rem.toNat)
    (hStep : AccountView.nextCursor cur s = .ok nxt s)
    (hRest : skipAccounts nxt (rem - 1) s = .ok after s) :
    skipAccounts cur rem s = .ok after s := by
  rw [skipAccounts]
  have hne : rem ≠ 0 := fun h0 => by rw [h0] at hPos; exact absurd hPos (by decide)
  simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind, hStep, hRest]

private theorem parseIxOnly_of_skip {input after : Ptr} {n : UInt64} {s : SvmState}
    (hN : s.readU64 input = n)
    (hSkip : skipAccounts (firstAccount input) n s = .ok after s) :
    parseIxOnly input s = .ok (n, firstAccount input,
      { ptr := after + 8, len := s.readU64 after }, after + 8 + s.readU64 after) s := by
  unfold parseIxOnly numAccounts rawLoadU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hN, hSkip]

private theorem u64_sub_step (n k : UInt64) (h : k.toNat + 1 ≤ n.toNat) :
    n - k - 1 = n - (k + 1) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  apply u64_eq_of_toNat
  have hnk := u64_sub_toNat_noWrap' n k (by omega)
  have hk1 := u64_add_toNat_noWrap k 1 (by have := n.toNat_lt; omega)
  rw [u64_sub_toNat_noWrap' (n - k) 1 (by omega), u64_sub_toNat_noWrap' n (k + 1) (by omega), hnk, hk1, h1]
  omega

private theorem skipAccounts_step {acc next after : Ptr} {n : UInt64} {s : SvmState}
    (k : UInt64) (hk : k.toNat + 1 ≤ n.toNat)
    (hStep : AccountView.nextCursor acc s = .ok next s)
    (hRest : skipAccounts next (n - (k + 1)) s = .ok after s) :
    skipAccounts acc (n - k) s = .ok after s :=
  skipAccounts_cons (by rw [u64_sub_toNat_noWrap' n k (by omega)]; omega) hStep
    (by rw [u64_sub_step n k hk]; exact hRest)

theorem parse1_reach {input : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse1 input s = .ok (a0, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧ AccInTx n a0 s a0 := by
  unfold parse1 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 1 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨aft0, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨aft, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := skipAccounts_ok_pure h4; subst s4
  obtain ⟨ixL, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hixL, hs5⟩ := rawLoadU64_ok_pure h5; subst s5
  injection k5 with hEq _; rcases hEq with ⟨rfl, rfl, rfl⟩
  have hSk : skipAccounts (firstAccount input) n s = .ok aft s := skipAccounts_cons hn h3 h4
  have hP := parseIxOnly_of_skip hnEq.symm hSk
  rw [← hixL] at hP
  exact ⟨n, hP, ⟨0, by omega, .zero⟩⟩

private theorem accNonDup_pure {acc : AccountView} {err : UInt64} {s s' : SvmState}
    (h : AccountView.requireNonDup acc err s = .ok () s') : s' = s :=
  ((AccountView.requireNonDup_ok_iff acc err s s').mp h).2

theorem parseStrict1_reach {input err : UInt64} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict1 input err s = .ok (a0, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧ AccInTx n a0 s a0 := by
  unfold parseStrict1 at h
  obtain ⟨⟨x0, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  injection k2 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl⟩
  exact parse1_reach h1

theorem parse2_reach {input : UInt64} {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse2 input s = .ok (a0, a1, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccountView.nextCursor a0 s = .ok a1 s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 := by
  unfold parse2 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 2 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨aft1, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨aft, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := skipAccounts_ok_pure h5; subst s5
  obtain ⟨ixL, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hixL, hs6⟩ := rawLoadU64_ok_pure h6; subst s6
  injection k6 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 h5
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  exact ⟨n, hP, h3, ⟨0, by omega, .zero⟩, ⟨1, by omega, .next .zero h3⟩⟩

theorem parseStrict2_reach {input err : UInt64} {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict2 input err s = .ok (a0, a1, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccountView.nextCursor a0 s = .ok a1 s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 := by
  unfold parseStrict2 at h
  obtain ⟨⟨x0, x1, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  injection k3 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
  exact parse2_reach h1

theorem parse3_reach {input : UInt64} {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse3 input s = .ok (a0, a1, a2, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccountView.nextCursor a0 s = .ok a1 s ∧
      AccountView.nextCursor a1 s = .ok a2 s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 := by
  unfold parse3 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨x2, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨aft2, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := nextCursor_ok_pure h5; subst s5
  obtain ⟨aft, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := skipAccounts_ok_pure h6; subst s6
  obtain ⟨ixL, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hixL, hs7⟩ := rawLoadU64_ok_pure h7; subst s7
  injection k7 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hSk2 := skipAccounts_step 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega) h5 h6
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 hSk2
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  exact ⟨n, hP, h3, h4, ⟨0, by omega, .zero⟩, ⟨1, by omega, .next .zero h3⟩, ⟨2, by omega, .next (.next .zero h3) h4⟩⟩

theorem parseStrict3_reach {input err : UInt64} {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict3 input err s = .ok (a0, a1, a2, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccountView.nextCursor a0 s = .ok a1 s ∧
      AccountView.nextCursor a1 s = .ok a2 s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 := by
  unfold parseStrict3 at h
  obtain ⟨⟨x0, x1, x2, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := accNonDup_pure h4; subst s4
  injection k4 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact parse3_reach h1

theorem parse4_reach {input : UInt64} {a0 a1 a2 a3 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse4 input s = .ok (a0, a1, a2, a3, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧ AccInTx n a0 s a3 := by
  unfold parse4 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 4 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨x2, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨x3, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := nextCursor_ok_pure h5; subst s5
  obtain ⟨aft3, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := nextCursor_ok_pure h6; subst s6
  obtain ⟨aft, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := skipAccounts_ok_pure h7; subst s7
  obtain ⟨ixL, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hixL, hs8⟩ := rawLoadU64_ok_pure h8; subst s8
  injection k8 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSk3 := skipAccounts_step 3 (by have : (3 : UInt64).toNat = 3 := rfl; omega) h6 h7
  have hSk2 := skipAccounts_step 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega) h5 hSk3
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 hSk2
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  exact ⟨n, hP, ⟨0, by omega, .zero⟩, ⟨1, by omega, .next .zero h3⟩,
    ⟨2, by omega, .next (.next .zero h3) h4⟩, ⟨3, by omega, .next (.next (.next .zero h3) h4) h5⟩⟩

theorem parseStrict4_reach {input err : UInt64} {a0 a1 a2 a3 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict4 input err s = .ok (a0, a1, a2, a3, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧ AccInTx n a0 s a3 := by
  unfold parseStrict4 at h
  obtain ⟨⟨x0, x1, x2, x3, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := accNonDup_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := accNonDup_pure h5; subst s5
  injection k5 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact parse4_reach h1

theorem parse6_reach {input : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse6 input s = .ok (a0, a1, a2, a3, a4, a5, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧
      AccInTx n a0 s a3 ∧ AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 := by
  unfold parse6 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 6 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨x2, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨x3, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := nextCursor_ok_pure h5; subst s5
  obtain ⟨x4, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := nextCursor_ok_pure h6; subst s6
  obtain ⟨x5, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := nextCursor_ok_pure h7; subst s7
  obtain ⟨aft5, s8, h8, k8⟩ := bind_ok_elim k7; have hs8 := nextCursor_ok_pure h8; subst s8
  obtain ⟨aft, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := skipAccounts_ok_pure h9; subst s9
  obtain ⟨ixL, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hixL, hs10⟩ := rawLoadU64_ok_pure h10; subst s10
  injection k10 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSk5 := skipAccounts_step 5 (by have : (5 : UInt64).toNat = 5 := rfl; omega) h8 h9
  have hSk4 := skipAccounts_step 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega) h7 hSk5
  have hSk3 := skipAccounts_step 3 (by have : (3 : UInt64).toNat = 3 := rfl; omega) h6 hSk4
  have hSk2 := skipAccounts_step 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega) h5 hSk3
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 hSk2
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  have r1 : CursorReachableN (firstAccount input) s 1 a1 := .next .zero h3
  have r2 : CursorReachableN (firstAccount input) s 2 a2 := .next r1 h4
  have r3 : CursorReachableN (firstAccount input) s 3 a3 := .next r2 h5
  have r4 : CursorReachableN (firstAccount input) s 4 a4 := .next r3 h6
  exact ⟨n, hP, ⟨0, by omega, .zero⟩, ⟨1, by omega, r1⟩, ⟨2, by omega, r2⟩,
    ⟨3, by omega, r3⟩, ⟨4, by omega, r4⟩, ⟨5, by omega, .next r4 h7⟩⟩

theorem parseStrict6_reach {input err : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict6 input err s = .ok (a0, a1, a2, a3, a4, a5, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧
      AccInTx n a0 s a3 ∧ AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 := by
  unfold parseStrict6 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := accNonDup_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := accNonDup_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := accNonDup_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := accNonDup_pure h7; subst s7
  injection k7 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact parse6_reach h1

theorem parse7_reach {input : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse7 input s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧
      AccInTx n a0 s a3 ∧ AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 ∧ AccInTx n a0 s a6 := by
  unfold parse7 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨x2, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨x3, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := nextCursor_ok_pure h5; subst s5
  obtain ⟨x4, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := nextCursor_ok_pure h6; subst s6
  obtain ⟨x5, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := nextCursor_ok_pure h7; subst s7
  obtain ⟨x6, s8, h8, k8⟩ := bind_ok_elim k7; have hs8 := nextCursor_ok_pure h8; subst s8
  obtain ⟨aft6, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := nextCursor_ok_pure h9; subst s9
  obtain ⟨aft, s10, h10, k10⟩ := bind_ok_elim k9; have hs10 := skipAccounts_ok_pure h10; subst s10
  obtain ⟨ixL, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨hixL, hs11⟩ := rawLoadU64_ok_pure h11; subst s11
  injection k11 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSk6 := skipAccounts_step 6 (by have : (6 : UInt64).toNat = 6 := rfl; omega) h9 h10
  have hSk5 := skipAccounts_step 5 (by have : (5 : UInt64).toNat = 5 := rfl; omega) h8 hSk6
  have hSk4 := skipAccounts_step 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega) h7 hSk5
  have hSk3 := skipAccounts_step 3 (by have : (3 : UInt64).toNat = 3 := rfl; omega) h6 hSk4
  have hSk2 := skipAccounts_step 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega) h5 hSk3
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 hSk2
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  have r1 : CursorReachableN (firstAccount input) s 1 a1 := .next .zero h3
  have r2 : CursorReachableN (firstAccount input) s 2 a2 := .next r1 h4
  have r3 : CursorReachableN (firstAccount input) s 3 a3 := .next r2 h5
  have r4 : CursorReachableN (firstAccount input) s 4 a4 := .next r3 h6
  have r5 : CursorReachableN (firstAccount input) s 5 a5 := .next r4 h7
  exact ⟨n, hP, ⟨0, by omega, .zero⟩, ⟨1, by omega, r1⟩, ⟨2, by omega, r2⟩,
    ⟨3, by omega, r3⟩, ⟨4, by omega, r4⟩, ⟨5, by omega, r5⟩, ⟨6, by omega, .next r5 h8⟩⟩

theorem parseStrict7_reach {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict7 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧
      AccInTx n a0 s a3 ∧ AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 ∧ AccInTx n a0 s a6 := by
  unfold parseStrict7 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := accNonDup_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := accNonDup_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := accNonDup_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := accNonDup_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have hs8 := accNonDup_pure h8; subst s8
  injection k8 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact parse7_reach h1

theorem parse8_reach {input : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parse8 input s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccountView.nextCursor a0 s = .ok a1 s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧ AccInTx n a0 s a3 ∧
      AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 ∧ AccInTx n a0 s a6 ∧ AccInTx n a0 s a7 := by
  unfold parse8 numAccounts at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hnEq, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hnB, hs2⟩ := require_ok_elim h2; subst s2
  have hn : 8 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hnB)
  obtain ⟨x1, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨x2, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := nextCursor_ok_pure h4; subst s4
  obtain ⟨x3, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := nextCursor_ok_pure h5; subst s5
  obtain ⟨x4, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := nextCursor_ok_pure h6; subst s6
  obtain ⟨x5, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := nextCursor_ok_pure h7; subst s7
  obtain ⟨x6, s8, h8, k8⟩ := bind_ok_elim k7; have hs8 := nextCursor_ok_pure h8; subst s8
  obtain ⟨x7, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := nextCursor_ok_pure h9; subst s9
  obtain ⟨aft7, s10, h10, k10⟩ := bind_ok_elim k9; have hs10 := nextCursor_ok_pure h10; subst s10
  obtain ⟨aft, s11, h11, k11⟩ := bind_ok_elim k10; have hs11 := skipAccounts_ok_pure h11; subst s11
  obtain ⟨ixL, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hixL, hs12⟩ := rawLoadU64_ok_pure h12; subst s12
  injection k12 with hEq _; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSk7 := skipAccounts_step 7 (by have : (7 : UInt64).toNat = 7 := rfl; omega) h10 h11
  have hSk6 := skipAccounts_step 6 (by have : (6 : UInt64).toNat = 6 := rfl; omega) h9 hSk7
  have hSk5 := skipAccounts_step 5 (by have : (5 : UInt64).toNat = 5 := rfl; omega) h8 hSk6
  have hSk4 := skipAccounts_step 4 (by have : (4 : UInt64).toNat = 4 := rfl; omega) h7 hSk5
  have hSk3 := skipAccounts_step 3 (by have : (3 : UInt64).toNat = 3 := rfl; omega) h6 hSk4
  have hSk2 := skipAccounts_step 2 (by have : (2 : UInt64).toNat = 2 := rfl; omega) h5 hSk3
  have hSk1 := skipAccounts_step 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega) h4 hSk2
  have hSk0 := skipAccounts_cons (by omega) h3 hSk1
  have hP := parseIxOnly_of_skip hnEq.symm hSk0; rw [← hixL] at hP
  have r1 : CursorReachableN (firstAccount input) s 1 a1 := .next .zero h3
  have r2 : CursorReachableN (firstAccount input) s 2 a2 := .next r1 h4
  have r3 : CursorReachableN (firstAccount input) s 3 a3 := .next r2 h5
  have r4 : CursorReachableN (firstAccount input) s 4 a4 := .next r3 h6
  have r5 : CursorReachableN (firstAccount input) s 5 a5 := .next r4 h7
  have r6 : CursorReachableN (firstAccount input) s 6 a6 := .next r5 h8
  exact ⟨n, hP, h3, ⟨0, by omega, .zero⟩, ⟨1, by omega, r1⟩, ⟨2, by omega, r2⟩, ⟨3, by omega, r3⟩,
    ⟨4, by omega, r4⟩, ⟨5, by omega, r5⟩, ⟨6, by omega, r6⟩, ⟨7, by omega, .next r6 h9⟩⟩

theorem parseStrict8_reach {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (h : parseStrict8 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, progId) s) :
    ∃ n, parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      AccInTx n a0 s a0 ∧ AccInTx n a0 s a1 ∧ AccInTx n a0 s a2 ∧ AccInTx n a0 s a3 ∧
      AccInTx n a0 s a4 ∧ AccInTx n a0 s a5 ∧ AccInTx n a0 s a6 ∧ AccInTx n a0 s a7 := by
  unfold parseStrict8 at h
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7, ix', p'⟩, s1, h1, k1⟩ := bind_ok_elim h
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := accNonDup_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := accNonDup_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := accNonDup_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have hs5 := accNonDup_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := accNonDup_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := accNonDup_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have hs8 := accNonDup_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have hs9 := accNonDup_pure h9; subst s9
  injection k9 with hEq hs1; subst s1; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨n, hP, _, r0, r1, r2, r3, r4, r5, r6, r7⟩ := parse8_reach h1
  exact ⟨n, hP, r0, r1, r2, r3, r4, r5, r6, r7⟩

end Percolator.UserSecurity
